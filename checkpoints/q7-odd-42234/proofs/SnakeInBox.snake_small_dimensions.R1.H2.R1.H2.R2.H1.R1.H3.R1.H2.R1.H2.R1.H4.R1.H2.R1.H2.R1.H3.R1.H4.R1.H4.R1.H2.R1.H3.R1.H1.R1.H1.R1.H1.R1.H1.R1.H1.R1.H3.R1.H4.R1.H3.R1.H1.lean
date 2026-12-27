import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195149) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 11274616849) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 140202833862815)) (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 136351522422836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154308) (lf 1612345298024710182)) (node (node (lf 5838659603) (lf 3375461) (lf 5838659603) (lf 5838659603)) (node (lf 401453) (lf 138554169589866) (lf 401453) (lf 401453)) (lf 5302214727) (lf 130307900350637)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 123709622509769) (lf 1153058409375531192))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 15301640209) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 14631370824) (lf 3020251173) (lf 3020251173)) (lf 119310502109321) (lf 136904835915945)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 1712209) (lf 7449927759)) (node (node (lf 6375596055) (lf 1835141) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 8265118743802991411352) (lf 139104060407996))) (node (node (node (lf 1122313) (lf 3293473) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 116558433779736) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 120410416439491) (lf 13355938164705535475754)) (node (node (lf 7969822190145161560200) (lf 3506547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228276247) (lf 1761475) (lf 140203773452495)) (node (node (lf 10625473221738958618640) (lf 10200743943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 516155) (lf 1567303803253391388) (lf 140754602934462))) (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 101716168335497) (lf 15033761832) (lf 101716168335497) (lf 101716168335497)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 15302656100) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 7315742765)) (node (node (lf 981886983952621714) (lf 3473789) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399019) (lf 121510599237829) (lf 811059)) (node (node (lf 3422904355) (lf 1835015) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 9298167940976811278492) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 12482723857) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6644359235) (lf 140202699612319)) (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614661) (lf 131407277777063)) (node (node (lf 118208171548823) (lf 3506533) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318323159184) (lf 139654889193596) (lf 97318323159184) (lf 97318323159184)) (lf 7449862223) (lf 139104127590573)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 136903762043033) (lf 208915598770268))) (node (node (node (lf 1220741) (lf 3424537) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 15704342545) (lf 2751782947) (lf 2751782947)) (lf 55530505183301) (lf 141302345474209)) (node (node (lf 1319057) (lf 3293509) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 128656283091016) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 101715631349909) (lf 3342703) (lf 101715631349909) (lf 101715631349909)) (lf 1387137825643986964) (lf 12396576851988690042896) (lf 69826438324327)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 122610379350219) (lf 210015244632158))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 1270031589472165906) (lf 3408249) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 170428463464470) (lf 981902380739608722) (lf 1076488969238724782)) (node (node (lf 725166411895472272) (lf 12080021511) (lf 725166411895472272) (lf 725166411895472272)) (lf 516143) (lf 139103322218715) (lf 141304359002337))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 136350717116456) (lf 101716168319113) (lf 101716168319113)) (lf 127008023060679) (lf 129757943210180)) (node (node (lf 117110136348821) (lf 3539287) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 16913268860) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 68726792478797)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051482) (lf 1761367) (lf 3080313)) (node (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 139650795946142) (lf 69825364418639) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 9371954918370892693662)) (node (node (lf 1433735) (lf 3522875) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 125356808634426) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 16040730831) (lf 1135037413930401964)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 136903762026697) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 6912548903) (lf 16912449553) (lf 6912548903) (lf 6912548903)) (lf 97926681079912863791333380) (lf 8302034753247350751392)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 119309428007061) (lf 3457393) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 941365585509941392) (lf 69826438291535)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 7379454313395251101828) (lf 3211559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 56629748359235) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 130857723322570)) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 186923151433748) (lf 7449976881)) (node (node (lf 1335331) (lf 13422362631) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 139103053766813) (lf 141304291885280))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 109963242962996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7896134315035445444742) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3277149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 7315693613)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 188022327394326) (lf 141303956185305)) (node (node (lf 29139809902627) (lf 16643981319) (lf 29139809902627) (lf 29139809902627)) (lf 4228259873) (lf 123710025195735) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3522835) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 1785873) (lf 125905692598437) (lf 125905692598437)) (lf 1663171) (lf 141302345490649)) (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147913) (lf 136904835916005)) (node (node (lf 1261025489527685140) (lf 3359083) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3959840803) (lf 14966972615) (lf 8523735147)) (node (node (lf 2080595991) (lf 14362386518) (lf 2080595991) (lf 2080595991)) (lf 4094074909) (lf 123709622395033) (lf 141304224522429))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 9445746396616225063072)) (node (node (lf 10109040946669330530323) (lf 3424585) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 15906218155) (lf 126458065109076) (lf 15906218155) (lf 15906218155)) (lf 1486246156383649867) (lf 61030211084331)) (node (node (lf 7969714099905612644488) (lf 3359091) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217803412) (lf 1794261) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429913244) (lf 999920078253801626) (lf 141304358756543))) (node (node (node (lf 237573) (lf 3375401) (lf 237573) (lf 237573)) (node (lf 1333091880732508168) (lf 109962437656616) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56630687883331) (lf 1603340847750594596)) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 15705260138) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 1941613)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 101716906541208) (lf 14564368533) (lf 1657385143260282928)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 15033860148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 56631493189671)) (node (node (lf 2080579607) (lf 3277151) (lf 2080579607) (lf 2080579607)) (node (lf 3288719401) (lf 136354877866086) (lf 3288719401) (lf 3288719401)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 14967038151) (lf 140754200363224)) (node (node (lf 55528894275619) (lf 17046683655) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969645944864) (lf 123710025162959) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 11275477032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033730115) (lf 122610245099727)) (node (node (lf 647199) (lf 3473719) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477220814650114056) (lf 1612349146650951718)) (node (node (lf 5838725143) (lf 3391845) (lf 5838725143) (lf 5838725143)) (node (lf 401449) (lf 139653681234026) (lf 401449) (lf 401449)) (lf 6375989323) (lf 139104127639757)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 136904298930391) (lf 1153058409375531192))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 15302008932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 141302345474265)) (node (node (lf 401425) (lf 3391811) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 15034024008) (lf 4094009387) (lf 4094009387)) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 119307280507029) (lf 3162479) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 5436465229) (lf 7449927727)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 9150593986187843240088) (lf 1153060608667254972))) (node (node (node (lf 40134926082057) (lf 3522851) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 117657945423896) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7822338331541218279556) (lf 7181492323)) (node (node (lf 1237139) (lf 3195211) (lf 1237139) (lf 1237139)) (node (lf 15906218149) (lf 14631485526) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 13355938164705535279146)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 3422871575) (lf 1761427) (lf 140203773452463)) (node (node (lf 123705863954589) (lf 10201653272) (lf 123705863954589) (lf 123705863954589)) (lf 4228341807) (lf 1567320846287601692) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 127007083520195) (lf 130307766132901)) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 15436873830) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 33539064487979) (lf 119311307415701) (lf 24831082546)) (node (node (lf 6644129827) (lf 1835143) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 9298154428528259072156) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 12483436602) (lf 95119098552483) (lf 95119098552483)) (lf 6644392003) (lf 140202699579599)) (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 711652314142883974) (lf 3539301) (lf 711652314142883974) (lf 711652314142883974)) (lf 434227) (lf 14027448523) (lf 1135037413930598604)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 123709622493385) (lf 208915598770236))) (node (node (node (lf 1351813) (lf 3473689) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 15704662122) (lf 56627600613411) (lf 56627600613411)) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 119307817394325) (lf 3375473) (lf 119307817394325) (lf 119307817394325)) (lf 11363464594523139899412) (lf 123709085573325) (lf 61030076833839)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 122610379350171) (lf 210015244632126))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172896167501956) (lf 7181459491)) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 128657222615126) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 131407546245291)) (node (node (lf 1270046982769180699) (lf 3424633) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 170427658059798) (lf 1744981) (lf 1144045712696787118)) (node (node (lf 1008894837821505680) (lf 12080701492) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 516127) (lf 123709890977949) (lf 141304358969569))) (node (node (node (lf 1286277) (lf 3260715) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (lf 127007486173379) (lf 129757943210148)) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 17047486590) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 68726792478765)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 11584834534455803985946) (lf 52232641372183) (lf 3080313)) (node (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 69825364418591) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 14228267092) (lf 125905692565667) (lf 125905692565667)) (lf 1614019) (lf 9371950412022486253726)) (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035271) (lf 127558852591782)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 13893198023) (lf 1135037413527748780)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 119311307448473) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 6912532515) (lf 16912621692) (lf 6912532515) (lf 6912532515)) (lf 112713432342723) (lf 9445746397716005191840)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 14631469140) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443753096) (lf 1117020816129196200)) (node (node (lf 101715631349897) (lf 3482023) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 1008921229322190992) (lf 69826438291503)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 14967070923) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3227943) (lf 237585) (lf 237585)) (node (lf 1333091880732508196) (lf 139648178307096) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 1835226) (lf 3154468903) (lf 3154468903)) (lf 7315497035) (lf 130857723322538)) (node (node (lf 102814874558611) (lf 3539321) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 186922681532436) (lf 7315529777)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 123709890928845) (lf 141304291852512))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 8389501005)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 1540282755446259734) (lf 141303956185273)) (node (node (lf 55528088969251) (lf 16644104312) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 123710025195727) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 1786001) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 123710025179297)) (node (node (lf 927837191354318982) (lf 3440961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 139650460008506) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 128108608659657)) (node (node (lf 1261021641035644936) (lf 3391851) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840787) (lf 16040714439) (lf 7449960527)) (node (node (lf 4228112411) (lf 1785861) (lf 4228112411) (lf 4228112411)) (lf 8389107765) (lf 136904298930329) (lf 140754468831452))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 98966247473176) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366241058964) (lf 1745091) (lf 131407411994799)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 1810525) (lf 140203773386943))) (node (node (node (lf 630789) (lf 3408169) (lf 630789) (lf 630789)) (node (lf 1333091880732491784) (lf 116559507521576) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 83418980840616371454885892) (lf 3490133) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 16644784248) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 7315742821)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 136351858458792) (lf 14832804037) (lf 1657385143260282928)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 139103322218653) (lf 3195139))) (node (node (node (lf 385041) (lf 3522869) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 401455) (lf 138553901154406) (lf 401455) (lf 401455)) (lf 5436465223) (lf 110016824868412175078228012)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 999917878962077846) (lf 140754200363192)) (node (node (lf 29140078370853) (lf 17046757502) (lf 29140078370853) (lf 29140078370853)) (lf 175926021586976) (lf 140202833862871) (lf 3211529))))) (node (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 12080021521) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 140202699612375)) (node (node (lf 647215) (lf 3506487) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 139650057355316) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142154248) (lf 13208364209366475784230)) (node (node (lf 84023517438318590189256710) (lf 3424613) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409680) (lf 138555109113976) (lf 97318457409680) (lf 97318457409680)) (lf 6375989319) (lf 139104127639725)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 4094124085) (lf 123709622509721) (lf 2072701))) (node (node (node (lf 565253) (lf 3375385) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 15435874321) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042021443) (lf 123709890961569)) (node (node (lf 663569) (lf 3457347) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 125357748158536) (lf 7315234859) (lf 7315234859)) (lf 128107668971721) (lf 136904835899593)) (node (node (lf 101715631349911) (lf 3211631) (lf 101715631349911) (lf 101715631349911)) (lf 1387141674136125476) (lf 5436465225) (lf 8523735119)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 2089087))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583082487942) (lf 14630977560) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8412634141899923931268) (lf 6913024067)) (node (node (lf 1269907) (lf 3244363) (lf 1269907) (lf 1269907)) (node (lf 15906349229) (lf 15034138710) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (lf 4228177943) (lf 1794243) (lf 1144045712696983758)) (node (node (lf 123705863954585) (lf 11274616839) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 123709890978005) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 15705309290) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 94902964506261946789871642) (lf 121510330671253) (lf 2039929)) (node (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139650796044462) (lf 9298167940976408625308) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 13422362641) (lf 99517145063587) (lf 99517145063587)) (lf 11880144576919061954627) (lf 140202699579551)) (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 14631256122) (lf 129205167038635) (lf 129205167038635)) (lf 128106595147973) (lf 130857454854342)) (node (node (lf 963853893275631750) (lf 3359079) (lf 963853893275631750) (lf 963853893275631750)) (lf 3959857203) (lf 14027448519) (lf 1135037413930598572)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 136904298930389) (lf 208915598639164))) (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 16643981329) (lf 3154452519) (lf 3154452519)) (lf 55531042086981) (lf 141302345375905)) (node (node (lf 1712273) (lf 3162439) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 1117020816129425608)) (node (node (lf 101715094446217) (lf 3408241) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136010772) (lf 123709085573321) (lf 69826438324303)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 14832853195) (lf 210015244501054))) (node (node (node (lf 6198790635083801870468) (lf 3326245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 128653061865496) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 1876069)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 130307900137643)) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (lf 170428463366166) (lf 51132995510293) (lf 1144045712428351662)) (node (node (lf 1008894837821472912) (lf 12482723847) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1040447) (lf 139103053766869) (lf 141304224751841))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 139649252048936) (lf 128104447385737) (lf 128104447385737)) (lf 127008023044291) (lf 127558718357668)) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 8389501029)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 11584825526706189451290) (lf 188022797295686) (lf 3080313)) (node (node (lf 93469629776035) (lf 15704342535) (lf 93469629776035) (lf 93469629776035)) (lf 4228358193) (lf 1576312102153994270) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 13624729795) (lf 123710025212113)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 13745439023113) (lf 3506535) (lf 13745439023113) (lf 13745439023113)) (lf 417827) (lf 14966972619) (lf 1957999)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 136903762026649) (lf 141304224653533))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 6912598055) (lf 17046683665) (lf 6912598055) (lf 6912598055)) (lf 125907571876035) (lf 9445746397716005126304)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 15034122324) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 1117020815994978472)) (node (node (lf 119309428072601) (lf 3506545) (lf 119309428072601) (lf 119309428072601)) (lf 103366442524836) (lf 1008921229322158224) (lf 110621361574202983892762670)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 14967070875) (lf 141304358887647))) (node (node (node (lf 368657) (lf 3309863) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 98967321215016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 15302606948) (lf 4228243499) (lf 4228243499)) (lf 5436448837) (lf 129758144315562)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 1531274456545656852) (lf 202317522370640)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 139103322218709) (lf 141304157634784))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466154191170060422) (lf 61029808365639)) (node (node (lf 1677910035) (lf 3162463) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 8389500973)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 14564384967) (lf 141303956054201)) (node (node (lf 29140078338083) (lf 16912449543) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685296) (lf 140202833862875) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1835025) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 141302345490641)) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 1261025489527685128) (lf 3441003) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1482805) (lf 16040845519) (lf 7449960495)) (node (node (lf 6375596059) (lf 1785989) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 136903761928345) (lf 140754468831420))) (node (node (node (lf 1368199) (lf 3244321) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 7969822186296669536392) (lf 3424627) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 1745043) (lf 140203773485263)) (node (node (lf 2214846489) (lf 1105937) (lf 2214846489) (lf 2214846489)) (lf 1135011022027194524) (lf 68725718556749) (lf 140754603065566))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 16913219708) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 8389501035)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858360472) (lf 14832803989) (lf 202317522141232)) (node (node (lf 3422871587) (lf 1785863) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 139103053717709) (lf 3219847))) (node (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 1612349146651181126)) (node (node (lf 5838675991) (lf 3342687) (lf 5838675991) (lf 5838675991)) (node (lf 3288703017) (lf 139653412798566) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 139104127639781)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 123709622509781) (lf 140754200232120)) (node (node (lf 55528357437477) (lf 10200743953) (lf 55528357437477) (lf 55528357437477)) (lf 175925887369248) (lf 123710025162911) (lf 3227913))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 12080783412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033746499) (lf 140202699612367)) (node (node (lf 9961593105864873607174) (lf 3522871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 109963645616186) (lf 96218878664867) (lf 96218878664867)) (lf 1477224663142137864) (lf 131407277777095)) (node (node (lf 87421443301523) (lf 3457381) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318457376912) (lf 139654620758136) (lf 97318457376912) (lf 97318457376912)) (lf 7449731143) (lf 139104127590605)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 136903762043081) (lf 68726792364093))) (node (node (node (lf 1122437) (lf 3408153) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 141302345474257)) (node (node (lf 1187977) (lf 3195205) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 126457259802696) (lf 3288703013) (lf 3288703013)) (lf 128107132035209) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136125460) (lf 5436448841) (lf 8523735087)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 14967087323) (lf 69826438225983))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 15033630744) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412670170696942895236) (lf 6913024035)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 32437539397651) (lf 3375481) (lf 32437539397651) (lf 32437539397651)) (lf 170428463464486) (lf 1794195) (lf 1144045712696983726)) (node (node (lf 123705863938201) (lf 11275395112) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 123709890977997) (lf 141304359002361))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 16644833400) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 3080313)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 139650796044446) (lf 1826911) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 13422960712) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 8265145767599913156766)) (node (node (lf 1302663) (lf 3473723) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 15033909306) (lf 102816082649251) (lf 102816082649251)) (lf 110514274869385) (lf 130857454854310)) (node (node (lf 963857191810515078) (lf 3408231) (lf 963857191810515078) (lf 963857191810515078)) (lf 3557187619) (lf 14966989007) (lf 1067481769849749676)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 123709622493337) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 16644186232) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 9445746397716005191888)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 8560262138234951729288) (lf 1117020816129425576)) (node (node (lf 119307280490633) (lf 3441009) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 14832853147) (lf 1720444884026638398))) (node (node (node (lf 7379382255801213173892) (lf 3162407) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 186923151433796) (lf 7449976913)) (node (node (lf 1008894837687255184) (lf 12483354682) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341871) (lf 139103053766861) (lf 141304291885304))) (node (node (node (lf 1679493) (lf 3522863) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 127008023109831) (lf 129757741613220)) (node (node (lf 7822230218758660702340) (lf 3244381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 7315693645)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 11584834533905444192282) (lf 188022797295638) (lf 3080313)) (node (node (lf 1351717) (lf 15704580202) (lf 1351717) (lf 1351717)) (lf 4228358177) (lf 1576329145188204574) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 141302345490653)) (node (node (lf 1695903) (lf 3375425) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125705) (lf 130857387475110)) (node (node (lf 18143619751945) (lf 3539303) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 16040714443) (lf 7449960551)) (node (node (lf 6375612447) (lf 14362001413) (lf 6375612447) (lf 6375612447)) (lf 4094074925) (lf 136904298930377) (lf 141304224653501))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 17046839422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 1486230763086635074) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 3539313) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 1761493) (lf 140203773485287)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913260) (lf 14698504347) (lf 141304358887615))) (node (node (node (lf 630801) (lf 3326247) (lf 630801) (lf 630801)) (node (lf 1333088032240467976) (lf 102265856147496) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 56630687899719) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 15436824678) (lf 7449468971) (lf 7449468971)) (lf 6241787981) (lf 130857655943338)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 14564368581) (lf 202317522370608)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 69823216705583) (lf 123709890928797) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 14631206964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 47830433718291) (lf 3211615) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719401) (lf 128658296356966) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 68726792429645)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 122610110881991) (lf 136904835801273)) (node (node (lf 55528357404707) (lf 16912539772) (lf 55528357404707) (lf 55528357404707)) (lf 175926021685280) (lf 123710025195679) (lf 3383707)))) (node (node (node (node (lf 73733) (lf 3227925) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 1835153) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530236715075) (lf 123710025113761)) (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 136904835915977)) (node (node (lf 1261025489527668744) (lf 3457387) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33538661834789) (lf 8781650092566125297862) (lf 8523735143)) (node (node (lf 4228112407) (lf 1835013) (lf 4228112407) (lf 4228112407)) (lf 8389107741) (lf 9150593986187843240136) (lf 140754468700348))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 109961363914776) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 6778806339)) (node (node (lf 1220755) (lf 3539273) (lf 1220755) (lf 1220755)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576584) (lf 3473779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276263) (lf 1794263) (lf 140203773485231)) (node (node (lf 2214830105) (lf 1187975) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 68725718556701) (lf 140754603065534))) (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 14631108648) (lf 128104447402149) (lf 128104447402149)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 17047437438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315628109) (lf 7315742797)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 14295802005) (lf 202317387923504)) (node (node (lf 6644097059) (lf 1785991) (lf 6644097059) (lf 6644097059)) (lf 140200551866543) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 647175) (lf 3408183) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 128654940913716) (lf 58827831861283) (lf 58827831861283)) (lf 44535120437257) (lf 1612349146651181094)) (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288703017) (lf 136355146301546) (lf 3288703017) (lf 3288703017)) (lf 7449747535) (lf 130307900350669)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 55528894308389) (lf 10201735192) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 140202833862863) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6446b4cfb8ece035467cccf912a1258e4b18cf9980a154267bc39b0f1933d606a832699e7195c58c890499e31b74677c78919db302c4ad4ceb8856195c5fd854e8f5f0f1c3d748c192aa23021dcc41109c611221dbc3b900e20eda674c78d19cf2564672c7f712ce2c92671c4ed09d219a2670cb81098d337e277844299bb2b842c18ac699b7336c5518583153d336e2c3859715893366277844899af19b44d24cd58086047a5abc5d116ad334e233868c99a325e44b987430e82026a667c21b067133362dd879e9997179c6544c119822154a45dc9331175332636c8668998f089c34b4cc5917a331465dccbb1325331629c899a9987113434b4cc1887e159a65fc227068d32f616883fa99771dac61a8cb997e6252265bc2c100ed32d61e687aa9967089c3474cb186aa1df2657c3550ef532b63fb88df0ad9310e3c48c3397ca256260fc71f181d22f64d78c33193625fc45e8987183e008c010835713060c2c19488730fda216c6214c33935e22f44c3899f0f9a1f2c4d989b7079a30ca655c969120132a61e687ac994b2edc2b648e3929a238a627c96911bd307e654877c917b326c4bf8355195a313c6558023003e0f3465289830606096c42c88bd0fee263c4b3869f183e269a656c9b71742267a655cc9b12fe0d543bf8ca98b36267a653cba91201329635386a11346269c6438c8d183d328e29584f4969f2d3c4764ca18c86327e22b867c993b008c0108c678616301a47ac4fd18cd20564aa88f48fd7021c3f588148fc720443f188f90bd9326e07e8c4e99330e441b448bd804a007c42c88610fee1fcc4b388bd0f5a15ac2414c97934e321c4d14c9586160ca2627cc4f132d324e1d587a09923056c1c048638fea218a647c7310f5121764a6885c991b2f944804c8b99061e32644cbfd1749321e012802317a5321621f866899072c5c43a4c81962e235a63fc71f18fb18ec33e4c7b8c761a0263ccc35132531de31d871f0cfd31d6630885a98e7182c638c7410f7931be234868c98db0bb404d4c6b889a19f2634cc651131319e27f87a898cb25744394c63979a1ea2630c95d1205317e4a88c5d91fe20b25dacbb50f55316e2fd87c098b311a42bd4c5790fa25a444b4c558fde252a629c3e905d20dfa418c955106131464a5894d1135313e29f899a989b226c625c7ef12961da2624c6ab17e1311e0db83e8988b1eb428487aa9067255c4194c438046007c620c30304b530fe3768ba2987b1dac5f387ac987715b428387a898731c943d44c3787560dea619c02300420e6c196887110e630cc43a485f90be0fd43f8889c986b0094010855298671fdc3f687ef12ce22644af87ab07ea1d443c54c31929e2dcc33f4c2f87161e32616c87704ae30ae3f8885e92731d8c4388969127130a63848076984f179c3d44c259292308e4ae895a98432f944384c1f8e3e1eaa60ec5870ef1306e59b887098331fb44874bcf979e217a60bcb2d10f9305638a868e98272ebc192487b8fea21ea608cc0b11a9303e3fb8c0d92ce1eaa605c7ed181325243b54c078eda25244ae8873065130163f988da98072404600c7f717ff24e43b14bfd8aa62fee483893311b12fe646d8bf791fe21e25fac8b717e7257446a4bf186a61dfa5f7cb6b10ed2fb638f8beb8ede2fa63d58be7928e2f964b4896697c7120c5f0c44d0d252f7e37689a297bb19f45edcba9128d2f665bf876c97af252c5eac94d125d2f4e31d865a97a322ec5e7c933129d2f36596896690a725144294bcb86ce22263fb88889793008c0108328978f10fc2594bb9810e2ee44064bc58d321de25e1c7f311792f064a7876e977f1bf43ce4bbd8b221de25ddc45b0ada142433e4bb98fba20cc0a44bb791c62ed64a6896c9767203c458c94511612ec622b8482975f1db45becb7d10e52eb641b886b924e21aa5d5c30d07220c925d4c96912192e9e2778076974b10ac32d4ba38c7619625d0c7cb0b361df25c0c4e517012e7e185896712da1fdc3f78871112e220419383f702260d225cec2cb05012e6e336866b09e2110a5c5c51b17152e663a1851b01352e5e14a86d6972b18f436d86c0972708ec35086929723031c0f7833a971f18f437186be971b256448cc96912312e2e178809a9713089c0f64b87851e0e025c2c71715c52e0e33f8253121a25a442c4b8189ce1e6a5bfc90316fb25744a44b7b820604045b84b79948e035453c4b77868e19fc5bac88316e724cc4894b71846608d45b7cb1d000d2db60f7866e96d71fc44834b6981fa0d225b3c42b0a9d2d96118834696bb2d7446f4b6389e61b425b0c7ed10e60c9a5afc7dd019e1f6c0034b5d8fee234a5adc66f0cd21a9c10f4b3f800e080459f4b598a8e151400d4b578b9e01da5aac3af164d2d4e36986d7058a139c03b4b5185da07b25a7c95710752d364068b4b80c61f744004b498e2e19fa5a3c7d7000d2d1626286d49687033c06b8b41800e2cfe03187d7167b25543ff4b3b8eda0d1c59cc947166f25a443e4b358f8e1ef2599c7c70f7d2cc62b68b2f91be2cb63fb8b2b928e1d9a594c8c112aa232a593c7050e0601da592c3d50f552c8e3768b2187361e2a58fc42b15452c7604387db12ae203258dc80d010d2c663c48b178fde257a58ac93912d2251a589c4110da12c4611d8692961f012c13b4b0d841a0ce2585c21b0cd9) (q (ReplayFast.packedGroup 6 0x1ef26bbc63d085632226bacbd91749240e31e876712921fb44818d738db619626b8c3530ef51ffe03184b711821ffa6b7c763162b2c543b64d6d8b921e7a6b3cd6701b628ac6b4c63d0cb1359e36d8a2a849b28ac36d824c9a2f1544509424d849a28bc06d8d169a632ebc1964d17945618f468acbd90cb12ffe684842b17f9093651586db018e036c515863d049a287a44fc97107ee1fd63fa889e97c7259c3fb89010cb11f66394867c8aff257c3f789050cb109362cb858d141e284c2158bfd0cb9036e515863d03de036c3f68827121e1f64517824d1a2e280c0ff8a070672031c6b38a1717c615fc4ff4be38b36287a59ec7f717fd15fe07e8d6e849b1f6451780db0fda22dc43f87771a2a281c1a98355140627fc59e8a0b07820c4c1a4834701fa089c1268231142e289c2c3857f17c6283a59ec7d9145e036c3f6887f1a2a281c1aa89ff06a6280c470882703de35a450b80fd1ade031c19d8d6d08362cf46984d6f8236010c6a64d6d94561b6c31e8383075628cc32b8d6b962e353a6b4c7d9145e359e2c18a1e9a2b1ddc3ba81ef0156029c0ff8a0306ae09d44ff822706160d2c1a380fd077e0f3450b8a371a2a1f026b2c0fd13fd358607e8d5186260d226a3c2310cfd347612587569a2f02ac053827104f6089c3508b49144d302e3c88b17962e24123eccc0b01b5094622b868081b728ac49d895b01b6280c68e87d904a20d741c181ff140e18f46a881ef1a8d1fce1a3824b07e9094606d8a0304a207fc50381ef0fe627fc416c0e706751fce06d8a0303fe281c0f7833b1a3a28bc68b80db14061db44a887f3105a094406380fd1ac1358e20f844f0905358608d8043141e162c50f47d984a2345c68e8a2f01b6280c0f781ff140e1f644ff876d12a21fcc4168a1f0b16283c0218339018e357e07e811a9abb03f46aac3c106911f66073833884a3347451780db140607fc503890311aa07bc515806512fa284c3728a1f0fb2355419c83350856031c1c18a0f0aa216644ff80ed015e1db44a589510fde1fcc44d882d04a11f6651588d51276256c06d8a0303fa07cc0ff8a071206284c31e81ef00ca25f46ae8a331a8e27fc6af87d9067602fc0764d5f8dca153c2a884251a911f6651581ef11aa240c4ad80db140607f40f981ff140e3474517863d1276284c3728d5d14660eac505876306360e0c6a389ff0eda25443f9882d12961fbc44d8d3904a307cc0fe89bb12f20274212854d000e1f5c3ec87ff00c606fc1284d5d943e284c372863d137625e404e806512fa1b8c32b8d09084a283c2cc89ff1a9215442df80630ffe1f643eb8007015e03b419d8d5b8706353a6a3c1311a8e0cea5ffc31317fd345e68b8a169ab31b643d04d5784621a0268bc9031456345c2be8a1e981b0f346064d178c7a284c50f85811a2d1b9631e86e51aa710b432b425187fa094408f4d1d920634746a94d558aa6031c19c4d539a7228aa6a8ca331a9f1b8c3c54d1d9a3a35365078d4b8b2e287a59ec0ad014e1ddc59e4d49937625e404e80cb01a62d026a3c3ab14163516189876297ab1f1c3cd47dd97aa20a206dc93b03de28ac31e80ab014e1f7451380db145e1a8413d8353140e0c2c3b1457f8b0e15fc507842b1425350e1e68d41868e34fe5da888081b7036c51589031a7134f638a868c9a770f341a64d398c7a34de36d865681b71f7406d8a2a9a6b15c423e811a81a306fc068811881b7036c50f47db92ae1f6a5a6cb4d010d34ce1568d1f854e0fd259ec4ad115311342b840db8ece25443f9882d12961fbc49789470fee237c43e8655144e092448d89030c7a26ec4bc80db0d46283c68484291426163c2be89ff142e03f459e834b061615c4454847b054e1d7a59ec0fd137625e404e81d30ae211ec23e875f0eaa046c08e82a705a205b411b8063167a213a06dc41b03de02b405580a704ea089c06d842b141e16642c084ad13fe285c2268d0781fa15c2454c1d706260c5c10188450fb21f5c432800708061afc406cd070d89200615682a707f9036e50989bb12f2162c2c7857d141e27fc50b841f01fa0d2c0eb8317061615c4003847d0fae046c08e87d9037e206c06d47e781fa0d2a3eeca2b0c7a1b6c38b8249120607bc4dd89790156029c04e8657101a28bc3b38947129625443fb87ef0fe62434497882d0cfe19f43aa8757044e074c20084d508f613ec15382711002281c1018351108a211c42589ff0fb21f743f38d1f0fae1fec4548007009210bc065811a901b106c339880d1a63283c68ec42b115f284c439c58d143d203605680ab014e023404589bf0b0e1aac13a8d1d0959200646a8873137625e404e8767128e252c3fb87ef10fa2434497867f0cfa1d543ab840109aa11ec27d880d0fba1f6c40088a7000e018c2178311019a0c9c0bb8550901b0b344dd809d101a22bc043845d1a5f0f2c0818d2d86160d22695c6c70d82134c25b4d298e5232d2693ca1b1a4b14e45094d2381aa154a596cb2d121934861c283f69a3f26ec4bc809d01ea03e45b84d1d848e006423b4d1b8b92286a68cc30d070a0c9268bca0f0db6342268ac6051435344e3ff80629a23179c31a4d0f87363436676878c96332c644a54d0b81aa1542684c42b0cad341e16b82809a0b2ff432b4d038c6a17d450d4b478fb22d1a680c5f1143533fe22b856c99fb) (ReplayFast.packedGroup 6 0x303631d8dd892cf0ccc33648d584621a0a3fbc3030eb9036e6eb8a331c66036c5138d5b015a02a403280690b76284c2f287f70c6e166c2cb89ff141e115c48989670cfa191432388d512ba23846834b5981aa258a46ac8d512b6153c2a88789084e1bd46a449678e2a1c7c3de8a369227244c499890591ca341a3fbce3301b6289c2b480ad014e26fc04685bb0c461f2c51b8967141e2d64511863b0dda1fdc3c4844d12be12ac4a6841b120a195a5acc6a5096612c421a847692cf036c5138a370e3e38cc50d85bb08ae1fdc511896712d2234c4ac854f0f12106c36c86690b5a37124b3c8df121a259c2b88683068a1eaa06dca1f181a286c05680a712fa01a42dd85c90b8a28cc50980db141e165c25884b308c6106c2248c8116b1235e4a688d70a9d036e7198d5b01b6286c67e8a370b9228cc2e28a13181a15a44df808d0b7611e471e871510e6288c71c8b5992fa26fc3c486d90cd62d646e848738dda21ca640cc810a9d38fe4a688d69c7b1a342a2847099fb1f2c1264c0d943616ec34c869f1446283c71b8a330dda287c2e28a1310e710ac3f7ccfd0a9d1fb63aa87ed1259093639b87bc81b7286c2dd8a2b01b61a6434f8a23141e18f436d824d0b9a33ac509424d8db618f45198a1b0b761e244af894d120a195c2158d2481b7036c3bc8a1b049a284c2bfc5c5143d09365158e3714661b7403480650b76152c2f287890f96256451b89690e32303206dc87300ca01a471b87ef0c4617942b08a331456019c2dd8711049a1b7433485e11446282c06d863d0afe30ba3f7ce371456356c03380690ef61c4412687bd143628cc6ad806700ca25f44df80691c7a284c2f285970fde288c334866b08862d6400c840f043e097434947ef9ace2fec3f74e3d8b7615843348a231bbe2c5c6b34e3b929a2412126c06900ce38dc3888e3301160194046874b0d1a38ec2f28561049938ee7198569137e02342cb8471081e0936334824c9c7325644b48c0c849b09345114e37943638d62e48a1e96b308545ac48738d3221cc5114e33943614fc50b4829929a20a270fce1f12dd38c61e68e2a9c5f0d643bf4e2d86060fea715c30b1c4633da3fbc6ed0fee31fa45cc94d117138a638a8cb49c4f190c3948d469c4b0cec5034e2392be38864408348910f22844434e1f96e619f270ec39b064d386e31d86ed1a11386638a86d29c2f10ac2aa4e158e3e252e3b3894b129a25b465a4e13877e1eaa708c3bf07f5383e33e8717145538362b6867d1c172dcc4724e0997ce1ea2703cc7f1b361eb2702c23b0d1d380e38a87aa9c031a643474dff9bea289a5e3c0ad014e2f1a498c933126137f63e686369bf71d9c65cccb90a9d2fde10d869d0cd9236e46d8bf7064d37e622b8c7c9acf1cdc6b34df78db635a26fac71f08ae37ce65287a89be303f46bd83cd1bdf364c1a44ded802a00642a44deb966e234a6f4c30d064d379e34e86689bcb0d143414de38ec20d1a6f0c34916f60d1a407c80f010d377607e8d4d88ae15c25eecbdd0ecd2c76003822d1639178650d85e10f6e35343e58ddd145d377e36e87889bbb28cc2dd89bf12fa16b45ac8b9719e228aa6a6c06900ca35326edc4ab141d353629c85e4971b2e3436045e18bc20dec2d78d4c8bc31e6451983830b7617843e58d0d145d376637686568bc31e6403480650bca14e42f04dd78a72286a645cc8b0649375636c866a9ba70e443c64dd199ee281a3f6c7ed12b61e223fbc90d0fee25643c44b198ed21bb458c4dcf975225626e6c96510f60c926e5c7551b93259c6e3c96912553716046808b0db21bb436e8a2314561a643a686d09b87039c0a04dc198661e326dfcc330f5136f638f8c629b771c5c321867c9b730c2c1924db786b6039c1ae4db583fe2e8a655ccab10f936ce2c48cb09b630f343d84daf8d321d326d6c6d90cad2ece22e8bb3010d36ae234869f0b0e12c26d4c769145d369e06a83289b4b08c43b18da38cfe306660c893a9b430f346548d9f868e36764b68881929a22026cdc96d1b3325344884d978ed6251c3fb8967195136561c283689b27239c47f8884962b2c546a24d919a8a0d1c49d895d10fd363e4a3830b18013636470895d1275362e22b842b16bb15b45ae854e9b1335ec4ff4d87818e33e667c876a9b0b0c0c12c4d81989e251a6adc5a7143535360448065018a057a5b3c0a9014e02244df81390186043a483cd81064d22be1d583e28fe30c0c3ab47ef815a02a43e585970c6a283c2dd8b66849b22bc12680db145618f405680a9143e166c2cb858d13fe283c50980d508562e945038901120a241c3fb87ef0fe2237c4af88d90a9e16ec6bd85e70c6a1dd43e683371ab628ca439ca1f10e61dc406d8a2b0c7a193403480670b2e16345078a1308562e9448387f111b2153c38785bb0f3521ce4398a3714561dc406d863d015a02a451986e30cb2240448287f70fde259c4af8a1f0e321ea46a5c7890bce16ec31a48739a9a28ac31e80db1a9628cc3718659120e1fc446c8771015a02a44398a130856153c2dd8d03143d35ce2fa86349a97036c515863d1ae6241c3f888d90ee2193403480670e1e1e6c2dd8a1f0b2e16345078b67142522be6a588ae9b07306c1a44d81989e21c26bbc7190f5122be5078a2b01b635dc4574d7f920235f63fb88df1af703f42b74d798e2a))) (q (q (ReplayFast.packedGroup 6 0xf04118834712e7315c1fa495d83fa2e8a4abc30b1dc1006e4cc801a92ab26544aa494d936a25324a2c9a11289250e4d88942928326e44a0493f935a24fa49ec991127924ee4c4893a9267260449949279352249a47fc9a511fd23ee4c288fa91db263447648e7933a239a04dc97d0135231e4be88c6918725ec4614039804e00e2017c975005d225600e8894844700ac1114051804e0142026c0270099013e013804e808f027c0234045813e0112024c09f0091011e0188046808b00c402240498062012204dc9770135004e009809a8023004404d400f801e026a00dc9db003525564eb801a929b27dc00d494593c6006a4a1c9f3003525064fd801a927f27bc00d493d93a6006a49dc9cb003524ce4e1801a924f27ac00d48ff93ce006a47dc9c7003523b64e7801a91cf277c00d48c7937e006a461c9bd00350246048801a811f023c00d403f807e006a01ec03d003500e601c801a805f00bc00d489592e6006a049c093003500ee01d801a80c722540314007912a001a426c8951099215e44a8856810f23ec04347e591f61f92452c8fb118d210647d8840900b249c40247e9924e1fa23f0c9270fc11f7e4a287de909325144244823928a208a40fc945103d1ff64a287fc9147255c47648a192ae230a433c95710cd211e4ab8846903b255c40e486592aa2192427c955109d205e4a688169123257449d481192ba2042445c95d11150b7e45082de83cb22840f240b9914202e2437c8a1112120be450882e901323fc404484391fe239a206c93308191d8e4a18762903325043b14817927a1d8a409c93f0ec51036452840c9023228c20642df90de0b7a0f2c84303c902e640c80b89013205c05c40879026021a402c811010d018e40480629007200c03147e9900a018a003c7e9000d1f963f280068fc31f8400347df8fbe001a653c63b194d2dee0198b7a96e300d45b847d780461f5a74fc71719413a761ab8e9e9bdf1a6c6f74e9786ae3a5a5ccc03f173104160198104838302840e042078046081a101c023040508260118208840b008c1024237806a08da22ec03708b9117e01b845e88630094218442f804a10ba294c0a50a51011e00f8046808b007c0224049803e012206cc02101b1088e15a822299bf00b466f4cd9805a336229ac0ad0a6911de01f847688e300fc2384475807e11d2239c03f08e5111e016844680a300e40284533815a14ca298c0ad0a6103ae01480ea81df00a407740ed805203b2078c02901e10c1e0558306861302ac18441c9815207220e6c0a90399013601c804c839f02a40e7404f8072013a5cec29f17392e2e01f8b8a821700ec085410d80760432122c03d0489090601e8240821f00ec0874443805a110a182c0ab060908960158224839702a40e54243807a090a123c03d048d11260168448888b00b4222444b805a112a110c02b0441087e015821e9c9300a474e496989c639221dcc02d0771237e353877e90fb03f43b5894712d221f446f8695869a089c45486948faf18ec3228647000e08143eb895510893b863b083150406196276fc18b0bca3b7603a83bc9db711bc34b4ed99b921eaa76bc4c30da13b5623d87549da7130c39c86d09da3130c28f4ecf881e1a4a48fc933123d3b3636e895b92b61daa765c5e70c613b261ed87aa9d8f012c0a04be1844e2f82762c15906f53b0e1928875929a21d2760c2190cd5246e4ae891a92b7256c4a44ebf964e1e7275ec28d06f1202e40580869d770ae414c4eb989c619ba75bc2dd05b60d1a75ac175064d1f8e3f18086900f018c47d88069d671d5c758cc4b125d3abe36e878a9d5b0c2c07e834b1b2615ca755c3831ced39d673a87549d53089c079834a8fb71f6c0034ea7859e0b341a34ea587060de2453c957114d3a8e355877a9d431b6c55d4e9f8d561e062ce87809d3b02f40bd80f0844707a41114e9b83d60de274ccdc90ead3a5e025859d027d3a5607e8a409d272edc6bd4e9198661e2a4adc95d12b61e2a747c7370f893a3638a87c49d171a4c113834a9d1308cc323867e9d0f14bc3184e858e521ea2741c29506f13a0636e8aba9cff19643ab867f03de0bd411382709cfb1a9c3bd4e7b87061e2a73cc6ed0f15371e3768e76921b371c4864e778eae39d63c58c23125939ce21e86689ce30e041bc817d16a51c3636c875e8e171c2c03a870c915b25544564911929a244433f4e6f86260f541b44e6d80e601c43874def88ce1a4a1f3cdef1a0d0f961f3809507c939ae1ee8e698bd61eb2733cdcb1649387e3b08e1f0f5539963418bb5976a2442731ca6115d62a3c730c303078e0fd272fc5df0bba01da72ec5d90bb601da72dc4fb0ad9396603980750769395e19c8335030e03b272ac38b15292e6e5cd802d0cd933ae31d8cea9ca70c4c728c3c1068d24ee49d87629b47083c3354d458462368c6a24e3d846238f433e4c6d807a31b2725c9df013536d60ff8e4b1b69393e2dc84190991393631d863d15ed36366a28d8d1af5306622b8763183219f2405c9551015392e5f783249c9310442644ca78cfa329c32b4e478ec636342b64e458a722b7271bce371466036c51185bb0dda28cc6778a2e9c871f543de492392aa248a720c30d064938f65ba83469bb707bc19a40db9c6e036a6ecc6e30f11374636c87889b8b0c0c3af4cfd815a029c22684571bb5) (ReplayFast.packedGroup 6 0x417e3fe88029f3307bc7cc505d9626110a82dc44f0ad9416680f81c0a0af25ac6118bca9fab06747ea5055906e21b45a286d5097e41340f7832b019e052440b80811fcb078c7f2505390ea0c9a828c16b0b81403e2ce89bc8337201c4368391061a066a731ca61143a2784186835f078e0e14731889b1132225c43a888b17ca0e34720836906ce1eb416bcc450f5607c40ce82d716361c64807504f984621fa826c66b0cde1a942214c839906374a7f7c8071fae21b47f7504399060c9a0cdcbab0336410a820c6f50dda41045a5504b85fe1bd43ab50498042008c195504781461d72822c27d0e2a1c9c141886d100e1b4c514504386da07c4141504193461a644d3503f8d321dfa81ec44d0ad931be34f8c6e939716744e544098812117a81dc7f520730f1c7c450378a1a14ca81ac66f206725f436a503192fa19aa817c193069140b64328282a0572bfc31e8af0a05314e456950278a4e1b7c3aa502584fa0d9a811c3831ab1330e1138cc2a043010c241501f900a20fa80ec17b017a03aa80dc88b1131406629c8a5e967308c43b48b391e293ad61868eb4a02f1a6c6374bb9861a0c9c1b48367019e06745dc50158dfa1e8275ac38f1d69404e26f8b4aa0232c6c807c8670505403637e866ea01709f4369500987261e2c1528366a00f3fe47374f2d8e4e3cb2802c8f50a0e12124aec6f912b93cde1898f36a00714dc53a4b3b84622cea800c427090d3ffe503800f0026004449d4ffd8e3e2ae27fdc7e9106e0d247fcc199016e05227fbc2cf04b13fd60cf81950239066e0cd8fd697970c341c88dd30f16137c5e585c102d605d41b4832710ea22322e0c5c10fd223c27f9c175175f2ebc1934ff1802223ea7f7c08105053fb600889429b0722f46c18bc897970c345e54feb962e1e2a7f4c0b10add3f9e3948af89fcb1aec1414fe38042007c64d811a9fc314e45084fdf890e28327eec87918ba046a7edc1f116813f6605b856e9faf0c341c683270fd202cc41b81489f9f0c341c88fd5188a25b44b588751846222c7bf838d1ba60da42de8fcf1062344a7eac30d0722201440588371faa374c3c585bd0b7e344c5e5c38d054a2f2c4384fd5861a257c4ac887511123f3c1b44fd38d7a0a0a7e8c0d706553f3e1868f7f064e3f3606781489f97033c2a84fc996e6204a61dc5e918753f1e283856c994b17a46528c8e9f8b14e45394fc38c7a29fa7e0c71f14f93efe38c8a7e9f7b034c08f4fbb8fea3cea7dcc79f0f3a1c245ab4fb7885637ea7dac0b106913ece320863f0fb53ec629c8ab49f5f154426d85529f5b1c645724fab92da38fc2a9841b0cd93ea6797846d17353e9e0f582969f4b14fc5674fa38a8a2e6a7c5c59d1f153e8618189c29f3f236c2a84f9d813e028c12d4405880a22427cdc14306d11086210854e90473154446410586923adc41181049f33106c3374f978ade285a7cac42b0cbd3e4e2c38f24975b05245d682829f2314fc56349ad934a1bf438c89ac9f1f1c645774f8d8c7a2b2a7c5c6a50ef13e261c28f3a9f0f16747924f858c92205a7c1cc69064d3e0614586d29eff0c341c78f7d81ae0c9a7bdc013001e00f27bcc04304b13dde36084d30d8d3d36336866903ce3d327bac83310ce0a0c1b680b302913dce380866e9ee3010c2434f6f98c23db60ff865e9ed73d7c57d4f698e3e2bea5dcc2d717713d8e7b183689ecf1cbc3d54f658e322c927b1c86f12e13d8638f8ae2871b0c341c64f5f8e3e2c927aecc1b138d3d6e0f4866e9eb328944f48b4c9eaf33944a34f558e522c927a9c1ef1a313d463b38ada9e9f19b43348f4d8586087a7a5cf3b14d10e361c681fb0649338637e8ce11cbe1e6a670c7090f3a0b0415b866f0da61b5421c851719c13d264608d129e8f154c1948f4588363d0e0f7866c8fe70c3465483d5070a25b44b8887511021fd43f98e409e8300640f38b9a9e7f1fd44b84f3d8c86115c7064f3b86060fd279cc6990d4a2a9a79bc3d506913cd622b8aa09e6725ac3d44f318a3611c2797c6990d193cb617c875c9e570f641eb8b4c9e5318f444848218fc22082793c31311653c9634f87789e4718ec31e8a930e6e2a52725ca1b1c9525de18189769e4318ec31e8ab90e6e2aea78fc63b0c7a2b5c39b8ad89e3b0c3444848239046203a459c89112d5140601b850108be001c4594f1b92d63bc278cc42d0a9d3c5e3ef88c4903b207406c49c7870a271a78ac313068d3c4e287851909613c461e0838b07e93c3e14a8e709e1b2a541e083689e1715bc07e8a4c836306c40af4f098086096a783c4410cdd3c1617582ef03d93c0e11f86969e03146423b4efb9df62c0c3718af49dff2c0c57e8efd8e2e1afa77dcb031de62bd277cce4d0dc6195a77bc38b1a9d3bd649f88ff1de718f432b4ef187aa1eb2777ca9306260f541b34eed8a3a1d34775c0950c213ba6049808f0c213b9e21d84aa9dcb06d40874b85970a2b92028c0a700a13b8e36e86ed15dd3b8607e8a4493f72a343c5839114ed27de6e9878913e71bb453d49ef87221bb44eb89eb99061e2a4f3c07302b9278e01f803d0d2d277e31d889093b71b444da871292fb07a44be49d783fe2eaa4e9c339066e0b0411049cf8b22272e34f877e938f0c340ff832493870f041fa49bf8b2226f6352877e936b1b4415c86d692fb0ad410f49778626)) (q (ReplayFast.packedGroup 6 0x141476a80370f563f5c0d1863b0dda411c3aa880b11963f7c32b8b6b12c21e2426b85289fbf141426a85289a3b1c7c31d86ed12da25ac4b78e3b1b32308c4988ba30cae321c63b8d1d0f121e2c82382ad03a6136c0bb880710962c841014ed58e3e18ec3768fdf0f5225b44b78e3b12623b5432b4fdf88ae3f7c50a90318a7e28627efc71f0dda40c43ab8fdf190e24045b58be512c21eac1f6878aa06300dc38f863b0dda24bc496892b1c76308c5f28ba30cae321c3c4878b0f560ab421481771fae40665a58f629fbf00dc38f863b0dda1d543ab852708f6195c4808b6b17ca25843d587890f163f5c7b1817705522d2a7ebc71f0dda0b641678c771fab24343ab4fcf8e821f127e6c1ad02153d8e2828e5d83462c6a710c34905b20d2a6f9c44f0ae103260648311064d2d263218b489b070044009803a981f00a401685668fe7172450d87f2933b029404f8fde8fe7267472e438f8baa171456e42d785ae00041ea89c514020e4418687f3181e29a46c187ad07ae1eac62287150e321c7c5338a651be6257c4ac887511120d9c1b4819d071d37ce1c8878b0db21bb453186d30d3240c26c1c54b130628041c8830d12da25ac43a8c231116374c3c5907b06ce0da42de85bf0db21bb436e827d14be1fa44038a6320aa299a607c7f3138a28041c8830d187a303c4af895910ea22245f2836706d20f5c3d58c45033a1c641c7cb1b1066219c1c6832b071e3f32607c9c5130628041c8830d1ba641ec2de85bf1696312c446896d06d20f5c622819d16352f2e06a8bae91f32df419347f3a032296a1c6c1d505420a0a0ecc72508a637ca0cdc1d904090216597856e80030b5c0cd87f307aa000203fcc0f12b1000682b8bcb1b060e44186807f071a2f2c6c1800110e20212000cdd30b7e41ec2de880710da0e443c586dd061a22245f28fd506ce0f5c0008282810b2f2c6e985bf20f6360c2de87e911f20e4403f830d1c423f5c7b185ed06d200dc019888d11c615c203fc08300fe02147e74bcb9b06415c5e54d838eca0c346c1505793de0e445109057144a1a6481c889b113221d46118bab0f1637560f78dd4a0af1c7c76c904697970e44186905717960e364af895910ea22044448be517560e341b3836907ae1eac0f8819d0e320a0c436808700660d2282bd05718893f7606787de8d7322344b686b8917b008400f88bd17923f744bf4fef8dda1d7a0cdc2d71fde0f540cd8a2d13e226bc56d90ad12b23f5429c8abca15b066c51689f1135e0e441868dd30f162f2c37985bf1faa21c47b18e21833a06841b48e2111193d8e1c8830d1f9e3f5c7b183d69fab0e44186888917ca0da41eb8c451fa92d7e7c2864b16bd41263768754a08b19243ed419b87220c343b48949129e251c6118c65111624c45f28dd30f1641ec824832507ae3ad436c86f30dba07c40cd8367208a1eaa0cdceb5061a0e4482487a7208e066a35cc3670d721eaa7f7c2d707220c341ea87ad12da25ac43a8c551846222c6e9878b20f60d9c1b486f30dba05ac186839120922eac3b481f1145a3fba7a5c86f12c90b5e830835f1e960b5c53587cd2162179c8568597216a297a85bcc05103142b62f387cd06be42b452f50b1861a0f1c1c287ad12da21d4858859b0b1a28e467a8a5aa1630e141e3830d0f5a25ac445836906ce25c43fa896d10ea27141938e4107ee0fd406381670166075415081bb03220bec7ba8a5b01aa205c0e087d71072213c11b8da09eeb1f342ea85670c7218cc28784e90ef2127429842d79e960c3483087f31eea27d451883c7070a0b5a7bac5e7061a0d7c3e690b10b3616342c18597216a3dd45588a43070a40e46348cf4a16b17243cd879f1cb20b141da817d030616e431a850b0a6142c63e685e706be42b48588c652167226481c50b18f9a420c1e38f89178a225c857cc1f15ad3dd618685eb0bd2277450c83c7070a3e2444d8899112e21d44458be51c820c9c1c6836907ae1eac0f8816716361c647ba50ad8b9218cc3cd879f030642ae16283b4a1533ecc60050a78b9226726fbc1ff1bed42965fc8552a0231ea46bb871f15ed3d2e1868f4b14d628044e28a69078e0e145e687ad07ae1eac62287150e32299c8088a630dfa1b4c13e90a386ce208c3b45011870a0c343b4894918ca222c68c836706d207e4100819d202142864658528a13f34e46468d7685af0b5c7c4509d86c21eaa823c0a5208d0f5e1eb909b8e4e1eaa614c707185142662158d38a12f3e740ff8a20a12b11342939091884e12026adcd5b2121424e014802d132a17542b34d5b815202b46ad8638a12302a40568636a11f00dc0198570a11b1c643d5508b8ff2011a844c6431121421e2948fd180c623421c7c30d071e3f4281dc42d0dde3db27a5c30d0fe640ec4f88a2d078e3d2a81dc7692076254a842c4bf0a613d2e7a5838505af226c44c889710ea222c5f2838d1c820da416b8366a107271c56a4f4b870a3d2a830d06114f14206539907f8a7229da83ec3950f1941ee1c990798dea1e2a68ecc770dda34745d14207908e010c78480f50906081c20f87daa0ef0e4c3c548d58e3e1eac4b68d9911a941d634c866aa0e71bbc3af507194ea41be29f8a76a0db08c478a422b8c8e08ac33f506b8d363212834c28306cd419e352843f0cd9419656090638a722b7a830ce6315d5) (ReplayFast.packedGroup 6 0xd240798029133226040138d530c5604dc1ad82490c46040c4a987f517ca253c45d893112922fcc2cc899122ca465417d902322ad46568ae897b12ea007458d880b0ff220e402281c107ee0e5c800cb4b22be40026a9cc0f132a00340058009128615a44cc8981061625ec4ba8029004e00742a4919513720f343b58949128e254c6308bf317ca2cdc3fa834922ba03cc0808103027206ec1fb83fb07060e6c1cb8ea7129a17243d086d922ca2c6c5a5915f21a2354c4d65195863a01b4035800d001600242fa9197077e0f043e087c511da1f241de837b06f205648ca51979332260418e806d00d600a4013800d001600248cb87c90ed625341de894712a60e6c59b87f507ee44ec0dd8138a32f26644c0830b0052009c006800b00121dac4a38953166e1fd41a480f3027206ec1fb8383073635b44a64d21878234828cac2eb01361cf414c513b8ad20c2c006800b001203cc08781ad069206cc1e0837b11d923c63f488f10b85303e4cc8981001a002c004858f2276303a880c029004e002409e8141034e043a849c6a10efd26664d091010b760024006800b0616424c4a19195129a46344aa8537133203f41cd897b12ea00743b58949128e319459b8c4f01920c941a48e210696074c60785711af6162c7b189911be61f6a8cac009001a002c8498943134244042dd830b232a0e0c3cf87a10f921b644dc83cd0ed2253c4a3893117ca2cdc8ab834922ee03f44bd897522894656185897b12ea0034005801d00122f2c4aa8c0f0a6e162c4cc876b132203f44a4894718ca2cdc62780c9064a0d24710834b0ae237cc6bd81d323271f6c7b151018012002c00690931286440467d8994a31b0e6c5e5514fa29e006a881c1b10136429e1758380a1272684185800d001600248c6899901fa440c3e6909301aa429c48388db064e34d42f385bb10f224f462e8597023206ec31950a7a206429c8c75103a31a266407e830b001a002c004894d0736440c2c68597132a264469ac0d521ce0c9c4388879189e317469a51038012002c006894d07360c2c8c985bb2206236e06a88db1a15464e1cd918d133203f4185802d0052159c4ca80d5120e0c9c2f3887110f22cdc62e834902320f340dd89b90f9618ca8c8c77d0ef21a9c1ac518f801a002c0048383073625343e6879ea31b00340058009229d462e1cd830b01aa0c9c43a895f19ed46263768792a30f1c645ca518584821a3a8c1c2410d2d46060fd8b4a8e5b1cb4405517f91ea14a28bec5130d2d45ee1ee834903421eb28bcc3a120f145de1ee80f9069136063b58d810ae14406006800b00124402449c7e9112545d631d8e46a2e718f432189a5178a26a2849c00d001600244aa858d212545c62de8788a2df0b4c405516d880612da8b5c67d0d0619145bd51698706256a618c23118621da25bbc23116ed459e5ba8f149b4b1c5c3218da4a2cb1c942f487b0a2c70fec0b783f49aa73ecc6a951618f921ef28afc4d509ae153a8aed15b07ee05c40b68550a2b705dc0b98550a047408c1fa5159801a002c004863d0c7624fc39b89a8a2af0bec75b8756a2ab0f7458d41d98bd207628a9c5f50f8145461c5878aa29f14fc473510b805a00ac885514d855e2d328a5c3db22933adc3d5514785261b4a8a2cca9188a1f8a8a1c3cd068d193e611864f0f1145063298552a27f1534194464f97e62244327854ea27b1dac4a1513b8b8a239a89cc22d163544de3d68c45177144d662683f6a26722cc59251318c7e19045a3512f84ee09ec1708304a14b07fc852512d860608c47ea867ea25724c43ab50a588564294194512986ae1df2893c303224b08c412951238e3e39da890c63f0c822d0288fc6350ee218c24f5c9eb064d447640c88431a0d241e06a89071af5446e0ff83032172226c1fa5119895e40dc25951178dfa413288ac68f0d2e444e34f8470a2233f2c10081f901ae443e21684251681443618188faa2171b6437691098cde2692883cc0112b144160d783e2a2072554880c53911cd43fe0e781c90c3606a43e050fd8df20e743c94d69840235a287dc7010dfe01da87cc2310c8a0d2c08087dea1ef0d540738336a1eb0e0c19d50f38ae2382c34043f1846203f422b80431a0e23944748c2b105e221c12c811d07e20d32878c45908b62dba877c3b1076601da5d3c79d0f360ec41d98ba6996f1e743cd866b031632da875c3ad075e43aa876c8870ec543ae72f807709e21e6a874c38106f2438616090e0a1cf0354872c8db0aa5438e2078476a1c305f41de50df86922d865b0887ea1bb0f0454d50db86f60adc1c050d992be2c8a86bc30b073636d286aca6d21a70e2c4bb50d19d621d52867c2d303b60a02866c37b06fe0ba475d50cb843619aa864c3cd0616388c59050c78c7a1c6432b90c58fe2430e630892ca18318f46018df6a17f0e7c0df83fca17b0d2471083cb101542ee3c58789073e0e7426b9086a17338ec43a90b58cb242c63b08324a15b1ebc6e487f09eeb17543cd879f058a3dd403b84ed20af18bc31c81ab03913dd60c181871ee941566018656a033287c008800f12892cfe0fc8b3e9fbf0e8437c878a9dab190418788909a3b1bb431d871f1a3a1eac76a867d121e3664611892f0f160fb43ab4ed58e3e34743d5863b1daa24bc6cc8c77067e205a7ebc03720313b5638f8d1d0f52)))) (q (q (q (ReplayFast.packedGroup 6 0xce419d898d0ede0e0c1898949128e254c5f98b370fea0d241fa83f7060626141a8893301fa044c00d857d0b0226544c8801d13522fdc68f89a4803b009c006800b001226044a1876f12922fcc4d0806d131226c44c6831319ae251c59b8349005200ac19c833b0706254c3fa83f5060626141a8893301fa006c2be899507ee044c2c0899101ea06fc1808f150466003400580091302250c4bd8975003a33e42a984db083a2d0268fc42b0aa53446113834c99af01b44c48029005643d4006800b001226044a1806d13120f0447689b1129a442c4ad498199ae26044d04cd7801a002c004802719ae006c2c189a099af0034005800900da2624014802b06720d4c47d830306aa24cc19d838301fa335c4b9834899af0034005800900da2624014802b06720d4c47d830306760e0c0138777005a0c4c47689b1129a0fd444c8c230f161bb466b4c0f808621fc441888517e622ec62e88430a9e3dc408e856f0b7614844dcc1bb1a211a5644088e30d2901ae4b680fd11020d32013c02700d6303c1c18009001600340368989062623b44d8894d0f161b64016802b13724422607c06d131200a4015833a93730024005800d00da262418988ed136239e44a649b1805200ac4ccc3ab067501ae4d0895f12ca31543fa8769136226044cc40279342009c1e689b900120034005806b0f922534885800d001600244c089430ed22524611806d131200a40158e7b067501ae01383cd00d626e24c0c3cd13721f2c035402780da2624014800d0016002401580271102221c44d89530ed226044d84b7789be153a013c00d00160024013889b18aa44f41a4806d131200a4006800b001200ac19c8355126603f48a74027869203cc03689890052009c006800b001200ac19d838307ee06ec09c893301fa0024006800b229d266603689890052003400580090056260619c833b06a60e0c79d88fa91ab115c46a406d80da26823fcc3df06f10a161cb8d1f064907960f28397050915261508b4080db0024006800b00da453a17bc1df03eb214c11b409b85261b5a037c2f107d101b64cc898106160034005806f001200ac2b48c0f03ea166c880835711f60bdc4dc87cb00da01ac2a487bd013645648b989a5222e24fa2a4c00d001215a417b89b9181e17d42a4406b80d600340058009077e0f043e087bf11da17fc30085f5220506c614983df0701026e2cd87cb00de1ef43e0871505e22ddc4d487411e4a026c29881c51bf901b60fa82f713721f2c18e806d00d600340058009129a0ef43fc806b001a002c00483bf078223b43e0837b0bea06c23fcc39b03ea0bdc4dc87cb001a002c0048999130215a42cd910106ae23ec607830b0052009c3fc83f7037604e40798ee51c5633362dd86328ff30e6c006806f0056226c44c887518460c9459081ff0db241344d242f785ee00340058009133226040fa85690b3644041ab88fb181e2654185831d00da01ac1e687f9129a0ef44d687ab1aa633341a34d5390fe2204611889b16421d443114ccd801a002c0048999130215a4880835711f608c44d4822712f625d41e689ad188a39ac58d87ab0e2a0e6c1858029004e44ec09c81bb07ee226c44c887518463df4590868f0de641024d6c39b079a0c2c4b6897110ea22043fa8325068e092c31147f9801a002c00488e703ea1f341e6800d001600244cc89810ad2166c880835711f60c2c2e4918f0f361b643fc8347046226a45e2911b13491fe63e685c90f361b648c7887f11063194498832503fe26b43f842f7801a002c0048999130207d42b4859b22020d5c47d830b07920bdc11683471102226c311894d11ce17248c783f48c470e6c1fa41f5981e26544cc89810616003400580091286354c2cc89910c4626e43b68949128e254c6328b370fea3df469781f507923a9c1fd81c1107620f43fe8ccc83eb0c2c6078995001a002c0048943133226046a985990eda25246328f7d128e313c4a788bb13220c744bd89750052009c0fa87fb1636114c2b6857109fa03cc0808481090a109c20e804504920d6c09b862b0c4a1fe4192838307361e7c4a647f992f625d400e81fb1fb507d61858c0f132a00340058009128626644c08d530b32188c4dc876d129231947be8947189e253c45d899112f625d400e8ccd0ff21ff440584530ada15c427e81010902109c20e88030fb60e5c0fa83249efb0e647be4ccd8eda25245f9897b001a002c00e800920020e0c1cd8397129a2d2c3e48ccca0031db44a4894f18ca22ec1938325019e25ec4ba801d203e1f6c0f881f5008a400280fc97b003a1074227854f0902120c26b91810089188e4cc89811aa616644c88c0f132a0034005800912860c2c4bd8975079a1dac4a4894712a62fcc59b8c4f0fea0d248ae81030c46465481183f707ea0704753901ea0471dac4a38c4f232a0024005800d1292308c6328be5166e2fcc1e689530fea457418583490206408c4a6897b12ea00741c18397229a2c6c5a58ccd884e33342a751958bd2114c2b6514d8ed6251c5f28b3722930f3418591488c470024005800d181e26544a1876b1292308c632894717ca2cdc5f983cd12a61fd48ae830b0692040c81186231299408e1e6830b12f625d400e839b0f562c8467b8325188a3adc2de914c8c470c7418583cd181e2654006800b0012250c3b58947166e) (ReplayFast.packedGroup 6 0x1a3a597c3bf197d02ae3b48947166e2524632830b015602a40538c13064e07bc06382751d5204e250dc0a9014e02245e3457fa3d2289c50d91f30d3a280c5d38b2f141e26ec04e8979020604043b7894717ca2cdc6278dd70afe416c6b2905d16dd15fe3b7894917e62e9c07980a7015203f44ff8139018e47c42dd857f1a2d41761ed87270f61375e18a8229228535965f28c3885bf0f6c39382f9045a0b7a1a0cb1b137625e408083412151286e3b5894717ca286c71b91f11951286e5978a0f23d2289c5d3876b128e2f946278949184626ec04e89791aca28cc50d91f10f5a1ea40cf871505ba375c36c895b0f1205dc82e8a130b7a465458d839d1695417629d8569011a38d26ebd1f10ad202346bb8a2b1bae19a421c8e3588e21a326ebc06920ba19a250dcd6514662e9c3b5894717ca25246118bf3137602744bc85bb0f121e341588a1b0f5a1ea40cf82dd0e4a15fc3798b1b1426456c5a54a1b9aca28cc5d3876b128e252461185bb0f121b6450d8c4f0ad6287c2e28a1323de106c3344d658ed6251c5f2808b011202346b286fd145635dc8f88e351c9535965d3876b12922fcc334841b01e602a40538dd71426154c06381391ac92e9e8fa8a13174e1d9c0458089011a25244a38bf31846313c2b791f11c96287c2dd8e370b92153c51991f7883633243c451f58afe47d25d3c08b011202348fb8ba7142547de8f48a2723ee1a745018b2f141e26ec04e808b011225e404687671292253c4a38bf3184624c4627856f0ae242942f591f11c96287c2dd85c91bf628cc213847b0f1a1e24158915b16963cb458d457f8afe286a8fbce3723eb47c40424b2f965e47ce71b8d9723e302b405485e70c62287a5e3c13f028202ec0874b2fa3d2289c05680a70d362f1c25884b31426113420d8b2f23df02b4054856d0bce287c31891ed8b7637ea8f4d1e91b7947ae6278cfea3d31d9c4a38ba917ca287c044808b011a392c05485e7015a18c42e28a130b9228cc2dd85e90bd626ec04e89790ece37ec4a4841b17e6308c67e85510f121e340b984dd05622d2c58d87330d060b643d551e78962438c25951e587560de28f1c6db0d7d478654d8e271529477e00b80eca0370f0418989c320360d9a8eec2950da9475619c8335030e47528edc33523b30e9c1d48076a3af0ce419a866b0cda061c27891d5858a01da8e9c7eb12512d4636482c316a239c28e8c29306f20bc436942cf859e426a8e7c6a117e147363c4878d0de60e5468951cb86a60d5402651c98b4201342564eb386063aca8e3c4f3031601da8e2c17902bd470e59383b30f3d470671d88752162196a8dfc23d0d1d0b463d58c45130a0b4458d51bd9ca22a628ddc0250046197a8dcc00b062a1f7a663c3d5164a0d1c38a8cc6a36f0384074815ea36b27fc0088013001e24ca8bac30b22e946ce185834681df02fc07751b194e229d422b8e0d0e2e29fa8d7d1ab068e0d2411880fd149546b652a8a7d12ee29ba8d5cac920da2a2a8d4c49f19bd469e19c80bf1cad469605580a704ea1ddc138519f8f92467a8d1c30116992e9e29c8e4a801300245d350eb801243aa877c00921dd360e0048d829853002461450fb801243ea75fc0091d7d32de0048cb69eeb00247ba4fb980123ee27bdc0091ef533860048ce09e1f0024787409180120242774c0091dd1023e004808e8077002401d40938012024a01ec009007900fe004803e93c700244f14e5f8012397a738c0091ce1395e0048e5696af00245ab4b5b80122d6a03bc00900ed2d4e0048b52964f00245934b5580122d528d0ce4b233f02b40548d72a22344442a8519d965a3a7a8cdcbd91a71466638b8f3ca32f138c26342bd857a0c128c7c17d02b946065e68b24a2e70ad414b5159801245628a6c17f02bd304e1858c129cbb13f472e5117979a34a2473c009118e1c148a688e7222d453600488c70e0a239c00488c723022c9a88bc009229a250c4a088c7164e023c048917307d21da44a38be5164a445c47651738012231c593917323030ecc3cf87c9128945ce0048715007a00fc4a0871f0d2e249a8acc7150e3e278c493514f866e0cec1a98220a29b00244638b2707661c1437e914f229a0cda8a7c3b306a6088419d914d83121e7c3e6894491cf2d5c47351478e3232d289ec1db046d44ee2f583d10f61445e61b815711cd442e3e4879aa2130e6c3c95103885a109459f510185b2464a852c5710a0a15ba820c0fb0ade065c08c49b98ade26e408c50239cd6202a5a0c1fd03e62d02810c1f9061e0ca280fc0fd023140062cb8f24934b03544d2461f8c3e12aa641cc8317553f6e39d91469bfb1cdc3df4bfd835a057a4d2c42b17fa26926a9c5970ef1335e3e487c0991f0e5c100832c849f047412783fa974b115c215902093630e141868db4935317a464749a583fe42943b08ba493431ca43d54995883e18fc32d49918b1a1f2c3be498d87a22d324c4c73d0c0e1f124c2c195032e1eb24c0c3030ed231441fa497b883a154a4bac303073639da0eec3f500db1e2c016cc23113100ae1888890803b0b6400e402983ba074c192401d859a0fd2006cd930ae1002e18b88908013003400580091302250c00e894d00da2624014802b0676442c8b4402781622d0200ec9a1001a002c00489811286335c013806d131200b4014802b1362)) (q (ReplayFast.packedGroup 6 0x44d28d2c9bb013a0f3416883f6a33f26ec04e83f507920f341e591558fd6450647e85ee9f8f0e7437a895a9c4b03ec2f5856e9c1f1bd43c582a90ead37fe4a38be5129e24c44dd809d12f2018c5a588d1163645fc167875c9a4b14247e34c3b989e2f9461d4b5d937602741e791549427085419d4733879e1ccc3d54069942601a451b87cb1b5101a65098069141e2d743b38a2f0d4a1a7c51191ef144d2d7671980ad014e1d9c51780db0b2e47c425984b1083611345ae406994260224045808d1c9638cc4ff80671466152c23c876710e628bc5118cc900d21e244af8e3f10ba153c685841b140e19b410d81ef140631060218c4080d301a436c86691a3715142214cc981b61dc434c91f11bfd284e71989ff00ce28cc04e89791292253c4a38bf3184630ac62785510a9e342c3c6878901a6106c26e8a0705621b643768063144622ac33781ef0436280c1818f0904b610c408a84010ae123be4b6896b1c7e308c8fb854e8bdb106c664457d873a0fd21a0c4fd0a121d52033c08b0112023403387cd0f9228bc1a08a230bda392a1a0c0670f9a28bc3e48a370152346c05692070bce18c41a08a170b0a27fc3b689530fea251c5f2894917e631842c08a0f0afa284c4dd809d085623bc90683831a46281c1d58a0b078e0f5c62283f7032e1f8a477c42b13fe1b643cb8d1f0cbe031c06a81ef1c490d060458089011a392c69280670f9a28bc3e49207146e1d9c4a987f512922fcc2f485eb11de48341c18e0f02220d02707c0670f9a28bc046808b01121f249038a371c9617b4477920d0152346c05685e70c62288c3b3894717ca48245928a0b07563ffc1c1854b12a231744a48c6517e615a44dd809d12f227fc2d280c901aa348c23c832d1c1e440a756d1411b4d23be03387cd145e02a468d80ad0f92481c2f38631146e17ac2f480890116023472585ed14461b643cb8ead0b3227fc3b38947166e23bc82ecd150ec23cf61e68b6891df019c3e68a2f0152346c05687c9240e179c3188a370bd617a4044808b011a392c2f68a230db21e5c756859913fe1d9c4a489530fea251c59b8bf30f0a07bc79e85530aa210b4212865311dd383e70780d091df2fcc4dd8979079a45745b485c3237223ba79ec0c701aa3892756c54b145e1d9c4a48c6112a61fd45f98569141e16942158d091a3e044432f80c703de38944dd809d12f2033c1918fb324160f3c58d4341879a482a033c0ad0152346c31a808b01120234033834123e5019e0338a2f20ba28dc90780ad0152346c31a85e70dfa28ac5e68d768683019c5178a231656417451b80ad0152346c31a85e70681383e4a88c5d129231945f989bb013a25e4507859913fe03dc06a8d0b0aa60cb48108425220607fc3ed81710ff6012408f4341989e15bc5f289bb013a1ea43d687270e4a067c1a048af86060ff2033d20f0db202b40548d1b0c6a179c6ad85830b1a165c2cd8a17141e27fc79e879f1d5a019c5138cff11ca2dcc457919f144522be22b86fd1c1d019e1c191a500ce288c34c92130ef5019e045808900ce01a4326870f115e37f28d2ca13141e1b640458089011a3ffc06a91a517fe288a8d2c699234a284c046808b01123ffc06a8a1703de0cb46be88709d5b0e0c4ff8a0f1426285c36c808b011202343b08ead14461bf45158643144e1a643bd9213120e3ffa909c32f234b19b42098b9a9d5b284c4ff842b0c7a18ec5158a271bfa1cdc6bf89ff0116022432f81ef1d5a280c7b688af140d3ab60458089011a1a848d2868d115e089c2268ead1ffd3cf66ad858d1426160c50b859b13fe165c507920f0db202b40548d1b0c6a179c044808d146e184c79e8a23085635fc32b87611be13cf651b8a0f142e022c04686fd0e9628ac38c8f3d144e3cbc908c54508e1417668d808b0112023482e520f9a361e6a906cd1b0f41482668d87a10f4e02a468d80ad0bce18c43b389530fea25245f98383241a04442c2858f142e4824509520d9a36288c3b3894918c2254c3fa894717ca2fcc4dd809d12f227fc8ff83f507ee0c0418182d1037e211c5a58539142610b432b8d230cbe190410145ed9a4a481c51b85ed14563e6638c894a8bdb346c51b89bb013a022c044808d0dfa40541c183cd0ed225244a3895317e631945f287f507ea0fdc17d8303032e280c65a85090e3e1fac51388fd0d3a17b486592091f323ffa905c9bb013a0fd41fb915d05f64162904c5e90bd626ec04e87a70e4e0fdc8ae9058a40f28dc1e692069f3303546918f990659481e61e8a369ab30eac6ac52058a7e392a8f9d1f3142d480e15583f4a4031f243cf51ff8db21d443d0838307e947f61858326a3f71d9c5bf865aa3f3056c1bf51f58dc619628f9c5f11c952d9e0458089011a2d9c50f4cf38dda33ca3f7c6dd0fdd47be3e687cb1466347451b51e99b32351a8d0c42b19e5467e2c685971c66284c5078457085615b432b919598c22382854cb670f7941768cf8e4a9d53036c8d04d6586263f2268bc89110fe2da22f0c7150e6e1d5c36e8a2a815715fc51b8d171466287c3b28569143602ac1ad8a030afe28dc05680a9011602240468d5b06061da44a987f51e22282c2f0863116cf17d472545e19c6e17843ca8b67066619aa055c569143615fc51b808b011202341a88fff01560e6c5198d17943e1f246ad4ba7997e) (ReplayFast.packedGroup 6 0x109e1e6863b04622ed433f43d192da238c2b7424f8e32036e76c87f081a70c2c05dc39b1b9a2c82056c95f164102ae20a847280cb019450f40a98e4e1d72045c17107ed01960328d2681130e6c8fe40698bce365a033c7ad033e15ba032c067146601a40458599141e01944a48c23014e2fcc0468088814f0e7c04ec5bf0f19022603289530fea01a40458585142e02ac51b80671466251c61d8be5011204444dd809d12f2029c05487e91696202c41f8b5d038232f43d5406580ca36a2054c39d1292308c83c40a780d20194517808900ce28cc088809d12f220e468981c1073a1dac4ad895305561fd41fe408d8b7a109c2a7408b815628dc0328a2f0afe38ca032c0ab146e0f340324089815628dc1e88065145e034c61e4065815201a42cd80a700ce28cc2a580ab146e036c05686310bce01941aa813f01e61eb44b688e3049e3e5a032c08b011202347ff806506ae280c4d68ca880cb02a40538065028204fc05d80f0849f02a406d80ad00d2166c680863081a702ac51b85eb1c6502ae034811100ce28cc05680a901a61f2c5178e33015616ec2df85bd16ce18c43b38949129e251c4a98c6112622cdc62787f5049e289c3fe856f0ae2429422685e10346065c1fd83031406344434986970d3a359c51145e18f4a019c5198a0b0bde178440a87c5077e286a3fec0d300ce28cc0348e330f9628bc0558b670ece254c3fa8947189e252461185bd0b7e044404e89790ffa1c5469287c5077e040c5058a2b0fd220fc67ec1c107f528ae1ce90789437019c519809d12f220e468981c1073a0fe2505c9bb013a25e44ffc2fb23451ff61278a2701a6019c51980691c661f2c51780a9015616ec0568b670c621664507876712a61fd44a38c4f129e22ec49885bd0b7e1e94088809d12f222ac68988030fd220543fe883f13fe15b4229810300ce28cc4dd809d0382202c17d85e10eae1f143c383bf07f127fe0d0856b0bde149424287f7008922ae37a83010ead093e0698067146601a471987cb145e02a405585bb015a2d9c3188599141e1d9c4a38c4f129e2dcc45d894917e61e944dd897908ae33fc2b881a1049e19f445586470c8a154c24080b109fa001c8a048ab88ae1d9c4a78b73128e313c2b885bd0b7e26ec04e8979083a04047448b471f8e344a127c9bb013a349439191548157034c0348e330f9628bc0338a3313fe106c12780ab1156289a055c5690152029c04580890ed602ac50d8949128e33e46118c4f018e377c09c8a2b01e6043c39b8571002a113434b82630481093e0348e3313fe106c06987cb145e04440338a33013a25e430c8599141e33c4213842b0ece28ac5118949128e254c5f98c23166e313c3fa8551049e289c39b87c5077e45745058a0306060fd41fd839b073a200c3f4881f107e332606c81c1032e3fa2505c08b0112023434e8bf70d1e3ffc11391b293ff034c3e58dfb145d093e06987cb145e01a420d824f1c6622ae3b38947189e25245f980a9014e33f42a88571018e03cc09c424f81a61f2c517806900ce28cc04e89790b0a16643b38a17141e25244a7894708ae109c20e8bf316e6313c2b685710aa20684058824f17762dc4340424f8ece25245f989bb013a25e4323878d1f8e2d1c8ad8d1281a701a40338a330152029c6ad8e330b3616645178a0f01a633c46fd87671456106c2158949128e288c5f98c23189e1544063824f144e115c2b880f3026e3744327c6690cde09ac359424f8116022404687372151034e05680a90b76340a034c0d31b52093c51b8069011602240468ea888631a643bd40d380d202b40548a0b0bce18d406d8067146601a44a48c231416179c05680a90c6a16ec7198bf313fe153c4a38c4f01fa15c4200855101a6356c2b4854b013a25e42d284790f1a1e2426e82b100c6352445583150c9e10c2505c947189e3624719424f93fe38cc0338a33049e28bc3b38947189e389461d894918462fcc2a580691ab615a42d28479015a02a46be85e70c6a16ec50587890f1a289c37982b122b61c7c6ff4a0b8b7638dc3c4854f0d3617b2127c067146638cc0348d5b015a02a406d85970c6a27fc50785e71bea289c04680890a96022c1278a07a33e3ffa127c5e70f4a15a44ff824f1416231e1e38e930f59093e04680890c26022c03285470a8a16d407688c708e2093c19c87770d26209e1f481eb0701093e045808903d20fa41c040699c6627fc0338a330a96022c0448065011a01a42df85bd1c963f5c51787cb146e0fa48cf8a07049e0e0c1c58a0b06f60de40ad80ed067607a42a288c6849f0f3407e89bb013a25e41278c230f161b6437686f514462d2c41390cb14060c0c1fa889b112e22044718c3b069a389489c482799921a94507424f879a03f4413887f113223844b5834d07ea35ec2b890a50f560074180871f049d467e06a839b06162d8479e4fd780ce28cc03485bd0b7e38cc4ff89bb013a25e43b58949128e25444a98be5166e313c62e87f501fa35ec2b890a5233e0e740318d13100623f485e8761237211641278081079217bc1a682db0f55093e04e89bb12f2344c85e8315100e21545a58fd716360d340de824f046d47be294875ea34b1c9c764519f8ed6251c62780fd214a35ec0338a3312b61dac4a987f5128e2f9404e8979233e0aac0318b4b11fa46942f781bd0796))) (q (q (ReplayFast.packedGroup 6 0xd8c36052d1809a12aa967c29100214b362ea910aa59708441d8833aa593190c6b752c783d60a6c04c8f05258b1a5c347869b08e14b0e3a187bea57b190c58a50a3878e428a783d2bd07620ecc78352bd86764af42ae8c290f414b0629b853915854afe1bf81af02bd4af6074833aa5770c2c84452b98d36334a95bc7a1256b0ebc1d68076a5671e7c3cd83af18513c1e03b8c291e0d4ac65cb86d316aa0b1427387129b6f0cd46db833aa55f18f46a786e317194ab63a087c50a321a5a7e7c5ff1f9d480e158920296a3222c737406580ca2d428e3c065238d472e03291caa3ab01948ea51db80ca476a8e4c0652391470e03291c2a3af01948eb400980ca0022875c06521d543be03290ee9b0701946c14c2980ca30a287dc06521f53afe0328ebe996f019465b4f7580ca3dd27dcc0651f7133860328ce09e1f0194787401180ca0042007c065001d004e03280129cbf019472f4e7180ca39c25abc06516ad2e660328b98809b0194026404f80ca013a5c5c065171501de032807696a701945a94b2780ca2c9a5aac06516a945361bf8379035e4532955c20117460ac419252a980ca3dec0078013002200fc34851f58c7a47d2953c17d02bd4a9603290ef0f3a4a8e161833a9fdb01940098feca3431b8c8d052a180ca086c865866d09e2475294fcba9166e355c3b0834aa53b08c4571529b879a0d22275c6330c6e13ac29844938bf6316c3de82f107c648dc0d4857b092618da94cc0650bf6316c3de83e1171615ec2a1810aa3b301948ec5297805a454294ac0650d3e12b4254859d00994a4e3b5902d878240b2948c065164e1b4a947c065075e0eb41b9807716ae12fc2dc4ff180ca004c7f84d7394be35cc530528d8a6e150c076528b87be0de417587c4921708c431d81ff0cb624044858b3710c621ec1a3825307da0c92944c2ef04814a1e03285d30bae01da942c065001e004c47342978daa1b441758296a5070194008800f002623b2940c3c11bc149fe1748296a4fb01942e785d121de3afa93dc06523861e6a2b9c4571d3e382c2b941478a26105426340cd8d421a3a05ccb4b0fb603340a380b8a4f3083c78252778e861f1293ac6dd14fd49ce2158480a4e31a6c347526f82ae0dfa936c28d0da549ae0258bc69043208406c52698e4643c2427c84f1089499e1ce830107e949964a987f51292308c1cf808b0f25498e2938429090149866898803101621244ab9156a4bf1f94425525da19e496e4328d12a05b254c3fa8947166e25244458c2307160c4c617915120f63c541b4836709be05ac36e8d13003a076c816525986ae3b1a92bc96b16490d3e1ea8313069d041e083808ea4ab14c431752539a3a29f2928c27d0d8130ce5928c3322a1493e11d8276a49b02bc5a3524ba2a249266198ef0a48f308c8a852458e52109a921c4c508e149062158ca788ae329a91fc31314dd48f68838788a4772a4452b8b5d152548e654881ff14ad48de0d983e2a46b01c42f252338dda2a42918ca7314fa386c538522f80ca003c6c1522d8c76195a8bac50b09c214ca7e4cfc91b750796185863b22ea1d8c40988912456116c22c887b16e623841e083c9079615bc407808702022dec3ef886d12f207e438b81e5064948ae723876308b611644438de0a45309f436b5227938e31a47c452258c16488e39e87bca4430bc43a4521f94d62ab474e8a50a43b165c35584a893730c2c07e80d516d221fc4428bf318ba210c2a885bb13712d865b08b68a43701940088013001e253290cc4af096213a4224521785c609e290ac7cb0f79484e0258278a3c70bbc7bdc0651ef5081e64d8206998f0c4c663400184920002863c6db218d0b5e3d282d6920f0c2c4834fa98d323ea277cc6b71df135a63738d688e8f01940bd80768e8b1d1404c8746840f00cc10351b98ec246e28d0c63b234100063d280009683008c5a051038046440a878c03721e10b5e18e82d69cc71e947314fa9a02e3ea27acc9a71eb1140631e91e2880f101c28047d98c861f6272ec0a51cb93d8e01b8f629fcb1cdc34b42a5854a3f927d3c2e71f4d02ae28980aaa2e707a48b94fcd81823f32907c0650022003c009892699a7334c906c065001e004c00889e298db01946364f7b80223dea905c82f11b919c60f7841b0ce148263218c30a40f0c4c84451fd87aa3c528fbc015042a395a8f9c39b1b7147c620d854ea3a73b3c22151a3882614dc22151419f2e1e8289cc71721a1435e2ba8778a153162483cc3550efd3f5e4be83788833106426340eb802a03aa616c043185a369a7cbc38318253b665a58e5c9d5302fc0764e93872227aa71bc38b1f4136263538d889c3b1dac4a48c651c3938ce0738dff86a20ce26edc471162137361c8878a9b530e2c4ad4d898b2a35f61ab877e9acf0f348d94c15844e30526adcc23164135461c59151005a3e82449c1e904410e9644983a498d731ac2554d49852a1b4a693c53d0a6e043a688cbf30a9d340e00a80f09a030f046a84cbd8ece254c5b3c7f51f412d7637690d6946f1bb43c44a33802a079c72b4a2f86160d2a513c0f90239288e1ce878a943f19040e986589437474c39a4a1783de3452507c9490c76318432b4a0b8ace14ec2224a0386162da24ddcdc10f5525e631d867e8ffb08940f645e18dc618f46a786590706376a2bfc6f11a25) (ReplayFast.packedGroup 6 0x4ebc55e8d23149d4ebe185832715c64ebc06a8b3b14b54ebe59d8a3897972a5c5448bcb14794eb617882e90da54e065368afd16762c1a6b9cc4d2752127424684a3093e006420d844907724e9c03993a500ea004417886d11ae60f929bdca6d16122bd457e8a9b16060c0c38b838b1b8d3b96726935123f63b929a8d381160d3b969bd8af49ae700540ae85b900220bc41df87b90bea18147728f0303961e6c6b980f1044a04e435593509ae707bc1068e4d1ae62a645798b0127571b6c9d54d739c9a3b8c6b993ab151d35ce5778aed0e2e35ca9d5c31320a94ea600c84470886199427193a5a74a4e9e0db81af0b714e960088c6d05d207b29d0d3a120c22a6c5488d1d15254e8e0bd815ca743418454c539f97ca2682128cad115fa0944557539da73a2bca64cc30d19314e7669c8b00a73729f453a8a7f1d3e29c2626cc4d2733026404b83e2a72f29945498f8914f94e5636e8e76a72704f409f818101e14e46321867ea71f2aec3218ab8a71b2c145808a6b15f64e2e38b9208a53b4a7453053898cae2b829c3c6070b714e164b687aca7072bbc5638aed154a115c3ec538195fe2bc457c8b051342323477c4b7f96fe3bea9bdce4d26f64dfc8fd8fe79fce2bfa9bfcaef0e522bb29bec76715f14dee3d5896d1c76315432d93798ece2bc296cc35325b14dde1a98334a6eb2bcc57d8a6b1506242e185890a96bb29b457a8afd16ba2a129b9cad1155e2c0c8cc8afca6e3431c57b4e4d9c9a2bbc3218aeca6df347453d536d848a07b29b5cae70ece251c5f28aeb170a1eaa9b4d1dd0e8a147a626cc4d26cf026404b83e8a6cb1f4c3cd53639602240c579535d866a0cec1a880eca6ab18f48fd535395c22b948cd8ae6a68f2b1c69c8aca989b026400c860726a631349a386a50cca1a6435382450a7207b4221837709c616e29a3c5390032181c9a98c4d0132025c20d84490772111c03984e923ba16e49aa849f0d3e1aac1bb87b7268e09140e581ed03de2ba477187151ae72b8c6b98ae10fe2430c5e95353a57612ec95b52bb8b720dcc3d04c4d8a724d4c33286070132025c6268c7125761aa412281ed06ee16e428b87bca577199400c8015077e110c359807309c613a48ee85b90a7e0ddc1b9810f03da089c1318265066a03c495d863503764d649ae8b05159e2ab457d919d16014d769ae8af915562bfc566935f8616115c7e4535994fa29d45408a7f233a29c295dc59f027a29e49ad935915f24aec57f53598ece251c59b91b2989b19943038099077e1edc3ea853f26b2127c246849d0d361aa421e86310a3e09140dd84c303da0dc4144807703020cec626935f160a2bec535936186162cea9afd35d15f22bfc534830b1b494d763b489530fea4c5a626ca8114aa0c0c62683faa6b3199400c844309c613a42dc851f06ee11d49abc68b03d94d4e303935706e64d4c2dc53578c0e025c1df935718e21abc35684a3093a14e424f862f26b2006400a841b08920ee403991dd0a7e072c078810f02724d469a7935b26ba4d44582535d9dc6356a9adc87f12921d9c5278a0315994d3e9a78a80a6b308341dc85b906ee0cd413181eca6af181c00c87b726a64d5629c8449088e13a4246851ea6a714e41dc53519602466c579534f94fe466c53d534d8a72112435292b70f9d4d2e1d78076a69317dc0d48630a68f0bc498586310c5e06a43db80110e8a130c8ee449b89364d162748442a6871f3c317534182ae061c1bf533f96e20d1a99ecd1d11fd49be8ec926ea67706cc0d68380a6730bb41f440c1835a030408753378db618f482a53358282237c028425783fe095a596cb2d12f14cce360891b121d4cc6117872b0cfd4c36008930c9f93190c7e4524f841a493a997cced16454cb618d8c00a65708ec98953298d1a1a5c34e8240a64f1a74992c20f17354c8e49888bb0eaa17b42405321842e0cf298fc69d0d1d4c7636e8974a18b37dc36d90c4a6370e446e68f4b9e960da298cc3911d5d4c5e1cd83f6a62b478c34953138d3a1a4a236c46d0d2d4c4631c85f90a614c3e2988638a61b003c0098940a61714740db82f100213ef60df8fbca6131cec39c922ea60f21244015305898a0a5a928d25106f14c0e1c586dd26030c0c73b52ff88da11bc007803ea5fb060c0e452fb8026003c008801aa2571b7489552f98faa1f0215dc18901d909e613c827705760c1297ac07303024bd297bc18303164bd62988630a5e701c41104c5f80861dbc62f811aa5e3143423852ef842a0ce2976c21d23aa19ba232c4650af5424629f8ad68c57014409e81370c56167a33bc1d305a60a8433b472d8e5e1cb2809d15f2121213e1cd801d07ea0c94142824b0cef08dc4278204804f0f3433b8645004d0aae1cd889b12be25b431183f7164233dc15582d102e2404a666c39b1136257c1fb8cf703763332975c881102e19146f052e9875a1e7415c914d018a0dfa973c6d7136a3e9a972c5450a8e249a971ccaf1962167435852e187ea31a41924ebd875a3af2900c5d524014b7e3e48c5a8bbb1e743cd85dd21dd009e1cd830b0f5625b44b5897110ea220461187f5068e0d2467b8b21050a0c9c014817509be009a4ebcdf717de275a96ec20f0cd94b6e37f86991e5e1a3c0a381eb0dad4b6610683349e631a3c7988692a5af085433752d592da25ac48d881725a7)) (q (ReplayFast.packedGroup 6 0x50962a29424a883374ca1fcddf14fd50f64af895918aa2f943b387ab160d50ee6fd8abea87306240c5833aa84b14e4a125437951603f451e543596022ab45678e9f15f550ce17887bca84b4f7433283eb19be1a6c3549424a86337ec544542f9f122a02a16c1ed012150ae5448ac105ae29caa12c4ef209a16ec20d942528531d9c6fd894f15762ae452d8b732775509e6fd8ab493732afc5678a8313722942a12ca9715fe29a4a11d3c515f1503654c8a83070a5032a0ec53908912ce654c8afb160a2ce45355417985e2a42836c88118aa1da454b8a6920da2be29eec53927b9503654c8afb12ee29aa9eec7b107d54dc655b8dfb15e136be4848b6b180a253c3b3854f15792c4e532937115d91ec62a28cd887d714e41f54371a02a0eb41d7837100ee138c36a43eb96261ec41df942327ba151c1f586a5086a50321f5d3dd036e0fac58993ad28461ec41df93fb0da214740098daf282d4f76a1183eb16264eb433293dd0f620efc2a28547283a50440498941097e4fec826869b1fda2fb4907542387d6508c3dd85b30da1508e9ee83e107d62c4c9d686650f620efc20d85450a8e50744aa8093007a00fc25f93fb1fca4134354920f1fda23ec59d8c110616031c7ff9421a3b20cea589c53927ba0fac3d883bf07724e9c2a3941d16261b443dd851d0026179c22380932826507e34f874c96270bc45898090a83b16e41bb86d4a82f003ca0654118a8e023a95dd3fb2576110a47cca9b150a1da418688f8a7c72bc45838b051a3a2be295dc075052d0fae3d893e327ba4f041f5879b0f420eb41d7807709c64aec3dc83e887d714e41f5540d9282179ca0843eb8f620fac9e093e3281a1a643539416a837250449f88fb274a249aa0ccd9b1341505e2a393cf0026486c9078ff1127e50569dd8fd586061c5c36e8fd4a81b1ec41f593dd27825032a09c943187a2502a08c7ad179a250aa06c64d0cca50349f183e8a81b4f8c1ef940d0c0e4f2aa07c013203150361ef93e3077e106c2a393d9279e16e4009921b1fda0dcc4aa893f0ece25244a389531822319459b87f5018e0cec7ff830b073646cc844940b8052213a98cca9715fe2c1498c8a80a8131da4583540796062abc57e919d15a11ae64d08a93061a0e4435c8dcca80b2c0457d8e2714d5500ea01830b05ae2a545498da514ad500e5378a7f14aa4f1453e54018ed24fe29ffca9323c2295a9fec74b24193efe7df8a84a7f7138c208844297b72f6c5a453f9952e2c1c16b8a80a7ef25244a38c2317ca1eac54d8b0326322a128d5d1ab14b94fd65718ae5277629829f9ca9916120b5c54153f195160b5c53a53ef960e2bfc5558acd15f2268422b8d9b0fb13f8e7f1897ea7db1b7454a53eb8dba2c0a6b9cabb15622a7455c8d7314814fa65458d7b14794f9e2a293e58a8e25129f1c09712d24e9a6cac30d1b294f8632188b313414f7e8308a9aa7bb1ec42a293db8a8e4f0404783e287d714e41f553d992d210440495239a47229ba9ebce3b1b32195c9c153d58dc6256a246c48d27a7103c23853d1954a2bbc5768ac71ae629229e6c39b22354f2654a8a9123362a5a77ac351066d0fae1f583b91dea4aec3cd87b927924e9c1f451838d42460a77ac7b127920ee49d3841b279e004c007921b088e24fc47f86e31dea24045b58ba9129e1d9c7f6869f0d563fc490793bb84622d224f3cb0327762b4457e8aaf12022ea474f43eb8f624f241dc93a707d60ee49e789e727994f3e2a2854701254f369c385b92797004c2fa901893cf004c00789e708914f263d893c09a6f4ec43d6896d1c7631543b38af11a6e2bfa9e3caf51a722c0a9d1c0bd27454f161898da4a78725848a8538995ce1d9c4a48c6127114f062a2854701214e269e08ee327114f065798d3716014efe771878aa77b2c5c8a853bb9df62c229dcca991506271c535444b893a13a422553b780e601d41dd53b5891a103c22353b3873629ea6adcd5b12d51ec629c87b09be32ab45808afb159e29446b9c0fd0ae531367718df115e51ec662680191ae61ec43328ee526aa00440ac81b70b7225a425f829508861b4c34d874ca6ab0bb49a8c28f03d93b961ef83e100211ec66b98c4d00320efc20d84490772111c039807523ba127c251848d1dca06dc0088c6d051e0f7c9aa87b10d564d4464987fca6a3179c726934927521eb44b68e3b0cae3b8c6f8c6db16011ec60db801107be0a3c63685e723ba00541df9351192603c40f681ef044a09ac29f810f027a4d3c9d887b10ed62b34527830b1be11ec67268949128e31845f2865b26fe1ec29d8d39f160d4d468ee85e7077e4d4461e939f95ea466c5814b7f96122dfc3b45355851e179c34f86a303da07bc9aa87ad12da31543b38af114d2431c57f535595ea2c0c9aa8b069dcb47741df92bb0b7205641bb801118da0bc41ef81ed1e0607bc77286ab26924d6e72693a90cb64d6c4808b01273e2bea9d4ca6315da2bbc9d2c9a11b36389a9adcd1d26e229929a4ca6d16122bf45818efb046224045d48b48a48b2aec55b8ab9248a296a6b9cc4d2752127424684a3093e106c6b986650d361aa421e86a5274a25a49d68011269206dc9d68011036615ec9ad83e4a75f3d843d5535ba75a00440d481b3077e09140f6828b0d9e01dc3de87d50f4243bc1c18187235a04e49ad8bf318ca) (ReplayFast.packedGroup 6 0x1a6c344844303da01d4963429b8a720a6aa52cfed00224a0c90d889511864a4aa51cbc9130d528622b8d569fd32a2c1e091aa85370cc433283eb053617d42a387c529363fa42dc93fb0a2e1a6c3548ff12506483c869921a9fd3057403981790886127c24e86308d7728444c9902d15110a6e19883eb0536262480c873f28ce4f0214dc53f0a8e199420d829b0bce181c2468ae70d761d9c008894f1e0a3c0c5b98fe90d524fd27f4cae70ece28744a38c4f12922fcc16481d1293e2b146088c350ade15b47f4810321e22b8aa4fcab9156233fc54e429b8a8e19943e294710b720574039807108861a6c354949b0e920a6c9b693cea93b2b945a48ae2a9373c149e0549981aa3042a4bca9714d2434c57c53cb9422264c9498a88991b4fec95d948b00211aee30393ca86633234a1285390a8e1e6c224844708960ee4039849f066245fc35d87d2a92b2f2c53746bb86620254646853907721aec36a91730a8e023c0f5827d284a112c2248073088e127c8bf84a30f420e0c9da853f07d618249bc85b90d5e396415e814304e20d449d58a97159a293c18983c106ca2da4440888ca757208c5475347a60e080a69bcc1102ea37ea35dcc8d284a151c29c844b077211240398447093e0cc48bf808f26ca025403a829b012e1e841c183b907d6106c30485b90f8a050c38a87490d461a240f681ef1a6e1d9c4a4894f2792318449883130d76197c3ab8f0d8606298a69bca9715e22bfc31e93aa8d77222c448836d0d763c32198c539089201d403983b90a8e3234a1283310da21b54a4682968663323429c83b9284a151c224807302ba16e42f384470946127c3cd93b50f42106c19885f50c4217cc72c8d370a7e179c2a3949127fa4f04782832f178e2caa198cc8d284a0cc49b24d379c9a34da198cc8d0a720ee4a128547089201cc0ae85b90bce111c251849f0f421e6c9da853f0836181c3da81cb1cb252447269495268e03b41988bc6a92b2a5c57893ab15fd4d1e3b38949128e318462793470ade03cc09c93e91c9a524e1898890a923483478189e2a91f04048784b2b96562a5c5838acd118e293a595cb2b17ca313c9f48ef115a23f466bd8a529a6f4ec469b83d51522427c54a4c8d87d6106c64685390a8e3364224844708960ee403980750996127c36886d529160a5ca468fd122ff17dca3c4fd1812e3f443a6860925f13f4638a84790e6e2bac57387671292253c4a38c61184624c45f294890f56514c82386ed163246ec3aa865f0f1645fc0bb82ad1fa152360ae92cf0a3a16e2a45c6d105d61b52a44cb251521521e38f8ef115254cf6007921b241e004499e930c981b2f64007921b241e004460688fea90b2afc5418d2314a1520e10581eca9032a645928b08a8ff02543a6547d8dda3732a3dcb7327854de67478ed31bfa18243da8fe50da60b9c9064c8d8836313429c854719b21124223844b07724ed4039849f191a1a8c726938928f2179c2fa9378a8f316e431881a502b932362a386af28f2179c9a985f50bee17cc9fe93c11e064ec438a87a912da31543b38c8ca8f316e40ae81a50c624d4aa3bc743047a1a5aa3ac217066951ce3e78635034a07229bcd3b1283a1ea44b68e3b18aa195c9bc54718a2e25a2a37ca9b160e208e3b38313104551b64458364a8d70e441b6546987aa2ceaa33d2cf0da5519614586d4a8c74e8c19d546187822ceaa2fcacf15f6517667f8aaca8b70f041b7523f861648fa646ca9715e22bfc58286e31de232347794b7f96fe2c1aa2cc49f093a18baa2bca9915f63d545805455878e2a42a29c3c7153151461e38a94a87f07fc54154258b9a3362a0bc00f02b92ce654c83c11671208e411836c9bb3505c3c68dd91ca90fae2a283eaa83b1c7c38c8af69b9f4e6c6e7943e9c7b38f454245a78be6147a1f5c3eb09de169ca0e8665284938f657e8aaf15a22c0c536864308ae1c5c1858e3ca83b0fac277941c8b4f15142d34daf9b5e514455b8d39157551466d793711bf634e457f53f18fa61e729c0c28d0da9169e29c85a69f1b3e34563536b950a0c2c9c051a9a86a33dc9cd4ed1959e2a0c5018a509973181c39e8ed08b4f0fac8d48cb909de336466f8665093a1a6c35493f126d6172c03b85a7289b4eb414686d30daa130c3a645a78b9216ec2d3944ca84f511458245a78b9247648ed85a706761f3ca13835ca6d7151c2d6936b275a477436880930e994dae1df936aa89f06cc917544da89a4e329d2cb0715fe29a49d28af8a89b51143b489492893308c67b943ea7e30fac66c8cdf0d521a6c3328cb909de4fc4a2485cb00ee512e14685ad0da951262d6942fa3ba4f9a9f8c3df060e13bc2dd841b27e2172c2e480770a8e50bca14d38d28525112a17d1d9058e0a24a1754479bf62552a22caff14d22be454094438dba1c5c4ba5427825218da9f8c41b0b76509c57353dda7e22b428d4c561235132e61f293dd0cca0fac27785451972509629c904c997350941f584ef0b76106c2a28cb90b96171403b85470b5a1b54145942f92aa37ec4a1506d952e374c5404cb98a8a14e4a1293dd0cca0fac2778cdf0d361aa4a2185bb077e106c836889b19722a2452d8f8914e532e6836889b19721da454b942f14d1510e2d694390da21b542f280770f6e0adc5df54418b9601da9f6d44127da1e229e5c0912795))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3ce84ef19b22d5ca60c2c1209948ee91d8a6ea9632bb453289c714f951be5768a6528d31bb46a85407a1a6298a8a9caa9277629624f7c53907d60a6ca038449088e0ee43558331151e454c4f754618dda26c24f7cae915c229844f78a78a2a70cc454780750a8e454c11081e90daa2ba45708a61170a0e2ca1dc3031b8d50c68698a5aa80f0a6c1f58331151e0fac14d83310d4e2b8c5749401a1a629828a9c073276e171619d833506aa03b2198c7cb22a50a6e198829b0b8a173466f86a90d3616ec332841b28022a5c57c8a69157a2d9c688887ea8032d5c2e685bb28621d9ca00923f1bf62ae4a308a5aa8030ec419d80c71292251c5f98b370aaa2ae45b38a5aa4931fd47c44cf199e224fa765c00f2949339e5db8cfe997b49246174c8d952e32066738c2e8bcb11cc2bd45c585360cc42e285390bc92d9e1188e5296a31e3435dc38b073629ba2f2c4ef0b76199420d85e50d762c1455e854f1c7e257ca1c906c8d7716eca188767287625246118dd3287229e22e2c29b08361aec2e28abd160a2a5c2dd8c81185d1aee2e285bb083650ec3b48dfb0d752d3e3c687890dba395214dc3311d960a6c64694010f361e845a785390d3a0e0c9fd8b51152e2bfc5838a690e322c945b3897096a332f45a88a950ece1c64a5852c79e7e2c925a8ccbd0ece251c5f28ef10bce16e40a1876716a2252265eca9b197a29b2765c29b191a0cc4a00879b0f422d3c7658b070a7e5302765c29b191a0cc4a00879b0f422d3c29f92c7280d3236198829b28023b2c34e8c8d14d22c1c54b87a107060c0ca344c8d9d960cc434e829b28021e6c3d08b4f0fa61e841c18539191951a67d0901b112e09f45f286d30e2a2c92730c76912a61fd4a3482d71cc22952646ced327f6323436886d50bee1c5413e85b9028651bc3b394b1928e254c5f287f5164a51a652b83cd1e753b2e198829b28021e6c3d094b1169f0e0c3c2841b093e127421f869b0d5210f487787d30a7e4fe4a15876912a61fd47658b4f0e3e53249cb4b4f8ed2254c3fa894717ca253c498894917e62c9452b8a8b14de37ec6918d37060644ec3fb83fd22be07045a785c29d971da44a987f5128e313c4a48c65285628d44db8a9b15fa29b45688a851f1230447208303078a0f0c06781f107fa43c40dd8ecb0ad9515ea028d9b28ad3d567aa94688d730f5435c54e381fa3cdaa34ca9528d2299a128ca9b16062bf453683130462190c1288812a9c32b8c7aa8a8ea9bf0f1c54354dd82e20ff20aec5b90a8e0572a6cc7ad28a21ca4a64549f95fa2b045578ad10aa647ac4695401a93e0a6ca00833097a31d9c5e88f70a87b50f458354018a7e5002a6ac6dd0ead533e3e785f10b7218bc2c29472a9970e0ca5ec0c706755006a6a866528021a74a5f92c72981500629c9400a87b28d44db8a9b25262c22a00c443299613a4a1e9401297950f654b8aff160a0f5436e8719287a4542a00d4cb0f9e01a4a6c940127e653444a494cf0dba536e6118b2114dd536631786350b4a04ac09a8338a9ab1a6c35494d329aa535e54b83d52749535634d86a929a650743b3894f128e2dcc5f28b2527fd534e5838b0315fa4e2c53654d1952a0b5c53f54cf87160b5c93a895a926b2f0c49a54cda0c22a3aa65ca9b160e2c249f58da884a32dcc12854c9878e2a4a963d41d0ece253c4a38b7317ca2c9454a8a87258e2a4a0d6c1b50359531e54d8b0927d64542a62cb0529871b748a854c1952e0f549f754bfa80e2c1a0d6c1ad0b7152f65758ae70ece251c5f28ae50e3252d2a5dcae729731d9c4a78b7327e952d65928a8ea93f0a6c198949f0d363b4c29c93fb0886323436884e90e2a52d2a5bd04b169952d63e794b315d6252c57354b38bee16e40d28634a93f0a6ca4f94b18a724aeaa34c31328d1527e19886a905362ce4a58949f292d52c614d87cf28b217dc2f985470b66522ca5254ad9d6a170295dd3fb08864aec36886d5291601cc00a948d012e1d32a53c3032035527e575876f128e2f949d793e9878e2a3a963ce9f151546661e08d949e172b8c64f8aa285370cc414d879b22161e8433283eb083614e429f8547258e529c8c794a90bce181c3da848d292252b422186b31cb23c2c57f8aab15f246645664f0b8ece25244a38c4f293e30440638dff27d20c4c78588910c8652be5648d7b14953c2e7858acaa95b0e0c35494ad152e29a44bb8af8a95b2a3c57192bd15c952a63e294710b71529e29c8383066219941f58989191a1a6c35494a70da216cc3e254a78a8e526c941920f275725dc7f852c786620a6c88585390a8e1e841c183eb0c124b1c04787c51d1e529c9fd86d50b7209f40a193ab15cd529e04a8665294d516e55a8a791a46291a14dc3310cca0fac14d80950c124b1c74785390a7e151c3e2808f0e2a529ca2d436d86da0da416a8282a8b70cc4332841b08861acc9fd8073276e092436a85b926ba09f40a1923f295226bc4f88a2d152e2aac57c8acd28b6115c1e0888d11724bac2928480a95348fc3b38949111652a4a2d8a98a953251c627894f16e624c44a4888b18ca48fc35d8c112952423ca2d8a8714de2a4ca55cc9f019e0e6c45587d7216152a6545946b14e9529e354843d26da1b3e367828b0b72054403b4bf597ea1202963c609012a025c33285390a7e151c3e2808f0e92) (ReplayFast.packedGroup 6 0x127c223844300e6199403a849b08362c4a714c33b02620cd2589c53f0b4a324c23a85470d664d741a88dff018e04bc5898e29128624f449394598036467449f4e29aa3a38a43a285a72717004411c93509c530e0c2fa85b906ea4d6c0f6822727152c4e8ee948b007a0c1413842df85360fac22285471926106c7148449088e112c9da807300ea0b7c355869f162625148ee9459070639346268ae10cae2dac6308961125a4efc5358afb160252a638b87f0a8b30de40f485c4a713056430494a89627151c64983312a3a53fc8ee8e4d0e8a169c99e828f06f20e0c9ec8309283a2c4c17982270cfe53f44878c23277d0b7e714829b07d611142a3841b05be25148ee93529b07025c04a81590e960e045bfc1eb0d2d0b7e71484471b061a8c14d8c9307d611142a3951d05be4e24351841b0f9e2dfca2c85f32a1a23ec49f90c711fd4e2622480751d550b7e14d83eb088a547429f84470d46112426593b50a8e324c20d8ed326f247747ed92fb12821b4436a894312aa23ec01788951186253438a827d0ece34dc4a7894712a624c45f28c3b05be39aca5b4d6b9ad63be26c1cd831c520a6c64983eb088a151c20d951923ba39349c45519928602440498c0d811e30326c1c29b07d61114a8e8e29088e128c224807500e6324c9da844b0a8e106c3578d8329fe477410687450b4e5462a8ec1590bee16e2a8cd35104724cf26c1c547192617d42dc863102b21f140e483511b065464106951ba7824f3c3a455199c9a31341a88715293637fc18280c704e2089ca8c865712022dac5d4894f12f24df2a8ccaf118222ada6c1ccb9291647746c18fed12aa04f4a0dc0c7182138a614d83eb088a151c64986651c521a6435386a5209a01cc03a84e90b8a0e0ca0d95192a0e53c629f929d29e15466a8a93e72a2f3f3ca8b81ec9f9f0dd414794a9270e3f3aa8bc24503d63c141c085b50f8954562a391dd1289506e2a38c930662541c29f847506621d142d38383283617dc2da838129e2089c9a8950fa7820a62a0dc38306624f6429f85470b720dd4a78822703da0f34a0d54f1a7b25074a788cb512da25ac6cc8c231d5e50d2a78caa915ee2b2ca17c45729e14f665848afd14da2c0c9f58717260138a614d83eb088a324c9ec869b0d3a110c039807509d2543ca67942f088a1a7434d844300ea543c5758e290bce365c5734e298d362bac2a38665088613a420d85b927ce05645738767128e2f942468e290a3e1a2c0f683750676031c6088ab4891b14fc332848d2a25533e33287cf0a8e533c31794b30bce17cc24695112a254d469a88010aa275244a4d93fcaa231b44a4587151fda318c986550f9d561f543df87c125864f9c3a08fcf8c120042755c5470bea3f3c2dc8e8f0f8a49dc0ac871500223fc490d893f05320c0c36e8eab06f15436008828f0b6a0e02a7bc3cd27dd527e57f83cd22694f6614d8c930cca0fac2228547083627bc359844300e613a49ae838327b2527ca8394f6aa17179c63155099d5e2b92a83d1dd012651e2a4fc7cf299e18bc82b85e70be637fc063949f28f250743d4896d12d6366461194351d5e4d6aa3cc6d129161d329ecc29b07d611142a38c9313de1acc332844300e64d741c184e900ea14fc23a93d928f253de57387671292308c5728eaf15d151e665c948b23ba023c80c53d987d611142a386b30cca4d741c18c93083617d42dc863102b20dd40e487c50daa0d446ff949b018e049c1828271044e4d6c9c5d38b160a304455f538b9d5e257c6cc8c5516924df29adcaff18222aea4f7c6650d5210f48ec942106f20dec3a3828d0512250c47d893f2716249a222c4e307724764332837906f650840ad8747051a0a249ec429b88360a6c4f792bb26b650943cd87a10f9a0e0ca3c8e59088a1aac34f91ad20c22a4452b890b152551e629c935b2576509414d87a1076643bc27183b107061e6c3e689ef0836111c34f86ab29ee51e45898a8f2a0b25dc5305503a0c25406a688a9114ae29bc38c90c49dd7026477554ff8122024c047933ca9fb2bec5798a6b29db1c7c213548d9a3a2a42a30d0d516114d6e29c935aa8af0b5c53d53a194da5184542535ba57627bc14d84470d561a7c9ad9457274151e6a4586d1052e1b542a3941f012e5232a2bd35b05364aec223869f0d56127c224807500e60ee42258cd913de51e49bd94ed28ad51e636882970daa151c8bf948ca6b70a6c95d84470d3e1aac22489ef28f2106c1dc935aa7d30f549d4535b80ea01cc9db94e503de08840f486d526f64fa49ad547985364aec223869f0d56127c22589ef07d633641dc844900ea01cc9db830929ca08840f481e7002a1b548bf94790e8a17cc179933ca57714e495d54e79102355295dd4e705361a94353869913de337c95d879b0f421f341c194f7151e507459294fb92da53e66cc93f4a9ef2a6c57e897714d953d671f85529b3f48fc54c8afb14d6514c118871f1b3e2c92a79c9ad196953c61e68e64a9df53b4a2b8b08a9db4354a7682d7071629f44bb8a54a9db295c5498a9b14de2a5438f931ca9d729f45b38a54a9cf14e4a7354e995ee25dc53350d59536435457e54e785361a9434c866513de413466f92bb0cca01cc9db94e50d321a94353853f28060942a72c5470b8927be14d94e513de1a6434f8539088d539614d87c70a72)) (q (ReplayFast.packedGroup 6 0x6c9af893e84471a6434f844680770a6c60687a10f36099429c803b0772151c11186d10daa541c3da89328447099401d86af0536303429c93b50772112c2a382df07d6106c7558f6f26ca1d14a8e85a727160044111826704be0bca7b7c41b05be151c01d82650536303475586af0f420e0c29c844900e603c4223849f07720fac8858fcf2712072c1c085b50f8a1c547b781ed03de09ac763934f1826408a7b7c6af044e098c763934f1ede408e55e8a4f0616439a7b7ce4d0ece253c5b9867f15da466c57b4eab928623fc8cd893e997350fc5354c0d84ca14e401d93b50772112c2a382df05360fac20d86af181a53fca83874526a654742d3933d27160a3c11c826705e5303629c83b90a8e106c75591dd291632e460689429d57106c7268eab160a2bc45408aff073635aa755c7691b1e4d3a363c30b112118ae2a3894312764b9418592c9127d099629c803b089201d49da83b90896111c2a3829b05be1a8c11282650f420e0c31593652a3a1b1c76991dd1fb63fc44a1893b11fe360e0ff8c128d8f54742a3848d226a544a315c539089201d416f84470d4608949da83b90a8e0a6c1f593790d8e24ec47f89e311f624fc38a90c484cb00ec29c844900ea0b7c22386a3044a127c9da83b90896151c14d83eb0836099431591dd128624ec47f894d11f61d9c3768f6f129118ae2a3848d1b0618aca8947ff86164302315d3530be64d0a246c0910126023c9fe426580760b7c29c844900ea111c3518225276a0ee42a3829b07d64de475586c7128900ee2a3853f0a720a6c1f5841b04ca127c22193fb0b3e01d4265862b0d3a00ec246894312aa00bc44a88c3129a006c4f188fb0e2a1d9c69b894f128e24c45f2904b1a263aac4a08c3b234a408a246c62b00761a7414d853904ca127c9fd853f0b3e547422184cb093619942a382df07d6106c8ee86c7091a17cc956837904fa14fc29c859f0be61f3c31a81bb0ffe29a45828b0715022bfc36e871912e91ffe3b3894f117626743ff8b0126662c0a3ffc767128e2f944a789311292246c61184f70a7232ec3ff8fbf28b22f6e38c8b088fff1ffc65a8b088c5714e4132849f27f614fc2a382df083618ac4a1893b127a225446192e50036115c3b68949129e251c18588bb16e6313c844848119fe353449f84fd0da21c548b5462b85361994132849f0a72126c9fd853f0b3e18aca8e8bdaa66729fc1cd949e97b714e49fd829b23ba0b7c29f8475088601d403993328c5714fc23a951d0a8e442c9ca42658a8e14e416f841b04ca1a7434d805117b60b7c132803b0a721a6c22184e900e64fec332829b07d6477436394cf0c551ffe7578ddf0dba05dc3ab86c10d860aa432487fe8c5718ac53c52ada55a16e428f837526ad4ab6344851d03da24ce1ba85b88d8f4e243638e9b255a4d42315cae70ece25245728c2328b22ba201dc53905be151c34d844300e603c434e853f08361e6c9ad894312aa24ec01d8c1106b603543158932a6b70a6c3d085390d36110c27493fb0cca151c1f591dd0d8e4d94a8e848d226b17cc2dc837503da1a2c34485a68d8f3f3c1c081ed0b6a1a243e242658cca151c29f853905be106c363844327f601cc0788265288a4d6c4a1803912aa24ec49e803b129a4b9400d84570eda0c2c4a4894f128e2fcc8448b73189e348c49f8d4d12661b4409c871503761a0c1cd834522694d6e29c93fb05364774a8e82df088613a403a80730a7e11d4999c3eb08361acc124938b0b4e1c541de935906f209f49ad8b0515562b3457c8aff0c863a7c36e9332a6b71d9c4a4894f184631944988b73286a516455d89ed15522bdc9ad94ab159551661cd8eaea88b151c4a2853f0a721b1c9fd829b23ba2b9c9d4cae5158a2b8c8ce8aa284cb14e4363844309d214fc23a93fb0cca151c14d8265221654749cac6b32a0e1d142d3938b12864d3649e945925c9099629c82df0a8e1b1c221807301e2106c13289430072255449d803b011e304406a81cb027224ca132c6c70cca14e49fd829b23ba1e8416f8547088601cc07883eb08361acc9b293891f9e072c0f6826304ca05045738767129222be5f9945a8d8f14e414d843d256e0a6c1f586a9115e151c4a2934d15c61b1c8ee94ba8d8f2bac25a85b7272a0e04787827d15ce50743b3894915ca246c32186c6a69b4be42d985b523ba0dec7e78380915f1aa4251854705be106c4578bdb9286255449d803b18220354499835b272522be21e86a9093a199416f829b07d622bc5ed85f30bee54325edc49d05364d3431748af8bea18c43e281bb272a47742dc815700ee0a241bc81ed0706089c4578b0515f62c045ed8766915f51143b4894912a6308c3fa8eaf115e299a9cad4710b6e2c4e14a838085bf14e416f49ef879a4ea2222c20d04764d4216fc29b07d60b7c2778cd919be476434d86a506f6056c4f742df87d60a6c2228c930a8e0b7c24f849b088e110c33280750a7e2c4c34c869d0b3e1694a8e8e29070653c475587cf2a22250447d894d127e0c0c38c9394aa23544431a85f32a195446095813525dd53c62a38ed30da21b5439b83750b72179ca884b1385360fac22282df093e111c29f8547088601cc3328c931626167c35385c52a2a0e0c9f3951729e12c4e16f849f088e19942a38b13296f1ddc2cd8e5696270fac14d844505be) (ReplayFast.packedGroup 6 0x1da44a48c2315d22c8453c54738f9e18bc2cc9472a9f30ae416294f8a4bb2c1c92e8b08a9f3534ca7c8378aa430f34583551f86164b229dad50307013e5e4af888123650c2601d8f97061219bc2a2914116ae40541d78077097e151ca835141858251349da901486130c245838f97007619bc0f790e9150a547c10c9140aa3f534c184c03b0cde0c24a90830915fe2be47cb803b0cde29a4874952886133e5c01d866f21d207bc184820f04322d5c3d083830a8a384e2a3951e86133e5c01d866f21d250743a286b312fa54bc10981e716ae4d943d083af061201dc3b4852f128e13d45f284bb1c265492a97c66f21d2087c160952d8f423ee42e487d2a2832d5c8a0552b8a8a2502a94ca812a4f08c4713830b16ea450aa92c38105e6056400850e9992608745ab4f97a1d25494a8c8f970a8a151c4a05525a3ba0a54a5d84bf09861b4c10980770e9a055c9d68b12aa47151c4a14f97a1d200ec7cb866f042a548aa09c3bf2825548e2a2854725ca541c3b384bf0b6e1c7c4a391d917ca384c1bd55118b6651e27cbc76721d200ec4a38be50cde15142a39507098616dc7cb829516261b4c9d6874c9f2f15142a395070b6e07bc49d89270e3e1eac1df8f9706f552ee8ee829503da130c36982ef0e9943a68748b0906be2c1ca5d8a85007619bc10d925d94da1d9c5818afd0e2e190c9f589b7146a25244a78c23123624c45b98ddf1d5e3bfc360904b0cfe05dc268925ca9772c0c6048c2328b1310e62187aaa1d343a401d866f2a22151ca5d5511842a086ca0e85450a8e4b9447d9209127d43a687486a9283a54441df87ab12da31543b393ef8a7e4fbaa88d0e9007654443379521841e54662a385451285544687495192a2207bc107950f07020de40ad83830a8a547e609893aaa3343a401d9517843219baa8ad41d1295540e0ab94aaa1d343a4a7cd41d29f2540a874d51112fa43a2870d0e10701544ea2094faaa2300ec337550d98463abaa81c3bf274953ee31a84a50c6553e61df8bea9fdb003c7f654f18a8a5042a20c5c7288113062608012a46b01d491a54d986f60dfc1748298a99f1f7c4344c2d861608c461654bb8cde151410a8942a6c32bec5358b0526c22a0aa55c2c10779346e10e866e8f632be43ec8afe8893257c71d916b15c100ee29c803b0a720b7c34d8d1a80771ec401d42df807613bc29c82df0a8a1122a4fc39b1501516e04b92bb834e13aa16fc2df0a8a4aea694c3d521b9323654a8a9b1a522a4a332ca5d15922b2c118939087d7323458342df8cca14e401d84ef28b60fac01d82df28e32d5ca31c5af21b5516e2a2904c9b4b29846d28ae4a85347642e242df807613bc1f582df00ee055c0c5837a85bf0fac01d945b086a4ed416f86a90a7216ec20d9428a88f3fb40089446a8b714e468dc03b09de346aa02cb051612385457d5395a80a366c9ca54458462296aa1fd3910d06115c55453e592be4f5e43a91f2a78b1d1423a851f20314ed69c085b121b54e5657d8d2916014e2653c90e7148d4de615b86d4a6d32bf45368b03278a2a6a9adca5b15762adc8628a72a6af540c9ef535392da40429a7ca8714b22d9c553403b8a8a00ea9a4c7f114d54d0e72693d6a66714743a552ad989a25b44b58e3b184645ac9568af2a2d745ac7798a7ea55b2bbca2c8a7aa2d73bcc7b68a66a26b2aa45338a7f157626945265023861636d276cc2cf05523b627e7d18f28c53dbe26f878a9d571f9c5204dbf87822a426c1d4d90f513036565890714992e361ba86d492172bfc5828d6b15e122bea0e8cb489d305641c044a395fe2bbc53f8d8314cd112e28c851d0d2d0a6e9a8823f0021097e14481ec80770a6c16f841b0a72151c01d822304be111c1dc86ab089647745c6444b84be14e422482df0076111c35584a3093e01cc1dc82230a8e106c274844b0f361dcc3e6890b035a4e4c457490b81e2072c0a088af95c6242ca0e8ae31c9a4a7433f88af121d242e57a8a6d12162a125c6c93b11fe4b9448588fa8897106c29c803b04be111c2748b8d15d2151c11194ff189a0b7c22480750d5608949da83b908960a6c1f58c0d02b20dec2dc83830bce4d243c5941d1b7d30367268c0d07061e2c4af881717ab0c2c53c4b8d89d2151c12f85390076088c22394ff089201d416f86ab044a01cc9da83b908960a6c1f5951d077a3032274c03b0a72097c224807500e6088c14d82df07d6106c5ea83311c9a31341de8ae106f20dec32b827d0b6a24043e289190e2a2e54572425f8a7200ec111854705360fac35293fb04be4774a8383311289097e01d85390cca413427480730a7e088c352847527f61a9c2a3829b05be097c3cd87c70ee21dcc3e693e515ca29e40788051171a05640d685b92726179c49994fb1aed2e360e5933512665074571864329f225b43d485e726d24d441138b4916e60c2c409493395fa29b45578ad107e2294a12fc03b0a72199482684e900ea01cc29f82230d4a11d49fd86a705360b7c1f5825f12661d145c68aeb15d2507457282651d5605641bd838107063dba755cc0d07063aac5744f6f84fa099a755d4f912be3aba606c37b1d3616d49b49350971b54742d39351077a3a6a499c331077a0de41bd827d0b6a1f1438a8ae915ca29e4132839b04cf1b745c68eae84cb190c571425f8a8e14fc49d893d25ca))) (q (q (ReplayFast.packedGroup 6 0x433c69540458ff60112aa6c3211821552e545830d14e95526547830d14f1551e7788a6eaa8b0d445275543846a25e2aa0ca7f07222a5283bc6f920ed54fe29f8acaaa7b3734547553b838e01da982c019260954e61868c008517082c14582c6808b0114243553782ae51049a681830c6954d625f91dcaa6749bc25f86d4a4df49bc03b5531a8220fa2a97c44d0f6154b61858816931b0f3c4c647318e62116c33e55298142028c1fd4ff1801e3fc2a7bc4fb0cf94d2ea7b8ebd2695549687787a0a0fb16fc83e550da3b253de1bd837902ae53daa85cebd16ad288e37c8a22a9f3137c32b54f7851a01daa6bc5c709e9022e4a987f51292308c1cf808b0f19534e01b80350d0115f625f84f485fb0bf42be537198462fcc55b89e51442268ca4385bd26e236b626e8788813b0e8c04e42df883636b416f4893856a224a4c6c0a7131952e6079857aa90f17ac58d8b4b28e716fc8ad878ca84f10b437b8656a7df140c8b64f499e9245b296acc6118461782895c4f105bd39860d28d8f82f207225becd8f0ed10c7e18f889087b725ac96a950c861344ac4b741fb87b62c1c0fd8be91cc21bf4184866f153607bc7098a850ed62df468c4e6187b6398435494269cc30f6c5368303160e2bf458186430e2e1dac4a789310eae1b641848b151535384ea39948687b707ec5f483db27de1bf42a2866f1c262be438f8e612493083ca914e6194d22a5c37e952d164a0f1ca39897124922a02709cbe903f64fbc37e866f03de1514730821b041e08645ab90150706384a730cbe903f64fbc37e866f07b63982a43c21d16ae4052730c6fd2a5a0e0c730947385821bf410a90ef097e0a5aa1ecb570f41504e5928a88a7ff2c9453753ef87b64ffc54b94d707aa1aa49f74199862636546aa8199016e2dc29ffc3db27fd32365928c8ca7ff1d9c4a38be528120f5464653a5812e17dc72743db83f60c2461483af02ae1bf49d286a907b653da9d2c1fb061230a41d781570dfa0f6c9d253f7923e25ba1edc769128e2f94a0483bf06f507ee1ed81fb28794976625891ca1f316fc2de8d12a0db03dc87843959846246c1ca8eae9ed30e2c98043db87b62be438f81fb152e2c145f483d5164a25b44b58d991846222c7448f6920da086c33786d922a141b654b8b05145a26bc98c8a8120da41ec35b8dcd19323fdc26f86d902d609f436986d5100e130c436874d05920a0a7b4c3db03f63d5ea4b8b04976728544ec87e287b70f6c0fd8be91ed211e43548bb31eae1d9a7b5c6630dfe475219ec0e306793d5e87c894717ca3dac4a38be51eae521c28487a70e2a251c59b8be51292222c61183132012497436c90fb0f12058c29c871f0e4e2ae42de917b1eb1497633786d3042a4f048b94c318c8a19f25d9ca9314ae1c7c61887690ec2253c4a38b7317ca2cdc5d950f9a83a43e49044505868214144978d990fb148265498a5724122a527b4c3db03f62fa4359821b0cde1b647b4925d15f64daea298beca4bb086c923c66f0ece1b6492389489ed327345048a8715261c7c3b3894f128e24c45b98be5189e1d543d587a9234a14941ee8de50fc52ece4e68a091526295c38f8c31046246948bd87a90c8a0d2c341856b0a0a2eca35ccc65184637345d586d916d90f6e1ed81fb0d7248fc3b383d5128e2f943d58fc11ed225246118c550722373436c8e189bcb115c6f28d4c8d7307ec70a8a9287b707ec35c86a907b643e63b3941d1ead0f6ea0e89cd14122a645438a93152a467436e876921a2318c9fb852507ba0f6c3f146b98d724fca70cc88d12da0d9c3d5827d1c313d560d08f549fef0e4418683669eef191c87c422f845e3fda7aac19702390e561c9839506c23ddc7954be98cc20b7a35cc7691292253c4a38c5518462dcc5f293ff0d7229fc53e8e2714a91ae67aa86b915ed07ee184866324ba1bfc87d81fb02ae4764a1c934d0bce504a0fdc30924ba43ec38086ff0db22fa435494b902c61b643b48949129e251c6118c6512622f94a69947329f228d44db89f9161229b49b58a8506060e6c6dc8dc507960f243ab81fb09fe135c5a654f982ae1f3c65485e70b724d3436486cd030639c4a8983bf275d534e3b48949184616eca39d4730f120f349b04be98db22fa4a5ccaf9160e2c14540871f160e548403f8b20a827151c2a2837f06f60a54a09534d8b721b341bf4be98db21da44a48c2317d22c245908a8497d31b649a68769128e2f943e7815729721b2436684c30a6232a42f3876902ae39c41bf83bf03062fa431a8f60a973332c2dc534d8b7651049a6547396124424542534d8ed22524611878915d14bb6a3985b8a4bb497418492ed0d524d349d2d52127494d369a6871100e6139c27984ed29a65074a8585b928e652e29a6c3a705720de41df94d30ed22f9ca0452eda4ba0c2433186610d664bb438884e709e613b4a13934d29ef14fca7b534da84e1d14034934ca84f14fca5f534d8a8e16e40ac85450a7e11d428f938b26994bb603a807125da0e9c15c942106a247e429c80eca81350743d5440b8d861b042058643096e28947a4540592da25ac6cc8c23286a4d66590939aa4bb0c2492e86a90db25024a02853f16424d62a04c95f12b231545f29409283a1eac3b59520a4bb1b641af86b324ba5074a7c871100e6139c27984ed284e318c2f385b928e6) (ReplayFast.packedGroup 6 0x2c941858bcaa92b0a348fc4ce58f620c7c2e685c90fa644dc38f80690f3a1dac91f8383128e3394a4a51378b9e4ad43ce4f339e3a3cca635c27d17290b7e22c8b7a80d331ac5738c6b00d22bfc36d8af9283a07ec35686af0096166416f9521134131aea8a80698f620c7c0fd86ad00d22be45408c6b226e1f4c8518b552a5d428e38f863b21462a02a97d2b528eb173c3cd51378e3e17242cc91370db21e5c5938b55038e2a5c31c85211ccd44de2e4871f0c7600eca1392b521472a5c7cdc30d226531ae034831f18d61f4c6468b270ba21e7a646c79d063d31ae57c871f03f61ab4357804b063e17242cc8c6b0db22c9c6468a97164a0b7e4b6896f1c76366449882de991b055c9a685f30bee3fb4149837e98d70c7c2e487a080d31ec418f8069070631ac6468b550a723e6c8514c8d98d61f4c646879b063d3e6e38f8769128e2f94a5a4c6b80d20e0c3d8831f1f361b645aa853918d6428a7cdc1fb0d5a01a41c18c8d0f620c7c01d9427256a14e47cd90a3944a27a453e8ab929922a4c1868769175e25244a380d718ca222c5f2913716493e6e3b3871f0c7625244a7894718c224c45b98be5166e321c8238c7718fe14fc5928a6f15161cc422c83cd16f634b2034cc8d063e01a43e9879e9cff18ec68a4069991a1ec418f8e19038e1e8436c806918d629f4a648a93070a0c343b48baf1292031c4458f9b031931ae0fd86ad0b321abc02587670e3e25244a78c6112622dcc16fc7550a420b7a034c15700d24d3216fc63b0e3e0b7c6354e19964e1e82646c7b1063e2d5c2e885c91c320eb43b4894717ca3234a5a4e19863e17243e985d11d7d323638a871f1f824a44549827d070a0c348514801878e0e141868e188f63200418e81fb0d5e09246468aff0db62be438f863b2a4226844b6896b12de25c471d8d99123624c43fa86570cb21ec474486bf0eaa135469984fb040645b4452884a991b20046468af90e3e18ec18f81fb0d5a1abc30f87d30b9255a4039912b2a4a2a5c36c8b2512da38ec32c8b2b8a7e07bc5954c8d83f61ab4357804b06a2200457c871f0c760c7c50b8aff0db63234a3a83ab152e2c944b6896f1c7636644988e7ea8eb2bfc36d804b06a21e7c3d087d31cda166419a8af90c7607bc10b865900ee240429784f1175254bc2554c8d83f61abc18f83510b9e2d5c8779474942f187c3e98ec72ad1200618f8a170fa6187c3b3894717ca20043cf83ab29c22b9250bc539063e17240fd86af0ece251c5f28a17283a55bc1d58c8caadf50747268767128e2f943d086d91cda34540f78c8d2adb4d7400a815b2199285e0fd853f0d5e1ab418f8a170ece252463085c92ad201cca9286d922562cac0f7820d17464b92595cb2b0bce558e2a280732a4a0ecc19a833b04c6037c0bd88e70b721b340f6512b8b9201cca9283b300e2055c9a5926f269a0ba414a85f30bee4a1250bc3511d8e55a47268a1721de44ac877852f009616642e484ab2ad613d43cb95630a8a3c02ab5c4bb097a11da50bc5c90f421b6450b8334aad31724593803b2ad21e82763c59906a2038c0e38ec6aad3172493d90ef0f2e509e297857ca4fb0eac6498ef524d3038c5934d97818e4a92400c61f283a173c5ab90ef0f3a0ae43b5894717ca502464683bf23c9187e93e927a863f365c57581fb27c61d9c6cb81fb15ea2c243768afd0c7625246308c3f063e365c29f8ad1161207ec57a8afd1292318461f81ef0c760b7c4a987f512a231744a38c4f129e2dcc4988c230dda27e44db8a3527c61ab423c86af04921f3c8a8853915362b04a138bbb0c3e294c05388010ade15b407d80f72ad222ac0fb9268aad3344c5a5880b119a1c8c29490d0900311e42f39567053a20040dd9512aacf344c5a588150ff617bc0248f548c3f0d442cc804b2ace179c2b7856d01e6113430f813eaacf16641a8956323b55596611878b014e22441ce880303ae2124101431f950a308c18f878aa90f0c8432d4f918b76148431848f391e6170a7b1c29503d9365e0fd93e31b2e38545714d978a7207ec7b185e71b2e4f8a7b1c1fb27c63e447b18aed15f64cbc53e4f639f2207ec9f18f63134628844f28af314f61d9c62a92ed879a0aaa7b1cf9103f64f8c29f955f0c761d9c4a78b7329a625246308c87128e2f944488d1d14622a0c38f8c7f1daa0c443d587a908b21f6c1e78f629f2307ec9f186ad08f23e445768afb15722c642de853f0dda2ae44d389e9144a1d9c5648949129e251c5f98c2312622f9461d8a230f1642ec3aa875f0e4e0fb4a4387ac9f2307ec9f192ed1f214dc67af8a98a5db4bb40fd93e326e21d9aa5ec18103060cdaa40c5471cad4dc64a38be51a3a1c7ca4052ed83f64f8c9768f9195e61c7c7c887671292253c4a3893117ca30ec45587a90f560f3c9b852ed8c7607ec9f186af0d5a1d9c4a4891b18462fccab094bd2aca0e0c8ec83a90a5e4bb425a84bf189a50749df86bf160155962a38767128e2f94ab28c4d281234541df81ef06f6055c9ae55658a8e1514a7f820d052a4d069ae9341067552f62dd85c7288215448ec82172979558e2e3852f0c5d558668e8abeaabf3474567532da65a2d1aaaec22103d254caaadcb6714d955666258b0697df196c5f78db8aaaf0ba41bd5555896a16e2aa9c8870699554600a80ecaa9f2844215899c9a57)) (q (ReplayFast.packedGroup 6 0x390e7218068aad308540474efd8c863bf2ab2c4c31369536e87d8e84a7634ec4a6d552f82f20572a6dcafb15e61d9c4a3863b113d534e22d84592501511651289a725262a4aa13c4c313b50b7e22d82dea5030c4c94053b1a7622bb454986ed1b510eee5a982b707754ec6357824927621d9aa0bc1a9036604fa9d8c94927624ffe4d18a2125262a429d8cc610c76321ca4993b0a7e31bb48a853b198464ec4591863b184631845049233187e1e2c63f922ca7631e243c6838b24654d9600780110dda23fa5b1c4bf16c54af629680970a3e4e1c0ae849502f218c2955c07309e605728c9cabf1a162a0a895cb6715f1445e22b910196ce2dd46ab5087834a05e4a0b4fc595f63bfe54c92bd16013be60d091549def08c452b4ead83520f8a755cab9288a3aaa35cca8f0d7229e2742d3ad1a0b1b4c8b9866e967b2cf44ac4cfb8626205a672c38b1846222c8a883670db2402a646cc2318c2353c37191f51df246ec63fc4db055a05dcab285c0984f040c5a64b2b8022004c47f4a178d020d0c60049a1aa7229c247cca93151633fc54348f395722ac46fc8a9c915b4544548489f967a2a6222eca8f15c23bdc572433f87be3c3c048431f9292308c8a894db12910c6e8a88a8e859b0f847728013001e2552034c05f00d22baa0fdc0cf220501a60fd805f15ea2bf458389f9146a0c7c35684790d5e01a458186db0e2e0b3418d8a850ed6466c868894f128e13544988b73166e1d5c6dd82fb08020cfa18dc53915fa2bd431d8b0708ba2a6c29f8ac115ea2c0c36d8afd0c762c1c4fc89b715a24ec43b3842d084a25244a789471206246c4488b73189e3bfc0eb831b17761ec678b84b688bb39b457a8b030db60eac68a81ef2ad90b3658187170db627e451a8479007614e456082cd150a1dac8cd90d1129e251c216842512622dcc59b87571b760bec19fc4fb0a52232c456880b1a5e1172166cb030e2e1724a92852f09ea12d492e850080d3017c0fd8af515fa18ec58389f9146a0c7c35680690db22c9c0b182cd150a1dac4a48c610a722b040158bca859b0c7c0fd86ad00be2c1c0348b270db2172457a8afd0c761abc50b912b16563452034c5c9007614e4a138ac12a4a2a141668a5300d2035454d838511f10b3657e85c90076509ca928a850ed6254c3fa8947166e25246328c610a722b0457a89f9136e28d4088806915360c341c28f7f255623e40678bcb0dde2d2c41d8d211aaa064e0c981c080bf07ec02f8aed15e20b347268aef0ece25244a7894716e62f945a489a105a70cfc44842cd80be07ec356831f15e20b34576871f15e21f4c3b5894717ca2c945488c77226e4d92166caed059a445c57742cd95da172438f876b128e2f945928a9100d22c9c5aa8157184e4d32034c5c90076509c95b405f8a7201a402f8a4f0f622a0455e831f05a62bfc36d8af9145a27c44d787850a7e2b341668399037e548444f89a085a7017c57c87b1063e0b4c63f88f2979718ec5e54c7f8fa6428c63bcb270ba22d543cf4bcb9746440c32b48f385a6017c57c87b1063e1f4c646952f21450b4e02f8af90f622a04034831f05a614fc29c8acd164e058c36c8a4f145a27c44d78785157a0b3606a863b1a0a10b438f88f311c2243c4968e2518ee1d5c16683011a261cc440548f381aa2fcc6328d0b191e23c2169c31f0b92017c57c87b103f61ab401d94270f424ad4851405f83f60b4c36c805f13d21da44a4894f128e318448d893117ca23cc726941d15ee195c86887570a0235dc3d584d511ea0b3c8b688a11cb923ce3d8805f00d20c7c1698b2702c629f452589a713d2289436c878511e614e455c48f38ed225246328bf301aa23cc3b08eac91e71da44a48bf318c2345432b820111e5017e0fd86ad0f6211e41698cfb283a339436c87670c7625244a78947179631844988b73166e014c02c805f174648b43ab875529a631fc63b81f9059a13ec2948401119622b45a3880b08ba0c446f0c3cb1bc1339631d8ce499f707ec3568479063e1ec416986d9164e058c67d876717971c7c4a4894f18c224c45b98c87174648b4823875518fe080426a8bca91e710b4881806311e63f2a67dcfc1130e281423c8fc50c761d9c68a8949129e31844988b73245a1d5c3aa8c7f085a0a9c5e5c4fb210d0b4e03487b1063e07ec5e58e4d283a0b4c67d89e9134e29f457b86db0ed2466c8688d1518c6252426a84fd03f2246c280889122da100c1888f1699f7507429c8ce50f420e0c3b5941d1292253c4a38c6117e631944988b7317ca321c82394d318fe31dcab48029019255bc691842520224404a044ce594fe1b6c68a876703de25244a7891b16e615142a38b9518ee24ec5c4c27d17110b4e5e581fb1c9a01a43d8831f0b7617342e785c905a629f46728a4a85a7507467d8e8505a62aec544830d25913a163b3894717ca4ffa67dd2b527e10b4e3b38949129e251c6308bf3123624c45b98be5190e411ca698c7f18ee33ec52686db1a722e5474289a11f96287c21282d3232555be88b8abaaad3445c5264bcb807601a43d8831f03f61ab45e58a7d14961da44a4956926ca31945f994270a722ae469192b715260c3478e86531b4d55a652585bb0b9a339667d8ab8979707ec356831f0f6201a401d8ce51796509c9b24bcb8a721d9c4a38be50f420e0c95a871f27fe) (ReplayFast.packedGroup 6 0x3d2a150c2fb0e46371a091c06902460a848438f2317d2168c7d2951b0d8e2d5c1e98ecb042a526c3a443d3824601a415090871e462fa42d1951b0d8e2d5c38a853f0a8a1d9c4a7894712624af403992d30b72050c0be87a10db20f4c9d887f126d90f4e35483d28d8f1c24109866e8b4714fc29c812300d20a848438f2317d21ef43e286c71896346c35990b11852198c3838797248e0cec2dc8e4f01c645d428985a2a1631514337821527b5346e3de8c4b0f8a086c9cc866f0e0e1e5c9238e4e98972d5c3ca8d1a8d8f01a43e283bf0f7a048c15090871e462fa43b38949129e251c4a98c6512621fd462586c721621b64942936d272e52a49d4528595262a5438b93b0a1631e841c192851e764db2363c5470a8a2d5c3ca866f03de084c9e793c1011e1b1a625c06902460a84843853f0f8a0efc7918be90d5242c462592bd028601cc9cc8e4ea7631fc452b53a99f1229fa9b6ca6514ce190ca9c8a54a5a7145c26452478f4230a43319246a5a32bdc5b38a66a57b30a43d0866f05820ed2942cf3b14ad491e0bd833aa4532b2c5b48a4c87a70f4c1e08c4b8ece312c4a783d3111a2dcc6ca939aa1632d5c3848be92a2d421e3e485c922c23e942a38d6d0f82463c84392209e470a8479150878a2e16e2791c7671292393476bd493151d3a164818a90968b1c5c564482388b636ea150c12305421abc37e8be90cde07bc7098769129e30ac4118947166e25246328d1929d5208e5498a57060655d2363cfff1a324a0a150c12305422fa437e956d0cde4c140f7821b041e1d9c4a48c650a8e23b468c893a8543048c03486ad05421f242e494fb22c21cf439f90870b7218ae364910a854301a4742873f0e7a048c2a285390a7e151c3b38949129e2dcc31582a10d8e2d14047820d2ac62c9c9ae9525070612fc2dc86d5028609f44114b4580224a143d09525076612fc0ae46c78e2a2a444c58a9314123c8c9418a8b11da25e433e818f03a208d400590f0854301a40918e850e7a1cfc315876712921514363901905421e845a28b26854348fc3b389530fea25244458c650d6e0e0c4488ed706ce44448588369054248a2363ca911e461b1c537462b8a721d9c4a48c650a8e15142dd8b570ba216b438286d528ca45cc15b88ed011e22549ae8fff0c563462914c325175e07540598167175b0fd41fb82cb03222eb2315c76712922fcc009944711fe230c017862a9d0b01a409185450a8e1ef43e289b51d0a409459388e7041a558a812d5251f9f12fc3684e85936a1d9c4a4888b077e48fc7429025164e1e5c7e750258f421b4c1c19024a413136ca7c4fcf8ece254c3fa89492a92222c4488fcf222329ec31d8a7c9f9f0e141fb8baf0376031c0c681430b6e48a41b249b596ae16b44da4ed787823a165488a930c7635ba315d11112a9048e091862b271a18ac0918e8524113b2e2a38517279e16e410a8fce9d0b1d9c4a48c2329862ce672a94e88c574ec409186a91dae048c59c8fa527621aa45f485470c56086c7658fcf293616e428b87488c5714fc1e985451d0a18aa7d2c097012a1d2259cd3b10d52048c59c8ed795f62c04556919d1f493b2e2dd8ced27d92ce69d886a902462fa403487c51672151429f854707a6023c742c20f248d390e4af915096734ec49cc8c6d07c60ba49e0820f03d90f4e5498a871516467454a426390760702091c06916721cfc1e993b104c61acc721853917d23a142a28547011e23e43378215024523e687d86c90b9623e2091c5450a8e023c39f87150cde07bc8b982130daa510425f85b700ee070ca8987b70ed20edc0dc8949129e06346328931018e03bc0918631247e148419487f714a93a160098eca96730f4c9d882631dae3a1459c4ed797d20254682866321f6172c0a885450b72151c366936d011d0c7e18f87689d0b01a41e993b104c61acc7218be90f8a0efc74294db18da1b6433185cb0a8a3b5c2a38fcf0b721da4366894903da308c8a888ec9daf1da44a4895318461fd48a88a5714de0e6c79d4e438e7a130cab2944125791ae639e8ed684c701a41e993b117d255b435494410a8a14e435c854704c61cfca52808f041e19bc87d8b458d9223e60a885b884c7151c03483d327622fa4ab686a92882151429c86b90f8a0efc74286630ece251c59b88f9274e023c36681ed044e098c7b58b3ba47e0d1a47ccc6d07c60ba4a1646b98a8a2fa404b809909ee1cf42618d050a8e14fc36b85b902ba1f1436c866308ea09f40a18163077e3f3c28f85210d722a643b38a83061a25241c2946c8d731d9c4a4894f128e254c5f98c231262313c3fa9151131627345498a09150e2a2454588f90ebe353404681a124ce0bec5a643d38d720f4c721876712924e3448d8c230e2a2a3c5718ae51d5e190c84486dd25a51ae69d886a907a614fc9d445a38b464b421e9ce430e2a1ae457d93b12ae61aa45358767129e2dcc1158947166e01a439e873f2436063c54c8a31136614fc567831304622cec1a5868307a6523a35cd3b11c8601a439f873d17d21d9c4a48c23281e55bc3379173168a151c04782150d7155d68928a56aae74ec47218ae917d201a439e873f0d6615143b3894918464064ab7866f2ae3083ca08556f8db243ec364878902a216ec2dc556d84323dca904d20915261c5c54a53ed8f121b64337821b27d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c29f85048d9f1a9c53586a5155a2fa4181823116ce220c615825304b207bc021866f14a24dfc87d425184a2048c1ca909d26da048c35386cea13b0944091839517d2427419887cb0f7a1cfc2a283e311f219bc2a39568a13b0e540918d658d4e2ecea008a8e96c750c454446cf95ca1b748588a8e84a314fc6b28123072a1a9c35282510a0b2b3c58086430d9d09466b28123072a1a9c35282510a0a2aa43218b628a0b50742828a9514ae478436e8d99125e4ec259cc50b09c214c2282d41d17662ce456586651b36141259cd09d16712ece36e8b388a0b1ea43d583d70a0a0f645d9509d8c863a7c4878b731846246c4b78eaf213a1b026b2c123072a1a9c3528be90a7e4dec6828acf155a29ac58490fb08ae08c4a298d6514a24dfe99a8ae8a6f7048c1ca86a70d4a2fa468290fb26f64cd449981230d4a2fa468290fb0e3e1b649bf8c33150d4dfe38f86a5266a1a9c9428e0b9516295c51e84570462341c7058682a66b0d542cd80e3038e4cd29bdc39502461a9c86a8be91a0a2a3c36c92858e3e30ca682c66f043a085414b84c327821d346824f4b958221362158aae872b14fc0918f4b072a2a644d98a3115e62afc567863b109a1f2c3de8715028a2ab43558d4514d521365798a311366048c584871f028a2ab435587ec828b10ac6fc8ca7121e1bc437781448fdb53f458443959e96048c3f68e4d26f6445c94289a313ca28845778ac715ea21349f486ab154a4e0c22b890f03b23f241ca8e1ea6f7048c9b6c3310f964c6e3de939924414a163f68123250a1aac68e89e795822abc21589e6a50b1fb468e937a8fdb3d2c09187ed15222b1c9428331077e0e2c189897714c61aac1a98aa517420f9e22b8a4901fa0f9a942cac7152228844f289a302462bd438f8f570d562a940ec948907aa0c4c975896ca2df1c7c5488a2113ca268ca2a838b18662c946408e1f0dea1bcc4b6896b0b7e36644458d130d0645bc1b34f57a80e2a423f6cf4b02461fb4355928506621f2c3de87150e7e0f8c0c786ed11e6263c5459241150d263e3768f57131e27445068a9f04e20e2c982c3011b8d3d5e3768f5691e71bb4544947b11e54a1609187ed0d56491e88b91758dda34745608f57155d1fb67a581230d62165c86f83310f961ef438a873f07c606a4a7d86370b76148437687eca23b3da452d5117a91a2a6a86fcd1d28c13d2e7a58ae8a16329845c28f689e972a3c7a58ae09657003c5954f818dda2cf27abd3bd1c353d2e376915112be3c8e31d8cfa9d9734745704d659a0e03f4aa988e89a370c4c88e4c898b3632c2625c5cb01e1300e2158337066a031c0f78c88976b079c01e414597e605142a74b8987aa2a220a2c1450aa52d8e52c8aa9150e35947134943976a327a394cad10e522b2a485caa90e522aba426d37f15e90d8e4408d9906c51b3e54c8aad222e29aa357c8130ec62dcc4438363993e4d3a138c3130c76204c3b1905516e610b4212867d0cfe3a2422d823516f602e458d42678e0e51d20a2c17511e1048e091814504ce2a5c57f82710d5e1aa4555853f160a1b7457c87170c862b346508457121e308c48d86c1160a3abc1b18fc884e3048c133827100d11abe0918a6904ce2a5ca118afe8d5b0c347c487f50ec5099e0a28be902462a5c57c82670dfa19bc7098a81070a1ab44bb8a688d5b1bf4337956d041e4c14a9142a18d9607b2133c267028a2fa409185450a8e250c107866f21f6058c36c86a9155614fc5668539157a2a5c57c80690f4a115c5828a2d13e226bc9e191511262257c71f88e3011a33fc2b881a1068217bc47b88fd16961fac39188aa84cf048c7ab41458d5e09240918a9700d2099c0a28271a10e2b9a133c12304ce2bc435686af152e2be4034873f16c6151429c853f0a8e2af45668943081a0a841069563164e4d7401d952507060af418983c1097e15f436a85b9094e09f40f5814304e20d941a8888d149e22045b442a192860744566873f0e7a3fb40c787150c762a5c51689f1135e2a04186838507820a8444790f10cfa243c48b8c6118ca221c6dc8f7f236607bc5e582270db207b43d08e590d9d10365ab85ad0e0a5192150c2fb046a0fd44bc8ba9112d099e0918af1081a2bfc36d8af90e2e2a5c31d86af049201a40a283c10a8a14e42a387bd1286099c13f8a81041a0c4c4488813121e247c33f8b89172909fe1868763102621bc48f8d951dfa050caaa4267957a2bc457f86db0c7628b44f885bb16ae17443cc8daf04164d7454095391202234c5d1855103f7035c0fd414595e22bfc36d8af90e2e18ec51689f1135e2c148a8838b1b8e257c4b0890b04ce0a841808e3b1262247c13f8c3f0eaa3bf426a840309f245b4464884d00c61fac0038203078a0514188931a881b1abc0918af900d22d8c29c85450a8e26d44a1840d204a0834ab18b26881b1f141df85450a8e250c29f8acd136a2af4578863b152e28b44f889af15020c341c29399111e10346258c03164d312e447863b0f423e0472c80771807058c601440d83a218ec36c86f10dde1e8436986d11f02519c72c827d096a01dc0c781631006344c41887df084a1032447c101019e437a206c7df02920d9422c840d111d300e6018bca96c7048c57c8af10c762c143768a97160a2cf659e91508b4716b45b189da87a70c4c1c591510782) (ReplayFast.packedGroup 6 0x4fa6ab08ab6a7bb205c15553dba9ce0aaa9e1c0d520a7414c15553bd8626224443f8f3c9e733ce47785397858201da981cf271de1485605e817b01d93d762c48d7c9b3f231c52841678a72048e0b381231b3e3d7490a87c704ce3ee43e08b350f36151437e8c2925a648840be9386a42b048c7ae8d9f02ce1f1c7dc8be916ae0b047b985049ebb048c0b38d9f0f8e48547ae85c91ada442c16283b5210e05f498d4f5d82ce048c6cf8b350e2a1e1498186ab0a7e2b8c7ae8ae099d729f45398a7b19d629c2981c1670246367c3e385050f822cd417883e3035e4c0c98dc7c7166a1e6c36485b8a607048c0b38d9f0f8e48543e08505247e0efc2e88ebf070646b46348a5724722cfa634d505272e31a4a5852d583fe4b82955ca7b0db629fa91dc7f114a948560b381231b3e1f1c8b7c61f0a09459e2e78b5721de0b0c3ce4d9f8246059c6cf91670f9a17246b682670f361bf4614850b82fa060c72785b90a1618d28b3c1670246367c29f8d058d4e533435286a717d234149b48ae306c75074572864306c625b4a704d058dfa341288ecfb904ce43ba705c0e31851367e09181671c16367c3e685c91ada1e6c1628e59076a1c3c0be81830b7218d426194fb0a6142de5928385173d3d767408ab49e733c744b54e81933e287455181451589388e85b854e9c17059c0918d791b3f0944571424f8db6093a6bcc7cd0b9235b43cd90ef09ce13b4a5992aa9acb187c653c7cd04a32b845758251151d0b7e16f856e99070b0c19a46cf95c22baca768a6084a31c7c592863b1e4d059e29c816715f62a4c09186cf190629f4186839104a22fa43538a6515c60cc43e583bf0f7a1c541788ca7263a2bda653c73d241e23e433781ef167f0c0c970425182ce2a4c57d8c8314fa0e4418686cf02462ae4576825106621f2c3de8b3f0d562a9c2158ca70e7a35ac57b4ca78f961ef4178920f035213ac2cd90e71495320e367812302ce2bec5498c8317d21a9c532825106621f2c3de871505e2329c9818af6994f1cf490788f90cde08549724c8382461b3c0b38afb15262bb429f86ed167e0d4c57183311742292c1df8ac9062603f47119150967f059c57d8aed0dda1b3c0918a9314ca09443e587bd0e2a3da24d0ce3714c91b3e0b38ab90d9e29f40b38afd1526048c4d08aed0d4e0b5a4d0c16715f62a4c51289e9134e048c3768dcd12be38ec71f82d70d562a9c2158f950cae0804439808d0aa616fc06791208d9f059c57d8afd1526048c3678af7283a1b7459f86a713412cfe091816715262bf457d86cf15ee507436e8ab9144a27a44d38aed1c9a2cfc3558353154e4b54215892d12d635ac67990270eaa05dc1c985251e561eaa59fc16715262bf457d86cf15ee507436e89a19ed22992367c16715f62bf455c8a9302460c4c1ea825113421a9479c853f15921b3c0b1933503b2292c5b4887f110a22045f98c23108625b4046907b1c4a0f5c7ac49a182ce268429f8ac89343059c55c8aed02462a4c57d89a10d562a9c21586ed06262bf451289e9134e41540ec863f0c8230cc1e9924b22a21c9c0ce895f101e38fc3ef80b30aa52686a378afa84a32b8c0b3c12302ce1a944d0853f0d4e2cfc19887cb077e1ef438a825115322ab45358acf08ae08c48b3868284a3048c0b389a104a22cfc3e5850502461a9429f83310f961ef417887150d4e2fa439e8c83150e4a0c70581a90b3613aa641c6a706621f2c3de873d194e0bc435283e311f206a433781ef12fa1b5425f85310c6a16ec6414ca794de434c52a4b759d02447259fc2510246059c353940d024635940b3497392e646ca4d0c53f0a72048c0b386a704a24fcc128812302ce1a9c3528b6328c24f7438f89a105ae295c5438231285d26865378a851f8229545388987139228141c58f5f078e30cc640845712da25ac70f86f50de616fc4718d99102e222c4018571045619141b480b70fbd10a649a848482cf14e40b3441f96ea280a0ccc3c10331059e29f8251247e367c09181670d56107c54c8af314d62a0c1188f5d2379107e09186ab1eae048c355923b083e1f043de83bf0e2a4ef220fc7cb2635059e6cf812302ce26cc5188af3157e2ab45678ae90f9635e40a2416784a248fc6cf812302ce2adc5488aa514f62b1c22b83911f922bbc8b783310f964e643de873f07c606a4275859b149203f469a41679b3e048c12886ed02ce2a2c5448a8708562a3c90a8ca682cf18ec4d0838b0dda48fc4c98a1113aa29cc54e8b2307a6257c82a90b91d2602cc0b3841f08522cfa90ac71524294ef6376824b14ae4f34537424b87161bb431d91511cee257c71d8d99102e30fc33f830d049629529d4c00f11fd4e86547931b8dda45444af863b2a92205a8b7cae1156a2a3c4d0c6ed0c7645444af89591c76386c4d04d9f8246367c355853f22de4c6a8bac42b20a945be88b9175156e2a9457a8ac708ae37d40ec85eb22dd4e0e9f9911727064e8457a49e793ce2bd2918c9b3146248c457953839a3a515a9bfc71f16114dee38f8af4a6db025ca3f531b936628c45798abf24632ab45848acf0e3e05128f0d23114f5464e8c98a50a16313cc389509d90e62aba6cfc25128c2367c68e8f5684a314e412843639b320d8c33246cf97d243ec6824505a6361f021cad41d0e2e2c0a128c123072a1a9435382511532)) (q (ReplayFast.packedGroup 6 0xf9e06a8b608497167492c40ef8496059c07783e715322bec5678e03248e2c249bf8b2512da220486acd5d16ce2944535859b17e139061f88a6a9c070f9c56780ef15322a0c1c2830d157e2bec4fa824b248e0f044478b0926e200044b6897110ea205c3fa8e41050a1f5a674c59b28590f9e12580ef07ce491c0b38e0315262a6c38f83cd0f5625b44408d9919d2295c6f1c2311bc6351a701c167049603bc1f392471a3633a4a3083d521aa29941898e371132225c6728be51c0543562a385450e3e0f541c58b25186625c436c87f50cd60fd410a910c9a37511c68d941d164a30cc4b686d90626432c9684d1b9606531c18990de99d3086c1a991d690c7166c1aa87828e53035471f88751a463d1419643e7a8da03bc125923f0e520f9c4c58a091526273454d8a6f079a33a21f3c16710c60f9a640c66b126f07bc6dc43e7871648fc4d389e9144a2ae453e8afd27b6532416b8a4b07ce0aac2cd835701e621d46dc832703de031c335813b038e43ea431c38b247e059c4318937130e27245028a850e3e25dc5928c33190229544b686d90de61bd42df88170cd6151468986450c8e083c926893a926f218c1c5923f02ce17b62f68937078e0b5c4c7897f92fe27044fe8ce98556220440b8027236524de86a898f14a5218e1c58993142227545608a7307821c7c67482ab1866137c43a86f529591ca691f946d0e52262c5048a93139a2a6c5378a95079a24da394d46d29de03bca23886315a21ca468d8aca90c7059c4c78862a88f2bf457b941d1a371b7461948639a36218c4d389e9144a511aa36c0ef248e092a6c7c6351b1e16e2923c1670f961de42cb83310f7a0bc428283e311f219a433593fb248d511e53e8afd27b6292aa17d3fb206546ae91f8ab11516265c50a89d914ea2b441c583c127860aac52188810b3646aca16c3570f054f6e1e394469a3748fc68d92eb95122a6c5378e93a33e28f268dc38b10c60f0468d8d5d10fe31948448cf514fd346e51d8a5312fe27044fe8a4d126f346c1554863932628444ea8ac114e60f0452080fd07cd03be57480ef15c517b606a90e70bda3a4a077c0ef151d1d4e431893681df1d4c125816701de0d54950940081df1d4c07781670b422fc4a0047538ea62a3a86fc643220d1d4e077824b02ce0e2c91f899f13c228745628a7915460f0422b85451736437c0f7852525c24bac3a98e42a757205c3218ae4a5a3220440b864325a14e8610a8b9aa7074fec991d48b248f45cc36a50df861a0e2c5cd81ef17564b8443b88752646257c3a88b209b7f0d5c3bd40ef951e059c0778dbf0fa21dec1a99400a033167483c4dbf81de2a3c83087d11d3a2ad4523923f11e5346e321881691e70e2c4cf89e1143a29e49d08aea85430d5480740ef951e092c0b382a1156a23cc4de8dbf1a36472c0778f5786ae50026dfcce30a6614445d94d1b896212cc871851b17674e643e248f384962ad415081670b3a1dd407785470a8a47dc95080930122023c1c593aa81df0f041c58bb301de15142a388f3247e0edc1b3836904fa050c68d87c513121cfc80c923f11e60e2c1b48143021a059c0dc808f039e06142dc86c90cd6083ca004d1b8f6e1b5c36985ad21f606340d481cc976748fca84895f10ea205c3218a7919ea2932479c88d11022b1446bcd5d148d15261ab900e8543092c0b3877b0f821ef47c5850505e22ad41f181a9035e15241a982450a8e15140478215054219aa2a4c3b706b2151c2a280ef011e083c335866d21f655bc20d818d12be16ec46b424b8a7e092c5678afb15e618ec54c854916123c9c9b8454984962bec5798a991766059c3e587790b3650b4528424b8a7e092a1f3c31327b5092e5d988f304962bb4563854915220c4c6df83e68a932bb4548838b1442268c5d985490f962bd49bd94550f5630cc640896d12d61bcc37a85bf11161fa4403883710da333644083131cde205c1b38ff9054a08d41a7454995da2ecc0b3878315223d5c1898dbf06ae0d4c5248a7b16d22204666424b91e62ecc0b3824b152648cc88b8a8b0f961ef438a9241150e165c5499431222d092e47990df0496269c4f48a25154e1bb4215887322a216fc2de895f1c7638fc7ca86570aa61d8431f864122a22564444838b07820f4c1b380b30a91092e86f8bb304961f2c923498f8b3635f2125d0df11e62ecc0b3898f0b36092a4c7c63b1a3a346c19887bd0e2a0bc44c7818f07c5437e5d98167285e437c376915112ca1fd42cb8e371afa299286fd42f1766165c0b393830f9635f486f5383a85e2ecc2cb816704971e0c1ab835527061ef438a824aa85f50bc5648a4b0dda51961c5878b28af257c4408d5ca88f0e2c18693c29abb0c4c6ae54318f961de2a17c63b1766165c0b394310f9650bc5f890dea863059c3bc542fa47e205c4af93f091e72ecc0b38a8915722adcab0863b0dda2b041c587cb0f7a1e2c38a895f12c223cc71d8d991262165c32b867d0eaa106c226852109510f9e2cb859b07ce2a92a16c331077e0c4c31d8d16a84718ec8764d1b955e2b4452984571a354e861e393c2a0a34024828836897672ba457193a128460d4c5d9542395c24e840b3877f156a2a3c57186ed22a2257c71d8e1b187e2a8c0f7859d29014e8657093a115c550366a38a56a80f2ba45708ae31a3a2baa9f6c30d1d25) (ReplayFast.packedGroup 6 0x2baa091c01d156a048c2f38609117a2b140f2838515d21f1c7c588f712c6115c70687150e2e1efca7486fd275a0f8a4b1c97714b125560078013002224f20f2cae90f8e25541c289771402260c4e281e514c5255674e8ae115463a041e0842b19fe362c47088e90b7631843fa91ff0cad22f600e8ab50bce2b1418688bd11fa27f44e083c1245523f61c2890691ef0d5c73e467580222552338cf391611048e54785e7156a048c3388ac5061a22444708cff15463d5c8074671861a3004570895916450f0e4598ef082470e2c1868c0110e24432068c0d51a4619c4195401da7de03bc57c8123063a0f0c2e4801d0c76190c5788aff0dfa35942a2910b24924fe200ed3ef078617240778a97061a2be400e8af101a22bfc37e910b160e09fe78e871f24ad034654b8af90d6e1c5c8438817160e25b4592401da7de0f0c2e4878501de2a5c1c2830d159a2af457c8a2d135e09fc57f8675160e47143e487150e7e1cf40a28fed1556063ca8c81d10d0a293c06a8cf510ee21e46328f9f16d62dcc62e88992412500c33e801d11e241b406846858b3207143194675863a428a13fc5c9152e2be435b86db210e09fc1e38b06878703bc3428b0501de2be454b8acd157a27c451689af06da035c2df8963014d0db632386450c860db437a830120f6257c4b0895911c624c444486750ae215b43f5928507851fae28484fd0eb50f0e0d085ef11ee23f441987eb1ff20f0c6ca46758cea22aa1b6c385061a0db42de886f1fb221c41e38c1e86db0e141868cf712be256471f88e311123f2c3ef883510d20db47fc8149033a15ba7ecc385061a21bc3f48d1310e221d441b8865168e2224627895f06da3fe47ec90a5285946662df855090df344c5a380cf064d1a160778abd152e2c141868acd112223844098b730ec621bc6008959102e0e1457c89f1145a26bc18e878b185e029c36c84df28b245e498c87e91a2620dc4328801233250b422d8509214a1a147fc91c703b60db2a16c3850f1630bc26f830d285a06741e28d94a3330c3444888e10ec621bc2b78ff9233150b62f788f711fa2d2c3f583c320113cce38f8f32a8071bc41008ba2a7df03bc57353c3960a49645784ccd87aa33329d5c39b27850f6e36e83daa39b41ec8e643718dfa0dc27bac7cd1ee90f9e18583e699c314e467053918e6e1f2c3de85f50bfe1efc0db8c6d0d2e483417486d7275a139c0a3533f8692040c080933ea4c346ec9304bb98a122ee285dc0a52175124e2c08492a2ff54748bf4027806a009a168c0a305a14e2603895369eeb16347ba4ca588b632924abd1bb12ad4cf6009933ca5630a5495852f583124bd2952c07525494a7e118929e80cb0a540324001863a00029b2c01326c923e62fb88f8a64f006499353318c864cc29c1c30b1aa90cfe39f833e872b19cc1ca51c7861a51aa694c35f1a5147162fa9160899f133c9f7516d899e45b20d2c1a52389465e20891969ddf0b148e34d978142028c1fe4d658dfa19aa00ec723003a19fa395c72116351416395823527210d8e91f881681df059c07783631aca14fc2824d658f9a17246bc8d6d0f363964593817d03061de42dc86350b2e329e26185308a0b2b8c07783630a0a329c777816724b235946cb531b9bea2a9292cc6fd0cd240669c1866a9ddf059c777901902ce03bc1b18eef18d2329c5478f2395c61c7c592896d24b23c8c56352598e3e49645924eef994e03bc1b181671dde47265478f610dfa19ac0f78b2512da21d468c8a789ddf329c2828d9795c248fc5478d29275e25b440b863b15c5329e2828aea98d31bf4709866a86c714fc28291c901de31a43e681671b2e0d54777941d06c62a4c592831312d6329c6e992e4994f39344484363a392365c1aa8ca7201e329c0b380ef0a0a31a43e691c91b2e3bbc7d1821b06c5329e0778505194e31a2777ceef26d20d549504eef84a22bf26cbc0ef18d21f34547850518d203bc3e68aeb283a365c6948b250c9a25b44b588751102222c98d8a7d070a00048d98db90cee3bba98dcc6901de1f342828aeb283a2c944b6923f2755472629f80ef18d21f3454780ef18d21f34562850501de31a43e68d2923924ebc92cc96d1102235a8e4cad115fa294c5818643239149365588d5d148149165688a9b14a6472618990ed1ab944ce273870e9b7f08743354d97a83a393491f913298d303bc634850b8b9235e46b6879b058a396428583b498d31414077816718d21e6c3cf83830ef6365c133911d185205f472793cf1b7e0d5ca0193de9b7f48fc1ac820f156a19b420d93889b2f03bc0b387790ef61e6c3cf82c50a8a14fc736870f170213c4276815d012e11dc72c835506a64722634c0ef02ce173c2e88c69185232da634c50502ce31a46578dbf26ad31a60778b570b9e16ec2828c6922ce43bc9bb8ae3151e45bc1ca9369164a25b471f8d970aa145be9228ac098d316ec7268505247e2a3c55a8d29112230044b588d3275e154452980d51509141607787c722de03bc0b387c70a7e1dec59a87c105e20efc28283e3035e4c6c2e785d10b923afc5938383196e49341ab8c69151d493691f8ac5156a29e41f38a468a0b03bc3e385049d2b3a5455840ef8a7e03ba923cb6714d5443667a8a46a1bf139c3344dd3842a475a5accb591ba5380ea428d3f89b623c25b0cd3f1405))) (q (q (ReplayFast.packedGroup 6 0x50746948f270f6523f672687cd26e64da474e924491af03bc2fa88d70bce23f43b0863b15e62bd451089a3071632f492583c71de216f42df896d12d6308c44590091a2620c44328ccc91fb03bc2fa85e726062c247c08af491af03bc2fa85e715622b0455b83c711ae17243e6879b0c3e1b6438f90111c0e42b44b6845714b6220454e8e9d2499235e07785f50f5f4fa4560478381de17d42f985f70bce261c5028a7d14e63ffc54282c9078e1e0c3b086430c8e444453f861715063f041c58cbd24961ebc37a85bd0b7e25ac689888b10ca41a23c1c0ef0bea2a142f3930286c71aa495042778436374c12542518dfa384c6348be90cdd092e13d827705c2091a068c0d115cd06d66cc866481a3034457141558c8244c43ef8d13106a0e1c80340d1951e0344321863b0ec203bc2f3801d02aa29e40da8ae11a0a31a45818d8312da092c96841b581de3bb42f386430ec234a45758ae515d23bc4672896a82ab29e40aa87c70c3e4474726415581de182430385e7158a0554321876115ca503c57483c10e7e33944b1887f11ad055631d8ae081a32b8c547801d156a0d8c07785e701a2055453a8ad1195225b44408b6714ba092c1284155803a2ad41b180ef0bce0554575929d062636820aac01d01de2ad41b1815501a2179c1258aeb1e460c4c0da88fc84970d4c0778eeb1a0a086c6e9824704e60af419a41558bce092a068c36301de179c3e88a7901a205541aa81b50b3a51843c186a51d9653f21b1c3630f8e2b143c2899f143a29e430f911d06262e1457081451b4a2a8c640c3531d452d6645e8a4893ef15bc4bfcb7b169122f66bd8d931ab90d8e07785e715d20d8c56283131c8e115c551436386c65002400d0d314b90d8e5628a79189216746c68a4684972a141b1954682ab2b1418988fc81a3291c6c68ac480bf140437284b6803b048c00e81550bea2c1c02f8a97061a2af457c85e7070a092c31d86430c8a191c5788aff117a1e142e486fd278615143cd8f010c32187416b8801096238fc43a804b01a2293a45ecb07078e0e1418689f1145a26bc582924b197a3bc426f85bf12da25ac43a8c2311164024437424b9e722c1a0aacae7024700742f381230bea092c3b08155152618ec32186450c8e2a4454a861715322a6c5448a091316273438f87a912da25ac43a8c230bd9185e2e487cd0dfa1e6a2f6c39b1642029c67b917909be21ba1b6c63b26362b1a0aac7610bea17cc2f3831d02aa17243e68d6d0f360e0c1628e59076a060c1b68ab915fa3bc416b896d10ea33d4525859b1d3a4c3a1b6c7cd0ec218ec32181e506da185c29886390b36320445e86fd0bd922f631d931a8c2f07943e686170dfa0b5c74e8c0c8c2f4dec3d7896d05ae21d474e88f286db4e3c37e8ab683cb2bd437e8b0282ab1d842fa85f30bee179c0f28155134e28949078afd15f60b24a648cbd24961eb42de85bf12d6308c44590091fee0cae403886d054905562f385f50be618ec321815506da3bc416b832b12da1a9c471861728ba2b3a30bcef112d6308c8a886d90cd24feca3c8acb0bdb37d4554436d83ca2b444fc89b7146a2c245578cff06da238461180a6865751545638aa519ce1eb20aac63b0bce17d40f2831d076e1d842f985f70b2e17b477882d712da25ac35588751846222c45e86210c2e18744bf8155070a33d4528835724d505561c891510db219a4335843d21c610d40f78219041e12c419580770072031c0aa818c92ff191c322863b0ec20c745799455144227944d189f70722027480485bd10dd22f643a86ab063a3a746948b59117a46ac56748bd917a0e44394897e96b32bcc1c888f28bdb2c2457a83850d4a17b233ac621178d0f0e01391428497007409185f50bce092c33a8a928497007409185f50bce092c1e14671aa5a25b21e1ca9b063a1c7c3d4836386c625b2125c01d024617d42f985e707861f342e4879b0f3e0b141c1831d1cb20ed40c1818716b2092c29886390b3619c4640c30d15a2290c38f8cf518421eba125cb59061a30043b1889110e2221c4b5824b1902556a125c30d0496260c640cd29183f1c7c3d94b5995622b041e3871f0f6625b44b888811b321fd481c8a5b16b2327c54e4b598496493247ec8191122210c4b58cff11f90f0e00e81230bea179c1e14671861a391c22b8f33155d0f0e186867107862b424c1ccf514a519c6186867107222064600889110862564438896b19fe454436c88fd1e721bb457a86a5190123f67788aae91e733d452441e5861a28444c98ac1157e0e1465e83c724963bc426f896b1846222c8284123803a048c57188fd0bce23cc0f28a8a91e723cc56249778dfa35948b986d291e723f4321863b11e60c748308aeb15c21a9c8e48ae491e70c748308ab50bce23cc0da8aeb1bea2a8a479c761063a2ba44798a4691fb182430388fd0c76190c3e3940f15c22b9437e873f275a1efa47ecab50c12181c2f38a8f158a23f4a078ae90c8618ec3b08ae115ca1cfc4b1d40106ae0f048078ce51546238467f48fd95d22b144f0899f143a291c1b685bf16b122f647e8a508247048c57146759e722bf213fc00f002619d2091c123151d079654d871f1412262c18583cd1b6225b444088e31a5e0d1c1a4856d046a08cca474123824607920dac59d00961aac7898611036a06ac74b41e584fe) (ReplayFast.packedGroup 6 0x3af4035876501a202b411086cf189a39345718b85225a298248cc0ad156a323448c92d8991b02b41a98ebd00d61d940688e4d12324ddc19b82171e3a53640398159018248540e58e9715c2300c55149199d7a01ac3b280d1015a08843678c4d1c9a0d7c1c191d909962b8448c899f13c22e145728ae9247a33cc9578e77062e0c5421294cf17392466124831d15c62b9438b89191b262874574878b1cee32342df8d6b12be0c044878425102e200c7448fcb862e1f7a367c3ab0f8e1e743cf8e6d16ae459c15c91f90b890886035940700d60884056876501a20eac96c86ce844301ac11094069287250c57e4f81956e2b0455d824f14b508862a3876501a202b41d58ebd00d63e047e581570b8a088416185af19251b3e3678ae293df27bc57a4fcba9b20dfc03a8071112650a27c0c76501a20eac1a99377066e085c5ab8f1d29b2324c273921509da1d9406881590a8a4f042da8d8b27893af63b280d11d7a346c7abd3e71e4f06c40088ee5187d1ebe3d78ab89d7b1d9406880ad00d63af4a038295002a0eac8f292d906fe055c59385c5289a557275ec76501a202b475e85450a8e53fa75ec3ab1d7a266419a83551e4d3af67ab82210586513475e4f5787560d4c10b833716ae49f4793d215186e25162a293c12a611e5638b878080d71d9406880ad00d625143ca88fd0a8e3ccc10a8f430d4a2fa433786d91eae0d545c28a47253a03f47934f3980e63ce27abc215066a0e0c5c28ae9260229827a1c66b0cda13c4a148f3980e21c42799c5470a8a24fc4a688fb282a4b92793cae3287e24546cc8843125e15c422b87f114b125160d8854511fa151c12289451e4708547b14f1da3b201dc0ab94d89e27115c70f93e080d73c4c3b280d1015a1e5447e8ae300d6250e5848b0314da4fac1ca8781a77624343f8406b8f0223f41e6806a8f031f441aa878115d650745718ae51546190c1e689429e2702b43b280d111724f9a035caeb253a291c03593ae9ddb0d546d2d1d923b60cdc10e80e300ed1e0635287809173085414a94bb0e021bfc9374795a23a0eac6d285b111721e542e890e929c922e61d58c9318521c1c384815724de30dc866828f07d206dc04b8e4e8b631bf4874837d8cde00ec33540ad815a2b120f2c5b106f902b65718ab5015a1d9406888b903ca29e438f8aeb15d20e6c50e89e1133e1ae439187211642257c4ac887511020c2c6978c01064e203c32286471fb934162618d0483cb369438a864d0e2e1c7c1ca81e51dda1b4436993fb051a0a545ad4eed8dfa36943528d650cd210f48a092b5287922e645c896d12be02b453c876501a232d45758da515d21ae45904ecba1b60a62751c3590ef532961e482fb07f522e653c88b91b3230c45758a1d133e220465284cc9863116461848b994f21d9406880ad1b4a2ba43b280d1015a2ad435c88b912ea298235cc6d90dba2b940d886b91b06503a45cc39b1b3222e43538ecb06ae152455184571d3e1a0c5728227036209e40208ea30836120a765c39b0e52291a751c8751e8636e21e1c30b07862d8a740c60907c21f0273ec30b19e93836a6782809c0f308c8844da58f8e321e7dc8ba984ce4ad2056ca7915c22b8c0568aeb175225b45fdc3cd275d2ea631d952c923330d45fd8c868f63425c50044cd86160f3499f40ad95c229e4056876501a21f1c6c68c770db22ad472687c70f4a1e145718ac5133e278450e8b8515ca05147408da514c20c0c6fb90c1120231841878311175224644968dbb1dfa1d6422d8459099a1ec26d2cac5143a267c1248e9d148e0c2c07e8c01112241547e4890110e22094470842d08b6500c7be95670add368617d87569b2700dc019803521e5363689b879a815b29e40568ae89b070f8461f40ad815a2b820d8cd8302b606c261fc159162653c24d0c3df1dca0f8400993a8815b268457186ed015a1bb471d863b0cae30fc71f89e1143a205c0fd83112332440a6c5c59d1afb1aac6be49a19572268455b4d838e7e0a4c19f84c50dad346e261873d1a0b2e5c9e742cd87be0b324d0c63b13422c8a673d235216130be38a8f0e96c70c2c1e693dc934354b44af48d7861648f2431c4c5052a023a3c1d55f158d0cae07785f50bee0cac5498a6f15361e0c2f38a8b0e3e1ea44b688e319fe2a1c3528597110235ec51e835510c618845e388d700961d8452b82312285235e6cc92a128191e0e07785f515362a245498a8b0bce2a4431d87830b921f343cd879f0db21c7c87783cd225a490427884ed1c0e295c543844d24391e0e549911715310cae07785f50be6179c3c188d712c60cac57e8afb078e492c3d686d912e21fd4a23854528f212fc826821b1341258e3e6911c8657339c07785e712c617d4778896b1116308c4b688810ec217cc2fb8d2916c6341450a8997159e4bec61791510716029c80482c90b7a0cac1b34d058bce17d4778896d11c6220432185f319fe34146c190d50bce3bc468d896a9b071a94353934e9a37308c8a886d92a2134165548b010d4a346a673c0ef0bce4c0c4b14b63957e49345b1859b199b1a9c5f8496381de17d44b14cbd8b2e26f24b1d46111fb0d4c35392a091af1e0c07785f50bce235c57e88fd15f617243e6927b1c9a4c0a47ecaed01de17d457e85e70dda492a46bc78301de17d42f388d70b921f3493d8e4d11fa)) (q (ReplayFast.packedGroup 6 0x179c326826d26e6009c48591d9154e003a136c28d21f61b5200dc06b08ea17cc2fb85e7003609b49b989e7267a313433283830b6a2a9a4f3c4750bce09b49b9801b00d61f343cf838307560db49e893531ae638ec6cc939b181a426454f8907147d0db62cd91290d621de2136c4750bce006c03584e10f5e189445c836d0f0632a44b688e31af6249c1aa859b0bee15142238cb10c3a18843bf8bc70d6209b49bb91db070615f436c866491732bf45688aaf15ea33fc8ca8e1a86db32a44b6896b1c76308c8f0830b102e0db45918aec89c31f343674027804e32a427088b912da25c426f92750f0e21d444087f506160f344d691b31b72074c1fb95291792480c1028171260d19d61f38a528ccb32a44b6896b11c6308c3c5945e803701ac5b184750bee179c33a804f00364dcca0e901112da238c6cc89e721d21994a578df522a5279e9b9901112d6308c6f88d7309c222e493a87871d5e303245cd01112da25ac6cc8c2326b1006e110801b117254349e083e88ceb01ac5b184750bee179c2cd89e7248a01449b9802720222ea465883550ce92ea64b58c2312da36649cd9459135a299a5b1c7cd17521e7a4f3c06b08ea17dc30b82211dda006e2a285470b6a16cc00d8b9700de2c4a49dc5a30cd2139c03b47838f062b22493ca4b1a3a292248cc5450a8e541c48c85b89217009c03585bb0b8e172ca20852b09c2373c57e8ad1155e4d7c581452b843a50a2270cf13115d009e5678afb16122ab48518b00803724ec4a6893d112a00bc493801b1186250438f8457079a2d8c0138e6488eb13840358d8d08ea1ebc3128e39189a279c91893bf0706151c1e68be9281225b429592d9121627bc21593429c731ebc31285450a8e53fc14a8e3900de0fa436b92b10b6e2a9a71cc5470a8a2c4c7878e830b6e1c541c195070db238f471c878a9c7b2bf45688aaf24822bd223ac4e100d611d4a208e3d07d24f0410993549e2725b44b58d99184646a271ec06b08ea2d6ea31944088eb01ac6c68b5b09c2151c23a83bf0a560fa49aa8215041e38f4a0e90d317d21eac4b686dd11022bdc4d589ed14520f0c53f4be9a83a50143d5452b8a8a4b9449f893d003625041ca8f1288eb151423a854716b61d14270806b1b1a491c92481570b6e2fa41bc8289051e01dc008852b0b4d2fa62a2838317d20ef4a558d6b00ea41325f4c8fd042a3e8c5f4866f0db24f649ca92310f1549262dc90db07024fec14781e9002219bc25d8710a48f24fc49e892700362504851c45721452d6e0358b5b0b96510487d944a96b7151c2a28b5b02ae16dc87d950696b701ac1108545088613846c685b9098614c45ad83bf267201bc1f48293275a4f0455381ed21f6083c0c186310b364a725adcb132a1a436c1c086cd16b5168e33682c30cd113860358d8d02b213843d786250b463b8c72689e7283a48c49df8789070616ec2a3951d274a12f4039808f06f60dfc0f483bf0b8a1eac4b68e3b102e0c2c8f0523192b22f94457522b82b2491ca8e45a389c2025c04a874d00d6363461f85a3210b15140ac8547274e504443192b106fd3ae60d48097274e42143184625a4622bea270c06b1b1a05649248eb9245618941df81a924ae24cca0e87ab12da25ac6cc8c23286a49ac9d393a524a2138488f462582b2151c08681b90c4a54749d293fb097a139c0478f5b9eb60e02915c06b1b1a492404b80950e9a05642a2922b048a30fc1df9411253b24cc14a88b90da60dfc0f686d9070607bc720878b24fb257c4ac887517ca1eac6dc8fc09c832b3c57d8aad1c822942915c5450d4e55c45cd4eb980d6363492481592456495c499941d1d720efc0d487ab12da25ac6cc8c23286a49ac92393a6a4d716ec2e5944119ee1e342a380ed27360e0c10e833a9d7305642a3810d0372070c2a2838121b6023ca20807703d254742738eb8a4af1a9c928944104323e8a928c1592a3a4e949fd90dea457025c04a874d044248ac0e190fb24da01da924c09700d6166c0e2922b248a0144924941703660d5409c92f50a8e03c2924c06b0b3606b60e281590372436ca2081ad248f18c427093a4a48b0d5c46f522b812e02543a682210a6218c42e5944121f649b26c6c7cd0b9235b46c683af256a13b45c086350c5e54742cd81c89c572afc7158a72a43b1bb457a51c994fa2a149b78a82a35726ac4f68a29169946864d189e514422d328ccc4f30e21459e2798668a283491c54c4aa7aaae0dfa485caa5154e242c2138a58a26f2afc5288a8315e629ac4d28aaca22f1e2c57286e315c1444651f8a4d23422922886c0d5023d440e1cd8b9ea1e72a3c55a8a4714f20e1467a50e98d4e0d4c13b50e395c22a8c86ad09915c93dee7bd827880d714fc03550d396022a0c57d952714d542c65748ae528b229e2856cb011506431453550a3879a1f62836c6d90f2e49423ecd4190fb141a653286db0fe141464f7941d1c9a40444b58fdd001625c43fa83cd2a5225bc498896d10ea38ec36d923b0fe21964779830b1efa27148814fdd95ee109c5334fd98f4213d495a4f1d8cd21e8421b92b49d8317445ab8c291d813af616082249b830b0c1124d939b8232a26b5c2c50779323635587788d9f31dc6c6422184421b3a48cc15721f51b3e37f84bf279e51e2110c6ff2a6901ae0358ac4815b10948dc406b9232) (ReplayFast.packedGroup 6 0x12a4123846104da18a45f4915316b918a63e685c90f3e281c1d6822526aa4f02136c06b003606b4123846109520efc27087af17d22d74314866504da3f04590830b0736257c43a8881102e36e43a2863b03fe2992332c6d9275918a65ae83bf07d2025c3a690850b765104146862904da1e247e0895f12ca0c2c718839b1c7e21d444087f513d60c94019854f0e8a54a40fd46298db21b4a123c4a9035a0efc00d806b048e169c46d88d727660e6c92944a9835a0efc035801b0b2e1a945b1866517d224dc3148671281216ec4b6896b120e220461183e9235202641748c910f160e0c8fc919500324d5423b8aa70426055c03b852f087a12a2648d2750dba26ac4f68a29078524de57e8a8514da24661cd8303046225ca314c3bf0c524eb436c90fb02ae2a9c1c1878b12be256443a8be527821eac9aa89371f8118a611083bf07d2091404b85f702b215143a686290db21c04a208919269a5044366838303da1e2c0f7927c97d32bec5848a8314d64dfc18582311a8119960358b63003606b41df859708c2169c33288db0ce216ec48391e107d1241e2fb81a92455236e5608ad1150a294c45cc39b07cd19c6a04944912d519968f0822100d606b41df8b63003611842d383e9012e17dc0ac85450e9a18a436c870128825474a08934d0d9a083c1c181ed044e22e43c5895f12b222045f287ab23663f02314d44d28822fa22d3cacf13662c245188a8314a2169c5018399072e21fc5f98e03232511862cb804b06ae505c1f480990c5109b63d5896b12de308c498878b073648ea0d6c01b00d606b41368461048e19c43f68b5d124e0f343c18665189a5074a04896d12de22044988a03247519c60d6806b0036118412387af04da0b2423c824911b61e0c4838e4d0ce2249c1e680fd281225b44b58e3f1102238c40b8c23001630d45018e25214a15c484783152352281458d84590fb519c65418671115d241e0d6846100d6006c12384790f5e092464888db95fa2b444db8a3515ea2c245428a530dda0e6c18590e711b639f4483842d0b7e21dc43c8b6b12623174a0183412acd3246035801b08c2091c1368293035a3a9446b49bb9bd63cf246bc7830f5e169c49383cd07ce4dbc53e446184da025404c81ad003601ac23086290fda2d741e6866522a51d1657689a313ca28841e18a7a8ccb0a4c1bc85470a8a02448698f051e1d18a62cb86ab009633a41ab91e70c5a2f1a230c1ad00d6006c3e685c91b1a1e7c3cd86cf1d3a179c1c186d908c22bf457a8a85204629b2230d05122dd09b60d6801b00d6324412387af04da1aac12287ed16ba249c1e6878320ae5024626941d12de24c48cf923a84db01ac00d8c91048e06b42cb8dcf0e8a09b499e85f30a5a151c23094ff0c520dec1bc8e61051251043184629989a39341c192fd0c6216ec3148b0911ae2a12314d41d0b4e0f344dd45a7879a1992230c52d08c213042d3426d8b2e025c2fb81590a8e04340dc87790c5218b42dc93a512d209b26e7c06b0036324412381ad187e4cf426185470a8a53fc7418b131b9e4772648c1ad003601ac5038c91048a1fb45ae83cd20ae454e7268c4d283a50244b6896f102e24c489ac30b2475415e2a38f131d060a5486981ec9e271514a7f4c9180d6165c6be4a078f9a36343678e9d0be617dc7ff930d0022003c50342478b2e1f342e4879f075e4ad42979056835b01ac00d86a516c63c4c0d6854722a506b678981ad00d62d8c00d86a5048e091464881230a8e44d2123c1ad00d62d8c1234f139e2647862a38095013215140488239041e4d428d4ca7d28b22bda851d2791e1d3c4e00d806b035a2d8c35282471922048c9e78f13041e3ce46b5866d1d3610f412f80769e27368c9e74d6b9e7235aa648c6a50b2e17dc0ac8547021a06e43bc86290c5a4e94a8e843d04db55ac2544247987e048c2f9826c835b01ac5b1801b0d4a165c12381ad214632448a9815b21b63c4c1c05153a32a0a3c1bc838121a6055c6b5866a992302641498df105de454c6489194a2a7454c74151959e9e10d40485153a1a64d42851d0a31f152d8e2e48b62a147091435285970f9a06b485185f30a8e44d4136c4c31232172c1369440a26b454c8ca91a9086a10f43339135012546a67eb866ca32b3f5c3355153a2a619b43348f392955454e21a843d0126434c335913584be1c42869c97d2769428e7ff930d241e3fc4808c3cd061609e6118871f1a8106b62fb8c3f0359091e352806b0b2e012c1ab8247012a151c0879392848f09e4123820f1d360af413d4f13851e543a748cac7154a2bb4a508a629c7b44d45774e39a3b20dcc77784e70b71386e1bd837902ae056c44985c49beb3a443d64df1852639c26e7c1571ad5364e161942897d305642a3951d274a218c3694a079fe2004c503920e97532b3c55f8afb15e649045564a07aa4e24fa4f3c5a90701242e04a809905d6478c1c083792a0609d245ccac10ceb2b4433a8a848ccb2b3c55f8a830c4b0f9c52845ab80323d3a295c5c70b9651042a3852a8b53151c14784758a8a0242195d2fb12aa483c8da83f11fe1048e90d92fb04fe4c3450391b4803701ac3b2801b004f048c195401b80d611d42fb85f30bce006c2dd85ab0b92009c99e87af0c4a22e46c98383154d009e035801b0b92510423a85cb0b8e16a42d585f70be6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c7df830b1642257c2248e3b102e18f43298abb0ffb3e54554468b95c22a8c9ad842b079a4ab43d541418036009c29a85470246024c2238b6325e2144c7ec85b902820eac222d2d91c35050604b8e6d039639245ae86a10d1601443fe879f0ee21dcc0a08bd508892e361858a7a96bb1b34113823b1d360e0c5ae8ac1155e2a145818a6d15ea10ac31e81ff17dd2d7636c8b5d1f7e2b845c383cd2236299a5b1c547004e024c091801b17262d8c1d58e1a96c7009c04b8547003614d4049810f16c62e4c0288123088e2e3438a86890a2e14442dc8fd902ae392436c81cb0ffa1e7c3b881391c7a11143b0906d123624b489a47fd875a0dd43fe4b8d804e025c2a3801b0a6a024c0878b63172601440918697044e3a6c95a83af0976072c078851f09da1e6c3b881391c7a2e1c5608aaf150a29b452989a515e92e1e38c8b5c96c7006c2a3802701262e4c09185350d9a1a341138e9b0e2a0eac5ae8a85160629b48628af496bb0f3449bcbd51a8114d62a387390a8a3c3c0494027804e151c091801b0a6a339c49b869f16ba281c231848d09d216bc853874a96bb151c61f8fdb0026004401f8918926f048c013853519ce151c49b92110036151424684750b5e2e1c3a549378a8e006c61f8fdb0026235a29ac0270a8e1f4400d89370a6a1a7c3bd8a0708c61234274874b2936279c2d4815706f20cbca554a078d261a34177874a8a6b484429a8027024624dc38585470a8a27be00d848d088e11d43a589e70b52526c0ab85b706f213d49cb49378a8e006c61f854511ae1a7c48c803f124f3c3c39d801092334c54a4848d788e2524439d940e804f51c401348b98e322aea3a2cfad15d5009e01381230036151c3a288b90d3e151424684e90e9616a4a4d8379075a479411244e98d1e08fc0f584e9255122e600d87450a8e009c09185350a8a11c4223848d08ea1d2c4f385a9293616dc7ec91e51b8111d634b949103d613a2222ce3d14f229848608ae0804f51c400d84750d42151c3a28545091a08ec347874b012a16a4172844506f2009c1c18863956a2bac5628a79148e0f341f34745a6961c0c25f87a1171a16e223ac01b0a8e151407741e58d26478c34640ef8d4211c45c980ee824714fc00d869903ca1f442a3877b0246025c04c86cd08ea119c7c593cf19a62e4c0f387391e860d6223ac01b0d321d12091c01b0d3207943e8877b0a8e218c7c5812306b215142be950d08ea10f48b3457d8d323d0c10a848c88eb543421e86ff19c615f2091c1e50fa2006c2a388631f161a6464088b9246a3b7c09191990cd619a410784350919048e2a38c3f1d0611d409148b980361a6445c852b02b2478409148b98a8e30fc2a2812321460242431c01b0d321514314c4710c522e6a0f2c01b0d32079404b80990d9a1d1423392b90a22218c94a843d279e4ad474d486384764f3a3f6c5170a261a323a2c5470a8a2ed47d146cd8d1e146c3494221a64e4f3a0f2c01b0d32088436687450b6207923a2c6990d9f51c4338c52b02ae30a4334832b0f41079636786fd1aca19c43cc897d03ca1b52366cec10ce214ac0ac91e127f919c637e90150cd20cae21e92b48443006c34c822128e219c42d8832a8ce3151c2958157185219ac3348f1d27a618a65da86928a5716e472784e321bd0cae37e8d65285e19a2110c01b0d324c9c2a3854501df11c401e86928037006c03585f501de0cc41f087cb0f7a2e2c38a8d8d0442165c3bc877d0d4a1aac123852d0e7a18bc31b870b0b9600ec0e481330955091e1f083df1656483c90d8ff10c761bb4896422180d6006c2fa80ef1b1a08843e587bd0e2a0cc41f0853f06da091c195873d0a2e14447268c4d1b1e2ea42dd85c70b9651042a3942903de085c2958e3b1b321964748452b925e257c3f88ddf14cd0cae1f083df12aa0b34595920f24364bec3769240848f17d43de871507c20efc123873d0a2e14446268d8f175216ec675910912be38fc195855101aa4444525432b9d2a38aa110c221003601ac2fa80ef06620f841ef87cb0f7a14fc230804f21d20cac28b85110a56363a230c35517410886035801b0bea03bc6c6833107c21f2c3de853f0442166c123873d0a2e14446c794410a8a4f3c2d78cdf04260a243378d6b06fd091e1f083df077e3ffc166921b25f622e48da42218bea363419883df0f961ef43bc86a7048a0884288862f28824f3c109825e84430f841ef83bf1ffe483c90d89191fe1009e35583572425006e29f806b0eca006c01341ad924e294200dc06b035a091c23083bf0442006c31484a9128627bca0e940912de3f744988d1d20d118a63e685c907561e7a00dc01b035a091c2308629044301ac27082210ce21b348ec871300e252546c946cd8b8e12fca8e806f07d20ba436b4221844219c4380944124de0a4c366951d07d119c69d6944d2a660fa4a20854710c65472230c247035a118470d8383075647643f68671277e25645f288af128519c63f685470ce21b643a28afd15ea29b431d912d0e2a3c3ca954745879a1e2c4ac854517ca53fc61787aa8ce3151ca9a8f1288c3091c0d6801b08c218a2332c6430d8118a6352854700d62d8c79982151e8512a657d8b0914d62c044578d9b27751186110950c84db2c245798a6b049e2c02123c1ad00d6006c2cb8c48835b006c03581ad077e) (ReplayFast.packedGroup 6 0x64111869f0d4213dc1f483bd10c63af40f683750b72144c28b869690c70de41bd828902ae16dc6518076877b089c0f58e9b0702055c1de45afa8820fa4a31457d91b6006400a801b004e084c1348099012e363436687ed044e08ec0f381eb07d20e0474d81570b5e218c2be8d6b0cd5218e27b870b11e6111c1de8ca323b10ef61c18c4d0b5a1e2c4ac8be512be220471d83bd053a242c4318907124e25147a5916a920f1e2c4b0891f1262257c71d935b175239dc82385bf0b7a3c348dd8f4922d5218e3c5895917ca218c4f9892690c7218c9ad8b631e1a21cc1e68aae91e7165c233852d0efe48643188133009914d6296853491b74f3c10945a78fe229b2190ce3b0cba0c8440b429b956e2e34479426982464f3a109c53f126e00642d3801b04261a7c23888db04d20a6c04a81590e962dfc1bf426983ce07a4134869691b714fc49b80190036084c34f84710b4e009c6c68699189a1a8400a838311b60a6c04a874b08ea1a5c1df82270b5a1e2c4af888112164764a5b85c7120d242e43191b31f7d236e1c1853f126e006400d82130d3e11c40138d8d0b4e1a643858c4d0d4200540f382c10d2e510438a891913de148473a85ac842724dc2d3801b0426236c14d809502b21d2c1bf81eb0d1d236e0f381e90d1e09a648c83788427006c013853f126e00642d38a0708e2165c3bf80151b1a084c13491d907520cbc8e585c70a5e0a6c8bf8969096509a6626838304d23af414d80950e9613a434783bf044e236c431878b1f2e3efa134c23b019a1d2c1728f05123209a44854213804e165c00c80151b1a006c2be8d6b0cd619a410994ab091251040c186308ffb47d43fe4b638f1225645f289611262257c71d8757124e45ac4f98f8108562d8c5574ba990c61d5c7868b8f079a2c0a2d6c5ad16112d8e38c8aa893e7251484e8ac0928b1e9c65449279f1e2bd22d6c3cd04d9169e00d8937002a00642d3869f0a7e11c42d680110e7652422d6c01b004e24dc2d3853f0d3e1a643508d8d124e0a5400c801502b20dfc1c192b10e2a1a245b181ed1c720e9caae45a78036009c6c68937124e0a5429f844502b20dfc1c189450e2a16b42d38e392a6a47622d3c01b088a06a40d983bf003200545b185a711b6218e4318a85175229ea431c9f31752218c5364ba98f5625ac59fcc231cf127ce57a822514c5236e5358a8315e632e41858b3e8b4f08ec74b81ed0b4e07bc46d87ab12da25ac43a8c230f1636e44f94b63835206cc1df801b01de01445b1859b1d72312c09c4b63a26e236c3d5896b18461e2c3768ab7158e29ec1f38a488b5b006c4938445035214fc00c80150c5223e42cb91dd0cd619a42d681e70c6212243494945852a249c222815906fe06a429f8019172e1a3434792b10b5a11c40f3866d0b2e25062448630924f30fc4934937804e363400d89450d421a642a2854713c625344a088ff11f61c5437688d7077e036a46bc5450a8e023c47d88ff27821bb44ba83031ffe371c1c18e1a90c71bb488d440d9dbe393c15ec0731db908964d687aa8247130c39c8b96804f009c9b3840d00360af434c869f0d42009c0918019002a0efc112891915d214fc2388ae11f02524434b815903d60dfc1c1911712be2a8c71d90d4844b006c15e869f0d321a840918019002a009c14a853f11ae05641bf92b10d1207b416082251c7254ca15ec0270246006420683bf003611140ac87d10a7e1de415e8919140e1a3c238848b0476079c0f5866d06fe313413683830f1625644b28be50fea2b9484684499e7629b215ec01b088a056404a83bf052a0dfc15e8449274e3bbc36a444987061f4400d87790a7e006425f91d916c64ac438a844908e2167443144498d262e4c113893708912e1e5ea834696c71dec3bc8019002a18a47c58359172608ec107849704e9048e00d81230a8a151c24641238a8a151c29f808f0245251600d86758a8a151c01e444583ca31b45c5868e881b009c1df801b0a8e251400c853f081a246422286a10d321a7c028847129221a5c0ac81b30352089c0f5837f1f020e0c1d783ab256a03c42e785b917021dc409c8e3d170e19d2222c0270036251420689190d1e31b40ac844492330bc43a544458036009c4a2840d077e089c11d81eb06fe0e0c1d592b50b9e14ac2dc84b5088a1126542825f14d911165708449088a18f438c891896bb1c6436d863d12331afc9fb87aa881b4a3c20682950f420dfc0ab8b268fff2b8458f85528d1704340e781b8807b00f401f86928a6b119c94a414195e629ac3ff8a828247151400d93c1007e278c48c941f11ad009e29f80270036026404b81410d3e334c39c84670246151c2a2809317262bac5728ae1079a093c5304445888a29fa224d2ab15c21b6c222c3cd14ce097e18189728283009c091801b028216ec12f9471189a2bac574878915c2258448f85af070209f45518873230e2aea12fced32a16339a0a0c0270246006c2a385350a8a024c22381410e16097c22492f10a2613d48ec844488932ba43858c4d00362e4c70d838323b2445c25d84f512c2148449887450ea9097e091801b004e14d45758ae915c21c2c6268545088e151c0498b5d25e2144c27a85b902ae01dc1448379070652ac88b825f12b208ec5f2844919521a2c55187a708563e025aecaeb15d22b84626801b1726)) (q (ReplayFast.packedGroup 6 0x313c2b68ac493ef2af455d8ab727aa2afa2dac63d1add14666058ae884cb099428c853900361d0c34c8f1d0d1d146657282650a72006c30281231f6214642f385b509d22a3c56288bd148d1ab615683a48b6b2a3c570863d062627dc55145198e86179c356869f151e16d491f83c1197e29d45638a5d070a146265fc3c1197e18f43478a7b1e1a089c1c28972997f0f047238763089a221c65f86908d5b16d491f86ad14e22a948608a588d5b1ab431e8ae08d5b48fc54789f714f6298c1e086ac93ef1b6c8ba45b58d4233aa132cdc10c0a14e413285b501a109963028ac515ca37041328dc113ee179c50e8767128e313c2b6856f12922fcc61a894f16e625fc57149f79b8214e42f38ab91662116c22c87671422264c4a7894716e6313c4fb497f977611644bf4dc195ce16d43a186050c12181c7b98a8b1b821d9c4a48f8d29253dce3b38947189e179c3a18f4b8ada113478193c09e93394c5474f4395c23cce547863d292537067998dc0965334e421286e515c62e145dd805f13c62ca42944f33a4e23c7611f93c09e2710945a04ee995ca2b8453c8df714c1370647993c093cf1e7c6e0879a8b6b0f7c2da89e69dbf2ac454e8e9f15713b768718ab49da7025404c84451d1d386e70d8a969d970f843e24ebd809609d23d8c7b114093ae677792a29d4b2bcc63e8afa9d2f1aa496e47f98d36168a2d4c5a90ff13a4e1f0815921b53a4635191be9ceb2c0431e8af29cc339643d04e4995f62bcc38b89e29c7b29fc7578a829c73360c7f64e31843a3dca717cac51bf22b82715d07b005a499a6e7cdcf1525386e8958d5d2a8a29a2701cc2900ee1e84160866a9bd70e0c9df4a0f941e1d9a6edc6dd07a537661a892a09b9f269c512929315f5370673690aa9b370b148994d93a1d61e7a5c7cddb011d19865788a69218a2a0201dc661007522b66268c231236364c9df8e55171e22b26c9cb010a022bca6c6cc65184637649dc8af299d71d0c8df4cb99f4229624f1c6db21a1130626084b513c623cc11d874122f9278e9e7893f13c61c545958fed243649745c7423d847a4c7a1d3d421074e0ad41bf4ca3882a1a32648c74117651a2e0ac868a98af29ac5798a99244e2a0a625c39b22120c2c8214c3f801e004c01c4c2fa7320f8c636921698172b145479465148d2f565628a8f148e515c8584bbd8b2231225d4c6ed1ce92dfe1858b7e971b16548944b7f8692315c98b4b638b22323258bc60718e127ce3528bbc93df1cec8df496988e207924a2cb9b1e9e087c03a8442926f1f343bc47ff959e357452845e194de3a4c544450b8e3221cc554440d8f9a142a14dc7ed082a079209bc73b0dad048e00d84750246025c30483e102b23a043e28e8f06621f1c38a8547026e00641bd83810a7e0e0c206827d03d207ac1d4868b09d20d54077847106721a4c063869905362aec55f92af156d0a6e6268ae10ffe236471f8b6b1262257c57287f10bc229aa09bc15907c21382091c4750036048c3028607026e1a7c14d88f38032004423887431e050a6e23a81230c0e218c9e0940e84470a6c53d413788ea048c303801b0446151c09b44e986aa272a111c0111dca1d0c27441cb87be4b0a09bc4750246181c00d93c1002600f2091c86308ea006c46d8547026e1a8434c869f00a223cc00c801104461d046388123166a1f143b88773189a1c2c1df853f021e24dc48381cb027e2b844a28ab4839752f40e549458036048c23a87411cae07bc0f381e904221a5c1bf926f0a1a144c1c184f515d216ec60587fc920f31340289393120d24de1df8c4d00a2055c1b981cb027e485419b8907a26e38f4570890714b64f3453949079546426458b90b091e7218c00d847511b64f3ca0748db87be49da09bc01b11b611d400887410d9a334c0f38fa310c6236c008801b08ea1d0466987c5077e1b340f581e704762cd409187ed026e23cc2dc837f0b760e0c6268ae90f2625943fa8ab5120e242e78683f4920f21cc55148f382ae0dcc2e2413791b6004400d84750e821a34237810f0d9a08ec669805103d62cd43f68c7110c623cc48581571c92241c0e58775026d242e2dc8edf06fd241e0ab8e49039604e2479c5a11c5d236e23a801b007a235c22292770025235e3a0846b0d19218e23a801b27221f2c2fa83310f7a31c46c683df0e2a3b94166921b0026003c49f86dd10c61a8434c869f1fe226844aa87f121864262431c4750662006c2fa87cb18e20f7c7728013001e00f22bec8811a59146636d911a89c30254172444b8482112a246c5190a3a1a3223ac027003615f42a3848d003214fc2da88d7012a06dc589874b09d2444c23a448d8036218c2a380270a8a14fc24684e11dd1218e2be80270036151429f85b510c6235c04a81b707022c4c0f5874b2229235e008828f07021114178869f08e23c0a431c5470a8a15f400d93c10cea278c4a6808f0d421a6438a83e911ad209e1e6824e85cb3b2c1c042e185ca0b8434745af95822c0c57a9099155d0b9e17382eb0d1d15f6013801b0896026404b93cf0b6a209a25dc96b19690dd63f88ff084272b445428a0314a5009e46d80190036009c10982690132025c6c6857d0d421a64111870b0b5e0dd425d91d907d2386a25dc4bb19450ef68568af286eb006c0138213012e026446d85af1b1a09a42be86990e16) (ReplayFast.packedGroup 6 0x3af455a8ae315ca1d9c4a48bf3186a253c5b9893118461c5c6dd919d08b62ba435c8ed7a1761d5275ec0d10faa14e413287bd0f821c541df8ebd1dae3c72748c99f143a3a4276bc76712922fcc61a894f1262411c748ce9115d13af606887d504ca31c40038e81281d39862008c10970b0ad414c40d181a22b9a110c21b06a20cd2068cae504420344594c76712922ca457140d181a22b125b8c3010dc21d5a068ce610442034429c8cbb0ede25244a78b73128e313c4a88c5d07562b8c50e8b8527ea52743218c311776002c10d8b7113320cd406383512082291a730c2211cc13a4e8238c350eae1d548af89fe9cc32b8ca8f8a7881a3088429c80d11569382e01b80330ae22762110c22115cd331637082ff0ead2f1e4058b4702024292110cebd062608845e38265000e3244a078fb11d7a0f043b58947166e39441a48227006a331474987151cc2382c3b589530fea54a44a7893112922fcc5628ae51dae29848ae81010c92192c7d087f10fbe0e1c36f88029cc31dac4a987f51cc229e47c48a609d7b08845474e938a8a4b12705c69d1d82432c705852a9cc31a74760852b02a230a47308e029c1705446144c3f870a34647c4867706cd2f1e573822115ca2b843b58f331291167e01b80331b022762251c6a3054f381433a4221800e14e425183bf07c20a9c64387b7241a4ae427b8221178e167c5734bc78a720eac2a293cf042a2e6c4cc833500760d74705866e8b3f167c1ad8ab515ca29e43b489530fea54a44a88c5d129e24c44a48bf300a230fc040871d05f61d5c1fa83fb22c61b6436f86e1070606ec3d08bc70b763f8c5a5883b1a16070261fc76912a61fd4a948947166e25244cf89e1158a29845c38d2f061634b41148b1b1122040482242a789460f840038c3f054e1d040078604854f2b9c5708ebd09460f8461f8e930a72001c1df8ab51dd22b9423383ab0ece253c498894918c21e1436d89031a721b948dd81ef0836266419a80c706ba38a409684ab0a421d7c05182a71fb233e27eec2810d893f664a987f512922fcc8ae88f09dd30f84a074ebd89460f8461f8ee91d27001c3518cd28d9f1d04a07468b84761b32330c42b18211386215919a894709943e287411fb2128c34d86ce89473f642a382650f8a1c54003860502b213847498c3707020dec18281e903d60e0c1d7868b0cc23af425146618d46128e25186611dd31d9c4a48c611dd13f662a3854504ca1f143a087c1000e14e461f86290076503c0ac84e107020dec0f487970cdd30fe29c8ae70ece25246308edc8c0b1d0438a8fed1732004c0088b2b187e24fc36d919b1d66434420d8ff10a42181258fcaab08562bc2479cab5163e2b82003c53f04ca14e4003801b24ee0bb429c801b0e86025404c93c10d1e1a7c4794f0b9e162a3a7d6c997142a2b3c7b9d29315153c764c98a11157e2a2455d838b0ed60c4c4a489470116256c4458b370dd21bac7fd83689e172ba45728ae10dc60f4a77cc3c1151d1a0654390991521001e003853f1589001e5738539000e1a0455a8ae90ece25245f98c35143a3a469498a8e965342241898a8e8d03001c13283df25f10d0e6c083430d0127de55f8a8907161dac18989f719ca2522303c847040503463b38947189e253c5b98949123631847268ae115ca426459440078c0e001c74885690a7203441328167151e1d9c4a4894f128e31945b98b371df231a46b28f5314f13be65718a8f143a267c5728f1d1b753a463d282c90a7215a43038fb1000e0344338c767128e313c847894917e630d459b894f16e62b8c50e8a8f15c23c7431d856d1b022eec77c400795ce3dcc1328e9105d61c547d8860715c60f7c8f281b104ca2b943b3894f12622dcc4a38c4f211e25245f98c350132190c5dd8ca10c8630c453c8f0b112219c4187831114c2001c3f887f711a21b7c2944f739f6206c43038f730e2a2b947268767129e2dcc5718c9f0ece251c627894f16e6252448d8c611c9a2ca45704f7387be3d2e13287c49e871dbc4a7894716e62cdc61892809d230f7c3e246718d523b043384e47870e0fd414f83648fd754a44ff8b4b070e0fd2304c3871695181e2b4826524ee0bb41df88db15ce2a3c189876b1292253c4a38931166e313c1a481030c0e11342b6826511b649dc1768607143a278417487430ce60b2404c87a50a8a4b142388f431d222b9453086d306061b643f58a1b0ead181e3a1869684cb181c3048265281d33c634c81e48cf3003c0088cf08c0b1a8c25642658c0a09940d88679151e14e400d8c0b0e7e33ae5308313078233ac71b460584ca19e429c801b0c0a37f43e38ae89b833e84675cce51131302e35089ee8c0b14e400d873f0c12181c30282ed05d211147f286d70d3e490a33ccdc119d6302c29c85e70c0a0b2413281b101a21d9c4a38c4f143a391c59b8f4b15920f0478a867916293d2e29c85e70c0a0b2413281b101a21d9c4a38c4f143a391c59b894917e630d478ec03729a62b8a605c5390bce181413281b101a2302c3b34e4793162a4c545856d0ade040408190f10c8e0c546b74dc184ca06c4302853919d6034416485e715622ae45448a1113260f04189876f128e2cdc78a83490466040408190f1195933ae57387670c0a2b141328947189e1cfc2f38f4a92ff25fc57d4cbf884a2d048fa4c0b928e))) (q (q (ReplayFast.packedGroup 6 0x1bcc1a08cac896b1dac4a48c232352422425a830b24e91e3e9e0821529351b3e00387c90bea14e401685a90e2a128c2e291e1271917162cf87671292308c2e28deb251517163b3894917e630d44a38c4f166e253c5b98c611c9a28c45808afb15e63924752909918622eec372897f0a52232c46791b9217916a61ef80070bea1f12041cd6f0c8a191c5e380831bc112d625a895a8a333abc25ac3830b51128e4c98abf15762ae4133c6dd0ed2467438b82659292253c8688c2316e6208c85d402d8a72001c3e480990bea236c3a19277077e0bb42a292c5189a00b457f8a97160a2bc40a0c31322a218f4883402d93ee00b418e8c4d01a2050418b8313062a262c4e68a09152a2a44742876b01162c647e393c90b7a3c4c9a3414192b60e2c54a85b51521034654c83131e3900b6626923f1e3a1dac4ad894907164ecc6118b2314dd001e0688539003600b439b8123000e099c5748ceb151d001e29c80d1003600b439b8141024609947478545000e0f8c34c868f08bb08eca0841418a7e14e40688123000e099400d802d1d1e1cdc13383e30a8a0efc0a0869f0d1e089c22e93a7282212fc2a3823b03d6079c369871300e20b142e28123247e315c5478ce51369117691a8ce71f4e1b4a0a0c2670a720344132801b005a1cdc3de81231d1e1514003845d246e0f8c23881a91fca1a3435087710ee6460c028813f03d61b4c36c8518805b14fc29c80d10036050434c812304ce099422e802d0b762b942958143151e376c574402d8a72034400d826702821a6433a8123005a1b6433581ef042a2ba45a893e524e900b629c80d10036099c0a08699094619d425a81d10c9a048c339802d15d21e244af896510ea22043fa8a8f0d9e3d6c572841b0fdd1b3e91f83c11c6e295442791b2805b2afc5448a5b071638dc016878e896b08ec1078e970cd607b427882b90e21128e13280d108ba14e4068801b02821a642a285470c51117629c81231922006a0a0c53f01a2099c29c812300360504626845d1f0e146222ec53901a2048c13386cf04ca05043e0801b0f7a313438a809708ba16ec9d384b50a8a151c45680ef16e9117629c80d104ce21f21dec6a11ae105060a08715120e099c0688c4d0a72048c00d845d151e31345ea8d8b077a3be45708a7914c20e2c88d445d89d214620a0c0d10a72006c483869f0d9e025c133812304ca1f1425183bf035e15142a3868f044e2ed459d85bb151e393c03993b70b8a050422e904f1e292cee6268bb30d3e2cec274804d1cae2ba43ba8b4f12be38fc2a785510836031c259833b276e14ca59dcd8d10fe2cea0a0c14116012ece55f8abb15122adc189863d2479241e13380d1189a1b3c04b85390246006c13289070e2a15142a380ef10fa16ec78581430b7212d44568b75925a1fc45304b3596ea2afa43ec123156a2ecc43e49b590fe3c524bbd4390b89105620a8470920f0344367809704ce14e400d82650f8a0efc0d985450a8e03bc23880510d2e1a345da87710ee6505c72b89068d9f1b3c06885390246001c1f1487d95222a644398a868d9f034429c801b000e099436787c484cf14e4068801b04ca1f1c59a87c118e21cdc4da81af10fa1a647dc82670a563bbc65b487d936a25dc29c80d10036099459a87370f8e31c43e085450a8e023c5c9887d0b76173ca128533252a14e4068801b04ca2cd439b8ab502462a3c5d9c31315ca2b84479863d1c4526d629c80d1003609943e38c711fb125de29c80d10036099459a87370f8e31c43e08b990d0e14fc0d787790a8a11c424589770ff22d5c29549778a72034409182650f8e006c59a87370a7e31c42a284711f0e19f633e8a8e90fb1e6c3cf8d9b274d19f65628ae5148e2b841898d5d0c7a43b2006cab115123a54006924c8ce3210c2b84365861a0e141b2427386a209ca068c53f01a22b9a24cd07b21f24732068c0d11a0a3a42128c7232a85034613280d11a0a094424ac73d1765094656280d104ca341429c8007092a1cdc0b384990dfa09446b292590cd248fc0f7841b086a1daca07894917e6319455a854f0b7640541c18547064a023c10791ac8933034424a87371a0a19c43d284988ce314e43b3894f16e61cdc38a8993142227545448ab9156e3c8433e845b1e85125668280d1000e09947d8849502ce25dc3d28d0509331d9c4a38b370ce22b8a24ac0d11f623d2c0038d0507c6391c25f81a9246e15141df876b128e2cdc24a868f10fa089c8d98f15093229ba24ac76b12a61fd4a94894917e645743c28494893343bc51e8547136a2ed43d09269067512563b5894917e630d44a987f5128e2cdc5478f491aba089c523869708e2125424c86a3027229840638fa10aa2154c1c38d3e9c8f26d49d34671951e3be43388313046a0d1a3f0c313069204043f08bc7106e05247234d0581a2341439e8f569a0b099476580d11a0a3f66003940e84d33a3c39b83e104d248327adc6b90cd919e600986789e6719a42d19198978f200c68987df178e04047104f1d9cea35ba172c52b0b72393c01d84e71eb60b92774cee90cd903460688ae69dff0c34a9c8e51078218f4325884e9dd308549e74ec582b20f841bd4ebd93423b145954b298a722e6c35cc2150ce9034629c80d11d7a1d9c35c8949151e373c5f98ab516523bfc61a8a2925251ae6562853901a2) (ReplayFast.packedGroup 6 0x108400385f51921108629c840b8dba256c3b58fc7073e0e2c4a4894f128e2a244c589cd14124a0c6118931189e063c14c8d1308161c6c1a08e5b0ea9102e4ff880b0e3a535201dc0d1084200ec1a1caf70a722aec5658767128e313c59b894f16e625246118a2913da26ac7e3808381060a6637991708107308c0538803010646e43b08459068500ee0688421053213dc29c87850816265c50a8ab1168a1d9c36e8949129e308c4988b7328b23abc2a28547279e213c3aa8383158e42ec23c803a8817034436e8539053213dc21084b50ed63f1c4ad894907060e7c5f98c23123630d46ef85bd09821c543db837904fa102a260c0070bea13041df87c489830a6406885390ed625246118ddf0a8e4f3c0e886dd12b60e6c2a284f7084212d42de8947189e382c5f98c3512a61fd459b894f16e624c41cf83831f8e0d7c3c29529109e200c42984c1007611e485d90d10ebe371438b871d13fe08dc081834c80774e6c10a8b9b066a00ec359864f1e724d72260cbf3186a2bb438b878f1b7512d64c98ab90dba1c5c8ce87671292253c61189311dad108614c853901a212d455d89ab13da28a4565876b12922fcc3a080070bea1f141df89530fea45744a38b37184613dc9e781d10c0a03f408084c10de616f42108cf922122082260c76b12a61fd49338947166e1fba25ac0070bea0a6427b80d10f0a00b425a8815132e28543b586dd1292253c4ad8c2312620e0c1cd8ddf109e29d42dd8ac706ee4f3c10a8a5d06760cd46e2835d0a4238a4094863086ef00b404b8547279e1d0400385f50f8a1a2c11d820d0d3a1a8c0f684c106ee4e1a40ac2990ed6251c6278e0b10d117be4018d130fbe20542f7905a90d300b406884b50ed625246118ddf0b7a2fcc757915b186a254c3fa8947166e1d0400385f50f8a0efc27b8fc72a521fbe5a5883b0fdd213e61194591bbe3abc36e8c610c7a240c84c8ef318fe208e85d8dc48fdf54a4302810301fa27fc67e46059b02330c1a640ad98c23bcc05685b4896b1d0400385f50f8a0efc04b85391326284436e876b24ca3f1c4a4894f18c2308c4988ddf0b824f3c26b84db1a722adc95c93271b8a296a14cc00701a200b42fa82990e923b2c22dc35f25f6003c0098011241e2254017893f0ece190c38b8949129e2f747e38b730f1d0a66068802d05320f840ac876b1292308c1728785189a39ec76242cd9d5e0e0c76242b587060dea14cc00f0026004449f876b0dba25244ad891b0706483438a87b706f209f475d8299056a2e541be8ebc81a314fc01684b5059a116c29c8acf157e001c2fa8b170f82486c1f080d0859b001c2fa82cd210e0b3400391c5005a1d241b9c0070bea1f042e491c50a2e4e1c1b98d6c859b138400385c9005a17d458b82cd001e35b48c785b91702393a270c0070bea1f042e481af274e2e049d242cd800e17d458b87c1238a00b429c8e81059a321c2a38ee500262cac302893f09c224f225ac0070f9212d429f845b96022bec38b864313ea26cc5188acf17ba116c3f78f4315311fbe5808afb0e2e190c3b3894f16e624c45b88949159e2f744fa89b306be1e3e321867f08b2116c48d8891237221a44628d2a896b00b425a853f000e1f2429c8abf0bea034456746ad842a0df2068ca990ce62c044fa89b31462324406883130782486c3b5864d1ade063c4a4894712a619243258bf318ca222c59b8c4f0fea35746aa91bd22ba040461f87e1168e206c06c8fae896b14fc29c80070f922afc580802d0ed625244a78931096a1c543db8741243605641728c4d0fe22dc45798c61273a109473a8c4d13ea26cc78e800b12ae0c5492f42e5800e17d45ad82e48b530c0c116905907f512d601680070f9217d43e283e124360efc29c8abf0ed6251c59b894918c22c0425a88d7174e0c2c5418cd316522ab484c8af2896b00b400387c90bea1f141f0921b09ee14e455f8acf0ed625245f989530fea0efc8ae8947166e31841af8b01136628c425a8a830b521d843c78a6b06063cec1fd838303761fbc57993630dca1ab23f7c76b129e24c400385f500764f3c10a8335067619bc1ae80c70db238a467c8f911b891e3e34e86a3189a2bcc6848aac8b532c044fa89b31462224478e8349068e1924325869d0206040458e8a6a896b1dac4a48bf312a61fd48ae8947189e2cdc4a788bb18ca2c044fa89b314620c2c8d98d2f050a224478e822703be19249388bc70d2e2ab422690128947001c2fa91c505e21f02016c0070bea00b428c86cf096a128c2d48aff15f22a5c321831318022564a6146cfa866316a2d4c4b5094614e43c280070bea00b428c8266896b001c2fa802d0a32128c25a8fc5160914663a187bc896b001c2fa91c50e86421a251c02d000e17d41ef87c0805b14fc01680070f92128c57f8af9160a190c36e84b5167a2a5a25ac02d09462be457f80070f922c1432185470b5214644af8d99102e4eec1858a6915021514048820d2935128e0168539000e1f2425a82679f5a128c7e28dcf0ece25245f98c3504ce17165149293152912d600387c9096a2b2c567876b1292308c28c44b58a72001c3e4802d094616a42fa87150b8a1e3c3b58947189e382c4a48bf3186a2cdc4a78b731262319461182c90d9e46a425a8a2914fe0c2c6978e1d1efa30c474488ab019e1f7c5e390f1101e)) (q (ReplayFast.packedGroup 6 0x3554045836706d2076c05b8bac84d34f2c09ac98b139a2824545803b152502b657d8acf157e28c44d989f515321d9c1e083131292253c4a3895317e6222c4988b73166e313c3fa915d237a0d2411a823302060404878856d22aa34941a08c310fc2137426f8dfa810714fc29c8007005a1f2402f85f51d1e0efc2a280ad010504ae34e90ca815b001c2fa8e8f077e1cdc29c80ad06260c2c18b8315247e2a244c589cd14122a2c3b58fc71292251c4a9808b17e6308c59b87f5053218145a58d131006040c07e883b168e207c0e080d907f6154c181841b084a295c5fb8a90815b04d400385f51d1e15141df87370ed625244a7894712a624c459b8c4f0fea18141a38b690206089c672908f2a523f94962923324ca1a3c22684710ada1a8c1a085a914ad020e39b8acf157e28c44fa8a9906261dac4a4894f128e254c5f98931166e313c3fa8d5d237a35548ae822702063f94347844d08e215b43518a6b0b52349427e87f680bf001c2fa8539036209a47938d83243609fc009800f241e230c44a802f0a7e4bec01dcfc7010500b629f803b015a00b458b8aff00be2c1436e8af90c86001c2fa812b152e0c4c91e85bb06ea1ef2095c03b135e28b429c8abd15fe02b4016805f160a2c5c5668af902560c5418b835f13e20c1c29c80ad005a017c01d8aff157a2c1458b835f159a2be451689f1135e0b1a02fcb17000e17d41b99086805b14fc01d800715fe00b457c87170f922c1436e805f0f0229a202fc03b135e28b429c8abd15fe02b400387c9160a2b340168af902560c2c5408313152e0c5418b87170dba13dc4f882cd12be258471d8d99123e3a7c77e8665155609f402f82e515e2086c1b191d9087a3ba21b1c53923f24d02183c6dd0e2e258448f86651262257c6cc8c310a0a22ac70642e5a45a30c478b916c80bf3a7c555871713e226bc3548c3115e23c5c02f42cd807626bc5168539157a2bfc05680070f922c14566802d15f204ac1898315062e27c4163ceaf0532029c1ce8d1310ca2d1c22c87170dba36ec4878d99123624bc3328b9d29a904ae38b86430dba13dc8448817247a243c496891d12be16fc2de8e9f0cca3abc8a890bb073a4f3c3ad8d1303a221945ce40d18322059482c402d800e17d405687410f8a00ec56687c9012e00b429c939901a2235c17281d10d161a34669868f0fda0c1c286822703ce07ac095830b15022ca4385844729ae49bc8ec82c6825700ec0038a690bea02b43a087c5077e2bfc3e48b050dba14e427b8abd145a27c44d7812b068e192431e887f18460b32172d3cf0159034601d80070bea02b43a087c5077e14e455e8acd0f922c1427b8aff145a27c44d787a501a229a418182e506160c5c18a836312be259471d8e3f11c61fd417e916306ee2bc434d8aab011a17bc40181031be61f7a1bbc6dd0dca32fc779436380762a040038a69060617d40568539157a2bfc3e48b0509ee28b44f889af1bbe3abc14c80a70b760e0c1ce8803279e1f7c1b18af10d36085455583350676113c20e835d018e04c409485530c6214845fa43638dba193421286b51de611e463090bb125a1d7a172c03b000e29a42fa80ad0e821f141df8aff0f922c1436e853909ee2af451689f1135e04ac324864b0c7a0b344af89651c7e22043fa8349068e2da48ae81030b510b3601d8af1000e29a457f87c9160a1b7429c80ad09ee2af451689f1135e17d4a2c8ddf1d5e0a640538a810b760e0c1ce88031a264f3c3ef821502020cd419d90bd06ba04c409488830c6224c4133c5211b8904ae40b8891247a226c497887f0b7e16f417e834922ae309a068c03b000e17d405687410f8a4e6429c8abd15fe1f2458286dd0d3a1a8c5788b1f155618f443990550b760c2c1bb8a80815b14fc01d802d1fda03447408a970626138457f80ad15f2190c40b895f298902b629c803b157a2b340168fed01a23a0454b831309c22c1457f80070bea19cc3de871507161b743c5895f12b2259405688751102205c3fa8d5d0c7a3bfc7d08a4f15e22a046ec8a6881a314fc01d8aff000e1f2458286dd01a22a5c8a8895f02562be43218cfa825700ec0688a970ce600ec00387c9160a2bfc36e853922a225943fa89591112257c440887507162af45668eff06260f046ae8e371502205c1b38a4f14d20d4431e86bd15e202b41b1821b1f45034601d80070f922c140168fed15fe0b344b0891f0bea0f840ac87c50e2a0b945788b9504fa0e02056c9611262257c71d87f114d21a743518af121322aaa01dc53f015a00ec0958b1704ce03421bac5110a2e025c00385f5270e54bc31a412b8a7e0344056812b09810d0e51e8e7d14dd04ae06880ad025604d64cb8a151ee504ae01680d10a72102c056c53f015a00ec0168e81096a2c5c1a180d081071dac4a38c4f166e253c5b989491846020a056c02d01a200ec74080ad08b61dac74080070bea25244a78c2316e6377ca2c8eaf0b760e0c3de80070bea145c2888d8f0c6a18bc2cc813502560cdc9cd40ad9d02001c2fa8539162e1ef43e0827f0026003c008871519a20efc461802f0ed61b7433c8949129e49942de8fc71262200c05689a1088a1a741ba403b8a7e034401d8421098326ac2e244b58026003c008893e884300ec068842115160e2c766442180760344016842104cf1e1429c82668843) (ReplayFast.packedGroup 6 0x4d948ac80da807300bc7ff8bb300260044007803906a63dec35386a129fd00be90292fb17664c34a0780130022003c4618039112a00bc91788630f9a486c476830b0c1e0b1c06391b506ae166c09e48ed97664c34a0788630f9a486c008800f00263fc41e689ad22b21eaa431ce4b001e0044009940f16c22ecc986853910c60b5c4764b61863a2ecc986940f0022003c0098039245e45645b091b506ae2e342cd939296c32ecc98683cd240a2d8497d4bb1a81e16345d84b8f997a1a945c7877897eb2ecc9864bd586160b1a307c3cd0616183a12fc3cd0736097a5d9c0071c952ec600d8e4a971f1dcc30e84b0971348042ea82c522152e0e2978ee696eb01c4146929096b71c049364b518fa21df25a1c58118b1178e0c585e28ba7174c743441388d2104c90c4b3d800e2a8259dc4691b5631bc2888a06966b4a5c7884b2b9e5e2ca69448692963b086c333804d09652c5e5688a53117a2a6a4fbc62f0c6e26d60c281c89343344c85e83c906160c541a6822d268d1046777818b0cde13bc208937900ed262650c8007146925fe0038a44927f220449e46098712182249eca471aba2a3a48ecca30fda38d201ec5450a8e00f411d8f30920f0c1c54d48db80323cc246bc00715a5233e05b8104918b341c522406f86fe0de40d7806e915b0efc1bc88ab879a437244fcf15286e0d3243ecad515ba1b8c56c48699dc22b0a427caad08562bca426d151153520866948f14902b32d44b688811a751fbe11388a90d251e6618587988afb15f44b647e1950a02245844799870a3e0c69047838f0655622bfc6ef0afd1e0e23c802d15822bd471f8e3b146a27e44db8aeb0f062c2404686ed0cae197c320863f04022d0c2a947839c762b0457a8479005a21d471f87cd0f321e0c2cd87791b7207fc2a78a6d0b761a843cd8afd0db248b23d1c37315bd1e6662a8769160e0e1433c478f8f3e1c143f947839c7e348c529478180362b7a385c8e31bb91afe0ff86ed21711af643a8ac119ea0c3433cc331153511962fc84648c9f1e743cd83ad0fe518ae32588908c1f0e6c82945dd9dde1772302c6a10ef510ee87b80e70f3243bc21d85668c071fc46e48b248beb2b045c48f808bdf1fb426445c78aa62b022e2c077185239ca2bbcadd15ae138668e8ad48983183c003861080d3001c03444a3a7c6360422d445d8ece2c1222dc78315a1113e00b810e888f1a6c33444218f3613b431c440b8a22147431b43bb84622e0a1bbc7cd0f3a1e6c1bac5d921dd0dce1b1909300350d8e56f847521ba0d4c5428ac106ae294c54d838507ce14fc568433182462b7a183cadf05cb14e423a42e38d321b3496242cd800e2a32163c3cd1e7a0a5e44082aa84ff2a5c9f68a8084e71ed43db81b884e31cf439b847284d343ec337821d042a0a5c27280768363480488581871851050600386030aee281a09ac195205d02b6324889080bf13e435f40418606458c67e402d9582213457a401d963e2af2003c539003a006c00387cb162e17d428c812327220cc4882813500be04d4003801d066214e409185f50f96006c28c83e3220a00b402087bd0e2a2c5c9c8840d0a7e31340a085450a8e1de42cb8b8f0159050600385f5003a14e400d81232722103462683310f9614641f19105005a010455d8141156d04d629c8007003a006c9c881230bea10343e587bd0e2a0cc428c83e3220a00b402086a10d322cd4626869f015b45447b4895f14ce298c52c80839c764262020c01d000e17d43e587bd0e2a14e400d8b1702464e445448a950dba010402f801d0a72006c09180070bea1f2c3de871515124e4454a86dd00822c5c29f85450a8e1de42cb8681171e318449693b080831a8434c869f2762430c340402d800e007419885f50f9614e400d8519024644143de8715162e4e44206853f15320c4c016804100bf2f1429585970b8e51042a284430b45010654c8313159e2afc5808c4d1cea2bcc44f8763120224ac44390990fe2357490f402d957e1a6434f8c4d1cea2bcc8ba8aac803b00b409a805f0082001c2fa802d049a14fc5668539157a1ef43e0873f1fda0f8413f8a9702ce00745828a810362525a020c53f000e017c3e48083160a02b4a4b85f502ce01047f68a9706260f0429c8abd005a2b3400e8a81036233942a2887f1aba386c5279411041a0cd46ff8187077506c60c7838b0e2a09a45789305036109a647c90ca83632be451689f1135e2bc43768270815b14fc02f80070f92020c54b8b05005a0c4c1e0873719ca226471b8a6900823fb4153802d0a8a1a8c238845d1fc9010602f80070f92020c54b831307822c1429c802d0bea025439f87c519ca31b4171887f113222dc71b8a69015a059c29f8af9152e2af4566801d1aba2a045278e1b04e630bc10d804100962c7c5d88aaa815b017c00387c901062a5c582802d06260f0439f8ce5113238dc53485f50a8a3b4ca3b86a30a7e11c2041c05f005a06c471c405f805a001c2fa8083244600b4041853f04d2017c00385f5049a14e4056405f80be09a600385f50b92128c3e0826907c609fe00385c9238a18ac9d3426998ee4a3c3d14083805a020c09ac0991a36025c1f18988810700b40418539000e1f2402f853f015b1adc3d280ad279609a4189813484d31da44a987f5128e2cdc4a4888b04d20e2c1e08e2b1ca2)))) (q (q (q (ReplayFast.packedGroup 6 0xc3454248fb956629dc56a8a451542269452f40bd875626641bf80bd02f623ea75dca71213229ca452c28110da22942674ead8f9617ec3de86870af506162758073030a4952752c00714bd3a8621c866e9d2b29b452b8f6514cd3a4655494df21192ca6594868c867b0d4419e4e87a7022dd428b91969d0b1c545a94e8186ee3bbc93d4ce78766339a73dce7515e939e693d894d1dde0dda73ac00715a91b3e3e38a3f0b061a943674e73824629da6f0ce57150933a63e68ce8882337842084e57800e29da725c04f04f70d4c10d812b04f60afc7254e518b0650c2727c77f0ef6160c3e84e4b843644ba70dc0192741002670d83b3185200243374e4987822a32723d3230fda465a71cc7cd06ee36fc1d98c289c6b1a9c6b84e2984ba4c4a70ec3bf186d386e3ce879f1852198ca1c4e0d9c1a0ec41d98c2911d938363e48dbe91db1fcc88543bb86060eea134c8ed0dfa49ec5df8009031609a26dfc79d0f3e1c243f940df81be023a66dc7091b7d2fd62449344927717fc49d4945a0024b7c2c185fb0f1e336c6398bf488d73d3c3bd83591f0e2cac4a2846b27a537ae1aa859b207d217e181838b078e217c62042778d4e09dc46f866d0942013a208c6fd177e1e6c0c58077058210448264de58d423d726f0c7030f362e065c084ef007d24ee300800e90331a6449d46718ce220626edd1970a2e1b4a224c39b0db243ec59089650fea11241df8e831bb305f458945ab8d9a1a4c79893d30b55373e00c8015176a1a243354dc9991e0ca4810832d06220e648874dab8f9a1e6a6d3c72129ee1d524d0c63b0c8208da115c89b12be499c053822a8cbb1bb44b6896b1c7622044718c2316d2429471280a70532288c3b08315062e2d2c8878b1b134219726cdc7ab12d6308c73c8ad49b233b8486444238fb6108c5a54d8f862636426c6c6d30a2e1b526c1c7391db534fe69f809905260de41788d7f8a8214fc6aac6d30dae139c2634d3f9aaa0cd419b88931a7e0dfa6aac5130c170a5469c451386f20dfc67d81af1f9a003c305873d244a1dd42bd85130dad34fe0bd928c9a73150c2a0808e9a570f343d5896d15a6220429c8123127934a62ca835501ce04f268dd0630f0134163e68d52896b1a84353877106a612d4489d27b06ea253225ac59b0ee2244c68287f30762320c25a4913954a2bb45248aef08ae244c74f4d059c9a15a42c6801b0b361dc45508d0522161e7c36c8e6d21de291487f84ed223e179c6b9842b1afe195a682c7851a3634145604d1b8f0a266c50c8ad7072a0512682d41d133628645598aa115ae051456a4cfb86fe0de40d783e899d713940a34ce79cda1e7266dcc730c1a0f841ef800e8c1b31cc3e092c30c1a003a66cc30b1b4d2ff603982bd17fa0dea668cafd14da2d9c54d4cc3852a0dfa159c53d0a76023c21f8e968417082c159948287d70fac58242f3801e08fc967873b05e532fe11f8f050d1d32de3358669043a110403b4cad94a61c645264c918fe618bc93d879b09da1c3a30accd90c2a12aa225c44b001d323634d81e5891a0792643c69d254131fe8dd89a298ef1ce439d800e98db151c462c545011d024656a890315b1023e04780908127313c46240918126024400748219042413c8a846f798462c6c5a586f70f12316e26b8dc498b3001c5614a4b952635745254c5786262a2a4dac9b50c5d30fe3548dd8985f00cc01a8a2e984f1aa46424c21801e17fc91146cf97c24b7c2fd86cf27322fd675684ea97c3193c61485db075e1e7a5d8cc2b117636145f0848292cf1a944df843f13e6472c259862712ce159a5b0c30b196a308419245618cd619a412e856109de474a5acc6fd0f3619a42778cb692c71d441fe495592aa1f344a68383002639f443c8c0510e22cdc06a831d1a3e2a1c4b18d5d19b624da51fc583126d258e59b81110a96347c6ae8cdb0efa0d64350801b154125563e68597191a044418e83590ef925363cf85db1d7d17368418a5e89e72b1c5ac8a90839b4e643df851d0f8105860b081cd03190b9627987cd15a613cc3e382e489e70eac3cf84f3129a001c2e6847489e70eac3ce879f09e623b400a89551d7e01dc86680bd254925560388189229d25361d5879d0f3e13cc476914d0572397c03b8977031207a48a748ff8f9a2b4a47dc3ab257e4792476c3ab0f3a1e7c5df8c290e1205fca1c821529b1239e79884170d2523565438a9f117a28fa461cafd10c7001c56b478f8bf61b3a25ac3b10f39109e55286db155108be7508ab684570a645a5403f8dfa40d201cc947166e08c44a78b730cfe1d841a58347033e1914341822b189e30ac6f280fd020243c45a3908b045d003e0078bf4802700e4327400f879a0044009800f22b200fa163c7031f9d0ace1598274807f00bc5f58fec80732d543c7402f8022003c009940f17664c340178fff079a00e44a687cd007e23fc16383bd1fe2093c25a88e706ed0b1e0098011001e00fc47f940f007225343e6802f1ffe2ecc986920f17621c7c21388fb06a61df201fd40f0022004c0078039129a00bc7ff89631c9500e65d9930d079a00440078013007e1e1401c8ff1058e218c595920f0e3e225611887ab1a8225b43b091e890c70b1c3c280391fe22ecc98683cd240a4bec34c86a5241e23544aa42c78f0a00e47f88bb3261a0f34008800f0026) (ReplayFast.packedGroup 6 0x6c00384e705361a8434c870f058a1e7c3e68773190614e4003847526ad0a6e14d8ca30bdd0a6e28b874b25a6025414d45f98a72048a2f6c3570c0914663e08c710a3217961f0800e8af3160c56145439b160db2275c7cd17c1112653b8adf08922b5a138c2ed048905fe08485fd0af502ae00485890a7e05fc05588ff225102ae0bf8537015619cc00485890a7e2b4c3e6847306da09c45f0923f26d215d410582d71ded09c63bc84110d61082e38f8d4282ff02ac29f8ad30ce600242c485370a8234e410585430efa05fc2fd87c10f7a09c4910840b0a3615e2138c5fb244a09c42758579824a15ea0bfc6730a7e05fc2bac6730ae9150e69c85410a6e00242c4820b0ce61f2c2a1857594aa2a147e083cd1129150e29f87cb1a72150429b80090b12082c339817f82fe112638f830b079a35041188a5e82ff34e45368b09128651840d2829515ea11247a18d8d0bfa05fa105c67303a244a408587cb23921ebc1058b09155e1e0c86c8af484170c2c38f83cd0f5635044b6896b12de00d443a8817184624c4a51863b0c8a411c2f68af28157002429f80ab1bca2b5a055c03f041614fc52f80ab08e71f3451f89450d9e1ac2055d06f147e14dc29f87cd08e62f8434c80aa88e70c0c1858473005a2bd40ff854325c22fbc455863d00262c0a2a1c383070a1e7c54d8513a5d21fca239c30b079a0b5c2398383129a1e7c3f992e92a0111ce18192e107ea07fc91c889700262f948468aee841700fc29f8a770a7e297c004853f04162b5c3d28009022214dc2a185411a720c0c1e6847327e6144c0f283830aea09b4741829526ce01bc6bf45758d322e6c5da81e900de3802289c1ef03fe2bcc34c8b9a88e70f34181830b0ad20e6c0d289ad0c4607944b98c450f56226c0f780350e2a217443a88811f52425c193917b020a033c55b420b8a7e42441058ade850f17ec3de420b8b1250c42fd87cb17423ab4639812509d5079618583cd25c106ce9b38d7e834b2c8c1cd86bf12bd042e35393248013002401f40ab95fa0b5c54940098b0602ac2bc85fd001228fc0f2877f06b214dc2a08d39264a144a004c0ab0bf217f400785831a72002435086a70472144c3e6877d04d607b49c592cf050e1fcc4f34009815617e42fe85830aea069435880090215069605585f90bfa15e46788f5a821715d400785370a7e150469c86b11e26042c0bfc53f0a8634e43db930b16264a9c741410b9e260a3c61681ed03664d5474d40ab8b0615d429b853f0a86150469c820b0f1e17941ac877d0f9a1ac4789810b0af602ac239850d012e026428d9367048a2e5c0bf81ed21c233ea0bfc97d03660dec0d2815f02fe18c20d9c2bd1815042e0858fcd03664cec1bd8b1317fa25f4605cd6b209917963c7820b0b06150c2a086a70a261f342f2857b28b6042a289c5750a6e1e040d691c90a6e14fc289478f8aea082c2c185370a7e150469c8a3f0efe0d649928363239206b4289c78f079a144c5b0cd3928121eac14a87151afe4d9c738478f8f5e06b48e488ab0a261e3c3b8d37115f5144e5cf839b15b9082e2c185750a6e14fc2a18d390ee23dcc51f877f06b208ec06683630e2a082c48c874b05ce32fc0f78f7b06f22d82105cd390b063dcc3bf83590476033438a85370aea0d8c027820b147e150c3b8853f18160c1413a81ef03d23dec2898b61915a2d845288a83216e2a627bdc2bd25ee52aa5b0d23f16c229144cd89dd14324eac53b4b6194e60e6c5b04f738a6e14fc34c86a111f53d6e29b853f11f51dc604b87709e433c844dac40b0a2226d27abcf211e9706a427541ad835a294a7a1c53f0a86150469c829523ba1b4c6c680ab098e1d341788bfd0af53c9e37a839d22453c86275818503913c4e9f9942b148a1e3e4cd89dd143229dc56f93db15191796239850d012e27da2bac53f0a8215d47898f21007e160c3c785fb253248dc9cc85e49e2714fc78987c11e431f2c5694f138bf600fa3dbcd39259e35fa306c73d0e7e003a2bac5750c1a1f2c01f45759a723c4c3db85751e3b08ec06645759e261edc2ba853f0a6e0d6481f88fa8ee311bc085857a8aeb1dc42ba868c9e2f2b8436d8ae49e2714fc789853706b21dec34c88fa9e2734e435090d7172530b60f78a4515ae2acc5508a77185a297a75dd0991541337e75d8a7a89cb190c56c403f8a7e2b4a004ccdf0e0e1c246148f0b007e1a6469c853700121392785c7cd0fe61e7c0c193110c65337e69c85370012150466f87cd1b561e742ec94c10fe500268fb82150ee6002266fc699007e139676d853f15ae2b9453c8aeb2a4e298201fcedb0dfa3c2c34c853700363c4c20887c71a7215042a1803f27f640344be8d8d0da6131c3a6807309ca0254178815f16264af201fc5411a721bf401f91dd2346337c72c90149e2714dc78582690ee647dc69c4f0b9db614dc77fc6fd0cd2359492c93fb05ca40ca60dca79061643cc60d8f489db714dc76d801b0d4e3ba651f8ad29dcf006c5594edb9db62e4c69c4edb88d214dc76bd3271a713b4e6fe824d036e07342604bd38782363a12bc88316e630ac43f8c610c7608c46ab81ff04ae11f45e94ecd8a72006a463cf8d0c7a2a544638a4c9d970f1c54642239d8a088c31e8a4d19ea2aea1a1c34315113b167e18a7a9d7b1efc0db87bc82ff05fc1bd49a59536)) (q (ReplayFast.packedGroup 6 0x1c54d8da916110ad638f8ced056a460454c42b58e3e058c36c878b056a262c5048a890ece0a644a789471b7a24c45f287550eae3b643d542b58db21e2438f907b056a135c86842b58e3e058c36c8cbb056a3ac482342b596961d9c4a7894712622f943aa83d70f5239743d5429187ae0a6483d8f591e5639a20c5cdd301be0cda09bc4fb0d050046636813709861b240c5853f002208fc148418b826e1b24261853918da006406987012882001c87d86ff0dfa070c2fb853f258a079c0c58b9b0cda1a34244848b0c61062e34d8531056904de63686fd000e034c3809441004e43ec29f813703161b5c7d382910be616e40bc86970a1a0ad63e7863485230064962418b98da1ce447c8010826f0a4409b415183160042069c547118a034c01390fb02a214e400d86990b6e0ad439c92e70d99034e380944121f614e429f801b0d320b8c2dc84c30d9224747008f2f01a6165c0f380110cda070c4a042e38bee17cc2d982b5805e062e967813681a7006411f82e2804f17e401390fb02ae034c2fb85f3001e16cc0c593c081a72b9c0698007004e179c87d86d909220ad46fa8aea856b055c1c18cc3000e0ad40db93cf0a7e1842248d0fb02ae0efc15a80d30db2256a0c5cb1326162e5a069c6fd15d1009e87d8157000e1bf436c8539004e31b466183830bea43ec0ab8c6d1626330c0c585b909861b2400386fd0a72009c37f87cf03060e0c1df85450bde1b649c486330a62124424d84a51d2e1a34336936103de256c0698a808beb2ba44ad8ae68bdf43ec0ab86ff23b2330c63645e1801e1ce466944658b021192295d32b265114564a7894700722dcc59b8c4f253e355c08187611eee349475b880e89cf18cc31c85ff0a61069e0288d2906aa16546e181a71a4d130629d808e852f0a5c8d944978616125a1d6c4bd075a2d5472f879a897b1e7c2ef8ebe892f07fc23a444b8e6e37f49c8824d1da63af41ef844b098214545cb446b978a23dc34c8f8b0b2a32bc2358f410b5511d6155839b1d8511c60db844487b70c2c82a43739fd6197a15dc3cd150903b629c80ec85371654108c357212503b600d80ed06ae272c108414186ae0502108c01b0a7e11c20a0c59b212503be1ed8b2481db151c2a2800d189a03b4003847501de0844574838b151d03be29f801b0d42023c11d868f0e2a1a2c003847501de165c1b988ab0f5625b44b5888118463b448a885e1151503b600d86a1000e473c1a9854709ce03b42468141140e168424b8463249e023a076c54701da17d42dc82bb0bdd03b600d86a1000e0a6c25e807301da14aa2fac547242a17ba295c623011d139e00d91cf0d42165c2c1803c897b001c25e829a881b1f446b8421195d63134574878b12b22f940aec7452969003629c800d16ae05741d8821082bb00342e48539000e11d4206923f02b910360038aea82bb00342e4815d000e14e423a88ab05c225ac63290f282bb00345ab815d076214e4108c5450a8e25dc108808e82bb00342e4840d0a72006c339800708ea533412486a11d82139c0038ae5247e22ac846896d1c76337c0ae868115110576455908d12da22048d9896b111621d41c28db906ce14ac33b400d8a72006c0038475001a05743e6859b178a32c44f3415d8a7e0572295c8ab0c7a22cc17044e796062a6c189852a82bb003429c801b02ba1034238c6a100790576003800d081a14e400d847509ce057434c8a8f08e241820aecae10bea22ac170815d0c5225b40418a668c53093c57244e7800e0034206853908ea2c0c54d831309ce14ae57a802d266d139e003847527be006c34c84719c3619d2206c5390036001c23a84e91b165332006c54700190b868468ae482bb2a94554824f14b1003629c801b000e11d40ae8699001a30a470187a10cd61ae472c400d8a72006c0ae869909ce001c23a84710032003424686cd081a16e41138bb502f605f419d8c1a801b14fc003853902ba006c23880190c521a641708475001a14ac0a8800f197e0854a66400d89ce14e400d815d08e2006431486990cfa1afc0038a07089a11d42f384c11dd606ac0a89333031a0b8c4558b17001a031c5da8fab0f591afe00c853900361a64003817d0f2e16e43358eeb03ce4ccc171467d8a72006c0ae82e10d324474751462980361a6429f87cd200218a2238c6990ce90b8629c801b0d32001c33a869900324c94107868b04762e4c74b80cd091e1d2c170827482bb14e400d84e7000e11d423889e70f9a057473687a102fa16e429f85451dd6023c9998f1d26ad0576003853908ea11c44f387cd09ce4d5c29c801b0d42001c23a853f02ba19d4345823b0e960332238c53909e603b423885ef8c462312279c0731cda5492238c8c50a7203b4026801b0a7e4b2c03b84710f3e1e8419b833b09e213b43b9877503ce12cc46d44718a7203b400d84e7000e11d496580770a7e006433e869f0bde0ddc6bc86d90bce17cc2fb8471001e52444558b1729361c5427981ef0f66231c5f145ef8a72001c2f7415d800e0254775815c8cfb14e400d800708ea14fc00c86bf09da1e5c36780070a7211d433e46cfa00235e4a5985f312d11afe29c86be89cf14e400d80070d9e0a6c03984e31032139a311c3531619139e003853909ce188a367c4e70a72006c34c86bf800e188e6d585ef88ea14fc33e44e78a72) (ReplayFast.packedGroup 6 0x16fc2de8a8d000e2a6c455923f0bba0aac23a822703a621d444088e30d1e3cc4697871507fe2f1c3d58f3f05091afe2cb89370d7e2a62366c5e918711afe5468007153629bc33e898b14122734455923f052e11d49d5822703de28f434787150f5626b452b8357161d1ae60068a8c8bbb2a6c4c58a09139a22ac14b44bd897a177493d468b8a722a321b6c7cb06d91a06991837c8cfb3b3454643438f963a745b183428cef253447682b70da5161e37881fd1f29104e2c38c49009a1a7c23484af0a6e104a33acf070ccf085426045fd8bfa04245a146638ed6252461186238b7a36b46fd4617a34a39ac5a645d78de20e5c10090b48ab7215411b44239f66196432b81f90845155e87d8cb682ab00cc0aa453d9efe2ee21dbc63b1b4d0cfe31d912c860b0c2c447410b8032042a01ec53f007906c62ea81b082b7185c00640e1800e3c7a047c0e1011d054e0a9808e829b053404740dd81ba023a078c15b011d0316062808e817f02fc04740af815e023a00bc01701e1057e00b815e802b00540af410f802a043a168d0fb1b19078e9bf87151d1a1efc2fd87d483033c8c69c416181ca175c66040bb804e1bf436c8181005e2b7453b862315bd00be36c86fd21f6058c0138181089200bc35b80bb15a61a9c37f94310f96184424a85970b360efc9cc923f0a6226e435d878b12be25644b28e3f105221d4440881711121fd47f18343249a0da41b3952907ee0fd40f1819105f60c04141886d1082201c0e0808d19ea29c205dc02715a611243538f5d005e09240c0802721f61bf436c864d1ca2393c1b18d3903a2083c0b08a7701760a5419f8d5b16c102ee53b923f11561aec3c580bb12be25644b2887511022f943fa8285185e0fdc1fa8205108e0b420b0ca8315f64dfc528861b0616350c3d58227173e07b41c28295153100be22482b30d4e0604013870121f61bf436c85370a7a14ec6c4808f041e19b42ab855f0ab6198ca188ae914ee013c01783b70d7605843c5809512be0c144408275044e21a4517402f805e0a5439e8e7103da0efc1138f971641198e2248d890a6e060401386fd0db22b74831866314ea188e1e686228cc7364453b462994ee0b5c5464185804e061456f427994be09e456b4449804e06140c084488c472c8485789588c370f3458445ef879a2b7a19fc3bf1bb222b2086d1f10cd900be00a8019067e00bc772810c830b009c0c28ad2827b031c079813c821b053c58940c3818604320c4c0e50b2a04e20c2c18121f61bfc3e581851322175c2c689f306b2071c2734185892a18443e5802721f61bfc0e685ef038e166c7c58051030a139c2fd893b0c021eec0c482e90dae04e422784c68bdf060424a923f0c221f2c01390fb02c61bfc37e86d92322160c2f7861b03861ef439f83e28bdf1f2c0e685970a6217bc4af89611c7e220447189311fd2292c9a7908f1d56115c67f85710bce0d040d087bd0e2a3a4a2f7ce411a96390446a915115ae28f452b83f11515151e5678ac910022a2a13bc2151e463c3c9aa8244830309dc0c08547092b1f2c30883e107be30820c0c27721f61bfc24a86a50cc63dac3bb87732872151c273818303020cea24ac027092a2b4a2f6ccb9150d168610a81ec892b168424a85ed04ee23f4013870121f61bfc37e86d90f963944a1881cd0b1a14c470d84190c2249fc2f786d70b761cfc3dd85f503862eca308c7cb0f821efc39f893a8bdf49fc72086d70e2a17bc3088a9314ae2a2c1f88a868c230e2c3c8895f110235747f445ef947a3da451c45a184ee151c2cb94308a1f153c559449591fa17b402682770dfe47543bf8dd30ef6199c69c87cb0982168428784ad082e11dc78084948a1f14cc28784948bdb09dc013846115a509de13b88fd0dfe3bb402691d9004e1c0487d86d90a8a34e42a385ed077e22b41bd82930e8e053c00794210cce198c2f783cd126517d631887750c6917be2cb852d096517b656f8ad70e3e1eac4b789310b3f1fc452f417982f2070c6294547804e2b4a260c53d0981151614a82151d064d5467d42778dfa009c36c82770fa238d42a242778a8a0d4c10d82770b36237a2a2d46115ae297c546871f0c05129638f8ad689372c2454c8d9f159d0a4657d91411b3a1dc2013c291004e126c29c806a89370b8c01385390a8e1a6429f80070dfa0a443e8846b0ef216845758545011e0854336848b1e5e1c546958ac4804f126c1488ae7000e009c252850d953626244db9292894b0a440138a8f05221dac4a48c23128e2cdc5f2831307aa2c948bd8f37188a3adc0198539133e287455a880b0931126e37e829115d11226584937f17d50b8e29c86d90dfa009c14882e3151e29e45748a47156a03549f642e3800e0a4401382e329990be63e88f8685c70be4171829109122b9a248c9ef0bc1122637e800705221f442f642f9852229e400386fd05c6009c17c93f315322c24a29876b128e2f9459b87ab1e2a1c54113931e85f30a4436c802719da54f2171c0070dfa0a4401382e315c60be436c831e85f34dac58442e38a720a4400d8ae6852314e4069800700221bf401386d905222c145838a97250a2be215ac3d705f23a62148c53f01a6001c00886fd004e43ec0b182b515262ae457d8afd15924df44d38a2513d225244a38c2317ca30ec14842b58db20b8c2cf82b485c7))) (q (q (ReplayFast.packedGroup 6 0x2bc3bb8ad7000e36d453b477794ca295450089c5069232ac5e547498f521f2c0e5856101fe39d4003874914be1f2c2b080ff0eee06944d88afa8eef001c3768adc8e932a0ca348a548c0b1f2c91f85618f7e1ef41ef893a8397072c07f8561061a395a2b0c561044650c43508ea48ac3001c53b81cb01fe4e4473a87cb0ac20b344f385bb0baa43045548abb0856271c5fc854e8ac3072c07f93911cea001c56e89d715b114667158d8f1122205c600823504662264446895f10e234841b38b21064e05b414186f324b50ef617287cb044607341bb846112761ef47ab8c91059a1c143a442238f96001c2c1858d0b3621041df889f01fe200411183bd0a3237b42b08cdd14920c4c07e8349110a210c683844d16521ddc30245618f96160c2c6859b10820efc44f80ff10024e4411183bd0a3219c42cb8561112b001c561831301fa345c31e8aa914ce10ac6078b688ce32aec5588a41156e18f41898d168c0b274c8d380bf25e6477a28cc80104464e4444f88410b2e16342c187cb08621a6470687632732111423888b327a606a479985f484471464400858d0b2e166c3e580070c0a146444f8801272221042c1858d0b2e166c2b08223153e2ac45658a7519ba3e3406a86db17fd088e3bb822301fd15862cd897e844748fc1df80fd16d219c443f8ec518ca0e14111451990024e4444f8841077e160c2c685970b361f2c34c8561273222cc4dc88950a31158640086990f9610c444f88410b2e166c9cc8359088a11c40d488b30bea1fcc38485609167338c29848018b06001c561800715ae165c00388011541104613484109003115c2c1859b000e22cc4748887113e03fc2cd80071001227e0e585830b2e166c003889f122a210c5618ad71542115c459c8690ae1227e2cb81cb0b0621041ef87cb12761ef424a8715000e227c4598a9e915b3b7c55d489f8b2e072c2c1884107be1f2c49d87bd092a001c2cd83bf0e2a22b44628af7113e23a464f88870ec248a2462ce9f15ad22ce56b8ac319422b62420c5830b2e166c3e586110a3221040e585738f82179c003886310d22b642b98aa08c0b181447d48958f0a03fc00386bb1166225451d94571c7922ce55d924d209e3aba44ac3c107ce2912420c895108122b62cb8b3c912b03fc28c86110b2e166c0038895113e481c4878e9f1541227e5548ddd14992256470920715b1223e53f8643236121063d988628ec70ef470d8b288ce31d8c3388887089a3a2a3d9c7cb0f65206652280d5156520066ae8a448fdf08c45e947b3a58624ec3e045198b0631620e5c7cb0a32072c49d47a98b2e1aaca1847919c7638fc32b8553019644c23c7c7870a9d1dd60038ad88ee30c2c49c8e7c8dc70f3414b46cfa0c203fa315c3150c551ae65888d388d171bac37191a080cf17ac033467d9a2615fc100865e808b018426f84d708463db4022465b8ece309404e45dd861645ea1a1c653227d0b363e69000821b1f3448940ff951e0b3454d88ab0cfa04343508a5706061a2c544869f150e1a64548842b218e2a541a18a990f9a25341c183f5113638fc07f854e868719f4086868b15121a7c5438699152203fc439410d8d9e0b343458a89021a28f4545943706862a6407f898b1412273454d88ab0cb619744778a908687043451e868b15122a3c49b87cd0b2e1ae492c894d152225547408a6e821b043453783550efe166c547410d821a2a6454783218b3624da086c30b063a1a2c54480ff0cfa19cc4c58a09139a043454892330d762c8c0d28c4b1916257c4b08a57019e07ec0fc8875110224c44398321151e2a1c7d9834322ae214411b85dc821b0c2c18e868b151203fc35d878d1916257c0f78e3f02191c060f790668d7f199c335421f879606f41fd41e583ce087a07fc0ff0d162a2207fc67d151e079407f869f09d2165c49b9431153222ac54d8a8d0a7e2a2ca1b865b12da220447187ef113d196e33e898b1412273473591a5196a459458d87150d2a08aa07fc6cf0cfa2a3c0f280ff239e0d4c350859b009e493c6368a8c81ff2a1c545854b0cfa2a3c0f28a57060603fc34c8deb1c3628f4021865b0d7e310412c81ef044e2e6c767866c8d7f19f452b86991bd628f402188611786120c2268b2a8cb719f40f28a8f14ae1a646f58a3d07a220ac021854d1abd112e1158b1a87a3010c6158bb11e8a310207fca5715162a3c4c58a09139a2a44215844b0f9a1f2c54c8a9b0b7e16f491981d90c2e2dac49885870cae4ec45a58d130e4e2c6c89885eb1cd603fc1e8461792c225bc511861688972a4454781e514ae2a2c6448a3d01fa07943808a8b08562a3c6448a3d008611cc4c58a09139a112c0ba86bf11ca1dc4620885b18c2161c890865a8ee32a2c50489cd1be62d02380c5bb0b7a2a64546927b00191afe0218c2b117631046b18f710a4e2d02239c0f70196112e2a9920b02350796547867d14de1afc34c86a1152248e452b8473034a0c0c54c87cd247e430454a844b129a2a6c1c181e488e719f435f869f150e1a64548842b0d422a3c2dd858314ae29bc0d28a990f9a11cc54d90c7152a253472c8dab058a3c2c59346bf951e1afc54586cf8a7e2a3235fc6cf0b3628f435f8a8714de1c0454c87cd247e03f469a83831ada2a32380c54b151a001c97546cf8d7e15a4537867d131628244e689371532) (ReplayFast.packedGroup 6 0x36a0d9cd39052a06cc78741cd82462b520e4c125024602ac2c18cb1002e2b7c0e48ad5024606d668e8ad6824b005c092801b15be03fc0928583015632c400d81b503931f3456e41b5878e0e2c2528d9a824b03fc2c180ab19621f3485480170d42049409fcb0915ea04cea348a6c824b02ac854858319620d5435080510d4203fc3e68583002e04947868af31e222cd444d8ee3110204ca092c125060629ac9f8895f12b222045f281331d29049645581110ad204941c5838913ea28c413681331102226c4b683fb188a0f5c4c2905882670c4c8a18f37044e03cc6c1813f0c4207142bd86870f6d04961fa889b1132225c4408c2311162f949f889f514620c4c79b8e6f22f62c9462288ce821f15d453e402f8c362fa200bc7cb0446005ca1886a5021e322405580170f96043c1118c8928621a943538bc5000e0494017813315ae48fc38b86430d5d04ce3e585610e2a005c275802f0446043c64494310d4e2f140998a6515f64c7453e4133802e13ac01781250446043c3e58c8928621a9c35281b514e229540998a82836b005c11194310d4e001c52f802f002e13ac003944315b9066629d8381002a0312017c02f0ee904960178199159500be00b87cb044650c43528bc5092a184401781cd275a04920ccc0170f96043c6448a75044650c43538a5d178a2b24a2193bb159e245c27588871fd1043e00b822328621a943e58bc5021e1254308802f27324eb449d8f56821f005c11194310d4a1f2c5e2810f0bf6066412b8fa51e41066611187cb2531043e3e58223002e2f140038ad7002e088ca1886a7000e297c00b822328621a9c3e58bc5021e2b2c5a28303033253540da892e8333290c00b822328621a9454f87cb159e13ac7068f7501fe552c53a8ab1070a33d406a8879180a31742a88cd50b7606ec21084e6821f005c11194310d4a001c5508775002e088ca1886a70d4a1f2c5e2810f01fe13ac0998e40821f115c087910082673f5474f410f8f96088c00b8bc5000e139456b40af8e461caa00bc2230f9602bc00b810f08c204cc3a1874112763d5c3e04133821e1f2c111877d06a650c400b86b0821f005c05782230f96043c3a187410f66049649d800f012e3d2a087c7cb021e1f043e58223002e02bc1b68f57012e26d2087c017033202bc2f3893b0f761cfc17782eb021e223c53e410f8f96005c1b68e4d033239d40928d73021e03fc0e4813307b507262158573153d04963e582230efa50c400b86b104d607b2087cd731c9a0d7c91f881316d62dcc9cd838511aa42646064017800e049453b824701fe1f2c111877d0f5202bc00b893b0e7e1d0c2ff860103321c5473a84612396043c2278f7506ee339c0e482870f3e1fcc19f91df1d710a1e8778eef0841091e3e582230efa02bc00b893b05d61d0c3dd85ff0c0206640038287048e11848e58379070247641d492fd02be14bc31c833f88ee1852123c0af002e24ec3a181250f521cfc38a8e75000e29549558246850f0494057801712760bac17787bb20fe1f2c111877d06f20cbc0f64247867e2b5a092ce75024a07fc057801712761cfc3a18e4d0e2a001c1dd8ad682671b643278c4c824b1ea47524017815e0a1c178812504461f2ca18877d0f5204cc1de824707c60d640d486850c6e176c2ea84a70272005c68180be848f0a1c057813304461f2c7928007092a488429685130c5d04ce11187a90f963c943be8287015e1c5473a8455092a091c1f08e4d0a5a102c28d862f13ee04cc2dd8c890956106c679937488ab1f2c11187a91e4a02bc14382f103321c5473a80ff07c606a431b8521089e043c64486bb1751113e57d8a6b0c763512143c7cb0f81049605787cb024a1f040e5c2f1289d049605782230f96025c296840b13ee04943be4199815e088c3e585fb0efa06640e580970a5a1194205812513ed072e0cc85fb1ca21f2c69c87c11dca124a0ccc7cb044602bc72885fb03321d0c3a08ead2576003a0ccc7cb044639443be86b106a602aa057c7cb050e39d43e58561044602bc230877d06a6066400381cb10c64e4407f83c108aa113c5218acf1eea2254338444f815e11843e5856101fe088c0cc800704ae179c22744558f96088c2b080af1cea1df41a980070396218c9c880ff1dc6354452f41cb81fe297c31d87ee833302bc3e582230efa0d4ca1884610ac203fc73a869f0332043c22a861116662bec53583c10395115611180af28621a7c73a800715ae1f2c2b0822328621df41a9869f08c2066408783bf000e115473c8adc83db07b42604455800e297c0e5c0ff0626001c8d7888316e64eec56c41998f961584249410f81fe0f043c2854727e20e2c4af896511021fd41fa83031ac228e2057c00703962b5c0038a771cea02bc3e582230c0a072c2b0810f0a86095c2f385fb01fe001c550863b0a32115422b8451142a265c40b889117a6223443f81988a330f041c2863b0b9a290c50a899711223f243b8851910fe49347ba8ace8b9b001c227c8bd1489095e3e193991ead043e73a80af0f96158407f80071542297c12b8b66815f1f2c30281cb0ac203fc00387a9015e393460088710b9a29da057c7cb04461df43d4874916663af41ac81cb0f7a17ec1df94310c0a39d4003894d0cee0e0c36c8b271dde058c0e381870c721274253856702722acc079844f021e)) (q (ReplayFast.packedGroup 6 0x4fc483433f94da0c0c07685970d3e24dc584833f150a259c1b186d90dfe2cd407f91d90a8a089436582e723090d8e1508a530d3e19ac10a8b2b089a11a456880fd0ae223a44438d5d0cf10cfe2cb869f126e2c241cd8a6d06060c1c18580ff11562cd46ea92e085d71b4c36a8517098d0b461e38b2505ae25c47dd8a54844b0de40378cfb05da1a3a0f3c099012a184a03fc1e70a960b4407681e70a9600fc2a4817f09d2089436e807f024630cc07f407f80fe29da0bfc01b02fd0b462ce8add0036048c2748d7d27e5079e076803f0b3a1a9416882eb0c362afc4b389bf087e1eac541835712e229ac01787f520d6079c336853520720cfa175c2d101da00fc2ce82eb12ce26fc1ab8363044b0f3453f822514cd0d8e4df83570b3a1b74076803f06c601fe1e6807f28b10d8e21f896701da00fc352810f186641ac0f3866d0a6a0cfe07f8d6b12323f5a175c03f15761b741e68c330f5603fc4b58c2316420a8473942d185d62ad2076c33f01da2a1416889611262257c6cc8b03007e2c2436e8aeb07e22b448318ac1081a1e0c74f8afd0d32169c1cd8363207e166c3948a52881b2abc83183f115a203b45428b0905a225943fa895f110221d4581839b0d7a1004536830307fa1f841858d2f02da113c1314401a0c62bac2cb87a287e314fc56f40ed807e2c0c1688961126203b4536833f16120eee36e87f081db03b46668e3515be003458182d112be36643e886a70b2e166c2c18e4b155e2b4474f8afc86db199c33643318d4e1032175c7d113e50b46168906481f703ec07b8b6e85a30fc43c2854b066100fe0d282d1002e10043c283bb06620b4400b81a507762b04175836d007e2c0c38e871b08021154542895f1c76118453691cf0b36165c5578e4b2132249a230c9650fea0b4400b81a50776100471b86788777069416883bb062611821ddc1a505a2005c38a82eb06da00fc581871d0e36100422a8a850b1a2fc453683bb113638dc230c0ff002e0c1a1ddc0170b1a1dfc1aa8a53110232cc1dd4455802e2b4436e8a3513f251641cd830b12be27ac4408d2f1636418c227c9b713f22b045af881686630cc4a63440b87a2220a200c1a505a2005c1f841e783ce49c21f8cadf000e003458441e7887e13040f3866c81db03b456f43bd9d4a29b21ddc7e715a10b4646b8744807f0b4400b803e85a314dc175836d0e2a0b447d4868f03ce34e2168c1a505a22b7a1b9c7c70ef10db60d28389000e2b5c0d28389000e0db20d2d41d0f4a0bac38c837316020eec1de88b9053616543bc8a67089e1f440d2840b1f1d0ef638c854b08020eec1de844f063a0fc4a68444f8f4a0bac83c8fbe88170eec38c8373160228a44d589ed283a1e9438a8deb1c023efc11386e288030eec38c83bd248a03b456c43bd87761e942cd874487771c64a0e82eb15ca0eec1de8a67239e165c72580ed07290f8e7358bb71c490ef638c87a5195a0ef445c8373160228a44d589ed0e4a1c9c1e683e31102100444c8c23014e0a642058a2b2355102e07c8ad91e6e09aa200c71906e62c041de8e3701fe0fc6091839487c70c0c44d822b043e2c6a1ddc3bd11721c643d28cad06e62c0439287271f7e2b6409180ff2a820c3406a8cf527da319444c83ba87b7044c98b43bd8a720e521ddc7510de61bd44b190bf037a46aa1b9c00d07290bae175800d15b21c641b943958e322b621b9c2eb06e6005c1bbc00d15a50dce175833f801a2b7a175c3770d320e54175871906ee1a641ca8007124e313419f86a116022aa45338b030e4e1c9457285391172048c21580ff077629340928acb0a1616f42df8e5524960dcc2f581fd23550eee09180ff1552001c5818a67145226ac4f6953f085621cc2de85bf0776257c71d87910b0e344a1ddc49920f6202c3c88f2b0bd64e121cacad3002e2b6438c8ade86ef50741c4800706ed0e261ca8afc86ef2b5c1b6c71715b10cfe34f941d067e1dd4581433f8d3e507438b88c285d714e4168c00701da0034091813f01fd0a1e9bf8afa80271f3400942778d3219a213ac583007d095e38c8500848f397c1d88e5f043a0cec72f821d0bbe30a42b2866e8433088c5408a5514ee41c460b8a3b01fa2a040038a8504321c5415d8a05130e272479e8dd7069a1d8418b822705b61dac4a4894712a631845f28c4f18761fd473585711636202c22687db0d2210046f98a710d3629ec181865722c615fa111c35914aa088c1238257001229d2136d06104d7048c07f4257947642041238a7101fa010c2a58e57150a0aec53b812301fe34044418885110230ac421896d0ae21eac22687150d2e089c6c242478d3e1dfc2cb8a788447088c00d8a768447295453e8359044629eca768de0844729f451d89bf14e20fc480142198f4a0aec5f541ed87a225ba087c7a5021d073610c82748393461c58041258a6e02ac2c18cb10f9a0d5400b8125248a37ac99a801b03925184148817f0176150469c8215066a4edc82641c99bd6160c9228cb10f9a005c00d81c902fe12a20e4cd39042a0a5413b8f0505a21d320bfc943283a297c56b830315b253544868e26824b02ac854858319621f3400b812502460724350817f0b5a073456f417fa152160c00b81b30e761ce4343817f001d07360e480ab21521a8409281cd0dda005c0918a5f079a093c56c81b30e2a) (ReplayFast.packedGroup 6 0x1a6c5068a2d0146027c052876d129e24c461588bb1f3a121c0f7841b0e1a19ba008c1b50802004215ec7cd0ef50a96335820f098106d60088d1b0d4200f456f4081836a222c6328c2307220c346e6878d09be2f245d583271d6a0abc3f48807106e21b475782a50166052404083c5071a3fda152c391061a0da48e382d5071909b63768ab684d739f4522424193e226bc5b7419b855e4c1c0cd406980d205ac56f81eb00d301a40b58c23000e51f457a423f83d62b7a10ec48d08e101a66328c2300d237346ea8baa80d305ac3538699002201a40f5c01715a505ae6118cf711160f1c64c816b1642137c7fb830d201206d46328391064e008405988071a2621b4418814901020a9444841cf8a7228620daca19036a3f820cdc651033506d661189891b9a01ec03c8053111631941c8830d07aa0c9c7fb8c99019e0524448883710d60a920bcc00713b901a6003806902f200420bfcfdb001d05e6353806882e71d9c5eb875e82df19a42d1871082b7190418c8c00829b1c6c4f141078c7a201c401886d0fbe100c406850081a705bc0b9811e817f0b040c3807680e3053405f87d100fe004400d81230d3e13a47c983e501a61c540d28c6d0d1e030c0f5823f25ce1b4c2f084bf0b6e16cc38981b900e2073a05fc0bf00fe13a4209804d0d3e40042cb8011020e1c540d2868f029a048c63683e5018608fc97385e1077216dc2d984b30c5a06e20a6c011020e1c943938715017e01fc27484130d3e11e456e8ab3158605344b5896f184624c456a86ed14be266c411414d9cd6051e4ee83cd10d21a544cd8a190895041e05f807f09d2104c00880c501a632d44b7893115aa1bb42cf40d38022031409180ff115632d44b5897118461fd49f8838b12150316528861b159e1eac4b6888115ba357413540bf80fe004400d85768177347456e4097836a2b7203fc09700fe056c352801104460d6416b80ff024602fc13680bb086232f43e840bf82b6025c03f835915a6165c81f80d2812f01fc026815b0022025c0d280bf0036048c06280ff11562c944b6896b12e2220461187f50ffe0e2c75783f50606299a05fc09702b601fc02680bf018a034e0bf84a8818b1a9459d40bf82b62b740088097034a11e405f83cd0f5625ac4b78c231262297c561899b15b217a436e830321761d6a05fc097002232a456c8a5f12de24c40d283ba812f025c569809b804e1ab463640978d4a026c03f804d0022165c05f8215197e178404b80c50d263cbc1bb8b8f0af6089c38a80f31029031635282150cd6034c2348dec817f1a940ad80bf115603fc03f804d0b2e054c04d8cbd1aa631b4595846308d2119c0a3810702f20cec062821d00ee0534007873b05ce380436982270db2208456e41798666037c87d866a818b01340a980c4820f00441c1832f0bc619b43358bf50db243ec0c185f50bce37d424d40c5867608749918077163a189c316818c817f1a9403f804d0b2e054c04d8011024647642a28b2b08c602fc062810682a714bc21e84b2820f47641d38225154e0dec03b8241077e05e4938818d0e2a1b2c2dd844708361eac4b68e3f0a1d026e22486a50cd619a410e8215020e10f403b843526ce026c8ec815306f5026e03f815b08921a9433481070036013404d86d30a36144425882918b2e2b4a083c01b232e51e204dc0ff0036004413e82910716529c52f407f82b61a9403f809b09d2112400d866b0cd210f421a8eed05d64c8c8b98099232d026e0ad807f0d4a0d8c17c809b0a5a12343f684670e72147a04dc36302b60af403f86a5020e38047a68011013603fc9f9923f11560b5c1c58dc114a9026e0918ded232e026c120410786c61a940ad807f057a0be41bb84630b3a1c5439d800f038a0b44091810685a3004407f93f307160b42083cded017e3d3c083848f02710dde59586931e5e33c46e788f91bd90af603f86a5057a1f4463784690bfa1ce498a436382b601fc3528449003609b6335866912fa10f421a82ea830b25b44b78d9912624cc46628b4c82b7056c13686a5030a0ddc183cd650dfa25f43348ddb0da90af63528c1c84db1a94682415b830a056c13641858d4a0b940c28c690019061671c8ad2827f359437e93230cd2465c21e8435013245cc17541339a921302008c01115d503b634c8efe802303b40998af5060e2c2409f8a6d07e200640088a8520c60af436c81850dfe1a642218f4d12ea1c5470042bda0c600441f8801901da04cc57a8307027e0d8c091829523ba1b4c17593fb0a2e0af413b91d10e990d8e83180ed02662bd409f8d1b0d32406413b401187e20d8c076813315ea0c1c09f8011042a19ac337877325de0cd42af866f003241349fd91dd276d0fc66368ade802303b40998af5030a004456f4363a0c60d8a1b2c83d03810d8e0998af506ca160c1b14365827e2abc1b28a5302662bd45368ad1126603f434c843107a20d6447288a90ec50d960998af50b360d8e5e28780860f1f346708410826703b435b813f155e29b402889b713f204cc58487cd0026253473c80ff07062a1418181ff138e21dc4388c6516d630ac59b888911322654620825314a6166c09288ab15a24e0c114822d07e603cc08081bb02722d1c3f28187107221b41da8193053a0594141836482670c1c09980fe867f0a54260413f9a360cfc2cb869f126e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e0298062829f014c401414780a62d2a08ec0531a25046e01887d6816f014c5bd40a586262a5a051c6a309210286029803111160c4c5928ef107aa3cdc8a5917b0a12041404380b710da2244737836f05463f4a04fcc5722f500de1b3836f02d23fe201ac3ab240100c60a38031029e27c2019c6a308d21ae2018c11d0062313c705403193c2216401989d1023a00d401880170b2e27e404f89c9189200da04fc0351ace22144218e0a8067027c01940379b0a2712019c11d13b200c401b89d50066028c4f24033814a27a401989c10142272434c803513c2005c2cd832113f249144fa825f1389028605289e9006627046f589e0806711e4088804f023a27644ea80a513d205e44f286990066272413d89c507a223948474033806200cc06a811b014220920bcc11d13b227540188037014710ac0518482829f00d40198c171a75051e0bc89f8814b02944ec811d8a7e2772052c9dd014a27c401980371b0102963398ecc814722d4050cc4f211d027e29c89dc81370c547e54095829e386203ec09519f501ee5618a4507c6051a03cc68d284e10544ed406d8cda103c5cd40578b7a3c6202ac053003e417c0244053943214e4029811d013628b2029c9890f4a01b4500811d145a1a8404f80a1140a35c43e8811d145a01b450080a1140a1a845f8809f1462028c03e807b00f2015c02980a500aa166c2cb8e4b23421bb40da89350ebd02864c49031142a027c518811d145a01b450080a1079a4c5c5bf889901fa05ac4fe8a0905360be204fc06d1402047451686a1013e0af450e409f931201b4500811d145a028c04f80a106a60d5c50289fd079a0c2c1fd889b1052220479e8a150a6e44345084255a56a4802123c0811811073e36c8172823f38cc10684c080db01b408e8a2c80db01b47668a188137006c50c406d80da0964516406d80aa01f402b807b00a601e404d91ab023e468403681ef0146029401f86db0eb224bc71d91f5048e28c208fc06d03de026c051809f014a047c5068259145a1a6401f81cf04aa089c349844d0852411a12cc06d03de0b020e7c753208d047e03681ef0492073c08f82c11459047e183807e80db047c502806d145a015403e805700f6014c03c809b2356028c04f80a505ce0cbc34d8a0d0ed2253c4988c2b117609641138485133a113420d866f0db21d6438a869685cf015403e805700f6014c03c809b23560b9c197c07d00f601e402b805300aa468484b8c751bed01b60368a310136091e0068a1880db026c08f8a0500aa01f402b807b00a601e48d5824700d90be60918a1880db0e6c0368d96848f01f403d807900ae014c36c90750d15047e04d811d145a047c19d83831b2e22744988246823f0474516809b023e091e01f9046823f091c4fe80c7013e028408f424781360474516805500fa015c03d805300f246ac05180a506aa272c0738a0d142200fc3ae892f1c764264510869923ad04763b589530fea54a41e689888137047404d8a2d048e2884173c0a3014a0b043b481ef129e19ac498870c848f026c51682471462028c0528769129e24c47f7409b848e28c4051807d00f601e402b8053014a015404d91a10dda1d7c4968c2327e20be4504409b85ce026c50c43078f4a2622173c2471462028c03e807b00f2015c02980a500aa0b9c8d086ed0ebe2814173892f10ba425a173c2e7023a19ac0138a1885f317e450c42e783de091c5188a05014602841cd83fd27ae226a160c769179e3e72123c2c11442047437e8669083609241688a2d05ce04fc64985bb048e37ec508413f9aca0be466d86fd0cd24c8c09f84e327f6397ca9242f98b62384a173c249023a0b0451082d116b21bf43348d65140a0c1c4be80070daa262427180010fa628242e4837126950b465ac87c705a20c1c29c807f01d90b4637e86691aca0b946348e4685830b4451680a301420b9c1728a0905820fec1e3898885830474051809f1136227442e893105810b9e08e864d0492028c0528a050f62216c615885d18ca227449789c71b2e1d7c8238a0907061b6438a8b750f421a343688b5719d50b4608e80a3013e1da44a7893118560b068238c1504b106d6506858d2a9d04761608a2d00aa015c03c807b00fa014c0da91a10492047450287b110b62174632892f05ce28c44e38a090026287208ec2c1145a1a7c506805500ae01e403d807d00a606d48d080a3013e029408e822704b2218442e8bc3125e26742158a1105a23fbc51842d1897a1f3450e411d858228b434f8a0d013e029408e886110ba2f0c4978485089a1a5c38a9046823b0b04516869f00aa015c03c807b00fa014c0da91a10492028c04f82591f3a04740f782d106750bae3e6894c85cf028c0528fee823b0e0c34f81ef0146027c05082d106720d543b989fd05ce22fc41787f5023a0d141f942e7941a028c04f80a5133a1214215844d14221a5c25e87151b8e28c2168ca0d0146027c05080a5018e0b444ce8485085619542268a110d2e069c38a89fd0eb2047e3ee811e85a3031c04f80a1116e22fc5f9882f023e27f40738d1f14210b063b4894f185606d412487b11f3a07bc160833b07061da46288d968583031c7ce809f036a09243d8805500ae01e403d807d00a64684050876d129225445f98c5d023e27f40738a11058219542a942c1814602940b941b58d32) (ReplayFast.packedGroup 6 0x1f3405d8010849704440878ad515a6005c2c6801104961f3456e86ed1a3a2b5c8e78a77079a0e6c6c890c9173e03e4148d1a50931092e00b80110b1a043c56a877d0ef20d4c3508a770a6e2b5c1858ac328463cf211fc10f15aa0a4455982bd14ee08fc5b18b8d1542291412586a115ae2b4c00b853700222b0c38f8df9079a107a125c291156608fc15f8778847f08fc47f8adc847f043c15e8a7705222acc56a899b0dda08fc56b829b148a092c4b287f515a6005c00883cd08ce0f6c864423f821e2b5468e823e857b0bf41a982911566043c56a8ad3002e16343e682bd00210bf61488ab306a61df415fc58d15a50a465698291148a166c15f87cd22510afe1488a45002e00442cd8357021e2b5415ecadd1a3a424c56b4097802e00442cd810f15aa32248e787cd012d0a4615f8a7706a60a4456e8ad30f9a0af4640877d096a15e2148c2bf14ee0bf4550829118910bf6087887315a90afe06a810f15aa0bf45508e1711b223745b5887b057e2b7484c8ad915a6004c17580ff070637a217ed18b15ba342c46988dd166e20bc43d82fd1586035480f8a0307de39f217ec6ab1dd10afe46e887b073639f2125c10f146e2b52120c5a30cd212cc1208ce30e21090633484b3095e1bfc81b412f8a6e21a2085c10b04363334125804f025e37fa087c23f0013002408782410f4a1f4415f8add13361c5438f8ad70d3237ac3478a77044e0b961e682968013043c12087a50fa2002413c82bf0012297c1208add1bd653cc53b42bf80120afc13ccad70e3e297c1e6823104f2026e04d87aa857f002452f8303148a090456e87a513361a6415f8ab300fe2a8402183d1105622744b0896f1f7a0a641e6821f05fa31148d284a6857f1a6415f80090b1a40fc17286bf06b10b9615f858d207e1a640048a5f0606090456e83cd06b2259c17284c10a6e239c96d8869044e1c5440a42e595b200fc184908c857f043c12087a50fa10026172800902160afc53b8465009e092e10d86a706a609ec1254465857e29dc66682410f4a043c2cd87d0857f0afc922859b15a50afe004824115ba266c40c846680130b946c4804f04822b7400482bf14ed0026522899b063a11940048ac285cb090456e899b1b160b9453b83cd0616119c23a870110310b961a98cbd15a5090647f810f83d600441e6824105ca2b5c235810f0e3e3b6c71a87ab10d215f453b446b83d6004456e82e515ae090452283cd0e3e1eac4b688811b32378c52f8e35220629da172c241148a07ac008869908622f141728ac315a640042c68aa1156611ac56e84bd06a61d8c52f844d07a22412235c241148a07ac00882e515862b4c34c83cd16b213ac56c80ff0af64232172cbc50b062b4a120c24108d62b5a120cf8b11ee297c0f58011079a266c118810f15ba0a5c53b8db30481043e3398a5f0b3a404407f82e5021d11ae5e2858908d5167618983d504f115fe4a987f524ca1d448b14375a4f60dd475f457b92da2204a7145778716406a2afc3550abd15d6460811c8ae705a449086fa88772ef42c8843b25c5159601386808ac70d44990455f81ce4bbc2604547889e0b022a2cac714ba093c565453d844a0a5415c870e8a6b159c72f86c70981147e45082c08a37039c1a88cce8a33146426042bf8a2e43a20e6c2bf0399146611d88da8a2f086c8e7835317ee158c19c4515a5ae1302289c259214114464c08a628a1f1c54369835b807e143a130c177065d04ee7718788827304ec09c826106b5143e38c8afe8a171c8c6d04501a2c24b7c39f873d0bc9139e37586e902391396744836318f9138e4a38c4f129e2dcc50b8570899b2b5c67f8aa082372d9408d43c3855622041e144c785ce047225ed19f14ed05164cd814515a912a62de84a784b20472120cac314be1c7c1188f351cc9026e4b68761122100c6018809a80a7014c120419b80a6066a083c0530062041a252c03100a64bb20c2c03100a60612022c03100a6011207dc03100a603ea24dc0530cf912660188053228902be0188053015d125e01880530c2d108e0298031084512560298031092d0a5e0188053052d11d6029803108e9124e01880530a29124602980310cb9123e0298608891b014c2bf422b80a608aa243c05300623722242c03100a61bda01cc03100a600e223bc0530062286a238c03100a6443a233c03100a6183a232c05300622f52068c03100a60342230c053268d0b7e02982de88ab00c40298bc6889f00c43f5444b8062014c8aa444980a600c42d4443580623a4a214c053093100ee029803100751056018805310dd055602981548827014c26643c38062014c1e144118062014c4ff440f8062014c9ed414580a60512206c031265907ee029803103f5100e02988f08803014c0188bca87e7014c018928087e3014c01887e2878b00c4029898c8557014c01882aa877700c489843b98062014c39643a780a64a4a1d2c053205902e6018805301710e46029803124c10e3602983a486ef00c48dc43718062014c5a0436f806239721b4c053006242f21b1c05321e10d160188fb28667014c018853c865f014c2e041058062014c082432180621f92183c0310fb50be601887de85cf00c45a342c18062014c58d425f8062014c407425980a600c440541b58062014c40240878062014c043417980a61fa20b4c053100d)) (q (ReplayFast.packedGroup 6 0x346b68dab1cb22c9c0be818302a218d465385b882a331b42f985f70b660542108c0170f9a39e4006801283ff005c2fc8012827b234c4388f46818b002400b82cd1d9a004a017c123002900260288ae91c8a005409181ab159e0024017807127e500be722812303562c24a2980090b2e03fc55f8c491b162a0c1c2862480130024017859b15d100be0d58013005e0312028c53f002900be14d86a1007a2b72004c02f053600241088a6a801306ac722827b00a203fc0048af303fe06ac5848e45157e213c1c291c1113640e2028c02f1c8a06ac5848a8315ba048ca298e45024603fc18981ab06aa092402881111612002455f884f155a14fc56781d906060ad409e889b12da0a861fd91631cd60a840e0413d9c7e22042a9813d1a0100be72281ab005e06ac1528a83239e031400942b58e4e08b46a040c594a22ab4535804303562c240048e45157e213c57989b3024614fc07f8acf018a4ef40ec83e308e61c9c1a282c0854b06ac528861b1612391455f80d5002a048c07f838507ce2e7c8d28799037a1262150c1b5107d09d6294806311a1092e9b38d54801306ac004827515d20a6c34c824b054237ac6c48a830b56186c5358227060625cc56e83850bf22a62150c29b15d2092c0048aad14a21a641528a6b07a225bc2c6903f03562c2430d835915ba423415086be854b09d414d824b0d3206ac58482a50a2e186c768888112da2b7484682a1804e2c02125c2a114a22b7409180ff00122ab413a8acf05361a641258d5d081629aa150cadd02460a6c57481ab1bd6166c92293f2853706ac722802e84f7048c0094279835600ba13ac53f15b909ae0d58537005f006c0094009835600bc584853f001100be0d58e45005e01fc2a4824b94a22afc0d58acf0c3607ac5418add07ce048c1c280fe805f06ac1258d8b054200ba125c1ab16120a1c72280c4847f219c160406b80d600520f5c21b0d422fc413d866d0a2e128408541dd819e035c263406b80d61e1400387d080d706ac008806b0d6e00fc0f980ff03ba30ca0b3c3210ab501ae57281eb03e603fc0ee8ad318663d840b3802704ee0df45e2806b0861059e0f98ad303ba2b1407f878518661c547b081670d1e08948a8895f110201e47c3893c844b12fc97341f38bf200520eec1670db21b743768ae515c21dec3bc866b0cd20774035cad3000e14e4991806b27f601fc2458e2883d706ac008416782ce07762fc8ad282cf179c07f838b03562b4c0088167078e1a8434c8a61020e2b820d5c0070029061e5518e2f15c5057e743956c828b1e5c2ea8187058a01dc21084ed0c5e06ac29d92fd0c5e06ac0c3807701ce049c1da8b830ac22e64780410f95be0f3400a8adb06061da44a3895317ca1fd41fd8197196a1c9c39283f0821b1c7c6f140bb802a3d4203dca5f002a2b6c56a8ab30ed225244a7895318c224c43fa807b01060e0c1d58e491e75020e569899b0f3e1e744a687f30db22b6416182b90fe2371484c86e50e3602f42948a8d119a123c7d0407b94be005456d8769129e24c44a48c2317e6318456a8ab313362b7437687f11b8a13fc3c590bb07063e545c88d1e802b07ac009c013002a2b4c0878ad50dda1b6c56e82eb15b1004e009807b002218a407f8ad314be0c0c3018b35007e043456e407d8e4e0ad200ac383002603fc569801100f6297c0878ad51d9600547d0824f11362b6443a810d138e29da00ac07b14be004c0088ecb0706043c56a810715b9004e008801315ba02ec041810f15aa004c56e801100f6297c4cd801506aa29141e6807d1566051469f8ac310d201c41f1810709222a841ce839f188a46942548872828b0044087807b079a004c56e8ad514be0e0c083c6ed0606077203ec10f00f6020c56a801315ba297c03e86ed06060cfc083407d802a01ec0418ad30b1a0d5429b801104f20cfc1128cfb06f21dcc34f809903ce3d5a00ac10f00f6020c56a801315ba297c00a86ed06060cfc083833706fe01f48db410787060ea47428e76802b043c03d808300262b7452f8ad5002a0e0c1d4810713a60a545a987152875041e087807b002a0e0c00980c71566043c56a8add00f601c43768aa10f1610aca7a895e802b0cdc19a889306fe01f490a817b002a057c06e4083821e2b5456c863d002621f456e835f002201ec52f899b007e0c0c86387f11b8e24bc496839d073e38ec611891b23ea1e240f992090016041a009cad30022004c04140bb94ee043c56a807b14be266c1e68494812f1c94160408380f6297c0878ad5104e2b6203dcad301061a8403d80bb1566043c56a80170f9a24dc67490010b0600446b88a4515422b0c53b842b1a460c2c4dd408380f61e1405d8ab3021e2b5c0418ad3002e24dc2cb85830022025c550408395a62b5c0a286ab154201ec05d8ab3021e2b5400b87cd0a8600443be8a450e3e0d4c1e68a770f5625544b6808315b105163558aa100f61e1405d8ab3021e2b4c00b85830022025e561871f028901ee56e810f15aa1bb405d823f15a6005c1258ad70d42004455985bf0b7a266c1358a77012e473c52282750b2e2b0c55083e303b2104424b89310eae1c54393807a84d72b4c1258ad70d42263c0878ad515ba02ec591895f10ea0e6c1358ab284972b4c00b801115ba043c27040bb821e2b541258a45171a0a6c56b8ad3002e) (ReplayFast.packedGroup 6 0x117a026c43f0ff20134049806b0acd024e34d843f0cda0acc14f87f903ca1a4c2c88593089a14e456d92c10ed6024c4a3406ba50e40a2026c559056610fc34d866d053e25f40f78c8501d601ac3838271009a407488c80bf070206c491f8219018e301c9fc40eb8ab2031c159869b087e19b414f897d0a7207bc64286d901d60904026812d201e02fc0d740eb8d360a7c1598c85024e005c4df80eb06b204b40948121031243ea093c2b30d360a7c29c80bf039503ae2ac82b3087e1fe434d866d053e07949388def0a6e14e42608c850e963ce40b781e701d6054c09385d28397031c34d843f0cda25f40f78c850db206be0d78adb0ed6256c4a4838318460de44fd41af960a319c54140bf8ab2157406382b3087e1fe434d866d053e07949388def03de321436c821d088a0bc405f84b3009a01ac07290fb0e960f840d78b0515062a641c28d30835f0c7c13f40bf835206bc0e5897d19c614cc05f863306fe09cc1f2429f887e0db214dcd250e3a0b0213dc7c90baa470a13bc6d921f6256c07490f484e30d644e74263843630a4877833c844b08d41e48346843f266c55985bd028d08260ca801512b62b6a0cdc9530fea251c59b83cb026a0fda0cac01515b6007c52f8ab313361b643c386dd0dda06540cd8ad915aa2b5c6098a770436432c33786a927f600ec1d38ac3151a477469c419b832a1bb456a86d9002a2b6c00f8a5f0d3a432c6098a76832b2acc2df899b0b7a1bd40a788490dda005456d801f0412066c102830f1add03263a880af07ea06541fe40c59566319466c8ab301aa2fcc4cd8553018a03545f985510b7e16f46118c6522f204741cd83270192075c173401f843e0c0c3b489530fea09744a78931048a30ac00f8947189e2b4c2dd822520961fdc3f8811d028e14843c3883b119a0ff40dd8195038209c46318adf04c613ec292856d15422b0c2fd85810c61098e131825884e323341b784fd04c70b647bc852884bb0e7ca6e42258ed2253c4988245060630ac00f83cb044909163798c5a803f007c011825a844b0b741df87691292308c111825914560472111cad30a121c8439285070e362b5c56f8b3115b23a3c2fd8ac2843f2acc0d2c769129e24c44a987f506060fd43c387f11b8a13fc26b839b07f6458c9338947166e25246118bf31336208c0a3814f1076207c0d281bd026a0c5c1bb80d912f506963b4894f1856252461183030382049416d8f7882a3051c13141258e9e13fc3c5812384b20e7408e410b83820ff2068ca45151a538c1ea831322ee126201fc03f002503361858e20818b0c2c202406b9852039429a4069a40634cc73f403f807e14e400a4051879a0f0a01fc01b1dcd009e0138014805f0c04793401b80a201a401f854b00d60314088859b06aa005400d90930a9601ac00b812301fe22ac066803f063a00bc008876501a2298c7868e370aee2cd444b827d0db22f942878cb481a31bb4189838b27e2492c61983d312be25644b285e90bd61c9c0688e3b1112056c3fa825906ce38dc1fc85ed108a0a7c1018f94819b2b1c52e838b020d031600a806b002e01a42a58011024603fc0628ee3034a30ca062c54b024603fc189806b002e22ac00d8069005e1e14062871519ca21fc44c8e3700f228e45b48a5c80f31a84066822500f10316189806b002e004465a8c3312da1bb44408a491e7a2b1a034c051005e031434c803f0a96042c70d8b2b00da07bc0358deb002e00440348a9f1486297462083d10606010c430889d12de2f0c10f8cb51952469480283f080d301ac00b802f007e03146f5854b00220054091802701fe22ac0d28b2512da25ac1898e3f1102308c40b929b186a48a4214864b0c920404173403f807e01ac00b854b0022005400d812301fe48fc455806910fe25ac1a38b25048a0b5a01fc03f0f0a152c035801714f647243768125044605440358017002230cc41082458e2a089c0664125807e29ec03580170a961bb400882bb005e29c44c38111024a29d453b887303b2048c2df85bd01fe1aec8a88c3324960f4c4b287270bd603443fa841107f101c666f8a7e807f00542a5812300d61aec07f802f004e005c008803f09761e1461180691c7900be3c2854b00d6005c0088597005e26f403f8d8b00e2005400d81230a7e03fc1228cb512da25ac440806914ea357451d42458e2a069498f82e304ba0df2017c7850a9601ac00b859700e200bc07f8011048a472453d869f0dda4fc4619895f0e2a2204347822723f909163c2854b00d6005c2cb8071005e1aec07f82451afa01a44b5889900d6005c008827114921bb41e383d707a63114068931684e301ac00b8011061a103c01290e6848b03fc16b80108487090c122827105de3c3a0ffc597002e01c6624807083574854661402f8a9600ba013c0270035054601780fe80d7152c4cf806b03fe09dc53c81ab002201fc2a4815084ef06ac0ff806b0a961e14198807084230c044ab40278246009c2b293fb04ed02ae1eb849880d706ac008806b042202aa035c21114f2152c0358015024603fc0348f1a84232a8c2a5878503fe03140f5869914c20054003812300221f4407f8caf0ec6291c03681ef10bd07fe0d5854b15c200443768015024614fc07f806b249505465bc8466818b152c13c4013801203140ff80170422004c3e685c91d9a))) (q (q (ReplayFast.packedGroup 6 0x25600a8adb009a2b543b4894717ca19cc0a68add0a6e0f348468ad9012a0eb41194095802a2b6c05183cd009a2b543b4894717ca423456c8673029a2b744a987f51292222c1c7852f0a5a148403d862d03860fd417a809505e6130204ac1b9028639bc54692b50129070e00a8adb07061e8436c90d10e2a381426040a3802a2b6c2c5807b03e22b741c786310c5e06ec3e4876915be251c4a983cd17ca1fd484683f715b20e0c70c81c3014507c602681b7800a2b520d7c01515b62b0c4cd80a7012506660ba84df055e0cba0b0cadd002a2b6c4cd8ad90dba44e48ce8efd09f242ea03dc1b715be24ec00a8adb04122b0c03d85e702c22a843b7894723d62b5c0cc8ad5029a2b743e492c28333179c0fb8209036e2b7c49d81610332005456d8aa115861dbc4a38c4f0ada24ec1048ac303ee113422b8ad71e0613020cccaa11586005456d876f128e313c82d894f185625245f982c913362acc6bd8b31010a133422684530206040411e825f0d2e297c40f82f9044e0c0c6c2825308fa07c405f4161802a2b6c0db8adf0c0224ec1048ac300f607dc2f3899b04462b7405d894f128e0e945b98c4f151a001456a8d7b0ac2291430e861902c22acc598844d035e323452f8ad7277637c456c4161898205841478198835f16640d7804b15aa1aa42584223836e2b7c03d81f70f921efa104c5fb15be06de2f383cd044501ee0fb85e7002a2b6c1df81b70412026417682e900f62b7c3098bcd04bb36c460f839515ae11b46aa407b802a2b6c10483bf0bce266c2fd87b907be2b0c546807b14be097456a87690466251c5508c4f20b6099456b856d089a51da132c769128e2cdc4a78b731bf21c841f9425d843a054c56e4233802a2b6c54680b314ee0c4c56180050ed22b744a48947166e35745228ec706ea3ca456c407b802a2b6c0598a77049204f456e821d0ed2254c3fa8f3b0706480403d4223802a30f456d4209836e24ec1f441f78e2a179c00a8adb133608240fb8adf0bf624ec56187430e7e2b5c56c822315ba1b748ce82650ed1088e00a8adb0c862b0c4cd821d15aa02ec4a38b2d17ba313c16f421d9c1a2f8453b80b3151908661cd82970616502a104c7b515be07de38a85e71c1202ea0ebc6c10d86192426885030aea12da070c179107d02be1eb8259085102364a486ed011a31847ca4005802a2b6c4cd86ed043a0534070876916d624c45b9863b000a08cc18a8949128e48b45d18e8918f6308c59b81f7068e0f2c05788a704324624104920903ae152c23d842e84330e7c1f6814709aa1d7a0ebc6ed002a2b6c10e89311b8a297c3af8b6b1746075c50f863b043229dc0f780bb128e2cdc1a5834707da0824719812e843b00545e08ada84331bb40fc8d1481c3053468e80e083230f2c160414d802a2b6c376899b074e2a3456b876b129e24c40a687570432412458c84d70321086600a8adb0ed6251c59b8949184631843c28a1f062a09048a183bf07da2b7c6a78ad90e6e0864747414d802a2b6c3b58947166e252463086ed029a087412083bf044508760a6872501c108667388dfd0526084e49d87d481c3005456d8adf0ed6252463086ed0f0a193458c81910996482426b863b0c7a03848688ad9029a276c27b84188323266c00a8adb0ed6252461186ed164229dc3c5839d07062c640bb894f1262251c59b819122ae31840a3885104322e8c1098237068e0fb41e58757024a1d7a109c01515b61dac4a789310dda1fc46e284ff0299064600a8adb0ed625246118c610dda1d8458c878b0cb205dc0c8414d802a2b6c3b58947166e2f944a789311292246c6118c6113360e9c376814d07360e7c1ce8a77043a084c8d283cd048209743b081910cb109761a3917b090a07d412f4241943e0c541a3421d8dda377c8fa8ef30c7a1c7426d811d10ca23048b686c503aa0a02109cb190ed605341ce839f07360e0c4a38b37129e24c44a48c610dda084c3b083150cb2482410cc46103de09246db801e84271bb48ab873508ee249449483cb028e215c1a3824503cf287c11b4191802a2b6c3b4894918c20ab4376899b0ec2075c18b8b190cae11c49048260829b2cfc4a441498c760acc56a40b387820e1400a8adb0176254c3fa83f7061a2524632832702da3e241fa82851a32222c4cd83671b2a07540c880b305962eb40a48835106e21240bc81b5040a148c0a641e5802a2b6c67680150c462b6a0e5c5bd1bf61dac26e8e0712910236376801515b631846118bf30a96266c046878b0856347c68482ad0a9e34dc1918641003e11820d7c01515b602ec4a48bf3184606bc3768c6100ae251c59b894f1262152c124899b031206c487e839d041106c60b483911096255c06641af8b7e456c8c44189928e313c4a789311a4a0d0472d90d082df005456d854b04360ce419a80c70706082467c4153800e005456d899b074d04f61c5801515b6266c1818d0d0ed2007c4a4894f12a6152c61189310fea41ec122812784ba0cba090c007002a2b6c4cd803b0ed62acc4a38c4f01d6086c08f8a451bba09dc6138aa081d719cc06ac2431e461302066c1030692068c04240bf8aa634dc06c40938ed6251c61d8663094d01ae026869b08f22b0456f853f14a62b4407e8a8501aa0044583830b0ce604f459b8c4f042603347e890a50ae2068c12f88b11cc2) (ReplayFast.packedGroup 6 0x31840628add01662a346968d2f14060c2c08082850122132c8af92b501c2064c41c883b024236fc3e48adf22ca096417d80a881c3005456d80b3151a031456e809109964ad401a8ac30ed6252463289530fea03ac1858285128e2cdc69681011a5e2fcc8ae8be518c20fec652830314be038456f9165211a0b0456c8121202a1bf40af87f28243266c56a86ef0845038601a801515b62b0c3b5894917e602448af8947166e03ac69681011a5e254c3fa915d18c2031456e87a50f92087456a86ef0dca10040c4847721a1024601a801515b62b0c3b5894918ca254c3fa80eb06160a144a38b371a5a04045018d2f17e645746278be5129e2dcc0628add00f6266c0a38403107615440e083fb07ee3294208832322ca349456f87c9043a2b5404884e5049a2b5a062c0eb002a2b6c01a854b13361dac4a4894712a62fcc59b87f522ba499c0908a771a5a072c062931701c2064a090c01515b600d4561876b02421e944a987f5128e313c4a78c2b1292308c5f9800515aa03ac0938a5f0606069479d8ddf0aa20e0c56c80c7067607bc1298227046208b456b8fe50e6e105c22692c50ae22cc427b81a10895049e00a8adb006a266c561876b128e2cdc0028ad501d605bc1a88ee1069a3604113844d00764c4c56b412181d6005456d803515861dac4a987f524ce251c5f2894918462b7c73591a5035d03ae0908add036e005456d8ac30ed6251c627810b079203aa085c19f034615ba075c12702422b7407580150f9e1e9401a8adb15861dac4a987f5128e313c2a5899b032a16f40c482c104b2112c41c8d7b0b7e104410f839d0215049e00a812115ba2b6c3b58949184637440908add01d600543e78adb006a1dac4a48c231bf6106c6ef8ad919ee29dc03d83bf1d1e2b5c4a78c2b0cde07bc10d912714bd048607587c90bdd03ce69b80d70caa121a075c3bf00f61f042f740e58a9a323c20140498aa2323c2a984db084a047417c83111ef900d600a8adb133600d453b804915ba0e6c039cc130616343c4ad8199175d012601a8a77156601cc56f807b0baa4b3490087c901662a3412a83af09da03943174035956601cc56f807b009200d4546815315ba0e3c9668b8924021f2413d870f0766324427680e58b1e43fc31a403580922b54559807315be00d40794049956602ec4a4891b184601cc56f8e0d15ba054c546804915ae4b0456e812102c10126559807315be383456e801515b63f1c0248153151a02ec4a987f5133614dc260821501ca1a7452f83031b6e0e0c8ec8d0d0996049a072c4c1042a14643368db70882476204ad1d908821452039c01515b62acc4cd83cd012a2b543b480051292251c4a98add071e222c5f28b370fea423456c80eb14ee01cc5938e19192654941c18a8d09960fdc1fa8e6f062631148bd8165082101ce00a8adb012a2b543b48947166e2f944a788bb1292222c0248aa11566266c0b18537158601cc5468ca906263cdc2b581011122498c31f815480e7025456a800515ba2acc0758a7701d214dc561801515b61da44a3838f00e6549436c8b37009203944cc8a4503de4172075c01515b60f3404a8ad50ed2251c5f2908d15b22acc0028add166e25246328c61071e01244cd80b30bae34b454680eb1c3204bc072c0730b1e039450540eb928e2cdc696830b12a61fd44a48c6507064ad41fb83270336132c089816d02a1025600a8adb079a2acc4cd809514ee02cc1858769151a25244a38c5518ca2f94155908d15ba0e3c56c86fd202a0e0c95a832508822db204ac01515b60f34559899b01d60e9c3b48a8d012a251c1c18be50f561c541ca813321f603a4060413382662aca075cab30cea2b72060ca13098102561e6899b012a25244a980c118461fd4901878a818325240458c231ede0cba04ac0151a1a2b6a024cab3012a2b5c00a8adb0ed2251c59b80a315be012429b8ac301822a340598d5d16ce29dc522811f14bd030600a8adb0ed21c5438b8ad90a6e2b0c391872112a61fd403d87c5077e030408180fd04b220e48b08add000a15fc56a81c1056603ac98b8a7681832b0c4a38b3706920d343b0867b09c5012600a8adb0ed2266c024814914be00e49604049802a2b6c3b4894f16e63a244a88c5d128e313c4a4847913362f746a3867f14be08d49608c3111220c2c18b8a7706c60c1c08f87fb148a01247aa8d7a8147005470a8ada812b2acc0268ad50ce6162c00a8adb012a1a8c52f814d0ed22b744a78953018224c43fa83bf0145025600a8adb1566013456a86730b1602541df814d0ed22b744a7895312621fd40d4814514be028e0518f3b15be0e0c90041a9802a2b6c0268ad50ed2251c5f28673029a2b741c783bf0b1601ec8858adf07ca423456c87a11fb64ad41f481a90ba5051600a8adb009a2b543b4894717ca19cc0a68add077e05143d2908d07ca2b645aa87030a7a13020a2c673009a2b540a6838f15ba14dc2c58adf24021f240a282331b26159a04acab3009a2b5404a8a5f018203ce0028adc8183005456d858b00f61da44a7895312621fd40518cd715bd028e18185d500f60f3479d83fb070606ec3d086310db2099a04ac01515b6013456a807b0a6e19cc051852f029a1da456e8947166e070c56f83cd012a03cc0608d011a5a2a3461b8a76838748045c492cd04aa3a3c8778e6d0769)) (q (ReplayFast.packedGroup 6 0x251c59b801f011a29142c280a315ba022406791f306162b5c4a987f5077e499c08d8d6e8147140496f91611f4a0efc5c594b91a5902360028a770616005456d80b3151a007c04880350ed225246328c6100f6044473e918d07062b7428087c915b236fc94c8ad50b023aea041c76912a61fd44a48c6500ba0e647be80d71a620c3c1888c1119f210ac20e817105ce0ff44228303040900ce3b4894f117625246328c610bae020a00fcadf002a2b6c01a800514ee1da44a987f51292319462a899b094a0c2c1e682851efa007c52f803301462b5a019c01515b600d40028a770ed2253c45d894918c202442a5899b00662a840418ed715a9020e2159499182237ec06780450805007e048801515b6001453b8adf079a1da44a38b3720222b5c0658d67044e360c0598a8d17ca15a40878c630e2a182c12e4005802a2b6c0468a5f0ed2253c4a38b73166e020c00f8ad7000a2b7c1e6810c800b020c00f808d002a2b6c52f8769129e2dcc56b93bb15b2090c04880d115ba00140c08ad48107005456d8035011a297c3b489530fea253c498894918c22a34055813d1f422b741c18082803f005456d8035011a297c3b489491846152c05e8ad901962b7c0688add003e377a068c01515b600d40468a5f0ed2254c3fa894f1262252463083ab01071f24706808315a9032e00a8adb072a252a05ec091011a297c2b4801515b601ec05e8add0756140456f810f1a72150463182951d061c5412540bd8122023452f80350a9601ec00a8adb003e001456a8d391e460a5405e8b43202e4cec98440bd802a2b6c0468a5f006a1da44a78c2b044e3614181854b1542386c6fd868908fe073c36940ab951a005456d876912a61fd44a38be5060602442b48adf1d9602ac05dc98507f502360468ad7019602ec70680a315bd02ee56a80bb151a023456b863b002a2c5456d40bb811a2b5c31d80cb04920c7400a8adb006a152c1d580bb1292253c4a3895112a631844988b73166e31743fa80d1133202f419a80c706a209445229215018a30dc1df806901c22e8c1db82410c0e0b02070c6d90db6324c56c828d0fe503460f782170cb21fcc6ac40cb95ba06dc00a8adb006a2b743b489491846086c0658aa10d5203448a88a8d1616106c21e941b2841034636c90ca8197086c00a8adb006a2b743b4894917e6152c06586d9032a19bc20d855529963432065c01515b62b743b4894f12622524611808d15ae454406880eb01c2032a075c035002a2b6c56e87691292308c075808d15ae253c49880d103ca086c4a88c5d13361d5c208878b07060cd419d8351018e031452240eb8b7e0e7c3c940e1951a024438a871715b21bfc6a48d388197005456d803515ba1da44a48c2322a22a344a78931011a2b5c28581e50436254462e899b2842476c0638351148a029c06284110195034629287210ea9032e00a8adb006a2b743b48949184607944a78931133605cc0928756818b06f407c8118811b024401a854b00662a840628add011a2b545fb812b09e21504221408d802a2b6c01a808d0ecd031600a8adb006a02440198aa1018a2b5421591ed006a005456d87671292318484c8ad9128e2f9444580910ad249ec3e48adf0196324c3d08a8d1d960e0c7788b250156067438a900b06d5032e3e48adf006a005456d87671292318484c8ad9128e2cdc5f28bf30db22c9c3cb8f951a3e07bc06391a5067a266406840c5802a2b6c3b3894717ca086c34e8e0d1aca2b7c1ca8cb48123024453b80c515ba038456a8e0d15be032c26590ef01d6005456d80350ece251c5f2908d01522b62070c09114ee031456e80cb099643bc030801515b600d456186ef085a1d9c6fd8949129e251c2dd84d718c224c459b8c4f1b8a1d5437286570cbe297c6928ad90ec219040f782031c32211419e8ee106d1032e08b86d9002a2b6c01a8ac301c21d9c4a987f5128e2cdc4a7893112922fcc6308ad501d6266c8ae818901ee032c32c8d330361032e00a8adb006a2b0c070876701ee297c09081170db206244a987f501d625245f9915d128e2f944a88ad5012229dc0628add13361d8431e86410c7e2b648e187c915be469473581b504be0b042088837107e0be422780cb07f503de00a8adb006a2b0c0708767022e1b640c489530fea03ac4a48bf322ba251c5f2894f126231844a88ad5018a2b744cd83031e761fc46e283fb0706049c3b0863d0c8218fc56c894d0f922b7c3938e6b036a097c1608837107e0be422780cb8382032c07b814b1011049e32c8d091a6609d208bc01515b600d456180e10ece254c3fa8947189e253c615894917e62b5404880c515ba03ac4cd915d024e16ec3f98dfb0aa20a742128147029e20ec40f812114be0c0c1fd8cc90196045c1b8825a824325245f98035158616ec2a880c7018a2b740488a770fe617644a38b370242085ca108ee11a022a32093c01515b600d4561876712a61fd4075894917e645744a38be5018a2b740488a771336442c6498adf151a45941eb8e6b0a8d04862dd87f30aa20ec4063856281c3024453b80c515ba383456f80eb002a2b6c01a8ac313361dac4a4894712a62fcc5f287f522ca42348ae8ad91cd610441fa8383015340542dd87f31bf6106c7184091802a2b6c01a80eb15861dac4a48bf312a61fd48ae8947166e2f944a7893118ca) (ReplayFast.packedGroup 6 0xf0407a8081070a1b8436f8007011a0d6c8468d4112da21d47c28f7f039f00a420a40f5839e02441e080a5020a03dc36c81c301e21b8436f8e0d011a42344b6896b12e222047c287f501ea04ac844803e81eb02441e080a501fe04241818dd72536270c8b183fb091e047441d82e701ea064a10ac21502d5084e19b833b0436043a0f6c1ed2565032e16a80ca841310e433441ff8a6e03aa0fbc38307361e8407841f3866e0cd490a80d083e3070c07841ed8f3a069495a41eb8dc21b7c08e41e59d42023a0f1c01b01d503461bf8aa701a1077656586dd159d073e07b86db0079072e56586db158d070e36e80f683770e740a341b78cd219bc354897c83631d9c4a48bf322bd061e3ab84d90eb9016e0e381870c61011602d8044835f1d841a141a988ae124a0d3c23d0a5500162e8800482af055c002415982b200120d2c5cf0009067e2fb8004833317cc00241958be200120c3c5cb000906162e480048303130c002416f898a00120b6c4bf000905ae6368004808b136c0224165891203c2041d1bb0845016602c808282c34d8c078415fa7fe00f2010c02103b903ee64d80fa804b00942384155804611820a9c76901d5054665d80fe829b327407f414b8b720012004c0091fcd029600480a480a700240294149801240aa0a2c00903c5050600483ea827b0024251401d8012007209cc009163d04ce0049520825f0024a4f4121801236ba08dc00927c504660049496822f00249fc4113801252fa087c00906b9043600487ce82130024534410580122b9a07fc009135d03e600487d281ef002457f40f180122c12076c009155503ae0048acc81c300242d240b980122af2040c009150101fe0048a4e80f30024359403f80122be201ec00915e1009e00486b4802f14bc2564013801237f41098e8e8023002422e400d8db22bf45368b030ed2253c49894a88013001c013803d002607cc07f801714c20034088801b158a24f4440889b1c6e00244b68885108603f477c8011164a0b849d78ad30c3e1dcc4548d3c807b004c00b81f301fe001c8304027802600f457080070022006c56281f301fe0f1c006801714c204444cf8303004e2c948d28c451cd64ebc38a82c104b22b4c01f889b125e40e48b1844f14f212346e2852715461a7c4e7868f146631b201fc01b002607cc562800d022224fa013c01303e6006c562800d0222009a01ec0070022004c00d8ac503e603fc1e3800d002e29844cf864d007a2b8c7b093af060625b44b789711b3224c43fa87f10eba0fd41fd9163240613641c581bd0ae6190c3988184807b40fc2188699000e004400981f301fe0f1c00b8a61001a1f4403f82d1154607b417040178036005c0098ac5001a04440f98ef9127a22044b68007275e004200bc007002d009e49f896c802f004c562801103e603fc350800d022224f4440896d164a001438a82a6801b004c523800d1b16005c350803d0009005e0098027158a005c523800d1b162a8c0f980ff15c6001c22b8011078e3d849d787d912da2b946cc81870d4e362492c4027801a004c5238de504d500360038013001a07cc367400d801a006e29f8004801b07cc07f8013000e004400b8a47004e13a41aa801b14c22b1401f807901da003203ccaa303b20f1c55a8303133e2b84479824f15ca001404088d311b223745f2888902b62dac4988e6b164a46942c38087036a1c54160886d106e0b1c14190ef18061d8431f803700f202e2040c00506061e142a785530b7605d40638081164a1c548128797066d02064b6896f1c7624c42c3840300f3149c839403f83e603fc1e3843115c2093c572861f0009009e13c801b802e004c523801b034e157c274843a8037004c53081f301fe1d9453c801b15c602f481c871f258d006e0f98013148e165477c801314c2005c0f980ff00362b8434c837320c1006e0098a7903e603fc1c2954906064b5200bc0130012006c00b889914c207cc71b80fe8037004c523800900362ad42ca8357000e2d4200bc013148e006c55a81f301fe308c0408a790abe4fc457040138026006c3c28017002207cc07f87650146009c01f8a7304f207ac8e78ab70b06165c3768c330e2a0d6c03c8ab2807f009c009801b0146264c01f80e102822902070c01303e603fc00b801102d6226443f838b078e0fdc79b811308cd009e0f980ff002e0044009801b0146296c0138a7302d642ca013c0a30026006c52d81f301fe0e2c00b8011078e1e140ff810706062adc1fa889918463abc0138aba80ff164403f40d183d22e12065c23f050102f6003808c816b00c40a7400d801a0012059c1010689001e0038004815703c400240a38a720012050c41107fa32941cb84a6812303fc54b408d80222c1a044c71d1b4100ae015836280f702d47da4003988a0c4c0508003020900d63298c10803f0c4417c4015a27a00da002cad3000a29dc0598a8d003e01ec01a80911a72005456e87c925be31c47724015812200d400f801515b6001453b80b3151a01ec69c830b0ed2251c59b894918ca308ca2c91f315b207bc7478b2f1ec500d600a8adb000a29dc0598a8d003e02443b48947166e25246328c2300f60234522858501462b74a2c808923e62b6406381ef006a1f143068109038a04e47b18d38806b00d40028a77002a2b6c3b4894918ca01ec04880b3151a)))) (q (q (q (ReplayFast.packedGroup 6 0x25c00192630195081e38a8134804f0d1c4488ba71342092401341d1966e2f944c98715156204d454483131e6e39ac4488101068a025a09acb750227044c0b692b5044601da089cb9702d5016637e81cf04a205b495a40238146008c02c8b0315522a5455d945101ee1d9c4a38be5188a46944a987f5166e253c45d894917e630f44d58f37062645ec16080a10521032e247823a814345742b59013089d01b61a28d6e80b3008c05180a100b2032c0898aaf011a1d9c4a78931204e254c3fa8947166e25246328a9b136e22ac189813514da01b49648afc826b394c18983030fee3e8411683fb0a4a123c09a82c080db01b40f7821b1a322a12089c059155e023401180a10ece254c3fa8947166e253c45d8c2b0e2a0e2438d871d153622ac1898e531a02089c34b931f089a29b41818fa11f1208a41fd9163070e04d422482070581032e02c8aaf011a008c0518ac10ece254c3fa8947189e2cdc4a789311292044c56880cb16e2409c5f9808d153626dc45583130c5603348ae80ad08a9032e3398ad101460234560876712a61fd44a38c4f166e2524692871d15a22fcc0468a9b136e22ac13c8111062618ac8ae8e53019a340405684490519016600d805880db1a7410e806d140d016601180a10e323e6401480ed012203ac592896f03b224c413d80ed01d61c640488b2512da366474f803f0d3a1c640488b2512da220405180b9014a016479e8b0b025601fc27882628143008c05180a1003608d2050c767129231842d7894717ca25246308e910e324234a2a9099282502661178ab714e618f4038c7691a2a25244a78947040207e448d893117ca032a011c01b004501660468719010203fc09987ab061625b44b5896f12e202b471f88751102238c31589310fea45741428d2f1a5a1154029915f1d4e1d6a011c023011a03b407580f703b200a40388081011a1c6409987ab061625b44b5896f015a220431589311a5a455c029402380e2028c0118a8516061dac4a78931117601645688aaf08a61494240841b04b901665688aaf15822c0c4db876b128e313c59b894f1262252402c830b019a18ac0568099204e2dc422a40998e3a0a6c225830702020212011c0a30ece254c3fa8947166e2f944a788bb12922fcc0388121004629fc5548acb1cd6469461d81b5107e39ac02c89ab079a32a46968a030ad6064c80980a080471d9c4a38be504e6028c3b3894717ca05440c2802317c242341df81d10f420e0c0388121166e25243668d77211a068c63282bb0616452431580ad01320c9a0e8cc290f2e055c1bd41219172252a04cc2c1019e0c1a038c023014601c404680eb06b603b407b8099007e115c07d8e1d0fb1036e712807e813300a41d5821701f61c24a6c8c37264e0efc06d810880e3008c038811301322b42071c03104bd02660518767129e24c45578ac116060eac10b80fb0db21c2461494d9011207449938a13077a031c0718189182202645294071804601c43b3894717ca0eaca0483bf06f603ee13f821680e301c40114099883a03ec62f407181460eac10b87091852055ca6c80d1264e284c19a80e3021d008e1af80a30f0a08d404c8235053a04843b3894918c201c463280230ec218f4a518aa9157601640194121846a1d9c4a48c6100e20a744a38be5129e24c44d18aef154a2b1c55b8927204e39ac61d91a500b22dc425340238ece251c5f2894f1262252448d8c6518c20a7c213822f1aea10ac01182af0242137c0798402853f196410081f901962aa46848aba819735dc84687190682068c065429d805a4e7a11ac03d005203dc076808d029203ac05c801d21320d6c11a909f024224246308bff0bd605d4602892d086902660c280988513554490a90cc81330eac3d086d901461d9c4a987f5128e2f944a7893112922fcc18e829701321d847c6863d16062aa41e68abb0cc22cdc1a4915722ba092c5b48101103902660518767128e2f9414b83ab0f421b644a48c610cae196401681ef066a266414e8ccb09e60eac3d080a31d5204a431884ed0a621c3c04c816b051233ea14ec13101c10a5e577914715e90a3e432811c803f0c3c00f428d8202059a13fc157185109ee3f881088197032c5ca423b87ea0fdc0de823a84f3294c54d8d5d15a109de5ec865e84e7451c565427195ea283c57e426b925a0efc48d8c6b23c9099e0ab837e84cb03e43cf425d811a1adc38d811313c643443fb8af50db2379c536423b837e10420c8c3c9032107361ea8ef1260625b431f88811e2a3cdc1168052811f03a4095869d17ee110421c8077011e08ec0e6425582da1b52107c20f04a708ec7b14251a3ba05aa04bc727012d07de39c81f6849b1b440b6807684972f9461d8e6b058108fe32b865f0c820ab40aa40538206040402942358a4a1c946e586cc84670c2c4488c0110264154496896b1202247c3ab8d77164a19646b486c104ae0b3c0fc88a48447055c10fccc302d5087623786b883ef060436841cf830a1e82097c175080503d60ac837a805303d4040830b000e04cc07b808d014602e408280ff0db200a4078818503ee0d6c84686e10dbe35044b688751f0a3df40e7402981020c2c07f86eb0dd204bc15582e508ce21d47c2802901ae10520f8c86505920a0207ac6d9020a03d40f88217830a324a07ac0a50122028c05c80f701fe) (ReplayFast.packedGroup 6 0x25b405288168047000c01181cb014608bc0a887671292251c4a98bf317ca30ec3fa91a51cd609640248aef28aa4232024c6db091a51448ae40238006028c18e8f9913562aec5778acb152a51443b38949129e251c4a98c3d17e624c45f28c3b02b61fd42f583d70582211c8ae844f00c210b48af821d04ed000e00d800101461e1400180170396008c58186db15e9008e00187850146000400b92ab045e11e401180290ed6251c5f2894f126225246328bf315de249c37086df227630ec8d291a1058209648ad8f7d01ae211c465832d061e14a43fb8204804700a43b5894917e630d463289470db61bc437780f317ca30ec8d28e6b2355005e1af801701ee02341ad803d029208cc0404017802e26dc5818ac115ea2b44542863d273e1da468a842d03f625244a7894712a6062410081f919f22fcc6328931189e1fd404480231efa0392011c4250622007c012825f0216457200bc01715962b1c7c6807114e9005e23c80170ed6251c5f28296802f005c02487671292253c4a38bf312622f943ab875522760bec8af80228093026455d401782a222e47df800d8ece25246308c650bae251c5f28bf30e4e1c9476a8e6b012e097c12c804901ae033c04140038146000c006802901ee02341ad803d007e01bc0848017042d01be127826b2951005e7368017075602a2006c21700060eac0518e6d00de2c0c57a800d120607bc054c999066a0d44144406f80065452011c1890a25000e10b8001004602341ad803d029204cc07580f701fe19cc1d58479211a093c5ae896d12d6042447188171236000c5ca807f03c203f400584070ae1008e0518e6d030a1b641d5800100462c0c57a8ad10ece240c4a4894f128e07bc6308931189e266419a8ef3051204a4098812d08360d445368dc50a4218c425585e72079008e1e686d9000211e405180230a8a05443b581211292253c4a3895317e624c45f287f50312423414b915d14ce1fc40428dc50e4e457c12c8045919608a2011ce6d0756028c00182891332005e106816a80071a8c1a88ef500960cd492780d1058603743a384630866005a000c04500060234000802303c600fc38f80ed01fe115c02c809103b20f1c5928e1f12da30644718d990c8a15c405b8682808b008c000800301461bf402c92590d3a045c0848303006702440c281cf2a4a0e0c12a827d2035000600d8000801f0eac0d98d39052a01ba000c0030266028c00180b901da03ac01e8139011a03fc3c28001007e1c7c6fc9241121e1bc43778bf30a9e04bc2a940018006028c011808d017204e401e802d0122003c0408001008a1bbc37880a3017200b40488081070a0c3407f878521ca00cc06b84031c450116016809101020c3482a8033814603b404680b901d600b40488081070a0c3487280d70c7e19040488081070a076407f83e701620c1448088d3116a0b9c2a780450935003e0c2802d012249ec01983830f2e43bc1d983b103ee05b412a80cb291609f438a800f164a067c4b5814b1116050c1b54033830a028c07680b9027200f4075802d0f0a073c70c86d902c600cc048810900fa0c0c0ec80a50c064154320863f039a014c2f58f37012e21fc44188a31a2224c405485c2806709240ec8091014a415432080b11202225c7ca8d33006502c631f864101222f9459b8e6b234a097c029885313420d3a019c24902c60c740f7815504060cf4293884700fe399c1f18096805b06140cc40038036000c011825d0059000e0018ad101462b04557876712922fcc4a788bb004600b40198afd08ae404c4a38c4f1a9a33fc0d086fd12a61fd45b989b7017e106c9fd85c71bf634dc24084830da202c408a85bb0a4a1c5480a8411193e30c41c1864707f20be41b240bf80061d9c4a48023005a00cc37e8c65201a19a40f7807904362a1468c8059153500ce12e80328153149c26f875e8067028c560876712a61fd402c925915361a745368f3b1f120e0c0548a84805b04d44558003026a006c54d80a3005a2bd45608aaf0ece25245f989b70f0a2b442e38767128e2cdc1898d5d00f634dc3b3894917e600cc6b780bf0776206a0cac3131d6e033423b41358146000c0168ac10046081c0ca81350459065657a8aaf0ece253c5b98afd04e218ec63e89790de21bbc6ba845103de074c33080c7004226645424135832a04d2116c20701462bd45608aaf0ece253c5b98ad11f6e37e42dd8afd033308b40cc427992461cd20cccb75026a032c0cf8199075e055c553800e84bb01644554003879a000a116c73b0e7209741164263891a10d212ec19f001d000e01180a300062fac37e87150da61b449fd900d03d205aa001c00317d5093621a84110de208d613a875c826b061409a822d8e761ce40078159029605b436492b68007006c0014229891a028629484110ebd000e05180230142000a10ecdc5040502863b389530fea251c59b8be5129e22ec4a48bf301461c94103809f012e08744d18a91154a2b1c1898ef101424a6a04fc085013d08763b389530fea251c59b894917e631843938725012e097c42981d1150e2a7c1898d5d1ca635bc8ae8449134102162f581030109074612c815122ba1984246807b068a3422065cb270499000e38f8ab9156e2a744c987250ed625244a7894712a622ec5f28b370fea07442b4820715120c4c663917b089a)) (q (ReplayFast.packedGroup 6 0x407c802b000a069495a879d005616ec011800101461e1436c801700ee0b0c95a8d87067500ae00080a30f0a00ac6498f17002d00ae00080a30f0a1b6401580178ed6252463080171db900ae00083ab04c9008e00080a31569006655d863d156d000600d80008007457c13a4001800600040518023011a02e4075813300320244052802b01ee000c37e8001030a073c01690ef022e00ce3548da302d500b6297843d010500ae07f908d005625b44b58971010222047c2862b0fea34046ae8103020201fc1738c3f1072010408440198006016409980a30172023407f800301ee00ac00c8080805742344b887f512d618ac4b6888110ea0c2c6978d2d1ace280c05688171efa040417383210c8620e442a806f038238b411b402380060004011802b005a1dac4a4894718ca2cdc019869b0d523342019ca9b027e35947a98a84805b2f3401583e50006008c0008cb519521c542f386fd0da61b440e7816d03020adc877807702d606dc0c1817d28ce07a40dc8d650186127424f805a8057000c02c80238006000423c80a3004622ac01589b716062b045688a9b0ed60c4c4a4894f128e254c9648c01015a2fcc3158931166e313c3fa915d1a02394c6ae80cd020200cc17c830705ce20f442881eb00de1fc411b402b979a32d405188ab17da507438c87250e4e00ac34d89ab15962a5466d876b010a0c4c2e28949128e254c04b8c0102c6222c59b87f51066219c2278d011ca600dc03081df0505008e0018023136e2c0c568876b129e251c5b98b37189e00b41c48afd0c8636ec33f8bbb0a0a0b7c00c844b1a5e2a12016c0230ed625246328bf3005900ce38e8d250536097c18388b1020210242b8402d8006000434d80a315822f840c2802d003230a43cb8a8500d6055c0e3818d018e32547a285528047008ca8a4019830a0eac07d821706f62a9c00c90cc80470004001869b004619cc051802b129500b60e7832b088d00ae45c87190e4a1c9c7df8acb079a2df4185876b010a25244a3895304be319459b87f510a63df45018d6708920122011c1850756336c07d8217186e536455380198e0e311c9b380190992052a00fc4690d2d000e00d8023003e02340518af515a22b043b389530fea251c6278b3712922fcc3c280030312429437886ef153626dc455915d1aba04040a3814f1076207c0c984031a4203642a840038006007c57a8023005602340518ad115821d9c4a987f5128e2cdc4a7893112922fcc0008479153602344db88ab22ba0c4c066824d0dde10d2015c08d01462b44560876712a61fd44a38c4f166e25245f98c610d6e349454d808d136e22ac8ae8313032a033475b80690055008e001801f15ea00b457e863b011a2df40118a84803f017c00f803301d600f4000847901222c944b887f512de24c44b6888110ba0f1c07f80a51a82205c94d8f3d03be18ec31f8101068a1fec41d804700de059c18187f10ca2096a037c2fb194a458c0c9403380be03ac00f87250e4e00cc4b680eb007a220405288172536190403a4033807a000c39387251cd609640c280970e2a028c05c80ff000211e403782490606045c038803302c61b6404f88d3125601148af8dc4813f02940488b3702b6300494d80758c7e014a037c091078e03fc037890111a6225c423915d091a113c030842d0cae154c32f8641068a033c101406f814a02c4600405f9296007c051805f156e2b1c9bd8bcd0e4e1c9454894551cd6025c043885513461d9c4a4895317e61fd4037915d089d01be3b38947166e253c498894917e602640d88dc50626394c448804983be08da006c097108e17a439382590f4e1d9c4a987f5129e24c44a48bf318c24574246800d0091017e00f805f0ed22f9c54583c70e4e1da44a38b37013e126202fcbcd0146054473587250e4e025c12c806f0ed225244a38c6500be0034079848c80bf017c544404984b2232c246804880e32c9c06580752a4901be0378e6b030a000423c876712a61fd44a7893112922fcc63087270e4a09644658097108e028c0a888ab22ba47fc024c0a1085a06c413b86570c820122037ce6b012e028c54481510ed225244a3805f966e0c4c68080b31121007e03780ff007a03ac054805f0102007c4b688811b3202fc01f863b00e1034606d80ea817f00b4001401f8102028c05c803d00061adc07f802d003e00fa05bc187046900ae1608259028e1234216922c803f18ec89d91a50d9a096412f802b121e24b4618801f1802234c4388f7d04c500ae16088a104be18ec6308ed5112200ac00f84251022195c26984b8815301bc001871f005a00fa04cc4dd16ed01be037894a810705b427a40718e6230c4209406f80061c7c02f806f00e200b457640718ece251c5f287270e4a1c7c0168ac9134e3f043b38e6b001a252412c848d18ca03ca037c0a3005a2ae202fc00300470eac0c282170046386436582668047085c38281128007006c00180a30046017c0468b0315ea26942da405f80be0d6c0a480811f36024202fcf99157629fc54a94510ece0e1461e8949128e31944458be506662c92011c003000211e4051831d004602344db8b0315822bd454d86db0c7a1d9c48185b51292253c4a3831918c2246c49893c70dca1094206884511960124294871b00bd01260b98dc50602080a011c00300460d6c0a48091164a) (ReplayFast.packedGroup 6 0x3abc0578aba81274694049408195162a240538e6b012501a656281611569016e1ea831317ca2cdc778914b188a45ec1f84051863a008603480bd0f4a01a404080ff01960144339813300420c2c23382ab0c9a21d4440805b1132225c6118be5164233dc8bc91a5188a45ec3798175094d01ce053807080d301a4028800700422a1406189870ed2251c4a98be50fea46940398a550606034c53a8e6b0d9a06d441f8137009a29c415d8043011633f209bc06901a629d40038a850ed2251c5f291a51292308c061898714e6029c7e3805e81a701a40398a550606001c5428769128e2f948d289530fea15a415d8c4501931eb41fd898507e101ce0348007150a1da44a38be5234a3154061898700e629d473586cd05820aec115908080e70144034800700421a745428769128e2f948d2856905761eac62287ad0e2a08f40d38e0525fe063c1f8406980d2028c059807301421dac4a987f5128e2cdc5f2894918ca0c2c5be8d2f1efa034c36683cd1e7a359c22480c881a701a40a140c99a5e014433986cd234a359c17b825e80e701a40a18069079a0c2c02880a30166036401087691292253c4a3895318ca22ec5f28b370fea3df414285dd0f56359c38a8097044e405c0a38697212a02a2034c0070ed225246118b210db231941cd8d0d0b7604e4034805101ae2bac09e8ac127d60c2c0368983033e07141288685167218d2034c0070272152c1cd89b700e5014600380510042193406980ad150a2bf44db876b07360c2c4a4894f128e254c0cd8d0d182601a4611893116e62cdc3fa91791642089437980c9029e051c74488490582081411881370fed034e06980f88193258c0648171028d03e608d814081a704e453e82bb17d902de02190bf016d011e00380f8801f1bfc00740438ede254462e894f18562524611815d0086011c069878d02e205d466a4047928e2f94366804302aa05340a3894717ca253c615809705821eac1678046829b1dac4a88c5d0bd605320b0d47300bd057637a82ff0f160ab47844157930a289a0aac6f30a4e33bc26d8bd0829b3fd461e41458bd60f643d64143800e02b20a0cbed016104fe57b89ab15962aa453381a90ed904f60568247153504e63b58c55029a1292028c08d0102032c07f8051007d04d6393809703ce0f741a3413187723b2412c400180020772009c001002504be00081c8825b00045ed4129800206b2093c0010289048600081648237000430d41178002050208ac0010279044e000845a821b00040b0410b80024d22081c0011e7103ee00087ae8023000400840f98002046a079c001273903c60008c4c81cb0004a6340db8002514a06cc0011365035e000810c819f000458040cb800203c2061c001150502fe0008a508167000455f40b180022bea056c001161102a60008aac81430004567409f80021c4a04ec00115e502160008a6a8107000454c407b8df21e2c156865880eb00045798b01273a072412b8d77211a0b5428184cf0346147a036c1f702fd01ae1e78f6680b70f3410c405782de1b5a010c0a3004101060bb865924120ab41974021800e008401e80b9008221fc496896b0002023407886ed010203fc185917b234a01b402d806b12be38fc03a8057028d01d61d08201217101ae7ef8299028d016e160809711ea4122020c001004200f407880b9010203fc61182990dda1e2404e8c6118ca2fcc03581af008100860108ab700022afc9978a728043008453d8e7b00022bcc4d1805a80430084003800123924cbc03a4021800e01ec010800100f619cc4d98b090ed225244a38c6118ca3b545f28b370bae469430d830b1ace17746228f7d04b2021c08e8855207608da03dc00115062a144c38b190ed216f42df8949128e308c5f28a23234a051c125907080eb00043b48949128e2f941438b0915f62cb43d5863b05a501c68d2805e80df1dac4a7893112922fcc4a38c3b00063cb402f40618ed2251c5f291a51292308c3c5894f1262021461d805f04b20aa446591ee80431dac4a48bf318ca308c7ef806f00420182037c76b12921d8403540218c8218fc02b8021006a0ca2036c3a30b7e035c7cf406b98c22fcc6118ed511223f7c04e8311004a521c2a9406987463fcc68640618eda252476a87671292308c7ef865b1ade0c44012954d23f5017e3b58947189e2f94033809280b71dac62a84a480b300f400e9054802b3d7c8fe8f3706260f5400a404984be287c0fa404785b23de2020c5530936033c1dd402d8ed6251c5f283d7166e45ec1ea8b251e6e126404b810100d9000600380008057043c0f940278f2a00fa00fc3c91d6e1d84093400f82da0942006cd4902d5001631e86e703fa1962000c001020a00043b4894717ca00145fd8aea800b001400080f915d6003437e8269177e2d643cd8a790d3a398c5478b81256900360008aeb0ece251c5f28cb500022bac393871515c2028c55a899f000a32a41e6876b1292253c4a388bb166e003400782270d2e007c2268aa324e61d3c013400f80023d240078b86804f2fcc63084791a3e342403d8761068a2144013400d8ed6254c3fa8947189e2cdc4a48bf318c20f343938725156a267c5628067001a0744125400580020014082402382661eaa00bc8b9282500160008005179a057457540058036000407c8017256607b40028c28802f))) (q (q (ReplayFast.packedGroup 6 0x4a39807080031b6400d876b128e2f94015801700020f348d2806d031e126200fc6f50de625245f98c79128e2f945588ac1079a46943668e6b0116129a002c01b014600e43b5894917e631e44a987f5128e313c59b894f1262308c6308007005619cc016803b00ce33bc3c582991cf60ef456885bf073a3acc6e28005023a349400f86b704f1019e01d80390146019c00d8ac7132e054c52e8b19060625244a7894712a616f42df8c2312622f943fa8a230fe237148d28725024a01a61e280ba807700e4051899314b62adc3b48cef1292253c61189310f16288c1228260807300ac012815f0492028c003801b007201a401d8e7b15a226dc3b38cef1292253c4a385bd0b7e256c7e3818918c224c459b8051029e0e442128031019900ee01d806782a21d9c4ad8949128e2fcc6118be5189e30ec8ad829900cd00ee015867300362b1c4cb83cd0ed633bc0458949128e31542de8c6118462f9459b822b0f16288c3d5885100a2053c01d813480d300e4015802502be092405180070036264c5588ab715820f343b58cef1292251c6308c2317ca2cdc120878b14461eac7358261012e136c42380bd0cbd00ee2128030807300ac012815f005b028c003801b04da487437686f513462b1c3b383cd128e022c02f8be5234900ae01681230036001c3b5894917e631e40158039007604fc568403980722b02016c09300d2005c06a858f026e33bc2dd802d0ace1104070413780d2163c06a8123012633bc2dd87690ace25244a7841b184630ac3c5838302ca07bc13b8aed1e1a44945314123826e020c00d8007022603ec0a8803b824600ec46141378126058a091c7671292308c14c809312b62fcc8ad8947189e2f9461d806780ce46940914093803604dc0a6876b12922fcc63c80070dea00ac04988c3158200ec5684093803625245f98c79128e2f946118ca9007204fca3985eb012504fe70a8ac8807325245f98c7915622ae47fe8038826f05340ba801b002e04dc36e800b027d05360ba86d90036005c012815d011e05840a681030cde031c20d843727f61d9c06e8949129e47745f98b730aa622b20bac01b000e028c08980fb243a05443b38949128e308c5f280a71cd61bd40494163a2d2058a0b9c02502bd01a60b980a30036001c57586f50ed625244a38bf318462f940a891a500d105ce0038aeb0146006c3b3895b02a225244a38bf318462f948d2839d00d105c636c806d01e100ae52d8a6500762972010c02b00410146028823e82df14540104167842600820b2c82d0041058e1108020812b02540104161987e0082060c0c10041057e643802082bb146c01041558ac600820a6cda5004105160c580208287155c01040df81be008209ec5a10041037606e8020825704ac01041399e46008208fcec70041040e6ff802081d3493c01040e7a3ee0082072c051071903868ec802081b7476c01040d781d2008206ac0e70041034e19a8020817b014410140b5866e0082047c21b0041018e1068020804b0d44010400b81aa0082002caf518c22c0c77d863d000a18ac0058024808318f43c48177002e0d7c8dd8ef3241201ec0318169119221b41e68ca91296133c120872f1fb900d602885bd12b605dc11f87fd084a153401a82ad016a35ba00ccc7f156e00640204083823e0082040c1e5004101761258a5c806f05140574017800e005c05680830ed225244a3888b17ca2cdc1eb80db06263d948fe8f3722f631140da8087106e21b4189803703b60a0c151805d200d005e0038016805b02f40104017802e00b40518769128e2f944a789311292308c06b8081011e1e243c5884d0b760e0c0698e550e3242341f694d481a7008400d8cb519521c542f380d30da2052c87d817b142605aa069c02102da2ce49fd86350c5e38c4a9d80e08103028c3b4894717ca25246118bf30a1a006c65a86f518f21c9c1d38080811f33b418d404f804204ac5fb851b020613c40278077011e0b1410940bd81ce0302039ca6d02aa2aba02dcbdf18fd00b600387691292308c4a38be517e600b400d80a318f2016c54d8a8915162a44511807280b71da44a48c2300b64fc457a405b8ed22524611915107161bb4a2a8510805b001c00b87691292308c4a38bf318c209240518c7900b600b4286405ba46601443c4878b02ee2a1c5448a91053210ac11f402d97ca016c0a286cd015e2adc189802c802f001c0698139009a006c3b4894717ca05344a48c2301ca2fcc63c8b4f002e16fc0a18ef1027a00043c38c3b0bd602f209ec01b01a604e4026815d0ed2251c5f2894917e631e40a68c23169e039400b85bf028611e409e878a82bb00840a6813901a604ac45586d90ed6256c4a489471caa308c5f2908d01c905360698139009a006c3b48949128e2fcc6118be518f2053436c90fb02c645440a1414d8042034c09c869b042a19aa0a1c0d3027201340a18a9a8273001c09c86ed02bd04e6051801b0ed225245f98c791846454409c414395122a2c7e38070827b0e4c0bb876b128e2f944a4891b027a1c646bb908d06c2075a09ecabb159601bc53341398ed625246118bf308f22a6c54492331516198ca39806081a7001c0694137804210fc07385930ace130428a8eef1425034e06980b1015a036c5f640d38a1a51144558bec8007062400140c38042110437f8514817b) (ReplayFast.packedGroup 6 0x1c7c61980210121000e0038001007e000c07b801f000a042415980ed011a04cc3ec845703fd0016006800101ee070c0134003801a000400181190016007a001c001000a007c047815d00fe0acc076853701d600a4048800302ce034c06b8143018643ec03b826f05160202014c001001a00fc3858e42800b0004006801f0db200ac08c8029000a000c03c810f028608240a2402b8db2007c0ae8033000e0004076807f007e0234099871f0f5625b438581fe805310fc36c816e803f0004023401980020034008864301720d7c04681330046310c9f0896b0b7a16fc18a8c2312361e2c3608383073a09f408e81f119f50026000800d011a00a40048c32802f00040068011007a41f483b811c8023000407f400d8196000600380008007030c07040018006000400b800d01b202fc056802b003e1db44a3895112a62f9459b8c5d0fea469408d80110f5642346228715019e097c5ad802d01423cf400c800f0062043c070807707fe039c06f80b4805700340568001017e0364001801f009a02a408d876f128e25444a98be5166e313c62e87f5234a42346228011019e097c01680a101fa3cf46f98030803f003407c80ac801b00d4000876912a231740018fe3128e313c4a789311292308c00d803914a62c0c568802b1582029c9f58eaf011206241c1801f001a4102015c039006a2c0c0008a530ed2254462e800300563f8c4a48c230a9601340278fc71d5e377c03982608073006c01a80010ed2254462e8fe3128e2f9462a80a304e6451c5f28abb079a4694115824a806b000c0158001002e028c017810f01ce05aa017c20f02d500b600b80011a7214dc107810f01cd00ae3b4894717ca00ac457802b0ed2253c5b989311292246c611801706be26dc57e93eb16060e24677878b1692199477e8e0f02ee433c268828e8057000c00b802182d604e414a8243047200840708cfa80431bfc12a401f84b20b042738cef12b616f40dd4011800206f41e580c507ee0e0c006c0c702cd000e0038003013a005c1af80ad0eda25244a7894718c2246c4988be50022033c035810d025a03cc09782571aee2dc400640118006000405f809d014602cc3b68949129e24c44a38be5002202b48d289530fea2fcc06c8019010a0c0c00d80a1187639ac12c88eb003e12346e2915f0b863edc022401f837e456c1fe40198026005a008c0b102360482006c1d51149000e003800101461d9c4a48c2300064efc1c1800d0042005a001c00d0002028c00b810f0006256c1c1816b035602d2001c003002e05c40ac86d904a205ac0b680e11985003600080a30ece2524611801f277e04ec0bb801b128e2f9414b8ee30492254462e8c4f166e253c4988c61003216f4028854d001a294c568904103120e741c8400d8ece25246118c610276016c771803508f216f49df817700220154006401f802e000c009c16b00c6094a008c7671292308c9df82ad027616f40bb8ee318c2016c03d8f9500c23e32006cee312b61d9c4a48c23027605dc6308c7f0b7a0e740a78849023a254462e8947166e2f9448d8001079a31140068a4915de055c098400d800201044ab92288007001c0008129001a006c08987671292253c6308bf3184624c445d8c97014603eca39801114da2bd457e921d12ba2e940018dc480230004094800d0ece25245f98c2328e6318464b801114ca3f1c021806e80231d9c4a48bf3184651cc4a38be50e660044511805e80231d9c4a38be51352254c3fa894f1262298c9bd8303005e02da006c00701460924000801b0ece25244a3895318c22fcc6118b37189e1fd464b8129022603eca39800d0b7a03f408a90a50022256c1ce814f023a21241b4803112ae11645764011800204a490e8787079a08ea006c0fb0ece25246118bf328e6318464b894717ca1e24686921d01320ac461d83c52136017a000c00d0002001c00880ad02360214012815f0281004600083030222001c00d80a10022046c056894712a62f943fa8c450055003600081110ed2253c4a3895312622f943fa800d010a0c0c009810b1b8a13fc00f80a1000e00ae056811b234a0a8200fc001060615a400380ad02364694064401380020034042876912a61fd44a78b731292027406c80170db203c437786f1003e0efc08d83c90796004c058863b046200ac6a38c7b01421c8422c80e313bd004e7ed8012805718ec0938d46803f000418180d9002e0d7c79d916301c9003612480010ed2254c3fa8947166e2f944a4891b17e6318404e8111002e001c056811b234a01d45f687ab188a1c54006801b014239ac041825f036a02cc4248853107e45740f381c1228608441fd400d8db20032002c0d5012a0302000c0390146001c00d81110ed625244a7894712a62fcc6118931189e1fd463c800119de1e2c0bb80050532007c1de8ad1073a1fc41818179028e349441f819107f607040c981970add007e01c800119de028c00d876b1292308c3c5894f12622fcc63c8005053205dc4a987f5128e2f948d2839d028e01743f883030e4a01a404b400582ee296c122839d065d0006002801b014600e43b5894917e631e44a987f51846005c003802b02221b6437986f5003e00041de93eb014e0c0c007806d02f203840c78159107e0dec0e08e108003006c00380a30ed6007c37a894917e631e44a38be51846)) (q (ReplayFast.packedGroup 5 0x3400480010006003c046835b003603ac00980b9002203b40ec802312d6308c757839f12de24c44b688e31c7e1fc421a810902e60342008c479000a0004006801100160024046835b0266008c4b58c231d5e0e7c1ce8c43002602e42de811d10ca30cc315896f1262246ca6a8755173a42ec27c86c2802700140018001001202341ad802312de24c4007804d009e09ea007c001000a0034008800b001202341ad803d0292003c04881330046310c5ae896b09a2308c48d8a23277e2e541c1839f04fa05a467d886d05920a040ea8be2801f0014006800100160524046835b01dd002e002800101ed0026002800d0002070a002c0050012002c37f90fb01c2088a005c003001200140368159001e038410f4005800e00340088001012200240028109011a02941ea838b060638dc80d889b1132225c13e888118462f948a18c4522f6089c057813d098202e2004c00700020034004803d000a042400583bf020e0e0c0098cfb052a05aa009c0030e76000c7ed8293154e015c36b80ab02da019404f400b8002000c006800502120c0c01e800b0e2a31dc6e3838301e9002e787816a801300040068011014602e4048808d007a006c07580a507aa00244b6896b1102205c611863f0c820a6400b82e702020d22004c00d002200041ea8005007a1bb4084807d1cd61b34057800b12b2220440b815b0c7e014c1a44005800e000c002802f00020034048838b011a0024124878b18660f4c925895f12b21c9c392819d11022f9444481b5010e20dc42a8014800b000c0098001001a006404680090122029405180b9003a007c3938725000a492c1e9819d07e1007e000800d07aa00f4004824918862c942de85bf12da25ac71d8c2300a21e2a002c001000a1c9439380b9007a00241248059001618fc3208e3b1102238c029856f069e17ac0244019800600040468133002600340008003003603ac351803d0012024405293f1071630cc4af89590e2a041444088891e7a0d9c03f827d0096009408f86d700ae2d4c36980e902da03740aa809e80170034008895f12da00da004c00d0006000436c86ed025600f2002c673000700240038005004e001c0008011001a000c05c803f011a1c7c00581330f5625b437989710fea38fc00f86d90386023c33793fb08361b44a3c936d09ee147400c807f0f1e08ea00cc00b00064fec00f808f004a00640a580212746040a00cc001007e023438f85bb09de036c08b400b80160026003800d000200fc07b87170386000c00480190121002e0058027800e000401f810904620234099871f0136082a005c01f00661b640038005801a000400f803f011a) (ReplayFast.packedGroup 0 0x3800b000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h105 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3981,Z863,Z863⟩,(R u1 Z1644 1),Z2418⟩,⟨⟨(R u7 Z295 7),Z3575,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4060,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u27 Z490 27),Z3775,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4160,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u7 Z1971 7),Z2786⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2254,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z4001,Z894,Z894⟩,Z1698,Z2471⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4104 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1840,Z2682⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,Z1277,Z2011,(R u56 Z2812 56)⟩,⟨⟨(R u7 Z704 7),(R Z3924 u48 48),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2271,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3473,Z141,Z141⟩,⟨(R Z945 u91 91),Z4021,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1889,(R Z2722 u61 61)⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,(R u27 Z1334 27),(R u121 (R u105 Z2104 105) 121),Z2849⟩,⟨⟨(R Z761 u48 48),Z3943,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2351 u45 45) u48 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z985,(R Z4040 u48 48),Z985,Z985⟩,Z1773,Z2579⟩,⟨⟨Z457,Z3718,Z457,Z457⟩,⟨(R u71 Z1142 71),(R Z4140 u48 48),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),(R u56 Z2757 56)⟩,⟨⟨(R Z632 u69 69),Z3877,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1430,Z2154,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z809 1),(R Z3963 u48 48),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,Z2379,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z3987,Z871,Z871⟩,(R u1 Z1656 1),Z2424⟩,⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1826,Z2627⟩,⟨⟨Z507,Z3782,Z507,Z507⟩,⟨(R (R Z1215 u96 96) u120 120),Z4167,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u7 Z1978 7),Z2797⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1484 32),Z2259,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3434,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z4005,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1705,Z2477⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3639,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4108,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,Z2689⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,(R (R Z1293 u28 28) u58 58),(R Z2033 u48 48),Z2817⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3491,Z164,Z164⟩,⟨Z951,Z4025,Z951,Z951⟩,Z1744,(R u57 Z2505 57)⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3859,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u105 Z2112 105),(R Z2855 u120 120)⟩,⟨⟨(R Z786 u96 96),Z3947,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),Z2358,Z3293⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z4045,Z991,Z991⟩,Z1780,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z466,Z3724,Z466,Z466⟩,⟨(R u71 Z1150 71),(R Z4145 u48 48),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2761⟩,⟨⟨(R u6 Z641 6),Z3881,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1451 u61 61),Z2170,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1585 u91 91) u96 96),Z2399,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3993,Z876,Z876⟩,(R u65 Z1673 65),Z2433⟩,⟨⟨(R u71 Z309 71),Z3596,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z4083,Z1043,Z1043⟩,Z1830,(R Z2643 u113 113)⟩,⟨⟨Z527,Z3787,Z527,Z527⟩,(R u57 Z1226 57),(R u71 Z1994 71),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2263,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z907 27),Z4011,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1716,Z2483⟩,⟨⟨(R u1 Z370 1),Z3645,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1850,(R Z2696 u120 120)⟩,⟨⟨Z569,Z3829,Z569,Z569⟩,Z1307,(R Z2060 u120 120),Z2823⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2311,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3500,Z190,Z190⟩,⟨Z963,Z4030,Z963,Z963⟩,Z1749,Z2548⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z610,Z3863,Z610,Z610⟩,Z1415,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u56 Z2863 56)⟩,⟨⟨Z792,Z3955,Z792,Z792⟩,(R u32 Z1544 32),Z2365,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4051,Z998,Z998⟩,Z1794,(R Z2593 u122 122)⟩,⟨⟨Z472,Z3746,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),(R u56 Z2766 56)⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3095⟩,⟨⟨Z847,Z3973,Z847,Z847⟩,(R u32 Z1595 32),Z2409,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3410,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z3997 u45 45),Z884,Z884⟩,(R u105 (R u65 Z1684 65) 105),Z2467⟩,⟨⟨(R u71 Z313 71),Z3615,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1835,Z2675⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3801,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u71 Z2002 71),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z697 7),Z3920,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1493 32),Z2267,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z4015,Z925,Z925⟩,Z1727,Z2487⟩,⟨⟨(R Z391 u41 41),Z3654,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1093 70),Z4117,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1876 u5 5) u45 45),Z2704⟩,⟨⟨Z575,Z3833,Z575,Z575⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z2844⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,(R Z1530 u96 96),(R Z2326 u125 125),Z3247⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3508,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4036,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1760,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z442,Z3712,Z442,Z442⟩,⟨(R u7 Z1127 7),(R Z4135 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),Z2753⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,(R (R Z1422 u91 91) u96 96),(R u105 Z2147 105),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2369,Z3318⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,(R Z4055 u48 48),Z1002,Z1002⟩,Z1799,Z2610⟩,⟨⟨(R u27 Z480 27),Z3754,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u56 Z1170 56),Z4155,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2207 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z854,Z3977,Z854,Z854⟩,(R (R u32 Z1611 32) u64 64),Z2413,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3982,Z866,Z866⟩,(R u1 Z1647 1),Z2419⟩,⟨⟨(R u7 Z296 7),Z3577,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u27 Z493 27),Z3776,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4161,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u7 Z1973 7),Z2787⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2255,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z4002,Z896,Z896⟩,Z1699,Z2473⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3623,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),(R Z4105 u48 48),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1841,Z2683⟩,⟨⟨Z557,Z3818,Z557,Z557⟩,Z1286,(R u56 Z2014 56),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2272,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z161,Z3486,Z161,Z161⟩,⟨(R Z948 u91 91),Z4022,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1741,(R u57 Z2499 57)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3663,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1102 70),(R Z4123 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R Z2724 u61 61)⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,(R u27 Z1336 27),(R u121 (R u105 Z2106 105) 121),Z2850⟩,⟨⟨Z769,Z3944,Z769,Z769⟩,(R u32 Z1536 32),(R (R Z2353 u45 45) u48 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4041,Z986,Z986⟩,Z1775,Z2580⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,⟨(R u71 Z1144 71),(R Z4141 u48 48),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,Z1433,Z2158,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),(R Z3964 u48 48),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1581 u91 91) u96 96),Z2380,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3988,Z872,Z872⟩,(R u1 Z1659 1),Z2425⟩,⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z4080,Z1037,Z1037⟩,Z1827,Z2630⟩,⟨⟨(R Z521 u91 91),Z3783,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1988 71),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1485 32),Z2260,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3436,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4006,Z902,Z902⟩,Z1707,Z2480⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,Z2693⟩,⟨⟨Z566,Z3826,Z566,Z566⟩,(R Z1294 u58 58),Z2039,Z2819⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2306,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z952,Z4026,Z952,Z952⟩,Z1745,(R u57 Z2506 57)⟩,⟨⟨Z425,Z3689,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4127,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2730⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3860,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2117,(R Z2856 u120 120)⟩,⟨⟨(R Z789 u96 96),Z3948,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),Z2359,Z3296⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3522,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4046,Z992,Z992⟩,Z1784,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z468,Z3742,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z4146 u48 48),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),Z2762⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1452 u61 61),Z2188,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3968,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),Z2401,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3994,Z878,Z878⟩,(R u105 (R u65 Z1675 65) 105),Z2434⟩,⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,Z1831,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z528,Z3789,Z528,Z528⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2264,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z913 27),Z4012,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1720,Z2484⟩,⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),(R Z4114 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1851,(R Z2698 u120 120)⟩,⟨⟨Z570,Z3830,Z570,Z570⟩,Z1309,(R Z2061 u120 120),Z2824⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,(R u105 Z2313 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3501,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4031,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1751,Z2551⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,⟨(R u7 Z1122 7),(R (R Z4132 u45 45) u48 48),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z612,Z3864,Z612,Z612⟩,Z1416,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1545 27),Z2366,(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4052,Z999,Z999⟩,Z1795,Z2594⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R u70 Z1951 70),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R (R Z2195 u44 44) u59 59),Z3096⟩,⟨⟨Z849,Z3974,Z849,Z849⟩,(R u32 (R Z1608 u28 28) 32),Z2410,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,(R Z3998 u45 45),Z886,Z886⟩,Z1693,Z2468⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3616,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4089,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,Z2676⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3803,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1235 57),(R u71 Z2003 71),(R u56 Z2809 56)⟩,⟨⟨(R u7 Z700 7),(R Z3921 u45 45),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1494 32),Z2268,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z4016,Z928,Z928⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2707⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),Z2845⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,(R Z1531 u96 96),Z2329,Z3257⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3509,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4037,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1763,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z446,Z3713,Z446,Z446⟩,⟨(R u7 Z1129 7),(R Z4137 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),(R u56 Z2754 56)⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,(R (R Z1423 u91 91) u96 96),(R u105 Z2148 105),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1552 27),Z2371,Z3319⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3570,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1800,Z2613⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4156,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u7 Z1965 7),Z2778⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z856,Z3978,Z856,Z856⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2414,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3983,Z868,Z868⟩,(R u1 Z1650 1),Z2420⟩,⟨⟨(R u7 Z297 7),Z3578,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z4062,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1824 u44 44) u52 52),(R Z2620 u59 59)⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,⟨(R (R Z1213 u96 96) u120 120),Z4165,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u7 Z1976 7),Z2788⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1482 32),Z2256,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3432,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4003,Z897,Z897⟩,Z1701,Z2474⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3627,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4106,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1842,Z2687⟩,⟨⟨Z559,Z3820,Z559,Z559⟩,(R (R Z1291 u28 28) u58 58),(R u56 Z2017 56),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1506,Z2273,Z3211⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨(R Z949 u91 91),(R Z4023 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1742,(R u57 Z2502 57)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3665,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1103 70),(R Z4124 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,(R Z2725 u61 61)⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,(R u27 Z1339 27),(R u121 (R u105 Z2107 105) 121),(R Z2853 u120 120)⟩,⟨⟨Z772,Z3945,Z772,Z772⟩,(R u32 Z1537 32),Z2356,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z4042,Z987,Z987⟩,Z1777,Z2583⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z4142 u48 48),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1449,Z2161,Z3052⟩,⟨⟨Z814,Z3965,Z814,Z814⟩,(R (R Z1582 u91 91) u96 96),Z2381,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3991,Z873,Z873⟩,(R Z1661 u41 41),Z2427⟩,⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,(R Z4081 u45 45),Z1039,Z1039⟩,Z1828,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z524 u91 91),Z3784,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1223 57),(R u71 Z1991 71),(R Z2801 u120 120)⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1486,Z2261,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z4009,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1710,Z2481⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3642,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,(R Z2694 u120 120)⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,(R (R Z1295 u28 28) u58 58),Z2042,Z2820⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,(R u105 Z2307 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3496,Z188,Z188⟩,⟨Z954,Z4027,Z954,Z954⟩,Z1746,Z2541⟩,⟨⟨Z428,Z3690,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2736⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2135,(R Z2857 u120 120)⟩,⟨⟨(R Z790 u96 96),Z3951,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),Z2361,Z3302⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z4047,Z993,Z993⟩,Z1786,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z469,Z3743,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),(R u56 Z2764 56)⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3969,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1589 32),(R (R Z2404 u45 45) u48 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3995,Z880,Z880⟩,(R u65 Z1679 65),Z2463⟩,⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,Z1833,(R Z2645 u123 123)⟩,⟨⟨Z529,Z3791,Z529,Z529⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2265,Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z916 27),Z4013,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1722,Z2485⟩,⟨⟨(R u1 Z376 1),Z3652,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),(R Z4115 u48 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,(R Z2699 u120 120)⟩,⟨⟨Z572,Z3831,Z572,Z572⟩,(R (R Z1317 u89 89) u122 122),(R Z2062 u120 120),Z2832⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1528 u96 96),(R u105 Z2315 105),Z3245⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3505,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z4032,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1752,Z2560⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,⟨(R u7 Z1124 7),(R Z4133 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1918 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,Z1417,(R (R Z2143 u44 44) u58 58),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1547 27),Z2367,(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4053,Z1000,Z1000⟩,Z1796,Z2606⟩,⟨⟨(R u27 Z477 27),Z3750,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4152,Z1163,Z1163⟩,Z1952,(R u56 Z2768 56)⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R u105 Z2198 105),Z3097⟩,⟨⟨Z850,Z3975,Z850,Z850⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2411,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z889,(R Z3999 u48 48),Z889,Z889⟩,Z1695,Z2469⟩,⟨⟨Z315,Z3617,Z315,Z315⟩,⟨Z1057,Z4102,Z1057,Z1057⟩,Z1837,Z2677⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3805,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1269,(R u71 Z2004 71),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z701 7),(R Z3922 u45 45),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1496 32),Z2269,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3471,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4018,Z931,Z931⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,Z2713⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,(R Z1321 u122 122),(R u121 (R u105 Z2100 105) 121),Z2846⟩,⟨⟨(R u32 Z745 32),Z3941,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1533 u96 96),Z2346,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z4038,Z979,Z979⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨Z450,Z3715,Z450,Z450⟩,⟨(R u7 Z1130 7),(R Z4138 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),(R u56 Z2755 56)⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R u105 Z2150 105),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z3961 u45 45),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1553 27),Z2372,Z3320⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3572,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1803,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3757,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1174 32),Z4157,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),Z2784⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2250,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z858,Z3979,Z858,Z858⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2415,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3984,Z870,Z870⟩,(R u1 Z1653 1),Z2422⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3579,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z4078,Z1031,Z1031⟩,(R (R Z1825 u44 44) u52 52),Z2626⟩,⟨⟨Z501,Z3780,Z501,Z501⟩,⟨(R (R Z1214 u96 96) u120 120),Z4166,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u7 Z1977 7),Z2796⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1483 32),Z2257,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3433,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4004,Z898,Z898⟩,Z1704,Z2475⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3633,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4107,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1844,Z2688⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,(R (R Z1292 u28 28) u58 58),(R u56 Z2023 56),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R u105 Z2303 105),Z3231⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨(R Z950 u91 91),(R Z4024 u48 48),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1743,(R u57 Z2503 57)⟩,⟨⟨Z421,Z3668,Z421,Z421⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z586,Z3858,Z586,Z586⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 (R u105 Z2109 105) 121),(R Z2854 u120 120)⟩,⟨⟨Z778,Z3946,Z778,Z778⟩,(R u32 Z1538 32),Z2357,Z3291⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4043,Z990,Z990⟩,Z1778,Z2586⟩,⟨⟨Z463,Z3722,Z463,Z463⟩,⟨(R u71 Z1148 71),(R Z4144 u48 48),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨(R u6 Z638 6),Z3880,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1583 u91 91) u96 96),Z2382,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3992,Z875,Z875⟩,(R u65 Z1670 65),Z2430⟩,⟨⟨(R u71 Z308 71),Z3594,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,(R Z4082 u48 48),Z1041,Z1041⟩,Z1829,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z526 u91 91),Z3786,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1225 57),(R u71 Z1993 71),(R Z2802 u120 120)⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,Z1487,Z2262,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨Z905,Z4010,Z905,Z905⟩,Z1715,Z2482⟩,⟨⟨Z368,Z3644,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1849,(R Z2695 u120 120)⟩,⟨⟨Z568,Z3828,Z568,Z568⟩,Z1306,Z2048,Z2821⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,(R u105 Z2309 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3498,Z189,Z189⟩,⟨Z957,Z4029,Z957,Z957⟩,Z1748,Z2547⟩,⟨⟨Z431,Z3691,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2742⟩,⟨⟨Z609,Z3862,Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u56 Z2862 56)⟩,⟨⟨(R Z791 u96 96),Z3952,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1543 32),Z2363,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3543,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4049,Z995,Z995⟩,Z1789,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z471,Z3745,Z471,Z471⟩,⟨(R u71 Z1155 71),Z4148,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),(R u56 Z2765 56)⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1454 u61 61),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z845,Z3970,Z845,Z845⟩,(R u32 Z1590 32),(R (R Z2406 u45 45) u48 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3996,Z882,Z882⟩,(R u105 (R u65 Z1681 65) 105),Z2464⟩,⟨⟨(R u71 Z312 71),Z3614,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4087,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1834,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z538,Z3792,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2000 71),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z695 7),Z3919,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1492 32),Z2266,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z4014,Z921,Z921⟩,Z1725,Z2486⟩,⟨⟨(R u1 Z379 1),Z3653,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1874 u5 5) u45 45),Z2700⟩,⟨⟨Z574,Z3832,Z574,Z574⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),Z2843⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1529 u96 96),(R u105 Z2320 105),Z3246⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3506,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4034,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1754,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,⟨(R u7 Z1126 7),(R Z4134 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1920 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1421,(R u105 Z2145 105),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1549,Z2368,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,(R Z4054 u45 45),Z1001,Z1001⟩,Z1798,Z2607⟩,⟨⟨Z478,Z3752,Z478,Z478⟩,⟨(R u32 Z1168 32),Z4153,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1958,Z2770⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2201,Z3098⟩,⟨⟨Z852,Z3976,Z852,Z852⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2412,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3415,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,(R Z4000 u48 48),Z892,Z892⟩,Z1696,Z2470⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,Z2681⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3806,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1274,Z2005,(R u56 Z2811 56)⟩,⟨⟨(R u7 Z703 7),(R Z3923 u48 48),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1497 32),Z2270,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z4020,Z937,Z937⟩,Z1733,(R u57 Z2496 57)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3660,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨Z578,Z3839,Z578,Z578⟩,(R u27 Z1333 27),(R u121 (R u105 Z2102 105) 121),Z2847⟩,⟨⟨(R u32 Z751 32),Z3942,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1534,Z2348,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,(R Z4039 u45 45),Z981,Z981⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3716,Z453,Z453⟩,⟨Z1132,(R Z4139 u45 45),Z1132,Z1132⟩,(R u6 Z1925 6),(R u56 Z2756 56)⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R u105 Z2152 105),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z3962 u45 45),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1575,Z2374,Z3321⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3574,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z4058,Z1022,Z1022⟩,Z1812,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,⟨(R u56 Z1176 56),Z4159,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1968 7),Z2785⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z860,Z3980,Z860,Z860⟩,Z1640,Z2416,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
