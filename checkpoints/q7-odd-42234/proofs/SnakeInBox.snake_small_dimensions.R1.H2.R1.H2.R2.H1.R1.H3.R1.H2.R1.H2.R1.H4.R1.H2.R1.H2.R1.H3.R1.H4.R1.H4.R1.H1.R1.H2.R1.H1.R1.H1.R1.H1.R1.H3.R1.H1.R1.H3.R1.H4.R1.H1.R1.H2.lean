import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 1695879) (lf 17046757502) (lf 1695879) (lf 1695879)) (lf 11879702697) (lf 119311307415701) (lf 16980476092)) (node (node (lf 119309428007061) (lf 128656283091016) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860077) (lf 8523604059) (lf 3195163)) (node (lf 88521290514576) (lf 125908377215173) (lf 16040911015) (lf 3277139))) (node (node (node (lf 172037) (lf 13422362629) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 15906480331) (lf 17114718415)) (node (node (lf 1812127763) (lf 15302008932) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 122060287959238) (lf 17249067261)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 8523341871) (lf 122610245099679) (lf 3309867)) (node (lf 1400995) (lf 56630687883331) (lf 136904835899561) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 16912449541) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 14027448523) (lf 17248886993)) (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 977398781112287384) (lf 3514795)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 1441185969646010400) (lf 1876163) (lf 3309887)) (node (lf 96218610196643) (lf 44535120453701) (lf 15906726091) (lf 3441003))) (node (node (node (lf 1679505) (lf 14228185172) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 941365585509941392) (lf 25233924152)) (node (node (lf 10671546515) (lf 139649252048936) (lf 10671546515) (lf 10671546515)) (lf 11584834534455804051498) (lf 1024091) (lf 3326223)) (node (lf 12819112095) (lf 1663171) (lf 15638241477) (lf 3162439)) (node (lf 10920724719606218145800) (lf 8560262142083443769540) (lf 13429788191944442740780) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 1105925) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 927837191354318982) (lf 11275477032) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 14295793812) (lf 210015244632126)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107373) (lf 6376054815) (lf 3178789)) (node (lf 2617548835) (lf 8412670170696942895236) (lf 15638257893) (lf 3359063))) (node (node (node (lf 1220741) (lf 14362001413) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 1062963875027697860) (lf 140203773452495)) (node (node (lf 10403094675) (lf 15704662122) (lf 10403094675) (lf 10403094675)) (lf 104465954029718) (lf 122060220711062) (lf 3162371)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3211569)) (node (lf 10773096719422698307588) (lf 118210990497987) (lf 15638012073) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 1187847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 14966972619) (lf 1153052362330144944)) (node (node (lf 14295441557) (lf 138548666662936) (lf 14295441557) (lf 14295441557)) (lf 16711622809) (lf 1794139) (lf 3326217)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 1892515) (lf 3440961)) (node (lf 127005338443943) (lf 1477224663142154248) (lf 15772246187) (lf 3309933))) (node (node (node (lf 918828892453732484) (lf 14630838362) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 5704933395) (lf 136904835801273)) (node (node (lf 7895918115861830975622) (lf 119859250413626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834533905444192282) (lf 8389353501) (lf 3277077)) (node (lf 14966579355) (lf 46734412161093) (lf 130307766132933) (lf 3375433)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 15906726061) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 5167996997) (lf 13503584176538449985582)) (node (node (lf 401425) (lf 13422960712) (lf 401425) (lf 401425)) (lf 12684927125) (lf 1540282755446358086) (lf 141304358887647)) (node (node (lf 50031738740763) (lf 128657088397396) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 69825364451415) (lf 3162407)) (node (lf 3422871587) (lf 43435608825923) (lf 15638257833) (lf 3490135))) (node (node (node (lf 73735) (lf 15301640197) (lf 73735) (lf 73735)) (lf 7315267629) (lf 6376005711) (lf 17248936173)) (node (node (lf 46730922074131) (lf 16912621692) (lf 46730922074131) (lf 46730922074131)) (lf 8120639529) (lf 136903762043081) (lf 3227907)) (node (node (lf 981886983818403986) (lf 139652607492186) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866543) (lf 1144036915530023070) (lf 3227955)) (node (lf 11611218085) (lf 127008023060679) (lf 61030211084363) (lf 3359079))) (node (node (node (lf 368657) (lf 10201653272) (lf 368657) (lf 368657)) (lf 1433647) (lf 16040845519) (lf 1153051262549885104)) (node (node (lf 47830433718291) (lf 116559507521576) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 122610245001371) (lf 3260685)) (node (lf 4228128799) (lf 5033746499) (lf 1876069) (lf 3391811)) (node (lf 15503581351) (lf 128106595147973) (lf 59930565189709) (lf 3309935))) (node (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (lf 16040452263) (lf 5839151123) (lf 136904768684216)) (node (node (lf 18143619751945) (lf 136351925076026) (lf 18143619751945) (lf 18143619751945)) (lf 104466222637226) (lf 1024077) (lf 3277079)) (node (lf 8191210140627843104918) (lf 97926090784102505085681668) (lf 1892455) (lf 3539273)) (node (lf 128105521160359) (lf 58829979639883) (lf 15906676941) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 11274616837) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 630853) (lf 16040943791)) (node (node (lf 1450129) (lf 14362484822) (lf 1450129) (lf 1450129)) (lf 12617810068) (lf 122610110881991) (lf 140754603065534)) (node (node (lf 87421711769747) (lf 119861129461846) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 69825364418639) (lf 3457321)) (node (lf 11476967587) (lf 56630151028807) (lf 16712016101) (lf 3277149))) (node (node (node (lf 1122439) (lf 15704342533) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 7449731147) (lf 17248919785)) (node (node (lf 86321931657363) (lf 102264782405656) (lf 86321931657363) (lf 86321931657363)) (lf 1515689) (lf 119311307448473) (lf 3350935)) (node (node (lf 270365) (lf 138553766936676) (lf 270365) (lf 270365)) (lf 1144019321196232862) (lf 663585) (lf 3391803)) (node (lf 1368103) (lf 7896134315035445444742) (lf 1630363545496281130) (lf 3506535))) (node (node (node (lf 630829) (lf 12483354682) (lf 630829) (lf 630829)) (lf 7449485359) (lf 12396576851988690042896) (lf 3080313)) (node (node (lf 10268893331) (lf 126455112319016) (lf 10268893331) (lf 10268893331)) (lf 33539064422427) (lf 14698496154) (lf 3211535)) (node (lf 4228112407) (lf 13624713411) (lf 195719848296484) (lf 3195205)) (node (lf 26940786663433) (lf 119311039013061) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 1744981) (lf 141304224653501)) (node (node (lf 10330428900450345598984) (lf 117661166649416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548349) (lf 12839492371139302883356) (lf 3473689)) (node (lf 270367) (lf 117111747289283) (lf 196819494158374) (lf 3342667)) (node (lf 6789194545579406164104) (lf 12175328519692063703115) (lf 139104127590605) (lf 3539325))))) (node (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 1433759) (lf 10200743953) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 14497259716) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 136352864600136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 6376087583) (lf 3244315)) (node (lf 88521290481808) (lf 125908377247941) (lf 15503777959) (lf 3391829))) (node (node (node (lf 303109) (lf 13422862408) (lf 303109) (lf 303109)) (lf 1053944578930204834) (lf 14027432133) (lf 17114718383)) (node (node (lf 3422740499) (lf 15435874321) (lf 3422740499) (lf 3422740499)) (lf 12752191654) (lf 122060287959190) (lf 17249067257)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 8523341855) (lf 140202699612367) (lf 3457325)) (node (lf 1351717) (lf 56630687948871) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 16912523388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 14027448519) (lf 17248886961)) (node (node (lf 14295408787) (lf 126454038577176) (lf 14295408787) (lf 14295408787)) (lf 16711622809) (lf 1117012018962530456) (lf 3547567)) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (lf 1441185969645944864) (lf 1876131) (lf 3350935)) (node (lf 11342766243) (lf 44535120437257) (lf 15906726059) (lf 3457387))) (node (node (node (lf 1417373) (lf 14362001415) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 5839167571) (lf 141303956185305)) (node (node (lf 118208171532435) (lf 109963645616186) (lf 118208171532435) (lf 118208171532435)) (lf 11584834534455804051482) (lf 745501) (lf 3178773)) (node (lf 14966595743) (lf 1613893) (lf 15638241445) (lf 3227975)) (node (lf 10920724719606218129416) (lf 7969930299079227113608) (lf 15906726117) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 1089543) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 1053962173263995074) (lf 69826438291535)) (node (node (lf 1187857) (lf 12482723857) (lf 1187857) (lf 1187857)) (lf 1378133375235407890) (lf 118761551593620) (lf 210015244501054)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107357) (lf 8523604047) (lf 3195173)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 128108608659657) (lf 3408215))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 1695823) (lf 140203773452463)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 12752044182) (lf 119311441764553) (lf 3187075)) (node (node (lf 837756402579759250) (lf 128657491050586) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325103) (lf 1144036915530088654) (lf 3309873)) (node (lf 11342749859) (lf 127007083520195) (lf 136904835670185) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 1105937) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 16040714443) (lf 1071986469257216176)) (node (node (lf 14295474325) (lf 139648178307096) (lf 14295474325) (lf 14295474325)) (lf 136901614182553) (lf 6376087627) (lf 3178765)) (node (node (lf 846764701413228692) (lf 138555109113976) (lf 846764701413228692) (lf 846764701413228692)) (lf 4765294659) (lf 1925315) (lf 3506497)) (node (lf 15503532199) (lf 1477224663142137864) (lf 1071986469458493610) (lf 3342701))) (node (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 12819226795) (lf 50033618214979) (lf 140754200363224)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 696397) (lf 3162391)) (node (lf 12819095703) (lf 55530505183301) (lf 128108474179749) (lf 3424585)) (node (lf 128104447402149) (lf 8560262142083443753096) (lf 139104127639757) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 7315497035) (lf 13503584176538181550126)) (node (node (lf 663569) (lf 14227767313) (lf 663569) (lf 663569)) (lf 12617973924) (lf 1540282755446358038) (lf 141304358756543)) (node (node (lf 50031738707987) (lf 136353669906516) (lf 50031738707987) (lf 50031738707987)) (lf 16980091053) (lf 52232909938719) (lf 3227943)) (node (lf 3422904355) (lf 47833655337027) (lf 136904835915977) (lf 3539287))) (node (node (node (lf 188423) (lf 15301910628) (lf 188423) (lf 188423)) (lf 4094009381) (lf 7449747535) (lf 17248936169)) (node (node (lf 46731190542357) (lf 17046683665) (lf 46731190542357) (lf 46731190542357)) (lf 8120639513) (lf 119311441666201) (lf 3260675)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 1144036915261587614) (lf 3277107)) (node (lf 15369314469) (lf 118211393151171) (lf 61030211084331) (lf 3408231))) (node (node (node (lf 630801) (lf 11274616839) (lf 630801) (lf 630801)) (lf 3288719403) (lf 8781650092566125297862) (lf 679987)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399003) (lf 14899962058) (lf 3293453)) (node (lf 6375612447) (lf 5570617411) (lf 59930162274341) (lf 3424579)) (node (lf 8486285992611741450374) (lf 119311039013063) (lf 59930565189677) (lf 3482023))) (node (node (node (lf 647215) (lf 15704342535) (lf 647215) (lf 647215)) (lf 16040583343) (lf 6107586627) (lf 2072701)) (node (node (lf 84626873552489231146975240) (lf 138550948364346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104466222637210) (lf 1024029) (lf 3375385)) (node (lf 2214846493) (lf 97926681079912863791333380) (lf 196819964190790) (lf 3162443)) (node (lf 97318121808009) (lf 58829979607107) (lf 15906676909) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 11275378728) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 893005) (lf 17114718439)) (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 103366442385556) (lf 122610110881943) (lf 140754602934462)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 4228341807) (lf 69825364418591) (lf 3522857)) (node (lf 1351843) (lf 56630687899719) (lf 15638241481) (lf 3342685))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 6375989319) (lf 15906709713)) (node (node (lf 10268876947) (lf 116558433779736) (lf 10268876947) (lf 10268876947)) (lf 1515673) (lf 136903762026649) (lf 3416479)) (node (node (lf 237589) (lf 139653278580836) (lf 237589) (lf 237589)) (lf 4094042145) (lf 193520355377184) (lf 3178813)) (node (lf 56627600613411) (lf 8486430125394151096454) (lf 1630362445917274154) (lf 3539303))) (node (node (node (lf 9887797121271134814212) (lf 13422362631) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 114912858317001) (lf 25233924152)) (node (node (lf 118207768879251) (lf 128654135607336) (lf 118207768879251) (lf 118207768879251)) (lf 34638576115755) (lf 122060489179290) (lf 3244303)) (node (lf 6375596055) (lf 1614019) (lf 1603340847750348836) (lf 3227973)) (node (lf 26940786647049) (lf 128107132035269) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 1695889) (lf 16912449543) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 5704933445) (lf 17181941996)) (node (node (lf 10330428900450345582600) (lf 119860189937736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124077) (lf 1826911) (lf 3490073)) (node (lf 2214830105) (lf 125908377182403) (lf 1612349146650951718) (lf 3178833)) (node (lf 8560118009301034123428) (lf 113813212455107) (lf 139104127590573) (lf 3359103))))) (node (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (lf 1400875) (lf 129207314800843) (lf 61030076833839)) (node (node (lf 1695903) (lf 10201735192) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 14497259668) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 138551887888456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107741) (lf 6376054863) (lf 3277083)) (node (lf 88521156264080) (lf 7822338331541218279556) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 565253) (lf 14227767301) (lf 565253) (lf 565253)) (lf 1417261) (lf 15906513101) (lf 140203773485263)) (node (node (lf 5570224147) (lf 15436226662) (lf 5570224147) (lf 5570224147)) (lf 12752191638) (lf 118761685827734) (lf 17249050873)) (node (node (lf 120407194820755) (lf 139652339056726) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705583) (lf 140202699612319) (lf 3522861)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 16712016073) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 17046683653) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 14966989007) (lf 17248690353)) (node (node (lf 10537345173) (lf 128653061865496) (lf 10537345173) (lf 10537345173)) (lf 12416524441) (lf 1117012018962432152) (lf 3383707)) (node (node (lf 10805813397) (lf 136355146301546) (lf 10805813397) (lf 10805813397)) (lf 1441185969377509408) (lf 1925351) (lf 3375425)) (node (lf 127004935774371) (lf 1477224663142154308) (lf 130307900137643) (lf 3178861))) (node (node (node (lf 1679517) (lf 14362402902) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 6107603027) (lf 141303956185273)) (node (node (lf 14429642899) (lf 116560715481146) (lf 14429642899) (lf 14429642899)) (lf 11584834534455803985946) (lf 8389353557) (lf 3195157)) (node (lf 10671579287) (lf 55530236715075) (lf 15906676933) (lf 3260743)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 16980484331) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 1106053) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 1053962173398212802) (lf 69826438291503)) (node (node (lf 139273) (lf 12483436602) (lf 139273) (lf 139273)) (lf 12685090981) (lf 1761367) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 8523603999) (lf 3227941)) (node (lf 3422855203) (lf 8412670172896167501956) (lf 16712016103) (lf 3424599))) (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 5436465227) (lf 9372022478413690945710)) (node (node (lf 84672462880915) (lf 16644186232) (lf 84672462880915) (lf 84672462880915)) (lf 1515577) (lf 136903762043093) (lf 3195139)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325087) (lf 1004422578034032798) (lf 3162419)) (node (lf 125905424130211) (lf 118211393167559) (lf 9150634525732254580904) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 1187975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 14966972615) (lf 1153052362329948336)) (node (node (lf 7822122132367603810436) (lf 102265856147496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 6107521051) (lf 3195149)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 5033730115) (lf 1925283) (lf 3522881)) (node (lf 11745419427) (lf 114912455614661) (lf 1941613) (lf 3211631))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 16040452267) (lf 6107619411) (lf 140754200363192)) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (lf 103916399583387) (lf 1024085) (lf 3211543)) (node (lf 14966579351) (lf 55531042054213) (lf 130307497435301) (lf 3457353)) (node (lf 101716705222823) (lf 1663051) (lf 139104127639725) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 10200743941) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 663629) (lf 17114718443)) (node (node (lf 1187977) (lf 14228267092) (lf 1187977) (lf 1187977)) (lf 12617973908) (lf 1540278906820018198) (lf 140203773386943)) (node (node (lf 10404224882845128286226) (lf 138552693194836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091037) (lf 69825364451407) (lf 3309863)) (node (lf 10699336765825203077155) (lf 56629748359235) (lf 136904835915945) (lf 3391835))) (node (node (node (lf 319495) (lf 15435874309) (lf 319495) (lf 319495)) (lf 7315234853) (lf 5302214727) (lf 16040927441)) (node (node (lf 10182728842672787832836) (lf 17046839422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524279021593) (lf 136903762043033) (lf 3285391)) (node (node (lf 4093878299) (lf 128658162139236) (lf 4093878299) (lf 4093878299)) (lf 17114325167) (lf 778321) (lf 3309875)) (node (lf 15369347237) (lf 127008023044291) (lf 59930564976683) (lf 3424615))) (node (node (node (lf 368669) (lf 11275395112) (lf 368669) (lf 368669)) (lf 3288719399) (lf 1712209) (lf 24830951474)) (node (node (lf 10256524826167014998022) (lf 119858042454056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064487979) (lf 14899962010) (lf 3326221)) (node (lf 2080595991) (lf 11880072519325024026691) (lf 195720318328900) (lf 3490115)) (node (lf 1384489) (lf 114912455614601) (lf 68726792478797) (lf 3359091))) (node (node (node (lf 9961593105864873607174) (lf 15704580202) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 6107586579) (lf 8389500989)) (node (node (lf 10330428900450345598996) (lf 139650460008506) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366643761306) (lf 8389304397) (lf 3408153)) (node (lf 2214846489) (lf 97926681115943859833552900) (lf 196819964190758) (lf 3195211)) (node (lf 128104447385737) (lf 12175256455500821782594) (lf 16980484301) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 12482723845) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 14027432139) (lf 16040911055)) (node (node (lf 1204243) (lf 14630920282) (lf 1204243) (lf 1204243)) (lf 12819308711) (lf 119311441649815) (lf 140203706269886)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 122610245099727) (lf 3162411)) (node (lf 11476983971) (lf 47834057990211) (lf 15638241449) (lf 3318163))) (node (node (node (lf 1368199) (lf 16643981317) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 7449731143) (lf 17248919761)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 2039993) (lf 136903761928345) (lf 3449251)) (node (node (lf 499741) (lf 128658296356966) (lf 499741) (lf 499741)) (lf 11806195463340117327904) (lf 1892581) (lf 3277117)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 1630363545428901930) (lf 3359083))) (node (node (node (lf 1286289) (lf 13422878792) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 14027448521) (lf 25233924152)) (node (node (lf 10671562903) (lf 136350717116456) (lf 10671562903) (lf 10671562903)) (lf 34638576115739) (lf 745557) (lf 3260687)) (node (lf 6375858207) (lf 13624729795) (lf 1603340847750348836) (lf 3260741)) (node (lf 10920724719606218145828) (lf 128107668906181) (lf 13429720636300764741676) (lf 3375481))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 5704818709) (lf 140754468831420)) (node (node (lf 101715094462613) (lf 125357748158536) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 6376087639) (lf 3522841)) (node (lf 270365) (lf 117111747322053) (lf 15638257863) (lf 3211601)) (node (lf 8560081976655523119240) (lf 120410416455883) (lf 9298226494919463764140) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 1695919) (lf 11274616849) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 118761551593620) (lf 210015244632158)) (node (node (lf 7969822186296669536392) (lf 139651399532616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900734477227884572) (lf 8523604055) (lf 3522851)) (node (lf 1335331) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 1122437) (lf 14228168788) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 15906480325) (lf 140203773485231)) (node (node (lf 10134659219) (lf 15704342545) (lf 10134659219) (lf 10134659219)) (lf 12349390998) (lf 999917878962077846) (lf 141304291885304)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705567) (lf 140202699579599) (lf 3178801)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 16712016041) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 17046741118) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 13893198023) (lf 1153052362330144976)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 16711622825) (lf 1117012018828214424) (lf 3227913)) (node (node (lf 12684894365) (lf 138554169589866) (lf 12684894365) (lf 12684894365)) (lf 1441184869865881632) (lf 1892547) (lf 3408193)) (node (lf 11745435815) (lf 1477220814650114056) (lf 16040943819) (lf 3195245))) (node (node (node (lf 1679533) (lf 14630469639) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 5704933443) (lf 141303956054201)) (node (node (lf 14429708439) (lf 117660227125306) (lf 14429708439) (lf 14429708439)) (lf 11584825526706189451290) (lf 8389353549) (lf 3227925)) (node (lf 12819095707) (lf 55531042021443) (lf 15369543845) (lf 3342663)) (node (lf 101716168335525) (lf 8560262138234951729288) (lf 15906726093) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 1187845) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 270353) (lf 13422362641) (lf 270353) (lf 270353)) (lf 12685090965) (lf 52232641470535) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 52232909938767) (lf 3309861)) (node (lf 2886000675) (lf 1630279) (lf 15638257865) (lf 3473751))) (node (node (node (lf 1105927) (lf 14630821978) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 5436465223) (lf 16040960233)) (node (node (lf 1220629) (lf 16912449553) (lf 1220629) (lf 1220629)) (lf 3825541145) (lf 119311441764505) (lf 3219847)) (node (node (lf 981886983952629915) (lf 138553095848026) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325179) (lf 1144036915530088606) (lf 3195187)) (node (lf 15369281699) (lf 127007486189767) (lf 1925227) (lf 3506533))) (node (node (node (lf 237585) (lf 10200743943) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 16040714439) (lf 1153052362061512880)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 34638710399027) (lf 12765570287405265141786) (lf 3244301)) (node (node (lf 2214846487) (lf 139654889193596) (lf 2214846487) (lf 2214846487)) (lf 5570601027) (lf 1053968771944300706) (lf 3547567)) (node (lf 15503515811) (lf 119310502125765) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 12819226791) (lf 5839151171) (lf 140754200232120)) (node (node (lf 31338296188951) (lf 128655343566906) (lf 31338296188951) (lf 31338296188951)) (lf 105015911211163) (lf 696349) (lf 3227927)) (node (lf 14966841503) (lf 55531042086981) (lf 1062977070777794724) (lf 3490121)) (node (lf 128104984289447) (lf 58829979623499) (lf 16980484325) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 7315529805) (lf 16040943823)) (node (node (lf 1319057) (lf 14362001425) (lf 1319057) (lf 1319057)) (lf 12349374612) (lf 1540282755446259734) (lf 140754603065566)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 69825364451359) (lf 3424553)) (node (lf 11208532131) (lf 47834058006599) (lf 128108608430249) (lf 3178845))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (lf 7315365933) (lf 6375989323) (lf 17248936145)) (node (node (lf 10182981046450943836164) (lf 92369177608216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1405189058262794264) (lf 136903762026697) (lf 3326211)) (node (node (lf 237595) (lf 136354743648356) (lf 237595) (lf 237595)) (lf 17114325151) (lf 778273) (lf 3178809)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1630363545496281162) (lf 3457383))) (node (node (node (lf 630813) (lf 12482723847) (lf 630813) (lf 630813)) (lf 4228259887) (lf 5436465225) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 125355600674856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33539064487963) (lf 122060489179290) (lf 3162383)) (node (lf 4228112411) (lf 13356277955) (lf 195720318328868) (lf 3178821)) (node (lf 26940786663461) (lf 128107668906183) (lf 68726792478765) (lf 3391859))) (node (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 102157552558725185994768402) (lf 208915598770236)) (node (node (lf 10330428896601853558792) (lf 116561655005256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104466155389082) (lf 8389304349) (lf 3424537)) (node (lf 2214846489) (lf 117111478853827) (lf 1612349146650951718) (lf 3244363)) (node (lf 128105521225897) (lf 12175328513094859710530) (lf 16980484269) (lf 3473789)))) (node (node (node (node (lf 73733) (lf 12483338298) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 13758980293) (lf 16040911023)) (node (node (lf 1543675923) (lf 15301640209) (lf 1543675923) (lf 1543675923)) (lf 12819308695) (lf 122609976533143) (lf 141304359002361)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 8523341883) (lf 140202699612375) (lf 3195179)) (node (lf 1368227) (lf 56630151012419) (lf 136904835899593) (lf 3375457))) (node (node (node (lf 1630343) (lf 16644087928) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 7449862223) (lf 17248919729)) (node (node (lf 10537312403) (lf 119856968712216) (lf 10537312403) (lf 10537312403)) (lf 12416524441) (lf 1117012018962530504) (lf 3482023)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 1441185969646010416) (lf 1925349) (lf 3309885)) (node (lf 10846892702916925472774) (lf 1646665) (lf 16040960235) (lf 3391851))) (node (node (node (lf 1417361) (lf 14227767303) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 14027432137) (lf 25233924152)) (node (node (lf 14429659287) (lf 138549740404776) (lf 14429659287) (lf 14429659287)) (lf 32439015923739) (lf 745549) (lf 3293455)) (node (lf 10805829787) (lf 1630403) (lf 15906709733) (lf 3342661)) (node (lf 10920724715757726105608) (lf 119310502109321) (lf 13429788191944845393964) (lf 3408249))) (node (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 11879702701) (lf 1531270608053633044) (lf 17181941948)) (node (node (lf 119307280507029) (lf 126457259802696) (lf 119307280507029) (lf 119307280507029)) (lf 8389107771) (lf 6376087631) (lf 3162395)) (node (lf 270361) (lf 125907840344261) (lf 15638257831) (lf 3342673)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 1957999) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p2454614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c33d4a8f896212b4448836d11290f0635e88010d1107f61e088a50346026404a8591039607f2546c31905551ab63f686ac951705fc1a346cd8d9a01d24c8c09b0132018402f861b13222a262fe864a950708cc11683468783068c54183c0950f16f42dc841307e92a0e45482b90fe2026404a81f9040606e433188ad0cb21f7436287b10aea180445a86a11162173c33b82f905250f0645483c10b9a173c33d88b08aef1b143ee865887831ea40d1855506c615dc448836d112a2a0c45683c1055a0a5c06482b311090f0645481a306c615dc448836d112a2a0c4568099012a197c3ee87e10d8a1af43d887a1057207e40dc85750af217fc300839b078222d444c84af110a1a5c27d817f0a752a160bf80f89507026404a85a70582080a2bbc09b013202542d4864f03fa0f9410185ff03720e3c15685770f621b143ee865f058222b24c8c09b01321a844c84a818c5a193253fc6cb00b529f6156865e94eb13ec2808a7494f718b43254a7986da155253bca5b0aa929d6269889c92cb1aac4b24a7387361242538c5cd0ca129be3fa86bd0fc21972536c0750c1e1b7c3ce87d08ee71fac3b94a6b86b2107c1c54a6983960802533c61f0c9d299602f8061013617f43284a63808203ea530c925095a245a52fc4b912a529761d884a494b725c432c4a5983860a9a52bc6bb14ab1f7c32c4a539002294650086588edb1f4c3b64a4f8fca1962526c4af149703242424a499072173c4184a4793861f7a522c2c90cdd28f6164866c946b27b44144a298af228960dc82a694371b143c48490941f26ec3f74a058b4a19c24fec507144227c64ce84908f1b1f8c3c649ef8ffa1e224d1c9890f4d268651588308cfb0c4c33e4719873615ca370c5b305c916562ca8a1b107910c62188a0e8d7301d435c86e08b2b28140678719145216544f5898f055e20640e5883513e20c642768825096e20841cd89a30d8a1fec51089a09347009400f8769078d16561568671131e165415788188b2b009400f89fd0b2a20844d188348e33033c5028a2502fe008400f80fb0df21afc38c876d13dd28960bf801f004203ec37b86bd0e921bcc36287fb13d60c641a08a21108a1a7c197884105fe2072506c12909b5281641480cf140a283451284ad147928964078809055e20644f5898f038e1294251844d02de0222502c829019e28d45028a2514870c644f54a25895a2892502c0cf105228d45024a25904a008400f817f01f61bdc35e8749068213b417c8a24940b008400f8a050d7e1be45194a05894a0e3c012801f0eda0f1c502882094830d5c1dd4a35946a0c6406789ea947f182c3434a35934228d451ec82509da27c251dc4fb0a7528e615e8670946f13ec3454a359052033c010801f130a13ec34587fb0d8a1bcc519c17f01f528c609482f6945f17c4034471b8d861c6a38bc7e30e2d28b64dd87a6938b27144c34a2b804a008c2ac49618bea2582514c2ad004a007c1578819131e072c33688350b5620844d1ca290736268c3dc4a298372072c2d588351042289e1cd857893e31a9442049ef804a008c00f898f057a06e433689f103be27bc4104a258cfe2102511c32f05e52886283868a943f149c50ec6290d2d286e0bf82b30042007c50cc0fb142f1bec36087e70cb91e7e4dd879e93971a644e5869a942b09bc0444a0d855a0abc506881894270af43374a118a1614ec507c4330d0d27c6011801f0b5627c2506c5a70cd9282e3f987a894131f9c503c7a50df528162d2866a940718042bd4a018d7a1f8237fc7eb0dfd27fe3f087e30e9127f62d589c093f71a2c21f86888e031fb438049f98cba26f434549f7892210f434349f58d8a1fec34549f3861a0bca4f8c1df103127b6012802113d927be1e388190736072c41a49ed88c611fa4f5c2bd054927a635f871893cf147420284da93cb0de424145fb8bf601a24f1c61b0d3127861da84a893bf1f7c4eec7f30fe1276e256867093b312b433749d78b1a19aa4eac4b10cd5274e2d389c093a3140434549af935e1c624e7c5210951273630d8696939714a4311808893931f7c32e49c785720a9a4e2c47f0f5a1f4c3c349c38fe61e0a4e0c2c70ce126fe34489bd8fba26ee3fe87fa937315cc4dbc9890fb926d628f84a893670e642b949b18eda26be3e987e4935b26543fd47138fb61c4a4d5c5990cd926a62c7861b0b0d269e1d88998934b0e041f549a3878e1dbe360876e93431a8c422499f8746124421f8572933b1e343f188008ec71f6c3b1450f88da143c1d1849093370e3c2b94999895612924cbc7e50cbd265636289938fba197a4c8c61b0c9d263e15e82a6931b0f1c21783ca93170e8c301857293131ff43d8498786da15624c2c4ad0945094e129820e93071dcc3f5875692ff113c4bf49818b9e16da3dec7fd0f7925fe139808892fb1a8c34b497b8a92006a4bcc4210cf525de350869a92eb1a844b9c6210d2d25c63d487f30fbd1ede3e987b692b7256c003496f8d421a624b6c12909a925ae1c7845292d31afc3d649678bca1a0236cc6a10cf51b3636c86af80b61abc36649658d52001a4b1c00700b61aa43f586ca92c317dc03445ed8bda17ac034495f880a257629184d292b701d435687ed0db1256636c807492af1af43fa49558faa1ff43ee49538192121a4a8c02901520504095807700d1) (ReplayFast.packedGroup 6 0x7f435e85570b9a19ea35ec7a70d8a16942c68891114a1af42318783112927162ff85728f530e3c1f24783874e1544030881309120d6c1c346cb9152026c04c807b00f2173434f86630b1a2a0235ec39b0d461e243d884910ae613ec2ff86968d770b04153469f8b9e1aec45843a783fa02bc34f8885019222541d384b5097a2264448846306da271235dc6a514e10e9e45681fd0d3e22140648895074e226425988910d57296c4c343a7915a1a7c44280c9091a12fc1df88a903fa1a7c44280c9015e1af4458889508c62124407808b0cb21f743ef86c50d761e243fd87830f5211fc2ab8a9f09de0d9c2e685d300b61b2c36c86ab116a1d8428386870922181c30083a68fc30be434046bd8b9e13b444a84bb155e22b234fc1fd0fc21af4557869f11592ade163866c956b12b4519469f83fa22c4030805f0aa217f404d80990aae1e9c36287b10ff613b444a84b7095a224444c8a650cc6192c351869e956705dc29d4a6580c2017c2a885fd01360264532864d0b1a17fc38c88a494d3026404a82ad14d12abe52d855692ab19544aa865e955b163452b88a48f33196445646bd8d7a19fc3cc86a511591e663cc87e1154b07f42ab47e18d7a22a42e685cf0d0222c23d6c40909b51afe18f89d08d7b22a417c86bf115a1eb42e685cf11620c3444687870fc21af43a48aa50db222d2552c2b3151f0c7c53ec17f06811eb635f88ad03fa155c3ccc7a90d761f7c3c3c2b30cbd1afe07580af03fa01ec030805d10261e6444c84ad151e22540668015002e02a42048a7d0ab61eb435f878708fe11945524a7d8aa222a404d80990b9a173c45886a50ca216342a7479985f21e6453e85cd15211d3640383410d871b0c3a64a7d85f21e643528a7c95471fec36287a70aad2a6e316864e94fb07f44548a7d0aae1e9c36287890f6216944488a9b0b1a229254dc39b0af215cc0dc85ff0c0222d434b84fb152b125c067898e94fb0a3c3364a578736255e30085728f3307f445488b10b9e2aa43fa86bd0f56155a34fc5ff0aa722d419ec5070d0d07f60d181fd0d761bd43a38553115a255c3cc88890d3e0a5c14980af05f20c344588a57110a0abc55380cf0679295e25d8a3389da225234fc1a30f32222402f805d146602bc52b889914fa221425d84bd01fe2254448846306da11fc3c386bf0f5a155414985cd054a1a7c18b4a7d911228cc05781a3055e2a9c067829305f20cf6152831902fe0abc07d81db0679295e25884b5112222140bf8041055e03ea519c1a3052d255e2a982bd11591e6604c80950b4e080a37dc9570f551b0615e82928aa7295c0fe42d38c0215d20fec8a90fe207f44448553115a2a8c16982bb110a0be4156865f0fc21af43a487dd0d8a1ec455488b1061a22340bf8341068e0c6418f81d7116a1a8434c85ff0c3615d445242d395460b4c15d888485a7068c14c8553115a2a8c156865f0fce1b0437d80af05a628ca396c5d10d6b0dac2aa46a986ca0e4c1e342d383fa22245518a7d1152154c4568a9b055a197c3f386c10df602bc55680d10fc21af43d08749034a069c3eb87a90f2a2124407808b03b603b454a83450e5a0b4c4588aaf0caa1b2c235c46f12c90b4e18c847911522124407808b0ce62acc29d813d082a016c36586d10d561ad4354873d0f32001c18384f908d60b4c1f984ce956713ec283897711691cb6454880f01160b3c145872d0d561b2c39d8aaf156304f41834aaf8b9e0c142aa841900b52ab61568aa782fe03d2551c1a30526068c0fe888915362a9c4428553154622b2553c0c9052d2a6e2a98a7d03fa22240d281a70fae1ea43c188a9112a2a7c54d4aa589b2227254dc895091a068c26184631092203c04584ed09de22c402d86cb0d561aa415d8a9b05260d9c1868007111a0a2432a4a7d91322a9415d8899154a154c0fe81a3154e225453e8aa189da22c253ec1a30f5207f444481a7034a154c44c8aa5154e2254454805d102629f414780cd013a2a7c424880f01162a841b380070d521aac36584ef00b52a862aa85cd0d0129f645487a90aa622b40fe88890346069c44c8aa5154e225454f8885055a2124407808b14fa1f843f386bd0d821d2437d829905f22a8418680b1016622340bf805b06820d1c365831d03b61aac07c86eb01ad2a9e4428899111222b423c84ab112229f43f087e70d7a1b043a486fb154d2aae1b184889553173c33b4aa780820ab4424880f02fe03ec07c80af013e0a6417c834102b2035c37586ab0dc604ec05b4aa583fa22240d281a70f521e0c4548849101e022c5528885096612bc448889506da2a7c55380af08fe13bc233846912c52a9e04b809501be040a552c1fd1112154c45681a305262a8e54c8aa185f22a5254fc5d106de155254ac2b502fe19843f087e70d7a1b043a486fb068e076c07d45538f5222a42a98a94953b1634352866c952b15542e685cf15292a6e231847f153302bc14b4a7181360264538455383fa22240d281a703462124407808b00ba204c2a98891096e12f444a836f06ce13bc02d86cb0d561aa4003809d019a2a4e15e82968aa72a3c2a981fd0fe2068c1b68895057a154425d807900ee2134030805f152617f414b86a5018603a4153866d0b1a2a5e0cf81d2952b2a444584a9385260be4548867711612a46352867a8d3f01e403b830d0672)) (q (ReplayFast.packedGroup 6 0x202c0174743803a1d0a026c0270099012601380488097009c0254043811a010a022c08d0089010e0188042808b00c40224089901a0222009c013011100460088088801f003c044401b90ca006a3ecc86100351f5643e801a8fa721e400d47cf9102006a3e3c87500351e9642e801a8f3b214400d479590e2006a3c8c86d00351e0642a801a8eeb216400d476590d2006a3aec84d00351d56425801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a3a1c80900350206040801a807700ec00d405b8e86016a003c743000d1b263a186c880eb1e7403a46d18f9e1b4235bc7cf0d6d1ace3e786b28ea71f3c3b247518f9e1d7236fc7db0dbd1ac63ed86b08e1b1f6c38646ef8fb61bba373c7db0dcd1b1e3ed86c68e0f1fb4383474f8fda1f1a39cc7ed0ee91c7e3f6871e8e171fb438546e58fda1b9238ec7eb0e391c463f587108dd71fac37546558fc61952392c7e30e490d563f983548e6b1fcc3ca47338fe61ce2397c7fd0e5d08e63a78238832b1d3c0ca46fd8e9e1bf2391c7a50e451cc63d287908dab1f4c36a46558fb21952397c7d50ca911de3c0847686ab1d441aa47258ea60d52391c75506a90a2e399828a8e0f1cbc14546df8e620a2a36ec735051508e639282388dab1c8c11c41958e0e065203ac6df00e91b4636e807480b71b5402d46cf8d9e016a35bc6d100b5001e35b80068d671acc00346b18d62001a595c03f165509f6048827c816f008405b41a9804606a206bc03301ad035601980d4837f00d40df43a5806e0e921b9c02506e50dc601283708087007c021445981261162022c01f008902d601080b4884b026c2124a41807e2902362c6a10d890ef601f83bc877300fc1dc43bb807e0eea1c4c02d0711013601c804c88c3026c23040cd80520332142c0990509060e04b8182809300e40244185812e0612025c0390095094e113825292ff00fc4bf40e9807603a21c2c02d0709060604b818083a700f40e9438b805a0e2a1c3c02d070d0e36016838c836f00ac0db4b09883e2c22535c02d14d52d7e20284d28faf1fcc3eb47c38fa61f0a5aec7f10cb929be5378aa896b726b419e45c58b8a13623dfc7f30f7d2d661bf856e8fe31fc43ef4b5782d20bca5aac5e70bd201a25a9c21705e11b5e36b807484830904110437587920f2c1a5837496a3143434546d380b61e743694b4f8a2211b42484b4d84ee080a59ecb3d09411ab635680068eb71f6c3ad47598fda1d625a5c04702052d260ce82f0968f14fc2a1822105e11fc63f987f10ced2d1613482f6968718043434b418a022bb259fc21d05e12cf627d8686967716ac3384b398a3e1a7259bc38f08aa0f8a2d0c5a10cd92cd6236890a945f17cc5174b338d0218e433f47618fd61d82598c1cb05452cbe0e782aa92f31354269824d028625e40344b2d87361ed632c86cb092d0f061e087b496570ee4221844f0c952ca61368220964f141429d842f09212c960b783389647196c4dbc9b70af12c7614b82930292033254bc2ff11dd109621284609397272c01d803d131d272e58e8a970d46272c19a8b228faf1f5c32a4b23952e2c7419b8088942b00f450a4b218c462c7e1988698956f169c55b4b1d8a4e25d258dc62316330cd434c4b178b3215ba58ac4ad09092a5e351809901361b6458a8697157e193c2d38079109a284c334849b152e0a9a58ac6a30c5e2c4e15e866c96230c3433f4b0f90f20222586c16b09512c2e29483370d351b5e3f586d696130d642044b07925a12dc47d49a38ae6268c2aa4b05805205244b04b03805200b42444789939a22d22bbc5770f112c0619782aa95ff1a8c3354ad5813602541c7839b15a91e163f187848f571f8c3d54afd8f221e9440286868def1f8c37b4af795ee200a57dc5990ce11dae3f1876a95f326fc32c4af78f6e15ca57ac5c905ed273635089cc95e70e6c578c4910ae62bbe3db878e932b026c04a884d00f60fa41f5837707791ec64ca87b0937b26f43434aed94a61a1a575c09b013217fc3268abf0bca2ba6452860111512b9e55d868695cb17fc3444ae386320a8a4d2c09b012a2692570c10b11092b7e2f7809b01321a942cc865095bb0c7c34446db8db601d256dc39b092926e64dc865895b301d436e87cf0de20352563cac70cc12b5e2ce888894d30ad453488888f471e943d14ad587c62242569c6150d392b46064810a959f1a9c3264acd858604224e2c38f13892b2e0578ac29593030c14c4ac7812e025415682b3110a037c2578108958b03244424ac386c6121a560c4b514892afe04d80990d4a16343274abd8b9a155255dc80115731f8c3da4aad81be0422540c015002e153a538c0d90159299604d809500f621340308813077a0e2c1f2497b865e0bda3fdc84d1026151c4bd4783812e025415682b302122212365c9ef0fb91b1604d80990c2a179432646bd915207f435e869f0aae1e9c36287b10d96154404d8099012a018440986a31322193c45285ff0ae60e3c1cd8891096e0f941ad838a8d9722d445486bd03fa154404d80990a0e1a7c2ab87a70d8a1fec365864f0bfe0cf2365c09b0132018402f86a50d0e17f42ff864a8d7b07f445486bd116a169436588910aae1e9c36287b115591af633181fd11521af445885cf0aae1e9c36287b10b4a299444846bd8cc6) (ReplayFast.packedGroup 6 0x13744134cc18016020c0738ca6997f0c7c65c4cbd81ce0aaa65dc519147d32ce2368cb2997318043444cb788aa09dc3254cb58c460cac34e4a25819e2892659c511092532c619186cc995f14443454cad85f22cca655c46d09fa124a651c463092905460a881530d15322634e86330d3520fe13781d2907720ec41f8a93805200ac549483b9076322263cc9dd0e8d20ee29f883b0ae20034005800919463294408880b005a00a400e802b0cc21f943ee87e90f6e26ec361829705320aec17c879d18f2211c30086890d0e255c56e8323064210ec3ba86d719361f545ae85d70baa29fc24484f7104d31e66528c7919530be418c8a7c98f331e400586990d360224311816d194f074c1554ca5855a14ba651c0290056328615c8296993f097412a833e993b00a40158c66993700a40158c99861a0a62116c22d067d325e30d869c992b086c17b4c93887615ca648c21b06620bda4ffc65d13fe0d025efc50517bd323e503874a991b09b417b4c8b8c0e1b5a644c53d106d321e1b5841507891b2e3658494990b16742b7473d8d6e1cf221cc43919070d341fa4c81864e2d4263fc13d18fb04e41a0415b8d5e056c4ac4c7b96061f6263cc009001600343508c778faa00b401484ed09121f6263ac17f06821d2450087868113188c0444c73973a1c240d440898c420222638c57901a62e42637c36f06ce258a636c44909b131ae064829498d3019403185fc98cf0be414c4c65892a318e577857898c30e841d1895a98bf0c4c18a806898bb048426c4c5b86ae0ef262cc2f3047e0bda12dc25b031e083a62bc2f305ea09ac1204c55972e1552629c32f05e131462088370989f1a240dc8ae2989b0af41514c4b806e1abc6234c498a4e18a434e4c47887605744ac4c4588de0e4c24a4c4386fa3082620c011002600ea608c393072e304228ac515147d2906252844d14812f6e049808d17b530fe28a868698470d8c6114c3d88c6124c365865c8bf71bfc05045f98bf217ea1b4c369078930ee01b8033092930e62c68670986f0abc5fe4c3589e613c453f4c33855e30c60bf8344985f06ec2ba4c2d86b2107c1c34c2b89da245a614c6c70d9d309e1c98c16984b0e046104c23815e1222610c4ab0905307e25784848fd712f43f54c1d89da234260dc4ed11253066305839915ee28fa60bc46f0921305623184908b2712f42c94acd81be12d45664c13896e2f62605cc0b09a530463568c00981f02841714c0d80820f1a605c16909b1302620a853a980f07341514c058e661d1a601c3010cee08ac1704c01864e0c944ac4bff8bb61f6a5fec31f17e52fee15a865c97f303040a54bf785c20b94144811697eb10742304bf385fe29f25f8c4e109da242a050c1550142045a5f7c457072e0f225f6c15d0a0a25625f5c4bb0cdd2fa6008878097cf00443e94bdd97ba231a5f2c73305c52f8e24b8491014a03525f0c601127d2f7e22b853a97bb13ec2838b9512410086010801f0b2a03da5edc3cb111d2f661c0848297af1c1408b44778002001423b49f78a3227da5eac43d092127c628c89f1147d2f4e1448964816702cc07d4bd186da0f1a5e7c4b317252f362838bb09797119c23486ac9793067410f4bc7896a2e4a5e2c7cb0bbd2f0e23189249783037c52e4bbf977a073c254851d175529762598a5c977b073c1db8baa9777023404881e29773043426a4bb784b2097c0ee4bb5973e25625d9c4670ca92ec62318492975f05e41a04bad88c619525d5c013001e00f25d4c5b9082616f25d3c5d10b711e6e02d879b09f125e633f89790cf52e962248b0897471dec22c4ba18c121a225cfc4ef09d61aba5cec46708d2259223ac4750d612e6e2ef805b0f952e66451886f0d992a160208a84972f0d8c2414b95895e2e4e06f84a2972306f40dd895a971f05dc5c6c6d70ead2e2e2578482937b26f432d4b8981be0a925c3c77314fd2e1648a84dd125d2e0e434880114022e06158865c9437286c3ee4b7f8d86201a5bec4df14fd2dee30087d70ffe1a1a5bcc7d714a92dde19383250d991b560d382fb04f6082436a4b75897629125b8c0cf0549044e08989628fa31f5c5b8466d8b1a19b2307c7d10c1d2dce049808f0a752db62f2867a913b2274009800f00221d9208acb6d02291b562e986d496e31ffc4344b6f89ba24c25b6c70112b12dae236849296d3284427586cc96cb2d945b3c5010a0e24625b2c92509fa24c2109c2130b952d8e270892c96c3149c294801291030f641ee864a90fb1384498487980f601dc2984875807e00ec2524871889a0ef2436c4e1125521a618f868a90bb2174432c9490b9e24ea430c169025521762aa893a874f0e9c45048598b9e155242ac2ff155121462aa8790909b020c299452f805600a414b452b8a5e0214295484b810201f4299484382da03a2417c19b0525013604a804c9047121424180cb1612206e09584d8902703941524809802a2022406c0650255202606187fd852e0a5412481b68fe712dc2c9c5930ce11fb625b87eb8b3e19c23f1c17f055e0d1a3edc1a70aad006e415801a8fb3209c3ec47d590861f523e9c83f0fa51f3e42387ce8f8f20ec3e347a590461e923cec8170f391e5641b87948f2320cc3c8478190361e023bac81f0ee91d9641787648113204c044475d90261d723aac8110ea900e60138038805f))) (q (q (ReplayFast.packedGroup 6 0x30c3ae469f8f6e200c19e45bf8d3e15444a8809b012a018444a8ae10b7e224425885a514c916fe4a885bf03fa1af44c388990f4e26ec3de899115222a824c8c8a90d3e22942a8805f00c217342fe89cb116a180434385b707da29d22dfc5bf12a2198c04d809913222a2432649918b7e2544331862f0cf62a822dfc69f114a25442df88990d7a118c1cd89910bfe18545788a9b8a0e22d24c8c09b01322a6a2dfc09b013226442df8a9b8c962a262f28aa08b7f026c04c85bf15a219424c8c69f0136026403c807b09da22c435289cb15351a7e2a8895100f601842a285470b1a22a40fe89911512102434f88b50bfe155c3d389bb14ea1a1a544c09b0132017c0308abf15112996532835f07c92cf62e384d295ab12dc4ca848892a32b5444a848312a2026c04c807900f61a8c59e88a10a7a14fc2b0856514f52cf656a8895090a2cf406187fa967b018456a889509060d6c2a883870b4a254435186a5090a026c04c807900be01ec061875d0a9a17f453d4aeb8a9a152c3ae83bb01ca1292570c35b07152b5e03c807700f6018427d850711321284251850114ea0d7c44e840909aa1534055875c95ab2544568c6a5154129a609484d892a319ac2cc88a10cd601842d28891132a120c44a836d1542254445a89d7114a19ac2d288910cf62bac2e689a30aaa0e3c1cd87a7113226ec59e49518cd601844eb85990b4a22944508891132a120c44a836d09da22c433d89cb0b9a18bc44c85550d2e118c3d384fb13de29ca2c5c35b106d0e4e2c5889112a22294424808b101e018429e85470ff622841c3809d0a0e120c32c88950fbe1f74231836d141626ec4f784910fae15643458393031a3044145c6b3051526561ad83868b172544452858f12a2162c28388a1114a026c04c809500c20fa41f5835706c60e2c4ca865d0fbe1f7450589bb0d0e17fc2aa89a58b9a192a4cac097012a0ab45348ad11109162e4a888a50136025c04a858b134a0fa41f58895071e0d8c23189950f161cc44e187e708fe197405782ad14d22b824cac4630a0e12424a8c09b012a141c32c87e50fba1edc4f7895115aa22444ca889508c612441c7859b07d12b564f789bb1092026c04c808b101e0e6c5398497188211c423785ff0c02182c3458579115205642f18b9115ae192a4cac571091a166c4ca49518a0e19643ee89ef091a1a0c03d80770a6625444428a4b15a9254645086590fba27bc341848d00ee01ec2998ad5090a2e5c32c87e70f461f744dd87df14162124045807900ee203c03d85550ab2173411a8ca9113a2544458833d09e6176465d8a210c1a016c357877f12b205640a88b2d1983116429d495180be018434084d5061a2542654c6590fba27bc4dd87df1092022c407846d195e32cc5a087d70922098406980d1031a318256ac07900ee01ec44a846309222b545358ca589ba134c44e4c5b87d2316c1f54c9d861a0bc264dc2a7107e0a9263dc017019931de60282e098db0a5c149814918d931d61498c7186120c2c0344c6d849a01a262fc98913de310424884970c1611bc2388c70988326242b94475895a120a239c47308e9305e14387d6822b133c0ab813702291ad62ec86b4977f14dc4ff4bbd8d1227ec0a8825912b1157601280230ab92ede40a88830da5177602d87cb0bb92eae06180cb02592d5663684d4966f22140088013001e1e72591c16b01d12c761a58c168013002462f4b03801231022fcc0090bf125e60048978952700245de4a4780122eaa517c009177d01fe004807e90970024425407d801201f201dc009007502060048080807b002401e4875801221d201fc009007d258e0048a2e92c300245aa484780122c7241dc00912c101a600480688bdb00242f64837884e0e1a419c5110d0d20ae1598c74903f050c0954817852a0a6416381b683bb0ae40db402b8052007401581dc8a5f163c1f2401d8aae1f6c00e41dd972225640ee82310d5d00ae0de8bb70ae900a60d3801d834a258a006ca4708fd002e07382a4801314bc00482bb102d00260bf852f1056326c40f8c9d194a00340058009057a1f4c33087e90d860d0418f8847105600a40158299194a003400580090a5e0af43e986610fd21b0c00e88370c3632a44b7482b801a002c0048c76904f176c408c3030ced202e0b280e88ecb09ec3f1401d8a5e0ae400e46358736022623684fd092100b61dd84a8804f06e406782aa803b0224415800d001600243c0883b106600b4013881108f2118c54987d30cb21f943ee87e70eda27bc3d1880b0f3a130c0bf87650f4a00742488b370a7500760068009001620ec4198781011220ac4088a930fa619643f2876d10161e743b287a508f2130c016802709f6141c27e8847003a0e3c1f183e70c8218d434b4811801200340058c7a90170aec297441384f6069c0ee401d811220ac231883b1066003400580090f0219643f287b70fba27bc4cf87df14161f9c65288111016007424a8b230ae6034c06881bd172225641b387230e72155420985b107f11d961cd836d18190226044800d0016002464d8c768113003400580090a5e329440f82bd05761f4c3ce86590fd21b0c3b28089108d1d9664e8a8e8113329464e800d001600242978765057a1f4c15d879d0cb21fa436185710a3e05fc1a083191982022434e4765801a002c00487651606) (ReplayFast.packedGroup 6 0x12642b8805d116217942a7482381321284251835f10460e4c44a807900ee01ec030875d0a9a1024652482381ca02622e3c35f0775056e2e686d881331264450859f115a0e4c44a88490116203c44c84630cb21f7c3f287dd1416270c3b687b713de267c04c8891130e29e41b6839b14e608d423f85730af21254643813b04be056a04cc07b0ae2171c24c859f115a0e4c44a88990cb21f744f7846300c22b8404d809507ca0f8c04c80cf09261264450859f115a19643ef8a0b00ba22c4411867b0b9a179455248238d422a6a2e3c35f077902662b88099055a0a9c152819f0b5220fa04cc4991142167c45686590fd21b0c02e88b10116203c2e380990b9a1a0417c8a8d18fe0cfc11888230d8a106c0fe887980b616bc5e248238132017445885cd0d020be42cf88ad0726225444c86590fd21b0c186888d151a0cfc11887df18fe118c41182890fad208e1c98895093222841b3836f00ba22c42e68681061a22342cf88ad113219643ef84631092022c40786cf182e1ac235ec231067d026624c88a10b3e22b432c87e90d861f7c50585550aae0aac24c88a103fa15342a5875d013a068c1c9889506ce0dbc424808b101e0c6404c888918fe00a204cc099012a194615c81f88b8f15c403c819f0b52074a1c9c5c706b6194424286bd072507c615581f105490e4e45483931132208c24c859f115a01842e389950ca2026c04a83e9076222941c788790f6e1f94563487980ba22c404d809912ae15cc45a85ff0d42193a411c39311321264328848500c2171c4ca859f115a0f444cc84a1014e16a4444882312d21f9432d82b51589208e32885c706c61264450805d116201dc03d85550b9a1a0436c8531061a208a1c9c6510b8e0d8c2cf88ad0932228402e88b1072622d436c85cd14ed194624c85c706c6167c45688a10ca207f4362c65912e21562328c59f115a018424c85c7132a12ac44c84b9110a0f741b188a10136026403c807700f6151445286590fbe282c2aa85590b9a194445a85330a0e32a444e8b3d0c95194602e86c51161171e4c884998a7a14fc02e88b10932026c04c807900f617bc32586510d4218b224cc4991002157c030807b0a7e1504204805d11621b6445a8a7510f21a1a2dfc1750681126650085c680bf04a417a405d8b3e22b452d805d09da2254241849900be22841ad836312a216fa02fc48306b6167c456807b0a7a2f641dd84a10cb222643f287b700bd1e662e785568b7f01742428a328aa7025c04a82ad01b2040a02fc53d114a0e04448839b0ae617fc3cc405d80ee01e403d849900c2017429f85410812134c544405d9142167c45685bf0cb21f744dd87df1416152c2a6875d013602640308a7b00ba12241b189950aaa0f7425585cd1132192c2ff86150aa501762a5854d0eba22842a288a514f61264339807900ee017c02e807b00c2225457089c5036e28a24e2ca7b093219cc03c807700be017403d89c5034628a614c831712da28a24e2c59f115a19643f287b70fbe282c04d8099012a2abc4c385cd112216a41f289c50c9529ee24c807900ee01ec05480c309aa2254514c4e51139272e07284a88b7f22842cf8a7b115912662cf88ad0b7e12644e588a11452151453dc8a903fa173c5574a298b3e22b42df88b51396228427d86730136026445286590fbe1f7450589dd13761a1c3458a3f0bfe18044548acf06322124045880f0b9a170c33b85550aae0be409e823308320bc45bb888c9397167c45688b509f621e45764499893222442cf88ad0b7e22d41c9889909f601ec2e387df0fba282c4dd86870bfe1e64241889510f2228453c85cf1152151457548798a7a14fc57447998136026403089950ac2159432545c78b3e1e6224cc5c70b7e026c04c807900f621e4450853d0b36126453d48798b8e22a42e7887918aa28ca43cc59f14b622b22e3c5bf116a152c2a6875d0b3e22b41c988990136026443c8a330906121405480a709b226642e085c707a2192a2dfc5bf0ce6018402f8a91114a28a444884990bfa152c2a6875d0b3e22b445085cd0cb21f7c505855506c6272a24cc09b012a15042cd856507ca0fac24c88709523017c03085450a7a17f2514cab50b7e28a404d80990abe193c2ff859f115a19643f287b70e322a4444c4ab58b7e17342cf88ad00f2017c34986590fbe2774514867705f20bfc5a3888c9453167c1df85bf0ce6017c03085fd132a13b42a6854b112a1d7454884830d23122405e84c48b7f16fc3488a9109da225424184890b3e22b444c86590fca1edc1df84c5020202f407f87fb114a0e6c51445bf8d2216fc448859b09da22544c8c48313221222550c77d08b12a4603c807700f6147c544c4e11139272e2768a6511291a461ad83630b3e22b4030869111422b841c385bf07ba121432c87df141625462aa85cf11521af62a686bc8d2315842dfc09b0132192c34886508b3f026c04a807b12a216fc450853d0a7e150454488910962167c1de83e50aca272a544c5bf11422b7c458895115122ad444c4a898b7e228429e853f0b3222a4452809b01320e6c544864f0d4622d43008af706792a262df88a10a7a123429f8599139615941df85430a821d744a88631147a1304532c0c30911272e04d809900f201ec32586510d4618b22dfc5bf00c225442a88ad513230e9c2a6854b0d7b)) (q (ReplayFast.packedGroup 6 0x1af43578bbc99fb18ac34c4cfb86560042188c311061e01a267cc4e1123133de3508b1099eb0cbc53d869d05560afc4214cf397560a62678c2b111a529b634489fb14d91af611b86bc845b08cc1164c6d8c2e1864007405d80ba31b263ac05d18e9002602e80089607017458145f980ba17e24bcc05d12f12a4e02e8a92945f0174517401180ba0042007c05d001d004e02e801296c301745b0496380ba258a4b0c05d12c12c1602e8b049077017441d404980ba0122025c05d009525fe02e897e80d3017403445ed80ba17b2677c46312a933b62c7861d19d70ebc2c34ce9925e32bc4a74ce780ba291c0078013002200fc2c34aad857e2ab2672c5e50b95338e2a485470fa533862a08cdf8a861f4a66ec24b05312f9e02e801317cd2c3e02e85230a4a2c3a66dc69915d60aaa66cc4270911335e4d68cae98e301746384cd5849a092c14d4c7997fa31e403b4be980ba004c5f44b8f8896134a5abc16f16ad0dd61ba8b8f0a75334e1cc8457079133463468abb0ae9333e02e8011001e004c3ba4ccb9996172a666c6e50dd9332e2a6826b043d2bbe5778496999303941554cc78772331600b80e8998718ac34e4bc982ca2f22654c16f18c1329655485cf0c12155c35a813d0466321e357850d12b131860b384d498ab048417a4c51875a1282623c3dd0b59038e071807c987311045fa4c2395ba283c03b41c5838a07fa60bc36d1345304653f871d041d2f661cd860113452f5603b8a0f10d12f26055812a978b01740078b02973313b44874b9194d6134a5b4c1c705452d1e0c08183028a011c0834b3d85820bdc0ce81d28c4f0cd431346258a4e189434b46278c4e1a6257bc05d0022004c00787d495e30f9c1f4842307152bae1388a4695d3039c2514a4780ba291a56fc05d028201a2014c02300512b5e01b8c6095ab00d45c84ad1906a2e62563c037188d0d361a68c508b1709a45e4435d888e0d722b2c5650b152b1602e8011001e004c3ca480b8156202a55fc8dd039624fa50ac05d1429291e0088a46956b24544a78bcd1245211e00a81af108d2a9637b871701f228940ef4a9b857a0a52548c041055e078a53dc32f054529d624b8a5d933a2882519c0df05760a9a514c8471112005464d49f7802e04aa4e2c50b147d26461e2853514e5254606482c5052d22d617c88b185720a4a165c4bb059619c2456c6a3162522a615e8afa914b06640db48a1861a1a0239ec73d060d227606484888fe31fc432c489983860a8a44ac341068e095c13e48918c1a1a2412e8574911b282c2aa48858de61da407d8c23078d21e625d8c3890930c8c5104823846208dc1a3480f845e09f23fdc0e501591ea6358850d0db51e2615d82928f07141c576475d8a021a1a2cfc5cf1552155c2bec2f903460a4a2a9c197036d14be400878d17610d761ae83ba8933005409543eb8d160e9e0ac84928727056436641fd858619c204dc32f054902661cd8c5f0ed1025e0ce82f6811710fc5ea407b93de26ec4fb407986421834344407785fe19da030c40709a501761c9889509322284030889106da01ec2cf88ad00ee22942a288a900ba22c4424808b101e01e433087df0fba282c4dd8a9f0aaa17342e986d9116a13bc04ac68b0d0e29fc1908323191501e603c8077114a1fec2cf88ad0f060acc06c888480c301e403b88a500c212641c98ae1013602541f5857d07c501ee03c8077114a017445884fb15ae1e2203cc06100f601dc45285450a8e102402e88b100f213ec53a878880f301e4442849900ee22942a283a7012e026445081fd072622542cf88ad0cba1f7c505852f14ba261c448452f8b3e22b424c8077114a15141d38079110a025c32e87dd13de01841c98ae1112a026c04a8899097e118c2c787a90921026603b88a50ff60e4c44a859f115a033c06d8c3d1131025e03b88a50aa61fea03cc077114a018424c839315c2167c04d809501d6130c26383b10a5d01de02e88b100f222d40ad84991142167c4568393112a01dc32c87e90d861f9c50387df14160264424808b101e155453c855706de0d9c44881fd096615342a588850eba0274277817f05660074541847d0d9e03ec363804480f31264450859f115a0e4c44a80770cb21fa436187e7140e1f7c50580991092022c40784ef00f22244259888502fe0acc27580970aaa155c1b3847d03fa2a0c07d854d0a961b3c3ae86c7013a007402240978b3e22b403b809900ba22c41c988950cb21f744dd87e70f4613bc03c889109662214159817f0fd21b0c424808b101e173434082f906820d1c190832304622da203cc4991142167c4568393112a01dc32c87df14160174045880f130e29e427581fd046a21e203bc82301321264450859f115a15c41c9889500ba22c403d86590fbe282c04b88910b8e261c53c84a50346173434080df05f2167c4568393112a19643f486c301320174458807900ee01ec442830d111222341568a8f1139222614b80a7108d025e2cf88ad0726126432c87e90d861f943db882301320184570805d1162026c04a83e3071e127c2bc81b911121a0404b82a7110a0be4156817f151a0d0204bc097012a04241478104911312642cf88ad072619643f287b700c22b8404d809507c60e3c2b9882306be0e4c44a809900f201dc03d88890a9a22a4300889d916a147c26e889c9113) (ReplayFast.packedGroup 6 0x14c41218d6902521e6c26982eb0d020cbc6bf835b1096370625688749aff13ec18c83631afd1e6e5848359010114c61c68ca906321e6c3408d690cf60be46da8143090a2f241ee8663185a134c27d86930672021c1378533095e271c15382ad0a621a2c400880714021b0c3308a7d118d30161718c05151d14c647a89490a6225325ecc937128a252c4818921127e173c5ec4dbf8a3a004c00788749aff362434588010f5628046bf43b381ca0ecc01f479b871a32a43cd833904e6099c6df80871b6214cc32686a7162a36d46b44da99b5221a26dfc0871b732c242694da1815603a2428c9470c0225023cdc38d1ad2059c6da8da10a461a543498db10f36004c007812b00ca21426dbc2c5052936c61ed842308c136861c68d6902ce36d4269841f06b221466c98386871b0e345358da110a1363643a884a90a3090c6c688510b4a0d6c1c4485190a20c641b18db91721369632c897110b121465358d9f06c62574009800f15ee0e243e387910b9e21444b487e50cb216945f34d8d86560e32618cda51b621a2c4008a010cb630c21c6ca6b1b3e090c1c68d8d067229ac6cf895d101a36dc26b4d8d94d6367c19c8a6b12ba20346c680131b7b003c57b8dbb89da1f62406c013001e20341c54db989f636243458801140219646d9c913103713b44a5438d810629ac26c8db309a636dc1c683dd010e206c29984a51792050c3404db78d2619ea6d9ca6b09b236cc2694db58152362a6d9c083071a099c1398daf0c9a169434986a69b6321744a7438d87120e3400b880c9b5f0f6c211838c9b5b0194033831690370f441ab83888487206c1218ca919f5311e6358a4b058a311a40dc243195200442a1854d103536ae65c8da996fe30da3fbc7f700ed206e041881b002a36a41ee84851b1635a26d4c083003200541c38065025635a240dc5431035369e19883330021206e40d824314d6134c0b78cfa9b431a0417584d8903736842cd8019071629ac6cf8065103528b6516894c9b4b1e9c4b489bb0fca1a2c32d894c9b47099c13986930c99368600c838500ca107c40d8d9f82de059c26b481b802a206a6cec337066a00426cdc085010e0ce26c5c1410255090e0428243010e362c19c4d99924a250c51389069b23253c4a38d071281362e6c58243010a005429184d316aa0ff409581411b22364e1ee84849b2300642a183869b1700646c58d9307fa3642006c00d0cb1365e473846311c936561ee83d10941364e0428243010e0ce46c58243010a006400a8d8d025601946c8c59b0709363e276890c9b17090c6c54d8d8a46135a6c5ca6b010e02144ae83388487150c00c82430b4a0e1c033841f0846066c269845116aa0bac2d38087050a1934332829294af24d448d893314ae23f2121cb5505d61a04121854d06c60cbc6c484fb06321a2c40087ab14021a041b1854d1aff1964618c945126e21644a542439afe2d54175832f0242006426983fd080a112c220838707ba163c0348019070e0d8c628868106321214353864d04ee090c6c48a2d019231d41568c310cc128b64a28937127e252c65c8a2d10b130c63ee87e913761b0c6188cb91aea1a2a618cc31118936264a6894f0cb225c442e4be197c225126c3c9350c0224ca6bfc0191afe16942cc83889aff150c6bf4d859856253a6bfc019071629ac1c48067084616a46bf4d83973225026bfc4d909a60bac29184511afd3606362893a9aff021c3408d7d850a2b3a6bdc29305320aec0664d79929e141c4914d778a0e246a6bac507123935ce28389209ae3294c3454c5598e231526b7c16b02ca0bda3d8c7b10ae935b60de8d6b8c0a15d26a1c0111a8535a65aa8b0909b1359e5aa84d9161212220e2c1ab03891d0609384d486530a2439741138e820ca2087c10f0225348e1d88d229acb050c0974d618a5235826b1c6a11a0535862938a469abf05a417b8b57047e08826a2c1d11a89357600781d11991356e19a8cda9ab300f41554d5785ee09a4155496f8c4625ba628c4ab18a1355639588949aa7071c1554d51866a0cdc0094d4f891203fc2414d4b939614a46a54d4d80260ecc5b04ceb8c5233aa6a5c9cb0a4e003a6a2c2ab1992349265ec337197935066a08d449a93269c6a3c0e51a491e6e133864c8a63238449d84fb116621144658657120e010433087e50fce1fa436a8a070f461b0c29884c702fe2fcc264847901f6302409d879a9a8b05bc22882731a87003c00987ce9a8311440b78273002134fe116827b03c502ce0bd80b29a7b187430f8bc4848f193c3238247050934ee38686ce9a7314a40738585095134de15c8b309a6b004c0078011003534ce15c8d149a63074454984a89a5f027c06b4aeb8c422baa696c6230c422c0a695c04907d134a615c8b689a4f23f44828aa9120134962a485470075282615a80410cc2282407b4d238b2e161a690c1af052d347e0e8833505452d865b084a89a3b0cbc34e4d1b8c320a043254c8b8b96068410f44158c12322a1b4c41506d12bce3008af28d97118c36586589a332c8434c86211789345e18688a1052a031441d4d1583960a9a689c6430c72093a688c4d509a6048420080689a1f12b42504b53861e2d4a686c5ab096e270202ec2b900b9342e15988c49a13070c01e4d078c022b9c1694d0583560a4a681c67f0cf634062fa800899ff)))) (q (q (q (ReplayFast.packedGroup 6 0x135e4f582bd09ae30c25fdc2b1137929ae20f8a6b18e215ac17882f3071a04a456f8217042a1e6a1e8cbcd1239087e1e8858d043d218626b80e8843f0f447188e2f1c6a16945fd8c2d00ca019c71f84ad09a6136460588610a66005454080870c2e087a426c0871099087e10f85ca9c7f38142424e3d83a20a8a71dcda1193538e67028d69161238de0428db49c6b090c1e88e2f0b4a2fec3518c89185a019426c86990a4a148c3118de29c670af414b819b0ff938c61e88e2f0b4a0e22717c59907a138b670489229b8313b44a0444f9b822ce422783ba932319643ee89ef0fca1db44928bc307362642715cad50af138a6477894711b630dc4624e2782b2256207ec2a301fa0aaa712c31f11c5388e3ee89bb0d0e38843008d829c4337744a34e1f8d1638766f286011bd9386e055803a9aff23c418f8d7e9c33253432c87e50f6e366270bc8f309da239226bc16d09ad38566b9894c89af059426b4bc39786245a6cfcadd1b3d384e18f8e118a0e239a0abc2e705c2055c08b4e0f8a4a090c6444e0d921e242453988f69c1713b44894e0989da24221e8c56107a134ee69d81a89bff04ec0064df383e215346d0c0a7007521d643a81c705460aac15f8da09bc31a7422584d29bab06c41494da39be63782225c44b161108fe11f82989ab337846b484850a4a36d21e8c24307a237542d48065083e37a426c8e0510c202ac581477586fa00221edc1251ab10f461e883db1c060f741218dff090a368c27d80c30a9a1f3c3c0877517061f4a703c0e50a9a00ea702c4d31bb61362701c5450b5937fe1c58a6b00ca019c26984d902d221845e48c6d0b96162e2c582aa9b4713546d180a91ab3153403e480d9b6a0a621e8c24307b6322429286151bfe0f741e88dc112be1534701880d090a292c06188431ab12036535880d0b9613641348dfc9c0701941c58e01819612126ffc24307b6185461683870b96136403280670b1637f65e482aa9bf7248c4a08a73120937e648f8de5144130c615282a3007607345e24bd9810a020c3168d7c87b70f6c6f58bd90b1e30c26fbcb7f151d37ce6b484851bb705a46da4c318d02002418a841f09b22a044304bd99bd6090c616838709b201944308bc901522c0e58185ad057232840f582a8960715fc1554a2d83a20aaa43ac00f1606291c15543db9bd6376c1218bd907ba0f441ed858f0b5213ec1b18df71bf228b45258874945b30c4516487590ea202442588430552065c14b80cb10c235a243ac51d0a4212944098bc5180e21d2618c2ad1862196c3ef87dd141626ec6f94df986c636226fbc38b14d613640328067179205a42528df58a66021c2288d7c97b313ec1b18c2d070e3624032840f09b221845e48169015237d42c88bd90a3a354c6f14df5802a019c0db8dad053137ce3438de51bde180442c894097b32f6432c87df0fca1f74505876d13762f6c34586871b0e1b142aa8023046a214442c887311de247c49e8cbb1be313cc5bb4def863e23aa6f6c31f11d937ae6f08b909bd330b42694de7863e23ca516c8f1063e28b26f2c31f11dd378e007812a9bc3134c6d180851611376e1218ddb191214942918ddf8a9e0684008819f0c461a6432182749bbb13b44884ddb8b1e186c61683870d321a74032806709b2190c29285230256005400782230afe09d26e8cd0f1ba212925fdc59917f537661988523002537562ce85a9070d374e283891e9ba314745e24dcf997217543048ad09b9732e46ba497f8a3e37044bf86969b83147c2504db182d62f126cfc33d11cd350648a84631245344e13381f899970aec14b4c4782d6059c056807c97f716941c3499995ee2c3c34ac0130022003c3e38da50f21090e2b08242871b31c414c42438d2a367c654899917f6311c6e4838d04860c6466583770b4a373a665cca91b9213ec18c8c2d1bae17fc2288d4100261e946658545158a1a3c4008ab90e32370469a46959b3e32a44cc8bfb188e37241c682430d261a54291835b1bae36c461683dd1ba60c646e84c47865626625fdcd9f195226641c6824306320d8c030896d1a221354269807f0f22020410b82eb185a0f741ed8dcb1baa15142d285a917ce1e046e88d1312d21f946238bfb0f3937563e7807f01020c642ff85a515f22f9a6e5c32f1331344e2ac81a31a25367e4cc838d04860c645358d9f14d2134c6ea8dd70d2a114400984fb071216946e54dd78b960bbc26c4dd586b601fa665c00f1b9d05560aa86cc933315844cc4ae196be003a4ccc99919520ce4121838d15c232a44cc895f0026003c18c8da30d2a1a4c6d88ccb07ba37446e9c5a50fa53746009800f0cb21fa4361864d0b5209dc3c08a4b18661e72665cc2d19960e1a6d1c4d309aa30b46da8d929333090c1c68ae11952021c109835b185a01fc1ee83d107b612146da80a709aa26646d1853295c329ac6cf8213101a134c2288ae11997019c665480d94d6203426c421384e6084c6654dcf8f9e13ec6b887d29b9b2aec65c4dcb8fa635c43e74dc9801e11245344af38f9e1f6400d87c70f4a2bcc3ca4dc792da1e6c2694dc59202236c49e891f1b8a2312579c46315e50d6620f835907090ece25183b309410e362b0838c9b8b0e6c6064dc391120a9a6bfc94d128a240c490893f19720e6c40acabb12ad008601088148a6336ec3ea438d871a) (ReplayFast.packedGroup 6 0x277439987b713de281c38c860302760bfc33b841b0bae16cc17082e50ca604dc0aa8ada8277277449281bd037223d443f884511660c6417f86770836175c60080cf02b20aa44ac82ad05761abc465813b0272298a600c39b092a3114596847102ba2b52193c9430b36241c2ce88e111ea21fc42288b30a720ab415d85410a86196c46587cf0fca1fa417f809d01ca1edc3618b5d1ada106c2eb83270c0630041a0817502f61b32600c31d119f256427986ae864f15d42b981b907320e541558ad5063216fa168c55f0b3a0b444a0894b128e14e41568de71ca50b462af859b0b3a0b4448188f1127e251430088dd115620f429c82ad05763384463809d15ba0bfc18f8801100e2ae43618e0f05a60d041cc839502ea2b52168c6590b3616743f287dd0f6e26ec16888d911b6233c30089570d0e1c641c784fb1c92234a168c59b1cb21fa436187dd13761f7c4ee859d05a224f419385398a82150c2b18e3b052d0c9e15682bb1bda230c56e82ff00ee0d040bd86bd13f6373a168ce590fba26ec3f287b70fbe0b44193891f0a0e14e2193c83910e6229c3f486c30fba26ec2a085430f8e039464d82ad05762a5c6f288c516ba0cfc1a0817b083633fa168c9dd099218044ab82d319721a1c01b838f08760c9c27d8e4905a219dc20d85d718021c6424783a11042223c3eb828915a9300644b88291be10b4621d80370c021efc16782d10fae16f45d4848f06a60fd444b8739180139663ee89bb0fca1edc47188ed11de18044ab87190d0e0e3c4738e5789f639222b4c56903dd39563ee89bb15b9394e4d68cb88b8b171417a4e518f7e16da2afc55f06e9392e09084d489a332242cd851f0a4a148c27d85630a8615047278e4b09a20bdc11082690556033c6d986590fba27bc7168e2b1c6b2cb45d8890e89a304a4268803d1c69392e0318c59061204a46bd4e2b920a388e27688f69b9337244b64dd39c96257267dc52312e53326482839b12452f9e1968cfa86eb22841ba49f5937627d46ba8cb91ba52bce26a84d302420ffc0344ae787da134a1bac53f06e928360078be68ff70d74254402d80262f14016437586ea166c483859d11c225344a48943108a22cc50684fb1b0a1fec4928e1907362cb432c87dd13de31046138a730c0611c456a814f01a6056446582b113fe0aec17c8c6a8ff714742908d43065615042a187cf02522d146644375941a13ec2cd81ef06ea1fec72784fb15e520462eb88108ff724fc48189451242180457387188a7319643f287dd0f6e26ec4f786870d1628fc30088a71072240448f88db184e0e6c5968e2b14e50dd6506859b0b3a07bc711837519c204a406187fa86eb2e2c23c84fb0aa219643f287dd0fce1db44dd8a070f461a1c3458b7304c23944303860110de20d44a088d911fe230c27882b500820dd424480af0a7203ea728c489018615042a187c69c47283427d8db315e7388c32c4a0d95e6166c0f78a0d1c9f120c24480c9098938ae0ac84711c55393630686d6941b166c2a08543141a39264e58e489c97100c0404e478806004a579cd850b36391c4b685410a862bcc283801a9c8f166c269835d1c8d392670f84a89c8f12a425080df098d391617982f504d608826e7c1511b9d28361ae8a0d007d387e2a085430075383e49f8957128926fe32c8601137d380e5e484a8894f00fc01d84a695df1c641cd8aee9ba312ec5254dc5895a37426d7c5cf17a936964dd89ef19ea241c4928943178629ca5fdc28117f536365298cf59c3e1a1a671c713037d2fee0e3827497b3361c5764b03920215dc488893d123e2bd62318a7283df0d6c0f74861888a114432646958d462c82334c4d115e915ae29281291922372226bc8d90c02236a227c46316f50e264a2894b1c8624da121c4d309aa107c0908068843f1efc2dc4215843a0bda0f7c38903de158410a83dd090219a41c3829700ce066c2d381b6842b0e2424280c303de158412185a5185a37a410a851d09ad08560f783890ac2292c12184850b4a30b4061886113d502664538873120224f441c88c511b602646e241ef843e0e24121836303de0f742408215185a29a4227854900762c0a227c5ad089e068c0d587d30d8a1e42227cca10b5908562b581f787060e320f7c21f11420e241218363090a032c06181ef0b1208546168c0b0b22380c2a48ce300fe07da10ac36306fa31c403482f105e6085410b8211024e1f4c0fbc7d501021a520f7c389090a030c065821f1142090c1b1856117b2107c1be84d30b5a07bc3e987910faa19643ef8a0b10b21f1c6c6803d089e185467a41ef843e0e241b182431142292c24280cb018615845ec841f09a60df402585ad1816108c0d58a6b12ba1474228886103de0a4c0fb8ace83df16b41478acf03de0aa25eccc7100d20bc410a82170fa636943c84a6b8356004410c81c105020bc414781f8871315841c485a50ac20e242c78561043e22846d78389048629ac53483630b5214c42a68e0f17b2134c60584fb0a3a004410c82f105f236246fa8e2117f6390e42c86fb15512fee4a588df128218045fd4df5926e235c6c38bfa97b32284534838b0a62019c2a688a117b237d42694e0f8ac2090c10f8a6b114229a4298854d12ba383c6ef4e419b1e24e271acc3105560aec4304e318cb225126d2c7c71b4a1f52717c8910d99)) (q (ReplayFast.packedGroup 6 0x1af42ab405f9a22085c187854b00be15343c041a786320c7c5a988cc80870ac432d80431126179433984fb0b5e0efc60d81a70eb2075a60dc319063e23945a9cb531a211d66207874f80121a020ebc50d0fca1edc6438ba70a1625643a787590fbe282c51587e90d86177c35785550aae05f41b8834b0ae615e434281d70689010e3f486c30bca010c04780910fc20d1a021c3bf18361f7c50587db0fca1edc5d38a2b0fd21b0c4f480430d791b1e6c186c71b2b234427688de8d8f196419380b30d8e16b26bdc0cf01e9306e3f287b7190e2e9c3ef8a0b14561cfe285873e8d8f1f943db8ba70fbe282c51587e90d861f744dd89e9077e306c45786c71229306e60d87df14162ffc5d787e50f6e321c5d38a2b1963142c28688ce990f06f43068574967f0c646f38c7105e22cfc1798217036e2b7c14c41a78fd21b0c3ef8a0b034d0dbe48a836f18fb106c2aa4c01842e01a200dc54d0a96006a5dbc7e90d860c1463e4baf9416176420c8554974f00dc01a8578864f13ec05980590b5a35dc2a6854b0f22039419389ca970f15343c84ae786421a221a9c4010851016605985ad00b224d446d83531c621f744dd8ae71a0618e443488a111dd2b9e3ee89bb128e24f4343860d147e20e443988a7077e1f7c3f38a0b0f462ffc27984f1157b016c357877f12b211640a8853a94ab0d8c55e81ee914b1abc39e8baf12b11ea611e88a48ec713dc658435380b2236c49e80b3126a20e443988a70b5a0efc32c87e50fba1fa44f489bb06a625a43618507123e1d8c36389108ec7340c610863903dd1b1e158850d0a16010c344860d176a069e35e87da80870ac4286850b06421cfc36d87db034e08c411b86c703c61f8c02143538cb21f7c3ee89bb128e236c1a984fb0a0e247c2558d9509050d4e3f287b71122282c5ff84fb107221cc45389110f520d4c15682b5118a29544fd8763179e247a52ac83910e6229c18c8685171215cc48f843b0ec7146c4ac84f70d5d0d4e50589110f521f943db889117fe0d4c3b147a986de17642aa476393f613dc41c8873114e321a1a9c911107221cc45386851801016605985ad00b22364499835314aa1d8c4a087071ae11d8e41a886f1146282c4ee879910b22aa40d38419027a294c04a4353926620d443788a3099219643ef87dd14160d4c4dd89410e0e1a244fd860915ce243c286876312b206942ab85d3173d1d8e49986590fbe1f744dd8707121e1a243048a0b09f61d8c54085570f52068c23487d7051223b41868e4b1af52b9e681863903de30846ba47a993f620d443788a30aaa0d9c3d447638d1218244fd883510de228c2e9873f8a1a2ed2383c3191bda27cc0908437907622821a9c5cf106a228c50589dd0f7e1e6442c8aa90466069420c813d0da6016c390877906a626042dd860905fe083a1a9c4371905016605985ad077e1804573805906a62bb2247c6870ffe1efc4ee88010f561e6442c8aa913021064119813d086a2e1c6414353910e214c1a982b3116e19643f287b705a606e4519850711a50d4e300865b0f621f7c3f287dd0f6e26ec4ab8cb908760c840ae80750db61c543b181bf06a606443eb43078fbe1f943ee8a0b13ba1edc4dd879910b22aa44ab8891197208cc20c813d189501661df82b100b10b3e50589dd0b3d016630084c90cb61ec44de87df0fca1f743f387e913d21edc4dd8a070d86255c167867300b20144027808f00a602340488bbb068e2b740d182f9060e222c64c82930e7e02bc15d80fb176d016665c815d08761efc0dd81bd006a180456386db0e3e1d8c56e835300b21f5a167c65b0fba26ec65c87e50f6e255c3ef86010f6206ec0de89bd09f6132416787c3115d0b3e0ae843b0f7e277401a8ac70db61c7c3b183530fae0b3c02cc70700b2083c5d343538876123c1a983a4859f0b341678aa91bcd1c1e39c871f0e0d2b9e30080b30992227c46b8ae71bea0ac432d87df0fca1f743df87b71376255c6b68cb908760c645638def0e72327410285bd17520d441fa4ae78166235c30085ad1c820ac432d89bd0fca1edc5738d769b9f13b449c47078e0e000c1fa85b70b7a174c12d4cff963a1d7e3af837095cf26f45738572989f18043d987ff12ae1a1c573c38f09f62b9a600c65b0fba26ec3f287b7137a15cc344843b02ba2ed2573c4ab09411f0e3df8ae713010e4e627857480bb01746d688b086eb0ac415988b6827723b430088ee81670dd44a6813b0a7e250c2ce88e10562166c48386610fd21b0c3f38a070fca1edc3b685ef0ad225246b686810012103c29c82f910fe211445982bb051e232c244804102fe1f8c48b8cd301660d0407c827b0725157e3e1880286eb14fc600813b0bde0dd42cd859d107a21dc455893f11e2237448189451afe0c7c3008cb910022014403871715721e8c3618e0f05a630bc1ca81b90a72157c5198ce1055a13ec463809d00822a3c0bf86b11a7e0bf460486ce980304ec2f783750b36300432c87dd137633d427d8cff1aea37e43008e5499ff3924622c35d09a5300672c865895b7036401d455f933639221ebc4a9064f0f5c251413b8a7e04ea168c0cb0911055615a804101a6197c3ee87e713de281c24b815301f104ee2af859b0b3a0b44459884510fe250c4a688f5129e25244708907064e386449281bd0cb21f7c3f287dd0fce) (ReplayFast.packedGroup 6 0x26ec16989571972097421d8ac7072a057436d87390e262a1c0c781be860f0c1c09a801b116a196252dc3091ba922d63ef8a0b14aa16a456787df13ba282c52d87991552068c45a4a5b8fbe27744778a5b1797176c18086768ca306e43284acf8fbe13ec5c38acf09aa25b42698af30242049c3e3806907fa004414081c103561224064804b0ca12b3e3ef8acf170f277450584fb0b9e1f0c2ae86010c0e228c4378ca511fd2b3e1128a5b8fba26ec3f287b70fbe229c4398839127a2ebc5e746d186121b1e0d888b0860f02cc1838e408813296c5674307826a006c2d486590fbe1f943ee830714161edc4dd884110f622bc4a08947120a245456782d312ae32e4355836d153e174c204430789da243c4888893104a0c1a204c25d0312312c5638bcb1bfd0c3e0408408826b13ec00d85a901661b1c4b081350da2390209ac6c712c2173418784fb0166006c2d481d5026a1b4626a84d3028230b42444135826619643ef8a0b0aba1f744dd87e50f6e277409a8bfd0cee0c04285850d09da13c4487885f112638ba363c4fb01661b1c2a586d109aa134c2008069023e2e1a368c6c703de0c3c27d801b0b5207546278be9026b245448289410d5619643ef8a0b159e08d43f287b70e660db447988af10f621042d784c90a16143409a84eb1bfe2e6a09ac65308d231cc0c4818b0aea1a1430682e905c21b4409a8bd6989f1354269840115be12225f4c65909da243c42f8893104a2fa25fec81d10ae222c5f488ec8d8f13ec18786c7170707bc3ac46c780c60c3c27d801b0b521b1c6bc84d509a62f243fd46c780c2006c14180670b522e0c26a84d3024a101463686c6970715346dd4b3f92722b3e4828a7912290c3e27d80b30a960c3c4b68b86861f13ec2a58acf12da0c3a567c54d09f63444112854b12da00bc3a187550faa142c28686590fbe1f943ee8baf0f6e26ec2798e2e8d8f118456745c598aa01a2021c3090506010a127c03d138d010e10b81b1049d006e00d8639008617d4004867e8087010c4a580b3126e16b459f8043003602cc2d68961157a36ca0decc710b89006e02188dd127e02cc2d681ef00361b1c4a2860117fa23c45c18687100e1b0c0de868109060be425c88c7055e2a3a0dec945127e180434388011572383c3d588dd1a0e06ec0de88f1126e0efc4898a9f1226180434388050f4620043c28803115621dc41e86d509de29fc35b86cf173a1ba45bd82890d620d9c1cf847f156602d25c1cb8311e2237449b8913127e251430088ab10ee20f456e88011006201c3d58ab90daa1b0c54f8e0f05a635b421d81b91c2a14345198959118e1abc15782fd151d2ff6450801a8d8f02cc2d686c70037010c05989370b5a252c00d8b3f967e36ca5c1cc211c292cfe264876309f6251449f86010f86313c6b94763927e251430088ab107a123c3438abb1c1d1bee2a6854b0fa5129e19087628037010c4a580b303de24dc46e85ad0df6297c463801b11e2129c6d44ab380b61abc3bf895908b22aca40ccb7f10d1129e27d8e150956152c24380c30a9a129a00dcc1b034e0c6400d868b1002201440387ab0f1a1e8c3618bff14be231c23c88ab107a0efc157817f06820c146108921181219d402d8cff0aa91bee0218db280bf0cb41958a0c80b32ffc37d8826808702cc2d6805900862cfc05985ad00b2010c60d874f0166206402c804303de16b452f86590fd21b0c3ee89bb11ae230415a893918362ff447581a70632017c3454819816616b402c8043183620645a9c5e50e9d206605985ad00b2010c40c8b3f92c22af616880cb1b2520665a980b30b5a01640218c1b103223640f78a5f11860ad432d87dd13761a2c18c81a71bd9206602c804303de2d4c05985ad1836206245bc2d100d120661df8b3f1032214c44388df157a297c45b48cf8646209c4674b3f877e297c32c87df0fca1f7450587b7137628ac5d3868b06322cfc0d38b83111622e455ec65905661f7c3ee87e7137a13cc27889dd13761e8c305860d104e2af25a9c0b30b5a01640218b531837179c2008c0188be0df42144b5380b2010c27d8b530bd2135456f8a5b14aa12225f4c7df0fca1f744ee8baf0f6e26ec4138bcf912232c25a9c1ef00b2010c02f84fb0eb129b6047809106891d6626a806114ca12241ed8d8a80bf07bc05985ad00b2010c00dc4fb12da3084283801a8087016405985ad0086017c46c87590bce100422f81ef08511d6632c8b830fba23b44dd868b0632069e63881a680bf02cc02c85ad0eb2017a3c0c00f17d11d662f286c783de1b1a39fc42f0ae51b1e2f2874f08020c9e22f842880bf02cc7208d95008602cc02c85ad0cb21f7c3f287dd0fce282c4ee87b713761e8c5158ba7190e2dcc02f8915104e2ebc51f868b0646233a02fc6a70cb20ac44de805f0bfe019c2f3840108be35f432682630b95017e3ef8a0b0fba26ec345805f17fe2cfa0d3c2f305e20484600405f8fca1edc6438ba70fbe282c51587dd137628fc3458b3f175e1d8a021c0b300b216b419386c70086236432c82b10fba1fa44dd86c310de228c27d85af034e017a187c54d0f29069e18c8b531bd9017e2868a6d04f214dc1a2404389f6010c40c8853110e2344283865911a61f744dd805f119a069c56e860d061e0acc5e788b6861f19643f486c30fbe282c39f822d03af))) (q (q (ReplayFast.packedGroup 6 0x12245998c21090602bc17c89250972232c0bf882b0fc6302429d80fb01ea056412b81db03b215642ba8b1d08662e341b841bd8166006c49d8943129a238415883070b5a196c3ef8a0b14aa245c21d88f5037a2ccc4a482f900122a7c1aa85f508be0fb4214443b88760c1e00d80b312760e7c183894d0cb21f7c5058a55091d1c263268bf50b95123e2d48d851c9e13ec483894d0cb21f9c3d18d85140e2e2c46582b302fe14ec2448a65015e03ec1e18d890a96123a183c0b30b5a0efc00d88e1129e0e7c27d893b1286253442288b3060e19643d087df0fca282c3db8a5517fe30ac3838a5f11951c1e0bf84f109e614ec357877d08b210cc39f46e18972292a194cb9d0652259235ac38f0af10e7e35a86e10e0e002418a85f503de0e7c26a8489179236d41478ca905490e7e37086b50012006c059893b12861c1c2fa81ef0cf6190421483ed062a103c0de894911ea0be44a6891706aa241c1ae836d1322380c26a4355922e19643f486c30fca1edc3ef89c3127621fc42288b30b52238415886d51ada13bc5cf8a7f0d9e1b9c3848d81034a2e7423f87d7051200a405a835502fe0e7c1a0831d12b11c261b3847b0fae0a2414389648e0f1ad418686e196661ad2368c1b90f611ad618387f50036253c05986b511ea01dc2e688651706006c6c2400180020a1c0c581568d6b006c35a80b300360c1c3fa894f10ca19dc09e830312920b343e0893b1286253442288b309a60fb44c085bb155e13c4302818b18211ad64b68061091f15343e74307803629444a6426b84d60bca0c4c67f012b2db433d883b160a050c6b3401b8166006c2d48095091e0c1c49f8903128a18040c486b509f62d0c683880115721c64490852108761b440f78d690c722a0440f867e8da306e4241849b138d1ad604a8189091e0c1c00d85a9016613542698979185a0d7431c8489028222847018d7e8313123c1838945127e180400d85a9120602cc49b8877107a0754264891306da1b4427d8b431a0e306440087ff0f562ae43df8a9f130e155470781890ba60e5435a86e111e11ad6455883d059a13bc53f871d0ee61ad2368c0b3003616a42478307120624dc489836d128a24fc43b883d03aa1f2447886d110021ffc3d58ab9130e155470782d30312174c1ca86e1835231cc3848bd30fad1b4665f88f0860f123c04a8307087613ec6c6443b8ec62c42183c48f003616a40598307087624d449986590fba26ec6f78cb888770b3432c893511fa361c499889f09921f7c3f287dd0f7e1edc4dd82d312ae2d0c65c825d08760e54563871f0e72134c54383ed04b608ac2db43078166006c2d48095091e1f2418386d109aa37ac26984890cb20d740a087dd179226ec67a84a91ae91b46476893d11fe243c32c87df0fba282c39989bb14f22ee42e687070d021a2417c86e0860f123c3e480b3003616a404a81d50992205418386010da213546f589790912196431c81411b6a1f943ee87e90d022f2465487b713761b0c17c8ba705a62d0c0dc88b50552023c04882ad068d1b4626486590c021f943ee876d0f6e26ec5d386d116850c1e40a848f0f9202cc00d85a9012a0c1c26a8deb09a6122432c835d028236d43ee8bc91376273c6fc4815803616a424789010f9238944df47d38b9a2282183c673114e20e448886ab0cb21f7c50583068f9302544bc87638c722282368c8b511260db45ed430794f208d418346b584b62a1a247c095037b17940f7874f080210a4320867a826b141c47c40958166132409a81bd012a24dc3b1894a85df208444789010c021a1c2478814812b06f409a801b0b5202cc5ec82ef0f92228c437883511fe24f432c87df0fba282c4ee89bb09e61ad436880948f930bbc52986870d1628fc300860d114e21cc41c86590fbe277412786d18bb62abc119867685df2144576424394aa393a0dec2ef037a23c409a80b3126e090c43488010f56295453286fa8ca30c6415442ef826a02cc17786590fba26ec34581bd1bdd0bbe52981350486006c32c87df14161a2c18c8a550912152c6f9424f986a0c8c36b41bd8486006c2d480b3179e06f420082ef1c9e153453484830a96126c12743c98126023444b839b07910bbe0f78c2d18ba25820dec043034e171403482ef05a206f40f74243848636ca09cc1391aa9177e5e58df08813294c43442438166006c2d48243120a245449c84090d5608d445788410b5e0c1e27585df0f9213bc36942438166363c6c181350486306432c87df0fca1f743f38a0b13ba2ebc4dd87a30d161edc343826116e628ac5d388ce8487006c2d48e2a826b02cc00d85a9026a24dc18389451036244c49f86011296173c1218c2311e1090e49f86011296240c27d8b870f661ffc38c868912420c644b686d109aa2bcc12184d30912049c3e98b8b15be012c1fe8a6a860f2b3c27d801b0b5202cc18384d31bd2100445b4307826a006c27d8acf179e23c44a5893f0b5208942f48283036207bc70a8b8b009613c4279850d0a1622ac43b883d060e29fc40086d7157218343288574979f010c6884acf826a36ca021c5e900850c1e285850d09e637c453f8e4d0d1104d6059801b0b5207542648135060e227c43589331b0e23f45678934860f04d400d85a903aa1324183887b115e25044a3890510a22b3e32c88b58fbe1f943ee87bf0f6e) (ReplayFast.packedGroup 6 0x1c360e089450c722e0a1e4c5a91c9d090e45182258792223a0e0c01b0382090c11285230c67149423ec32f1a32336a1b7c01100261e42185c51f061611f2112c01b043a090a0e0c243059a070400d84c90d4218cc27d85230a4a147c34982110cb21f7c3f287dd0fce1fa450589dd0f7e1edc4f787a30d862dcc11285a91c421c34420887b128224e448a892306de237c277846317620ac46b6899f0e9a1abc71388a48e9b174c3ed470d9c8210e642c8aa90b9e1e64012841905f204f411982f114fe08143b985b9087216ea112c6590fba27bc3f287b70fbe277450585ad16061d34112870d1c591d363ac88fc844b2aa417c887505e5084600d86930a3e1494291863903de19046ef83610026393c214822518e208441784633803618cc68e824287af0cd44b7430b86160f5c67d8c890c4636c2121c01b0e9a090a3acc933121a2bd448d474d8db23404599473f91da239c4718d9714e511f628f830b19f6322431184bf00590f7667d874c8487070423e801b048619643ef87e50fba282c4ee87b713de1724420887b115e250449c88f3128e24541ee8e2d0e1a118c2d4899f11be35b436a8cfb176a053458d8af687bb147c1858c8919f6188c25f8af6848711f40e0801b0e7e0f7449c86590fbe282c52a824319f6297c540874d0a4a210c6ad8af68e9b1a5c64487078c460cdc57b424387ba24e400d847d0e7e19643ef8a0b04850f7632c874d0b520efc1ee84fb03821f7c3f287e7141627743db87a30dc21c1a3a6c01b08fa1cfc32c87df1416277472781ef14aa173403b88ea87bb006c0e0874d0b8a0f746ac474d89a630b42e2473f8a3e0c2c67d8c890c4612fc4bf84ab005912fe28f816b02ce12fc26d447d8382006c350847d09f6147c39f86590fbe1f943ee87e7141627743db89ef0f4617247168b73108221ec4a0893911e6251c48a846306de13bc386872f092216a414382890742237c35886d50d9d1cfe00d847d0d26149429181c10c7207bc384c4891bbe0d84702470796e61c24418893311d624d446080770bae1c1a384cb730e7e215449e883911b61c24462473f903a23b446688b90e132ffc383447d8382006c35087090cb21f7c3f287dd0fce1fa450589dd0f6e27bc3d186c30b92210443d88af128224e44798947122a2a7c23e8e2d08c6267c64483190e1a0efc2d488df056235b436a8c7f176a1abc28481790efa3302386c941122a118c4cf8939153e22bc43d8841120a2cfc6fd839b0e320db42e985090af2097c6ff86cc88fb070400d86a10e1219643ef89dd0b92282c49c89150fce281c26a84d3191212fc0b380cf015636d440f870d0b52237c06f829f0562232414d817f034603d423e85588e1b245449c85ad120a0d744c384a10346131c162829a8e13006c31c81ef0b8918ee05380e88bcf010413e45c99c2e363c03b85cf1bb9171626a84891b6a059c64444bf87ae1fea247c54d00fd10ce21984d488770cd456944339b6a12221f1c32f15a50ef630a8696873f250457a891486a724e44c389148613006c10ec32f191107663348c88838307640e0896105a22af42b241c183b207bc10e82d10b5207bc00d830900ce10041a981c0861301a40218e4f0a3e1d6210ec1d90b5a306c10e8225957a01a210ec01b03b216b40f786590fce1e8c3f287b7183608942a6821d14be0efc183848914ca1d6470284fb080e2dcc3ce87d50e861c1c3ca421d865e069a0ecc01b060e18540ec8639061619643ee89ef0fbe277450585e70bd225842e683090b5212fc10e8e2b167e19dc17c854d077a0c2c716869709f6149471a80cf073e060c0a5811f0a9614c21cfc2c5073e041a1dec0bf1c0a101c298439f83ea0a6a10ec5a90c2a04840d385c519220874199830b0d2e33ec27d8dd9001e34d456287d915ea1e92184c01b060e18540ec86390bce258431d85ad06121a6467d8d9c871701dc70b430986160c2402484c30a960e2c1f1895f07790c262a583088617147c34b4309818a14c408f8a7083b30c242a581ef00360c1c30a854d12be07642d48531023e135426c85250b92003c14087090d2634a20ecc01b0b5a0c2c02481d88617018c0db80c519950c2600d8307061215342a5839f12be14c41858c890a4a34a4007439f8b5a012400d86150a9a0c1c0f7854b12be07660ec830b861614c419a800e83b3006c6448699167221c432081d88617149463043098612006c183830b073e01a418b84011c0a36da1cfc3070a9a06c4162854b052e02ec298430b8a9a0c2a1aac52509a90c2e00d83070a9614c405d82bb0ff90c2600d830906160484511430980360d4c10b830918a50d4e0f7861500d210041a98dd70c821a62183c6a116d9095e1998da70026003c3ec40db81b600ea0ecc4c307c507067028488837b1d3465c40b3972628cc5c4851d0a42285204ac145028e0a5200dc30701662ccc04a863903de122432181bd0b520e7c00d843b052229943a78e4f01920a3c702851d0a42012c0fc83ff1a86070401e40b38166006c49d81bd0b52241c4a68917060e19643ef8a0b14f213ac3558235108a22cc27786cf0e1a29fc37f873303aa132421d81a911ea32b400041bd803602cc4a6839f060e16b41df88e109f624ec4a1887f11660ac432d87df0fca1f743f387e914161edc4f78a070f461b0c52a81bd08f2)) (q (ReplayFast.packedGroup 6 0x141c177862f1b4a1ffc32987ef0e6613cc2788c030ff120860fe87cf15fe1a8c51e84c083fb1f3c0fe82bd102b08fc26a41fd897a07f23fdcb7f1441052e0a58161030508e611c86a30f9e2c4a016c4b1005a059c0b587fb09b508e615e8238901b2394486890905fe141c27984f117aa176c3fc42399b0608e4406423f819a0a5414b8dad047d08e63e78671096a08e2406c4c9101a23cc420887b115e24544a789231af2379c231886910021ffc3c686550e6613ac55a8491050e0a2427780cf07420e8c4f5898f0d661ac413787050d9e0ce405082fb029a0b9410386da901b1f3c2648e171c5a363c27684f309e2245c28382ff17aa176c33887f9904a224c02d877f0da61cac53f86ff122e38b42838869100e1b0c40287a30ffe1ccc400878d063e1fe41df84bd0d1e22ec0ea817f0a760d0c22c807304f91fe67168e2b1c1a0e6c3298c0f092d08e626a80cd052e0a5471981b104710336054814101991a3e48a891711a2242434788ba8fab039464d47cf803602643e4c6a512f11f064888bcd123d1e763528d028f2b36843fe476386da241a2b4c9eb019e15a21b7c00f06dd1c1e0d18a988df702bc719468f8a0e36a2337c1970079177e2cc85de8c5f0e6c4fe40998036166404c85df8b4e0f2615e854d1c66326c2a58da08133006c2d385990b4a0f2404c86630c7207bc2ef88ed11b224cc4a1893d11fe25042e782ff00ee390c3fc836d0d86243c61b89531185177e00d80990cc60f242d285df11e6253c4a3890510a22b744008ab912ae1c641c784a11245177e04c863903de006c33184830c5d0bbe6fc86011b3d02661e4801b0b321bec04c88ed1266250c49e89410b9e0bbc6ba8dae85df12b433782ad148a31e446140998df60f2400d85a50132253c48288510ec635e4491871915de1edc067880314861a3a04cc6fb0792006c2cc85a70b4a1c1c04c894905de23d44708b75057a232c16787470f663664157879117e50bbe6228d0e8133006c2d285990b4e0f2437d870709921d8c177879511de247c2838c191ba2247c283839b11b6229c4398839118a026462f836b0f4e1fbc5ff85df09e6288453f88010f1a2ae424b8c8701a61b5a3cac4c9003616942cc83c90df61c1c3b182ef0b9e1804611879485df04d4177479591ce1a7e34f87188f2306e418c8c4c8ec712b4509470986c611d2383c93b126a284c2568d7714ae2aec5a146fb9b06006c2cc83c90b4e16946c285c50c5e251c48289391bce214465c82bd10021eac55c89870e3238b40d18bc7145118be00d8599079213b42e2c91511ca2444486891707ba173c611456998ca06e41514563988a128229cc9250c02247a268c9010c02241a25fcd8712750f764888601122d0f2600d86a30d361a5c31781ef03b2006c35186970c461a6c67d83dd066e36746a8800f1b750e7e5d6892086d305fc46243098366328211fc249028601a2111c41918f908762e384a884231c1c34d41c185fe23aa0cac16102d6042200dc1c1032a0e7c00d821d032b070400d83690382084449f801b06122c3c31181950e121a620cac94b1c161a4c321859b1206147c490839b161e188c27d88f1099214fc4a28223037215e43d987b90f761edc399873114e6309c278865308e20bfc4558877107a1fdc27985d714fe1bfc4b2820d00020652111c2750a86158c6708223018608fa184c21100360c244ba83c8861308441848db283131a840c443c98792322419b8a0c87930cd46444309803607042b485c4842307041088309073f006c29285230a7e0e7c23e801a873f006c1b485690d261342184c3090423070400d8369003608440e0859b0a3e149429184fb0ad20ecc32c87dd13de1f943db8e2b1c5a38d4067839f066a35446ce8dbc8767147c727439f9c5a38ac15581b9144e360a013c7e50fba1edc4f78579004e125a108c1c1003608441b4c5ef0db1084600d8211191104fe0af813f1bc508e60a1831684230c640e0859b0b3a006c10886590fca1f743f4876d0f6e27bc3618e2b0a7e0f24420887b115e25044798947122a237c1588d6d066e0cd457b842b076638b41cf839b18fe14241b489590d5e09ec10486bd045a0bec11c43c980360cd4108801b038216742cd853f0cb21f7c4ee87e50f6e1ccc1d98e211c2e38b4715831907920be433b84d5021a0b942d9871917310f2619b8563101a13521d9c01b097e00b429c85430576131c1d94211838215a40ecc4d50912059c6da41c180360f2467b81c100360f243b18b0f03b21494291894b1c16084423e41d983b218e459041d98436188c19881d90b9515ae2b586fa8ec7006c10e83c88873282c4ee87bf08710f260e0801b07921d8c644896f161d1d8e0e0801b07921a8438443bd8d420ef21e4c1c11296382c0e0801b07921c246448b0f0e1b188c34c4709866e0cd467d8a0c87931c340e0894b126e23c417f8e4306c616bc00d83c91912148c292870887931c340e0894b126e23c417f8aa90fea1eac3cc81a30ff21b0c721836306321d8c1e485ad11ba297c46382af17e50f261b183c88ec7006c34983190c86252c47884bf1716231c5f982ad055e237419a82970b5236d4061804b09b607e47238d088e1b070400d89450c2a1c341de86990382006c19a8b0e8e1b006c0e089450c7207bc3868b0f0eb315342a58a6500fd) (q (ReplayFast.packedGroup 6 0x3f62e285230a4a186c5808ce70d26122424184c503a203f258bc945126e173c4a54b038392161a580cb1f19cd2bce2a383b88cdb1a8c3364af18c3625f2577c07f14792b3e19a8a2c957b0cd467e4ab389a6391c2a4830e8b8b1a8c2e24a998fc6235a549c3350d3929c62918525002500e60078013007105160c081450909292e16787b28b8b33ec525869b0a4a1712525c3370b8926962b281ee8a6314c452586a313490d560938354949714c4016858d0d461a5467d861b19cd212e2a3807e812b02540c046a58662330a298c02d149615242a28531024e05bc52b45318d4a00b42a485471496212c28e8531001e0cac6ae484b909a37244254a6b83a2161a52ec2691461295e0418a2e94ab101c6054a2f945e0bda2afc5b70abe1a22525c6a512da00b4298c5470a9214c2507c013002208024e0c087010a391c26947d585822cc2366c64f0d99134626888fe8d9b2f1452b464f8582279a297c5410a8601fa25ac5410a860202185c68b141e19da103c2850476091417840b382a20d02016c2070166147c351830b00590f761ee890e86a720e443988a70d990a2e418886b113e1b32100c03f007612a20fec281038e0802059c79d040e0a2c0fe85210a3a13ec15e852f0c9e1f540598a290346295424d86710b4a0d4c67a8d8486a720043ff87ab13ba17241a98e2a816712d405947d5857a16642a186710936326a327c207051607f428e85210ad214be2d389c10936295a135c26b05e90dfe2d28a3885170dfc103852f057a1f54514819b0516150471987a9019a193a319c5410a861f6224ec6771c42173c6c7437f94ba081c31982c10b4e0dfc3388a81093a292c2548889036206ac579803a94970b044f38a4a8c670b04347863294bb081c16089e70a82150c1458813065a372252aca55131d295e4e38a55942a27aa2d0c2c10b41292e28e85210936291c35d449d896212742e3835f0d76070c04049fd833e0aaa1f3c3e706b62bc24f3c32b16d1254e6e689568f3f14ec3cf8b428d1f037c52c4633896a2f1c5c4832b12a514be5e380df05862e2428e8be719350dfe160854b0a9a0a2c409812901ca0cb44f38a15054d0a2e01d803d054d095e2978b42840f081c3ce8e2c840f195c0f2837f040e1e74145890f121a244448a8257122e19e415e82cf0ffd0a2e32b81e50c661e74103837f0cae07941668d8309921a3c27684631082253c6bc887b128e21445bd867910021ffc3c687bf179a12442dc80a30742064c145468f9b9e13b42318841129e35e4457894710a222943438b7b0ba6174440087ff0f1a1efc5e6849109de028c1d086cf14fe1b7c3b98193150d193e14882f4840f15341bf854b0f3a195c0f282070d1e0cac327468f9b920cb407089ea840f1a3c03f807d040d0dfe1bf859911590dfe29f85990cae079415e85430ce215044fe84c106fe06cc0da85670092326c4058e1f1c8a25b46388871148b117c1f2437f98ea17c41bf8b1693fb0af42a18541148a06cc4fe8c9a948b29142f8854319962c5c05d884b1b8d29161648a4398e231d414a81b5018a01a251eca47178a2c02517cc59044118ce19786a319f618cc34d4a2b874215ca4fec0d91c3d2696292880d86661a6a3fcc42f0af5095e34a86a319f6095c4c085250d351fae0bc853a8f1705fc60488ce891f123c0948c90891f152c24742578662095a352c6a516211a3e2a5854d010112f61528b3d05550f7e25e8a04840f2bdc276898083cb079447883df1242253470a893f1226118c18f88690ffe20043c68491179a13bc40386c309920e84399891308c621dc455883d09d61f5c144828712ca1ac453f870305f602841728227040e0d0c0bc8ad687bf07941ef8d631295177e69482a5180e152c3ca43df9c1607960f2890f0f3a37020f2c1e50f3a385a0f2c1e507bd15a629f83c883cb07f42ef879d109a2c9427d89eb019e05b45e2844508a20794491894f1bce297455a41e593d6313415e8e0908c60794715839b0ad1079623180cf0b4a19c425e849311121e2c0cb89dd03a601dc0f289a48bbf07f429285230b8b2644235cbc5148e263a1efc9fd0f3a13242e2890d0a7e166448a82bd0ce21fe43f5868f08d606cc1ef805d162d171648a89170992154440682bd0b8a177c33849fd83fa149429189911301193e69483c8884b193c212864893e313b457b4981801e004c4c04991866a1c36351870c8f4b003c00980110f49260600887d892ff1a8c55b4979848a1932382c70501411f5600a87d492a714846df48f9866a351243ac16f10e9233e5b98ab2803b157400e48b79b46120a45ac091177922961d189f09147008c63948758106357a42cc51f09a521560e88a2e81670aec059482183a22a4a208c41119051cc618e817913fd1c8e0478091068d0fe63988723092214141fc47c98642183434646798a0e2d0a335c67916b200220fec7c903f900b6016866a83fb0af40fe402d8d2e1a6c67d8623005907f63e781fd0ce212d440a446b91ca243c45d891712220f7417f831f15ba05fc0de8807055e1b0c468834303662d32177c1b3116108e6238846a83fb08e441089411246253c48a84631bce18bc0fe89048473360c41081fd047214fc42a88e711ea141c177899d0e7d21563e7823903fa14fc41084c9057a19c427687f99212245c47b82ff063e) (ReplayFast.packedGroup 6 0x25bc0e88acf14f60ab415d880b05e60be409f8dcf005e147c198896f03a229ec1568acf0576202c17982f9027e206c0828e2c827f244c488890d14de2452082c46309f619643ef87dd13ba27bc5d880cf076604a405682f3015e0be4006836d1a4d026e2c881c8807f14bc52e82aa8073165c581402f827e00e430a83db020a257c04d86e1166e2b8400880610b8a28345e2803f136a34d40c48af70eaa00bc3a18a5f056609340bf865d0fbe1fa44ee86c3028a333c03b84f317e613c441181838d5e0c6c5f64145827e00e41c48d10820b00e421d813e80731494291851f09f6171404d8a5f027e18540c48183161e29c46738bc515ee004401c8871049a2cdc06484b9028a0412126c0110072339c159817f0cba1f7c3f387e914161e8c361853b08aa0f9462d836307020dbc2aa85cd0cea220413b8346830704fc313852501361b840c185c50a3e04fc247825109f6297c60d86150b5e06241df84c90d2615343ac836307020ddc03f809d0186151424283d904fe04cc126811f05f2136405685c1019e346c44085df04ee0ab4187883d10ee24dc4a58921118e24fc46e87e30e921d2c3d5878d0f462ffc24b83a30f150c3e32e87df0fca1f9c3f48a0b13ba1ccc3db87a30d862dcc4c18969174e0fe4225830f15322302187ca0700421b1411a85d914fe1b3c37f8773140e00841a3800102fe1ac445e846f061d112e46487e311bd0fe62aa8077127109fe4b0806904fe2202187c3a107f1093608f8bf883b303e4441413f849a171404d8a5f09a6135409f8381161202140ec8e39061e2a043cd881f03360a62187ce3909aa026c37084d31612314440583810a9234cc6758de1053a1ff20ecc24d09a604fc2258d1c827f026c370824d09aa134c5328c2110162b2430d86230c4204fc0ec8ae90a8615042b5830e95d30aac1b0819f0a9d2b261268ac903b21a72564c24d1a392a4e2558ae89517072c67549cb8442314a4ccc6231525093604d89990a46149400789cb0c462e941be8d6914d238fc08f806904fe09344404a5f8b1e006a4e5ca65133314942918189013617144e58363070226644e5809b06ee01fc28f86e11515272e2928523013617141688a5f14e2291c008803f007226a400d83e508be01a457789ca958b06d42b74a5f8912026c52f851f10862b1470281cd06c201fa562c331054a0aac147826905e12a2e42181cd866a07341554a27857e011c0fe424d849a092c5644983951622e24b4ca8b11851fde2b989408bc70cd46a9456b80ca0ffc03e812a869b0d344c1841088671d3c0048cdc87c701241f243b38a8e152403f40fd920a289c491409b81fa026c1ed853f07650f6e03083db09a90ece1d980fd1bd210ca1d9c09b07c603f62e2809b0c2a03f400d83b3161e15ac47881891296147c72783630bc6152c29f87a5985a0e1c2e584231601178e2e685e30fee24dc4b48554876703f404d85c50a3e0624291861500360ecc1b18b1f0a4a13ec5628b3f0cb21f7c3f28b3313ba1db466787a5148e2f1469a8077073617341e2845505561a4c3234b338b8a147c599809a967f24144918af707362cb432c80cf0fca0cd43db82ab167b06e42bc4ac581fa026c2e2851f0a4614945628b339666153403f80c3090a131419a80d915e52cce2a5809a963f1494291848f14790ece2e283b29603098c3254af385760a92577c1b50be615ba559c6211a390e26197838893630a0c0d882028713347462c86230c4204fe0938a3c8203250449187191209026e04d80fd09a613541ae8101027e12a40558165178a34b46e98d1d0866150c616413f8712171404d84d3027e38e46168485098a159c66547c78cea0cfa1c4c09b09a604fc61685431b8d04fe2e28e4e8203026c26980871612020c65a84328137026c0c485250a46147c07e85c5003604fc506894b11e20bfc1c481011ad20dec1c184611566258c08f8cde8713393c1b18388827f03f42e2801b0136062428f89b11c9e38e46b4837b0706121426280eb0a4a148c28f84fb15de2b1469a800f0f4a00445e28ccf00722bdc09f8b2d07361f1c017875502060bfc32c82ad0fba1cc44f78c4114e6180c302847115b12bbe29184611566258c2b6814305312ace311864b04fe01a408f852e9363026c0c485c50a3e13ec07e8e4f06c638e46b4810d090a131455989b11266246c47e893511d60e6c17f86590fbe1f744ee873313de310403b8a730b66194c1734ab3927226c636281a3199504062448483098a02f4670409b8a4a148c04d8ba514d204041bd854315dd040607e851f0a4a148c4e5835b0a9e067c1988c3105560aec421409b8a3e17142448483098a353c080809a879726c41e549cb8a4a148c53880110a9d03f629e80fc8d4b147c04383b713962aca07ec6a501fa186c59c851f09a630b40ec46a581fa147c35248b7866e285207ec5450a7a03f2315c69d066a072c67384470b0d03f631580fd09a630b40ec8c968d23151c2a4807c8c5714f429285230c3618ac6738547077229aa315c1890a46149407e85c50d22003c3158e4e8d23151c348883703dd1a462a4854700fe171407e8691116d18ae0f78d6918d204aa0e4c62b03922bcc2c340fd81fa17144d28e4e81fb03f429e8c2d1bd2148c29285490c36339c2a38a6900fd03f607e86a58d4a347431487411479)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc401640dd81ba00bc489881b003625d406e8157003628346308976824b34e465e40dd81ba006c092812b027e39220a2c5f30c9504fe00d83308257062400d80dd024a2e3c59c814516be07243e7802f010a055c5c88331136a21646a580df053e110409f83e509aa01246da881f025631a432581f305350cc622384d28393021435283fd10b10626092801b15650516092801b12e9049606e815700360624092833715a504fe01784c70ac5049600d815701ba06240a28c6116721a6c19887cf0c62039c4da84a3027e171c1d483cf09aa15bc092866f055504fe06e801b02ae062407389b5071e318459c8331005e04fc2ff8145039226e46e0433181ba006c0ab818918c2325a0c4c00f141d051606e8157003625b43a08a0e827f006c4bb40dd81ba006c5af801b02ae0374017813f15a601846ce83371b7904fe00d83bd01bb00bc6b180dd1b65047e30d8d1c820302ec18440dd827e13b432c801b0992358c017813f028a248c1aa88f301ba188434e8319085602144a3894108c61f3c3ef89c309d613bc0808189023e0d8c23f80af0ace134c665844708820d642618d2a823f12d426a84d3023e0ff44b18ac500d106260c483088203118c3ef87d7050e0a244ee8a0b10f62104457893906de04041fc86c50ba634ea080c7df0f7e0d9c08080070efe0cc2080c367000e1ab43bc89590822082c30285bc81bb358c0ab8af7066e04043c380dd1191040600d81571ac600bc0a2835515ee0cdc34d869d0c6e17fc3e787e50f6e03742618db9128204044cd83e0828b00bc6b18e2d027e13b40a2414f8a921ff20a2c13f1ac60d5429e802f028a055c00d861b0d3a0cdc57b8547071219743f486c30fbe270c50587dd0fca10ac18c894711e621ec42088af08c624e46778289050e13ac27783b311be1b545cf8a7f0d9e0ca437383670aaa11fc2e680b5186609dc13c864b12b211540a743b38d3a0cdc315895c87130acc15888c911be34cc0c1c54915b505164a388f310f6210445784630cb21f7c3f289c30eda163c2c485911c5624e446f86ab0fae13ac1b686d5051237fc23f86cf00521b9c3548041016904fe6b18355005e1324412889310be242448a891111ca051448784f109e6072409f82b3056222ec1c488d0827f0bfc32e8b5d027e175c0c18bbe8393072448a43898366332c05d8632828b00bc48a88e505fe006c30d869d063220ac45d853d028a34cc06c8d2486ab055c00d8d1d0c420d5451e436f8cb21f7c5058a9f0fd21b0c3f287b705621b5463f805b0efe0cc46b68bb486631f744f78509029e2bd422c423d847a088213fc3a304fd053e3f387a30fba27bc2848bb1029e14ea06ec0dd15e50c3e01b80331946218a13fc5051829098e01b80330d96218a126c36d0d5600340d180af19310796481836d126d06266da84d482af006c4cc409b85f61aba00dc5250a46006c01789811ac627c201fc9c70f01009e0198ad8803700bc28f81571c5a00bc28f803f0036123c0f28659005e13ec28f801b091e00fc0f28157004e360c3ef87e50fba1f9c0c48a0b138627a44f787a3006e0e845d880cf039a2dcc4f68335013613bc27680cf0b5e34a429f88df055624e415881b909d6104c5cd801c804f00bc28f801b091e079419a88251126217c484890f122a239417f8659004e1f7c3f283a30742282c4f487b709e613c42a5854d0fb20274694853f11a2243415887310055009e017851f12120cd427d80270cb1055e183801a820b01241f3409b813a152c03f403f8a8a006e291802f0c46006c016870d0d461634137826713ae161c21283d314cd006e28f802f00360f5c716401b8136147c017810503ca00fc00d84fb09920f5c0ab86590fbe1f743f3818913de1e8c6c18bb116e6270c4f684630fae13b405180cf04a223cc143833515ae0a9406982bb1191055e412889310be244448788e5122a04fc32e82b10566234451388ba827f0bfc3ef87dd13ba1ccc4f784f300ee175c2ea8a7f02ae1f5c2488289050e04fa0abc6ff0ca611c411c820d02ad04160178cf71b6600bc67b851f1c5a00bc67b803f077e026c00d84fb0992041432c8331049a118c3ef87e50fba1f9c50589c313d227bc3d189ed182a2ec461d82631c422dcc21c8d8e84c7033c1288947128224e427783a3153e178c15282ab11be0ab415d81b90826233c464424d9126244448a890d0cb210e43ef4105820a14ba09fc3a112c900fe017851f1ac638b4264802f09f6147c04d8d63007e079409f84630cb21f744f78e2b14e6360a09fc82511262424488890f11ca23dc48a82ff165a0e6c32c87df0fba277439989ef188213cc33b8e0d0b66175c32982e70bf630d201fcd63007e206c0178d630a3e38b401f8d630a3e026c27d84630cb21f744f7813e807f0cc40178d630a3e026c27d84c91226224c4848911121e23dc48a8b2d0cb2033c3ef8439007e243209fc4ed1bf5026e29e802f0a3e13ec6b1809b14be15244258105027e206c0e88d1f13520ab41c7865d03131f744f78c151c5904fe472891505fe04fc1568d1e820b188c198812914620bcc1318c7108be192c2108a688137358c01785230a3e13ec04d81050311072632c89df0b9106260a2881b0cb21f744f78e2d1762033c567414592262444472890d11a2245415882ff14dd0416017851f0662) (ReplayFast.packedGroup 6 0x4ea3c5c4ad11ce23d428388ed11c60e6c09d87810a7e23ba3c0cb4310021e3455c8497144a280a3b1c3090c2f150c250c54100f904ee09d801b11d21e7425045fb8f1a2ae424884970af202942fd413b8276239c3ce88f311da23d43aa88eb103a222c42b8617096e238c283839b0d3e306430687590f1a2ae424b8579019e06e44c747598fea209c127c801049d185e3ac879d0ec607543aa813b0f3a374415e8a390132213459286168ec71284474475993a62332250c4e111e504ee3aa84ad13a61d5425688eb0f3a23cc47688f5079223bc09d85cf08ea0d8c2aa89a30f4e26ec1c784a109f62d0a3aac02d11d22394272879d11e519c625d86708e973744016474391c614f4475854511de173c44588570a92151c04e88cd007a23c453b82b106620dac1b28b5d060a00a221fc43f04b21b5a30cc4f709ea29fc25384150d1117265d78e2e82c70afc25981628a53151c2a48da0871719cc1c541fb8ce61722098c50714e9048e30c87a48187048c52b407d818601f208ec11d00f9046608c807c8247048c03e40e581ca01f205cc0b900f902f605e807c817702ec03e4129825201f2054c0a900f9027604e807c802f005c098412d802e04b200ac015025903a600a80e8820304042948527142a07ea080c101116e07ee15288131c3d040608083ad1c9104060438101108e07ec44481b30e1b14f40e941fb8202021442384a31a62326c4bf84c6820310e406f8a33066e0cd46a68d611a62150c0e9810100f906b60d681f903f6168c0254707925e13f449146fb82fe2322352c813113201f2348c463143619720cac46300f506066048cc082130a9c0cf8c9a812b013404a41078192332a063c2a50212041c0ca80c7030119fe52587188bc7006c0bf88e1055e1e744a78949097e00b415e82cf0dea14e426880410df603ea29cc4b714090fde2b8801b097e00b43ce89d3095a12ec25b853907ee25244a782c7059e1ecc2f18d988ca305f429d43f7803600f4268839b0c1a182c300879d097e214431b81d51ba20fdc41386510af2178e0dc8a810bc519463db88031072229c439824f849e28821fbc5070fea1fbc3c68ab91376125c2bc8a21019e0fdc0dc86508cdf12b44e9466d9686255c27d838f1a1d199e27688ba8c6f00f401646338666003a315c79d03e9189e29389728c4b14045a1461f8736318c5394617854a0a8c421801503a517ee0698ad4815b02b403e40e18d3205bc34b403b81c200ea2f9c2c7052917b646d85cf11ad178e6268b23131d144628888688bbf18943138b0b001d1716142864a8b5718840074589818a0aec14a456b8f96178205fc0bf00f9158e22883588abb14043cf41b5836a0a4a06cc507019e29d2053c2b91a6634dc01e8319129a349406c80a711960a5417c882a816f03e407d809f016d14ce30b8619001d14be48b802d16dd14b633384a28a4b0cac64a45238a52003a28fc5ab13a90306060807c80c301844b6807c896b0af464d808302d6074c626448f8a860a5c29e8c9b014e387a192c60d064a1a22125c24b036d112e2ae8830810312a425183b1098d01fe0b78b0c80fb01f4040807f001d046e08d84d88883139448b443b8c3e1874007443985762e22212ccaf133a32ca210c335066e2a2c0074163808e2e4c06f8aad02c62d1a209c68704c21a2a1fbc2c111b50fc619b800e8593109c241403f890612142138ade801f291c0078319178a0aaa007c46b141a00fc3c082b10592350c33087dd1376003a164cd6315ee006c544411588da144408a849106a20fda01fc1d5007d08065728586802717b434040119966144457e400f80260044007868b144213ec1008d3481ff109407f8246812b0b245668b8902c202521f3cd471a650f961f886030b6d0cc632f89710f3108fe44d801b116503fe2308067050902ae1ed801b07b1026e17e809a807b0af429e80ff01562024348803c838b33e4491403d857a14f407f80ab1012163451c84ad10f203a415381cf0a8e00f2055c2bd01fe21e43f9804b0b1a28e42568a9d0cda14f469b81cb1a2a07f44d881c5063205ac2a28d25019e02ac19c82211a7a372417a858716ca0be41c7823f10da0cc4345887c866320043ff878d13ba2aa4198423f924633a44ce849681ff0af454e866d0b1a28e429e81f5047e03fc68a83e50156349207fc1f50a620af451c8e3301fe0a9c4f583e703a20fe60b3833887cf07d429882bd054e27ac0e88b2509a908fe15e8a9d03ea14c4336858d147214f411f83e507f20f9c24d852110aa0a9a1fcc2bd153a07d4298881487cf0af44268b25189a27ac0e78795002e210a1f2cd1509aa136424d844907110f5e2838a21133a30521aacbc300360f5c1aa890887c323ac4798aa911dd0f6e432894e87b3249c49785cf12550f5e1aa8b3487a71204623415f828e057c0c043bd9baa01a21d9c4ad148226120dac1b500d10e661ca839912b507d65f88b8483d7137448a410b8586032425d89510ce207ac0fa82a30216065404a43a98e0e11fa1c4c16d06b10dbe4db865886b314b400d853286ab119423189188663249c655891a83ff06ac0e181fe83e709e418d8c328393068c2ac4189926213844a741578cfe18c4340413f841e16ea095c9170ec624ea01fcbc5148e00fa06ec32f0d3500be17c820d05c1006e00d80dd005e)) (q (ReplayFast.packedGroup 6 0x3a289c0d301a2256a210c4211a6d0b0e1618670893f01f414a446f8a92151c03e814e885f151c2a4807c87d3200413d83b909c62df21d4ca0b13860ea42ac4337857a0cda1edc54b07b50f860d3854d063228dc03043db8a9a0184094852509b22d540078ca90cd10f56256863717e10ee628b86d7082a30fa0d3c1a70a9a100426c854b02510ebe2f788a0875728dc25440e181c22c64007433d926612fc47e884312750cde16787b30ffe0b4c3c88cb881571884319869a80e3282c3848554807719cc0388b170076212c0558847051712dc1bf425f805a2fc201dc67300e22c5c01d881a814b11b428980d3092501c633983ab00e20a2c3ee89bb00f202944e2829d04bd0a2e1ea80ab108e197415986e1101102ae42c867307b602ac58b86590fba26ec145829d86462d42145c0710ce621641ed87dd137601e43f287b70fd6029412fc4f30515093e2bc825f0ae507f615d8c6a815719cc19e80ab109a00ec01684750156213401d802d095a17340f78a38815719cc19e867301560af4038839b0076292400d802d1ba20f6c404878110e6229c49a85db0d3e306430683f7049e17b43b585fb00821aa2055c50709fa02aa0c1c5270a4502ce2eb8b431972312c4ab40718076173a024c46d12a900ee059884d0ce621641ed803b0092205401e8071162d02962ec85d51269012642c80b3109a029401d83bf0b9a1644100854716560ee401e8048816702cc0c181fd10421d5415541fd830602cc0738583055502ce0c183b70ce60c6414e800f066e0f6c0fe858d0b222c5c2f688150166197c13c87e90d861f1a0fec1830ce60edc14e800f066e029401d83bf03fa072c07f803d0d4d07f60c18673076e0a74007833707b6059c0b780e706320a9c15684d507b214040fe429d83060c6405285cd0ce609440e8833504ce0f6c14e80b30eaa1924153852d0d4d02ce33985910166163458b40b38ce6205432f87dd0fd22edc4dd86c313f619d420d80b305150a760c18673066a0f6c0e8831909f6127c15382ad03fb19cc4fc829c8307029401d83bf0ce6080440a81fd063201fc6a384a909f6060c2c3858d162e196c3ee89bb075e0cd419583db10d21d0a1d7c4fb0ce6003c293868b07b5060e2e680a503fa351c25284a900fe19cc0e8857f142a3584222864703061a9a0fec67303fa0a7601e8b1683fb02940fe82018b22072c2c341fd807619cc2f688150cbe1f9c50381fd095228b4432833c83fb033c06f8a8510110296339861b07b600f458b843b014a213407385ff1a66205432f8b410fba0f644dd89cf0d121614546418389da12b442540a5807a19cc30d83db0bfe1e0c58b40498ce62c5c02483db0cba1f744dd88490ce62c5c024865d0fba27bc4dd80870a92151c05285ed03fa0a72052c5470a92187433981cb0b0e113469980cf1c3632cc0c140498ce6205415985491012151c56d8d3280771734423803b0c3a1fd402480a483fb0a14122823b040e0bd418c8129195e0f62052c673075619cc34186a6809300ec423845d075e07f42c78593009213b41f484b7109500ee2a388470b1e029401d843b14d6003a01dc58f0a9219cc0fe8815007a2c5c01d865d0fba26ec10080c3029a2154426867303fa20542f6829d075710bc1ed429d8fbe277420d86750fd21b0c3ee89bb0ce60f84434831f0a322edc19f82790515080618c8337053a08041ed403b8ce600f458b803b10aa21340fe8815054a0c640b7833702ce0f6c66b818389aa0f620bbc43b142a161a052c847071e029401d8855109a19cc0fe88150b2619cc58b865d0fba26ec4f7808907b2006c1ed8a2106322bca052c38f108e2154426867303fa20542f68809007a2c5c32e87dd0fce26ec4f78a070f46022401083d900360f6c283869109e6125c248817716e600cc052846f0bb61764014805b0ebe1b1201dc85500760ebc1d58183101619cc1c484d5067900ee2a4886d0a8e00ea436c58f0a9219cc21d85870a8e074470d800f16aa0cf242ac54910aa269c1eac4ed109507f62e682b90073072c676858f166234540b5800f0876099c0fe803907aa192a432c5210a3a003a2e7c9330b9e24f242cc673085f006c19ec4e107b105de49a85d50bae227c418867309e6016c53f877f02ee11642178431011202aa0bbc89f10d624d4339853b09c205dc1ec801b07b6105419e48558a8e03923aac3b50ea90d4e15f80df1a2901c6283865d08361f9c3d18b730fba26ec34389ef0fca1db4279835300e2181c03d8a11072e20e449a8471092e176c3678bef0dde03b406a43538cba1f744dd841310920a2e14589350bb60d4a145c5d70b9e0a2a1f5c51b07d5213648f85cf1235212e48885cf1219211e48085cf11f92056409881511be0ac458b803d1ba2207e01681f4902b204c2f6881f05622c5c01e8dd1005a205448648438d3e246a40fc5ed1026173c1588b17007a206c6e88910903711e4016881589ca0f62409c8130bda0abc404481391be0abc4644809918a173c46047f58b1e117432347f38fe6059400a47f39c36059409647ef947e182c64947eb8c1626ca28bc51706461a2a2c9c2c30b251f6615e82a3131e05ac66247cb82d603a23cdc54d00f904ee01e813a8f1714343f547558a92039209dc75502761e6c15e859914722c4c351878a8f4b03941d9479b9826) (ReplayFast.packedGroup 6 0xc3a01bc031006e2f420b0c08f0cb221da05ec0bd109d023642f808f10ee098c047887705620232079ca5313a1023604788770cbe03cc43f81a710ae1f9c50387dd13760c7c34584fb00de21bc0ea808d1466037c21c82bb1782073c2548d3102c201341da80bb0205023601880330119069e01887e7140e1f744dd80f310fe00cc0d384390119069e037886f06320cac196800f076e351c1d540f390be006c26e8866812700cc01b84971956141c2f6887e811f01bc01e886e80df2e9c079886b0f721dbc03788630126023c0188037034e147c163885b13b22f4442f41a781262e9c079886b0f66282c047806f10c615c415e8a13034e276425881a310be261c42d40f38f761c6c03788630126023c2b880350062168442980f303be068c0d3cac1057a276451440f3811e024c15689aa81af0acc05ec031006605fc1ef4099857e1a3a047c08f012721dc01a803706dd023e351887f011e21ac01a80370126180443985790f3a21ec43f806f10c615c43db8803017a215c43486bf09f6219c1ea8099147102f603788630a9a152c1f088670a021a2c18c80e513d5024e3ce887b006a00dc2bd87b30f6e200c56e86890d0e04ec18c84fb0a02219c3e181a710e5023e04786a310fd023e03788630ae2023c433802d095a024c3328afa812701bc4318091895a28e2047c501006a341c29f8872811b148c427406f811a219c03784e110f501be037879d10ed01be046886708da01ba046c033006e006c43f808d10ee141c3da408d803621fc01a80370a0e02343c7878d0f6e2004501887310d20f6c09d408d803621fc2838033006e125a037c577187501b62a18541017901ae15c8d330a520a52030c0850a31014e3ce892c803f013c00f8c290089013e02788ab00c2014c44d802d00d6225c079888707f22dcc3d0876b1a1a090a029c05309c222ba035c0f3110e013c45582c1009e22ac079888700d6169c4ed406b80c2013c4558893005a137444d4061809e18ca029c04f0c8d0146244838300120a62027c04f00c20f2c048808f01261f9c3f487a30d8614ec391834505f20c640fe84391126225c26e823e809f03cc4438061011a023c44183f711060184046806b011e013c028888f03c20db4246865f0fce281c07d80f9016e027c66680d680a3220c079888705720184046806f00da01ac029808f009e01441df864903b22b4432f82970fbe1f943f3889714161edc50380fb01f2027c1a541d9910603cc44381cb1a6e34cc0b58ced03b10a5e03080f3011a01b4029808f009e197c3ef87e50fce282c3db8a0701f602dc05786e30dd20a5c3888751034615641b88005074206fc2bc464991060184046808f07961f7c3f287e714161edc50387a301f603e4058834b112e2dcc1fcc4fd047f141c11f434b80d601b4028806f009e014c0798887019e34cc568848d01ae271c37686f103721c2c3a98579074a00141a581a90ab10f2e030865c86db0184046809306da0f2c32f43f7913e0c240578a1883c3220c03080f3110e023404781e11a66033c1efca1701f1078603082430eda265a0ecc06101e6221c046808f001e34a40e38319138e033c5368c8f01f1018603088b300360acc44181d9112e10e45198335116e35844ba8b9503e90766030823f011e024c27e81d880c3023c0498061112e141c0ecc53b14a21e82030c06b00da0144037804f00a603cc44382b3110628cc0e58ad1055a1a3c0e381b908720c64341808f0126293c3db82d3114e19643ee87e713761e8c4e8853b113613ec03083f909a903ce07988ab0cb203cc45582b10fd21b0c3f38a070fca27a4048808d011e07840dc834506320a8c15582bb019e0762079c64907ee03cc15788831ba2224c01684e5113503ce1fb81d501e61c8c53682f905fe0c6444586c1189a065c0e9808704d21462079c0f30e91089600d81f481e71dac38b86f700d601b4028806f009e014c1fb8ad1012202340478bbb03c2068c0dc82bd131e0a5c06780af01e6220c1ef8a33044917ce1bb848287ef00f445585f303460ac41fb46498f3a22ba323c79d115517ce2f98633807a22aa2f9c2b10be602bc046808f0cb21f9c3f48a070d8603ec441878905f21c8a2f9c2b10cba1fa43618c670e4512ee1be848a87ef196c4d78bba878f253c42887f6837730bc0dd8579087a0e9204ac0950b4e28e401e879d078e12dc25d8943129e13844988095058e012c2d3858503fe0fdc1ed854b00fa17cc2448dad13290fde1e384b7120e24ec04a82c708f229844a483f70cfd187643b883d12b517ee1cd87808bdb006c433434f869e1f5a2f1ca33107e2e222e7c1b1052e164e2a5807c8b0b14f43b1802c8a5f04a417a452d8566232a247cdc7174a1362203c2870e5d046e0a4811b080e02b205ec0bd090d02ce2ea80b28783321c30683210781025601e8095057a14e429740958f3a253c04a853d09c224c415e802d091e159c0c4c6170911025601e80950f3a3614470894f0312232c157817f120e0104492894307361384498888513121c641e485e2831337441e34095812a06241e3c79d1b09062647089071196010425683c7094a033c29186f514161e740c4847511520d8c4a78c2d10ba0f6c71f43c791c2241c4658041071e11d41b1803d0766033c1e387710dfa148e0bf82af01f11466178832d0656))) (q (q (ReplayFast.packedGroup 6 0x248c00d805308da1c1c1cc89411bf61e3c3db899101fe17fc38c43998c362bc41ac80fe866f241407089230036014c23687070d46169c2c688df128237ec30f879303721bf415e898f019e0ccc4648beb03e90cce020852281c31a8c07086210c46060c10840e18d46189c07042d181060ccc5174217826a085c3518b648597050c3f94135859604d429781ef807a15a209ac2cb066e006c04a81ef02760c7c17f84fb007a1f3c0168d750586180465c88010ffe2ae44ee8aa91aee0af43f68543026a326c25a8719198a254c6178d6d105202742868398859718dc16086730036169c04a81ef02760c7c27d82cb1a1a012c243854d0a7e152c6f489b105a201f418b8816890f14bc00d8095090e00f46ba44878036025427d860119721ffc3e185851aed07be29882170236168433786630cca18e40f7858d090e04246e8863a8cdf0af429882c30b4219bc0cf80328cdf13ec26a880b0252151c64d45a18a62046c27d85a705961b3426a880b0d76067c4e08128842f085c5894337866e234a297c91f066f141c27e80950036014a10bc52f012a141c5b284fb0b1a16942cc891d0f9e00b448d8217066e247a297c01b09c2014a25ec04103e605b438d4217823634442a685330bd2085c2a585cb0a5e30e44bc406d870201b223ec2bf15b60a9a163c0930e5505b6377816081f3140427d8b6712162e5445f40ab8606208c5ae4053807a24a407c89270f3a24bc02986a3058e2354416847d0b4a23ec055813b14260af40b688bf097a246425681f4897b05fc15782ff09e213cc25e87490f420d041a381f317be0c7413d85c8897b0e6c020817f055e1bdc3b58ab9154a148c5f786a9049e0694018416d8f3a37440fa40ab807a014c35182cd02da02aa23ec8ad00a5114614a82930f520bd403080cd0282005409680ba878b142c28684f109e61722029c0950cae014c49780f9058e00f449483c5079224aa1e2c0f9066e249a163c65700a607d4163810b117d0b1e55b803d058e114407c8927125219bc48c839b08fa32840d1848906c615643d387af131227bc3b78579078a06e429a8a9488fb24a40758d0d00960b1c228866f12321cf4497839b01f2249c41685a70d4607fc04a8b6500fa1a7c60c87d90c1a06e42d08ab90af1114632b88fb160e2cea07cc45101f21a8c04a40f988fa1664161853d08fa22fc2cc817f097a2354157892911aa1a0c32b882d057a28e44ed854319362c1c48c8b65019e01041cd80f907561bca34acd6d016512f63b1847d92161cf4276892e88a3166458940ab82761a54055869682db0cbc34c8451132211f40b6816909791cf632b805286b3021c04183588e47338c0b0471b82fe0abc2918d2f01f51c5e4a088c31b5223621d9c0e51935091e58a8475015e35ec1d940ff8d4625f407f8445048d1c463b9806e8e17032c384c83b0d01171604386210b891bd607b8ba28db706cc64246b79a7e1adc05b46d783563282369c07d0909160e2a4854701ca059c0b482ab0b0612a2367c5f518011ae627d850109a624b22f8c3830be11ade373808e8d67232437d804109c602da1f8c33507e11ac647086bf11991abe1a2822f0795122e25c848a8d5b3274474448f8252123a353c5410a8602ea10ac215001d17c62f8856e8d37211441a860110711a3e0b3814305d6126233fc4450c95046e33f8a55023519fe08d8019024e020c10ac32d145d046e093811b09a905be4a687b11285046e10a816f02da046c60542158e8205bc09382f7018606745ab81271ad212240b6816f051e0aa208dc12705e631642008215023601a2338c5430a7e030a334c34900f917b615382a5037217b2324cadb1935191e2eb85d500dd18ce4908e1509fa006c496461d899e0ed4271808e8c3324a453988fa84070a4414782028bdb0c6466845dd83b201ba2e4c0f700dd013e027861c8a27013c2ee40318062013c28940b3809e02ca1dcc031009e0ee21f4c04f00620fa221fc04f006210fa2d0c04f00621d622bdc04f0062172228fc031009e186204dc04f01350e66018804f073104560278031022912c6018804f18dd129e0278d3a804f013c0134239806208e2239c04f17350ca60188328882b00c445143f98062233a1fbc031009e129a1f0c04f006232c2087c031009e043a1efc031009e10521e5c04f0e790ed601884728757013c0188c5e86df00c445a40298062013c014402b809e00c4015401d809e00c400e436d809e2b1a1a9c04f15ad0d2e0188b9c861f013c5cf42978062013c5da4263809e00c45bb42438062013c5f640078062001a11fc0310d65078601886ac83bf00c435841d9806225920d3c031009e25620b0c031009e1b6a07bc04f00621b5a06bc031009e1ae203ac031009e01d205ec04f0d6d024e02786d280b7013c02d408f809e1b3a046c04f0d5d01be0278a7e806f013c56a403595761c62019c2a70f960a8a018c08f10ee00dc42982b1017a023c43b803710a60ac4019808f10ee00d4018865b0fca27a40ef81a3020d00de037886f1a66023c43b803701ae213a01bc08f10ee037c43186590fba27bc0494033811e21dc037886f006200cc42f808d10a6058442782b30cba1f943ee87e70eda27bc503830f01ee02bc0e583091a6621ac073803710b610ec691416182c20234429885f00de21bc3ee89ef06a6) (ReplayFast.packedGroup 6 0x332228cc990a7a1ea221fc0f906320cc447489f30d5a0c3400f8037045e0ae421f8c990f5214f429f8929168624aa21fc30d019a2eac0428b5701ce10fc254842f0b8d08764dd80f906320cc447489f30d5a0c3400f80370d0613ec5b2822f057211443778c9901962eac21f87f3010a160c10e4451840a1ef44c489bb0f5214f429f86fd125110fe0668a93175508be14a82a5019a05945d540f9803e0a7401b88bf06621a2c344822f01f224ba117c17f00a624b4159801f105a19745df87e906061b0c1a28259078903e60bf8053125a0acc339865d0fd21b0c1a28341087e08bc39d8ab0806f0cc447482bb006e290c2c6856703e900de01b82bb066223a407c830d03fa114207cc03700a624b449386590fbe277450582bb125e07d4064859f0ffa15344954037857603ac00f8053125a159c49786970cba1f943ee87b7137627bc14e81f508f21b8407c868b063210e459880371231159e15d83311a2e23a22acc30d11610cc600f8053125a0cc415882b311aa22fc2ac80530cb224b22acc6830fca1f743db89bb10d213ec5b280df146612a469981b9071e15e449443bd801216241de433b863e0dbc19d8701011a089c5fb41b5857600242c481b48a6f073c3fe89e101750cc6029892d003e0c7c4fc8053125a0cc417e82fb063e1a0c4168b650a1a142c29b865d0fbe1f743f387e9141626ec50386c315ba0d1412c843f034e1b8c393806f061e242c52688bf016e156411189268ab330942f388fa86630c7c4d68bbf10d1047e17f8bbf13f1007e00f89270e7a07d430b873d125e014c496801f124e24c408f8929066215640fa84f109e61fa436187e50eda1a5c4168309091223541c0837b11f6159c45f82bb1a4219222b3c17f17e607cc02080ab063a334c2e445598e7a07d4474801f124e06240fbc6170ace07da238c38303110cde2a1853d0d4e2b6c15d8336803f007c48584ed0e7a24ba1ecc08f09621b9c05a40fb82f21bdc1a0401f80a624b439e892f0d2e196c3ef8a0b01f6032400f82f905320f0e0d18aab0ab1007e07d80c900a624b439e892f0d2e007c32d87df13ba154449886770b9a0f643708489185a18542e587a9020d03ee029892d0e7a24bc34b801f11aa196c3f486c30fce281c3a084790aa224c441688bf02fe02ac07d8b5d0fc613cc27885cd07b209dc04786150dce02dc02088fb08e222042c9848881f71cf44978053125a1a5c32d87e90d8605fc05587e70f46281c3ef8a0b0e8211e441682f9060a13c433a808f155e15543ad81a307860a643348370803f1cf44978053125a0cc43f486c30fce1e8c50381d50e821a5c27984f10cca0d8c1e18489015e032445f817f01f602ac00f466586621f7c50585550bb619921e1c053077e0d8c2448e4f015e0324391807d117e033c1af817f01f612a41e18a3a8ccb20b427984f1011a1ca419887e90d861f7c50581d50d2e15542ac8675034622544a886648e83154439e854d07b224bc34b893106621f7c3f38a0b13ba281c2aa807706c623a42448723019e0cbc4fe473d9ac624c2391c0af01922a9c45f43ab87560fd237ec9310a1624ac3008689175216f44ab857504ba0d441fa873906d90c062eb830116b9198e24181f486631a5c331401582860052168c16905a1047e6b181f50dfa1c8c4748053125a047c6b1892f0d2e19743ef89dd0a7a249c554833105f2068c5ab8cf314451c8e6b187228e571a844f1411f823e23a44e687238a7a24bc493869705fe198c3ef89dd15521bf62a2892a8def05640ae8bb08a3f204428f461981ce12a22f9c30d00d511c62f986d2806f23ec029892d184e20b44948619165a0e6c51f8471019e15e40dc803705520ae446a46ef857627cc0668c988d531464165c2cb05ed17662ec808c8d332794369469780a624b434b82b111a91a5e5f88053125a1d8c49382b3117e03244a881a315561b122bdc7ef0af519be16582f08cdb25dc4ba83f08ccb05fc45f466380a61974496463b9286006c4944639924e006c49d40b588fe37fc05a46378cba1f7403d84f50b91189e30b8050822701d4089461f8af2093c39145a5811a1bb438d45a186ca1552036c4b900d916361c1889c8b0b21844ba45318c4e2c840078183101914be4e6861b13c6080422683f081b7036c254452380ea1caa28ac6bd045a2aba25bc7b30ffe19b225ac99d169d05d60ba832303790ede28b851501ed0eae0ef8776829f15242a380bb029d0dfe47c818281fb0edc6a384a881c31e7406cc0e101b207d2070c63701b3036449180e1095a0dfa070c0d9124612b44e988df1ba22324482804101c213ec6878985019e148c37c876d071e241446f84ad1ba223245cb8c0c81c3374446480d9124612b407089d311be0abc37d803d1282253c1d58b4301fa251a1d5c801048f1bdc12340fd895a00f42a684830a961e9206cc03d12820eac25b80e1129e123466480d9037203f206cc98f189a0c6406c40fd807a25041d584b7120a03844a78507091a364407e861f0f6e11b4401892f14420f6c6f343ab9ba2232407089d311be0abc01e89410df6253c283848d10820dfc4828cc900820eac379876901f62b2c606443188621bd2243c0d70efd0e6629881f4866f0c2464d40e181c2006c19b84b703e90cde57f85a501c103fe0cb81d281c325fc19b890501c2)) (q (ReplayFast.packedGroup 6 0x15342f489610a7e1854007833501ca2fec13a8553017e0a640a180ac815325842a6854b0b8604744bd4097924615dc0444087849e1842031c01b003e13ec0c18b6b1245005604b832f0036005404180630556073413481d105e20bdc2a781430259018e00a8087065e006c354826d0432347403180e509360d6c3314063802a006c043832f0d5209b4085401580360cbc00a8063034202a2074c03b16b9018e51780630cdd005607480148237046c4a040dd805a006c061cb631295005619782ab0036030c0c0819d002a0bdc0b48d1d0c6203720c0c0c3065e0a9400d824105e20a3c6388cd903e9030e19782ab033e074c2bf85470b02030c68e8ce7088a081c325416589c2250204bc097065e0aac0b28b4918a609a4120822104760cbc155870d03e21504338800f0c4219fc68e4165865e025c1558165033a09a41768a2e82cb0cbc17b8143012e0aac00d896301d205940c0870d030600645978197002a32242b780850952128c1e783ba830314c404b814312c60cbc15282ab0036021c041827104ca04b4206828d030219042b0842918e10606325856f0846060423083cd09490606211888108c1059619782ab0a861c34138810b86b23472074c32f05720a9204bc32f0036025c16582f0812f025c197801b00c609b40c04063945e088403187f2812f0cbc00d80a90432025a054cd6f0029025e04b80a91a3a03a407385aa81d3025c00d832f0bce29ec15680e90cba1f744f781c5019e006c655801e81d300b400d8b62815300b400d832f0bce29ec15680cf09f6060c5b1801b003e19743ee89ef16d6071204bc32f0036025c0b28d1d0152005410c819d03060aac53d82bb01d102a619781e7055602a45a28a2e81530cbc0f382ab012e006c085826905e2050c09680a9044a07dc244410b865e079c0b28d1d012e003c22281ed05e2050c29e8963021507b60b28d1d012e003c222832f03ce090429e810a83cf0cbc00d864902ca060668e83590a8203920b2c097065e05940c081e7191a28ba0f3c01b0fe6018c0a18b2918a506061978aeb0555059604b832f0036059400ac2f1002a0bda0b2c09704da16aa04bc32f00360214041809702ca1aa40d08214812f0cbc15581811a3a21d40b48096830300b419782a5055a0aac0dc894b0bfe06040618b2f0f6225020c0c61b010a00641688211065e0a94155808303a618c464482bf03ce01142b7835716c104ee1b1888c823700b42ff894b054a0aac15686d082170a9415581d303e207b432540e184360cac5fd40d98df60602022c02d1296075446482b31246006c00f846d0df61c1c32e87dd0fce138c26f84dd13de281c3d18b27011214ec1c78095128229cc22c877d0efe1b943648045016d025630d8200807b043c048402d807a1e7440f8dd1012a00b43ce89d307aa036204ac02d03de042c08d813b042e0254070879d13a60364260876300762f5210bc97f005901c600d801e805b1e7406c823d007a042c0f7879d01b201c404a82bd0236085c67a87ff10022ae440386c31c5204ec38b8601048e00b42ba82cf03720cf44c78c4d0fb2185c4058d9b15360e246d687ac83df07bc01e828b005907be145862a821700f4085802d0c55042e145879d0236042c02581ef0ec60af42d381ff0a9601f42448a9b1b5a0e1a123c56d01b1042e0f7803d0e96042c315409189be1872038c79d01b2097c0388599012101c63ce80d904be1e7406c8657095a374403888d91186091c1f986a31425091e0bf82af023604ec61b82470e9101c63ce8dd102360af44ec86a3012a01c43a384b70ad238a2038c095023604ec18f80951ba203641e4811b027600ec03888d7118236ac49a423d803615b20ccc39b0969038610b80e0826b066411e411b8b260f6c15e83990a72164c1cc811b13b6269423a411b8b2604d408d85430a7a15040848da1091e12241cc411b8b260e6408d82c10a92151c09482c306562d5423542c39c7a28ba160c1350b260e6408d810905820c64151819f0a9e374466242c18b261e7406c801b067a085c01d809513ea0c2c3d382f90aae068c36041358c9e0c641cc8d0d0582164c2d389db0036025408d86cd0586199468a89f50f4e1aec0cf879d01b204d421584c908f22d5409482eb0a8200ec45881a3069a155c48d89330bf624d21a6c4d111fa24042af834d0ab519964058b548c9f193c16085930732046c3ea8899054a28bc094835f1b8a1d2c4054649945e1fcc03181431395179e0ce82cb1691164e2b680e08b13152c703458385d602b22b6c4e1003d12d625a8cae87a30f4448745678a960eca1ccc79d073113fe0bc8323068111461b18428887f04ec47840518c2e01421f9c09512990fbe1f983ef0bb90b5e3f286d50fd21b0c3ef873514161f740bf81f306820bf421f83b50e5e0b5c14481df07e6133c28184ff0446172221fc4df011d01462448051070615b43a743c5811a2a8210ec4ab090903e61698053837e063c0028a86806f15142a485470186039469882aa803f014c4968037117e0acc4c98037117e05fc029892d0566007c41689bb053a03e4190821d125e19743f387e90f461b0c5088331815603dc1e2822f89e63024037421d937603e418c8037066223a44f9821d087e202c18c833111d227cc356830d006e08bc15582b9169209a40e98451085e) (q (ReplayFast.packedGroup 6 0xf60ad83f3063e14040f381cd0ba2174c0f5868d10021efc39a87330aa208442e685bd04160834271803d01221a04046834902220b7c16c81a7021e10ac00481a106b61b3a0f5c7350e66140430386090b6616c4271808d034e0444267865305d1043e2e885d3011e023417082e30b6a082c1068111021e0ed40d3836507221c920c1c7ff0d7d056e2a8815b0421046e01d811b1ac6248a08dc03b0b9a046c36c8938823700ec038811b0306056c0f58071020e03240d180970d8a12e456141838b9a087208dc03b0cb21f7c50589a10b9a046c36c88c8823719643f387a30fba27bc3f287b70fbe17340388cab0112034408d85d10ba6060c10ec6d91281060e27e84e300de11b431a83a307421f5c1fc860503b206442ba411b8db2251a00ac0630036089c01d8015042224e44a3884111e625042e985d1058211e410e818302362e543108c5111921a7448282b306321bec330882b0fca1f9c3f482fd01361edc50386c3017a1ca41a286e9016e010413e860504aa15d210ec063003600ec1138211058211e44a389390ba2174c4a0884100e2094419a826f0c4634a446486fb0d3a205446f865909f61f9c50387a309c6087405e81b90dd21ec4359860307f10b06038822703d5046e0c183f1001e1a74073811a843b28cc46482b300e20cd469482ab11be033c19980f5120a02bc26e821d12290a1627e82c080c7173403182d707e20cd414242c188da19643ef87dd16f21cd44f784070512138c61383ef007903f61f8837f01f90a161cf86a1058219f414242d78e56018e00d806313c62af418c83f1143e287422684450a7a18a42e680710c9a025414282d7048a07f40fa406380360f6c03143e989c601ba1edc69307e20c6429e814f01fa0b5e01d88c9108200544798947042224e4038892308da011440988df0f0e0b5c20387dc829f15242a382bb15b634540a74063803600540388d37024a14f42a38549042200ec40a8939013a196c30d894711e6248c42085d30ba21f7c3ee87e70d3a11b427e873513de101c3d1835909c6018c24883ef007a016c067839d184e1dfc15282bb01b104961bf8c490d3a330c092800e844f1a843368b1b030505ce67b801482a70c7408882e505c60cfc1a08227041a194c144817302a60fbc26743d5993e35aa1e6c60313650f26181808c829f14f40a740398a920a9c1518ced02d614f42a38529001e1e5414a832b00720f242fa8dac87930ae42a2853d0072335403485fd062a01aa137ca3304de10e21dec2b90b9d0eb60338432873f1a8429743378a820cda00bc4c9002d04b6264812c87331324205435b89921032097c4c9025d0d36264852a803f136400f433d89a6007a197c4d5003d04a6094801e8617100c00f41218242007a093c127003d0c1e1ff801e85e3148400f42ed880a007a175c51d003d0b461fe801e8597100400f427984f20fa20ddc0050375025e04b81c4858719cc24e42c18d4216120fac4c903e9048e41b8122856b0ad453142bf8576178a018c5950061009601284b0857b008c253429f8cb20602145c659038909d632c83f284e30aec1de426d8b2e1082132c53d08dd07fe15c81fe84bf342c0e64247819e2daa120c4db003d05b632c839b0fba27bc6208be30c1618340b6423f94a62d0a11dc5410a860392112c17f056614ec65b834684430394155421b81960302016c02d17c105be016816e843300b43194217805a1ae2040c02d0101013e016804e83cb00b40f24211805a2c5a02fc02d00bd081e016839e840300b472741f1805a2afa0f7c02d17b907b601688dc83cf00b441e41d3805a130a0e6c02d12890716016894a834300b4481419d805a13120c0c02d1241059601684c6828f00b4489411d805a231a085c02d127d03860168936818f00b42d640c58a8a171a061c02d1b6502a614e841301ed006e00d830703ea00b40548545060e14fc00d801f02ca031c06186590fbe282c4d0801b003e16bc0e2823d0189031e18380a9018e08f402240c7805a006c18380c30036007c18385450152059432c87dd13de071411e80971956011c25c80cf057e031a04bccc9012d021e1d080871455031632c87dd13de143c23687e90d861f943db89e90fbe282c49c88df09c6137c0448cab05620e845bc80a3005600740ac86bd08e502e624486e1070d02a606280a9060e006c05c81f4818b02a430a8d1d01c2060a05cc54d00360ae42a580e50f3602b4152829502ce3592054c02d060e006c0fa80b9015215342a2853f0a961b4c3cd84ab091216b409140b98c2a060c34e80b907e200b42a280a90a7e18541d68447088616b42e5864b0476171205cc1830c2a1a742a284a9053e15342b340a98a8a02a44b081330b9a0c1c29f801b003e02e4062810b09c223cc49c89230e0e0114236865914ee237c5578b790fba137c14489ef02332c74014410b805a030a062c02d0036007c29f83070b9a02a405c8961018a030a071c0d5074208fc37840c589c204cc479893912461c1c32c8a7708da1f745578b7913de068c1448cab163a37ec20c80cf00520aec06288df1696051c14d40c1890a122425588368173177c30a830712c215342a580e30b82006c31e810b0a4e114c1d680e50aca128c05c848903e902e601680c10172131a071c01b01c6046405680c103e9042e31f85c30a96) (ReplayFast.packedGroup 6 0x34cc009802c807f123415682e10192047415781ed019206741008c2d0582007c52d803f11410b8624683f303420ab414a83ad09120c340048c2d084e007c19e81690ac60d64645821d00690a060ae83a684e714044de42378a06069a115c2ed067907be2dd85b90c0e0fd20eccd0500f907462a6854b093d04de2a5854d02510496165833c81fb119419e40dd82520cba040c801072101b62038328805f00bc06e83f280af03f4092402f805e0ecc02b405f86fe0cba02bc06d028e076401780e1039a1734085802d00be020402b815b06a216742a181d109f60dfc5a182810ffe1efc09b8681003e0c441f6841d0b7a192c102827305ed07462a1832f026f15040944057887e00bc07081d900da017c04081d5039a00b40a381e715ba0c7c40087ff100e2ecc32a87330d860d443398057022f0be4177405788d20b84171820b045608341a581df0e4e1f14381827d0bc20d0c02b8179022d02060e6810b0102051a02fc10b00da051c0e681d9005e038409b843f02b602042a18541047604a419782eb06fe017c6ab415b830208642274137839a07640368147005a00bc20d81ed01c2079c09b82bb023a2b7418f88070d860fa209bc10b02b620045a181370431056e10381378a8604d2036c02f039a07641c0823707b6042c01683f7100a1e8c3ff873310022ae408e81c501c217340f78137087e01b40d0868106220e0c5c58719030104de18f81c503ce173434082f905c60b8411581d1082e04dc0ad41d18ca207421edc02f076714f40704237805e07641c0841b038a03841d7843f063e0b9411b8137027a301211bc1e7076608dc0ad43b3863e03840f382e502b62a3c1158c76870300bc0708479039a079c27983db02fe14f4172810b0ec607b41d981a103130e040c443db81c20f6c08e43f783de2d0a1edc06d034214f4085802d0d3e29340c041f78b3a07da1d9c5d70baa023c3738041016e1be437987b713761a52172c2af0ec607b20ecc1d9023a0b940f680dd07e600bc07081cd03ce106c1d9843f063e0fa43a289bb19720f6a1f4c2af02fe208c5f9834105fa056a1d9c02f01c2076420d82d9023a0b940f682af01ba194c0e681e7075e07142eb867509e601bc1d983db8a7a042a1d9c3f302fe06f40ba832101ee142c452879f0302115c61281a085b300bc070853d03b2051c08e82e503da0abc06e83f302fe00bc0e681e702160ecc0de8237083613b416c43b381ba0fcc0a385cd063e10fc450835189da0712172c2e506a20e7e276814687230fdc65c4351805e1d8c07041f7836607dc2b742e5805e03840e282e50366189a174c12901590b960ec8147005e071406e83f3023a05fc07081e70a7a06cc0168559087e0c7c56e88b1100e0be400486c30686103c11882d989de056a06ec071005e038406e821189ba051a06ec05101b906d62c681b483b300bc19b80e0815326ec03d80a883a3106c0adc05b0ad504d629e85410765020e1f6833c80c3020c09a8060821f0c3464e89f3019a0a5414c82b90f5104360d387390b7a2a1c1a88956810314042328b7a805f1544108802f021d013e18c8036807b0f7c344402f8aa200f40e6815b0422174c2e885cd005e0fcc285850d0a020b640e681e7063e0204085802d197220043ff865517661ccc3df8469021a082c106804e821b0b8454382fd0e21020623c82e8805f17340e685d10ba61544108815b007a0b6401781d907ce11e41f9831f059a17340f682e5023a0abc26e85490a8e0394040837f03a20a9c34082f9051e2a3c0568747021a2f921bfc2f105d6003a1adc1d105422c9404042e5857610e41378a3301be2c9429b41d987e6060423187d0805f154410881cd0ba6056c01e85cd0ba20b6408583f303ce2dec5a1846908ce1ffc399831f09de01bc340802f03b10b660e682e5044f0fcc01682870512194c56e8801100e1e143c68ab90d86089c286850b09de042c2a881e700de009414b81d908fe321c1a480af03da1b5c2a7422787e600b4085855103ce0b6408e84ef00de009434081d908fe0be41a480af151e153c36b822685b30fcc15d82d90bd90cd60f3818107ae13bc1d085dc85b3033c06f82d885cb0a1c144847907e60b943ff88070d86053c1f982870512194c08e84ef004a1a0417c8a8f055a0ea2174c4fb04320b7e2a4854705bd0b9618f886915ba0a744fd84fb0432182402783490a920b7e0a780e501010b665e6818084ef05a4097403d8aa208440a3815b0b9a00f434088a105ae09dc24481eb067a007c0b48143093227dc2a7427787e610fc18f81cd021632e440386c3005a0be4160825509060b6419784fb089209dc257849b023a2a3c15685ec84ef13ec1f9831f039a042c65c88070d8606041ac80350c5a068425c811d02fe2a3c1a1879f055e09dc22a81ed0b52192a16cc1491b6a2f240b3828f05490b5e217821c85830cf46ed801e84ab2e945848e37065d08761f9868105f212240f5801f02862f2410e4227855e07b210ec217087e0c7c34588070d8634cc0a78265042b04741568a8e83d7107c3a74035839a042c01680350cf100de01b85491a8a151c17581290429060e18681fc822305f40bc85c8807b15441088147007a043e3e9843e81230f7c1f4403d82b60fcc0c1815b07e60c7c2a88211039a1734399803d0b6a133434082f905c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1440188055010a004404e865d0fce281c01087e90d861f744dd87e50f6e1db43ef87350e662804025830d05f2053418c80ef119623d4483894902a60144004830d11ea12342fa8d030306250c1e684bd0d620ae40968012830734dc21786b10912010425e8363131903be18c80ef1bca0c7c69b898304f21ac2042c315061a15342a5879b01ca0214056414d8fba1fa44dd86c306822744044405580a20c34004831300620534008809d0cba1fa436187e70f46281c3ee89bb0fca1edc3ef87bf091a103c17c84790ce6018418c8183030a232c47a8907129218ec0bf831d06360f341a380f7097a1c9c3cb827d00aa13e20c2c32306420c7c6f288b9130605fc50880750e4238746f682d3021a063c1294183801217d42178d4509120dfc0f5833c829b17d4165854d0a960cf407282f106fe0534109858a80c31f7c3ee87e70fd21ccc4dd8a070d86008419f834100c202260bf88ca80c305440bf817d067622e2018c0510012103c18682f9013a00440ce8699030e018432e80890b5e1f744f789bb0fbe1cd40628171006204563ae831f022a10f45a788e681131f744f789bb030e03140b88183006323d44838925063613f40448cab184e0e5c018418386321d74097831f0d0a2cbc12388e6818b1f743f489bb0d8629f40b84061818a01842424171917a22e428888ca822b0c8c190831f034e239c39c8cb301a20452062c0c50909014638580510d020a6414a82b90336092a0abc01f174a0cba097ccf51c262742062c2c104aa120a042c277025e12a404280c4821313f4280892481df140467a40e782fe0ad204ec011013a039c17c830d018203bc6b1810882831e6c2444109801200cc08e8c4303020c3421f82f907e60c7c6fb8a208067032401940ef9ac610fc1f9831f01de060451088070d862a3c08e81070192288440087ab07860382077c3f3149a152c3cd8489023a30b454782171031039e4b3809c818311c4004409d8182041c0648183057607f40da8c1f049200240c08033034210fc6b185f507e600d410e8141019e34cc04e40c1823a00446b183f301ce030417c830d001210fc621831f151e1fec0c040c181ce014407083bf1ac60fcc08e817f039a079c34085f7107617d409980cb05320a5415c81ed036e1ea400c81870182060410c8109087e2c440ab863d01dd04264348801100620143c686d50f46302429d806f078a08e459340ef8a320bd464e812106320e641a6896b0969039e0e68d6307e604740bf801101ce0be41868009087e17d418f8a8f037a1d1408589bb0d7e0b5a073c0e7033a1a04700883a81cf014434085f71076032c10d8299052a00640ee406185960b0200bc54b0f360a62008cd630021004e0328170802303bc0098109002e310c02582ad00220dd4032806100a2039c2fa8d03025a05c636b848906f2039435280ad188e04ba0a6c53319c904b6148826705c601f41b084290c82191410141098026019421b4017855a00440778375002604240968065030a066418c814d0552354c0e1807d0d9e019418383fb002e0d340b8800e829b01940678bc9029a0b041688389065d066615988cb117a141c6b8414d856622e445e88cb02830c7c212412d8096067434c82c9038606ac0ff81f90c8619ea084c12d033a1212077c013055a041c06481fd01de06ac244837915b602b40af810303d211f2077c011149a060c6b1803f0562234c46680d58a0e102201fc2b111c100ce1be848a80270044156800903fa0a5414980cb00d206c41ba401180660ab400880cf0026041c0fe8249007e02762a982a6807f004c06481fd020e307c0c083150012060c07580330022033c0ea86e103560adc244873706f21bac04e80ad01aa05340978071007d004e156811d055e07b40f88013001201a4065829480270ab408e80ef052a04b4242830d087e004c03882e1033903be0328709023a0abc0f680330022033c1568b0501de120452c869881df047415781ed055a0c340198011019e34cc08580ef054a0a9c0e381c300fa152c1af8361039a0b0421484550aba0fcc1f88b6108b60802009c2af03da00cc07083f3063e04240c0801301cd04261f981a10066004406782af03da34cc0858199007d00ce0da82e502390046084801103da0abc08e80c903fa12e425d800880230ab40848d6307e607c4370812d019601a46218181006601f400883070d9d04b614a8775091104266b181088067070c019410981c20ab40a081810026039c0f6826502120abc06f811c81cf0ab4526804b00c20c3400480e709121b5c616837901ca0cf415381c706fd039e14882c104ce0c1c03e4061855a1c2c14a4013855a0b8406580c9023a012c15781ed01ce0c34450882f0526004c0ec8c5700c204b20f8c3130d8d039e1f982e10192047415781ed01960ab40738293002607640d1802f0a02151c5518cf481cf0b84064811d055e07b41f982ad05221404133807d01ce34cc153810b03720bda073c1ed07e6039c15082a3037207c417bcd070a960732150c2a11a260ce2133c1c304ce2262171c48106f21a6435281c304cf0a9c0fc816b04ce0ce2170c2ad052a0c340048315183e1214244811d06f20abc0f686d70d4a03941e9812f015905061f982ad007e00462468011084a0c6418f843f061a060c1798c9d052a0a4c40581410f52) (ReplayFast.packedGroup 6 0x238418c874d00c204cc3f040538fbe282c48b894912762a7c27787e90d86270c3ee884506aa24943eb8c3d0d22028c02988f5050e029c470874d00de0f6419480d303e60e7407b406d809e25240778195128613ec3f287b700da0acc0da406d809e25240778195128613ec3f287b700da06d20c3c46908ce1f943db87df141601bc01487610696261c0dd406d8012013c4a4893b01de05fc0cf819500da1f7c5058917153e13ec42284ef00de0d2c0c3854f06c203f20dac15f1195067e3f486c30fbe282c0cd41038796024c6aa406d8fbe282c48b89491276250c54f84fb0fd21b0c3f287b70fba21143eb815f119605fc27780d111ea0a241438103057223843a6806f026601b41a4832f0d02153c18a819f0d1e37f2081c28705121efc1d4833d004a0fb42e982090b75034633982cd01a20c64081419b8ba62a0c2ab41958012245c49d8943108a0d544928509030a013647a8009122e1f744f7894304fe19cc026803f0566021446541858fba27bc13f87df0fae1f943db87bf14160a241438183049e187c0d3874d061d060e1d0835303be082c3028777150d01363ef8a0b1276250c54f87e90d861f744f787e50f6e2114026851518fe0f2c03783d501ed014e48b84eb108a014c0c140ef89f6013c4a48009014e00fc16f89250a0a14243ef8a0b122e24ec0538a9f11c203bc0c1c14f119503be3f486c30fca245c49d884500a623d436a81f3052d014e3f486c30ce60b34077831918fe014a042c2c51a2d014e0bf86af1055013e32c804f00a6002404284dd1221021626e87dd13762d0c434868b0632002448780ef11c9013e32c804f00a61f744dd8085126a2d0c49941038a2a0f2c1a04085810a1f744dd8053009e33d4084868a810b1f744dd8053009e00240428cf5020624f43e487e70f4627bc3ef891f0f82118c13f810d95ea13ac0864121879603ea086c29d0fae10c4051853b02fe009a081c7e70f461f744dd87df0d160c6406889bb0d0e181c5a18835053a104c27789ef141624741e8846302050216488823f121d013e02780850f0e053c460408580a6013c00487dd137621a434580f511d5013e32c804f0fba26ec042805300121a2c18c80a985be35141bf408580a61f742b880a9123e26ec3438413053a065404240a98fbe270c27787dd137621a450580090d161a1c14e831907be28d469b80ef119a239c6cb84eb01521f6c03741038fae13ac05180a9004e29e40bf84310a75013e029810314a60024434868b009e2392081c659001224243ee89bb10d2288447280f5863203be18680ee80a714040c181210012061407a80530cb21f744dd8add0d12040c47540538a1614340c180090242061407a8af906320c7c19080d1087201d406b88ed11de22e438a87210ef2196415987df0fca1ec450587bf0f6e014c086874d04b503d6286850b09f61a6c25f868501ea24f43068659034e1f943f487b70d86057c12f81998a2a0c3a0afca3301be06e435a84a881eb180430481a702be0acc15888c309ae037c04c80f509510616488890f137e0c6418f80d111c9060e090817189f6002416f41218a1a142c283891f123604846ba86010cb226e43ef87e50fba282c3df87b7137615d465c807915ba05be1b68075021a1c7c39c871504b61d3402941218012141c484891b024238440b78add1002280414f416f8a0e05bc159814f117905be286850b0c12069c18f85071052057a090c507123605c432e816f0fba26ec344831913e6048421b41718be633c20b7c50b0a1a18240d386850a0e20a4004890902bf19743ef87e914161b0c18781538ba608b42ab414d8a922284186883b0242315a054c5070ba602a4037404d8502044c130804c8267173441d855502660092097c5a3061206cc17781490cd617e433d412d868a203c1a04115832206fa087c9ad15b9042600481038632034207ac35f0a9d03be64e8d37021e1ea43c440d18872043a062c71d00dd03061c78e56813b044429d84e3011a08da044c7e70f4605fc26f84e3078a14ea042c0750c1d01462f2868100960c42026c25d02dd012e1658137003d00ce0a4814300271224616801e8023055c24440099ac60144004809d002629340198313061a004415d865d0fba26ec4f7804d009602244e88907124a18d42a28942809b004404e8051001203040098033149a19743ee89ef1376041c0d182bb081e0c34026808501130c640848089124a21a4473408996e232aa042c7df0fba1fa450589bb0d862744422893b11ea241c492894903ae0a12026c0130576041c0288009149a00cc0648315061a12242fa81eb02ae0cf40af8bc906b22c9408182a903d20132025c5eb05960cf400f835902d214cc64540139ac6012c02880090026310c1df840f061a0be404e80110cba1f7c3ee87e70fd2031439a89bb13de1e8c3618171010a16bc08a88f5124a0c6c398846d021205fc59386f50a7502164dd8c43010a23d4492846d0d9e042439783ed05ba133a042c75d025e17fc342858f0bea0892025c0510012004c621837d061a0be404e8011091202bc14782c105960c1c03e81870a9219743f287dd0fce012c3db89bb140e0c640108055119623d4492863b06361cc40bf80f5019e034415483531679015618f8e1119e9012e3ee87e913761b0c1a08369011200c66e58cf48027)) (q (ReplayFast.packedGroup 6 0x1e2c29d817f008d013601280010a8a0fcc028843f063e1794004804f0d16201c361868105f22a3c27f811d009a0214023c68b10021e34085814703ce0604103846307ae124c144828701c500ae5a98000804b00ac0048001004a011c18c85e50e9e013416580530bca1d3c165806700a201b4645826919c9009601580010cb20094027c4fb0099011e49d86590fd21b0c3ef8a0b00a223d40138515127621142f285af0ce61d3c20782cb08e615541b18327025500ae00080510012011c6f78051063e23942f2854511da19643ef87e50fba1edc4f7802b055a0ac415988cd117209c405a82cb1b2e384439f83a908be1142015c31f00a215144768319009e00aa036c74f0596019c2a58c8b0a9a08841ac402b80a217944de85ff0a961d3c01580670596322c672854d06b209a4110404f86321a1470887b10372153402782aa80a714cc0b4801e809f152c072404d8bca00aa023c0010bca35c401fc4fb005704943a7402782fa0bf41a04001804e00240a384dd004e002416c8001008e0fcc21f831f039a051c0f3804d0a7a042c0168cb910021ffc40387bf0d8616e4106820909de00ac1a584eb00dd00ae29e810b063e051c32a828905aa13ac19a804f06fe150c13782150269009e0138009005600c626e89168057009c26e8027001201b41ee8b40804f00040138949008e00ac0298df880572004500865d009a0ac446d402780620004013853d00aa23d44a18543108a00ac2f78009009e013415f84fb06fe00fc470823b1196094432e817f0fca1f9c3f487b70f461b0c340853b05f21f8c1a0827b06320c7418782ab034e06e430187f8804f00c4015800100120d54492806d1286011c47a804d108a17bc01f88e10cba33bc3ef87e50fba1fa414482870f7e1edc4f786c31ada009c05383530d21009e284850503061254013829705f61d92053c7e101f501b629e80008063014c01840558a86150411d812901ba0dfc1958d5680a7000429e85ef00120cdc11d88a1009e13ec1bf8cf51002280432e82ad06ea071c153404f84760cdc2a185ef0952128c0b2859b025e0f3c09a856f051a1a02018c0010a7a011c5298030809b17bc18486db04aa0b02018c0550061011e1d780008057002448b80010a7a0f744878aed09f6141c48483371c9222ec1c787870fca1edc4ab4001800200240a384dd0002002416c81cd01c200ac08583f3005a011c0a3865302b60134137837f009d013600083f3039a002416c802b005a042c0a380470ca6056c02687ff0f7e16dc1f685b9100a1e8c40087ab01c211a4233811d02fe014c2778c09003a11ec2ad818b04521052029c4fb01f9013e06f8b93095212cc1c78c170341011e00083f3039a002416c802b005a051c070810b008e01343ff87bf0b6e0fb440086550b72064c10284eb0f560cf4175804f087e0a241048133044d013e1868518809b0fcc56e8689021210fa023c1e7030208640ad82570cf2229405188010ffe1e343df84eb182a16e42db83a103260eaa015c0010012051c015846303020b64070814705be02a42a482eb05e2151c0a78a150876039408e89c703da011c0d081e502ca29e425287af071e1dbc60640478b1e0ec42c3402b8002002416c81cd009a013c1f980e1028e079c015814d0a9220043ff8803100a201c21f87ab0caa1efc3d186c309d613bc16f80a9008e151c1bf835b023a039412882a7138e0ab40f68a8f0daa29e416a83f90c0e16e2027c18107e603840048147005620043d5878d179a3054067838f1a6629e40d0858f029e074c082404d800205c410c4047978229e40d0402b90d21a2c07a843e8003013c13a8009009e245c26e806d009e0004012c7dd13de1f943db87df0012245c49d82ad007e0acc46580a704e2250c05a8355124a0ea460a836302560e3c2d4804714890006004804f122e01b43f287b7127625244228053128600ac02688f5004a03443ef8a0b153e13bc399817f033e11ec03785550d8a1bfc1a585cd0001009624687e50f6e1f743ef88450fae101c144802501a3232c05ac15f010b09bc1bf40258fbe282c54f87e709de1fa43618a0702fe067c037809302660094375870f0d021b140d482f9068e0d040ed831d0e35013624687df1416245c49d8a9f09de1fa436187e50f6e211433982cd009a0f3453c824d0ba6061c1e5810307aa0442026c2cd091a1f7c505891712762a7c27787e50f6e1efc422804d02f205fc465808511c21d346b6806f01ee1c743b08603037626e410784350b7901363ef8a0b122e24ec54f84ef0fd21b0c42280d080571f7c5058009122e24ec4a18a9f09de270c3ee884506aa24943eb8c3d014600ac47a8185080e05e4069819f07b100ae4a18009122e1a441d08c3d01461f744f7827f0fbe282c49d8a9f09de1fa436187e50f6e27a44228673059a0134465808511c21d34090802a809b034c026405380da0024027891709de1f7c3998a0b127625244228a9f00a6053447a80ef11962f04483812b0d5629e42e685d300de02f437f86e9016a0d2c000c7e1000102d64e187d7051202d2077c053029a23d43ef8a0b122e252449d8a9f09de1fa43618733108a03ac0bf80ef08ce11a423d86c50aaa2a0c01485cd00de105434086ff05f20002077c14d11ea1f7c5058917129224ec54f87dd0fae101c14480a70152) (ReplayFast.packedGroup 6 0x3bc091810502b604e43f287dd0fce1fa44f487b713de281c3d186c31ada005400e80fd00820f3431a84bd09ba0c7426f84e30d6d00760ad8105077e049461280fb08da13f40528b27090e036200ac0ef0202006c08887e50f6e35b43f387a3140e1f7c3df8a0b024201c407a80290e9a137c00a83e5013a011419982b50b42027c271801c808b14d404440298cb61f744f780f501de006c03880fb023611b427e8cab09c629dc5578955163a10640518028800f01b4080806100e2048c02280b301fa19843ee89ef0c6a001c07d40b38b3a043a022c06d0246056c08281d500c2006c08880e3020201c407a80450cba1f7c3f287e9033e282c3df87b70d86005415c855707ca068c14982f901660f542918894824701b4080806100e2047c04b8a4d02c9047e3708124821f06cc3b1830905de0ae4444812702920a9403483f10506188422e8144800f1d8c00340e98576041c06481af193612241bd8ada80db08f4030c06101c601b407f853f027e043a068c27b046a078a030c4e100c1030e020871a81670c742df406180c20544036853f01d201842a883370cb61f7c4ee838b0fce281c3ee89bb0fca1edc01080c311de239403c84f70165030e18f812280c301b4068894311ea0bfc422876311c22e043f287dd09e61edc03089250e6214fc4a48d6d0186069c1d186031881018647a8b810fd21b0c3f38a070fca1edc27882ff091a293429f8c25119601844a48907063a0f3425e40d181a203a64768ded023d0346036876301a219743ee89bb1b3e1804072c53f1bf103460368a4d0a7e01b432d8c250fbe1f943ee87e70fd21efc3db89bb140e1b0c67a8021025a18044ab82d319721fbc712815d04ba13c41ca80d701ee1de41fa85b709e6191a063c60104e5028651a8824810f24241ee8b5a80db01b404380e301fe196c3ee89bb028e21a2043c06d01ca250c422892511ea24ec17f865b0fbe1f943ee8a0b13ba1edc4f7822300ee2aa403280a106aa245c20384f7133e034403787cd010e0ca2050c0e511ea01b449d89430cb61f7c50589dd00ca01dc11187e90d861f744f787e50f6e1ccc17f8925108a1384279873101a201bc37680a117e62efc4658be30dc20e6c48340a18dfe0c6c12181a70746267c2bc84970ca608e405080c681cb0394499865d1bde20c407488ea8247196c074c7df0fba1fa407489dd13761b0c03b8cb90d7a106c28940e581ca20d44768ded05fe19744ff8b5d0fba1fa407480d113761b0c1b7833e81cb196c3ee89bb0fca1edc3ef8a0b13ba01944d0815901c903a618f8bb681cb196c3ee89bb0fca1edc3ef8a0b13ba01944d0806d11ce212405440c7831e0b9a036c06d018e048408080e301fe03d408186590fba1fa44dd86c3064a32044e281a702560662063c06d0cb61f7c50589a11732363c0a887df13ba0e2c04dc5db0fba26ec3f287b702b204ca036c0c70242040407180ff01ea196c3ef87e50fba1fa450587b713761b0c3f788911902069c0368025020a2a3c111809a80db03fc071865b0fba26ec64087e50f6e1f7c3df81d5028601b2063c4e101d2196c3ef87e50f6e1f744dd87e70f4600940be89dd00ee106c01d82ff0306031c03083190a9a152c07281410246329a0beca0b1342277447688f511d622e44488baf104e271414e817f07c203dc1174025804a041a074c1d502fa0bfc07481438572152c2a6879b03a203941de80ad028603e20c1c4ab0cb61f7c4ee8485184201dc1bb879b007505f6476881d11ea019c475416d89f6020a01fc14701f6040407e803f02d905e60e181ac82b313cc640857a80170cb400540838f7e020c2db412589ba040a086c9c501f6051c0ac810d024905c6270807d8a86150411d807d05d105a6080814716860442061c30109e20232000c0010185025e000809681b3000406c4045800201120b2c00103e9057e00083c682b7000437d4159800235020a8c0011b0905360008e2080bb000402e4147800235e209fc00110a104e6000828a8267000470b412f80023702096c0011c5104ae0008de6824f00046d6412580022ad2090c001108104460008946821300040e2410580022322081c00112290406000894081ff00044a740fd8002241207dc001124503e6000831681eb000449c40ef8002237a071c00111e503765a18d070ffe096c10f40d18bb61762067c65b137a1f7c2658e50815313cc2bd40a786fe02161768240803f007c09b852480db00044a087ef02c21c4c06b8779128e214431280f880cf196c3ee89bb0fca1edc44887df175e282c4ee80650fd21b0c033815106462edc163812c80cf1fbc448857b00ea0c1409c40658bb619dc119855680a7196c3ee89bb076e13a4037405180de0fbc38e813e809f0c845d0404d8a8a00ea023c51707be2b9c1dc403f8a3635c40ac8b2c806319743ee89ef13760fac31b402b8a16181c4de402584de03fc519401f86fe08ac1978127001d002647588e514f2238a003c2b9036604045198dc28003358c00380090422001c0048031000e000400484dd0bca19643ee89bb0d7e22844724007800214fc012800100a210fc1f985e50012151402682ad007e00ac032840f0596001c092801f06fe2f2410982a4800f0c7c34588050f462004085814703ce0604103846307ae18bc4528289050e0e84003877f08b2))) (q (q (ReplayFast.packedGroup 6 0xbd43d480168017002c00381730036002e04d803b00320754019800b0cb21fc43ef87e50fba280450587bf0f6e26ec4d08085027a139427a830300b61de4007806d008a15541b38aaf04be07bc0c582bc801f0d54007893a808b026c01d801900161fc40ea86590fbe282c4d080850606277427a87dd13761f943db8a0100da01ac03388490089003e557807716f1002e04d803b0032075401980070572002c4f3800f0cb21fc43ef82f91416268404284e506fe0cf4197830b019a04a40d5829a8137006432c87df141626840ea808509ca0064044c00902a1021601988bb122e2434044890e80d30ae40058525014e003a00cc019000e026c0b940658cee04f423c803300ca15542ab8099011e0af40ce875b000a0efc1b840198136021403482b90cb200643ee8933127624d44dd8d771685027615c81d0813713840214085810a022e00d8173000d021603480850116012415c8018809300cc49d89351b0e012406740998cb61f7c09d8482812b277433b813d1416155c0328223057a02f423b818d0fad022e00380690572279c1bf865900321f7c31c89351b0e020a044c2b300cd01a62708068810b001c040c2b90a9a16242a581d1054a1e6c2c140698076010e00380330086012c09b8c7100d20bcc065814a80ff2edc2e44077831a0af2019c0070066017600d817280af2474022846307d501164dd891d121e24f4231807b0a3d00ce19b805d00ae040c01980450cb61f9c3d187dd13de26ec3f287b70fbe03fc0a78101024a02d403c810c80af017401980c9008a196c3ee89bb01fe0aec08387fd032e28cc07d8ae31441014e27284e7104a23444868057121e01641e0805280db24cc49a830300c501ae48f891d00c71fbc040405d89c2018c32c87df141627740a882bb00b9018e01980c9057607f43fe82f90a9a00ec3f84061885a0f1202ec0091bba167c6c7403f8cb21f7c50589a10fba26ec3f287b711a22434487829d00b202a2019c06101fe00cc16280eb00ba03cc18c8b31087200fa02ec05d00c31384019c03300ba19643f287b701fe03ac0a7803f016a040202ec6e1020603fc0a781630202051c32c8d710fbe1f743f38321137627bc3d1810c80670b1400380391856002432c87df1b1e0b3c0a64009800e04dc2928009006500e606481fd0dae31c4025848902ae0de40944033800e04dc1798319065a35c400784fb0109002632c87df13ba001c17c8c7100960b0a003c007055a0024019837500720c24177814901f209140bc84a106120bbc0a48c7b024e06cc02e859d0db6043c1c24039807200cc00382b3020900e6004801b0076001c0198049055a0062019c337000e00cc004823d008900ce004807102ca002400d8033020e07f452681a305f2049c100838706ae025408d87f1155e03d2019c00900e2047c11e800880331fc42be8aae8013002429e8061000e0ab4004801d008a0dd401980c903fa1ff40938019039e00e41c38200803b164400e8d371a66366c0b58177029e331a030c009000e0ab41f38375171209bc6cd8b2501be2784030405785622342024c2b31181009e15988c28013001c0048027008b0ac40774027800e0024013803385623072013c00706ea03a4003837503fa049c06482ad0ffa006405c4009804e03fc0958045004e001c159810502c609bc21c80991b362c9419c800906be01fa013c4e1004e00cc32c87dd13762e646158d9f009218040728d8e809319643ef89dd0716270c050809a8067009c00380330566199a019c16304de10e406f837f067212a40b3835d0481009e0038763004e00cc15988cb1172035445e40338dc207f40838127036200cc0344027800e050c01d8a4d04be0acc46188cb1172180461140098776036a003c0090a7a001a004c00901c6001c01380f500d603f432d87dd00e21f7c50587e90d86015c07d846d080e27bc3df80630d0604842b8801b0222155453c80490aae0dac1b281030512068c0f081df020e1f34082806d045a023c17e817b068101b616d85b904c2022c309406b8cb61f7c3ee89ef00ae01c407d846d141609b4077806301ea15543eb8557051213f427184190231009e003853d004d00f61d882f10c31009e00480e301fe01ac07e865b0fba26ec3f486c30fbe282c095800701fe27ec07a8121053a009c2a2811102a61cb401e406b80d6002407f80e3000e19743ee89bb10d213ec16f814680d7002407f812b000e03fc6a48045828e35c201ec06f04c600f200ac0bd0e090026003853d047a011400a806b139200ec50589dd0cee0bfc004406b808a00ec00a806b0cba2d743ef8a0b038215541b1820080d712340358a4d008a00ec00a865b0fbe277433b813d1416112c3f38a070fba26ec03b88f511c623ac46688b9104e0a7427880410b4901ae00380450076196c3ef89dd0cee0be40354061887228cc0e78a150176311a022c545000d00a61d88bc107c500760e582b90071005611e8015000e151432e87df13ba14f40fd4015800e0efc29e8d490cba1f7c3ee87e713ba26ec50387a30dc200540108545007619dc54b813d00ee23d470888eb104e367c27884130c0e0fe200ac0071a9219743f38a0700421f744dd87df13ba14f446588b9118222f44248bcb09e213cc2a28b5b00de0f7c462400780da018400d811101c604040908071000e) (ReplayFast.packedGroup 6 0x14001800d004a0e7a006c0090006001401c839e8013000c0038005087e002c1f9810b01c2000400481ed00b20f04006811d186e36a43a487ab04460f82006c00301c210fc1f9831f019200940c08a2110021eac24483630392041a005c003000a0fcc017802d184500260018007000a075421f83f3063e0bfc0708009023a05fc0a18181043228845ea84f3100a201c20d85db011a1e8c36187290efa14ec1a1827d00e6096434f84588013000c0028007087e0fcc270831f05fe038437081a109e229340c0821914420e6c3178bd509e61ffc09886530bb600545f240078006079a002c109000700240038173001a002c08080ff000a005c0818033020a1e1c3ee89bb00f21f943db87df000e0b3429f8111027e0b4c4ab8cb90fde0c8c03a80d702c21c543b3801908ca20cc3eb81910dbe045400180b1014628241d24019801603fc0028033020a1e1c3ee89bb0a7e001c00d8168802f003400b80330016041415981010012044400580c701fd005e0038005001603fc01981050a7e01f43c387dd137605a2005c0050a7a005c00580330a5a009c00282ad00660dd40d988890a7e0a9412f8319137d005e00580050066001c00b83748017002c006c53d0009002e004800b0042196c3ef89c3146a1fa436187e50f6e001400689431292249427b898b0052006401140299ada0f5408b88e0803300cc46580d30a1230f2006c65b0fbe270c51a84790fba27bc4dd89dd001a015c32d87dd1376013c27b87e50f6e32e43f783230045003632d87df09ee00cc4e18a3508f21fa436187dd13de26ec3f289e9000a1544462893d123e01e465d846309ea0fac01880f7060602ac3ab87f10d7a0c6401488db0032034407880ed001a1b2c1d08372805300cc0d982b911120a92011c0f7034e191c5ae84f50791008600580050a7e001c272801b8a86150411d8129015a02fc4b1801b026a0a3c135805e8037055c36d400b8012002c00d8087122d006e00d8007000a005c0058009006621144a188cb11c22524492865b0fca1edc4c58d6d0fd21b0c00382cd02fe13c40558021073613cc0aa85c880430084284811300fd00863f387a309e60fe200dc00b0012196c3f486c30fba26ec011801b127a00ac02784f1053a05fc27980ab15a1006e32d87dd1376008c01987e7140e00843f486c30f46006a011c0331186231433c88bc803701e44e2817f053a0cc200bc1b30b3a07dc2f8896301960e32005c0090cb61f943db80050016243c48b83dd137a03042b9400b800a05c400340098a7e0016003805d000a03fc0048103006604143c387dd1376002c088804f01ea1f7c50587e90d860acc090815b053a00ac0cd82968017001c00280090206137409b800b0a8a0402005c00501fe00240818033020a1e1c3f387a30fba26ec0ad8a11053a13743f486c313de1f943db87df14160acc07a8121000e224408680f700d203bc27784eb00de208c3ed4009800e00240b980050012044400b80ff00660414159865b0fbe282c07a800b0fba26ec00d80ef0e9a001401981050566196c3ee89bb0a2e1f9c3d1812102b62d042808c090121006e07f89d1063234da00bc00b0012008a005c009000e002c0b98033000a041415980ff027e09ca005c0050202002408880f50066041400382cd00e203fc09f82b30cb626f43d887df0fca1f7450587bf0f6e26ec448815f0fde32e40ae816e801315140058005003603fc23c8033020a0404159865b0fca1f743f387b71376281c3d188910fde0edc371877b001203bc082815b0a02138c06c8041016d002600d8101001603fc01980070a0203641df8081012d00160458017007600fc32c87f10fbe1f7450589bb089604f400284e709ca0c0c48b8911008e01ba002c0330086005c01d8009007e1fc432c87df027a282c22587e7140e1f744dd87bf029a05446c780050f321554333874d034a088c046806f0dda1dcc0148e09109208e41ef807b082216da014c363000e12340148e2300820a7438d40298b1e00f41d880290876161c01b845d1429010e00b803b007e1fc432c87df14161efc0ea8005827a00ec225814d02a2363c3cc8233044601bc15e8773000a062c0f7403f89c2005c0048023800e00462a4842f0a8e04a4008401789c20224270800b800e010c00740098116002c01f8053007e002401d800b0066001c166847906ea012432f8b5d155e1f7c3f287dd09ce13a417c83030346008c50587bf0f6e26ec037808f053215543ad80af002e23844a188cb129206946b683b500a2255400180a314120dc200bc017008e24f201fc00b0012011401983750cbe1f744dd87df1416019c1118151001600cc1ba865f0fbe282c4d087dd13761f943db8a0100761fc4181814d007e018c0974045800e002401d800b00660b3423c83750cbe1fc43ef87dd027a282c4ee89bb13420c0c03385550aae088c0228363011e024c100875b00ca0efc0d2837100061b741a74067807624cc49d89351b0e016e0b68b42808b12343f8830300660dd432f87e7140e1f744dd87e50f6e1f7c505813d08f2155404c8223012a0d8c255808d09121bb405780451196039c483404580660a742bd88c3018623fa004c00b008a0024029c05308810026022815100120116003800b09c2003a00cc231046a2a4200bc5170af5003e025813718e2)) (q (ReplayFast.packedGroup 3 0x3841f98013023a001c0f6800f00b20f041578016800f001400183f3001200340c08013023a038410c817f09e6000c00280070302042c2788015039a00bc01680350cf21e7c3ff89dd0f7e209c03085b6802b012c638809c8027000c06486e10026068409b8034801b001427080050006003408e801503da0abc07083f302160f0402c8009059a007c00bc003000a001c08583f3039a00bc016801702ea143409e80dd09e2031200bc00307e600b401781cd0216001400384f309e2024c0468721034e142c06e4015800a138400482b913ce0dfc001800902160fcc00f81cd005e00b404187b30ffe0e4a006c00509c2) (q (ReplayFast.packedGroup 2 0xabc0268c78801700041f3801c800f053c000c005047a001427080010006002c0c0800707e6042c007800d039a00bc0c481a10e321ecc3db880300b5003e00183f3000e14fc016400b800e0154001843f0016003629f8007800e00262708004800f001c000c0030001001e0028003001200340c082cd0216) (ReplayFast.packedGroup 1 0xa000c1cf80010a7a001c0048070800f0014003800109c2151400840078006001421f83f3000e0474000800b03da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454614 : (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) p2454614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h90 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,Z1886,Z2817⟩,⟨⟨(R u71 Z310 71),Z3978,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1196 120),Z2158,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z569,Z4108,Z569,Z569⟩,Z1490,(R u48 Z2385 48),Z3443⟩,⟨(R (R Z789 u96 96) u112 112),Z1733,(R u113 Z2633 113),Z3703⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3915,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u70 Z1941 70),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z379 1),Z4002,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1365 91),(R (R Z2217 u105 105) u123 123),(R u120 Z3292 120)⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,(R u32 Z1543 32),Z2421,Z3524⟩,⟨(R u113 (R u65 Z837 65) 113),Z1760,Z2688,Z3760⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R u70 Z1093 70),(R u71 Z1988 71),(R u120 Z2902 120)⟩,⟨⟨Z454,Z4025,Z454,Z454⟩,(R u91 Z1410 91),(R Z2271 u112 112),Z3337⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 Z1610 32) u64 64),(R u121 (R u113 Z2522 113) 121),Z3611⟩,⟨Z925,Z1800,(R u113 Z2732 113),Z3805⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3958,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R Z2059 u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u91 Z512 91),Z4047,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1450 u61 61),(R u48 (R u46 Z2332 46) 48),Z3390⟩,⟨(R u71 Z720 71),(R u113 (R u65 Z1685 65) 113),(R u113 Z2570 113),Z3642⟩,⟨(R Z976 u52 52),Z1846,(R Z2779 u56 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R Z1901 u69 69),Z2821⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3982,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z578,Z4113,Z578,Z578⟩,(R u90 Z1512 90),(R u48 Z2389 48),Z3488⟩,⟨(R u1 Z795 1),Z1743,(R u120 Z2674 120),Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3919,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R Z1952 u110 110),Z2849⟩,⟨⟨(R u65 Z399 65),Z4006,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,(R Z1560 u27 27),Z2427,Z3546⟩,⟨(R Z866 u26 26),Z1774,(R u120 Z2692 120),Z3776⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,(R u70 Z1100 70),(R u71 Z1999 71),(R u120 Z2907 120)⟩,⟨⟨(R u90 Z463 90),Z4030,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1417 90),Z2276,Z3359⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1640,(R u121 (R u113 Z2529 113) 121),Z3616⟩,⟨Z931,(R (R Z1824 u44 44) u52 52),(R u113 Z2745 113),Z3816⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3962,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u57 Z2074 57),Z3098⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,(R Z1454 u61 61),(R u46 Z2339 46),Z3417⟩,⟨(R u71 Z727 71),Z1704,Z2579,Z3652⟩,⟨Z980,Z1850,(R u120 Z2783 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u6 Z1912 6),(R Z2830 u56 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3992,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1312 90),(R (R Z2191 u44 44) u59 59),Z3245⟩,⟨⟨Z596,Z4118,Z596,Z596⟩,Z1517,Z2394,Z3498⟩,⟨(R u1 Z806 1),Z1747,(R u120 Z2680 120),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R u7 Z1967 7),(R u120 Z2887 120)⟩,⟨⟨Z425,Z4012,Z425,Z425⟩,(R u32 Z1393 32),Z2257,Z3321⟩,⟨⟨(R Z631 u69 69),Z4139,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1575,(R Z2432 u112 112),Z3557⟩,⟨(R u90 Z882 90),Z1780,Z2703,Z3784⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3944,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,(R u71 Z2004 71),(R u120 Z2911 120)⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,Z1430,Z2317,Z3376⟩,⟨(R u7 Z694 7),(R u1 Z1653 1),Z2541,Z3623⟩,⟨(R u91 Z942 91),Z1828,Z2759,Z3824⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3968,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u57 Z2080 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z538,Z4087,Z538,Z538⟩,(R (R Z1476 u89 89) u125 125),(R u48 (R u46 Z2343 46) 48),Z3427⟩,⟨Z735,Z1715,Z2594,Z3660⟩,⟨Z986,Z1866,(R u120 Z2791 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u46 (R u6 Z1923 6) 46),(R u120 Z2836 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3996,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2201,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z607,Z4123,Z607,Z607⟩,Z1534,Z2399,Z3512⟩,⟨(R u65 Z824 65),Z1752,(R u120 Z2684 120),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R u7 Z1974 7),(R u120 Z2896 120)⟩,⟨⟨Z448,Z4018,Z448,Z448⟩,(R u91 (R u90 Z1403 90) 91),Z2264,Z3328⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4151,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1584 u96 96),(R u48 (R u46 Z2450 46) 48),Z3591⟩,⟨Z898,Z1794,(R (R Z2722 u49 49) u61 61),Z3791⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3952,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R Z2034 u56 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z503 91),Z4042,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1436,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3384⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3633⟩,⟨Z957,Z1836,Z2770,Z3837⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3974,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1168 32),Z2117,Z3199⟩,⟨⟨(R Z552 u44 44),Z4103,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1481,(R u46 Z2354 46),Z3436⟩,⟨(R u48 (R u32 Z749 32) 48),Z1724,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3670⟩,⟨Z998,(R Z1876 u5 5),Z2796,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1003,Z1889,Z2818⟩,⟨⟨(R u71 Z311 71),Z3979,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 Z1202 120),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3211⟩,⟨⟨Z574,Z4110,Z574,Z574⟩,(R u32 Z1496 32),(R u48 Z2386 48),Z3445⟩,⟨(R (R Z790 u96 96) u112 112),Z1736,(R u113 Z2636 113),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3916,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1055 u69 69),(R u70 Z1944 70),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z382 1),Z4003,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2219 u105 105) u123 123),(R u120 Z3295 120)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R u32 Z1544 32),Z2422,Z3531⟩,⟨Z845,Z1763,Z2689,Z3762⟩⟩,⟨⟨⟨Z163,Z3936,Z163,Z163⟩,(R u70 Z1095 70),(R u71 Z1991 71),(R u120 Z2903 120)⟩,⟨⟨(R u90 Z457 90),Z4026,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u91 Z1411 91),(R Z2272 u112 112),Z3339⟩,⟨⟨(R u70 Z667 70),Z4157,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u32 Z1611 32) u64 64),(R u121 (R u113 Z2523 113) 121),Z3613⟩,⟨(R u91 Z926 91),Z1812,(R u113 Z2733 113),Z3806⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3959,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z3095⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,(R Z1451 u61 61),(R u48 (R u46 Z2333 46) 48),Z3412⟩,⟨(R u71 Z721 71),Z1693,(R u113 Z2571 113),Z3645⟩,⟨(R Z977 u52 52),Z1847,(R u120 Z2780 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R Z1903 u69 69),Z2823⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2169 u110 110) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R u90 Z1513 90),(R u48 Z2390 48),Z3489⟩,⟨(R u1 Z798 1),Z1744,Z2676,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3920,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),Z1958,Z2850⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2251,Z3318⟩,⟨⟨(R Z627 u69 69),Z4135,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1571 91),(R Z2429 u112 112),Z3550⟩,⟨(R u90 Z873 90),Z1775,Z2693,Z3778⟩⟩,⟨⟨⟨Z189,Z3941,Z189,Z189⟩,(R u70 Z1102 70),(R u71 Z2000 71),(R u120 Z2908 120)⟩,⟨⟨(R u90 Z466 90),Z4031,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1421,(R u46 Z2278 46),Z3372⟩,⟨⟨(R Z682 u110 110),Z4165,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u1 Z1644 1),(R u121 (R u113 Z2531 113) 121),Z3618⟩,⟨(R u91 Z933 91),(R (R Z1825 u44 44) u52 52),(R Z2750 u125 125),Z3817⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3965,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z2075,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z527,Z4083,Z527,Z527⟩,Z1457,(R u48 (R u46 Z2340 46) 48),Z3422⟩,⟨(R u71 Z729 71),Z1705,Z2583,Z3654⟩,⟨Z981,Z1851,Z2787,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u6 Z1915 6),(R Z2831 u56 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3993,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2193 u44 44) u59 59),Z3247⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,(R u90 Z1525 90),Z2395,Z3501⟩,⟨(R u1 Z809 1),Z1748,Z2681,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),(R u7 Z1968 7),(R u120 Z2890 120)⟩,⟨⟨Z434,Z4013,Z434,Z434⟩,(R u32 Z1394 32),Z2258,Z3323⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,Z1576,(R Z2433 u112 112),Z3559⟩,⟨(R u90 Z886 90),Z1783,Z2704,Z3786⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3945,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1113 7),Z2005,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,Z1431,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3378⟩,⟨(R u7 Z695 7),(R u1 Z1655 1),Z2560,Z3625⟩,⟨Z947,Z1830,Z2760,Z3830⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3969,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z3158⟩,⟨⟨Z548,Z4088,Z548,Z548⟩,(R (R Z1477 u89 89) u125 125),(R u48 (R u46 Z2345 46) 48),Z3432⟩,⟨(R u32 Z742 32),Z1716,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3661⟩,⟨Z989,Z1869,(R u120 Z2792 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u46 (R u6 Z1925 6) 46),(R u120 Z2837 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1321 90) u122 122),Z2203,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z610,Z4125,Z610,Z610⟩,(R u32 Z1536 32),Z2401,Z3515⟩,⟨(R u113 (R u65 Z828 65) 113),Z1754,(R u120 Z2685 120),Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R u7 Z1976 7),(R u120 Z2897 120)⟩,⟨⟨(R u90 Z450 90),Z4021,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u91 (R u90 Z1404 90) 91),Z2265,Z3331⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4152,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1601 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3598⟩,⟨Z902,Z1795,(R (R Z2725 u49 49) u61 61),Z3792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3955,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),Z2038,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,Z1439,(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨(R u7 Z704 7),(R u113 (R u65 Z1676 65) 113),(R (R Z2566 u49 49) u58 58),Z3635⟩,⟨Z963,Z1837,Z2771,Z3854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3975,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1174 32),(R u46 Z2122 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z553 u44 44),Z4104,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1483 32),Z2382,Z3437⟩,⟨(R u32 Z751 32),Z1727,(R (R Z2620 u49 49) u59 59),Z3689⟩,⟨Z999,Z1879,Z2797,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z1892,Z2819⟩,⟨⟨(R u71 Z312 71),Z3980,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3231⟩,⟨⟨Z575,Z4111,Z575,Z575⟩,(R u32 Z1497 32),(R u48 Z2387 48),Z3446⟩,⟨(R (R Z791 u96 96) u112 112),Z1741,Z2639,Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3917,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R u70 Z1947 70),Z2846⟩,⟨⟨(R u1 Z383 1),Z4004,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2220 u105 105) u123 123),(R u120 Z3301 120)⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1549,Z2424,Z3534⟩,⟨Z849,Z1768,(R u120 Z2690 120),Z3763⟩⟩,⟨⟨⟨Z164,Z3937,Z164,Z164⟩,(R u70 Z1097 70),(R u71 Z1993 71),(R u120 Z2905 120)⟩,⟨⟨(R u90 Z459 90),Z4027,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1415 90),(R Z2274 u112 112),Z3341⟩,⟨⟨(R u70 Z670 70),Z4159,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u32 Z1612 32) u64 64),(R u121 (R u113 Z2525 113) 121),Z3614⟩,⟨Z928,(R (R Z1820 u44 44) u52 52),Z2736,Z3810⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3960,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z3096⟩,⟨⟨(R u91 Z516 91),Z4079,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1452 u61 61),(R u46 Z2335 46),Z3413⟩,⟨(R u71 Z723 71),Z1696,(R u113 Z2573 113),Z3647⟩,⟨Z978,Z1848,(R u120 Z2781 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R Z1904 u69 69),Z2824⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3988,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1306 90),Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z580,Z4116,Z580,Z580⟩,(R u90 Z1514 90),(R u48 Z2392 48),Z3491⟩,⟨(R u1 Z800 1),Z1745,(R u120 Z2678 120),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3921,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2858⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4010,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1375,Z2252,Z3319⟩,⟨⟨(R Z628 u69 69),Z4137,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1572 91),(R Z2430 u112 112),Z3553⟩,⟨Z875,Z1777,Z2697,Z3780⟩⟩,⟨⟨⟨Z190,Z3942,Z190,Z190⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R u120 Z2909 120)⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,Z1428,(R u46 Z2285 46),Z3373⟩,⟨⟨Z686,Z4166,Z686,Z686⟩,(R u1 Z1647 1),(R u121 (R u113 Z2532 113) 121),Z3619⟩,⟨(R u91 Z935 91),Z1826,Z2753,Z3820⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3966,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,Z1462,(R u48 (R u46 Z2341 46) 48),Z3424⟩,⟨(R u71 Z730 71),Z1707,Z2586,Z3656⟩,⟨Z982,Z1852,Z2788,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u46 (R u6 Z1920 6) 46),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3994,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2194 u44 44) u59 59),Z3257⟩,⟨⟨(R Z601 u5 5),Z4121,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1526 90),Z2396,Z3505⟩,⟨(R Z814 u49 49),Z1749,Z2682,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),(R u7 Z1971 7),(R u120 Z2891 120)⟩,⟨⟨(R Z442 u26 26),Z4014,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1395,Z2259,Z3324⟩,⟨⟨(R u6 Z641 6),Z4148,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1578 91),(R u48 (R u46 Z2437 46) 48),Z3560⟩,⟨(R u90 Z889 90),Z1786,Z2710,Z3787⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3946,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z2011,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z495 u27 27),Z4039,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1433,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3380⟩,⟨(R u7 Z697 7),(R Z1661 u49 49),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3629⟩,⟨Z951,Z1832,Z2761,Z3833⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3970,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u57 Z2083 57),(R u46 Z3178 46)⟩,⟨⟨(R Z550 u44 44),Z4089,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R u46 Z2346 46),Z3433⟩,⟨(R u32 Z745 32),Z1718,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3663⟩,⟨Z993,(R Z1874 u5 5),(R u120 Z2793 120),Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3911,Z35,Z35⟩,Z1048,(R u70 Z1935 70),(R u120 Z2838 120)⟩,⟨⟨Z368,Z3998,Z368,Z368⟩,(R u91 Z1353 91),Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,(R u32 Z1537 32),Z2419,Z3517⟩,⟨(R u65 Z830 65),Z1757,(R u120 Z2686 120),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨Z451,Z4022,Z451,Z451⟩,(R u91 (R u90 Z1405 90) 91),Z2269,Z3333⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4153,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1608 32),(R u121 (R u113 Z2516 113) 121),Z3602⟩,⟨Z905,Z1798,(R (R Z2726 u49 49) u61 61),Z3801⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3956,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u120 Z2043 120),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z506 91),Z4045,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1440,(R u48 (R u46 Z2330 46) 48),Z3386⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3637⟩,⟨(R Z973 u52 52),Z1839,(R Z2776 u56 56),Z3858⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3976,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1186 u56 56),(R u46 Z2135 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3439⟩,⟨(R u48 (R u32 Z755 32) 48),Z1730,(R u113 Z2623 113),Z3690⟩,⟨Z1000,Z1880,Z2804,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1006,Z1895,Z2820⟩,⟨⟨(R u71 Z313 71),Z3981,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z577,Z4112,Z577,Z577⟩,(R Z1506 u26 26),(R u48 Z2388 48),Z3486⟩,⟨Z792,Z1742,(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3918,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),(R u70 Z1950 70),Z2847⟩,⟨⟨(R u65 Z396 65),Z4005,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2221 u123 123),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,Z1550,Z2425,Z3545⟩,⟨Z858,Z1769,(R u120 Z2691 120),Z3775⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R u120 Z2906 120)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R u90 Z1416 90),(R Z2275 u112 112),Z3353⟩,⟨⟨(R u70 Z673 70),Z4160,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 Z1613 32) u64 64),(R u121 (R u113 Z2528 113) 121),Z3615⟩,⟨(R u91 Z929 91),(R (R Z1823 u44 44) u52 52),(R u113 Z2738 113),Z3811⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3961,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z3097⟩,⟨⟨(R u91 Z519 91),Z4080,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1453 u61 61),(R u46 Z2337 46),Z3415⟩,⟨(R u71 Z726 71),Z1701,(R u113 Z2577 113),Z3651⟩,⟨Z979,Z1849,(R u120 Z2782 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3991,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1307 90),Z2181,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z590,Z4117,Z590,Z590⟩,Z1516,Z2393,Z3495⟩,⟨(R u1 Z804 1),Z1746,(R u120 Z2679 120),Z3721⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R u6 Z1071 6),(R u7 Z1965 7),(R u120 Z2886 120)⟩,⟨⟨Z421,Z4011,Z421,Z421⟩,(R u32 Z1392 32),Z2253,Z3320⟩,⟨⟨(R Z630 u69 69),Z4138,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1573 91),(R Z2431 u112 112),Z3555⟩,⟨(R u90 Z880 90),Z1778,Z2700,Z3782⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3943,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,(R u71 Z2003 71),(R u120 Z2910 120)⟩,⟨⟨Z474,Z4036,Z474,Z474⟩,Z1429,(R Z2302 u61 61),Z3375⟩,⟨⟨(R u7 Z691 7),Z4167,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1649 1),(R u113 Z2537 113),Z3620⟩,⟨(R u91 Z939 91),Z1827,Z2758,Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3967,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u57 Z2078 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z533,Z4085,Z533,Z533⟩,Z1468,(R u48 (R u46 Z2342 46) 48),Z3425⟩,⟨(R u71 Z732 71),Z1710,(R Z2593 u122 122),Z3658⟩,⟨Z984,Z1860,(R u120 Z2790 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u6 Z1921 6),(R u120 Z2835 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3995,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2195 u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4122,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1531 u96 96),Z2398,Z3510⟩,⟨(R u65 Z821 65),Z1751,Z2683,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),(R u7 Z1973 7),(R u120 Z2893 120)⟩,⟨⟨(R Z446 u26 26),Z4015,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R Z1399 u26 26) u27 27),Z2263,Z3327⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4150,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u91 Z1579 91),(R u48 (R u46 Z2439 46) 48),Z3581⟩,⟨Z894,Z1789,(R (R Z2721 u49 49) u61 61),Z3789⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3951,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u48 Z2016 48),Z3052⟩,⟨⟨(R Z500 u27 27),Z4041,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1434,(R (R Z2326 u110 110) u125 125),Z3382⟩,⟨(R u7 Z700 7),(R u65 Z1670 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3632⟩,⟨Z952,Z1833,Z2762,Z3835⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3973,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2086,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4102,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R u46 Z2348 46),Z3434⟩,⟨(R u48 Z746 48),Z1721,(R (R Z2617 u49 49) u52 52),Z3665⟩,⟨Z995,(R Z1875 u5 5),(R u120 Z2794 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3912,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),(R u70 Z1938 70),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z370 1),Z4001,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1354 91),Z2214,Z3291⟩,⟨⟨Z613,Z4127,Z613,Z613⟩,(R u32 Z1538 32),Z2420,Z3519⟩,⟨(R u113 (R u65 Z834 65) 113),Z1758,Z2687,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3934,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u7 Z1978 7),(R u120 Z2900 120)⟩,⟨⟨(R u90 Z453 90),Z4023,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u91 Z1409 91),(R Z2270 u112 112),Z3335⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u32 Z1609 32) u64 64),(R u121 (R u113 Z2519 113) 121),Z3603⟩,⟨(R Z919 u27 27),Z1799,(R u113 Z2727 113),Z3803⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3957,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u120 Z2049 120),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u91 Z510 91),Z4046,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1445,(R u48 (R u46 Z2331 46) 48),Z3388⟩,⟨(R u71 Z714 71),(R u113 (R u65 Z1682 65) 113),(R u113 Z2568 113),Z3641⟩,⟨(R Z975 u52 52),Z1840,(R Z2777 u56 56),Z3859⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3977,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1193 120),(R (R Z2141 u44 44) u58 58),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3441⟩,⟨(R u48 (R u32 Z758 32) 48),Z1731,(R u113 Z2624 113),Z3696⟩,⟨Z1001,Z1883,Z2806,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454614 ok2454614)
