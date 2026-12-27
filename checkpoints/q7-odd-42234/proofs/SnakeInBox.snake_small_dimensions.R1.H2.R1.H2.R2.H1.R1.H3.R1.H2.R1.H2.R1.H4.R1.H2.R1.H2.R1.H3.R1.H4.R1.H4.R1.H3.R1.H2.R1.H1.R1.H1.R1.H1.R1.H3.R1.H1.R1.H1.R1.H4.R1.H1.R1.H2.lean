import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2477894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 10200743953) (lf 3422855203) (lf 3422855203)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 647215) (lf 3375425) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 84023517546404981246148614) (lf 3424613) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366241058964) (lf 139653412798566) (lf 103366241058964) (lf 103366241058964)) (lf 14027448523) (lf 8523735147)) (node (node (lf 981871590655615122) (lf 1187973) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 52233044189259) (lf 1720444884026638398))) (node (node (node (lf 873787397950718084) (lf 3326241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778363941) (lf 1835025) (lf 6778363941) (lf 6778363941)) (lf 1026932878448541828) (lf 15101272273)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 13422461000) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 58830516477995)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168982) (lf 123709085573325) (lf 140203773485287)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 999920078253801626) (lf 16913465568))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 102264782405656) (lf 6912598055) (lf 6912598055)) (lf 118210990497987) (lf 55531981545509)) (node (node (lf 1237139) (lf 3244369) (lf 1237139) (lf 1237139)) (node (lf 12819226791) (lf 16643981396) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 1941613)) (node (node (lf 101715094446217) (lf 3539315) (lf 101715094446217) (lf 101715094446217)) (lf 33539064422427) (lf 186922681532436) (lf 24696963152)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 139103053766813) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 3408183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 162730271342600) (lf 117659824472116) (lf 162730271342600) (lf 162730271342600)) (lf 44535120437257) (lf 61029808365639)) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 50029859659795) (lf 3506557) (lf 50029859659795) (lf 50029859659795)) (lf 103366643761306) (lf 999917878962077846) (lf 68726792364093)) (node (node (lf 1318945) (lf 14630469639) (lf 1318945) (lf 1318945)) (lf 21475328032) (lf 12913148743045081579550) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 12214255633) (lf 6644097059) (lf 6644097059)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 1695889) (lf 3506497) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 139650191573046) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (lf 13893198023) (lf 7449927759)) (node (node (lf 2214830107) (lf 12080685108) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 1558297154291458074) (lf 17114718399))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 1204243) (lf 3424585) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 13355938164705535279146)) (node (node (lf 1261025489527685140) (lf 3342703) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974297) (lf 1008921229322190992) (lf 140203773485231)) (node (node (lf 12684894365) (lf 15301910628) (lf 12684894365) (lf 12684894365)) (lf 8523341883) (lf 51133398294557) (lf 3219847))) (node (node (node (lf 4899151881) (lf 3440943) (lf 4899151881) (lf 4899151881)) (node (lf 88859811120685952352403462) (lf 119856968712216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127008023060679) (lf 1603336999258325028)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879694480) (lf 15034138710) (lf 11879694480) (lf 11879694480)) (lf 6241787981) (lf 7315742765)) (node (node (lf 7969714099905612644488) (lf 3424633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 52232641372183) (lf 2039929)) (node (node (lf 86441664369572614550798358) (lf 12080021511) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866527) (lf 1008927827197264028) (lf 3293449))) (node (node (node (lf 1286277) (lf 3522871) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 1477224663142137864) (lf 1612349146651181126)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 15705309290) (lf 33538661720085) (lf 33538661720085)) (lf 1695823) (lf 130307900350637)) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124077) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5033746499) (lf 123710025195727) (lf 3490067)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 97926090784102505085681668) (lf 15101321437)) (node (node (lf 1433759) (lf 3424579) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 58829979623499) (lf 136355080093896)) (node (node (lf 100615985488019) (lf 3506535) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 16040714439) (lf 69826438324327)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 122610379350219) (lf 17114833145))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 16643981329) (lf 810742502000967812) (lf 810742502000967812)) (lf 47834057990211) (lf 7181492323)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 138551887888456) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (lf 101717040857240) (lf 1761475) (lf 1144045712696983726)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341871) (lf 68725718556701) (lf 3293443))) (node (node (node (lf 900799099506311300) (lf 3309875) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875364007) (lf 128653061865496) (lf 127005875364007) (lf 127005875364007)) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 3539321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834533905444192282) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 14966595743) (lf 12482723847) (lf 14966595743) (lf 14966595743)) (lf 1144019321196298414) (lf 1826911) (lf 3244301))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 110514274869385) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3277151) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 126459138850916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 123709622395033) (lf 16980484285)) (node (node (lf 123705863938201) (lf 15704342535) (lf 123705863938201) (lf 123705863938201)) (lf 13356277955) (lf 140202833862871) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 14362001425) (lf 3557072931) (lf 3557072931)) (lf 125907840311491) (lf 15101305049)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 11068532865973856059428) (lf 128655343566906) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 7895918115861830975622) (lf 3441003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 5436465225) (lf 69826438324271)) (node (node (lf 6241361941) (lf 1089620) (lf 6241361941) (lf 6241361941)) (lf 1135011022429913260) (lf 14967070923) (lf 139654890193120))) (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 17046683665) (lf 3154436131) (lf 3154436131)) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567594852390) (lf 1835092) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1053962173263995074) (lf 130857723322538)) (node (node (lf 101715631349911) (lf 3391859) (lf 101715631349911) (lf 101715631349911)) (lf 1531963) (lf 119861130313874) (lf 7449976913)) (node (node (lf 4228128799) (lf 16912523388) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 123709890977997) (lf 3449251))) (node (node (node (lf 237573) (lf 3473717) (lf 237573) (lf 237573)) (node (lf 1035927981531652230) (lf 100067638165556) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1646665) (lf 127558718357668)) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 125358956118106) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 7315693613)) (node (node (lf 32437539397651) (lf 3391869) (lf 32437539397651) (lf 32437539397651)) (lf 105015911211163) (lf 14967038151) (lf 16711884985)) (node (node (lf 12819095703) (lf 688135) (lf 12819095703) (lf 12819095703)) (lf 21475344444) (lf 69825364451407) (lf 3162383))) (node (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 47832446984211) (lf 3228003) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 1135037413930401964)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 4094074925) (lf 1008925627905540248) (lf 69826438225983)) (node (node (lf 1008894837687255184) (lf 16912449543) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630403) (lf 122610245099727) (lf 3227927))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 10201735192) (lf 6644080675) (lf 6644080675)) (lf 46734412128323) (lf 140202699579551)) (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 128655075131446) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 84023517546408279781031942) (lf 3457381) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 7449960527)) (node (node (lf 981886983818403986) (lf 10200743941) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 52233044189211) (lf 1720444884026638398))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 6778429477) (lf 1835153) (lf 6778429477) (lf 6778429477)) (lf 1026932878649892996) (lf 15101272225)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 13745439023113) (lf 3162479) (lf 13745439023113) (lf 13745439023113)) (lf 101167352037526) (lf 123709085573321) (lf 131407411994831)) (node (node (lf 12684861595) (lf 1835013) (lf 12684861595) (lf 12684861595)) (lf 4228341815) (lf 1810525) (lf 3162371))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 6912663591) (lf 109961363914776) (lf 6912663591) (lf 6912663591)) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 1269907) (lf 3342673) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 16912449620) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 7315742821)) (node (node (lf 119309428007061) (lf 3252619) (lf 119309428007061) (lf 119309428007061)) (lf 34638576115755) (lf 1531274456545656852) (lf 24696946768)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 1286289) (lf 3424567) (lf 1286289) (lf 1286289)) (node (lf 162730271342600) (lf 119858847760436) (lf 162730271342600) (lf 162730271342600)) (lf 1477224663142154308) (lf 61029808365607)) (node (node (lf 702645114753925252) (lf 3539291) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33538661834789) (lf 139652607492186) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 104466155389082) (lf 123709622509769) (lf 208915598770268)) (node (node (lf 2214846493) (lf 14630838362) (lf 2214846493) (lf 2214846493)) (lf 1597507) (lf 12913288357382577569822) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 12215001142) (lf 3422904355) (lf 3422904355)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (lf 14966972619) (lf 7449927727)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 1558296054712582170) (lf 17114587327))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 47834058006599) (lf 7181475939)) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 129207314784459) (lf 13355929156955920744490)) (node (node (lf 1261021641035644936) (lf 3375473) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297269) (lf 1008921229322158224) (lf 140203773452495)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 4228309039) (lf 68725718605901) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 15033630744) (lf 100617059360931) (lf 100617059360931)) (lf 127007486173379) (lf 1603340847750348836)) (node (node (lf 29139004465171) (lf 3473749) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879678096) (lf 125358687682646) (lf 11879678096) (lf 11879678096)) (lf 7315529805) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455804051482) (lf 188022797295686) (lf 3080313)) (node (node (lf 10805829787) (lf 12080701492) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 1135030266232520860) (lf 3326217))) (node (node (node (lf 1417349) (lf 3359035) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 114912455614661) (lf 1612349146651181094)) (node (node (lf 30238247673875) (lf 3342685) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387141674136125476) (lf 16644833400) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 5436465227) (lf 139104127639757)) (node (node (lf 10404369013426501156891) (lf 3441023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124061) (lf 119311441666201) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 15301927012) (lf 88521357631641) (lf 88521357631641)) (lf 6644359235) (lf 140202833862875) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 13422960712) (lf 11476983971) (lf 11476983971)) (lf 97926681079912863791333380) (lf 15101321433)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 15033909306) (lf 4094009381) (lf 4094009381)) (lf 50033081278531) (lf 136355080077512)) (node (node (lf 118209782145171) (lf 3539303) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 16040845519) (lf 61030076833871)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 14832853195) (lf 17114833121))) (node (node (node (lf 1613957) (lf 3375401) (lf 1613957) (lf 1613957)) (node (lf 1026915284114751620) (lf 16644186232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 136351858475188) (lf 1761427) (lf 1076488969238724782)) (node (node (lf 1302559) (lf 16643981317) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 12839352759550854397980) (lf 3326211))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 819750800901554310) (lf 136349643374616) (lf 819750800901554310) (lf 819750800901554310)) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 138552827412566) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 68726792478765)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 1144019321196298398) (lf 52232909938767) (lf 3260685))) (node (node (node (lf 1679533) (lf 3195197) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387141674136010772) (lf 128658162139236) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5302214727) (lf 1135037413930598604)) (node (node (lf 102814874558611) (lf 57349) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 136904298930329) (lf 16980353213)) (node (node (lf 725166411895472272) (lf 15704580202) (lf 725166411895472272) (lf 725166411895472272)) (lf 13624713411) (lf 123710025162911) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 6778298403) (lf 14362484822) (lf 6778298403) (lf 6778298403)) (lf 125907840344261) (lf 123709890961569)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 59930565173291)) (node (node (lf 7896026202252887867526) (lf 3457387) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107859607) (lf 5436448841) (lf 69826438291535)) (node (node (lf 6241624093) (lf 14362001413) (lf 6241624093) (lf 6241624093)) (lf 1135011022429913244) (lf 14967070875) (lf 17047716088))) (node (node (node (lf 319495) (lf 3506473) (lf 319495) (lf 319495)) (node (lf 3691307043) (lf 17046839422) (lf 3691307043) (lf 3691307043)) (lf 98531217821735768226848774) (lf 106993846205060452603936802)) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 15301640276) (lf 11745452199) (lf 11745452199)) (lf 1053962173398212802) (lf 1071986469458493610)) (node (node (lf 101715094462601) (lf 3424627) (lf 101715094462601) (lf 101715094462601)) (lf 34638710399019) (lf 51132995510293) (lf 202317522370640)) (node (node (lf 6375612447) (lf 17046683653) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 139103322218715) (lf 3482023))) (node (node (node (lf 368669) (lf 3506485) (lf 368669) (lf 368669)) (node (lf 2617548809) (lf 102266661453876) (lf 2617548809) (lf 2617548809)) (lf 44535120453701) (lf 129757741613220)) (node (node (lf 83418980840616371454885892) (lf 3539287) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 8389501005)) (node (node (lf 50029725442067) (lf 3416479) (lf 50029725442067) (lf 50029725442067)) (lf 104466222637226) (lf 14967038103) (lf 136904835801273)) (node (node (lf 14966579351) (lf 1106004) (lf 14966579351) (lf 14966579351)) (lf 175926021685280) (lf 69825364451359) (lf 3211535))) (node (node (node (lf 647185) (lf 3309887) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035269) (lf 130857454854342)) (node (node (lf 47832447049751) (lf 3309923) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524836) (lf 128658296356966) (lf 103366442524836) (lf 103366442524836)) (lf 7449731143) (lf 1135037413527748780)) (node (node (lf 120409073901723) (lf 139269) (lf 120409073901723) (lf 120409073901723)) (lf 4094074909) (lf 1117015867454570648) (lf 210015244632158)) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (lf 1663171) (lf 140202699612375) (lf 3277079))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 55530505150531) (lf 9371954918371161194702)) (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 3506533) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307680295) (lf 138554169589866) (lf 34638307680295) (lf 34638307680295)) (lf 14966989007) (lf 7449960495)) (node (node (lf 981886983952621714) (lf 10201636888) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810909) (lf 1558297154291458122) (lf 1720444884026638398))) (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 15101206689)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 129206509478091) (lf 13355938164705535475754)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552431766) (lf 123709085556937) (lf 131407411994799)) (node (node (lf 14832345243) (lf 1835141) (lf 14832345243) (lf 14832345243)) (lf 4228341807) (lf 51133398294605) (lf 3187075))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 10201235480) (lf 56628540137507) (lf 56628540137507)) (lf 118211393167559) (lf 1603340847750594628)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 17046683732) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 8389501035)) (node (node (lf 101715631349897) (lf 3375481) (lf 101715631349897) (lf 101715631349897)) (lf 34638576050203) (lf 1531274456545656852) (lf 811059)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 1417361) (lf 3473719) (lf 1417361) (lf 1417361)) (node (lf 19864535048) (lf 15033860148) (lf 19864535048) (lf 19864535048)) (lf 1477220814650114056) (lf 56631493189671)) (node (node (lf 810731505810817156) (lf 3178845) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 15302656100) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 139104127639781)) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 136904298930391) (lf 208915598770236)) (node (node (lf 2214846489) (lf 1835015) (lf 2214846489) (lf 2214846489)) (lf 4765294659) (lf 12913288357382309134366) (lf 3358995)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 12482723857) (lf 6644129827) (lf 6644129827)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 12482936890) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 136355080093924)) (node (node (lf 118208171548823) (lf 3424615) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396149973036711974) (lf 139654889193596) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 16040714443) (lf 8523735119)) (node (node (lf 4093878299) (lf 12214902838) (lf 4093878299) (lf 4093878299)) (lf 139100906021045) (lf 1558297154224209946) (lf 140203773386943))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 56630151028807) (lf 6778806339)) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 13355938164155175485482)) (node (node (lf 1261025489527685128) (lf 3408241) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297241) (lf 1008921229187940496) (lf 140203773452463)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 4228309023) (lf 68725718605853) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 3522863) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 46731190509587) (lf 3490133) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 3473785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 188022797295638) (lf 3080313)) (node (node (lf 10805829783) (lf 12214255623) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 1135028616763637916) (lf 3178765))) (node (node (node (lf 1679493) (lf 3391803) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 119310502125765) (lf 1612345298024710182)) (node (node (lf 47830433718291) (lf 3162463) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674136125460) (lf 16913268860) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (lf 8389107771) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 6644392003) (lf 123710025195679) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 688145) (lf 93469629776035) (lf 93469629776035)) (lf 112713432342723) (lf 15101321425)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 125356808634426) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 1925227)) (node (node (lf 118209782210711) (lf 3359083) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 6241394717) (lf 13422862408) (lf 6241394717) (lf 6241394717)) (lf 139100905971869) (lf 14832853147) (lf 17114800353))) (node (node (node (lf 1105927) (lf 3408169) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049348) (lf 16912449553) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 3422773267) (lf 3244363) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 14362001492) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 119307280507029) (lf 3539313) (lf 119307280507029) (lf 119307280507029)) (lf 136351858475160) (lf 1794243) (lf 1144045712696787118)) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 12839492372788973043740) (lf 3350935))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 138548666662936) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8486466154191170060422) (lf 129757943210180)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 8389501029)) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559963) (lf 14564384967) (lf 16712016089)) (node (node (lf 12819095707) (lf 13422362631) (lf 12819095707) (lf 12819095707)) (lf 1144019321196232862) (lf 69825364451415) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906183) (lf 131407277777063)) (node (node (lf 30238650327059) (lf 3342687) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 1135037413930598572)) (node (node (lf 120409073885339) (lf 1105925) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 136903761928345) (lf 139104060407996)) (node (node (lf 1008894837821505680) (lf 16643981319) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1614019) (lf 140202833862863) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 918844288368394372) (lf 15101305041)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 61030076801099)) (node (node (lf 7896026205551422750854) (lf 3195245) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 85837127663781805736280084) (lf 14362386518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022429847708) (lf 122610245001371) (lf 17047716064))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 98966247473176) (lf 6912532515) (lf 6912532515)) (lf 98531217821735768159698950) (lf 1876069)) (node (node (lf 1220755) (lf 3178833) (lf 1220755) (lf 1220755)) (node (lf 12819226795) (lf 15435874388) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 129758144315562)) (node (node (lf 119309428007063) (lf 3473779) (lf 119309428007063) (lf 119309428007063)) (lf 33539064487979) (lf 186923151433796) (lf 24696963180)) (node (node (lf 2080595991) (lf 17046741118) (lf 2080595991) (lf 2080595991)) (lf 69823216672799) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 630813) (lf 3522869) (lf 630813) (lf 630813)) (node (lf 162730271342600) (lf 109963242962996) (lf 162730271342600) (lf 162730271342600)) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 8389500973)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 14430036119) (lf 136904768684216)) (node (node (lf 14966841503) (lf 14362001415) (lf 14966841503) (lf 14966841503)) (lf 175926021685280) (lf 69825364418639) (lf 3244303))) (node (node (node (lf 385055) (lf 3326271) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 15033876534) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906181) (lf 130857454854310)) (node (node (lf 84022336846697872777953286) (lf 3375461) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366442524820) (lf 136354877866086) (lf 103366442524820) (lf 103366442524820)) (lf 7449862223) (lf 1957999)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (lf 8389107765) (lf 1117012018962432152) (lf 210015244632126)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 140202699612367) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 12080783412) (lf 3422871587) (lf 3422871587)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 138550679928886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 100615582834835) (lf 3539301) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680279) (lf 139653681234026) (lf 34638307680279) (lf 34638307680279)) (lf 16040730831) (lf 8523735143)) (node (node (lf 1286173) (lf 12080021509) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 12765570287955624935450) (lf 17114718431))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 15302008932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 47833655337027) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3408201) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 15034024008) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 109411845445267746617638954)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 941365585509941392) (lf 140203773485263)) (node (node (lf 10805813397) (lf 15301640197) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 68725718605909) (lf 3195139))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (lf 127007486189767) (lf 1603340847750594596)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 7315742797)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94902964506261946789871642) (lf 1761367) (lf 24831082546)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 1135030266232520908) (lf 3227913))) (node (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 19864518664) (lf 125356405981236) (lf 19864518664) (lf 19864518664)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 810733704834072708) (lf 3195229) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140480991253) (lf 15436873830) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124085) (lf 123709622509721) (lf 208915598639164)) (node (node (lf 2214830105) (lf 1835143) (lf 2214830105) (lf 2214830105)) (lf 5033730115) (lf 123710025195735) (lf 3424531)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 9371950412022486253726)) (node (node (lf 1695879) (lf 3391811) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 117660227125306) (lf 4094009387) (lf 4094009387)) (lf 50033081294923) (lf 128108541542600)) (node (node (lf 118209782161559) (lf 3457383) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 14966972615) (lf 8523735087)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 14967087323) (lf 140203706269886))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 15704662122) (lf 125906229502117) (lf 125906229502117)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 3422724115) (lf 3539273) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 136352864600136) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 1261025489527668744) (lf 3441009) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280857) (lf 1794263) (lf 1144045712696983758)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 8523341879) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 7379382255801213173892) (lf 3277107) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 128657222615126) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 3506553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584825526706189451290) (lf 188022327394326) (lf 3080313)) (node (node (lf 12819112095) (lf 12214919222) (lf 12819112095) (lf 12819112095)) (lf 860289795624386718) (lf 1135030266232406172) (lf 3195149))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128106595147973) (lf 1612349146650951718)) (node (node (lf 30238650343447) (lf 3211615) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 17047486590) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6376005711) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504365) (lf 136904298930377) (lf 16980484317)) (node (node (lf 123705863954585) (lf 15436144742) (lf 123705863954585) (lf 123705863954585)) (lf 11880144576919061954627) (lf 123710025162959) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1187924) (lf 1351717) (lf 1351717)) (lf 125907571876035) (lf 15101321377)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 61030211084387)) (node (node (lf 6715326495144419672198) (lf 3391851) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091751) (lf 1712209) (lf 69826438324303)) (node (node (lf 4093878293) (lf 688133) (lf 4093878293) (lf 4093878293)) (lf 851282596235411612) (lf 121510733373595) (lf 16980582625))) (node (node (node (lf 73735) (lf 3424553) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 16912621692) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 10109040946669330530323) (lf 3342667) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7449600047) (lf 14630469716) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 88520954929289) (lf 3359091) (lf 88520954929289) (lf 88520954929289)) (lf 136351858458776) (lf 1794195) (lf 1144045712428351662)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 12839492372788972978204) (lf 3416479))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8486466157489704943750) (lf 129757943210148)) (node (node (lf 83417800140907063963435012) (lf 3473751) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 15034171482) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 7315693645)) (node (node (lf 50029859676187) (lf 3375485) (lf 50029859676187) (lf 50029859676187)) (lf 103916399583387) (lf 14564384919) (lf 16712016057)) (node (node (lf 14966579355) (lf 13422878792) (lf 14966579355) (lf 14966579355)) (lf 1144019320927797406) (lf 52232909938719) (lf 3326221))) (node (node (node (lf 253969) (lf 3162431) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 12214501430) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147913) (lf 128108608413863)) (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 138553766936676) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 1067481769849749676)) (node (node (lf 102815008776339) (lf 1089543) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860061) (lf 1117015867454570696) (lf 2089087)) (node (node (lf 1008894837821472912) (lf 16644104312) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13624729795) (lf 140202833862815) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 3557138469) (lf 14630920282) (lf 3557138469) (lf 3557138469)) (lf 1026930679425286276) (lf 15101304993)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (lf 12175328519692063694914) (lf 61030076801067)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 104465954168998) (lf 114912858317001) (lf 110621361574202983892762670)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 1135011022027194524) (lf 14698504347) (lf 17047683296))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 3691372583) (lf 100065759117336) (lf 3691372583) (lf 3691372583)) (lf 113812943986883) (lf 59930162520101)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 15704342612) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 130857655943338)) (node (node (lf 101715631349909) (lf 3506547) (lf 101715631349909) (lf 101715631349909)) (lf 33539064487963) (lf 186923151433748) (lf 202317522370640)) (node (node (lf 4228112411) (lf 139271) (lf 4228112411) (lf 4228112411)) (lf 96114251522628260181950494) (lf 139103053766861) (lf 3547567))) (node (node (node (lf 630829) (lf 3359031) (lf 630829) (lf 630829)) (node (lf 19864535076) (lf 12080283700) (lf 19864535076) (lf 19864535076)) (lf 44535120453641) (lf 1892455)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 92484965266054652776169490) (lf 136354072559706) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 32437673615379) (lf 3473789) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844155546) (lf 122609976533143) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 14362402902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 21475344416) (lf 69825364418591) (lf 3260687))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 125356540198966) (lf 129204361715875) (lf 129204361715875)) (lf 128106595131529) (lf 127558852591782)) (node (node (lf 84023517438318590189256710) (lf 3391845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101167217803412) (lf 138553901154406) (lf 101167217803412) (lf 101167217803412)) (lf 100949364644900102929465414) (lf 7449960551)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 1794139) (lf 210015244501054)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 46734143692867) (lf 140202699612319) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2477894 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x306c5cf87f5074208dc3d2881900b120de5ca88fc80b3000c02c897b0052009413188370f7222141ef81b703d1240e63c89aa8f77240c3be87bb12d931061d78003130615b4074897d12ea00a4012802304ce20cc41b87c10f7225944428c4107be014463dc1e1029d31e663289a698cf08dc3374c4b8a42139a439c95510e52d365a688e6981318c4603c42f0cd1000e0018bb3136523b62778c4a918f254c47647e391ea1ed604187b50fc522b61b9834a8007000c07980e9118d1ef60158025106620ec3e087bd12ca22b43bf854908c9231e4c58029004a268c3cb89b7180e261c5cf8237132e301460488c6980f00a4013802506fa0bcc610885507421edc41a83270f5b08dc131425d87e2114a081c3af0642262a001cbff0006070c1d0899b01d225ec0008973075e0ec44c581030ff20c9c3d682370fba097404187c118ce259460f8c071355307e38d877a961f0b34177400397fe266c001899713461e5c4db8c05118a1f044b288dd12ea008c60f877d06da1bf4380898f135e14bc587899f1712169c63bc48d0b1531d6195875c98e705f41b1483d8f7e20f2603c9750046301a638c94b106d31be5e788fc98cf1764633425d80520094419825c98db077416083d498d7318c3b34c6997c62e4a633c52f133d319601580291781318e589885698c32c4c4644c5f8e0e3176314866898b718a43364c59980a265a62bc6290e0e19aa62ac3c506b9314e47f883498a3112433d4c4f8582025a5ffcbff13752d665ac8964989b31244414c4b89e21dea624c95b10a9311e5f6877a91ff256c47f4c45966620ca621c94f100b23dc4024c4198021dfc4d585d1187f11242b04c3d90be259c4404c3b8e9a30e63dc89489013254c4044c379292252c4424c3583ba0f5a619c77f09fa1df23edc08302d21f6c405c955101530c636a8b90985f1d3c616cbd10efd30ae2a584fb0ef530a6386877a984f0e341ae4c218052009c610483990720f643dd8886983f307c4634c258c62308e4a6890f0cd530861be82f310aa307e3db8c1d91060f6260dc32b064130661b68766982f1eec41c49378e8e214c4b38936982b0d941ec4c1386da0f62608c6f100e9303e4a38c0d92b625625d1c7b712b21d9a001c0031745302e42a8c098f6e20d412e4c07849e2c3a5bccb7912c9301601580270a81300e3e0896518031c1c3be4bff8f2a268a5d1c02b004e2ffc5d1883497ff00a4012825c97fb2ccc4294bfb8f6e242a5fccbab04c52ee65dc8838965b2cb442f4bf796e60baa42ec7bf10b92fd65f888c697e71f044b2877c97e31edc5f7c9470e9d2fb65e8874e97d71d444a3895b10aa0bba5f4c7bd11992f9e3db88ff0c912f9647e882f8f8220ba5f1c54117c3240c49988ca97bf23345eec8f710b52f6e4538bd992b6231a5ebcb6510b12f563838bd38ea61df45e8c945179f259c4b24bcd8daa269a5e5c66917932e544a24bc796ea1d425e2c949129624ba5e1c42d0cd12f063148648977b22ac5dcc933129920be49b87468f53250c4174003846e06f4074805912f600a4012800112e6000c079898b176626cc1338833106a1f043db896510aa2ef44c781671772202c19384e90f520e841e287db1376020c5dfc2b50ef92ef65cf8bb7130d2eee1a4886b8f8221aa5dcc32712fa25d41e183c1012d000e11b81bd01d201640148025000225cc001898b02061fdc3d4880b02ce2ecc4d98b9f130e2edc42a87b7106a099a5dbc2cf176b00a401382ee976700a4012826717572eac41c4bb188ca2ebe5d6883a800708dc0de8243047e000a5d6c7bd11592eae3dd894d0ea52e8621a854b09fa19a25cec8d5129625aa001c99b135625ec0158029004a000c4b98267107220ec3dd87bd129a22b45d08993173a1194041843d0fba22864a188a097432e6c5d04ba98ba610d42a54ba7884a19fa5d2c5a30b092e8e3db88c70a82265a5b9c75116e621525cec02b004a2e725d0c75313652e7e1958322973b1194276846897371124344867e973310d431887130cd12e5e167837305d52e564b38908972710343244b918c52191a5c7c2cd12ca25ac3e087b910a6220443182ed07b604841874b8d8cb2195c271841c96ff14445bf4b8b8e5a144404b4b8985061afa5c3c62b0d861a925c2c21706012e0e31586cb0d452e064ab891592ce24525bfc2c5012d2df637f8ae696f7097c4848b7992ce20ca5bbc6c315c92dd647f8b7392b6251a5b8c0fb01f22c6a5b7ca4b01a629925b6c865121f24cc4874b6b818a14fa5b4c2170cb52d9e1e486030f1d2d963dd890296c703cc1874b61881a14f25afc24306192d765ac88d096b71edc463853e96b31f044624b578462196a59ec00d044a2cf25aac5370a6a00825a9c5bf00e92d461c88b22969f1ae435f82a709b601d25a6c95510352d2e3ed87cf80c21ea43e74b498dfe19aa5a3c7a5019e1e8e3d1800c968b12cc35e4b43819e2d0606a8b3f801a2cf603087a312a61f3259dc00d117a2ce64a987a2966f1d441868b35928a2cce4b3885e9663020c28e8b27964e1f62597c8d1165b1f04595c9450e952ca64588b2792a622f2592c4250a952c8e37686eb00e92c861da877c963f1b5458ec37d0ec92c6e12282471633003404187a712aa1f6a58bc7db01052c563b18b138f722572588c3f30d6d2c3e29885330041) (ReplayFast.packedGroup 6 0x168c30c8795147625945098b55144e18a436a8dd30ec610944ae848312960ff4480864496ab1a2c2458489082e115a4b2c8c9145628ec3838dc71a52168c2178dd3144e25944b388c512ae14f43b183fd0d8219542c98d6a92cb234448489650a9e19bc3be80e9046e0c2c1d08327141523265118de51a52029c050898100ce168c2dd8a37142e2324509856f0912122c22183fd084237ac5aa48c99b8e34a43ca8a3b0b7628dc50b8de50a8e271404485a308b2379c37e8de3144e18643ae8b5512ba255c4a58967119225946ed877d14060ebc6ec4b55930227143b18cb30d82281c5aa86569bb726044e2853f0a7a034c1fe8ddb140d378e36a8de29bd7318429e4de9929623226f3c67b0a6a11426f2c5a30d0a1a245138a131b7a28dc36a8a171bc710346f0c53d1bbf2c5446447b78e761edc4964ddd929624026edc65916ab08b45aa4dd9865a282a400c94b1001372e6e5896c9b9f0ebc6e74dd786621d726e7c2cd1b9e32ca6eac0d312c232ca6e9c6d518be35cc3b148a9929622a26e3cdc71435374631887111a8d2cb659683129b9f2574431830e90d322344344dcd929625ac3be4dcb921e19a26e4c6290daa32fa6e3c52f1a51371636a87629b871bf435c49498e9625244a5896b190d37063838c869b7f0e843be4dbd9a5216ec5114d2980c6019c2e485cd0f261e5c3b9876f147628cc6948bd30112019c69d8dbb87f612d26dcc42f1b6f152c3348db5921e235a6d9cc5f1a821dfa69dc6fd1a7536c62d18cc49b4f369c4ae4daf8dfa1df26d6c3a1063d36ae342867c9b532fc460c4da7929623542a54da59b2a28aa6d1c74f146535561d083a91aa93686597854a9b3f1df4694c3a10752283c694835c9b3b25b43a08931926624c26cdc3fd17bb1d2c646853c919b23345ee82ec9b330ea43be4d978d8636326cac707085e364e4bd877a9b2303cc69283af1a6e0c3a6c7c01b003e14e26c6c62b0c8d362e185866e9b131d141864d87861e2dc418647dd8fba020a6c2c42f0a9d360e36287629b03120c5094b8197021a923dbc7b712b21d8a6bfc6d50c8931ae63582ea9afb1b0432b4d7b86e61d9a6bcc0e90a9935de17e8d7586ca1d9a59cc00d16722062662c74d0daa33126b9cb9512ad35c639d8d6f92ca35b64b3892a9ad7022404386c10daa1b145138a2f0d0a1cdc35b4d6998f21d9a6b3cc790ef535961b68a0e9ac71c1c6234d61814602840878d5f865a053a6aec6ff0c6219a26adc2cd05d535661118b909aaf088c3244d5586ba283a6a9c7070ef51ee648687b912d61dea6a8c6850e6d1f063e0896517fd353e05380a11a9b112434485690911352e2b4875c9a93034c1774d47848619aa5fdc2430e8e19ac5fd89389a8b0ebc5ff830d1a8725ac431c94b10c535064b58d3f9296243269ec0d3196934ee38086b7145d34e61b3834a9a6f236447b88669a6b234c4ad893896bb152c5ae853c996b32d43a74d338f7a14fa698c22305e534be12182649a5b1e4c2e44d2b82022512694c08500c6349e06181809a4b03cc2a64d23810a271406081189a431f04468854c9a3f1c043bd4d1d8a6e05fa68dc3a10efd34665e38b929a2f0d943ba4d158ea62dd43234d13849e1a0a688c24f0cfd343e5b982f2911725c41ed87bf8f7e222a686c7110cd1342e380877c9a130b541874d078ed62c4e58989009a0b0cac17d4d03885e19b2680c7110cd533fe205864499fb08dc1324cfb81e633e61d1830e99ef079c1f04cf58d961d92679c2430cd91b3631586cd081e1912678c0c505fd33be4e0897d013203240688b3e99db1bf433d4ceb875e0c4a674c62b0d861912673c3a1064d1e9e4aa87a696972d2c0414ce585260f62671c4250a9d3386079854e997b32f43554cdf85260f8266ec0c90255336e166830e99b31ab435284c50931335e3888c8699ab034c2a04cd386ce0f6a668c2370cd5333e167836705d5333610b86c11721332e3618cbe8f9b1f340304cc986fa331e5f88766998b2c544a44cc38f6e25646594cc181a614fa65fc40d0c8932f6158826e99771edc4ac8b1c99730e841ad47a597c619123d1c7a50f4532de217854a996b32d44a7496192c232d65f4853e99670df43b34cb181a60bb2657c6c5195b1d8c5f8cbf112b132ae206864517c214f2654c3a90f0122c64a988b087370fcc26b842087330e6c0378398994f083c18d82fe994b093433f4ca389c21072650cc9f154e15945514c9f8ad215bc5644c9d89c2108264dc049025d2d4e2e08b52993320bc4ab4c7d888e19ea42acc7d10a922ae49988aa992f1b0432a4c95846e1a0a649c24f064532462128682991f08dc1864c8d97b2251a645cbf5180932265d98058990f0ebc3be4c85846e19f2641c237064532063e088d10a9531fe3b18c79979e255a610c68b0d12240a081c101106501664d98059130e03a463c89a30f2e1e544db89bb18420e840814c7d92b620d263cc003130601644c38029004e0cb44c582cd05de21543db888313461e5c3ca89b713760df4620c3af07b12ffe1d7877e92f72e742a54973929623523decb5d0a9504064b388d080b32ffc02c897301d200a4012810104ce20cc3de87c1132625943448c01135525ce0018983065e1d742b989a282030e841d78c1b131501665ff899b0006260c19780e9000225cc620898b0202)) (q (ReplayFast.packedGroup 6 0x24e64e78020926727ec010492793ce008248ec9f7004123ee4ff802091f327cc01048f793ae0082479c9cb0041239e4e3802091bf27bc01048dd93d6008246cc9d3004122ee4f180209173271401048b393860082046c08d0041022e0458020808b011401040438086008201fc03f004100d601a802090ff25d4010408f811e0082020c0410041018643f8060801b21fc006487d90fe21f2410c87f10411f2e43f87ca810723cc04147b191e61ec23e4c8f30f911f4e49387d28f67249c3d947af924e1eba31dc9430c751eae4a187aa904f250c41347f992861fe23f8c9430fe11f1e4a187c69127255448e489192aa239a447c955116521064aa8840904b255441247ef92aa1fba43bc95310ed20fe4a9883e9057254c41547f592a61fd2424c94b109120564a58814816f252c05b488d92b624e2269c95b09a50fbe4ad83ee90e3256c46f486d92b621b227fc96709fd1f5e4b387d690a3259c46e47eb911a1faa0e4c88d03910676446819c8fc322343f0484f911a21c2403c88d100d204e47b88128fcf23dc3f347e591ee1f923efc8f70fbd213647b88d8857324cc15c429992660a623a3c9410e8d212e49f8746909324ec3a34847927a1d1a31dc8f90c75205e47d863a89ff22ec27f44d39172134a1f7c88f07dd205644883ee9027224c1f742df909e0b7a408c85105bd0ae642582b88fd7213415c47e990920ae214cc8470531072640b81c88fcf20540e4419d902606723f2c811033902de3f380b68fc31fac05b47df8fd202da3ebc7e5016d020e3f080828fa71f7c04140618fae01823e8c7d100c11ece3e98060801b1ecc00647b18f6200323d7c7af00191eae3d5800c906f18a441b4b7180722dc258dc03b163538063148e009ca71bfc6044e0d808a38321e9c68707a52e2e0228b8a81ff00e407f41e9813a07a206cc02701b1036e01380da844f00a411340fd807203f2124c03b049110de01e8436887b00f421e443b807a10ea21cc03d0871104e0158412882300ac208451d813e1472025c0250095035e01380d69ac31a2c6a54ca38ada358212ec04504b932760198ca28a5b00cc64e452b814e14aa22bc04508ad1146022845088ab011422a4453808a114a20fc033083d014601f80508a53029c2964527814e14a2164c0a70a4d039601780e481c700bc07140e7805e039a052c0a505910b2e05282ca83e7028c0f941f7814607da026c03f009907e605181f8809f00fc0274b7f808a2dfa08bc041022d046602081188237010408d425980860962129c04304a50476020811c883b00cc20e4235806208d20fac0a303e9095e021825684ab010c12a442180661082211c033084508ce0188232846300c41184de5805e394a468c4d71bc90e6e019839a90bf03cc3a7894512ce217c4688ea1862608dc67186809d3f06bc2e78e9d80e60e7a74dc44f0d053a666b7877c9d2f12c435b4e9588b61cea749c67f046e3a461868d430ef93a3e25887230d6d3a3625885149d170fc433f491b9266246a744c5d10c4d3a1e5f88cf49d0b0eec3be4ba7846e2e9a741c17b06b9215e4a588569d03175455b491792b6245a73fc6e70d6e135c32a4e7d8e9e25644a34e7b83ae0d7273cc27b06b539de22785148fb31f640414e75894a1ada739c29f050d39c626b865a9cdf0a541754e6d856e0ad41864e6b83320bb23eac06111e61f52734c5d50a95399e39e8e65987624ba731c6c10cb5398636287649cbf30344694e5d86ca38b2715ce2b0e75396e3148aba8f4f1e9c00648999286226272cc28106b5395e45f889792aa225a46ac94b11aa153272ac6c3157d394e05d81a101cd39462d187749c9f084c1ad4e4d850e0d6a725cd6f0e7939260798a449c8f2e746924e4598f21d924acc95b12b21d92721c29b06b5390637e878e9c7f091431a866a9c7b1c443bd4b27964e020a71dc28306b538e610b82ea9c6f1b1455f4e33884a38ca71acbc90e9538ce28b84829c630d943b24d6d8daa1d92484cd6d121138be28b84889c5b1cf4715c7651c5330344964e2788361952712c36306b6068c5a746f58d821d0a379c6f300e61bd244ec9531139388e323864b0c5a1042486c94b121a19aa710c2d5076a0d2a70fc24f064d3876038806f0ded0f4e223867e87a30f4c04883d09c3710bc3a58d2b0aa138661de8e178bbe1dfa6b8cd711641372e3a28dcb0ef938563378dcd9b9a2432709caef152638461d483d89c1f04ac0248aa69a4f0d6c1b083c31a4d38361e18b7e9c170afc1434e098b86171403a4e0789da152a702c07100e60e5a701c1dd07a938063a68bc90cd937fe17f82fb0356038a6fec36d15312e365c680330cb132ae3148caa9bf70b546fcc3a3061924e649c87469bef2f6c2324d81848636043344c4f8086313a6fac2cf059a29ca6f9c40d1be31d1c3228b651279379e1118de71ab137be2d083fb096d37b6314862b15f5314e62982628fb3254c3ec4de797ae0baa6f2c3f3096d20de33488370c8934d63a38d350a9536c66de8a37119228cc6d88a269247254c49147fb810603f43ef89270ff5376e16782ea9bb30f141934dd39b6a152a6c0cb6d061923266de88c89ad70b345b14b558d961d8a58ac6c10ec524063228b151201259605380a1084a10bc6c048c9946e018c0338a170b9e371c4648a2b0a8e029c05089c50112) (ReplayFast.packedGroup 6 0xe941d38b189ea7085c7a94fff87fa14f27fec6370f553fee213854a9f8718a45804f919f8607a2106c20d1f213fe642b82ec9fef147439f4ff58aea252a709ca2113ca0b3c19c83a906ce384c44288831102215c4368bcf06de376c1a583490efe3ed6619877d043207041588b170e023ed27f9cc0d10c13fc632b865b0d161072631cc631af53fbe63182ec9fd31b7436a8fe90f9d3fb636e873c9fd724c439f4fe9934e1a144d54fe78d0a1d727f2c6e10f9d3f8e0a6814f034e07d27f0c68918a1256e2ba895a9abf043c2b68d5e87d70fac21c4c7b81d231ea7efc3a91fbb0d9c1ec4fdb815a0d427ecc65b1faf250c35e4fd59286195a7e9c0d50a7d3f4641f82709f9f2c0c3158af49f9b146c363873a89871624261858c9f97126c2c64fc981fa154a7e3c23719213f1602484649f871f4c40f4fc184a21a0a7dfc3eb0a953ef6125831e9f7719ec5784fb990da220a59ac2430e9a2cd475e4371859e0dc27dbc68718a11f6e16782ed06960d2406781c10fb539ae372877486e30dc47354fb5908209c27d9c7bf07bd3ec610c82ee9e1f1d3c069894718923c3a7d7c6e50cb53eb613486b89f570dd43b2829106913ea638787409f4f0ee41db8b169f4b23b427d84669f471b8449e4eef85aa3bba7d0ca07002a006400b88f29f3f31e43bf4f9d8e0e2af24dfc49b116e01844df800c9f3706f4058816897770b3c1b98d7b0eca13445dd8f99031e06641a582ed10ae21ba7ccc5b30f6623a25b9cb7305d93e5e00b891c97770b3c5dd4f9596261d927c9c0ab0a993e4634d82709f1f009c012800302553e366ed836f1f17086459f4f89816215327c3c24904bd3e0e16783730fa61f644078f831af61d942d785b10f9a2eee1b782911776214a7c1c2cf12ba255c42b886b1f060d2a7c2c69f04e13e0e1678f4305da033c0b44f81819e14fa7bfc90f108d30ae2ee8c2a9efb13ec2a54f7b8bba25ec60f4f718fb23dc458b4f798e0e29a27bbc70114d53dd6068812e9ee710942314f718f9a100c3d34f6f8c5e18b43d34f6d8a7e13342a04f6b8e022ba27b4cee7089a2e327b3c21305093d9606a80cf0f9a1f443d187c7047a012c1314f6387462a227b0c8cd0a7d3d7e127844f1e7d3d7620685409eb7026c1334f59856a097a7abc0cf1969100e201853c9d9b0c3c7368ecd01fd3d5629e8f5387fa196a7a8c40d0c953d3e4d486e50e0226c27a6c70115e53d2e3158ace9e9308dc6804f478c6e21227a2cc4d05d93d0e16783711e8303541764f3f803200540214f3d8092099279dc6a5098a1ab2783c6590caa083c7834f39815a05a279bc6e90cb53cd602484689e67088c5b98dda9e63088c32547db85621f6a797c62d09353cb63198f2b8c6a2c62794c5a51d893c9e3428f258e0e2b9a791cde907fa15021b7c2cf06dd3c863838b209e3f201c4894f1d8422196a78dc6850cb13c661d48c2e9e2f28a44f68b4a9e2b18dc4464f138c622232788c241047a2c62787c36705d93c3610b8cce9e17085c32b4f098cb21954783c2a504613c16087832086df0dbc781c21f05d53c06133826503fa092277fc8b10f993bf62a082ef1df70ff410b86589df3094c00f820f17193bde5ce877a9deb1efc4b84ef38c6236e2778c6850d162aaa777c3b5061d3bb631887111dd722344b4877a9dd314442284ee78d0a19ea772c21f0f993b8e1dc83b716953b863d787f29dbf03a41904edd82ca2cfa76dc7a70fee03f276cc4e90fb1287e50f8019002a005c45d4ed78826003444d4ecf87d613b429f853d019e116c2638ece9dab18a43158abd0e422afa769c2cf11193b4676181669d9f104c44a889d0f4618d421c4ecd8ff21f72765c9ef1d9322344b44ec7807a13cc21c800d11453b16207853c9d87202c58b4ec18fde035a4aac36712a93afe5778ad70baa2b2275ec2d506193aee13a86ba9d73180430180189d6f141428784889d6b0e8c6094eb385063892758ca9907460d2a757c0f30aa13ab60eb81809d5701241334ea9857e0b0c10a4ea7849a1a0a752c5050a5534063188d0093f727ec751c3a90efd2df65be8b070d962be261ec6ff0d452df658389f315f127fe6f686cb0c8927ee5ff8a7293ef23e446e89f38c5619124f7c3b50efd27ae289873713cf02443064609806200bc17f46058c12024c30249e3811e022c30649df83b604624edcb7d15d10146050805093af1b1436a8af293a729240798a7a939f19f434184750d2525e61b986d512f2272e6318764938f01c40bf49c5808a010c34149c38c5222324dcc6b7053e1bea4d0ca85123a084c18f49818cb6250e108894292f3088c5cb497585fe0bf4151823292cf1f340db87d892b71a243ae4955859e088c175495387460f624a5c68b0eb90a7e35b829f0d7d250e14d823092830b541d18243061a24fe61e83d8927b08845c84021933a008249dc999127524e64c68938926726e44994927934a249a48ec9b5123923ee4de88fa91f326c447c48f7932a23da479c98911e5239e4c288e691bf26b446f48dd9352237246cc99111b122ee4d088ba812f260404b48b9930222e2459c97f116500fe016803e806b25dc01a487f804621fa028c02d00a10136016804c809f00b4027404b813600dc025409792f2025a00cc019012d005e00b8096802b005404b402193be008249dc9db0041))) (q (q (ReplayFast.packedGroup 6 0x215c4ae8cb2a1b71a2486d4bdf84462f7a89ec701170d44ee129867ca273094c3415137843e1f3a38bc7170fb144d6476851ca26722543e1804b01a610421dec3bd061e07143bf5131815a059a1c1c383202d34ae3a78d2b0a9d44be1d0912d82a60d7243ac7b310e944ae5ec85410c822232894c5d510ce2134692512780260044007893aa24b16bc3b1512397fa0bb2156c2ad0fb1448627b911f87ce126283cc0d320f144763a6882f1289308e1218c230e99446e37f863117f544661d091178ba21e3a876c0e9021e43b288ac5a30a7d444e38685dd0f05064e1ef819307b144463c989bca21f11842a2510d898e132429e510ba2120f6c0ca81910a7d44260cd81970a7d441e4d48f4f0cb5441637e8782a20739b439e4d938bba364a880c36d0ec9432e0198031219543fe112837905d543f61dd8e6d0ef943ee14086b8a1f30ebc18650f78e9e247287ac23f162d43ce22489aca1e3088c68a50ef8bee025a876c54d133922265d68888a1d718b431787a2a1d343644994bdf881a2f7c17750e78daa439658e909f12b9438e1be90e18e0e38b264dc42f0092034c42c885310b622ac0808be9100a119c65b853f1936145c2e885a321bf078486ec7550c4d272e4e582eca1b70c1446f50d98f2e2692848c223212222141ec50d78f2224ca86ac67d0d06434e3448450a1a30adc5a550cf81aa43362078407167d432e36086d52193196c4d450c78dc20dfc3b64d8d844a3632862c6e90dce01d2861c2430c660c4407c87aaa1830d9418050bf8a9e36d433650bd848610bc0248ce111ae305c13250bb87f2140c22b50b9886610d458c50b787260e5403a50b590d21d1a859c36306b642be15190aea163034c4668540a15f068c1cf50ad86ba0a741b150ab859a0df46f350a986da2502853ce650e7542960c08ead0396189a851c2ad040a09ba850c35d06c20af4739509f86fa088c84850958daa25a44b68c0d126242543a1509d8c561c04322909b8e7a426647f892c97cb18ac5f28d969c47147471188be99ef0e0467b5097861e41b41d687d8a12b1b543b2837f07020db43b19093099201fc27584ed09e213bc7cc87cd0e7a2024497892d12e621c42c681670162154a849c7650ec60e041bf84c9205542466ee8857211f191c846c74505d5422e1958b9f063e02e41e18118a1130f141ad50879446005c00a8926a0ff18bc1688848967b087459e507d87061b843b24e958c5e0b4444643058daa18a4383830520f619a2632c92f0e790c16383907f0efa41f41d0877b0c521b5474a892f125a377469f8c39181a2e443228c6518ae1d8c3b28237099a066c14990810e962124518830505c62824502908586560c7a840c03d21013a56383907f0ef613e474a803d0efa41f40e386290daa40e439d87d9117a42143228b6512be1d8c264851ca10b13e4841c4c70a3941fe383896d1262405274ac7070c521b5483f877b12d625b46ee89311d2a191283fc70720fe1c1c36a873d007a1c1c31486d5125e24b44958ddd181a2f3c5c8864518ca1d8c3b2877d0526102c0cd907d21031f3c838507fa07224bc6ee8dc9142941f638386d50566315c83dc9090e7941e61b985a71ec141de30090758e561e3a839c1d3022d41c627c906f838e2c5a836c30f05660c42835c4270a9d41a606382d305d92d263188b48a0cf193c32884e6a0cb005c00c8040a0c7176460f505f813e026c2348a10a0ab17643bd50258baa2b2a811c0d316e540860ff828d04e1364e386842b1b253ed6597854c9f073ed4002d02520420ea40024bf397e6255a5ddc18f1f31001682a90231776417c00288811fbd00166bd85b1203216bc3ea884506e61d9436285a7059e21ac5e78f8306920edc0028270a0c325cc2a74bbba0be41545dd505f859e2ed462488831fbd41564bc8373144a415451486851fbe22144418857181a2e5c3b2905d842e35f282ac7071d3240e25ddcbbb2047408c4b14bbb9776276482a505b819e1eaa82cc6d50e85415e3198848a0ab176c2ec8373059e35ec80c85830b5616b41a587cf109e2c5c4b883b69f070dcc167886b179e0d2c1db8c3303823e0a829c6370f4d235646a896aa01b033c806505192ae21442c2504f909e258a826c74d1772099206cc16502ba0362825cbe910953ed681282cf201e40843cb89f9146a3ed2824cbf311011f8e319888c8bc31f8c2f050479ede20ba822c3f70a121142821c973196d365e1118d9697bf2f7c2a050418ef6347c3838afaa07f22f428e503d99d231bc68f503b86761df281cc09f0e810ede1db870f0ef930463778c10a06f3d6c1118a24a06b102423150338dca00c4019865aa0630b3c06781650fbd40be01e80390a9d40b63e1804aa057147403088c2a05316342c2816502ba169459f4b47968e1f32813c40f0dae3cc2812c2cf204240944fa8a311f6b0ea47da50258e9a2544811c7bf1fbd40861d48fdd1dea1dfa80fc4ab05913ed67ee8367110a220c440885710da2f3c1b78ddb06963ed41a4501d8ebe1e7280dc6db0ec540661ba90178dba1d9280ac6d50e79404e41280491d5603ac232822708021e9a808c2b504c9403e7098a64a01b03f42a6500b85ba0d2a804c6d70e85401e1218ebca00b18d411e866a9fab1b943438fd50d71388e44b87cf0442388a801c2710691384e7098aeea003) (ReplayFast.packedGroup 6 0x46ae4999111006600c432d86c11cf9469e3808d98a20f0044007801300624444019865b0d8218f4756878f137a1d344a3894d181a24c43b28933220e1cf2888c0310066004c008800f0cb600bc1b2830111e6444447c9033234d3ab6034800f0b363ab2888c6c100d601b434a86f90ea625344989110a33708dc19351118e7a269438091109cc700cc0188e6300260044007874d129a24c44a38c0d23361cf437f88f920661d94499519b80260044007802f00620d9418088f306fa1d34499894d206624c48cd51a985a622328d3c37d1265469612a8326a33f0b844a887bf0e92263411b91a30742467a8d1c98d23430c7c193810f066d467e1e28fdd132146762d18762a33726c48ccc6ff0e79465e103882ea32b0acc1ec5193840e07f417551919a6e153a8c7c5631349463616c888ca31726248c4c02f0062430287bc0ab167d43261ff8b3e9d43432c73e4cc390c625cc750498d801e00440098cc31312263487b82d511b245f4499802f00620c041b290c921961d92864c98d219226f41d7918792c6453e3df83d8a19343dc8a7918906ca003c0088013198626244c682d511b245f449987650d8200cc0189187219146266618989005e00c41805187801e00440098cc31312263416a88d922fa35b4499517d805e00c48bbc38d0601453e4d2895d18721d3c8bb50f7934a263487b83af137a003c00980110f2624cc86580130022003c8a7891d0e9e251c6068cc3131200bc0188e310601453e8a7898ca1df17d487750f799862624017803121ee218c442917ca30b25fc4bb80230cda19ac27d8b170f9e103c322917f89a214f287bc0130022003c8bf8885187243dc8bf8883181a26341878cc3131200bc0098011001e00c417f8301065e0d9447380f3004226644d2852f11761e5c49991838b4e1d9a8c0c5a70a7d45fe6618989005e00c48becc15060145ee21782430e0e38528bcc759028d3c0e1bc8f02a2eb0f1c1ad517386f20f628abc0cf0fc1330e66189a49fd30a041b14f4f89f219a2661c06b00d20b848b9839f22ea26f4007801300223fa401085f11e9e26148bc8cc3131a01ac0098011001e0e841d188d906b6455c3c751798ace00bc01681ef021a05228bbc7951369330e4c682cd001e0044009917312663d3c4c28fe9004245d44de8cc301d20c3c43489510f2a43da661c37d0ace00bc01680130022003c0a4852f03c2266445d83db0b4e330c4415175801e0044009917312660df47a789851fd200842b3898d059a25fc4bb802f005a0ebc8b8830f01d205240f083db110a220442b8bcf05da1df461983bd01563b328b9c98d0f2626f41d78f4f130a003c00980111fd200842b382cd05c200bc0168797123a1d344a28b33061e03a4199814ca2d30aec35c5107806600c4883514d85021afa89bc2c507ad3fa689b8fe92299457e14083c706c53fa68af80130022003c7a78985226e15cc4cc898d059a0b840358069075e45a4499839f22e23fa4186517190c64516442915c9fd33d3c4c2898d048626b411b897f12ee0ebc8b78c331c322c5c3be86fd06fa0b34017802d228a05240f083db110a220c42b8c0d1e822c7433e86db1fd145be1d7916d92e245ae3df915c9f3f169c2ea8f9f196545a63cb9136a2bf004c008800f226e263416683ab047e0c344318885228e45761be83d8a2b30a1c1b05137933226347a78985059a004c008800f123a45642b8899522be26f43a88947128a25446248b330f7e3d048b3915d07560f7c0f491371035459e16683ad01f60c3a8aec0130022003c48e8f4f130a45642b88751128a04044ca82e112fe25dc017802d22ce2c5c215854f01d245727c5c21f1f15459e4c682cd1332004c008800f123a3d3c4c291590ae2457c4de8751128e31247a0913713293d061bd8f40a26f1d444a38bd900260044007913706fa45963c98932a26f1d444a3894d189222ac17682eb019e25dc011913704321e9a89bc97f00460ffc213853d08c6132489b51638e9e30dc1ed51618bba10ac2a5515f85c2263416683af00260044007891d0e9e2514599830f01d200bc7a78985005a45648aec6230666051a8acc0130022003c48e898d0a8e3d3c4c282cd005e00b429c9159137a0ebc3a7894512a22ccc3df830f01d205248adc1e107bd4566170898d00d601a40098011001e17ac8ac83a107461e3c46c8793073e0d741ad817b22ad45667a7898505c201ac034802f005a004c008800f0f261d3c499839f128a25441be8b330f7e0f6c8a281e10291334e1d18cd2a2af0afc04b8727050d45164c68547059a004c008800f01d204740e9830f03b20e8c1ae88d89e9f2634007801300220b348a2891d1e9e24cc8a8893aa2ab41ac3d34f4f801e004c008898d228a24744d291550b460b348ab83650eea1e4c4de83af0e9a251c4a28c49179e26640698f4f05dd44ae3bf8c330bc13d3e8958f4f0ef9455e16680130022003c811893aa2ab003c0088013228a247469e8998a2a70ebc5ea515186fa408a8a2c9a50f2e003c0088013228a24ca466c0d3119a33028a2c37d131a45144ce80f3059a266406982ed10a62ccc187914f875e45363ca89bca297004c008800f06fa451a8a2c999228a004c008800f0a5e22ec8a4c5a7228f1e5c4995145801e0044009879712660df44c69143859a4506069913f85da)) (q (ReplayFast.packedGroup 6 0x9047888b17080e204c4478645098a1a6424e4de79cc626a42a0840712fe25dc011812b01e203b47888264936b004c007801111ce124c4ce806b1cc626a4479833701a626d44538f6511ee15bc6f34f65885e10347e24de78026004400788f311ce034c4da892d00d60cdc73189a91bce145c3a087430e0e1b5486b89bc9bcf00cc01687570915124e29784928a0b26d4267840723a214147b249b59cc626a411188ff189235645e082f305de0a5c1bd91ae892726d44c88493126f0d9c8c544938026004400788bb136a264486c8e63135218a449b89890db2004c008800f117626d46f3899121b2398c4d4865f00d626344bf8977006600b4011832b06522474473874b128e25344a7895111fe2f6445587bf1782086c4cc854117ba034406484d10f9e1f344d287a321d223dc2b18493084a1a3424344939cc626a4314897f12ee3804409824109262c5c879c3a707b143a602491d29bcf264473189a90c5201ac4c680130022003c49b89890656379c48e82db223924de73189a912aa0b3c49b4de79bce264286cce63135218a4035898d002600440078c0113120cac48e874b128e23fc5c8893d0c8a086c8c48de79cc626a40098011001e01ac4c6832b123a1d2c4a889450652239c314893b1cc626a44bf89770046103c203882f05ba1eac3e885a902ba06760f380d1033930061b382cf1bcd26d60078013002222ec73189a90c5201ac4c690d907420f148eb89bd09d243a4479822318022e448788907136a217419688e71332034c4d2914b05e53006008800f002623cc035898d21e60cb4473899901a645a44b48c00a2d3398c4d482230c5225fc01188ff17b231244468bc10a7e0bcc26784070b520de48c750f38022003c0098bd5123943a60358e63135226344bf897700260044011800f065645f448e89330e96251c4a28c0d179e1dfc3be85db0e3a2c5c3ec90e90dc21b7c3e683810b5a1d9a874ce6313521d2c4a38c0d11fe18a44bf80231cfa24f43228763070213343e750d9801e01a432f90d90302004c00888bb00d6263487988f322d2216c6248be9128e1d4c4da832d11ce2664069918121d143ce0078013002222ec035898d065645f448e89330e96251c60690f306b945a60098011001e01ac73189a9131a0b841119169065a239c4cc80d305e60d941ae51af9cc626a44bf8023099e4696203918f8a0a1f328b4c65f0022468c12a82bb06c543ce1b287670b4e24ea86cc98d0022024408a91a49e6704541934c8381e203b485c4bdf8bba307a4cac255058645a235dc22317be1d145c946218e221df2304c4010c5a1922282c97700460b4c16887a280d700bc018806b132a473c8e0406b8026004400791cd123a46bc3a9894d12622514080898d0c1226f4799899d00d610942a78c8301d226b4190844721b101ae0098011001e398c4d48033005a01b424284870a2e1d0c3a086c10d861bf447c806b0c42149a035c98d00d6004404a85050a021e3c35d83c505093cce019802d1e66463c2434f339cc626a44c680130022003c21284450892436446f831f046e3802304c0130022003c8e6891d235e398c4d48753129a24c44878f33084a182462f90f300413cce019802d090a145c3a086fd0e0e19ec4d646098026004400791cd123a398c4d48753129a243c4a28101131a109462f854f135a03a4223832123ae2644008800f002618244798367239a24747318f331351436686c898ca3af26341e183c1012d473e0098011001e473448e89990ea6251c47f8bd91892473a641ce63135226342a78e0101d2320a8eac5d50a9946be0178031235e47028e9c42908c9474673189a9080e103c111913304cd3d9673189a9044625fc4bb802305de3c0c0698f64a39f398c4d4822312fe25dc011840d17262d8479887450c5e18b426885411e823c0c5a351af8026004400791cd123a1d4c4a28101129a305c4a38c4911fe398c4d4898d0d1a088c6cb895504be23e446c8237063e0f0c1e080970e4646ba8e6c0130022003c4d291470022003c009860911e6398c87389a8a39703a41d08320a3930ecc5a551c78baa1dfa8e2c3c511b1470e2b78486a35f2634191868301d2109422791aea3830bfc4c451bf8e4e17f43c751b9837206ec3bf51b582160cda8d9c3ff0a8143661e583cd012d432e0488118a0670b0412a4e63a066398c86c89b4a067004400780131cc626d48dc88f3126640cc4de91b521961a1487188dea06740cc1d091b2a067398c4da8033006240cc32d51bd8dfe46ee1be8e2ca3732634017803106560bfa819d1b50d0a2634035806d0df240cc8dbc757063d40ce009801100da095404a82c305761e3c81986bea36b00cc0188658a367003c00880131266432c4c6806b00d200bc01883c5073a264418088f3163a258c8d8c7bf1fb946b61ec8765222330344414e639cc60e8488891ab8ea6453c4a84e63806600c432d86c11cc61bf47335107929a43be498873c9cc7004c008800f1cc646aa819c5990969398e73189ad006200cc32c8687235a441c4c8903313621d4c4a28bcf23621e3c87789a4a363469c4de51af8a9e26728d6c98d002602541288683064e15742285107a20e00cc0188e63135a196c32c86870e9201ac009801100da0d8c1ae91ad0df20a1c1c6809505761a0c8d18450a35b004c008800f2066) (q (ReplayFast.packedGroup 6 0x39605e80e4a0df1bfc535506594d229644a08a5a9ebf0bfc05e8c629e7f0f942a5400f801e42da759c00f20c930460078c109d5b003c8624e63801e3d7a712c00f1e7d38260078eb2811b003c04649e3801e278a045c00f011501060078040811f003c0474043801e010a022c00f0089271600789c49bff003c7044c8d801e3892631c00f1bfd2d4e0078b5296af003c5ab4075801e01d25a7c00f169d2c8e0078b2296a3003c5a84bf78dfe3bca59ec5d50ef526f6315911c9363135c25a49ad987622124d4c1a302fd269614d8284931b003c4c6499d834a06024ccc2cd17ed2626277906e92ff26244bf49918e421a0a4bfc00f12fe2474021804511f61d344cc86fd13212666360910693231c1c34188de931b1bf438389c511bd26263c98926930b08cc180497f8f2e249a4bbc5df07661e0a49bc37d0ed922ee20784071679096e2a784f90a99025e1208f590cd500c6323822104361d0c04b8195025203b43d5873d118200c204bc0610fa2230c3d5851d01da13b42a7406b9c321f62034c22104362cfa017c00f0086010416682cf1272376446c402d843a0b441774023991a1502009c0d317c500466318b96801f398c4d4898d00260044007806b005a26141968329123a23cc1118753128e008c4d8862b21e21b3c89388ff1cc626a4324916901aa46bc4464023801e004c0088e6313522634035802d130a0ca44798223065a24743a989471892333c46c825b135a008c18b91d70e461a0c33e84470d25008e00780130022398c4d4898d00d600b44c2832911e6088c196891d0ea6251c6248ccf11b223fc12d89ad126e00bc01186c11d1e01b4034809680db1c9487d4069931a00b44c28013001e0044035832d123a398c4d48753128e312419488f30446333c46c810b02f6077c0f789a48047398c4d4822312fe25dc01186470c961d14317862d1e060bac177899906f6103c5a3402f801e004c0088e6313522634035802d130a0ca44798223065a24743a989471892333c46c894d182e01a4017835d0302042c193823704bd00be0078013002222ec4c6806b005a2614196891d005e26f473189a90ea6253460b8947189223fc19488f304460d9417982eb0e8a43c4324806d0baa008489391a301aa26248d7406d9cc626a40098011001e2634035802d130a0cb448e832911e600bc4de82230ea6251c62482eb0e8a43c436082f3015e22ec6678945179e21c44bf897700da1dfc3bd83b307621bf435b848d096a16142c684e903323b4249bc5d100260044007898d00d600b44c2832d123a398c4d4832911e6088c3a989471892333c46c89450202253460b88ff126e0d9417982eb0e8a2664878864921da03548d78327131308dc7f249379d5a0d72017c00f0026004473189a9131a01ac0168985065223cc111832d123a1d4c4a38c49199e23641e289450202253460b88ff04b626b46cb825f11f208dc8cf87210d060c9c4ce878f084a03a42e88550805b01ac4c6802d131200bc8be8991126e004c008800f065624743a989510f7e469470889bca34b26943c9802ea1831d4c750c9510f7e0f82018c4f10a3900be0168989005e00c486080130022003c499806b131a00b44c4832b1d4224728c7cc0d1ad91b86370837f0ec900b60169126a317074c08c518983a60602282c5d51a3d00ce4ae8b1c805b034c73189a905c2047c12d89ad00d600cc01680130022003c282849310b224c460b833717c6269447b856f0d124622282c0d31cc626a44bf80230446462c46588cf16ca217417782f30e8a0dec2828e630c9226a28c5c0d3231615025f1c40d17c61aea8c5c06b05c2047c19b875901a6398c4d4822304b626b403582e1023e0cdc009800f0022103447b868922d224b441a8033005a462624585171cc626a4111825b135a1d0412f91858dfa32128b4ce63135225fc0118bd918920bbc179837b0a82141620791a489270de411282f284b7004c008800f1276004c007898d00d6141419684930a72096c4d2450580260044007850522d2239a282c0130022003c48e874b129a305c4a388ff0a0a24ea8b4c9a50026003c249811f1332096c29c514b864e43661d083d8a1af08dc700c0e9064d320e09383de936b03c434c41c982c60e9c0e446998bae1532282ce631352004c008800f0c5201ac4c6832d06522474479874b21e2088c4a38bc117263124282425b8926267473189a90afe004c008800f0c5201ac4c688e7136a0cac48e874b129a305c487869904b619ac700870b19063d9610d825e9c03398c4d480130022003c035898d136a0cac48e874b129a305c2bf88e704b63f94249899d0c52243c33586fd0d32251408089510f7e253c402894717b223fc2a68e011eca079c38591849fcb088412f4f658926267473189a912fe25dc011812901920f7c12f82b7043642e2700c5d1131a004c008800f03ca177c0e389bd07b61e3c49b91c484b71a64249899d1cc626a4314874b129a243c4a28101174225443df894f100a305c4a38bd911fe090411e8c830a9a096c0f28de7838e0f7a12dc241047a320c73189a912fe25dc0118b1721722244064853f0a82379c094840f04b6079c2db8fe51721320e4bf89770046320a34cc493133a398c4d486290e962534487894502022e844a388ff129e25fc4bb80230a9e380433480f101da) (ReplayFast.packedGroup 6 0x214044838d1f421d3c4a3894d12a22f6462489310f7e47fc50185671436177c2ee881107b20ec458b87d9112620641f081e90e7a016c02e86e2902317742ef89c101321de438783db22163e42183ca3b0112019c1838a2710220ea45078bed1a3e28bc372877b0dfa34ec35c828307f612d429b88b8a3ff034c66a8f5305e536f62dd8d289b631b0439e4811985e28ea183c74b128a2f3c8ff83070e9625140808bcf128e2f644e08099060636f450d877f07620ecc408811f0ae2284c50b8db10a9a10343ee85410ff23e4c07e481194361d242be8a0307520ecc1d883a106061d2c4a28101179e1d244e0809912fa11642a6854b01d203b43bd87070e1a2c5c3da80831ede228c1908337105e10e4170800b102136f6183874b128a2f3c2b385631406284c50b877f010e021404483b1076636f4915c52f143d429614188b89b7b10343a58945179e251c5ec88ff138202644be877b0a822f7438680d10192169458b8f6f0f9e1b6465f43078c7a36f405380a3010e021403280890c4e0c1c50d85e70e9a25344a28c17179e2ffc3bf877b14160e841d48707141e28ac2ad8e1f064e08dc119825f214a088c7d050a5814e018c1c68c27060202ec85252298d863452913c2ff0172318a912c6c1244730543ba52218e962dd4324521f9c6a394a90ec1e507b5486e0be8360a4331b2c32352178fe2035a90ac5ab0ec5484e04380850112169c51185eb143d240636a89009bc31b146f0520f8b4e1d8a904c7970f2a28dc1828a3aa40724b46068d82a403257c3b151f191fe234a7d8c2d51efd3d9637e87210e7a1b145174d1b818a32d231dc3a1191d0c1e68d8a130ea6253c42683070c763fea183cf6501d247c43a9894d182e480468d8a131382028c050897d060e03140558149140601247d887a9242d3ec668d8a131eca03a43a98945060e18ec6d880a1014603140a48a03009203c4055894d182e270404c87dd242a482231dc777010e021404487490baa47dc50f8a230b761e6a183c753128a251c5ec92031eca47c41838753129a305c4a38c49240218f468d8a131382021c042897d01122f3c68f920f24263e847d887ab0c7602cc41752138f52282c07489c112fa484c50180ed0092485e3d592151e01483e68d8a131b622f3c7b280e90ea6253460b89471892480450589c10132483c9048fb1140e484c50180f100921f7490ac23904c9484e05180a124230ca40a74fb185a23ec2907c9c1013203dc3ee920d8e1e0ec43c15209938225f43d387f71a36284c6d88bcf24023d944e080990ea625344a88c170f7e482407880490fba1c3c3c1920b85660992904c0fd240f070c902c1b707bd48067b28d1b1426270404c897d01f603e43a98945179e2ccc0809047240a3fec6d89201163148163a9894717b23d9407480a1014603cc5018149018a480e8fb85a30a7e285a900c3bb0e1e1e0a823c2d7047643e26d8cbcf18510c1e513874b128a2f3c6d891f71a36251c5098f6502021dfc3bd82b7038631244e08099010e02144be808922c2152c58b87dd084e0c1c50592011f423a543d5822301560b4c1774307938225f407c8307208d48063a58945179e36c48fb8d1b14263d944a68c170efe0e840748327064208dc1948f3d14050b7e3d782dea3ff2ffc50551fd88a219ea8fdc3fd0ca9345e68b82f2a3f305440a780b9023947d61fe8c970ec53d9650b8d1b1426270404c8087010a25f4044874b128e25344a28bd9181a24c4080854d23aa153c12d85df23ee287c51185a30b762f7451b840908b61d9c3b1829722121f3c7d48b169a3747d46d891f70e962514080854d23e247d48fc874b128a04045e7894d182e251c5ec80e91b6247dc05380a30142346c50181491eca0ff459284829ecb03142a08a169a3703a45158db123ee289c22c80a70142019c07980ed1416346c24184210a960f8c51589c112fa1dec37e870d0d0608dc7b24d1b8cee346c19351f9a3ea36c48fb80a7014212242128da0a3ef029c05185d10c4e288a8fad1f11456029c05086870912122c50b842507fa2cbc05380a30a961744511862723e7168c5ee51f19ac61d2c4a28b95179e288c04280870112175450f80a30ba2029c3138a170b7628dc2d185dd0bbe270404c897d0e962f744a383fd17b230344b2853f0ec61d9c0cb84cf052e1f3c58b871d0cde0acc3be51ef8c921d1417751ed86da29ca8f5c38d06b547a636186a29ecb10e444f8f650f4d479e5398a9f1ba22a628f2c77d229f453c4b851e3864640cc19051e1803a038a7dcc3a305aa254c7dc8348a3bf0a0c35e51d785fe0bec0d591d6a3bb0bec8edc389071601d28ecc2ff05f6195c32c81ab09c6475e1538074a3a71ed4494459d86c2167435e51d18ec61d9c36d83770f99473e197804ca39b0ffc29d82f305da0a5410082d3167d471629b85351271470627281af00e946be0cf8180a34b21c42c285890efe13dc0df80ad03160adc3e987dd162e203c3d58f6f02ce0b6c4464ed18b1a16140df818f1da1468e6ee8857211a19228cfca0b002e005400c8938a2fb2a746fc8a86a2d300ac014864aa24f19f433d8443049e0112883d18d05ae1eaa87dc74d16ea33a264ac3b516420c3437e8c9493bf03044ef50ed9406005c00c801511cd4316166830ca1770c7c19181d9023142de24590bb090d))))) (q (q (q (ReplayFast.packedGroup 6 0x434627687409efb13f47be4c2b82022f3c6154d3180621d243cd8a03006228dc8a88a07010a021c04482630b4e287c03280631a62283c1ce836d1cfa1b5451385370a6a038c45c8d55845a0c02698c74919de151c05182630b46029c0428087011200c451b85a7143e17ac313857d08b2280c3a78947128a2ccc4a68931181a02644be8d310f1e1bf46aa8a2f0d8a424c39d4d558a6e14d469188b9064e0a0c727836306ca167c6aa86bc9b47151c3c786fd0e4228ac33582371a460c9a698c3a1078a2d8c5054d2987621c743be42639a52098c51d87951b45098e6948263142634c43a58a330d161a245139209145534c667780a701421d2c51988c90ade47dc245848907fa10945ae42639a520214043808904c6287c6778a03006228dc22c874b1bc628cc5138d3100ce1d8c4ae8de918e214f46d2c3fd0cb2367e10b8eaa80cf019c36086551a9f14d420e4d3191921d5434291f71b4934a66778a03006228dc04c897d128e25344a28bd9181a305c080853f0a7a1d9c3b180d107fa133c14b86c10daa0184513889b0cb6085c75582670826048c1f2854e84c733bc5018031146e02644be8d2914761e545198cc50ea2289c4a38945196a2f64606887102020324068853d23061d8c60c89b5099e0a5c36080610f66098c44d880f0826059c1f3858a9a53028c2bf8d29014e33bc2a38089010a1ddc30786270baa00c451b8d31144e353c519856f1b3d353e4e0809912fa4342698c03119de028c2bf8d29014e151c04480850eee183c31385d50f3633bc2a38031146e02242b787551426365451591ff0ef61bf477383f908a133be5018031146e029c0518087010a022450d8dc71a6228cc2b286270f2a17442f38a3b143e169c6a78a270b4e4694503922b0d161a145098a2b0e0e1dec4b5896d1bd234fc49891810a7a40147f6840907fe33ba915c75d0656282c5ff91ff92d625a46f48c0d23eb47d429e4c9787fa325a8d2c5a701a6465e659915598c246026a7c031146e48245158d4f1b3f378c5094d319a62289c50d8031146e270404c8087010a25f40448d9f0ba217c42f38a3b143e169c868c74f196a251c4a28bd9179e14f43bd84072349367e6e38a1b006228dc05380a3010e021404486270ac6284c2068753128e2f646cf8a1f1b7b169c29e4d9f8a5e286a698ca031b8e286c0188a371382029c0518099010e02144be80891a62158c31385d10be2179c51d8a1f0b4e1d3c65a8947128a03445ec8c0d10e22f3c29e91830ec616242c2877b0efe13046cf4d319426280c0428087011234c450d922b006228dc131c5a70e9e32d44a3894d128a2f646068c170a7a460c3b183fd08120ffc14b865b19de085c02482630412465a6cfc297037e13dc8684d558d8200c473e8a369a631b0450d8031146e021c04280890e9e251c60687630b4e48aa408c53301c60c023fcc37f07b10c1e27784fd0e7500c605380a31b7a1e5c3c98a33060e28ec2e886270062286c2b38a03142e1d444a3894512a22f646248bcf0f7e1fe451388111a621dc43728a2f0e02367a698c77506ca47fc69847f98f2e28cc3c98a3b014636f405383070ba2189c0188a1b0ace280c3a889510f7e251c5ec88ff0ac6284c50b840d0ff248b41b28cd51a63281c1c68e11141d1fe62068a030d821dc47ae864b018a034c10b92368063285c0518dbd014e1e5c5198793060e17443138085010e022451d85d5143e2044513874b12a21efc4a28101179e251c5ec85dd0bbe270404c897d006248b46aa83651b32283c1c68fa11a62047c2b883d914260ec41d7840d1d2a2c5c3ee85410ff2033c07e91549a631e5c5198089010e02143c983071476175450f8811006248b40518dbd014e17443138a270e9625145e78d551b32283c1c68fa106ca151c2be84591a6148d603182fd0a6e038a018c7971466028c6de80a70f260c1c2e886271476021404380890baa287c4088a270d821d2c4a68c17128e23fc0188b91246a28aa91cc3af16c548d65198e670dfa097c11b89ce80631e5c51980a31b7a029c3c983070ba2189c51d85df0bba021404380890baa287c4088a270d821dc491a8571140611643a5894711fe253c4028945020225344988bd9138202644be82172472150429f840f080e19040185239818a034c91b523594661d2c4a388ff12a21efc5ec8a13081a32fc7ae864b018a085c91a92378602281a91ac9c1013225f406782e91ede0f641d88b16a4670a1435f4d31928e312450985711406034c698523185ea19641fa8b8ca45f1a4c33d522d9b7a1dd26aacdbd0eea1de469dc3652355204650b80a31b7a029c18385d10c4e28ec0438089102228bc39a8701245a282c91786c10ee21d2c5178087010a01944a38945122e2f3c3be8d9907423554507817d06b609a414386a51c9e18c469d8a2aa45f28bc9168a0b0e02028c6de80a70c4e021c04280890eea0d943a58947129a25145ec8c49121e2f3c6cc8a0f071a14dc7d091ff1406159c2b88a1b1426394c515853511721144689522d8e022522408cdbd147639ac1b2881114160ebc8d548119b7a1b9405180a70ba2189c51d8087010a204450783d507522f4c043808500ca1bf438386b914560a147b3801b1a77387c297831f027a0462408cdbd1cd60d9437286950c7a028c05385d10c4e1d7c4e08099010e) (ReplayFast.packedGroup 6 0x1b2c3158cf50c8e0d9410b82fa942f083c1194a138db21f32507c3af0c52090c6e6866a94171c044e0ce990e792596121890c91930fdc22948b9875246aa307c19507b5029e821896a8147174462340a186fa0b3417640998baa32da044c01b02fd00c60188a16810f1dfc0e1854c810b0e04032c5b10ecd018e2d784090a7900c601880990f36026451d8065006228dc05380a30142021404488c90ae6189c2e88063065e054406e808707420ebc1d48a0b141e328c18f860f0b3614d41b182131171021e05180650ae602840188a37013228ec46480a70c4e1744031832f029e03a43bf896b12d225cc043854d1435021e4388c0d12c9018e043808501123e84031832d141645bc5ff4063814602840318151029e02e4073497d865a1d724b2c0a31192029c03285730c4e174404c8031146e021c04280891946179c1eb8a1f0b4e460c60c858906ca44b4507409980ca047c0188a370f2a28cc5df89650b62169c2d792130e9625344a28951126204043df89c1145602642a6825b12fa071c0dd83de92fb1ddc0188a370bc63d94463878f0742324204cc031146e01945df879514662594909874b12a21efc4a38c0d0b5e16c408f809912fa284c37e878f074228bc65787b3103e33be0f483de995f0dfc80b4c91806228dc04c897d10321f340f4837f07b928be1d080fb036e282c1e28a0f144f0db41ee4a13938228ac0188a3700ca1e54519896524261d2c4a887bf129a24c42d785b1023e02644be8fed0f66207c50981c3036e1cf43b083dc942700c451b81e91eca1cf43c7876107420f724e0c031146e01945df87951466028c4b285a3014e484c313857114261d2c4a28101129a243c455894717b2169c3bb89c112fa10bc65b854f038a28bc3348a270c6a18cc2a08463015613bc0068da2944f10bc3a5894d121e2514080854f01d2251c4a887bf126231242d785b1138202644be83ff144e282c07c8e3f0f4648dc3e64a2f938202647be870b1bcd289e04280870112484c2d785b1138202644be8a270f1e0c8437e83290e7a3e843b091cc944f0e846b2496580ca2efc3ca8a33006228dc67783fd144e28bc4b28a2a945f28bc50580a301421d2c65a894d128a03144988101029205447b280e9063632442a74a2f8a8e028c0508087010a0c0c3a78947128a32d46068101018a360c0a48a2f01d20474390854f0036109489c4a2780ca2efc67787951466047c0188a37013225f43098571142632bc204874b145e251c4a2895117b2303408087bf0a7e289c51587210f1e0e8488583d907be0df41bf87d10f661fc440f8cfd81ae07a40dd8f92977f286c2b38bbe99df1e545ee8a32944f1e54519806507fa289c5df896592ca1d2a5dfc0a70146286c6e385f10c4d25964a28101128e2f6405180a112ca14fc2a780c501d20522513c795146601940188a37138202644be85670ae21d2c50d8a13128e25344a2842f08120ffc5ec890f0202152c2a7853f038a02ac5138ba11e2219b2513c74b128e2f644e0809912fa18d43b392370f4644243e64a078d221952501c5850ec6123436086b68b3b0f5c131c21306c501966778a03006228dc043808500c6022413185b10b4e16bc50f8bbf14661e5451d806514160f5c0338a070b3a0d941b68a0f06ba0d6c0be80e30602084429a88b88b3b0ebc07989c1013225f42ce8c0d0eca1b743e783d9110a2204431897318560c4c8fb90f48b3b0ebc60e406781a60df41669123247101965df8a33010a021c0448031146e098c2d38a1f0b46280c6988a2b19fa3e840698d23006228dc3ca8a3b0112021c0428fa11f06283c1be806300ca0e7c05380a30d821b54513868500ce1b1432b8759145e250c2ce86269a470df458e895d1bd2215c84f854105e6289c1fe82171e3533f65df8a331a6228ac0188a3714060214043808904c6169c50f8cef0a8e0cac9168067144e1b543b289630f7e0f641d08d2280cf00c451b86850eba15bc509804900ce38b43b286fd12ba19f46388cfc9a6300c451b8bbf14661e5451d8085010e022413185a7143e33bc2a3865f0e0e1cdc698832b214a38b4916c3652469429651b806500c61b043628a2f0d7248d41ce83531a47348c1904d319476021c04280891f423e0c8dd8a0f0d821b1451786b90a6e14d48524bbf806228dc13185af0b4e16c46778a03013225f43a7894512a22f3c59981010f7e34c450580f31a4a153c12d922d06fe018447a923d00fa0eac2f18bbf062548f604c89c112fa1f3c8408b17247707941ef4e858e1e3a12916c74f128a0404079825b1a4a1d3c4a887bf138202641ec83ab075e0eb46f3c7b51b4723d42f14d3199de00c451b874f12a21efc4a2894d121e0214043808904c6169c50f8d310e8a379c6158a3b0bd648b473e83d90d8a0e846d18a2ea45b25140808f7d129a24c43b0922b8e7e4344277854a9bcf33bc0188a3714061d3c4a887bf128a04044a689310e920214043808904c6169c50f85af0b62168c2a380a7014602644be922b0bd6189c2be8459246e1f3c91680f103ca379c2a6523786fe1b7473e522d810a021c0448a1f0bd600c451b89c1013222fc58b851d0e821bf415b878f1acb0f641e28d64a45700c43a4879aa413034c17951f781e2177c2a64d3199de1d3c4a28101129a24c46988f7d21a2152c8d2c4ef0e81)) (q (ReplayFast.packedGroup 6 0x4d4e03881a70592189a9a8c06f0465310e0248753188604aa5fcc04917f14d3e33e825118f94d362818450a69708b417f534984a20f2c18f53478e561cb47595345845e475c32d5343888a15829a0c051029a051c31185768e330f143c747178e321c5a81ad10d20693bce3888ef2a67f038417e50f78b4e162a331c3af0cc618cc87b533d90c621243198d86a6771afc14f8f66a67314d429b88de989b0f6462682eaa66f0cb40264e79871e39e28c9c36506ce315454b50f786fa0b343be896b12d225c442b8863181a1efc186830f19662c748b982ed2326066426890f6a66b0a74144533387964ad23dcc7110f723402998c6e70d0a3b9c33e92bb04261afa997c70715994cb634286549dd319f4774867ea65708b432d5299a532255a994c96b12d2245c424833d0d494c9e0268482a5bf0e8c96f532584fe005a991cd8d14c14c863a689471892333a98fc63122394c761098289012a3aa498dc6830cfa1a1c22853198c624bb298bc24f0d214c561b081d503014c4e37e873ca623207c0f4530f8d0e31f2986c77526170e441c78074a61336c43ba530789222d2a982c3af14f14c0e380873ca6032e2435c8b51054e136c37d52ff84d22e1a97ec62b19ea1b2c5c052fb8e561e3c2878682a0eb17d483a52f9852e0f6297bc7010f7547063a68bd11b3100c601891c0a39f00c48e751d78062475a8eec03123b9476601891d8801f00c40074c1180623042756c0311d59398e0188e629c1300c470440178062005a00ac0310029006601880189c1b00c47064dff806237fa646c03119192d4e0188b52971700c45c5404d80620132027c031009d2dfe0188b7e80eb00c403a4b4f80622d3a591c03116452d460188b50933b0d841ad81d513394bd61218b36a5e72b848e38b0ca5e300c471280150032005c0228680a5df0ac439f52ed859e447290cc62b24314bae1b192e983460602973c2a506013e5e01880191f2d4b965ca8b3319e61d1418852e394fa090c57352e1875e0c3a96fcfd10e994b762998116a5b72fb48e351db8062476a96cc1af07394b5e0188689090a12042ba804ca5ab0e8c7e852d380622c8c35c52d180620e441c7835500ea2d4c25585a0a4c700c4191867f24c619f2967c5f10f414b362b187a0a5970f1c1ad82bf0f1d39ee0ee8e7a98a7314c5e04907848618a41118649120e20f412f52c98586094a963c7071acb359462b52c5875e1e0a961c6bd0d6e0afc14252c18062005c00a801911b14afe1d18d86a57b0af414252bb8a120fdc25a47e1803e12bc14340cd8f9e1e9c06681590fc14ae60898326a56f007408c52b58e5a1e3a93ec1d324f94ace0d381f2a5631b1453552af881a118a956c36d14b54aae343867ca55305d41b052a784f61ae2952c36d23053b8677080d6a54725443df8947181a0e04307876ca543146c2058462a53f209c1134fd192a21efc4a28b33128e21b4606836d05aa306488090191d7a0d2c1a484d1031e1b143e69195040a3f42898c58b0b0a07048984315876a0b5418a4105820a022a3e0c7c10ec502d605a81669bef01246fb529d84d21a9294dcd9918f2440294ccbcf1b314a5e128867ca52b4404949cc791d454a467518a5aa51f1034946c42f106d4a2e52d82d514b14a2664c8762a50f088c54a528594b60db4832528383b20f3a940c06f0b9d49fe36a8a94a4fb02fc0bf527b8daa32cc533527994be29a46e48a5c9d6700c400a8eb2a4ef18a4322506fa0de29a293acab90b4e2b5a939c50109aa149a938cf7f1ab949be0d5839ea4db0d8c1098254a4d70b143995123a2462d8a934c031002e006400a8932a4cf121c24484dd0841499636086b713ad498e0ec8b7ea4bf0ff424350ab858638960188e249d7300c43018eb9002e00548cf804300820c9a809c0032025325616a8c94a13b1b548554f698d8642726c6c77724bd27fe3428f688e631a544ff46cf8d9e3632397c031034201d22e5c72f012a1cc22e3c5c700e2172a809c0392025388e04f8e22a20f1d14883500d81a640327c1c7771f05498636a8e2c80d300a403448bb805222ea85cc03d2171497e1708f829e2300ec7885079859e41e27b4cfb71ed13c5e4d58f16a3d318ac8f44ec787d23b1a686c6311a19332e3158cca9313027c4c45071807a41c2106c29104193d9e15d8f669193142446449a584222692839c0bf20e549760188017002a006446f525b9bc629d263ecc7d24b1462e05f918aa4b300c400a8019002e2712627c031189d389600b8e24a4af201c4675255865a3fd2929c633167d494600d822d18c5493e1be8d5aa49b0fd420e40c7818e0bba925c56d24930cbc3ae524792860d6a922c3c5063d490e3a290f8a483043c1948322981701246058d48a47f318c913801b23c548f61b989ca8f831f044ab523586e61d92916c3af218948a6149825ea4271d2c4a38c0d2201474e1b691012222254a8e6c211046544b61c6877490eb21d41c350f585061ae2852cbd90a7934261d18d08a13f23fc624908ea02f006c1078c629ecb0b341884f1b8c5e07f43234e99a3a61c7a6e3c0c506ca0bf26d1c62b245135966a08782944735a43be40318062288a698c7590641348e344867a9947397c3b14c91852e0f825dfc32905f528ee1d9877e946f1f140254a338c5219aa517c235042928ae19681189437) (q (ReplayFast.packedGroup 6 0x77400b8c4f04fa0f1c1e093cb277e44b451753bf8ba237b49df94070efe25ac6ee864513ae504e3618b04a7ff2be487d8b06a79709f42e88689042a085c9e5877f12d630e43a58af51ed22c0a9e5caf9160e4f2c58553dda3be0e849e385a102f60d6400b8c4f058a0f1c1e082151d4e085c9df8ded280e19249ff88fd160a4f7457f540795e22bcc53f94038c4235046e853ff860a4f629dfcb0d16022c1c5448b7d048623f45ca8b48a76f17e4a01847b08de11fc23e83fd280e1944343841b0d164ffc468940f002e4edc0ee940f002e07642b093bf0f3d5046792877ca77f503c00b81cf03b20e849fe8259042a09e403a87a10eea003c1b281ab20ca05249df8bd9189250445608cd514a550466fa82ed15ce504406992f514ed504697a8a3ea81f0b1415e86b8a80f17e4a01846f003e0ff4210839b280201c49ff82170036005c0bf82c50b421adc2e894070a5e3a9c306868d0f2e37b41d0940b0efe25ac4b48ddd181a192454a8af315ee50361b68e60a8172c3457c8b01153e2c1c37f940986da4982a03c01b02fe50163c585a0a807007c20f841d0ca2135c9ffd3ff280307740ea85a0a7ff005c62782bd04294ff61e683cb002d4fee049809507a94fb69f6900f153e2a541828a96a7f306840bf53f7a01e2a4a9f6d00f15394f765e786209a072b545808d0315654f6e9ed8af6915b0b3c45653db99d22c129b1ca6914c229ac7298a5c8bf317e404a8093003e0ff49ed865127ba128c25885010a163fc420e847d08fe1a1c1ea83a127da189c3c981e1079e4d8c95993f727f22a6c1b693f0a7f31d2c4a887bf27f24de452d53f986da458a9fbcb0927eb2a745828a6f26322bfa9f9ca971fba29a2959c2fb06020ca49595363879e0d9499a81a9042a07cc18e8317029a03149f98abf157a4d8c56153f380464fc657e8b0316124d8e37f93628047008c3a553ed87421e843ba800f266a085411b93eca7df05340a781a701cd4fb69f6874f15d54fb64a68951121e1efc5738b4914d63f7454c53eb8c6219aa9f4cad1151e2b34567931914c14f9e55f863115794f965848b05150e2bfc9f1c6ff27c318c461153dd8bf2025404993dd07a94f7e55f87b915794f769ed86510bf20254049801f00360e842fe93c902a605fc038806f0346067c3ba8ff1083a11f4237847b0d0e189c28a86fd0e4e0a2410a823715da2bac3a7894710da25344878ae70cd61d143188dfd06962a629edc5f9012a024c00f801b08420e6c038817f07aa4f262fe85a0a78325ac3bf52c795e62b2c5788aa9085e343284ecaf30e222bc24d6caf9160229c484e8a888bf34f244d6801f07424b1c34586510d0a10749e084d70ba217e42f491df0f3a1dd41a98215046e2b9c5fb87070f0625ac69f8d010cde2ab42178ace97ef2b545598b0717ee2c029ebc25904294b1e9e489ad003e0e841fe84210736107c03984dd23be11bc34485cb27a617442f4901d15da44b43ba823506ca0d4c10a823727ae4b1c57987b915e14b1e96393d99ed22bea9ebcaf9273642445384ded9bda2bcc3188af0a7ab0c1453353d3a3be4f462e58514a78314bc32889ad003e10749e084d723be16842e583590cea08529e6c8fd16ca2f3c4a6874b1606342c58553c9935a4f344d693c90f354f3e5828da315ed4f362f4879ea79718ac91053bd95ca2ba487d8aea935b025400f83c50bfa4f244d693bd0d1619443428259042a10741ac84d70b414f269e384a326194f1e2d083550ee926b64d693bca78729a45308a6d14d6487c52e49ad8ca217f41e2809507421e243d0852f278211f4237847b0d0e106c313851504b20784258821506a609dc03a81a7060226b49e18b09150e2bfc16692f4a7874f0c5428afd16064f16166911aa7871d344a887bf26f126b653689ad07bd4f06328801f083a135c26e85a10a2a0d6422a867704294efe43089470e962a145298d6b15a14ef62fe801f0f120e6c210841f09ba11bc28a53bb88421a2c986879aa7730e4403a53b78bda073c31353b589ba10729d9cb1b06194ec618288dca75f139435b52a9a3b64aa29d6c1d903a60d8a9d5c2c107ad4ea60e980bf02394e9e361862b1be14e9657f85a715b54e8e0288150a74338d4519539f84821c54335539d8be617bc9b7c01726dd49c63189270a7371b0457c839b0d6e1b0c583539991a634929cbcbf1163d4e5616e882ea7271c843c753918e42314243dc87b077d3b760ae8edca71f0b04129538d873612129c5c6030c0238929c4c107066d4e1e0dc8f90a70b0f342fb878ea7071b148dd53819b2e1b0c84d52b983ae0d8c73d829d050d3ae69c086010f161e1c75c855f84a20c9c95c855f1d4d4e0629993810f1e4dcc70f853100860c9a9c0c3cb079a1e249b092590a62023a827d04f06954dfe1b98e60a6fb0f2c1e68018a6f70f340888326a6e704549a352b99e660c9c95c934726e60102799c3cd1e654de61be83daa6ef01440a44e0d889e38341e083c324b14dd6855867ea6e711343415371891a16129b7c015003223ea9b6c6c32136191a9b5c51303ba0b1400b4f7583ce3dd29b4c7250e463aca9b3c115079a387c298853301154a7694e835aa6cb0db49b1c6c51c594d8612780170e563a6a9afc1a903e54d7600c8015002e00829adc94d26b31b14877535787c6126a9aac7270f1d) (ReplayFast.packedGroup 6 0x4f6613b94aaa37b2c0c57e8a6d200f1b148de458f805e13849ec86510a6a3fc4803858f27b2503c01784e10b26327435b86bd0d0e1cdca17827900ea16f43cf54ad9f1e2b52942d28514dd52ae49d8bdd123952a654d8d7b14d9401e2c7802f0b261e2435b458f805e163c80354a794e232c452b54a58b7a01d2803c535200d528e6c18a6aa9430c0417d832901c5527e1679022a93b2f74561549b835a06bc1805499951e03cc5205497960a2ac45698e5315fd401e9ec8651005e138464e8ff108de11ec3439007292b1e6ca49c5bb0f3d52465ee8a8ca91b2a345628d8d14bd401e2708ff1291a401aa47c74b17ba253455f8abd14ee243ca18548d8b76522e2d183fd15d651865ee8ab8a00f13847f885a307420ff43d085bd28c252349f2948b1bfa401c4ae8d82a91b168c1d083fd0a6e039c071832905f60d94a45c78d290b461c3b354618b460e841fe948527ca52343a6948b128e0d945ec830128c1523654d8b0315fa509c542548b8ece401c4ae54858b460ff429b8593290952269c18a6ca90f0ca417f5485a90a24cc49d8de111f152169fe87890a29518629e946106e62a32a41ca9d14de51d61b3943aa8e72a745438aff166a2c22a37cc191529401e4318c390e9a2a6c57e9007150950ee54e8a8712822bfa9ecc5f9005d4bd655d8bdd15e935464828b6517d225343a5853d158127de16a8df0938f4f64578478d95862f7458445f98a6a14b2017d4750bf20e84017878d0a6e271c345841728e5271e3c681dd13ee51d4a07802f0bf20e84a2d86b70a2600646a8943a8f1b00bc4fb9475281e19444e385f9074214d429b946f288a023c47d84ab28b63fc43438f9717aa4972017c9f7005e1e342cc86b6805f271c1e483c513ee51d4a0786510bf20e841fe85350a6e51bc49d808f0086011449c84ab13223fc492e8f9725ea008c01780c51f4251ee8ed8300a8eb271c4fb85f907420e6ca00853728de51ec35b878d0a2600642e8841f011e51d4a3ec6890e6d51ee1628b11011951be2d083590d7950ee00a9472944f1f6436d87cc938f27dca0789c703ba50ea4e3c9f7138e503c2fc83a10a6a3bcc23e847b0d16511429b891d144e34ee69d8e6aa88b14dc0454a27874224cc04788d9123a1d2c4a887bf210e189c0f08a269de7516c779841ca8771e2c1ea53c795ea2c2c584830515f93bce03992c293ef17e44fb94452876508ca378775071e0e4403a84d7083610649e385d10f163bcaa39c8fb0ba251caa37c5f913ee50eca11944528de1a1429b947b28fa0f5aa40c93911f623e4a0188dea8ff3504310547da06614d4a179339126623ec47c80410e221b145cf91bb1f4151ee29b83c5285e467c00c926924ba23e4a3cd4310dfe51de362907aa8df17e44fb946f287551d648e8c2f11f551ce3bf8bed123951be328946f0f353bce2978537011e517447d802111f223dc77988dea8df51141e3946f0bfa17aca38c019210d51be1e3944507420ff429b9439285e168400c92691f2e0d5449d874b12a2008c3df80c5060245747d0537f95362c0c584937f14d951b65838ab31602487c56a546b92d651a669f9452a8cf2c145438dd115fd51967308abea8c751846fa8d8d153229cc88d8a96a8c3296c52c8a6b284e29a2a2fc5290a29517639a9258a6474c8c54e4f779eee29c2a2dc4d707e61072a2cc707152d515e5828aff16122f263a58bc91691515654d8b0b1b1a29b2a29cae715d250c453e543ba88a17e4a1d942307a9514654e8b0d264736345374f8fa6462a3a4c1cf8f1305513e3628a9891132224232544d8d8a2c1aa1dc78b2875512e5478d251481512629a94478a6e249aa22c09311a2500269cc2cf1a71510e3188ec90c4151060a4831902a150fe8078a9e9e1f0b3c787543b8bf250ec29a85372846022c1e7543d812a0f3aa1dc9f70ca217e41e685350a6e010c01f804128720c8c2d093f902fe01c40d1819f083a3fc4180847d02920cdaa1cc8d107e6023a943d28714b550de6ee8d3f0c8a4b1aa16c46f279b0fc422850db86fa424281eca99152a43ec54d49f78bf20e6c4e389f7278e1e2c81e879721b540f64e3839b13ee50b42fc83fd278e1e2c2e894010f3e17a481e942aa1b714d4297853713c527dea1689c70bf227dc86d93cca86b14dc99c8933276223eaa19c04123c5436e29b8535083e24cc47d90db11b94f364fb83a107fa14dc29a88f911ba4f34674503d8032005447c903d11b927de1cd940107fa0f14a17919f00320054934841f11f2237436589f711fa2d945ca894d0e963e5c344925d2863090c5a45405960e2df456a8b01156623f45ca8e52938f0e6ca0085f9285a0f541cd9401285e271ca02542f8a6a14dc04749c7803200544e38420a85b17e4a11542ba7fe2c2aa14caf919d22c1a9fcc0bb27f1509e16a911aa84b02fc08c93f902a1508e29a853701195086576830515cd507e4eb876496fb2df4586541d953a2554537442388f61374211541b80e201cc1ce541988de0fc420f541786fa299a65dccbb12d150565588b0515fe487c569541396ca4ede4af9100945f275ca098af68bf317e400f93b7145e19449df93dd002e05ec0ee85a111a212ac141841d0d721a1c39b53dd85824f2e13e8214a77f0f1c1e48016945f4edc2fc801f07420ff4210839b083e01cc8ef846f27ba)))) (q (q (ReplayFast.packedGroup 6 0x28e44dd8a9f16022b545388fdd0046376c1d383a5019e08641f090b903c23a242a554c7a8ce3504a634d03953e2c1c5808a8905aa090c3188d03108d5496782923e9de75494779552987522a2aa93c19507c154963888ae6aa471dfca9194be864b38947598324aa471c44a614bbd977a3cd2a90c6c50e79547e29b9510aa3b2a646c68a6a817f02fc02053f1a7e22a6c1b68b089ec73d8c54f4d03921e340aa8dc3a91535545e0ed9516aa332a7c586944d220151b6a368b0aaa2f074c2d04ef39b322a4a0bcce8f28b63bcc59586bd1c3e05e40ed85a0a7d3516c20e8ef30d6e1af49d88071003653a404987368d6b05fc3cd434f869e0d240df8168868f2b9c6038aa682ff1a6c0bf87930eea00bc2978537068e1ad44d4931d0ba217f43c3942d29de4fa43485515959a34945275513959e349452853e986ca106c00794fd15362c0c57e8a6d128218c41678a85111a234ca8880e90a9a4fa2a88c3271c4a53ec02154fd95262b9c532931915d14c763c794e10b411ad61b2869b0ca200bc8df8b2b0d0e106c00786b50d6e16643c746b5a9ee42ac00b92c124ba4e24a7e43478d3605fc3c985370eea0d9401785ff263a022c3c793930d6a516c35e85a104d2054c0bc8aeb0e96251c4368346aa1b3e4c06b434795260d1c53e46b581221dd41b28651005e0ff420d800f0d6a1af410a859f04b22bac3a789510f7e543408581df2a1f07841f0550d8e9e251ca85cbd924a72ae45328cd5149505fe34d8651005e0ff40bf80910bfe4c749c985370f1e022c37e81fb0f421a4423e847b0836189c05286b503c207b40f7821500ea08dc14582a906ca494c8608b08a4a743044d989f514622bf45608a531c5a0f8436d8885110637a469f8c0d0a8219ac04280c924a554261a7834b055e09c235ac6b504f216840b8807497b72f6c231531d8bfe024404986510a5e14dc3c7808b0e661a1c33a841d042a01cc98e550794ea2a04541921f14f154167cb8017258249a48cf887f11664b7aa81cbb5130d54063c394eea9ff29d465b8a8082ff1a6c328802f0f4217ac29b878f29ee05fc2d0945b0a1a1a1c85580171d664b0492e9269064e0db4a7ec941238905fe0bf8071033e107423e847b0c4d3f4650a8997151a29dc6378fd0a9f7092c19354f995d22d2457354f79d52508aa7ac0d300453ac654d8afd21522a12595d45b1de64ec400b469b8a5a14dc210841f08460e6c038847d165653ac3cf869b283200bca15868c98df0e8c53b49f7804606645ee469b98de14b429b842307361084038841f08fa2caca75808b0f3e0244039828901261dd41b2839b005e0ff42ff85a10f1e054c0e986fd0e6619d470f8215042e27dc3a58947129a40f44988eb10d361cf24fbca9b15ea2c0c542862b0d8627da758c74505aa488453f469b90da22341a7869b1d612cae210807300e20e6c29b852d16561adc35e94e925852cae637839b0a5a14dc210807102fe168420f847f08fa50643ba802f29ea17ac30b85e91c0a1a3429785d10a6e53bca2e90ab28463aa4a6882f523f22caaa7ac79f073614b429b842100e205fc2d094190bfa1e1ca77868ca9e70b5454254f194fa0b5444654efa4b23a9c4e24b2b96562a6c5858ad1150a294ca25c2d51b212cae5958bcf0202512c7518ad529db2a246928a56a897512c53940b9817201021a3c2d507460d1a637cc6f0a6e14b4210841f08460e6c038807308fa1adc35e92c329d21e84a75c5ed277953a60bf93250a2616829d8c6b7057e1af27e1c015276135fe57c8fc31afd4ec6934925d002e4ec49b74ebb8e523aeaa73cac314de335452a54e581221cda13ac72904ea1ae2a15d3931d1e17fc3c389910d720aec92c4c6f805e0ff42968421083e108c1cd941900e201cc23e8c6ea77b168431381cb02fd31be29b852f0d1a53942e893bd0bd617b42f4945d28463a9c126942b0dfa3aa43bd823512d6534461c874b18dd53962d0817f0396189c9de54e3860a29faa70c50d11a1537e54f8b0b15121d2c16a83a3128e21b41a354dd875e29caa6dc373069d536699286b8a9af09e435e417983a605e4193821301154e26193831f27120102a6acd411b314fe69fc8300a9a70e8c543528b9bea4a2aa68c327063e0ca44ef54cf86420c7c020824b1d6553361da8a7698df2a6c57a8b0316122a1436589ef18de27caa65c251064d532654e83b5150d2df657c8b07161a2df45898b54a98f2a7457f8b05150e1c4459054c587522a52a61c3a9152d53061d48a9ca97f0ea454c54bd844629baa39ca9d150e0e8ca394eb19d622a0aa5dd46f0ece2d546fe402f8a6a00baa5cc7070e022bea6c0cd8114e1163e2f48514805f00bc270858f297219447f84d8196022acc5448ad5160e18c421786ff059a3602a5cc52d005d163e29a858ea2b30f048ac52f58ec62bb26a8cd5125ea2aec6748abea5eb354497a8bdd19d22c0aa5bc27b0d7935fe57c8d7f16193d2e7a58acaa92b2b4c5378a871ad62952746c5fd0e4e3a322c7c02f0b1e5252a5ad40f04f652ce35c86bd296312c439b54af83b23acaa51c6c51505523e606948b9966528a2c7c02f0a5a327434386510b1e1384a45948f0b7a01d4a55c27b0b261af2a47c59323be5122a45c3c5078e029427085a307fa522c2de85bb00ea14dca5593e5291e46f2a55d1db0552) (ReplayFast.packedGroup 6 0x35cea11942f0e6527ae0bc802f0d3614dc896865113d61a143458ff100e201cc26e817f1ae61e741fe948128924f8c10a95372aa54f8e1ab827d263a4f249f1555384b2084c75483630b361e3aa9bc32b210a0bfc11b80c5157215044628b9529f1520629b91df124d35ce29b912d0f2a4ef429784550f2a172c2c783650a6e52042f6859b2a6e0d8c6b9823727965546a118286a9030d943ca954f0a5e11542e5858f0a6e16840bd83570eae533c6b98237042a52041d791c49ae7553ca5c95511ae6321c4b589691a7e303473094969ae72a045438b491ae63982aa8caad15f62b3c5419541885e5502aa7cb0d2a8b2c04583944d2a4b1bfc71649eb82f200bc34d912d13d61a1c20e807328721e6aa16c52f0ca250b4a3e53cba796005aa3ed4ef29ee5172a1cce5d0f414f8e2ff80169cbb14dc2f590750b424e4c3c792b502f61bf400b926911f20a1c3628e5d06b54ef68ef808f27371adc9d8873693d705e4017853713d61a42843c08b210d27ae328841b23b651ec1ad835d02ea1cbca50827b04ee247447c88df27c624e234dc4d70736476c328835b06ba51ec0be872f04f609dca1c4179a7be4ef4296877502f238142104179a77a4f7c29681790eea0e5400784d707260d943cb87570d3600bc1fe841f0d1227ac344954528fa271c549894114f927ae60d908524fa08dc50b85a12a4a0bfc2e889eb018a4cec6f6939b208225ac69f94f8a7370ff457c8ac527361e92aa6d00f2a3a2a5452d87012701552ea8b811893cf02544f35549811a023c0458fc2aa8f2bfc57b8a872a771c1c50754e9860a2a52a63d0a91619518e6c68a66a7db094418f4c01980229c29ded3df0d3605e420f8689277a518c9f6547da7621adc96186bd0a6e51f404994e8a8c74ef40bc93df083e1a2423e842100e601c41cd84230a5a1a6c017954728c6502ca9d94c6aa8f1adc96186bd0a6e53aca7454638eae0c84a8b927d0b4217a429b94cea77b1a6c3ce817927be107c344847d08461a6c017852d07361084039807128360b2ca9982330422083c00d86bd29d64ef42e585e9058e3f0a9f4d41b05f54f7ea3181790d161a14328869b005e0ff47f88c9d28b601c403993e90eea1d5c3cb8365072e14bc17f80c527be551454994b928d63662aa2ca9f1602250454453df9836421493e82370b4217445fb94b927be1dec4b595439bd21502aa0c3af1c2954fe6068820aa7742a4a9d8d8d06da29a4a9ec94114b154ee54b8a9f14b62a643839382aa732a0c4a08afaa1532a7c58090a91511518e0bc868b0d0a194434d802f1fe232749f484dd0d16516c64e865100e2506ca9986850b961a2c297853727ee11542c794630eaa4ef4a759536a8c7518c6815537a99e544419689deaa6714dc0bf469b82f254cc34d95358d0a1a2420f55338f2205e2a98cb130c89537e3ab91e2a8131b548e94b2ba8622ab234dc179165610841cd879515261a6ca044c018daa3002a04caed15ca25e4532469b8f2a2a4c03985370d3608cc10886bd15da2b944ed9408a9530db4a6f4b2b82f21e5454981790f2a2caca5454df928229daa54cae7293b2bb4a48d0a914f92cae0bc86511fe201c434585370d36039c29784dd0f2a2ae43aa80510f2a2b9c22a879528b632741fe8aed154e2b24532836d085e0b3c93890b115d2292c7468b2b065a545c0a6469b80e2506c0bfc30105f60cbc07141798d3605e40bf8c9d0d0e16ec32883fd29222baa35ac3930d6952462e08b530b4652443a5949d0b4614dc2c98bdd12762af452f94d726322afaa4ec3930d6a0c040628947128a2f645998545157a09d453b417f8d3605fc0bc868719394a4e9498c18a5332a6c744d299183105fe0bf879a98831c1c6cc4275848637ea0bfc1790d3605fc13a4ba38ece0db46598a5a8b9f0db41be8a5a84eb13842d1865107fa173c13a8b09158214f46f4895d293652a213ac5a329221d2ca4e8947181a35eca4d8a6482ff05e434d8651005e0ff464e846f08f605fc5608b091536168c6f58c1882ff13842de807507fa05fc2d1949d0b7a09d45f888218ece1d8c3628dfc84eb168c13a8e8d014a0aa413c899510421d349c4947317ba3f42410c6b50a6e022ca8246b58a6e52820bfc3650b460ff43a58bdd128e2e8c561417982fe1e7c34d94df02fe05e435a87751d121d7c1b2865107fa516c20e8071097a1374702882115362c0c5858701075222e68a78d98904314bc32f857f104222e454c8a8d0e96008c3808c41018a311ca4385d10a6e15f49de4ef59dea366245cc57f0cbe22e4410ca9f158a2acc3a58bdd13ee25344a885b7182e1efc47288eb07b2254c1f0882b10420e9c1d2952f9e0254b602481e8a9bf05fc34d86b50eea3a2434841798d3605fc35a87751d1200bca9694df0eea0d9454d945b02f21af454282691f71537ea96869b02fe1ad43ba8e89005e1e7c3ba83651d1e516c0bc8b2b0d6e1af42f686fd04d216840a994df0e9631064a28951179e1efc6cc8c4114e554b634d817f0d6a1dd474493e8aa571bf46cc4e8986ca1d7c1fe857f08fa11ec343841b001e1e7c2979455291a1d344a887bf1d122d3438394c327e52d363a689510f7e25145e7894d1262251c5ec8d99151e296c5ee8cd513ee25dc3a083e1221a07a45a685b69d131d344a887bf128a04044a38c49291a)) (q (ReplayFast.packedGroup 6 0x90c60555898cb614d4116891cab0f0a8c1cf558586fa297aac1c22f0cb555ae151835e9a9f25746ee956a8bf353043be406b80d600bc3438d4e80d717e4035402f80d61384017853508414f7e1be8a6c805f00bc29a93dea37b0ea47b1469b959a2b3c53c824327d500be328806b09c246f4017806b0d3656065a9957f8b2a42b2a45c19107c1519e3ea8061108a247c45b90a30dc6126435651bd8a6a3fc23c6d1db02fd1a6e03584e1005e1a6c03a8175035e0d7234dc02f00d6353c20b95730d36168c1fe878d237a2fc4a454d4f80d613846a74cd7a8ce350466b557d848629daabdd3eb0cde10bc556557990ae493aabbc629180d534ea698a9caaeb18c43365573a96e165c8564cd795fe2c1466b8a86aae301140208560aadf29948588a4aa84f2c045838a89284e2a7aab6cabf15764e0452f556baaba2b92aa6d54d287d55a65458aab04ea29d2ab3cd8315d101ae29a806aa8432bbca108ae4aacb0cb4aa555639cc22ba2a1bcded286d55862898734aabf25746f49252aab728bc4b589691bba3034aae955b15ed557679889f314d5556e579948114cd555e5568a6b157e004c52853f990ae32c24d4c9a927f1546ea5f94c31a02243c4a6874f2a3555561d48a8eaa470d94a0f550baa461deaa3ec22314bd51ae68f945ca8d32ffc53f545d97fe2a0aa2bc3570d79511e3658ae8a85b52f4324542b875e2a0aa0cc17b06c54f4e5818af314d62a0c111899893d7347c3808e4a920f143c289868288ff4f2c211c24d002d05e613b821480d705e434d802f07fa14dc035953513d60e6c21191df276223cc021804111ba023c0459339064e5062211c9eb08421a6c035841f08fe11f4038839b2a6a14dc297802f07fa4f4c21187570f2e50aca8b832127de241aa15c0e703ea054408c8321120f2b9c48394b915ce37b4971866b2a16242a483caf914e2241c5445419920e467a211d3d30f3a4f4c29b89eb00d654d4aa4842100e61a6c11a807128320e6c2118179005e51241cf942ca7a701ac4f5842100e601c4a9a81790d3600bc1fe87910f2a37b4517839f15ca0d6c1ae864504d2166c47e878f122a1bf45c38ae893d701aca9a853702f21a2ca2d89eb23be4ef43ca892693d701ac3288ff109ba01c429795350d161154a2d853702f21a6c01789eb0f221d543ab8797288e2ba453280e700a24f4c0bd95170b424fbc19085d1271251ac68f53d383ea4e8c08c8321271252e4573863128d225ac3bd85d127a64f2c11b8b49121e29f41668846a7132c045598ad5151242f452b49eb80d619447f884dd00e601c429795350d161154a2d81790d3600bc4f593890b9650ac5778aed29722ba498e945702f60d741b1836528b9515ea16836515da2bbca5c931d28ae166c1b1945d84d22e02a2bd45728d22574730542d86ba393c2cd93d3279550aea24858f27960e7c72753898f2a0e7c1ad835d04d2166c3c786fd15da2ba4532931d06fa2e063628b811cc14c763188ae693d714dc29788f3008623dc0209339004223e4193842f238a0b34938406b93d601ac34649eb80d6108403994190736108c29b81790d3600bc11a89eb0eea0d9498e879f2856477c48e88f3008623749c4822313324712a15d4490a6e3974aaa947ca63b1084039869b046a50641cd853702f200bca15931d11e623744e288f90dfa4e024f5c9eb0f3543061668be49cbb0234047808b28b927ae035869b084201cc11a9419073614dc0bc802f2856397498e892680d714dc2978179005e0ff4860847d083a516c2bb8073097a27aca169557123a24ec0218041006a21fc45989330042271419386fd0e9647144fb894d128a24c45e78fed0f9a397447d8c2b1d0a01aaaabd55713d53ff67fe87dcaab31c0458649eb93d643029ddc3af1501430629b869b005e0ff4860868700a24eec8609557a85a1a1ca2d865102f200bc8ef931d0f354f8e66a8a50a63b4c749f18e4f25f64f2aa16c69b0a6e1a1c20e807101ce14bc01783fd285a247449d88f3008601049c480230666034c9a088e6a85b05e43ba8687083a1374a2d86510a6e00bc8ef93e30f3e5124a1695558bd216841ab82150cee19d42c753e3a7c60d8c10a859b0cea1e3aa70c9170d4952061be8e60a1831a440bc841b261a43043d054578b424f4c0bd9552a18311fc29b869b005e0ff486093bb923a24ec479804300820c9c01180d311ce0ccc9f750c1883611ec328869b02f200bc86093bb02f143062f586270f1e0784a4091df0b4205d403a827706b608541b2823728ae43048de5481a9c250e62cf940785060d8a721d1db1c8651ea9ecca7f075e501a34dc179005e0ff434d85a309c214b464e91db0ca21a2c1ad835d060205f49ec872e8eb71d6c2b98c6293d711f434849c78602050c17d469b82f200bc34d8537225a0ff44f58421083e108ca0c807100e650e434489c7124e477ca4083651bda28bc572864516ca23fc4af892d283e2bfc8cc8b04a9030d6c108817ea63b05ec2ff931c938f14dc8968795289255248ef8ded0b96163c7e1827d06b60d94aa782cb2972271c1638237049619acaa3890b181a507aa1cc179225a55543cc89eb290205e4896842100e600bc34d9438aaab27aca408179225a00bc34d879b084201cc72e5553802e092c9e55537875e2a12a40c9eb0d1951260bd85ed0b41) (q (ReplayFast.packedGroup 6 0x59be2a0966d954e1034572566b87924efc00c8015127504260848040acd33064549566792625996385873cacc709ecb2c8b4511f5598606788ba91d7018447585b717b9597e0db81e8ac8b1d344a38bd911fe345432282252c89361e1d68d86ac8b103c45d80612c8a3e02b2eccc11495596e93985270a0e1adab2cc27b2435595e3148d14acab36646438a72aca72c8c3ba486f87520d9c167886e85230a4434656518a6e318ab27c4a3094e115ab26c0e11645592e1738648ac93168c28b8626ac8f0184b22c8eb0b6d590e1418214ac833d045a541a7834e06a417e563f9482306452a563d860a2b0ab1dc30515a558e63e69395a72a1e8a1a7c2330422582a0ffc00705b607fc1a7563788660fba61dcc3b161558d615e835cac6701ac2734d1d9a3a1682b18c869062558be13486acac5b006c071562b907e428ab14d1c11529589e8518cd8ac4b14dc49d562385ce008ab10ca93059e2992b0fcd3914c9587604f809b143210bc233561b89f613c4957561985ce1502b0bca6b06e62a62b0ac2cf105d584e2068bdcac23306454b560f98322362b06c4ab23bd582e95484ab0d794aa69548074ac1325748a2960787624722b02c71b086a19a2b01c237063d58061e183c11f2d57fe8ed95f2abfb0b7485c55fb813a0f7aafcc4ed0cd14ee6af98e79277157de0078774abeb034c0f455f386ba0d6c0ba95e8abe339e45a955ef81d204a2af6c2410e3a28caaf5c4d10c8957a613d8074abcf16e4273460f92a21efc4a38c0d0702183c3b355e58a5e2982af1c3b10ef95786267876280cb0e1403251cd853647328e4c0852391577e2d891090ecd57662978ace8dbf103c36f8644a23f13d488f55b191fe303450d559986f60bca0f9c1cb033e07caa85cd4714fd4ca64b493292b31524e6cc9467a6b225b29a2c07326890a461488b0b0f3600bca4986e528ce196c54f8217169a4c84538549385222c0458386ff1616542cad8829116021bfcaec8a9f0d2211643188b0b13fa28e43cd949306ca003c25e874b129a2544498890f0f7e1d049cf8d5d07b213b428e83a7164d57661488b0b28ce56c63608e66aa170a445858b01160e18c437f8a710e9e2534498873d0d82519c9768a9e969b542cad842918f3600bcaec82910dca196c5a68afd0e0e2a6c37294931b320ea4a858971236229b25a6c02f0f360a44372865b2bb22d32ad8c22f16a639aa5a6c2170dca1d7c2bf949306ca0a8ca8589430462523435c86bd03f61d3c37e84b10a5e251c4a689450e6e2d346248931121e2f3c155802b2072366454b8a5b151e0bcc8468977019e42e4334550b85461b94116800f09564b0a148c2912bb22a6ca5c83a91b3225b44b889310f7e1e6c39e86c1182a524a598cb530ee90a465f68b31297257643cd950b2b661744a6194bf0c620a443608c110c9e17041ca8301034216843a9848d2b62251a148d5d92b6652fca858691166252e43cd802f2926003c2df879f0a4a139c2468290a0e336645464291a9861d2c3188947129a245c48786a30d5a34346808291055e08144468343141a41c4137551b9b32296a598d5d90d221164a5c951d0e9e311c4a689451262243c5e790392b6636640e3951b29860acc4e886310cd21d0427c873d09962cc2aeec0930bda37baaecc79b28ce30441c881750dca52e436095d915fa2c0c318836106ba09a41d086a50c42576e48d896cabb352e41ae83a117a52fc65f88e60abaf2c1ca2686ff2ba1575661d8918aba716c42d787cc8677303448b833b1cc157461b68e2ca96352c435c55cf820e0102ae6ca1913ba1782ae5caff0bf31c1c2fc55c98c9e1b9c8eb55c78e0e2a02ae2c6330cd1570e18384f9125e34fc68654b3932a570c12594b296d331246069235172e1b045b44d8b885e362c6c2486f90de25ac1a4877d04d2370aae1c213132957061b982cf069156fe1be8b72ab7b1f74861c635218556ee1208264ab73071c788433b86ea0ddc19d8f3b1dc500be326802eab6f16843598360ab6b1dfc3bd8707277556cea5c877c9dff1aa435283ed0c6212645148efeab63245c35155af921e2d22ad6c96b12d234fc60694972b532c749b15537aa6e2c2aa33c06b0f36519c32d85352ae62d4c735839100ea12ac29b93bcaae70a8ca5a95731cd5568e4a186b8a8cf568c585879b00d6196c5838b010dfe18c4297874d15aa251c4a68c49122e24c44878b490cd210d4219879f2b4229c410b89bb14721d7c19c863d0afe16ec3ba8ac506ca0e441c782f300ea035425e873d0d92519aad1d5a916062bf43cd806b0cb6172c348879f2b42250c53685bb0eea0e441c782cb00ea08c4ad28525041e2a1427384a32b4656ae1e183c1002d56a63cd806b0cb65684a5c85cb0d22250cad4822b041e2d4c3cf877507220b2c03a874d0a4a25142738bcf094636fcad155a98cb6568411882a32927524c3ba55a7802a249aad2c2431ba20b345b690f8ab470d8c163817b002d5686896822f16a5567e11882a3248d56768ef8283042a12c435c82c30e6d31fe63f877cab37357458250afa15e0d8a838c84120e156666068e60aad7250cab582309f2f00547cb55978a6a5112acac3271271564ea078e58a94b16e4a525591885e3682ac7c7a91e0112b62568018a50301cc940558da9365282ac5c35d06c20af41434c0b859a) (ReplayFast.packedGroup 6 0xa4434784592dce5ba6a748a9eadcf2cec6bfc305298d2cee31485370a6a55240fd96e50d820c144dd89fd158a5744880870912ba257c6ee8849126235fc36f82dd0e86101c59d851cadcb52cc5cf908503b2503c1ea56ddadba2bb2b71c32b27fa306c84294cf041e042c91f56dd95265b7451796e193b6574267ac01519e9504ea098dc8adbb2a4c57296dd0daa44044ae86292dbf5a4442456ddad762bbc29a85370daa249cae886fd0f1e4ebc1e693fd09625a9c0388d1c99e3085c67856bb8eee1e72b48c2d514f958c667080f32c62236aac4c5bd01cd31a620682fd05f6031410b8c68aad3083c02148d997b2236429e50bfac0642faa66d4cd1519236646c85409f632ab45458a751f6237429f8caad0e222aca84ed09d15f14c9e55f871115892db604980710b72128c68e491d90c634fc48e4b45953a2ac45b68a86923b301cab448d98332591a148c8d905225aec9f842918d1a00bc46c8a9b15fa0a44ac486e51d2e196c5a68a6d06ce1a444a18941168a1ae435e8a850e5212ac2978f9708ae0f343c985372cb62474993820f02160c9aac4c68d005e23641488b090a6a14dc48e96910dfa1c9c3948f9715363ac4ae883cd0d82196cac4820f063e46d4193569191b22c2414886911d621e84b4893f2adb702ac1b6876712ba37a44ab82cf1982035441786350f561e9c40687d10fee05a436e904f01f95b5e16d95fcad872d4c2c986ed29ad598606a9660922b245449556bb91b20a44b3fc79315d54ebe2c993af1371413e16a836d22020e8c82753f38f424e14b3f878e9ae71c2c93048d991b25b0c346802f27e65a146b9958316a65b5cb5d822d29ee1ccab6bc8d92d861a3401793f31ae6560c5a986fd0a6a1d2c4a689312d9e01c4b6985a103464c22ac1c6f10456196a9f9c52f11b20a44b6187930d1a00bc3c793f32b061a44b6b8c110c9e1bbc3b896cd060216846f780e124e6142499356d78a6e14d43ba865b045a0bd4a2294230082478c1e7558396a61dbcac153f385221e3c1d088d92d861a34017874b128e25344a88c4912621efcb6d92230d825b749f991992dad5b7654b919915315b6e29b853516a61dbc32d8217045650bca11808b2d815b666678a6aadaf3f7453556d59526333c53256d38a1a12dab66c7751822193cb6656d195f609d454156cf98221dd432d82a3072d5b360d08300ad972b3c5b18a50ad93368c54a56c78dfe2b32a1ec09328795b161e5878ead872364148879311b21a343728291005e196c5a689430d7a12ac35c8729168a085c74b869124e614bc2cf859308ae39ac3a7932706ca0a8c3c48947046201d462480170352077c085928b20cb0bac83256c19f42333c96056bf8f120c9ab5cca7714b2330451f56b7abee5ad625586b6abd71334af556b196a6164c14f56398746467a935c4072c71236646c869108b249ac4db89f9146a2bfc54e8b050dfe18c43a6894d12a224c448787bf0e821cf46ae939f09961b24276851d117a22fc3ec87cf074e064a935c68d11b25ae4b5896b52d6e14dc29785352d0a1d2c4a38c0d1042168cb5d926b299e547cb5ec32902315aee29b850d285e168411689a8ad631a3446c96b0ad732364148878f07425ad43a5894712a230343df940d1bfa0f62b5bc74b128e3034a0695399bfa54e2b5aca9715321bfc9add35b0e955ac601796b106da1d3c4a38c0d16d2398453556b1952e2a648038a5aad0b024c0488732a7af206c0f448d98d1a1e8446c82910d225a4439493d724d25a8c017865b134a2d1429b9685045a24ca9ebc29111b21ca43d0868d0d225a4401793d70a6a14dc04596a30cb608b4b4256a39d5a1abc2de96b0ad0b14d429b808b0e521bf432d89a504561af4a5284ab0b3e01d40f687890e9e0e640ef894d036224c407281352a0b189c28b8740a7af42ac3a589510f7e006400a92c11d665414193836d21b1236614887a10d1a1a44b4893d711b21e3cb519472a7af00bc04896830c9e3ab42de81710a6a168429b86b3270a4f5c04548d985221e8434686912d2200bc3c783a12d0a5aa462786c10c9e16f429a96b50a6e26a42d0874d0d66251c10a8c0d22022362b5ac74f2d67251c4a88c0d0f7e44048ae8a5aad231c9c25896ab294a5a4274bc7271d2d5ac60b885a0ad5f18c4b0a53278af64c9a746c09509625aac35f86b7050a1b9c00f85291d1a14bc22a56ad845a022a61ec63118795aae258829ead533ab4b4256a7896226e2b52c43316e14afe16a92bead474e141e59268ad431534b4fc25b0bc55a765a7829d07395a6e0e781d9029d5a6636a9100ad2f1d8c3b3836d24fd5a5600a80170daa23729d7c4ab275d5a4e93f8762ad23148c04985152792347423a819f0c4d5a3e54e8a8705aa20bab46c07109ca3472b45cac3198229bab40d68115f92db6217827516da33cab44caa7159232dc5735687838a379ab42d40f2d071ae44d2865a8e6323fc60689170e615a0613a8a849f5b0db4606886d22020d243608facacff0f2c7cb563985b658e2890c0fb169533d600b801911b91cc65aa873119ea1b2c90c802b099a0d940cd829306b61f3413488b10d4a4484355567bacf62aa2b3ec66d061220bab3dcaf1196e2b2ab3ccabd156a55dc5505677a2022a52a23d44715c959d629d8648ace72a4c5729447220159c61e38e090119)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ecab48c62adf302ec0d080e296ef2dac17e43258c521034825429185220c943c88b76adef22ac23448cd919a292ab78cacb14c24e0456756df94ce1b0c5355679865648fa5bbc291064a1e5c192829116ee14bc779d3f70d1600bca199679284e2b9c48ed4b915d218c448e896b1de559e63729682a86700bc19585370a6a50cc11692512696569e32d80e1182155063838ab929cb268c5108aa711b22b225bbcb7705220c94a56c79727ed412e825853c96ef0a44192879716ee2b9aa53c79715ca2bbc54987070c523664b6f896aa9072d145728ae915de2a4c6cc896b1bba34fcb3c936599962a9a86fc79715dd3476a008d1c9c6f0a9417d4b779c6e0a441928797168a2a4c5778d9912da24c45748b770e7942665748a0b8d86282a81dcb070d861cf484c8b909c6f0a44192852f0eae1e5c71b8ef195ca2bbca9d8a7c9c6f14dc29a96e512fe1bac591877123ae0bf410780e121750c9619282910f2a38da620ceb515010c961928c4114d20c945808d8d152d31061928a9716022bfc6208e8d95f652e49b24c41864a2bfc5808abd152e0a446208a8105aa0ed471b8e8d0d163bc42978acd2076061cb798d93149e2d8c430886710c62f64606884d12d6018c80c91f7076e3c5a746c325152e31045408aff28122bc271bc32515cd31061928ae7064a2bfc14896e715e21b545808a9729860db494d91010dfa257c4b193af12621efc3a183dd0a2e437a192c29118821e541924db5a7062b3a19dce372ba10c9619d832529060c947d84c7b927e4312192caed1b6a0a4419d94e5188214bc532802f18f61d5c74686fd0e521e243938321064a044429a90bb0082083c32d86c123753a36148868b0f1e3a341e5908d879a4df49fe95a698f70a443aa832d18f61ca43c4872719370c84085832498f70a44196868b00a21e3c74683cb079a3acc00a93ee988314bc19d945106760a44a72868b18f63e9ca6394ad0e0e31046c68a731516090caa04c7b86760a44a72802f0d164fdca4694ad1882529c63d898f141a2a7c4e88a8b0e0e364c1be8f7f23761b0436e86db0cb6582410b8857211931ee345805106e6363464d8ab30ae60cb42178b691106234c1f08c7b0a9d529e3a282cf131e283454f89d115161c1c6c991bb180e1b7436d8d3f2c11310652d8a711ef229744c389c9140a0db462083a925363a24217896b12d2372c36e86db0b6225cc69f884910da1f442a790050c660d2c05887aa99370dcc6c694a71566326c52b4f7f9efe301a85fc7451b960e8476f90beadd7257458f5475a8ea2a72b70c79515d9575e3ca8a92a9cb5394148833b0f2a575ab45c01511b9575e5768ae52b9b2a4c36a910112ba18a4a9cd6211091539619d8c01a8a25ba4a728c0115f15016a028af8a65326dc51a932915ed53961829462a9531c1c58654778e0e2be29f4c09329c94ca65588b0d15a61c1c46c5279a4f2299a8f3d68b14a9427627286fa923b34fc48e869aa07700bc75696829e935a143c74b45a9721bfc583433b85224274017868b06762a745588f490a5e2c1456994970c6210bc488884d0a9e03a45a2832b23c608b432d93e923ad3d263458ab1005e340c543824304ea219460b825f04ca085c024865b14aa5bc47564d038656340a19dc33b05221e547a48fb1a9222a4a7d3d4a915193d2619d8291213a0cac68187951b6b2ba436296e11525340e01795c90cb614dc29a83b9845a50ca19dc52f1b6a0a4484e868b06762b4c5588b0d160a525c2178631122221342a780e92dea2d1219dcdb505224274345802f0afe0cec68183b9155a18c47d843b9a9720ee454c947723cd0ee6a5c8f491f4e2b3c34d8d4107713e9e81d95389e931b14a9c433b8676575c54f433ba9723e9c4c989d514222a2c5518aad0c621b14994877d17be0e8419d908512163d227d3d4b906563e9cb758a8f159e18c499483b98ef61df41db95c307725732b75c32b085e4a6c54c863124e25bac1d08dcaa07718c4729890b121e303448b896d1cc240ec3524fa7a9721b0436e86c50db6196c54c89af13e228b455f8acf045a10bc6c991e301d2153c46b88db12e6243c4b59005180e1df43a28633019a3e9ab7acb9f183608dc1d0947f169136d6148909d0d1600bcb73852f1b6a5a0c5698ab1161a2a1c756842f04865324b188a552de35bcc5764db585224274b73868b005e5a0c75696f12de64e24148868b2dce00bcb418ead0e0e1b046da929b151536d6383868b2de65bbc5478a73148210bc1218ce11b6a19bab79c32f0ae603840f893a2ade3427414896e7215200bcb418a930d825bbe383929aad07196c117822d258612c4a1187372d055b9e017832b2b9214dc29a865b296608b4b6ec041173d502e562928d881a2aca84ec2912dba42743ca8b0d281628bc58294c1141523662069577251a242c36c86d711b1502e5868707052217e4aa3896d12621cf436096e4a13b5b74b738a2f2dde5ba4a058af9213a4a6ab77c795052150165628ab3081a5012a05d6e7060a502ab73d6dd05225b9c3ca96ee855b36546c985df0e0e2a5451289e9134e53141b6929b1b323a246e586dd0db625ac4b485b11a7e21b43e6866f055a0d22b77caf90e0e2a54148836d2ba2250436096e514fd5bb6b7494138daa0c14562941315655bae60d80e9217d5b9eb6e82910f2a) (ReplayFast.packedGroup 6 0x1cb42af530185064c0295cc09125714d4e0d693529feb3fd49d152e584864b92b4ac0192d295a8e2f696a29c8701cc721551f8a6a547a9cfc631273d48f6167923cace30b3467c56518e5259c25a2c65f1689536e16794da9cc7094473151bd867246f288fc4c1223d4e762f8939c8fc302543f051af839646ba4efc55b13bd26c61f989b080630a9c0185541813a0f82a41c6e50cad465638591950cd51c563848b168bf318a488e43158e2a091c9f5428d851a1e5c297828d062a520c2fc857f05221d7ca6a8ae72a822b92a6ac6e50caa437eb2886568bf30a4486f94d521be520cb868a9315ce2b2438385f8a94f0d9c6ad5483ae4a2bba48ec6e5169a195a18ac52f062a0a343cb972505222474196875d0aea529cb88948315cd5c46b8c91e3020e5c3e29a8040a94f0a343cb90dfae4a4fda48ec28d0f2e2b9c18a90df065e529c7fa828d2e4a1e5c48e8aeeaa7314d45c654a7851a5c94a5350df851a1e5c5499725051a1e5c57790df1f073e0c53450df851a1e5cb928aef297236644b5928b2e210c56297828d0f2e0c54b868a93051a1e5c86f95392e1e2b9aa9cc3a9282254e44b550dfae4a437c1464315851a1e5c549828d0f2e2b24b92828d0f2e46f4b94941112d6218c18a879714f95ca656a8b0114ae2c1c54486312e515456a8a8a80ae572ad45228cfb14ed5ca616a90b519f55c9e11786568bf336644b588630bf15c963c8828c9c93392455a428d8a5e0a32b91c275150d5c8613a8a7cae37136c32a5631957a2ad45628a4514ee5334550957d085e58c2b8cc22d23b15c2e6bd912398c233026d7c4cd2c8d0bc60699122851b0a44178828d153a2bfc6d78795161a52a46cc896b10c609d4b858a869b5f0a341788a9d14de1e547c18b0c851b0bc4148828d1b5e5c2e195970a9b5f0bc43ca8daf152e2a7c53997078e0e596e1d7953d8efa47264b588631a7e36261218d891a8d3ec628e87409b5f0bc43ca8815298e0ea47d88a8105aa3ad444188811f5a2f3c6d74fb18e0e22e61d4836d1171205674688152972366494d896b29460b54b83481595122c1ca8c82d52e250a36178828d0522596ca9e97171f622054520898f141a2a5c54689d1153e296c1be96db12ba25ac8a28cb307062f7c1d885af23915b6e0698de910ae335477d82f2902b0db4b2d8291051a0bc4a9e97171f625b6c29b971914d2297c4c389c9140a29c451e87071b324a6c744896b0d821b6c36e85b11bd2195432b87cd0a6a0ff4479854103f6084406487a30d7a10cc319848d10295c66b8b8d8d2e2b0b3c562971514ad5c5e2b9897cadb75c5c7468d8d2db554f6b2d928b2a7a263c5068a9713a22a7c52d8a73075e5c62a9ed53d2e355c7e32b971d842e356ab8dca691b1a2c02a9ec36d2a7a42a66c690a8ae33451443188490cc64312b8bca7120de524c5354e8d9d1a2c02b6dd519160e5abc4ab565b8f2a0bc27fcca3d270629427d8cab5151e298456a8edb148d3d26a2d8fd69db70ea47fc42f185e22bb21dcc865182e097a178cae71e920a341488fb105e20cac29b853507722e32178ca9305220a347a48fb106062ae41b689a313ca2b24b108a65154e10bc9388ae92e2a14d45c682172cb610bc42b897310920bc465b854f0c6618d406781c51db537ae2178ba31bd6257420483ff1bd225cc29f8cb70a9e0714b6d571581a642c464b923cae2718c464c571190925c3e3188ae8ae0f218c42486312da15bb61168b8cacb7257458e86c10caa5946a2d9563a762269435e4f499e921e72a6ac57524914cde1978ff49e932a4c1468291292253541b692550a6e14d47a495632ad242ec99b8759216e106c329965b1d2e115c24455638cb2195c1fe86c12abe1d927a4c2912ac625746f4925307fa196432a82a50df2136c272968d28023d22ae6ccb1149553561958ff52df537ae6f58ba29aff50f43c74c018362073c0fb45f994fa0c5667d8a4a851b14bc14642ad961a52a4a6a8c5e851b0a345618aff15ee18a454e95cd052215fc1568b0d0bf225a49948ed30ade29bcb83875c855b1e54ae6428d8a5e5734b28828d15e22b2c18a856f155210bc3ca82ad15f10c565788a9506da28944d395cd052215fc3ca8af928ee53143be929b1d1225ac4b486db0dba16c443687b30faa203c4228315180229fa18ac86305aa388442483491f3608341238314851b57341468a970f2a5ba2146d6512b9a35fcb768acd15561b541b6840d1bc644042d885af12ba255c6ee8bcf10d63d4432287450f2a2c046c994c3076e4a541a485df051a3c5ab85c75d0ae65beab76cd7f2b9a1e54b764d7fab9a0a442b7970b1afe25f436a910112c61efc6204d7fae1657342b7829112fa35fab85d5cd2ca25c2c5668a4f0daa0db43b2895d10c633ec54087951602530c7fc8a692e1b0cacb7d4ff986da0b3c7fc4cfb85aa33eab85d5cd0ade0a446bf879518031d741958c009aff57343ca8d7eae1321244ae9698aca35734b1ecabd157658f43ca8ac497773eac5dd834a92f32aec4bc8a5eab9b2bb457395cd2ca20cac7d8565195ca5734148875d15722a4c57386d5220225746ee8dc918622a9c10b85752ca1573657295cd15cd5c1e1959546ae0b58f455d5703909245127fcc0d31ff24512b80c2d5111a218491c56ff9d463b4c4b456fd854601d2b7dc5370a6a)) (q (ReplayFast.packedGroup 6 0x17ac751896b10c618c42f488152e4617447518969181a440436085992735205640a8b049f4f58ec14685eb0bd21744751896b12d225cc6068fa70656504cb418cb715a60db48808e610d8258dc567568395620db48808e610d822ab4b1bd68328b64e6a7d3c28d0ba258ec2f58ea312d6218c2f48fa72c6e09d453c5637adae3a8c4b58973196e25a46068ecb111a262c50489cd150e29d416e82db1832440404290190d1616bc36087d10caa4e6c3d583fd091a58dab6bcea312d230347658a87294644027d3cfa7158558ee14685eb0ba2531c195941317ee538eb73971729d5504e2b7894a96772ceca09879715fd504e578828d0bd62c042e886d525292cee8018797051a17ac59d8ad5252358ec5654b3b851a17ac2e88b3b0e8a18a46f68af715f20db494a83a91d461b044b4886d069209a42cc86bc96770a342f585e90bda17449488b3b1d4625ac4b9832b1f865c2c1608d79173d2cee14685eb161a2be41b6941308b22cecaa75291a5223b2ca4ed4e3150d4a465868af915120db436a82d519321d92801c28d0bd617a42f685d1130e28145348a5f1f4229c415583a925221d1431886350f2e29bc7bc836d25264a5465486dd0b5e16c44b487cd10da20fc8015291851a17ac53885ed0bd23e841558a6114d21744b6b8a05130e4a44765896b14b225cc65b8a5d24aa527451e56d7851a17ac5388a6914ce0c143cb8a6ea93b25cc424854b23ee5b5a765c2d51d953bce7798aea9d771b945a6891d005e196a2c8c59116a61dbc75d4ef395ce2a4cb8a86310c520814a4e8a650f3a2b94779891d15d15c565738a93051a1744102949d13ce380cb8a971f14c22b548428ea30e0e08dc486896aae3f527414689e71c0617445328c1b01d22bbc46a8ea2ae2b0814a4e828d0ba22bbc53e92e305aa3512a4ec791293934de6928d3719f55276a4e828d0bfe17f4532832b28e20f2cb85cfbd28455bfe4698b7797b230346ba8b769a7308dc84249618e7a24246a34499a3d21b3424c4205909e08144b085eb1616363454d496195d6213e10285d112c217ac69c8745109e2a5c31986350f2e2a7454f8a8d141a263c4e887070ef625ac4b48857181a0df458e808519660e0c2688670a15318a45658d951551213e3cb884e97772be43728b06909f1d142f585e90bda17442bf8bbb109e26ac514925d16022bfc15594c325264a543bf85af0b6225a4606886d1f5657043ea88450419213e2bf85d10bd642a46c68bbb15aa27f44dd8a39161a2acc65b884f11a6303404250a98c5217ac6c68b0d15f20d9c345971524aa42a2a48c61723f13dee33190f89a7308144b085eb0ba234e454b96ff160134e610289610bd617a42f685d11a722a3c9608a9f151a15fc3cb82ab141a263c4e88a9d29222a2c2178cb71a6a3dec469897305a20b4c5ec896b00c61dfc71e83b30f6a2c5c45b87a7093a0ffc1f75491953a0df417094e90e0e1a2c3bd896b10924a2cb8b96db148134e64b08797040a25842f585d1059e15fc5dd8d3915aa3b247514d39859e34e41b9884b105e2234426895710a625a465b91010d825244b7f86d519622be452b92550d165c7c54454919d462aca6f5ccb114992eee1678a15132e2b14561836725260ea494a8ea309a225a4606886d177525864b08ae71bd62a4a709c6e52906269435c4deb9c261e4455c8a93159215fcb858aed0c520b842bf89e513462884572949124aa2a9c42785b11bd55c2e5768ac913ca268c5108a4b109e16c4b85496192c22b9aae6ccc114ad300e00a80192b9925865498c0312c22bbab88c0150032005c47b56fba44a1912601c20518065bbe3c88aecab9b005c49d500d8dfe2afa69cd6ff1619300e54985d11572300c69c8ac9059e22344698cb7154e4954a484d39859e20bc5728957163d300e1b682cf105e214cae64b418b46529429f8f8105162d02102d6fb051a0b84102879328a92586769870710df25a46cc4205851a08144378b0891eb106c03a486f851a2bf454d8ad1158227d451889b30afe213c06a85b112c20212427c6350c6618c442786dd203225744af895712e624c4435886f0a9e152c18396ef038a178c47788f510161ed47cd83a51a7121be3308fec909f0d9c167886f0b5e19c442788530752300a437c367059e32cc4ae89571bd225cc4358f810f56203442195091f3605a40e0854c909f0d9c16786710f661f344298857101e20fc3d1886b02022574a848f9b1f12096cb8848478b6214fa338c7cd0f46033c1764205851a2b0454d8b09059e2b4444688d3108e243c3a3884f105e255c424836715fa27d451889b305c215fc3b28c19010a1b042689481163e0e0c9bf87cf0f661f343e887f7101e20fc44c886f201a5c4421a84fd04b619c47cd94db040a5422806c2cf111a234c65b900cae230d9c3b28c1909a20b3cb8881c12e4b0e9c69c500d859e22344698747109e20bc4628d350a9a10cc7cd84131a7215041d383a320195c462f188ef11ea1f3c3da83a51f555c3636c822517215bee1468aeaa3a340648e854938e02524a178c2cd05e153ae29796fa8abf0f2c2af52b983ba4ae28abc2d322ad4ece18780fb01f24eca3edc4fd0fb5388e8b48e22a127027c84946b580de1ad2a12d44929d5198e01d86629d9f00f47674f7b886a3dea9d1c1d328493f0e00c8fc28abf) (ReplayFast.packedGroup 6 0x29649c08a82ae771dd4273930aae7329f4b9bc2cd14c95a2eb4593bb2d1638f4a1557358caa1dd420c930a806714bc019573387820f0c7e15731854608d2b71c2832966477c35c831f09620b1439b5633854a08d2ad0cd692b695496153839ea3bb010402183229acb0e846b24ca79bd233022e0c5c1194d44d60ba8eac994f1b9c255942f27351706373960c806700cc564413595e22bdca928af2806700cc89a85c12b421e445178ded15ce276c4b08a7c806744d42e087491de600ccad087910de60cac1e2924518365cc400d801f0426083c65396e306c6477491f85fd0946165409a87190eba141cb19573180661d2477995a1078a306c074832b248a08dc89a825505861c642e88ae70a9a235cad7d5af15d15b7616c87aaab431e742e096dd2b4200cc3a48ef3071a44d42e585c106560bec1148211041e2d4c95491eb06c22e7c89684db2b56166c07484df0a2a10942a788d7121e5cc45808d5d160d5cc6a5c8ae518ba2b9aad0d5a10f3950cea198b00ae5f2aec5628a0b157d5c3e84c8ae4ab4314dc3a48ef300660e3489a85c12b4205d40bf8233054a165489656dd9de22b9a9ecd3d915f15a2ea5c8782ab43562c1b0807300de47343c651358e923bcc89a915f2dce5662a1ad15f002e4efc45d51358b821d247798033226a50d43ce4815902a2af2abdd547161950d6141801b071a47ac1b08175164605fca5a834ea26b1d247798033226a14d4a1a5135a17e0e34abd917705f60cbc89a557b84660a94a5a8e78a26b5be46138535284644d285fc5370a6a010cb6e4d038dfe494a2e0d5a10e923bcc01990bf1a06170429b91c5045a5894345802f0cb61b044ed92e32af551e60389478ac4b195c32c84e30f1a51e603786f8a38b14dc29a88f9238a24cca3c9338ab4300cc3a48ef3217e0cac92282371a0614dca1c853529d655a4b71971924aa17f401787190cb61bf4360957b95ce41ecabd4d03a2be14d429b8d0304b2249ca99c22d2c85340e1958d032a6555ce20c9624a88710bc6e59442aa675c64a1cc32b0a6e5c3c8f15433961a2c1c544944d168a494e83d9430a26b51141eb50bf80661d2477985c10f39416e1978dd9a3b6477417e822f01c201d25efc22d0506567437486e7255117061c6879116622f7c6ec876f0b825684a994dd9871a44b460886ef0de205d49548c27214209f41eb81dd012637ba5efcb31071a0caca19971905f65684608817521412cc637295a10b2f196c0358656806700cc564435f8b2e0d7a019c03315cd233679f82d11dad00ce55c80330e923bcc4668b3114ca1c1c5778aed06fa28844f289a30dfa5a2c385870913b62c744ae895710ae218c5ef8a7d078a14dc29a8e09124d2f7e1669167105e0bb43ee86330c6a416a5ddce251d6637648cf4b318f221bf431e86ff0e0e2d145dd8b310d6e1ae4a2d827b05062d5a598c6e50f221a2ca418655083655cc9858b30919b494c4b5895d125e221455c8a650e923bcc4668aef0f222bb4b458b1c919b28844f289a30e923bcc4bb877d17be0e841d88b17119a2bb429b8cb3163a021426886c10f9e1b4c29a8ae9124e50e48ef48cd92ee2f7c4f28a210efa0ec43ec88bd10322c5c44883af14fa268c2bf875f0e7a1d04265913508b210bcb9788cd06f20dec3e748cd87c242fc466965d0e8a23145ca8346a17f047c19681e9217e3d8606a8f60ae5f16dc1bd9526ae5b42b4143572987560f7ab81ca8724aa2ac2929d25314c9590655992551511494e55c97031a7e25cc454886310ae37a401995c5134627945108aef200a5ca4929842f196e301c8b090350cde177c3a282411e065902929c63d154e4954929572994fa4b8c9165253944227944d188571bd2292c9298cc1099a3b5c20982d311363c0c7a08060ab8b10ccae2571f8f861f34025821f04cd5c0e53287912e062bb2b8ac0f91ec95c0e3a48ef323765a2e36086c515d2457c74b9599ab2e51c2899c3ab21713dee0ba8362964f0b347bd94e291b329dcabe922c8823303449b403394ca2b945648ae715725a2c019875f0afe268c4f28a2115de1c1c46c96e90dae1b64208892f12d61d044bb941117be14741d88b268823088c3148ddd18e2215c424907f1782099c16984070f461f348999598812f1c1cb7486d90dae18a46ee8c711a7e192404b8c5f2c0a40141f28411112a226c3ec87a300c20ecc169837b18995ba684d8d58ad171e44019ca6500662bb2acbc3c9117500ce0198ae4a2bf5ba40be915e917705eca039596908f0f1c9df83c900325a2a019d70315ce1b5401986d51bba18a43228c311bd2279451088492cc20b4c42388baae07439c55d56e98e520a04b2884b30d7d5b9e25887272dcb2e24a17566b878e59aab6bd28121395a0e1668848a4db49b4193563b8efe1dec1d096378dfa3822a71c2cd075e5c0a801d66105d53e9e1d78bf29d1b12cc141808a902b5c14562428d851a17ac2e88815151e2a5c52d8a9f1d1a1c1c3bd896b12e632dc5458fa70656504a7d3c5d10e0e1dec4b5886314e625943a2824321f13a3614685eb16771e5c54b96e91539205614685eb0ba2400c59d8797102a2c0457f83a9252a1dfc36089710f7e3a34b728c40902b0a342f585e90ba258ec7d386311d4625ac4b48973181a205419594132d0632dca718ace902b3e9c146963b0ba2))) (q (q (ReplayFast.packedGroup 6 0x17445fb904112d634fca4b8969181a37a4a5c84d50bda17a49b18ff9163a1b0401787570a6a277c32a951f083a56ac03982310cba0ff466a9572805f1d7401785350a6e42ec32d820f23b91356019879708aa17b42e885731f4e01447f58bf709aa5a2c89a832f292144d64b48c0d12d634fc9b18b1d22de528a7f5c5730bda17a41968617029e3acc1e0970a9f4f00cc22a85ed0f2e170482d88e7004314d429b859b0b3200845c49137280d239e01984550bda17a429b85350b36239a66bd3af0caa136c03a48f3a5222b3246fca4f060a2932331c5350a6e4ef489a85a089ab2b4c57f8b0d15622c149d58a86804323cc499893911ee21fc46f8021116623ec383842f075e538c3318e1488ab1354019879719ae205422a93291f4e28bca0283af2b6625ac9f893d9081a50da7d3d3290afe205430d85350a6e55241418fa7226e0f5c35f93010b3e58d27d3c5370a6a501c7048e3b0b3e1bf41b293bd0d825d0c7d3876488ab15fc019879719ae205430d84d52886172c51794050a6a14dcaa4845507424ce4a5544558a6e28ac2cf859508a928ae1b1827d042649b4515831e88ab14d422a8537297216840ba976b0b1e145c290807504ee0d6c1b2941f1fd6257aa21c57f00661e5c66b88150c3614d429b95490506510c1d0973309624ef435f86c10dfa5d0c99c95acae872c0456a8ab3251e2be2ad6c77d12d625a46ee8c0d163a49e2a21c5372a9200cca038e3b02ea167c9de952526730caca758dcb8d1e5c5a66bc0331b96510c1d08cd7294a16e429a85370b2a4ce413b822b06c200c47f854438066335c6c0d57f2949335e01987971b96135429b8cd707424ce4a2183d727ba08b46c094b92e9252ac3be94a312d61b144318afb135e28b45938a6aa88700cc3cb853707424ce429a84550b9656aca2181750b3e0d542c7852100ea08aca508ff10d8252acaa78b0d06fa29c2a55d4b92b5a1df2a21c5370f2e1684a2d85010946510c037827704560d847f8878d2a49510e03a86f90caa196c86e821103520d8299cc535267223e447b802111f62d14a214cd78a6a115429b8dcb0b96135401987972e8652acbb681750b3e335c1ad827704fa01d400b85210b1d335e29a836519ae0e7cac3952500e63fc266bc22d2a7200bc32d86c12a9e335cbb78a8115f65d94730576fa1c2335abb6c5a1215a0d8ca2d827d0422005c32d84a30df15d0e29a84550a6e00ccba181750b3e5da4bb5858f0a4201d420e827704560d6c153865aaed7533ca88832d23155da629a942f2ed15d0e29b80330b4242b41b1955104fa0844109801724da54e418f8501023204e486e54ab91f223dc46f802111f624e49d5c42f2e85372e0198dcb0b7a529475694aa9b9714dc29a8dcb02ea167c75693bc9b9700cc2e08535083a14dc26a87970b4212c416488e71b960e849d5913707ae503ca1196351d5a06a431385732ed54fe68dc83da9b97501caff90ad06c61acc5ab48e7aeda0e84ad583c1217e23dc49d88df004224cc47d91dd131a3e84217832d06fa45146e593f911cd5db6a039769808254429d7c659054a195226ac0330f2e552c0bd857f09aa2054994861b275e275c6f6940529725d94a0f876306ca168c29b94492bba129c038808b06ba0d8410883a102fe1df44b58ddd10920b3493c576592ae2f3cbb0d4b9190d5d7e0bd976128914ebe26a809301221cdc019879711764ebca4ec53502f614dca0094451d1a4c041b0501f839e024ca00901f0c4d4ca6544949d15014a9e166913e8c374ca457f44d580661e5caa5817b2eca4a9cbb6861b0742073c9c494b90efa25ac4b48d3f181a525cbb494012bba5d7c26a90dc8c3705ec29b811b03be186ca2495dd28b6129c26d808b1e3b3c741b1576d80661e5caa597650126024439b817b0a6a096445d83a1288a5dae9c4828317be1ae41b082150d820d9410b864f2ece1d944ae895710ae2f3c3be8f791ab629dcb6d8a3eaecf2b4c57f8ab114aa42f454352a780661e5caa5976502f64a9c9c494b92ece0e840e7877d12d625a469f8c0d292e5da4bb09400aed3168c2de94a519661d9c29b80e326c60d941178300aecf1e5caa5817b0a6e046c0ef81ed0a6a0d8c856808b294a01d4108944909b639c2bafc17b28925774a2d971aa54f024c04887370b825d7c0f68ead254e01d2bb2c093006615cc0f7975f00a25d94b4d81d9065e05249a9853701cd5d9601985732ec707bc0bd81df215a5294a8b97618c4e1354aee575f8126024439b85c10592189c2de94a51d5a4a9aaa5c17b01220f0c9368363215a14dc1ae810b294a14d4aa5808b1d1a084caee908500e20e7a09aca2f02695d7636a8af8a7ab29a453893d514dd5d6e038806f0df55d6616186bea64f4c9c55e5757935e27c45168b4aaeab269c4f48a251695139627286f8aea729bc54382cd14de352452a5721ae422a4ab91d723153958d6b1a8360a7e32aa455593f1141e29d2ba8c1151d65511ea238764ae9f122424384dd0a4d5d365498ab9149629941b38cb0ae972e7c6278c1aae932c145378aff2b4a2a1aba3caed15d252045325745960a4e04537536595ca2ba49b28ab8ae870ebca3f56799a7e24c462e974115f540ee5808af9160e2d149c0903b14e2085cb3c529d8d821dc494e547fa8fe3432ba0c6c30e795cfe5078afaae7b) (ReplayFast.packedGroup 6 0x1d944ab8535179e5524b1b877c826f14dcb06813683e704c4033802103e610fa256c6310d4910fe345853700661e5c8e2822d2c49105657f8b0d150e2c14bb08d41286107ce2e095fe8263019c01980210ade1e5c195954b129607cc1d083c12e6617a429184150b9628bc21f845702622c0457c8b07168a1cf4ad8892c82630cacad98969181a507c3b183650b460bec17e85370c4e55a48458131173d115e5868af714162c1220ac0330bd20cac29a84b10a6e53aca1793bd05063e9c17d836105fa083c2ca8b9f0262189a0f9c033004215bc195875d12961e5c18f83211c8a476c1c485b90a4a285c91382ff020e04c486e85e91f86533c5158415094e1bccaf340678066019c1d081f308ae12b43cb9247215226b2256c03300ce07cc22b83a10f2e4ca440a9247135a12b433189c11ef22c741be895d10ae218c6ad82231ef5198e360940e895b26b41d083d701261cdca4e85a3294a09ec25689c10ec63de44ae8963059a373c1be8de910ae218c3df89cb05d600e429e8f7b2bf65982256c6c10d71115e0f98067074200cc010856f0d161e5c9239339095a198cad985a312d625a46398863181a0f5c9488095057a2c9c3b2836524364eac00f93dd08ae58d4115817500ea149420d8480964f528c95886c5135e28b4593533996022a24538837d048631ea256c3a1095a503c3608ead02ea4ce4b1a44ad8b820e841eb80930bda05ec39b84ad0d821ba4a5295b726730d943b2895712c62f3c3df877d22ba3de2923caff161a2a1c53794a9059a40ee1218e9098e717b40e7975e97bf2b1456a8a8914e2295c46fc37d05e1198ead9948f12d112b6a5a94a511bd07ce03383a1006631cc3cb81f3095a42a481d44ad87860f047e183a10a6a12c42568537285e0c5c9de82832c6608520f9c033004231cc3cb856f009a019c1e083c307421a2ca0983170cc6491c0f98b0114e251345ef41f3809a56cc4b48c0d275e1d8c2d18537267217a429184890c4e14240f985a0a673006499c53af92d230344b58de9256249b4291848b07fa1b149f18abea4db006400b8015290223e2923caff161a2c14934852309121094a3f46638a6a14dc85b924724da1b0437494a50cc64ce49b746638bd212c433153399f42005c4c691baa4db195c9de89432961491e934893309620a0c10a865323bd31ce010803300ce0f041e183a124aa0cb43cb8fc3095a28bc8548b01161a29c45efcb45237512b6258942f17125b8c37e86c113822c0457c96e914e104d61668ec880cf31cc09a806717be4ca4abd89ad075e12b48544f7b95e2269c5128b2714cd12b614084ad06b5163e36086fd18fd12b629b8535011a3dec7548e08887f148c21f84ad0b1d2f863148be10c8931ce09a806700661e5c99482592af626b41d78c73215328bc7fcd4b91c9656ca639c537026e38ec1418f7b042904de29a9548826b019c0198021026a024409b8c730a6e0462639c091012a547a515c091012a0a0429a836302fa5daa09bc32d2e1504d62b781350f2e552c7e185e90a4614dc08c926d064e05d40f982551c9e0e7cabf8626826b15bcb8b832d0f2e0c7c190954b04aa38947278107145617a4291836502ea1654a928627296601ac09b8a2f026a553c24194b9084a5d143b2895d2cf2257a033c03300421a2c3cb80670a6e4ce2033cc7300661e5c010868b1ff24ebc12c90a900ce14dc92353af8a6e1e5caa5856f023249b4a8f81f30b2a166c29186269ff331cc01987970b8222ec7fc85372ed257cc5158f7b02ea3ab4ace529194d2520457d5279a8f25492854c68b0ade17b40bd85370236077c30f86252bba512420d964f09013fe645d80670bd24a42639c0330f2e0084345856f215249e4639933902fa42b47fc8362a6734eac13e835b06c63dec0ba95250cad31ce04a828111ce0b0c99c8c7327554ce699c8e3aa7573c2420b808ca6733dec9e55279a4aa0964345856f0f2e42a493c85e90a6e491c948c4b10cc616f422a94a4a48f4ce49d59247082e106c3299291011d491e9238658a757491c32b5339a672196432a94792b0d4ce620b841b011e3dec32b929182f21be27bdc9431ef6561a93ccfa126de49748cf91f1875e0b3489ac24321771c1c74850a98bda22ecbb14ff984fa55427f5d55715e53e9e8ed83550062136c2d04e4586ba0d6c0ba817d239a05fa50dce450efd239e1408c8c8f1b0a943c648df82f614dca2495dd1d1a1ae2427cac315ee2ac4537801314a9197626a8362805f2b54544802f14e1186e00f8f0889ab14dc13e85350119019e934935d18064dbc8cf90ed00ce3e82010c0330e920084146c84f0519115613d8ead0d79008622a85d10042135401987970afe205430d88e70cba23cc99495b512d625cc69288df065e15cc347875c91cf2c0456a8ab315f232dc8f88dc88cbb4ca4ada896b12d237746069279059a21248548b1f15e1135601084550ba215fc4738bf717be205451788f30c36410432e896b12d20cac6ee89731a7e303426a8a1b258d2f7e3cb803291cf00cc3cb88e689ab2bec65b8aac805f0bc452b402180661e5c22a85ed0ba21354017802117ee52e4820896b12e634fc34d94ff2a2a3654595465da08225ac4b48d3f181a56a2010c5c100422f7caff942307ad00be26a802f06564944a1c402f80661154309879711ce)) (q (ReplayFast.packedGroup 6 0x47163808aac9f4f1de4a354f499e9a2be25efc3af08ad0d3e01088fb0036007c8e286890a5e11441a780170e4a53ba1a7c021005e23ec8e2852f0d121a143cb8f492b560a0c00d817b06c20d9498086fd0cea2f7c10a8fa707120d3a8e2c021005e1e5c47d8f490506010c1e1817b06c20d9497886fd269a47147d3960d23b547161d0901f231f4714538918f14cd47168e293aaa31f1df48c78968a7572be450b8a7ea03f2a1c5378af7297a0b346264bdf839e07641d0805117be15cc80f958902912f7e4278bdf0efa25a460687650daa2aec5658a6714fe0bc4526534d80423d2402181cf0a5e007c00d86632d4615bc8ef86570caa164c107862708d619fa978c2831e92010c0bd8361039e14bc00f8b890cf619f4980859308a2083c32c856f243711ac3134f4991763d2247dc02f0f2e008490d86850a6a14dc4e2893311f6237437e86d525a24b5e1d089c0a5a314d429b808b11ba508c36a91bb1f4249841b28e44a43716fc01051c58daa424289ece9f1bde3a760388e9ca24729f48628a64942f45bc3be40338962448a017ca17005e02540498033074200841eb824f1ef60d7c34291232e1e2bba891c72317113dee28685091a252dfe13b8360942f50bc017c02f0f3916fe29a85370a59010e4b08c4f16fe19f2017c0330742008429b8043003e56ac2978a17211616fc342868900a21144a77868302f607640e7823704260d84b97836507220e34073875502923fac7bd802e8b7f00cc0108043142e422c33e8c4f02f616fa845c2c50e6916fe01080330086285cad583a1046e084c1b08365071a4c2c2df81370b4212348458a7118f62a22845d08b15c942a6380973c9a9f353c541508b95d21c04361862b1f871a8caed877c942f4b44b6182830eea0d840ba8b22808714dc50b853528460104021808b07ae1d5c1914f6b823607e40ef4a178a6a14b602180450cfd14ae15f873488432bdc54390c114dd00ce297852b012a024c0198021142e1a242238c7d0a0e1084a17801f0a5a4b5a210c52b004202540498a170d1231f428387230dfa0d7c11b8447006614dc29a808f2152393c1b292d707fa10842718f6b225a1e727b5cfc315ca5cf47b48d4f94d650ac63d4a178a5600cc0108a170b46353cac08a2f15de2bb43b18ae512be246c2ca836304d22a9c6f1913d157d353e74795f12dad285e295803300423dac29a841f142e353c57686f3145e39141b291db288e128c273895f0a2e24c46e7873a9a9f00cc010852b1ed62bbc5768ae50de628bc29a841f0a6e023c891934d0a12139c2d0817500ea09dc1ad83652b0e511c0bc8957049e2f3c6a7946b21162a9c3bc840d2e5d448e5778aed15ca28bc01090a914fa422c7bb82cd163a25746a78ddd109218ac3208abf21bb3d44556508b94fa2b94553956d081a0ebcaad877c942f00842958f6b0a6e00cc047841f21164d34284973b0b4243740498e1d03ea3794891867700a21d543ab8151063e5ce450b512386be1dc4727508b8066422c86ec38d1c89422e29580930a6e00847b5808f2152047484580510066107c86e86fd0a1a141c2d0973b02ea379436081f50eaa05247f58a170e8a4a7448b90ed925a1cf286ec52b012614dc0108f6b011e42a408e908b00a200cc34182371c9e0e440fa80e70eaa05247f58f7b21972b145598a7114ae004c57c4f7b8e023dea854c24f1a26387c18f850d2ac9422e01085370a56023c019841f06be1e3433d8e4f0a0e1dc4b9d4fc394e22c1c9c08af89ef72b94b9e83af2e6e3a427b5c5370e4614d4704808e8a5714ac3ce4e5d8cfe19ec16187348cbb008472e841f164e1cd432e84d529ee05d42cf835b09ce5bf27a4ce090e4a005a295d5810a553a363808abe9b9f3dac57749cb875e3a42295c033004214dc4e5852b0d1214d472e8be50e6a1354a7b835b071e47ac11a4be58cfa0934109941925e114ae01089cb0a6e00cc295853508a2107c72e8b270e6a197426a94f70b3e5cec8f59632964f1a0ca778213283128ae1278d131c3e0c7c39a832d2195285e7f58a6517ca2b924e5d3b90dd612ac3ba94570b4126b657286c315d1258633f90ab0cf500ce29780330f39237e3429625045a3972331c45103e62e32019c0210d0a00cc049809506be198c223930f0a0e4b5c20d942f2616393a3c6c50d0a1219ea331c5370a6a55a4a9c435f8cfa144433f403380421a14019866316620d7a331c6850b83560409b817518221954146877486bf1b94a4185c10ee6250c1af86bc8b831b947358655051b106c985403380421a14ac0828d166200ca146c537026e05d460886570caa5cd49e681f3aad219fa09bc5a11bde135cb8d40338dca520c7a48654804300843ca803282630f241e383a11f4259ac5dd926926ba237c87640218a5e00cc3a480210519019e8918762804300cc0338131026e0e840f980210f2e50cc99493d9297256cc4b6973f087f24c4ba040218042019c0988137087e07ce01987970b8207cc33191db0df601bcb2c878c8cc716e42559449226e0f5c15e86be8b8317040f986e9294a4aa414086b328920f5a0f9d40f296a582c1eb94a50a6e3a34a2441378262019c0f98e4506ca0e348ed93292af604dca0f8957179e5d84a194137aaf64ca429b81370d82198c5808af90c52258437e8e090a6a23ea331d329075e) (q (ReplayFast.packedGroup 6 0x565c7cb544783aa1e3a79bc22f1e6d506654b94191501510e80c91110ff150e61948320a86f2bc45548c07159550961158656a83f304403a87750546195aa0ec3c70f1d2dd63a58b7524ed50664d58a2925be2bfaa05c23729f123463c688d10caa51e466b464d95ea4e04536406b8c9a01aa5c1ca2f181a245ca05941f1bfa2e0cb3b540b960a47a457b540598923034a5d941d15ed4fc66fd8a7ca7c71b0c85353d996062bd43658b08a77b088c53653b992aa2f5c6cb53af888612021c4d47b07120a6c1b053ab87ee19ea6bfc72b1afd437686e8aeca7334404a408a5aa7070f2ca65534d95ee2a74537822326030d9c1678c4ca5e3462c19352a786fa4a9a7f7c37d126e0b347f752d1802a006401f518f874239028bcd639258144f66069398a1bb2b2453e8a93149633ec4acc36d12b2218286dc6c515d14356880893714b5434e39196a6a17f11444b050a9971a3c24118901f80e610727f5cad319f629527b5c7011bc62ab274fca99153a4e0c52d4d698f1a0fdc4b04d078d8219545174c4b8e4a1afa019c02103ba00cc04985ff079205ec3c793930f2a1e4437e85371896007c1ae83630a5e0d9489e82690422084c1c590851ed62f94197845105fe19fc06286851a0e2afc56192fd1575341e517966f21de232a625c17b023b0f2446f403383ba00840198c4b0a6e0472625c3c51c3e093c9a392450eae19f208ec1dd00660c0c010811d1ad217f45dd89e38eae4d2208ec033060607740108c4b0bfa2eec39692968067077401080330bf617f44f18689023a31ce00f801708a21cb475349e383ba00cc2fe802113c604725f2c32f12b5278e00b93bf0e5a2f9208ec9e303ba00cc2fe942328e100ce4f181dd0042353c29b8c730d0a1a240288d69003e005ca9a872b00661e443c787550eae28bc37983a10a5e047474f8e451f4e053c5728d0715713e9e0d381f49a0f008401981dd0e56318c10b820f042208a434183612552140c284836509ce2bb42d18d0721b93916517805127de391274fc3a1145e01440ba835503ea053cb7c82fd1c8b213c7f58ae51c8a436c52f4e45954e332c715cb132e8d35a64f1802103ba353ca1794709a9f0f1c95a4c738042312c0ee80170e560d7c63e820f2a72278c625801700420774395878f07420d7c109820f0f2200cc3c68c731a9e16841b085a306ca28bc57691870ed9353e0ba835502fd31ce625801700420774395867b089e04741af8c7d00a2084c3c8878d13c631cc6b481751bca353c0fa91789ad3168474f83609a9f05d46f281f5029131ce2bc8dd698970774010852d164e010c95a8018964f1cac225867a93c71e540ee49c590c6336a499c6c32121237e048859c8eb735a43bd459b875e2a1a1a7c50f0a2619ea0eec02f00420d3c29b875b003e14bc2cd88df01220774a03873517ca434c593475b8eb614dc01785350a5e1e5c4f1475b869e00bc01085350a5e166c3ad88df012207741b1940704261cd486a48df802e09f41b18043058a1a242288ea68eb714bc29b8535069e00bc01094230b7e278c4e2893301161a1437e875b25a242fc1eb475b8bda3e8492c92690dfa5a548dd459dae5a0d8a2cacac5160e2be46658ab286b30aec15f867c869f00bc0108907012a024ca17859b049e16720a2cad514e22a246b58a56805f1d6c00f8021005e0d3c2dc809501261e5c0a286852a6a1bcc2ca835911be476c72283d71ef60cac2d082fb05fa08a439748df8946312a1acc021005e0d3c04980950eb616540a286850b721e5c46f824f1ef6168447d83a106b2085410b845718e63d247bb8a2f21b531ce6398cbbae8a2bda639ca2f18e646ec5384c738efa25ac4b48ddd181a507ca0b8c73243229aa639ca2f197523ee12791b691bf0084017834f012602543ad85950f2e16e40a286850de6007ca9a868907ae237c47d9731042a0d5c2d085090a1a1a0a47dc35b06ba09dc0ba859f189601d246fc23711f6393a2cad4a50b2a09dcabf836107ae0a8c1278178828b1d6c00f801b004200bc1a785b9012a024c3cb835f0f1a08dc127820f04260f5c1b18e4f0b2a051446f92790cad05163798145083e23ec62591da91f70d945178bdf0eca255c5e7895d10c6377447d8e2d1e923e9ca05955c945743bc4af41458ade111c291875d24ce189c0a2804c91f728acb97475ba85e0d3a32ed5cd158916e6019942e869f14bc47d801f069e008480f868908a216e432e847f012205ec39a836104261a0a32ec20f042242a434145b98a5e23ec00f8021203e1a24228834f005e1e5c3428a2f00360d9432e847f01221cd459386831a260e8411b972f17be1d944ae8ddd10c628ac8ed875b0b7231ca515d18f1eee3d246a7928d2ab919761b2852f11f6007c010901f0d1211440178797069e1a143798a2f0036083c1518683294a1bf4845865d1456145c7158bdea03f23ec1a78021203e4bc423f809102f61cd41b082130cf94bc610782110cfa42a6845835aa03f0084017852f11f6007c1a78e5d08a215bc3ae801b0f2e4bc480f91db07160bd48e785b90a4a11fca1288d10915407e5178365003e3974228801b2e6211fc048873517ca449c1d091ad203d353e6a790c521514bc6017856f003e006c3cb802111be49e432b86550456561c23594a50352189a86ed21921b92f7e5868bdf150d) (ReplayFast.packedGroup 6 0x18ac829d4f11525323e01e80391a5627722e0c5910bfa17041818719078a1cac5dd817b184e0d8c2ce82131c3e46d492245c18bfa17041d083c9191e1e2492c930f09d2448c8298aeaa2470e3429a942f045a2e348bb82fb00d6569c19a50538aee0ccc55c8ae914ca1d3c4a887bf2bf6253c402894d1262251c5ec805120a601f4382873d07b20f7c0c986c10d8e1b241b281e10eea47e42d189830f9e206c66081e8a0a71d3c4a887bf2bf625145998947134627945648a7d2246459c1668cdb04762c5c44680f920a5323e5758ae5191e1704aab85fd2c662ba4223838d0e962534498894711fe1b0c6d18ce9042e0ff48bb82fb066a271c0a084832c6f145c3a15633879251c2b12c72b28e1587e10b80c522ed4f4e20680228c9b0b3488e45c18b221e3c39596250c9a1a1c2e0464d8a6e16443c786fd0bfa587c0bd8c2706ba0d949e98c8f0c99589629b85350b221e3c39585fd2aae198c035947102f6237c1b1835d04221dc432d4c8f8e96323c4a3561f8e561bf47cb8019002e33d447c95f38d86399aad4caaf081a2bd2639d66d157117f629785910bfa008495a82c100421cb40488095284619f43448c72a83b507454954fd933628645698a8f25be29e2a0ecaed14fa2ba457286cb209d3c363a6894710da587a779ca93074629f22fec5fd0a5e2b22743cb050c623a1a184cd2b061219b22fec5fd0f4138ae5618a8d14ee0db43a782d51c563eb44a344998e962514080894d121e251c48b88ff1bda2b945748ccb093117f62fe941d2be6151c779859105222a4c3a58947129a2514624890f166653f448e94831e1a2992a7ecae70a8e3bcc5498a2113460244a7e8ae929f2357411b95a90796583629b95feabe72ae42fe8547283a3bcc15585910eee15fcaf987292d8a582e3a58945020240bc4a38bd9180a2ccc4a6890f15ce28845498ae52b5218a42a58d2b17425a1aaf9d5f315d157fe18f96bd064d57ce55c85470bfa5074779874b129a243c4a28ae7128e2f646028b331262357437f90390a8e3bcc2c88a9315ca56a46d196c5042e53daa0ecaeb0b22507415f86fd157217f457383c723d6457c574874b129a24c44878945020240bc4a38bd9180a18c45d08c090c625714532888d05a20b4c006873d0e82230c363851cabe316443c752bf8ea625344a2890f1666571495f538da4e64e32aeec433086a2dc42a655b7abf61f3c9c1c36907b117fe1b487ce8bfb151c2c892b507960b041d08d4f15d629f454982d50e9e251c4a6894512622ccc080830f01d203ec2fe84250a9616446a792b5058228844f282bd0e5a197c15580950eee14d498d938315d21ae436083071d321cf22fec72d0d0516462fe85ff0b2251c24f1c68512c124ce3858a328b2324cc2c895b700421ca412889e30cf956deadb893322be2a4c39495ccabb700e43fd55cd94fa0b541d1897f92fe3ad2adbd6ef0b2155fe4a9897f9f5a220a2fdc26906a116462fd8ac90bf655fc499915f1de61d2c2e885fb1266457cabf8ef30b2225fc5498947128a3034080854d01d254d41e58aed22021b0498ec995064d25feadb8ac915262b9c98e803d086a10cc3a58947128a2f645998c05144225faadbcac32b3b2a341b68c6f235525fe95f8a7c8b232ae4abf959d126625fc2c885d122be17ec779931d1592457c3a589450202153401e8303144225443df82ab15ce2994b10843506ce2dcc8118f9307c206dc3fd55ad8dca520c035865aab3b24cc8af8a9292ff56742fd8ac90ba217ec155893322be3bcc3a58945020228844bf8b33128e2f6460295a9807a2b9c53e843508664afaacec5d10bf624cc8af931d1de525fe4c78a97151e29cc2a5854d01f203ec85c863505ae44722c8c59107961ca42fd96b729a214dc29a824b12fd4c7698e874aab134404546558195fe5604543557b880e01a490c540b94ca5854549531d928a04042a58ac89d0f1d2cb4789449c572b0455f8abb1d0e2b0a499d31d1266008439686852af619f2499cae9263a00842fd8033157224cca0585d11c562f949dcca93159229f469b8a4aa6cb0a4c43a4e2ba8162a4c5728a7d0c560b54ac48aa692671cb42e88e2b0d122a4c94b8932991f23fcab24933a51634d41d18c8f14c22b2c1b38932991f0e8c647862b0cfa299c11b836718f534d653f93b914b1323e1d18d350e8e10944348c8f0d0138ae3c88e2b26c956263618df2a8170cac9a4531d95d617ec5648ae92afe1744a05931d2b11502e3a5894502021534074894d121e0f2ca058326ab1355fc55c85d1144229f43a589450202152c2a6894717b230144a6890f15ce56065d096a5169155fe57585fb15921d2c4a281010ba21cb42a584251d4e508a9f1d3f115254e0e5728a930c56223416a938314f9126667484070d9a2b9c4ed8ba109324f8c594cb290a3955ee1269422aae7101c034556595d22b946cb8a64aab72ad45508e531579555e575874b128e23fc9b255518a7e2ae2aa7c091012a010c9c9554b87921e3aa9ac3cb29f5547e81b8a04a9c72f0457b52e780624b9aa65caf718ba2bfaa5ac21728f5511e5828c3d15fd45d6b42944689ab13548ba54b3879205ec856526da4d249b47d054b1abee003c97354ab960a18ac57b549d9c0a1dd2a48c68d291f0134242547995fe2bdc37f93e2a8af29ac7308a6ea893))))) (q (q (q (ReplayFast.packedGroup 6 0x39143448ed517ca01346318aed0eb220844ae8de90a7a14fc1fe80c509160c04a0d85269dab501443088831daa3af47ee8a58884310845824ed594e6431452d4e4595862afc5468a7715760b54315928897073c341a18a2f1a3a024c01980210b22391437e87890a6a14dc0458451236a3b542d1941d02a616842468b8321d90cee19d8ac2a36b093c8db8d10a323218475e508da93605fa801c3f708a13b560198ab91daa4232722c3431a3a024c78680210b221e3c1d081d90a6a14dc22880510d0619ecab487550eae5a6c6318e449a3b14bc8018343004217f43c48d1d0d1231f268ec343006617f480183cf0f123c3401085910a6a14dc92c808f049e3dec1af87550eae01441918d1d25020a2496c8215046a0bf406285a3157214fc4658de916ca257457494bb154e42d66658af69a3b168468e819f2745423654a8a9d20cb378c5455003868600842fe85912c4a1e3a786c79106853b5653e82d515d22b94639862b20953aee5648a7d15d2292c57282d519f618ac85a4eb9956a2a3453b8e4923225caa1a1c52f0685384eb6c8a989b5f5c84573425d84ba19525e5cbcb0e9533761818eb8935329f4779830e86870d0c57548ef97b23124801853c91d74064ae991d08d6b1c2c35a45f985aa17e21a1c3430f4111d6109825286870d0c23a88eb0dca3a5a475c34323f211d44778ab9191e2a4c3a5894717b2301462485fd13521d7c2bf8ae714422b94b6a8a650c5208947a196450dae190c47549a989621c9c04996ab0d7e14dc5a989a5124f26a49e448ef868611d4393859123f212c43c783a1012617f474786bf0ede269429b93c91352054c7868a928af7085ca53447595920d0c2c891f90bfa11d46d7857b0f12217c75d82912906085c47786e529aa195420d8537082e55a41fe874b17ba251c2d18c491cd6507cb6081710352077c8da831e91df2a349908a5e8af711d46d78789068616442fe847510be1d2c4a6890f23f236bc37e894717b22ae46478c051c2657144a78805128a0404148875f0eee15fc572947129ca18a451981b30cd22e8411b842526f614d449381fb064e03a4085854d0af6292c2f1926711de011c66e87a69c2716442fe885f15cd36be2c885fd211a1e3a42fd3930e420f3492c4475868616448fc84750e420a4442f86e51d76520c32a928b042e0ff43a7894717b2312455c853d0b4639ac1b2906490bf0d0c23a872123f236bc3bb857f10be29f26d7c74b129a243c39086fd132e28544ec8a8d14ee2af455d8ed50cd210d495f4475a3f20d0c2fe8591157211d41488e1314fa15fc3bb91f910bf1d2c4a28b3326222b9a23ac343157257c42fe91f9079e4e0c25581cf250614d41d08a7d0e9e251459984750cfa217c11b90c51d7a296c520800f1b5d11d63a789510f7e57ec4a38bd922161d7c2bf84749b5f14dcb5895690eea593418044758e9e251c5ec8c0512a21efc4a28b3315264f8c67d823714961a0c228847508ee052406289530a7e15041b48daea7075ac4a00531195263bccb0582d5048e0c32968c2d5270637e245dc303078a46fc45d8bbaa3f30d0c8fc87270bfa56628fcc5912a960d0c8fc84b12dc947e62fe94708b734e4c39083c90b724962843d3eb16093a1e7438afe9bf31f443e687ab1bf203e48365001a956447278ec1370b4237bc03584db1e3a1672741c3cd28712ede32c822d285d23de0bd83c906b9211e4238e8319e917065c68499845a16fa1a3d0930e750d0e3d08aeb159217045db834715ce15fc2c885fd052212642748342867b20bc16e82db20020b7416d800d116e336419e83d88687268c4f28a9315d2276c3a58631128e25344a8888d122e243c3df82dd05b6571400688b719b20cf41a183d889331ccc3c783cd27fa4df4960801525a2011447c921f263223dc7d0974f23ba0ca42bd4347959217045db85fd078a164438c9685210e2b9c3a5894d121e17f42c887190e66141c28886fd078a15fc55c8ae9093253e43188237068e49141938337027604f4244806b0905421e1c691eb184e05d40be95ff2942084c644c29b050d2ede57585c10ea6253448794528d6b091c51945c195d647e45db8c890a6e17042fe85350d6a50bc84346b5849e08b410a86b505112ede5748c890b8216442fe955703660f343c786fd157229943a789510f7e2534498894718921d0439e90532072132c54982cf176e0d9c7a190230f664c441f05557a8e21cac3c783a114ca1d3c4a887bf1fba2a4a8fccc890b8216442fe91f928e22a4c55c95572c722ba2a1cc10b287158e63a78945020258cc9358ae4aaaf0f34574874f128a1e3c37e8947122e555ab19c03d0072153c4ee55a781fa096aaabcae50c562e1c1a1882ea3f317042c8872b0f1e0e8454991f9157149ae3a7894717b225443df910b180a57ec47f89450c56368c87d86cd223a339493551f98e9e25443df95fb128e2f6447f89e515d22b94885862b1b4643ec366911d080e0b740344c8999122baa829c6c90e7937e63ec87a301f2096a644d5a72d2229f42e091f90b2235fc55c95a71de61d3c4a28b331bf20c3c11b803b1912555c37e874f12a21efcafd894d1262251c5ec8ac915d2414c88580f90c6e18e44a9873d0f560da436387d0ab4f170454955578a6a4c6aa78c3fd13ed47e657585c122472ba4572874f128e) (ReplayFast.packedGroup 6 0x28bc29a8537011634d6116859680d72c14800806b13f226dc51a8ac30e9e44744a3894d0c6e18e462489310e7a414c36086c7190229bc2df822d0cad01ae56189f9136e28d4343806b0e962ac44a3894d189222344988c170e7a18dc31c90531f9a1b046408a6f28722954642cd9f0cb532061b38f430ce1318e1a185eb15862b4c3538a9d160a27e49c2878f24d20e845cc926b15ed2e661a185eb0f1e0e849c28a9d0e9a25443df8fdd07b229bc1b28537285e3dec116958d124d1a9e54e8b0513f226dc51a8a871afe0b541d192690e9e44740d98947128a254431b863917b22ccc08087bf19f633e488580f91fba4b443d187ed01ae3db226ac4210d4e14bc26a46a786861e4c58285eb078a1c6437e872b24d205eca598363294a09a478e85a10ea228bca55848d128e245c35344d586861e4c210874f129a24c426a86fd0f121cac934817b11a228bc39e48d1868617ac6c08f1c8e6308fc7c883de89ab10841a187930bd61e3c1e4926907422b0c543874f128a2ccc4a388ff160a135459385fd059a29bc63e85c1216a2ac22fecc850619135621083430f2617ac3c783c924d22b0c5698a870e9e251c5ec89510f7e0e8488588ff06722c144db8a3509aa29bc1ec83df06ca07842c88af7279e1b349b245918e9e253449883430bd601aca17822d05f60c0432d8335018a1b044e38cb52c921d0a26ac74f128e2f644a887bf221625140808b33129a22ac58289f9136e28d416690c522ce45cc4469001046e082431b92ab1bf21a0c55884252069108629783430f26108426a85910bfa1cc41028a6c8e634fd43988abf135e27c45168a991bfa2bec5358cc9059e4bb473e84d10b622dcc91b86330c6a2d1a398c6c50e96251c60693988bfb0d0c2f596c505860f2c048960c8b230d0c2f584d52d8a0b0c15f86fd079610843c980910a6e422419383632bfe0d9407481530b222c0ca448b088b2316442fe8db514c117f62fe82ab0e9e34ac4a3894d128a25445ec8c0d121e04043df8c0528ae4a442a691570e6228b41f081bb200a42e22fecabf157a401c52f4591958628d456989b7160a2bfc537874f0c6225344a289511796243c08087bf22ae10d421990870a9a56e41ec44d588420d0c3c984d516062a1457e8b090c621b142c88a9b05aa326488045918842135457e8b0306861e4c5848a8511a2257469f943089ab10841a1879309aa53f42fe8e872832164453994a3242516463a7894717b230142c88a2d25be2a6226ac3430f2613545678ad30e9e251c398cc0d11a113565cc86fd06861e4c2f584210afe17f43988d350e9e251c60684d514b22a1ca408a8289ab0d0c3c984210bfa2e642bf85eb0dfa1cc469a874f128a0404b19894717b23014599894d121e24c46248c0d0556318c94884d5145a29ac16691672b7e3d04ae28e3f1fda033c3d58df921721f7436d8307190113563a78947181a4a4478984d5059a4ac269ad423045a53da631c3430f2610849f24731878e37b43a58c8f128e318c5438a0915061cc453f4c638e96251c6068c632a464b2a631c74b128e2f64602894502022ccc4a6890f11fe37b451a8b0515fe2bdca3c94cb199657145d086cd2b02147445e88c1220e425a5ccc3c7068617ac3c74b8ba23a18cc31a8df900fe361a26ac4d51cf9234673084d586ca135237dd093214d17f64cb8ac3157e2af42c8c6c50e9a487c37f8947129a429c606890f1732424a210c3430f2602542f58d4f0e5a4ad4b6283a1058214d498d8a2f08422c0c5428a9b16122bd416a91010c563262210ce2b145e1084543921314e5108651784210b220b6416a89d1141a2a6454a96c90e9e183c662903d0b5e55ca2c8ce7d06da2a644de8a9488432a7416a9000868716442fe83430042108439086fb1dce2e2c42f88d0971700842238d3491a30d0c01084210e4200cc7868aed2b9a2a4a37dc52f068600cc2fe8591004210849c987211e1a2e0c1e7853507422344344867d046e2e2ca009445095614dc109820f0d721bec03782a702fe00cc945934d152629f47d6919092f325e45464b8ba5025b5c7b386b897074e4c42f83cd09623a3cb4690d291a33c341a18591004210843908033272614d42fe8b8325060f3c22881cf132219ec3aa8757227201440a782130d721b0486e44218a5e0d0c0108f0d08421a1446880330bfa318c72292550a6e449c3958b8b079a16fc70f824f2a2e42142d1928109ca19541fe8aed2abe2e8a722c3430042108434280331e1a16445c18e450b462ba409b815315262bb453e86c5209d39161a180211e1a108434285bf006639143608657042e08b457694a317464ac4abc895c9c8b0d0c786803315da1d8c4b187bf15263ad453e4def95862a3453b876986da3ad4888876897171a1463e8b8b13c5318e210834318c634d60108685164e0d7c5c685372ad1318e1a1802108421a1429a85370cc52e0e0198d7f0041108629783431e1a00cc0108b830d12108437e87890b7e318c688824f1c3e109484280e92de232ecb398d1da0c22572631c4210dfa2e0c7868343145e00cc0108c63152628bc65d8ef315ca29941b6909098c72f9486e4421868600845c186891a3a024c78680330b221e3c1d083cd03aa14d429b867d046e55a463185a315d22a4c6f78071283605fc2108d352ce63fcc75e4c63945e)) (q (ReplayFast.packedGroup 6 0x84c26a82cd14da1704379841f2bce4aa48ed82a889ab01ac1a18a850bd60cf4395878f07422c0c3c98b090d8a13a45608a3113ea26cc26a830d0c6e18ac4308c0d0d4d2f6ea17833c91a301ac54283430bd60cf4395878f07422b045688793161213a45818a3113ea26cc3bb857f11a20b3416c82d717b625744b18ddd1bd225cc3df87f90326360457a8687155e018c6c387d101f641ac3d54d818d8a1b34abd89f297b701ac53683430bd60cf45608b030f262c242748a3113ea26cc6c18e610bc602142d1836506fe1f44a1787ab1b022bd4343822d155e0bec180842707fe0cd40628143027e1504313851717b53606362863d080e1a4c4f9845911fe424c5c5c92d0e8523460358343150a17ac19e872b0f1e0e84581879316121b142748ac1146227d44d984d50c6e18e431586a712ba258c6f488630f7e0c3c1868b63221603ec39846a780d62bd41a18a8516061e4c58486c5067a13a45608a3113ea26cc2f594811b0639842f1808514da168c1b2837f0fa21f34a1787ab045a03e417d8301212e0cd40a1813f10ca189c2c8c9312c6d1356424888d2512221449788610b6216bc3fc830f2206448219ec06b06861e4c5848b030d8a0cf454d910112be24c42f584d526264fca26ac06b06861e4c5848b030d8a44044b187bf1d6a2a1219ec06b06861e4c58484211f2e2c0c353895f123617ac1e4817b0f1e1bf44688af5170e09a41b143098e9e25140808b33129a243c4a38c0d0bc60c22035c52f068601ac21085eb0eee15fc19e84d5157e26bc5168a99159e37f496f8a8317162bec3a58947129a25144a88c0d126204043df80850bc623ac80c87cf118e22fc6c084e90b2214743a0918f07b13606399938511f3006400a801711f12e2e54c89af068628b455f92df1bfa17ac2bf874f1cfa48dc4a3894d12a21b5436d8c0d189221b460b87bf010a23ac3e88809105620fc4138d8117161cac86c878e9b03197c17085370a6a23e41ec81fb074a089c7c34b8b9bfa2a643af926d1c264ac40d981ff059e0bb479c950889ab0cf403584d5151e0db45f844d5884201ac19e84d509d21b145c5874f1cfa251c4a6836d06fa4ab46068931131e20846c085a3152a35fc54b8db58dfe399a6bfc093068617ac6bf8537285e08b47bd892697171b149098a8c938f4b0452d8a411d0629ca26ac6c51cfa1d3c91b838106da251c4a68945151a263c4e88a0d2582303449881010366178c3e684030e0648aa201c7d90e0a548219ec06b067a100c26a8afb157e2b3c1a1874b128a0404599894d121e24c44a38c0d145a27c44d784e90bd61ddc2bf8085246e178c3e687cf0612231c45f8a830e321bf437dcfb10b2332dc2c88d848bc71b6c8924309981a02143e88b8b220e1d14219830889ab01ac201833d09d213544cd8ab52d8e1d2c3628947129a3034498890f290214d4a178d810e762b2c8498459138d16460e285e289ab01ac362833d09d2100c2c8857f0e9e48dc73e894706ca0e045ec8c0d122e30146c185af09aa1bf43c4835b04d23bfa26ac34300d60cf427484030b221d3c4a38bd9180a303436285eb0e321354a838a8108b21bfc37d44d5867a01ac3a78947181a50bc3628e7d06fa14d427484030b222514080963317b230144a6890f126248dc19c857f1b0213544e3845918c52d0607d8312938f4d8c1168691171913565ec8c0515e21bfc26a8d5c8b23265c55e86c50dfe487c3a58947129a3034498834688070cf439583430bd61c640358591157e26bc4f88a2d15062b3c3a7894717b21cac1a185eb0f1e0e844a887bf221625145998c0d285e07ec47b80f301f2271c36d85af080632d449b8ee0938f1d3c4a887bf0ff2251459988478f9e206c5a04591868617ac19e872b0e3213a403588470b22266c3a786c5128e253473e8c0d12620d941be8d831b0229842d18acb285e08b418082fb0e860cd428b89c7027e189a2c8c5910679361e3e887cd0f56231c2f18ffa8b231084035942f108e1d3c4a38c0d1b0616bc5ec8e6122120d9460289510f7e2514599894d12621cac1a185eb0f1e0e8438c84e9012648dcafd94810f9e206c5a08d8114b229fc987822d2a720c0417d8335027e16426c0cc0d0d8a23fc6658c63a1261d0a5a0c8f701f603cc67748f79a563f1c18948478e560d0c2f5878f074215fc4cb8a150d8a1d3c9519237128e253460689311b063e64421c4c90e850cf61a1806b084217ac2bf833d0e66552c19c935d002a006400b8bbb24ba21fc01a88f90e9e18c437f8947129a2f2c91b890f09a90cf60358421067a0f240bd874f128e3034468875f145e38c447b46a79cc20d9447b433d802a006400b88f90e9e1b144a38e7d122e0d9492c86fd0f120d6c1348e73050e0a6c5c38597108d01ae21083430f2601ac2978b0515fe1bfc31889f9136e28d42bf8ad30e962f2c4a3894512a210d421989170f7e1a9c19e8a9c8d4f2c1457f86ff0c621d2c4a6890f0cd608dc4989053128e2f645698ac3179610cca0a89f9136e28d41a185eb0afe0ce426a8a87078a1c6492285370e665a1419385072bfe0464537857102721cf431390050d8e2d0226ac6310cd610cc21a8917111a441c42188b52c4d01ae21084d50a5e0d0c3c98a9d158617ac56986a718c61bf43c4872b24d201ac1678a6f0e9a2534498873d0d82) (q (ReplayFast.packedGroup 6 0x35bc6cc4b9994f2413c5474b838f1a12da5bdcf672eb12db63da88a30a9a152c3fd800908712c9e2a08ac4938f110c20b84848c1b01d46088e268c0f181c035860c924f2bf45a48b0291ef1d2c58448f391e62b52063c2d3018d234634386548f4b2be456282050f49231e0578197167d22ee1218b7b1a8d1a9e342835f26351a8e3ca8a9e8bd70ebc210ccb322d6258a1e7ca9b247a29b21a1c7870f12077a184c1b9036e0c3a148c4eb0d4509160c98cee840b2b149468af883ff56a4560415f8e9e2f44962406b86861e541a185eb00d6057c0ff87272dce1e4c5b6852f048a0a44102830914d90916035815f03fe5b9c54d83430e4e1e4c58485eb012a10844b187bf0f1e024c1e783a117065aaca528fdd1afe29b20ffc15f06861e4c0ff8a9b161201ac2f5824527e6107c2e0852f0dfa0a447cb8205036629b445d96a30d4d22ee5688afd06da28c44d98af50c521b546b993b70eca2d94487895d186219a442482012bf909161a1815f0f2607fc58482451d6116e60d5969c848b057c1a1879303fe2a6c5848a8500d60b541d1872112fd07fe0af806b22be51220afc06b02be07fc122874b128e3034210c5b922010916035815f2dce0d0c2f5879303fe1084148874b128e30341228a5b163a16e63608e9688430254b738093068617ac39391bf079e0e845c18e8f2d561b04a52874b1afe5aca184c3092d4d07fe1a18793012a5b9c04985eb237e0f3c0ff874b12a21efc1488a9d07423f745378245848a0c26b7383430e4e12c40498e972d562edc29b8653294a249a122c3430f2617acb738b6d0e4e5a9a0ffd6e70e4e02541a185eb17322e0a0afc52f068617ac03582450b821e4c184841f052215fc2dc84211176231c0af8745059e323c1b6874d128e25344a28951181a243c08087bf220240642f180850d821b540ff935d14c21a9c56541ffaa8246546458ba10f9a43cc3ec415f918e323c1b683430bd6170434a87770afe1d344a3894512a23034624886d02021efc8809019010a550436086d50a6a23440d9815f13362b2c4758809107e1a9c5308b7305d6033c0ff81692a11057e606901917b230140af48d1981a40646478015002e4d7443f815f82be23aa463c3430bd617046018a15132e15fc3a68947181a312460c91012032134436086d51f322aec1b886a714bd22ee1a185eb0b82107c1488abd24ba1d3c4a388bb181a0b3c8808a690d821b543538af0917706cc51489ab06da251c4a88c0d0f7e440480c85e3010a1b0436a87cf15e2206c3538a6922a2211e0f483e0884315fc1a185eb0f260c242dc85c1083e0a4457f8ad3158649a43a59385129a25144878101108e1d14210484786864e1437e879313f228d433582411175108637e874b129a243cae28931128e31245ec8421108d22ee1a193850dfa0f340d987770afe2e843358de7046e217e700854c908f1bf44fc89b7146a18a431a8af72d461a9c537836705d6320437dc2950e791a9e29a85372d5a195a210d10d0842429a2dcc5c1083e0c0c546898f141a2a745478a97258216e49c2874b0dfa251c4a6894512a22f646068931121e04043df8fed22161a9c3a285e31742301c3e788bf1f611a9e3a5894d121e57144988fed12a21efc4a38bd922161d2c4a28101128e303496081b3141a27444c787770bc644743e68635118e1e8cb5080ed015656fc4e345c18e525b122dcca0d131e1ddc1d0878f0dfa1ca496081b30e9625344988fed128a04044a38c0d0bc602143e687cf10ee231c45f83bf01021bea20fd3930796217a184d15f11750916035841f06861e4c18485eb052215fc29786950eee09142dc8a7914e62a044e6898b141229dc1b6874b128e25344a28c0d121e0404880901911d6178c04286c10daa22c453f815f0e8a0b7416d8ba10f461274219865507fa0fba0afc8c7107e2024436888d0c6618d43d195091f363e240af969e8b731d3c4a887bf1d6a56744c789d1141a2a3c0528a96848b2a1c57f8ad3158628d44db89f9153a1d2c1d182d5128e25344a2895117b224c44878b3302021efc885917d061e091c12280fb01f242e42a58de71efa0c1cae292d10843133c2688bdc883f14bc03583430f260c242f593930742107c2108a7306da46aa210c34300d61e4c18485eb27260e8420f83430bd64e4c1d0872108420b54546898f141a2a3c3a79237128e25144a8860f181a2ccc3df85e3108d135640d8cee884310844cd8a1925be2a3a210c3430bd64e4c29a83a10e421d3c4a3894d128a25444988b3302021efc47b830d16c603ec11b8fad205e57ec4c8931b24fe4a8c212854b060e1cc220fca8715a62b0c51a89f9153a0b543a78947129a25144a88bd912622ccc08087bf19f645f467c910b046e03ec4c884250a961cc47be91a486130d0c2f5915f0b7250d4acb92691806006400a925d233e22cc43f80350a5e4d74052d237061101ae297806b16060d0c3c98b090d8a029457e86ff083e2a1439e95d11c5a24b454d8365122e422413484ac883f01ac1a18b03014a2bf437f879316121b14929433d908a09ba052c06b16060d0c3c98b090d8a0cf42f5872b0f1e0e8405283c515360db48c39100855306d40c48f90814b0d0c2f5833d0e561e3c0358ad10f26024c210943d150a23445938bdb03f619ec63e867d0f1a02942818237041e) (ReplayFast.packedGroup 6 0x1e44577493b8f221e5c577838d065e0bf407082fb006603746c387970f2224ec75f898d19ce47326c3c38d23d60d841e1818099cf0e3419782fd01ba038401982fb1bb208b41178c1123ba44b420c84d90caa1a148f1810b03020d748ac83a1220a1ada4c6c96d12621e5c197838d0f220bf407080c5131a168c89686c11646373c39e498d92d637a4aa8493b865e361c9204939a62a47aa47cceb72e9d237677483f90cfd231e5418ccb14fd11de7558f531e690116925856d23da043c23b8560806b2aa43618aac8033395455d4015802a005c00c898d26de459401a925d003226349b78015002e0114a7786fd1c4a264447c803f26b63e5a201c6c30e7a1c0c20148b3802e006400a8045006a4974712898d26de26440358eb307420c9c7d0917890ff16bc36887628dbf178c3e740358032005c00a8eb31c4a00d449c8ce7007e3e5c36f8bd526dd00d601f8f970dbe4dbc3a9894516662f3c4a6890f002e006400a8045116621fc01a8eb304860ebc823831321f21d1416c8bff118e1df433685d10a92071438e935d162e15843d384292e22158ca3848c7983e1c6c27c866e91331d1416882d30f563c443ee871d0cd51b7e01f8f970ea2251c00c8017002a226446e914924d223fc6188019002e005444c88dd0c5201ac50f914924d2223447f8fa3181a2f64459887f006a086c49d85a723021b7c29e84070c86231c3b54e9780e608c25ddc6e51fb1226600b8019002a459401f8f97002e006400a893b0e96251c606806b143e169cb0780170032005449d806b143e00fc7cb874b128e30348c18bd92302065c2d38763052e21fc4598bdd099e1f3445888090fa222644a6890f10e218f401a8339177644c41f3910708263c4c74b849a9b1725145998243129a243c335874506220c340e186330cde40140808c171b1603cc07c90b90f4640b4add4f5597b23d52597cb2f1b0945968b29470a2931e4ca384e4d98221bc437283911c993e8600b80151f4216740c0806f071639324c6c019002e00547598e25229226322d9c8e509a21f342d98295241144ce2ea8ed10a960fa424d498d802e006400a898d226545261d083af2b29451e37596b4a26700fc5e98f969def169c6634dd3975232dc2178d850bae2dc201fc017002a0064a3891471ba64dbc7598ef71f425d2c8cf83af002e005400c8045226600fc8de925d0e0e54f24b2c77d1d2225ac3a28964807f44cc7598ef71f425d2c8cf8dd326de0ebc01f935d0d0a1a2c92e917b2e2144ce6e9936f1d663bdc7d0974b233e0ebc00b801500325a544c689c09def374c9b794710f2e49a400b801500323acc7128ef7075e45bc4c6877c9def24e4193898d074245b43be4dd38f2a51c267acdd30cdd283e188831305b20b5c8994781a3aa175477b452d8baa365201fc03f0aca51c201fc017003200540228eb30ac200fc2f89470807f006400a801726de26340228eb30ac21744712803f1272544419183a10f021d5c296403f802e005400c936f131a011475985610ba24b1401f852d8032005400b852f143e011475985610c1624ec296879724d255242d391fe807f00fcb88936f002a005c00c898d008a3acc2b085d1258a25ac69f8de90a5e182c5078cf50d0a49741218d470e8a3512507c019002a005c2978a1f127610348a4853c807f005c00a801926de26340228eb30ac214bc305803f1c4a2e6c92e9213141e2372909d213282548ae2ea8d44a4271d5c30a84888d031a1c3404f2b80de09ec9694c3f8ac630fa5b8c0f916e219bc336870b1e5547f60d785cca3f311241fa9266a2fb45f454e82d5150d2d1e11183af17fe0b346a2896b189a08ec6ee885710920de41bd902705de18b45a351ed865e357c78281cf1f4d46fe2248d4d1fc2141c72e51bd9dce46de964867ea36b194c026848a8b931384a4d85c89a6f2a2456a8a571a6e2a7a8d2c0c50a7e2b128c8c3ab047e0c4a8c7ca1d00d628e28b5c009015a43dc2c4915f89ea126a892c957179e27ea2ffc36b0bfd31866309060a2432a7c879c03315c543b61279263063d437653e8a4b19f62a4a86cd3ab0f1a47f2869c5350b7e093c77450b5803e3ba275dcebb152542460588ecca0c32ae4639853ca09f34944b9896b238d40f68f68a86a0030d841ad81d5226d3eb61d0835b1ec53e6637e96549ec73d8c8de94dc9f133af4a4c83128d972b6457086cb15b9274e4e98ac69edb46042a08f459562103457b4e4994ee39241894f398b4e2df278ec3af14f52e665cc8ad29e1b46f475e4cebacaa25ac4318cea83d7042c0f580e1028d3bfe82d8a4a9dc308dc671867e99a70b346694ed5961a52a43bd4e97848610b4384866e9d1f42b4937835c938b2ffc1d789c512d5334e1b38f4519a53a1e985835c9d072a5462f8a96987758d41eb4b43968630ea509c6d714252d0e22c8205158a2be46f48ddd147227f44dd8aef0f2e2c3403186d50c8a192c317862d044a2d0c2a04e45821e4fba718c22f00e938ae1078ee88cbb215c6f4811f158a32c41678a9f03ba2b8c5778797161a169c32e4e27885210b458c4e1387ca10da6a9cae71aa62bba6c3c5312ad20bea6c0d27515d911de23b80509aff17bc9a14d799892223474a82f305a61e8c1bd87cc99f318e44464c8b884a497a640c0c512e9300e6bc8c1a97b733c42a04bb78e7a)))) (q (q (ReplayFast.packedGroup 6 0x2b6457c95171576169ca37952907420ebc53f95399c3e4c82a94c5a70842299c48a952386ca461c8c1546f952a5314a37836d230d545e3af8a2f15e63d24a90892d181a483c55d55078c6a2234103866c835b06b452254fd95260ea4b8754f9955a54a46854e039c060f543138093059117263728faf2b5a17228dbd1b70cf553de2e0932129a153963438e5ca05713ac81554dd8dfa2d3aa3cc42528f152ee0798780a83b50743ae54b39c124c82a53c56d065e1a1408792411fb257248f182132d364d9462752dd91f25d3c2b0809325b935362b4868b1a9a11247db85072e9d528600f96ec930b1d5c9284107820e261404554798dfa3b9aa38c39518212c463728b111f5d5126070832905f917262e487749a5b01ac696544581be022a9dac6f12e4d11ae23593b4a80317d4a005435a64214c4b7685691f6e1124395974ea85f0cbc2b98fe6a83b15943ce4e319c620bea41cc36d075220e47554527938e110c29385071dcd3006a0c80df02e630041ae5419865e4cfaa0ac01f07f64b0aa02c68b0c1950062fb801499af1a1466b450f8a1e076e0ed8014a7eb195432b956312864fce4d8850d0d714f261be86c11d5a2c744b187bf07b20e84774ce3b0346501a06dc12d025e02ac06d461b86be19fc77493cd0c354ede00f801b2ad219d432b4d7989260bbc01682f305a60dec8664c6d844618a447f8c491ab2192424984cf080e35e2022c32d1e0a49046368044a24f006c68891270a221cd2063c74f128e312406986d90046034c0168643018e0bcc0cd90cc839b073c0e68326a0a341443b153a38ade1e729ccc7092bf21cea9c1c73d09e21d0a36fc88512ba1fe404286dea32325ac4b4886312e6303412d91f7010a178c37087cf23222c5a9bdc0f31f2d35b63be8a2312d2169c6068d6d15b12636049898ca6df298c5388a5914c2297c2ea85a70f8110163d384050f9d4d9635c850d0d793a6e3918e9a922b245404a828106b60b149aec5310a5e4d0e35c86bf09b612d248ac91506564d0c1419320a6870d6c1b083d703aa41cc00a86010e4e1d642b085090d7d04d609a8bfea64314cc298808aa4130df49044fe987823fa298ac32b29d54c469fd8c1a88ef1d0c3608476a5bf1b6439e47a595f22c1c36187a4a5b30b9c2a143d786c20d6c0ea83d6a5a31c1c59e52c987920f1c00a52c58c060052960c2cd1a91462632e895c9dab01c474e918906b93a3e76a8afe9bcb3794747427596022a2413a8a9ea57f0cacb8c924323c631d42ab8118a553455490752438656478c04881d904aa4212793d2a915de3c9c3428ae71a7e218c63892bf14fa4b8c9218d46a57f1a1422c8051257d4aa6342845900a231c49548a7d257f47b41958a4b1d56085c91f52a995ce34fc4318c710606090c6d7945304be085c951c531253314ccb28808b04b2590a864d1810a7a018c06880c921914a461418360a51b01ac52485a70f262952941cb0925322c2a940c24d1d5219f2937ca570e022942936c61d0ee949ae3439262a4d30a941195263869e258292fc7211caa2642919c0950e4648ca8b2c4db2576459292ec763161949668b489a6a4a71c8c8eec7250029467e2d38ac6a2f75a6c62751798cfa0d7c39a408f8a6e023629a808b8116023c0468014a2db4bcc56951658d5e19ea786c5a7195925664ac8f0ca2b32b145ebc5a719911aee0698223059a35245eb86baa2932b142d38ae2a20b2b042d38adea11b1754570504f8b4a1f32816ca4715462ad40098aca9ff32a3c16a8a789fb30ca47824e938dfa3a4a7d0c2d705b21eac24b8ed09f2f471c5ce91d492f717544bd91c69d671e9c1f285409cab3d9c35f4e4790a2255a712cb3d0baa25ea6f5c03900763d944e64d8795122cf453c4ba7982e22ac1328ba708c9354e544903d1ec6453cb2a4bf7879a0052595c36712aa37ac55d499d830a07dc0d8498d812a0f5a0d6c40d1485038e07185330f2e06b4564493b94162b3a49cc32b05f906b61c680e3035a02f417e41ad92761e5c3c880e312723afc577832b035a0e840618c2692731e440ee41ad95ae292c8278a7c81c724ec1c681ad01c6245617d82fd2df247341b0453995923afc5258a7d1c8e354a0bfc7070f01038e0d6803301c644b43c8879712760e3419591cf0eae1d6429c830102fe5be470e83612c6a1ac414182530cfa395429883f5216e4e2475f95b50d3725ac4b996888a730e3415291cd046647ac1b090011272007c0ea80711c3a0f5c35f8095096906b61c6853905fa1d640d6453981c644b437886e5071a00cc36087910f2e24ecb7c836106ba562c13483a1003e494411682130eae2e3429c8b9b15ce3fe45838b45095a24548cc41ad92760e3402680e3225a1b9401987910f2e0bf48bb832b0eae08b43298e550a620fe475f91bd090e2b9c5fb94b92d1629f44b589731a7e2cac65b869a81c71e4449d838d0ede07744ce908d04220a6c72a80e3035a263417e8757130b0fd432a40e381c601d417e898509c21d5c32a498d80de06b44c2493b871a0cbc17e80dd05f600cc07089390422395414d80750f2e1e4449d8d871c4a3afc7598091050e2c8c25486b70dfa26343bd4eb79fce4732759c1812c6a0f5c1ae4e55811e0234045803e9c4b0cbc17e80dd006615b4298808f0116182cab84939871a24e26c3c79719cf) (ReplayFast.packedGroup 6 0x4c840e782a105c61e5c347873311f6158446484530a06024c04a8511131a09645c48979042a42bc1eb497992861aec1ae91af0302069431346bb9d3a1aea47dc11720e607649d6835d280e3b544a186bba4f23fc2171c1cf0aca375a150c1cf0aca375c2998565039e0a840f993210d0a1e5c17186730aba21549ae82831ec64d3429786bb12f2169ca3784212a961b548e98a5a90ab1e5c0f990cb145e51bcaa58bdf10aa0ebc6ad4855a1ca3dda171c1f30d0a432c29982a10a5e4c842b0811720e602440ec82e30d06084c1b1935d1ec6356c7a68a0b2a390b8e35d86fd0e6a501c7b1934d12f221542d3837d14450a860499572839f07cc99082a1049e073c34288fb07420b8cad5844f1d36344c37e87971ab7432c5178d5b237632ea6adca6b1416299a47dc8fb26410b8e990824f27f61d5c191855d022a344c1628014839f0a84990824f0aca07cc29785310f2e34441af867d0aba1bf470f83a100863834162908b039e51441718a45149228f4630c5a708410b8e1d0945105c6432c4bc885506fa35b242ad2ad24c2299a171c3a128a207ec5c693f5042e1b043738e030b4646744ae89631bd2215c3df95fb05c627244c38a6314be29743fc90c885c748240088a8c854315943cb852f03e61ccc1508a3d149e295c52a837d0e0e38b436086c51a622942150c52f03e61ccc6308a6f15862ac406982a106f2087c755885505e50a8629781f30e6631845708ac3156229bc069804916b6356c29f85a500262bfc5868707146a26dc3e687d5123e0a84171877d0c6225b437190ee854307cc5868a3513f20e841d883b31db20a826adcaff161a1c1c51a89f915c226dc46288cb179e24c460b8e8f0efa418c3a08eab0bb60ec43ec851b1dc92d6e7ba85a916b61ffa150c1f30a5e14cc298932108a6158408a82a1299d34c629785330a6234c49904c618a5e4c840fd85330a6231846ad8ac5157a1c1c8dd86c10d8a34c455f4d5b8a5e4c840fd8c610a6614c46ea85a7274a2b8c38391bb0d821b1456e8d318506477c35c9365119212d439b82c51daa1582630ca051392261c5348a6314be29745388f790b4e2cac86488c51bd22f3c4ae90630efa178cb034b2b8dba0dfc8704733a8a252345958733174625744ab8de9179e33045388a5b1ef23662150c01504961d5c18c82a12aa609f485942a185422cae51e8a571b1a2902150d48d28a21ccc5d1895d12ae215c5e78b2b171a085c1089209054229c4a958a5a9657432c9ea9557165653a2399c5a714c62b8c76d8a9083e714cc29780e503e61ccc3c887951ab61e5457387910b8e36043c483a11bd2318469883c5079a0e640c281f70362299455c853f0a7a034c1fe81ad2d522932698cde91b025ae45328863059a2d7a630cde90f2a2b9c3c88d8115d218c45328c612d065ae2630c3c50f2a2ba437f88570f223a7c167974c8e6707cc2978d310e6618049aa87910f2a36046ad8de918c25ae26adcd8112ba29946598aec98c32b9c57486312d062992399cd3103e614bc29985312642114c8a1878f0f221e546c087330ac203a408b90732d0a501c5768ba312ba37a443196b914ca59c454947338f2a1e443aa958d0e6609646c08aed14ca356c10b8215171a0a0c6304d5b86fa32cc4ae8de910ae356cb5c558d8f2a1ca4ac0cae7278a29928a1cd310be214bc3c88d8115da299455c8a4b14fa0df48a153c594fa4f1457442a1858e085415082caaa2f4c84992935c9a6314cc2988d310c0618044ef95109a6307cc3c787910f2a34c47998aed2a2e55ee3938729002934c60f987950f221e3c698872715da545e5738a652a03401c5744d318a62114c85581151a6215820f9d3212a2e41dca8092b5002a07cc1278f3283e7545c83b95010f2a1e4429785330a620cc4abd86851fce2e342aa81f2aa0314cc29885590c065402abdcaed1b021e3c9c986fd145e28ac3b15517a6421e24a8b9579a7fa113c68955178f12545c3ca852f0f2236043c5853326420cc47f38aed18c24efc1e49573889e045c2b04c6198c22e8aa8bc7550aaa19ea605ca4915b62adc5528a63181629ea707d51714cd261699089850f2e383aab8c53f1e3f2fa441d4e0f8d0a557c3ab8ae714962ae457489db154e2994577863101a6569453e82e307420c8418f80e9046e383c78f8b4885c71df44b5897118e221243df8eab05c60f62aafc6e51fae1a14010955f0f224c8429885332ae2516c7d7894326ca1ae425a873700e2136404882c50302501cb6755718a624c843728bbb23be493464e8e051cd5557e7eb875727c749449904fd78dca1954a4194d528b6038c7eb4bfd94fa2994166974d17fa4f8a983c495260d400e15e8fc12006312aaabcaf1155629a40098a4e96570b3c59554cda99a2b12aa5ca5914ee28fc0098a748d7729ec56c8aa514c6292435d8ab6a05b40b4530554987522a420d2c1a506b9044654f82cf14e101060888040aa7b2b342ea8adaa04b409456c53738ad21a24224879d0f0e1d742b09373268e0434198500b8bfe402c3d355298f2e2a4a9b6c6c30e7a24bc61c874b270229b452d936d2a52298a9b6d38114160ec41d989c9140a1b0c39e892d122e2e1c8f48495162e21049b68221043609baa94c77703b9545e52e8ccb14bd4db6315936ca8df1a4c347879528de1e5c57b546f8a5e)) (q (ReplayFast.packedGroup 6 0x42ea017c6e500d61e6c00bc537011a005c0178ead02e20084342859f1d721c8c99d835e802f1ba4a528ead0a5e00843428ebb0b4212c435790d91b563b9c353856f041e005c32c81ed24353aee2f685e90b323ae601f8c91a64a312a353c01f049a1a9a017c033005e3ab40ba8eb90bda17a400a85991922508a75cc06b0dca1e62648d40726d62e22017c06b0dca00bc3cd45b38b5e0df44a887bf128e312461c96090fb2324440c85b303d13a9e20b93ae9d3f00543918c7c9d27158c6bf4e8f853e497a723c2ef0a823cfc7c54e45a22a39aa71cc94d128a362c4878b3302024b9467980fb0e8a430c7be8e6d0fb938de71d9320814f175405391c69c0745c48624b3f8b1216140c583e7167d333666682149baf0cb42ba810f1fb2478c1e295ab1afe1e726b4c0e923a9356e1ca82fc9a6f0df41668c6a99271a2462887950f224dca5fec68908923a4c6284b83865a043c649932096a71a244f3c4490cc7344499045bf9f2a192a29ac3af14e10e5eb8b879c83bb01ac3ce41378a6a04dc03581dd0b760e5a29ac13716a6008434286f1284a16fa09bc797026e198c4f3852f065a008403581dd0a6a14dc045824f06460c7c08593fb08a2422ca7749e780d604dc331802103ba2e0c5fe86851526279c8074bfd95ca3d8c84c4b8380d604dc33181dd160e2a7c54482d517062be410293a6970701ac0ee943f00421a144f3d4a10b7d198e010806b03ba2f949fb41378a6e04da24ccd0b15d10e5ea7e8aee826f008403581dd17061a1409b8c11283e1dd432b84991c0904de0108b830d0a0e5c03581dd1ab6007c09b834f06be1e5c2d08237049e55a40d081a306022ff209bc52f00d62e0c0108d5b0f2e1a140ee8663026e05c400a9281045a4fda331c39700422e0c6ad801f0f2e1a143318d6900d6397421281dd0ba2181c4f381d102e2558489381b10d4e3d8c69b8eb9018a55a43bf86591e4625aa6b4c01f00421a1403581a30ee2168432b89e7041e55843534d5b8d0a16fa5c1c06b03ba2e0c3cb954c99af01c470e95f6970701ac0ee852f0f2e35a21cbc02100d62e0c1cb807109ae335c035802117060e5c6ad87970eea0774702852f1ad34c5475d4b838eae0084342806b0f2e07745c1852f29d63aea6adc02100d6136c1cb86850dee0a9c3cb87571c6e2e0e03581dd2a990e5e1cb93ab17050e5e28687352da602446b442f983560a8c17c83969a630b0412c4ce7821a17cc2b04985802a04342b048d990aa01444c242e391b221541718051130a29f43cb8a590a5e29ec53b88550ada2a1c2d384210f2a29dc2978a7b150e169c52c837d0cbe2a247b190e12b421b04a5185d11a610b8e17188d90f2e0c0c32f8a6525c60b343c88aef13971c1c4e542e391b2215408f932103f614bc17189a313ca2ae45328d8115da0b34659837d12ba258c89f886310921efc06a80cf0c661e9c40d83e1061207a264bc65f192d0b8e32f879505c6325e5388f792cb50b8e3ca88550ada197c8f882e292f30b341d7903a85c70c0c9908b0d2866531c873828315f24f2469893650be60b8a46cc8d90f2e2154028898511b2047c29785330a624c844bc8a6314d229bc3ca8a5f0b4e27245028a5914e231ec3b3876317460d9436a8d5b14cd31ee1d7895712c62f3c3df8bff18661df41ef81930bb61c3c7c8497990aa01444c2852f0a6614c4990897914ee29ec5438a810b4e439c3ca842114fe0e847b186851ab62e34ac3821103460d8a4bcc52f192e25e455e8aff274a17aa4bcc77710aa01444c2811f0a6614c499083af18f651446738c0b06ca356c4bc84569ab71a145c69569042240046d54ce7842e088c57b8685171931ee1d782cd0a8e0df4873916f22ba302c63d8c330efa221410b803b0dfa31c442b886313fe40dc17683bd1d9a033c55d4c978a5e14c464b8795158a2b8c58685a706fa439c6598af912ba1a145c688572e39325e3ca8b00930b15b4299832d1c89236602888550a5e14c45328ae711b20cb453e82cd130a3604576837d21ce32cc572895d0d0a215c71c8b8c930b215402888d9065a29f453285330a624c844c286851fae2e343c882172ad208445778dab06be302c845900f06ca0d6c549498594fa31cc5728223130a339c605c2cd075e31324c2d32106ca0d9c549879115de3da45748979a52238ec14181d5226e23ee4c6935c91b3299442a856d0a664c849f78fe7021a043c2ae8c7315ca29f411182cd21ce2bb43c88aef1ed20ebc5748d8d189a4da454983651d4e232614183d690ab073c53281cf03e614bc2988a4b15722b5c55380d30d762bb40098ae52abe373c42a8b8d042e3aac41a8c7117b224bc2a08c970e7921560f989848d7749d48cb45039c8e1622150c36325d20d6a0e7c56503e614bc29985312642073c2ac89df0be617bc150879724c61d7428187328543073c2f785f303e61aec347898505411aee0e785ef0be600544ef85590a6614c499089e329de4dac3928e1f10a90a860f9801513be174429785330a624c84347873305c60a84281c3312b565442171c52f0a664c84a8b936b280e4ba471d42a18e6609f415082150d764f7472742a18e66085cab4832328661054b458c0b12d625a44318c0d10e20a841b2836102a616242d3958485431054a19918328ae236455e41cf8aca07cc29785330a62) (q (ReplayFast.packedGroup 6 0x14fc2d284129dd32a1c5d4886d17b228d44fc89b70ba2175c39e86fd0e16390438c8b1707422a74330854f2a0e1fec00481650156402c2d2853e8cc310cc330911d05b60b743d34b7195a62bfc3a5894502022ea4599894d121e24c451a89f9136e37bc39e870b0fba1f1c7748b711a56199c5074b7182022ea42a48b710c6659f2774caff0e962514080894d182e047c5698a35136e32dc2a5804b2bba09926f7c5d701f6153269bcae315122b142d38d369ad35b6c4ae4c018baa29ea5bdcbcf25a125e6ba98ac28c9f1dec7519458807f24dc3728537007e023475686c10c9e2bfc57094a928a21cf44958bcf167a1df456983a11dd24c82327c9370a6e0234360864f14c63de452f8a2b241d193e49b864f0a6e1b94360897924aa1a2c5bd8c0115b63aec527920f18c3034c4ae8de910ae150c1fe8659042e4822600c6c121c52dee49b86c116f525e649b86c112f22dee8718abc92f3014449b864f0dca14dc01f8ead0d821e745bd8979241e25744b990e3149e0cb42b981f11abe053c6b48acc96f71b0429b893701a64aa44bcd0e315b524de3728537007e023475681870d822b145718b0d0b4e29c4586876312c61efc4af8931160228e44fe874306fa46ec21084f10e1637549c383e0916714dc57186e50d82495452b8b0d158a169c3b1837d23111db689a8ada8d672b84543949514aa44a4569464f8dca14dc01f808d0d8204c609892470c9e29c45718c611589193e923864f14f629646308a768c9f193c7bc87071d7617aa327cc7f1d7625e464b41318262166e2cd8b0c826314d409890e3277514d629a8a5888f302ac7b2413193fa26ec51c8b0114e22b8c5448ac50b4e0b3495383ad23760eac94480cf0e123cb206fca8112a62a5a01fc03f206e1b9429b8795011a1b04098403fa06e00fc32792a3007e037c81b8795011a14dc37286c10d1636043ab9099126e5d9a01fc0df206e1e5404685370dca1b0423c803f0cb2105c94c86b31b022bb401489e514ca28845738a7d159232cc16684212376257494483ad07561c2443195bc8d6736045328aed1a6e29f229cc53d1e3e097a01fc5370dd23ab432982311b1e00fc3938445171249cc240403f8036007cb28803f277e300223cc08d0a6e07cc1718d8e83e742a41fa8f0881bf023406f84790ada07ca23cc0df116504c66c0928528ea14e486a40df8ad215d434590370dca14dc3ca8d81011a3ab43608ac901be363c78483fd08f211b420b808b02e604c41b186b10f1e17447d641318d820e843c4878b02621454359836106ca2ae429e88c51bd22ccc4ae876d2929037e6c0928b16f637bc06f96b8a06f14dc0469037215e1a2c2b48d8f1e12105c04580c10eb2478a857c08d11b222ce3ca808d0a6e1b943608d8114ca2bb445987630dfa257421089730742445cb4450378dca14dc3ca808d0d8240dc196909995da360456b8a6515721d8c1be86bb20e7258c06287bf1feb543c7fa503b818a03a40a650378f2a1b9429b8d81011a1b04576893794ca24dc4ae8de92cba2ae27f9c3c51c113b6e6388264994732dc5524c0182de501a459d1bb14c9046e060811a8e5f5454a7f854d196e03cc52140df96f63604576876323a6257454b8a4118e2218c12182650622048c29f408d811a14dc75686e70dca1b0406f88b3009a1cbc8ed87951db6328c3458f232642171c6c08c0101160fd485b875905fa03145768ddf2aa13eb65768a7d14963e5689e87629e4708b4a998e0927ba0962651c72f011a1b9c8ed8edb0f2a14dc37286c11e4638ec3c793210ba236045768aa715ce2b246518cb69e471b9c046872f0f2a14a48ed8edb01be14dc75686e51a620f241e3878b2a6600542e38c0101160fe41fd85149db71ca439386b1007e0f241ad472f81be14dc37286c11db636043978aec9dcb08b410a4edb8f2a02325bdcd81118a37a4599895d15ce1d8cb9148b381be023429b8ead0dce1b94360879520b650641b28d8128761cbe3b1853992ba218c6d740df811a1ba4373832b2b925c6492191e301824afc045905b07f6037c1e58b7b29ed037e142803f0e4e1afa046cead0dce02348ed905b0a720cacae482fd01be4afa29cc08d0dce416c02691db05c214dc3748ead0dca1b0462093210a723b941d08fad06ba0a04397816f116651ec329864f1e464e2478e8edb1e9b17549824f3f8eb2189a76dcedb0e0e392cada4f238ade148c2454ee59dca2c345808a89158a2b8c52b8ad501e6090c2d383131fe61d8a772cedb0e0e270276dcaff15022af49d2953d0f8130ee0cf81ed187514e604686e723b63104990905b0a6e14e2620c283045a38ec9ee83d6811b1b9429b8ead0dce1b0404695c923ae0234a0e879d2826310476acb0d15a62bfc570852d15613106046879d28261d742b9941d042e5c6462092bf23c6037c07482fd06ca1d944ae8c7112e63b5476d8a571d562aca76dd1d521c22b3276cceab14ad3b565718a49152220e45524c419ec6531cb188c410b4e3b549d2408d86563d8ca638d4318823aec04685a71da90236abe808c9dab2a443838bb69d774e9455e4c418ec631fc4b187bf0e0e310454b4eb9961a2a745438ad3289629526a1caff2e46350cae546a7953e2b1452b8a7101a648f229bc6e500d600bc3ce41719c960eda046ca8d158a533453b8abd05aa) (ReplayFast.packedGroup 6 0x4672351ca9300422a4454691af0d4638541b2918322a9385670a91af06562a2c546802115222cec54b8d0505fa085c11680c523c646c45208795021e2a7c2968a8ea36355c475546a38d46255c5e7895d18e238541958a8b00422a4454b870725a21df454783a118363f649138d9f148146be70a8a8d00422a4454b8a5b2a522a742e78cb312ba255c4b18de9179e1efc6608a4100a21e5454f83e125a207846af8a8e9c2b2a4c8d78a73152e090c545811f00422a44546898f141a27443ca8797153e3d8c54e8707139631ec5958e1505b20b5c04285e30f9a10a43d151af952e29cc5458a8d00422a4459d898f141a274452091af0092090c132883510662f646068b9528622a64aaf8a9d0b4e460c1bf90c90c6a0b5c44651af94e629045458a97217a2a3a5d8c04917623aaa59dca932bae2cea8ced5291539465eab18596a3271d143328310a2eb1b641108f50a2e315a40268689089247e424351558f2e2a728a1c5890b0a45ac0b3807f093544f62f9810d187d44d60688cb4a2531d3c4a38c0d0b5e57845ee5117a1de385c5a5508f8db20de4112908e9c2f0ecc70b50ef8e1e578a871c2130d71435616980cf05dd10167b786470c8a08742024ffd8d521aac38287031ff9434e2ea9292a18730f42c08762a177116c29e4b3f804e2cfa3edcf430fb52d6e0688b5a99d70c0c67550b38e8a430a397c5470e5d42be3149398a0f301acb31503183ae45d2747d6212e99237e3908e8e830714bc869418182ee237a0b9c7210d6d022e0b9808a82db05b4045417782ee022a089c1130115037606e808a82fb05f404540c38186022a05ec0bd011502ee05d808a8183030404540a98152022a00ec01d0301006e00d81829e1f006c0c041178036045a08cc01b02313b5e5278eab1555267655e8a8d201a0cea2e3cbf9156114ce7558ab085432914524918314a907d68aa918281cf14cc990853105420c8c19095352ad24ff49c580e71ebe061402890310f2a47b20c2c4450ad61582073d32105420c8c109832127fa171c4a583cd0a6601ac1e28185049e3b5c0738f0f03ea26740a3814b0ad60142787c5330a6255a49908e93206126765748aeb206e1d3c318940b1289252e75693648b8f0a8419083cd0a6601ac1e2818506464c84a9a938b27fa14c4ab48213049e08dc83c82fb1dae40c474984450ac215ac072899d0b8e1d7c4a590371e1e1d3cad7894ca0f30a84191932106424ff41d085330a6255a41b281ab05fe46ac76b8f0f20634c5c5c64f0f9d262baa76bcd6111b126868d88950929719849b242a1a64214cc035811505420f14922821325d6393a150c2a10aae4c840879251129618f44d08a4114b62a340698cb5151a01ac54885a7153a1e4c54949a1822a14cc0358185021e277c074932103f614c44d0878f063e533c37e93470e4e08dc76b8a6914d63096612874a9daf01ac7879037059e1d3498f8947129e27c456e8abf135e1f8c81880d31a7a53d462185a51dad3c3e51e8a4f263229424d0c3a11342291451e836714961e4c9468cc714a926864d08f0f14ca01ac531879314de173c77b49a194be0d9c8d542a18aae4c84087925112960454298853314a62b0453682a120f22a6a150c06b06060f144d082a0a0f301ac56f90792cfe2c224a5c94b11b142669fd83d5058a545a81bca6915fa2af45279193293e2a5a301c5610c061804a8b500b8a2e3c7e0f086269dd32c34a54859b0ef91986372803f161214dc5708ac30d821d2c4a689310cc21fec3a149679dd252a2330c6e5007e2c2457f874b129a24c433086c11e3e1cf44b383a11dd34b3c72049678dca00fc57f894d12621b043a185170e7a1c2438586fd12a21efc4a28b331d5a19847748a3513f226dc0c383df07b2402c543903714de0de44b38cdaa06f1bf433086e5007e51cc7919320a0171b9475683df03c21e842f886270e322a747ee8a6f29363eb611693209e5b54cc9904ee98dca2c24360874b129a24c47748f1fa9521cf2774c6e5259a1b945848ac30e96253449886c126263ba42f88aec9dd31b94584853715c22ac45b8874b0d821e3c3d085671cce1b9452a83a112a21efc91d86e50e121c2c52a83a112a21efc4a68c17146a27e44db8ead030e2c5c3e78ce51d552dc62d2840917b9283e7ab82cd0fc63b5a3fdc5a5098e2f72330c6e515a600fc3fd8a550a6e2b8457f86c111ee25344a28931166604043308a871a4a03cc2eb854f14aa03cc51a89b7141e199c39e46618dca2bfc29b8ae1007e2c2456988f7128a2f3c9688b0d129a24c451a89f9136e1b045d48b710a9a153c2e885d70e7a1bf43858719162e198454e4b718dca2b4c3fd8a5501da03c401f8b090a6e2b8457f8ba91d5a23dc4a887bf128a2f3c4a6890f1262251c0c386c116e20e8497983c5153a2f6451a89f9136e2b0c39e870b162e56dc330805f0b4a541c7b84b718dca00fc584874b0dca2b4c3fd8a5501e214dc5708aff0d82251c4a6894510e224c45e792d1161a1cf457f8ba9146a27e43858e410f6a17444618cb70e86147425f84c90b09225e04a80910c0e17023fdc6e50a6e2b8401f8b090d82047c5698aff146a27e431e8ac30e96251c4a6894512a22f64498890f179e04043df8ba925a22c345b88ee90a9a32dc2a584330e7a1c2c903854d162e1fec44b8f930046))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c4804f9185c6492c34780630f2e1e545c18f9121232c3457c940915113e46171924b065e01445c180630f2e15943ca8f9115ee29fc75a91d3110a275c43192a89f233d8c08f854721220db481e836b13f228d422b92a910c622144b583df18660edc8dc8f90a5530b5487c8eef046e03a474d814f0c2e07bc2b086732a2d42461ec8885110622044318c0d10da2f3cb4c89f9146a2a1c16a8eef1c420ef45908c3321214a8e0d090cea53347c457d528d80c6531c6c68c9794d2325c52c47158e161c52943ca7b0b4e29da942c2c5295d49e64ba8f5f017a4d448f052738d8a4662931caff0ebe2bec75d8d82a17f556c55f4ef98c363be404a8091049a42fc4f183f11e113be677c861aa193169c864525f9492034c55b4ec79d8e154a92bc03314be483c5314e1180c61ddca2894630daa384488052479bba37a43228541019243aa708c06312c61efc2e78e10a4771cf46b7cd6f1679439655490e514b9486e06080bd0299481e1d993f8a3f3180496251c9849e4c828cecd13264145561e18180a2832f4459e5117a01e018a67cc2d719f1021e2ef8086a19f433c0e98f0ea19f02fc0e9801ca0cb29dc9078a7a9f132afc9078adc9e9f1f3450982250c95307e60f871b1e9d3cc62688f309d171d2c607806494770b341de4a278e362f0a351c5db1475163e1be918281ef14fc29e8f81219d018e5499529153a03dc2c7927f0ec6257442b86a3144e29cc0318c6114821a24546856f18ea296c943920898c30cb44ad458faa52163c7c449d181a61aea2c7c7770f3a2a740318a2714e6495452086a30d122a3407b856f18ea296c6308ba280c7289c53980f70d462a2c0318b8314822a4c2b2858f0d0a1e5c63a8a9d11aa257c5d1458f95162a54546840d15263a2c07b890122a9018e5498a8d1516289c53980f70d461e5c54e8de3152a1a14b8b8a412bae2a7c5478a8d151603dc3518de3152a1a148ff8e171b26263c50689d111aa232c4af858f00c6445c3b14e8b9d163e26aeb8a9e9d171d145138a7301ee1a8c7458a950d0a3e2454991411522419454787970aca14c454e8c750b9e2e3452d821718d545067c48e8b152a1a8c3428a27030629ca832c6a31d162a543428f8915162a345138a7315265c5c52080f7131e274483285d51532535454e91ff0ef61bf477384250a96235446b50658baa18dc31c87010a0a1e044b5896901e203b46f488710f5e14fc2c4880f01a2059a7c4ca931d162a545138a7324aa290435186850e8a2a3407b856f0f2e31d454e8a5b0b9e4502745ca2714e61a8c5498e8b0d1215bc3cb8c75153a439c52d4e8b95262a34545840d0c7a03dc29e8de912ba5a4c8aa4a27952645543518a27151a1a245458685152a03dc6f14a27944e0c0c07b86a32a522a7474595d7153e3d8c7c4906508923edc33f86fd264231fc36093b6a0cb54a45138a9d1d163e24aeb86a3153e0c0c7b18a41151a03dc4c78a0d13a22a2c8ff8bff0a5e2a442ed858e9f132a3407b86a3152a45c48324e8b95261e545468a2714822a3ca4c83032a522a7407b898f141a274454f8f631d1646448ff8a94944f3e2452d832f144e1d727c4d19d1f120b341708a8d01ee173c3b38c6b12ba085c6f48fff0cb1289e2b98a928b1f163c41a8833182e30345e788870ec643bc61992f919ee289a2c7c0490d0a3aac1328217046e195c2c78daaa3630eb491d51af86560c7c5cf81d9256d45be195824f22dd03de07b8a8ca2df0c7c5cf911b83b204627c4d0e715293b868b791c69677083c11840f78d462a4c59d80f70d122f942b7879718ea1e5454e8a731ec62a7c2d38a910a5e2a3ca4c8e8b12d6218c4b98ee11f113a2e53986a3131e28344e88e1721de59548898b170dfa330c36f4da5a9424c8207bc0f715261e5c54e85a70a5e2a4207bca8b151e1a8c5498b3b01ee1a14a1794a11482012446a88cb1b4a1504062911b1d56099410b8237171a3a2c32c511b8d461a14a178a4111aa257c4438049131e28344e8883b18e22eb44978f3508ca146428d84251dce46f437e832b05fa1e5c3ca83650e7a2a7454f83d9222f1b74b034da58d462cec5498685285e290446a896d100601244c78a0d13a20ff429d86590caa04ac10b86c101d203cc0788eab14e631c460d892f0f2e1e541d0873d153a2a7c889870f174f1b7c58b48d58092305c6d28ba681ef2a3c549898f141a274454a840d0f2e1e5454e8a9f0b6216bc93f8d93222e2d9449891750c8a1cf43e787cd0e1e2c5c87585df1c2e03dc46a4fc784ca3f1c232511792be25b437091169c2b03b40648df58a82495c0954b3b8d462cec3428a951526296c873915496772a4c3cb8a9d0b4e2a440358a9f0a5e2a3c2d78a5b131e28344e88b3b2e2e29046fa895d12d645141c19607185317746144df594b637a442b8cd524120ff410b8659250d2cee2d38a9100d62a7c52d86a314e63d8c70182370cfa1bf450b46a3951a00845488e1515262cec351868b152e15bc3ca8a9f0e0e37d463a8a731ec64724b2a4df58f2a2a7c54b87071bea2904546898f141a296c0698797153a173c659875b144644fc4ae896323760ec43a28d3f0f7e33dc59586db210219a26fac6a3167637d499b8a5a9beb1a8c59d925514e61a2c0108a9705c237d488d8a99007e4fd2351c02115222a343518e158b4e) (ReplayFast.packedGroup 6 0x3604ab34dcf8a361d0a4ffc95d12e629f452580f30a9a446466147ad9b9e1e4437e815b262a373c0358d8115da2ba45538ab90d8a360c6f0895d12be0ff46398c7112621d0c32c867d08c2085c3d6494ba62a056c37e894b13fd41864f88aee93ff19ec2aa875c92974c540ad86fd2182252c03587951b024c8433e8fe1041e27fc51790611bd2257497a494b82b64c5437e8c5102b64c5437e894b13fe19f479cc20f2641252e4f8894b21823ce452b8ab3161a28e44dd89fd0e061c147a488c721964daa5d7cbaf04c943063cb87911b9d3ce619786fd262a3f84171494b93e2252c5834423a64219ec33e844f084534863e99307101e059c2c54b558f2a3ce24f8ce8d13e21c045aa8b0529721ddc69090c124923f9c8738f48a4931c045aa8b0513e2348486082e12a3a00cc77185a7065a50ac21050c18eee056c9248f769a4327c43bb85731b9d27c60ad94b90e022ba48608e8d0eee49bc5aa8b05145a26bc4f8870d0e1e197c9b9830318ea15bc2b291c5159e01249cc8083271620c41d087791e02306c41980e91a414e6670b8b9d23ed4e2e0418b1710621b7c6388f00a6e71c043bb926f1d1a2d545828a2d135e27c4386870f150650ac91e886326e6220c4408c0d179e02142f1945d271632bcbab538b8bb603bc56e8eef19cd4dcea5c870115061c3c38689f1135e28b45aa8b050eee49bc746942b247a218c8238de90dfa46c475a8cf70ff2018cbab80330db616bc77187c1219217545568acf1f6e45c291ec8850dbe46c458b50c19d1a1c043bb926f16aa2c14386870f1eee4dcc2d38add0066018cb0b82cf01a632c491e8c49110643029b9c7771eee3a343bb926f0e022d546ea8b04a69b258c63888630f7e0994189812507bd31166228264a48f0ecc0f29378a1831b6c36e83e119ee0794bab4f6b884a39a2771c70115b92f6e47f8bd917b619225aac77716a92df65748ae514fa4304532415b96fa1e440ad4dfd81e207225bec15b16ab1e5c6e7415b82b601ac5be8701262a1a140ad806b1e9228bc9a68b05155a2c1c387870d15d23a34019840d00c62d54528888b159e3dac2d785b11bfa4a542df85df04425d5a5aac03300c62ab40358b07145a26bc4f895d9081a378c2d785b116aa25746ee924722ea1f325aac8eb20321f649238ee30bbe4f020add3150d0a4d349b9879502b6556498a868526e61e547a4934d02b61c045718b550f2a2acc4ae8ddd19962b12670cce114ad2d563ca8b551f13169c562415b8f2a3d245178b0515ba2c1c386870f02b63e227d9c1e51f65056e3ca8b07155a25744af89571bba24c45e788510e86146c9c586450c9608840ad85ad0d465d5a0adc62d145a26bc4f886a32eae1ed458b88b71ede126c0ad858aa7172ab42068abea6e74dcc5745387a1ce29929b9d3150d0a4d345768ae50c5636046398900a6d70124315890116aa102c206895d12c6377440087bf243233dc11087b30f9e1fcc58b81e501b54c965a28b00a62b4c54a5c9324a62b4c545a2535195561bfc556534d8d1252e49a69315160d4d3634494b90dfe4c9658093158f2a276a982caff0dfe2c125becb4516021a147a4868916fa432e5598b0d160e2b1466585a716ca2b8c4af80332a311e965838f490c562d1458090cb0f4a0cac8b78c8096fb2d1458086850d1208145be52eba9522bfa974ca831aba2a02972c0c525994b3e42b8e8ea59b0d9449c52bf880e192282ac70123d11c5e35187d90e2e4152761d3070b1616140b385d91d854ab63af81dca407174c2eb87dc9a834b446a08c56a2f71ddc8e385d51ec658eca354f918e1a17646234f398d0a50d2791c6d90c8d3ade03986ef16ad048609083de9d531e4c5324dd1abca298a6afd00f19cf00cc0314c978b4e378a63dc8d512d927063bb8c969213401c32f837d05c22afc56e8a2d13e224248c1842112be255c4b18cc712622f3c3df8b0307c206e44e08b452a8a1cf43a090ef0eb6175483186db159e1f6445e851d08b20b8a4e0cabf12120df46638b0312971e5457449098b4e401c56e48c7961a439c57c488b85c615943cb832f0f2a231ca1796f300a200844458909298e350c3dc803f0a624c8411682fb28363fc2484c32f021e306c92093fb22f5222ea17802124961e5c19787951212043c60d83c32482357ca5391e307423c3c10981e106c20d944458b0d15fe5bd4582488baa8a222cad949098042242420ac7b908292426990822d05063c8c754894b0e6d1ee6a1994b911923aec48485a727ce29dcabe8abf075e1ee436285811f85242653d8add2a4224246e848c991922a0454194a324064662464c3af297256cc63f896b0d8a218c69f8d8915f5231e17187970f2a3e4401992ad170623245ef88c7158a081479c8ae291932e0c92585650f2a23ec39287230ce6339c00a48c7a55a2e0c17185650f2a3e44019811f1d6e1b544638a77156e28544ec83af2e5e31ec47d87650e4a0d944649320918f1b543ca8033118e169c78e8a0b15ba23ec37e89c0918f1b5401987950ec625744af8ddd12624afc53a88c70e7a4b1637e88faa57f1d8c4ab8bcf0f2a0ebc63f8d0b0dfa23ec56e8a2d13e231ea47dd321050623ec7044eb780660cbc08f8795144a27a453f8abb15b2169c63d876323061b044eb836500da0bec75b83d6a55b0b8c347924aa553)) (q (ReplayFast.packedGroup 6 0x1ae45718d270dfa2a2499c88bb04860eb4353866e83eb0dd457c8797161a29c41be81551566295c0fa8b570cb60a8c14d82171d5620d460b8b69110e018c65c83d883eb295c3cb8b0d14e20df442d8ac50066034c0fa8ae290b70ff43cb8b0d14e20df408890b115891a9e1be890b1226303443487bf196642cc1f085ad0b7320740f4410394ae2b545598ac5161a2c04010842f15c6169c6ea8a710656494491f91e3042e03a475581030a9d04c65628b0d00422b8c2d38ab315aa2c042178a89147226ec4fe8131065e16e4353886117b230348d28d768d4f1d1412190b316be0eb41d587dd24061c2467a45b999e62ddc485413195122b14586802115c6169c5808ad5147226ec4fe8a7102624a9c65986db0dba03544ae87d110c642cc4a5437593fe055455986d50c7a28e44dd89fd10b6018c562820511662b546f185b10b4e16bc57180210b72295c3538049118e2a2416a8df11c2a18b431787a300d21f341ba85be918f0cac8b792788b7318f43af81550daa216c32e820500c6231c848836d2ba229c42df86fd042e34142dc948691670554445856502aa0814031875f1566295c353804921224404ae88c7512ba1bf43478c7111523f1a42dc15515662b140198c9715c505564598af90f2e2c3436a8459137605545b288ff12be24b49c18c6282ab216c58088b30f2e231c53889fd137628e422c8af9161a197434a81550daa18a42b78c311f46191410b83fd20ba1d941b282fb0eae0cbc8e78915216d417658686d5160228e44dd89fd12be258c49887bf0e7a1d0c9c1870b098e147445e88bf0fb21f3c0f1838107c1055636a862900c60db488095d11ae625744af89570e123774498886b18623e8c32287430436131c28e88bd117e20fc3ec87cf04e20e9c0aa834c91671a2c42d8b010ade1e5c586865d126e195432b83fd00422b1410b8ae30b4e22cc54482430a7134de852883491671a2c63a925514e2295c1be91891965216e42d88b30f2e231a459caf90ade1a243cb8b0d0daa29c45f2917118ea295c8488063006622ca68ec3650716236ea6e926091672b8c5448ad501e62c345628d8f0b4e46dc92e84251a39216e32e856f0d121e5c586885b14e231d454488b30d821b9c8e9806323b6310467086b106b244ea459cac515124cdc52b868911a2195c1fe822d237a10942248ad501e6153c46988db17b221a429e8cfb0b4e448242dc65d0d121e5c5868d3724aa22cc52b88d10cae0ff456282172412216c5f48cd49a6f1a243cb8b0d06fa2a2469b82cd00c63d8c8e9905d189934de32e856f0d121e5c5868a8905c2231c7f38331158a00cc5718d370b4e085c95386570cb203149e48ead082e46f40f8847101820522830c6b90d7a143425a504f918614723adc5a70baa1d6a6b7cd6f0e813b0e33f8213236d33861ad900107ae0b0433e4bf386b60f0c1e08014944758d400a47b999c2288c8278ce1144619740ad92550f72528c8308a7a8f7319740ad92550aea1a2c3dc8be51fce2d0c76186c517e64186019929b00c52fce3628bf326dd1ee601087b8a09f2b84010803317ca5142670cac319c21972761ca832856285c5354bf3875e2fcca404ce182b6495453b8abf0d8a0ebc94d877d00c625a46068b1d266e495a511c65d14464cdc67086c50b4e360c4ab8bcf1d8649544644ec38cba056c2bf92550aea1a2c7f38b4326de17ac6c34ce1a66e1974511815b0afe495434584592e0626dc4fc8a3514de0b342cd877d1d2225ac4b48971046e215c4318f47109230344388f130f7e45cc7a08cdb0c72498c5fe917915a60aac8b380f91b1a1e8c8278ec29447056c92a8b050b4e50ac511837d266e29aa59cc13716712d0e22491bf1cba04ec1a781849673047c32e815b134627945539255278a29f457382cd075e3a443be8bfd047625ac4b88ebf1592215c7a387bf138a3d041ef965f01f22ce24a5d68315111976577815b160e19744af89310f2e548458647a5a8261e7232ec65d158903c607880ed1631197657789ff160e1b143af865c82b727c42878795160e2e8c3af86c5158a056c32ecb4324b9056e4b187bf12ba25cc287879513e22b144a586fd02b64c5458387050e062e8c32e87a514e22b5475a806300662b8c2d3867b0cfa109411b906115f250bc670506192be24c44ae8c710d8a1e546f1862b12022acc3a1826507fa15bc28b804709151e963ca8ad5147226ec4fe9481059a25744319167162e212431b86390cfa1e9c11b97148cbb143c3ca89f115122e8c3af8b0712964c540ad865d14e25c5c63a8a570ade2b1455987a511aa257c6c18b43aa32169c879465d8f2a2a243af948106fa25744af8b4308b2231cb20865d14ad2d0e3ca8ab316865c5c46a8a56974727c4287879513ff1e5c58647ad91aa2192287c50f12962b22287d0c10f5a252c98a86fd0a1e418403589ff17ca29945748a7d21ce1b148e98ae500c64aac2c88d8f04a527fe287906100d627fa2c8c0950122181c6a7450fa1821d7c0ee90c10ebe1e74860875f0f5a4c540ad86fd18c2013428783c507960f3400a930f088e28bcb39938d0f16257c2c885148a1f4c543d686fd02b643043c78c610dfa19ec33e929718fa143c1278c1b257249d45d192cf12b943068608aeca1972a8c5698ab51bc62b2a4ffc6fd02b64c543c88aed13fe) (ReplayFast.packedGroup 6 0x2b4ca5d8a54868f1104345865d005e005c4f88459069e1ee430e877d12d225b460689310d4e2b1c4cf8add0bba1b141a346a78baa169c6c18ace8c3b3d3478e434f802e00bc22081050d161974a35896b12e625a4606834f071225b449889f12a410e2656e85a7157d0d3e3b194a31b06544a00bc441002e1e7217bc5371a6a023a00bc68b088219741a78105009a00bc2b783891ec60bdc116865725021b0400b8e9f0126187433f8ee71166484c2b082370dfa03a46758a87207a461c832461d8d1608b432b80170892363a17bc68b088219741c48f6300c60414026856f0d4e0d3ca09802f011e46f42218449088e4aec45d82f706021874117815300ea05b400a872506b236ac35c82370d822e644668ae1150e0b5491548cd92b2300494a42f785ee511475686568c3b0134353861c917700bc1b282f523fa196432b846b0d823ab40d48f3f0ba2286c75c461d860208bcab18075236a187431281b087131a2c082804d0ade1a9c220865d069e00bc01991db188246f49908425088602f406183888d4f149420d848a8713476c1c48ce12c6a0d7403a8253074230ec95581b10dfa1ac42d188d107fa1df44b589731bd21a9c29e87b99d022ad2353c53d156a29147578a768cbb4e8c63a434f807e1a2c32b8655045e08b432e841b00ea105c4c6834f23b6022c1ae434f820a110401f868b0cae1954117822d0cba0084026802f00c60d3c6a186b90dfa14442838e89091215bc93a465d804226c49cd434f80c600bc1348f67257a42146a1836d1f72571c6a94105a66e11043dc868b0cba1e740828523069e1e3422387230a29041632e925508821a9c3dc868b020a36ac783802f1176018ca28928b1ec636341b6957f14b122ee0198d8f1362453412941058cba1a2c92a84410f721a9c3ce88b3088615d437e8725002a07bc45d8033020922ee017847180c622e4a2841059b1e02f4784810508e20522459d1bd0cfe3b9c4f193b72d46363a353c7b90d161e747f08449227a1c8c9ba465d88821ee4293c68b007e0084243c6570caa250c20d841720c11106345802f0882149c3cb865d0e661a9c24392551176270445d925508b222cc59c9299150522ee6b0868b168522ce52f8a77075e0b348f88bfd1579121e6b085690d161ccc4f88797009a3534198804d08b228844f28ae915ae2ae45b78ae7090e147e497896b23321d0483190ef0e2e132c81f44878c6237a469f8669084a23e42b08489090e5d3c18c85170a3e0ff43a0930b0a8624b42d18917253a1dd2434d05306f2087c497885705e5216e4b5896d1a7e24c49cf905316951a9e017868b0882149c39989f10f2e18f422c8ebf10b61a9c51089a313ca2b5c55c8a4b159229945b78b3d0f0216942d4896b01da37a442b89731c8e233466a485b8a4e1e5c34584410e6611645748ab916722992399d4830dca250c32a93f30d791a9e56b8ab914962b245328b3d16b2330232ec4412959149e22087971abd110634580e30882247409b44418d164ed4a028395088234140718659082e0c04a2286570d8200bc30d89f100c64cdc02687971b1e3534573965512d625b4431893123325b42220c68b276a50140389337009a08b435387970a4e110463a832b2486478c2b492b688831e5c34580e3266e013432e856908824b72353c68b276a08b4a028395266e511449c822d01c61e5c990865d9d7e4ee230dd4830dca558c32a89b10836105c04a89a520c100be0178aee86eb1a147eb42a387fa3c1c30d41f587fa3eba0aad4b716ad04c61b9913e8207460c9729180805f0554559837515f21e5c58681310aca15cc3ac8755158a295c08188d5119607d401792510caa0ff429e85a7011e2b8a0faca710c3633541fe8f06826319741ba8af90f2e2c340aa8131003e07d453882a30d8224dc3738685083a3c1c8dd86fd1b550a8e0fa8131003e19741ba8af90f2e055415180330506477c35c906128b6143474e932d2b261cda151c65d06ea2be40aa82a30d0a437c99642a383ea04443cb8063158a2c34538837d026207ec0aa8a39137627f4580802115c6169c8c18733084244fc008895d11160e941d380cf01aa087c6f4897315aa2ea47b841f5826219741ba8af90f2e0554017822d0cae1d5c17d865b003e3fc4a2d91df283504c60478ae306ea2be43cb81f5161a055456285a705461a143ab81312642040e081938882632c043cb8b0d02aa2acc445813115aa10bc8f180e90a9e234c5ec8c0d234a4b343b342a3958a00bc1ba8af90f2e05545598c750caa195c1fe82170546222ca178130854734dc76c402f8cba0dd457c8797161a055455986c1126e00bc342942f15c6295c56285a711aa48020fac65d06ea2be43cb8b0d02aa29c41be81f50d8224dc34290a91e1238b41f88cec83eb0dd457c8797161a07d415186a710b63e24879485b86ea2be43cb8a7103ea0a8c353815511162c34028885b08420e846f2485b86fa108465983a112c61efc1f081e102a205243ab832d275255ac32b46a7961a29c41be81110d4e195c2cb875715c63e246599073227d1a9e10b8651189a5c5c7b142a382aa0dd457c81f511162b5408f865d0f2e2c34538837d15663c249968b570cb61d5c58082a30536085c21786a700c604449468b69189a20d41d0960304bd1a9e0378b0114e22c344dd89fd20f2))) (q (q (ReplayFast.packedGroup 6 0xa7c919437195c239a4569420d81b22fba0b4cbbd0ea1051e0a3814b0ae2014206cc58301b20dc44568029181a0dcc730886910da312416788eb101220fc4a582ed181a019491a886d059e033c4468169037e0832456c3731892376a106d5c1115a22ec1064583981a0dcc06c918306e3363456240d9831e21a44368c49181a0dcc16782e1067248d43b384d1126e2ed45cb82ed06e20a543d987d5101e1fcc4228e611296054c056895902d2460c06c89d9111a047c2c18ab50e9a3e347e8863319ba40da4acc07d074e4084ae0494b86e60b3c1a594db055e40822c1c3731892303449b90690ece0dc491a84d110d20b3c5da8b97052a1f54422886d0e9e22344a282030202542481785831f7e3e3249bcc0d06e6063c3b3806b2209247636a8aba92132aec2d38ad891f327d44d98b18919b1e5456b418f981a0dcc0c7802f0ece1e543af806b1b0122ee03e8168831f3034659886d075222b40c78b1d09a257041678fab10d231241b982ed004e02b43ea87cd108a20246ed8cb3031e0ea4a408fdd2042220403e870f179e05a42c18ca890d321a450a48b394721e545104869981a35ec2d38d8d231d1ef62d68cc68f4b44c42a1471da48240cc78246a786ca331a30ec06d0029165e6aa93208b271d2c5e287428aa718bc293c2db105d147e16890cd0a7912fe31587d50fa221143d583e7197a47a2238c10f2a710e669f68c9a854336645bc8eaa820b04143ce422ba24a5a5a082c105002e2f948b8804d0d1219742b7802f04561bf44f8867d054200cc04783d10236093499d8e9f0736167c2cc848b0c4a077a150c02f04561c3438789f10dfa041400b8be522e21a2432e8459054229542cd8a8715a64dec57042a1873219f411b84bf08e225ac4b4896d12e6303449882a10daa483c4cf8c62897f2b2c4cd8a1913ba291c5638a790daa0ebc907934d247911c633e8e17097e175423886d528d112fe4f08f1d14f6274c661899f143a2e9a238c5d50b4e45ec4fd905104a612341408c4a87332b0c50a8997156a2adc55d8a77212a0c161d791c68457041400b8be522e21a2432e802f02ae08ac182834f8ef618743be430592d625b44b98931202a0a868128a4d14fe3494565422b805e055c01980631ec659544b887bf1825055e52a859b150e2b4c3be80f312d61e044318ae119f6339a082c01708b200bc0108815020a08ac3bd896b12d225b469f8c0d10e224c415089b713f228d457b8ae115fe532c39e82ad0e821b5c36c84ed0a3a22f445f87d90f9e16a40ab8588854302142f182a1144a2b6457889a70b4e2cac3a0902b0b0908ae40a870125d61c1c9d28adb135628a44f68af10daa08ac15042adabda1c741d88dcc820b174400b8815005e008422c834f055a0c149d28adb135628a44f68af10bb6176436a82a112ba257c4ab8de91262214439e87430e1e1f6458b88bd0a3a103c25f810521ed0c1600b8815005e0084383830515b2169c1cc9329075e090c3be89cb12d61d1469f950a87333a24031802106564c846eb9017210a0e846b68c7f06ca245451742ad8ade005c0178aff2a8e0cac99082ad00c6375c026923f202e473484283a12b56115c2918445122a120c9b284e323b50ab61958af7005e0ce41d482ad08ae10942b0810f022a405c84c9084869f23cc812953d0baa0c1457042a1860a1b549d28762845741444ab88510b121b543b18957179e25746f4877b0efe483438681bf162e223c08284c1080e126a082c9010a8602b47b740178d16041400b822b1ac20cc415089e70a4d0d1e345803f090d0a86220822b002e04142b4804d0d16116401789f1069e00841508347136e27e451a8ae1158629545828aff01a621a42388d3f0732566c9cf85a90b4a10943e684890e2e145c6ce4471946a27e428f43999bd234fc2a18c8b2b350d1e1cc8471068e242455e447192122b6a1ccc90915f50d1e2d38d8312c61efc4ab8851179e257c498895d10ae1b141be89092a82293c4d589ed08423f7c9049069248e33dc39f83b1043e23b469042a194de297c53192b114d629a49078e29233108ae0828017009a1104345802f045627c41a3803307320a8452f8a6114c64ac45358505082b31e4907439995c22b4c582850512d637a44b991e729ce39a46c083fd084a470a150c39906fa105455f8ab70d8a0a84282441586fa10544ae8957179e5b6c59e8a48882b0df4a40918315b90e6655a8ac7148e0df46b49182868f00bc4f884708457005c08284410d160d1c01080330a6e0e642cb88d101ca023c4a1822b2ac6106c35c80750b3e164c39281b10f3a07b474f4347802e1104017834700c65144a468f8f1b1a298c2d390d2868f11041a38303020a005c345802f1b1e121c78486c1007e3ab41fe8417011602a40608fe91d3e06cc1e1836306ba1ac41b281a91dce077c21285d10aa610545378a6114c6169c5ae441585421dec90684148aa72b0c55a8da70ec9105620a876512ba25ccb6d8a01148e154c38695da882b2b4c52a87bd19a90a864b58969181a1d9415096db15850d1e2208017020a0cc43d24017820a0134220868b005e197400b89f1068e0084019834f00c63d8c6cc896b12e2218c3df8c131fd62a1a1a3c0170d16110432e8105009a0d1c20a834f8d1646fa1a3c02f002e27c434584410cba04141a38ae1150e) (ReplayFast.packedGroup 6 0x3b323d8c0370f61003601b800c8f5f00dc3d747a7806e1e9a3d5c0370f551e8e01b87a293f300dc0298b168fbb00dc02987dc8fb3014c01b87d88f6b00dc02987b48fa700dc02987d2810700dc02980828f67014c3d947d580a61f52030c05300c11f4602987d08f9f014c3e747cd80a61f324fac0531e2127b60298b1a93d310bc69945eb94c22b4c2f58a7893cb297455885eb14e90b7e01b82de93c72bd490c8b0293c315c4a4749d98646446c18f49d580a600dc2178e390ea12736a798a9a93931afc285934293733a6c8ee49b1a67e01d24acc053006e21b416a8b2113de0ed477790fd077a13f47668083016221144468e2106a20a3c7c24913914610e245dccb5158522ce7fc83bc8be70d241a8818d1f3500f62f785f3002900de01b8958807711247db86870e564d9c4b040398be230fc9999321022a4d8201bc039006e0404b194037906600ec01b82648073279445d89e9116627b401d8037007a1e543cb856513fa27e401c868913aa27642068baf08c900e645d89e9007600dc01c90e7139231d44d889cc917722cc4f686851176244c4f3832b11b1244e489852f13c227344dc89c91bd62184606858f13b126e645d88b313da473c4dc8b5513f926e601d8037007226c61d78c45062522ee45989ed11763f9a459c8b312b327d401d80372099244e4fc879713c924265a782832d3922ce459803b006e00f4383866f122620f413248bb8aca2792459c02f0f2a2792453c687089219fc79c865890fb0b5cb6e42c5a7f60f5416290028e231c44a3f83e91f851f2e1e4835b04f60d740b78075097a38ec0bb83e30952074c73d939300d62c8c35b86fd0f221e4c43b887d0b4613845738ab91c764c843a5894d182e251c5ec835b04f614f429f80c5114e45dc17e87cb263a0cd23e5c11f263a08cc31e8a0708b2104c44d87cb009622a69718264914f014c3a5894717b214f40158c8f128a04044a6890f263a2b2453e8ad714ca374c71f8a0f0c52193243ec16f2ca521de3c9879115d512a6141827b02ee05bc2548074904702440498bf307ad121e95d89b888d34234569409f813e2a1a233c34f163e24221a7d27b0ec5076e1a780332ca904be1fc8b8c813f496c53f409d80e63d9a04dc5af1d8901ee37f90a680f34c84107865680ef1b042c9405781d230fa02ac08b00e9014e04d807700f2015403d805300ae119c78b848714621c1c7329038813728e403b807900aa01ec029805708ce3c5c2438a31013e04bc51a809b140a278c10684690e9a08dc1218a0d145a253450483c512621d043a183270dfa1b0435c86b70e320a0428581da81370b842438a31025e28d403b807900aa01ec029805708ce3c5c04d809d013e1d344ac894d12a224c460b87bf0e860994aa083df0daa08f4121836d044e0efc43b8822825f1d7c03b807900aa01ec029805708ce3c5c04d887d114e099409788a8914f121c5d58a30825f28147ad8217090e28c404d809d0e9a22ec4a78365100a0c0417d80c5065204ba43ec487146201dc03c805500f6014c02b84671e2e027404f874f129a25444ac8931182e1efc11187410e8627fcaa083df0dfe0d9c37183bf10fa2482243c9b1090e281403b807900aa01ec029805708ce3c5c04d88a718e228843ca8a390e0e40e44958bcf0efa0e841d78a091a720992454c2431411229e03b807900aa01ec029805708ce3c5c04f88a6890f01dc03c805500f6014c02b84671e2e027c24388a7925e1d0438388b2890f01dc03c805500f6014c02b84671e2e121c4548a112c3a31c44ff8a09090e0b8446c4487914e28943458487042e280449a87bf06fa5502500c09f1afa1d0a243c8a7144a1a2c170807700f2015403d805300ae119c78b809f1eb631c449787430e821b040ad8707147201ac24348a780ee01e402a807b00a6015c2338f17013e088c36a88a7186127fe03b807900aa01ec029805708ce3c5c04d8d2e93bb0cac8ec48a791fe2e2a2a2c791002d11a604f86c50b2504be0978a0088cf119c23488a7146111a651089dd0f2a28e42338469146a1514aa095fb06ca0db41d083af141a282449c97172df20d724f1c09b209927765028469146a02741be854507c125663a68bb91eb5186ea4189590dca1954ab1861b28b525665988b4c926f1e4400b837488d324dc234454588ce026c442888718e224c42a2493788ce229e04d874d129a24c460b8545a0724614132446992b228c2233c5451462015402b807700f201ec02984692eaa119ca8f8c71126d119e2a28a3100aa015c03b807900f6014c23497550136027c233823704ca31c4497895920b228d2233c54514621a24508809b013e229c41d8c71175a24bc23384250d061bf481c48a78a8a28c402a805700ee01e403d805308d25d544538f5a926f24bc49b89b1946a25663cb8a20926f027c82c48a78d12085c453875705fd229e50888a720be103450a48a7818a229c5ec8f5d1429151602a805700ee01e403d805308d25d543a6894d182e547c7ad8217126e1514180494b822a4da249bc36511771d3461b9540915b190c2a045458a8a027c2c9486992621d0a2a2c0c50d82190c3a8894717b21b5450a8a351ca21512234c6850d0e2844518809b013e1d444a68931182e22ac7ad8469042e0ff437a865a8b071a0c9b4832286e74c841fc84510a12)) (q (ReplayFast.packedGroup 6 0x55243cb8ae111b70db460141718e1e05c2365c6cb14c637ac57080b721ce2b62365c6cb016e2b646f58ae1005e267c46d832f0656292453d8f1d156e35f448a8ac713a604149cc8c03174e2a941bf8381186643bc6458de29afb00bc46d832b016e3c746f58ae115b20d94601c6d5235925d61b2838b29ba38b246dc0b70d9637ac5708ad9142e0d941c58c0312ea0a0c46d4c03816e285c1b28deb018a2adc05b8ad915c2041436a8aa50eca1034aa1895c942f0bf417d91cd06c2208cb7c81a11e1e007406e46cb942e298c05b8ad915ba18ac6f586cb15c20ce4017899f02b63da439e9261125e24b41bf83811bba303448b95b124321d8c195821b2bd629ec8c684be942f2b7405b8ad91bd62b8401787011b2e23fc4969520921b1c344fc48038f223afa154c97318050236197808d0dd21b9c8b287211b56376472a40b7816e233401740b7855202da3b6cd8f13290aa66f587770f3a200c57086fd0e0e2b6c342942f0cfa5c5c531823714f63c7470140b79bd61ddc3ce8803121a34fc50b8adb0eda49541968aa511162b1c217866f046e36b46f58ae10eee1e7450b8adb121a34fc401876d24aa2a944458ac7180e2cac217866f048208dc3a295c5200a047c4cf877d12da25c449887bf0e821cf48ae83d907be064c265851914c60d9415487cd173e24e43d180e9018a02da50bc8031bd62b84342942f2e2e298c53d8f1d142d24366f58ae1125e25744b587410e7a3fb42658deb15c2267c3be88ed14622ada401cdeb15c2267c524880315b61c1c48690ef0efa1dec6be8c1718e2221c4978cf70e7a1d047f686db1c431f3c4c44d7d94921ddc4018017154a012456d87071bd624343be83a10eda2b847558265042e08dc842831f14c61d5c6be91ba921b1ddc6f58a4915ae200c3b68adb0e0e2b844cf896b12da25c46388d3f12621efc802873d0e823fb467b86db0f9a1f54414890d248e45741d887d9002e1464552490d8c7a298c113832b1d56504c552476d95b61c1c53d8f1d04861db4486877c900729246f58ae10eee267c3428ab7002e2a9402488d51006221c4af896d1eea178c7108a7b1e3a46c43fc8c331c4f43bc63c4e218eee37ac56b8ab715c21a145248017154a23544af85e30092200c7ba896d11ae267c71086c1163a1d94531837f18ea1f342b28ac71c2e458487787d89c431ddc6f58ab715c21a145248017154a23544af85e312da267c996865707fa085c755883b18e22eb44978fc51e6a109428c8ee70dfa1df47f68a309bf3056ca338d0a9bd71e5c56b4de78a16181a6f2c5f10f1d375e04a80910c0d0ae63828bb48417081c10582b898772e540808c3a9bab0254396931a9ba738ac32b4cbd997a3c026e6c53314a9369e030889a9b3b0db47dc4d8b97ee1e243c585149af71f5448f86e29af31c1c91d4d77a4d20c026b6c3a128fd35a61e292f118a9359611b8dfa9abf56dc4fc4d538e461afa49dc93b1595311655393f1149601246224d43849e23725fbc3cb17ed34e6ab1865a9a6f1f6481f4d358c621c1cae1877b12d625a469f89170cd213cc61e4ceb8dfa1ae41aac15b19d5075669a8014811307540d18355011134d61e1859c9a4f275c3b14d218666052a67acb0b15f24e845804ceb8e022c0a673c323064208dc6b246d18da61b443e64cc3849232f63d487dc99471d144a28b3316d2284473687dc987759f42a749c1805e3afcada896b12e621244e09688986f328c56d49c1805e005c4e08c370c5230ea3d7c7af101d32e64b98d249953396c55e4c9b972a2ccc6c44c978486012476d4c8f8f461f32645c5af18f31f643e64c6dae0e01445668adb2a7a4eec7cb95b5188303a44b8814f0f7e456a61dc9ab2a7a2d1c55e4c3795e247c4533490d92d61d1448648f9a7763b8456d487d81e60c4a01bc03710f9014e02988f88a3f014c01b851e897f014c01b84be982700dc029923c90b700dc029885a980300dc029920281e300dc02980f0978b014c7a74bbd806e014c8954717806e014c38b40f780a600dc07b4715806e014c38a45b380a600dc2d94bb980a600dc7fe4bb580a600dc983440580a600dc2024b3f806e014c59f4baf806e014c71c4bab806e3aca5d3c053006e46425ccc053006e3e822ffc0530bfd031e01b8053018d284e0298a128dbf014c36f4b9780a600dc7c54b8b806e014c6364b79806e014c7134b7780a600dc6bc4b6d806e014c8644b69806e014c6c54b5980a600dc6e9489980a600dc44c4b5780a600dc74c4b4f80a600dc8994b4d806e014c5b64b4b806e014c8664403806e014c2014b4780a600dc5a342a9806e014c1544b4380a6577259cc03700a637e2598c03700a6379a398c053006e1cc2477c053006e23ba475c05311d50296029803701492c7e02993b29637014caed4671806e014c3384b1980a65c7a04bc053006e025a58bc037272928e60299646946b00dc02996088bc3014c01b85e0946300dc0299606945b00dc0298edc945300dc8754a25806e014c99e4a2180a64b52066c03700a6033243ac05310e9287601b80531da1286601b9106942b014c8e84069806e014c0344989806e2622508c0372165283e0298037212d283601b80532051282602990b8940f014c8404a05806e3dba500c053006e3e323edc053006e1f6a4ffc03700a63dc24fec03700a6) (q (ReplayFast.packedGroup 6 0x2b0c57b89b705e20b845c78033168e0b8c2344b8f85e2018c0c18af704465b8431fcb0d15863d141b391a3110a3f7a178c157150e5b845868a6f05e22b8401994c90066018c16a96e1065e014408f8b0d03062b0c7a28ab10a5e2b4c6c98cd30c7e22144b588a587be064c70b86b39d5e07a231fcde910c6150481d8d0885e32bb42bf815714de5b841978051161a222c2cd8ad325e631047cb4157950e060c5618f4515622bdcb708a550b36055c57f80210c521b2c17882d90092090c629863f16b601a42d2853d1956232c26596f68c7f43a421488a5172a33ca178c18315ee2bfc314888d10c22d7a0abca8714aa5b842cd8ab115862c340c18f4515ee26dc32f82f114de2f7c0ab86cb03922a7431f937b15a518fe48a932106ca0e2c48483d90dfa41220e4c04916b60b543598cd30c7e2e3c2ed86a303ca03bc0e489708c7f176438685191d960a8431f8d7099a71c3c11f8e90971f27e43ec87dd142622846f9862d140a10f40648dc48d6717546c8415794aa2ac402496e1161a2a1c0c18ac31e8a2bdc4db80330a5e018c56981572e02364c9cc8e150e1e28144fc42f1adc22a1c52a859b161a2b0c06986b30afe00cc031836705e22e3c8778cd303ca2ef2359c2e12dc2166c5768b0d039e1aca759c7b511853abe3e9881e9d331a8c39e87410fb21b5c81f4e39832636ee28e806111851eb64c6934283073a643428dbb1d5e060c7598a551d5e00cc0318dbb156238e45698e990d0a2a1c3d68cfa9d673abc0198e9915da5b84a1794509d5f3abc71c8ad31d321a1457696e1161a11a4979896b10c625cc2a584250cfe3b9c11b86fd1d662a1c0ab90c5285e29ba759cdbb156238e456996e11d5e4bcc4b68e990d0a2bb4b8b88d514a93abe6dd8ab11c722b4c74c868515da5b8458694c10b3600ccb8b86cb08d2295472dc8d511ae25b472d854a9d335b8471c8dbb00423b52740cee7118a399637e8bcf1679396ea3c8b3c9c8f02ac58d4e399c725b843ce4e39adc22b0c6dd8ab1161a26dc445856514aa38e43428531171a085c02488d51d562194443896d10762eb47238c7529422a1c2cd91b70152411c8d88c33084a43bc4fc846507fe1e9a723cdbb10a938e656196e100421b2c6dd8ab115fe4bac4458a550c7a012471c82e116b6391c4db896b12da31c469f89311b9a401439e8741052a132c94f87d09c8f5b8457f8dbb11163ba419593e2825b2004638812b025a099406481e513e938e66dd888b10a937de10b8dcc9b8b37dc2a04dbbadc2005a4bec57512f9362603587210cfa19ec2238443268611d615d84749a47083c12a4b8180d6341417f81ab28365a741ce91d70e4e0a746dd86bc90fb27848db94390af921e600f844b22710fce5848b0315fa18c437f8b80877f0fcc32a42b18a6e465a0c4d2ad24ea4ab456482b1154e233475f818912ba21e46598a652036174c2eb89a3110a17443b187671b061b741c08deb15d21ecc3e68a7d077e207c3ec8ae72e5242f40f442b1a55a233475f818912ba21e46598a651592406c2e985d71346174499b82b10ec61d9c6c18a4b118a1b741c08deb15d22ccc3e68a7d077e1f6497183ab10f921e66e28ae4856306244ae868b0ec61b0432a8fff157106269568ebf119a17444318e3905622b242eb89a3077e2b9c0c487150dfa1e3c1d08e470842299443c836d06fe0e046f580630f9e29f497184bd10fa3bfa43cd2ad1d7e17440c486fd0f1e0e84723948483134ab493a8188877f1a1439093932a9e3b9c6d58e7f25761adc14f86bf26624af438c8252831306249568ac91c720ac475f8d3f10c617441df948506ca0db46f5806314fa4b2c6c48ae70d0a1c849c98ee71b560f241fc938f261e4cc46e943bf919a268c2e985d71d7e17441d0939326aa1e3c57387291a46005453e8d8f2485062695688cd1592268c2e985d7056218f471c86951a7e218c6f48ebf0eee1744532837d084232cc1d0895f12ae258c9c9893110d61efc573873d07c2571436e86db0e8240146918189048246543378ecf157106263ee87d90fa6020c3d587cd10f2211416981892a120efa691cd47075628443ee42b195924ab475f85d115ca1b54723876312be24c439e86fd0f1e0e844b187bf1a46064c1584e55908227e2691d2ad15ca1b54723876312be24c439e86fd0e8638e46ee875f097a146c2638aa724ee2b9c2438d2285634ab446685d715ca1b54723876312be24c43a183070e7a37748b48ab91bc6147445e88bf0fb21f3c158837f04420a62723d2ad24e938e6956927515d2056c6c1935912bd2466362891912ba430a715c1a3219d38a601f86569bd70d941b6893900c60f1462a92a3183536b606780d5191d365e83d94529afb0c545044ccda55e1ce465f4cc9aaee10bc37e8c5b0d7208dc6664c8bab9e0c8a5f5c22317d5321e0e581d3029d2e9e57183af119a2b7c3a6894512a22f3c3df83df0376321c387870d0bc121fe3838d888da7159c0878fd9065249042b08e0d05f640cc1168a168b67233456f874f128e30345718945179e267c751877f0ef6483454883a10dfa16cc53186d3097a21fc8ed8e3715b91b4e1d08ae3119a2b7c3a78947181a267c518837f1cfa1b4ca598adc8b671d3c4a38c0d010a33242d98b1c93a723343a58ade919b2334365c6cb005e018c56b80b715b2) (ReplayFast.packedGroup 6 0x1b1403588cd24ea0a64532804f13460b346498fef06fa10840c480d518d60eac1d69051043e2ed214cc04f00ce1a2c99b829914fa40740359275009a0bfc6a68d8905622b2217fc04f00ce1a2c80e806b24ea0a6497182ff007e38a432a8345842e0ff429c42ff95d2056c3628d968563436c22b429980ce013c345875f0cba013c033832b1ac2062431e8459134601ac46692751bd6460c4ae895f12ae258c6f488510f7e14f4aa885850b120f9c26080c5015a062c20982ff112a226c10b880900c21b743fc829907c206e41a2816680cf013c3af8ae50daa019c344802115ce508493a82b108d229f41958deb0ec649844ae86fd13b6377461882171a0a2e041c589751212491429bc2bb04a911a602780670d1200845728ae724ea14da158c04f00ce1a2457282b115cd019e572875f00ce0084573942124ea11a453e85378c521b54027845913461d8c480928912ba257c203840f006e34fc49888c1215e121e28e874288d3233431492750daa013c4d182b1065631d44be8d4b193e292c3b18901031237ac4ae8407109235cc6ee897318622ea42a6820101e10ac636a8a652dd629946ee8d5880cf2b9436a804f255a49d41588575149611a40338a6488d32b9436a92ad24ea013c1588569193e15d422b8a7d065645bc3b1895d1bd23204aa84457949606247ca42b18ebe1e7457282b118ea4e1a158cae5255a49d4158818915921b540278a7d1b12056c5be8be5149632e463242b18daa013c3af879d27221d8c0ad8a2a85471ebc0b341dd932a421205bc5370562516c996408d876e2ef2027c08d203a01ac02788cc811b2994046875f08ae0a8c0ee80b688af299401088cd0b1e25744b982e303125a22151c04f14ca163c4ae808d1bd2169c1718685054614f2046d0e715c9013e2d38aa70c7e013c19786cb15de169c2bf8aa708ae2b240c4846915ce1a14243895d12be37a4498853d07fa4cb4360808d02b61cf2243c6851b0659a4574905b0e4239fa234c5a72dfe32da22bc32f24963c9c4ae876706ca3eb417d404f8d962bbc2d38aa71346292c02784690af2378c572804908ae29f45aa8ae711524b8c2438c71188a1bf44ed87090e16018c60983a129651b2e3af96ba8c7f378c5724609954e14b45644457954e292c22b868511aa257c80e806b08d249d46f5876688af008456b8a4b0ebe274453284570f3915e60359275154e378c5728a4b08d215e456481890c1229f41958deb1fce1d9c72f96888c13349485e88d703062b9a243caa7149601ac56b92751346121c575874b128e25346568bd9121e1b748028b6c890f2a9c525806b15ae49d42438ac90312410c21789e91b722384497895d16ba032431a8fed0bc62cfa243c06b15ae49d45538de315ca292c32f846908ae29f464b895d23061d8c6c183650d822ba4b3493212b260964a994469949601ac56b89d114c9115e19580e686e31e5c09041838d0a23520abc8c510a63bf2090d6e10242055c0c18af7020a29bc1b88a87059a115c57f92eb0c522fea22bca8702ae5b84586859b17f90dc6090815716a6055cb70810514de060c57b94bd1586048429786cb08b22c344db8aff25d60bc447f8e9529c65c3481384071b5a2e2a178c629121624b44b48c1f2bda3a62090c12100665b840ab810528a10486b708b0d08d22b4c09096e10d962c340ab818317fe3a8c59e877f150e2a7437e92eb17460e84b1d8689020a33b494b8443090e31f474e820b82ee0d72090d6e1161a25ac4b6897312620dc4090870d21a104860c18af715865b84365896b1bd23ca45868469035625cc1b8842512da24c40ab8459136e04843e786d904162bfc34482f10872227445e8ced1fed0bc66ee8ac303060bc457b412183062bdc56196e10d9625ac6f48f29161a11a40d5897306e225b44988ddd02ae116444f81210db2082c21c82f1880e18b4322420ba9524b7a0d5c96910e225ac6f485a90a7e062c2c44121913e2b4cb7086cb161a25ac4b991d501d20dc44b887bf12da11a4561818315ee26dc3e6812114aa06ac543859b01f228a4765813510ea0f62090c7cd1bd24e6407689f914521c3c1d8884904162d2c090854083573774b70815708b22b0c0c18af7065a06ac57f843917ca101c316942c83572c34a548ce682af5b84561818315ee2c344db8ab11e8a055c18182f10d9606ac08f832d0c120144576857311162b4c2348d9308ae45d431f85a50b521f3c3e6884f12d625a46f4897317b615047c98a28909f1a8c90689f88c7f14f44628bcf02022144351920d23aa16240588b1a8c1329bc0c18af7297a060c57b8ab100a2055c0d5832d15865b8417886cb1e8a2c344db8aed0ae618fc5c18ad308ae409c324860922ea18bc6d68be288af23f422b89048c7f06ac0c18aed1b96055a0d5c183109e2ac45618a552dc20bc4365815703063d1457b89b7065601240d582171b9a2d6c41a88ff17b22f6c7a886090a8218bc50980c90f4506ae0ab81832dc20bc41958ac31e8a341417f9227018a06acb168c1b0a820e844628bcf264245b222bc10117d2475481d854085e3060c57b96e105e252f401980630c7e29ba178c52f0042055c178916f011d0bc6b708b0d00a22bb40ab832b004200cc0c185732982115c047824f063e5a6c162415785e2055c2b98aec85e35b845868a870306))))) (q (q (q (ReplayFast.packedGroup 6 0xecc3fc412f8b4e2d82081c5a7031e0d3c027809f111600fc8c18d272d2e0d9448a409f807e063c1a7809f0656040c5658aa3025e1b5420688cd241e169c4ae8ddd1bd23d4467885428207063c04f832b03ba0e8419080e9020604bc4664103809e1e5401791d50206234a0eec09f009e1e54017812f119a471c0818968825f027c01f818f069e013c3ca802f004200cc031812f08cd076e20a91c6825f01441958795025e231c2b9821e825f0b14047824f2109027e01f834f0ebe013c3ca802f013e04bc01980631ec607740ed8a7f131629d481e86d5081a378c6c981710b6216bc11541db809e1e540198063005e1d2475a8d9d23a6220413486c1179e33ac0ed422b943616fc2ef822118f1077646d8aca825f013c3ca834f005e23342d3812f159629e4551899b075e1b54206920f18fe1f04480895d0e1e1c342ed87450c5e18b430188630fba1eac2a181ad81560c3a097c8cd0b4e013c0c7832f0f2a0d3c01785d5045604bc4b486bb238e378c1d78a74825f30348c18365142d027e0278795007e0d3c3af802f025e23342d390cb013e17541d7877f1f2e25ac0798de9149a06b429e412f809e1e5401f802f0066018c233804f0f2a00cc7b18063007e1d7c0978a7f207a461cb4c412f8066018c16a804f0f2a3d8c01f812f0dfa25fa097c2d5009e1e5401781db253625ac36a8863149a48e4565403f831e0d3c01f81dd0d0a5284990834f007e0774342818f294246f40978217009e50bc3ca802f0d9629e4551899b148e0ebc75588d5009220ec4658865110e25b45d6904723621fe40ed8bff21de3e945b685e08d97013c3ca803f069e063c0ee942f0d0a52848de812f042e00bc36588cd006602dc0318f6313e236643d7896b12d20b546f48863181a21249708c052d9623ac31c863701f21e8a365c03f069e063c0ee868529421b2c8de41dd831e0d3c0278795005e0084466872f0ae60cbc4458c6d14ea2a042968a78807f063c0278795005e1edca178021119a169c3b685d52526018c0818969238e4104b1d83a1007e07723b6c04f069e063c3db942f111600844668103009e1e540178021159a1c1c0c7892d12d21cf4a90877d0d822b3c1d0876d21091ede0c7832b0ebe013c3ca87b70d0a3f9c8ec941d042e22544668103106a21bc6508eab148d22561959251011d21be0c7832b0d0a013c3ca802f0b4e040c2ea91ff11a61dfc8e591d48f6f00844668103031e0cac1a7923f042e013c3ca802f106a25a476b87070efa0e848428237031e0cac91f821704bd040e0c78bd9181a040a397c04f0f2a00bc1a78021119a1cbc0278795004223342d3818f005e23242ba8063254a0db474489630e0e1efc06f4575807e15d2397c72f159a5c1c53c472f8baa1cbc5ce95b48f5f29d441c8a3e8d97013c3ca818f069e528401785a723fe076c37e815b1b56094c16082bb012a32349e680631ec64cb48e386c123a629e235dd02528d1087e0f7810b029d063e0c7804f0f2a00bc3af821f00663842233c9d713e2574210fc18f069e087c55486d521c9087e46685a7043e063c23385a71bc6299a233c4671bc625746538a4c843f0d3c027888b031e1e54017875f043e38422f5ce0f14d5063e1a782e30d76063c2f586bb031e0d3c32e86ca8bd723342d3875f009e1e542f5802e8d970d3c46685a70ebe013c3ca802f0d961ebc29689e48f5f013c3ca802f11f22a02365c7b714b91aee0c788cd069e013c3ca802f0d961a143d786bb14ba29843dbc52d14d11aee02787950d961a143d7818f119a169c1a7802f0d761edc2b9832d06fa163c4ae89631bd21efc29f80c51fe91ede5238a430a5a293a35dc303023e1aea3d7c34f05c51b2e1a782e3009e5c5c181818f119a169c1a7804f0f2a00bc35d8a5d14c228f402485d527322d6c94986cb01921ebc462895723e91ebe2ea8bcf10a230ac42785891016059a365c5d513d234cc29f8a69084a3a0235dc8cd069e013c3ca802f0b4e163c4ae89571bd225cc5e786a31982169c5238a431f3e45848ea8f8107622c6a32ec6851df1063e019804f0b9e018c1a780b70f2a00bc0ad886f0ebe30340c79456869f013c3ca8017069d180e4628de9179e1b7c61990ef0d4627e21a7c75f009e1e54082834f1c2200ba1a7c04f0f2a1d7c3018105043f013c3ca802f006623342d3875f069e255c5e788510cba17548e38b3d043e16142c483a10dfa12340a986b706ba5d6ca92465d94c218fe8738aca84af095c12c8d3105863822301c75f009e15e401988cd0b4e11643ca802f0c7e19743af86028cbb15bc3ca86890892279c6a585311cba0cc4933813b1afd18fe3af804f0af218fc344844913ce352c628867f06621c8c89e90aa8c7f1d7c0278579006623342d384590f2a00bc301d3d51966255c5e7895f1262439c2108af128ee0ecc1d8873d20c61f643a086db207d15e63ca81048aeb4c8414195330d720b0c12c455f8056009c2a14539adf24a42260c4eb09ee1eda234c8510b11115e6d384128717157c8fc43478e424e4c17fd57926410a6630187870ac102de0108033016d02b6056818b02cd087e0ad8d671a4d019e1978a16809f407414c8a65009e019c10f8ae72a020ac60358346843f013c033868b056229f46c4821f15d10ac603588cd0532299402780670d1625f45b786ba843f) (ReplayFast.packedGroup 6 0x2b7a0a4ca1915c2286c4668adf0b662b1c05185d10e9a25344a28c17179e3a8c68f8a9115ba323470486130c2e36847da842501d21a0c11b847504ca097c1908047042e28f453183370446052456c8b11017928f61948c272df245da50cc8cd15be1d3c4668adf0b662b1c2e8899f128e25146068bcf0efe30a455b9129246e28c23c3cbf30e3738ac1b145b3943600f42f88ae3119a2b7c50c8ae10ba2311c3c38f1d0766156c193825115b61c6c2d98ab69433233456f85f115c6174451e88cd15be17c4571803d1436174450c8a7b147e0c9c4bf82811dc6311a51fc8cd15be09446b18ada943317c457183af1431286e3c58a1a947b3c645484a1b919a2b7c57185d1074230ba50cc5d10f0f30b44e940a38dfa233456f878701462b8a3f0d5e920c112a61d08d0a80ab0a0413d84a9002a12943f08054940710943368ada93e31ecc40f49e981f228224f2c3ad13f1276ea0087a093a33c6c16b830c9343035455b497f86b60d8c1c890ce85870afc1618fe906b638ac19349199c560d6a484c33913a6251c06c8ae112125524571879315ad24264d089d2920b016c0f448f98e821cf414a84cb0f9d23ae31a87aa882316bc5ee874f099e10444a348db880e190401b882e91af233456f823d198923264a28101129a24c47be83071c0e429a44ec36d119a2b7c44dc23d198d10e6580806b15b50f9656c806b15f1077607d830f038e3ed20abc54113ee035a0a2c74f128a30ac8948c7880171a1c22c8ac5001614bc5448a5715aa03cc53880d3005e2c2c166865f02ae2ccc080814503ba53b412d854f038e1f74450843907ca008a005ca71158a295c069802f16162a2416689bb0d0e197c22c8ae31136055c080889d15aa03cca7689b503ba096c2a78c0113f2228421c800900162fd45d5489d8d0e2b1416680d311363edc224867f046e0b0c18880e915de4e7461f489b9666055a44ad3df07e521ee041887a90df3df438289f890872354443483b8c521c1c4b5896d1bba31c469f89310c92099c62f874107fa011c71947c1881e101c47f8b8b2e1a36b23dbca77007e0dc453e4457981a21c450140018012000422b47af848e0eac186476d92a21efc4a28b33075a0c241ed476b919a08f456f46cba3be4c82345c71503730f640dc83e08aa3233456f8ab701a62f6411e853e89f7467c55a42c584862cb211ec75f1b021d344a6894512a224c460b8bcf0f7e00942b984fb047a0f643fc83df0d960d943b0837d06da1f3c943873d0e86206c45f86fd09e2147434591b903ca06dc0dd9149058a154452f8a8d06521c6484483c5063e0aeca0045518b4e3ed45488ac70be21c6211ec74d12a21efc27d894d126215cc60b8025128a04043af8d810b4608f47f687410e7a1f343e785170ec2206c45f83e103c206e40f4876b188e15448a485a70e5e13b428c854b154a2b1c2f885630c4d1cbe39787d88ed722fc4c484ef0e5f0acc79e851c8aa31d344a887bf129a24c427d823d0e7a1d841f081b90ae6305c0128fed0f9e206c0f481e12a420e243e68741128a04043af8c472292154455a854b0a9a13b4092920b0fb1154628b83a11b02168c2f886272726158c75d8aa10a320124add87d889f70e04a93423d856e0e843a6894d126215cc60b802512a21efc4a28101128e303427d807f038606e41d981c7075a0f848a492870ec20dfc1be874318c61f343e8882b104e08f4024845f058a154439785a714c63f64563472f94be3f6455a423d8dfa1d344a68c17128e23fc3af8d8104ca099c780823d1c36089c6e48de5156915ce36d8842804b0094014826689f70adc1d0874d128e30342b984fb0fb232bc3e644fb8ebe360427e87090e1a13ec3818ebb229236841c493930be22b1a2b9c74d128a04044a68931128e30343af8d810b4e15cc3a186dd0d8a1f343e783890fb21c547c884fd09f63aec8a493930be2152c55a46cb8e9a25443df894516662f3c4a68931128e21c460683d90ff2064c1ef87610e7a1d0c26484f10d76265c55b8c630f9a1f3c3e8892310361a2c03e91b9036e06ec0da8309062600dc121858d092e1c7a35dc74d129a24c44a887bf07b21d8439e874309e213241be83df03261fe44a28b33128e30345ec85a7133e318c3e787d110361fc434581e506120b6450c80d723651a2e3a6894d182e251c60681e90ae6180e15a8f3c8b7f1f3c9eb45738e7213c43b287d906fe1f32233c81b108d0d3e36e92290ec90b1652285a7149108ae0818370843f2fbc4388c0d15b62bfc55e8ebb196a16243b580c502a60d940d841dd859a41b20c7c4910b4a16120aad2f919ca595a097c90f1a7e25b448c904082071e54017803f00422af4081812f14ee55f41d78e02825f00fc3ca802f156e0b840c7868b291a01443839007237604bc55f86c10ae6222c1968d8f24360fd41fd8154831f00fc55b9717025f00fc3ca802f05c2005c550852d039e2ad2081c03f0ebe58f204fc6a320c61f62027c3af14ed00fe04f803f0a5e233201fc34f009e027c445803f0ebe1e5401785a7020625744af89631bd231c449887bf025e2aa4526853d1eda0ffc0648aa90b4e157c0248eab04ca07f45b687a716563fb43fc882d0e1e0ebc780412f869e013c3ca802f0b4e157c0978a430daa1cf43a18cf70e1e1c346de840f0a3a22f445f87d90f9e)) (q (ReplayFast.packedGroup 6 0x1d344a28bcf26421544928822d1dc636fc51e416b8f2602341c68ae3119a2b7c3a6894d1262049c0b58adb0aa22b7477197408aa34c8412782831d362fca0b5c793011a0e3457188cd15be1d344a689310e0e1cf436086c302d62b749b28bf2811b2a444668adf0e9a25443df8945179e049c2a38ae32a92023422ad1b907bd104e30c912c82d71b04361912d15ba09ec6ff4149a1ea4c82077c1e501de04a2093c45514c6052457081270aa22b62093c127119a2b7c55b86d7081e1d2c5ee894d099221a2093c8cd15be2adc56385bf0e96049c36088c912a21efc209894717b2442c4a28bcf129a24c447f894f15b20524570899f0e7a1d0c1ef861f0e8a18bc316879315c61c3c70b87d30fba27e4407881f0f5656dc0f480c901da05ac3ef461f8c8e32fc6728dba824f233456f8ab7158e16fc3a589510f7e2514080894d182e251c5ec8ad908aa05245708413133e442c30f85a31bfe2f7429f828b080e1f3c3e8881b0fe20f7c67e80c9024e01a4133461f919a2b7c55b8ac70e9625443df8413128e2f648858945179e0524570845514c6267c3c9912d15c62a4488983b71c2e357a2dfc45514c6052457085518f262b8c20988cd15be2adc3a7894512a22f3c3df8d0b15ba0f641b284d59cd6168c6ff8bdd07fa3cda22ac14915c2104c4668adf0e9e25443df84d515b211542e186ef2445135626a88cd15be2adc209874f128e2f644a887bf2216312447f8149133e423c51c8e9501ed13564668adf156e1d3c4a388ff097a11548138ad888ab233456f890915220524570930b09aa29ec3a78945179e104c3c98ae31a162b7473586e50b8a37fc3f0827b08aa12bc5f944d5919a2b7c55b8413158e1d3c4a38bd912a21efc885894516662f3c4a6893102922b8466d91671ad6135488685512cbe20643c98ae322263ea43ec4551919a2b7c3a789510f7e104c1ef44d5956e233456f8ac70e9e251c4a887bf082645cc4a28b331ad6459c5ec910b133e10463e784d48293104c4668adf156e267c3a78947128a25445ec8b330f7e442c3fc85bf14f605245318cdb082215449bc89f12cbd05264668adf156e2b1c3a785bf14f605243bb89510f7e2514080894d182e251c6068bd911ae2b6420986bb07b2360c29f836515ba0314180821704be08dc121823f15b6264439083f9084a4c6c2a78da109d2071459845bf8b7e052620988cd15be2adc563874f12a21efc3fc8945179e251c6068ae31c2e43bc0a445bf8c3e104c4668adf156e1d3c4a887bf0ff2251c5ec910b0146267c44e8a910e3255ec0d988ef14c610442a885bf26f123be30f80a3113a2a4438c957b078a4e4c2e088cd15be1d3c4a887bf0826363ca1c8255182a35a230fc8cd15be1d3c4a38c0d15ba147e11e8d828827147c570841311ae2b62209c63d119a2b7c55b8ac70e9e251408081c30a3e1e6c570894d121e24c44a38bd90146227430f8a9101020eac15b82b314f61d04a908719221a2b743b5872117ba2b6cae2866f2176104c72b851c8387070c0e3854c8c3f187c28f876b15c1187e466851f15c22b7c3a78947181a2c5428f8ae1119a1e6c44e8adf156e2b1c3a78947181a2f741fe8d8315ba32cc53180a307424e4c56d8777128a04044a68c170cb6085c116899504be090c53d887b1c02096a28fcab7119a2b7c563874f129a243c4a38bd9128a0e844cf879315c60ec41d9954911de298c50d851f0b4617146ff876f0c3e18645ee853f1eae0a2c8568e7907fa03144d0925f219e3b8c9bb8c2b11a227fc8028ada943723bc531879315c60ecc1d883af0ebe2adc4668adf158e1d3c4a28101128e31245ec88ff133e2b6450d908f0dae28843e78a390fee27e46608f572b4d147e4778a630f262b8caa483b307621d7c55b88cd15be1d3c4a38c4917b223fc4cf8a4d06ca4c2c25e8a4f15b2286c8478a211472147a527c4bd0ebe2adc4668adf158e1d3c4a28d8f1d6e0ff46158bdd13ee27e444885b6949b1e4c57188cd15be1d3c4a689310eea1b0450d8e6b1dc61cf250dc8ef14c61e4c57183b307622adc4668adf158e1d3c4a38c4917b223fc4cf8ad9211e232450d89f922121f3c523d10d0b2523be3c98ae32a922adc4668adf0e9e2534498894717b20e841c68c2711de1dd4360873d0dfa3b8c70486e52ca649a451fc1a122ed23be2d18dff0a7e0314721451f8a7e3d5c28f88ee944327dc06a864316ed286e4668adf0e9e251c111909e9433592c011453b8a76124c51c49d38a7e124c2a084cd080e1f343d582d31e81217e02b8cda8bef227422e45b39ef6354a10cd19b274105264668adf158e267c0428144814705245719401119a2b7c2d98ac71436028c10c8adb0f262b843a78947181a245c44e8a9111ce2b844668adf133e2b74362807b243e30f427590928433286c10c814915c6500412888cd15be16cc56385d10e9a2514080885e88bb1e4c57042198ba2028c2d9814915c6500453d85f7154a2b1c4668adf0ea625140808ffb129a305c4a38bd90556267c55b8d251b423ed461b8425085603ec07c87dd0d061fc43d5823704ca097c22e821902ad17de4668adf14f6052457185f7280216cc5638a1b014617444cf8a1915c2274c4a68a21121e2a4446b8ad91b4210949358adb2862239c56e4a1982921e4c571414982922b6c2e888cd1ac6) (q (ReplayFast.packedGroup 6 0xdc403b83a107860f14021802f0e4619ec212897b1591025e11a812701ca025a0fbc3f90cee030419340e58d1201440198d8f0ebe0dc407180770f221d5c3aa802f1d7e18140ec8323064219d433b83a10786313c7958fe3205a03940fb91c712d221c41618b231cea01d2161c071072214a428a848d07f6161406185a30361076606083f907f60764085858326d20c7435b83990dd6517a0ecc0e9205a462c95b878103b21bf41ae8b510d6d025e01981271b1e537c01981271b1e025c3ab803312fe0c7c1408254812f00cc03b8791005e049c3af83711d7e363c06083e3046a1a3c22c869501c60e841e183c1282200544b5896912da25c42748ddd10e224c46108ae70e0e025c16185890b1a130c2d48ac915ca126c91d88b114250b0e38384e907421a540a9856904d20d4c16185850b462b243ba86c1247515a69b28b5106c10b0e69f90050e7a131424d88b7111e00340b089f904821faa04bca5f15762ad41118096846b049c07180331b1e1ccc37287570d0a265419180c107f60fd45dd41278f22049c071801711b1049e3af837101c62adc552856916a61d7c1b880e30066049c29d932121ea56ac16187910e6d049e3768b51046a4c8429882832c8638ecad59089063a11142b0812713912ade2878a62954b038c46c4a9b86e22ae2548c121007e2ae253dc0e90f022b22531cae514c62992527c03f0242293c071837114ca00fc1b88ba315ca298e9c08ae8949f038c342844111b2363c0f942f3804e00a41794a4d87c25ca41bc8c789493018c54d4a1f805e2c2a50dc4970922323a286d5930d7a1ae41eb850d17e5280e382873c93fb0dec17649f1844643c45f582eb032e284a4d0c323202e478a4cfcf5916ad25668d48a0892130cdcb018d0091e3043c9908e1f1c1a344a0d6c0af035923be194800f289238c2300cc3305aa256400389fc830b3f645fb810f0c02061246bc43d08c502fe29880be919b1904011489d86520f14a248c55219e0c82434c7d116961fc40ab47e181d234223efc3f722711dae14a8947189225147a08d7b0c5220ba369d1930a9d1aee16987aa8c773a6c11b8b368c1719ac3378633086d16fe3e988f08a774c84266c28326c911760748e1e83df0a0c8f5416b83463c3a093c51327d2182a086c76f2139028e0eb811c811b322c9be844b0d0501de56b8127011a043466e808d08ba049c086808d119a2b7c03b8a6312122a44051932114f60b343a689451666251c6248c0d2902493c56e8217272618ecb21410d919a2b7c03b8a63011a049c3a6894718923034051816b14f6133452485670f262b84a4080a115ba031429d878f2af604340f78d208a7701dc531816b14f6233456f874d128a2ccc1668adb07422d7a266c07714c629ec16688cd15be023455b915108b905ae04687930b7e2b82046c8cd15be01dc531874d129e20144a6890f12122a4409380a315c6023453d816b099a2b6c38387e10fbe1dac0f08a4924be57ba266c6d302d61aec0468a7b119a2b7c55b807714c61d344a38c49024e028c4cf8c3f0892043c9908a491a7a53d468884cd0a761a1c56c47e1824e05ac2b18ae3011a29ec4668adf156e01dc531874d129a243c49889091522028c38387df149234f42d195048ed7158c3b547df8ac6043c3b5d3211d261584ad5842518ce0c9a369c12702d6158c4668adf00ee298c0468a7b15c62adc3a68945179e253448789471892151c0518f410e8a43bc36981e303ce2ef452483a1021e0c9c61f8561046e280a369c8cd15be01dc531874d06f63a820b5c6bb00ee298c55b88cd15be17dc0b546bb919a2b7c03b8a630e9a251c606876b196517de3a689510f7e0dec06a9527196905ae5708ab7119a2b7c552807714c6023453d8127133e147c56c816b0bee4682353c7070e8a0b4416990ef16f219a22fbcae1133e233456f8ab700ee298c552851f15b205ac093808d14f62b8c3a68945179e242454883a107860f046858a1f15ba2f5474d8ada8a3f1d344a38c4911fe423c0af416b919a2b7c0468a7b15c61d344a6890f024e08dc0b58add1dc64fac8e48ada82d71b9403c93172641057e2068bdd1e6228e2046c127119a2b7c57183af0e9a25145e78547174e1dfa03bc8cd15be1d344a68945121e2ccc0b58a7b011a01dc56d815f15c63c7443f415f811a01dc0b588cd15be1d344a6890f14f62b6ca188add04ae049c3c98ae111ae3cb456c408d952217dc046407782d629ec4668adf0e9a251c606807715ba057c57187930a3e2b820afc8cd15be3b8c4a44077824e05ac53d8547119a2b7c03b8ae1071a1e4c5718ba7264214c40af82831c761bf43d64077824e028c4668adf047a235c56c93212a660a0c03b8c3f1f6e4eb49b44077919a2b7c55b874d129a305c11b8265154a52845ee867508c201dc35c416b919a2b7c3a68947181a049c0b58ae1113a08f45488d8315ba16fc6ba85508b7f233456f8ab70e9a251c606823d1b062b7444e8a91024e028c4cf8adb0b7e2b8c38c957b1e661a9c1e290890d6238ec4ca45bf8e9a25145e7894d1262251c6068b2b0e0e178c042877d0ef643bc710874082d7233456f874d129a24c409380a30f262b8c046838d0da605ac56c85bf15b61c1c39e86c1225a17146ff822f102116fe0b58ad90f26049c04680a3071a1b4c57188cd15be) (ReplayFast.packedGroup 6 0x5c6403b8f9712f603a42128e5d262246f2022caa71b260ea41708ab913462b946398a0b15d2011403b8189118a232c4678bcf10d6154c5b289311c2e3664877917501061f4c37e89f9108a203c8a38271001e31a43a2862d0be605fc066418980ee1d7c29e85410b46066406281891b321bf4b5b877105f906264b5896d1bba24c48ba8a3902ff146c8044045a38e17544b581ab1bba37a44b991751e5215043e88f93242d00860ad8791000a292c0ad80450a8a2a9c010807715ce004c031802f0e0e3664304896b1e4e492a022c0051572008403b801300c6056c5738a4b065e268c57287910c5200bc77883a90e0e366450582ad008a25ac4b4896f15923afc69f884910e235bc6bc8db319ce5714802960505ba132c36c80e9145a283450489bf03c61f9a097c12f1fbd056e0028a90820b18a4b844067800a2b245738aa714ca019c217801300c6152c46980d901c902de002803f8f222a42002c01300c61e540178371007e02dc0028a5e816f0dc401f801300c60db43ca802f0752265c3af82e1020a15e4550888b148a0124601944310722aec1ec88851106221c6388c0d1262099460c8e610ae607f455f8227016e20a403b85ad0fa904161b8803f0026018c1b68795005e0ea43af8189148a056c0828c0315422aec1ec86851085056e1b8803f02b61edc0c4832b156a1e543af8021134205fc03b418986e200fc55a87950026018c1b6802f0752300ca498abb07b22afca1782f711022af45bd807682b70dc401f87950026018c1b6802f0752056c6018941157650bc55e415b86060db41d4893f2e5504be3838ef481c7092c01e406783120392021c211191100ce72a826e802700cc03b80670086004c3db80e30f2a0dc4017803f157e2af49f39327025e351a071c0670086004c54880e32b01049e33d81d912c1019e033803f02421e4400987b7005e010c0ad83af0efa25ac033803f0242038c1b88ddd0086004cab2844105c61972033c067153503963c8812080cf039401780130f6e0ebc0218df9157d010e0d780670f2a005c0d78067024e1a14021888b0a622e347d688548087019c093801300661a14021412780ce004c3db81af0f2a00bc1b8803f00662af409385750f720ebc5ff896b10c634fc43f4127835e0dc401f812680cf06bc1b8803f15761e5401780330f2e004c3db82c3157a0ebc8738c0314be0d940828a1700ce1d5c021c0430552094c46e42c3835e0dc401f8795005e1e5cb8242a9850201b48b28c4a845721242c5820307da1eaa0d7c1af1521019e0198067122906be0d793210456004c3db82a90586168c3ba83650f2200bc1d7914f17fd0b0e3c882c3055200cc03b80130f6e0ce43a4802f00b30b345ff89c5026a35144b5896900b2082442b88710b12161405881bd07da1eac40680ad13fa059a161c0e314c90aa6019880284571e445a88013045608d63589000845706bc990879101c600cc009822b012a08d2115c1af04560a043c880e30066004c9908235805e01dc3db82a92e6e08d2154c7b72272109456483af12f508d64e087b6845700cc9a183fb0d7d07ce07c8a04835f00cc009801f050607cc5a88b231c764a440b78791035e1eb20f9c0331b1e038c00987b721ea1bf43c8802f14ca0b8c16683af17fa4b8c74841d98a26141c31341cf868655ea0d7d57b226d040e0d7839e812f084c38d8e4e8027004c090803f03b2025c0818a5e812f076404b8033039e363c195924313424adc0604103824200fc0818ab883b3025c0ec802f0026048401981cf1b1e00fc3dc8077024200fc115832b14be07cc8738017157508ae090803f045629140178ab50eba1e742b78aa103e6396c463422b8d121a1446381f2812f07640178013024200cc04b81cf1b1e00fc55a87b9065a08ac4ad81f3072e1a1455d8a170daa0d944ba876506a60aa44ae41f3807e297c8738abb0d0a07ca115c32d03b2004c0908033039e363c01f8ab500ee478c0bfc0e9024200fc55e817f005d073e0ec8013024200fc11a81cf065615e4445822b27c62052115c235002604842b2803f012e073c2bc888b065615447f38f5f1576473468e41cf94be08ac5c18b53039d08d60098a9083b3004c0ec8120812f004c090809703b300fc072c7951571025e0098121007e00bc04b8a9101ca005c5a98814824f040c52f40e5807e2a8455f8e8d11161b14522873d237638b44978a5f06ca31c41958d9f05f5025e0198013024200fc01787b9157e1b144f54013806601dc3af80e306e2049c009850f1572025c3c88ae7005e182400b8a62812f004c0198791149d010e0198d8e802700cc093875f06e2038c03b8235012e004c021897d0f2200bc22c8ae514ca2ae44d18ae71e4a2dbc5c582f080871d7c1b880e5078a010c792802e81cb1d7c1b880330f2200bc75f8f2500ee2b243c0877b01d225ac1938973046e59ec6a08ae680871d7c1b8803307420f140178ebf0d361e0a009c097046a00cc093875f06e201dc6c780430f2200bc302801318c2039437e8a7b0ebe0dc404b8033024e363c02187910c0a08d4017801318c20394391804d06420c9c33c87592e9d039694b867b18fa110c0bb80c106ba077c1c881f880271d7c1b880331b1e038c03b87770c0a2b94072832d14ca2ae45538013149503960ec8320808700cc09380970ebe)))) (q (q (ReplayFast.packedGroup 6 0x387c0df81030cb1056e0d1815a831300c40c481af037f0f14193867504a202da0d7c3c506c6068c0359031023a056a0d2c06b03061d3c4a38c0d0ece39841c44183800a060a0c4c3c506c600c4190806b034a40c408e8188834b0f1401883211c3e0626081865683072c0c8828de11581040e17a959e80630f1403580310e360d6a018c00500d60f14081816b057e0aec0c4835d06ca491438c85d104d200c419c87a10be20014155830300d601dc3bb81a50652226c5818a6d220a060c362842120a213040df887a834b001404880e900d64adc6ea83f30e9e251c4a28c0d02021d9c2a684fa831301ac1e2810302d60afc38c81890ab6375a0c4c10300d6054c1e2816b0576491415f87190ba200c403b85f123160ca40c1874f128e21c411e858883070014035807716064f7c88285031cc106060029489160505fe1fa865a82d71674143806f219d040e1e2806b023209f40814119a75a0472081c06b020604546c7410380d60f1404b924502060ca405794010e32084413b80150232155c085935f23b6076427084e50cb5042e62a96f91aa9040e05794010e3209dc03583c5012e49140b5810b027204f4081801482d7001403583c5012e0cdc92240af800a1e82018c005078a02bc193823716122c14018825117922bfa018c3c5006202da0adc01d018502be002803101d21c642e88b0913be043c7da8ad2806300c41e280af02b605ac2ce82bf06c505ae03590cf00de068c705908882b7001437e8b09078a0c9c11b90ab0e562bfc71a9086815f00c41e2806b023a084c0578326823b0d6c0b58362815f001403583c5012e4914018934715fe1bf4582826904ee0afc0218015015e0464194813d02721e84081c1d9020606947878c54815f01ac1e28097248a043c0028b090c6207ec4db8339060601ac03b833705c22b0c3a6931f128e245c25686ad0d82125c32d82df07fa02bc011403180d6024c048803103a604546c781d480630f1419380310e324ae40eb8262806300141e28327046e2c2458286fd0062060470f8c2515fd00c600283c5064e024400f80a3023a05bc0e596850cf219d49b383f50caa39cc1ad8031054e01d4a9287a109be21f4313414f82164c72097c01f079214c4a1c83f50cb6265492282f51ad1048600288f681cb001437e82191611015635c80550d6d02e61e288e7016f00144ed878e80cf00144ed939280c714f429f80d1169501163608b011b6a2c1a01fc00515d500be002879a804301ac03b401781c2356a009ca2914250016002801300c6008408f8017007e2b24022832b0f6e437443188851d6a04843c88017008a0cac3db80050026018c010811f007e2b2486e886312d6219c42680f31de600bc59094110eae338c6764045800a004c031900f0026018c0028a6506ce008408f803f016e019c342806b0026588455c956f07fa0112033c005004200fc05b801300c6047c5328ae700ce0ac47478ae92d5e214a05bca6515ca439c07240459b1e3c2201fc01300c61d24002803f14ca0114573812f016e287a022c021023e00fc0028a650026018c022802f1fbe4b3c4424045802e008408f803f19ba0cc201fc0050e92011401f8a1e808b004c031801706561edc16a80051de6008405c814f046e056c6cc896d17362a9c0c1804482b7004c03182d50dfa2ff46d58044829f001401087b70026018c16a80b91de6047c5fe8c4481732b9c97189ca802f001400b8ae5016e00bc0a78ac90026018c1d48021023e268c05c8d9921de30cc3bf8e1728221bf44fc87d91d7e056c442892f1fbe064cadb8a6514261d0c28d8aa70d1219f480b808e82b7053c00280b7005e004c03183a9159202e400b8ae52822008408f885710c6255486e88c714c902e600b80050026018c05b802f15ca053c56483a90042047c4b5897118e2215c43187bf12aa43741ec8a6506ca24e4682821704be08dc5cf91af13b202e200bc0b7005e00140a78ac90026018c1d48021134618f400b8ae71e4a50444b5896d12e234fc49887bf0e7a1d041ec83df03264be4265836d03ca35ec318960510b5005e34280b7005e00140098063075200843ce8017126e2a9c63d8498829f004c0028021023e053c6b08aa702b61a1446a885927c63a3a0adc0050042053c6b08aa7009202dc017801300c62b9c792812f1b320a84532896b042e31c479389dd1151053e0098063000a02dc01783a90042268c572814f15ce0ab47928d9912d625b44b88d3f12621efc62f873d0e820f7c0c98a1309da07943ec414f800a2b940098063016e00bc1d4814f2c4229941b382231899053e00280b7005e008408f9171029e1edc022cae50026018c1d48aa70cbe268c55c8c730a5e01120a7c0050042047c8b88ae5016e00bc6398f6915d214bc99085311ebe405c8e68e9b210a2e7c9429342826f305c7554045839201da010c15b0f2200140108013222d00860028ab91496268c0098063065e00845f28aa700a202dc01783a9008a15b48f6924b1fce1edc5728c7305aa334c5058ae90a5e01dc0668ddd1bd2218c424917521f2411c4d4862d046e03a474d814d029e3f8c06281e103a2150c1ef85610a6216944418673268628b443685fa819b22144b5819307be30cc35186b2808b004c0318005016e00bc1d4815b149600845f2832f159201141ba8685026e) (ReplayFast.packedGroup 6 0x1c8435c83f7252e0f2c7e0827f03ed0fde360872107ee02741e28055184e02ba04ec7210d7205cc01080af068e0fec2e78bf7083e12d404e94d08b9f1c8435c81730a164d542528f7b257a57dc0378d2c87ef1b0439086b902e61e4c9c2940100ce005438c85091ef64af44d28683053a0c5c17d40b98062299405c85cf0bea1a149c286890d8205cc1fb84af1f820052342c6891d5229bc0e5874f12a21efc52c8eb514b617d42e780b9003e00c4360817300da1f7a2fac1cb1d5229bc01092b10d09173e53280310dfa1c84535879303964d6c53740b994ca1e4c0e5874d12a21efc34486c100621a345338a65004229bc958872102e61ae44a180b91ce212d205cc7210bea4d5428483a113220f6423a80b90b9d1a260e5874d181e2994010879314de1a243b1468d8396299401087930d1a29ba348c7d914251a3e0d687aa80633aa40188a6714de072c010868d998a1a262d38a5e867b286c2c6407b8c621c4c5e1403194d2072c4c386891d5229bc3478a5b0d2229ac01892b10c621a343a6807b14b232b41c0837f128e253426489171262243c3ea86a5140638fc19e46918d1e296c7548a6f039629a44c380210d2229643a68947181a297c05285a72306298465683650d821a4e990853b259238ea348c68f14b63aa453786890396261c05c957b0e9a251c4a68c0d10e224c47f68a5f078a1a5401085a7230602142f183650f9a315471d88b102a605dc2c4858b07c6457a347cea914de072c010836d1dee297a346ca6f17e2072a22bc5a708ad1a2683786fd14ca072c010868903961ae452f874b128e2f64010898107fa14f42d3879314dd1a2636086610d0b3c3452f4673928a18cc0808b9516b1197607d8ca28c7f32648c146178e96251c5ec910c8c2b1cf42658740858349041608fd88b7b07c42de86268c270b545cc460980561f02302c745187517ee2178bae8adf07942b745cd80e652c202ad0f500a91516395854483d70ca40f5457f8afe173200dc57f003517e62bf8f0e803b15fc00e44bb8afe363a25cc57f097112d62bf84b482fb15fc25d407782fa01da0bac17500ed05ee0bd80768b3f167c03b45998b3201da253c4a700ed17b62f680768bd317a403b45e78bce01da2dec5bd00ed16ee2dd8076896312c403b44a3894601da259c4b300ed12ae2558076811f023c03b452f8a5e01da10cc0210431040e3a281028b8f169c8a14025804a2c622d0c2f31401046608c81e28b0700a447c43bb8776334a2bec74516bd15e600f8dd2880b45a420245778e024db22bac5a722d515ce07d89e88adf175c6fe456d9176078a2b4c5c703c515969e781e280d701ac44e434787160d1a2a2c09510f1009e0138dac89030ca438e40f193c21202001c00301e114a60148b968a2700ac5a5450f8e960752283c6871d4d13ee34389c689cb1ba4b93446b97660a1a1f8c3f108d5138e2d08076800b001448444c1800a33d21f9c00507e5126600289cc80a700140294485800a3f3a220c00512cd10860029282879f0014493439f800a0f3a0ffc00503fd0e5e00295a887130014a484375800a58021b8c0052d010d0e0029536866f00149ef4335800a3542199c005278d0cc6002937e865f0014a39432d800a3ac2195c00528a90bde002946c85eb00149f242e3800a4d0216fc005262d0b0e002922e856300144e742ad800a15da154c00506690a9e0028336850f00144d94273800a1e7a131c005160508f60028332843f00145424219800a1e620f1c0051611075e0028aae83ab001456841d3800a15f20e8c0051581072e0028a6c837f001452941af800a1a420c4c00515f9060e0028af483030014349416b800a1a3205ac5850b16070405a415ba18e2c4c7d1413ba88a06c208ed1f90f16396208ccaff150e17e457b41038c5a18bc59c40a3800a34fc61c874d124d025e1e2806b012e024405183272a6a0aec1ad815b06c5028e04b8095078a01ac3c3827d2642025c002803100d602541e28787057e1c646eb86f3145e184c30b86150c22174415d924504e609f4134807701820fd41fc83fb13be53442738fc1027601d4241810327864d44982863f112a564410f4097800a0f140c1835d06ca028c035811d023209a404b803102d62c2457a93d903021d9437e895d0e3237748fc89e329a24ef20b5c06b078a028c08e8097248a060c1ae8365023209a401881890652277c38c86fd02d50626002806b078a028c08e8097248a0cdc0878d8e830701ac1e280a3023a025c08c82690422074c86793cb00e2068497d947b03061c648fc8d8e8307001401886fd145e060c44a8b08830737b43a68947122e1a9457990f114d505ae517816a830300145848b0325fa2bd20b5c74d1cfa251c58294ab29c104762ce816b1231039657b80e515fd028e1e2832700d6028c12a8213023a40c41b140a3800a0f141908327006201ac70f859d01860fd41fc8181050e0d6c0d1801d00ea028c38c86fd0cea28bc1cf87a1065201340c48e67000a2c240ff8182831314942424181878a387c190803100d601dc037801d01461c6437e8181020728bc0818cba830301bc19491e11c85040eab68f0d030100c61e28031064e040c727908918aa0aec73980430cb60fd40614103878a00c4193810304260aec1ab859c82070f14018832103120a9c37c84e3035e)) (q (ReplayFast.packedGroup 6 0xfc0f187930b960e8c09b83f7014600fc2b182af03c61e4c0718115002a09f450f8a4907520af2071c3270ac2038c99040a3855e0e8c09b86c103ae0afc0d780a3037e04b60878079064d028e01f83a307ee078c3c98189055e287c1aa854704c61b1c36482870092028c1d883b3025a24bc4b587411c7a14644c485e116b61f3a096c8011a7e3dd403d85c081470124a3f8621085a10a44b580a321ae04b234dca1f06720ea438942bf807e0e8c09b83f703c60abc3c984712642093c689831f0e6a0afc34d471baea20c82157c03f07460fdc0f18793143e0d5413186c7026e0e841ba908b055e0af48ce8713943e062431089710f7e075ca3f842d050e06bc19585cf037e0f7c0c981e510b50af650f835504c61b1c3648137050e11647db81890c4225ac4b689711a7e24c43df8d0d0e8213b471c42af8f260e8450f86c70d921b0421282af089251fc0c442af884a1e4c1ba8a490742287c0eb947f031211341578115021e0c7418c8113002a494415e81cb042a0d9c10b8712855f0e841ba8a490f26287c212947f0312113431e871b07fa1c7433b83230e4e4904157472783ae0a1c0df82a700923f1417088af100e20f47ba8eab04ca1f440fe929e8e3b01e433e471b83ae1094a3f81890cb6195410b867706461c4c1b381cb06520a840df471387b2221463888571d56376c0df9241039508be6ff8c9d0cb6085c117930103951be6ae287a28de707341938627022a074a13ed32104fa53ec1258fbd021e1a6a375c199147107e61d4878512d221c40c781f88dd30a1c43881f90b1229240a983608aff0ca46ec45278a4e2c5a037c07300de15fa359c01f2641114e1fc84528d373b9415346258c6e1892346c41909cd19e62dd912c87470e8c0e8821f007e098c14386c107ee078c09b8793143e0d0c685896b1bd219e40e58689a25a1a162d18dff0b8608bc5b5947a8cf3342c4b887bf12d233e44b5886310ae1b1c36482cd19b63c547a083cd0f9e1e8c40d80f501d633ba312c639004d0e8e10f8a490746126401f826307ee078c36486c70f26287c685896b12e2218c7a387bf043e29241d18499050e411c970895303260f7c2ff87cd10361e8c075965e8c47106c00745f585520bf22e7c3292e321202157c41d193a5272019c2af006517063ec83cc88d312f42348f3a8ad30d941be877503c514ce1c6850185fa0becb7c838a88d309a4985835a883f0b345248097043d0f3636486c70f990f2e23488c487170d84b1a804285ff0244021882285f30e348f58c272df2473418042e3854e0c7a156c0d3115a352213fd1c9248109560ae8c7883f321c40fc84970b0907e6438888d0b120b6c51641cf839e28ba072c0e503f21e4c4d6821381220254394951683f328bc2e085f1015d039602086c1017207e451780e504263f6492084810f12438a109d1f90042084c38c927f0daa060c55d836d1ded084e0fc8a2f0d820084393957b1e660954691801f04261af425a807110220d9436a81831dee2aea0fcc6c10036073e3c989ac80371e4c010827f0e4e55ec3c48f33287204541908d2304aa28f400f82130d7a12d403881f90036073a13fd1f90f1e1c645fb936526421adc4d28279094a01d4a4d95f681cb47e40208a2f01ca1c9c38c80af15862a740f18aff15ee18a44db8a2f0d824d9499086b704f207ec246839b0a1212942808075030e1d445098945129e05ac0788b1715623d14214881281cb47e45fb80150f1e04540724251959e1b14569408d8472089a020c27f011a1e4c0208ae883ef2fdc39582fe80831b0c046879315ca0234020887717ee1cac3c983cb079a4c3c17f82ad0e9625443df894d182e251c5ec86c1157201441d08aa707b20f7c1b281e10eea168c5ee853f07fa031432d9441042e3aac5254041811a1e4c020413784c61b0c0c1404184fe01044d64107959e1b0c56540418172094404686c100421e4c25d804111de0ca4a1c93ed06423e9c9a395cf020e1e3c98783fb02fe3a9402882ad20ce05442d180c5007e1d2c4a38bd92aa1010604680b90d821e4c02088d108360ff4afb85a328c200fa020c08d01721b041288793004212ec0d2804103ee1a0c11b8aa7007e1d3c4a68c171e7a292a020c0b90d8202341288021097606943c9872d0e56005433a8327008205fc10b803f0e9e292c55381371299069632a83f5193a03043ba92310641023613f80970d8202e40d2878905fe0e2c5178329079a1e241e58bf700424c3c25d808d063a0b8c05e83fb089605fc6c5822f05f202bc29089b087171e241e683cb012e1b040108a2f261e0e2c212841f03c629545588751129a305c45585331ea63f1220fc3a107ee1d2c4a38951181a1efc410876107b10e2e3418237062e3d7c10b841f07ee1d2c4a38c0d10420cee2d3876128c906960d28251871641dc95a93670029069605c827f067609440d29401015d069619d824f145e08dc04b86c10f1e1cac33a86792156341c32b943907fa0fd410b804d0082030c0ef80af0c461894244841f07ee06943a787612a7e251a20fc56914a90cee01084bb063e0ca419380e90d820cec56981e30ea23ed44a689450ba2305c080878f0a9e4d1c2128a2f008219fc0bf86871bed0cee04b802129a21e3c37e83f70e9e251c60688210b4e0cec54643f78d8a098a13fc6c10172) (q (ReplayFast.packedGroup 6 0xdec0658b7288a70f346e78a06883b0eac4f2441389b212e21dac3b513de3b2c4b5862d10c63af4777823f04950fd62d38ddf1ed90f4e25586bc8797169c94443a389661ada1abc2810e521ae2191d0570f55001e0038166863712c4165d1df011d0b1e387890c82271c8c08942bd8d6e12ac03a42af979e30ac70c89f884bb324400a424b81f603e402941f98c521c1c775417d82ea04de948808e8257137c164411389621ada051ca87012e2a7204cc1d1007e0e8c1fb81e304c6028c04c81130f26287c363812b06ea05f4524412b8d8200fc1d1813707ee078c13180a303aa02640898793143e172c0c486ff0c621b1c181812b0b761dd40be8a49261619e41c781cb00ee075c729842f1b2602ce6ca890b28fe3dfc05985df17b20ec416882d319aa0ffc02940778836149427384a713020d8c0bd8077002a092c16582c682fb062437f863103aa0a1c6cc896b12da34fc42489311ca60b7416d95c52c0a00344618fb082571b0401f813707ee078c13186c90146075404c81130f26287c0c486ff0c620a1c2ea8b3d1dda25ac4b489731a7e21c465b81d702561dd40be8a4903f20b7416d85a90df20f320bed30b225a106c29284e702fa007c75b412b850e168c2e181f90b1229240a98e8682270fdc0f1803f0f261b0401f83a3026e0fdc0f180a30132044c0eb81d50256170c12e87750512023c00f84510543196c50f8d9306aa07ec9958d130422072c702873521160d8c15594fb02a6167c07484e70a2e1d04497892b126a25cc5e7915720d6021c0294289a79a3974328808f049e344c295821484bb00fc1fb81e3143e0d5405186c1074604dc04c811303aa075c131825d0cb60ff450f85d5050e2cf43c08d6f12d606ac6f48c7112e60f342a08e691ff602ac22f87a30c722124103820104c1097610b8a1f03aa0d5412e412b943e0d5405181d50d8200fc1d1813707ee078c04c811303ae04ac32d8217143e09742dd87752bee4c2c195425d967a35bc4b58c7112e639a422f82668257028c360803f074604dc1fb81e301324934089c7930d0e234472e86570836105c21281130256023c3c98a49143e07541d4897a825708b4195411386ea4c2c3ba835d05fe16ec2e285f90185026609b83f703c60e8c01f86c1012a0264089812b07a61a1c468824f0cae106c20b804304ba292498580c306c1097619c86c106564ed40078dff0ee904ae0898a1f06aa098c0518099026e0fdc0f1803f0312172c095852303aa09742d185bb0c22175459e896b12d225cc4388585091a3dac28a425d949218c436482870d821dd4896930b0396106cb9d848d0946175459e8eed12d20b441698871122e16142c686ad0b520f34404883f02ce01f4137412b84c606243188113143e0d54051803f0132148c0ea86c907ee078c09b82870d8204ac6cc896b12d234fc42488711da60b6c0e595f70836139cae2848d09461754506412b84c606243188113143e0d5405181d50d920fdc0f1803f050e168c2dd85d503f1044e1fb887703c502661fb81e3007e1e4c36083a3026e0fdc04a803f0606078c051809903aa098c50f83550256044c00f824f034a09740218289203e196a12ecee50655069612789071ef612ec2dd84e30eea0d5c98582150a42419a089ca1f03ae1b1c36081a50226023c2138b3d0f0217544b581ab1bd231c46b790bb08be116c2d18541225a02ac0e5852904cd06960eb86c1034a196c10b8a49143e4fec6cc82a1065625ac0df89730652023c117cedf23a906965248a1f0d8236641d489710f7e0fd41179222825b16a40ae83cb0a7904ae18180990af2195c32a812b27f60694195412b87ea327420e912d1d2d044e712808e813307540eb84e90126098c0c486310dfe394c2178911121e36dc426896d0ba21e4c50f8099016616ec08f877503a64d7c6cc86271492148498540b38dfe18c42178db71ca62444426854f038a243c4b69271016643bc58d40a384c600fc1d1813707ee078c051812d0bde044c29185631d26043c990852f009a007c241848908361a1c3c984b927a1044e131803f074604dc1fb81e3014604b404a86c70d82075c1578793143e0d5415e812b07fa044c0e5825d01d2043c0df804901a637d212ec5ef2a720fd412e41138f26287c1aa8263225a044c52495390d35044e0eb810f037e1e4c50f8355225a2924191922706361dd40079335083208540894323842e0a82095c793143e075c360865b0caa085c0d7953901d2043c0df80490256072c89682a1149104ae069812b0ffe312468b42bd9bfe0af4ac19320857b170c92642af8d660e840eb8137007e028c2f783a304c60fdc0f1812d0d8209740fb919d143e198c33a82af01d2043c18c8113037e494402481cb01a604ac3fe8bcf1a150abe2f785610646159c9fd8413054d09760d7865528b6107426e879327a104b6212844f088a06243c98a1f1ada075c0c48a1f1a1a24445d686c1035e04b40df91fb1f89028e13186c70d9204dc1fb81e3074600fc36082af01460af412e8453084a18f42268677064e0c7c2388113054e4cac1fe872684bb075c212825d0cae195410b83fd08e22ec40df42bfa7da1c6a15ec793143e0d541318449031211642128a1f1a1a34fc497890f12da43bca3f8e3d0e820ecc2778d36814700fc1fb81e30f2604dc05194e507ee) (ReplayFast.packedGroup 6 0x24c44a38c492b6643bc61483a10c421dd498584bd0eba2ab457d85f70d4e17aa3aecc290669137e3a5894502022f3c4a68931128e31245ec875d09be30142a5878715462b3c5b883348f0f2cf42ea91c70a0a021c8e282b71ff617dc5b887dd0d7617ae78197568273197c3a589510f7e25145998bcf129a22ac60b8931128e2f6400180290bd604e45358aad159e17dc70b90ef18561f4c4fc87dd103e1ea43c38303024e023c00f81fb0af2093c0d2824926361bf42c1825e8f0f385c2fb89af28562a0ca2e8cdb1ad61524b2f9035149904e601480030e9617ac2dd8945179e253449887011a160e843108775261612f409c8a6113360cd409ec8ed0e8104e63a58945179e11ac2dd80291a3e174468583a10c421dd498584bd0e02000c2f5894d12621e1c047824f1c3e0c7c153813d027254123c3cc291a161bde29a83359a3e342c0e387010669188660887710f2117ae32f874b128a04045e7894d182e24c455f8e8d15422ad4685894912ee30ac87783a114ee1f743d4808f03f6387c12480e904ca1d0422f854e89b327e406787a6824f023c2dd8c110ee205d41ae95ab0bd23dec27140038052000c50f81d506aa026491d8126833f47dc0df41278132074c96b8c26800700a43a5819f128e2b1417b8bd90d0a44b45598ac515aa000c5b88b070e9625443df89450202253460b89311376251c360876f1822280c0c38127151223246f78cf90fa627e440f87cf0b26136431b87a701f2153c22f845b1c2a099c0f48cde89b325344988a03129e447413b84d8824f12ec09344d9928a04044dd8a89119237bc173c0370fb909de1ff8497084e204a001c74b129a24c45598ac5160e0e3433c81d30d821bc4608958b140607ec6aa80c501c22324011800314ad067e014819f29721d2c4a6890f217e25145e78931128e2f641c695b320820e840e383b106ba074c6028b3d0bb22a8c5678acd13f22dc48298d0d0e821f3c2d490ba83a71e1c33c419f8e9600a40cf827680070ffc0018c42833f25145e7894717b2188426f84bb0d0a049e1c6912d18224284045816f033e5124b6683f903a6049a13bc74b128a2f3c1c685bb0cf21bc460881752b16309c1c58d5507420bec0708c2f0efa1eb415485d10dfa4d4c689850909c500a619c875f0dee1d2c4a3894d11fe2f644878029071a13646f690bf05ee4b1c173821705f645dc0629115225a335c13b832905910b9e3238d19006900a637b874b128e23fc2f58733128a2f3c6248bd90f8200a426f8c0505ce1d147a58f290baa30ac42790ff1e821f3a173c74b128a2f3c4a68931128e245c47f87b7223a00d468c82e727a500a63a5894711fe17ac62480290e8a18aca818aad157e17dc28f47c18dee1d2c4a388ff0bd61ccc4a28bcf129a24c44d38af315522b2c55d8f491f9a385c6158335a1de17dc8298c7880531d2c4a28bcf129a24c44a38917189223fc3db8035003234642068029052a0cd426887b9944228e23dbc647044a08740198aad197e2afa019cd1f1a161c0418381c700651cce10293fe8def060c04c826303ae287c0e88ccb06aa426a26cc74b128e25145ec8bcf09b2168c6ff85bb066a081426f9115018a390c1d091c71275137e55f8505156913661c6877519ae09dc26c832909be0bf404884bb0179136666b838d0eea0be416482fd22ee173418b84d889bf0ca4047818121d90b26b1696f9214109de1c687750d821d2c4a887bf128a2f3c4a68931128e2f6417085ef04ee1d147a5862b160e2ab4a158abf15064f4c599830f2206442c1578b6301f23b0213bc74b128a2f3c2f7838d0eea1b044a388ff0c8a191c10282170c420bec8bb87ad0e66335c1c687750f6e04fc31384df05921bdc04a808f04ee0f5a3dbd62d011d1eb60a181d28bdf2bcc57c85ef14fd1e8628491388f3f4b8c12f479d8d8230443528187214620fc3e646bb85a21aea3cdc1632e491e661d283d88407080c00687a712421c5439e86150dc51e5e53e8ae71de62b245d487e3163d17962df83ad038a336a2dfc5bf0bc91e5636b8cfe87d33a544ac400980120fa450e479182ea0d723c5c46113e51e260888b01263e2c1a3c3c17518211e161418e3b17e60e842d991c715662be46648b008f0721ec1ec4781a38e2f54566475d94c229c42828a6a8eb32fb433b4757979e3e623aac2631a1625b4498874986aa026439e47338ba251aa396d365096900ce0198b868e5303b45a7454b8ea625140808f9115662b54215c42b0ba6152a393ca5715122a7c67d8ad48e3b1f2cabd8f2a8e3712d435f4713978e192a37ccae923322b9a35ec3a123d63d8a359c27716fe208c2fc469bab56387a33bc677159e469c5474677a38e1414a5f4091803e428400e80911ce6208a331c753128a2f3c310c6110baa51aa308cacf14f217be1d78d0a8b832be45ba8b008b3f2b945ba8ae684270d1c00dc213003514ae52483a9141513fe49683a1122e4bfc8f544d9830242d411944b987523e5a259c6290e122f0a253c9431b861d02229c7030e81032e50f8ab30e962514080894d182e24c42a38b070672114c0e180cb0e0612542e9842b0a3213fa229c3a1160e0aac50182b30d82097c10b817f0976030c2ce40cb943e1d2c4a28101129a24c44a38c49137627e43ec887b059a33e478a87a701f215342a78f0308a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c44a38a9f137618f417b8ad50cbe0a248298fcd07320c0c3a08519011a070c1d287dd13f21ea43e78f0108c227da046c74b129a24c43a085190e7a1b047e6905312a21efc60b894717b230e48858fdd07b21f3c3e883df06ca206c41385210dee27e40f4826b0fd2023475545218b761dd21cccbd9143e2a7c4dd8f6315120b5467c81dd22163c5459c42898cbe2b5450f8ac50e9625443df894502022ccc4a68c17128e2a7c37e8f7d0e0a0a2418180b30e2e0e840e187d30fba207c3d48f010092295c1cc84a19eee17dc1b3884687330ca447783990642170c37785212b9e12843464717943e1d2c4a887bf128a04044dd83d907be023c5b885ff10de1bde2eb8335836e3ed2144cad517b2287c54f8f630e4e2a2408f82d5221637ec0ee87308197032c001870105120cd45f694f88b2b16a489a43358a8e1c0422e874b129a25144988bcf20a63f34685877b2caa366487783a1038e263c3a085191312178419a87cf14b616a47ec8cb501a2290222ecbed20e1032e001870101960a2604c8bb71491032e00180350e021d2c4a28bcf29f219dc83887010e9625145e7877b1a16071c4a689311f9a0ea482990ef131e2a3c6c9833513f2296c3e7818713ee023c60883fd265502ce00f824f1a264c6c21293fb08ba34aa01ac003006a026450f8a4903a20e5c0c183a925ee27ca01ac74b128e23fc2ca8945179e251c47f94f90e02342ca628ccb20e1000e00180350132098c50f83550a5e032c0e58263143e0d540eb8099050e02cc3a4892f125a24ac69f8bcf0efa1a8c1d081a503121a9c78941a5a642093c0d28e1e81970e3450f81d701661cf4497892b18e22f3c3be83a106ba3f64b7c81bf1b3e45da059ca1f0686392c6854035800600d44d78b07155a2afc3a58947129a25144a88bd912622f3c3df80cb15e614bc5b886a321de02cc53585f71f221f4c3ee9757103e0de41f081e929ea408c1ff86ba81671a1489680b30d8252e439e40cb806a2afc556874b128a2f3c4a38c4911fe2c1c4d7875f019629ac2fb908f0a3e2dc43518f911c4d032e01a8abf155a1d2c4a388ff2c264f4c2d180c5225a45dc058c6c1042e3d4201ac003006a0a2453889bb158a2acc2fb874b129a24c42978b7101622a2406590530f9a1f3c40d88bf15662b145b8874b12a21efc4a68c1712624c8439e87410d82146434b836507b206e41f0872f03d11a5e3ba8dff0b8a1aca065c6fd264a4c840658d1281632dc43a58945166625344988947122e21c46248bd90bee26ec2a382cd19f2447478a80b120a6009c338911506ca4c22058c2cd13761c0c382869d0d3e1a5c2f2858d0162283c78187cc816302c40de8bb885131c0401a80030f221bdc4a4874d14ea251c4a68945122e24c44878bcf1a1643bc14483a1155614bc3188c1f013e11a445e8fb08def14bc3a58945179e1bdc144874b128e2f646028945179e347c2ec8701129a24c47e6890f20a643bc19a871714d21f346ae85a921761d0237bc74b128e2f646028945179e347c2ec8d0b0e0225344988fcd0ded1e4638089971542297c4a48a770e9a311c4a3894d128a243c5e78d0b0512071c55e93e70d4e223226fc0191576297c31582a18e9a34544a3894d128a089410e891712622f3c019403580060ce41c682a1006a137c5628ab30e962dc44a3894d17b2245c498890f0d0a44b43608c110f224c843c3824f01964c4c341479193764c9458090530c621e749f54787a642355411680e105520bea39ac74d1f22311c4a689450bb624c45e786150e671d048778d3689bf137c380869b8e96251c4a68bd9126215e63428db12259137e380838d129229dc3a6894d128a24c45e7873d1a161b041d0912d1fb20d746ff96f91c8500d639980030e02137c2bc8aa9006a25242548a748af31d2c4a3894511fe2f3c6658d0b0bde0e842aecfd905f1137e38080191576252453b84a98c560e343a68d15128a085c5e782fb095228f2150c52f00050a26990824f01961a0c37e877d074254e40d2c31f0273043c15340cb889e157434d40b3a25a30441c693212942355411696cd01c20bec61382a907421df470680298dfa4672001c0cb0132098c50f81d50e0248ec0658a1f03ae07541318d930132000c0e581390196287c0eb81d503a2098c6c987010006072c1818029031218c4604842f016500a62dd80cb03a207540eb8029024e023c3ba801f0af20694985845105120a8209cca1f0e020d0c10f877d059a25ac4b4896d1e2a218c67c893119b6440c12540cb800600a409c8a7113762c1c5628ab315aa1d3c2fb89510f7e137c0658b710e6a1d762eb92051f691cd63a789510f7e2514080894d12620f7c1ec836506f21f3c40d886f03d21cf469e86c11ca117ae3a789510f7e25140808b33128e0b346f78cf91e2a45cc59c44df960e1d3c4a6893109be2acc229c51908a5137e2dd874f12a21efc56a8ab305ee2b1458389bb0672137c5448127011e1dd400f8579049e06941b2931b07b21cd40dc82ab10f5137e3a7894502022ccc4a68931128e17dc16681dd19f23c5426f8fcd20a62ce226fc70510de2cc43d380f91f6904e600180290e9625344a28931121e2f3c26f85bb027242fc9b194b90bd62a8c5678acd13363f343188a27066917ae3a5894d121e42fc2358945179e52e44bb894d121e) (ReplayFast.packedGroup 6 0x2aa4551844d9e522d34394854c819738245b8844d0d6e1234822858d019602b49e9444d8d2a2c8c5a8835d02a6022c9ab858c831b10349e989f71f26284c0c6440b956a2a3455e85491cd2109416140238006008c5e986e50dfa1ae435b945b1f5e0a6c6ff8d3a8047008c5e9437b8e7a1b640accdbb0e8104a62dd8549006b1c94391801502f6138c25586af2619008e011874b128a2f3c01a82c700060564011812915521d2c4a887bf128a2f3c3838af1134e151c38786fd06f6032c226844f08162a545de8b710bfe46aa205cc1517e60a0414180150786082a1bdc2c70e9625443df8945179e269c2a3870f0dfa23ec54a8bbd16e208e2094c74b128a2f3c01a870f0e1a0b1c38386fd06f6102c3ec85470252264c54584d3977a10f63a689510f7e251c5ec8f290bfe56dc1ed85a9032232d2205c7b511861f642a3874d0252251c4a6895113262aac5ec89310f7e15244788a431e520f64200819b22691006509848686f71c3438782c70fb21c1c37e837b0a8e1d34094894515162aac53a8b3305aa17f21bdc70d0e1e1f743ec82c70a8e1c1c37e874d128e25144a888ff16661efc0948993155629d47958dff0bfa1d1401b84072df504a63a689510f7e251c5ec88ff081a2ef46028b7113ee1f3c5098ce51ea1008e00181590e0e1bf43a58947129a25144a88bd911562f3c3df8023134e2aa456591c70a92385c54a82c71d46032c21281291a55032e0c08fba8047000c0ac80cb0e9625145e7870700461a8c70b8acd011b023c0c08d4280471c3c38686fd0d2a1d7c16384010e9625145e7894711fe0dec42087d90e9625443df8945179e251c4368bd911fe11ac8e3910b1426102c54585532b6e017c207827100460234322440b9122253449896131b9e16da200c74b128a2f3c4a388ff087a0dee2008aa281971d2c4a887bf128a2ccc5e7894d1156251c5ec869508160dec16380cb134e2a545548acb14fe0b54751812925c10dee1bd8e1714f10dee24f88b281971d2c4a887bf128a2ccc5e7894710da2f6447f870f0e1a0b1c0658a8b154629d467d8dfb22161cc2065c7d9080211ac1bd80cb14e5102e3a58945179e1bf4205843d1595102e3a58945179e1bf420586a30a91127e2ef80fb1f69102e3a589510f7e25145998bcf128e2f6447f870f0e1a1bf4163840b154610f68e385488817103444887d90ebe1004235910b17ba471c1bd93d30a3e284c2db8a59018a3d4425e94b4880310344cd8bbd16e227dc8ba87ce86f711ac88593d3142606b40c6ca05197d05665508abb080205643a58947129a25144a888ff11562f3c3df818d151a00d42a3870f0e1a1c1c16387dd11420dec28d8795081618b446b437b932e08e20c6c6fd0e0e15247958dff0a8e2a844cb870f0e1a1a5401a82c70fba1f6444787a911421d2c4a3894d12a223fc4388c1711561efc1bd862f0c5a092421e92a107b2126c24f819b031a162a24fcfe50f9d0dee4cb879507b2127c0c3837b164644b452f449f94261f3c6728d1482b32a844cb870d0dfa1a543af8ab50e96251c4a28951179e1efc8e385bb0a922a3470b82c70d1a0af40c388ff02b21e54adb42bd96460af20acc891111e21b43a2862d140a127c0ac805d0a361b5c20585b509a505662ff95b702b20d2a346c0730dda57dca4644018e0e2af455d8aa1132e1d3c4a3894d128a25444558bcf16661efc3468401151a0b5464a83bd084a0b1c950823888031c1c55e88ff15762a84387870d0dfa3cac01a8dff0fba17f44cb8745006e1004b7d45fd830217f2346cb33179e265c37e8ab5238e152454682d51dde385c44680f9140a0b1a2a4cf2b05130a24255930b02fa01d2250c53b264209f439b90f485ef344c04742899712023a135c6e50a420b2c255930a806b1a8c2974003800600d41318b07155a2a6455f94bf0e9625144a88bcf0f7e43bc61983d907be064c1b491b92eae1f4c2048617103e05a40f442398bfe0f62094d10b0a9240d4adb40cb881a30cc8778e1713ee008c04189f90fb2284c4228f51197e4084046c7451fb6281201ac0030196287c4dd8a9f158a2acc3a5894d128a253c4a88931121e20143df808d0512414c7e684a1006a2c04318807b17964fac214823704720e841d383a513f21f3c2fb8a711fb20c9c52b80e901a2079c0944239937640140c98b170f9900d600180350196023414484a106062acc50f8ac50e9625344988fcd20a625443df8c17128e2f6454f89bb0cbe01443a0851904720e9c1d287dd13f21ea42ff87cf1e020f840c88195221d08e650f874b129a24c43a085191f9a414c4a887bf182e30e44dd863d1fba0f641ef819305ee17fc3e8807d04d61fa411c881b104e07a41138eaa89432acc50f874b129a24c47e689510f7e25145998a9f13763d8c54483999bf60b543a08953047e0f7c28c85ff061227e2144c08d01962acc50f8003158a1d2c4a887bf128a2ccc4a688ab182e2a7c37e9325168a1c0c38282890606014417b83a1074e1f4c3ee881f0f523c040248a571fb2128217bca1f0e9625443df89bb1fba0f641ef8a7103c214bc5b885ff13f2079452b8567021e4842144ca9f1ec62a2416a8dfb1a1208dc341842512a63f7411d83df03260da41848731202627e2046c0cb1566287c0018035158a1d2c4a887bf128a0404599894d182e)) (q (ReplayFast.packedGroup 6 0x147c88e815714521fb20c6cab315f22b143a58ad50cbe2a7c4a28b33129a22ac34a86fd2c3603fc544808d09760dcc16140ff85aa39b40ee8b568197008c1028af9158a2acc3a5894717b2000c0c6847101960e8407f829b1e5208d41188726846b2b14b0985a313ee4f4c3a5894711fe26ec11a841081ff032c0c6820515f22b14559874b12a21efc4a28101179e25344878931128e31245ec88ff13762b54593961313ee070c06285a3006a3ca407f8a8904fa29c48478cd5178a033c3d98a29103e34640f482e907c103fe1d5854b0b69032e1028af9156603fc065447195f22acc3a5894d121e2c042e0862918ba28cc36c86d71a3210a410b81fd27a60314013917714e103fe562874b128e2f6447f89bb05363ca49e989f701fe08c4208ca71178a033c51482231a3103fe56296130b4627dc9e985470e962514599894711fe26ec54481ad046a29c466d82cd178a53d43fa8a2901fe3464174876c846b0e34896823511f50a6e2f381288197063419c820515f22b14559874b128a2f3c4a6890f128e31245ec88ff13761d7c56a8b272c2627dcabb80c50b462c0401a8f2901962a2413e8a71211e33545e280cf0f6628a440f8d1905d2458c37b81e881971d2c4a38bd91e5225443df894502022ccc4a689311bde1cf41ec86d910ea040c1748d18806b00d4065418d840a2be45628ab30e962514080894d1156251c47f86950dfa586c0c683a11c124c840f7c2b7158a26ec56a89f703862d5c3ec8a1324ed06365598af90dfa08140c681ef05361704360814885372b143a586fd12a21efc4a38bd911fe26ec2a48f2927a627dc1188a71178a033c5148d1905d20f62118c38d0aa107be1028af9158a2acc3a5894d11562b540f78ab315f22b14b0985a30e96251c5ec8205164e03144fb8ad5031a2534455961b0dfa25443df894502022f3c4878c4911fe26ec34a865f01963ca4118807d04fa29c48478cd5082109f61c6912d22ee1e1493442318e3e2d5c4928923136a175c3f78bc52a19063654492c515f22b143a5894d11562b544fb818d03df2c042e0842f0e724aba0c6c74b129a22acb0d86fd067225443df894502022ccc60b894717b226ec34a875f0cbe032c7948def16ae0f6473682b5059a3f9443a40cb9e5604a415e85ed0bd20e4402ac1751445008e001802307660ea41d883af019601540c68a8d29aa2a2c0f784710e9625145e7877b12a21efc4a68c17126218f434a875f0a5e2dc42ec873d0fa61f74041881f0f52247c14d82970dc507be37286fd0d6e1ae4a2d8faf04224c820c6c0550006032c3728023074209ac357818d0a764c8413e80151c1207bc15f93e8831b0ebc1d883b314ee29d44c5874b128e25145ec8bcf0ef617643e989f90fb2207c344874b12a21efc4a6893116e214d42fb87cd0b060de40c640558006032c3728023075e0ec41d483b30d2a1d7c3a5894d128a25444988c17179e1efc02a94d5151e2a2c61587d30fba020c40f87a9123e08c459e852106ca0a6c238c65f035d0a6e31e873d1e0218541f086e300922412118c6e50dfa1c1c35b86b9152e516c82286831f5e0a6c7b340558dca0ec41d983a104d6015459e877b156a176473c87d313f237fc40f8e6b225a0d9453085f70b0606361f095f51a1d015637283a10dfa382435b80551e56516c61382311f5d032e01183b107520ecc00180cb031a11c45468a9515161d2c2068947129a25145ec8931179e1a34297447187420ecc1d883af019611c43a58947129a25145ec8c491262243c5e787291cf237fc38b852f0ef61a9c60285d9155229743ee87b50fb21a3479488c3080e100435d8f408d4f39e42978dff0e2e1d2c4a28bcf129a243c498894718922f6447f85470ebe52cc15f89030e5e1d2453385f70d4e2dc47c8809f0f9a27e41bc858305d51d2620684b30d1a17843bd472f95e229a420685f70d1a147a394c547075e0ec41d98a7f14ea103434685e702521dec9dd85e10c52289a238ca770e96251c4a689451cf231244878bcf1bfe1c5c52f84710e4f0afca59447195762a844cb8abd1952289c353840b8fb227c215fc723057e11c4153418d8006008c06583b107520ecc1d086950dfa1c343bc82c70fb2202c447818d0e4e2a544c78a8b0e9610344a388ff10e214bc5b8840a8e4f000c01183a101961abe37e94b288174f4c4fb80ad142616347978cbe831b52cc54640cb875e0ec41d483b307421d2c4a689451262243c5e781010196102c0c68a95151e263c2fe8a8a831b25140808bcf129a243c498894717b21abc0c6899315522a8c53a8b3d0b7600d45558629174257143ee871714ba1aec88e4717871a0be4a249652831b25144a388ff17b2253449886af179e243c4558c490d2a1d7c73c8dff0e2e2b2c6158b3d0106247c01a8af1286e10bc3a2873d206a1b04371912d1e06299a01ac7250e46063401a4717979e1034346877b0ba204a448185fd0bc212cc56646af979e1abc38b8aa28d5f2f3c73c86af15961c5e59e85488d5f1034144868d980a1dec4fb85d90b6917f62068c2b13ee16d63ec854d94261cf2205caa115762ad48389577167a102c55e81290e4a1c8c0c6c5ed0029032e3a589450202251c4388bd911fe1bf4383870d0ef20b1c3ec880b111e102c0658a95151e263c0c68a8a81970e8434a85490196) (q (ReplayFast.packedGroup 6 0xc02a8023030607441cb81d70536029c055808d81fa023415f814881fb0dd4391844f233902ae0e58a1f043e0b340558df10e8e212c424885d17d225ac15680cba1de0332055c62f0c5a032c5e78b33186643bc3518cdb17c602ac02940cb8c5a18bc46288810a823ca48b98026814f0e3411888fb26420a0c80040558046060c0e88397143e075c143800303aa01541d0834307660ea41d88a491cf237fc38b81cb014e062438386292aee242c47f8bd9111a02c6b0c8b92814f00d42ea8d930fb202340538b3d0dfa1adc0c090d8814f25ac0d58ddd1bd23ca45e2408d96462d4471d835d06b605bc04586b10502005422582c280ab008c0e881d703aa060c1cb8a1f050e1d7c02a81890e0e029cabb928f12161b6436b8bd90a7a1bac2a04055804607440eb81d503060e5c50f800300aa292404685d5025a29240ea81d10972471c4b58de90a8202ac29e85a303063ca44b887bf1bba25ec21392230d8201a47a8408d8046000c0eb8a1f03a20e5c0c181d500aa0cac2dd81d703a20e5c0c181d500aa292404683650ee2003c1ca8393022612ac1e982bd276209a437e80151b3217b44b484e310da054c1a6408d8b76075c0e883970306075402a875f0a42594c3608187030202346a1808e811b29240b88d930932087c5db8df10c5e18b41da824b0bbe3bbc163886110ca2244852893104fa16da02ac28700aa072c01a91c70baa25ec4b581ab084e37746f4897320fe15047948f930f462f1201ac5bb006901561c68055238e25ac6ee8de90a7a15042d180c50eea02c41804055871a16ec09496530bda17a402a40238006008c562808d01fa032c17481c50822118c232c1af29a9118e3728ac5071a4c2c53894f514ae0814084c56728b6106435b93b12736477c084803d0a221582208cac5156607141b283a10e9625443df894d1156305c49884111ec62f742d183e103c206947ec8a57264211dc70f85170ab6155c3134411958a0714372806d071a29c4a7a8a570ace4c8429d81a5280e005411e8051190d0ba607e8003011a1b940118ab30e96253460b893107fa3ebc10b83fd04ce118425381efa6564c82065c003011a008c06541c5a3e639aa091cd7b0e8503f60468023158a2acc3a589510f7e2514080894d1156251c5ec800315aa07bc5808cb71b0a10bc0e282e908222c9c5ee89f708c6119405581230b461464735836501fa11c640c884681fb1fd43ec83ab01f910460118003011a07bc37283fd04090ba60118ad5158a2acc3a5894717b225344558003011a07bc580842f128a04046c28cb7038a1b944a887bf121e26ec17483fd28b62c9c5ee89f708ca1adc05581230b461bf47358c072b8a0d9431a83dd0f5616e2174c023000602340f782358dca08160d7865483df2b545628ab30e9625443df89450202253460b8931128e31245ec86950cbe032c1d081c3040a2a7c7b183a503de2c9c5ee89f7018a168c735836507c209f411a854b0fb227e45ab88190b063aac0f442358b462a7c56a89bb0ebe08d451c836f14e109f628d84d10e8508d637281132bee023c25580b3045a4edc995825d290e534426e86f283df081454f80cb0dca1d2c4a38c4907fa07bc7d785bb042e558c66784ab2bee29c2102cad5158a2acc3a589450202032c0e186e512a21efc4a68931128e31245ec89bb04d607bc5938bdd13ee168c735912d06ca29c466a80cf0a960f840f48819103620743fa87d907560adc07e858320d61aec17541ef95aa2acc3a589450202070c32f894d182e24c434a83fd1f5e085c2a5825f04ce0acc2308b570e81032e562874b12a21efc0658a9f07b23f741b284d514e1032e5628ab30e9625443df894d182e24c44a38bd901962f740abc5a3182a39aa065c6e5158a0ff47d7821707b2099c1b284611cd61a14253408d80462b14559874b129a243c4dd8af9040a032c54f8157074e0e940468b010b8212cc3ec89f71425023606581571ec6008c1028af9158a2acc3a5894d1156251c5ec88ff1376000c046852f1e524f4c4fb82e914e204445e280cf14524472046ca9f074a0e9c7b1820515f22b14559874b128e2f6447f89bb0d2a27dc0468f2903de08d45e2854b0fb107be562874b128a04044a688ab128e23fcb0d81ee82af008c0658a9f040a2be45628ab30e96253448789451376055c58085c10c52104413e8c5c88231d2c4a388ff129a22ac31489451376333413ec42913ee149c509418d8c5255dc2178ccc82af008c0658a9f040a2be45628ab30e9625443df894d1156000c0ab818d04fa2a241748fdd14e10ba65599321049e49040c08a570cfe10947e2427d8e9625443df894516662534498894717b226ec2978f290731063600180230196055c54f8af9158a2acc3a5894516662534455894711fe26ec34a86fd031a2a24990824f030219f20c6d61b0dfa197c16a8dfb1a1239b411b871f16ae1a0c49280f5084a28146664157953e081457c8ac515661d2c4a887bf128e2f644dd875f15aa2c9c0c68157151202347ee8235958a1d2c4a28a9f0aa6251c5ec8f292c26168c59380c513ee2b544dd8a710b9a12ec73386c10db2284ca0a92c30fa202a424687ab1452109c1f7415793ee1d2c4a887bf128a2ccc4a68931128e2f6416a8cfb035a055c79485530e7a3f7436c886882af27dc3a5894717b2) (ReplayFast.packedGroup 6 0x2bcc57d8c5f1b82109454180c714a2043c9908e932b56038a063c0c71a7903f63a68945179e253449880fc8123023419c80908213429c87d88ed081e34da023c56306721164224809101320064b6f874f128e25344a288ff189224c460b8bcf01fa2bcc36c86d70446097c1338237008e1a0c37e87410a2e120c1fe864923de18bc316802681fb1c043638d0b21de0ecc3a088ed1a6d024604880fd04c502463a78091128e253447f8c4912624c0c5798a6b2aba423c8788223204e101c3a2862f004e0bba019ce9500650236011838d011a000c0118107297237b42a3833908b2042413181891a6a04b4685947f0e2225ac4b4896d086e34fc48b8931113e0f3c35290531082428a096c3a10aba0d0a084cded0a8e11640848abf15e62bec3a58947129a23fc498890f0c8a1cec62f90af081e384c28e88a111810426084812997da342a084c3a123d6157413493bb2baa12b2083c38d020e3874084917705f60b24099913d1d2611fc9904109820e38741c6838b054a0bfc29785f904650236360808c820f0e34046c6790d2e4c82011c023011a041c0848b070d862be2084c02300060234b6f801908b2042404c874f128a2f3c4a6893115e63d24363897718561cca084c0990e9e251c5ec8c051892251436186d90dae28845e78c2b21de385cbab408d867202341318a1f01fb15dc0c1408d811a26ec5838ac515f22b54538862b27fe1d3468a8947129a25144a888c9044a08745ec893102021efc50189bd0177101c16986bb0a261f74055c1c3221502360468acf15963d2c1508a60811b02347a48e66811b0234733409189be2afa046c46b1d1a3ddc022c74b128e23fc624908f128a2f3c5ec870f0e1a3a5470b82c70fba1f644e980d5019e1012011c023008a02641318a1f06aa060c0c48a0b09fe4662022c023008a19e40468b0715f24c94af9408da97202345678107012102368a0874a808b008c0228023011902465658949095229e2046c6c12972399a011c38d00060234896867924da168c6ff86190d2e0a2c0118263143e07441aa8183090a075428285d512d221c448b818f170e09a4374402380462c1c5628af91b461d2c10b894722ee2f645b54023871a02441d091eb184e390c8e696f901760bec2218a3d0282120c6cd802281234b6c49d408d871a023450f818301220e841a191eb05f247345df40919416098a046ce1d01221b041c68003011a2c1c57c8ad50e96368c4a3894d128a085c47f8931020245dc17d89f3059204fc0a1814107fa1d0c28b862709061744592408d9c3a0244360838d011a0e848f591cd05f628f4a1587011ccd02461c68dff0b764b9c359809101ba0b22046c6c10006116449d808d0e9625344a2895112622f3c3df91c70e7a1d0c37e83df0a2e0784047824f1a260ac421286270ba23682046c93b08d61d3c0118947129a25144a88bd912622f3c3df88c91a1617bc8858a830e7a127c3a1870f221a1f6402ac8bd0801008e746894914ed000e0018055011a11940118003143e015404680ab03aa062438386e50162072c08480fd12d61df41d084a1068504263728dff0ee604b207ecde903a21b94735930b046a0ff40848cd5037d02c61c6816e815706240eb852d04d61192046c00300aa008c50f808d01560cac37280b128b604a435b86fd14920ea41b291e481631b940f740ab943e029c058945b015502c637286ca815709ac3728faf1776250c9b280ab0b8614c425a40ab8dca3ebc4a193650396085c2b48c0b2642087cad581a4811b000c02a86e50046287c04683a106860ea4524826b097639e46ff8e6b225a4c2c75b945b08321adc06083270cea2ceca41408d83a2075c0ea86e5143e02341958089238e25ec4b5896d12e237a449887bf0156055c29e40ab87fa116c79b87431bfe4892044ca490b76044c29095f706ca0e541c984ab07a64b0c12e82690bda3ee4271821f24fa022470f408d8dca09ac8e3897b12d625b44b88de912621efc34481cb011a14f42d1856907b1023637283fd08b6129c7d740558046074450f81d7050e000c1cb818300aa02ac1d0834307660ea41d88a491cf237fc2978717039602340c4870701fa1c1c05881f9064a17642d48690816318a416882d316f2317448588ff17b202c207ec629106e37cc216842905a20b4c02940ab8046060c0e88a1f03ae02ac0c480fd039618a4383877d12d637741118b9281fb008c0c180ab031218a450f870703a20e5c0eb8287000603f4524877d12d625c46ee8d3f0f7e49dc5c987951466317c36c81fd0852212416e87ab0fa20dac1ec40fd871a03f40b7d12d1bfe04b613d850c81fb1c1c36087bb24ed02ae01180ab01fa0caa094c52f0eea37fc2e19321003e535c13c872c81fb02ac02a8023030607441cb81d7000603f40949321049e49040df812b06ca06046888049084a22241ec412ba6421dd46ff85c504522042094c52f1492287c0e88499043e04a43ba836512a604ac3ab888082571ae4134834910da3072094c5a31bfe14f482588c50c5e18b45e788510efa30cc87786a30dfa014c14f816518ed03f600180550a5e02ac01181d10dda2c8c6ff80fd2642093c0c08e9b0cfe19f409585590aaa26e40f6862681fb1b045248a1f0cbe060c1cb81d7050e126410f8181176e0eec0e480cd0dfa218c6b2867c8157)))) (q (q (ReplayFast.packedGroup 6 0x2a3438682c7111e04a2040c46b1c2e1c3438787d901020b843a68947189252340228a21142502363ec88bd142603b2039cb23057a01ccafb40818102385c3a589510f7e2534498894717b21c3c38687d9117a0b1c43985bb08d61bf400184590ebe04240478d13049e109433e82b11b4211cc2e887790c4e442c91281e1090e02348b1805f070d04263a589510f7e2534498870f0e1a1f6445e8f63244a03b624380918c2e164a040ce17058e2a3475185d1075216ec23586fd0e9a251c4a6894512a224c43df9225010229dc0478743049e0f7c28b82b11e3d020659982d51a1207cc44640258032000c048818303aa009408481cb044a25ac4b4896d12e224c43df8081031204cc74a80ed0ae2088c41d41338396074434a8459026504fe0cf81d482670a1c69f81d5031218a4b02825d1bba5c3409f83b30265020604881d5004a042411281cb03060064001803503a207544b48e9501da047c2ea865f12d631c422c8231010209e4181822304be099c124804b0f9220c2076c1d50baa25ac4b988571bd207440df91d50356034c66a80ed0926144a13cc287168e087a118c459050e07542ea823103a109761d88193046b1cf436c8158846325b4498896b1bd23ca40d5837a844b072c0e8818300321a541438b3d006a08940c441598c2a0562114c9f90fb21f3c509840f24ed08963148977167a43bc61487d90fba04fc485892d2b8a1aec41788531e82153209fc9f9111e1f7431488ff1d2a22344ac86bb080e0fbc32284c5093904260128019021225b44988db10161009604881d503060ce400c80030dfa1c1c386870f031200d47958dff027e08940e881d512d6072c83f89710f7e25cc4318c711bba1c1c387845904520ecc8b389b50446409c0c9825f004a20ac124422992da24c44b4887112d637a40ea85d503a20a1c22c81ab02ad089600180190122075437e87070e1a1c3c0c480351e5637fc09f896d126225a4438896b12e6218c6f48ddd03a2060c22c838d0162594c3608187071a1754143833902ae0ecc4da81bf2892038410f917701f6085c18787450c8d055e387870d058e1f644058055081e169426180ad0a8504fe2ea81d10306116435191c717fe213c04187d907420d0c41887c30e2e072c111813f106a3c0412f804b046e047c171413f850e23fc6248e9521aa281495f805281fb088c4a3894d1d2a305c7c3409180321a543af80fd012204fc0ab89a71596299c3a78945179e2cf401a81c515e10726267917e838b1d3c4a6890f2b8a25145e789771262251c6248bd9185643bc4fc87dd0d76447431a873d0f4e43547c084d10ed5055e09f809101fa006400184590e96251c4a6894512622f3c0ab8a61133623fc3bd877d21de3a541d981a5159a088c3048bc0834b23fc624908f17b2197c01a8f9113f21ed43ee88a3087605c43a28a051e82435406787cf0c8216942a1417197b223fc44686bb080e0fbc324858125b1055e001845908d6055a0b7c4ab09cd055e5e78977185643bc3ec88bd028715340a0c05d1f6104fe07e801917da0426011877d07420ebc73c8d871bfe1c5a048c0fd0032265c55d8ab50122297c3a68947129a25144878bcf167a25dc01a8ca9157a042433441338e82185471c412d8e9a251c624840a821343bc1f440fd8672006400184590e0e1c3438780fd021204b45658af1006a1d3c2ea8947128a36844388bcf0d46471c004c7b50012244a096c74b128a2f3c387870d0e0e04b456689ab1ef21d2c70b8045128e1f645098c49144104b6387870d0e0e0ce434a8459006a1a8c163888f0252266c530874d128e23fc6248e950446435450292bf0f4d04a6351874b238e17544a38945075e2f6443881010899042655d8ab514be2af401a874d0baa251c4a689451d2a305c5e786a317fe020c4188249020f51f412f40fd8032008c07e8acb0baa02c43b78c2f07420ebc38b8a7e81fb024400c80230006116405886c116462fb40c3870f0e1a1a8c3ec80e38e9a251c4a688ff17b224c492c8055081e1694389961f0a85024600c8023156a02c43b78bed0baa471c5ff83a10e2e29da011c38d0b7619e401196530d6205d41b040238cf21bb414440198006006401180e30122287a071c0e3158a2a7c07e8af92be62c1a07ecb0708b21c0c57c8b070c561b0c4dd93ff0e9a3454203840f129a2514498821b0e86147458b88bc81c7038c22c80fd020e2a64a5f874b128a2f3c5998d992b661bf422493211a263254541410797da1b0c38090ef1a160ecc08440fd9d1a1172071cf492c51008e00c800308b2008c50f89bb160e2b1457c8a9f0d8618ac3a589bd128e251416d88ff122e50a43668407162e22f42c9851d0e060a42011c01900460246131852b0305008e00c80230d821d2c4a28951179e1efc33b852106ca024457994c51a15024636194bf07b1008e00c8003004626bc55f8acf153252fc3a58947129a25144a88c2f17b224c45e78c2b0f7e177c1db89f9011b442cadb8047a21a1d0a011c023298a04a2011c4590e021d3462390fb214e251c4a284ef098e147448b8bcf117a415433b88b1223d006600c8a1f160e2be4361862b004643c453840238032008c0018107264a2c1c57c95f3143d006600180230ac6116404680470122026400c96df0e9a251c4a6894511fe243c5e7890301fa) (ReplayFast.packedGroup 6 0x11643a6894d121e1ad431489bb12a21efc4a3888d231a0b5c02e83ad240a0b1202ec709129a24c44a3887117b223fc38a85bf01021e9c2d484070b12062c2a1403580462be456289bb0006006400b874d129a305c4988449014e29c4111825f046e1a0c37e89b90e7a44f40638a568047006400b852f00061d344a28bcf129a243c2a3869508b23e4435190ef0fba2284011803500ba2bc4a3b8bd50c160e8411b855d063e04e4193405d8e9a251c47f8903128a2f3c8778f910d461f6445e87dd129a24c42a3845900ba1df41d0855d01da02ac18187a901c61d32076c74d128e23fc3ee88a1129a243c6548abd14be317c7098d5680bb1d344a388ff12063e444a28bcf21de1a8c3ee89f9111e0ce44a6893110e22f6422c86fd0e0e3e74076815700ba16a42c485850316126c203854281db0c0c3a687a90ba202ec071c0fd14d102ee2ae83c3078200547498523088a043c28a839b071100d63a68945179e151c01a8a7f1b822bc201ac74d128a2f3cada894711fe240c8778f910d461f6445e894d126200d43be83af277629dc055c141010100d63a6894711fe240c7c88945179e43bc35187dd114227e44a887bf166631243838f9d0ef210ec540803514d20b340b88f4119b648b450280eb0e6100d63bc874d128e23fc4818945179e43bc7c886a30fb225443df81931426038a011c019002e000c3a68945179e029c011802d0dfa36fc15f402d88924672011c019002e029c001874d128a2ccc5e7802328d2299c53f85d1075e217a011c0030032005c05384490e9a25145e7852f21de3e4435187d9117a27e44058339129a305c498894710e22f642a3845900461bf43bd877d075e14d453b898b0349008e341823708ea1ae496986bf0d82061c2468487020e103c2d287a4802f008c00b8a1f15f22b543a5894d1262006401680350e82024627684ef1b4100d600c801715f2008c0168a9f143e2b143a589510f7e25344988003143e26ec22c808d046900b654f8a1f15aa2b143a589510f7e25140808b33129a24c44a38bd911fe26ec34a800308b23df4016803516021c2c0468081074e0f7c0dd8334811b0dac1f08191032a32d2040c7d90452017c02a40738a4e1f3201aca1f15aa2b143a5894502023df44a887bf128e2f644dd86950ebe197c01a8b570e3e0e9c0dc89251246442c2ff8a13148d00d650f8ac50e96251c624895514e225443df894d182e2f644a289bb074a0ad480887991eb2442c1ef8fe506ca085c10d82fb06020ca40628a57164e32d40928407081e144c51c8a2d05ba1f5a016ca9f143e26ec7b18a8922160b5407f81dd1cda055411440238672005c50f8af915aa2b143a589510f7e2514080894d121e24c44a38bd911fe26ec00c800308b2008c0168035160213043148ba125be09040ac80ab10f6442c1144035943e2b143a5894d1262251c5ec89bb0006116401a80731e520dec2e990d11b4100b60018019002e2be40118a1f15aa1d2c4a2894d121e251c0168b010c521ad4040402d8672287c562874b128a0404599894d1262251c4388c4917b223fc4dd800308b200d46f78f2900e60dec2e988c904b6368436086d9142603e427984310162040c40487a314e2059c10e802d2cea161a039c035158a061c2d48b230a7e02c406a8a7080470ce450f8ad5158a1d2c4a887bf128a04044a68c171262251c5ec89bb08b23df4039808d16021c2c0488a7100463ca404487d910f6442c02a40918e1618a450f8ad50e9625140808f7d128e312447f908f143e2b54562874b12a21efc4a28101128e2f6447f89bb223a3a5405d964b164d023619c8a1f13761a543af865f006a3ca40448b57056e0ad47ac910b07b23f9411188748113070c3ae407382022ccc5ec88ff137601cc58086290e1602060808a1f13764474326918d05ae18145388a091bde008a039c3390d2a1d7c32f80351bde3ca45ab83ab056a39b41ec8193218a1d1443a802585263c8a00bc081004a005c0ea800308b229246cc89710f7e25b4498896910e20ea40c182870e7a1d041ec81930d821b641b281590a421dd42ee84eb1749005e04081d5004a006400186fd0e1a1c3c039896b12da25c449887bf12e637a452483a903aa07440c1828708b2022419583d903260d94046813f0652005c17d91cd25a502363ec80551426011a044c8630932087c42492e10c5e0232039c70f0e1a385c3ee87a914923a8c2e883a9238e1c1c37e8183003202242dd80190312000c181832b00e6023c1ca81fb1a26093c124867d056211cc31381e1039a4acc1ef8217110a31c412f40898e1e1c3470b87d914920ea48e385bb0e0e062437e81d1050e000c22c832b00e602240c386c101222314495804700a9024610f849914922ccc2a9882f25c20236316824a8103009400180812c5202345478d9912d630e4287408d97da11646cc8e170ef61df44c785dd07621f643a588bd129a24c40a14081804a020455d8acb17da2a54a628e17058e269c3a589510f7e08e43a5894717b207240484081804a000c040932f0e9625145e78f9d08d6116470b864f0bba1c3c3bc874b12a21efc4a68931128e2f64885808c810300940408ab50e9a2f4454783a90e1e266c3a689510f7e03b4084c4d3058d03b654783a908a902065f68e170cbe006434a800308b202042ea8ea3241a)) (q (ReplayFast.packedGroup 6 0xc2439840959a1625c43df896919f225ac4318857059a459c66d8d6b1e2a3d0407c87a3103233ba005c0170006002c071809515121d3c4a3894518922ccc083868704e9041e54f861b290615ec538409597da038c1e88f63002e002c37280032caa27ec37e85d10d6e1ae408387810d0e520c73f83bf134a025425a41078dca1ae435b8521095612c414e800f00ea023c4c081a90346536410881df2906046c23d847d0b79038e00b800b0dca000c22c826b0162008c0718b01158a2b545448a710e9a0b344a3894d128a2f644988b33020207743d78ba90fb222f408186fd0e7a07247d841038dca3cac35c8dff13020a3473540ff859a19343f186350f5603e436940e38016005c13580230672000c22c8009018f29e48a98acc8047005c37280b100061a1c468948308364c2c4a1850c80131d3c2ea8d63128e25146d08871179e30ac70b877f21de0022005c017000611640058f63004626ec5838ac515aa2a2454f874f05aa251c4a6894512a24c7c4178f1517b233e44988b3302021efc8858d0903ba03e407687a300bb0f3439e402397da19dcb2a8f6329721c04387805d0d0e26bc5678a8315324ed43a7849f05aa18344a3894512a20b1c417818710da2ccc3df880b108256dc6848dfb0be6017c10482708017005c01189bb160e2b54544874f128e25344a2890f166604040059325160218c46ae866b17420c5471f8b43018e37bc8c68a08818f2a2400c8b3122ce29c2005c023158a2b543a789450202251c4388c4917b22a2458389bb0672000c22c865f001637bc67c80c714e20b343268f411e2a03b407f80e3092a174c12d858d01f20a8a071c3ab01c6107207fc74f128e31241668f41129a24c45ec85eb0d8e443439f40ed8e0a3df443780e38fba1e9c45080f907d6153a063cac515aa1d3c4a887bf128a0404599894d1262251c5ec801700061a243608c110e7a061c1c686fd0e0a3df443787d91032031c1d086bd184e06846aa808b08ea110c34040c7958a031c08f8cee818f2a244dd8a570bea2d8c07980c505b22eac2a7400b802e000c3438a89158a16ec053801918221dc4538800b02ea07c40d880c5161e3bec2a04023802e008c06386630031031ea5c80bb0e9a25344a2890f179e18444bb968b08d657142ee874d128a2f3c5ea90ef285614d43ee86bb263d02ee9dd8bd2803316ec1c681d30cf20d74b1a80192141008e3318003002e029c343802300ba2524541874f128a2f3c68583a10c41029e290828d11a1017674687010e1a3ddc5678a8328560b343a7849f128e25144a88c4916661efc7a08d6b006b1cc491640238b760e349da81d30cf2309cac5963500331bbc61a898d003e12dc27140178046060c50f80030032005c2b18035005a0624383862900ba29246cc896b12d225b469f893118be315c21282371da6072c920816b009a38bc3a0405d830600b40c4862903a20a1c22c852f00ba072c053884903f220bc497896b0bb2176c47e885321de3d0404040a78c521c1c16882f10c12088c5f3405d871a15741ba8e93021e0c64990853905f900d60118183143e000c00b80190686087c01a8a49093201740c486291d923c8202ec4991492287c10f805d0efa3a444b5823710c61f84063405d889212645248a1f043e158c37e870f00ae08dc23a8d451bf614bc2e888630ac20334990935d023e024c08b40358046087c0c18a1f006a54ec0c4403580460d0c50f8019002e14bc0018183043e00d43be89710f7e25ac431885703a20a1c05381cb04462d1c1668f41245a4b042ec85db0e6100d650f86fd0e0e06240538057039608dc11183b92459008e0018019002e1d3422c8023006a2b1457c80ed005a2c0402e84c10a5e08dc4a68931128e4b7c4878c5d0c522a7c4dd8bd9128a154c446811105ba490452b80630b521d04055c4ed02b1017601a80030032005c076802d1602008c57c8ac508b214bc3858629153e26ec3a68945128e151c0718553111a29c416e805d036602ac52b8fd905820f52055c3a70e9a3ecc4a8402d805a02ec05540ed804600d454f8af90006006400b874d128a2ccc4a38a8905aa34246fd80e9046e031c4e18b00818f30fc02b80bb8e4a00f202bc4490d0500d601180030032005c3a68945179e00d402b94c50efa2f5437e802d15e1015e3a68945179e43bc4a6890f1262251c47f854708b2015c6cc877b20e21df44c785d1076602ac54b8e8309f217843ee8081114216a47098bdc815700b44a58c3e80af1d344a28bcf128e23fc37e8707005a2a5c4818f9d298614bc35180aa806b1d344a28b33179e3d8c4fd965517aa174401a8a9514fe2bc402b8d08806b2f543a68945179e43bc599894711fe151c01a8a9712063e7454082d5077a0422055c43d058d00d637e8449187e1a0c074852f046e1a8c18982c714ee29cc4c5843c8047000c00b874d129a243c498802313762b1457c8035160202ac07684c118ba08dc21280bb14e203f452b80c70e7903f60878e93064e56ac99040bb8ac6157405d9241078205ac02687370a461222076cb0115f22b1429784590dfa02ec53880e38e1618a44dd874d12a21efc4a38547111a3a54169805d17160b940dc40bb8aba02ec1e0803c8157008c57c8035160218a43a6894d121e2a246a3802315f2000c00b803516022a24562852f0a8e) (q (ReplayFast.packedGroup 6 0x1206fc00b0166008c0018563002e116402c80e3009a037c4dd8ac5160e2c0499286310e9a25345e58931084a414c3a0851709da120ca78815881bf52e406f809281c723bc24086ef08364caa06fc5470e9a2f546238947129a2514a5f81c7122e243c5e78631183e34046ae823705661ed42f088a3264210dc77284972c5d024ea6180928167000c00b800b004602cc05d8f630a8e14bc3a68947128a25445ec8bcf16661efc13a96551f22193c5ea80df0e1e3e742ed8a81152e26ac1b583691e2e411c3008eef0b4a03ac4ff40bb8dca3edc34388a70e46520c298852f083612d4ab140b38046002c00b8003008e3d8ca138093a9722f4a023c5631f6e1a1c224867f1cba4c8403c80931d26045c3788c111bfe07c40ec40238016005c00180470dca008c058810327d201dca07853b0e6d01de1358e3726160e4420d8eb70bf2501a023c0170016000c023852f00b21164059807713762b145838b01264a29c43a6894d1262243c82987411aba2d24276823702b203f42d48d3d14ad01de22c80768167005c0058003008e14bc02c845900ee2b14992869a80ef52e439a40598d0e279a023c019008e00640018459297202ec3a6894d128a24c44878bcf2d16370454192e9273e342c3a084f90766185469b40198006002c00b88a708364c2c00c404795122c1c580932527c1006634384491d863382005c00b002e000c0238a1f03aa00645248059021206243838d9912da25c449887bf00ee1c1c34a8a4907520a1c31e875f1af2064c30a92f91af501de37280e280b3287c52483a90ea9006602381d5143e0a1c00580170c7a000c22c875f00321a54372826b004602c42ea81890396040c38392d11af225ac4b48d6f10ae34fc43884cb2b8a04e428e84e909d61cdc2c681531fd1006602381d5143e002c00b800301320d5400c85cb031235e41aa80991c96016200cc09903aa1a1c00c8b3d097625b4498873f0a2e01dc784841b082e4c2c06183612c6a010c739865680ef1a1c1c693b52b1618340459449009a13ea023c00b002e000c22c807713762b1456a874f129a25144a8893102021efc0948a9f016604245808047024f2ea404a808d0112049639e87410c2a056497c851d074a3aca04ac70b0e9e25140808ba912a21efc4a68c171262251c5ec808d01121f6440c88bd012a017c1b4848707c20a540f4826704be04943338d2a812b1f3408d81c90e85011e3728a9f0e9e2534498894718922f644dd875f0b76148404a8365001e04445388f4105d6085c7d783fd0a7a0dbc51c81c9008d04260938108816701dc5628ad50e9e2514080894d121e24c44dd800308b22c1c0998077160e04a45628ad50e9e2534498894717b226ec0058017000611643438135276a37fc3068187072a02cc37e874120a6024408d40b38d0e4a5c33d80b318fa110c0f6816d027504d632f8b07153e1d3c4a887bf129a305c4a38c4913760c0c22c811114e2447478a83670c7232c41768799019e1e8c3d387c3105a012c780412980ee2b1456a874f128a04044a6890f1262251c6248bd91376002c00b863d000611643af813502521a5437280230d122c040818a7117521bf4ae2873d0e82185428e8139917e230444986bb1e061b8a094cac515aa04d43a78945020225344878931137611645838139264a2c045a48ba9025104e65838ac515aa1d3c4a68931128e2f644dd84590d0e12ec09c86fd0af23c243a0905307fa02444fb811a82734a5c33d8c7d0886455209ac74f128a04044a6890f126226ec22c826b00322c1c099d325160218c45a48ba10253414c053411ba21a36ea053c74f12a21efc4a28101129a24c44a38bd90c2a1d040ac851d221622f40e182b30fb101de00b800300ee029c08d81270e9e25145e787810c9e1754aaa41278dca1a1c46894830836105cab1878d0969046e053801700ee1b9434a800b00061d7c2dd8521012a0d94007948d02121d3c4a38945189221b45e7864f0236546c3a78945179e36644c78a8f038a2a5a08dc7070ef23de43ed8a96821316ec37280950a421a1c4689483283e558c0d4808f0b32344423683f10c4d029e00b80770dca000c22c826b0162040c37e873480ef01dc3ac8077014e2b3c54787012381029e00b800b00ee000c3a78947129a251448b8931121e2f3c6158e1721de1f644fc88bd1082223c05394b92b663664a5f94c30c624c7cae2866b20a63364103826e814f029ca8e84590e021d04083c6150a39029e343808f045a4a0489340778672000c22c807700122b3c380873480ef000c00b800b0032172c3a78945179e016600c85bb2b660e84310912d0a420e3c9858525083601dc25184e68033049c053400b802e000c0058a1f03aa0d0c10f80191492126402c8263020e471c4b58863021236340e541099492186c3438370820f005c372800301c716ec2908095001e0caa04ac525083605ba02cc2871a1625ac4b4897110c63d1c67c87bf1a1233ec07d80f90f462064122401983a2087c1a18a1f050e005c19c80190dca09ac01180b1238e17540c481cb12e2271402c81350c6a18cc3df80f90b5216948b98c8e80330ce410f834303a2287c14380170ebe026413183551a1625ac4b4897110c625cc43889170f7e02540e580190baa063c692819307b20f7c43a828f0d4a1aa43a284952456) (ReplayFast.packedGroup 6 0x6c034804300ea1e4c0108ae915922b9c5498ba91e260b7400b8ae715d21be437f8b490d92029a021c0030f260e341e2806b211231540858533147a010c96582bb1bae02fc193407580d20c0c001879305c2008432f8cdd008201d4058874b15d22b24549894717b230144a887bf128a04044a68c1712621cf43a188c91406022404687fb10de1ed404187d90bfe230c418881907c254bc28e4075800633743c9838d078a01ac2c890890a66010c51e40698006006c3c980690dca01d4045874b128a2ccc03b8dae80eb000c01080b1003601a437280770f2601d43a58947128a2f645998101180a29f454982d50f2d01d600180210162006c03486e50f260b8419c838d225a0d5c38e87cb0b92168cabd80150e9e08b465a86b7095e12944a380a9018a123403a88710bea061c08f80d70fda2024898408b871a1a4a03bc72102e61ae423a89912556516c0f7904480d301dc058806900362fd429e853f07fa03149908d5528e24caa03bc08b000600843c989a315d229f45648ae70e9e25140808def00ed022e001801b0f2629f457489a3004202c4034874f196a251c4a880c517b21efc04c8a931de6442c04540998f260e342c891771aaa0e2c02180c3016647aa045c2d51e2a245c438886d19f222344a98369011605940b18a2d0682286c3638bb88117162c350835080d3000c00d87930042168c05885a515d21d3c4a3894d12a224c43df808b00061e4c53e89a300d20262045c01b0006168c3c98021016229f43a789510f7e2514080894d1262251c57489a30b4a2b246f7808b15ce01de31880768117000c3c98a7d15d2268c045809995263bcc04c408b80061e4c010838d225a16443788c110976562c726808b0167151496440998006008416a8f1510da33e4446895306ca0da43ba8a2d0d820d4434f873c80d30e3489687871821006e04f8ae50162000c07e80690132027c3a5894717b214fc062894d121e24c44a2961305c202cc1a380e500362b9cb2b8771170902ce001802101662a4c2a98bd90a7a101c29f8c051e52040443886951592035457386291742223458b82dd0f5622d424d858b0316015207ec0990166027c001806905c20084058874b0b5216944a3894d128a268c5498931121e154c07e834701ca2b9c8578b750c52103444680df85ba037a07ec09f000601a401080b101321d2c0598a93128a154c080894d121e22ac498894717b223fc4d185a50b522b2406a8ae70c5206345d0888d05ba037c93b86d9023602543a040df880e1e8c02a40d58006225c05980210e42027425d87710dda2c8c14286bf07f651146bb4099813e2b9404c809f01aa037c55c40e391b61f7206fc9a314fa2a4c77982d50e962f7465a911d128a25442078b330f7e06b44a98a2906d60da43e640d58132027c00180690d2a00842d18ab90b5216944d18a7d15263bcc16a874b223a251c4a6894512a218bc316886d12622ccc3df895306ca0da43ba8a2d0f9a1b041a8883f220609c204cc09f15ca02c404f800300d2035406f80990e96251c4a68bd9182e14fc0629177042e1e7a06fc0b100d2035465a80c522ee0e3400180210e3a12ec11940d5816201a4001838d0f9655ec04f869500421ddc2d185a90b4a44b44d18a7d0d821d2c4a3894512a223fc59987bf01762b2408e80990f1e2b9c2cf83a10c5205544e8918d0a2502ee4a887bf128a0404599894d121e22ac498894711fe37bc464873d0e8602ec5ab818d010102ee1d58e6d0e8a187a04cc38d0f960474965801501322c8c3494099871a3a6c990820f147e4a42034c09f000601a40598ae515d22ae43a5894717b2253449888ff128a2a4c01081cf0c5632fc6028f2919d21cf42038703013102ce001838d078a01ac17c4069813e2b9404f8ae9013e448c04f8003004202c43a5894711fe33a42038da3042e18ac5ec8f2922ee031429f8a7d0b52463403440b19572027e3c98002813318ac29388bd0a3a164a049c4ab059501ee5fc80d680e72f640394077928e22344a6890f128a18148c68cf91af901ce438853f015a1622023d0ed011d000e001827280671b9435c86b71286516c7d74023928a2f3c4a68931128e245c019401980922d6c00c81690a7a43a42648072803310241ff8072802f01ec318842f04ee32dcaba85d713e9002e20385130f5628b42d48c010b1100162d48fd28007000c00b800b000a287c00c805900461b94049832b02064fa4990853b2b5601da011c05903121c1c143809904c618c401181cb0a5e1cf469a89eb125e24b42ed8d3f1092245c44c84971879008e13180990e0e1cf4496892b122e2f3c256877d1b3209a41d091eb149100660028a1f043e00640c4802323e2072a011c005143e00640c487070686005c01186e50efa02c44b58a4910c60dc2011c0050032062410f8343143e500c13140198016005c00180190176011a002c00b002e000c22c875f004602cc02c80050cc214bc049948d013e26ec5808a9f022229c43a7836716e64bb44a3894d01aa033c31a8633189221b449885a10f4e1e6c38a8614813f037c383874d17aa3e444a6894512622f3c1d8809f0e8222f408340df9f062a5a049c05901c64c840958623265500160018017001602cc02c80230ac6037c3c494b92a3a024c3a68bd5188e25341d085d1121e35742128561021e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0a011c00100462bdc533941700022bdc0168bd707c900b60008af7134e331c3a685af0b4e251c4a28c39181a2f3c8a28383146230a42978aca8047008c016802101721d344a38c0d0b1e00043a6894711fe008457f970d015100b600093d5272e00049ea874d128e23fc4818945179e253448792eb161a2bfc3be86291a52307c1d9810b0259008e05980330116000401989b7161a1d344a3894511fe31245e78b33211e43bc0118a870b360b3451d8c331e821f6481387cc804700043a68023160a251c47f8c49211e26dc04d8045005a2ac42fb8cbf0132057a022c0010e9a25145e790ef129a24c44db8ad3008a30ac70b85fd214e1ed430b904e81371d344a388ff1892423c36b80010e9a251c74a8c4917b226dc05487b901ed008e4a28bcf234e008a019c00114de1b545388987198a1d342d785a70b62251c4a68945181a24c45e791010eca1b848778a5b06ca1f3c019809b14b20abc6e8409b811e38ec14185b32b55022e3a7894717b23124606907d0136022c05f411780022bb204dc74f128e1d1408b408b8c5e18b404d808a82530004167841e823b0e142d88f60822f23fc5ec8c0d1d2a223483e806505a6144cb258540817f1d444a38e95017d042e0008629136e52f495f8898817f1d2c4a38c0d20fa3a2c88e82d30a26588c91040878e9e25140808bcf010e0512058cc2b1469027e08983a308a20bda02fc16500a5005e00b8a768047251c47f86c30d9e008a02eca050c8900ce7bb96df0e79006e26b84b4801f1a9415c86aa80071f3c20e89f9047e0c32000c01b0002003c00180b9017e0084019809f13462ae4573874f128e25344a88bd9189221b448b8931121e1efc00280b115d21b9402f810b223a1f8c053805d03661e6cabd8a930e321adc1ab91f91bcd017640e86350f461e9c001800f017202fc31e875f0e2a045c811805d05d5045e001800f01720de430a87cc821702fc0008ae7001e000c05c874f128e245c4a68931121e2ae40108bd9000a02c457486e512a21efc4a2810106061ddc3a2962106ae042c8ca8117159204440e186f707b5045e990853b1fe6005437e8cd11e6504461678ba90f05042e00180bf001e02e41b282e51c8902c600180211346003c05c8631263e4c6437f90531692588416982d1078a11a450d87cd2c561ab2019c001001e000c05c80bf0042027c4d18ab915ce29f43a782cd128e25344a28951223a4c7c5ec8c4910da24c459981010f7e2ba400287af0dca017c01981b31bde1e6cabd8ac902922a4a02fc003017e003c05c90d5019e085c0fa85408067000c00780b9059a1f8c438931f017e18f43af80a7103a1f740199023133201760f48cdf040500ce40680bf0006003c05c802106ca0d9c1bc8e6b02ce1f442d1848f0b150006019809f00022ba2019c0bf001e000c3728721006605cc7ea945a8003000c05f800f0172027c3a78945020225443df80b100023374564811100422534498869500be042c02e41118112008202fc10101223df43a0405d8e9e251c44686391e2a2f646028005129a24c448b805d00be1b1c24885a5221a3d5c4ff92ef177101763a7894502022534498894718922f6402e90d5019e085c2a082ed07fa0de432d87cf0d8221bc39e405d8f4e1e8c437805c8217000c66e80bf001e0084b1083c50b2212ec726859d0186567c0bf4033817e003c00186e50e42568c7d740018006008400780b9013e1d3c4a38bd90162301400289451666312405f865f0c7a1ddc3af8a7d059a000457480331592459c084c0fd0e9e041e4a28b33129a24c4464809d0e7903f60e48d7b06f239ba000c003001e02e416680210e9e251c5ec80b1180a00144a887bf128a040459988710eee33e4000807d00fe0eb46f785e5061e45cc0de80f50679000605880030042003c05c874f128e33e41668f15111a2f646028005129a24c44388c4901fa1254381905300023d5c2c287a3079a0c1a000c0030042301400780b9000a02fc31e85a30b4a189433887d10a820d943d580010eea146437a40fd8006003c05c82cd00421d3c4a38f1517b2301400289451666253449880fd019e3d5c5b985a30b4a0d941bc87750f9a1b0488187d882071d3c4a38cf9059a1d3c4a38f1517b23014002894502022ccc4a6893102061e8c07e83cd1191040e16680cf1eae2dcc2d28379167100ce05f800f00061c847db803281fb1eac3d187dd079a440a06ac6d7081e2f8479440bf8036027c57280b1001e000c059c0b900421d3c4a38c4911fe423c054c74f128e2f6400288ff01323a5488e82d30a262862053c7e311d6223204ece6d16ad02663a2874f128e31245ec8f2921fe3a54316808b804e233417740758ace06fa034d43d271e007c25a404385521402007c00f0037027c01f40199a06062200bcabd27ce4034611400f8006008400d879300d2005c37282130976225c00c89950086186c0d780750ca2106c00785c880eb34e479b83fb050a0304b5f86b880870e340358d688033084c390809d02e61c641c6850b1cf6181a00bc74b0006006c0348017008601d43c98021128e25344a2894f17b224c4455890f016230145748ae715261be431886ff1aba2d243648741046e13b49208a4b003205642d4836b02ba03440f387e4802f1d2c058894717b230144a28101129a243c498894f0006) (ReplayFast.packedGroup 6 0x2c7426886c118920bcc4a887bf128a2f3c4a689311872009c8a292070742022c0328a35058e04f2045cabf006605ec107407f8e9a251c606838306fa331c58e84d118920bcc06c8c39128a08340fc80b1151d01d603390f50f424b22018c021005d009e0178021006201d403f8135050e0cdc0c4821f059a07442c785a70c7e257495386330c6a218c06787a7004e15f48dd87090839009e36d86dd004d01fe03a802f00620084045813f022604e43a782cd128e251459981010f5e01fc05f8ba903ba03fc3ee407f805e01d4011808b022604ac018874f00fe198431e8139059a4c7c4a387e3111a069431a874f129a24c4166813f13321db45b980cf0f4e080c38a86fa811700bc0188021042600bc018837d00ea00843a78045198e251c4a285a70b5a31245998a77249e028416687e30a52090c23c40798dfe1b1425683151c7e09ba03ac08b00f201d40ea8189026a0cdc0178031004207442c785a712ba257c4b18d3f12621efc07e8a49078a044437e957b2b8a3fb40d981290c7e44fc31a8615004d04a6ae2874505a20b4c8ca8669086a014a088c8e7016d03f6017802100f204d42d3807503aa00c42c7895d1bd233044b187bf12ae21ac4b98189066e0a1c18182cf02621e6c3cc863f019e18cc31a832314121e9c60087f71f91022e0178079031200c41318129012e5c4c0ab407580f204d40178031004207442c7895f123624c40c48337050e01d41fb82630252025c0f1839f0dfe30f4829811d149209b40678a1a80eb00bc05785f100f204d4018802103a2163c4ae8d3f10ae062419b808b14921c6437e957b1e66045411b866b0cde1d142128cb100ea0a62045c079026a00bc018802103a2163c4b187bf12ae21ac4ae88570b4e062419b8287059e3d0c098879b0c7e32c40678635064620744234079805e00c401080230c7a01e409f812b0e9e251c4a68bd9126201fc34a8661000a022c1b2836706f2028c1e28357016e38ec37e957b029e0524122873c811701e4017803102261d3c4a38bd9004204ac0458005017e25140808ba900fe008c330869512a21efc4a6890f1262312409f863d06061ddc10880a3078a0d5c05b86fd2af606cc39e80fd0e8a46540884211805e00c43a789510f7e251c4368c4900420b3c976879b0f321f8c176863509b1022e017807900621d3c03f80230cc2022c0d2c36506ce1a4c051408b805e01e408980310e9e04ac03f80af0be2253448780230116028c1e28719048255ec7998115046e19ac3378745084a408c14c85670259022e0178079022600c43a78021025601fc34a894d1262251c4368c49027e008c31e82cf25da333c3cd87e305da033c1b7820280ff25344878113005e00c40e781a9034a19940454079805e00c40108079042200bc010803106fa1d3c0228cc7128e25344a885a70b5a30346248871121e1efc55a8997070652043e787cd0fa2065440d88b12b8a1aec053906900fe211a03cc02f00620084109802f00620df401180210e9e01146638947129a25442d38c0d0462243c3df8ab9132e0e0c58e83c5012e17c436081950f1e55ec7998115046e19bc21282992642158c16f807884eb43bc4bb8c2913f106561f0868b032a1f3a139c44b2b9d087671f8272800f1a542d3865f043a1dec36d86dd12d625a43ea87b3109221c422b880f0b12161492983ed0366001c40b40938dce024a139c5730cdd04c6167813084e3457c2e3426b8d0e4c847db84490ad6329439591f9130909767c8804518f1096e1218947128a2da44468b330e1219741884251a23a19cc3a84245899e35ea0b0c457128d01fe03f85d702c23f2a032c3830bc601943e74241839e3904330835723f108e62d385030ec508ce5f78231981a460c0fc422f817e06f496d42258742040411741f983f2297a111c6fd12ae1adc4289370843b10543bd4219822a0f0c1904213822608465eb8abc841f501c047420d8216287c538820d153d081e36892150f9907e609580d9151907d60e08584800300041fa406f800201ba0f9c00104a107c600094d28233000408c40978002025a05bc001016d019e000806683df0004bad41ed800237320f1c00107e5077e000856c83b30004aac41d380024baa0e7c00126090736000899c838f000422041c5800225e20dec0010b3506e60008420836300047b641ad80023d120d5c00111e506a6000959a834b000484341a1800252aa0cfc001288d06460008564831f0004a54418b80024c8a0bfc001102905c6000963e82430004090416f80020cca0b6c001292d05a600093da82bf0004517415780020cc20a9c001065d052600094e68287000417a4141800245f209fc001136d00be000802e82770004582413980022a1a09ac00103c504ce0008a6e815f0004057412d80022952095c0011585044e0008afe8217000458640f780022ac205fc00115a502ce000839c8153000457b40a380022a7204dc1b9108d02661c087bc811700044a38945111a585416680a2808b1b6c2d58cac8067044c30e402d998a1b543a68947181a1d940cd8945179e3e442d5802d0f9a43bc35187d8805b1d344a68c171262251c47f82930c961d0c13384611c45008e000802303c6060c87381ca80470004016802315ca000401980230432169c662403380022bb4011c001004600b652f8abb272e)) (q (ReplayFast.packedGroup 6 0x44c3a8894d121e24c44a38bd90256116409f80b5039e04ec0d4874120a602aa05ac0030be2158c3309321045a4cac32b83fd08de11ec29e85410532168c06281150c4e4d7c2cb40b1800a23fc0108113027e02a408c862901aa154c072888d24ee42bc06f407f82ba16a41b5819c80cb00d408980a3027e00bc010807f017e02c407b8b2f01d202d40328138816b000c01083290976478a058c03500fe02fc0178113014604fc0108459025604844a6894512a224c408087bf024d01fe0178035014601fc095874d128e23fc05380ad02a5029e0028113015206b408c80e524ed01fe017803500b2054a01ac02f004201d401a874d128e2f6460680a700fe00d43a6894f100a260c0178021008a25443df894d1262251c6068abd151a2a84522923718320db40ca85ad0f32008c3a087cd0a321f6203fc0350e9a251c6068bd900ea00bc010807f014f169c29e876307fa1b04102407f806a1d344a38bd9014e3164017802112a21efc6068a8d016201fa053c02f0042047c022874d128e21c46068bd9014e169c2af8d83000a460c2d38763052e021465a87b300c21fcc45b857501ad02b600181af0b9d029e0578567005e17c43a689510f7e25344988947181a02b201ac075005e008401a874f128e2f64606887118b202e42d38cb50a7a460c2f1882102e258443b180d101920ff436082970f661f4469c880f014e123487b833f016902e605c874f128e2f6462c89510f7e2514080894d12623034017802108b22af45468ab506da48dc60c8045175206542d68158817302bc2b18003015e00bc2f8807500421d344a3894d12a2303449887bf015a169c8c183651a36165a056c02f004201140578abd132e2a341b68da9203206541f085a320161d0201ac459005e008408f80ad0e9e251c4a88bd9181a1efc01a80b18006008419480b9016200840e6910106da0f6436084bb0742265418f40b980062a34058c5a72306371c29f40ad823e1164017802100b21d344a38c0d006b02b49528035157902b63a6894d182e251c6068a97131e2a3453980850bc634bc121834f01431f3c51b408796660404369407f957a2a8453b8065156901d601780210e9a251c60696970b4e2a34b4c8aba80cb0b541284059830a000a01aca7718de2cd2013ce93189d008e1d3921c80232fb4968400585c2000e0018135066e072c143807f143e0084008821f059a001419c81d12306169c08e895d12ae258c9538c6b10c621443df80d3019e008c0ea916707c207a440c881d101202b41154023815e000c0e881cb0022087c09a807f143e00842d392a701a606fc06283372306258c3df8023004e09ac2b3823d00a2543c0a84011800601fc50f800501fe009a002c00300fe287c0108135066e072c1438a49059e0364441892d0f3207448c185a7023a25744ab81310022215c43580d30f360dbc1f081e91032206c3ec85830f9e13dc27e86db20a1000e001800514c202e4538874d128a2f3c8778947181a04cc4c38a5f010a48dc0434005800602e4538874d128a2f3c8778947181a04cc4c38a5f010a14bc351918306fe0972001c0650256000c05f874f12a21efc4a28b33179e251c624800502720b348b38f4100b230a41d7923900690166032812b000602fc3a789471892001409c82cd1e822514599916717b204fc011863d004e197c085802102060422002c0650256000c05f874f12a21efc4a28101128e2f64013805902160084002808900ea03fc05140758e9e25443df894502022534498894718920d9c1678799199e0f8481181e91032206c3ec8f7d0b05016618180650256000c05f874f128a2f3c4a68c171262251c5ec813f004e197c70b8c2921de1f743e989f90f52207c78080590bee012403a87cf0392373a03ac74f128a2f3c70b89510f7e0de44234059804e008c0328003017e1d3c4a28bcf031643bc70b8c290fba1f1c19c80f70012012c343811f054e011a001c065025601d4085802100b204e4166813f004618f43a68947129a2514624888d12622ccc7a080a101ee2dc478187cd016218dc67c87a308a61f3400180f5141d02c609f87cf124a009c32f8d7b22061cf43a184f10e3d0286032812b00b204e4166874d128e31247a08945166601d40858021111a009c0118687089209ac9c8867f025a071409d82371a7a18dc7b285a501d614a203ac06500b204e41d782cd004e04ac09f80230e9a251c4a6894512a231244558bcf16661efc7a0917314761df491686fd058e08dc7db87cf0d0603dc204851b1ee50166032802700b23374085405986060194095813f004e197c3a68947129a25145ec8c17179e43bc2978f910d461f644fc87dd0f861ea4780800500b20de43e78b710b4a34f402540598e9a251c5ec852f00ca04ac4a28bcf0d4643bc7c887d90606009c011894d182e197c3ee87a91e02001440c89510f7e0f8402c952d01ed0196032837d004e1d346638947181a2c74a4086c1005e00842d38231157e1c840b9806d00e901960138065014202c48ac80ff878a025c07ec721022102c6032837d04650286032837d0e9a331c4a3894512a216b46068c49179e1efc1c182f3240e022e877825c80ff1ddc01740658a5e0084013874d128e303458e86c100fe0194a26803302f60f0c1074065804201fc3a68947181a52041c1837d198e) (q (ReplayFast.packedGroup 6 0x4360808b0a5e1b1436d86dd006a1d3c4a38c0d10e2043c03b89af02372afc19d807b198d043e04580350e9e25443df8945179e251c4388bd90a5e1b7436d86c5009e331c058803d932e29dc01e8ac4809f169c3b08ac5009e0f62045c001011603ee0d780f5264102c62af807a8117004c0578001004e1b04018803b198e0d9422c808b0be24b2c990825901f601d408a8179011223d2045c013015e00040138031023e00ec663874d129a305c050894717b2157c4a887bf10e20a5c36d808b07021f443d987c7103e012c02b9729015a34bc58040ad8e9a25145e780b081171d344a28bcf15120e04351808a81430a5c4cb8a77157a0e0436d809b814234ba01dc11f0b4e16ac2d68761132e1d3c36e89510f661efc40f809a804f009c0564001802600c400080e5195a1d342d38947129a265c01d8c0d12621d0c39e84f121261bf422c8b670302108a000c00100620394656874d0b4e251c4a68997157632a455e88ff181a24c460b890f0e861914abe90af04ca1184849403d8d460e0401e40e5806224742d3815f0d2a1b5436d86dd134e1d3c663894710e201ea01ece8504b9000601880af0ace004c0328027016a3c1408780e5043201441e28c4f029a00f40628561089e1444284817f24ca0002041c08f00ea093c041821506a60c7a08cc3c301c101ee08f8cb5032e01843e888b70fe215d403d4043886600da001c043000504569958002821317d400141078afe000a072c2c10005001600280e4808300140204103825e000a035c06b000503fe79b800281f7165c00140dd81ba000a07ccfd90005036e00280da81eb528400140ed83d6000a070d4390005037ea99800281b3069c00140d7a68a000a06ad5c90005034ea43800281a351ec00140cfa696000a05cd251000502d692080028147001443a4091a3b6000a046d1d700050226070800281070bec001407f800a089a03ec2fd000501ee00280d680eb08b400140658652000a023c0030652011a02bc1e9037606d42c4402780060ca49208f05021e0864013403b932e2b14016c02d157500d613f8002802701940518035005e008401d80bf002603dc3a9894512a22ccc08087bf00ae04e4215814103e233ec68480fb03261cc202bc005000603dc3a989510f7e2514080894d182e24c4010813f0cbe0c0c020873d0e863df428d8057023e0ca40959349011a022403a813b140621bc3ec85ff08e101d63bb865f0d2a019c5ab83a107be56dc40d807c80af03dc7be812d03da26d40248f3d03fa40446614013805e0084032803b017e004c051813f006a197c22c8069027604ac3a78947129a25144a88bd9126204043df805702720b546f78cf9223a3c5407681f10e82414c885809102b1015e00280210e9e251408089510f7e2534498804101121d0c50188c90ff61f6445e84868077004c31e802f00420194051813f006a00ec07b805702720b543a9894d128a25444988b330f7e04ac5b8814103e2254c11f839907be064c1b485ff061227e438185190245015e002800301ee04fc32f8303008207dc1a38fd9027604b43a98049129a25444988c170f7e07b439e826514061d0c0fe87030492146c41688310bfe008c041403b806a004c01780650d0e112401d867f0e9e08dc4a28b330281004e01a8065005e1d3400980f7128a2ccc0518075028207c403a813901521d344a28b33046e25443df894d1156251c16a813f111a154c0d0862d12a626441b58369084a4a8409587d10d1e4f4a009c06501521d344a887bf128a2ccc4a380a3006a00bc03a813905aa1ddc09f865f00ae02fc446862b03e234241ec80fb01f20dac009810680af019405480a3006a00bc03a813905aa015c4de813a80eb00140548777027e197c181804100ea03dc3a68947129a254447f8931182e1efc66e80bf119201ec39e83d90e860dac1b483df0a361ecc03087d5103e24a4418807d0e3e1e2c780407d80fa0ad479e81e880f70014054807501ee01043a6894711fe337405f88c9128a04044a68c1712620c0c3bb865f03861cf41d2874316ae1f743c5958e80eb001402080a90eee04fc32f84590e9a251c4a6895117b224c43df873d0e8613c403a83d903260da408d812a80eb13c41d383a50f6a2d5c461908321f500a61d080290ef90196002807500fe00d401780210e9e251c60680650d82010403b807a80cb01943b140b18d46097203dc005004221c46068bd90d82010436d944f29460b5419d8767052e0ddc3628aad135e2afc50a87d123023d5445887f1111a2f742ba821707fe1eac104807a80ef01dc00140a7a1b24cea04acbcd24b101fe01a8075005e0084034874f128e303441085a7157e5034546406980060084343872109ca39fc955867b1ece111c221871a80af1c84010844919ba015c46f80af08ea17c435c939309b601a2032c5a72b1100d601a811300ca029c05f807f01ee04ac3a88947129a23fc60b88ab121e06340b680a90cc206bc78581ec80ff00d4032812d014e02fc01780210226028c09f84590ea625344a28951126204043df856f175204ac03f8095024902ae2198a0913ea24ca043c751128e2514043888c814f00d4051802f0156000c3a9894711fe04ac05381af1b4902ae01a8065025a028c057802f004211640958751128e25344a289511262243c03f80b102a6) (ReplayFast.packedGroup 6 0x2408f801302561d344a6894512a230e44988c17179e1efc01a873d0dfa00447db8b6701ee02bc9908b710be201d423f878f089e0e8434183d9005a08dc9144035802600a40048001008d009e0148001001204e409f811f00260ce43608035004e02fc0278071128e25144a8806f17b204043df8113025601dc6f781c902761b2403d80a30f9e119a03dc12b0b524424a4581de80e30004090406f8002009c05f8035001204e409f811f129a25142fd8b69182e0404385806b8e1234bc02587c31bde1f62027c001004e00d4004822f0215009e00086c1006a00a4004813f00260ce4095874d12a2009c3df804700ee09ac990813b015e045436386c90ace17c41fe924d09ba138431389f703c2028c1f04047821e050a01ac0010012047c010852f017e04840de810b128a25445e787bf186601aa014c001001204e409f811f01521d344a3894d128a254461c88ff17b221c44988c17179e04043df80350e7a1d0c37e84f1008e02fc03587770042013c037812b1e5237bc014802d0d2a08844cf406f80421ddc37e83a107560eb43c78b570fba17443158613105d013e00080090e9a30e44a388ff128a2f3c4a887bf006a253449887430e7a1bf42788047017e243c0548139027e090c5c8804f1386316c10d83ad05b202aa035c10b037a43bc45240478a2e0004054811f0026151c0238011015e159c2f8878f07424b241ef81e10c4e013c08985311cee01bc9908413021a1332027c93d24ee131c01640478272008408581bd21de2ffc1ef91b90bc100d600080090e9a25443df894d121e251c0548139027e004c360815f0dae1b6401683a1037a0eac1d68047022618a412180351a8e316c05f870908660b9c4e1404780da019a01ac629038e351a016c001027e004c19c83d90326028a014c0a9027e04ec0c881691406038a013c945179e30e4000811f0023042c0de80ca8013000400980090022041c3a6894d12621cf4013801d03a6076409d81190dce00ea013c6fd0026041c00080210a5e074c0ec804702761a1c373809e802301940008013004e007408580290002004c0088027800202a40048303023e0084085852f017e04ac0908947129a25146158bd91262305c5e790ef1c2e1f743e987c70f5223a439e8743031e4434780804b2c263d740cc85b6801301940008013001200740858027005302fc09085d5128a089461740278002004c0048011803a042c03280b51e0a08641d0874d17aa25140898bcf1cc600a2004c0010012004c08380650042042c3a6894d128a24c44878bcf21de14bc05f8c2b1c2e1ed446180830002008425e801303a61d04049851d08b205b2004c001027e004c19c80a90256004400e810b0e9a3e444a28951179e1efc87786a30fb2284c2d481932c260e8400480f9017d0046000812b015204fc08f802102161d344a68945182e2f3c877852f017e30ac70b87dd0fb21f1c50989f7081a190c0258266800300c408f802700220004786846b14ee1d3c6568045128e25344a289510b5a303449881010f7e1d941bf87b30f9e207c39e874309e210741ef81e9036e1a62008c0270062004c00e80111e1a2b12008c013002204640138031005a041c03880011e1a17546238e8d1d5a00ea000c027006200047868ab4805b00c40138f0d08d600b2013c03100221b0436286db0dba00d401380e50e9a251c4a88c0d10e21efc235804f00ee046a027c0310dba1b6c3628ac5009e01ec8c14027806a1b7401880010eee01ac23585d50e9e311c4a380270e1e303404280ac80d700d40188001023e1d3c4a28c39179e29e487783af019900d636080110026010408c8035289a5d7401d8106806b00c400080130022046418186c50d82047c01a8107007607cc55f85d50b4e32d46178fb51f220ecc1d88e46807701b49298e75002900d6009801102321b54018800102be247456592530e9617540b040278dba1b6c4a38bd918b225145e78ab5158a29dc1d790ef1852385c3078c78802300040098027006200d44cb8ab5157a00443a7801d128e253453b8c0d12622da44ea870918c500d601880271e1900760328097078a0c84070957b1fe602dcae78fe900d6068c00e40278e9e251c5ec887118b200d401d86c50db61b74663807b004d00f6042809a804f009c01a803b198e00043a7894717b231644a68c17023e29dc55a8abd13aa028201ac001004e1d3c4a38bd918b2008436e803508722a2456280a515a900d6000894717b231644a28bcf181a56d401e80c72bbe177c01a403d928e2f6462c8a77156a2af47ce8b68804f009c36080010026019408384bd00621b1436e803d012e491425d8994807b00442d3874f198e251c5ec8871016100460008ab5157a004456240278d82004c0af8027007a019492283c501c255ec87a8994807b000408f874d128e253447f8c17012a1b5436e8acb14fe2bc44ea8d2f0486096c025825f05ae1f14412807e804f009c0008021035605fcbae846b0e96251c4a28c0d179e021470b86dd006b43bc0a24027800206acbae85d50daa358c5784001815e159c00080350a5e022c656874d0b46169c2d585ad128e25344a28951132e29dc6068931179e1efc39e87430eca145c278837f0f9e00f420e85f11e3e0f7a000c013015e0004013808b195a00c42d38017021f095c06f93208117)))) (q (q (ReplayFast.packedGroup 6 0x1d8c0ad895d12be258c6ee8de912e634fcb3387bf002e26d45d08228800b000c235800102de008400981d50312060c31486d5003a2924b4c836d000a04144ae895f12ae35cc16e82db1bba24c44288fa30e86131c00581d08027000400180af02d605bc0108189030618a436a80590ac601340e885a70ec624044af83fd126258dc245400f8002000c00781d08023000c1b683a702c60d2a007cbff08ae25a2002c0032a624402001c13500030004009802f0042003c001813f025a04ac3a8894d128a24c45998101002204ec04b8139000a02fc25d8d2501e617442e9854f1a9e109489c85950dfa1cac829873d2592005436383cd0b3a05dc3e88a0f07c600da002c013005e004404b8004800700bc00980010042004404b8751128e3034022836500050016002800100524c82008c02f000a004c0078021000200ac25d80fd078a4b2403b85450dce02f40488108801f00bc010800100260ce4007813f025a044c09587510b2a251c4a6894f12a2245c498890f100a1efc00d813b012e073c3188b49027200448298247176a067c356962b0799006e0078113000204b43a8894502022ccc4a6890f128e00bc010813f000a004c330801b017e26d45d48025027203cc6959193010e10cc8c682d713da1e9c38a866a804b008425d802c8037001400780130036011a007c013005e0084012809700021d344a38c0d008a0d9408496f906c209a406289510f7e253c402891717b2260c8c08a4514ee2afc9f3809906fe0044362800e808b1d9c19d8764804b004c01780210002013c3a68947128a253c4a88bd9166620143df802502120314b7c929106ba0e8496484e9264231648c08abd148a29dc7248099002201143fc824718f10096017804f0e9a25443df8947181a008400983650122460c3b38765097a2af44cb85ad0dba1f440ca8024809f00bc01080050002004c00d84bb006b00b437380911ad214dc844402d878a0d5c4ca80b7064e55ec08180c080570004990801b00530aa405c4027811e095c06f402594ee0004522874d128a2ccc4a6890f2afa308c71f866f0c661eac0759192803f02441ae835b02ea57a200dc001002600243739321012202e406f83171c75004600081e5075a03bc1ed8365018a0422004c52f264214ec00f81150036477a002c02700420024054812b0e96251c5ec8f29129a24c447f8945027e004c002813b012e057c0c88169199604e446d88c10e7a1d0c381851c800b001401380130e42004427492c911ce019a008c0090256009c000812d0e96251408089510f7e0084054894717b23ca40028013002202bc34a865f0b2a253449888ff0eee04fc19c8025017e00a436c873d01762d5c09c82ab078a019a014c13f0f9a028c3ec83d905560e8403340258e42004c09f833919ba17c45b381391a9e4e4c00a83a10c760f643a2802501450046000812d004226d405f8cdd236204e2002c0090e9625344988113000a04ec0af9198800b00240138001025a04ac3a58947022600840548629223a16544a887bf128a04044a6890f115624c447f813f015e001401480bf1752063411a870b0101001600480a90256009c3a58947128a04044a887bf022618a488e80af005225344878931002242bc38480052742090c09c40118012009c095874b129a00b42a38947126223fc0108777015204fc00983390fb227e4015801100b61164040402d921e02a4b3386b5000a04e2015c8ff0fa616fc114880f0b5201ca014c629004200040968bd91e52004c09f8339036626d4abd80bf0be21e3c38c83a1027205541ec918d05ae028c0cd8062804f00240958001025a1d444a28bcf129a24c44a38bd9021602a409f90ef004e1a8c7c88f290fb227e400884590b2a0152013c009000204b4054812b0ea2251c4a68931128a2f3c08590ef12a21efc5ec813f0a5e02fc6158e170fb2239400b8a130e8644342db961300a9005e0f3910907c10046004812b000204b43a5894717b223fc054813f035a06c44fb80c914260172004c001002600bc010800913ae025c3a68e7d128e25344a88cad033623fc60689310f7e169c04a8a4515762afc53b837f040e46c420140098002005c01780210eee197c34a80090e9600444cb8a45128e253473e838106fe01146068931182e1f3c49287430e7a13c438f860318c5005e01780210026009c4eb8097195a169c00b4027805e008400086950e9a251c4a6894f11fe3034498890f100a240c0088cad0eca16ac2d685a7148a2aec55e837f215e49dc3a196670f9e1f44631846113f21fc40f280da80232474004c5a700260ce43a58cc717ba251c1c0837f00562f64606887123021d8c26780610f6622dc407913107ce09c2000c0010026002409c8029004e00c400880bf00e225344a28931182e2f3c0808305021600b4089873d0e8613c46f7803502762d5c03b8ead0dce3d64044821701a100d60008013001200a40188011017e04e40388945005a044c013894d12621cf437e87430a2e12ec0958101128e2f6408b803501ee37bc88689510f7e01ec2788c17027e047c501886f0fb21f3c40c81e907c20f7c66f922904ce0c2c22f8d2a806b4aac2b88475271e141c0618362805b004403889450202253460b8931000202fc0188027001204e409f811f2cca1cf42fd806a802300c401380290002) (ReplayFast.packedGroup 6 0x6e0008003002e075400c8a1f0baa004400681d100361b0437381db04720244897401b8002000c002846b003e00640e885a70022005c25d81d5143e175419c801b03ae364c00e837f0702008c25e803b0f9e1ecc0d9884f101e01cc4b440238002075c008800d020e493464281be803f000400181d1143e005c0ea80190baa20d44198e6508ad00760008003003207442d3801703aa287c2ea918304461d6a00dc005002201b4006868711a23a7c20d84170786024410540198022003400c86e71d5a02440be4019800a0034008803302f6024c0488136802f0014000800300220034297932101be0a0c0e8824f049a0f5c1a195228023001400080030012003434a8a49005e1ddc010806903ae005c00c821f09323ad44428883110e218c436893100221d0c39e851901390066002801b0032003401780690e42008425d837313223f0433d8067062e035200dc0050032003401780690e4205cc35c90450d063d9ca2d80fe803300140008003002e00bc5248cdd23a6087a00bc005001a00bc360804100ed0036002802f001a005c964801913220d7c22381808033000c0028001030600bc00b83a1001a0f14601836507920f1c390802108ea094c35c836103de17e200bc005005e03f4006c0030002001401787210306292400681810cfa5a644b187bf1d6a087c66e80a6801b000c0008009149200bc3bb81830daa1a54057969906da57444af896312621efc3a18eb50a2e13c410f800d037e008c3cc8b56801b001439093850ae201949a48067280200541d084470a2a12bc1ee89911a26078418e80dd0295002632f8005800600040c48005043e074400d81d70012003400b80210b4e1d8c4ae895f1bd231c44988d2f0e86118429e4017802e002600180010312006c0e88009000a087c3608019035e090c01086570caa169c1a2401b801a0004001846b08b207440048005043e062419682570486037c00c80212642169c0ea801b0ec625744af88631a7e24c43a1873d2cca13c400e87dd14220f2c021866c803b0004002821f075a2d0200dc00108d6000c0048005065a095c06f801926420754010818903a2087c36086dd0db6007400f87cd004a006c64d88c5106622048c08c831a5d009600081d1000a087c0c486fd0e121c2c35b848d0fb2004c8d887bf11c5007e000800303a202148888cf6803b0004001846b0312001419680190012095c06f93210db61b740ea802103a2087c00e801b1936255c419803c803700042358189000a087c12183ab0036218c69f8d470cde08748c9401b8002000c2358005043e0eac0e885a711c224bc4ae8741010a006a00ec003000211ac3608009000a0cb412b80df264207540c4821f04861bf4384870b0d6e123400e801f10c634fc51283130e8a0b5c2b9866c803f0004001846b003200840e8818911c21b7c0098714803b0004235800303121c2c38486db0dba00140e8821f075a10743ec87cf0f860214025895d18e234ba00cc0010312001410f8243143e0d0c3838964802f000c000800903a200140c48a1f06861c1c63f929b0b4e009c524400d8006000413183f7000a006410f400988d600040018005043e06240c1816f0daa18a40108009067207442d383cb12021d8c16c82d7080e103c4ae895f12ae1ec40068d3f1262246cb338851108a22dc85780530026126c37f905300f1004e00185a703ea43da004c0010006060c0028189149212640824005800a00240178021003e025c00e8013002e00d200fc00300022924017802103a24a944ae897318e237a42d381890012075c002801703aa12ec217853d0a9e0ff407491e3035e019432c8d9f037d005e00480fb0009004e03a80f505be590a004c0030002004c01081d10b4e00243b1895f1262005c5248097078a1cf437e8110802f00040018013004207442d380090ec6257c4988189002e49cc131401780060004057836d002600840e885a700121d8c4b187bf12be24c44ae8de908b200140c4873d0e86599437e8709002e12ec00f8025037e008c8868d36804b000c00080050dce004c010800903a2169c3b1895f12621cf437e801709761d0c28b806501aa478c04695cf0ca60fe4078401f800600040048013004207442d3876312be24c439e86fd12c61efc35b899507f603048a54017a70a17c407395170f1e0c6474940098006000400980050d820fdc00b8a490012009200bc003000211ac1fb818900261b6c36e86c50d8200840e885a708b24a944ae895f12ae258c69f893110a21efc00b8741003e0754ae28029200a28b2014c0030b4e43dc2c484f51652126a00fc001000611ac3a0836d0042116402c81bf19ee1e641ec801b8f9e05644c484eb0b09005e001846b0b4e1bf4384870b0d6e123487b858503820952009c0010312287c38381d100261cf4496892b181a2f3c001846b0002062438385e3241e2cac87083810f9e09d429781d480270004001846b03a2062450f870708b2001436083f70dba004c0ea80170036169c2ea8b3d0eb635bc4b4896d070221c4498858509d6056200dc00101260c6c1ba801e802f00040018a1f11722922009c00300020fdc360852f0012169c0dc4005800206240c1816f0c52008400280010006060c0e881ff25510016000800308d605bc0108189030618a436a801303aa00140df81d10b4e)) (q (ReplayFast.packedGroup 5 0x11842a782650476092a002c00f00020014017800d000611ac018800b001200440eb9321002e2d9c0fd80751b060744057847f12ba257c4ab896320ea37a449888510f7e0e843a181930ff20f7c28d87b316da207c02b40139456360a004c0010012292400695d1000500260078003001a00040188009149200640ea801103ae1bf4381870503a2169c6c18de112ba257c4ab896307fa0ffc6f48c71126221448c080c50026006c181874308c200540df856f19790056000802f000a002c008803f00a201940699349019e01f406b82170166098407680d9046e00540a382730d05006e000800d000612649444013801e000c00080310e0a1c0c31c869d0026017c87b4019801a003c00180171b06257c498873d001e000c0068001002e360c381870500321da410f4019800a00bc00180010012258c3df895d18e200440eb830303ee03e41b681bf07b201241d38cbc802f000c01880010b4e0742008c003001e00c4006800103a2169c6c1895f12621cf4018802f000a002c34386fd1f6e19ec223844300224b2425d80c3016e0d641b140118002000c006846b001e00c40e885a71b06255c428895f123629240088499251218e434e869f002643dc0b28bb8802300c40028001001e000c006800b0d0e1bf4382870303a2169c6c1895f126211649a781b30f6a230c6f090830e85002e0038001001e002c2428183002221244979740802300040038003001e002c0c180111a4e10fc4af4011802200bc00380010062000c006800f08d616ac2d68097043e0b6416b83390016060c39e892f125a49846ee891706fe12fc4f94011801a000c000800b2ba22922005c00f001a000c003802f000200c423580090306074424285a71202101c693895d1bba48643668ccb12ae21444b987050e060f2c100801103aa002c04b821f11b60b6412587dd18023b1c009400b88d600c4000820114920b74110800a802300c4001800f000e11ac0178001001a07442d38d2712ba37740c19219090a0f2c48086cd1996075c4af893112ae1c0c0088097043e236c4608486802300bc0008005093200e401f400f800e0004131400d800e000c00083f6800f000c002800108d6002434a800d0022001c3bb80210e4207442d3800f00ee1b047568763030e25744af895712c631c449888510f7e03f41d083c725920f241ef87f909d24c3c0eb87430e7a146c03087cf1252206c38f860300ad003e002800700220f1407e40078002000c002846b00220ce4006863d143e005c0ea80190baa006c10f8343060a25a44b88c0d10e21efc0c987f903a2003c2d385e30dfa494c2c487b3000e06cc40782d902cd) (q (ReplayFast.packedGroup 1 0x4a002c007005e00c40078003001a00040048097043e00440eb86fd0e061c1400281d503a2169c6c18de112ba257c1ff8de918e225cc49887432176) (ReplayFast.packedGroup 0 0xc40078003001a000400281d10b4e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477894 : (runProg 6 (evenMask 217) (s2477894,get4 s2477894 0) p2477894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h106 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3979,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1696,Z2425⟩,⟨⟨(R u7 Z297 7),Z3614,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4071,Z1045,Z1045⟩,Z1846,(R Z2645 u123 123)⟩,⟨⟨Z498,Z3778,Z498,Z498⟩,⟨(R (R Z1320 u89 89) u122 122),Z4157,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1988 71),(R u56 Z2808 56)⟩,⟨⟨(R Z628 u69 69),Z3902,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),Z2278,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3475,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z858 20),(R Z3999 u48 48),(R u20 Z858 20),(R u20 Z858 20)⟩,(R Z1744 u106 106),(R u128 Z2478 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4102 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,Z2719⟩,⟨⟨Z528,Z3817,Z528,Z528⟩,(R (R Z1371 u89 89) u123 123),Z2039,Z2843⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,(R Z2326 u125 125),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z905 20),Z4018,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1774,Z2551⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3691,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1153 71),(R Z4120 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨Z567,Z3841,Z567,Z567⟩,Z1436,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1571,Z2365,Z3341⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3574,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R (R u20 Z974 20) u24 24) u52 52),Z4053,(R (R (R u20 Z974 20) u24 24) u52 52),(R (R (R u20 Z974 20) u24 24) u52 52)⟩,Z1812,Z2606⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨Z593,Z3878,Z593,Z593⟩,(R (R Z1479 u89 89) u125 125),(R Z2221 u123 123),Z3178⟩,⟨⟨Z739,Z3961,Z739,Z739⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R Z2404 u48 48),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3985,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1704,Z2431⟩,⟨⟨(R u71 Z303 71),Z3618,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z4076,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1850,Z2681⟩,⟨⟨Z504,Z3784,Z504,Z504⟩,⟨Z1336,Z4165,Z1336,Z1336⟩,(R u71 Z1997 71),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z635 6),Z3908,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,(R (R Z2299 u41 41) u61 61),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4003,Z876,Z876⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨Z368,Z3654,Z368,Z368⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,Z1884,(R Z2724 u61 61)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3825,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1404,(R Z2061 u120 120),Z2847⟩,⟨⟨(R u70 Z673 70),Z3926,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1538 32),Z2336,Z3320⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3539,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z924,Z4023,Z924,Z924⟩,Z1780,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),(R Z4124 u48 48),(R (R (R Z1214 u84 84) u96 96) u120 120),(R (R (R Z1214 u84 84) u96 96) u120 120)⟩,(R u6 Z1920 6),(R u56 Z2757 56)⟩,⟨⟨Z575,Z3860,Z575,Z575⟩,(R Z1450 u61 61),Z2188,Z3052⟩,⟨⟨Z709,Z3947,Z709,Z709⟩,Z1576,(R Z2377 u106 106),Z3357⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3579,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,⟨Z1286,(R Z4142 u48 48),Z1286,Z1286⟩,Z1958,Z2786⟩,⟨⟨(R Z602 u5 5),Z3882,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1483 32),Z2257,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z761 u48 48),Z3965,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u1 Z1653 1),Z2410,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1715,(R u128 Z2464 128)⟩,⟨⟨(R u71 Z311 71),Z3625,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1860,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨Z512,Z3791,Z512,Z512⟩,(R (R Z1346 u28 28) u59 59),(R u71 Z2003 71),Z2817⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2304,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3505,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u84 84),Z4009,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1757,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4111,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2730⟩,⟨⟨Z554,Z3829,Z554,Z554⟩,(R (R Z1422 u84 84) u96 96),(R u121 (R u105 Z2104 105) 121),(R Z2854 u120 120)⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,(R u32 Z1543 32),Z2348,Z3325⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3560,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z942,Z4027,Z942,Z942⟩,Z1794,Z2583⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨(R u57 Z1225 57),Z4129,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2761⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,(R Z1454 u61 61),(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3951,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1582 u96 96),Z2382,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1829,(R Z2620 u59 59)⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,⟨(R Z1294 u58 58),Z4147,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2797⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,Z1487,Z2267,(R u128 Z3199 128)⟩,⟨⟨Z778,Z3969,Z778,Z778⟩,(R u65 Z1670 65),Z2414,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z847 20),Z3995,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1725,(R u128 Z2473 128)⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R Z1079 u24 24),Z4085,(R Z1079 u24 24),(R Z1079 u24 24)⟩,(R Z1874 u5 5),Z2703⟩,⟨⟨Z522,Z3805,Z522,Z522⟩,Z1354,(R u56 Z2017 56),Z2821⟩,⟨⟨(R u6 Z651 6),(R Z3918 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1529 u96 96),(R u105 Z2313 105),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z899 20),Z4013,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1769,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3672,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1132 u24 24),(R (R Z4115 u48 48) u106 106),(R Z1132 u24 24),(R Z1132 u24 24)⟩,(R Z1903 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z559,Z3835,Z559,Z559⟩,Z1428,(R (R u105 Z2112 105) u106 106),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z694 7),Z3936,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1550,Z2357,Z3333⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3568,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z949 u84 84),Z4048,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1799,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z443,Z3722,Z443,Z443⟩,⟨(R u57 Z1232 57),Z4133,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),(R u56 Z2766 56)⟩,⟨⟨Z586,Z3874,Z586,Z586⟩,Z1468,(R u105 Z2207 105),(R u128 Z3097 128)⟩,⟨⟨(R u71 Z729 71),(R Z3957 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),Z2396,Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4067,Z1037,Z1037⟩,Z1836,Z2639⟩,⟨⟨Z490,Z3769,Z490,Z490⟩,⟨Z1312,Z4152,Z1312,Z1312⟩,(R u7 Z1976 7),(R Z2803 u120 120)⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,(R u32 Z1492 32),(R Z2271 u106 106),Z3231⟩,⟨⟨(R Z791 u96 96),Z3975,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u105 (R u65 Z1681 65) 105),Z2419,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3980,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1698,Z2427⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z4072,Z1048,Z1048⟩,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z500,Z3780,Z500,Z500⟩,⟨Z1322,Z4159,Z1322,Z1322⟩,(R u71 Z1991 71),(R u56 Z2809 56)⟩,⟨⟨(R Z631 u69 69),Z3903,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1499,Z2280,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨(R u20 Z860 20),(R Z4000 u48 48),(R u20 Z860 20),(R u20 Z860 20)⟩,(R Z1745 u106 106),(R u128 Z2480 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,(R Z2721 u61 61)⟩,⟨⟨Z529,Z3818,Z529,Z529⟩,(R (R Z1372 u89 89) u123 123),Z2042,Z2844⟩,⟨⟨(R u70 Z667 70),(R Z3923 u48 48),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1535 32),Z2329,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z907 20),Z4020,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1775,Z2560⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3696,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1155 71),(R Z4121 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),(R u56 Z2754 56)⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,Z1439,(R (R Z2142 u41 41) u58 58),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1572,Z2369,Z3351⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3575,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),Z4054,(R (R (R u20 Z975 20) u28 28) u52 52),(R (R (R u20 Z975 20) u28 28) u52 52)⟩,(R (R Z1820 u44 44) u52 52),Z2607⟩,⟨⟨(R Z469 u106 106),Z3741,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1274,Z4139,Z1274,Z1274⟩,(R u70 Z1950 70),Z2778⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R (R Z1480 u89 89) u125 125),Z2254,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z742 32),Z3962,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1640,(R Z2406 u48 48),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3986,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1705,Z2432⟩,⟨⟨(R u71 Z308 71),Z3619,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,Z1851,Z2687⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,⟨Z1339,Z4166,Z1339,Z1339⟩,(R u71 Z1999 71),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,(R (R Z2301 u41 41) u61 61),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4004,Z878,Z878⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z370 1),Z3656,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,Z1886,(R Z2725 u61 61)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3826,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1405,(R Z2062 u120 120),Z2849⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1539 32),Z2337,Z3321⟩⟩,⟨⟨⟨Z163,Z3540,Z163,Z163⟩,⟨Z935,(R Z4024 u48 48),Z935,Z935⟩,Z1784,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z427,Z3712,Z427,Z427⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),Z4125,(R (R (R Z1215 u84 84) u96 96) u120 120),(R (R (R Z1215 u84 84) u96 96) u120 120)⟩,(R u6 Z1921 6),Z2758⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,(R Z1451 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3948,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,(R Z2378 u106 106),Z3359⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3589,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,Z1826,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z477,Z3749,Z477,Z477⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4144 u48 48),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1962 7),Z2787⟩,⟨⟨(R Z604 u5 5),Z3883,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1484 32),Z2258,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z766,Z3966,Z766,Z766⟩,(R u1 Z1656 1),Z2411,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3992,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1716,(R u128 Z2467 128)⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),(R Z4082 u48 48),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1863,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨Z516,Z3792,Z516,Z516⟩,(R (R Z1347 u28 28) u59 59),(R u71 Z2004 71),Z2818⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1525,(R u105 Z2307 105),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3508,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z894 u84 84),Z4010,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),Z4112,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2736⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,(R (R Z1423 u84 84) u96 96),(R u121 (R u105 Z2106 105) 121),(R Z2855 u120 120)⟩,⟨⟨Z686,Z3933,Z686,Z686⟩,(R u32 Z1544 32),(R Z2351 u48 48),Z3327⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u84 84),Z4029,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1795,Z2586⟩,⟨⟨Z437,Z3718,Z437,Z437⟩,⟨(R u57 Z1226 57),Z4130,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,Z2762⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1456,(R (R Z2196 u41 41) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1583 u96 96),Z2393,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3599,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4063,Z1032,Z1032⟩,Z1831,Z2626⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,⟨(R (R Z1295 u28 28) u58 58),Z4148,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1971 7),(R Z2800 u120 120)⟩,⟨⟨Z612,Z3895,Z612,Z612⟩,Z1488,Z2268,(R u128 Z3200 128)⟩,⟨⟨(R Z786 u96 96),Z3970,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1673 65),Z2415,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z849 20),Z3996,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1731,Z2474⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2707⟩,⟨⟨Z524,Z3806,Z524,Z524⟩,Z1356,(R u56 Z2023 56),Z2823⟩,⟨⟨(R u6 Z653 6),Z3919,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1530 u96 96),(R u105 Z2315 105),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3514,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z900 20),Z4014,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1771,Z2511⟩,⟨⟨(R u65 Z399 65),Z3680,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),(R Z4116 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1904 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z561,Z3837,Z561,Z561⟩,Z1430,Z2135,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3937,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1552,Z2358,Z3335⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3569,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u20 Z954 20),Z4049,(R u20 Z954 20),(R u20 Z954 20)⟩,Z1800,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z446,Z3724,Z446,Z446⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R u56 Z2767 56)⟩,⟨⟨Z587,Z3875,Z587,Z587⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2209 105),Z3098⟩,⟨⟨(R u71 Z730 71),(R Z3958 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2398,Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3611,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4068,Z1039,Z1039⟩,Z1837,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z493,Z3773,Z493,Z493⟩,⟨(R (R Z1317 u89 89) u122 122),Z4153,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1977 7),(R Z2805 u120 120)⟩,⟨⟨Z622,Z3899,Z622,Z622⟩,(R u32 Z1493 32),(R Z2272 u106 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z3976,Z792,Z792⟩,(R u105 (R u65 Z1684 65) 105),Z2420,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1699,Z2429⟩,⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4074,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,Z2675⟩,⟨⟨Z501,Z3782,Z501,Z501⟩,⟨Z1333,Z4160,Z1333,Z1333⟩,(R u71 Z1993 71),(R u56 Z2810 56)⟩,⟨⟨(R Z632 u69 69),Z3904,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1500,(R (R Z2297 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3489,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z4001,Z863,Z863⟩,Z1746,(R u128 Z2481 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1881,(R Z2722 u61 61)⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,(R Z1373 u123 123),Z2048,Z2845⟩,⟨⟨(R u70 Z668 70),(R Z3924 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1536 32),Z2334,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,(R Z4021 u106 106),Z913,Z913⟩,Z1777,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4122 u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),(R u56 Z2755 56)⟩,⟨⟨Z570,Z3858,Z570,Z570⟩,Z1442,(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1573,Z2371,Z3352⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3577,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),(R Z4055 u48 48),(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52)⟩,(R (R Z1823 u44 44) u52 52),Z2610⟩,⟨⟨(R Z471 u106 106),Z3742,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1275,(R Z4140 u48 48),Z1275,Z1275⟩,(R u70 Z1951 70),Z2784⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,Z1481,Z2255,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z745 32),(R Z3963 u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1644 1),(R Z2407 u48 48),Z3401⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3987,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1707,Z2433⟩,⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),(R Z4079 u106 106),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨Z507,Z3787,Z507,Z507⟩,⟨(R (R Z1344 u28 28) u59 59),Z4167,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u71 Z2000 71),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z641 6),Z3910,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1514,(R (R Z2302 u41 41) u61 61),Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4005,Z880,Z880⟩,Z1752,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3658,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R Z2726 u61 61)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3827,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1411,(R Z2063 u120 120),Z2850⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1540 32),Z2339,Z3322⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3543,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z937,Z4025,Z937,Z937⟩,Z1786,Z2579⟩,⟨⟨Z428,Z3713,Z428,Z428⟩,⟨(R u57 Z1220 57),Z4126,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2759⟩,⟨⟨Z577,Z3862,Z577,Z577⟩,(R Z1452 u61 61),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3949,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,(R Z2380 u106 106),Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3591,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,Z1827,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z478,Z3750,Z478,Z478⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4145 u48 48),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨Z607,Z3884,Z607,Z607⟩,(R u32 Z1485 32),Z2259,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,(R u1 Z1659 1),Z2412,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3993 u106 106),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1720,(R u128 Z2469 128)⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4083,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,Z2700⟩,⟨⟨Z519,Z3801,Z519,Z519⟩,(R Z1348 u59 59),Z2005,Z2819⟩,⟨⟨(R u6 Z648 6),Z3916,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1526,(R u105 Z2309 105),(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z88,Z3509,Z88,Z88⟩,⟨(R Z897 u84 84),Z4011,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3665,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),(R Z4113 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2742⟩,⟨⟨Z557,Z3832,Z557,Z557⟩,(R (R Z1426 u84 84) u96 96),(R u121 (R u105 Z2107 105) 121),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3934,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1547,(R Z2352 u48 48),Z3328⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z947 u84 84),Z4030,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1796,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨(R u57 Z1229 57),Z4131,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),(R u56 Z2764 56)⟩,⟨⟨Z583,Z3868,Z583,Z583⟩,Z1457,(R u105 Z2198 105),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z726 71),Z3955,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1584 u96 96),Z2394,Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4065,Z1034,Z1034⟩,Z1833,Z2627⟩,⟨⟨Z486,Z3757,Z486,Z486⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,(R u7 Z1973 7),(R Z2801 u120 120)⟩,⟨⟨Z616,Z3896,Z616,Z616⟩,Z1490,Z2269,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3973,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u105 (R u65 Z1675 65) 105),Z2416,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3997,Z854,Z854⟩,(R Z1741 u106 106),(R u128 Z2475 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),Z2712⟩,⟨⟨Z526,Z3811,Z526,Z526⟩,Z1365,(R Z2033 u48 48),Z2824⟩,⟨⟨Z656,Z3920,Z656,Z656⟩,(R Z1531 u96 96),Z2317,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z902 20),Z4016,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1772,Z2541⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3689,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u71 Z1150 71),(R Z4117 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,Z1433,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3938,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1553,Z2359,Z3337⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3570,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R u20 Z972 20) u24 24) u28 28),Z4051,(R (R (R u20 Z972 20) u24 24) u28 28),(R (R (R u20 Z972 20) u24 24) u28 28)⟩,Z1803,(R Z2593 u122 122)⟩,⟨⟨Z450,Z3733,Z450,Z450⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R u56 Z2768 56)⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2211 105),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3959,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 (R Z1611 u24 24) 32) u64 64),Z2399,Z3385⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3612,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,(R Z4069 u48 48),Z1041,Z1041⟩,Z1839,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z495,Z3775,Z495,Z495⟩,⟨(R (R Z1318 u89 89) u122 122),Z4155,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2806⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,(R u32 Z1494 32),(R Z2273 u106 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1693,Z2422,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3984,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1701,Z2430⟩,⟨⟨(R u71 Z302 71),Z3617,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4075,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,Z2676⟩,⟨⟨Z503,Z3783,Z503,Z503⟩,⟨Z1334,Z4161,Z1334,Z1334⟩,(R u71 Z1994 71),(R u56 Z2811 56)⟩,⟨⟨Z633,Z3907,Z633,Z633⟩,Z1506,(R Z2298 u41 41),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z4002,Z870,Z870⟩,Z1748,Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3653,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4105 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,Z2723⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,(R (R Z1374 u89 89) u123 123),(R Z2060 u120 120),Z2846⟩,⟨⟨(R u70 Z670 70),Z3925,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1537 32),Z2335,Z3319⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,⟨Z916,Z4022,Z916,Z916⟩,Z1778,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,(R u6 Z1918 6),(R u56 Z2756 56)⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,Z1449,Z2170,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,(R Z2376 u106 106),Z3353⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3578,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z4056,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52)⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨(R Z472 u106 106),Z3743,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1277,(R Z4141 u48 48),Z1277,Z1277⟩,Z1952,Z2785⟩,⟨⟨(R Z601 u5 5),Z3881,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1482 32),Z2256,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z3964 u48 48),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1647 1),Z2409,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1710,Z2434⟩,⟨⟨(R u71 Z310 71),Z3623,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z4080,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1854,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨Z510,Z3789,Z510,Z510⟩,(R (R Z1345 u28 28) u59 59),(R u71 Z2002 71),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,(R u105 Z2303 105),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4006,Z889,Z889⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3660,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4110,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,Z2729⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3828,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1417,(R u121 (R u105 Z2102 105) 121),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1541 32),Z2346,Z3323⟩⟩,⟨⟨⟨Z189,Z3559,Z189,Z189⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1789,Z2580⟩,⟨⟨Z431,Z3715,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4127,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2760⟩,⟨⟨Z578,Z3863,Z578,Z578⟩,(R Z1453 u61 61),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3950,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1581 u96 96),(R Z2381 u106 106),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1828,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z480,Z3752,Z480,Z480⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4146 u48 48),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1967 7),Z2796⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,Z1486,Z2266,(R u128 Z3198 128)⟩,⟨⟨Z772,Z3968,Z772,Z772⟩,(R Z1661 u41 41),Z2413,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,(R Z3994 u106 106),Z845,Z845⟩,Z1722,(R u128 Z2471 128)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,Z2701⟩,⟨⟨Z521,Z3803,Z521,Z521⟩,Z1353,Z2011,Z2820⟩,⟨⟨(R u6 Z650 6),(R Z3917 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1528 u96 96),Z2311,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4012,Z898,Z898⟩,Z1768,(R u57 Z2505 57)⟩,⟨⟨(R Z391 u41 41),Z3670,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1130 7),(R Z4114 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z558,Z3833,Z558,Z558⟩,(R (R Z1427 u84 84) u96 96),(R u121 (R u105 Z2109 105) 121),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1549,(R Z2353 u48 48),Z3331⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u84 84),Z4031,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1798,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z442,Z3721,Z442,Z442⟩,⟨(R u57 Z1231 57),(R Z4132 u48 48),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),(R u56 Z2765 56)⟩,⟨⟨Z584,Z3873,Z584,Z584⟩,Z1462,(R u105 Z2200 105),(R u128 Z3096 128)⟩,⟨⟨(R u71 Z727 71),Z3956,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1585 u96 96),Z2395,Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3606,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,(R Z4066 u106 106),Z1035,Z1035⟩,Z1835,Z2630⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,⟨Z1309,Z4151,Z1309,Z1309⟩,(R u7 Z1974 7),(R Z2802 u120 120)⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,Z1491,(R Z2270 u106 106),Z3211⟩,⟨⟨(R Z790 u96 96),Z3974,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u65 Z1679 65),Z2418,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z856 20),Z3998,(R u20 Z856 20),(R u20 Z856 20)⟩,(R Z1743 u106 106),(R u128 Z2477 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4089,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1878 u5 5),Z2713⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R (R Z1370 u89 89) u123 123),Z2038,Z2832⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1533 u96 96),(R u105 Z2320 105),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z903 20),Z4017,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1773,Z2548⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),(R Z4118 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z565,Z3840,Z565,Z565⟩,Z1434,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3939,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1560,Z2363,Z3339⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3572,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),(R Z4052 u106 106),(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52)⟩,Z1806,Z2594⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,⟨Z1237,Z4137,Z1237,Z1237⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z592,Z3877,Z592,Z592⟩,(R Z1478 u125 125),Z2214,Z3158⟩,⟨⟨Z735,Z3960,Z735,Z735⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),Z2401,Z3386⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4070,Z1043,Z1043⟩,Z1841,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z496,Z3776,Z496,Z496⟩,⟨(R (R Z1319 u89 89) u122 122),Z4156,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1979,(R u56 Z2807 56)⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1695,Z2424,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477894 ok2477894)
