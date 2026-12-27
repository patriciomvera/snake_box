import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2446982 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (lf 12148121765) (lf 15235342531) (lf 17114603743)) (node (node (lf 1695889) (lf 12080685108) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 14228267092) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 15101206729) (lf 139104127639781)) (node (node (lf 12684861589) (lf 139651399532616) (lf 12684861589) (lf 12684861589)) (lf 12685107357) (lf 423388948615282714) (lf 8389361724))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (lf 15637880997) (lf 125907571876035) (lf 53332622835744)) (node (node (lf 1543675923) (lf 15704563818) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 7315497035) (lf 15638241481)) (node (node (lf 88520954929301) (lf 100065759117336) (lf 88520954929301) (lf 88520954929301)) (lf 1405189058262908952) (lf 50583239688212) (lf 7449960495)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 68725987057755) (lf 140204310257855))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 12027628456416746422278) (lf 1013430876934635680)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 15906611405) (lf 495455339820105770)) (node (node (lf 50031738707987) (lf 123157382692916) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 135254830153926) (lf 15906709713)) (node (lf 10805813401) (lf 17114325167) (lf 123709890977997) (lf 3178761))) (node (node (node (lf 1679493) (lf 3285391) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 128107668906183) (lf 1053967672365564066)) (node (node (lf 117110136283283) (lf 16644104312) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 14966972619) (lf 1071985919098699946)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 855787295844221082) (lf 136904298930389) (lf 2040055)) (node (lf 15235063971) (lf 104466222612640) (lf 9298167940976811278492) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (lf 8412526040113556504708) (lf 55530236715075) (lf 14967070927)) (node (node (lf 1433759) (lf 12483338298) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 120410282221763) (lf 1044961022799544484)) (node (node (lf 12282159251) (lf 15033573472) (lf 12282159251) (lf 12282159251)) (lf 7010591510958326464662) (lf 5704933395) (lf 139104127639725)) (node (node (lf 1302559) (lf 128657088397396) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 122610379350171) (lf 16980476092))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (lf 1044936279761125512) (lf 117111747322053) (lf 123710025179345)) (node (node (lf 1812127763) (lf 16912523388) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 6241755205) (lf 15638241481)) (node (node (lf 88520954912905) (lf 119856968712216) (lf 88520954912905) (lf 88520954912905)) (lf 1515703) (lf 120960776315076) (lf 8523735087)) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 51133398294557) (lf 140204243140798))) (node (node (node (lf 13490135177) (lf 3277139) (lf 13490135177) (lf 13490135177)) (lf 129204361715875) (lf 927851487757353094) (lf 6778806339)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 6376005711) (lf 131407546245347)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 279256166205636650) (lf 135254830006422) (lf 15973843152)) (node (lf 8264866511433774596240) (lf 140200551866551) (lf 139103053766869) (lf 3195149))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 8560262142083443769540) (lf 55531981545509)) (node (node (lf 117110136348821) (lf 17046757502) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 16040845519) (lf 59930565189677)) (node (node (lf 4093911069) (lf 125356808634426) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 136903762026649) (lf 2023607)) (node (lf 8338730055520019054755) (lf 1597507) (lf 53332690034767) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 55530505183301) (lf 140202699612319)) (node (node (lf 1187857) (lf 14228168788) (lf 1187857) (lf 1187857)) (lf 1071961176664260774) (lf 129206509461699) (lf 7449665575)) (node (node (lf 18143619768341) (lf 15704662122) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651826838) (lf 1744981) (lf 16980484301)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (lf 12685058205) (lf 999920078253801626) (lf 2089087))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (lf 58827026554915) (lf 7822338331541218279556) (lf 123709890961569)) (node (node (lf 3025491222364862709779) (lf 1187847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282388643) (lf 13758980293) (lf 16712016073)) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515701) (lf 120960574849172) (lf 16040943791)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 630801) (lf 3277151) (lf 630801) (lf 630801)) (lf 1053937981860438178) (lf 44535120453641) (lf 811043)) (node (node (lf 46732801187861) (lf 14630838362) (lf 46732801187861) (lf 46732801187861)) (lf 270245118056103956) (lf 6375989319) (lf 131407411962059)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 14564368537) (lf 811059)) (node (lf 3422855203) (lf 140200551833759) (lf 123709890928845) (lf 3326221))) (node (node (node (lf 253959) (lf 1106053) (lf 253959) (lf 253959)) (lf 1433647) (lf 8560262142083443753096) (lf 55531914428452)) (node (node (lf 7822230220957885309060) (lf 12080783412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 34638307581975) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 6241624093) (lf 139650460008506) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 9150593986187708924056) (lf 136905708208312)) (node (lf 10773132750418740527108) (lf 6644342851) (lf 69825498701855) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 1187977) (lf 15033475168) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 1053955576194228418) (lf 6577242150)) (node (node (lf 252219172996694036) (lf 16912621692) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279136309) (lf 51132995510293) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 122060489179290) (lf 8523595838))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 8412670172896167501956) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 10201653272) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 14832771277) (lf 59930565173323)) (node (node (lf 7969822190145161560200) (lf 102266661453876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622837) (lf 14967054487) (lf 140203773485231)) (node (node (lf 10625756950164884652048) (lf 139654889193596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17114325179) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 1417361) (lf 3244397) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 43985364631560) (lf 15369789635)) (node (node (lf 86321931657363) (lf 15301927012) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 14027448519) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 128655075131446) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 16711885001) (lf 2023603)) (node (lf 6644129827) (lf 12819308705) (lf 139103322218653) (lf 3260687))) (node (node (node (lf 647215) (lf 1187973) (lf 647215) (lf 647215)) (lf 4228243499) (lf 58829979639883) (lf 130307497681061)) (node (node (lf 10256524826167014998022) (lf 12483436602) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 279253966913847318) (lf 14027448521) (lf 15906726117)) (node (node (lf 14832345243) (lf 125357748158536) (lf 14832345243) (lf 14832345243)) (lf 11658617006051033448476) (lf 52233044189211) (lf 2072701)) (node (lf 15369281699) (lf 13356277955) (lf 15101321435) (lf 3293473))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 286727) (lf 286727)) (lf 15369347237) (lf 1017924579749298371) (lf 15101321375)) (node (node (lf 1302663) (lf 12214255621) (lf 1302663) (lf 1302663)) (lf 4058562945784431853606) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 10671562903) (lf 14630469649) (lf 10671562903) (lf 10671562903)) (lf 100617327796375) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 16980091067) (lf 423388948615217178) (lf 68726725247036))) (node (node (node (lf 73733) (lf 3277119) (lf 73733) (lf 73733)) (lf 101166211170440) (lf 117111747289283) (lf 53332488618016)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 5436448837) (lf 1908965)) (node (node (lf 101715094462613) (lf 102264782405656) (lf 101715094462613) (lf 101715094462613)) (lf 12416639157) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 14966595743) (lf 138553498501216) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 53332555816989) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 13490512067) (lf 1859683)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 8707854109071898132676) (lf 495455339819909162)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 122060287819926) (lf 130857723298000)) (node (lf 123705863938201) (lf 17114325151) (lf 139103322218715) (lf 3211529))) (node (node (node (lf 1417373) (lf 3309935) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 128107132035269) (lf 1876069)) (node (node (lf 99516339658901) (lf 16912449543) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 16040714443) (lf 1941613)) (node (node (lf 1946378261) (lf 116560715481146) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 123709622493337) (lf 16712130743)) (node (lf 11476983971) (lf 12752224416) (lf 9298154428528259072156) (lf 3227925)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 46734412128323) (lf 17114587355)) (node (node (lf 1695903) (lf 13422362629) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 129206375243971) (lf 1062975421309026468)) (node (node (lf 12282224791) (lf 15301640209) (lf 12282224791) (lf 12282224791)) (lf 9076653869361651925158) (lf 6107586627) (lf 16980484325)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 121510733373595) (lf 16980345020))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (lf 127555698213000) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 5570224147) (lf 17046683653) (lf 5570224147) (lf 5570224147)) (lf 12148170915) (lf 7315497029) (lf 16712016073)) (node (node (lf 119307817394325) (lf 123155503644696) (lf 119307817394325) (lf 119307817394325)) (lf 12416639129) (lf 990910679573102740) (lf 13503584176538449985582)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 68725718605901) (lf 140203706269886))) (node (node (node (lf 7379382255801213173892) (lf 3342675) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 1646665) (lf 6778806307)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 270246767524986916) (lf 7449747535) (lf 130307900334283)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 279256166205636634) (lf 15101272277) (lf 15973810384)) (node (lf 1335331) (lf 140200551866543) (lf 121510733455517) (lf 3244301))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 15906218149) (lf 8560226109437932765320) (lf 59930162274341)) (node (node (lf 6641530511650192507012) (lf 10200743953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 136904298930377) (lf 2039929)) (node (lf 1351717) (lf 4765294659) (lf 69825498701915) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (lf 11745419427) (lf 55531042054213) (lf 17114587343)) (node (node (lf 139273) (lf 14630469637) (lf 139273) (lf 139273)) (lf 1466419) (lf 129207314800843) (lf 7382777926)) (node (node (lf 13745439023113) (lf 16643981329) (lf 13745439023113) (lf 13745439023113)) (lf 9076653868811560468630) (lf 51132995625029) (lf 16980484269)) (node (node (lf 4228112411) (lf 125358956118106) (lf 4228112411) (lf 4228112411)) (lf 16980091061) (lf 122060556427418) (lf 69826438225983))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 8412634141899923931268) (lf 123709890896033)) (node (node (lf 10134659219) (lf 1105937) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 14832738507) (lf 1925227)) (node (node (lf 7969822190145161576596) (lf 138548666662936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622745) (lf 990910679573102740) (lf 17114718415)) (node (node (lf 53328528793625) (lf 139653681234026) (lf 53328528793625) (lf 53328528793625)) (lf 12819325111) (lf 53332555767837) (lf 3195139))) (node (node (node (lf 630813) (lf 3318163) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 44535120437257) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 15033171975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 270246767524872212) (lf 7449731143) (lf 131407411962027)) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 15101272265) (lf 679987)) (node (lf 6644080675) (lf 9371806279240076607646) (lf 139103322218709) (lf 3162383))) (node (node (node (lf 647175) (lf 139269) (lf 647175) (lf 647175)) (lf 3288719399) (lf 1663051) (lf 59380406452260)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 279253966913945638) (lf 12396576851988690042896) (lf 13429720636300764741676)) (node (node (lf 10805813403) (lf 116561655005256) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 1794139) (lf 1121531562716496056)) (node (lf 10773348923200854310916) (lf 5570617411) (lf 69825364451407) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (lf 819750800901554310) (lf 97926681115943859833552900) (lf 53332622934096)) (node (node (lf 1319057) (lf 15301640197) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 1679437) (lf 7382548518)) (node (node (lf 252215324504653832) (lf 17046683665) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279136281) (lf 50583239802948) (lf 1957999)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 1810525) (lf 69826371108926))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 1630279) (lf 1013431976714764448)) (node (node (lf 12013723795) (lf 12080021511) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 15906513101) (lf 59930565173291)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 1515673) (lf 16577667223) (lf 1144045712696787118)) (node (lf 10805829789) (lf 12819292335) (lf 68725718556701) (lf 3293443))) (node (node (node (lf 1679505) (lf 3309933) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 43985364615176) (lf 15369789603)) (node (node (lf 99516071190675) (lf 15704342535) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 14966989007) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 14564270233) (lf 1859763)) (node (lf 3615787041520735256611) (lf 12685090977) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 9961593105864873607174) (lf 10200743941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 58829979607107) (lf 125909316706469)) (node (node (lf 10256632915856606773254) (lf 13422362641) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 279253416822489110) (lf 15101206735) (lf 16980484331)) (node (node (lf 10805813397) (lf 128656283091016) (lf 10805813397) (lf 10805813397)) (lf 11658900734477227884572) (lf 51133398278171) (lf 68726792364093)) (node (lf 99517413499043) (lf 13624713411) (lf 123710025195727) (lf 3178789))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (lf 15369412773) (lf 1613893) (lf 140202833862863)) (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 120410416455883) (lf 1062977070778040516)) (node (node (lf 12282175639) (lf 14630920282) (lf 12282175639) (lf 12282175639)) (lf 105015642742935) (lf 6107603027) (lf 130307900350637)) (node (node (lf 14832607389) (lf 123159530176596) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 414381199000682522) (lf 139104127525053))) (node (node (node (lf 172037) (lf 3309887) (lf 172037) (lf 172037)) (lf 127555698213028) (lf 125907840311491) (lf 123710025212113)) (node (node (lf 3422724115) (lf 16644087928) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 6241787981) (lf 136904835899593)) (node (node (lf 119307280507029) (lf 109961363914776) (lf 119307280507029) (lf 119307280507029)) (lf 12416639157) (lf 121510599237781) (lf 69826438324271)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 51133398294605) (lf 140204243271902))) (node (node (node (lf 9739988966106397196292) (lf 3162451) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167038635) (lf 13893181639) (lf 827491)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 1695823) (lf 486447590205374506)) (node (node (lf 10404368998033204142098) (lf 128654940913716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399019) (lf 135254830153878) (lf 15973843176)) (node (lf 15100813469) (lf 105015911309487) (lf 123709890977949) (lf 3227913))) (node (node (node (lf 1679517) (lf 3342703) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 128107668906181) (lf 59930162520133)) (node (node (lf 117108525703317) (lf 16912539772) (lf 117108525703317) (lf 117108525703317)) (lf 828761849185206420) (lf 14966972615) (lf 68726792478821)) (node (node (lf 4093878299) (lf 119859250413626) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 136903762026697) (lf 2089207)) (node (lf 12013887651) (lf 12752191648) (lf 9298167940976408625308) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (lf 3691307043) (lf 55531042021443) (lf 14967070879)) (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 6715326495144419672198) (lf 15302008932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651925142) (lf 6107586579) (lf 15906676941)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (lf 127555698196616) (lf 125908377215173) (lf 123710025113761)) (node (node (lf 3422773267) (lf 17046741118) (lf 3422773267) (lf 3422773267)) (lf 12148170899) (lf 7315628109) (lf 2040041)) (node (node (lf 119309428007061) (lf 125354526933016) (lf 119309428007061) (lf 119309428007061)) (lf 16711622839) (lf 120960776315028) (lf 17114718443)) (node (node (lf 14966841503) (lf 139653278580836) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 68725718605853) (lf 1148553160883421374))) (node (node (node (lf 237585) (lf 3178845) (lf 237585) (lf 237585)) (lf 129205167022243) (lf 44535120453701) (lf 876643)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 270246767524986900) (lf 6375989323) (lf 130307900334251)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 270248416591036442) (lf 14564368585) (lf 15839592656)) (node (lf 2617548835) (lf 140200551866527) (lf 139103053766861) (lf 3260685))) (node (node (node (lf 385041) (lf 1105925) (lf 385041) (lf 385041)) (lf 15906349229) (lf 8560262138234951729288) (lf 59380406698052)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638441930791) (lf 1712209) (lf 68726792478765)) (node (node (lf 4093878293) (lf 136351925076026) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 123709622395033) (lf 136905708339416)) (node (lf 55528894275619) (lf 5033730115) (lf 53332690034719) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 1335431) (lf 1335431)) (lf 12282290339) (lf 55531042086981) (lf 17114587295)) (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 3691421747) (lf 129207314768067) (lf 7382777894)) (node (node (lf 18143619768329) (lf 16644186232) (lf 18143619768329) (lf 18143619768329)) (lf 1515577) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 6375596059) (lf 128657491050586) (lf 6375596059) (lf 6375596059)) (lf 16980091053) (lf 999920078253801626) (lf 8523726942))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 8412670170696942895236) (lf 123709622460577)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 15906480331) (lf 61030211084363)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 14967054535) (lf 17114718383)) (node (node (lf 53328528777241) (lf 138555109113976) (lf 53328528777241) (lf 53328528777241)) (lf 12819325103) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3178861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 43985364631620) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447603) (lf 7449862223) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 16711950553) (lf 6577340466)) (node (lf 2886000675) (lf 12819341497) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 385055) (lf 1187845) (lf 385055) (lf 385055)) (lf 4228259887) (lf 58829979623499) (lf 130307766132963)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 279253966913945622) (lf 12396644407632502292496) (lf 13429788191944845393964)) (node (node (lf 10537361557) (lf 119860189937736) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 52233044189267) (lf 1121531562716496056)) (node (lf 11611185315) (lf 5570650179) (lf 69825364451359) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3195197) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 112713432342723) (lf 53332622934048)) (node (node (lf 1712273) (lf 15301910628) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 5167996997) (lf 60479716769830)) (node (node (lf 252219172996694024) (lf 17046839422) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279119897) (lf 50583239802900) (lf 8523735147)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 53332555817045) (lf 69826371108926))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 4899528771) (lf 1013431976714698912)) (node (node (lf 12013756563) (lf 12080701492) (lf 12013756563) (lf 12013756563)) (lf 31339638579237) (lf 14832738501) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (lf 2039993) (lf 14966907031) (lf 16040960209)) (node (lf 10805829785) (lf 12819292319) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 1286277) (lf 3342701) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 128106595147973) (lf 15772442819)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 16711884953) (lf 16510632114)) (node (lf 11208532131) (lf 104466222612640) (lf 139103053717661) (lf 3326223))) (node (node (node (lf 1302673) (lf 10201636888) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 100615582834835) (lf 13422960712) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 14027432137) (lf 15906726093)) (node (node (lf 12684894365) (lf 136352864600136) (lf 12684894365) (lf 12684894365)) (lf 12685107381) (lf 52232909905947) (lf 8389492828)) (node (lf 125905692565667) (lf 15235326147) (lf 123710025195679) (lf 3195173))))) (node (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 46734143692867) (lf 140202833862815)) (node (node (lf 1695879) (lf 12482723845) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 129206509478091) (lf 1062977070778040484)) (node (node (lf 100615985488019) (lf 15033171985) (lf 100615985488019) (lf 100615985488019)) (lf 135801968320663) (lf 5704933443) (lf 139104127639757)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 122610379350219) (lf 16980476124))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (lf 127554490237064) (lf 125908377182403) (lf 123710025212065)) (node (node (lf 5570207763) (lf 16912449541) (lf 5570207763) (lf 5570207763)) (lf 12282405043) (lf 7315529805) (lf 16712016101)) (node (node (lf 119309428007063) (lf 116558433779736) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974297) (lf 121510330671253) (lf 8523735119)) (node (node (lf 12819095707) (lf 128658162139236) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 68725718605909) (lf 140204243271870))) (node (node (node (lf 9740205138888510980100) (lf 3227987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816082649251) (lf 13893165251) (lf 7181475939)) (node (node (lf 46731190509587) (lf 13422362631) (lf 46731190509587) (lf 46731190509587)) (lf 33538930286629) (lf 5436465223) (lf 495454789460115498)) (node (node (lf 10404369013426501156891) (lf 136351522422836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576115755) (lf 135254427353238) (lf 130857723298000)) (node (lf 15100813465) (lf 105015911309471) (lf 121510733455565) (lf 3178765))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 128107668971721) (lf 59930162520101)) (node (node (lf 117110136316053) (lf 17046683655) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 16040714439) (lf 59930565189709)) (node (node (lf 6241361947) (lf 123157785346106) (lf 6241361947) (lf 6241361947)) (lf 855786745484361882) (lf 119311307448473) (lf 17114783927)) (node (lf 15235113123) (lf 12617973920) (lf 1826911) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (lf 3691372583) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 14227767301) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 120410416439491) (lf 7449894951)) (node (node (lf 1253401) (lf 15704342545) (lf 1253401) (lf 1253401)) (lf 9076626847213796245654) (lf 12470404363979179180050) (lf 15906676909)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 12685058221) (lf 122060556427466) (lf 139104060407996))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 125908377247941) (lf 123709890961617)) (node (node (lf 5570256915) (lf 139271) (lf 5570256915) (lf 5570256915)) (lf 12550856883) (lf 14027432139) (lf 1908937)) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639129) (lf 118761551593620) (lf 16040943823)) (node (node (lf 8191210140627843104918) (lf 136355146301546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 53332555767885) (lf 3162371))) (node (node (node (lf 368657) (lf 3277149) (lf 368657) (lf 368657)) (lf 837765199746654370) (lf 40136939708425) (lf 811075)) (node (node (lf 46732801155093) (lf 14630469639) (lf 46732801155093) (lf 46732801155093)) (lf 252230719546621972) (lf 7449731147) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 279255615845777434) (lf 16711885013) (lf 811091)) (node (lf 2885984291) (lf 140200551833775) (lf 139103053766813) (lf 3293453))) (node (node (node (lf 647185) (lf 1089543) (lf 647185) (lf 647185)) (lf 1062952877763674276) (lf 8560262142083443769480) (lf 59380406698020)) (node (node (lf 7822230220957683957892) (lf 12080021521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307680295) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 6241361941) (lf 138550948364346) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 136904298930329) (lf 136905708339384)) (node (lf 55528894341157) (lf 5570601027) (lf 69825498701903) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3227961) (lf 1597575) (lf 1597575)) (lf 12282355879) (lf 97926090784102505085681668) (lf 9371954918371161129118)) (node (node (lf 663569) (lf 15033171973) (lf 663569) (lf 663569)) (lf 3959857203) (lf 981897982156300482) (lf 60479716769830)) (node (node (lf 18143619751945) (lf 16912449553) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813337) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (lf 16980091037) (lf 120960977551514) (lf 8523726910))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 8412670172895966150788) (lf 1013431976714764496)) (node (node (lf 12013707411) (lf 10200743943) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 14027432133) (lf 61030211084331)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622745) (lf 16577716441) (lf 140203773485263)) (node (node (lf 10625473221738958618640) (lf 139654620758136) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325087) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 1286289) (lf 3195245) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 40136872591368) (lf 15772459235)) (node (node (lf 83418980840616371454885892) (lf 15301640199) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996995733) (lf 14027448523) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 15101272217) (lf 2023651)) (node (lf 3422871587) (lf 12819341473) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 647199) (lf 1089553) (lf 647199) (lf 647199)) (lf 3154468903) (lf 50033081278531) (lf 128108474425541)) (node (node (lf 30238650343447) (lf 12482723857) (lf 30238650343447) (lf 30238650343447)) (lf 252231819058266134) (lf 14027448525) (lf 13429788191944442740780)) (node (node (lf 12684861595) (lf 123158724870216) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 52233044189259) (lf 136904768684216)) (node (lf 12148056227) (lf 3615931174303144902723) (lf 12913153249393756454942) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3277117) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637880999) (lf 117111478853827) (lf 436900847076114464)) (node (node (lf 1204243) (lf 15704342533) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 6241755211) (lf 16712016101)) (node (node (lf 252219172996677640) (lf 98966247473176) (lf 252219172996677640) (lf 252219172996677640)) (lf 1405154423445291032) (lf 46734747664404) (lf 7449960527)) (node (node (lf 10805829783) (lf 128657893703776) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 53332555817037) (lf 140204310388927))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 5302198343) (lf 1013431976446263456)) (node (node (lf 801725406134829203) (lf 12214255623) (lf 801725406134829203) (lf 801725406134829203)) (lf 31339638579221) (lf 15906480325) (lf 495455339820105802)) (node (node (lf 50031738740763) (lf 119858847760436) (lf 50031738740763) (lf 50031738740763)) (lf 16711622809) (lf 16577716375) (lf 16040927441)) (node (lf 15100813471) (lf 17114325175) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 1417349) (lf 3211631) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 119311039013063) (lf 15772442787)) (node (node (lf 117108525670547) (lf 16643981319) (lf 117108525670547) (lf 117108525670547)) (lf 6936804533563976614036) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 123709622493385) (lf 17114800375)) (node (lf 11476967587) (lf 12752224440) (lf 8265136760400524181660) (lf 3178773))) (node (node (node (lf 1433745) (lf 12080021509) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 10268893331) (lf 14227767313) (lf 10268893331) (lf 10268893331)) (lf 135802505339063) (lf 15101206733) (lf 15906726061)) (node (node (lf 14832378013) (lf 138551887888456) (lf 14832378013) (lf 14832378013)) (lf 12685107373) (lf 423388948615282762) (lf 8389492796)) (node (lf 125906229436579) (lf 13624729795) (lf 15101321423) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2446982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9a58dc4110cd92c663728782962f0e4c4784b1592122c4e2d8877c96230e4c1734b0f8a0e14244e94b0d85560ab400f4b098c8e1b9c20a866c95d71b8c3a649df8dca1dfa3d9c86b0f651ec64ef807a8d2f156447e84130a9e2402227c29505e90f2636386c1094211f219cc3390459087e0f589110c8e027404c808100fe113c37186e50dd21b9c33587490e9a246438d873b0d5a1abc3c48787043e2c14111438981360c64575421f86d223f43238315043e1a5434981cd087a1a5c2e48551120a23b43d88755079223c4192838911ea0a7447c43c985261d9414a829711ea23e41e483130a721ea23d8c8b110ea02443a9850d00161ebc3d887c70ff601540f88aff81960b3234bc8fd0eca10ec2cd890115fe146c2828549120a049c2e18570889f07ac48886470cc6026433684050d2e23f420989010a9e245422783150446082c34a83151222027404d805b00b21c6c38e8749123a1c6458188f50632284c4784b038ece0efc3d3444f9222191c0f584050d2e23f4209890108120264227822304161a5438d871d0e421c7c48e85510eca23b43d3839f16120efc47a444f9222191c0f584050d2e23f420989010812113c38d871d0e421c7c48e8b030aa21d9447687a7073e2c34584c8b110ea024417982f903a20a8407b89c296071c7c19488f516060e7c198833b11e223b414a8b0b05e92c0e38e891d0eca2c0a227c6930d2a113c21f855111da2c24586c32911e92c265858b09066223c2585c8b110ea024407a80f713892c2614a88b110ea024417a811d0236063406189c48d2f027404c86af0e96089c235871b041610ec34b4b07844e1c6c582c20b0d292c0e38d87a696030d7c47c4aff8826182c3008905121214142ce851a95fb1f1c02a4af58bce17ac57a4afb86d21e0257cc3b907c52bde57288fc95eb163c4824af3880a11aa4eec7b113b92bc61cf836907c52bbe372877c95d72bac47a4aed819e1472575c3bf07c92ba606782cc95cf191c3728ae5882619b241bc869106d2b8e1fd84b1086d293e5718a3b0e22293a571c78b0f1217745414a8589fe2a1205dc0bb021928ee1cb8a3a95c312ec25b868495bf0ca41854ad995b22b762eb87150f0d2b6652a8ad895b707142ec863a95b31e1c3c485d914752b5e3d287a9078627fa56ac4c100d2176438c4ad3897a10c2568c4bd086d2b3604d809d1212155431f4acb95961c5438b8acc959f2b2c3898711159b279403483970f152b2e3c38789072a2792564c5990b1e152405c85cf02b9117e2a2845f0a912b1e0cf81ab07c527962e789e4958b1ccc27c874a95870efc3d44ac18676071c09b4abf8ada18fa55ec39305c52aee2a88546957317fc31b4ab78ba214a2536c17f098229b255ac4210d112a9618c8aa48453084c1144ab3842a0c3a558c89f0dca226a557c26900d1208e03d83af0fb221844114aad840a1a8c343481d90d62072555c6570eb92aa60ad80be954f0ca452e4aa5804e009454a4a73899229ca551c33107c92a8619883e694a300a40128a50953f0aa41be82e08fbb0cc41ee47bf80f61efc3ee4a9d86de0d2a54dc75b0db52a660ad8598952f1d4c28f4a95852a0b3a549c3f908912a463868068951f0e4c3c54a8d8e4e1e52545c6e30efd2a262168684950f1c443a64a858e1a1d32541c71114d92a063b383bf148929fe322869294fb191434c4a5d8766297253dc7290f2d29e6145808e94ef17cc391879c94eb17bc3108a7389961e52538c3350ee129be2fc854494db1c4c0344a6b8ec229a619e877094cf0c6c08f476d8d561db234ec71d0d391fb643487ec94cb179c3cc4a6385520d82530c07b028a1f543f7c86b0fdd297e157838306c12976157830c94b7193434a4a598c12124c2cc4a57884614a252ac71700d1290e3b28a4294a70cf43b74a518b621482527c5db0f0d29361cf81b107c9285e0148025142d292e1dc89ca949317ac3cc4a478bce1512522c2a706460c32521c54b0c021512520ca2510fd28fe2df8592947b0cf41154a3b872a01a251cc2a7064a0c3a51bca2f113528d6393879694671c2c3c44a31866208141124a2f8c8a00a40138670945b182c2a44a2b8b421e02514c43f0d25289e15982b1003d201e4338806865b0cb43b74a25804e00941674a23865a1dc2510c42d08e1287e3808788943b0cd43b74a1b90ce20c250cc64d0ea9285e282851e942b15342a34a1387260f9a508c3930f11283e14b836f059528362098670941719143374a09871e01a2503c5050ea927e625989f8940b1a2434384bf0e1e01a2501c6890d0e12fc21849ff89ce27fa500c6470dca1afa4ffc28f011d27f63af87a493f7191c36349f9896a1e1a4fbc3cd0796023a4fac65b0eb927ce39987a493e324ac067894093df030428e49ed83d61a2a4f5c15b0b2527a621d84ea93cf1a9c34249d1801607bc4e849e58b9a01a24f1c2b5056e007a4f0c6db0dc209b425a80688e731ce439b808e93bf1f543dac0550f6a1f224eec7af0015276e32e84950dbd276637089d78cba197c00f49d581a2274e00589d180aa1ebc43487c68e131f4c434883e8e0f1c243838068939f124c4e6c60f0b1d272e154837d06c127261d28796938f104c4bb49c5841a083c4e1c00b00f61ecc43587d493831f5403d49bf87fa0fec36c49bd865e04da4ddc1050a8d) (ReplayFast.packedGroup 6 0x15042a4812715cf24745d8879690630e2429d891d168201fc04088310e361cec37d8b49087622d404086930c862d6c4e4875d08922e1c47c483188762e643858bb114fe24323ebcb410fae15242a283890a762d0445a808116921184224840117811f5e1c4810511da1f5c21d853b0b92240448e859b17621a4c3a78645162e24323ebc10915ce04143b5853b0b8617245a085410ae224042cd88310fad2b9e29d8389123a2d0403e8879116a1c7457389109063027404c874f16b62bcc28d47d78a760e2448e85c90b862424082876b168215042b8844b1162024403f80810d261a545bd8b570e7617c42f78b550f2e1a8413e890d00f6087c3eb867110ce0fac418844096f714ec5a0810900fa21e445a8ae793ae2f121c4cb4115ce2e745bd8b9d0e361d943d483bf11ea1a4c1c4843b172b03cc2a44ae792322f3c3b2853b1682027404d807d116a020402d85bf120218fc3d48b9d0aa6155c38d8b7b0e5a23f44888ae7121a1a4c21d854916522e54086875d0cb22f425e7c9190eca14ec5a0807d00ae22d4040805b0b3617945e7871b16f61cb4488869308761df42a085490dc61b942918551121a2ca40868bd10cb21a8c3424bd190f222d400f8a2713e92ca600d80b916512f3e5a08b9c95e32bc43cb4bad8eb614ec03f805910f222d41cf8bad123a0e9447c838306c20d7c0ad81e713ae09425d6c39f1799049e1cf88f501360e9447c838307ba049c5d64bcd96821ea25e5c20504452f2603e8057178f02f40ae4bc187fe16645e0875c978b2efc3ae4bc3819e1482513c879116a289a5e0c07d00ae0abc159815c977f1da42a48109055e0ac45648495003d2ef6157875c9777082c56f4bb98e361b6a5dbc33b07b92ece1cf8796975b01f445a8b9b821a02ec592c0b906c10e263d48389073e0ee4592453b9682027404d805700b614ec5cd863f0bbd2e8e4eb875c97372e8c2e98909120a2e6c3b4876511ea2eb448e4b9b9746174c484890516822ecc48e87a50e362e6a5dac2b90eb92e6e5cd890d0c8a14ec5a08693087615025d9c5eb17621e525d6c5eb17592d2604e807f01022d545a4874c9763027438d87490df62ebe38e8910975b1e64591c09b16452eae3228754974714ec5d14b9b8a762e6c5d1c05700b617845a08b6f813a026c31f4b4396de2d0c47a4a218e361e5a352c6a514412e6e5d18b9a9443027404c8a2097471c6c29d89051682027404d8ba30e5a247431f8ba512112ea63508a88974f1c2c04e869f0e992e962f587949747244438d853b168201fc040873b0c9a1a4c5d0c43b173f1d942a0453b920a015c02d859b0a76152c2a985571202178c47e88ed0a0a2cd44868505162f1c2c3c48aed162d2e763b287a497371c2c5ccc09d0e912e5e3cb839f07c52cf6350874c94271f5c03d4389862a0e2450988f08a77241402b805b0bbe1784484853b167a24745a087650a921e9421d871b16f61a4a59ec9090bd62cf25c6c07b0fb221843fb81b68a7714ec48e85eb17192e4638d8748971b247459ec09d01361e543cc871b073e2cf43a44ac3874a1e6229dcb41171a23e42a7853b122a2e445614b9580fa22d418080ba958703cc56188f50f520a745c9c39f05e92e465b78ac311e92e3e3b38ac2971b2d041dc87650f512e2e00d815b16512e2607982f4970f12544ed835d0b312e161b48b8097071d942a24b818b361e025bfc36f0f012c9659288f896fb2444396874896f71cb4326891096eb1b8c3be4b5b8d4219144864b4196b62d0448c891d0bce166c5ba4b798efa1c6c5bbc6e30e91048e03e88b5024602cc0864b7581361e641cf8b7395f60f8a5b8c39f06d20f725b7c09b01320c5418c831b11e223b42a880e702712db61d988f896832d04040807d0b92174c30b4b6b8c9a1a4a5b4c29505952d9e1cf87a696cb10ec5974b5f81822d7a5b1c0e105cd2d860828aba96bf10142974b5d880211225adc05b0c16015c30085e1166e24444828765013a026c5ae8b550e921e9c3c2870b073e0efc1dc83e711ea23e414e890d0c8e0c5419d833111da23c45ad871f05e60bd43aa850b16152d76305890500ae016c30085e1166e244404e809b0e361e8c1f283e30f0a0e0c1c9864d0e9a23e44788b5b852e0c54458887501221abc194833b11fa23d447686950d261d5421e843f0a1a2c2c4e283a305e92d0602d80571682180430585de96832d042f3891d16ae1bec04e8b5996a21d225abc911165624725aac09d0e952d4e2098b4f0e912d4638d8794969f1b8c3364b4d83d62d2e06782ce96931bec39d4b47813602645a2c10513792d0e04d8099062a0c745a14a1381360c545094b4391da041409b4b4180b6015c2f285f90bc52cfe14a8754967b1e141f14b3b873e1e6259cc37d07a52cde04e872d0df61d2259ac4130a352cce38d874696630da41654b2f8e361a4a078c911043e03c447685511202191c2ad8a0d11f92cb63b2875c96571c743ca40f181e21982594c4990b3103c607886e312221b943c4891881e3244433086e512320e4c0784a2d8eca28b2078c0f1122a0da4060821f1651198610f8660965323c418e82d28cc3244416bc6470cdd03c6087805710f21d842a780f101da0b5c00c801b0cc619843ae4b278ab223f2592c29d05e92c8e1cf83a507c62c861c188f8963f1c7434a4b1d8646)) (q (ReplayFast.packedGroup 6 0x17bc03d87d510d61f243fe8c0310521e041ba8055094e12ac311845b022a045c17b82cf039a07ca3e9c29517f2044c3e985ef0996134c30d84590ef6045c16647d3852a2fec38d86e3180223fc44788cb00f61f5443587c9180620a44c387810d460dd43a3805509da12ac30d84550f261a4417947c797f223fc44788cb17fa1f1c43487d318121e5c3ca83ab0bde01ea604c88f11fe2ff43e388690fa60a545fc88cb17f61c9c03d4c0784ba282a602c1b10c4520a62da877b00aa106e12f82ca8227300414a831917f61c6c5fc88ff111e232c53a807b0faa1f4c43588690f9220a43e08bfd0dc6300c4c386a30e8e13b431086230f2616d43bd841b05ea0b3408980448837116422d83eb0835300e37786f100a930062db8bff86ee1e025fec77f0efa0ddc1ba85b500a92fee140827f05e52fe61d68bf78be21e625fac0cb06ee0b325f8c3ab0f612fbe1bb878117d705bc1664bdf8b1e260a3e7c05510a61f3a5eec74f0cd92f5e2d08982973718d43a644bb8e8a12ec3a54aeb83460f924f1cbf10e722f7c19d89f7131e278c3ac86af12022bac1f18bdd119a06fc3ca85e717362f5a4f1cbf10e7225445ef831506760cc449e86af13c52f461f9869293c7112c4fb898f15d6278c2a98bd093c72f844fb898f052a278c5f54aeb9202224457549e3924e233447f888f1196240444883e317ba06c44f183e917de0bc43cb4bd18a022f443a64bf3838a0f8a5e8c6e317a20da41c1877f13192f46480889107c62f440e28693152219144c34bd188762f443ca4bf18e7225445ef8331127a27dc4c7829510571c6c22588ff111e1c744c486af17921d144c286e30df21bec4c3898d0c8a20ac3aa4bef823a046402380c30f861ece3d9800a97bb2f741f14bed8eca1e9a5f5c2f70d3603cc21d87950bce152254dca9b06bd20ae3bf877d0cda0ddc1ba85b507de015420b87cb04eb219c415427384ea09cc1794be986d203041664bd587be2f541164be787061e225f2c0b502ea03ba5f1c5a10ef92f8610686510d292f5e44888cd0aa62f5c480835f0a8610ec2228693011e1934125898897bf240444886af07be2bae1b4838307020dfc4c6806909fa2bac3bf4bdd97460d825edc5eb16551c26279870900f52f66126835e97af1d644f184430a8d1ac63b086b097ab0da40f582ca8ee71d843b94bd3840a2a7a592c2b716492f462f3854093ef1d9446689010f4e1ea4309873513ed2f3e30587ac974706740b981c88e731da439c477586d21dfa358c6b10ee91ce619482af0616082c52e810b119a240410b808f0e72263c5d186950c8a19344c38aab13112f3624884029747233419482af14ba0424448871d17451ce646689010c261eb438d87390d2a19344c44bc98a021d2a5e2c4fd0e8d2f061b3835f02ee27825dfc37d07b92a463878a9097472e8c4c44bad853a0e941a54b998b921e2c188c5930b1e09b40bb89f900d10c26188875906111f5e2db87d70f012e5e2738746971717742ed80689713175c2ec8068970f0b94170818101d9280e50180310d112dee3228ae4943b1ab450e4b6b83f21a1a5aec4b90e992d6e2828aec94f3010453c4b578e6a0f2c3d34b558e6a1d2a5a4c73507821e9a594c02d006214ba591c50516691db63b085590ed92c5e3b086ad14a52c363268a0695cf0a5c14a894c959b153c2964ac989721d22513c3830f1527de04789f7144718543d449fd82ee165a4f3c8690fa5275e1fd84988d2f00b4018853087130a5c165435d95de24421a9c20b0d31049e43c88b51619048e29d8123024e24541a9855d0ec21a5c3ae88b516820d742a4807d017621e45df89110c9a0e2445a807d168214ec0918127122a1d8434b875d06ba15241a9855d0176289c1578ac907f60bf404d89e70f0a0f9a34bcb41024e245429d835d06a6190c4eb86970cb20e224ebcb410a76048c09389150ec20d742a4875b0c8603cc1a9855911fa157447685c9120221e445a89d70cae0424059890d11ea2eb450681eb13fa23c414a831705e927f658881228d2f1d842a486430aba01f445a808100b62ca40868bd10713243434b821f0ce10d76093891506a6156445a808116ba10ec0938915024614ec3b08b4110f222d43ae83890b322f241ac835d13c62f344fe86fb13b527f6488891d0d4b1c745b54389824e24541a98559116a02041ff844886a7049c53589148247048c093891500ae016c2a785550bc9048e1c489190b36288c57388f10d4a048c5bf88f8824714ec093891516821d842a28541013621e445a89e307fe0fe42cc852f06a60d6409183dc8d4b166c29d8127122a24641c48b410ec215145118ae70a8221e445a808113fa03fc3ae89d70802112448886a515de24324fec8f511e20a543b0854501e601f445a808100b623b40868317017227f448e82f50102016c56649fd8ec2151405c89fc95cf049c573891493fb1d7459485990da227f2566c39f074a2b3447c4ae78ec229c2566cb8b06ce1d7436b859894472d0404e809b00ae016c31f85e48713049c48a8b41071218645664389824e245402b805b0bca1d842a78a22824f049c1c4891d1232027404d859b15cd2bce04e809b15cf1df43c086e306d21d2438d8b9690630e7c5c447d782d21872093c389024e1da447a891d16462b9a093c7d70712247447a8b411062) (q (ReplayFast.packedGroup 6 0x2eaa61ec29d05e530ee11f86dc987314bc1fc8546986f26842d08996986b136c272846e9867306c2008546978309345e04c3181d20e441714c2f92b21b944ab4c2d810201f430b4c2b83460722614ca9100d210bc3454c2785120a340f44c25849a302436d4c2398121b62610c08d09c2307e37088bd049d3076030805d0bc21a5a60dc043007e151a58fc64d163d30664cf85a1132930466088c1793661b944d64c1583520572608c9b314be26b2606c0f112192f9632286e50cd92f4e435885714bf191c33648e9805e00b417248e58cbe0aac3ae48e18cba1d7246ec15d0b2d2366006800f057123564ce85a11325234629781830a512336084830c919300b4018852a918b01940ae48c1805e00b417448bd8db2099c370401f9122007a45cc885117922a645488b8916b226445a48b3914a22ca436c8ad10d921ae450886a90d3223443448679102219a430c87d10c1215e44e885690a72224429484b912a212a438c3b314bd023e43c808e909321e4424484790ee211a01ec02b007900ce4378032904f0084413404b8056012a022c0930089011e0498046808b00d40224047806a011a047c871011d005e00b808e802b005404740138026023a00fc8cd003d22f6460801e9173239400f48b591aa007a459c8e1003d21b6474801e90d7237400f48699192007a433c8bd003d218645c801e90af236400f4853918a007a425c8d1003d212645a801e908f22cc00f4085810a007a041c083003d010e021801e8083010400f403d807a007a019c033003d209e436801e810f021c00f403f807e007a02ac82700a9002e413800a80f7214c03d47bb90a61eea3fcc8530ff11f3643087cc8f7b21843de47b990c21ee2419c86110651f4643387d08f6f219c3db481790ce205a3ffc8670ffd1fa643387e88fc7219c3f147c590ce1f12422c86b10ad20e64358838901b21ac40647fd90d61ff23f0c86b0fc11f6e43487da904321a4410480b90d2202a401c8691005143e424850e8fb7211428747d99096143a3e8c8470a1d01ee3ed807a8f9b1f6403d40558fa201523e5c7cb00a91ef63e6805480171ef400547bb8f76002a3dcc7b900151ede3db800a938b00e44e247d381361f4a56bc04315ad1ebe01387ae8d3b193434e4a538d4e294a07cc03701f106de04a81b6837302540dc40d5804a035206bc02501ad07c601381f083e7009c0f940fb806e03ea108c0390421110601d8440883300a420c44178052105a022c023008913d604b84f489e7025c27940478046011a069c02501a52e8e1988bd29527010c5494ad380622b4a568c03115a102ee01f80ba8893010c2244435806210d2281c09d0a0503ae01680ea81db00b407640ef805a03ba025c03d0095072604d81c893ff010c4ff410d807e0432218c0310861086e020821a886f00c421b4433806210ca21cc03108710826017820895c7026c5d149d9805a2f924ebc4b113ad20ae0188ae28f5f19143278651001607cc3d788690ff5044e08983b9131e3034198893d0766254419d8927062a233448083b5076e023c262839f13b2261427d882a981b044c1dc898f119a24041da83b7011e30346084c13809204da608c98513b30e7c4ec8796981f124c2c7482b8f2e0a5447f888f11961c6c415874b0e9225cc35186e3130e1914336879905e60bd4204819901ea2712606c8cd1202044c1da83b7011e13ec1dc898f073e30343cb890111221c6c38e874918122622606c381181707141f34bfd8df61e225efc3830fa60f9a53ac4930db129b60e083e693b31c6c38e8989073e233444887990bd627624fbc4e909b61d2a4f1c74509ba1d324ecc983092629641ad815b13b11f5602481388f93080c11647c78d9e165a39ccc010e4601ec3ea886b0f922ff437686eb00a90bc62108402822724044488a6d02262c5c4c589e312e629d419d8927066224f439c8951062a27dc48088910f2a179c3e3898505e20da41c083db06fe1e04034859b0aeb13fc31e42f18e7225444f18973162e262c4fb8a75062a0cec4938331127a044c3e389850f2e0eb43ca8295119a240444883e3036207140df82f1181a1b8c3be89011122302c2ba898885e30a5446688ff111e232c4808c0f1312193450c86950d260fcc178843f138a030c08c45758b36179c3268a190d7e15d42398bde981f1cc4397808e981b1d243a284ff09f60884034808f047a09ba089c9011122044c536c98d07060f8c3e9c78914da1e2a089c71b162e262c4f1897314ea0cec4938331127a1ce44a8831513ee2404448811306d20e041bf877f00d21b8c3e9874909fe2612089c71b14ea0cc449e89f7162e262c4f189730e722544480889107c606c40898985038a1c744c48c0b98121d2454d84ff048a01a2604c6fd0dfe01a25f8c7070f112f56122835e94eb1ce44a88b171316278c4668901112229d44c283df07ca0da41be838307020dfc0e3893d131a01a40258295063213fc3bf82cb17aa1b8c0f586a30e92088c4c3871b0416199c34a4a75962e262c4fb873912a2278c4b988ff111e232c480889107be0f941b4837d07060e041bf81b1127a263403482950632044c165877f0936097c5fc8c010f2e29d45f849e793ce01ea601c26704a127de4fb898e90531d9430087a88f8f1f1c3e9cc01052a2fe447f888f11961f4c3cb87950756) (ReplayFast.packedGroup 6 0x2b5e3ac860115ad36ae3d386150c260f040474cd1805a00ac6684da98ade35926d3c3b90f51369614087b09b472d240474da1882a10344e94d9f8b621e026cec4e10b2d366e016802b037a040409742b9801e00341c98383057136662a78b289b2f11242a44d958a9614b216bc1ef05ad1c16382870300d1364e07382e29b230194031871887370e641cd8068955f1e243c38687030a2aba6c7c1530b2d36360bc83649b170d8413283669b1309dc0ea82369b0f1d441654d85840a1c1438182e105ca06040344d839212005400988b493a307b44e84d8186ea35fe378877e9afb192c14c87549af300ec6bc4d7b87d611026bcc7b51ad935de2a5852895af2b5c2a04d758eaa0bd4179864f01ea35ce07b89c49ae30dbc1664d6f834a04326b6c4d1033627026b5c2f504fa0bda6b4c0c305360b32504cc31141119fe33f86810985307e3ad8c1e9acf005400b803e9acb071c09c4d638be62a3255cc4fb1571358632b873a9abf191444e4d5d880a14a2667c0970126333a6adc4ff0c81356638587869aaf14142c04d55816603aa6a9c7e70fea03ec0dc81189aa3073c12b82389a9f074c0f94d4d819e046a35bc3490d6e1e5a640c1c7065632026a5c1c70c75352622e83f90865287e50f870102461e1a6a3cac312ad312e2828baa95b7312c2ec8ada9a8b180c2ff8c9896df152c6a14a5581360274091863c8e2b1c5452a4a1f943e195c380802f00621a2a5a0cb4116dd350e01680311122174c2994b41813602745a086409a83174c2964bf1838e155c5a24adb98962fc41ca8b88912b2b6c00688950b8635042c981bf02b935062e185f90c752b6602a8842943f287c1cb8ad89a7f103c69ec5a50a3534ee067851e9a7316dc69bc3730f01341e1588d069a6b1f5c6338afc9a67097c3bf4d3186e21dfa697c6ed0efd340e14e82f51892142405080a91a061472696c55b18e534ae2948d2987f6349e25884328c3f06c430f4d258f8a1f2a691c6550ea934863aa86530f6d347e1668d1d818214c268dc5510a593466285864f0ea933562a68ccc83b3076466a4d178b6233f268ac42d0a5d344e549852e8ee7166c5bf455d8aba1dca685cd0b0b1d344637c868496c31da45b04d0f8562197c3ae49f5856227d2686c71d1361342e0d48596894b1884252861c9a1303cc08d4d0784320c2a682c175016a03aa530c54d0a890db614b836c90a30a5c166834b069203240ca8a608bef1f3442885f697d71c043c6436d86da2faa681c34f0696096413d8c8f138134061ff84df08912bfe14b836d15fd33fe11786da99fb025c04a862299f70dc43bf825b069133e61d483a71381317e14e8c5e99ef1e641d383a90f021df430d8ca506e2129c3d84cf5895e140a679c8f10026005c00a886699e31ed453d89c097af16c45eb4cef86de0a5c5bf8579869615e43cc4ced865633ae0828ce98ed20c32673c5a116fd06460c880a9028933960cb818d0239213e2de87bd109d338e00a88b299c323ac66fc0f302392a96552888298cf16d46334cd98aa23362622c7b5188a270266ec71d135d336e277862099b31da4082830d15760c2415882b30a520fe40204cd78bce31d2622c5ef194a29cc2da8c450c41335635d823899a710b43464c758ed231d2668c1050269333e22d88fa999b10b42944ccb884e14a2664c7f30289331e00280090a1d1af635e8238998b16c45bf4ca58bde3292660c9e719822702661c78b0f121c5c4f240c793ce27046478cb70a3a146c20a840d15fa031c3d94cc195fa102c3d94cbf9072270265ec64b0c921eca65dc71d133d32e66478aed196f141c28487b2996b195c3434cb383c6093a523c0f3148d32c63228a0c87e30fc43aa4caf8a3a1484643841515f932b64f389c115fa323c20a85209957279c50989c115fa323c20587b719531424064851c8817141c205851a98930bd45fd8c4901f131ce3b48c72994f13c422a4ca594e6186a226c44d0c41328e0678ca18ee221f264fc4130a41327632f82430db5326e14b836d01a20b320d1c1a307c5326600b801300812e6636084a10d8d298613d8a6086231e2c188878693fb17243c5878704da1a5c5cc89fd0e021c5403481770302165c2988c9789c2275a4fec5c90f161e1c1368697173227f40c0806913f2165c05a8c1493fb09b42e486970a5a14c42b284bf086601a41fd89fc992b104c49d4c938c9e19444e14c91880a147a647c5b30b5e1ed2646c2cf0a2f1d3c28b86708ee31d843b84c8b81e60462644c59d16b5321e283850913b932162d78c668ee315743b84c838a0a167459a4c81820a04ca63fc297143131f638e879698f714343db4c798dea015442e49bb8ed226ea63bc7db15f92d7e3388b5f059d31d62a88c73820a1512638c7690a8131be329850b0ea931b6276874898d715442944c699656267a2cfc59f18cf13c430d4c6583620f8a631c1050619318606787778b3a147219fc33f0eed317e1d282f498bb109c2014c5b8c9a269a62cc71d134d315e1d483a70f6131563ad830c98a705044e94c518ad21dc2627c4ad15f91c1e04b80950c41176e62585dd0bb61c1c51d8788920b241400b8013002a212a626c2970ea91dc619f877098971e1c3c583970e0d31263f48a12988f27e420184bf097a1e1a622c1b70f7a1fda621c5af1883105428d4c3f852e)))) (q (q (ReplayFast.packedGroup 6 0x2fec1414561867609dc1c1802b001e00bc1ef8223076a086a13bc8851b56222413b856110a221f44568011001e003445988a91622219c18c887916de22640e3800f001a0044588886706320e9414e802d00560bd4079855702612dbe1d2887710de00845fb8797146a340a43cc00f001a00445888867063222b41d2829d005a00ac00f833b05ea03cc2a8813490a30044007800d115221e400f885116de226243cc8ad001a003c00888a911660c6c5888867074a0a74018802f019e0bcc43c889d0e1627f6351868c90f30b3c105887710de00ac010802f039a07bc11386af111a104c322851f0a4219b464d8c87189d21464568031005a0044007800d158617ac6ea4561801a003c00882771152221458888670ac222644288ca11912366400f4851910a0034007801104ee22a4588886710a20c5c6504851801a003c0088277115222146d58879109627f44488b1110ce22245358ca3115a3284007800d00222c4443383a5053a0b341b4878b0b36214457648958ec21d72428c29d059a0dac1678c9b0ab2223414e887710de008417981cd190e2bf420785208ac3222414e85610eaa003c00680110c9a21ac50f8d5e8ac31584008800f001a141442585550bf222522b0c011001e003400f85611a8509de4448277110a36ac4288881057200b4017833105c9214630c88ad1b522142464c8c9003d21461b783a5053a21dc43780210efe2dfc67d8797158628d42bc836d095a21444274d65805a00ac6b24da9805a00ac18a8317063221f46d488a484ef2224008800f001a226413b8db710cd09de6d588ad111222141d2829d057221dc437802d004200bc17282e7062a0da43c08d3919f60d245fc8a3505e616d457e827713cd374e1f6847c9b8f092c0474dab9b8e374c3b28daa9bab23044254dd39b8e2e726e8cdb71131373e3de881f06f137362a4854d08911846308858e9b97033c6b84dc79b8e1d942334dc987861ea26e3c7350e66023a588c2b9005a00bc5884dc586fa0d7a5fbc3a917ed370e18e8ae89b830044007800d0b36170c4258dbd8a0a14726dcc3ad138136de34b8b7e9b6b0dbc3bf4bf180562fc26cecd9d0b25368e10b83bb061132e63da8caf938229d61d58bfb0f2d293643b80210e361e5c3ca83ab1af229fa511c24b0db51a5e008800f001a166c2d88697003d23062e4853085731d6415c8da31159119e1e18a228573230418a8011001e0034149875b10ee21bc0188021005e0ae434b889108ce22a453a868b113a0cc419d886710c236040678bf5059e29340f685b9195d236646c877c983b144c3aa4a758eb600c40178a75113a2bae351868894eb0044007800d11521b8c3bf877d02e216e41498a4d862a21dc4378011001e008400683310676219c4308d81019e2bf416781ed190e1d543c2c6690a3d146628c82ce88cf0ae44608a4d0f150ae62cd8011001e0034460829300ba018423388910f0a227415c88a90bc617943be878111b217e453a866b0a420b24198888094eb0034008800f0e9e230418a87590526283428b8869059e14042a988810c7e15141538333037e02ea46cc7550cca146a16ac2cf0cd6148215cc011001e0034460831508ce224414988d90f120da416a82b910ce0cac6dc48d98b360044007800d0f0a227414986e30df6228432387550a0a212c2e18899062a0044007800d194a0a4c3c2889d1142191c572887710de00ac010802f0cde236419883290676089c433888510c2082c16b81ed17f232e417983ab13812366008800d001e1abc43447858eb600c4008800f001a00bc34586e30e161df445444678b360044007800d1182119c46c88a91b6e174c44c8a750f0a319430e4a758f12293619482b891b32ca42cd8011001e00343ad8031005e1de43be87810dc60984345889d0dca1bbc4358a4d14ea1e542a585e70eb600c4017868b113a2ca4008800f001a230418a875910ee008446c872f0a9a1544322869508922184349827d0a9235e4079816902da046253acb290b3621dc43780210f260a042a588990c3a32943eb818d0f61293659487970e36152c46cc75b0db22ca40308c1d09261534281874888cf2ca42cd8011001e00343ad803100c200bc1cf87990f2e36dc38d88a90efa1b8c34587490e8a227431784670dca30742818a7510d52306008800f001a1d6c018802d005e23044338aeb003e14c42cd88d9115a2934454877d0f022dfc371836910a61a2c44e86e510d60f7c1cf835717721e5a526c00f00220034575801f11b222b4018802d0a62166c6db85d311321e64526861c91b3230446c87591b692bae46087591b7a22b446c87a70f521cd43998aeb011d23661dc83bf11b136fe0e383e49b7b003c00680110eb6017c015802f1b761a8c357889d0446223410584130c8a2c7c34a866d10d61c6c37186db050a093c157821a9b7700ac017822c9b732ba44304db7806200b4008800f001a14c42e485d3109617ac44c48c19b6e22b46dc8011001e0034153888511820da41548889072622a4008800f001a1e045d6859b02761a5c2c988910b4e212a6dcc2a911120a9c44285e7158536de3ac8da39b6e184c30a8da29b6f1d643d487a50e6a1ccc1e1808e9b6b1e9c3d487350e6618540474db38aaa29c23fdcc870ff607c26d8c6490c9627726d7cb4f0f0d36b6284850713a1) (ReplayFast.packedGroup 6 0x341cd4c29801a3512612c00d1acd1c5600687148e0b003438245db801a176a611c00d1b092abe0068aae862300341884c1b801a330a604c00d19b12f7e0068c98979700346144bc1801a30925c5c00d178102160068084971300346114083801a020a01fc00d007d021e0068086808300340204b87801a306a021c00d00852da60068c328fa700343e94b29801a2f7a588c00d17152a460068a9095b700345c44ad5801a3022567c00d170d2b2e0068ad4950700345414a4f801a293a51dc00d159528160068a3a93cb003456749e1801a27924e8c00d140901a6006806891d300344f048ad830a05e41b148a18dc636a244ec4051b5122662588496912305dc0ae488d8ba61e1a444c263049d21f6389878890ef0cc443b487982fe072243bc00d07261f4c1f3486f86322da2428c331179515860068ada85bf105420689d0857317243c68be90a6105ae0f68299059d032e1df808f86520c2202ec73d0c7900ae2d68780801b0034194802a805f17d43cc402d86ee032c169400d80561da400686af1b7500860df83e480232b8c1f0400f82160c32006c88d10a22244008800f001a00ac15c802d005e023c668886100ba22b40108ddd113236e444e84130022003c00680cf02d6147c0798505197100866dc889d082621dc4378011001e008400682df11522c4443380cf1abe148428f84ad0b661d3c6d68a0c80bb00ac15c805d077e0c3408585611b310b7e6dc889d057200b4008800f001a00bc2d88ddf193e0b7c06788668ac300ac13bc3bf1051023e446885111220044007800d04ee00ac15c808f061a03cc08288610ae218642b088291159158615c802d005e37740b5cdb9113a104c43e802b05d621dc01080cf1abe148428f8119095a1d3c284818f02d628346a981ef0f69023e6dc889d111a22442098011001e0034015805d073e0ecc1dd83bd077e057404788ad0f32179c43c88a91622219c2b0884b0b26170c45085708ac314142f5851f1132033c2b048799b720044007800d10f2296442585050b4e146a428c011001e003401588e910ce2ca42a5889918c60e7c1d983bf111222b43cc85eb109621446e888a898c72ca42a58c6300560ae402e830d021636660e483e498c700ac2a88cd097e310243248670914b1b8c5bd48818c8a1a5243ec011001e0034440801f1b3222cc18a88e910ce0c7443e8551001a00440078881003e3664459831511d2219c18e887d19a200aa450c8a11131220644088a50d5a0c546dd48e9857223a2440cbf11132220443e831518c622860158d9b00ba0044007800d073e0efc1d983bb115a057404787990f2e17ac4258a590e3a2282631c02b0ed200ac15c8c6291030c5415c802d0022003c006802f063a220458882df1152377e1b48d9e97e30c5415c802d0022003c006802f17e2218418e8ddd85ca22025f8cbf10055376e32786510f6d37662c784e90db1063e0c6818f0f31375e0678ca29bab0cac6e3c10514b929be082855714dd37062cd877c9b7300ac19486a31b7536de256861a9b570a8428487549b53191433644c7898e13d2264c623099213ca6b2c40713a5357e2098ae50e9e147a6a1c40d0a35340e2d38780997329bc4254ca38a0a169c28e4ca18aa214ba632c24b06cd313e3ff81f297a713443494b6f84961b82526c54b0a5523263cc8a350bed23063228885882636ba015c02b114a0cf413bc6ad1b7500ae13b82b9005a00bc015888106fa0b9a43cc89d0022003c00688a10d2f1b945e942738e46279a030c3ad05ea06643cc405f89521df2018c0a3028500ae03088790d2e21e4030888504ee00ac2a588851b5622b4030887904ee00ac01883190b360a5415c88770022003c010800d112216e42d385bb1096155c43089fd15d2033c2fc836906ea1dec167858f0b262bf43e5847302b21ffc0f981cd03a6073c17987550d8a0e7c139886b06be13146e34031863200c444682951b02152c44885bb00be15862ab887c805700c4446859b06320a54008800f001a23044308bf5005622746c088c900bf21dc43780210b72033c167841315fa07b4643851e80570c6414a82b900be00ac007802f0d46158437c82270dc6082c3bf82f306d20e7c1af828504a127f61d680f705e9230619d8d648d2f1a5c44c40318b3600c40168011001e003435788c1113216c400f854d0a552306018802b0a02154c238487980c209dc1a18dab115a22140158011001e003401788c1113221e443486af044e2f24146821a91830c6414a887710de00843c0877d18022fe465283750dc6158444e86ef197121e643c889d16ea158243cc319052a21dc01087810efa36041bb86e30dde1b9457e87b5149a1d2427686450eaa21e416781ed0cd6115443b886f004210fc21e89dd01560bd46b58db890f31914405829510de008405382c90ce210244ee820d03b60bcc13c823a8ac300c401789fc80c3221418c829504ee0d0c6d588ad0022003c00688a90706158443088791122033c030878b0b36170c44c8ae90a3a14841678bf9194a0974139881b107e0dec02981690c46047c22984f280c32244067889100ba01843c58dc10bbd21e6008800f001a21443c5884b0b36174c44c85eb0f3218741cf8c6490a300c401688c0850717ac3cc8581073e04ec1b0427390ee21bc0108c8713ce07340e783ab04e6)) (q (ReplayFast.packedGroup 6 0x1db457b89010cc6048c02b805b0ec22b342a785350ee229c42198df5803603aa57bcaf7067a026c5d983e495ef191404e871b0e921d2c37186ab15ed37ce098890900fe01f404085e70bd624146e685929be312b4253862299b717bc66d4dcd892a2d026d7c59d0c393696372864713be19bc1b481eb05c130b62d08aee977b08b411581dd04112d0603e805716820064126815c968301fc02c884902b6093a590c3ff08912c1e10d822295d31b8c4f64acf81820b3407388f0952f1da45de4131826224042a58b40826304c42ab8b4094ab16ec3c04a098b72103c28d49d991b21062442c3ab0f2d1b3606782d2826323b40918131123222c404e809b012201fc03e887501022d0431e8a550aa6179c2fc891d11fa24142d385050a3a033428d8d030efa355c2bf87950f32103c1308193099e3692330c2b5109114ee24a858e826314ec37181311682198448685570a96154c476890111fa357c0678a8f11e11986385853b82621e1a1aec64d0d8104c62e1853a81e30d7448680f102622464091866081e30d7448680f1120204c448c81230c861b3444288fc8eef0b940598ace8da30c7457480cf152d1b361ae80f100b637b404e80990d971abc23846c98a0a1dda33ac1b30c39100620084488cc31e1c37186fb0cc118e6198822281e303c4202835d121a04c448c81230c8636ba15cc6e30f0d03c631c82b9026224641ae81230a62243429480f10cbe197442480dd11da1b4448a808100fe01f40708cf3063a02cc3ab8dcd185a1e1c3c586c914121e9a31cc1231aed0ae6098891906ba048c298890d0a5203c432f865d1092037447686d1122a020403f807d01c233cc18e80b50b2e1b2c15c878d052e2c821aec13112320d7404e870b0e990d7633a812302621e1c48c4131824604c211dc15b06c904c611d835d120214a43668639121a0ff420281310eae190c33686e51222197c42480b30a8918e629483fd0eae020466684490a810d7609880c10d9a01fc03e808100b60d7432b86590932163c6f8435d8d9a026c04e823b0c7224242d881310182147409886cd0136027411d8639121216c4288890d00fe01f404085050efa24143728593122237cc4ec41318eae1b3411d85410802151409888ed0136027431c89090a5a24042d8807f00fa02041ae88490172164c4828505160e1df4576890d0dca23c46f9891082631b3404d809d047618e4484852d120216c43ab8099026203fc2a0840110920d7632d865f06ba24325d3c7e301a5214604d809900fe0c5409780fd11ea086c18c885111e108ee03e807f01021b3402d823b0cae196424c858f120a196c424805904a21d6c3ab8df911da2c1c480854b0a9a242422485a10a921e0405980b906d214c41b2867b11f20b9c5bf8cf2960f14142d3875b0a3a030406788f11a060da410282e684771b3403f807d01022e9c32f865d109208ec18a8df519e62c1c4808df911da033c651890513d623e46b8c2971ae137e63ab855b01fe365a6fbc6ef0ef92c1e0408df500b22e9c32f8209160e197442486cd0a6202cc6e6c65d0eae3732583c90d0c86027404c805b080a379c33684650dc62c1c3a34df5974e37ce198823b921a197432f88490eb6190c04e8099047637cc17281eb0cde19c437184050a62240450688fd0d5e11ac5b287469be71b3403f807d0102030405a80e10b2624046f8cca3120908ee32e865f0d9a01641048df083b708ec0ed4df190921d5c04c807f010208b411186af0436112408485489bdf14c405a8592974f24343218911043e29a6372866e8d9b29a448e8ba7121a179c04e87950f322a3438d871d12221b343a44baf8eb61d5c194830c8d9b0e7c3ad86431162024443a86e30d9a1df43bf866d0cde0da40b8825d09520d7c62b88f8974f24742f387950cae2eba534cba70dc629a43be4ba794d2027404d87490f462dca56ccad909e52bd642084f294d301fc03e80810c16180448285a112111b4653486d115e92c9e2d3877c8da31b44486869f164e1b8c5d3891914d2153c5898900964f02743a646d194d2153c5348901164e29a432186d1043e2832368c643013a1b445a94af58aaa2422368ca6902461c6c39686d1123a15544848af50f2937b61fe84369bd7056c2cb4a698eae29a25bec09d0dc61b945be4de98182047a6f3c3fd08652be604d8af894ab180452a4b6d852a0a5c5b688f49bcb039c2964de38ce21d441674bbf81362efa381c703084a1b6427384028ec70ecc3b1817513951d8e19182e2865b1d8c356832c9a4f26fc6934de1849a1b7a6efc385070e01a26eec2ab0cb6374617282e10d0e1a240c084bf04da01a26ddc5a10bd6160a6dcc7570db536ce3ac836106ce06141328068830f0e040a981868a6b153c294452b8b2e163c05a85350a5536b6260818500d131ee2858c7a8e1317ac5d2851b082a104c6ab8799194a186c0c982810e110e361c685d915b62a0c6cdc38b0f110e363c58787071a2a0a6ccc5010abe18da58dc6ef16353616633861b0c3a13bc0b487b09acf23d400a8013002e22e26a9c7611b653516280864099b300a4013867299a3015442e86f29987199c6c34cb991da005400b801310c132662d9861c98c706040754c3388ca2b4a504c369073e02641c183d5077e23e447a8ae707120bcc0f5820b044500360068a088737) (q (ReplayFast.packedGroup 6 0x2efe1058880976306ac05f4b9389ae33d25c6c3a5053a0bea5bec1bf19e52dc602b862d038a2b543a44b6d842e2b7a056c0ad02852da657e880b046d2d0e4a586b18e3a25122b5c56b067a1ac259bc939053a24da24cc4b309312c9603185e4962b02e40ae491d80ae1ea448e87a49603015c0098c2495d72f5c4c285a71321275628381ed13a92b3641585990b1e05e4554c4bd0bc929e610b830a8e6f184c39b87a494e3015c00a8017002622a2537c46d08de12dc21b491d835627fa48cc04904592456024822a921b0a3419c49098216151219cc0570671120e32e848285af1ba416b49018eae2da2466c2b311991c0e02b817500d10b7e01382de8907120c38148f9852e372a47ac095171923c62748c2091db00ec6b648cd8ed22332458c65f1bc122563b48a6e91130ca46d148758a9635020ecc25b03b1214632c8c5c90930a14659483183be2222353c0b91add11c623684d908e1198602b8a78867300545ef413186462cda097c3a51879049e06082e28247030429040f1856a1d7204ecd3918ad026e3c0861d04c201fe0c78d8480b317ac2d0861a80af015c48c812300fd015e02c890d013a015c37180998d461d32048c2a70ed20414193830e81030064075407f8f0e016448686e30e16015c48c407d819e0c5c166405780ae2c544804057812224540918acd0122245402b8059121a1a9c5a14057810201fc03e8091122a0264679805701d6006c330809a8133016448686a701320ce204dc091122a03c444a40918262242403f807d00ae02040938cf3025e37045f18905012203ac68280b70efe36d41b488f913d60d842f3839f07721e6448e4091906204c4484812f11da020403f807d024e33cc18e8c010136024443a877d0efe36d42da836906ea23e43da83dd14e20e7c5b683b911ea0bd448e80f711621e5a418c329026204bc02c890d010201fc03e812719e623b46e0890917c62414298842d15262bac47a8831021a28b448e866111e21dfc47c837515e62c02418c07d00fe020409788ed024e33cc18e829500fa01fc040813112122f8c482877f1b6a0da447c82b7155203cc5c98b24825f0cec02c890d15d62dc40fc884901ba21440f5808100fe01f40938cf30136026409780fd106223d25b8c059121a026419d86a304592d1e073833705c9049e02c890d040a2bac093877f06d22d12575c059121a03c402b801b084e048c29485310aa203ac1028aea8cc336d447c82b70cc10ce6102833891e30164486877f1b6a0da44788205168b0cc41704b438ad20cfa458c8b101221ca439389c0966f0efc1854af98eea0f72567c41303d623f629080c105d1230612686da85730854185421f803203ba02cc21f1232016448e807f00fa02045be88c1057233ca460c21f1232016448e8b7d01361dfc365c36915410ae66da8af90efd087e10f864500b224743318123166e1e1c371866d080a2b3a10fc12300b224745a18645166e027404c88c111fa0ae4505866d043e101436548c1920223045a1c9191202016448e8b7d162b04c458a4af991f20da457c4b2197ba146a585c29505ed2b3e2948c0d0a6114d61df8ade80b70e0c3c640598a6a198c567834300b623d4194809b00b21e6409bc39f07c9016609181311212026403f807d00b2015c04085e70bd624143b485930b1e057400c8109041215142a4822d08c22c8202dc05b122a2b3c040807f00fa14d467982970c8a1d540988909168604dc476831d15fe2fdc4588091074a2b0c4e482f5187a17ac5fd871d161627041f787ef101a19c40c88d51069d2d0e0988af312112b3e098890911f22b3c579c5ef15192b3e02d8915010201fc03e853519e604c4484813711da0c7456789191b023004458809110ea2c0437780550f9e1ed4421880915e623d4538836919862d044e081b30be218843cc84f308a7339422984510ce21a640f6821096831ca43cb827d11012bce18e88b101222bca580c1311212300418e88b1012221d43bf877d06d216d453887b511ea2bce14a89fd195d2b3e1c181230f1529c604d832907660f7209bc137159e23d419d805b122a020403f807d0a6a33cc18c8a710136026441881eb0446082c17982f7073e03cc1ee8be9025d2b3e48085350262242404d809900ae0cac5a381050ed204bc2ad80c101de23f405b8413061a14841cf85b10f2e2ec448c4a7185262db414a8ced11e904de2a8813690630a5404d809910de0b3c1b480c107ba20c40974137810201fc03e853519e6016c48a809b01322d145a188f5052a0cec04d8099026e04e40798acf16e20bd229ac0f10a6a23d415389118ed21d723b8c3711afd14d653885351232244437286470ee22404579859b0cde19b410f8d5c94e329c438d879713920e7c47c8331177d29c609889090ee2240403e807f010214d448c8af30b4224142cd80f100ae29c43718b010dc2165c2c78b4100360574154875d0a6e227644e8528960304c4484853512321b8c3bf836917f201f403f808115e6168448285b70b6a125436781271b760e7c1d28b009b7722c404888750f2e28d4505872904ba1ec2538c0f10db21b6c5388df30f322b0c1cf89cb11f12bce29a8af312312bde0ae859294e304ec098890900fe01f404084731b7637344824771826214d448c89090b622bca3b6c1eb0cdd14d60918a8e80b7) (ReplayFast.packedGroup 6 0x3a0e5808109088e010a314c6290e9139a634b8e53034e3a34734860f0782005c0098e8302b93a4e19b82e29d23118c25b85029cd31a5c2cace53034e3a342c784b107f6165234bce6900b61a5a735c4051ced1a5e05d8e6b0d2e0e7c2028e791056163a34bc82b11ba10144e68017002629c4435869710ad39ae1da8e699cd639a255ec2a7157939a641588dd1d2239a44624e919056165a462c0170026231421b4e8f83d6088a746c0b5122139ae14787491c27118c25b84388b2307ac73540bb8b2202ec7448e1283f707ec137459181763a2400a86a30b213a2e38e89c89d1306b4742c1a70b2516462c8865f1d0116460448591003a0064729815d12223a0e03285959cfe10ca2c8c0bb003a1644741865b0d023a1400a8159035a16544eb848d1d0f1a842184e85856a0a2c12381e89d07164405d882b0b1e06b4709479b98b619c462c879a9ce726b464989b28b2339cc35485909d030a3c14386da8b23007421b882b11ba01942c84e6b8ce239ac4d64e73803a10c403284b10b2223760d681a70b29164600c88dc817739cc2c880bb08ca022c00c8d9d0a5a24460ba815c817739cc05d8e81011602341e9865b05622442740c08b1ce6007400c843300ca05746ce40bb8b2239cc04580190c1e163c6ce848509be05740ba80bb1cff11942964a9d852e2a7205dc01d0866196c2968a2d165a154415880ba8b2339cc046808b003a164424284df09c210c42328b9f18e20f4a2c8ce73011602344e683d30c12164273ece231cf70c8c17045918116007400c87690b220574032843108ca11742a04e679cce261a73cc5e71ced39ce3518d9d06a21e341cf8405077239cc2f384e1116239de3cc8e6e9ceb0ccc6c94e73803a163c2428e718d5e10ca737cc11137139b662c87969cd7316c3cb867118b1316e3228c5a9cd318242c74e678b6226726bac2e105ce0cdc0764c938c8e19c2205c29505e50c266ba87550756324a17fc065002e004c0bc82ff061236cc42943098816166c009801706722c0417f8b7f06120c8c43342ff830a060c2cd8013002e1d6420582ff05c633cc5bf83b310a5102e0c181850b36102c00b80130eb2214c5bf8867103b0cc4171440b82f201946d9840b077238e2205c0630eb206140bc836504a201946d9839f0b36004c00b87570efa1e5c3cc86e30e36179c36c84970816171445a440b9ace018c0b08065002e004c0198847104e0d0c0a985930b3627842e58db303060614538801f073e1e642f785f11cce1e5c589878104c21ca44e0881d0f6a0de42058295195227141794e678eb20c5418c82e310cd399671c8d67002629c46c18857104e211c019877d0f0228d45fc8b411cc71bbc13087b09cc301a42468b88984b377c6124e5f80ca019c1ce4e5d840a396e19882e89cb3151c2a284e50801395e30185ff1c73005471c4e5587760f924eaca0d195214844ea851a90fb0e6443e4e539b3a275c2cb446b883a11ac25784029c4f01a47118e26957f140455f4e5195261502727c2a50ea939363ad82e4940707e45014e4b8aa23792724c20105d132860738ca098a704f46294e478562020a722c21706250f461e783d1002d390e10b83089c83125436c4e3f8362188271ec3b306c138ee0bd81c89c73004c00b886c9c6f0ef433082a706460eec580830e9c6b1ffc3e54e33892a35fa718c3910391131e22b84c708b538be034842f0a5138b62b18dbb0a5938ae222854299cb17f46724e29855a0aac43641e78dba1b640f3824e84e71c941394e2781c60b8a712c5a70b09388e1c8838f00d138862c9858f02a6387e246806897ab0e2c5ea4e1d83f21a2270dc5d515a933fe67f83489c3307dc1704e178d1e1d5270ac5ad0f61092612480149c270ed400a4e118bce2caa707c38106fe01a2706c4050a65382e1d9830a9c1309041af4dad8e5e1cc4009405780ae36b26d9c0571b650e3602b838c9bbb015c6ee456180ae1582006c05700190e6e02b839a9853015c614471580ae1c52382c0570e09176e02b85da95af015c56b4c2380ae308a557c057155d0c4602b83109837015c60d4bcb80ae2f2a5e0c05717812e2e02b8b8a9713015c5c4401580ae0052009c0570025005e02b80169653015c5944b1180ae2c42548c05715212b6e02b8ada95ab015c56a4acb80ae2b2a541c0571505293e02b8a4e9477015c51d4a0580ae28124f2c05713c9278602b89e093a3015c4e8404b80ae012a4ffc05713fd01a602b806891d3015c4744e0784c2373a702c5070a122712701c1ef141609841654e0180ae172c2e3806894d3191c5344dff84d20822671c057002e338a6e8c057040a37426fec7571a8137ee02b860110522e741e689ff173d377e02b8dde9bf309b413582e89be716c4577410d8a8215242ad810c9bc3138c2cc8a2d0b1e05e458a4dcd8a8a02cc0864dcb8a5a14c42af84329b77015c2e885d500d1368e2e385969aff1b7c36c8289049d35b636c8d6d0db935be3f087e69adb197c143824e9abb060c1714d4180ae10b466686850d122344260826b00d133d600e849104a1339602b848d00d21714659c14d0b2532be15b82b510cd1c262ce85050e112c560d28b1498bb104c22a4c2582a60d92610c4450a8124563578914981b0c6c49b4be9841a07c25efc1c70c7d00c62c2857f032a00c25eec6af0e99))))) (q (q (q (ReplayFast.packedGroup 6 0xc6418e89209c8f25a44e489568c5307d40f444358566391a1a8c20105c1093e171822105cd02f64f28e7f017a093c685848d1ce1093e1a880bd001a101473886af00ca019c25884350796165c3d085e70276305405c852d003236b43148d7f0dba190c5d7822f1092093c138855100963aac0f5802704460c54198845d199e39ac3cc85911d02230c4b4896112ce24e44a68d81151a34d403089e69d032b0c1a6836f126d39ae4b889b9129639161b7834c9837151c0598b868493197c12486da966f197c12186de8f3f05340ab879f00d11e862c781a90b2d1e7e64e808288bb2b9c59b4219861a0c2c01f8219160110ce1d28950817b279405e41a983523a3205ec79f06a2003435780bc86af1da42a340bd8bce10146948433086a39bc0328da3182a2c540d480bd0c120d5c22e87691c891846737845d8c2211743cc459192de0e944ae445d88ba0e942c8479f8d5e0f2a308c96f13623a2c4ae45918b2225a222ec45d12ad16465f2896a88bb25646178a5e879734a421984bd0b1d0d461a8846508ba39e21abc01302b90d466948433086a019425b84bd1b462734308815d002602ee39a8748801b02ec00683cb06a227841c58c1a86a30f2c34080bb1d0a16441ab83fb001a12f43cf85c500d239ac2cc835b06a11e7e1e5800d097a02ec74283fb0b220d5c21385e502a616641da879e8b230ff41fd86df1d0226fc1ad8599035a1e821e5ce8507fa0fec05d800d079638042ca8e85079600341fd80bb080a0d5c1dc8e0106fe0ed41cf8c5b1d3216641ad859104dd3a264ab83191285165612286de8797279400684bd087202ec74283fb07f2384c23283cb159a16641d98bdf1cf90f2e05d8e8507f60fe470983cb07fa10140d685951d0226fc397801687970f2c1e680170c1e1ccc2754e85801a39fe25e8e718d4639c21abc1ad06ad39f635385429cf3182c5cf4e7783562c02619c523186539ce4b68b7f128d0d6600d849506b139ae2fd86250f46005a6f3c5c500d135b630480149a4f262463e898e98e324dc35889c89877060c0c282e68f37022c3cd4bb5864a39e205dc6a301752b467118e5c91e30a9c73e48dd864e39e23d0c4e9002d02ee00684bd1a9202ec3b2860b0a8211943d040bb8176003425e8d4911ba06b42c3860918760f4c00b8b010ed210dc50a843291bb02ec00684bd1a921e84232854118e2150c3ab81ab1d020f4a3d0c4bd087234a42e5852308c50e6e71182e281771e842f3839b001a02ec2e48e6a8f470a3c3a447a1801a12f46a480bb0b96148c1cd846318e2150c4eb81ab0f3702341e944638a862c542cc439b801a02ec2df839b0c1e3a443d18748873700341cd801b07f60d621cdc00d097a10cc23183c107360f46399874887370d5c4eb801306b10d5e04581a713ae166205dc00d097a10144158e1315a237b400d80bb06ae16641cd81ad07a2005c218c4e90e910f464f085e7050e0e7c502826f03d61e6c739439b803a006c3d0860f07a21e241cd8bb486af0034568882b080a0d5c2ca84308f3f182400b45958bce0e7c73b4431801a20ac568801b06b302ec2cc4357803602ec2cc81ad0c1e0f0400b40bb82f2069c0ae400d873e02ec2ca800d086219dc3408e8111ba109c744835706b23a8c0438d6c86b338842c9824506a30d44137435786b21e8c3d086db06ae1d721acce210b2609141ac86db0f3e2aaa46ec595086219dc740800d01760e7c46e88f1035a3a8c69384211d4d349e47881ad001a165421886771d02237405d839f1d3e379a478c4310b1e1a8474f443191ba10c4744800d11e2349c751859501760e7c73f841f1d4d39fe744839f1a52379e46284e9002e35b2693c3b5001923c62c786af1a5123761dc800c886300342ca80bb073e20ac46e8deb0b1e10c446287a309d2005c75348c58dba0d6c2cb4431851e26fc042400d918a10c421380bb1d12165433b8e810d0210bc00688f1073e349c6b6c0131d4d349e2188e890b2a231433b80bb0d02109c217860b001b3a041cf85930b1e273c09d815d0926214c0bb878d1152349c1e9800d153a33ca693c9cf007e010c51644318b2a231433b8e81017610c447881ad0026005c2f3839f0c163a92218c595118a19dc74080bb0a7610c4232845d1d0a273c607c03f0a85273e607801288633a7c7548430918b3ab405d8595118a3a2475789cf0036004c6ce84e91d1a39fc69349cf9d5a02ec2ca8e89139e0f4c6b684651d2d35b6694859702ba01940318de71afd273e05d8595118a3a2475689cf002e3abc3d186af1a4f349c6b684329d5f163c2c98d291d1a39fa756c0bb0b2a23141478e81187626fc6938757010a119422e852d01662852755c67112d2255c56189ac918b20ac46e8c3b118a163c47884e91bda35b60338d6c918b20ac46285969d53019c6bf4c3b851e30ec6b64ea794ca21b2752c79910d93a8e00984e11bd53a564f58e950b1d3a867118b63855a2d8a006c2a70646003417045958d46165274fc4b107f610c274ec96d128e0a5c1a5459581760e7c74485951ca6056c74a858f076a0ee474cc5e70c123a6274dc71d0f393a663cc8e389d2b275c1fd80868b2b1e1c2ca4e6b873e39aa73cc2a705c939a62a58e948d2f257c18c894a8b2b39a434b839f080a39e42ca4e978c121da400b8013170d3a563b485450a82) (ReplayFast.packedGroup 6 0x63c4f3883f09e61054253866c9e172a3462b87989e1320fc2794f0792ce0dcc62b4f05816a0b9a781c9671e03315c69bc5bb1a6d3bfe56a87489dfb1cc41da8b7107c53bee6ef82a91df30d841af81531de13bde37e800d1ddd3bd627986229c6f05a4311421986460a9c3b48445088638dc46682189de712b43364ef1848a01a2777c6fd091a1704261405f8dde017c6d44eed807600e434c4eeb8c8a2d043c9819b11021a4c01c8eea93c327847104a5586ee2952775c4d10bed37de2da8df69dd301543da8843138213cc0c78620969f10145a7800c9dcf2c4c2d887d719ee381c3c04ee5882a1bbc3364ee394d22f9457789df0d4a2d0463e825d095205c46bc4ee189a20fcc2204abf838e2afa64dc5010aa618da59fc6a509a22c7c16b8b0918fa066c13e8d7900f6270464d80d1104a05ac1d78cb7167d1b1e6c486c69b672bbc6d98a009dbf110c0214edd864613fc27d8e231c6e0f7a76dce3706193b6638e896a9daf03842984ed388e61afa611c2050cae308c34540fd81fa00fa230c54908c21512574cdb515d2283a768c59b16e93a461b78db50dc63a42766c7030a613b2649d8319129d3ab649e831912a137b60748dec9d2b05442c94e9186921e5c5dcc22f17712e661b78297069127b64f682ce868b0dc41b983451732315a33ec67d00193a1e5bf894a9cf3383c71347c78f8e0d92133c37f04ce0d7a71ec39f18f9389e1578e3c9c2738042c949f392fe25cc2d889768c1f183c4f9423b856e08ea6f6ce010a61379e2c9858f02a612240344db38b3611cc2c74d9b82b627ac6c583610b3238046a48185096617926cbc3331c4d338e0098ce294471cc45114d498b82379a697c55717bd303e6808548964b005c5808d96959b124c39786d88607166c70087810c3a09541814a63876a0f8a415c3751a5d18be1ba878080ff1e643ca82810b3638043c0861d04aa01fa04dc7990f2a0a0475188db113e26c44bd8989133e16c404d8b128c2316fc6bb4589891e005a2c3c067164911965318365050e0942231c295169510de2ab8d4a87fb056c4e542479c4609ba0bfc01702b21662006c00d0d4620ac12384bd02fe0ff42e7843908ca3524231824707fa366c4f043fd848e12f400686a302fe2b342e2882b087211946a48463048e12f400686a31bda20ac0bf8acd087211947098d49152e150c2cc8bdf0d4d0bf62a1862f0e9102f631983e2801b091c2df85cb0a4605fc25e800d05fa352405e83fb0b32118c7078e98817b05fc1238523097a0bf46a485410eb2380400680bd1b66056c1ab82411c1e0d7a17ec2471c02148c0bf84bd001a1a042168427017a0bf42cc815b06ae090436943578086303a17ec58b1a0236cc2a0417f93ca17e412384bd05fa17940c2817f001a0f8a181c18d1b090bf62c482470b7e172470085cb0a4610dc20f84270b0e0ff41fc800d1cf2179c20286110ed20d5c082875d05fa0c0c0258c2b044609a44484589801a091c2c48e01097a10dc738823d1867383c1b14587886e0ff412385871cfe39c221bc247001a02f425e8c331d0e10da619c4bd0b1236cc6198e011d2a3a446c54e95856a09041b34e91856e2e1a738c6090c1a005a730c2a90eb938264aa85b112a13056766899e8b1b243c4274247848e0fec2c6858e91230ca41ee458d801a091c2c6801b07f6165c60a81731a1622441f1458d8b1a0e0c3c6858d8c1616326ecc217052135b662c879496b30c641638a0d129d27363bd85208b1b17e412383fb0b2e342c1fe84b10b1a179c2028e6f0c123a445ac443189b610c2369ce0f04dd16360a98681084a01a43048017047a0dfc13744b19a16376473f8016848f003405e8247139a16342f386d31ce212c46f5859706aa1b7438d872d1da11636458858d184d1b4e4e685e7048e02f40068bd91ce2019403384b1096e37ac6858085010e35b43ad835f0da61d226b6cec91cc22d4471c4bd9856a2f62613c2b51da527362c784b11ce1091e76b80bd1ada325c6858e95056a00341238c27139a02f46b68c970b2e342c2f38e95001a10141aa8e6f0c1200541098b51052135b605e8e95056a003476c41e9842a0c2c11081e8848f0d7c1238d6c939b3a5461380bd001a3ab40ac86af1a52273400a8735048e084c1484c278cee1a0474a80bd056a003476d8c970b2e342c704815300d212dc15a8609184d3b6e15a8ed99c123b3e2c785930962054c0344e95817a3a542f38c971bd621ac3058ece9daf016c05e4ed586c20d9c132838100d138261bf8e089da709341b34e7585520df473a4ed18f2a21b2767cb2b10d93b1e763858e825b0b9c09682e09d9b16c44c44c27802a309c3a44ecb96821ec2764c72d1cc1394e4ab83a51cd9275e3d08e5313ae022c7464bc78b2e342c5e34ec78a6e1d72762c27d09a2066c2fb4ec389ca1122760c5f90b1d3afe7118b449d7b030417340b9817200fa75dc96f12ce16c44b140bd8d4602f275cc5fd0b261e7c0ce873f0c793ade0b98bc69d6b03947164dd989263762759c23f04dd023e01f8041011d3ac61538e7a9d5f124c2fd858e9d5b164c2cb860f13ad3aae1a683491d53064c0a24ea7869a0d2c13c82389d4b1cb43d54ea38e0e241a74cc3df07c60cec5714e979c6a07c2742c51f02de146a740c29d12b502ce059803e9cff1b6414486de9cd7)) (q (ReplayFast.packedGroup 6 0x5dc0b98aa0847f1cc41244157801a031c35985e70d461abc12a81571136242c4d58969048626742f78d39047e0b6c4a18b7f1b6a16d466842db92d2235c485889b00ce0954650804b05b6166c2da879f013a288216dc20115f638847598eb106622c1a11fc6a312d226ac733823f16fe250a121c9691216226c12a86b3048e261c121894316fe36d452a85b919a1090e12381e980c60804590859b15f60cc45508f3905d23cec076415780c6095400680c70bce1a8c3578157048e0b6c4bf89a312de19142f785f1139e0bf44a4829703d222a404f843502120acc3b485450a923404224872f0a56149412180be886b25bc14b891711c6229c4ae859113920c641798c490e522bfc34889c51382102465387b4848725bc09d858b162a1b745c4822f069e0e7c5d7859083d3197c1218c9d159a1c6c398879714e20e7c2c884350ed207a217ec06704020bf475088a8939f197424a840316ca2e2217ec20100ce0aac75f42db8bce031c0ab800d0d5e0bf42c982db02ba02d4298415d8b2614ec031800d02ba2bdc0d3819d1c420f9419d8c630a610b6e2c780670f3e080438d86d50a62328413782db00962efc11142fd8d46179c0638157048e09542cd82fd0c531e043be86ef0c5217bc2f8835916fe0dcc477887f11763b2a1acc88706b118a64b38b7f12810d6649c88c311ee357217ec59b04022bec5b1859b0d46091c57d8d9b092a0d6474c8598848f019c2df8a3f0a763ae47468dca82af018c12a80c70bce1abc17e858702ae229c471891712fe26344d1896f0c8a28342f785f10b26163c09d8b151a0215242a187690ae225742c8810f053a27246d58bad069e31243aa81cf16b21fea0abc6af0b0e14ec031824715ee164c2c78b1502ae34046d68e65139d091e32f8243193a3884566871b0e620da400a87811d7627247048435042a18a211fc5870a76019c1008eaf0b26055c4e7823f048d3abe6cd8bb1071e38826cdc20115f638846cd42fd85fa031c03185e70d5e3abc2f3853b00c62bdc32f8c9d159a1cfc398863d037e005257bc08315ed3abe2c9858f1d5e2c540ab8d01002636b4732c23f0db61d5c2a44e2183ea090c1374b218402018c03383311c46399479c8eb305d2273c07642fd84aa031c35986af0b36388417e8859914e238c4bf898d129219142098a0d0a3607b428485070f6e321c59088590f82148437a80cf1e610bf62cd85e70f020da417e865d092a0d645668e7f07c606fc00b42fd8b360bf40df86331e761d24797872f0e62005217ec59b0f020da42f386af07c60f9c1cf822106521e5c75983d30f361c6c563844905f93cee0df86331b5a1d2279cc33b1e6b071c1f34f2f90a62dfc4334e218ae61abc06382550c320aec782820115f63884137865d047e2b3473280169e0b229c471891712fe26344b786450826283428d87530ff607340e788810f261354394834f032a17da710c2010bce2bec1378243047e366c71085990926004c732c1bf154138861568f049b3700f40208638818f179c35186af018e1b8c37f8f1b13b60bfc4d549db8dc61df42cd8e2085ff25fc5bd898c818f179c351817f018e26ac17f8f1b13b6166c4f585930b1e3cbc42b42ff8d46031c4d586af0bce05fc0068d9b1cce1e041b489db1c423994126824b10ae0bfc0ad85e5091a1662732ce650476179442b8f33891a22c24edc067048a276a6cdc9ab1dde3c9c0bf824513b6166c4f585931d5e215c0ac8f3293b71e041b486d3047607d442b40c78d46031c4ed8d9a9e5f05642498f329b37179c78d824500ce366c0fa86d29b37179c78d8f29048a09540bf8d9b06fe08ea6cdc8b510ce00cc4138847115217bc2f8805f1abb300476549db8bce05fc2df8a3f13d638840a985bf1e5209140068eef06fe1b4c11083e7038e03ac6e540c78d5e1a8c2f389db1e5e35740638e209763007c2d888b4818f19147768a2f0bce05fc79a824d04960bfc2f2848d0b32056c433801f116a21a442388a90bde17c45068b411b0207b406342ff8306054c2cc84931a022ec44548083007e0bfc2a44bb1856e366c5d880129e6b179c0bf8e650bca123436e86df0e5e1cc43ab859902b22c92732c59b02c2054c0c288ad06ca08ec1cf875b056a0abc5668a23010639926aec6af0bce276c797817f1aba38820bfc65d092a2b34511817e9abb191435785e713b63cbc198811306fa3cd41268d5d091a2a64434803d00823cde7478a0c9abb0df41548d5d00d13cd61548c2506be12341cf8a210db930961548c2500d13cbe2c3853b048a019c3228f2e93b700342f386af1e4e1914777824513b63cba799c65f14460052797ce0f1e5e044a798c045094e116a797c26f047607ac0fa8a0d10d13cb60068eef1e52377c795c069038a2a82777c4ff1ddd3ca61c28245040209ba3e3c2a91bbe1f1a793cd491c413c962f389af1e471c746d94e41971622cc32e8e4094b3056c15b8d9b14b20d9c306824b00252e2e32f82b517153c864e08d390f693c7e458815b11653c7677d8bb31226237c451871b0e5227043da816100d2179464e89eb11653c6e7008e209e3337b40344f178ed2375278acc010f613c4e2cd8e010f0209141b48a9a9e233b84177c2ef0ea9244604b80950c46241a3cfc5930a763b5c298879f12213c3e6ef82a9073e3be2786c61d0c36) (q (ReplayFast.packedGroup 6 0x203441c88070792075410883a51b121ba412b866e81d7055c06386a318b603aa121c94506de25aa075cb4f0d5e03ac16d896b0ee2243c46d889f12d6017c5a08611048617bc2f88f2081d7179c16d890f11b6227c02f8b4101d6380470989eb0b1e379c0a9815910d601a42578485002a084c17e89451b0209242f3854b0c6d0bf60fb853101ce012c31c40eb85b6070c07542db8bce3c8a075c255121e236c44f894500be2d040758249848617bc2f88f1481d7018c2f385bf13d60dfc79c80eb1499070e033820105523afa0abc0c70d46316c357857302ae226c48588d718b225e44d389ab130e2c7c3528c7d04fa134421e819b11da17dc40688390b622c4c3c086ed0dd60d1423e86c682af1a8c0638c5b0d5e15cc0e181570492229c4718917136225fc4c6896f05fe2c7c3528c7d141a104c58486e905b5092662d8c3b0492316c61d8ee5057610e417e82430bde17c469c8df31626294448788db0de23b2a21cc2bb1876316c30c843914d2277c577825d11f910e630c8c3b18b625ec5068ae503d6097c6214157818e1a8c62d86af02ae229c4718917136225fc4c682ff163e1a9463e8a0d08262c243748b6482af30ec0ab8249849e10e42d8897b128a2b946c0852482af30ec77283430576055c1218df30b622c4c528890f12f61e0420982491399090e4cf8897120e3b8a0abc2bb0686055c2dd824308731b9466c8ae511f63b8a121cee50bce35244f5890f113e25ec5068ae504be1f2c3ff81f10396379c43541c398b6095412181c3114e238c48b89b112fe26344b78a0d08262c2458f86a518fa0b6e13e81cd09a235e45b18cf88387095462d85730872070c5ac899f120e0b6a0e1c2550576080417e8c430a5634e42d881c28873095462d85730c32318c21c824f0a4a19bc66c8db50efe0b1c4b58963118623dc59f4c638c3209542b9820118870aec62d852b11fa30ee4c488ff111e3b8a47ec8fd19b22b9447d8ee312f523f62dd8ee50dca1dec487889f12f625ac57e87cb1dd62d04506880b0ffe35440f882a3069114ae5778afb12f62624198841311f9090e12a8c5b0bce090c30c85870a562d6445388e3122e26c44bf898d163e1a9463e8b09141a104c5b2c27d039a35e44768b63996e3a125acc24f0b6216dc0e1c88f038514ae4f5806305520e141008d74848715cc12188e3122e26c458f86a51d8a31f2121c25518b615cc121824f087214943bf866f19b219b40b882c109521d5428988ff109d149637286ef0ef6243c44f897b1312104c2dd86d10f6a1f0c4208045098d10e64a288ef05b73bac63e424f95de1e044bd8989128a283420982c90a41090e1a180630bce0aa41c2820102ae166c4f58d7482af0aec577877d0f02243c44f897b13121bbc16d40c78bce1abc35181570dc61d0437f8ad5018e093c4d5898702e62c4c4ce40c782ae1bf456a86ff0e821b8c06385e70d461abc121824f9c02384c2c781751a5214c2121c1610bce10e40b9824305fe1df46da8eba8487336429282fd0efe1df41b889f303862dec4c241c38bde17c42d885b5119623fc76541739a9218f40b9859282af031c2f386a302ae28fc12181c31c0214ac70941c3818e1a8c12189691356055c00685e7130e093c4a1829706de2dfc6e1859b1cce24b47778069038622d62ab863a849f090c0638157147e179c351824f0b2614ae2c7848d00d205340a88b0710ad093e35189ab147e22d473383310f020da429582ad049d14ae51f885703ee0ba40c1852a916b00347778d4900d2218474a88568487055c00680c70d66179c35784350486229c471897f131a25bc3228a0d05fe097c29282bb0c530a5c0f688590eaa321c25688550de914964c6897f0c8a283417f825f082625bc48b88e3114e1acc2b98525134617bc2f8862918863a1463c46298ea614243fd81cd039e22043c98729069e0d243e68165199114964c6897f0c8a283412f8917114e1acc2b986191dde3c1403484ad02c231e221ace011c26163c2468ecc8487031c0ab8a3f0bce1abc12184350a4a166c75d8b591762197c58381890c5217bc69c85b10b6a232c47f888f127a2d044f388679b022bf2314c573120e22d414b8eeb1d2114963c0877d04c218a221aca3f001a179c7778d4900d23a540b086190bce10d4292886199662c1a292c5e7003e219c434841306de10dc3688860886b15cc49c8887118623dc4298d8100be2d045838afd1dd6062451a89e68487055c06385e7048610d42928b598b26163c0a88e1e8a4b1abc15d82fd147e179c45a85ef0be214945d88b070b26163c0d3819d091a388c3ee45258d5e28fc15d88b51a721e043be836904c21bbc29281f705562d12583c65f159a08fe11f8014916b25dc44b8985120e234c45a864500be104c0e58ae5141a1bc40f887fb10022bde74287ce85fb25844b18ebb16f60bf43c04435818e055c51f85e70b3610d43c082ad06d2093e127848d00d2060c57b8c3a849f0ab42cc80b5049d2bde11082e2947f007432e8e32886b031c2cd87810d5e0aec0ab82430efa0bf41b986ef04c20da421a85ef0be214940fb82ab187614ae15581f71ae914960198847104e3b2a21ac977112e261448388d3116a104c57e81cb190e146a17ec6ef12c2258c44388f705b7104c290824982da381a121c5e7001a3bbc0348d490b26) (ReplayFast.packedGroup 6 0x3c1c3c043fd81d61a8c357835b8b7e3b046948610868b1da46e3415781d6031c0ab8645169e09243ca87990e360e7c5c58a591151092624a89cf02a6172c2cb415786b6055c07580c70d461abc3ca87990e360e7c1a2824907f9120632e84950a762dbc73843fd8f320e7c3ca871b068a1abc294855107fa1bf42468da30dba0d5474c43fd8a6234146ce85971866140c3678748868b380437f8f1282af03ac35786a3068a055c70080650dfa12346d182491a16130c72581c90e7e1b7446283550fb90d6e07580c70d461abc2df824905b60d6a124c00d1a52363c56a4157868a055a04ec0c70d5e25fc124809d1276258447d88c711161acc5468858813b1abc4b088fb118e222c3b88a8d0f320e7c29589771a7202742da8cf684931abc4bf80eb018e092449d83fd12ee017c6c08c01111623ec4bb88c7151a1e543948ee887fb191416d8b4f0b7e0d6e3ca87990e360e7c2948e0f07c618d417fc1c51dfd092635782a9068a38040ab86fd091a00344588deb0a5221a432e8ec682af380477d8c2500d20d6c6f687c7001903ae35980c70d461abc2b980eb1146237c48989a912fa26d44c58a8d02ae251c0f4c4130c8a28347728d8114aa07b457e87cb106e321c240875505361edc21e83f682af26d44c5815713161914357897d0826283433681eb0dc607a44d085b10f0214841b480c11cb507a62fc81e90491055e357897d0c8a104c33686e30f2a1e6438d839f07fa3902075c0c70d461abc0ab80eb05fe26ac4c3896912860dbc14b8dc3125a2dfc5618e67112a255a17fc6b30c8a1d0445388e312fe263417f896f1292283412f86288e831acc4228a8d0e82232c47f888f12c624f442cc29706de017c5bf87710f3233e462b880d02de059c16881ed1d4d1d063228a8d08262834013805f15ca333c77687990de21d047808938908b222c46388fb12c225cc49d805f0ee2295478544cb89a6132c62e424796361d3c50440eb81d626ac3ca87990e360e7c5c58a5910ae197424a88bd0db21b841258e7113b503ae35986af0c8a03ac45388e3122e25fc4c682ff1292104c50681ef03da216425686f510aa216c6438af681d719143578247145e2d047768a8d1d4603ac089805f0c8a104c5068ae504be1d04773894081d703ac4b942478c8a1abc16d8b41151a1e543cc82471dda1c6c089839f145e017c3228413141a2b94667825f0dc61d04707874915360f8c27d824b16f91d0652a81ed15fa321c3aa8639858a147a123c97312760e7c47d88c71116017c6c08a5515fa279c70783ad1df20abc4a741578d66031c35186af02ae091c4718917135625fc4c682ff12de19145468a0d04be1e641cf8cf90a5621144d18c850de9091e06386a3048e0aec357889b1216235c4bc89870f320e7c295899d190a3b9a295c2db0795091e0ab82bb018e19141238a8d0a56017c5178eed0f323a8c31c898512c61b1e3b8809c8c731e6402f864515ca1bc47738f028a57031c29542478c8a0aec06386af048e14ae16d8799073e0f2e19882fd9c460f7a16dc4ff1ded091e4b988fb118e222c4bb8ee51dcd05ce198838f07bd055e35186af02ae25fc4c689ab05fe1914506825f122e238c45386b3018e2a343ca82470e52268c64286f510aa216c4f387cf031e32620abc0c70d46055c15d889b1216235c4c38799073e3bec24d86fd001a3bbc773899c82af055c0b98112848f2d3c3cc8eef1e1d05ce32282a9141a07ac1be8b4482af031c357897311f6231c3228b4f16822a343cc839f1df63bbc075c9f31e1a25da063c6a3018e26a44da8f25018e26d42f380eb02ae251c0b9896d048e3804709853b0b1e1234034814d02a222cc58386e31b69091e35185e704aa1bfc12389a112da244c46f88a31ce616d417e41738bce3c6c37f82da82af03ac2f386af0d46055c700853b0b1e0f2c2468f1882af031c2f380eb025a25b44da86a31352095437f8247134237dc48988df11460bf2096c3451e3503ae06389b50d4626a4357897d131603ac09689471b0225b41b784130c8a1e042dc86711226228c35988df0ae6055a096c0c701d625b44c589b50d5e25f435189a91226237c45185e70a5626840b980c70d46228c46f891313521abc4be89b5131603ac4b6852b1342179c0968249947e0922295c6451dca2dec37882fc849300346a48248825b031c075898b136a179c3578063040214ac4d085870b62164c2c78b151a02150c2a485710eb22bec096452b8bce07a2075c0c7131626d4357897d0d4626a448988df1146179c07589470a56268431c81738e821bfc0b98ad48c730b6c793452b8c8a3b942d886451b02149620989d485b705fc1bf82da8873148428d80d1161d03ae063898b0d5e25f435189a9114a1abc063897d0d4626a44c589b50c8a3b945bd86f101d50d1637f8f2885fb17bc2f88d39013a33c216dc2450476388445942499dde01a44308e951165055e209864514aa07b457e8c87106e1d5414d89dd087a0fdc266848081d7179c0bf8f2d134217bc2f88f1d091a3c7c2cc40c78d461abc2b980c718b603ac48588d718b225e44d389ab163e1a9463e827d09a223b421e819b1426203441c88070792075410883a51b121bb412c877e81d7031c3518c5b0d5e15cc07588e3122e26c44bf8d0d163e1a9463e827d09a223b421e819b1426)))) (q (q (ReplayFast.packedGroup 6 0xc744914285850a078c10d444f8ea6147221bc4050ce510d6371876c85b7080403442498426088a0fdc79705da22020bdc319089d05760bd817d05c501064f2815d0bce1a8c02089ad0c8a26dc455891b13721abc4c082db134a2d3c295898f049225c43eb81fb12960dbc14b8b7f1b02277c3aa859b1a6a1fb4405894b0ae618243068e3904e210d418a8697063a0eec6048934886b0a5c1b78a0f059a07b46a880a71d4e3aa45cc41fb935a19141988437194214c4304860d009603a461581fb182e19bc3bf81eb06d2088c33087dc83f714c40748ad503f509264d68645137226044d2852b131e10d44a58343130226b44dc8645134a2c6c2f388ab123615cc304860d1c7209c41da8249182e26cc7378d810cde102469a81ed101620dc31a424984921cc452c8b8b10d910d63228331086e0aa454f8da51dae30c40fb8435136514ae2d88413141a1e0429081eb06d203041648e5b1295114e05380d483f714c476b860d01d207ea21ac9cf10d90b6e2fc815c83f7273c583886c82bb27940ae417f8f1e0f9c0e08a8282bb1a8c02089ad0c8a26e40bf897105b62d3c0fd894b1b6a2dfc3718c170b3610d46f7815c83f71a8c02089ad0c8a1abc5a782db02fe26e419884370a6203a42298da5136607ec1c7843488a71d645e385931a02114a21bc3310c8a166c2e58e0115de0e3c1a889b3139e38a20fdcad503f50b6e020817f12e226e435189ad0c8a263c16d89a50b622dfc3c0852b12950b6e2c5804102fe26e44db82db086e25c44a5829706de263c6e1893485b7010435189ad0b1619144c789ad0d5e26042098ae51cde1b8c16d8b211c463caa2c5c04102fe25c44dc859b1d0e166c020898f13721a8c4d686450f0214ae1b486af06621e7a292cc871c9e277211dc5530c7d07d621d8a7c82ff01044dc86a3135a1914295894b02fe08ec60b89b303ea1abc2c784730a4a26044d689b913660b5c60b83430c8a22ac48d89a51cde104433781ed1b663004362872116d114964c089ad05ae1914455891b0ae618643bf83771636213c577423b93d618a429d8e0f10da1bf479941f5937226b460b874082ff01044dc86a30b3614944c78e010b8e18441bf86ff048a05fc11d86d303ea21b2292c59b008214ac4dc86a3135a1914772894b11ce22ac48d8d810a4a1abc4c0452b808226e435189ad05520df4295858b0c52305c4d6864506621db4170458b8c8a166c2e58e01169e2bbc4d9824915aa09142c583648a570df415d8343008226e435189ad0c8a22ac48d898f0a5618a460b89b31dca19bc57789df04ba16ec6e7452b8082263c1be89b90d4614ac4d285870da91e7e4c08acf14191b56020859b0d4626b457789b30c8a3b9415d86af13022dec3788d9f068622ac48d8dcf02c22b540bf816100d212cc79986d48a57166c4dc852b0c21162e2c5815b166e21b236aca9910d907ee2c7848d0b2614ec006879f0daa14c476b870303f621b23a0c6af15ca260231ac2370d821b1438f847c8c5327ac29d886d049a0ad45ec8365034e054c56a8b068c23305c3be452b8b8a352456a852b048a05fc3978731047638e443681590b130ad41b2452b848a05fc64e823b10d9068e0d681a289e30a1c1b044c38e622dc2257c5631a95120638983950f1d114e58a854887fb005c6c1435b9c1e298a1accc8d0ea90c0e00c80ec85730cc41008222849f203441c8d890791031e1cf83a5018e256a020c9e5008107a63b4832902e7055c466808e81d7259c14b8940818f281404dc32907bd01fe33884ab0de9010603f80c70d4635b4063807f01d61a8c063807f0082316c546805f145e027477687950f321c6c38e8ed9074a243c42c86c718ae25644a2899f06e61da43bf8edd16ed010603f80c70d5e1a8c04d8d6d0d460d6c0758c5b0f2a1e64546871b0e3a1ca41cf890f11b6227c4bd899f013a34d44f38189075a063c4ac8621055e1da419488cd09da2b7c0ab820b042e010453e83390b1239c44f4409d8de219bc12e877e813735b4075809d18b615cc3ca8799151a1c6c38e839f121e236c44f897b131207a404d8ae5128a3b0437183cb095e1d2204ec09d01d734343ca409d8b36316c3ca87990e3a0e7c127809b02e6352203fc07f013a25b41fe80c7136a1a8c4d489a10d5e25f43228a8d1226237c45180eb0f31055e15882b881d72c6c363409d80fe03ac06387950f321c6c1cf8a591716390445986ff15aa12547008d8e80ff03ac06386a30d5e027444d890b11ae25e44d5835b133a1f5c3ca8799151a319c03f871b073e055c4b48ac318ae255c1b8877f0dc6097c006832912d23024261892d12860c7450741578d4602744d580c70d5e25e4075835b133a1e641cf87950e36235c485889b00fe2e2c52c848110ad02761fe8157018e027407583031d461e641cf87950e361acc3228a2f1dda2a345a784c306b225244b789a30b220a5c1948c0912660c7457f8e0318ae10442788db70cd90d6654686451dda28bc75187950f320a041cf805f0a561b1c49c8d811a6a0d6440183ad031e253431083291812248c18e84528a57259c42c89408987392c29880e90f422b54246879f1c4630ac3ee43039c021bfc0068e010dfe1e5438d8c9d0b961e64140839f0c8a28bc7768a8d139e0c0c2c888a906522332181ce0104aa166c751805f0606) (q (ReplayFast.packedGroup 6 0x32a412489dc9c5738244ae4c2f985e257260bcc17137131e64c989990dca265261acca30a3e2b064bf8413135529be300863686a30d440344901840e01a23eac43d087e270a2d1c5a318f111b65758999134616744c6446b8bfe38aa20ec295140d0e2e3c4878707162b6a16dcdb10ca61bca124cd7d0532348c37940ff8ab603fa114c33b0092390c11540ff81fe0cec02481351826036c0de822905b609242a1844306ad0b6e11480ff1c5508a602482290d5e30d2114c0ff182606f4024833b026a036c1248edf00920cec07f8c13037a2b0409a80db04520b6c20e424983ee092400a441d80920cec07f813501ce1abc5668a6e85b7007448085470eca1d8430b8041045a11ac16d43078982177a114c33b01c607043ea40ff8d5e03fa090c2b900d103fe08181210ab639c4183891903ee03fc221853d19ed04862ad833b0092039c090822901661074221846c845300740fb81ff045200542228a6e883b02cc20e8e231d0e08ac1ee830504353a1e0468089045619841ee4e71867601243ea846f08da070425b8e6f9c463924034430786760124183822a9ccb156c3ea430786761d6417281f707360124183855b02690c1e183821b051a12ea72cca6903da0b5c3238aef13be222c16083770eaa1f2c63d884e9caf07ac51f86430ce1137626e84e90c7d393e4b28db5127d06364a68db5126d062e0c6818b05e9391e24e82370d8927564c789d513593886710898a873b2c0419c839c9bdf0514753486b8dd61bb43e54861802e004c00a886a8f431d5c006460b837a1db21e7c735079d126630584990f4221845ce47a189320ee439987a0945b20e41e444998932182c6f787651b360f0c75244998c1637bc3b28d9b0f5206ac0d384991459366e0098d9a9c8b05140e7834c824f0c8c15381269c8724640ee821a9c8305141a64e3384c60942714c205066e0b82712c4130a3d38864be84131351271e4c289c71339387e4e88e1d840601a20f0c1e104110e7651c8cf282fb0f7c1f28e0f1c4609b40be839c879f1d9c1e74b05960a089a709c87907c537e627c8746893312642cc4def8c16200a6f6ca7f135514d610b85349bd71aa470e4c0d9cd6303448f4de78406089224cc4df07fe1262609c33b182512a63ab87a8894712a4251861a9bc326c432389aa9bbb368c78d440188022a4c3424dd3845e3aaa6e4cea90699371e2768b3283fb196c0fe86869b6f039c1744bb7837a2eda6d9c9af13521b944da4dad8112020c15b8c85990a0d9a6d1c2450dfe1b6a6cdc017002a33da6c7c943052a255a3b7cbf315210cfe356876f067e012a6c5c26b04113616025822c9aeb35d43428d83896a01a203ec29500f935d6344826b0d09357606782d0993b0eec64e4d4b913e236c48787b09a23226c46b890b0f6133de021803f0a9133d618b8b4a99e3085c1154cb1996226aa078c65b01e113c6278836499931b944a24cb382162c02307c7810efe183c3728e66995f033c08f4ca7841607ac113455d95221a121a0c3410ab912662cc84990b2529e615783c514f12ace0828ab2993b0f941ef817d0391326615087b6991b13f43a6400d8d1600343434c859b160942640c40508ad0f361e687a898f306d430e4c638f321e541cf871b1715310e32b8d1095332a643aa4c3b8df21cc43a24c2b865e390a3b7c33d0ede29aa612c75f169121a60098017002a21a2607cca90b152f3e1018918950f13f45434add81a216cc28e473981a21472392c7250e711d8e2828e248e6f1d9439b4387870e1d8a43ec87d15b62a3a519ca3315ba28125e3c70719ed2f063838d848ff7009c3fd4bb5876a0f7a232c2a908c9275e29389d69737181c6e44b7d8e261d225b7c2971c892da63ab8e5896cb0ca472a4b638aae320229ac7670a691d8e153876296bb197c5e047178cb61c5a55ec32315792d663008e56969f023467a449d893a374a5a2c19d1d6d2cfe1548cae91330fec44c405784da015a48cc33b12312cde3808cb4964b1c841078a5a8f8f1be43e34b2181463a9a587c6570e0229363428a4d0d0d2bde62d8754959f1d344f18502959b08141164a9995f627ba0ffc1ff1bb915be25e8684867f15bc19f4a5983d60ba2526ce9f147f39fc41886de939f1964342476f845608b40ee8dff04120f9c1358b9a81db0cf44e7876e816b02d40ba80ec93df0a4c3a989ef05c527ce2608b5c8edf1d843b749eb8722060c36a40b784d637e417080b701d927a6145821a93b7391c4d649d588262602369c0130da5273e3568460886710cc4b149cd92f61c744c0497398b226b247ec9890e3a263a471c26907c50c462e48310919b080c13748c587820f0c67147178e2e07f434548c3840e1a2a459c205176922c60bb8068911712a4779486d8c8a250a430c4e71bc1216e1988c2290b31d9c1df87ac908b0cc40fb82e887370cc41cd48038e6a0f043d547c78cae2b323d0c765179d118623080408da7005400b885688c3182c23087a08c1f30544d844618eca1b4c230860f0f521cd473b47a18c161d94369860f0f521cd43d08b24879f0f3c3d347a18c1606ac0d385990eca1184607479f838a18f23b6c33b07c912c632e849509611d060f2875c8dab1d6417146d38c162e7231ac0ff007d18a61b48383059a0a5c4b846118f4214c22c5c64514160b7c336452b9272) (ReplayFast.packedGroup 6 0x257a041c0830109021e1988c311c460d42042c087010a004a2d2ce0f076e0f8a268c54b0a8112fe3ca89b6864f0c9c67544a3948e317a237c56d009211ba231c6150c26004a1fece010c210d5e3ca82810f310ce632b87010f0e1a1425e8aae825b12fc29440cb8a5214b425f8702811f16e4021c6eb0ef90106251851a807b0e0c5fe4033951a1c9c268869a803f07b463d8754802f1614250877c802b21342568afd0b7a097c3664013807a005c00a8013003e010c4298ba310ae0aec59f837d00660d5c1fe80cb1c7221dc538808f1ace0cc43cc8e63073e30c40e487dc807b005c00a8013003e0d5c1fe80cb1c723aa4198803d067217ac02040439d520d5c1fe80cb1c72004c00b8015003e023c6b38331007a0ce41d28a490083212c020822a80670d5c1fe80cb1c72004c00b8015003e21dc538808f1ace0cc401e80ff10d200cc42989c9074a3a2c0968a490b4a2184369884b10b619f45664033803e03fc4348013002e005443b8a7106ae0ff45d18e751762215a00fcea919c6005c00a801319e6007c18c808f1171007e679835707fa032c71c8017002a004c42388270066010c425808f1ace0a5431789fd0d96214c231837f0706383c1b48a7109360b2c03e877f1802007c371825f15fa285443087250f2e1e541d585ef13cd2856700848d1e36165c2f383550f2a22a638d86dc88c7005c0098015019638e46798043011e359c31786cb10a6212c4548a1510c2032c71c8797019638e43ca839f01963aa40208017002a004c2f38d9b0eb20d7c1228f1b08c6007a50accf30c5e22a400b8013002a032c71c80431d52023c6b386cb10a6212c01e83390d661e5c3ca839f0bce366c3ac835f0082094413182269153032c71c88a90e3a2182454c35707fa3aa40658e39011e359c14a8bfb002e004c00a80430d96214c42589fd108e00f44138033067222a41cf879313ca01045388727044e118c60089e703d6007c165837515fa34d424d805f10d23be4369875b0df22a22454c71b05ea03d417989fd002e00540098847104e00cc3cc8a350bce366c3ab83091c0a377400f46cb852a27f400b80150026211c01989c918be0e9457f8c3d17f628d44e087ef101a064463e820d069e2eb412c82388c5f33cc0478d67052a004c00a8017007a0ce465c862f06760da474782ca811f032c71c8017002a004c047839f1cb518be6798cb906760f7c1ab83fd019638e45fc80cb073e0a5471c82f305ea005c00a8013108e00cc3cb8a35189202ac70b45a58eb2005c00a80130f32179c67b404386ae0ff40658e39002e005400980330ae617ac52486170f2a0e7c140808f1ace0a540308ac310a6010c65c833b0b4a22a41c183de8b4b17ac2d08c010b3f329447a861c80870a540308a490bd61e541408015002e004c0218847104e00cc5808c890b46007c2a1854d10d2358c2cf89e715fa293c538839d8b4218ba065c0cb073a21a45808499120a0d5c1fe8015002e004c02185a519721d9450a801f191233cc43b8a710d96340a2d2cb01021b156c60940cb873a21a4580833901960d5c0d88499120a0ff400a80170026010c5808765021a28542f38daf003d0e7624c890506ae0ff400a80170026010c5808765073a32e455d801f0b3a141428d84130da61a8c231439d86ae1d942258ea9002e0054009810f073a15c45c3439d893224141ab83fd0eca366c2f38b010672032c6b38017002a004c4138033073a21845928a4f14e216845f187810c3a09840d9c1b317810e7624c890507fa1cb42ed8a710b422f8c30d86e318d90d5e00b801500262d6400b839d0026005467b8015002e004c1ce83570a96007c75988691d52211c41387691ace118c23086a3120a215c282864515ca104c3aa8a0d083a097c28d8e85053e169474b439d802e005400985e7073a1da429b8d670f2a2cac3cc8ac30e3621841cf885316e215841f18a7106d2383c315c7810b36356a1cec017002a004c1ce86d30d46118c00f854b170d0e762fc89050f223acc4348017002a004c75785570a9618ac65c801f0826141469d8cf3073a2a8459c8aa29d5f005c7574b599c722d643b28cf69d67005400b8013008600f42a9846f8a021abc2374bc98d5e2f22231c017002a004c01e83390456089c18a833106520cec0f58cf31ace118c65c4eaf802600545c34eab8a0a169c59a4ea98672005c00a8013007a28f63568a3c9cb7005c00a80130f32179c3b48cf6825b005400b801316821c9c423882700662fe409685b50b6e27043da86f1180e1dfa096cbf9002a005c0098bb1108e209c0198aef0efa1e04652886104c21bbc5a089c117821ed42f385eb180234e44258cf3025a214a5d8c6190026005400b801f1762104c3c0851b0a420da4060851703d60b2472d8cf29cc718640098015002e211c4138033003e2ec43cc8bf907561f5c5898781194a398a750c1850bc53a5625b84bd0c793a464c785b1137137461538dd09ce3033428e4e438ea60c741664d73852a1d540bd82f30a1a142c6b949d9884e14c402b868a905b12644a989950ec71cb458146b99206126448d42db8a0a340c3be851b04c205b42558afd0f7a01543f2882d10ba1ae43b180d30586390c16d87548ec7001c05289d88d73141428d84ab0826101c3798e4301a6029405187550d721d8a721c51b0956))) (q (ReplayFast.packedGroup 6 0x1a400986610bea0ed415c82431d3900c61fa81c5037e1de460b80d30c32316c5588853006213fc28084fb00d20f2c025801304aa33241388eed151a1adc48789a70ebe0da41bb83df1d7e0ca47428c2e8ebf316c3bc8c17151a3bb43b58ab11566118463c884d0ebe00ba559c6e31736089c11581eb065221bc617475f8ef2305c558884d075a0ea46178ec706521da453c46b78dca2cac63e86a51216066c6bc85f70be716b45ff40318ef2305c3b588530dc61d243a6871b08c21abc3ca8c791d6e17cc2fa8797006218dc2cd878106d20f7c1948331185e33241d583771d890fd63bc83f507c60f945518369062a0ca46648c2f0b1a2e0431e458d81a606941b482951b861de460b86191562214c27f8e0f1d8e0e94677878110de0b3435b825f02de16321fac39f0ef2305c06981a50ed6316c55886e30f321e5c51a871b18b21d143a486e508c213ec46d890f18f23acc2fa8c2f1d3a2acc1b48aa11991034e0698eb907ea12bc2cd8afb1e710fd60e383f50c0e0f043b643f58ef2305c0e385e716761db2069c0d30bce043c37187790ebe31e405285010ada2f4c60b85050b4e214c3ca879906ae355c2bf8193099e0fd4762475f8bce1dac37187790932118460b8b510e89034e0e3810f0ed61b8c3bc8abf014a126460b846101a6019c2ef874506b61c6c1478ec71c5e272461740d3821e02946a488b4814b3adc3bc8c5b156231e468185a70a0a328c3aa851b02da0294161841301a6269c48587e310d5184e27d83d088cf1d7c612861308ce3aa235acb570c0e1e922c0c1bf09fe16921fac04d0b5a1e040b285830b020fd426786b508fe236c65f4ec792d61b944b448538dde1bac4d344df89ca137c2c745e58dca1bbc46d890f113e1b1c4b540318ef231e45d28ec10a96155c75c81a50b4e141428d84130061060e043839b0306179239dc60d0c12004a2efc74513c61cea018ceb918b6177c3bc8c79134e1bac376890b1136235c3aa88531946075c15180cd0d2a1ef435a87f300610b6e2d382da9a470a7c691423184620f22760cec113393b1676289a70de2352a762c6ed0dca3442760c6e5133d3afe37286f1121e36b275cc9890dca261a75bc97b0dca25e2759c3bb077a004a757c2a71db533266648942834b24bc372892c82bf181c3d5401982be069400c415f817206940af4c558eae31520f2c1bf03c92f4e5ef80bb0c0d2a36546872717a53a766b1884c9d1f104c3a7867115ca07bc0f68c870f822bf425684a70a42116c067804488370dd420d877e9d17155c4dd4e8586320a540304e638e4e28a272dc1c70ed919a658b896d06320c6c49c80ff1245146633485189ba3374445981ff1c7319640414e3189f62a4a628c76118a1354e6a9833e9b1707b46c58d7c9c5f071c19583e49853024458282171851385e1df8a811c2a2a8c0cf8e309c2b0efc04d4e018a9618ea565c5010d5e2f243a686fb0e161c4c5418acb1bd71e7c0e284e903460f8c14780129b5f16ec7384dad80be3b2a0dbc18f036d366e2f8818f0c3919d62f8867485b70b6c6514d8b8e9e1d4c1ac4d73832a066c74e4d418a9a35026b3c1bf0c79052601f8149017d35962b1852d19960372582c55718e52ace18c8d729407191458240c7962e031a434c01d14050ac61588ab2864f05546d642b3855e21a2077c2a7064d038615880ee81070384041414f829e020a0a4c149010505560aa80828213042404140d981b2020a06ec0dd0105036e06d808282b7056c04140ef8566020a04fc09f0105006e00d80ee82bf006c0af40198032057a69fc9271252340c4994d3583f2088c11286a90095342e2828d3e937b01244de4cf7856a2aaa148c24b052133d674889a499e716c457641738ed205ca55dcd49157505460a8808287fb15142a4855308910ade24a842707f90ad615a82b699cb154c2354ce38e9e1df4289866c81c7038c55e48dd81ce23723d8c5eb167504fe09f87b0997732ec4d242099b1608240338ace99b30f9c1ef81a110f132e61b284f104a12d663008b9c8c27184c3998b9c9407196c50146318c622d6264ec5d71409177e4c98505130d120603380630bbe1202219c433131d319604580890e7502fe05f808283cb0f0c1f1410782f222b41b081e504a100fe083803e98270d8427885bc97630e9474d49f38f0e1e244f98a0497370a343a24b878112327238cc4c104d62b54548871896e30f041f248578982015c42b4b5996b22b6a510ca210e912d661ca83e68c0b1d9c5c78b9b0c092cfe2e9878e95a71a1c346865915a61e32580c2ab16012ce61c9878e860f1e2c18387888c0b181400942ad85560ab404146078c0a181a580c2a9055a35fc1fd80828c0f181c00942b7856e020a06bc11d023e028406b4acd8e5e1cc40094abb99ca342a557c2a906c929c636d84e30dbd291e36d86e1096a125a50ac1ad002522e6682836090d30f14632485b81ca0614296485786c2099c0bc806881bf037c04141c9852a33d20aec15d0391214e2828ca30a36282406680c51ac9213602f877f0f022d043788e148b1309342c447298e520e9c3cb484b92aa2b0c4b3484787860f040094827885a37aa369c41f08d11b366dd8e2e8d9703a42ea852c8cfb1df44dc462f99b2226a30ac75905c118461db835e8b7b0edc00943519e72177a042c9350636) (q (ReplayFast.packedGroup 6 0xcf42b485651b090cb619688f318a20c5c47545e586de0a5c2f480c1059a0c74475831911e60144026806d00de013c03585e51a220b440f681eb062a1dac07688ff115e21cc6da878113be1b8c0d286670b361d543b989030af631ec4078ea68ee712c423080dd042a08922f4c0ed11fe0dbc3c0859b0a5a14c4202854d199d17963b580ed11fe0dbc14b83430bca240c6da87810dc6166c23085e913b214c22f4c0c105a207ac006868d0cae275a2f2c36f1456241c2f480ed11fe0dbc14b85e501821dcc6ca45e58a960b34721831911d6179447945e9852e1d5432180ed11fe2dfc2d089070bd203b447f8ae913b310142168cce8bd30c6418e88f30bd223aa44ac319063a23cc47583bf1c5d03b65bf85a7120622540768912912b169c48185b1120e0dbc14b8dc311d6276428a82cd112a0c6447949d9852e0dbc2d38db50dc61dac481875513b2032416881eb0cce242c2308c910d19276614b87551b6a01b4035804d13b21fc4407814503b22dba4ecc2970eaa22bc4398dda9213199c6a748ed885a157c29743f187de0fc2470c1c71e6a0f9402b87a290a72384041484d880a048a161c2c3089d20c6156875c8ebf192c38bc2a30ea91c5620288a08e0305a40b6811e8dbf037429740d38dd6034a369c269030201a226fc76906522224186873b1d66137c2a444218cae2cdc3808a3f0d0a22642158421011a20c435546b7837e1692355c6db0dbe138c24b467781060b8a33ac6770a5d153e2a7855501da2baa30fc3751a66361a2f4c5630bcb04141218c75111217fc009439985ca0e64174458d81aa001459043998eb6276415642e796220e6417345278cb638e2173c5dd16221c54103852705ce1d6c156856b884e1a2a293cb11040e177438a85270d161c5c71c43cd8c0e0f3400944ef8d121a3432d865915221c3c1c0814f197102066fa80811835136e1588c2888cf01a46dd8637096e14a21fac28f1ced0cfe30087a4866b06fc009427f9252033c4c1424f88861b4a121c7690c0624220dac69904fe1a4a0d2c779006236cc0d2854f0ef200c45358db2834b1de40188db3034a3ae419a80ed18f214142d38c5b153106963bc80311b6606942338c16834b3ae43bc80311b6603b463c85050b4e02940d28ec1036a1aac75b8b351ad906d63bc80311b6603b463c80a503671b8c3ca871b0e8613b402c41a58ef200c46d9856b067d02963bc80311b66029460b80ed18f217ac760856b1aa502963bc803108ce36ca018c1b50bce029438d8b9d036a029426a81b3034a136c3bc80311d823adc4298c1712e62d042f88ec50b6e300469c878119923b1c0b68e75193e3ae2052c1b50bce06cc0d28c5b09b61de40188ec11d6e3bb442986950d2610ec21f80a5182e093c5a085f10f2e1b943788ec50bca243c6008d3911da208c66487fd17d239d45068eb8814b069424c8765014a3ae42a88540836b06cc0d284db18b606d424c8243014a1c6c39a8eb90d26118c2a88ba0836b136c3bc8eb718b6305c73184db0ef200c47608eb70fae305c1278c5b1dda2ac40da8ebe84871de40188ec10dc6126463c85a118da186a0dac1b3034a136c3bc80311d823adc127879917f20e7c2f28c2f055e33b20d9cc5b09b61de40188ec11d6e3bb43b58ab10dc606cc37284ef0486305c0da87950fae1c6c75f818f0cea188460c84ed07e906d626d877900623b0475b81b30486305c5a086e509de243c62d8eed0ed62ac437185eb0be231e475f84610b6e06d469c87810c4605b42768b331dda1a4c3cb845114ce208a121c03109b63adc760877903661b9427786f110a6126463c87650486179c2f68da71d8e34e430f8d4b0e661eac1cf83bf185e0c6c1078c3c848700c476084990eca30643c083690c3a186c0d884ed0b1a369c550824289df3b0462d87791cc610fc2778c170d26126426a8c190c3506ce62d84db0ef200c47608eb71dda2ac44d386ed049e305c24c8c790b421e0435b81b300ee17a45e046b7934e136c3bc80311d823adc1278c17093231e42d0878106d22c9470a8c2e8367269c26d877900623b0475b824f182e126463c85a10f021bb462d8eed15621adc0d9861c8d6f1de40188ec109b63adc1278c1710a6126463c87650bce17b46d38ec51a723b1a127c9a70dda242c62d8ab110a6398c62c8b1f0d4a2cac63e8ba504fa10f46bc88ed1a72093a09ac0dd0269136e26d8779182e112c0188ec118b62ac44298eed15e61adc4d3890b0dda2cac58f8c7d0d4a17c413e8d790f7e34e441a8f1110451ade0188ec10ef2136c60b8af308962ac442986e50de2243c35b818f1b5a16dc0b487808d6f2d0457986b70be236b44f385b7107e3bd235bc7d715b2188226dc6e30d6e136c1e8861f8eca187a35bc76509b613e430fc8470f51136e0188ec10ef2126463c85a10bce163427684db108e1e041b4861f07c5163637180bb08c500c601885e70ef2180460b8799073e1e5438d86e30e9213fc31683cb07c60f9466483150652163461740318dc61de40188499100631e43098013037e07941b487811a06166c7008eb887eb11843a140d38dda2cac63e8d790d4900c637183f5037e071401882b901a63ada15cc50117b9034e1cf8779182e034c3b58c5b15621b8c225804b1dda1e5c3cc8c7d0e36316448787450e92118427f84fb18f2) (ReplayFast.packedGroup 6 0x1d22168c4c5001a009c19680ed06de36d43c084ad04be118416885110af222dc49485e58b5a09243e54579801a36d412f836f0f0212b401380ed052e0c745fa884f0af2315c2b48eec85a300346da825f06de1e04256802701da1de414b8d3f063a370c5fa88cb1306315c2bc425b9b6a1b8c4f1416f838e00fc79a40c39d660f9440181bf0572004c02ec04b19e100fe27d89e30e9627dc02b805c801b0a5c00680ed06de1e046da84ad05a20094061866302de195414b836f05a21e040b78db50712007c196825b19f60d340c980a3007e169c6ae81450fe2205c2f289b7074a0c822f2c29706de1e046da8cfb007e35742d88511073e1bb412a80c30dc60e243bc86a3056e1794495892f1a7e1f1c61d8abb002517961cf8e2f0b6214441cf859b0ef211b44cf84b101c233b215bc3190bc900fe14b836f05a236d412d834d014604ec67d8193073e1bb400680c30f0205bc37180c107121de415b8319063a1d5406a86430fbe1fb40a28573145600fc2f2c9551cb639aa01fc03f124e38bc236403f8d461a1c34281f9084e038405f80fd007e24bc29fcacd0e890ade14b836f05a236d412d834d014633ec3c0816f0712007c19689b713160e9415b80d50fc2205419042b79b6a1b8c061832d0dda26bc32b8ba9052e33ec00f89b7074a256c1d3836f05a2096c1a680a30276064c00680c107120c54076810f009617a435181f90d0a33c421387550ca2193c0708773017e131401f8012801b030c14b836f05a21e040b7859b1b6a1b8c0608389003e0cb407683430a2a029c2f282550dda096c67d834d032604ec2bd81450fe21f8c06a831d062e26bc4c5899712b6195c15b800d01c21d742c981f90a7e02fa2f2c0a70a2a198c0b7859b095a1b8c0608025062a1ef466887e50d660354087831d062e262c4ad86a30a6210b40ecc04b19e2177a061c29706de0b443c0816f0b3636d425686e3018200941c4832d01da069435980c30a2a029c0ec80d5063a0c5c4d4898b12b636043e788110a9e3a9c0048c770ae6365461b454f8f7a1fcc2cd813b0af605144cb8189096236745838013021222220ecc36f0f0236d4256801f01da0a5c3ef87e50fda1ef46c0825b19f626b41a683a90af60512061c29706de0b443c0816f1b6a12b40128389065a03b43aa81d9063a030c46f89a91b62219a0ecc2970eaa36d40d286b306de0b443c0816f095a009400f80ed0a9e235c4d68cd104b633ec1a680a30ca2193c3dc87bb0fe61f9440881d91a0603522a7c36f0f0205bc6da84ad004a03b414b8d811afa1ef43e787f30fca20442c68ea70b4e153a006c6570019153e52a836f0f0236d414b851501921d540a281930a9d07661d383a903b239022a7cb99153a153c0ec424986de1e042d68db5095a03b414b86ba804335445cc401f803e1264076836f052e36d43c086e3095a18fc35986ed034a00845128a0f059a0db4435805510ba218412485e5119e340c46545e5852e17944c1851501923482124c6ed095a000c12485e50a2a260a430c01f1b6a1b8c31f86b3034a199c010c3150d46184c3a2873500260f0c01046679b6a1444376836f13be1e04256861901da0a5c5128a0f06da213c43587ff0bca000c0f945e5895a03b41b782970bca199c3aa4655943233422f2c6550dda1792401c3df1cbe05f2291c6010a9636645378b9f1c6214a2254c7350c0e12a439980130d0e148c345477391be228c4e1463f803e126419680ed06de0a5c31f8773034a265446d889f134e200c3c18a0f0b5616b40f787cb0cce2bda3b9c01f0e5a20a41cf83c11732181c1178db90f4918fe00f832d06de18fc0f583890ee6200e4d78803063a071c4974803935e0c6418e8959125e0efc3b6463f803e18fc1e183c10c26004a31fc01f0ef223544018ea50f561ccc43089d70a4612a43434523837e3a5424c873f03ca18f431f85231d41275e254868a91ab180400f47738e5a04fe3518744827b0cb445188df01da2e6454e8233027a04fa3b1c6a30d1a278c3a6842f085a140a2f4c6a3065208b200fc01f09320cb4076836f0ef20a5c6da87810dc612b423688d5186e17a4449899118021d8c43586ed0ffe2bf43b98a0f059a286428880a70fb600240f9477389320c6418e895312521a8c1df874513c6182c39a89048ec712642f4899118020cb41b78781186e007c46a877908da26543b987630cae224c1b787811b6a12b437180ed052e283c1668ae904be029c217842715fa1aac3f68dd28ee7007c24c836f0f0217a44c88c0111260cb461b8db5095a03b414b87550ee6187c6684773893226543b1c3190ec6254a2f4c499065a0dbc3c08c370ef211b42cd8a2b0bd20dbc515889711a61e042d68db5095a03b414b8a0f04be1f2c35dc6670ad21d522f2cc6f0d761792333c57b18f6073c5b745e9862a0c6418e895512560efc604401f8932198c196801f132e26446da81a50e5a0dbc3c08bd70b361b8c14b85e90cce1cdc423466789321e9c3d5876709c2254c44c83191a3d17a636e86d9045e1d5c5b383488bcb314c1a6401f8932198c19680ed06de0a5c6da87811b0228ac0d284ad186e16b444b872d0f96225c4698b0312aa0c644378cc3003d15a612f8e35121115962178ace8a9f01d40a2432d96fe153c53540ed81da23fc2f28913065a283c0f58a6b0d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3de122836481870cc454f40758cba197c0ad875b0dae12347078364807f14ec2c782ad091a021a010c33d0d5a28f450e822d03ba0822006ca910e1e3ad2001c03f00ea007c010800d004e03b41b78297134a28ac6da878104be12b43de85690fe61d540398003000a073c6e4403f803e008403a832d136e00340768297057600fc18a831d0d2e24d47178eb3073e05bc5cc8a9d08c2073c12b899b0282030a01fc01f004200340f5836f052e0b34060813d007e26b435180f7126a012c0678227131e04dc29686a31b76175438789d10e8a2e6c4f18d60826f007c010836f052e0b3407b8935019e152c4c740f7803e008401f89ad0d460dbc00681eb052e0b3406081c70676396c0b782250cc206ac2ab8132807f007c010836f001a07ac1968297059a00fc051807501da07bc0f680c301ee24d419d8e5b02de08941cf8eb304160bcc4af40f7852e03b4196801f001a008403a81ed06de0b3401f80a303de030c0f5813d1302009c087804b045a089c194820b12be2c2c17980f7074204da09ec0c105721abc37189190f0624d42cd80cf131e23b42af8249135900fe1b78297059a030403a801f00420cb400680ed06962dbc1cf822f039e09e412b8e5b126a35a4067898f007e030c09e82b911da157c37189ad0f06166c124ce0d1b5104f60e2839f1cb6009c0f58981009608b4113832907b6257c1d1854b026e26b43668a9104dd04de10588e70faa29f2061c8e7004e118435186af133626b409e8980807f0b3472d8935019e263c6b480c111ce009c1f181371336030c4c0803f0d4626b409ec7af1a322c6c4e9403f83d600fa061c2b900ae030a01fc54b007e0ae402b8d44807f00fc02582271b2a175402b87450e36243450189ad13a2195c63241378b7e17e470040c38abe351203ac01f00420cb44db836f052e0aec3c08d3902ce0db44d2834b063a1a5c1cf8e2f126901ce1b78781001a2e6454e81cf0af6000a038c603002500860008073001a0dbc3c0802100e22e640e78db506de1e04256800d04be009c07687cb065a237c14b85690492000c3aa4071801a009c6da836f0f0212b412f80ed00e6000401087bd10321f940878297074a15a419082cd0eaa14542294021865a0dbc14b85b702ce0db44d0834b062a071c09b400180e60dbc14b87810b3600042db8a5502ce0db41a58315073e0adc7178c09130900066da836f0f0212b4006825f004e03b414b87bd0f961f3c3f987ff1022030c2b4875500020b440018005039e0d241a683a90289000e0068db504be0dbc3c084ad01da009c3e788110f961ffc3de87f3052e07cc4ef8ea7015e051403a81930041000600080710006234c0f98a2b13be37ba061c00d004e36d41b78781095a097c07687bd0fe62bf403982970c32071c2b487550eda0e7c5cc8a9d039e02bc2bd884f028a01c4643407386de01cc061825b027a28ac46982d0827b0dbc3bc878108da14446da84ad001a097c01380ed052e24a44c8831d17ea35a43de87cb027a1fcc3ff89df0a9d096e039832d01860dbc3c08db50dc600340f5857308c2096c331868d080a137c3b18db506de1e04256800d04be009c0768297130a249c2588c01063a35a443587bd0ffe1fcc2a7c1f317ee391212dc57301860dbc03987811b6a00340d286b304b6399c33584b109bf16c4368892a89630dbc493831d1ad204f212dcdb5034a1acc2b980c306de1e04256800d04be009c07682970a22096c73582cd06da1ef43e785690fca20443aa858d014e04f212dc32d1b6a1b8c1b787810b3606942588461001a07ac19480e1044a085408484de827b36d41b78781095a003412f802701da0a5c18e8bf50f7a1f3c4278cd10fe620440f68ea717ee0512061c32d0ef201cc6da836f0f0212b42cd800d04be1b8c01381eb01da0a5c61b89a10ae611846628c0113161f3c40885690eaa030c4ad8329045a0894025821519a626a46d981ed13be12c4753809f0a9d030e00680271b6a0dbc3c084ad04be03b43de87f3065a0aec1a18bad015e05146b98ac280e70cb412d893100e604f43bc82bb0686030c4ad83170af1030e19480c28af3096c196893106de0a5c16680cf1ad22fd446f8073027a1864006802701da256c5d683a51732073c12b85790f0617943e5884f0ffe1edc2bd81f30c921d522f2c36f052e03b4196800d027a01cc12d893117ea35a416680cf1316256c5d683a51732073c12b85790f06166c060849b0b5617943f889fd0289179646f80270ffe1edc0f983e90cc6372a2bcc8df03d61b8c3a282b90096089c48681890af21bbc37589a9196a26ba2bcc0270f7a1f2c2b487f30f6e1d54285814484b701cc09e836f0ef20d0c3c0857906da096a2bcc2bb062a030c735425b852e03b4006802706de1e046da84ad0ad21d5412f87cf102218641668515109e0b442bd80031196199c75340738c32096c1968073116e0b44230892885a300346da825f06de1e04256802701da1792039c00d1b6a097c1b78781095a009c0768297063a370c5fa8579109e1f2c039824884b70034013832d01da0dbc14b88df08c2265c35186af135225f40f781ed1a3219143aa8b1b18f6314c40787cb1d4e16b458c413d89f6096c30c82d1065a237c262808b001a009c076836f1b6a1e0437184ad04be11844cb85ad18ae04f44d7863f959a) (ReplayFast.packedGroup 6 0x23cc1d2803f139230f4348825a867b0ae456583018e222812133c09904ce23ec1cf83b912360cf448b838d13ca241c48185eb0e0d099e1cf83b912360ed41db80130eb21d5c049809708b231f421d890f159a368c13385ff09f61d2427586fd15aa1b3c7078d8d0f3d099e4838ea3060229242f3834d122d028619d8914813302643b2891b04ce1d6463e890f067a245c0508bd5120e3a8c52485e7069b2784481433d86021e5c483871b1791099e13389070602245c1c18759144e215c3c443018eae1c1c2f3876519fa246c2d085b118fa1e5c48188ff121e1c6c6ee426791f6099c137ce5b11d5099e3ac800111e600fc0498095012e047c060876512361e5c22c869105e60a54477837d1039057e3548dfc81db053c03440998132035e3b2891a81331d643b58095012e0264483862119fa179c2f587930b36240c230859302a6163c06b82671b05035e2c7859302a605643ab80d712161e846ba82031d9d035e239806f00da01ac028804d009e279403a89171402352a04cc00111e600fc037806d00d60144026804f0142245c04c836906fa1dfc47786e3052a0b2c0f580d71a2219ac15c8cce81af1d5c343868b0d5209ba04cc75906c2026401f8093012a396c1ef88eb0662047c4778d05019e365447f40998eb2028448b859b10ae1df41f1813d0c6602640d240a18eb20e0c1c588570f1500063b48329014223bc01f8093012a000448b80ed11ee29741a28ce0800300040af890680030ca405088ef01ae245c180833d055e09dc000433d8ed200fc0498095061a33b46704301814223bc1d983bf000323dc000891a81af28cc06b875901c20cf44838277069a246c1d183011d6617fc2a4433d81ae0abc47b80a111de000c19e434d8876110c12d88fa81af013c028806b00da01bc0268d11069a246c06b89070746028447783b311ee000c48b832907d61c445418a0518150fae75984fb077a0ae43a4843111f627fc26487690a82152c47f43a38652028447783eb0746245a1f5c0a111de00fc04980951c5e23ac08f80cf149e23fa1d1c00111ee0f7c1f283691c1e06fc3bf84ff06cb1b8c31f81a4869b035c48385350c09035e06b833d82be245a188c4e51d65057e04a809702be23ac1a6862082bf0284477803f0126025404b811f0c42033c2f388ff171e0c4419e40d786520284477803f0126025406b88eb01da23dc08e83b301e633a206bc095012e188467e8cd70b6223fa050c09300de01b40358051009a025c0278325054e028407f88fb08b6101406b8d11099223fc6c980e70a620da41c9859b0f02245a06bc32501420e8c48382051d6223741b2836911fe367c48b40a1807e23ac04a80930142057c48540a191d60aec175803f012601ac04a804d07d623ec264811f023a035c0508d6f01f50fae475803f01260254225811f023a0284035804f00de03cc15d82eb115e21cc3b480fb14721f9c3f5820b0ffa32f44198a7d088200241f581f10ce1132604980970826116a0afcde91165038e19286a91ba100fe0af8907007e23bc18e88eb063223cc07189170e0e0d36037806d00d601440268097009e179c5c7891b0bd6335c48188ff0ed204146398a3b0a92156c688843b18ba23ea071c03f11de0c64479831d11d6057c483831501c6335c47f83450b622dfc47b40e382be3a8a01fc15f120e00fc3c886b910ee0d3448b403f862a057c07188eb063623cc2648917054e241c3b5806f00da01ac0288095009a025c02784db0b3616842d8890311fe11846e88d111b4a243c31085e7007d136e0af891089932af41c983df07ce0ef471d40e39236057c4838315099223cc15384df122e0d941c980e307be08045418eb31b2e13dc26d44df81fe137a264c15f120e132407f831505d614ec711854f09be245a2a7c3df07ce1e6c0e081bd0a06004c54187a28a77057c48384c905d603fc18a84df122e0e4c38883df07ce05fc3cd81bd09721e8c00944df812a025c6678623080a16c465088fe899303fc47d806f00da01ac028804d009e2e8c73a8d11099223fa26dc76b0e921d3438d8461174a240a0afc31502be23cc18c831b11de23ac0e38e5b026e0e7c71184ff0696246c26d8a650c79136e2608a20869713fc5b883c30c0e004c31e84c107a1057e18a834b11d60c74477815f04ee136c48d891709be02963cb8795073e2a8c17e83df037e0da4566877f014a14563518a8489bf09dc48d84db122e057c3cb839f05fa0f7c27f836915161d220afc71b179223ec153815f123601bc036806b00a201340278ccf080a1c744878c231a22104c47f854b156e021a26dc3650726080458e8adb038a2a0c59c415f877e14d40af434b862a0e8c477876b00de01b40358051009a013c72d8f35112a0e7c1d98eb306d2246c47b816f052e1a8c2308d1112061914626834b0afa1e62264c413199d12c60738b47040238b21d1c76909b50e861578e0a86db23bc00188f6864303041904365854e0e4c73d41318ece0a9c098434d8b4233f219ec9030bd6246a196c093012a030406d8321823e23aa168c9071d4633f42f3859b0b42240c29d883084df1014667425b8126025c22c4257937234346f642498a62101472b42098efe282c671837306e21d7c74b41ab855a021a0a0c4c90c3904f60df86330c7d04de1998f3480eb124c03a8a230025)) (q (ReplayFast.packedGroup 6 0x1c600e8d7e80a30d241a78165032100ee2b681c71a8a14045ef88e1007317fc0384035806a00e401d8eed0c9a191446d88d70df21a6c38d869f0e8900d646f803500a2239a03acb8f079e118a028c03711b6193477640378eca1cb439b88470f4d00d601a88bf007200ec01b831900a222ea01bc03b007229f446b8035117e00dc585806f117500d603a88c7007200d401d84590d3a29f434d84ed11b6235c38d86f90d461d0a04cc769065e0ac203ac0750127156c4dd8443088a03847598cec80eb22dc03a88bb063a00e401a8037007629f446b869d0236236c06786a30cae1be44658ba9118e32046214075807200ec028c05100df081419886a303fe08b4112806d1cba3ac406b89e9009604a43ee406d86621a8c102822d03fe388c1c8870d13a21a3432c8e4d0856036c025406b9556310c21380e080a329f446b404f8cb6196436f404d853e326201fc24d048a05540a5848b00d100c60188b1713521a8c19c40318df61e2458b838312da279401885db1316141437d8a11187e251a01ec6af0e8900c658b8996804716e462040218002008c69280468003000448980210aaa29aa010c00112261d843568a6b06821564529804b00410006018820b009e0144035806d00de013401e8d4b163e00f4000891b009e0144035806d00de01340498d110062082c1dc88810e3602643d34001809e0144035806d00de01340498d111a96191c018820b000223cc01f88f7053a04bc17b875512361ae4079850511fe290c5278907185a245a01ec03f009e0144035806d00de01340498d110062082c00088f311021c6c01e88f7025e30f448d839f17d900f6027805100d601b4037804d0126344401f80310416220438d8001050a23cc01e839f13d20bcc5ae8295070223bc5578175108900f601e8917009e0144035806d00de01340498d11007e00c410588810e3600045c5821b0112023414288f301720da4707837d0f021bf4477859b0dba01d414a88991206347c68188fe8173013c028806b00da01bc02680931a2200c410588810e360004322828506c60d7c54d875b05260ad437186fd15aa1bfc370875507f61c0c4568ce30a6223fa049c09311fe02e4351803100022a1408f824f123609bc3098745173624341e1821b03ba12a2137c0b9049e246c04988ff0e1e36ec291424f8172024c47f86a3150a047c48b803104160004479803f049e1b8c54881c50efe0da455083e311de0e7c205426795e21dfa127c031000223cc3a289e30e9a1c6c4868581139223da08fc70b140a2cfa04ac28d0451024e05c86a30062082c00088f3007e024c04a8a85023e04bc47b8ba31c1e23bc79c8caf11d5047e05c86a3150a1ae451989171946340c060836915a23ce447780cf11d502e648386a30172245c127811f0dc62a4468b88ff03461c1c3bf836917c61df448186b90b36099c2f3874b0e361e5c1cf8e990b25099e3518503172627dc26c8851035623bc00188f702a6164a0d1c54d085a234208fc9070172245c12786a3006200044f1874517361d34567890d0346099c3ab811f0d0d068e39d81a312060da4515426788be2b1c7118e0f06d9093e351803100021c345cd874d096e1a3408fc1f9043502e6351870b13e5025e27d801280e717446ad403184de00c41cf811e8063000447980730172241c133891b049e23dc14e8601006223ec04b8093007e116421d8b9505e9099e037806d00d60144026804f023e0e7c63e890f14ca1e5c38d87450df2099c688411f806200fc667840511f6025c0498459087602e44838073000223cc04a8e5b11d6012c08f8227045603040f5833111de21bc067836911fe0f8c2a585410c4e14ca137c06b00da013c037804d00a200c447d8097012600fc22c843b0172241c03980950d463444264826711fe179c300854b1236151c0798799023a0e7c13740b9806223ec0498097017210ec22c40b980621c1c2f382671216025c04a86230b3601cc3b58ccf080a0b4447f859d0b62240c48b84610b26152443480b90e16273a168c03f012602542a08551064214c2133c03111f601cc01f8093012a025c264845911fe10ec2a0855119c2152212dc6af0a022d543038bc905721ccc00981bf03ca015c31e424f8d6a2d5c39983cc8063096c47b803f0126025404b80a111d600c448b8383149e2b2c47f8907023e188c067859b151e23ba018c0a111d6096c47b803f0126025401888ef19be02840398095012e093c48386210c46179c2d88a6111fd093e3578bc90a021c6c475803f0126025408f80cf0aa611ac6fd88ff1236093c3ca85e707f900c6357825b11ee01cc01f806f00da01ac028804d009e2e8c1be83310552344411281eb03ee282c371803105720b4432e832d05c5096e12d89170d5e0004479806f00da01ac028804d009e000c47783311462089468881eb14161b8c01887450e361cb44e4891a84b7096c50283970d5e2a0c646425b84b6246c35787d3158a211c1f1425b949e0d3206bc6a9040a0b843ad8ab5055901ce06b826711ee096c47d8073069b23fc00088f3074a0a7401f89c9187a1c6c3478bc90eaa241c2828cfd120616c44f2891680e7000447983a50d5e0a743ac806f00da01ac028804d009e15340af8d110c8a293c3aa891700e6272463e88ef0e36243c04386fd1789096e3b2891b0002) (q (ReplayFast.packedGroup 6 0x1444449877d0a3a148416a87690a0e12ac6ea82f5125209d40d0841883a7254c00189650a22074c3bd87691baa09fc22782ce881719441e641d392a614443c08aeb05a603045b1827e80670a5420d8b17132e266c14a8a751d0a29542888893006608340e9838b0a3232a420541d39126266c5468af3146a1d3c4c8839f03a6396c494403391262c5c4cb899b052a29d47428a55161600cc288834d07160cb415885190fd61df465484ab178603e240bc3b9105120565198998901f264c24c89ac83a70a5406781d30a39200e1dd83e28ff7196c41347f99b3632942f247e3875e17944128cdb0ff206da0c6cd9b0171061e3718a910efa2f8c0c680e50382166c0c389528fbf191453e81b50ec5005e2d580168fab102433643fb8fae186c3be878107f6129c29d441f8ace107a3e7cb0d13151f36255863e8a3314642d585a7111e0b4228cc893130616e416841d38b7616e428f82cf059a14640e983750e97313c17a44cf819e0c7428e851f05821d5428c8d4e8343224c4c18b17132e033c0d08993063a1d3c3a985070a12390c5fa82cf06ea1d2c35181eb11261014207868d05ea015437186f9079a20f44ca81cf0d821b14267849c8e972c5c4cb831d1306033c3bc88930a3e14843a985070a12390c2cd846d0b7216ec167836906ea0bd41e681cd019e2c5c4cb831d059e07ac44981a11326112c087804b0bd21a8c4a98a85044e0bcc3a5839f09f60f8c3b781bf1219068620987cd0a3d048627d84ff0796388c55081a1038a198409047cd993e16ec302474b819e000c4b28b17132e1d2c3e689930826357c28f877b1c851f36351874d152207143cf85a506b627dc009474b962e265c18e80cf1126327c2908ca90a3a264c20784070e9e1d4c72186a317ea0b3c1ba874d0e960bd437186f90e360f344ca81cf0d811f2e494831d04fe260c280897509f613fc50287cb0ec2166c31983e31d66254c14a89751306327c5a5899303d61a8c56947cb8dc61bec385899508f2264a3e3c92912ca0c6c1d2829d13fa17da35ec6bd1c990f4657d8eb087870f041e1801300ae0f4219fc759067d1efe14a8d6a8f7b080c3ddc55f1b76333225dc33b14d911c619184ff09f63acc17e446188c212ec2388788897711c438d8ac91409118658b871b0f221c743dd878f140a1d143a4846109da13fc4ca8cbb097617ac71f47bb8e3a2a0c0e083971e7212ea3b6c5571ab512ee58b879119761c6c19d876d02fe0e7c50284bb08c229244ca47b996fa2b6a238c7910e162a0c23889730b9e176465d871d1312148c4ca476f8d461dbc3a247b78406334a021c5b500851ed64a280cf125d1ece00984fb0bfe34ba00dc01b0c69058e49d80cf1249050e051816302851ebe06782da8f530dcc23547a78bd62b0a23cc64715c90d1e62d8a0684671afc360847908f608cc11a8755054a0d1c1e7879d0bea0e2a3d2c15506c11e864c6846d16451e0e539834d1e1119d66dd85328adf196c5b480b30ce90346386856e8193032406886668ee70d3434847338f521e9439988468ed70ccc6db45dd888e2f32238c5dd1505107e216804f1751086e10d82850e621b6a09ac5030ea903f6024832f01fa33c40094101820226f207ec049065e11c420f822b042a03f409a46b78e9213ec27f86b700251d9e1548dc48ec70db440382108ec328143c7474394360db239dc4e51b991cde04580890892007410d47038e0611fa392c83705610cde19b8e488e13020c296470799b21e3a381c83907150e660738337040a0e6236fc6570db11b5e35183251ba11b4648088f08a4f03a429388c300d11b3e3508cd28d8f152c4d146bd8cb2196c06d46bb83ee030a35ccddf09e11ad612e86ad82e211a234fc9af128a0c644ac4327910226b2078c0f119ee0c9a34dc1910ea91a4637686eb05611a3e31a85448ccf0e8c158420988262834336825f0af101361a682b0806b00d402640018002082232ac0010ee518fe0008cd08c0b00d40008e8e85b700d400082da81a7000406945f7806a000446445e5806a0004411459f800200d46d6458d806a0004607458b806a00043ea457d806a00046d04015800200522bdc001006a39622bcc0011d2d15b6000886a8a4b00d42924569800200d43634559800200d42c545558002373a2a7c0350ff5151e00080350bed10e60008035087109ce01a800104e50c2601a8001061114ee0008e068a6b00047024523800200d43844503806a31ea16fc03500020b7a270c0011af1137e01a8cb689b700d464344d58002323a264c035000232aa25bc001006a32b2239c035000233e2235c001006a315a234c001109d116601a8001188910ae01a88f4881700d40008cc087f700d45e343eb806a0004624400b806a002a1e7c0350f650f3601a87b6874700d44ee438b806a00044e0436d806a0004509434d800200d44f34341806a00043df432d806a00043e6407b806a000403d432180021ef217bc0010f9d0156000805485eb00043e542d180021ed2158c00115f909be00080350e49093e00089c483ff29a44d5898d1bc22b0433841919d0225b20bac6af08d1059637084e1148d04ce0d2877c825306f4081813281af18d409940a9800200d414e89c915860e9462f8a7500c21354624807b015602a44088755175a0d3c12c86bc817300d41ab87d70b3d) (ReplayFast.packedGroup 6 0x179c3b2899b0ed22b0c4a941658cbe00743a0816485831aa43db413780ce1b32080cef10d5501b6080806d127e186444981370dc61cf41a5899905f2166c1c3879f15aa2a444ca899318b61dfc337805f05ae36a435682c118390e1e08085e7070e266c39a8606870f2d44080434b8e7a1c445418a050bb237aa17ccb75026d09fe3ca899a826f04dc15c8974826f04dc1c389990862264c036893f05f21e3c1b4838312ca0d2c14b8e5b059a030443a827e869704dc1c3899913260be43c783830ec20404147849f086e10d41ea834b035a0f4a17cc06d127e166c2e982f9130624a42098bc2886f040409b8387133210c44c9806d127e06fc1eb8acd0f1e10dc4ca449f826e0e1c4cc843113260404036893f1d661cbc2748995086e1e3c1eb8434886301b449f8b17132e0c6418e8953125238bc0e382f91d6610c421a44379126166c2e98adb130609542098d8b161210e221ac5750ec10e1e4c981010e3618641c3899b0f2a1e5c0cd864516822a342a3438782021cb41c34137826e205220ccc5f13fa03d41274137826e0e1e1c38994872b0a5453a43878c9a040438d806d127e1864001896514b61a4c21f84190f2a1e5c0cd827d0a8d04de080871b00da24fc50f872d159a26644cd81bf0f2a179c0018965076e160431e859b16e5040608083870ede04da1a8c79704b709e412d413786a2266430c8993179225d41ca89950c8e04da1cac06d127e0d444cc8101000625941c383951536092c35b439582020e1c5f98ad4870f0d444cc806d127e0e1c27f8e0f099d0e1e1b487490dc60d443bf899886a304040768351070e18b41f1438786a204043dc83870f1d03b60768351940a13fc388874881db03b41a8838797e62a0a1a8c4ff067f02f43b040ed8f721e3c3cf8a82807f092c122803f0026121c5a780ec8603092c1228b17132e0624742801312a6121c5a780ed1cf1096e36086c30ca6127c266872508f9051e50283de82032c5c4cb806d127e051c0808319063a26644a9892904b63aca17cc5d30bb22b6c2eb839506a1096e27d874906023ce20a3c06d127e051c4cc825b09f60294267425b96b2266c0a38999073e01b449f86190e921b8c72787970766254c14a806117f617da0a3cb5913360e7c0a387490f721bec54189950f3e179c74d4147828e13fc5024147949e01b449f8b17132e3ce43e540a5876a16f2036c06d1336096c4ba83870c3201bc4c98645026e1cb4052866509f6211c058413793262c6c4498995034a04cc4ef843714d102961c3806d133601bc4c9864506621cb419f87490cca10d4170406d870e01b44a98471014a1d2433280b115420e7c0e28c7d15aa2652058c33107bd01b60368387014b0cc4052406d85f20e1c332813700da1404025812080db0e1c00086190cca04dc03682a9068624a43a486e30efa1dfc0588ba3132502c60b882bb1126282c0f5825d0aaa0de4445881b0e9e1d4432586490fda0e8c0a380f51d7a02c2332c3691c461dfc27f8b7687a31bbc16842f9870e0eb43cc81990f2e1c6c0c4800118be0be44b2820b09620f4400983b5052112c663e8994886f2b9435a43d1870e0eb43cc808d0332000462f896506fa1e5c38d8aa10d6e071456a438790fa2662071c039184101b64b28b17132e1f1c14e8a74803329141c380191395000608080e30002260c18a8b17132e01b44cd819d12520c6c4a982a708e21b5c0438993014a36943a486fd13290cde15380870ba211c46ad8637066e0f5c1cc876902ad0e6652b870885bb0b742964337854e021c1ef8eb3025a10c20cec1c70ac601cc7118aa080db2c5c4cb827712a60c6c494856315ae12c2000c0e302020c5458b8997033a254c18d8929038e396c550806d1c46264c27f834b00010676080819d048f01bc4c9419d81c6040423882770003266c071819d12ca040415d8315112602945e4874912ea1b8c1238000814b1c6c052419d82020c5458b8997033a24a418d895306fa08161d983de833b040407181c706fa2a82071cb1702020c544cb877901c6260c236819d1326081419b8953063624a435e87810efa0da43718e5d109a1a2a19bc101033a264c10280e30ef211b41e8419d81c61de4236877d0dde1bc44c88b1701c6260c4cb877908da040418a88930f020da40ce8665082625d407f89290636254c70b899b16822a346cd87831c6e167a0cec51b0a42030452c851681c72c5c080899701c6254c18d89290732039c4c9819d0dc6069421b878106d23a4c19b875b1602328221bc59b1c950676073877d0efe166c1b4876b03d610dc29840e3833a040436b899301c625d44c88315054e191458d82eb0576224c0878e751b260c7c4b28369103234e43bf86f10641067618a81010dae264c1538e171336209c4b2837d076622444e5819d02b9038e0808b17132e03fc494831b12a60a9c07189931c2e266c413896506fa0ecc1b0882995c62242413c991112634e43b8882397ee0d163228a8d0b3d04061a2893e81fb159c07e81bd0201146633782c70efd0d1658b8997063a24a418c8953062a0d14267c00312c9106640b899a85ab05b42aa42c9894e0b420d0c00312ca295428882c105920b542dc85190f86068478b89288343224c58b899714aa0bdc40082c9099e000c4b2851103421da40238d09154d0b56001896514aa)))) (q (q (ReplayFast.packedGroup 6 0x251a21bcb17126110c658b89a8815b15fc2c28195015910864a485a11281106e23f858487d708345f08a7d09a61caa1eac55101ca30e21c3c6350a910de615a87a4807f1b6c01f86d881b3036405f430b84960f146ec43078a361474066857c85b3126400041df85b2214a0aec1df1c6504ae095815c860318d45b4412d898204b217cce0f15350b2626084b30db90936012802705a507d658b896c83ab2c5c4db41d388f611d433341a185a22bd20cfcba705e905de32f88c080132c7c10881d500120f220a7c549041607d208bca35053a02a400283ea820f153468a41018e9e1e12036c23900a1002e00587d8806f19642b5401f85360f3200cc26f0f29000658b8997003224fc0368991112600044cc801f070604044c18037073e0ee41d980a51336254c2628295063231f40bd82f3132a08341078b3b0be214d41b68add0fd21324701899317d6166c6548aed01f100de00089990202007c036848107060c1c5138bfd0fa6298c083401f8002266400f8a4f1305007e00f8993006e104c0368991162e265c3228965003224fc4498a0d03de07b408a87c10f86136c26a851a822b104c08a8045063a34ec57f8604822b191450681ed03de2b94209845b08ae129c21e8439019216cc302851e806f01b44c88101130604544ca8975003e264c32289650002266400c893f006e266c626872917ee2bcc2838341106a1bec2208b2f007904560368991003224fc4b28297022a096c4cd401f84b600044cc8019127e259414b806d1322266c00f89750d5210844ca81158e3a19343aa869316561ca45fb8af30e863b8200fc965020200044cc844b003e26543518b0e820300041c3401f80da2644326899b1cc61c7458f86a518fa1ca45fb847313921d8c0ea843d1459000600c893f099e01b40008019127e2644449825b13363004579801f132637dc6c0859f05a217c45fc818f10821e644a9839f032e0abc31084f30ed23754494811d08a22eec53e401f84b6266c036899115e60d0c08b85f1003e254c15787691556265463e8b1f006709f42f2401f80da264412d899b022e17c40198983022a33545798019127e30044498247071605dc3cb839f0d46007c4ca804310560b4200fc01f0cae1be46218427085e0ad4080814f1da905de036871b0e3a265432b86f90d4604c636c8b930e8d045e019898300da096c08a8cd512ea266c4c88af3003224fc600800111262cac3ca835718ce265438d801f0cae1be454b86db0db2254c18082950716106c168411584b6266c03689910b3604c42f785f10066260c0008019127e224c600877d0f021b8c1ba859f132605dc4a98295048e0e2c196834d0ffa0b443fb8691094e12ac4ca8657175225d422d8df1036e045c08a82cf161607340f941778066260c036859b02621e041b485e7076631d43b48891154e067c43c413184b6266c1a1806d003224fc4c881310f3205561ab87f88263266c098814b875a1e62098c06d1322224c3eb877d0f022bcc1ab861b06ea0b241c5403380da264400c893f000216c43be878106ea096c01981310342254a098c001003224fc01981d281d303d4184401984b605dc1be8343049a00644a98131132a0aec036899113362fe45798247069a0be473a80e90e5e02944e58ae30fb903a6098899502ee05540a5830b15aa03a4155430b8eae1b6426b874885f326640368991130611b458981410f01091e1d58a7a8283098440d883f10aa0de4029816d02d2050437941778032254c036899112ca096c4cd8bf915e6091a0aac25b133609344cc801912a601b44c88bf915e6091c4b28131132a055432e865f0556020c4c1846d02ee1e02155c37d055220720aace6112c9052e1be8131132a02945ec87671396092c01f890502aa052c32e8b88848f09344cc806d1322224c69c824682ef01b44c88b1304c20aa44498e611556190c4c98ee51682167c1a6816d02d220fc0a0c5210826050200cc2eb02620064416899a803309344cc8019073e0ecc0bb8964803309344cc806d13222bcc3b488930032259469c8bf7048f09fc123424d826209344ca42818dda34c2098c25b13360aec0988877133201bc036899117f2010c3598893132604cc4ef8a690b6e0974158855504e6272212dc76504b62d24231425b8eca1cca098c9530262082c191806d04b62c7c52d899b0e3621645c3846284b704140778a81073e31f44cd413192a61da4098899b03f20e7c25889530262266c3b481f9073e0c8c1d08965049a26640bbc177048d09361c98bfc83f30c8c153830a82cb0a0412d401f8bb62664126865f02ca259400f81f882cb09341dc8164849b05941cf865f00da2644449899b0556093452789990f2e318c51a871b0be22d7436d81610dc61be43bf8993180e167a155c165073e266c4b282f913260e1c0bbc06d1322224c3cc85f10bde34e413f416580da264444981771326293c4cc816513362bcc155893f07aa25943b88bf71a72167a1eac24d0ecd05963b2816507aa1cb43d643d582ee264c527899913360aac472893e855701b44c88af3112636040018c0112ca167c2f88c6283f324fc1558b2c82ef197c00e82f912ca2f6461381770e0a040403381f917950be617c8387949e266217cc65f000624fc37c8aac84ff1dc42cf416582ca1c6c2f3872d04fd05965c5896502ca) (ReplayFast.packedGroup 6 0x13fc3b481e306ce05642fc831308be14e424280128a4f1b8c05d80c70aca1da470784ff00b6149c22b8475086e0c4c29c80390c6e152c6eb845a8a730a343a443139c1e13fc1d982af07420c4c1ed8d5b0a7218f20f1ce0f09fe078c144c2890e91078e1bf82510072078c31e83db0741159605d809b8766026a293c3b306460df41ef40bd93c61d3405280bc899f13ec2fd863c898305642fe85928323115c23d83170d4610dc4f180a51cb502ee05d819108ea1b8c5f344a987560d32134c5011679079635181bf150a16920c8c1a50d46064405d80c70dc60ae454285df1c1e298c3b081c51c39064605d8817018d02ee05d845b090206440f28b0d05b107960fa847b03aa0e943a0413b9c4613fc6974137862e10da08fc13b0b2502ee2b280c7023e02ec03281368177047c37185650176133c06381e504d200dc345856f0d1909a613486d30ce9079623d81e51e7210da0f2c10f0a5e234406085271aaa115c5b48295062e27b208fc54b018d02ee2b280c7099e1b8c08f867b03aa184c0f280bb00261a0439a87448177184c0f284c1002612a41f187ab0c5a02ea33dc7910cf61d8679c86a3027e012c2ef828d044d19ee3c8842f0d0219ec09f86a90bbe0a3c5f9411f818e1594217811f08ea388c22b87439c1e184600181f48acb031c3718564899f031c37184cf0acb223426444cf8d9e031a239cba90d46159434240c7818e096c0ea430d96c23b0c63a42418d461cb211ac6a30e9a177c3a2828f05120d8c1af81530eb62b8435440c78dc60904308848108b61d0c0638431048218443b0848108b608d45d18457093e11d4239847b055e0ecc1948769061a29e40ab85750216042438f8c850026123c0a9844708be2aa420144738dd61bb424c8a5505a231f45798bf907560e2a11ac1f5048218443b0848109e6116c24f8a190a12141c5958c7d0bde17c432683a708e6133c41c823507911d8626b84808e872c34384474198fa1202308c0c70862293c30881f508ea01bc39ec00308ad18460638431090213cc30886e30d46160415a872d02b61cce3ca8c7d0bce0e7c2c983610b8e383a396c65b16d518465ed849e8b031964213868485cf173c30842418902090417381f50322160424f829708ae01d407787b103a9160616c81d5052e115c71e80ee85cf0b9c23d829508ae031c5d1843085cf3c5c120c0c7086209040c8847b052a2e8c22b42638bd60fea120c0c7086201bc1738475018e10c424f848108ae0a5c0fa825b03aa09042c085a10b62116c1318e110b25160612082e708ae0a5c0fa825b03aa10dc3a980c70862127c240872d15da116c13185930bce1602131cd050a62109c0ad865b152d0906173845704b611d421b8753018e10c424f8481048233cc22d42418b36115c14b81f50526127c371872d0766171c2e58e0f1cf201a41af8263048200dc0ad472d83aa0a6c14c84750dda1d4c24c85eb0e5a074c2bf472d8be611d2173c0c708621b8c5f381f5052e115c19183930f1a166c17389ef08b518462e6806882bb02240ae8610818f198c26480c70dc62f9c0fa472584e61e5a063c66304b6132437180c7093e07542f587088e3f182424a80128e131e243c385cd1409153e5f0854e818f198c264848104b6075438486e30e3e13cc3238a070dc61e7406385cd0f0d1c7e14b8a1108ad1c662d98e708e13198c38484c88353117c0d480008e1f140c17a4709949e116a382c0c50af91b5e326871f1451094e35181fd0e8a233414482528d9f1ef43dd870f0d9d1b0e32e840287830f04360c3151b7e303235ec2bb063a14ac00189328c2f154c01c8c2100250a2e048828b01dd183601c8b0483ff1acc0ff40ad8ea602b22f0c505186902de03180b6807f05dc01f45738ae617822f1c5730c2d165e2b985e2892f15cc24b40018b2e00022c9c5930001056e0ad800082a30544000448f891e00022e3c5c70001172e2e580008b9f173c000414d829a00020a9c153000105660ac80008b9317240004489891200022e6c5cd0001182630680008bfb17f400045fb8bf600022fcc5f9000117162e280008b87170c00045c18b8200022dfc5bf0001124e2498000892b18240004485890a0002246c495000109362468000802b093400a41ff8cc607fa1cac319072912a651984a889df310c277460f8ef2183a2b4cdf70ad11ad62b987a08d570dc43d4433786620cda05bc26d016d1aa63518e1e81930094064414981c205222bec0290af915e601385788d3f00e4734469b87762db22eec65d0bb91a5e1918eae8ccf015c1ef46658eb62c0232ac6a9179d194e1988e6e8bb72a9424c45d984be24222deca830e3114ae29581f48b333b24236458f9d1210c22c2cead08b5159e34b81d488bf163c00043ff8b320002187c105160a3a2c01c821718560c3c143828f0eb603841ff86e0883f107c216856711a22a42197c54909b2117c224430f8ed20414197830e8b032cac24045758cb2196c084457181c20424189456b92ba38243be40d98c6a0362279cb1719b9135e58b87ce89ab2c5c34f44d3962e1a6a0c8cb170321133e58b8654897f2c5c25f44cd962e3882264cb171b65130658b88c489632c5c739449f962e268224ccb171145120658b89ae88f72c5c4ad4475962e26d2236cb1712f9118e58b857088b72c5c4c54457962e)) (q (ReplayFast.packedGroup 6 0x1df43bf8df71626166c2db858502de1014204818115aa1354534825d0af20bd400287d11a450606072853082df19b4339864b04ba15e202bc10d0b1e228412d856702de0c5409b810d0092133402b840518d505be18a813707be12ec1cf8ad518fa1352024c0490d5e2ef4135822c826f0594606813708ad04e614a8c4a821b1be4086816502de0c6412d8b42821b04340b781650632096c4a58315181a0e7c1d28939152207041c083e0821b05940b7831903b9006e2ad8049021a061c09c80130036060474341dd84b61e5c4a5416f82de059418a8457062e1c2c5488475086e07740e086e315f107760528610830f040c086417f837a2edc081826d116206ba0b7c6e302ca0c54351870b15221c3437c825b02fe061c22b849f062e05bc21b418782ca0c54606831902de25020bfc56709aa05840b2817f06320c6c4a4887f0d62010c3bf835d164a2fe412c845882ff0c5422b8317086e070463e839f074a0f7470781f482cb05fc1af861903ba061c0b286a304fa1c6c3a38b930e3a1b7c26a427d88f60d7c15b8165181a0c5413e8bb306cd09f63cb847b181a06f40ee859906be0adc4ae8937063a09f40098271000630043f185f10f2909f60c381dd0b3211ec1af82b712ba24dc18e8ba5000630043ca819b0fc609f458f869509aa190c39784930db10d9e1ee83690c32257449b80030f0225342cd8e091c1e10bc635418786be11ec15b8165181a1b8c30c895d030e15aa1afc47b056e25740b28937181a0c544aa8f350a2a383c1af42b78f220594351847b126e303418a870b0e8a1c2438d8ba512aa0adc0e383551e690b860c2821f892617ec22f41b786fe0e04366416582ca05fe12d895e82cb0b8423d8937063a303418a821f1e6a25541b3817f12ba0b1c0de81c1036e2b340b28132858f17ac2d0818c836f163c23d81dd0b32303418a821f1e6a255449b836702fe2574163831d180237dc4418d8105a21fd40db8cdb07820e4c59d42c7926e1b8c56a877f09aa0b1c534416588f6303418a821f1e6a25541b3817f12ba16842c78df7110624dc6c08c0105622084001871b159a1e5c3ca84d5185e066c0b283ae8783163c23d81dd0b32303418a821f1e6a255449b836702fe2574001894d063a30046fb88831b020b443fa81b719b60e4c59584d5153609141258069077f1c7c1cbc24d08bd0e4e44185f10b3d0d9e23d8c0d062a087c79a89550b360b840d8862309da0f7c23d8c0d0382166c1cf8367150628821b3c95d16f21e5a170c31507ce087e23d858f126e30341b4821f12aa0adc0e382e10ace0d544ae8b81038e2cec2f388b486ab28141cb83831506327427f879b0f46285421a42e1981a071c1e08607108e13ec1e1863c843f087c1c1894d03ba1664170895f05b2293c641858485c311ec0ee8599110624dc5798bf70e520d343e08115149e254210fc95d06d224dc4ef84d500061e043bf894d0b3616843718e0f049a00040ac8355159a1b7200dc21f0035077623d8c0d00920c5435780a1045a07741708393152207041b389e907c10d9e23d8c0d05c20c541c98a9103820d9a1c9c655012a1abc0508049045a07743a384fd00d227a40e083dd06cf060473242e188f6303418a86af0142012411681dd1bfe0b8204ac0a10d5e02521afc00312990b8605080490d5e08b40ee89e907bd0a263888a83140a12ea103c153000107e62cd8dbd0b85078e2ff87690d9e152c6ca852919962a4c4fa8c1a81db056c2c940c78e2e1492031c06700c6165a01bc449152600dc29782071be902ee05d80c703f203b422d81e30ba613241448e2f06be1b3c2ea85d10da21da42a5854505c23554689435f818e03b422d80bb03f21b8c27d874909ce0b863b484d0851303b422d80c703c6174c26480bb0baa1744368845708ea0ecc30841e3818e03b422d86e3111a031c076845b03f2366405d84c90ed2152c2a08637199613ec22440ed83f2031c05d86e301da0a243c7847505c218f423884fb08ae3acc1f08315065610dc0f188f903e90b8607686e3018e0a243c784c9017607140e381e303ea0d7c1df83bb1d660f642ef84fb0e92138c11e8457054e0b8433f86d086bf0d7c058845686bf1e3c11e4289818e166c14485c306be071c21b8b5b10fa115a1afc0c70512170c28280bb01da12041f18b1d0766115c63f81f48513132407680c701761b8c13b86a30e9a177c3198802847b000c23a41858b82171403440ed83f2031c05d86e301da32740c284c883b31cf40fa4185830a2c1419486a30572145402587c900d103b607681f9018e02ec3718277160a0ca415c81d881db1a8c05d876903f2031c37184c908620e4c502843508ae13fc0df81c707ae0f6c31b843701da154c067846d0096055c7128dff0a0a088c1b3890c83f3031c05d86e303f2132411e878f0c4e18943dc84e91d660f8a11eca050bae1e1a0fcc0c71466031c23a835f01760eec71786e303f20a2429c41f9817611d41af8769018e17e41dd8e2f086e1b8c0fc8457047a166c2428b5b08b512163138769077636ec471803713ea15c21afc039018d0a262388625047b115c30881e3818e02ec37182af0766149c0f184c11c4e0d7c0a9828900d208f435b801309d20d9e271845e85130ecc15781e306be130427f8289002617ec189c48508bd078e1d982af1c1e) (q (ReplayFast.packedGroup 6 0x14f64b4896315ca258229cc9510a4f255c49b8921129e033c6af452588be164c6808e7c89ef340422f44e9930a044c2198a48828f1da4194803907761a6c4448173028e1d6c29e8c46874f066c1d3854689c71b8c3358b310f1d135e3a882950cda325449e418b8bda062c30e40f98fce0e2c07c87be883711ec14a84d683b708340ed428b8916285c145440b9a32102c3aa410181920404167414396f611b201ac5050a36103428e8a1707ce1d5414e80350fe220ec0a1841a87db1c6438243578b3a01062f585051b36010428d857f06ae358c1f6870289ab0da427844bb8c8a2bcc6c5875509be0e2a01ac7531a8600d2020c5af00810b164c288fd17490a2e25d82d70c8e362c162414f829e0a2c38f42c589b61d5414d857d0a3e0b1464942ef8a6a0bba0a7c769012204140a744bb961212ea013c029004a009c6f1887e89a3176c43f44bf853615f431c867083a71c7428287551b160b5c24584bf05362c7c0e9880b1b1227ea25fc48b07ce12ee16b82b0891714142d48738890b1b8c541866f0cda058416f44838b8617e413643c5855e33b41e2860c8067066c01944598bf2150221acd0f0211075e0eb8210882b1d5431c8a0c87eb17f400943e78a0a105469e43db8ea20a5414f888b04110f660cd8546803f0a6400f41a1834218821ebc65d09161b621e1c24d000200fe01f815915990e363b2854b0c020e321e0c5f91a56117a0e8c1d10af10ebe0008c970b250e4e1cc8068871b2e0c48e8b9e86ff071c2b1807286cf1ed428f435f8a0a34ea1aac08b0e7508ce38e86b30176193424c833d06aa170c2e9845b0a0a0e3411981f486ab28cc21886b30176193433684051aee13321a4c349140a3ce21a4c1c70bae1db2188cc7518120c445b0426d8f0e1e2c136845f0b2627e4458427d8926117a128c01d011a120c12841bd834a2c4c24f41918b82061471186ff027a0f9a0b2c223044a1abc0254137855a386404140578eb6197c32e8676807f054c18c8b5d02b500c612d827d007e115c02b8137062a0644018847502ca3cd40de874909fe1d0a0f0c24f06da2e343f480f8837b155c72d8f35159a1cbc1fa8603076e04a42a18d2f1cbe1b4c39b873f0449059601f8315026e015c13e8191006211d42b384570932059424f81bd03c21a8c2c78af31bee30041238bf9071636041684319891a197436c431794fe2f8421d843d0746027c24689bf0d850bb623a84990be617ac6fb8af3073a2fe41ab804c856f1bc40f7866e83c307843a340b98d4602e20dec031093e11d438d8acd0e5e000c0de810303ea029415b81af02b217ac25f42b78bce12fa0f0c03108ea115c5c98acf00ca019c27b8611014a07843058acc83c31b745c482850cae07841124191807e115c0c881f5000600fc09b8475056e071c79c83551cb50ade01f81f5007e127c23a84d50ace059402b87090bd62ec20c8c03f062a064459484748323159c01f80bb09aa115c02b82b708621a8c1768191093d0bb615b843117c62cac2f3877d0b3616c40ee845a856f193428c427d80ae061c09b401b8d5e195420f80690382006a135c5b30b5e0dec190881e84cb2f840ec864f079907665f086950d26083c2c5411f83b211d206ec37f048a233206bc2b51da902e62c0872d01ba035a01fc1650632096c4a5803f09aa2d0c1328a5a807f059418c825b129600fc1b48315026e3cd44a08057021e1acc05c858f0d46195c08f8949058e2bcc5fc8247045a16142c08c430e5a037421786a90b96346a116c34110ba0d342d88b1304c205043798d39085637c205cc6b302ca0c6412d894b007e0da418a81371e6a250443f80570172161408f894900be16c45898b4115e62fe4378834d056207ee1b981408173059418c825b129600fc1b48315026e3cd44a0887f00ae043c5278949058e017c5a08af317f20d3411680b90e3607ea132c2ed0f2d08b63be8a0b0b6e097422c40b9928221fc087877b0de202e415885e702c20dcc2a8893916ba04343ab865d0d1d043636c8da3049a01a201fc22d04d6163c01f810d02ca0c6443f825b12961c9c527894904f609944a0427b8efe1e045fc86f10b6e167a132c10d026e154401f81650632096c4a586b10d5e09ac38d8057062a071c3a48f3500e613ec42d806904ca1b746948c6b0b7e125c32e88e884d71a8c116c057007e1c6c3a241dd8b021cb4076403f807e059418c825b12961e5c1cf86c0807f04340b2831904b6252c02b8941139224e401f894907061e345d285c8807f059418c825b129625044e4893910fe015c09b810f0ef21dfc3c087970f2a2fe4256859b084216dc1d585e70bde0d3422c86910de2164c26a858f02b22b3432b803e832b2e943844187812a00f2086c58502ca0c6402b8137062a043479a8941023e367c4a4411f9e6a250412d894b16521c243d38938821b059418c825b129604344a08187129228141c18939074a1e642f385eb0b9a047c5d641878b0a059418c810d1b3e25020c0c7951b8e186a086c58502ca0c6443f825b129604dc36081c7073e0d544a4877f1a061e042cd84ad0b76133c052845d12721e645d6834919f61e5c51a819504f6013202bc13702ca0c54371828900ae0c644a4810d12821dd479a410d80ae059418c825b129604dc144894910fe04342c7831500921664371810f058e) (ReplayFast.packedGroup 6 0x1d5420382990536007c1d182f506ea00543bf40458076033400889ab1136011408782db03a1011600889ab14aa226c49680cf194601142cd81850efa04cc29082550d661f32022c5f9193500ee066803b008a191451b81cf14aa00146c58d7d0ab200c418e8605034a0c3c492404580221864453897f1582191450681ed03de10543a9860509b6014c3e0883f0872131c0b88dc3008900ee066819501f200ec11186451156000c6c58ee51b0229544b882b109b61d5414a83c512bd088e01d8d8b146e360452a864500be2d0454682f70b3e2024742821114fa10ec23740f9802226e40088645114e00ec0878d8b151a088c3aa85050a12137c2fc8d2d12ba3a1407c422380220a5c14a896f1e2e25720e9cd8b039d00ee18a803a832b03340ca80310896074c00888a7126625740678645052a1d541ac8d8b1b56141c72184db03de0f343e080470e020bd416f888b0a4106560088223032a074c15c86e30c8a14620e9ca3703a506560088195126509b62a982338a02326c32084c30071065618e86450ed20bac2a9844b151a08cc0ca826b80220c746c58645019e229c3aa851f053610341e78805105e35ec53e81b503ad08ce0088257136210ec1458458844726e44558935063a074e6c58645039f360452a8ee50562136c25f8754819b00444a4887f1296073c066810f02c7155c16d85f9038e3ce45c2863a819b004449d886d1292398c4a184131b52283412f816310fe247c0e98031126e08143a989fd0b3e16ec0668c9e840b2cd43aa8daf07b5074e49d84131b521b8c0f580978652046c0b28acd042e025c3a441cf839e252a0e8c5f9157d073e008894902c606ee15c8bc90dc62b5438d8acd0376099a0cac50508b204e42218434830f19c46d4825f03a1058e008894312922d0402f886d10fe0694358813314161dfc3cb87950d2616ec12e84e0828f134416d41398bf21512076c45f091a03b208ac381071903ae0528013037e0f8203ec32b0075016e2f787230f2900f608a84df0f85004612d887700221c2c35183390e9a016c03e8147007901f63858acf0972356202dc6a306721c2c19f813e8023293c02d825b00220a240a3807d134a26b44c0898f19061c2203ec011051204e402d846100fa06544c2407d80b60044144813908c201f478b8709174a03aa03ec4610e122e9403e41478126061a09cc01100b6096c0a38163027226944d681c99302320c4c7413980b600440b186b306760a2412d8139130a044c2f58ba50f321c6c1cf843302e60f7c1eb8a0482c70a24384413982723c5c1ab80eb933a03ac625413986ae01f64ce894102722552008c05b04b61de403e814718b600f43718a8302c200444d989a503aa22ac4a589ad131e24d418e80cf0b1a058c6d482d7059a144c626826a8023096c02d807d028e00f438986af150e281400882e70f1500f63578a87140a00f42ef878f18ca0a3c709401180fa051c3578a87140a016c12d82c518b6016c28281c9065200441ef839f149203ac3aa41c98a0a316c3aa8d8f08ba2f9c0b185231281058e14d8484828f1abc5438a0517f901f612d807d03aa252c4d6898f13aa24d469d8bc3063a033c32285090b36058a03ec05b08c6096c0a381d3039201f40898989086631f20e4c769065200445c3871f0a8a1504680845f07fe173c58a407d98b6016c51b807d128224ec49b86b11b562fe40ec407d806228dc02d8205133a255c4d3892d1b1e31640e4807d13fa2c944e481ce840b316c38486e3090a36ac29341d3828e016c12d81d3058907e662d843108da116c05d8ae4828f1bec38486fb00b6096c0a383290e0e28140e989850bd62e943cc871b073e0f5c0b941d383a62504291894283a714142b7852312ee27c4712414789d214140a387551b1e0f8c4a08c831275051e43686450add016e1a48a4f067a096c2b0805b18b6051c4a589ad131e275449a835f1a760c7406785c30a12058e24286290f1d051e13b81d480b7016c0a381630b8609b20b1c05b028e0ca43b4833d0ac208cc62d804b02c624f408989871312158c4b182970d4a2c7c21d820b0a82088c31881eb0ce2138c5054163868e0ca40fc833d0466074c0b1852b052e0a94151894310fe24ec5bd86e70dd21414352843d07460ac42d48b3483f30e0c10241d38a0a0ca462d8a3703a6269c4a18b1f189a082c1d0896883a7141419e834b03f2141462681d286970d9c4bd41f99276283458f81eb041605920b1c5651289016e19e856118b6120c51b81630a0a016c3aa86e31b1e135c29c416380621e44089898908662544493896308ba31bc1798a770831016e28287551b1e117402d859b03f2146c2098162867f0d2c2ef874d051e13fc502833e846708cc240435f9296263c4ea835f1269046e0df83bd07c903d60678aed0b5e16cc28f81c903de0b7c01080f502350f8e20e8955191224821c6c0a507c50d9e209836685b3050c22d427788ae0b642b08277071a106c240401186520e0c1d9801110e115be4ce898718c224b22b5cf1712cd127618e8d4c839f09740678c890ef209ac5768ca9194a14843a78507069a0db41a0881b10aa0f3441e837b039e127402986f70d89159e1b685030a8d159618e892e8ac7249c18e893c83c30a7432287290eaa36ac28381e08ab707b45af41598e3e09f42c981590025))))) (q (q (q (ReplayFast.packedGroup 6 0x1142f9859f0312063c2fa8e85159a1e641cf819701e6084c0b4c7490d6e13fc12582f881e7152c72d8923129a046419481bd018205cc1fc852e808b08743228a8d037624e40f7891f04260114110859e808b084c2a581610b5a1e041b4816d02d2011408c80f30a8a150c3ab8d010b2a119a110c1890bea2b343cc86b7075a0c2c49b421d842e00ae1b9802a842f1dc43228a8d00be167c235802e8427152c56a85d5038a0e04022863a83f7156c28141f994322fd438740f98a961da4157869b01f107be79c837f1c1d074e05681a5002a152c3be859b1139073e2df85f909ee04d20dec54b0ed2150401c84c316c901fe0088645114e0d041b6885d003e1d54701850303da01fc505416b8a020ae438a8174826b152c2df85f908b212bc6cc87690a4902b60088949002a004430c864513722d0409a80110a96072c4bf816b00221acc3228a8d168202b4505867117e21b8c25581bd03123a142fa81d30a7e25743cc8221043a1da41d483a112dd06f600888a706820db442e801f037902b600886b30c8a229c0f581ed03a60cb41b681cf0fe6140c029841111161d5462680ad094219b20e9c0111d0a17d44ae8799061e0ca404b839f03a31bf40be41cf802207bc0f68645114e0d041b6885d0a061bd43aa87d5003d072e1368e1b057106f670186f48367157c1194135802226e454688a71a1a095c3ca87970876179c0cd836d0d8e151c2a0876912ba0a545f0813482d716fc1e0410184da36ec2e886ff020204f42d28acc820314043a440f98072150207ac3a509461e62066c48d0dc1032600889ab0efe0dd43be85b70b6a226c02d801904de0d4468840a183662f8a04ac3790025011677e8038807f071408a402784960562011c505081500560118015004e127c22d8031062a115c022803f0093004411e4045802211d42d88132804f004400a8023093e116c013846d08ea16c422b843116f62cd428380c90089009e011845b002a00442258475093e16c422b86af004e11ec0668437012a0124050833b045224643a3821313d237fc2768c0507b90336218849f019e03d4022c01108ea127c2d8878106ea2954218816b03a1009e0138456808320a47134027802211d424f83290b621e04013836f007f07d454b83b30cba05ca013c011037a11d2011c0cd0022008c01880271356250c18e892d00063c5c4b44027802a008c01880450202009c18e8a55000628dc01e85b103f2236430289611e2e249201ec56b1255009e0118015008a00c408080110c8a25fc18e89331346229c6588f1703da0af44b7803d0ea9008e0088015008a008c44d89ab1cce26744a18979198a25a452a81330f021df4359825b06d20dd4371863f135a103c6f88d9b194a0104290803f019e389c215839512ad008e12d8011002a011408080f90826009c01189b9134619145a084150ea6181425d85b31b350406008825b129221fc4a0894b127616c458984131b361bc43c08521194a05b42cf40458022040402241398006258a080c101006204e44a1831d012624b209cc25b002a04040188139063a072c0e780931269073e0808015006204e418e81d30b6207e4049887b0c8a366c52a81cf0eaa07b428b8d8116822bcc25b41f98b620afc22741d3812624aa0e5c011012624ca080c0cd0022005409c8101113626ac733899d198a25a452a878102661df41b483750d66096c371863f094e26b42558df100b2366c6528521007e033c713842b048e255a080c0150272112c07cc25b0202008e6c080f91482008c0e940f98ea21d4c07c41018022229c4dc89a30c8a362c5a0810109761d5470185f1031e366c26d84a50b660ac2080c0111372268c5798753052e0a544b7895d1e2e09ac49940238e9e192c3248023020104e6008894912822c4c00889490b62096c4a58ca50f02250c37886e51b3621fc5a0859f069a07ea071c1c71caa183203ecbc90652046c0b28769042e038c486401580220054218864508b6115c03e846d099a04e40e5831500621d54282876903f2046c6878acd04461bfc37e82e11d6605f2111c7690bf21d2418c8109065d072e008864508ea12640e585090a0e088c50681ed079a09540f781d10b720bd212ac5bb0a41088e00884750396141c5bd80c98de21bbc6c580c88397191420a41398c8a116c3a9841480fb005422d8457086201f418a803103962eac28285530ed2090c22c81390886111408480130776341a0e5c011057a0a6c14c864508b611d433881cb0afa1bc42ac41cb8022295423a40498676012203ec01508b610c403e81ca83a314242be85208397004422b84751b02004423a845714aa0044322847509322eac28485071dca0bd46c583cc80fb004422b843108ea360403e416386ea1dfa03ec43108ae004414a847b05360a643a9847500fa10dc067851f14aa15f207ccd8b0eaa360452a84be802b005406640ed820a222430640cd8022011649e898d0006044c4b1403b80aa0ac442183a309ea102421e8454802b096c00880cd0076226c4d589ad008a00540b1892c802b00444d58979000625a452a889b0c32033c2f085f901f203b457680150b36316c2c9819582a62b5401f40ed8022033c18e89ab11361d4c7218b4b06ea0ac426d81cb039a2c7c4d3863f0efa166c07640f98b72103c5e14015863a29545048aed1a76) (ReplayFast.packedGroup 6 0x19f20edc0111581075e0088e9083a70044715417d802205f20e8c0111961073e00884c8839700442c341bd802234320d0c0111d75064e0088590831f004472f4189802236420bdc011114d05de00889b082db00444ae4169802211d208fc011129104460088932820300444c640f38022268a06bc01113710356008897e819300444d540a3802225ba03fc01103aa127c23a807f017612042798be30c8a2bbc2cd8b2b0bce3b4c22f407f88ae028c01d801108ea127c2d081d50f020da4176847b00830ecc78b8040807700ec0ca80a5092a01fa051c011023d01de37883d0802f00444d58be31339002e12d801100ee002c4d589ad002e25cc62d89a7034a00863ca877d0aee1afa00bc01100ee008400589ab135a250c44d8015000617cc4b48d63020225e406485f50142255c6c782471a320e2c1b687fd01aa14343aa861f1a2216ac00b877d0146176416740d5849e09943c982f28143084c2a58243159a05dc05040c984261e543cc871b073e05a2050c54b04860c2c34f40778042016600a80458b7e152c09a85f90c7618dc2578d99038a13ec54984491bea14ca01dc1b3032a383c6198361048a0ad4034848d0b960002010c00b00422672016c5eb01410086008800b135626b44a1889b180200845f1839d17b618fc25380588043004400589ad13562bcc4a1800312d2005444d80450366065401d8e0f0b12255c6c7802d048e0184321864f0ca20e2c1e7809f02da0082022c011135626b44b989a7034a1e542f880c8807706cc0ca8e78805b004400589ab1286005428889571b1e00b41ba877f04be21ba016c01113561d54579824700c20cb4663838b0ffa1f846008d110b6a1df425381f3152a029c06a850f07e6186c6f881110d25007e14a864505ea0bdc281881103da076a005c25b005a0054005804501e626946fb8c01000625c4322809d146e007c03b80ab12be0ecc3b482af00762b7c4d9820b0e422202055cbfb041e0c9a03bc0110c8a1d5404e8c011bee015441e82f710c6209440882f504ea0ac4001851100ee305c4d98c110cde2f8c1f7841703da1b5c72340778c8a1d544b886b30076257c03b839f014a0bcc0bd84c5041a02ac3958bd1079901de03b83b105e605ec10680ab0a060f340ca81b307d2035a03bc6b3143619140c48077159a1cac5c5869317c20fcc220850307460c5c04f8ad5091a172c103403b87661da4553810b159a00ea00fc29512be0ecc51b82f5003e0fa40f440f38006191404e8a37005a0054288805f151a2d040798c01068a0bd402a8321056217c40c78bf9100e286c41e87950f322cac38d839f032606840de81cf198e072c10881a514fa36a41f9844d0881073e28585a108fe160a0e5c799073e14446638195036608447078a7d06c20fcc3ad80210fb506f64b5894d065205cc1f4847f037a16842c141bd8022074418c41a1802a00b451b8645013a017c5468b4101e630041a285f1031e2fe417a88070eaa007c0eb8a7d087a06820d9c5c70dfa0f0a079c0030c8a0274288857b12ce267c0798bef068a06247428acd12aa0ecc01dc329061605cc01d801281e7000c4b38645013a0a544aa80f306ee17cc3c081950b360acc0ac40f3852a25543b4800312ce0ecc02f834505ea062400f8acd07d22e2c0848aa6808b002c322802d013a28dc00a8511129625045468b4101e61d4c0228d390b6e24e4099878106d204740ca8e270b1224dc030838b065a1ff466381f10ce20fbc287809f07f605b624685e707fd04762f587d681e700b44a0894b146e191400587550526011469c85b7127204cc3c08369050602b60ca836109e2029438f807f89260ffa022c9411296191404e83450be22fdc3ca89391686004402f8941068a15545fc8781126e166c2108159032a0aca010c79518c61c6c04f848d0dc20ffc125871e8017004401680150a2225244d189b90c8a2a345a080ad0ea6380c0798343004201144ae8061065a0d0403d8cc7107a204411b807f0d6606540058da907de143c05380ab059a05ec1b4839f0b120d8c04f824b091a014e38f83fe801700443228a8d16821d4c030834110ba0cb4663881f0fca380c45386f500a6222c253837b059a029c229800b07e637c430d8a7f022304443c9817a80ff00444dc89b11a1a095c1f983c8808b0044022402180221d4c7018b410c8a2a344d18bdb0bd6292403f818f17f2065c4ae83291e2e1da41d08933041604742d184a50c4229f4228802081e7004405687531c062d043228a8d134625bc5fb832d00f61fcc40880f312ba16440978c5f18fa292408cc20d00d903ce0088645151a2d044d18bf700f6204419680ad0ea6380c28882eb00121acc03f8cc70fbe08e421d83f316c2143c49980a7015e02ac6b48119069e0da40d8839f112101fe285807e80130044546836d100e0d0441e89b11a1a2f6c00440ad80221914626875512de0a544ae804586520ecc3b4817314f20e8452e820b02162204009871b1a1a00ee2ee8405114226fa016c25b002a074c01685bf0366073a016c0451296074c056801511561914001897103de152c0e5821313022c6c01682b7007500b649a8bf5005a0a540f5809712bd00ee322861905ea03cc6be87550536007c01d8409087a11dc1fb40f38ea607ea022c1d3015a00540dd8a37039e191404e8a8d043a)) (q (ReplayFast.packedGroup 6 0x9c04a899f1976225c079894118d21e5c0cd8a55011e20ac19082b10fee06e401e8955052a091c50c84e109b6083434e403d86861da478b8aa7007a27c464540958226009c44b80f31282002c32b86f90086255414a82471d0a02542d38505028e358c6548308812b06542fb839f012a1cc438f81590142006a04ac195184e1b6c36c810d0632092c24983810129010e37c80dd0cae0ecc114804103d229c41288e0e804f002c3518663008605ec579802702ee19345958bdb18fa17c41cf80a7013e05b2053c769154e08a402081e90aea383c2478447084a100a013c6b30cae1be41ab8195004e179c00d859301430ffc2598e0e804f1e540c0871b0b36009c36d4043868600b458985b114a21b8c6cd8781194a06041b485e7003601040218945126e193463e809f85de2c7a021cb130b621e041308ca51b36294452a82c30142193438e8c7d1432027c02185e50a0e20dc13c83c8814329442d8863f12b212ac6f882470a42033c215401b832a0ffc2468493056a304a00cc019128203cc00189668033001c00d801910fe24f408f8939128a16c458983fb05021bac2f78d39008f11ac63e40198032000c0bb81bd0c9a2fdc39489c9001100660d080a3110e25ac6cd809f003217bc019401b80161a8c00386630d66195c37c801b10fe24f408f89390b622c4c0168d9b1a721e04579872906d20dc403d832d0c7e20443f984ab1be2029c28d81b10ea614244488145073e3acc1a7822f14e1006e00586f90cae1acc351866300360a5c001810106ae2bcc5fb872900f60cb41b688010fe61fac3e280b90ed2011c098872f0e622b3438f810b08021522023c44b008e028205cc16d0326317c4e48bb900a1028614b82eb012604446e1849d16960dac07d800503e5006e00586f90cae1acc35189630342310c343872d06ae101410185211afe033c74f8493049a248c19d801a800f001c005845703aa02e424f849902d203e423d80a1013e1202021cc010086055a04fcc01013d02e602481f4813f20ac02182330561020652485eb0b420552003c0071282047c4a5800b0d46020449b809f127600b4579824717f201ec1a0832d102220f43f980a7068600ec4a286b10c9a2c7c3528043087a11f41e486bf0dda3622053c937023e24e422e8c71074a04bc62f86b319f6046204fc9371296002c078854d1272057c07a40819282047c43f800b0d461da407c89391a722bcc5fb872907160204035c06b12890206140804305a101363b486a3085a03f42a681a3020e052404084451d65001e02680f301ae05ec00586a3013e05b414a80b9074a064c1d683ab01e203540508177037a193402d8ba50d2a1d540ec807b0682001c0538811107a0f2416682591b1102e605c842d18fa1e5c0bb871b0cae1be409840b9988631f40bb409f81e61a8c194876901f2028c04f8427085a07a4186804b073e3acc2f4822b1492125434183050a920cbc5cb409f85d61a8c62181770c9a2fdc3948008809b08e400580df02c61a8c050804d085e109c04f85db01ca26944d9898112be300414a8b250dae054c05c8a91159d054e5f185a103161dca072c5db085e058c351815b0dc62a443be877f06ea02e401680e50b5624ac4cf8955000a0a840fc40b982a602e20adc6a3159d03960168cbb18d2267c4bb89550bea19340ec40b98b960eba04fc33b0aa2027c3518a910d521cb4180409f81ca070468d8ed10171013600580df02c608e405086a30bb6027c4d289b31302257c6008295164a1b5c02181dd0eb6196432d84ef03d6080c33c886f02b60dd42d0818b0099077634286890dc62a440f58be30b96347454a409f8472002c351804f01be176c0b180a1047a190c3ad86590cb613bc04f81eb040619e40ad802d197631a44bb89550bea07620adc15b03ba172c2e3806883bb14c40ee80c10e3e1354169423d80161a1434486e303d61df42cd85310182341454a82cf12aa2564149802d0e3a1cca027c551009e23442ae42398016037c0b180f18ff6107c351854d1a8233540d1810702be19645488d5518360b042a2835500d202942e380f10bc5058e00180a115ce221c4b38971129a25ac76c879515e62fbc02185f1046e055e41582b081bf002c07c80de82931a8c29788d1152235545d7868481f30abc1d983290d461da478b817314f2055c555858118062a441c0889115c60d8a06fc2eb0d46000c4b3897115e600cc4b586570df2310c3968581085e2a2435480df02922b34098403398fa2cac0198b1e8143195c37c84728017096c005407f81f20ecc114844703d1007e046872f0d6d002e00f8015001601fc218851108ae126430c81690af6120200fc00b03aa08e400a807f0016115c0228431009207d40b48163014211ec3be86b302d212642d585ad003d08e600a807f001605a421880450dde1bc422b8239047a028423d83430d6610c40b484990be6007e12382950c8a007a11ec4b102d108e6218864502d21bbc37886b3093216b400181f5014211ec14a8247003f007c3aa407f84b601fa11bc273110a0d32119cbf904de1e543cb85ef095108a61578769154e1a6c659407f8016018e218807f002900460088062844700442b942218022165a109c0110d7908460088420841f004435a420780221b1a0ffc01103fd060e008818283f7004467a41ed8022) (q (ReplayFast.packedGroup 6 0x3acc0f4401b8042001c0188315020a006400d894b023e2504351802d0049006e00380311e2e041400c801b021e008418a8025006e03cc44b82db130900de01b80d702022e9438e8356806f001c01882eb000602044b8402581321a8c08287690e3e15240128eb309ce111c26c80e10e8e2a440a880d8804b024c3b481050e3e152468086a303d23154223845f00261004068817e80430084012887f1296047c4a0821104c500960038015003600360188769062a0c7449a8213055e00341d98229074207a41058b1f125e1974566849117120e040204021802a001c01882eb004221fc4a58943023e21b44a0809d15e6008c49c803300762512011cd391045008600a801b000e0c7449681110c8a1464109803b0349006e00380310ed20c540828c751e2e0c445b084e51d6633ac07083d500321c7c0098223031e2eda00cc889006100462d08984801f110c178400784b6001a006c3c7001d002e6518168800f00644a580d7001a006c003800b076e008c012898f1bae24d2005c0190016001c00d800d0022252c06b8021131e169c2828aed007a24d200cc00d0036006408f887f0686001c0058011127600dc1db8023004a010a01bc11f0016001c008893b10fe0d0c01b803f008724f448f85051a062c9c6858daf0a75006600680070016079400c40258c0606fc2ab81031a5e18ec0d784ff02f20882011c1bf0a9601cc2d240198032003400d80070016009401081010a0a00f402586a3004605dc50c8b1f052a082c0b683290455009600c800d003600dc012403f8aae071c3d98a6306b60da431540258226169c282851d004a1eba01bc007001600862a581b70d4607bc0278ab9199614b405282b511710066003800b001a006c008c0430aa61b3c28a8bc90442071426e803e801b01e4006801b000e002c331801110fe047c49c8019127a169c013893b1a161df4029878106e20dcc31f4019837e002c301854b048601cc31d8c710baa0252008c00d000e06fc045801b0016198c00c82970042000c0bd81010a0a009c06a8a070c861944326860302ee122c37c80370222155c081863b0a8600446808071089100de0678d3b16960b34207825d0e95009e0df8501004d00860df80890c32000c103860300e618ec2ea8a910d461aa432b85de8033028c0108018804f180c11d4021814606fc045800b0d9e180c2a5863b0b3617546dd878115220da479c8ac7006e150a006c01b000e002c0068021013e035c013811e809f152c6dd85d51522008c3a6874513c6177c0278633121a0a3c02588e3044d009e05182970b3602840138505140e2bb428e8651022203040548b6302d9028605185d51b762a4405083690d46008c12940a18a960a5c1668389018207ac35180a0813f00342cd800b013e21fc4a589390efa014c3718945159a04fa027cdbb009e07f42c0874d13c618d43128a930a85027e006801b000e166c5bf809e814317544e8852f15221d5c3a689e30c4a394204fc59b001600642e885d51b761e04548836904a6025632b86a88043001c005801b0042047c05186cf0202141414b86a1004628640bb4021800e00342cd802080a71df43c083730e52034a010cb750571003604a801b000e002c331800d10fe252c08f893912761ca4010893d1a162c9c681837106e6034c31f40218a9614a46658ab9152610bc24b809f18e21da40f18540801b014c04a801b000e002c01080a3052e00340808a070c9a05dc3518022801b0a5c2a58d950a52332c55c80c1085e125c04f8177001a012c1678b1f0d46329a010c007003600840018019910e00644b140218016152c6ca852919962ae4060842f0026125c138809f1ae217cc010409f8026195c37c8e7e8043221c76c896b0c9a034c010405380a6035a04ac0070016010e2a98d45038a2a44134403d8a2a383c79c401b807a001c005801b0a2a1a8c0218e0f0b8a2a4405e401b8bf2195c37c8195003639e42e08592807b00f403cc0d700a6252a022c6a30236008a01ec0070c32002c03c8095007a24e449d86b1128a1934349843f013d00f6005800700f2011401e8101014606f40bb864d052e1a5410580950bf21a8c05081c70aae0cec31d8de7030902860258111169a089a04fc795074e1e5a01ec00b000e025403c8045000e002c04f86e31522071401e409f80161a8c00387450bbe0a3c1468e5b009608ac113832903d6009c001845d1696248a04ac5f9193609a42e28a90811f1da42fc821f08be34042468549021608fc0844079808a002c00386f904d21a8c37c86571499003600682411ac90116022800680a7000c4b840438a2a383c11a8a91038a133c08a403d9b6a3b6413340238df214fa00dc19500360e04707810d049a1cc402940198b4e141457682da800f001c00c81d508b6127c0b484570016008c01e80bb162500f624f81690d461be4021847b052a00f42f585b1030100f637c865700360da470782cb078607ac25e868c8037065400d8589092a1c7c10d80a50e620a42011c49f02d216c42584019800e002c3318019131e035c4d288ab03ae252c6628ca912e229540f6878104c20da4161803d13661934348856d1432208441b84db0046141c020895f041a0bcc5858197076201e43908230807b1acc31f84a70956186c28d85e70a0a006a013c1390201006600c80070226) (ReplayFast.packedGroup 6 0x274024898f12e2016402980e30a0a169c49a875f0eaa0a94183405d800611c4191811b06c901663228ee50efa169c02b4053800606941918053032209b2024c05f146e00fc30c800700920874006805300af191404e877d0efe36a41b986ad081a0ac467180c680a7000c19186e3034a01460c8808e8093000c3228a8d06460bac4b1803308e225ac08d81bb159a2d4c4b0403f800e012405180d7019203cc080872915e62fdc1b68a1b0a461da401f81bd009f000c19180c9029e19140808769054e1a6c38f804f00a2150437184630cde36a457286af03d635ec1a98224809f032432282eb087600dc34c87df01aa07340e8404980061da4153869b000e28dc024898f134a25c44d681fb1a7237cc322877d02660274371807710be013c02885050d920b6c3af83ed0a3501460018769029e1c7c2a0854908c6042c3578acd1bf2004a027c645087600dc34981b51302132c39540498006001c01e8a37009226744c38e670e522c4c69c8bf715e61e041c5836906e20b4425581270a410126003803d146e000c3b88769054e1a6c01f821d00461c6c65d814f0e3e261402485410a92118c085801309f2013624984ea8093000c3228325087600dc34c804b12ee082c79b403d8032258c4b381a112d22d045898af30f022bbc0a08d9b0699001e003803d01ae032432280a302f618643948a8d008e05b414e8ac3025e01843aa820d0acd0116001820103ee36ec1c9404180060674198854b079602c455184ff0ba204b416e81bf15721d244868164807b0124003854b007a26b4001819d008100f651b8049000e152c022803d001f003c10e8d6312ae276c14e83a5025e045c68c84188093001c023c0030a960cda022c00312d2067419b8041808214a42cd8dbb0efa04cc1c786e3027a2a82020c003066219142028da90ce21b8c0d281eb05720594694820b050a22a4440403d800e00862a585bf0a5217e455c81351b322a4a003c007004200b60bd80a301ae0324079816d0326191414e824714921e5c51a8c7d17ee04bc62f807b065a045c20c88110fe60fc40288d510ce100860038041005a00844d6899d0f4e255a010ca3700420dc41b9821d12be2694322829d1bee30b4055875505ea0bdc281886307d500b60018331000e001401e87570eb2021c03385c7049a00ec1cb80011cfe14dc0654005946e069462d8133000a394c4d6400580321dfc1b883730a2200b4336866f11160a4c1f8857905621d5400287da807b000c00c8a3706621444359804512be26944078645053a37dc69c809d0eaa0c8417a82f70562331c3ff881103e2282c33886e307e200f43ed8369015e3a9a022c6b3146e01144ce89570e522bcc5fb829d025e317c1d2838b041a33ec3f7880d00d901160018511008a0da41b980570eba0a4c3b88023068a01844aa40458ee21e043bf84ad0046255423481671759010e00180e71c96172c2e386528083221c4a6897112ce25a4322809d151a2fe42cf81610b6e1e04099836915aa047401ec0030662015c01e87590c2a021c1268a3e807b000c19880570eba2394156821b091a28fc3b58164800f001c06b80c901e619145a0803c807f000c15388810f2e082c1cf8ade807b035c0518bf705d60024001832501ae1da4153808718621a6c01d8ba514921c6c1cf8ad507ae07a201dc5c7077d00e600c89ad133a00c62d08262800f000c51b8325054e0bac017800700420da475882e30062069462d802d002d00c600181f70ed2077a003c00712e100be0128003146e0c943b482a7010e1a6c24d85c70e3e0e5c0d28c5b005a1dfc4d689a706e60dc45468046805b000c6d289b3133e0274011402580060c943b482a712d2021c34d8da50b8e1c7c1cb896a80431e042d085ad112e269410b899c8037000c2a68769054e1a6c01b871f0a81006615d8002802b1b8c5f1400f875200ba006c7690aa600dc22c400b8982087c00940078102259a001c003000e01d40184003801a003c22b800700620c5407184370236000c35185150082006c00c804b08b633c43e480cf0072004c034800b09f606143cf400388ae05a400383150062038c00a807f000614aa007c00d000e00c418a80e3001e252c08f80210d46011428a801b1686012c67887c90bbe01a437181c504cd00864a5811f10fe001c18a803101c6005402c894300fe0874295400f800e0c54006803101c6046c18e811110f6003c3518515008200642b1801b009633c43e48039002601a416d84fb0b8a1e7a00dc5010aa60ae401b807d0d0605d200cc6a30d9e017434f400f800e0034018831501c6005403f8212801b001c018800d08ae006c00784370042006407c8113019e002a00cc00d093e006c00780190043001c0188457007a0124295400f8036003422b80070062003c24f81691e2e339c0fa400f862a003c012401b801a018a00cc1690b4212c2007c1051111003601086a3001e00344a5811f005a2502006c00700360032007c007062a00c4010801b00821a8c3b4803b129600fc007804b08c633c438f85410a8a042c741400f800e00c418a8041006e00642ba810b0212003c2478b870025010610a8d34803300c43b480190e3e152201fc0070d4600c43b48315009a012c115820b163e01aa01dc0070062008400d803b007b0ecc053403b8426001a01bc443088a)))) (q (q (ReplayFast.packedGroup 6 0x1065e482b90e361e543cb85e7073e199c64d402592a20c6c493401d8006008c2a586cb008a01040b2879b13d2198400e81bf00e606aa011c0030aae071c72d8f35004606b41e98e2309fe23846ad400f800600440378005000e0c542fc80230042003c0258063010a000c002804b024201bc00383150efa1dfc2cd83690c7a02c40df839f0f360f4c3cb8661051e059417f81eb18b623f44b98a0d1399008e001813b1e690046001806f000a001c18a82a7008e1da402e811b0d36185c00889ad13aa36a2009c0030322087a008c003000a011c037805d002228dc3be8b270b5a258c10b89868023000c3b482a70d3601b4023806f00ba00343be877f0b360da410f80b118b60e7c3cb8d2712e62b944e6400580060044011800700de014408780ff000a28dc01582db004a01c42198012804b000c0038315004a15446f280e719421d6c2cd81291a5204cc3be8acd117a1b8c3324051810a01444aa831b1255014669c8bf700a60c6c441805112ad014e5fb8d3910f624b4028caf304fd00160018019000a01bc0088023021e03fc51b8051130a26744e389a512ee25544258645151a017c69b81e1030e08241d28199041a0bea028c00300de004407f810f000a008c69c807100a617bc028800300460044002810f00de03fc69c807100a6179c003831500d61d5c03a81f70c2a0da41c88ad500d101d600187590eae01d422f89eb03962b546bf40758006093424680db073501c600c8a37135a07ec4af89d5131e191404e8dab0a423b940cf406b800601bc00880ff146e043c002802300a6179c2f7807100d61c6c4ed85690f2d01ae001865f003a00540358449049a15042a48e23024a2112038c00300e20ffc22f859b039605e43c08ad506d235fc3ad865d01b63a4a038c48d1a020e1a035c3ff08be05e45c44053831a2b0c0e94015811a125424983ff04fa072c0bc8ad503cd0016001806f0022008c0038315008602140028a37002a1d6447280390e36276c3ca8797139225542f785688073000c156848d0eb6307c06686d9050e1bf40be4015800630c40438ad50b8e0e5c01385e71a8d004e52489848023000c011800700de004451b8013007200ac0298031002a0722029c2171349005600182a7010e019c3b4869b00da01bc2d08133002a1cbc017c48703cd00960018551010e379425e8ca08027000c03780070046004415387690d3601b418a871f005e004c23185410a8a111c0b98109060a07dc0b2401380060a9c3b4869b0e3e01b404881050132082c2a4843b088e139c06d80bf02a2194c03388490026316c34c401385920e5a008c003054e1da434d806d098a01bc17586af006e024c009801b002200940358985133a225c3b8805280d704cc00a806a80db000c3b48cb30d2d01ae27c872f0e8d006e001854d010e13f421481748027000c04980370d5e01bc15387690d36006c38f85490216004c26284f9009a01ac38d8051133a26946348b4107b21e5a035c003009a1d1c2758189096a123c3298303016501460d28d3902661dfc0eb85b1182a16d41b88bf7111e01aa026c72f0099009600c8935125a24ac18f8927102616c46cd8b410699008e0018019000e221c4b8896700462534037831b0cd225a4491864515e6091c163827b008601445fc8963034214f4359834d0281008e001806f00061da415382eb12ce001c18a808100a21d74472865d021205cc34d80250d2e008c39784930396060c37e81e680d70ac4235872480d31e040d081d313920e9414e871b19fd01460d2862f02661dfc0b8896b12d2191c445805080cb25844b18eab12d100462d3801080b3000c2c9845f016a0534126865280af0b6c4934055942e0b6a003c25b000d014600c8969013a155201fcba501e500f6001832300ca07142e282fd099e3aca018c0190061001e003802d80de000a013c0030b8e09340d4824905c9008e1cf8eb30f32179c13e400f80060cc42fc80ff19360ae405b8184800f003c01f80070146035c064802d020205b43228619053a1d54282803c801f00fc0118619004e26b44b4889b12ae003c01ec3a5053a014456140278046186401f8007007a263c455897112be191402c829d034a1d54282802680a329d451a8050807b008c02f80550c3228dc02f821d00ae0694013c5f9004e00f402580638006069419881210322359c1b240558032191404e8a37004600fc0038963129a018402a877d0efe16ec2aa40618032340c16a8ca280ab000c00c81a50dc619140138961141a00f4491804b040a04845c8854e807b000c2fc81c70666155c0c8863a804f140401383648047006401f8007004626b44ce89691136255c4ed89871cce1ca45fc8af3053a04bc62f871d0f0208b429a80e8804700fc0038023131e2694455897112be19146f98d391bee0a7404e8055056202ac3aa886507d6136a011c03f000e19145178b41013a2a3401e821d00462554425829d00a301842a34049800600341918050807f01240038101007e035c00183230192038c0318553004e08640b540638192191406a81d115ca07ac37180030646025c0b281bd177d012601f8007009226b44b4898700061da4153869b11360c8c08d805d00261df4593877f098a166c2dc86ab043e39b2029c5050b4e328c3af80c5060d01260018323007e18640038645146e) (q (ReplayFast.packedGroup 5 0x1ca00bc0170052001400380410056002c03a80b5008500a60028017022600a462d81a5000a0d0c3be85bb0b7228dc3bf8067013a09644d689a718b20d7200fc04f01d6071456a801e8053001400b811300522c9c00280611b820562030c3b5049601e2014c005002e044c00d85050b4e00141a187810a36098401484ab00c1005e0458005008200ac005807b00de01dc03e81eb010a021c62d80630efa166c040854b0cde005a031c00500d60104037807b0056001c01085c70912018c571845f011b014424a80a48117021c0d240898bea052a043c005008200ac005806f00fa021421185dd014a01fa00cc019030d000e0c88002810b04dc00140838256000a040c399000501fe058800280fb0aac001407b8d76000a03cc767000501de061800280eb292c00140738106000a038c2ad000501be043800280d7070c0014069816e000a033c0190aa9019636a800280c71194001405f9c46000a02dc7770005015e618800280ab239400140539746000a028c7dd0005013e550800280970a9c001404385c6000a020c2a9000500be1c2800280570df4001400b8662000a000c18500060aa40ca80010016093435c40258bf2117a003c003000e00141be82a91c51001e00180051cea0ccc1be810f01fe3cd40898007005600940bd80d7019205b406a80f303b6083c5fc800902ee016c52f8b0903fe1ba411b81eb05620ba42d981228057000c1be8a4b07723a62012c0050226009402a801a804b006430781a502662c4c73385bb0b72271c0b7401b800a0026001837d055202b2003cf17000b096c0038315000a0094088831b02da006c004800300de035c06a80470202046c23880c9005605dc58f820b02ca07ac0e8402b959a22943a440098006001400d80d5000e0094088806f0192191418d816d01ae028c0798af316822fdc1a08009106a00ac107804e8057000c0028007004a044418d816d01e601bc064864501ae2d040518bf700120a9c18a808700ce1bf43b480270d362e94036871b005d006e0028007004a044418d816d062a006c08d8003054e1da434d86168037000c0028007004a044403780c90c8a0c6c0b680d7014603cc5a08af317ee0d04004883500360404291804e8037000c0028007004a044418d816d054e00dc00d40258006001406b80a3000e0c54012816d032601bc0648023021e035c0bd80f315e629243cc85f100860784080402581da001400180f301ae01bc06480ef073e29240a740118bf60fd2007c0031c460f2c550879b051e0cd2002c003000a001c18a806f0022003c0118085003a009428285a70082019428d802900ae0c6c015821712ad) (ReplayFast.packedGroup 4 0x2c03d807700de010c2e381b3010202140ae8083011a001a00ac005093e07540fa801508f6006c22d8017000a10c43228ee5048e2fdc579834d000a005c00c84311a6e1dc4158401b802a00140ea81f508f60e943a0800b00361d640388055091a00e456687310c1200ec1ff805f168a069c028401b800a002c218806f0dfa009a00ac0050036116c218802908da2dec0e7804b0ed21a6c036872f002900a60028017093e116c2d88017009600dc3b4869b0e3e01b427c804d0265006e025806f0b8e1da434d871f062601b200cc0050931005e0028168800f171c244845e800b001c0298004800f096c0034001800200bc0224007802e00640bb80d7037a006c01480c9000e2204105800b02ca07ac0ff8a0b0dc60ae200dc0170192191406b8029020205ec002834301e62a344408b2b18fa00cc2f882ee8033005c06b80190035007e030802b0016007a00cc0170052001402b816d020200ac0228505019219143aa829f07ce36ac359817b1ac6091c044838b006a0f3c2d4840d0031015e002802b01350116020819501ee000200dc6b3002e035c014810101e60d5c00d403f808201ec03785d1010100a612d8029002e021c06b81bd007e18640028041001601dc02b8207008900fe00b803e8053001401580870082002c03d804300c6))) (q (ReplayFast.packedGroup 3 0x116c00480050a0a10c432284d28013005c002800b08b610c4025876900ba046c34d86170285001e001804700160072001c0050002006400b81d50062127a000c0070012000c0028001090200ac0058f39176a00440028017086200342668be4801b002c15c8c9b00d20612001c005000602ec0068009000e10c4322800f099a19b2007c5f91792326c2e0800e8007003400480070016000c01185f9004a004c2c9839700b212343538e8d00be01941fe400d800a00240038015090202ec002843108b6003423c846c802b00f456a804880130084003c005002e127c00a800708b616c40048133002d001e00a802b0082) (q (ReplayFast.packedGroup 1 0xc00080050056010400f804f1e7201fc05d81c5014a001c004800505b100262ff800b0572339464d85bd00b5001e2a5803e800300040038003000a) (ReplayFast.packedGroup 0 0x96c01680050862)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446982 : (runProg 6 (evenMask 217) (s2446982,get4 s2446982 0) p2446982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h84 h96 h105 h107 h115 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z951 84)
  have u88 := (R u120 (R u96 (R u84 Z1207 84) 96) 120)
  have u43 := (R u107 Z2170 107)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446982 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z882 84),(R u65 Z1682 65),(R u107 Z2414 107)⟩,⟨⟨(R u71 Z303 71),Z3908,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R Z1876 u5 5),Z2583⟩,⟨⟨Z506,Z3994,Z506,Z506⟩,Z1360,(R u120 Z2054 120),Z2784⟩,⟨⟨(R u70 Z676 70),Z4112,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1510 96),(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,(R u84 Z992 84),Z1722,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),Z3930,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R u6 Z1915 6),(R u120 Z2685 120)⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,(R (R Z1400 u20 20) u32 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z720 71),Z4144,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1545,Z2332,Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,(R Z1768 u43 43),(R Z2487 u128 128)⟩,⟨⟨Z421,Z3950,Z421,Z421⟩,Z1274,(R u70 Z1951 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R u84 Z1421 84),(R u107 (R Z2217 u105 105) 107),(R u120 Z2897 120)⟩,⟨(R u96 Z777 96),(R u96 Z1569 96),Z2357,Z3351⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3823,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),Z1833,(R Z2537 u115 115)⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,(R Z1317 u122 122),(R u71 Z1999 71),(R Z2752 u125 125)⟩,⟨⟨Z633,Z4078,Z633,Z633⟩,(R Z1477 u125 125),Z2261,(R u121 (R u107 Z3028 107) 121)⟩,⟨(R u65 Z828 65),(R (R u96 Z1636 96) u128 128),Z2379,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,Z896,Z1696,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z311 71),Z3912,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),Z1883,(R Z2591 u122 122)⟩,⟨⟨(R u107 Z516 107),Z4000,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1369,(R u57 Z2074 57),Z2788⟩,⟨⟨Z686,Z4118,Z686,Z686⟩,Z1514,Z2306,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3633,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u84 Z1001 84),Z1730,Z2466⟩,⟨⟨(R u1 Z379 1),Z3936,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),(R u6 Z1923 6),(R u84 Z2689 84)⟩,⟨⟨Z564,Z4023,Z564,Z564⟩,(R u96 (R u84 Z1406 84) 96),(R (R Z2164 u105 105) u122 122),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z727 71),Z4150,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,Z2336,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3703,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1043,(R Z1795 u115 115),(R u57 Z2496 57)⟩,⟨⟨Z431,Z3956,Z431,Z431⟩,Z1286,(R u7 Z1967 7),Z2727⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,(R (R Z1450 u61 61) u157 157),(R u107 (R Z2222 u105 105) 107),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨Z787,Z1573,Z2361,Z3373⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),Z1846,Z2551⟩,⟨⟨Z466,Z3978,Z466,Z466⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2760⟩,⟨⟨(R u6 Z647 6),Z4083,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2265,(R u121 (R u107 Z3041 107) 121)⟩,⟨Z840,Z1640,Z2384,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z919 u20 20),Z1705,Z2424⟩,⟨⟨Z315,Z3918,Z315,Z315⟩,(R Z1158 u88 88),Z1890,(R u51 Z2613 51)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,Z1373,Z2117,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z697 7),Z4132,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1519 96),(R Z2324 u105 105),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1017,Z1741,Z2474⟩,⟨⟨(R Z391 u137 137),Z3940,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u121 Z1257 121),(R u70 Z1938 70),(R u84 Z2693 84)⟩,⟨⟨Z575,Z4029,Z575,Z575⟩,(R u96 (R u84 Z1412 84) 96),(R (R Z2168 u105 105) u122 122),(R u120 Z2836 120)⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,(R Z1558 u32 32),Z2341,Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3754,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1053 u69 69),Z1806,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1976 7),Z2738⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1457,(R u107 Z2253 107),(R u57 Z2927 57)⟩,⟨(R u1 Z800 1),Z1579,Z2366,Z3380⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3898,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1110,Z1851,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1339,Z2022,Z2771⟩,⟨⟨(R u6 Z653 6),Z4089,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2275,(R (R Z3101 u122 122) u128 128)⟩,⟨(R Z866 u20 20),(R u1 Z1650 1),Z2392,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,Z1716,Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3924,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),(R Z1901 u69 69),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4012,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1379,Z2135,Z2804⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1745,Z2483⟩,⟨⟨(R u65 Z405 65),Z3944,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1263,(R u70 Z1946 70),Z2706⟩,⟨⟨Z579,Z4049,Z579,Z579⟩,(R u84 Z1416 84),(R u107 Z2203 107),Z2847⟩,⟨⟨(R Z763 u32 32),Z4167,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1564 96),Z2346,Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3813,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2522 121)⟩,⟨⟨Z448,Z3966,Z448,Z448⟩,Z1303,(R u71 Z1991 71),(R Z2747 u125 125)⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1466,(R u107 Z2257 107),(R u121 Z2938 121)⟩,⟨(R u1 Z811 1),(R u96 Z1619 96),Z2371,Z3386⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3902,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),Z1866,Z2574⟩,⟨⟨(R Z496 u43 43),Z3988,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1347 u59 59) u155 155),(R u120 Z2043 120),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z668 70),Z4106,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1502 u32 32),Z2280,Z3158⟩,⟨(R u84 Z875 84),(R u65 Z1670 65),(R u107 Z2409 107),Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z884 84),(R Z1687 u105 105),(R u107 Z2415 107)⟩,⟨⟨(R u71 Z308 71),Z3909,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1132 u151 151),Z1879,Z2586⟩,⟨⟨(R u107 Z507 107),Z3997,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1362,Z2059,Z2785⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1511 96),(R (R Z2300 u61 61) u173 173),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3610,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R u84 Z998 84) u88 88),Z1724,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R u96 Z1402 96),Z2154,Z2820⟩,⟨⟨(R u71 Z721 71),Z4145,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,Z2333,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,(R u107 Z1774 107),Z2488⟩,⟨⟨Z424,Z3951,Z424,Z424⟩,Z1275,Z1952,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,(R u107 (R Z2218 u105 105) 107),(R (R u120 Z2906 120) u128 128)⟩,⟨Z778,(R u96 Z1570 96),Z2358,Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3824,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1837,Z2541⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R Z1318 u122 122),(R u71 Z2000 71),Z2753⟩,⟨⟨(R u6 Z638 6),Z4079,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2262,(R u121 Z3029 121)⟩,⟨(R u65 Z830 65),(R (R u96 (R Z1637 u88 88) 96) u128 128),Z2380,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,Z1698,(R u107 Z2420 107)⟩,⟨⟨(R u71 Z312 71),Z3915,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),Z1884,(R Z2592 u122 122)⟩,⟨⟨(R u107 Z519 107),Z4001,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1370,(R u57 Z2081 57),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z691 7),Z4120,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2311,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R u84 Z1002 84) u88 88),Z1731,Z2468⟩,⟨⟨(R u1 Z383 1),Z3937,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1251 121),(R u6 Z1924 6),(R u120 Z2690 120)⟩,⟨⟨Z566,Z4024,Z566,Z566⟩,(R u96 Z1407 96),(R Z2165 u105 105),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1552,Z2337,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨Z189,Z3706,Z189,Z189⟩,Z1045,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z433,Z3957,Z433,Z433⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),Z2732⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2250 107),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨Z792,Z1575,Z2362,Z3375⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),Z1848,Z2560⟩,⟨⟨Z468,Z3979,Z468,Z468⟩,Z1322,Z2005,Z2761⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2266,Z3052⟩,⟨Z845,(R u1 Z1644 1),Z2385,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z925 84),Z1707,(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3921,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1216,Z1892,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,Z1374,Z2122,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z700 7),Z4133,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1520 96),(R (R Z2325 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,Z1019,Z1742,Z2476⟩,⟨⟨(R u65 Z396 65),Z3941,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),(R u70 Z1940 70),Z2700⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,(R u96 Z1413 96),(R Z2169 u122 122),(R u120 Z2840 120)⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,(R u96 Z1561 96),Z2342,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3756,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),Z1812,(R u57 Z2505 57)⟩,⟨⟨Z442,Z3963,Z442,Z442⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),Z2739⟩,⟨⟨Z616,Z4068,Z616,Z616⟩,Z1460,(R u107 Z2254 107),(R u57 Z2928 57)⟩,⟨(R u1 Z802 1),Z1586,Z2367,Z3382⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3899,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1116 7),Z1852,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R (R Z1344 u59 59) u155 155),(R Z2034 u56 56),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z661 70),Z4102,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2276,(R Z3102 u122 122)⟩,⟨(R Z868 u20 20),(R u1 Z1655 1),Z2396,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z950 u115 115),Z1718,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3925,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),Z1905,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4013,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1385,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2806⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),Z1746,(R Z2484 u128 128)⟩,⟨⟨(R u65 Z408 65),Z3947,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R u70 Z1947 70),Z2707⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,(R u96 (R u84 Z1418 84) 96),(R u107 Z2206 107),(R Z2858 u115 115)⟩,⟨(R u96 Z768 96),(R u96 Z1565 96),Z2348,Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3816,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2523 121)⟩,⟨⟨Z450,Z3969,Z450,Z450⟩,Z1307,(R u71 Z1993 71),(R Z2748 u125 125)⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1468,(R u107 Z2258 107),(R u121 Z2943 121)⟩,⟨(R Z814 u145 145),(R u96 Z1625 96),Z2372,Z3388⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),Z1869,Z2577⟩,⟨⟨(R Z500 u43 43),Z3991,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1348 u59 59) u155 155),(R u120 Z2045 120),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z670 70),Z4108,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1505 u32 32),Z2283,Z3178⟩,⟨Z876,(R u65 Z1673 65),Z2410,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z886 84),Z1693,Z2416⟩,⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1148 71),Z1880,(R Z2588 u122 122)⟩,⟨⟨(R u107 Z510 107),Z3998,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1365,(R u57 Z2070 57),Z2786⟩,⟨⟨(R u70 Z679 70),Z4115,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,(R (R Z2301 u61 61) u173 173),Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3611,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R u84 Z999 84) u88 88),Z1725,Z2463⟩,⟨⟨(R u1 Z376 1),Z3934,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2687⟩,⟨⟨Z557,Z4020,Z557,Z557⟩,(R u84 Z1403 84),Z2156,Z2821⟩,⟨⟨(R u71 Z723 71),Z4146,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2334,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3697,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1039,(R u107 Z1777 107),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z425,Z3952,Z425,Z425⟩,Z1277,Z1958,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),Z4058,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1430,(R u107 (R Z2219 u105 105) 107),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨(R u96 Z781 96),Z1571,Z2359,Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3825,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1839,Z2547⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2758⟩,⟨⟨(R u6 Z641 6),Z4081,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),Z2263,(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u65 Z835 65),(R (R u96 (R Z1638 u88 88) 96) u128 128),Z2381,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 Z913 51),Z1701,(R u107 Z2421 107)⟩,⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),Z1886,(R Z2593 u122 122)⟩,⟨⟨Z521,Z4002,Z521,Z521⟩,Z1371,(R u57 Z2083 57),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z694 7),Z4121,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2317,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R u84 Z1003 84) u88 88),Z1733,Z2470⟩,⟨⟨(R u1 Z385 1),Z3938,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1252 121),(R u6 Z1925 6),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z569,Z4025,Z569,Z569⟩,(R u96 Z1408 96),(R (R Z2166 u105 105) u122 122),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z732 71),Z4152,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2339,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3742,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1048,Z1800,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z434,Z3958,Z434,Z434⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1973 7),Z2733⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2251 107),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨(R u1 Z795 1),Z1576,Z2363,Z3376⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3896,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),Z1849,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,Z1327,Z2011,Z2762⟩,⟨⟨(R u6 Z650 6),Z4087,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2267,(R (R Z3099 u122 122) u128 128)⟩,⟨Z854,(R u1 Z1647 1),Z2386,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z926 84),Z1710,(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1220 57),Z1895,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z532,Z4010,Z532,Z532⟩,Z1375,Z2124,Z2796⟩,⟨⟨(R u7 Z701 7),Z4135,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1522 96),(R Z2326 u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z1743,Z2479⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R u70 Z1941 70),Z2703⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,(R u96 Z1414 96),(R u107 Z2201 107),(R u120 Z2841 120)⟩,⟨⟨Z752,Z4165,Z752,Z752⟩,(R u96 Z1562 96),Z2343,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3810,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z443,Z3964,Z443,Z443⟩,Z1296,(R u7 Z1978 7),Z2742⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1462,(R u107 Z2255 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z804 1),(R u96 Z1614 96),Z2368,Z3384⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3900,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1860,Z2568⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,(R (R Z1345 u59 59) u155 155),(R Z2035 u56 56),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z664 70),Z4104,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,Z2277,(R Z3103 u128 128)⟩,⟨(R u84 Z872 84),(R u1 Z1658 1),Z2398,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3599,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z981 84),Z1720,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3926,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),(R u6 Z1912 6),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4014,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1391,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z714 71),Z4140,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1532,Z2330,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u51 Z1749 51),(R Z2485 u128 128)⟩,⟨⟨(R u65 Z411 65),Z3948,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1271,(R u70 Z1949 70),Z2713⟩,⟨⟨Z590,Z4052,Z590,Z590⟩,(R u96 (R u84 Z1419 84) 96),(R u107 Z2214 107),(R u120 Z2888 120)⟩,⟨(R u96 Z771 96),(R u96 Z1566 96),Z2351,Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3817,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),Z1828,(R u121 Z2531 121)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,Z1312,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,(R u107 Z2259 107),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R u65 Z821 65),(R u96 (R Z1634 u88 88) 96),Z2374,Z3390⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3904,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R Z1874 u5 5),Z2579⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1351,(R u120 Z2049 120),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z673 70),Z4110,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1508 96),Z2289,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z878,(R u65 Z1676 65),Z2412,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,Z889,Z1695,Z2418⟩,⟨⟨(R u71 Z310 71),Z3911,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),Z1881,(R Z2589 u122 122)⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,Z1368,(R u57 Z2072 57),Z2787⟩,⟨⟨Z682,Z4116,Z682,Z682⟩,Z1513,Z2304,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R u84 Z1000 84) u88 88),Z1727,Z2465⟩,⟨⟨(R u1 Z377 1),Z3935,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1246 121),(R u6 Z1921 6),(R u84 Z2688 84)⟩,⟨⟨Z563,Z4021,Z563,Z563⟩,Z1404,Z2161,(R u51 Z2823 51)⟩,⟨⟨(R u71 Z726 71),Z4148,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,Z2335,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3701,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1041,(R u107 Z1783 107),(R u57 Z2493 57)⟩,⟨⟨Z428,Z3955,Z428,Z428⟩,Z1280,(R u7 Z1965 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z604 u5 5),Z4060,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1439,(R u107 (R Z2220 u105 105) 107),(R u120 (R Z2908 u88 88) 120)⟩,⟨(R u96 Z784 96),Z1572,Z2360,Z3372⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3854,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1842,Z2548⟩,⟨⟨Z463,Z3977,Z463,Z463⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2759⟩,⟨⟨(R u6 Z642 6),Z4082,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1480 u125 125),Z2264,(R u121 Z3038 121)⟩,⟨(R u65 Z837 65),(R (R u96 (R Z1639 u88 88) 96) u128 128),Z2382,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z916 51),Z1704,Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3917,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),Z1889,(R u51 Z2607 51)⟩,⟨⟨Z527,Z4005,Z527,Z527⟩,Z1372,(R Z2086 u43 43),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z695 7),Z4122,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1518 96),(R (R Z2323 u105 105) u125 125),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1736,Z2472⟩,⟨⟨(R u1 Z386 1),Z3939,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1255 121),(R u70 Z1935 70),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,(R u84 Z1409 84),(R (R Z2167 u105 105) u122 122),(R u120 Z2835 120)⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,(R Z1555 u32 32),Z2340,Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3746,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1051 u69 69),Z1803,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z437,Z3961,Z437,Z437⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1974 7),Z2736⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2252 107),(R u57 Z2926 57)⟩,⟨(R u1 Z798 1),Z1578,Z2365,Z3378⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3897,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1105 u88 88),Z1850,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1333,Z2016,Z2770⟩,⟨⟨(R u6 Z651 6),Z4088,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2268,(R (R Z3100 u122 122) u128 128)⟩,⟨Z863,(R u1 Z1649 1),Z2390,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3583,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z929 84),Z1715,Z2432⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3923,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),(R Z1900 u69 69),(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨Z538,Z4011,Z538,Z538⟩,Z1378,Z2126,Z2797⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1523 96),(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1744,(R Z2482 u128 128)⟩,⟨⟨(R u65 Z402 65),Z3943,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),(R u70 Z1944 70),Z2704⟩,⟨⟨Z578,Z4048,Z578,Z578⟩,(R u84 Z1415 84),(R u107 Z2202 107),Z2846⟩,⟨⟨(R Z760 u32 32),Z4166,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1563 96),Z2345,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3811,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2519 121)⟩,⟨⟨Z446,Z3965,Z446,Z446⟩,Z1301,(R u71 Z1988 71),Z2745⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1465,(R u107 Z2256 107),(R u121 Z2936 121)⟩,⟨(R u1 Z806 1),(R u96 Z1616 96),Z2369,Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3901,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),Z1863,Z2570⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R (R Z1346 u59 59) u155 155),(R u120 Z2040 120),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z667 70),Z4105,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,Z2278,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u84 Z873 84),(R Z1661 u161 161),(R Z2404 u43 43),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3602,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z986 84),Z1721,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z368,Z3929,Z368,Z368⟩,(R u57 Z1231 57),(R u6 Z1914 6),(R u120 Z2684 120)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4016,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1396 u20 20) u32 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z717 71),Z4142,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2331,Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R u51 Z1752 51),(R Z2486 u128 128)⟩,⟨⟨(R Z417 u105 105),Z3949,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1272,(R u70 Z1950 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,(R u96 Z1420 96),(R u107 Z2215 107),(R u120 Z2891 120)⟩,⟨(R u96 Z775 96),(R u96 Z1567 96),Z2356,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3820,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),Z1830,(R u121 Z2532 121)⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,Z1316,(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),Z2260,(R u121 Z3026 121)⟩,⟨(R u65 Z824 65),(R (R u96 (R Z1635 u88 88) 96) u128 128),Z2377,Z3412⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3907,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2580⟩,⟨⟨(R u107 Z504 107),Z3993,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1355,(R u120 Z2051 120),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z674 70),Z4111,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1509 96),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z880,(R u65 Z1679 65),(R u107 Z2413 107),Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446982 ok2446982)
