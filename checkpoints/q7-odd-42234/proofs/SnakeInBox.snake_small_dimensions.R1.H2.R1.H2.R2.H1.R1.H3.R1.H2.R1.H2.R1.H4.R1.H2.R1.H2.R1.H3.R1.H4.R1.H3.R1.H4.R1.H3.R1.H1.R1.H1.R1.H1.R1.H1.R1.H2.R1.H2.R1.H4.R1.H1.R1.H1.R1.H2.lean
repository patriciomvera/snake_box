import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2464242 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304291852528) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 8389107757) (lf 140202699612319)) (node (node (lf 927837191354318982) (lf 3326245) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703081) (lf 139654620758136) (lf 7583703081) (lf 7583703081)) (lf 7315497029) (lf 132507057823917)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 1531270608053633044) (lf 8892402629997261095088))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 15704342535) (lf 2751782947) (lf 2751782947)) (lf 1135011022027194524) (lf 6778806307)) (node (node (lf 3422740499) (lf 3440941) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 13355938164155175485482)) (node (node (lf 119309428007061) (lf 3408215) (lf 119309428007061) (lf 119309428007061)) (lf 11289668610479358230546) (lf 7449747535) (lf 8523751535)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 16711622825) (lf 972894631594852500) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 12482723857) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17114325151) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 3473717) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 15301640264) (lf 15906349229) (lf 15906349229)) (lf 13826056326) (lf 1941613)) (node (node (lf 10404369013426501156891) (lf 3539297) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339638464533) (lf 5436465225) (lf 140203907735759)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 11584834534455804051482) (lf 190221619183642) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3473729) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 5704933395) (lf 1657386792661942320)) (node (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 999920078253801626) (lf 210015244632126)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 95509714816837451367415836) (lf 1144036915530023070)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 136355080077480)) (node (node (lf 18143619751945) (lf 3342667) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849705) (lf 14832738507) (lf 139104127590573)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 119311307530437) (lf 811091))) (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 8523341883) (lf 7181459523)) (node (node (lf 82814444134824463330082835) (lf 3457327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 130307900334283)) (node (node (lf 7969822186296669536392) (lf 3539287) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170899) (lf 14027448523) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 22951903254) (lf 141303956054201))) (node (node (node (lf 79791760533807327459983364) (lf 3178773) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 4228325425) (lf 13134568224772871192612)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 16912449608) (lf 3288719399) (lf 3288719399)) (lf 1477224663142154248) (lf 62129722712109)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 7583965261) (lf 1144046262788374734)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 122610379350227) (lf 139104127525053))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 7449894983)) (node (node (lf 7822230220957885309060) (lf 3391811) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 110016824881924623227781164)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 12819308711) (lf 6107586627) (lf 141303419363561)) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 4094124085) (lf 139103053766869) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 589831) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 2883616)) (node (node (lf 1450129) (lf 3424553) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 61030211084363)) (node (node (lf 10330428900450345598984) (lf 3342673) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1080961229026295952) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 8120639529) (lf 117112149942421) (lf 1859795))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 17046683655) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705567) (lf 15369789603)) (node (node (lf 14161191059) (lf 3260721) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 4899528771) (lf 131407411962027)) (node (node (lf 32437673631771) (lf 3490139) (lf 32437673631771) (lf 32437673631771)) (lf 12550824099) (lf 16040714443) (lf 69826438324303)) (node (node (lf 270367) (lf 3441023) (lf 270367) (lf 270367)) (lf 34638710399027) (lf 136903762026649) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3326229) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 15301640209) (lf 101716705222823) (lf 101716705222823)) (lf 4094042145) (lf 128108474425509)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (lf 103915996995733) (lf 114912791199888) (lf 1144045712696787118)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 121510733439131) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 3440927) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 196819964149830)) (node (node (lf 2080563219) (lf 3227973) (lf 2080563219) (lf 2080563219)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 132507057873069)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (lf 12819259543) (lf 14295916691) (lf 141303419347177)) (node (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 139103053717709) (lf 1153061708313116862)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 851282596235411612) (lf 1859683)) (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 12080185396) (lf 1417261) (lf 1417261)) (lf 97926681079912863791333380) (lf 61030076801099)) (node (node (lf 119307817394327) (lf 3473749) (lf 119307817394327) (lf 119307817394327)) (lf 3557187619) (lf 8707854109071898132676) (lf 7584211051)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 121510330671253) (lf 2039929))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 11274616849) (lf 26940786663433) (lf 26940786663433)) (lf 17114325179) (lf 1876069)) (node (node (lf 14161240211) (lf 3309875) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 5302181955) (lf 1071986469458690218)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (lf 31339638579221) (lf 8781650092566125297862) (lf 110621361578709332567638062)) (node (node (lf 270361) (lf 1105925) (lf 270361) (lf 270361)) (lf 34638576115739) (lf 136354006204568) (lf 208915598770236))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 16107044881) (lf 128105521160357) (lf 128105521160357)) (lf 1441185969645944864) (lf 130307766132901)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 62129722662957)) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 1728595) (lf 62129856716849)) (node (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 122610245001371) (lf 210015244632126))) (node (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 131951596797976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161600707) (lf 1612349146315407398)) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 7583703087) (lf 136355548954736) (lf 7583703087) (lf 7583703087)) (lf 5167996997) (lf 139104127639757)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (lf 104465954128022) (lf 1744981) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 139271) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 1135028616763703452) (lf 141304358969585))))) (node (node (node (node (node (lf 286739) (lf 141304157634800) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 8389107741) (lf 139652943790286)) (node (node (lf 1187857) (lf 3162407) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 136355549880548)) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 139654889193596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12249124497688531386436) (lf 139104396091597)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639465) (lf 1531270608053633044) (lf 9445818464107209818288))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 15704580202) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 876643)) (node (node (lf 5570224147) (lf 3457325) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 954875284410613892) (lf 131407546245347)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482931) (lf 5302214727) (lf 7584211023)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 16711622809) (lf 990909030104334484) (lf 25233924152))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 12483436602) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1144019321196232862) (lf 1603340847750594628)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 15704342600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 62129722712165)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608782372) (lf 7583965263) (lf 140203907735727)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 11584834534455803985946) (lf 190221619118106) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3506497) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 129206375243971) (lf 110016382146554406048989228)) (node (node (lf 2214830107) (lf 3178861) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 745555) (lf 1657386792527724592)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 990912328639266970) (lf 141304358887647)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 139652943691934)) (node (node (lf 663569) (lf 3326247) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 125355600674856) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 136355549880488)) (node (node (lf 31338296188949) (lf 3391821) (lf 31338296188949) (lf 31338296188949)) (lf 132503030833321) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 119311307530389) (lf 811059))) (node (node (node (lf 1220741) (lf 3326217) (lf 1220741) (lf 1220741)) (node (lf 11342766243) (lf 16644104312) (lf 11342766243) (lf 11342766243)) (lf 8523341871) (lf 7181459491)) (node (node (lf 10134659219) (lf 3178801) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 12482838586) (lf 7315365933) (lf 7315365933)) (lf 1026937276964839556) (lf 130307900334251)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1532083) (lf 14966989007) (lf 8523735147)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 188021991850006) (lf 136904835801273))) (node (node (node (lf 79791760605864921497911300) (lf 3195157) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 14228267092) (lf 101716168335525) (lf 101716168335525)) (lf 4228325409) (lf 1603340847750348836)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 17046683720) (lf 4228259887) (lf 4228259887)) (lf 1477224663142137864) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608667668) (lf 7583965257) (lf 1144046262788374702)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 122610379350219) (lf 140754468831452))) (node (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 7449894951)) (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 12819308695) (lf 6107586579) (lf 132507192074449)) (node (node (lf 29139809902627) (lf 16107217008) (lf 29139809902627) (lf 29139809902627)) (lf 4094124077) (lf 121510733455517) (lf 140754603065566)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1105992) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 23622975520)) (node (node (lf 1712273) (lf 3457321) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 138549740404776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 61030211084331)) (node (node (lf 10330428900450345582600) (lf 3375445) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1080961228892078224) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 10551816850933027127318) (lf 3473785) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8120639513) (lf 121510599237829) (lf 1859763))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 11732696719070832476190) (lf 15772442819)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 5302198343) (lf 131407411765419)) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (lf 12550824083) (lf 14966972615) (lf 69826438324271)) (node (node (lf 2214830105) (lf 3473791) (lf 2214830105) (lf 2214830105)) (lf 34638710399019) (lf 16644776148) (lf 136904768684216))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 15302008932) (lf 128104984289447) (lf 128104984289447)) (lf 11806195463340117327904) (lf 130307497681093)) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 3424615) (lf 120409073901723) (lf 120409073901723)) (lf 99517816152213) (lf 1080978823360118928) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 121510733373595) (lf 1153060608667254972))) (node (node (node (lf 1695889) (lf 3359011) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 196819964149798)) (node (node (lf 10256524826167014998022) (lf 3342661) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 1053962173263995074) (lf 139104127639781)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (lf 12013854871) (lf 14698569923) (lf 132507057856721)) (node (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 139103053717661) (lf 140203706269886)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913260) (lf 827491)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 116560312827956) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 13355938164705535475786)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (lf 3557187603) (lf 1695823) (lf 69826572574827)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 12416622745) (lf 990910679573217476) (lf 3080313))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 11275477032) (lf 31338833174537) (lf 31338833174537)) (lf 140200551866543) (lf 59930162520133)) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 581699) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 3473761) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 1712209) (lf 140203907735787)) (node (node (lf 88521290514576) (lf 1089543) (lf 88521290514576) (lf 88521290514576)) (lf 32439015923739) (lf 16644776088) (lf 25502392380))) (node (node (node (lf 1286277) (lf 3375385) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 16107315312) (lf 128104447385737) (lf 128104447385737)) (lf 1441185969377509408) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3375425) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 125358956118106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328519692063703115) (lf 68727060930637)) (node (node (lf 981886983952629915) (lf 3359083) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571364) (lf 696403) (lf 62129722499121)) (node (node (lf 15235063971) (lf 14228168788) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 120410684874907) (lf 25636626494))) (node (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 136349643374616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235342531) (lf 136905372803301)) (node (node (lf 10671546515) (lf 3457353) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 138554572243056) (lf 3288703017) (lf 3288703017)) (lf 7315497035) (lf 139104127639725)) (node (node (lf 14832378013) (lf 3539313) (lf 14832378013) (lf 14832378013)) (lf 101167016493206) (lf 46734814781461) (lf 141303419314353)) (node (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094074925) (lf 1135028616763637916) (lf 141304224751857))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 122610177917086)) (node (node (lf 139273) (lf 3211559) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 11274879016) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 1117024664621449384)) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 14027432139) (lf 139104396091565)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (lf 3825639449) (lf 186922681532436) (lf 9445818464106941382832))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 3154436131) (lf 16107044871) (lf 3154436131) (lf 3154436131)) (lf 4228341807) (lf 811075)) (node (node (lf 3422773267) (lf 3522861) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 1026932878448541828) (lf 131407546245323)) (node (node (lf 7969714099905612644488) (lf 3473751) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 7449731147) (lf 7584210991)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 990910679573102740) (lf 141303956185305))) (node (node (node (lf 40134926082057) (lf 3490067) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 589841) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4228358201) (lf 1603340847750594596)) (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 16107044936) (lf 1433647) (lf 1433647)) (lf 1477224663142154308) (lf 68727060930667)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782356) (lf 5436448841) (lf 140203773485263)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 11584825526706189451290) (lf 1558295504352788506) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3522881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 129207314784459) (lf 110016824881924623630434348)) (node (node (lf 1946378261) (lf 3195245) (lf 1946378261) (lf 1946378261)) (lf 12819308723) (lf 680003) (lf 132507192107241)) (node (node (lf 15235113123) (lf 15704342533) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 999919527894007962) (lf 141304358887615)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 12482723847) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 2883664)) (node (node (lf 1187977) (lf 3375401) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 3178833) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 797232803100295312) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 121510330785989) (lf 679987))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 16912449543) (lf 11745435815) (lf 11745435815)) (lf 8523341855) (lf 15772459235)) (node (node (lf 10403094675) (lf 3211569) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 116560715481146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 130307900137643)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1466531) (lf 16040730831) (lf 7449960527)) (node (node (lf 2214846489) (lf 3383707) (lf 2214846489) (lf 2214846489)) (lf 1116994424494424216) (lf 22951804950) (lf 140754200363224))) (node (node (node (lf 684626317392527492) (lf 3227925) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 92919941079177) (lf 14630469649) (lf 92919941079177) (lf 92919941079177)) (lf 4228259873) (lf 130307766132963)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447603) (lf 101553901283135817486237712) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 122610379350171) (lf 140754468831420))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 6644359207)) (node (node (lf 1677910035) (lf 3178821) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 139104396091627)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 12416508055) (lf 14698586323) (lf 132507192074417)) (node (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 4094124061) (lf 139103053766861) (lf 140754603065534)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 23622975520)) (node (node (lf 1204243) (lf 3506473) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 139649252048936) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 59930565173323)) (node (node (lf 101715094462613) (lf 3391829) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 121510599237781) (lf 1728691))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 10200743953) (lf 26940786663461) (lf 26940786663461)) (lf 12819325103) (lf 15772442787)) (node (node (lf 14161207443) (lf 3227955) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 5302198343) (lf 129207851638955)) (node (node (lf 50031738724379) (lf 3375457) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 16040714439) (lf 8523735119)) (node (node (lf 2214830105) (lf 3506559) (lf 2214830105) (lf 2214830105)) (lf 33539064487979) (lf 14564360344) (lf 2072701))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 1441185969646010416) (lf 125909316706469)) (node (node (lf 99516339626131) (lf 3277119) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447589) (lf 131955422773392) (lf 62129856946257)) (node (node (lf 11208532131) (lf 589829) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 122610245066955) (lf 2089087))) (node (node (node (lf 1302663) (lf 3457315) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 14161584323) (lf 196819158614054)) (node (node (lf 87421443301523) (lf 3375433) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 138554169589866) (lf 26941189365801) (lf 26941189365801)) (lf 1679437) (lf 130307900350669)) (node (node (lf 14832345243) (lf 3457393) (lf 14832345243) (lf 14832345243)) (lf 12819161239) (lf 14698569875) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 1135028616763703500) (lf 141304359002361)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 15301640199) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1135011022429913244) (lf 7181475939)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 13355938164705535475754)) (node (node (lf 119309428007063) (lf 3539285) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 5436465227) (lf 62129856929871)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 8117540287063797563540) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 12080021521) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866527) (lf 59930162520101)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 14227767368) (lf 12684992677) (lf 12684992677)) (lf 647239) (lf 1062978719843958954)) (node (node (lf 10404224882845128286226) (lf 3490145) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 5436465229) (lf 132507192090831)) (node (node (lf 88521290481808) (lf 1106053) (lf 88521290481808) (lf 88521290481808)) (lf 94902964506261946789871642) (lf 1794139) (lf 208915598770236))) (node (node (node (lf 1417349) (lf 3408153) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 16643981329) (lf 128105521225897) (lf 128105521225897)) (lf 1441184869865881632) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3408193) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 981886983818403986) (lf 3391851) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163571348) (lf 6107603027) (lf 1657386792662171728)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 999920078253867210) (lf 210015244632126))) (node (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 132506789388457)) (node (node (lf 711652314142883974) (lf 3490121) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 139104396091621)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 104465954029718) (lf 186922681647172) (lf 9445818464107210014928)) (node (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074909) (lf 1135028616360984732) (lf 141304291885304))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 139652943790238)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 131957033566376)) (node (node (lf 31337759301641) (lf 3260747) (lf 31337759301641) (lf 31337759301641)) (lf 132503030849709) (lf 13758980293) (lf 139104127590605)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 8120639541) (lf 121510599237843) (lf 9445818463007429755056))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 10846892702916925472774) (lf 16107233392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4228341791) (lf 811043)) (node (node (lf 5570256915) (lf 3440943) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 1026937276495052932) (lf 131407546245291)) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170915) (lf 7449731143) (lf 69826572574799)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 22951903302) (lf 141303956185273))) (node (node (node (lf 79790579942186610048679940) (lf 3522835) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218129416) (lf 1187912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4228358177) (lf 1603336999258325028)) (node (node (lf 46731190542357) (lf 3178809) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 16643981384) (lf 3288719403) (lf 3288719403)) (lf 1477220814650114056) (lf 62129722712141)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 11363446580124630417428) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 3422855203) (lf 10201636888) (lf 3422855203) (lf 3422855203)) (lf 11584834533905444192282) (lf 1558295504352788506) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 120410416439491) (lf 110016824868412175078228012)) (node (node (lf 4093878299) (lf 3309933) (lf 4093878299) (lf 4093878299)) (lf 12416606375) (lf 679955) (lf 141303419363565)) (node (node (lf 8338730055520019054755) (lf 15704563818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 121510733455565) (lf 141304358756543)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 23622975520)) (node (node (lf 1319057) (lf 3408169) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 61030211084387)) (node (node (lf 10330428896601853558792) (lf 3211601) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1080961229026328720) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 121510330785941) (lf 203416228479026))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 16912539772) (lf 11745419427) (lf 11745419427)) (lf 69823216705583) (lf 15369789635)) (node (node (lf 12013707411) (lf 3244337) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 4899528771) (lf 131407411962059)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (lf 1466515) (lf 14966972619) (lf 7449960495)) (node (node (lf 2214846489) (lf 3408255) (lf 2214846489) (lf 2214846489)) (lf 1531963) (lf 188021991850006) (lf 140754200363192))) (node (node (node (lf 756683911430455428) (lf 3277077) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 4094107681) (lf 128108474425541)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 43435877294147) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 3359079) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995749) (lf 132505178595533) (lf 1144046262788145326)) (node (node (lf 3422904355) (lf 12080685108) (lf 3422904355) (lf 3422904355)) (lf 103916399648939) (lf 121510733439179) (lf 140754468700348))) (node (node (node (lf 1302673) (lf 3408159) (lf 1302673) (lf 1302673)) (node (lf 58827026571307) (lf 10201137176) (lf 58827026571307) (lf 58827026571307)) (lf 6644392003) (lf 7449665575)) (node (node (lf 2080579607) (lf 3195205) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 132507057873101)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (lf 12819259559) (lf 14295916739) (lf 141303419363505)) (node (node (lf 29140078338083) (lf 16644087928) (lf 29140078338083) (lf 29140078338083)) (lf 8389107771) (lf 139103053766813) (lf 140754602934462)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 23622975520)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 102266661453876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926090784102505085681668) (lf 59930564976683)) (node (node (lf 119307280507029) (lf 3424597) (lf 119307280507029) (lf 119307280507029)) (lf 3959857203) (lf 15906611405) (lf 1957999)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 11511308765289616048152) (lf 119311307415701) (lf 15168323762))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 10201735192) (lf 22542605918217) (lf 22542605918217)) (lf 12819325087) (lf 1053967672365564066)) (node (node (lf 12013756563) (lf 3277107) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 598087) (lf 1071986469458690250)) (node (node (lf 32437673615379) (lf 3408225) (lf 32437673615379) (lf 32437673615379)) (lf 33538930286643) (lf 16040845519) (lf 8523735087)) (node (node (lf 270365) (lf 3539327) (lf 270365) (lf 270365)) (lf 33539064487963) (lf 136354006204568) (lf 25502392428))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 15704662122) (lf 101716705222821) (lf 101716705222821)) (lf 1441185969646010400) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 62129722662989)) (node (node (lf 837756402579759250) (lf 3506535) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447573) (lf 131955422757008) (lf 62129856946225)) (node (node (lf 11476967587) (lf 1089608) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 122610245066907) (lf 25636626542))) (node (node (node (lf 1433735) (lf 3522851) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 196819963920422)) (node (node (lf 10268893331) (lf 3408201) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 139653681234026) (lf 3288719401) (lf 3288719401)) (lf 5436448843) (lf 130307900350637)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 104465954128038) (lf 981901281160872082) (lf 141303419347121)) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 995415378645057692) (lf 141304359002353)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 15301927012) (lf 1368103) (lf 1368103)) (lf 1135011022429847708) (lf 6778806339)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 13355938164705535279146)) (node (node (lf 119307280490633) (lf 3359063) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 5436465223) (lf 62129856929839)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 12416524441) (lf 990910679573217428) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 12080783412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17114325167) (lf 55531981545509)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 14630469704) (lf 15906218149) (lf 15906218149)) (lf 13356253318) (lf 1071985919098699946)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 62127843434573) (lf 132507192090799)) (node (node (lf 88521156264080) (lf 1187845) (lf 88521156264080) (lf 88521156264080)) (lf 11584834534455804051498) (lf 190221619183690) (lf 208915598770236))) (node (node (node (lf 1679493) (lf 3424537) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3440961) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 981886983952621714) (lf 3441003) (lf 981886983952621714) (lf 981886983952621714)) (lf 828761849185206420) (lf 5704933443) (lf 1657386792662171696)) (node (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 999920078253867162) (lf 210015244632126))) (node (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 136904835899561)) (node (node (lf 1253401) (lf 3539273) (lf 1253401) (lf 1253401)) (node (lf 7583703085) (lf 138555109113976) (lf 7583703085) (lf 7583703085)) (lf 7315529805) (lf 132507057823949)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 104465551376534) (lf 186922681647124) (lf 9445818464107210014896)) (node (node (lf 88255274414894044026257412) (lf 1187975) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8389107765) (lf 140202699612367) (lf 141304291885296))))))
set_option maxRecDepth 524288 in
private def p2464242 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c6075802500420de41bd8423043e333c4e48cb1048533ae64b89f0994b009c01280231949325e1ff8c9698b7334462d4c97804a008c64b4ce990c20e8c4e24ce787fe1eea672cbbd0b4d338e4c8892299c32d6c2d34cdf935a247a66dc861138a0ea466d8cdd8f6216c45dbc9d9184e2edc48c4cdb90c227141d480eb137e26e400f8cd70f4a336c4fa8c1d175611045e1804f025604a40bb81ba99b7335c0758ca90f4a21844e283a901d626fc4dc801f0fb626ac41189131286309c66889d913d2037c667804f0251335e43089c50752335c4fa87f913d21ecc2d889d913aa309c2a58cd9922a206449b860c99af21844e283a901d632a43d98b578b6227646138b570fb53356180824699a72e8c4a14cd18cf632b2667c67f13c2324439089490fb220744d94ccd835604aa665c6810ffd235641f896b11a9332610f8676998f084433e8660998b188c661c4b70ce1330631686b8997f18b43cb4843842219f431686eb0cc1205e0368817108532f622d87590c292fee40c861b17f532ee21187da99730fd41e04cb78a9618525e1c02700422f0a65ac94f135a23d2659c5630b8132c6618888c995f1e4c35c4cad99222782655c3810f6132a62118c1c994f24544d08936994b22f448a83470f1a1602651c39d0f6532860dc8112993f05541f24c9d8dfe019a448c9911121326e5f2894299331cd43eb4c978696325664787ba99272fe45cf4c55911a090a430c1b910c231544f64c91804e00945ec4c578e06315a647cb17117d321619583de90c306e407588609787275464284b71786255a430c861070a27345d5821f18ee208c48f894f13aa12dc33a8c8d8f12169a634cc69184d322e58b891699131c84643c61b0ce1321610f867f13aa2784641c4b71903186c33a4c7f98f61f6a63ecc2713b131ee4d58c79904631de49a861098eb186c390867290c3008c010811310c22ede40e88fb004e00845db4c73865610e41ef4c5587263152638cb2f13553156011802118a931be5f2893498db0bac0404c6b903624e2634c91b0f76207c4d34b5796ae26aa633c39d0f61319662f88dc98c7207c4ca879e98c314843eb4c5f934222f262ecc010fad316e2a589e898b326844a24c578e0a019a62ac79f0226314e4ca8c51927e218a627cbbb0fb131365d1893498971cac33c4c499036263a433c99910cd311e4c7899111bd311646f8c439036263c3ce4c41864a0f7a434c99b10d130fe36a8b9c987b30c445d4c3b904626ac61cc7210fad30de3cf8c3597ce1f6a619c5a70a4e1f5a618c82313561f6a617c40f07bd30b6195837898570d643324c299356208c4b7875e984f009c0118c1e984b1e7c3118c2393262dac3394c218942019a60fc55b0b013076191839d06f1306e1f787ba912720744494c198936166a60bc70900cd30563d08c138f7630464c68c0f9342267a606c819133e1eea5d7c02700462eba605c81912a12f1e5e3824298132eb41a14c0789da1792462c8211189301648a8819180726343cf4c0197ce1e7a5ffc32307320dea5fec81f12352fee4a2864697f316045fbc94912ee24625fac91b17e724fc4614bf191ee2fbe4d0891497db0e9c3d94beb96be23025f4c7d917cf262c5f2c9ad13552f8630d8be097c72e8c4c54be1804e00943238bdf96de1e825eec98f132225ca5edc4b50ce12f6630d864697af26e400f8bd5865e0cb400e4bd39312221a465c82311952f4618a878e979f208c5e6c98b0f412f2e18b8bc9804a008c1a34bc7912620744c987a0978b26545e1c4c71783207c47e4bbf8de61f325dec923177726444d84bb98c461e3a5dbc9d5176b12dc2634bb38ac62ec625e85a6975f15742c04bad8f422db65b688bc97570c8c1ce837a975312f4311872d0ce12e9e436889d92d622725d2c31707ea0d0a5d1c9ad129d2e862898066973f124c3234b9d8c3619125cdc1810bf6142428b86bc96fb14245be4b99858e09da5cbc46309f2135c24c8b95920226644764b938cc6198428a870100cd2e4633186610a2a128a5c7c28d0d7d2e3630e86c30d392e2e30e86cb0d352e264ce895b935a256a5c3c7f90fd52e1630e86a09707142c15a80669703087c0f34b7f850e0f925bec50b0f952dee3ca83d10bbd2de613e83e096ef15f4256848309012dd6318879696e71d045b8c7f70fd52dbe4a28b6d934226325b5c97712a92da605e857e96cf0d0c0f4866496cb06041ef4b6387be069c2ef4b6182aa177a5afc81d12912d762d4857f16b72d5c48f4b598d561e5a5abc82312252d56332865f0cfe0852593c823164d2ce600481f916712d4e2f6806696a3104c5924b4f86620ccc00e4b4d8d721afc160850b00cd2d2e3fa87ee969320ec5a3c053101620ba5a2c7190ce52d0e4028008968318cc27686bc967f18cc31a801c967b032c59dc0091673014c4028b37933220b2595cb2b10712cd63fa87ec9667169c598c91f165f208c596c98b0f352cae4cc890c9653208c25b8b27929e19c2592c6fb0df2019a591c4eb0bfe1772590c6d5163f0ffc3dc4b1d801201b4404899b10752c6e41d806c96331edc58bc81b13452c563c7879d12fa26b44c54b1388ee11cc35b4b1181b21682587c20b06520d4c00e849f0b412c36101835e9617037c2d04b0981be0d7a583c1570016019a582c02b015a05c40ab806f00cd) (ReplayFast.packedGroup 6 0x1e844ca881f10c602f46d88ca09b6f12443214db5890e12bc2634db19b36363c52f83810f42265440f8863017a36c44c7881b127204143084db38aca201a6d8c3811b5b06e40864d9b86de28ec0fb8a3f03d236840f4836f147607dc51f8dad1b5e28dc6c78d9b14bd36be06f8cea9b5b363c1b78a3b03ee28fc4bf891514ae1874525855b17a207a42db857f017a0e6c1af4dab86460d826d4c4830b45369e36087d09b4b157c2b08b3a9b37366c6d1c0bd19d53686191835a9b370f9c6cd4d9f864e0ca400e4d9d8c3a1b3424a86429b370e540dc87a3131e265440d881f11be218c22e823d0225363e1b78a3b03ee28fc4bf8945122a07a46c78d9b14ae36745258a570c3a190c36086cb0d86298c52d8d910bd21654527835f0ac62f426cec61d0ab62f442c080bd06bd366e52b861d0f521eac3218d358126024436086c31a69366625b85aa9b2f1b2c3dc4d8f9b1e291a6cac39d06bd364e4fd89bf010603040638b3a9b1f1904241836f147607dc51f899f12fe07a42498a4b1b1e296c1ce863900e601bc02c805700aa36542ac85631b26293c38985e90ff61f3c2d1840f06a203640ab85e309e211fc3cb4d958b62295c30e807100de27fc5e8835f0b16036407e837b0f2e07841184d938ac6293c3db8a630bd236463fd87ca9b1f0dbc51d8493149619040fb8a3f133e07a431c805900ae1d4c38785b100de27fc1ce832306be0d6c2ca80d907ce03f460e8d8d0f72298a6c6c07100de103c2218d8b8fea1f2a6c4c7cb14c5361e30e8d858d86190a6c1c42306fd360600488851013266c4044d7f836e2d265a4806c966f014c59b88829aeb0a9c150845c86df295c30e836f14b61b0c38c8d749af317a43024d77996a13126baca47164f12dc2a5875d164e25ba1b7c99f03d2295c1b78d750f52297c3cd898b104626ac6bb8a3f1af235f653388878e561f5a407c06d107a203c44382269af71a8434e84fb09ad35e63fb8a630d962c7a6bbca57073235d64cf861d0122023412f8269043e1e9452f879b1316208c4a786730e56299c3fb8d3714c535ce1d3826886df07a452b861d01260244046836f0d821e0c3c387170d02297c6b9825f043e2cba6b9ca5f148e18741c087a11652262a6b6c0c50689202e0648c1e86df25140f48a570c3a02440468643148e124c5258d6d14be202c1c0825f043e0dbc597c67316132cbc4a7436f94ae1c5c3958a6707021fb41b78387072628fc5848a369017295c30e81e9148e35b452f8091011a1e844c58823129e202c12f821f1ae1202e52b861d03d2291c6b68a5f0f42262c411894f090e330c4058d71896e19d245ec3e908ad202e3958a670e5e1c5c0e18233119a22f44fd89bf0732089c3f68a3f110a108c21c880b1486202418b83e90782002404c83449adf06e40884d6d812202343408d6b874209a26b4c7171acf087c3394d65870e358e18b83e9068535860f486c11739357e2ae857c9abb1d443c1482d905a014a6adc3810f41356630e86709aaf0ffc1c38c149aab0f9c6a9cd210f753546608879e9a9f2c644c74d4d8f36297a6a5cd45148d35262ad8d47819215fa6a2c4930c85350e1c6879e9687108c1ee4807900e2d0a6a0c79b1a7f262c69ec8231a77247c69cc4b70b4d34de36587b69a6734cc4ca4d358f0e296a699cbfd0afd34c66918a5e9a5f03241a24d2d8c3a1b2c695c4931a53190c693cb19128d34963628d238f6e348667a899e9a3f124c3218d1d97ee15f268dc79708fa34342e787ca9a3309c413a85c10b7e04d409d84d509a22cea68bcbeb0c89345621487dc92032664480441d88e6141c254441b883a018420d436d83aa0db41af4d138ada177a688c7cf0f9a17cc62b4d0f8a22143432f4d0d96fa13ba685c5130945342628984a89a0f0e24022811296a717bc5a94d05870e1e7a681cb6f0f353406211837899ff206449b861099fb08ac1bd4cfb93b233dc6134cf98b0233de48a8cf5903233ce4c6879a99e331243cd4bb593aa2ed41204cdd92ee23ea5daccdd176933be1068ceb86460d7a66ec8fb103a264c3cd4cdb8d82197a66bc9e50d9627825dac02700422ed2655c79f184e325e5f7898c98b70af4033444987521eba120c9ed192e090443089c50892316c6554ccf843e0dea62dc027004216c44ec89d518b6309a5abc823123e169a224c3810f5d090664b89ed04822d5c1c189c90cfe1a044f089d513d232444a289471032206c4b889a3164227c43fa89f50e42152c3b08449199d31a65e187b696af0e0443089c50f6616c466d89d913aa245440c893718d227c43fd87f513d227d42a58b5708961852634c3ff18d12f0e5f2899c8483273464b89ed0702335c3d28861138a03ac4df89b9004a008400f8c1d1756087c66e89e9178627241808241111e206448a804f0252037c63e4cdd8d023372674ccd30ce933763d28861138a03ac4df89b9003e013c095812902ee06640dd4c9793da325c43089c50746337262dc9151232206440e88f71292316c2654cdb8b6231f2658c73b170d325e64b89ec994b268c3db4c9799b6273443089c5004a008c65885b113b227546138ca5192e246c40c89f1103e24dc3fd87f5118627a44fa834b0a962d5c2238614996333a466d89cd004a008c3d98ceb0ff61fd44f489f519620c54195834713a222ec676c4291861)) (q (ReplayFast.packedGroup 6 0x262c0648e29146d38b6047808d00aa270c07b83a301ce04b2715ce251c4e319c52f4e2781d6156c2d4891f1046244c4c58e270af938a66ad812c9c4f383c19480f7146e356c523849314a60d7c1088a3b072a1e82707c08f011a01bc4ff8e0f01f938960758e23817a2d762ad8b5c9c43016402a85c90bed387e66f898a9c3b1e8452f4e1b87d2290a70ccc051bb9385e03780551c2b02e40ac4e1380de27fc05a80fc9c2316a4631cc63124d383e1cd812c9abb208c0758d5c9c1b04941b5812c9c1701544e180b101cd38266338e05887210626aec91f0b51346e039807100ae1fb43f587cd0f9635741e5828f03c6079468d86b69abb01cc02c86bb0d72172c23f84ee9a77024c048873b0dda1e0a2dbca570c3a08f469d85b70c8a250c411894f1aba024c04887f90f0a1c5c6fac6711be312dc52345b78d8616dc52d4def86021d7a6e6c4930af937162118dbf81d630726aeca6714ae34ec11e861d0c72024c048807300e2371452d85b70c8a250c41189ab1b7e024c048805900ae1fec3eb87130e2e1e0269dc23d14ae187469d8a671b8a296c6ae8df5148d34ee5238d3b0f4a295c30e823d14c61b2c32289431046253c4a2881912e237ba6accdcd148d34ee3d2823d14ae187469d86450d821b0c3e58a5b148e2e7c5258d590b0e37c42b18a4e9a77250c4118e05148e34ec2ac855b0ac6292c6f88a4e9c0f156c2be4e0594b62514701c819126e38065238dff8a9618326fec57d1bf7124c5234df983b61e5a6fbc7170ce137d632289431046253c6dc4dc58c3a1b0c6e24df18b6228dc52380e9047a18e452b806f00b2015c02a89c30ff237c438985e90b461f3c252847308ee00642f1879707a2055a6f8c61d012602443c387830d021c5c51d8045096e19c44a7882311ea250c263864509061b2c2d185e914c5356611e8a570c3a35646ae86451a7b34f44a14d5d94ae024c048807300e21b042db87a51ab9356611e8a57012602443fc84b71a76208c4a18b9d0d821e0c38b8d59103b255440e89250b4d34d61d0837a8b6f1b2c69a87fb14c503a611e8a570c3a02f40748a370b6e292c523855b0926324a6becd03173d16de05e85b714c618742d8859514be1e6c4c5898d104620644d589450c8a1b043618a5b1baa35f22dbc61d0d9616dc52585b110c6297a2dbc7b71346206c48b8ddc81d316dc0748df09be70e9c3d74df194ae187411e8a631a4e19126f7ca571b9a296c6f0c54b0e321d720d7c1af0c29373602c80570c721c4c52b861d012602443c187171985218e681864481d316dc43180ff047a295c30e86391bc203a46e68a5e9bdb1e8c5b786449bd7156c58a40e980aa270c3fa87cf0b2a03a40728017003202c41948dc89bc337844318deb0f9e37a602c80551bd137ae07f88631bc201cc037805900aa270c3e7859501ca006405880ad09e2182c2f24dc58e3637143eb4de98b2a17da6f3c79f1bcb262c6f1c8231356221a6f0ca5714ce218c07f863900e2016402b80551386378452f87fb14b61c3c38d87d10372165407480e5002e0ca4056829107c6290c3088c6f1a29378668185b7047a295c6e9c61d0c8916de43180ff14ae1b0436586c314c6296c6e987fb0fa216542db4ddf89e217926edc4290fb5374e43186c114ae1b2c53186c314b6373c049809100e601c46ae4dcf8fee1f32431c0bd14ae0f9c4318a5f1b9e1b0436586c314c6296c6e9840f1486372c4c6898f1032206c48a88df1bb6299c6ea8595149637762ad857e9bb70e4c6ecc4291baf06e422b4dd58fee1f2a6e9c86314be0f9c05e823d147e0e346e8cbad0695373e4318a5f047a295c30e8dcd8c8a251440c898d1b970e4c3d049499a8a124c5fc486387ce03fc31c8a5700aa270c43189490d821b0c52d8d910b2a03a40728351002e00640588dc98c6e1e5a410c82111c937164d58823128619126dfc7510f0925261f380bd047a295c30e864512862524411881d123e253c4608a47096e19d410f85a70b5a1e340758349175628fa6dcc4b71b1b1cac3384bd18e361f5a431c23d14ae187453186cb1b2e268c40d89470c890dbe2ad8bd10afd08f652b861d03d20dbc40c885d11ba254467a8a5f1b7e36e451d81f7147e218c192835f06b602f41f3840f14c61b2c6c68a37071e36b4075823c9b1b16c45258a470ab6124c2c08bd199161efa431c61d03d236e451d81f7147e024c048805700aa371405e8dc9146e16c408b8a4b148e156c249858112262464411881d12fa25245e8864306b61b043618bab06f2107c6c68a5b043e1f1c4314dc99476371405e81e9071e36b419180eb06b60f9c11ec379084606e41c78113047a114a6e3c1b9008a0e3c0894dc583d233aa6dfccf514be36fc6e1c39d147d370658b8d969b7f07dc6dec3a1147536e6048808d04be09a410f8681168a296a58bcb17128d36861ce8da09b37152c3ae4d8f8a961d8a6b5c091011a35aa67accf506dd3286395867290c736c43c1436f94ae267c1b78a3b1b1e297c6cd8863194228dc0fb8a3f07ce0e043d0898f1036237c4c58823129e18746cb8a63081e290c0dc8db89b77158c69c4db988ae11742118429060208d45338a5b0fee1fb46d8c7170ce532860fb839b147d218e1b78a3b1b3607dc51f8863073628da431c36f147607dc51f81e91b56363c52f8d9b0702) (q (ReplayFast.packedGroup 6 0x39cc3c1867b0dda294c52b861b1b71397e7378a6691f7158c72f48bd9322248c69c460f948e1fd43f587ef0e2e3bcc52d854b0c1e1ebc25b85a7124a25dc47d8955099219c4022861b147619fc529460f8702291c2a584230372183c49e893f08720e744718a43117a28fa779c7171d7a3bc625b8eef8b4e2494776c97712aa19c2775c6fd1b9d3ba62a58ee78372185a772c7990b753b8e33e8a3a9dc318443ed8edf88961e8a48fc91f135a24d47134edd86461e5a76dc72b1ced3b662b180eb0b52247c4d689351cc6262c2d88d4c9d97185c75bc93f1279207e21c881e9d1f1b143db4823803205546ef481f903e206c02c805510461fdc2fd85fd0ada3a3c75ac73b0fe53a3e744807100ae0a440f281e30f2d380e361864497132e2434e4823903e206c038806f00ae01543f9832b07ba0f7c41181591c2e005c76c8796904717440aa88230f2d380660887c09af33544673481990321b0475b481f80ae01543e3881f064a108240fc7c700ae015440f84209ab71b54321482380e601c44ff89c3167e1d3240fc05500b21f1c2fe85fb0ada298c1f3881b0fe61e5c38b881f14be1eec4ce899f104620644a7898d1ab618646b38376903f01cc03889ff13861fe460e874d0d622cfc05983e4903701bc4ff881f1d6a206c52d8e8f14be380c1ce83231d5235e43f38c1d1c0203f449b80d910320d744cf8eca9af3380c1918e8f14be0e7475a881f1af201cc038806f00ae015463385950b0e18141ae835f0b9a107c3cb84390fda076c1f28ed98d620a42701ceb51af2016402b80550842380c5218c730b9a17ea701cd7914c6206c52d8c1b1c06267a76bc38306893aa6047808d075216c47544ed58a96291a769c1e90c893b463db86d514a53b3e2ac87969d9b247c411899d0f753b2e1f38d790f76298a764c3f50f753a3e40d8e319d1e296a707c05900aa17ea6a7c3931c6228dc07b80df1c1d206e6bc8eb510361fe452f8e3f146e207c6a78a6307020e6c3cf8a3f1d8f26346acc819133e339a6a7ca631c7e28dc3cd898d1032267c6a78ce7147d353e19180df1c760d7240dcd7914c63ad440f80930122015c02a8d4f14be3b1c33d868114a628ec30d8ec90f7626744d188231036253c4a38d590e761fb43c184390d82107c73c8645147e07a46d04ec9903e35e453183e707fe28fc1ce8c67064616541ae4ec7812602443d687850b621c5c75e8a37148e06e425b8611189a19c26a7ca631a9e1c5c75e8ec49a9f024c04887830f361b046a74ec58f36262c411894f1be93b0e66f89349d83253c411899d0f6d3afe52b873b0f053af639d862314ad3aee3608e9c9d73206475bc99f0f6d35e640f807300de35e275ac07300de182a759c3ff1d4d3ac65d1899c9d5f1d74756c9ab1d5726b44b74ea981be04b2753cbc30f753a963db8ea397861f5a750c98b131a208c40c89ab133e1f5c3db87170d823a7e3fe87829d3b353c3ce4e9b8e4239da74cc6811476291c022838f0372184449a89371272208c40c881b1356267c42f87db0f76044421183ff01d6307451f4e978c223a563dd8e93981e24da748c3a3025525164a28b9c9d1f39945234e8d8e32188c3384e659cca37fa5c7c635171d3a2e09785c09d130cac1ee4e8788461fb26fbc4ad1bed39f605e8e7c9d0b108c741875e9a371fd43b187610d821c5c38c8d1b14ad3a0e38b87ec9d0303641b04e7f888e184273ec4830b4139ee72787969cf307dc5ce4e7798e21f5a73acc85148539ce04980910f0a1f0c3c04e7187be290a737c7170fad39b64a9881b1cd726c43eb4e699bfe30ec49a4e678d82190a732cc6b0f35398e7138a369817302c4bf4e4b8ce638864d88d339322254a5bbc1f706862fac5cf497d9a661e8234cc92b12fa26ac2df878f0fae133430c86990e2e1adc52b4b5d80b201542fe481f80e601bc305805900aa17f403780730c0a172c5258b5d1c42392c40f832d0646297c3c989ff138628fc197801d1a0a156c4c5898d1046206448f891516ee169a730c3e90781207e52587f5103e1fd43d7855b1c9219ec5238e5f94b6397625b8e5b8a96169c72cc91f104624d4306481f8f26292c2ad87ab0b6a11241d58a471476395c7228a530cc6198437e84830d82296c2be83011236363c40f89789caf015c4e181d9042939561918a3e9c370d141958e1a9c97388403780730c0a17347258b5c9ca7048408e80ba9ca3208c4be878e9c9f005c00c86369c9b24844d0897e9c971e5c525855b13fe270c725862f0c62007452385b5096e169c48f88231226377405e80f7017533fe67f89149c97292c724ca531c8f291c722c55b096e124c2d38e4396b615f2718c08f011a0e041c9812b146d2d765258e3114be2d74047808d1c7e28dc09581250702390605e8e189c7f0e4c71ec1b90f3e1844635cc6b131d38c6039806f00b20154718860b0fea17f2718ce310f6138ee1f387ba99c333846ee4e3983ee0d2a71bc1f717b138d618082449c6301cc037805900aa182c2fe87f51c6238ce6338a3e98f331e448f4e31949638be7158e2d874628da715c0c91bba245440c8e29926e389e0dc861096bb292c039806f00b20154075860b0bfa2d7452f87f51c561ec451f8e2d070228dc0648ddd122a06e440c885d02192d76075855b011e02345ae85a9017a247c7138823147e) (ReplayFast.packedGroup 6 0x26444d08953133e19c438b8b3e927b12dc5318b1914ce06e43088939126e24f44c889a1127e248c4cf89b50b5a339c3ed80eb195228fa58cca63012602443fc8b870f0e1b0458c89531ce523f640f8a5b0c1e2d7440d88fd0cf638b45338e338ff21eb2716c81f14b6206c3078b5d11fa19ec52384b714c6024c048808f011a01c403987d51c5a1e0438b87510fae18b44d889ab0cbe26444d68599124624d42d6861101d606e478a4e2d8d821bac52b872b1d4923f65318a530c36291c25b88fd0ce225444a989a11322267c4d887d714ce2e1c39d8b4f9a6e295a59fc09301221e0c4aac6c10f6d23f638b8b8714ce294c30d8093012223f43c08a470d8212dc3db89a3133a267c4c889ad1342248c4a989ab126e16b433a87db0c2203ac10f8423037238b41be48fd8e2e2e1c533872b14ae294c2b6807100ae270c4ff8681147623f45a786c10ee21edc4d189911c6523f65c38a670ada270c4ff8059167e18cc25285a101a63a6451b481f8c1e2d742b68a63103601c402b89c313fe01643a9895511fa1c5c38c87211e86295c533881f0fe6290c21183ef1d22268c4d2899f132225dc4d088f912a625d446e8ed50f663d1c52987150c362d3c7828793167e1684055837b1e9b37c47a4c21f0ce93d1e2b6807100ae270c4ff862d0cfe291c5a78a3b0a961b047a2c3010ec53a46531881b11fa3d0c3908e0f14cd2c3e60d8a4291fb2d744aa8a630c1e15b44e189ff148e152c25b8f4514a623f44a8894f134226b44cf896f11ea3a3c3ae8f0514ae1b043168b0f0cbd23f652384b71e8a294c5318b5d0c1e25542b689c313fe19c430c8e911342267c3db88fd1e921b04587c67f0f2e19945878e569d2324847484f4594c61b5430d8ec10ce13a46047808d0ce21e24523854b1e8e16ac51b80eb1d213cde30d8d5a91fb1eec7828a4711fa23e42a5893f132225e449c876108a2185a797c96f1e1525565318b5d1036164c2d88a37148e152c25b89550f123cbc7a18671129e26b449a8ee69e5f024404687a90f4a3cbc4d1899111f2254c2648675008a087c79b4f2f8f6e3a3c36086d51e5e295a4aacb5d148e12dc307854b0b6228dc2ca859314c615b440d805700aa3d1c4d0899f12aa3d143d487a51e9219c43908a67103e107c6738a3f1e970c8c1ae4f498c32186c3db8cdb14a53d1625b8f431e9219c24aac94f12aa26b44bb893511ea24947a24f498c32186c52987b70d82199432f867f0f2e0c8c72b4f4791ee248449b8f45899216ac08286169e871c5c39087eb14cd3d06195837e9e7f1b542498f3d8f6e3cee645857c922f264448b4f399bfe296a79bc2671475251e4c8894690bf264442f4eed9dda26ca79ac6b50bc93cce4c888f89e5301c402b89c313fe3ca2798c16b0c213cbe529862d0cbd2d3e3cb86b70d7213b40f18b4e9e5b00640598dde9c1f306c7074f2b8d6a0f92794c1e5167e0a42793c7190ce13c965ea87969e471d6422d4bd5938627fc5ea4f2180de01541958f1f865e055a78cc3ff06893b1630d86d51a8938c619587969b3f270c4ff8d9f0f2d383e40f8a429c13108c3ec469981660f7a307c60f14be1a647184bcf96d6249247dcbcf129d1a6634c88fa96b32f9c3eb46998c1e297c7078a4f0f8e1f0c3fb869914cd23ee3078a5f1c1e206c5ac8a670fd61c5c3078a5f11f6294c30d8ec496b33c6c73b460f9c1e23ec307881b00ae015478c8b5914ce1fbc3d687eb1e3e1d947044f1f8fd61fbc38b805700aa3c7c3608e099c121f3278fc7ad1e3e1ec2719c9471cf238ca78fca5b148e1a1c2a583ab0eba28dc78ec975037225dc49d861696b3383c78c88fb0c1e2d6452d8f1b0fae26ac4d689350f620e8c7314f1b8126024438b87830dda39c63958a5697771e3c3eb8bbb13012d665ac83e71ce13b561c0845708aa06e41808a37075628ea738c7b107020e8c1d08a37147606e4180845d11cb239447389410c212d663a9805700b21f34360870f1daa108c2148e711486385c1958b5907b93b5639087db136625dc4ba8ed50eb93c667078a4f0fea299c3fd8a5b0f8e158c523854b0c1a24dc49e89a1127e24b44da85c10fb604bc7384f178daa348a78ac125146d23ee02a805911f617ea789cd5118353c4621183769e1f0c9465f4f0d9322248c2d34e758ca21e5a738c423085239d24c7c483192d1a663cd8563131a263c4c589a1132226b449689b10d3123ee47d8a469a9f076433248fb91f6297c3078a4f00aa01646a785f68d331a642e087db062a04bc21183b91ce13abe38d8eaf17a13c2e18087609e1326cc3b08f0792ee25d247dca4f17e623ec5234f058906291c781c4b70a961312780c3250f2d2d3e5a7828e992f1e6c64b857c9a9f158c69f87a31a0a353c51f4eff8ac6397277ece6514b53bee19487969df301cc02c801b03ae13bc35e4bf38dfa024c04887fb123719ec3c3483b92362fcc1a2482f80da20ec4cd82ff105e014a77bc7eb0e2e3bd625b8c869de71b0c6e94ee58e4212dc67287d69db3005c00d857699eb295c3618cf51ba520f641e806c9ce71c5c75e8cc29bd303ac091460f949e023c046805500b217dc2fd8de91db2183c09185b10702291c52f8e5f8ac634fc3d0460f903628dc7728a5f148e158c30788fb0ff6299c0498091096e169c492892712ee24fc4aa89b51cbe)))) (q (q (ReplayFast.packedGroup 6 0x262441448e993362592473c99b120522664cd889890f7266c43d484b9336212a44bc999112d220e4cc888290a7266442948a39322228a468c9a11ec9140e4d0850288e3268423848cd934224b245cc9a1119921064d68840916f26b449542ad91ce0ab2422c8e7108902a647380a8916b239c468486591ce219243bc93f10ed20de49f8836915324fc49848a7927e249a16dc97705b521be4bb886e83a725dc0e9478f930e1e3a452c9850f1d228e4c0878e9143260c3c745039216140a238c8e908e121de4758470864322dc1904875916a0c82439c8b906410b6e45482da90e3229c16d42ad914a0ab2437c8a30559211e45082ac83a721d40e9484590ee074a420c87303a5064e4378192907f21c40c940a9908e02a241bc845015101b6420806c906720fc0364053906e014a418c83100a52056419805280132054004481390260022408c81100112036406800899a7186c6694e7b816e39ea796c5751e59208e2ba8822900b00944024f718c363dc27f0c62d1fc13be60ed8ef886db0cb41b64ff78e323312625c623189530be1928c2e8607022418140cf8046033a0ffc02503fd07ee01281fa83fb00940fe40f3806a03ca113c037044d12660138498972f009c5cb4497804e125a024c0210091011e01080468a9b022c2a6404b8042012a066c02301993da60488ff69a77024c7b44d0b8fee34ea684c02f1a1515560178d08897f024c2aa4041808212fa260c0410981129e01784a6809f00ec02745578126155a2a8c0930aa1154e049855281c700ac07140e580560392073c02b01cd0c36048830c86230244188431381220c4a0dec08f037906fe04781be809b00ec0264b9985362e6207ec03d01f9128e01784a2861f0244187421d805a08720ddc08f037508c601f8230895300bc25444a5805e1292255c02f0955086e016821a842f00b410b4219805a086210ac02d04293ede0158fb69dab141c76a441d805e10727fdc67f0f653fe6101820d0521201630d86250c4e00240fe8805133221e27fbc2af061d3fd60dc838508ad3fce0c085fd1fe301942104fef89d617727f6c4eb0d792ee675687d892ff26844bf8bb89fd713ac35b4fe98a6e14ac3c24fe78efe14b43c34fe589d614e24b0c97712c13806700879e9fc71ab42f148bf932222fa4aec9a112b93f8637a86b70a0e197a7efc1a107bd3f7637786f100cd3f6e59287cc9fb30a141ee4839907201b27ebc2b505213f5625b8f9a9fa7144c3324fd185520d0a7e7c4070f753f360628407068920d6029893310693f2e2b185a69f931e243214fc78d8a1ee24bac97512ee24ea7e2ccdd09913f0e607892091f3264447c84c89f2f3e5c3ae4fc197a22f0c7474fbf8e422b4a7dec61b159d235646a806c901320240044caf995e0f72478c98911e13eee48788ef933623ba7dcc6c315a13ede056817101cd077e0ef81dd07b93ed63c9862d0c620a441ee499f87ce26844cf87b89f670ac41ee4fb185ca0f92595c54d165601b27d7c28d07b93eb619283dc9f571b14568469986661a627d4c2f31f4f087c12f4fa5835618527cdcf9b0ce13e8e33f87ae9f431b547cc4eab8eba253e755894e9f3f188c5684f9d8ac62b327cdc7890b553e663af8f978f723e5660789709f270f941ee81731699327637986b88e1b1c0464e470b8e1601943864e7b817239ea7c8ceb10ce5254e4c889530ce53e3e03180610e1d3e362b685e90f9e344c7c5c5dd058205cc5be80669f1312dc7c3c79b1f0b387c2d64f83934624e479887ba989f313c4a94f81860210a422a4e1586561e5c1ee83e3086e38527bfc2e905213df62f985f100cd3dee30a8f798a3e169a7bbc06300ca10627bac1a708853dce2a587190d8a1d727b8c79d17c619d27b7c35f06b605f40724f6d87de2aca5c8cb911ed700bc3314f698a22154268fc61b1a3d3d9e3408df29ecb25fc3c74f63898618327b0c493157d3d7e102866098db00fc6364f5d8e8610ec3f64f5b8d023d661d087ae9eaf1d0c7aac43f0fd93d4e015802f0b413d465568aab155e37362ae8dcc9e9f07dc24989aa9e8f19ec3334f438572106279cc4390fd92fae0fb8beb1cf13c5651580809e0b177c2f0847d09e13bde0b985e2981712dc3c78c0b0ce120e64cc883897d72fac1a14ed588e613c2669c67119a6190a74cc02b02fa315a726c78f1c9a169a748c02b005e168a6fec8030fd52d7603680f3107e25ac42c494593422512491c60f0bd2207c4918a5e967f108c3f94b19862e0d0a4d5c57d17ee191a491ca53122b292c2ad8dfb192d23f621c837e903f207c4d587f50c1e206c3f7842311fa296c2f48a4b1632156c491895112a626844c88915167e37f4529492391fa296c40f89ab0fea206c3f784231e862c645ae8991124538b66f885a69a3707a45ce4b5d967e294c30d8df4967f25cc46f87f50de61f341f38ed50f5e19fc5238a3b0a960c0468d49238c1e207c40d85e9149623f452d8b1913561fd47a18a4712461fd43f7855b00ae015425b8ef70b5619dc52980eb043e1bcc3e68439175610624d5c8fd14ce296c39089aa9633296c038807314ae1d3438c893d14ce26ae3eb89ab135a24d479c8a46927b1fd43f548fd8c1e207c2f48a4b17e6392240fc81f14b62d74531881b11fa16c451b8a47096e24f43d2867b14a6186c7138939126e) (ReplayFast.packedGroup 6 0x7d41f582fb04e221ba853c4230ac60c5c30d8e5111a222ec4d787db137a2a52852c5b1211541ce2b1907315522a04553907b08521f6c4d889b519c6228c75b85a9062a03ac1bc8e271425428e0758378a0f728f45048a3f139a273c2b1878b0c3e188430e8aa108521f6c4d889af136626d467188b9119a3c1c75b85a720f618447be85bf0c1a17040db829909ee428609d8b3aa0f728f450489cd0f9e1f2c1f386c10dda0f041df8aa3027204ec6f7880d0a4e0b4c41e50738ac60c5c83d9072a13f23448385087a10e1f6a84ec80910aa03ca84dc84d106142662a584c89ea3022c043861487770eec5418ab11ea22a5a84bc8cd210217027a8d09717de3d4284bc61b155e2ab42ae81f7124224dc2d38aab1ec626aa527ca4f002a0044009890aa12b0e2c18b855b0f3e26344c5899517de234466f90939d6e169c847d0770c194236728905b931634121ddc3bb159e278450e8a9f15b60c5c2ad908d17de2334468857f0afa16fc23780c309f2423c2d38cdf126a183428e905aa123126400488f2a11f15f427c857f018611bc50e89e10a46416a846c55b062e248449b85a70b5218343088189211a3944489857f0afa03240618461098613f424c88ed10a603ca846c60d0a3e28744f0846d20ee244c45b85c10b7e04ec27b905b8c4e188c82d507788da15fc2be80c3098613f483b43bb87762a1c5668a9b20f7158c83250678c3639421ddc55b0776247e544906515390eee2ad9067150227345048a3d0c360eec5f788cd11a215fc2be85c10b7e0c7418f8495091a04d4403907b1092169c48f80cc877728f450489cd0ab6248449b85a70b521834308851f03124234489891917fa22dc2e085bf026a04ec23484f7114a0c741db83bb1012203458d89051062136417a81f510dd42362be84931531419e2ad831720ce186c4528bfd0ab615f42498a84a1170e8c3d85065862e186c8325089862e2342843d069136142165448c3d1539418e83189aea10722dc4ad8d190d3942062d4861b031a234409e831920ff2034435486f8d9e21ba83ec3a30f5d41ee62c85230c36234418e880d120a20c426c90798d9e261a83bc49911da189c4035075914e26d46ed5073952a4154838c9af1bb541be1968230a0db23444d7506b8d821f2a834c61b1145419e30d855d062e41963c788c51379418e18b9054a0c32b9461e8a88a0bf0c5c5f78c5f11a20d1c58c861f0c42032c06183f1100e20b482ec4950af9416e26c880d1209416682a898ca0af413c3ce50558c36234261ec429187a26f2829c869163541462b185a8a09f0e441c38a80a09b33b44c549bd87d226f2825c27f0d7541261468f92a08f15242a18b48a08b30446cb50438e1a019c820c4a10cc940fe17482ed03cd40f61468fdd0d7140ee7ee86b6a07301fc29790378d7e266414745338a6614bc240503580ea01e4302503394f23dcc53750318a5612fa650c623194140a6814902f95ee1b2c577502d8e321a6a815c1a102ad40a657b902115dd409e0748a52a04b186c3658642a047259449690218c3a190a803d00715e21b2c5744f6b805a3daa802c00f0c5a281c802501f8a96011426446098a6e182480ec07b0e9d406e29b874f00f6182a80cc02d00560d7a80bc6350c0f0c9c3cb46038c0e01f4301501580f201d430550138ed21dc435b50118ade18cc3cb500f834a03f2806c3270f2e076c1ad500b86ba0d8c1938216a013023402750078d8a1b5457350058ada18b424f84ed0b461adc4cc85e30dea2c12801c6330c6a0072800cfff0bf6166a7ffc5a102fe166a7fec3291ed315c43cb4f6580e601bc3024a079036179c5034a3388e6126c50d4a03802e0ca45014a2f9d921edc36a8a9e94570fd436a8a0f144f323c3dc4a23807a00fc1be4a1f80c6055a50dc6b713321c5250bc6651313075c4c44a13874629aa507c1f71749282e1d18a74940f172c2f5899900cd280e06c89ff86be0d7415e821693fb062441c49f38ada13b427285cb13bf12942cd49bd862e0e0c4dcc1f7068526b6196832f127d2686316856d093e266e276848093331adc15a86be932306e41c7845c93130ac410a498783ea2e724bac9750ec500764f5801c9307276c4c1498193e626024bbc9ef12ed25ae4fb896a92cb279c4b2493f93ae24fa499c9cf126524c64e38930925b278c496492b939624aa493c9d3124d242e4ef890a8103270c04049079386241a481c9c1120500ee014803a806326ec01848d9803e23624c2c2dd1ed1013e014804e809b00a40264049810a0122023c085008d012e042804a809300cc02440478066011a025c033009502064de8080802b0054040401380260202008c01101010076513801c9307285c00e4981945e00724bbca2b003925ae519801c92cb288c00e493f94260072499ca0b003924c6501801c925b287c00e492b940e0072493ca0f0039242e50d801c920f27fc00e490393fa007203bc077003901d603a801c807f00fc00e403b80760072018c031003923664dc801c80f301e400e403d807a0072029c8d900a5002646c800891032364440488b91b2222a415c8d91055214646c885080db24cc03648139266204a419c96b106520564b58814902325ac40848eb92d6241a458c96b116121d64c48874901b2624406487d931221f242bc98910ad21364c4884c9053)) (q (ReplayFast.packedGroup 6 0x453c8a58d62a29f0c5c1f9914d81960d128a5c9af117226c445f8947140a272451c83170b7a10a41f49053068a0f041df806b0186071409f886b10da21f444e881503fa367413c5053936e20844d788b9136222fc18b842907d20f041df834508aa026409f82c720a5452600a8011007d451e34e84fb0d41451631686f70cc9450e02284caa2831b5c2a4875ca2730c5c21483e9227144fe0fb8bad163143060fb864a9f1b04042de8f8d21822c0a89ed12d15f544ee1d18a7ca1832a4c1c18ddb217f26dc41089af117226c445f831708520fa485f4f8d875e3e345338ef715b13e367c690c1150d44e61a283c108aa3fd422b809902c60bdc067884d10793e2e3e787cb1f16177a89acdd315a1430618b85bd21813e361d791351def17a43e787cb058215b47488f8d1dee1bcc383806702e605f42f185a3226f14bc76a51358bd21f3c3e582c1075e015420c4ef78bd21f3c3e582c10ada3a447c68ef702fa019c5be85e3015a40aa77bc2c10ada17a474885a30a2a129403384731ded44ce3118e50a26322d44db512f871643d618b90f48af70d1c3c4857b0c8d44b63908d14a2572c6c04f880885eb3d842c242ad88de26bc46689b71a3218ac26884d30d2a2024403882d16360fc40f982f5055944a628e84d8a24f152c78551258abe158440351239bfe29e2890c429223f1cac3ec511d8ad6203288dc429072230da88cc6e500a625a288bc42907d23fd4505511584f2227442751138d86152c757511193220e8c53f510f8e3237ba886c629221715a446851098446088458e510787d20d12882c1b70c21440e29d8782a20320e447650ff8a8a183287ec6630cbe0afc10a50fb8dfa1df287ccd0f0aa143de1808454a1eb0fc4879c1f3068543c6180899087771bcc1dd8f7d0f9542562b5856902722c72849c54b157d4186578854b15850eee384862d0f9a0af415986650d721af424f85311a1904061dd863920c2040456b8aa7145a27c458183171bb6423e2ad89b1136a245c67190931145040631c8101211e2c044fa8a31152a2b6484a8aa8a11f040484750ef994e15f2876cb57131543ae75b860ca11f423c5528edb1cee2a8438b90eaa11f0c5c8478acd15c2156c3cd898d1316234466f8be50b4e19a43eb508f862e18e46ed8563136226d448b8ce31892228c75b85a70b521e6c01c8241211e2b52875c62d0de61adc3e590b58f9a2df4872410182022b64554855b062e434c87390b4a1c7233c49790879a320efa080c639210e439c8718aa115362a742ad8ddb136226bc4da891719c6233475b857f0afa169c2d485bf0b821834308809708c2134409a84c302021264066885111e5438e87390e3062e2b3456e90e98ab62eea871c31721ce158c5dd90e31585439e31686f30f961f3432f851321cb06042fb50e38ac641d625b90750b4d43264088858a10f19ec8438a9b1cb743245518a990ab6396a843c67b210e2b3455f8adf21c3156c77250db977a1f5a843c563062e19ec3cc863920ea169c2d482410ac600e425b8abd158a1c843eb89b1136a245c4518eb7211d41861dd9061210e2b8c5538b030ac6436c3d685b108520fa453e90df8fb63fd486ec821136d436e33d90d995f63b945645087a10e2b9455483170ac6299c4fb90d321b242d657b8623216a393286cc62d0de619843e587cd057a3df286bc9390c2143562a08b48a1a719ec57e8e5d1595434666f89351bfd421e8438a9d0ac6433e21490cd8fb626c467190cb8b4e432625b8a98a18f188c77850c58cf61982861c30107061152843c3170af2421c54490c188520e0c1f487db136226bc4db88bf1172208485fc34507823fd422b81630132061c09f80cf217b21344355087862e158c84389c9140a10a41f487db136226bc4db8ce3114622e441085a70b520efc1e08ff508da074409c813b21392eee311872b177542ee4d787d6a10f158c18b857908520e0c1f487db136226bc4db88bf19c6228c45c882116320d142d385a907823fd401281eb012e00e42368135210d418683090b995522a9482790a6a0c341845808a9515ca0e2c85bc5630f3e262c66f85a7216b12dc56550b3831a171a830d061152241c66388ddaa0c341846ed89b1189241c48568ae0a0e326c462490ad136e208483888b918be0c5c2bc89ed145210a41c183e91fea0d141e083bf1632115409a813b038a07cc17b80cf1092225c403862904f141ee2b7849f0901418618b906115222a242b1907391a233ca830c31720e223442b1907315c10eee1d783bb20c22a7c577907b15d6376c4db882108520fa47fa8a750b62282c3d850b18c462b9a84fc72b15cd41ee5459073a09a42b2830c3af077641cc8308aa7152630f45815061a0c22aa454089cd141228f45528a9d0ac641ec3cd8e77131a262c46688d119be2f9418e831f0b4e16a43ed8527032210bc1dc883d0b8e11a440650618c36427c83050af886210bc5a4509f862e158c728898b213e2c048568a94a13f0c5c2b1909ea15b0e2c3ce50ab937a42a65b68d04a14f41343ce508582021842839d073210a2b92843c0cf1022213a839c56320e6108c8538aa716060c5c84350a78846158c8538aa9150227345048a3d0fb641ec4d889af136626d467188a3119a3adc2d3831d063e12ec40689050b7e18342e0852309ee04d441884d910df) (q (ReplayFast.packedGroup 6 0x27b457f8a91135e23344d888bf062e453c6b18ae10aba23442df85c10c32133409d8139055a30f45798aeb0de61af435b89890cc21da44004d639bb608d46388a9115aa16f46b151fd8c3219ca89cc575065e1e5a88ac54b228508d66ed91fd20e22a445709203070629745148579136e20844d788b9136234cc45f831721ea10a41f4850322720f041df845516320d140358135027607ac11a80cf19424452902caf30c3a2baa901c9b71042480621491ff87d23fd28fecddb18e215e42de8a91217f0e0c85f51fb8a8e1b1c3ae51f9865a47de31a8796a3eb0cb45ba51f387ce369a8f8c1350b8147be46685c6a3db1cac57a51eb808a131a8f4c1a10bc5479e1178376a13305c405680e2806700e4019909914213326664837ca3cb1bcc3e84d6d8de619921f9c31707e635b2869c31721a5478e11c8676a3c3011c264518d84d61ae2080c10123b6463214fc3f70f720a7c1df442f886210bc58d51df8852475a8c6d18d1bb62aa28eecf830fb610bc21887bb0f6e183489583f709fe2d228edd191135d47662828550a31310a48c48c1aa3af0fbc6eb51d5947e004400a80131265474e0fa86e1173947264c69191981e306a8c6c101231a2a548c88ad923922a548c88ad91d92269c75b89a318921e7c58090a51c4e29fa8e8cced133927e626c890900a627e400451cf89ee18328e4c38b0712472458051cd918a26a476451cb831a027c09f51c9a14a29fa8e3c4b7099147162a084b30991470e434813ea3832eb41a251bf802624aa8dec01312ed46ee84d80cea3730e2c8dbc79d236b26348d9cc0f1d9146c64d391af9d6e18428d6c4b70b5946ae2d685a7014603ca8d4cb170f71469e04b85670b5146963168664a3471cac57951a18a8218528cfc62311454676011802110c2043a8cdc4cb148946664618c51021d465e58c90f503d62cea8cac567013e16a28c8c3832321464e0c58610a3233b244d188bf122e299451889f5062e0fd458c914f21ea0d140f580c30ab6381c4518467100e20b48c7c48f15954636080918b88523b248c4cc311339461e18b914f068a030c09f51858ac2030c2bf50cd96d62282834d0691345339629385a68537339464c4101875e040414d8aa9147e2a9c8668ef71535433621490cca30722f44d85181818e044a866c55b219945fe3908aa2a2fb1f3c3e6870916a545560dc8a6a9f1b188430f8808853704047c6829b22aa2c0a8bdcd4722f3157c2b08808a2ef18b43305175907220f44068489105945ce0ee828ea2ab2a4c1c18a930b7a429c57f84290fb626c44d789b711722084281915485373e3414d81008973032c061882d1062201c41482210092090a14dc29b152a0e0c25c50d387d2319225cc317097229fc06483e9219119ae17d882c89732a5425c8b010ab60e8c3d78acb0cd607dc8698aeea19320ec6ee466b87d20c5c58c88c11176230c5af8f07112639445fe866b22ce2bba335c67b15fa0c042a5823f0cd61d8225cca65146227d418b85bd07161e7c4c6899717de317c45c8821229e43d41f48d65068a07ac06191730972140c09f83c089730e2c3cf898d18be0c5c5328a3113ea0fa41a280c9018635940f590f5229e262c66f8425084e45842ad85a90b4e03cc25c90c8a2e721ac436880d091220528b7c5410c19133e196832f12d50a6e14d84cf22de413c548517198e21f6a8b7c383099d45b627586bea2d702140448246a2d304bc2ef5167892615f43c48b9e859b0b3416b823ea2c31e7c4c68bef22c1459623388d0a2c720e441684950b09458641c883d105a12248ae880ca0bf317c62c831703ee15ec82f515d8ac2030c4be44898abe12242be44cf85364574267515f8afa18642418664a2bb16f46b18ddaa25731843064d63936222fc87a914f062e2f244db8821135e22e4624842907d2140c22a83c1077e2c641a282f7038a030c3cd813f14522276435886d101a22748958278899f10a426787da85370a6c1c18d629abb35740914beb862e0fa45f54d639ac60a6a8abc4930c95358e6b18dda974f04fc5d382789ac7455c2188d62a2b7278c37986fd13ce1c6c4f551578b7a455a8acc21f1941455e4d889af117226dc4109155917e453c18b8bc908520fa461e8ff508aa2c641a283c1077e0c0417b82fb03d6030c09f886b10da227413c912b101a280450e8a2522a70e8c8a8c67b0f5d44ae2af8629114531960648ff518ca0d12458c63505061ae214dca05139228e418b829b08520fa43ed89b1135e338c45c83c1077e0b4c8a8855b1146169c2d481d10a4e11b489544cf936e20844d788b9136222fc1f48429140a272451c85bd1632140c45884ce85371f5c4d88ce3135e22e414d843122a30c5c1f483c1031a414e2ad85a89ac726dc410850387d206c422b429b8fae26cc78389af1172272c51d83171ac60a641f88b530f96140c360829b04e21d7c54686ed151d22c61f88317053a140e21483be899f26c445f914f136e20844d788b9062e10a41f4905308aa0f041df8b19068a01ac04c81c5027e21ac436887d101a22c440a81fd091a0c0c26786d70a92140a6b1c7d7136a3adc8828d62a297156c4514d638fae16f46b189b51d6e26bc45c89b1117e272451c831708520fa41e08349013204fc436881521fe2a126b1cd630fae26c448b83411bb9358e3eb89b1117e) (ReplayFast.packedGroup 6 0x38a93ec0bd238149ee93c83be96db03246a18b6d068949e60e2829d04f149de45e89a2a4eb49444d25273839207f2938c0eb1c23156c7085199804600841208bc923322712937c11110ca24a2936c68b0cc149ae43391caa4d3267445b85bea4cf1e74876c55b21d9499645a89a8a4c704ec09a80cea4c32ff4452525f85f21152697c3851a5d4976699925b99c64902779c1f71de52fd65fa8580a4b312dc55e52579b0e495664d8bd0a4a72d7c45052519e0e1d7284ec08b2139493e39487d8982f1c1c60b516ba2d607dc528524d891e1312925c62d0de600b40178664a49300e401a85aaa48f014c4885245892a1b5c860524387d243da080c9bd15b5013e0278aa923120402920c4b7191b3234338523f871e477a91dd23b07f220b436d87b687f30fe43dd51e7865a479a91ec9391f0643fc416523b87ee1b743dc50b99d261eda784c487101104060278aa91502040455390b90ff62a8c21483011532152c91d8f090fb148ee3fd8aa30e422aa291cc38f0372116a91bc6d90ebd48d631382210ce548ce3cf8c3b9876262a918c473245f141c25250b9809e42e2916c5df12eb42642d1404f846a2a544ba8383009d46e67498612a31f4734507404fa39a013a87ac67b0ffd013e0278ad91d92268c1fa8a950ab6245c18b83450186453c5328a3113ea15f44518467231e465a027ca9523722c041fa8317068a2b2c87a804f0b6229fc888c1b920bf46c4764404f817a0fd454a8a65146227d47649047134e26a42a285411d6e20848828611009e2d1c0d882f7163525d611a8101160625d482f4fa5896e13124baca950ff62bf4180838307d225d457781f7137a230445d8c5f16be224c66f88dd047e26448888455043e29fc211837d01d60ddc3ca8fa4a43720a44184fa5a0a616a456c87890ac616c43238ae5090617a42cd497592ea2b647d288bb235b337c56591338ab634e27d2ca9507060fa458c81e9062e0d1405e897515b2486c53f87fb15fa0c048998af70de618b433087a50f4e013c8048acb11c604b42a58eb71f4944ce18b855b226624d46ff8acaa2bf10942138b1c809f2a54533899108ba444453f81ab009e04b288ac1b9019d25d654a87fb15fa0c041c183e912ea22ec62f8cdf11ba264422e911114fe06ac2d89009159604ac07591ac92eb15e454a87fb15fa0c041c183e914ca28c44fa8317068a2c6405e81e922be44542f48ae512ea06dc882845d244720844a04975870643d418083e9244625d449a88db0c1a184422a92258a8615240d88425169125d618b88b70b7e39442e0846f0276465c2a484fb12ea1832911c38307d22c640f58317068a0c042b58569232e20442a4884f0c1a033c4a088211321445688a87910ab219942418acb0a9612dc905c5a708db11b4262515f87d20c5c54a8383068a02f43fd8afd06021f0c3798af7222a156485688db132211748888a7f035616c490551158602168c2cf85b114fe264446f8f33222942b618b9132a0bf08d454a8a65146227d4580838b244a2b64856898d22be417c577515f846a2c0c54a8b01244a42b44c68c5f17de2b644c5831724461bf46b281e922be48a62ad8ad89fa718b47e99228a4571524280875ca2bf457c72852298c5a19943308769244f2c4c2515225846a2a545808e3f07d20e2c18b8c43127215e451889f51a0a26344c58c5f19be35941a281eb234e2b2c88280cf1092201c257c4af21a5488e4008100a22b120c88a8acaa44315b42f4859ea43f019c28385e2846b462c11a521d8946199290dc3891a5d48666478344a42f1cd425a8eed1931434e2b285a6a13b02243b050479d923a4c306489d8116411a236ccdf11e908d644e823508da2a1a61ec38521a511b621487db136e2084900831707d226bc45c83bf078226c450289c903a3338c18b855b0b4e465482988a308da06340e8909c846b22740808235152610a43fd8a8f0fb626c44da89b719c63adc410920114d216c461e8a8907464024542854b242d42fe2b188d0987b26dc410920114d216c418b83e9085226bc45c83c1025e15b42f485e30bbe167c2cd84730a5e034c76a91f91255227611a8101217e227456b842913e228b418b8c3d211e1f6a908c55b0b4d461e07d8378913b1fec44e918708520fa41c1830108aa30c446d5187862e2b4c56f8a2513d229646ed855d08520fa44d78c3d11a222e44668ae90c320efc68c85bf04d62bc426686f30d7922762de8ddb136226bc4db88b91042484445f831715a628944f4842907d20e0c2818455068a2c641e083bf21ea0bdc04c81eb113a461a907c54b0ec144363e185dca17f0c5c2bc90bf241e28b44f88ae308520fa41c187db136226bc4db88bf1172208458c834521ea0efc1e0920108aa07ac09a813b05ee443290bc5630b5218540758ccca42b22dc49a521387120fcc87a8b46a41f15e411a81010ff6480c6ed89b1135e26dc45f8821241e484621490c387d2430a907c8b9062e2b7c51289e908520fa41c1845708aa0d1458c83c1077e43d40db82f7013207ac886c0cf1092225c403910d04f1480e9018ddaa17f10a42de8579217e1f6a906d02b0bc5482e804812ca3d347a42ee4235820208d43da87fca4131bac32f42359bb631c454883830469481e3328d6393121af2156c0cb1bb908d611a81011bb631c456a8a5d1452))))) (q (q (q (ReplayFast.packedGroup 6 0xdc602d802b005211041b892e4a20f1e5474889db266e263462f800f001a002c4e18977064624cc19589d3062a0e340649106886310c43ed4b6d871a2db29a8c45b02d611529a7c4fd1c0d4d369a5845702d237729a5c16d1bb91c9e39387d6a6931c5c3ef5347879e0a3a9a2d2e90f26003c02f87cd0fa21f8c35b852f0b9613ba974c00b001e0034974534387de1ee29a0c3f51c014cb669087b8a203440424c52f1805e00b49784d5d83f20fec1a14cc99aba27dc9968cc8a5eb10a497a533f801e003400589c312ee0e1c664533b85161ae26aecd5d0016003400787f725d326044e189770646355c4994d5d9aba4ba499d89f706ca1fb299dd33b13162f941958ddb13a54cee6ae838126754ba66ae8381001e003400589c312ee1e74007800d00164ba44fb871713162f9468a92f4a5d335741c0800f001a002c4e18977062a1d0c3a0873b0102279c311879d131a4ba4007800d0016180485f890aa67b158c58a463b981e1edc5f788d10c7615f299dc00f001a002c4e1879f12ed3576007800d00160c8c4998d5d262b4cb44fb4d5da676110498a83230056002c007800d138625dc499805b00521d043f585ff25ce242c2b18d051c7e262c6ae89c6a67700ac005800f001a270c4bb832312660c5401487ed0fde1d0c3a0873b0102279c311819b0c02069448581230ac624c4728838d17994ce63dc8980a66f003c006800b13861e6c4bb533583ee37b2999c1a703420f82998c123265f03ac829532d8656274c214800f001a002c4e18977070e30da995c1b908ae237c6248dcaa6531d0c3a0808090f3449443c81faa64f2f04471532587461eca991c61f0c42201a990c05d005200b4132826905be0c3a5fac1f709262e7c1a3878917e94c7e1d587b0a63b0c0411f531b87fe0c0498cc7211f314c5e1c28930a5eb0cac4934a27944e0d12974c3650fdd43be0968129160f065c0dd49c3938627dc005800d001e4bd44c090ef160d456e2ad8e5ca1df270c4fb800b001a003c97a898125d217a448589d70ac634e44908ce3119a24e44d885bf099a1e4c007800d001637fc3eb89eb0e2e1cac4b290558dda1ada7b5cd3920aa24827a9d0ef1bfd332619189ce960f276c3c9800f001a002c58389e31c8a24fa583c9db0ab6003c02f802d0c7248748ad89d693870cac005800d001e4bd44c087f5160e1fb438b92e913861e5402d805f262e18040d2890b0bee158c7a989d71a7224945b584b71992275c25b87930f563dac4f1861b1ddd4c5e007800b001a4ba497a898113861fd458387ed0a6e0c5404086050e8e17a44f389db0c46156c72684b7127d2c1e005800d001e4bd44c089c3034e2c1c98ac43f01012c1e3f4842313a60c543c989c11376003c006801f001617fc81c890b13ce0c8c2b1893313ae0fa469c8ce321c5270e195893d062a003c006800b1386242c2b189d7096e34e467189391bfe27ac39d89e70c4639324e1c93d0fea1fbc17787951386017402d805f0882020458385310bc94c4e36a854b0f6e4c464d38eb71dcd4c3e1ff86171d261f0297ad2e900b6017c3da87950bfa3d4c007800b001a16c449892f5261b269c985ceb71c4d4c2685c8dfea60f19d4982c0ef22114c0e0cf85e4a60312dc022854b09924bde66e893b1bfd4ba63ca800f001a002c74889db0ab64ba497b8980a5ff1b5400e52fda51a007297bc32b13a60034005800f13b6306c4d189a5122e3c1c2be92f713c6124c49f52f78f2600bc016866325ee19ec4f552fba30a07e40f880cb25f312542468b3aa5ef1e4c017800f001a017c005802d243a198c360867f13ae363c180892aa5eb003c006800b1836249c19292f399ce24ca978c6c10daa19944f152ef9ca22672974d2e913ee07463ca8e9113b60c544dd800f001a007c0058323065624cc4e983e908521f6c61e89b1135e22e41df81d10781456e4f1915b0de6431c4f352ed8c463bba975c52f0bc54ba602e805b0fea1f3c191832b08314b9e0cd81baa5cb06ec09152e38dc210043e04dd383f2374a970c6f70dea019a96fc0df06b91c4e03180610e254b761f38360a5b716ac96ccbcf0ce94b5e65a84c8a5ab12ec25e8b1ca5a7105420b806697431f343e58415082e2e8262dc7cd0f9619840c08c5aa5a310442098f7d00ce14543e552cf9dee17a43e787cb0822104c28a8066a59b234449052cb8aba351a964c14d0bc54b1e45192c593461ee2961c55b019220ec2c052c18606117295fc17507c54af61ef82b307c94aee3ae8bdd97ba1e7295cc2cf039609da95bcc4107c60b9c7eb52b584221982959c3ff07064ac60fb92a8a55f37bc956cc5912e14aae20181b308b94aa64a388bf254f1914952c78b06854a8e1ce8bab06ee02ac21b80fca54310e41ee529f89f2125a929d2530c854a7610886f70dea0d6c1af817d00cd4a6e310831911452ce60f88b38a53319d410f837706f64a5e22080fc9e23087c7885295880a4a4e37087b8a523188418c88d0a51f0e741bb528d8e421f5c36a8c68a51702fc18d8344a5130ffc1c288bf128e0d2c1a180c5017e1e2c18c86450c8e1b7c3708487167530862cf85a1030230825a2c623168940de3c99036a50f004c00a803ca27f0e2c89f52858aca2022941c4830b35466e0458085233544d636086ed2269300e4bf8c02a50315742e0527f8156) (ReplayFast.packedGroup 6 0x4e5638c8d9586020ffc7cc437183a200ac0168d9480bf4e2499c81d100ba017c005864d0e221e5c1b8837706fe0e8c3d3900f0fdd0dc6007800d00be08c403f82ed05ca1fcc1b886bea7130174017805f005a199c331862d0e21274e005800d001e26049c18753026627bc0e8805d00b600ac0168439083e274c1b08933163e26a441090c313964ce61d0867f2641451e60788dc86e31754277413382661e64017802d27120dc4360868b0ccd0dc6007800d001604cc49583710f3a264c783898d181e4e2400e8301228e1d7c38c896524964ce28a3c00f001a002c099892b27120074180837103a200ac01683e706c224cc1ff879d1302264c9258f07228d4e26007800d001604cc495837103a200bc015802d2712199436086fd13021e744c68c0f0f722c7c1f38361139d4e2631689e7001e0034005813312560dc40e8802b005a1e8c4c6898b132e303c5f288212736273c1af836107360f9c498939713ee1cac68a892727124e529cbc3e7001e0034005892b06e24e749cb9398a73b0f9c2118dd6a737003c006800b026624ac1b887a3132e20844c688b918be303c30c89c11376007c9ce89f72736108c21c843f0882274c04083e91aca0c5c1e0851b077e311c22a81eb11a2029c0c382c7273f159458e539d93162f94316888713cd4e6e007800d00164e643fb939707fe26029ccc1d1001a1fb43f793290e860694118837ea72f003c006800b0fee4e563dd8980a7271f644fb437183a20e041c58370a68b1d7c95cccf112e537a66f485aaa28f279c38c875e82670034005800f228e24cc1c38132a28f0744015802d07320d7a099c00f001600340e8802b005a1e7c4c68993131625745b5813307ce0d8449983ff07f60ff41f489812496279c31192b9003a1c648a38672a5731bf49a25147801e002c00689e70c46249c5f289c11376016c00f867127264ae400381cb0d3a451c35086c1105a148c9a289011072007426b81850b7a056461c8c7313ed4ae611992b9110a089a9c9c1d100ba003416282d505221f6495089f6a573270400f8899168e4ae48a341338f3e265c410899316d6263462f800f001600341198639137600bc00f802d27261b0433293450c3218b400e89e713ae4e0c36386c90e3226043388673096212d40998927271224cc1678889044e221443d880903fa0c6c1a1488985aa4e52167c1cd03860d0a099c9971042263445c82331382007c1678889272e04cc59bcb37044d4e5e212939585921152444c21f1172317c0e8831d03860efc6b28423139e0e641bb4133938226ec00f8227110a04cc44442cf938226ec00f8275059e089c4428889168e04ce404806d02660c7c21383c0a7271e7c4c98b6b1e0e26344ae8c5f001e002c0068233138200a400f802d2726007470089812496279c38c862325761d7c34d869d0ce60bcc17c82ff0396087c113825f17a613dc1cf8399113620c4498893307e64ae26b6c62d1ad94e4e007800d00164d1437e8e0113014e4630d8642a71f12dc2a65383801e00340059382a5e3003c006800b0f824d8474792f0a71b1d6c22e538b8846115a9c4c1d1005600b49c3c40f06c14e16406848d0af94e0e36286d525e34bc44b2862d13c5426e84d80cca70315742bf50f387f643ca9bfc3fb06860a8615084548153030c054537d87ce0f7a9bdc3fd036e311a9bcc73b10054dde14583e4a437486c023537590fa07f29b9cd5911b94dc617286b8a6df0a2c21d83e4a6db1cdc3f0536b85220f8a8a6c3fd2299311e3cf8c4708ad4da61ff80c926c94d9e17483e49077032441d8d48a0d7186c249906b0c854d961a288bf26c7268c67353618daa1f029afc73110712d0e1358b42a6bb23b441280490192125a9adc09902794d661728290a6af151c5a453558f3e4d4e70f85aaa68b00bc016867d0ccd4cfe017802b266f17a498ac56d0b454ba63ed85c108464b9609783de91a7205446952258dbe1eda883d19f21c53a4623184d69b4f38ec1ef4b158c3a2c52664c6010bb9308e611879c86e340644e741d1801e00340058cc9003a1e4c017802d266e264c78381d106e2278c33286c11b36275a1b8c00f001a002c99b81d113263c1c664801d06e21d744e1c54b127d0dc6006800b001e0c8c49989c312ee4cdc4c68c5f0656274c6b281f906e2332400e89951d6e1d6c3064371801a002c007832312660cac4e983e9267e074499b89971042264c7838cc9003a27044dd801f08ba1d8422a81b724490746007800d00160c8c4999315001e003400589c312ee4cdc4c68c5f0656274c19189331aca017402d84190e2e07444ca8eb725d2332400e8793137600bc00f802d1c7e271c1b887f30fda1f0c882860d0c2219949a281b113c6279c0fc871f11390dc61b2837083a34cfc3ca8e9113b64cdc4c58cdf03a227dc9978da70e2e4cdc4c68c5f0016003c006832b13a60c8c49987951d22276c8a789971042264c78392e9199200744dd805d00b6007c20c87d10d821d743af82f905fe2274281c4270a05369e99b898d18be002c007800d0656274c19189330f2a3a444ed914f220e271c974805d00b610646d39337132e20844c98f07131a317c005800f001a0cac4e983231266332400e89c312ee26ec00f92e5073e24ac1809243225e1d8c212842711394b9602d802b00520dc409192e70fe5)) (q (ReplayFast.packedGroup 6 0x26ee0f88319068d04664e98378803f032400f405da39a2e92017c7f70fd900a60ce80fc803f124c5fc8bf4801f0fec0fc834a801b38fc4bb400b801e00340058029003e0e844bb839f139d00b610f80eb06fd007e007800d001624ac01789e3003e27bc01689770f3626344c98c5919ba01744988ccf127d00b600f800f001a002c4958029005a0e741d18933023224c200fc02f13c6003c006800b125600a44c19371073a0e8c499893103ee06e44eb84b7003e260499f890b0ac631e42d3401f801e002c0068029074624c41ce8933005e278c4e089bb003e4e4e9449362a6e3002c007800d130624ac014802d005e278c4e0801f12ee1e6c4c6898b18b2303c62f8cdf26e2242c99f8981272603fc1cd893303ee39e41ff86df0dc20d2c1a18fcf063646ea9c9c00f001a002c4bb93899c7e24c246ac8d508654dc6007800d0016158c978cd39127d27be014802d001e0034005888f1126264c3d189ef073a0e8c499893101924bc29aec0ef20a5017601789e3001e0034005892b0c3600a401683a3073625dc499879b266a07dc4c68bd9173e317c02e533985f607d411f4ccf896e124c8f5411983720324978885d1a0e24fa02ed2f10a02123408c8ccf00b94bc601789e303ee316462f8e7917b20d2c1a382ab07fa4bc2982c4030f754bc601789e31382007c280848d199e20b27d8cfb10461435e20380c50695406617687ec9d2708c4176937097eb07dc5fa878b173d390e243861f0c8d333e4dd801f063627de18c880693b71d0c21a87f2938f03ac66748bd843e099225ccbe50fad046601789e3091a12540fb89c11376007c064935d09720a94123405d805e278c0fb89c11376007c1a390f3019212e202dc5b50f6100ae1f38ff4805300bc4f1805d13b600ac014855b117a271c02d811913ae048c24980eb1c86414a4f5cbef0af9016e02d802b005243ba45ec05d13b6003c006800b203238ac49941d19a6631d2040d3690f1a351a02ec00f001a002c80c89330102017449888bd037207443fd8981138718447498ce683a3003c006800b003a02044f589f7117a017449881b90ffe4cfc48581d1138618520e8c56303a224e449a8ce317ca16a43ed8d0181d6340245ec00f0016003402e8931203224cc01789e30f5e275c0dc90d7003a152c30a8939126e22f460785631642242c99f8980a1af06e4016802f13c627044dd800f001a007c0058681125607dc02286111272217c4488f33117a04441218db5238a028c98249eb801e002c006808100ba24c480c8933037227ac4c0933f1216158c4eb88bd21ad27ae01789e3001e003400583ff261a4bc47648d9713d6249c4b287f90e763ce2994c61b0ce54c5e2168b488103003c005800d12ee02044e7c931005a38f24e5c7f70fdd04660e8805b023206ec0cc83788103016c015802921de00bc4f1802d005600a44eb84b71ee2087c040812301d63e22040c05b023206ec0cc837c805b003c006800b070200b44c1808112ee40641c3893281030e04007800d00164064499931700bb016c01580290b6243ba016c381001e0034005901912664c5c9948921139e27bc02e800d0016003c1c090191266016c01580290706272c99c802c80bb0e040e8932f06f100b602e8029005a097c132868101014e0e25b92daa6730dd40918199037540660e89018a65300bc4f1800f0016003430d8bef18b20e040e889d709262e7c80c8933068216124e7c38103a200ac01689cea643156c468524b8ab616aa4e7c38706be273a6b7c5dd13cf14dc35b43718e8a17fc3f9413383161f6a040c2e1061d017e3f987690fdd00be017802d026627bc02f808113d61bf47a34081801e002c006805f2496279c017802d0ea61c641b886670d8235bc99080809adf00b401783710cce1b0402f924b13ce003c005800d026627bc38c83a1010324ac18080810ebd2d0e410891c86e3003409989ef0cfe275c007800b1256017c92589e70e32152c180876101030034005800f026627bc1b8893307060204211805f2496279c38c896f12f62f944109243124e10e49c949d385d608c2040c75300be492c4f3813313de00bc01687190102199c36089d316860e849904b43843e003c005800d0e3224ac118830105da1d7c4b98d3319422cd44fb49d3801a002c00781d106ee0dfc1c083a3074203ac498892b06021d7c4b9885f001e00340058d6f008a24fa040c05f2496279c007800b001a188c09989ef03a219fc49589d7010208c41bb83a31262011425b854b25ae3c9a040c00b13ae074403d8081048b0ddc1bf83a301f9020603d800d0016003c1b8893307060c04311821f05da274c04083a312620114122888d174632843f689f681030744040837893a71c643fa89f70a9632844a78760810303ac00580fd096e429496d855b13b5017e006800b001e04cc4f783711266260402f89f7010200749c493830cfe4c6c495499f8c3219cc1ee899f12a1020602f89f7001600340078981026627bc1b8893303a2017402d802f005a3d1c33d84210d821bac3318b1f13ce18644d2899d0e5625845f28d150d3a1f645a1892680bf04cc4f7805d00be27ac3fc867b0f5e0e849cc843f08820c3404093291fd22e1a02fc05f0846274a02fc00f0016003409989ef0ea64ce4495898127060dc4499802f005a017c332862d13ce) (q (ReplayFast.packedGroup 6 0x18f40e486e30c52201a9e6c31b16754f2e45489b4a79318c433253c78a2e0604033511d8ad244729e2c32525bd4f0e46685bf25021f6c292818f0132059416c8833107a2c6c436880d1f1a04f418e88d096571e6c4c6898b132a39dc64b88cd17ca3adc24a849325021f6c895860d031e0b6459553c188221f329dfc86d02794ef63e787cb0826315a9ddcb25082e1f3a9dcc947117e4a9432353b78dbe36da9dad0ff0c1a18442a0816b1691192e01380250c954ece02989690dc54ec63ce8b6f1b0d4ebe06c80e102b14bae2b692eb1a254eb60659105194e3772475c4d911d621b29d5c0b5201d4ea651b8013002a004449853a78a9218329d2c79506ee0dec9ccc1a301f94bee0be80e2a5c32a6455184b71dde4b4e38c8aa09c0b1fbc807837e8aef087c33f8a53148e1a0452d92d3103e1e94340805700b219fc38787150f9e093c529861b148e1eac49e87ed0aee252602b80551c0915de360807100de015c0398059081e08ac191828f06be02f458285770f2218cc35485e3120e293c06c8a4b0aba25222bbc6bf0f2e11f4058858b0baa15da969c6c10c361c5c3398d3312e6366a968c091011a098c3d5825ea1a711848694ba18ab2169a005c00b17414b3e00592cea53b002c968528780164b4a8bec00b250d305e0058c16a2f7002c9704fdb80163f6a8a4c00b2539316e0058c5a9843002c6104f8b80163e2a843c00b22f941660059148a087002c82143bb80160eea81ec00b20794126005904880ef002c03b503b801640ea503c00b140d01d60058074807b002c01e4a238016288a03cc00b00f100fe005803e9efb002c7be470d80161c327c9c00b1f253f760058fdc9edf002c7b74d118016344262bc00b18ad2d4e0058b529707002c5c14b9380162e4a5aac00b16a9019e0058066969b002c5a64b2580162c925a8c00b16a1012e06481b91376044c8bd8827009537863ca85e310361792626c18102ea0f82485d2fb1bb91dde9cc890b125a416449f93a50f9e1ddc4bb85b10ff61fd4498801d12d612dc2a581b919121f7662686148eef002c82c93a50f9e1e543ee890b206a168c01f9087125a1b0403b803b0f36263462c8b9d03d2378403080e1126639e449582630eee0c3a6f0c00b0f36264c783893f0fba1b044838c57164a00746f08964a74b002c3ca90590fba242c81a85a3127e4e6448393a502fa0d4400e8b2501c625942d8897727472c247fb5087a732242c82c87dd0f2a4e8c2d887a5206a421c3e753a3a0b24e8c3e7890b0fba241c9d28682a10f168c0be9086a74b1e543818e99094a168a9d1c90b0fba1dc43415399921641643ee87950b3640d628a84a49217002c82c87dd0f2a01e437e86f30e0e00744b284f1127e4e6481a85dd1216158c9cec719218d4e6600590590f2a4e644bb893f0fba1bcc4b286fd003a241c60b8709007e01dc01d854b273a168c9d0c4831e4f188c25b8d771e4d4e763c9859701c205f43e787a90f4a0c3c13390fca06b002c03c87dd0de61c1c2788907182e41643ca859f02e2178c81a5399927e1f7437e801d0de62594360879b13263c1c6f0534781ba16ea97ac98d18b24e42906c4832721421e1a880e2a0b324fc00587dd120e1f0c3e48d11003a17a477f890a8fbb24fc3ee85e91216158c82c8e5d00391f7682c801d0f96483448590870fea25ac39092f50fba26c42b18ce325e1421e00580770fa2487c9069059003a1e543c9807912ee421c2d1879b13262dac93686bd12ca3fdc49f526d8a0e13ba90fc2b3268d42a615c830ea10f0d4484390a91265483600580750fa24e643e590590f2a241c80a87f50fce25dc3cd898d18be421c2d1859f243e49b496984170a0e483290fc00b0f2a10441e88413243d49b6005831512ee1e6c4c68c5f07ce24cc1c3834303d23ddc51185bb0f260e7c93684a4a10f0f9c18a80bd06a224cc1c38344a02b002c80a5059a0b21f2c6ea87fb210e25da9cdc39326554e663ca85df16f6441e0b98156a10f25ac97a9170a0b3002c483807700f200c448188d91efa17a414c890b210e34446e790590ff625ac4968977273224cc2b18d05131a262c4ca88cd17ca3adc2e085bf0fb644ac3068611031e13dc21581631691421e00580790be217a4277890b120e3df418a87930062240c46c83e708220acc49386bd12ca441c4b584290ac61f6c4d788b9119a421a883c00b00f217c42f484ef0f26241c7be82b30d7a2594208892707ce002c48583150062240c46c90350ac6272c2119106a0b3002c19189330bd2242c48383151a221fec4bb83870f3e158c82c539980160c943c986fd27323df42f485f10be6105410984ef172634443bd9013052e0b0a9ccc00b0f2a1f4496983510942168a9cbc2b1051d4dc62498c96a67f1c143e651cd82ea05625fcc00b06462fd44bb8907164a105c5fc87a3132e208419186ed003a002c01f803d17fe0dfc1bd892b08460e6c180923912612fe61c0839306ba036c4984bf5801600fc01e8baa96730d741b083a7042d27be21687de93c712542468b3890ef2ec425d84db10ed275e30d81f5130e0b344f14987973a261c4eb49e3a2122c6c11f82a5168d0b3611182cd0ce507d60fa89d783da2cea4e7c55b0b0207dc4dd848d068e0d2c3c5831b2696191440682ab10612706005803f007a0c5418b88fd124d) (ReplayFast.packedGroup 6 0x3ed4587540d8e2e3bc2a03c169248f491c2a653fb921e1532768c40714be34847478a570c5a3b42694c6d51a513cf604980910f021f8c3c34407880e291a723c82121e1307e3628f3c880f391c5338c1f14b6152c2038a530c5a295c38c881f27ee298c3fa87cb0d823bb69fd875c9c8f307c52d854b080e294c3168a570e321f5c69ed0eb1369307e2038a530c5a19ec52b86190126024425b8c1f0f0a1fe4533872b1dda1f5a60fc40714a612dc316867b183e194c3608bf314c618c431789071a7a207c30c807100de01cc38b87671c8e475458f89a31a6619c2723c791089216d406c85a2983f024c048807100e61e043c387f90ea1101e69e881f0f26186402c8639080e296c7019407148e409c25b86350c66241c0558c1f1c8e1eac3408118983f01cc038806f1c06016440f8d3d0c72501c81386350c66241c06c91d5015a291c25b93f50f221aa460f85e31286293c66f8fca9c8f024c04887810e2e1cec3388e6d14cd380e7238a4a8d47156c77844078c7234f440f879100b2101c51f93f50d46292c2d1902701b218d431989068d471a8c53186d5148e186469546a3880e28fc3a986391a7a207c3c8808f011a01bc02b807300b2380c3e5870f0d521a8c31a863317f25034533893d073a18142f180b3015a048ca0385b4a81b101c51f881f1c061f3c2078a430e4234544d88d331be23222701c7f514ce1c8461c894b9362338c6999241148d101e69e86191296101c701540b8f521e941344e0394ae08f4701440792960cd431c8d3d0c3227ec0418057137e016431a86330436241c04a8a4727ea12dc60f940b14c61b549db8c3f0c8639e40fc81f1090e28ec40692d11062087c20386751d621f02a05c81f0f961fd453393f98e424fe260fc4b70c6a18cc4838057066a18e410d8d3d103e1e4c3c886190d82190c73c84931476292c96885a3043e02ac33a8d6b07420de45b58577084626cc3ed8a669297291c02c881f0c72307ca038a4b12962f04a04c4931e05501e3c88e49a7ea168a60fc94b17822ff44a18ba3066a18e469e861900ae409c31a821b148e307c2d88a37096e152c33a84c9043e01149688a3a983f291c05e8a4b0926307a69ec0590f22207c7248a4b0b3611dc69e84a4a80b451c22b4e499a7a392263dc1b918f5500e23b84a8a7f339b46444d3d8c5a295c69e8093012201c403993f914b61fec3fc867b14c6299c3a887810e561b0475253ff82aa178a9fcc62d14ae4fe469e93ff0f661fd453383a11476291c2a5862d14ae1c64180876112de50065f28bd0a7ff18b452b87190cfe291c51d83010a961d849fdc9731a663fda69ec81f0f5a34f4316867b0c9a295c52d87cb27f3291c9fb8a629a7b207c3c8805700b24fe49fd8a630f961c3c3198d3d13be292a69eca5327f2296c40f93fb14c61f2c3608d3d14ce1c8430c8a4727fb152c249875d255a190a9fdcd3d14ce4fe452d928d14a54fe65298d3d14ce1eb43d8881f0f221864049809100b21a0451d8a4727ea166c525849327f2298c69586c10f061c5c9fd864703ee370a9fdc4b912854fe669e8a67148e207c3e58f1b0d8236f625b8cd29a7b1eb440f87910c3201646de8a5b0cf6294c52393f50b36292c24993f914c61f2c36086430ab634f29fcc6191a563afe04980910d821b2c75f53eb8e76295a6ded3eb14c636f43168a57148e4fde7b9897927e73adc6ff4dbd8f62370c52993eb14c61ec49f98dbca7eb11dc25253f38daa18640fb864527e32d7c9f7c9a5163d4fae3d8839d103e1f3c3e580570ea601643d6864d0e1e1a8c4a487eca5073164490506d88ee40d2771c56320da1f6a190c81106412c163cd899313162dac5828a471c5b337c5f289fb0126024404189bf096e34e42d68c8d0f12159c2b287170e421cac39a87db0cea296c52b81910dd644247718780960b294c582892327ce298a582ca530f36262c66f899316d6263462f807300de186c047808d00e22c1451b8e2d27d2167c05e80df23aa4fac075812b070226ec94153eb8f36262c66f8df10b594fa66f88ba0a50737c466f8be513f6020c4df85a70b5a19d464685670aca0b5c39a87db101a064441e4b0594a61e6c4c58cdf0faa01bc039860b1c5a4fa49f5928301fe1e6c4ca8eb713162f944c68c591892186c4fd808300e201bc4df80730c86191c36082a927de293c5828a630fae4a347c186df19321f6c39b8053168e244458d819102663e242a68614960b015c02c87d11a262c142079098a7df1e6c4c58cdf17ca263430d89fb010626fc2b187db20a239dc46885a705b203bc07681c725a938b6525855b1c594fb62ee8a4ea7d7167c9f4c79b1316337c5f289fb010626fc2ac85710ade2e842d4890701de03b40e087db1cee0b6496a53e793f6020c4df879b131a262c4ca8c49181e2f9475b8f830f6e1f5c64c87db0dc21b7c39b919316914f9606f859ea7c7191c3c58346a7c307dc68b89bc9f5b103c7d653df8d861a6a917cb13245d0ce63dd89a3122e3124451857f06721e7a08cc11906f54f7600c80e4a7b70a3435e53d386be0d6c0be93d2a7b30c941ad93d78816103403353d5864e18c41af835b0cc2198c0be851527a70b0403353d188761d1c3f953079746337c64685a70b5a1cd43c485650ace4c1a646cba319be32329e7c2a9067e014c41688d112d2)))) (q (q (ReplayFast.packedGroup 6 0x26c2a1ac07300b215b42b8856f09de2e3c4834a33893e28caa19c28f1be950c63ed942f832216a2a16c191169150ae75c8920a853123c2be45838906160aa13c12f188120be17c882ea84b1b7417f875ea0df0de4837837c985b10e461654238ab6325aa10c5bf0f6e507e26686c10d6d50761c887a08c7718ec24c541b999e506625b930711e9505e0ee83e4a82b15cc3cb541388021b74700540f81de16a2619ccdf17ca30ca5b0c57516c14fb61058360a6db10ac9b64cd5808a0e3c66a53e7936226bc48b8c0f0afa4f3e3db8cdb8906336a9c6cce726ab322c9c04cf789da33da84dc331120d3ede27685dc9e5330045e84ed18c363512742c3011ce33a1422a4e49860211721a6c355069a198c5c88e0f88ea1e5a6fac74f0d71364e311869c99ef07044834b4fa71a185248ac35f01563dba203ce3f14bd0cde3ab845881d30cdc529840714be03a448a4a0f854a11523a8c6c10eae1f441f3845481d30cdc02c93f501d11a661bf825506f108f63cd8b6f0c8d03a611e8a63066e248c3c885a314a6166c07486350c66241c06984070b75183e2f4860e866f08f4531862d066e1d4452d840714be295c3cd899316d61a623a8c093012201c403986fd0f021e1c3fb8750866f101c52f862d14ae08f4531861901260244326879b13262dac19b8a5b148e12dc3388d8d0e2e299c3fb87828d333fdc52343378c32101c52f879b13262dac3168a570e3237d211ec23d0c1e101c52f881b00e6016419b8a530c5a18bc31889071046290c2dcd1c90f350cde2038a5f27ce1e6c533898d181e0cdc3db433982aa0f8a19bc23d0daa296c7078ebe847b01643c8823d066e292c2cd93f50f22166c2038a5f0f36264c5b58a0e866f0cdc05e8699080e297c3c8807100de01cc02c83390c5a18bc27885dd149e0e3667b938086730cdc05e840714be0ce467b857e8673101c52f83370d3215e45298cf113461e44038806f00e615743db8a4f0d96177c52b940f1f6d0cde11e840714be1e4c3c886190b3e0cdc51b833907020e341ca8a3f14760d741af83e703d2084452987bb281e268c52b894708c31b2c3224339866e28dc34c823d0f22167c525840714be01c4037807300b2156c3cf897d131a03245f78c0f147e15f419c85b9169e18b423084f127d92d3e5258ed10b7318bc6fd8a52866f023c11e87910b3e292c046812d024a0e040758336867318c431a8b4f14a50cde2038a5f0ab637c49aa423d8d32101c52f879100e201bc0398059047a18b4317863109e2241c2ee8a4f0b7228dc19b8a4b01a6168c19c88fb141d0cde51b85630c5e18c448380950c5a295c2038a5f010626fc19b83390f3e25f44c68bef181e25fc70387bb0f6e14049a5833d0da6426a19cc08f011a0e0407b8122866f101c52f861900e201bc03980bd01a24e044be91d512260ce419b8e508b7308f43178631120e101c52f879301fe364c1c0838d072a28fc51d821106be03642dc4d9380de01c403987910d32016411e862d0c5e13c42ee8a4f0ac6101c52f8631120e015c1488a570f6a1e4c02a879f08c226344c98a4b12fe2dac50785a3015a03648ea8317148610841f14a0f8c5a295c30c8a47096e3fdc3388a5b0e2e3ca2230c55d0c5a295c2038a5f0f26186404980910f3e25f44c68993017a03245f78c0f16d628fc2be87bb0f6e3a3c28083e705561b0452d83610ca208443c08a3b0e2e48d433884611b2508f62038a5f00e201bc0398a53047a18d431989070f3602544c68c0f1c9247545078a4b244a39c2750c31707ea0d12738c40714be1e6c4c68bef1bba032c2ad89fb010626fc73889e31d4139c60658c590c3227ec04189bf0c86191c36a93ce941f01cc038806f1c92475411e86351ce2101c52f8a530f3626346078a0f07024a544c58cdf18be18cc48380950d321e442d180bd015a26ec6898a4f244a303c2b185a713f6020c4df84bb2823201c7e7882c9ce301649fa4e49880e297c11e879b131a2fbc3198635120e1e4402c8e711c92503e31986351da3241c5298ed114953cf636a8a5a9da3101c52f879b131a2fbc7388c0f0f263a840f48e3b06c13a862038a5f0f36263462c86191d41283e529840714be1e6c4c68bef18b218cc31a89070f261e4430c8a0f1ce20d7c0f486470906168c5258ea1973e291a738c6990f2201c40378073017a02b406c85df14964e045274a0f94a6101c52f879b13262dac449898d18be31644cb86330c6a241c04a868d0f261e4430c807100de015c03991d504363b4436f86e11ce228ec118838b141e07dc32382cd09063cf4750848d1496168c055837a9d4326fc041883113f63a847a6c22110193cf66078fce9d4327ec04189bf106220b44068897063209ec4224e718c3202440468f4d04bd08f6529840714be186452b823d0d96218a34cc40714be1a645338e7114a61ed40498091251a1e6c7508a5a9ce3101c52f8a671cee18b47384f298126024402c93f50c9e194c3c04d418ac63502768c4071a611a662038a5f0f36263460789550d312c3e06985ba8d333b4452d8f3d161e1f9c2038a5f0f3638fc4c68a37181e306c52187bb080e1e4c047808d00e2015c1f383ff1f6a0f7c1ee8a3f0d123ca41d280ad0d32048a587c40714be024c048807100ae1e0c39d87e914ae1e6c4c68c0f0f6e1eec36583e714a6) (ReplayFast.packedGroup 6 0x37c65f78c591f9136be115837697bb387c82849df94be277c52d86391246152c3e586c11b5e28ec1c88bdd1e8936be31c892314be277c3e586c1048a28dc048808d00e201bc0398daf23aa0e1c3d1898d18b21a0c5ce81e9073e09a26d7cdf1149618e449187cb0d82091451b83a525ea36ba6f8cd030c72248c83549df948e252c5338d0b0f36262c66f898d18b2295c30e863912461f2c36086431a8a120c5259027080f12dc5d0424593be0914531894d1a4e101a4a6c94b14ce1b5475f8a5a848b252c53386391246277c2038b5f13262534410879b14be1f2c3e783e728d206e422b84230fda09147098a5b0eca352e1ce87ae848b277c4a58a67080e2d7c4c9879b14be253441081b90c72248c3e587cf28d20f9c22b8423118a01c4037805700aa01cc8ea8419048a07dc6a58a3a848b03a41a1834b062a03243cb82451495352e4ef894b25a2299a4efc40716be264c4a58a6713be1fd46a649df880e2d7c4d289931296299c531879b14be1fe452d88ad8daa1eda203c61b1296299c074807100ae277c52d8d4b1be2298c4568f650ff2297c3cd8863131a1b043658c0f14ae1cec20386b927d228fc7809017051d3c066a5894b14ce37c453188ad0c36277c52d8f650ff2297c3cd898d181e218c3658a5701d24fa451f84071e014fa66738a629ecb298c4a58a671d7e1912456c94b14ce277c52d8d4b1be2298c9f48407037203a4038806f00e622b43cb832323aa46c458f44078ada3d946588406915b277c52d894b14ce4fa439d8d4b01d201c402b807300b21b0435c86b7115a28fca0884ef00364044192828ea82303a42b684ed1b3d22b64ef8a5b1296299c6f88a631d7e1fe452f879b132e20844c68c0f07261b7c37081b9010626fc0fb83ff1f9e22b2a05c45708ba0b2c18148ad88ae11745a382cb115a0c0a9f4cdf114c6295c9f486cb103e34c29f4ca471be2298c52b86cb0c72352c30d86430906409c25b8ba1124239566078d369be3352c4ef8a5b0c36252c533863900de01cc4918d0b0fee1f2c3608a470c86120c81385590ada1814a0687ea9a9718e46a58923148e292c4ef8a5b1296299c6a5861b1a8a1b046ea4d4b9496277c52d861b1296299c53184070ff23afc6a549df8c3651b453186d50c86120c61f81e90ea603a4a088803103e277c3cb8df1147639542cd946e9cab0244046940a9be307dc72a49dfa8da298c36a8c3f0c36190ca0887531006207c0f480ff00e201bc03993e923aa39e451d89df043e186c6f853e9812202349f48a3b074e097c10f8df19be219d44ab88a717414fa60dc8301071e0e743ca835b07ce117446f8ce327d151be5258d2b148d5046a088a5f0372291c3cd89951d6e32daa08c61b28da298c36a8643187e07a407f807100de01cc40f946f23aa39e40fc81f11476277c10f8a47276e121c25b867512a2303c62f89fb010626fc1c283ff25165042a37d46d14c630fc0f481b928de0e743a994718c721a1c3d7546f8c36024404683a704be087c523854b096e1f7433a546d9296299c31c89231c7e297c3fa87cb1c261b044a58a6700e201bc03991d51cf22e7451d92d183d20e84a3549df8c72015402c92d1148e124c5258f1b13be038aa35c091011a1ebc3d8857704bd384e4a58a670c72248c3fa87cb0ea6252c53380ff0c7203a4191839d18ce1e5c3d78e13175615dc3435467802e519aa34c7f501fe03a41c087af0f620e141c78a3f147615dc5d583231c261e5a441c8ed1106089aa33c1d51edd3f267e4857ca8cb23342df50278b36409c2d15463892634a2a30c62103861912a2ec07100de01cc191832b23aa26f45214d819b02089aa2cc6c30ebd506e30e86c310c54a4e39b87d905aa4ca21fbc3f725254bd60f489458f3625144c64f49a5ea1e6a78dc5a50b3e15bc2524ea79a663d224efc0190ae2277a6b5c01901c533a675387d89297517451b8a47129628ec78d8a4b13f6020c4df941a9297291ca2c894b0e2e024c048808d07421c8430d84b714b61a046b5878104ce07a4360821f19d2191278dd459148e517451b81b91296207c38b89fb010626fc51d838f008a1cac78d84b714ae298c98388db10b623d48ef8113098e290c05e8483286a168aa2fc045071e06e4180854b0c2a24e449d88911e663c1c12391430c82363aa15c55b2856169aa2ed4590746252c3908f1b14b6298c701808f011a01c403780730b623aa43d9812d025647545238681017a03ac1ff84b7147616b41c181f71242317c1a5545ba89e20e2a2cca5f12961cd439b9458a71f27ec041883d102e215c488938f235551663cd89951d6e262c66f89fb010618440dc81b1107a215c6f891aaa8af125464b545593162f94a275453854a0aac22e545189fe185a151c2a30605513e21687da9c5f209c0244e17817a2174089494b929639dc52f494b929610a4521832b084601c403780731c2e292c3eb89b119c6414c0758c1d06f238bc8ea4081870a020270bc32b01d21e5c122c32b00de15b42b8856f1c2e241c1f281dd0489252e4a587dea89b0c8c947544b8d9618746cb864528930f9c0f4835aa88f075410b54458db220b2a21c9b119c6414a78dc72114b61fec78d4bb98e362ee46f754418aea15cc483543f93462c7aa1ec26904ce075410d543b8dda1f2aa1cc0e90b12127c7925437a4ba)) (q (ReplayFast.packedGroup 6 0x253452587b7134631246a689a319c6245c1c0808f011a35cc51d838f146e377405e933093f72534525808f011a01c4037807323aa27ec1c08b1f070a268c51b891719c6156c6ee8a47017a12dc6f449fb93f62e8648b8ca493f7329474e8a5f00e601c403791d5129a292c6718d491bba28dc05e8a4b011e02341d193308107020c69849bf87ea289a041c32f064601cc038806f23aa2c7c4d18917117e25345d08a3b149601cc038806f23aa27ec04189bf17aa0cac22f8a430ab6377452383f5230a032ca148383232d2e864a680551ae6039c039807100de35cc8ea811514a619fc18a894d14960ffc58f89a3117e2e841c083ab26d228da5d0c3150122023c046826904ce07a41a480c9146e0dcc091494d822a294c6918a5f103e3afc4a68a47096e2e842d194390b3d2e86039807100de35cc8ea8ba11e3335644904ebf9a46297c4a68ebf022a294c765c67f1b113afe039807100de25346918a5f1ae6475402a80e300322f5475f4d73822a294c33f8091011a35ca75fc0e900aa0cd47b480e29d7b08ac12f4e858f3e263462f8f189c37037c705c3a506bd380e1cc835a9bf7037c2dd4de18666426a6b9c2111ae5370e1fa87b89b1316c41d587b2929b25346984d0b865632fa4a6ca3b148e253451b8045096e362452d854b11f2342a6c4c11514a619ec52384b7129a28dc04980911b12299c3fc87af0f0a1c5c75e867112a2303c58f8dc29b1306e425b89fb010626fc9838c769a17152c67ac9731e89277e7658978929b045452985b1129a296c33d9324929b01cc038806f1d524754523894b8a963d142bbc971048b303c58f411580e201bc039894b14ce091451b8115129a15dc3fa8a631c063aa48ea89df1346342c4ef89a51e0e268c4a381151c06252c53385770fea298c3fc8a5b19ea18e402b80590e2a253440f8245146e03a4048808d00e20eac523854b0c362e743218f730eba07a42418a570e2e097c2cd94351d7d277e039807100de091451b81151c063aa48ea894b14ce277c2bb4d2b8c3634aa685d2b3147515de30d8577148e298c4a68d0b1a56292a685c115048a429451b4cf5822a091451b85b11496291c491c55b1e7d16de2ad8d1e8aef04544a58a670aee342c1228a370b6e422a2bbc07300e201bc52d8cf523aa04544a58a67103e1f3c1f3894d0aee28ec0fb892307024aa446f89731d09248e52d8cf50aee51c408a45779296299c08a881f0f96248c3e78245146e0eac3d887af0aee25241bb4cf59246045407487970ab225341228a3707523aa45258a47092633d41af81e91a3a455a67ac115048a28dc4a58a67148e152c7548a4b0926207c1d4892301d21e5c2ac87cb0f9e253405e83590b0251ac48c8a3b1e0e3d124a6c115103e1b0467a894d1b1133d608a894b14ce1fd43fc8f3d14c533ce5af93909247045440f8245146e18e4048808d00e201bc02b805500e60e8c191832b065a0cbc8ea8a430832086c491837304be28eca2e88bf134633cc3e78ec914c533ce08a894b14ce277e3fa87f914c62c8452d4923822a091451b808f011a015409581230b62039a08ac94b14ce045452f89df19e61e6c4c58cdf131a31643fb8a5b048a28dc074808f011a01c403780731bf6048c09680eb19ea414452789230f2e2f5479084ed1bc1248e037807100e6091451b8115011e02346fd8a5f1296299c4ef8cf30f36262c66f812301d64144527892323aa26345f787f714b627ec04189bf0ab215b4a208a4b0382382c06580c31c361b5c36c93851061386e039807100de248c8ea8a5f0f3626345f78c5913f6020c4df8df10c36242c3224e0b848a28dc0478115011a37ec0918a5f0f36262c66f80eb00de01c40399051149e15b4525898d17de37726fdca5f00e601c4037892323aa0e1c08a879b1316337c4c68c5f048a28dc074808f011a02f470d87971c1637ec2b6812b149e409e07590509c370c5470d4dfb8b16382a491c11514be1e6c4c68bef048a28dc07483230f2e1564491835f017a037c5258dfb0b013afe8b986b89247248c07483230f2e091451b8a5f022a1e6c4c58cdf011e0234038806f00e60d64091812d01d641445278d618ada16ca491ccf30646297c08a879b131a316431c89230fa235841ad4cf783ae085a469c40f0fa1045652f879b131a317c08a8a43048a28dc038806f00e60e6c1cf91d5137a28ea08ac38114be252c53389df19e61e6c4c58cdf1326224c3fb8a5b048a28dc038806f00e60e6c1cf832b0872475451d81f7060208fc10f837f01d6045408e9051149e48848298a4a8813234c2044cf393be33cc3a9880299e7297c67b839114764b446794cf794be409c52d8a630f46263496889df1a621b8436f86cb14ae03a475f901314be1e8c4c68cf7181e1da43b886b90c72015c3dd8c1b07ce290c1468325042e0d8267bcc0f17de091451b89fb010601c403789bf00e602f406f80d114964c142bf9381105a449467b8a4ea5a3303c5f78c59048a28dc8138a63074a291c30d87bb18360f9c52193c514962e7c24981e90b0a02f41b1506b81be168a813ca6300e201bc03991d514be0e1c1ff8c1514bd3f2614686b89d7f3afc6984f65963e475275fc94b14ce024c04886c10d964fac3c049df94be277c75f8a629e030f9c9964ebf929a348a709c3ff25664b124efc9df148d) (q (ReplayFast.packedGroup 6 0x4d0a866cc0f268542f65e78672a137124c6de50978a1213c2840c55b20f74bbc3db5077956207dc541506d8bca17740ba8156a0b301842fe5039956a1b545584fd38166055a7b4caa315363b1454c4f5380aa00448be4f3fa5a62a8a59ec55f03e22cf279ec28707b9154e29485050aa53cbe8668e8c99ff06e467f8d469e4b08b41bb4f2181920e146d64efd82fa108277cc3a107ca07741184eed887e1d1c3f64ebf8ab63aa625b84930a96482a739c2ef0e9939ae02a8013002a00444c04e3d987a29f26f0d3f715cd374e176881f80aa207a6cfc03f007a0dfa6bfd2491afd36363c490769a9b08cc6a64235866a08d26c5c3911c791d2e3678dd28e9301540b880668bf31d2403f874a8beb17d403185f89aff46548404d738ac6425a6a6c7d5009d07d601281f493c700944f14c6d80724b525f9c6eb1fa508d63ea823497d700dc8844b0586564a8a533c38b266928ce23b8a3294c718749ef4a5f87062faa52dc38526d1295e1c190f294a714dc81c4a4b8c463632523c63527b5290e231929e947f0cac9504a3b8c5e41ea51bc2e522e5194e329906c93f7078c90f494983ae4e5a48dc383145500a60598028920f034c05d48e980aa31b240fc01320b1206e8298ad68c1f0854332405580aa291a08ac30118be045211cc19120a5045646e899081d3219448e40938906199a048cc5f163101bea00898a80af005c1058f6e80ab045452980e90126024402a89fb00de297c33d891b0cc21e043fc81e90e2e299c11c8a3f1ae60e741918a3b00ae06e41c780451cd6217c4488111138e090a02bc11514a601bc52f80550cf608e451f805714c627ec48d87f914ce024404987810e2e03a451b8ea90fae292c2ad93e6847308e402b8eb314c508e60378a5f00aa27ec48d87f914ce0244049811514a619ec737878080df015c3cc805513f6024c048806f14ce1ff4041c7830e2e39da037c79b1326262c5b58cdf096e01bc039c0730ce901be02b8a630f36264c5b5898b19be265c410811514a6015404889fb012601bc3c0867d14760e4466e881b090612dc2629241098e01142a0808309fe1d4c16b82391f124e3c0d8819108b501ce3c48d3880e323a458d406f9ce6015202bc05513f6206c241811514a62fcc52f805714ce375430794231495015e08a8a5300aa2fcc52f89fb0f36262c5f2806f00ae1f442078ddb1485015e52f860f00ad01be08a8a5300aa2fcc52f807100de01cc8ea83871a99015652d805514ce1c8440d854b09060d3625b808f898a323447a405986621e5a02bc5b316090156047881b090603a4038806f00ae01cc02c894914ae3bf452f881f069a298c02a8a4b0946006c23a84730f2e1af414783db064a178c8ea8a4f07fe157479d87ba80ab023c77e8a5f069a0454529894914ae296c2a5881b01d2015c02a807300b2127c6c5856d0ae213bc48393db083e35fa6c5c11514a6206c24f80e91e4935fe00d80e900e201bc03980590f2a15b42c6859109de3be43e8836127b6298c8ea9047148525264a48a5a99eb06c46bf49498a964e8440d434d903e362a047ca5b19ea023c02b80590e220d343fa8948869b207c02b8059011e1c4408a8a531036195c52d80e900aa1eb43d787cf069a127c2c487971b3e378420c434d903601cc0478ed5022a294c32b848301d201c4037805700aa016452584a3069a11d420c879707a2178c527855d1ea5252652b86c114b6152c4a4491b822a294c049809112353abe3cd899319ba3e92731c3f9215d395e3dd8611055638b609993b49c3b2fbc7034de98a964aea67aca5f0a96023c52b86c10e324ae43ae4b57808a0e3c123494994b63abc533481b9036045452980e90cbe1b044fd808f14b6295c40ec54b0e323bb240dc11514a603a440d8a5f103e19ec33f8a5b147612dc40e89490cca43442d385590ab6292c2d183530f2d252652d854b0d82023c52b8ff71a6633d240ec81b14be0454529867b14b619fc51d8de914ce207c074807100ae01cc02c881d0cca023c388874d0fea1fb44a487ce903b0454529867f096e395c70e8b57022a294c25b867b14b619fc51d8e571c3a19644c4881d096e152c47a84c912de03a47fb8a570d721c5c8f187609c3b03a47674de9896e152c3908d31991a3cba596c47d09dd206e08a8a5301d2206c52d8d31165a2e8c7fb8a570cca023e08a8a530d821bcc0474d3190361e64345811514a60844698807300e201bc1c391d49a63206c039807100de045452987990d1608448ea879b131a317c12c824f03d235345338bcd1aca290a5e6c32b08720dda40dc9fb022a294c33e80e900e201bc0398d311a9a299c5e691d50f4226346078c5f0cca07a472b89891bd2298c3fb8dd51b9e206c4a487ee9bd32e945218e3b25412f3608a8a530cfa34c45e68cdf01d234e42ac8edc9a9b045452987a31326262c5b58e2c9a630e4451d4ca58b5a2ef43ed4bd5802e038a4fdc11514a61b0437e808e929b0c8c7b78915002e0462047c08314c502369f387d6810702343db89a3189238743db89a71d6e267445b89a3122e27ec19a8083129a292c3da811514a603a4038806f00ae0154039808f04160e742ad857f017a0d7420f83af0f2e510452791050c224a040dc81b10132033485e813c811f03a43cb808f06be0ea4731408f8ab22da4525408d93f6) (ReplayFast.packedGroup 6 0x17a42b690870f961bcc60b817302fa4bac2f18ed50b4555b639e873f1ea555ae3c1877d05ba0abc33e830caad301ec03e874caacf19f4a435565863e3942ab1c79306bd336e7838cdd0eba336c26248d7836e06e490d443391ae10ca95cd2b908b5428609a90a0aac30e4487b555f8fee53a2aaec0f70759556e3628d94aab303e41d64ef39de61b0c957555783420cac1f28fdf05660a42aaaca7d203e2beaaa9c43f2911554601f837eaa9f0cb403a554d905a552e433813caa931d0c017554787ea3f1aaa2c22d06fd550e21f8441002955062d08fff01c554fe116837caa7b168c08b859aaa77110407d837eaa73110407c837caa6f13b435b553587fe115aa97c39f201204928c0d1812a5d54ce1708782aa6313342df552f834e14dc177952d802200544b551818a6e069c1778012836706cc8c0552b8f0a1df415d830caa5321f4418552789da51ca951d2a307b954961f786c52a470c047cc552187ce0d72a8fc3ed1139547640187ee988b3114a6f551b981a2372a8cc26704ca0adc18755178e8a1fcaa8ac32307323c92a89cac11592365c5614c539ede03940308216821f0e5402287a318a6043a5e3c395008a2f1aa88c20b06bd543e21f8376aa1b084c9e98664aa1740242d98128aa1310e43f955078e7e0c243c0550586520c9c4b555038ab639329afc6bb0d6e079414747338e664d7a926d34f2499431e39590c6a6a7156c9a9879aaa033d743f687411ea539fe3e48e7ea9ff036c1ae4ee1881e234c73fc35d01b6315a222cee10f7611143cf898b132a2f9475b8e7f0fb51116222844f18fd3b864d1899d134e31245f28eb71dc153f63bd8771058553ee2ae897ca9ef53dc2ef54f98ada344ca7bc5dd029a139403354f58f221afc4cc8a36a9e71a1c2244fd988223f62a78c3a10f6553be1cc832327a553b61c98a76a9d74e94115803ea9d3344438194e78f9a1f2c2f89286a9cb079c1ad94e385660a4aa70c72b1cda3282a6fc30124715376101835aa9b71f3c3e587038e064a1aa6ccd211f8d535e1448012a9ab0ad43e654d38c0a1fca5d6c387175a3592a68c795040e10541b054cf8c464232a66c22b0d1552dea668415082e52daa66c79506c2531c2c78c170fa1532e1f1819f02b1532621a8012a98f1e540708360a98b1d343f954c38f221994250858d29831f44a5fc413297b104403354bb8f9e1f2c2098c16993b1e4464e54b989a22d22a5bc79100ce410660b9040a03b01f480e54b58fee52bc68894b388223df2a58c19d06fd52be3fb93bca95b10e45e687f306fe0e7c80754ab8c3a365c3658b88a95312dc7264a0f8556283a150c2a70541529e0ac8067033e1044a52c28107b9528e1ec9468a9431cf439f8010a78f4f1c319863512554f1e35b86bd05d21cf48df405580aa4f1a9e9c05527a54f6602a93d8a77b01549de53d580aa4f52005c05500154b3e02a92cea53b015494e528780aa4a1a8bec05522f9305e02a8c16a2f701548bd4fdb80aa3f6a8a4c0552291316e02a8c5a984301546104f8b80aa3e2a843c055210d3bde02a8ef6a087015482143bb80aa0eea81ec0552079412602a9048a077015481d401380aa004a008c0550021005602a80149efb01547be470d80aa1c327c9c0551f253f7602a8fdc9d33015474c4d1180aa344262bc05518ad2d4e02a8b52970701545c14b9380aa2e4a026c0550099019e02a8066969b01545a64b2580aa2c925a8c05516a1527e1f183dd239b067c8e6549d83f22e741558342a9371f6c58154998dda1aeaa4bc0550bd6179c033549581be05e40bd92df0f2a167a846c317211952161cd80df290904c641881311079118630e8460a9270e1494554918c5e18c44bb548f80aa4a1c3e6948d857e0d828dec055002a46f278ac0550bfe180478a548b90122d1c18c8a56a9131fb46e9837ea90f015410892b50cc614549e953d780aa4f5aa42d2df06be520e15e94818302107aa3fc2c1057e0d8a923c60d220a491a8d8c1b1236151f602a8b250d7146fe02a8015237d51ee0ba8fd2a8f310ec1ee82e90fe53f7e0d38fde88db11b42d554778fbe38849944c4f8e42313c63a54758bce178aa39c6bd0d6e0ba4147523785fe48daa38c0550026004400a8926a8d71adca3586baa8df03cc066884b10a951b602a873b20761aec3f6946b8c6a51a6173828ea8bb01542f685ef250e3f6a9ddc05527761f2aa20c17f06b950e65b589b3187150d65e785aca823006c2748290a8030ccc1988932a7d7006407e4b2b9cee15743908b2a9fa706747e953e98d8a2a829d0c1a727414f7e0a683e2a7b72a8c54f928d154d4e860cf85de9aa335449a153978a861d729c7c441087e47529c2c6230d354da617f84548a8f151c24884c4a66b035c05d53318e821faa992c3070f054bd64d189171c0d4b56722855b136226bc4da891719c6303c75b8e071bba169c3db87bb0c1a12540b684bd0dc2491a85cc7850efe14ec36090b90c194b4e29491d881eb03d403a52d1809e2a5a95cc1b111394a8e135869ca54334545e19342a53f124c669521f9d4634da905cd37134a25845c68b8b133a22dc78389a3128e1b2c30e8d291b3a19143ae875f091a071414e8543058e227458d889911ce45e45cc91f109ad478e15e83dca3a344245545173896e455e3958cd2a2131cac55050f3a3a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57fe5b790249a3b1074afd806f2bfe3474221841d2bf658c450f96250bc1347620e95fb08861074b188483143e3472b18c5ff0bba58be2b9857500f134766dc85e3002a00447358559130625944968d1d2049287e00a8011143e12a292acaed15ea187492a546395de2b6457b8acb16062bf430e9462ac5b12dca81562b8906566ab14d1070fa1589e5808d0315de2bdc6c38afcac4b1f9c3e555ff80de57fa74fc0ad1d3d57feb10807b083a57fc2f15623934a4d0aad5cad515fe156cad556218ae615d403b561fa16258543ed89b1135e251c6078d85200e1eda6c2caed15ea361457d561da00e1ee2b0dc07b2c3301fc3055617960640bc8148b17268558565778ad915962c0c8178d2aac274a3457c5029a0522c0aaffc4a70956006450f55f980c6019420f406fabfe01bcafc960d299158461ff8a9eac170ffc70055ff80de57e4b06801305ce23a4b0586310cb657fab07cac915ea4e8c57d560d834e067c6895605a00e5814576560bac1618d4b00560b80f657e400d80172ae2580e0ab8063094957e6037801b2bf2580c318865b2c16004c0a981a70bc23b5427284a2ac170cc41759609850e079ab03c43b087a004ab01d5f900de1074b0181a72991581657a86c315f5580e2f08153299157e603795f8ac030bbc17386b8abff0cb40f355fd87de3f1a64dcc9b160157e600d84a7094618c432d80630a0e57e4afdc1a7033e1782afcc017002623a40ab82e70bc61e540f355f7888210fc00955f5abd657ce02795f195762ac49468ab49d3f05c40ab406f80fa01bc03f8e9f088557be33d867f009e2aac55d8ab32b7e2ad2af6caa9154650e4af055eb809e2ae2af4cbe5223d578e6b88aca9d3f3a7c2b685ff0bba1374af155e595da579457d55e7862e32e2af2cd8715e9578e2b6801b23ea1292793c54b1e4d57865508ff715313a7e00d8e9f09ba128aaefc129025605dc07355dd8c4619caaedcab5154630f453c55d98ab62b4aaebcad31546202c53c4e9f80de01fc03e8e9f08855756a708ad0aba7156c556557d8526079a74fc06f00fa006c00b8db91bf3055c03184a29b7317fc2f0406f86623a7c2b68b751d3e15b403783310036120cabe84a500ca141c28695931bf215b42ee8537148e4bac1e687d1066201640f08db8ab47251c69995d12b9d36e6858868100fe108c18687830f4e0dec1ad80eb2b461f6c4d889471a66573cae88ac91b722bd2ae8d0b12b49573e5738ac12b8f12dc52555a58c8e409455081f71519568e5658b03096e40a494185acaafb3a7c97583cd0fa2108c24184392afa14bc523959baa1645c464d557dab4a3a7a64dcaf315d62bfc88f8c9b2049542e5808b030f362dbc814532ba13e1f6274fc06f00363a7c33d84a69d3f01bc198801b002e108cad186310cb619f4251806300ca141c2868a472ba255f429b8e9f11a61f4407383e70796079c10f837506d2542c9958c3520ae573a995cb0114fe413c9954e9f80fe3a7aacbcb01192e2b62abec06f2b46574400d84a30a0e291c031865b0c620cc400b84232b361784acb83d9079a1c5c0f395a7043e571c580957d160557462ff87412b2d573ea708af2ab2717fcac955cd83ee08f274fc30d1d3d569e1ad836107360392037c33100de15b45ba806f25d60f343e884390906569c2978a47255b4ab4ae255cb874e5372ae2cac92b8a2bea956d0b1200e455c9568c391362251c69986432b932b9c7fb8ac0ab630e9c1ad52ad95962bdc81492ad1ee5455e8038afd15e22ba4ad99156ab4f01bcad2c56d003656942ee406f80de10e4198801b0846568c318865b0946141c52380590ab2569c3e883cb03ce087cae095b10e42571e3ef89b11a663284adec6772b6b12dc56155a78cfe56d4ad387ab2b7957165818af52b7f50e47fb55bd8662108cadf95c12b7a1f6c4d88ce30b52570e075837aab832bf457895b30e564bb2adfc423043e56e4ade87db1362338c2d384b729c22b0aadecacb2b77456c56c55b995fa538457855b5884656c43ed89b1136e338c41085a72b6a56caadbd03314ed56d625b8a8529be29baad9c4b7158956c65658afd273a2bdaad6d4e115cd495657d8b0315ea2bb436192550c8542c630d90b0ab4f1ffc845406f86621a0c318865b00de4bac1ec8ecfa99a079a037c6830c6210e419884230906569c2978a472b423b3c03755abab5a2be2037d5ab15f62c0c57f8af500de1e6aad5d5ab2b5a1e6c4c6898b17de2f943ed95af9c0e2b62ad6caf3183e2b52ad5cad3192e2be2ad4ca470bf214e2ad3c4390036128cacb8507148e17e2ad2c4dd0949568e00d84a6ab4320043e5559f86b60d841d280e4ab3b187411e559bab361374a60559b8bc20f343e85599954e2a945518d251541565e00d84a30a0e1434acac0410a71564e2ee95918ada129aac7c41300cd563628684a2ab17260c5b693a8a5fb4bf449655898a2e1adaac3c06709ca40eaac2c3250d721bbc7ee93dfa7ae4f7aac1c1a3033a0f92ac0c4b70ab613145e088a4aaff04b47fd9008848707dc1c1824291f723ec994557d955208ac54a957b871635e27dbc5731f6d55e64ae8950aaef088cabac72f0ce554b6009952c9e5f188c7975573892631645f78d9d167b2e7c8c28585167a15f299fc415267d4e1e1929386aae315b49758ed50bc549f693e85a2aadf) (ReplayFast.packedGroup 6 0x19ec2f490090b2616642f5856d0846120cb3496db2d0a5ab40dd8e0cadb717a42118323290a0d841f396b2ad6301bcb6a96a70ada193cb58554795e62bfc5638af92a8e3e547b955e1abc22a8ab6ccaf515923fdc57d56d785de1faab58c43f2d615b56684806eada7013cb68caad2ba6325ab67c1e700ed5b365568ad9046a2a6a602cc051c0d31161c98c44ad970e6c67556b1ad625ad43cb56c9847a2bb2b63c07d00f65b1c3a788b09fdb0a0c00986351fd95b1e0d1819f00ea0cbc05d56c587ea3b2493283bead83306c55856bf8a265b0425556a7ad7e5a9cb0cc1a72c3154ce1779532ad871ffc63356c18ada48c425280192d5d5afe03785132d4e069c2ff843f002a1292b12ce6b1e2a005400980112c495a9eb53856d00de5aec00c96bd88e65abab5dc06f2d73144c25256b79cf6055ab5ac32d065e01e250fd605143d5ace3cd898d181e1eec9cd8a7cad635ab476a80112d5f0f5c2f256ad80fa067c76a85e4ad4f01bcb52c51309555a8e03f8442a6571e6c7038ad49fdf42c47f7518195ae508c57f4fef8f6e268c4ce894717ca40a4321932a9a3b17fcaa14a1f98b2303c3db8d8487af05d40cf815680df108c0378d1d143e4604327865b2c023fbc24f856d2c1a0f5cb51969100f25a7433d874f0d720f5465f56a387ae58045b094f91a2601e414283cd0d720b0c3b6874e87af15b41eb87e90d720f543cb43d78ada344c1eb8cbead3f479420884130796019c28386bc9fdf3fbc0d38a1f1a3a460432796012d4601bc211967b2d4214dc00a969f2d393fbe68e8a1f2cf63fbab4cd3d706c14606b519699143e5a94b538d1d00de5834b48856d084648c4b5085e30e2e14dc8c083d9002a1af449f86190fc25aae4d896a99a66330ab53c435143d5a96b209698ad4710e450f5699943e3474037841d2bf64ffc7f796992d4214dc00a84a6ad431adc35d879107b2178ab4cc2ef162601da7f7c5dd0bc21e441ec86bc943f287cb4c960d1a3a193cb008fef08855a7600896949fdf5a64b068d1d143e193cb00806f0906127c7f78a53002224fc3f387e90d72591414784b7055e1e0c00e854b25ee13127f7d6011a263fbc0ab806128d21ae4b4e8442ad3f19ec3a7569d8e2e3fbc49f873b003a023e25b854b011d5a6668e8a1f0c9e58040379699034e294c00a922ead3700448de80152846260ab4ccd1d143e193c0378fb7245d3fbe2ba8fef0021584e0cf80750aea177a917d67b2c6a128a50fd61300de347450f960d245e110ab47d3f528e548be0378d1d143e5834b09856d16460054b2087e9245e5a3c25256139a3a0bbc9178df8a8072bac580961315fd287e20e95fb1bf2287cb1785dd14a614dca01968f80ca51aa50fc41d143e00542f184a90f2258d603294729bf30bbc825946a9a3b34746fc864f2d1e15b4b1a9570ad2f388488f568f80de3474b478df8ad2b25dc8b8896aad272d84b2785dcad23004429793fead1f193c21c968d2cf64ffcb45568d865650529ffc57527fd5a2e4b5898312ca5a0449f5547956e2bcc57f8af92a8e2a92b44caf715964e8c57e4d4386523a025e2cb0115962a545548a7f096e350c0228bc4ad0b59a43cd898d1326262c60788b919ba2dac5f296852d0f447cb37cac3151a59bc53b568595762bdc5818acb15520c5c1fa87b90c4612dc3388693077d5a0e57b8b0315964fdc57e567395e659cc57f567facfe2c0ab40c55b218d59fe57b8b012cfb349457e4d4d956e2c046a68a90acf7141c23984a2acf31c8455a566b956e2a9418b83c0acb7036406b841b0586019a6fcd66b2cb637e4b0c5677ab6616bab3acaf715962bf425b855b0c461c647775673958e4fdc57c5671ac423b72b37c4b723d559b67898abaacd7596c6fc844300fe3b5403796210bb959a65808af3158e599e88f84b72ccb3884525519da33a2712b31cab30d8a2ad2b01caf70d8a2bf26fcd65b1a3a193c03784231bf2127c2b69571025e3a7cb0187e70bfe55bc3cb8315016e055c03b8981007600f4493816f07de3b741b283c1271e048c45c93a911ba3fd26fccd1d0cb6193c03784831bf21f9c2ff87cb1daa598c33d96650f2e178c05b902b00c6550c90e56658ab215cc2ba898112ca260c60f801cacc737e468e965b0bfe1f9c3e5806f0906597cb30938f087e51c47358f15236f0e1c8db56618c9e3b72b2fc5590ae615d4b2ec983192e25dab2dc07d1daa57ea730c3171cc1596656c8abb15ee2aa45808317070e188c6f55657abd65944b2a823515662aac9fb8ab4acab2a8c54c93f7154159460278aba97972f2c4e84df99a3a193c03784412c0615cc2ba964f1bf21782b01c7970bbe177405b964e9a3b34742b6960300de55c40aa964f0bba0f5cb2856538ffa1e0c3415651887215b43cb84772029593e76a847300f15866b0c8442a0ef41dc54b564d95d62bcc57f8ac722e71b2c8b94cb9862e232c65c56039a3a5834b0184432c3234742b6807f1daa1772b25c0b301f9590eb2287830f4a1ff2b01cd1d2ae2067cb2185ff087e00540089602ac932acc5588ab727622ad2b23c3a506b959162868550ac873474b20c56d2c7f48c42ee563d8e561a8ab1dc5e302aa4052b1cc011003958de01e8118a5fb260497e896a9a3b347420e84a70ae611dc2f1963587ae1e5ab19c98112ee58964b2892d0f36)) (q (ReplayFast.packedGroup 6 0x337c2d457798fde017c4015777abba2bd2bbac795207e58825adcb5b20a55dce030814b00ee0a3abb8d67b245e5d54009569b8bfe5a6abb7c64f0f2d5db6664864f2cf6128c2f180631e3e1e5abb5d72b0bc15da6a9481faaecf1d7cbb2c30115155d8e1cc970eaec303ac34c575f885259e2baec7970d3218d4badc0ab00795d660ab94d70a6e1782babcacf2e775cec56b57558d6e0ba435e4d5b95de186c6ad574f84fe5d3c03b5433802650caba9c6bb00fe0a3aba8cd031e6d412e3a3904aae9f08a40f3574d845a0bc279bc0111cd6004c4968f3700395d2e56b8aa7101629f2ba4c20103cd5d1e03d874f2e595d1655a8ec915455d0e3a3827f0d715d060a88074aa9f0cbcaa7564b9162019a8bed17d045a0ddc1bf839f2c955cfe3f997370bb933266648682ae7b08341ad573ba51a2b4ab9cd6412ae25c2c2cf57378a623b52b80c2b306c1590eb2095710b3e180474f4cc9801a3324b2196f12e6e1a2470680630a0e5be42f197230fa240ac05997011eed5cde3c8856d287610748095643ab22590ab9ac0632bf2569ab99d131077d5cc61fa83c4ad7318d4a6b86b8ac875ae4b21572f80ea03ec05d57198c6a0a0c35e5643ae3233243448e0d00c6019428384a72df2178cb9191e92056005ca5086bb051e167c03f83092c855cb60a381512e3b5c74033572b833a05441bf81dd00e955761bf83772aba00f2b94c04f156e2aecb93d04f18b95c965b78bd8ae3f5c7c73557238bba5c2c2f15721946e0dfab8cd6b92e315c7e00891bf28e246f48ea892d07de44fab8ec8b100e95c6e74f8360ae330034664873b2462129435b86bb0bc6018c0328793146e3f4c1bf57179a722b22b8ac80724793326ac88cc8ae271e541bf837707364eaab88d6f50fb55c3e1bc8377007a08bc7a9570daae24884b85c1a11d3d58fe25d85a699933324b78963f001a48c425285e300c61f448158fd31eee02b4b80c68907325b6c127837ca2fb00448be881f06fd33266648483094a542c27a97009937326cb84c79b2e0f262cb82cbe52e071f6c3eb872b2de95c06b2690b10f3626344c9898b1892316466e8be523361f6c3eb909f047a190c01282a923da40945108ab319323e0c857502995de2bdc5819029162e34dab7fcab1156641dc30e8646adfb10a455856fb96d63282b7cd231094a144c2ee56f788522ae264dcab70852326ab7ac42915653326ac88cc8ade707dc55356f18bd21552b12c5ff0c025892b5dc01102ad5ade5759423159d332691884a5094e018c289947519925ada267c1f72b3912a6b6087bb1a6e3db21e4cab9154e47fc53e406f8e421cac578400d899e347400684cf00de144cb7784a92d76193c32d867f243a15b4a4b83c92dcd12a60378513099e12a4327865b243a3fbe2b68e30879310ec18883c90f2d12a60378513001a5bbc2678483095217a421c90b12c0a108c50f89af0fb63fbc58156eb864a5baab77c67b09495b8e17382e105854dae21a832b26d55b562f281750bf95ab621d85ff00295a1e14286bc801b133c0068d1d88ee5a32006c4cf00de144c21196d50bd2525c68e800d1c1a5aec32796e72ce645c4b3f4d5b95de2bf46ad8b029c1b19f4252400d801a1a2a5e2c1a72d59003603796d50bd2144c26785992d76196cb4c864f1a3a525c2f596e309061ff4b779009084610dc0dd8e0d178a5a1c1428fed0d7a1ae427594a1001a4ea2b43d6690f36264c4c58cdd17ca5a1ab77c07f2c8a54cab76c92d047a25dab75c331043155b67a9956d09d61aeab74c5ff0e8a3f92b4cc3252d315b9eb0082852d8f1ae435e84eb0e9d5a9e5a984112af72004843551b96a610448434d1d8872133a1eac6c527290f261ea83c90585133e03785132d4e193c32d8d1d2c02546c529957b243a1664a4b856d0cfe19ecb0096c71dba1e5c7f684cf2d6a0cbc493823523a9294e00d96af14a6069c00a557b80de55ec2b68d08adcb172c35b85370e9d5b8e2c98d08aaf7546c68e96a70c9e01bc68485990bd2525cb008edd2af619f4b638442acc300ec12f557b809e2ae455b8a832af62a5aa8dcd1d2d4e193cb00865b00de144cb7096af2cc219ec33f921d0ada17a43cb842308823b74b5a832d065e51c473583ef12660074495951b21855b862e587e90d6d5b7e55b8ec9154959860378d1d2d5e5a9c32796d50ada17ac2cc8593292e5984b008423088206ec7f687972d6a0cbc1b2938f237a51c401d812d07d24e6c9d4566180de3474b5796d52d4e15b4b3056af8ae65abab61c797202e0ca403a56af803213b4b5755dbaca21f6c4da8eb72bb62af46ff8ad2abb7576cb0cc04f2a8f37fc555538995b22aa467f8a7e9a3b58649c48d1d2a8d4e269c49619ac32551a9c4c06f2daa164c2cc85eb2d4e551c2e4864f0fce17fc3cb964527121ec41b28796a7131f9c9c496deacc75b0cb3187b6adbf069c21f95f7065e26b48de96dd9cca00729c4c1a70cfa54cc80492e7002600448de8e0d27115af62ad8ad6ad3701dcb4d554780de551c00c85732d795b0e76496b195463a3c550532b922e3124995568595aa2adc5798aa50ab6381c311831724c1595e0bf818106c1551eb53806f2daa164c2f496b12d0a551cb61867f2cad551e2f485990cb6108c34596db2a8e45c4b4456db873233aab42d6b100de5b54b53865b0cfa) (q (ReplayFast.packedGroup 6 0x3424b3d865b243a018c66487970aea44f4bf2855900ca5c82bf2caab155a5e3c55a5721af3a15f4b90579d9232245c66e89a32f9e5f42b90cabd15a62a6c25b854b062e3cbc2368ad101d65c8435e513d80c657e488dc36106b60ea40724cc98f2a178c8f48f1e8337066c66485e91a1127ee20a89fa99935e740cd8cc90cb644f433e8d090b32446cbf28ab6afd32b1c58097e7a3061f6abf2cb012fc7462457f57e1981e5f3a8c9d1932769446e3cd898d181e446cbf097cea2372ae4581911b15255f8671d8daaa27b5e7489e8b0115f21c8457f97df956e306c5e18d14a27b5e740cd8cc90cb6342434585992db61e6c4c6898b181e2f94be78ab9227a2c0abeec38b18b95f6e827879d131a303cbe795eaafa716e4b68579d801a066c6648d090ada193c24197d32fb6017c3cb8f15065a5e72bedcac7096e2bfc57c854b098a23dc6078edd2dbd5f4e0cd8cc91a1215b432797d2afb32b24bebccc515e95f4ebe987972fab0cb41978980afa71e6c4c68c0f1dba5f3abe8cafb1e062b22be7c7bb2f9b0fbc1ff8a96af975f04b6c57c9a5ea306abe0c7bb0f6e3db4362973398362ad24fdc3231dba15d4ad3419b93f65cccbdd89fb2e6633240cd87cb0fa25f042509287100219f48279651009e1e74be3cab315565f164c9872b2f87188c5b58cc2af83120cbdf91218f36262c5f28cdf2e225f0489095d2af83448469c8aaaaf7f508c56c5733999227ec0cd87cb2e6619f440057338f961f441f3865b0c9e120c345876920261ae428384eb2cf609ac15992870ada410c0b985df2f7e2adc5808aa508520c5cb998ddaaf7f415c4c9898b19ba2dac66f919b009e2aac5418abb13a2182c0c28d39248212bc25b87890ace1cd4bdecbeb0ce95ee65598af5151a48fc53b419b93f6066cbdc97bbae6a2c02bdcd7092f6f2aec2dc8b02af6b10a455557af8bc25ebc0ab57b3af661e6cb40caf3158e5a0456a57b3931a262c5f78be50fae1cacbd8ce0715a15ebe2ba85dcaf5b207c7a9837caf570f9c05e8360af530e041be579b8aea5e6abd3cab5046a2a8abd1cab3046a2a82ba7c0b300794fa69f48aa2ae8f53845595735956e10a4b345729a452565ab8ecab315563fdc55a522f834a48bab44d689160148be0ce85e083373324327922f0ada35bc4fd819b0cfa5c74b2297290ffa50cab94c7170e7e5284a38952d237e46f468a839118015c76664864f245e15b4bc65433aad61ae2917ccc9033619f44fd865b0c9e59ec251922f0d6e1af400b871703c65cd4b944d6f89d635ba750d4d72d9d0d36a6b81e683375d3c4fd8cc90cb6193c00684830d165d64701856d09420d342cb8ea10336182c4f3c4eb13cd066e03e807b2a9e066c0d281a10e9e02ec0c1971c9d435d642b68d130bba13acba385bb073e3a84a1980612d753a86116837d016600f4196903f2d710d362b6859f017a3a845638b0115f2152c390834c9d431e6c4c58be51d422ae46ed8b029d433a84baf917108520e1c54b575f870e2aa2750c79b131a317c4c597a31d425d7c8b84ea195763a8455457a5a8e2376ca964e038646380abd1cc5d159612dc6465759acf6128c91786b70d7a5d5403180172eb201f43a7578b82e63c7abb8c32d065e249c11a8932aec702ec07585a8ad9f1ae46e996cf0e9d5d3e20d83232bf227ec664865b0c9e128c345856d2db65c8c0be80d909d6107c159974f1be92f5e6e9837c93f73324327800d17ae1f446ea976313f65e2cbb857a1958641847d2579f8bbe178c2ff8ed4aee31e5c196832f2c9e441c2f149fbaec633245eb87d10f96193c59197710c021f8c3cb96b90d7227ecbcec32f00ed063e1e283bf031e04fabb8d763164633245eb87d10c9e177c2ee81730a0e019cba1978d2d755dae7818a98aec72f5c6ea87d1001a1e542b685752ed65dc488397990bfe128c34597631eed5e6e3ca837f103e5e0c01f57998fe65cdc2f057718ada3324327800d06e25dc2bb5ccc917ae15b43ca8dd50c9e0034300976b2f155e5e3b082a50eb95e5653890f1150d2f5e0068bd70c025e1ca8e5793878a0f041688278aed759ecbb586bcaf231acc14185e1028e019abc7c54b096e381c5f884c49aef2b1c57c854b096e35dc33b578daa9e1e5abc5c6012f1301ec03e94c4af0f1804006805eaef300440a5974300cd5db65b583ff2bc12f5e5eb976d0ada5de4591800d10065e1a5e4cbc913995e1e3f787ed0e2e1d1c0088f15002624fc3cd8c43896e32344c54bd7aef23324327873b2eda15b459196b90cfa1e5c18a8edd065e2f5c4d689331302249c481803112ee24ac682838707de310c7c4898d1316470449c8f8318be337c04b90ff095e465abbcccc92eda15b4ab897790c9e1e5c05b8edd065a00744c0892712ee259449983870d8a4d02bbcccc92eda15b4ab88e9f0b3e15e432785bb01fe19f43cb8f1f016e058418a8edd065a2f5c4d689331302249c4818977125625947c483f507164d048e086d30da2025c8dd576d99920034241976d0ab215d4bbc83712efa1d1cb5c9620aefb46f40098c9713055de62ba87950ab2196c32784832ef217fcbbe969b002640fcbc2c8030fd95e0e3ca822f06fd5df632d84830cfa128c03185ff2d3657e4bbe57819a722af2bbec0132b4e08bc1bf80eb2ef95dfe7c48ac8aefb5a1482b898b2ef7) (ReplayFast.packedGroup 6 0x34b3d8125148e367a092c791024a15b432d921d00c659ec2ba8795021e00347e387cb0f4a1e9c0739807245e0de2c03c1bb2afe56a607e83789f8f1e44092856d0cb64874286806500c60104b3d867b0336043c00698071f8e1e542ac96832b8a01bcb2986232b52054c1ef83e507ce09ac5c495c0aca72b0c7728af0ab5356a41f385592b8a5a0c03787950f22188cb2985d72b820f941358b88ab531e543c883df03be175cad496089f8f19ec32d87950f22604c3d3842103be2f325f8d66f17e25ec25c4c6c517123f1ac0ad7d1196a5b62c09c7ef0fda17fc81f874cb00f15d43ca8d9e824b15b409284a6899f25dc499892d1256133c4b257a1849e0bc2b79c2591799597eb798a929ac32bfc5758aa515e60ffc6e04cab99562762092cd61024959761ff8fc6824b15d42b68559090659742b681252cf6066c2418a472f3260042b6967b0f2a597abccd6732ef71e6c4c68bef2f62508cb76cad32b3f4e8c55e4d778f2a1e44c0341258ada043c2ba84a300c6039c2ac84831aee25dc01d8983126600f403a8cf9019206ec09289309aef15b40cd87cb021e15d4251806301ce1434b3d865b0f2a15640068a471aee375433e87692012567c2eb92e707ca0774b76812501d65dec4c59057158e2c048638af2addb0eb41bb559f80821e543c885e10a72567a6bbc56d2cf6066c52387d10f2a1e4400684832b425e641f281e70bae087c3f987171aee1e6c4c98cdd16d65774bd056538bc256a4acfc1532f0d3ece5788e49151927f614683e4821f066c00683252b3e043c2898599292e4f5c7d99698821f567c2b6819b064a003424188d3021e27f4b2985970f4a1eac91884a52df20d7c3cb93ff00ca076c10b893f125a260480a86810fda007425b87170daa334ab29c10f0336567c2b689fd27ca00342cf923101b2594aa0cca5514422b0c4f28a77151a5064b375653ae4230724fec3252edd043e0cd959f0906043c2cb89fd24624ffc34496532162604c0f482032dd9604eb6d8688aca70c945238977125a186c11e81e91c1616eab19cc5d12d527f632d825389425a62087d59f0ada167c06c80e1017a4f940cd88d3064a00342419815021e27f428385dd0d12094c4bb892d13021e6c4c68c59204a259480a9593807e1ceca5642538336567c2b68483001a234c9f2859f01c2036405e810f13fa141c2ee804d0d1247a42869815064a080cc0995930a6e5c84129835b04ba594a129c68906ae594c129837c93fb0c949eb806707ba0a041429632821f6054192864f0cb6128433e904327b24f5c14c838107ba0a041428977127e00c446c8903130224c449589650f46188c022810f132626546248cdd16d6314491e91c52aee27f408958158d060c9432d84a127b24f5c033838107ba0a141408977127e260400e89650a961c6436292bab0270c941018013050e08a418483dd06ae097ac08cde712d5567e684959eb01f2bfc58197c595ea2b24be2879ab01b24fcc05c01d27462592c03c01304525822acfd59f094d6016607961c9b833704812577d95d62a2c84f977caea325dc03b807900ea5d42bffd70f06fe0e6cb9057a3a5262d22acfc19b001a5e8c327865b2b3e19ec469832509061e5c2ac9805300d5e661e982872f3236e4bff5807983a0e74075835f017a601c57d98091591601ec038ad3157a60262a584b708d9601e2c089131232337c66e85ab2b66307cbd05805a7fe291c4c1893f22b60072758ceb11f8d600e38c9522ac13582400957ff8c02004aacfc64f03360034bd183250906567c33e84a300c60194b2f97ff30035eccb9457ffa7fe561c523871712ee24acbbe896aaf0f004c143822f03cd5df61c88c5cacbf5e1c327819b27fe003424187970ab2597c02f85ff0bae2dfcbbe57fd8e76561aacfc19b11a6193c00697a327fe120cacf97fb2f6659fabfdca4700f25fe635b97550e9d567e0cd800d2f464ffc469868b0cb60c9425180632b3e0f9c286864f09060104bfc96730f3626344c98c0f19ba1eecbe857f9add25d54523898300ea156cbbe57a3864a141c20e93d70cb60f74620969902aa1d2414282812c9d5d4e02797a32f4e2ac45418a970e363bcab90d22f01f9066e0cd97210ada02bc89e97532dde48c403180650a2617742f191e92056182c00b8e7b00fe1cf4bfb5747843e013cba35753ae4202bc89e9231094a018c03285130ada17742f191e9203640ac30580172ea639eabfbc28f0d755fd62b697230b3d5fce8f38076aeb35d6c08c5721815e129aaead5f906b502be0cd864f2e4257542b685e92ade1e5c3d2859f015e0cb43bb55d5ae42066c33d865b0c9e44f40068483243a3424b3d806300ca5d643e587d119921e9c20c879706be156405e928f043e59d403795d50fae26c448b8580aceb59d456c57f18ada5c8cab88ed52fdb01f474f513da27a066c3fa8ef70f961f34289855516a60af4327921ca27b00340cd913d2e425fb2bf7c6af0f2d5fb62b69231094a5be4031851328ea18042ff972320565aec2cf8e7b0e8e1e943f657eb86460e7467587972fab076c4ff5721833644f42b6864f0f2e19ec2418edd2e422aac55c8ab5152e12dc2a583ff098a303447b5721afaa5c84196832f00395c86196832f135a24cc2a59046a27b44f4253491b950e246c54d513d890600340cd867b0c9e)))) (q (q (ReplayFast.packedGroup 6 0x7841bb519395d22bbca1c95cea0471b0cad94f3d95ee2b0c578806f1d4350e46614d858336203c09287d3226e178c1e8814d021e5dbc7f884a499a71fe47ae4b7ba162608403787d7136226bc4a38c0f2c3a3612407c7d30eda04940cd810f001a1f4440796932d360cc4a52480f890644dc9ff91e9101e17fc5bd83311e7a004a5bdc965126626045bd801d0d8a334c9f8902299a7259400e86c50cfe4e544954b7b8cf61fe4496893f0fda1b2c25b871719a5203e4078b7b226e4ffc79b92fc901f203c5bdc33107ba0794718480f8cf618dc71847d38eda04940cd800d101e1f4c5b085dd0bbe53dcac88b7b02a60f4c15e8ea12fde1fca750c5072dde13ac8c986351d41464e28396ef09d601dc3a786b90c9e4bf23e9c80f0eda04940cd800d2e4a1f4c20984110f96019c3fa85072c751f4e006819b2e4a1f4c40783e7024a120c8c98bdf003a260479b892d0c361b548d48642a32700340cd9725232658cc006819b2e4a04942978f2b1bea1e5a8c9c00d03365c94092864f1ade37d465f480f824a066c00687d1101e53dc1428e88a07f296c4c1480f801a066c7d78125101e2f7c01f803d27a2178cae693c680e7337c039480f901e00340cd8faf207e464cb19d3ff25f94f1e35e83db0f2d464e2ec83df06664bf281fc19b024a3cde3278e30901f00340cd8faf0fa71db433d819b24624ffc49686811256120c087893303ee2f644a18be500f201dc01e803f024a47a4b77806500c60034b67476d901e04940cd800d09061db48c99725278e1f4c81f8f2b27fe178c8f4897700ee01e41e997a90f3a1aec4c6874f18b21f8c3e58f36a07f120c81f8507297e5c947a68bdf2ea11f4e8c993c7001a066c407876d2e4a120c3e98f2b0fa24ffcba847d3a3264f1c006819b101e1db4b928125090635bcb1993ff2ff21adc3f187d32ea158ce4079193278e00340cd876d2e4a120c2ec87d107be0cccba853c7801a066c407876d2e4a04949e3977d1c1a141c9ff85e312ee0f4cbd486bb0e2e1cecb19577da3261a22b92ca470bb227f2795c7930bb23caa9e3c80f024a066c0068faf278e383403180650a0e4ffc8f48977007e00f403b80792f521e744c58be52d9f566cae6c79306fd566ebfe95871cde54b27d7c3311f5d4f1e8c9876d101e066c087800d0906566c30c879307ba0f7c7ef86b502aa4f1c4bb89332b9a24b2acdd1930eda203c092819b021e0034241959b17be45caacdc4832b3617641ef833322e53d3681f85d913fa35bc6fa83e5050a0a2c033817d2d9e3d34b484df586660f3c03b8df4add75fe42ec83df06665b3e4bb801d12d65ea4919559ba7fe47a435b93c712ee24cc4b587172fb94f462ec8c72a327203c0928d0b033540fe2f183d30d7927f619889fc9e9b069405d4bdf8c020ccc0aa936f2d211db640781250336043c006848316c217742ef94f72b22141c2758153050a3d343b68e0d207e0f74198897700ee5ea45ef503f850a054c5b08b7b057a40fcb67863525f940fe0a993d1237a47541c38bdf97be3cda3b6cf4d021e203c0cd812529ee0a142ef81530bba13ac00684830d0a40fc1ee8caf2dd61db4161503f96c22dec15e91730c6a412481f8012a2e725dc499892d1256415c0fb97249e9b203c0cd812529ee0a140068e8916f632fa407d8170ea66064c0681c11e9a42c4092819b021e0034241977d226e178c8f491730f6a607c1198e0d094e13d43e8929d07ce0f4c3b4877b2b36004c28d9193304a28a452e8af32cd210ac216880f29c16096858879b131a264c4c58c5919ba2dac5f28c312336573c11e864305521f5c038c2d90e562884372842d00e1608e0db940aa3272c04baf9192ab3708a417851938f3a265c410898b19be264c5b58acb146227d4af18f89095e34e444480a31b0145cec0c980d03823d34241950b2b36603c8b9879b204a608a8b9caf3158e45cc5755025a1621e6c4c689931316265462c8cdd16d62f9475b919b2b9e1f5c321823d204a0b6437080251442464c5615823931a264c4c58c49181e33745b58cdf0f72466cae786cb0dc228844f28ac31f1212bc69c923d0146201ac10caef15ee3704581581f9e9a1a22bbecf4d024a5be2ad2d057131a3164858977d2b4a597c3234b5980de2d62c0ec22b06ee09640f3581b80de1f5ac0cd81703360494c068f4d021e0034c0c8dd52f3e053419884832c4a1d0c14383dd08420c1c17881e10f2d6066092800d2e7d605e7a68682b0232bcc57f8dc115d56036092819b001a5a4c89b93ff12ee2594bd49811033604947a6800d2d2644dc9ff97a9301a01dc2418dd52c496036b49913727fe25dc4b2892d09064ec400e4f4d824a066c32780591e995a6e2ee85df0a0e05340334fc7866253347e34f4d8cb6193c092819b021e00342419693226e4ffc2f191e912ee24cc4b2814d2f52603433e892b127e60444bb86231206236401894af138226043cf84b72d36264c4ca8c491c9a410c5b58eb71f06159c2b282990cea43fc7a68830b01b066c0929693226e4ffc4bb800d2f522594c06801d1e5225aabd4c03d007e5ea2c06c12503365e7c0aa980d12ed604e4b293a3127d601e9428066ab2304940cd94f7250b10443e84c299636159c942471b97a21c6c6144fc78502079a092c1252b21367e0378ea2824b15b42ba87950336) (ReplayFast.packedGroup 6 0x17a42cc868127ea17242418c131c625facad14c138106049433d85130956525c2cc86812dde17245898b410e2e0a14bf59651009e1f5ca1b8aaa824b04946098cc90906518aae6c2e52b99518ebbd8ad515f24c968ad8ac696f310445bc4125824a020ca318b53182633242e6800d2bf90496041946316a604942ff86010fee591400a87432649589619195a6abfb455cafe561f8e56487ab0bc18b2769518e0418513182617f40c08cc9024a17342e4946308ee120c8c08c731dba5a14af3cd212f9d518e2419800a657173400691569827332404185e92656049424f847708be17242418c132c4a1e5c1919462abaf1e6c4c68c0f0952542e71f8a7ca8c70c541629463154a2bfc55b83f53021518e858879b131a264c4ca8c0f11a233745b58eb72f9e466c4f88a2d15ea2bb45648aa72d921844306856703e233147c481890a422c72609c49f18254cae00680830b9a525c8abc32b2579347695989a29993049423b80830b96120c58989e72eaa1c5c00a8cc90c025ca43eb932b1361332609280830b9611dcbaa89e7002a18042f48b41292e0ac4142849f0b322c4c38b868907635b6c1d88aff154e2c0c1c38c5c87635f3c4d1899d18922f943cd87d71601049604185cd0b920034241819b024a0ec4b788b530bd25dbc2aa83331306508c4bb43b18a26128c2e685c9292e155495e833309063cdc1d8455586620a041f243b180ee589480a4125810600340cd832b0b9a17241f2976f050a525c2aa4083824a00642b9847308ee0ec404185dc97af16c49f243b18fa2178c8f4879707a2441a041ccc9024a11cc23b876d010615cc00c800d1a3a0ec48ab8bd6a4ab37bc5494bd7af3e40ac03186010bfe12acb2185b10f4a1eac8078bd70fd9455e2ff8601002a0b142b9979f003240ac0b78161025e11ccb9184770906127cbb783151dba4306bf298150cfe4024b2a83f516f60e8cabf81230f4a03ac3f687170f76268c4d2899d122e338c6998f0711965ec4af39731084e09c48608fd515894306362875d1b2a2724502889c97e35764b3b4b7bb02a5f94b2a83f517e25f044d189a51352245c78388212bae5e5452d903287633474664812508e611dc3b68083001a586c1d843b39dca2aaa1d8c4832182585c92a9463216201bcc0d915716f65f9479e961f135e0ec41d9895d171a542aaf9c4832c2e495400d8231289a57cab0bc01b0cfe08c4a2695eea183120c24f92ac9b2336448108aa09b2340848608a8c9993020c6c8812508e611dc3b68d1d01061a0433d85730036006424196170956018c03295f9199240ac10b979f2c2a446cb81804f1362251cb7f5617801a049400c8473010611dc3b68d1d0d0219ec24196170b621e9480796292c6717fc30087ed0e860052b14cc1d2b45585e04181250ae611cc23b876d1a3a19ecb9c55a3ac2e58a4ad189b12e0558ae2ff8cd3002958a657a8ac92dee599aa85cac12c5a2b3a68ecd1d0249409623b8e30810704942398573010617721b3d1072e35020e09284730ae6006404183670bc647a4b144b5996b259ca609c4832a1658acb26980f0f36409460955fdab56262c3cd97baab572f9466f97031adf2b2c64dd2291a710d9e041812508ee11cc3b683670d06120c24f95ab0f3636144c68bef181e5ec4bf295fd30290d9e64d85ff024a15cc23991e9002a006c23b876d010600642f1902b00c20a540b7800d06ce1d0c344837386125d321b3c74308ee120c24f867d0b664024bb787ed0ef60bc41b98edd06ce04acb42879b131a2fbc60797cf2e95326e092808308e611dc3b68d6f0906326cb0bd617157535be6b796832e1259ca6b7c65b003211cc2b985e323d2441cb91867d1ade2aec5808b03152a0fbc1c88c149adf35bc9cad7e3156d35beb8189b1189236ac82b4083824a11cc2b985e3029a020c6b79395295e1a0a9cac12508e615cc2f1814d010635bc9ca8682abff2a6c0fb8a8696b32d643cd54bd8fa2126ca5e53958ea6049423985730bc605340418d6f0f6a11dc3b691e909064e5427a849b2bfe182ab13cbd3044d4f1e9e38ac2abff42c428d95ff15e62c04563963d15a957fec1297bea72b049423985730bc60534c0380829adf1274c034083824a11cc23b876d0ae6178c0a691e9010617fc00a8d6f0d0604942b984730bc6053423b876d010647a42ff8015001a35bc24193952bfe2bfc56b879b0ab658764c58cdf2e2d57feb5b95ff15e62b1c6968ad4abff1e6caff93d0a72b35bc3a1847709361a240338305272a0f443cb4d6f8906127c24e80671ade5e62ae6c2df058535be13e865b1add56469eb83dc9b0b508c56940838106049423984770eda120c6c2940319e226c4c0d96269b0b049423984770eda3612041c7fd0105529676d93d0a7e3427c73b53d195862cc49e3d13315a14e5613e97a10585020e09284730ae6178c8f484770eda36140a684830d12542c9ca83e730224f1c00a96450612020a9e3c483300246a424d830b00cd4e562418d852a161a240a6800d272a019c24d97b2a72b0c2c8d4801504fa3a228d4c52b0a6e1e0a6c2c483093e60026b7c30705860f44bb7480fae4e1f5c5798ac70fa726c431196a88edb15cc8f48d6f2eaa0052092c12503361db479b96f88edb203c3e9876d024a066c006913727fe178c1e88d850f961fd43d38797202a)) (q (ReplayFast.packedGroup 6 0x5a02ae6c435002138b63ed87d705b2525c3dd8611053238b272bc79b131a262c4ca8c0f17ca3adc3eb872b0fb61f5c16c8f511442279457a8ac31cae1edaad2c67d2b4937ee2cd8dfb0b455696ad295bd958e2bcc39587d38fa61f5aad2c79b1316337c5f2899316d63b6c52a89e515862a343ed84b719323e2469c84af03221e242b397bcab474af4a4b55919a260f8415e9496a8c71cac77753f3a30a12c45f552ed89ce01e2961c4e700294ab60aa92aca0b3019482c52ad8c5e18c403b8fb4a4cb18bc318968aa2e73dfcab5480fb01e203c8ab8b00901f45cc579872b101d45ce82b898b17ca1f5c39593d0a2af355c554502998820f8c17382909c6f203444d4d6fa9221e5c3328573041625da5f9d66920ae262c6248be519be2fcc6b74d258c5e18c401f955c97e71f64884911f26c62bd25a5c2bd0841172615e83e0833718bc318803c821f15cc00a81530bc9020e565920f15f90036087800d2d4a020a057ca9115d638dc55240a787fe2a92006c0a7001a2fcc0cd8b4b0106066c0878d25015e029c2b98bf30bde11cc2f28fd30a26172433f801902ae01ec188801b00fa2d4c32d864f001a120cbfc829705860f9c94395ed2ede41bc18a83810746013cb6692c314d9066e69280af08e6066a6c2d5cd04612fce69280af08e615cc00c864f021e029c041800d090640a42f785e5025e055c03e807b17e6017c3f9976f0e9a0c546c28b4104d63b748ab8ad52f1e2b1a8abd6d10f3626344c988b919ba5dac1f483c497e734940578019010640a42f784730ae6029c2f2815700fa193c087848317e65fe4a314bf3821e020c8148d25015e196c5a9857322ae2fcc5a082b30f99455e33e864f09063b74b6997352cb144f694395a6a0533494087848323025f4c56a97c9156d4096bef8b009f8f01dc3a64d859b0a2be279bc54b1579349632d864f021e020c289968d243933269eb8325223532d66738aa098275774ade419b821e020c28980a70ae65b52087c0a701060034241856d0b2617ac2cc94970bd2043c0cd87ef00be1fcc3d387171826332489e801908e611dc2f287970d0e04bc7e98157062a01f403d81950e9a049c5a0804d04d60acc15782b106c6097c10f8d2515922bb477a8cb52fa1349669293292fc22542692ca9f15625b0493297309993020c2898c130ada4fd4718419b814e020c6098d250bd217ac2b684831992066c00c847308ee17940ab807d2ff24ab2664c083182634942f4800d09064ab4a4b8cc9050a2d02706c5f9008214e4a96801300de007449f89650c463a82692c10f014e020c289867b0d024fd491885e90bd615b400684830bca34947188fd32c5137d6b4c832505625642692c10f0cf648c404185130d024fd4b7785e9292e164c589968720261c5c63395eb2ca23a8cbe745d38e762c4a087c10f0106029c00685d30bd254722e9c00d021e029c02f410f821e174c3414cc98bd2525c1d887930c6a4af40aa92fc8ba7043c04185e9292e15b4053800d0906193c32d849f03360ec47e38cc902aa00744b296731a4a60521d8d687050a174c2758555257a37d41f0410f810617a460994970b32144c241810f0d120ec48589029301e59343cd898d1326262c6078b6b17ca12a4ae7823d03d21f5c673969922110ec623b847316262d04b43871705620ec25adc7bb07de2aea087c0830bd2304ca4b856d014e144c00684830336043c7068b5b205233240aa917306620a041ee83e72b4a6042664c5e50aaa4af4199964e96b7525c1428b5b0f2618d495e815522e5304e2b68f3696b7525c35e85d322ad172633d84aa824b0acc35e40e7951e2bec5748ab5154629e40fb838900b9029e6098125010600342418cc90bfe18040538b530bde17a43fa92e700161f343f6841105661c5c6e9913d1682006407385c9204a2d6c075837d0f5654bc9768abd153238ac53752ed998a4fcc4ab519b994e381a5adc5c9204a2d6c8608abc96b72d6c70350c1998a12dca1a502595862fc68ad8ad096f72aac50fd15b1559172657895d92b664bb2053c0830a26287c25580830a2600340928cc9143e17f40bd817f02c218042ff8c130b961724241864f0cb619fcbb7921d20120c5422f8015058a5d54c0a832b1dba59545bd90c12f9e5f941d1812d13462694bce81230f4a3ccc78389612f6203ac3f6919b0e2e188c6998ce307ea19cc5f888a3006e1b145c4875d284a3654053869b04ea147427b89c9101a04c250fcc131992409404194970c0217fc00685cd0b96120c8ab913d002a412cb0290b1143e24dc4a897cb1346251c3218ac11bfe2ba2812c0830b923cde24f8f37033533260418513204a17a466484aaa6575d4cb284cc9810640945a98cc908ee006c00c961b0bd217bc60981250a26120c32d867f2dca4024b3a806f26560a5c3eb89b1136a3ccc6718d331d6e4b9c18882c3250e039cad183a3024603acb0c8bf0ab4759d403795db2cde3314bda532b810640949958b52a04b020c28990250956020ca4b90251826120c80d95a32559332604185cd001a3322ad1c0830b962c4c35d82850335409660981250106172c2e48513001a193c33f901b2c361adcad184a3204a57caad1c0830b9a003424f94971993066c2aa92bd06664052609c1250106144c00696ef18261fe4b194c138106049433d85130956) (q (ReplayFast.packedGroup 6 0x4af41ef842100c60604692c4f127fd208e3c98d248bb7188c33a87bb2b99101e1d88439080d1416b488b60880f003433288230416084c1928407237a4f5c1aa85050ef214642ed963307c9176e2ed8edc8a0b0ec493283e5052245ccb1085050bc549960aa815325da3d74bd651bd864a58cc1ee4823801a1994203867d07622624411821524ca08544c48439066246f41f252658662003493283e30ef205343cb80670bb61462976d2ed2c614cc62ff9330a9930f7c2e6805e880f0ec40068665080e084c10594c92a35573625b8ac8a9930c94b1944078cfa26242038215292e0cc47f994c907c5101e33e8989080d564627385e4aa3710e419283e50ba23b72a64c5d10f2d499619883e307ba053421d960700ce0c343a0854f0f05208e33e89890762101e15e8a3e8763003420388230c5a19948d28c9b1e9a14d41d88b5323ca104c03384e527fe5fea1d8c62d057a5b9c1d891e49e9b18b433e876913121ae264dd51b0f95208e41184072d4e56825acd5a116b22d4a61ac43729912d6615e957a9047101c33e8b590f2618bc318865110462c0454a8391186a234c9c385e9017a2b64914897c986b2a54580839115961e8c4c58cdf12d6055461a8f4d034e10d464d96909e9b4af4b264c3599be2b2c64d8b6090472d64318862f0f26101c33e8823292205547a68c35185d3d3657994e1043e557461ac4232cd1208e5ac86510f26101c61a88d3081e0d6c1c087a313162f9441185cd197630ba411c6310c5e208c03c815513ce30ba61acb590ca218c43178793080e19f4006904f24ca30d47a687cb0fa21de4209841100ce14642ec95912c9a10dcae6564d87ca4d64aae55919bce25927a6cb530bd2173420892bd1fbe415cb71898d1326262c4ca801117de2dac5f28eb71e9930d603e807f00f25a440aa8c34a4cb18c431787930f2256444118b610fa2177c0cd803f079a0dfa411c5ed0bd2208c932559180f205545b08c3596a630d495e4b59880e19f40068665234a26245ac964d041207545a987cb0fa21de43b4877b0826019c28c84dd2b224fcab26c407160219f40068665234a415c4c58cdf1596085415e87d1193717a464d5591886e10d4a964b59ab7a19f400684070cca46944c48b59041207545a987cb0fa21de43b4877b0826019c28c84dd27e630d62118c3520ad4fce19883e505e2054c0094b59880e003433291a516b10ce61998338a34b234c1098b5296b30034332867d16b13d364b2893f1206236449589331306292c650911f085a44ac9f94b59a0ae262c10a82bd13122d62626c32b07c52d6619583dd13cf108c6184407801a101c5ac862d2c9a4694626853512d615d4ac889e71e9a58040d3952c8a6b15cc29a51a5a34a279c7a69601034e3a22b26c62d0662291c146964309ca13ac35c820900ce1d3c0a6960113f946968d285730aea25da8d2c5352b2225da626cb590c5a101c0068c4d064a199410591a5197d4bce2119694a34b15cc2ba97fb003a1e6c27285db0e42262c9eb8be51c1338246204c4d96b218b42038c4d13ce5fe42768f4d084658040d380132d393d364f397f909da17642ea85cb09ca27f47a696ea989b1e6c5ac862d080e00344c58be5234a593429a959125e62604bfd8afb051a0824272872129ee019c3ec8423189959362b985752ff613ac2ed964d051a27f435c96010e9d59362b985752ff613ac3ca8077007a00743a787210d721f644c4964588461a62979c00d080e2d648d2898d181e18b429a95912ff64bcc27284eb051a082435c94f700ce1d3cb008c4cab230ccc0aa961716c21794b73960109ca13ac033959100214bce00692f30a6b13b424086b70a6a5fe2b21ca47051a079c27586b905da1d3a5acc40716b259fab1ed4970b452d662038b58ac7715cc2ef85dd029a13840335633852258843cb562995ea3a3457d561782aa2d8495e83df0bca525c0c095a58a1217f2aa8c19b2aa146f60a68b4a8b9300343324407801a19f4ad284070c5a57f499d952d2c2e18b4afe933b2a5a054c21b89fd0b91101ead2862d267657f433e800d080e46f47448153034e06944fe82312c663104b148664ac67069c2e4c5c90cc9566e2ad92770f7517264c485c9042946f620395a50c5a4cec33e800d237a0c943328213041608c4acd81a7034a3f7cb14c35506f9566e316933b2bfa0054008969508461e6c4c58be52b3605342068c40a37b18b499d95fd142e46f2b0cd6bd2e2d46f65a086b90d7a1c5c2ec91bd034e0cac1f251bd802600448ea97dd1255101ead2862d267657f433e800d080e3a248de9617864a19941059616ab23068cac851bd8c5a57f499d8e890cca054c4c48b41237a085421b89fca37b0af410483e3066625da744c0112379101ead2862d001a3a24332820b064a101cb0bccbf0ae615d403a44078c5a4cec19295fd002a004449f879b1316337c2038cbeab2305fc05d4e89ab4a18b499d95fd0cfa0034316879b0cca262435c86bd0e2e2fa42118e892b22054c3ca83e4ab2313944c48e8902a6177cac88c4d0bf93a264c48013042a0af4744533b8e7e4cea8f1d1e3042957f6275873d0d6d5696ad28acb0cfa576c57b55f3a92e1eec30882992c2d576e54a862316021e6c4c98b6b2aee265475b898d181e2c0c51889f514ca1eec3db86110da606c49da54a5a94a) (ReplayFast.packedGroup 6 0x4cc30a4e678906399c0064cf7856233daa16d305262d4d2e9a587baa68b125436f8642a24339544c64c3b98b2303ca25480f80ca543229ad4ef2bf2380a1d8c391072629a20d9c80f160214d478081b30c5a1bcc1d88665157607a45ac8bad155106ce0d985351876568460b84172af5391e06c93149bd3103c7014c3b901e30ec565823315ee188c0d98afd0e322c0451889f515525d7c682898d1326265c62f8b6b10423a345a284b11bd22aec6b2908d062e0fa40e191c1111202746c04de9901e2c041d886c11bd130ee40781b315fa2bdc38c8b01152a0c0461d8e470d824d12723c1b32ccd30ee40781b315fa2a541808b0115ee1c645548d0513263c1c3af86c1076259420d9c80f160214d4780867d0dfa0ec4b288c3b03652d66890966e836719f454a839115961e8c4c5899710422654628899316d63374b2886fd1e022bdc311957716b21f4494384f503664d5c1ac93152b5506ce1f38a3113ea29941cd835714fe4c5402281b913222b648e281b308ae044417d942c96b30c8c37e867d0bda2d4c2f785e9250e084c99f913d29fa0d8400b8019052e5d6c6c282e706fd203e78085351c8e1bcc3168665101e2d62b37c21316a647925acc6f316b159a66368670a2430af4379862d04164a1c27294729c8f44847239734accf14d4ad0d57b250e17b4ad056599a2a2ab2b26c98d1326257478393852c672bc4830875cac0731246998d052bc14c6668a8a96a243391c4078535100255bc8904e47901e14d41d88c17082655ea621cdef15192fa64b089b2901f14d478086fd0762203c5f48c3b8c5a1994109820b16a651cc8f284e5250d2fa65f485350dfa0ec4b9a4be98a6a1bf41d89708901f14d437e83b10cfa3c0462186fd0c5a19947a687cb210e0af45a945359e022fa461d8b0116062bf429a880f04220c8c1cc8e0322920f9ca6c8af6901f30ec581880f15762c048db8aa88a6b30ec581880f17d22c0498c9651152a2aec57e853507020e6c3ce8a7f132e0fbc72345358c5a0c8c7808efb0a6a4d5c109820b28e625ac272857500ce582c06a814b24521e6c4c58cdf2ec54c6654a8b0315762bf457b96031f031c64a8d4c3b9e024c647c08c3b06460e648a4512d81d63f5261dcc3b101e2bfc89689af181e5b7aadec5e502ea45ea7c0c80f18762adc57f8be915f22a4489689b7104256f41c083ef1f0156f689689b7104230ec5f4880f156e08d4552832315224c643168af91e023bec29a93570426082ca39897709ca15d403380d502960d7405d83e701ee29ec1808429071e1152896cc3b17d2203c55b912d15f1548e0768c6caa370fbca915149842218b48a48664987741c461d550581ee00f29abc3230cca0d7c31786312eb1478657d87212dee1f6261dc80f17d21e6c61d8ab49df7196437a93d29a9b18943384b0b8ada2c2a604ce932a3608bcb634829905247824bad1bd292e25d25f4c80f1e024d5c31686eb17d22c045658c090cca084c105947309ca13b4033950512d6582c2ba814b01aa56f456c4c0996062aec33e86eb0c5a3c04554831707ea19945808a9515520e2c0f48c0897d34d5c375862d101e3c046a686650426082ca3984ed17d225dc2ba8efa97d33c046a693570dd618b43328213101e082ca3984e500ce582c276867d064659345f48a85125658cc5434be9872218b4375820b0f3a10a45f487170d7259c44a4564d9556249c55696338aea052c06a95bd896e56f405d560b8ada0384b1e55db8296177a6a6c80f0cfa3534407867d2fb556f60759352aa37077474954c987ea0c5c1df4f85872a03bc7c287a0a6af203c98c97b716014c66c07880f2b7a1e6c4c58be5110e263460791739eda1eea780c6570019310e6218d4c9caf04bcb354c438f36013cbe3480f876219644078e570dea45ec195951b02c21b04a648c4313da28a452e8af916022bfc5638aa5014e1c8458f9319134a267417f82f91e0e2f943ae89ef19324d5a621d51b0d8245cc7808ac9154e2bec3908c431a093c060a686c11e024bcaad3c42322e15326195814d03020f7c21194c915f22c0457f8ac70e424942a64d4c922e25d7aa8dc14d064a4f5cb2b92f387c61ab497952518f6e26942a59250a5e74ffc2f187950ae60f8c1ef828d25e553263ce898d181e53245818b1f155153263ce898d181e1edc5648afb0e4237a272bc80f0762196472b86c10d165a2470183e7303626c44d78d33181e1ee4b6c547580de1f62956c2b507b9395e40783b10d825a24c0d89b1135e34cc6078bf3adb22c7caf0480f8762196432b864d0dd619f438086ff0e1a05344078bf327ae5a6462080e1084659a472b92ad27a12fce0a6832b28ea0f7c7ef936b08465e1c5f994a5a92e4baaa3ac6c107ce01540be9315294a2c04581975f1c014ab6aed8aca901f0534360880f27ae310421196691a46603a407c14d237a203c2118bf2a37b525c689480f829a0cac1ef80551a26203a8b9cb032ebe582c554482380be18042ff88230ca218c431787930f2246f46fd9265255a0f9ca3a917307c951d60aa85d9007e5ffa956c6310f264ab4814526580c24af420581552b4d46f602f94c90b9a172c1f393d708160f94a3a917385220b941bf80eb22e62bfc56a87bb1f86414a8b9c79b131a303c3dd977e904710e433e805f0bfe18bc3c9882302aa))))) (q (q (q (ReplayFast.packedGroup 6 0x8068e3879b1316337c5f290af0fae1f6c38b842304024c5c2ac978122665ed2af9c33f19f14c5e3cd898b19be2f943eb87170fb6108c100969125e31e6c4c58be50fb61f5c39b8c99132a3adc30d899316d659c44c68c591922376c5558d451afa0aa498b42018c363edc1008b612e6a156497850af8f36265475b898b17ca264c5b5898d18b2186c6489671215e54de5a982990fae1f6c64c87372f6a4c5e7a890ff220a4c5aa16c3e91cc211640db813ea72b0c2c376977d08225f6a979d6fd0fb14b261f4838708a9471e376800d0ada17a468985dd0fa23edc3e5931509ca1da43a4972d08223a7a857cb530dda5dbc100c6ed2efa59bc208830b050a0804bb58339130511c60d98471215e2bacba68afea36b587c56150af88e206cc9f881b32f8a42c463887d70fb63264395873714aa28844f28ac30f3626346248c0f2a1a1b8443182a70f7131ae25b9497053231ac4d889af136a338c6998c0f1d6e49042d687bb0c221cdc0c493b498d712dc30d92170fae1f6c2188737236a20cc490893710b243fc30891ab036a42ba238cc6b08e24e526d7c32d1b5d46d662c8c0f276e398a238cc6b2dca2b1c57f81b315d6186c90b8a5d145227b4238856d236a26c44d7894719c634cc6078e67276e50b48e38dfb248234e42578aa50e6e159c7e79295106220b44068839038206144bb85052c362d828e3d4970f761bc418583e72fb546d663584710ada06cc3eb87db0e2e108c716815506665ca495e961b292e141497981a5120e16ecbe94e2dae6a15b4a9b89770de23f7427694972591340e211837c98d706cc635879b13162f943ed96fd036631ac5768ac10f36262c5f287db0fae1cdc4c68c0f143a29444f08c9919be317c6248d03153e34e4a86878d07fe0e1c7e88b1e98d731c48e38c6b08e25b943cd89951d6e264c5b5898d181e31643ed84232dee186c6489671193259dc7338e2d2be64cd48da9295085a5e1aaf9c56d06464c54808975c9c5b1f6cb7b8f511c594cd66ed8a96a38f31c46818471238e186c3cd898d132631645b58e67285a15b43eb87db0e2e108cb9a898102aa0cccb9492bd07be586ca4b8505034a4cd4210542d8ada13b46fb814d0bd6178a8e3cd0318d611c42b681b30fae1f6c38b84230f3626344c989951892303c5b58eb7285a4bcc3eb87170fb6108c607942d1ea23164b9a82d90c363244b388c992be6108c2b691c702aa0ccc9ff8f89257a1394075933500cd57ce94a950da47a10b441c542da92e1bc4b6a51c7ace23d442b689332be613b49648df69a0711c42b68d032dc902160458085238d4bce006923125923f72635d7df2dca2b24238875325e62a643cd898d1316303cb3b8be5252a3f3c4ea8a45142232643eb87370f3631aca8652f38ada340eba994971a061bbc0068dfa9a07525cb5293df00ce0f64b0592f3001911c634681b32dca16f468189ed145229745758ac715fe2b5430d9217285a2a942388921300d60366ed8ab6b00f2b5426dd133158d11c6249861b18b2303c5cf9345252a3f3c0f8882d1062240489284db11a20c6c40684b108e150b656a8aff158e50b44909132a85b2b1c30d9217092631645f78c0f173e4d1432181e9055250b44da8eb70f7618442c283e7017a0d8c0dc83a514f550b652e8a2913da1f5c3ed8737285960065608acf0f36262cbffccdf22655fee19f8580aff341c45584e6387ee398abf1cddb15595f7e8388aaa9a0706cc2228ac915ae1e6c4ca8eb713162f945768d030c3635f41548a61145a1a343a992170fae1cdc87f86e512c620e40998610afbb1d2c58b9294967b124c62c8bef167936962c2857d01963692ba9c6f12ea55f6e1428339040225dabe9c56d0b355f1e205820d064a0d6a768c20d1c05340e6818ed0af7b01e427857bb8c6a57f4bdd801284b305fcb2b825906b9549e00d86332a4d5eee39f96b8af6f303cb60503b81b25b6a6fbc63309da12046fb903aaf0f274454b8a0d14825e1a100c20105060b0abd9c9271d9224cabd8cc1b15555a9e19496a6af53306c493579d95da3b465648ed115ad5e666ab8a9eaf1f139452357879f9e5e8abbfd3df09ca1af2bbec63309da57f499d810ea7bf0c949ef8066aef718d499d8012aedf1e442e79686aed70b0c19c81e9040235f449f575388160c2cba95763807a00fc5ff5753850a083416152f3864a4f5c9795751a20a5bc63068b470a3e243cb78574dac3e2bcab9cd2bd237954deb9a89770c6654dab9ac63506624122b94c3332c2d5c9e215942c835f014c5a38911035d5c9639a84bd0ce106be58d854d035d5bfe21b84351d115bc658d854d2ddf06c43094d278dbe349c9a256eba3a62c5c97156e583661a22a7cd49729f15b56a4b87bb050a0f9c65756d38532019ab68c0870112116ab67d4bf0dda1f42b66c04f156146fe00891bead93147c338540796a615fc308860d0532501ab63c51f0c19563eb4e8fd92b1d5ade94387d0ad5324342a656a7815a0d82b52d3d7064a5a761ef83dd029a5a02b4aca0f0c895a462118429155a0cac7ec966ead1b265475b898d18b206e4a28861709fa4e424cdc63313355a2e111873726515a061428066acff26346079304acef303c9125671807200dc33a566f96a653dab33c42b0fb156862728518aaf714043db550d80a62d1c4888b1b0a9a) (ReplayFast.packedGroup 6 0x96439d88b12d4e1e44319868916466114c23805f0c02545400858478f36611c4c656a78e7622c4a5196a6b08f611c6079845087e0042c23c6012c255a9eafe86b90d6e5d0c15982b109da5a9cc22d7a913015a9e2ba96a7002218042ef5841930216e449356a180e25a84206983f829a31cab50c25900e2564c142840b147d564e006873b00ce1394ad096a10ef21fb212cc07104b2528e3fb945c84b301c412c8ad70d121e6c4c68c0f18362ab4192983f2946564ac1fc32500c605d40c098432d3a4dbcafe983b887a581cc1d54a3a0b21cecbfe94a30c6a18cc7ae87ed2662260c21e8010b0770054b0bc0111305528e19290590e765ff42fe87910c6a18cc27289830d76528c06881552c2e02ec14583710c023d4a12cd05900e21cec344879b131a2fbcc1d983f2a4e61040c098430d7261141938258af635ec4564584583020a3c03b832904b1610e0c0879304b1610682c873b2ffa17f431a84e528d61aeca8a828eb07f0c94ac9818104b1564e82c873b2ffa17f43c8863509ca1aec1459593087a528c9988e3f2751564ebfe86330c6a0dc402f86010022564ac1dc3a5307e60ec0bf818102f60d8c12d85b3025960ee82c9527074a1cecbfe85fd083e1e4c31a84e506b6591c35d983b129160fe19283a5307e471c705583f849e2f32c1ec4e528d960ee0688076a9471f9ca5185e485932dac783872526520b243af487790ee201ac1cc7550c1960de06189e29b4b1b5c6d258358bd215b43e787cb081e4a1c28a850b30675c8c98a58318f1a4532c15c61b305560be59285ef305b2d443e7582b973a278c32158298ab642eac13d0990b3d60961428338b04317b4a5f87cca177422485d581f82aa01e2c0cc78d0afd605e2f687cab01f0af415c825eb01b2c943e841d183a226c27f1c14d1fc64f7ac03c7d12c8e036c592545da8ba4eeac00c20d00cd5fe64cc94f8afc70f9c70157dfa8fe525abccd7c7292d53ae2b9857529d506ce14681e680e301c40d98682aebb5e6457656e58c6a079aacbc17702f20d7274cca6d183629f259ecc59173e07e459e407180e22b2cacb8b012eba15b42f4974d07ce3a643b8800d0f36262c66f96e515525d7c93e97db8f1a34e2b72d5972eba17a4ba68e990ee200342b68dfa9d3317a474c559780e22c0c580879b131a303cacb8b5aacdf0274067559780e206cc57796e515962c043cd898d1606186c62c8e671316337c4c98b6b18be303c6248a3113ea2994acb8aa92ebe0ffc94a95e31a7212bc16785672e2947663c191d90d75565e5778acb16021e6c4c689951d6e2c0c30d8c59276e565c2b68dfb292e5d4cb375597981e2fbc5808b0313ea299456c91050926356471f92e31062565c2c2884d2f8b158406657bfaae2391abc3c82d2acb4494ab28806aedf1bbcbc7576b842e076c0eb977eaebb01c40d98aef16022b6456584932f7d5d363e787710fa15b562498acaad9f087c47d56918f762c0a0c7c003063a07140c74cf199e22c02b37cb03160240bc691558786620f8aa9bc2e707bd4fc618b8e50a72b003428c52f3899a17828e3c0bd1bb942be13e83dc9e1317a46888e99a8761f2c62b8e9902e615eeab893148403316462f857b11a101c60d98201216201c45638af31bef1cacb5588868ed7393c199879688e32b545638e4515d501c60d9820108e24fc4b8490b10f6a1d4c3b5856d0bd24ef43b8800d11a61f4498a83e7297e02f427a879b13162f94857879b132a3adc7a8898b17ca264c5b5898d18be31644438c912ce22a841c3927d1376003c18d87db0fae3264216842b00e22c6c78493908ed742c43b5879b13162f9485789951d6e264c5b5898d18b2221c648967114aa2b446fb8d7ca15f221c561476b8bda2d4c14c876a9bef351436082a911a62a8487f8b3c92c7427c979476b8f36262c5f290b10ed6241e4438ae68ed7265475b898b17ca264c5b5898d17de316464896711ea2221c5618ad121fe124c6be8b3d0b0a07a455080bd2d31080623887b50ea606cc34686ed001a08045758ac70c361dac8e38ab7215e4e544d889af136a26dc69988b91d6e2084a9b8aa5062e228c2ac896315aa1f447bb87cb262a10a4730876902fa04bc0338df7240222c44bb8a7b2eb60cbc4834963928e124c5cf89630c8554de376800d2d6e4eec3bc95a092c70aa451489ed062e07c4451912512c643fc3725395a38e6032857c5e9215e2b528e3c6ed001a4c5cb6a86ed262e53023b5d6e504022b1c23891c715aa1dacc0689b125e3338c89950af892629744f6868d0f6a1d4c5a982991bb626c44d789b5122e37c475b858521fe18440b491188ed71bb4bbe939516a659bc5b08791215e25da100c4712dca06cc10092f12ff21bb400693172d9e018c03284e52b424ffc523876b125a18ccac3531796a6172c2e69316a5e354dc376800d0c364bc42b687d10f964c543bc876902fa1e6c4c9898b16d62f946fb95a100ce0acc35c87930fb6108cbae52f1ad221e6c4c58be525e25f8ab48d5370f36262c5f286ed001a1f5c3ed871708465a44ac796d589ca14643bc87caad231e4c35c83cf0fa154de3768b530b9617343cd898d1326262c4ca8c5916d62f9475b93170fae1c5c4cc8619192259c4a9b531788220a14b43879307c5080623896e50366471c1009800a15f1f2c14687690d71)) (q (ReplayFast.packedGroup 6 0x19d438b872d0e5e30a45538dfb292e179c18587eb0bfe575c2a883a501be51fc3c14c2998be0c5c1c383e90a0623441678c28b09309643cd898d2e3f303c25449b980e226e43f386010bfe09643fb90b10f3626344ca8c0f1d6e612457a8e6b2e3e5454344571f95722bb45308a2d13e2317c62c8aa7062e35943a588d103e215942b39105101a5c7c3668830b093096425449b984b201c43fb89b91ecb1e6c4c68c0f09522b5c2ad8aed26e22b224dcd849137201c43b8800d2076344c7238f6502ad612612c80710fee61243cd898d181e12a4576918195ae46042498ac8b093096403887f713721e6c4c6899316d6525c858805f0882303c34497b1041a12dc33a821f167b0c8c5ff96db290a02ac07e49b980e21fdc3b8800d0ef60964858879b131a316460789b9309212a44f88a2d14c22bb45538af515ae367459e8ac8b0a72ae4553984f87d20e1c18b927cb093344c98a8e9f1ecb067c02f49b99172317c6078c59083612a44f88a2d14c22bb455c8aa715ea0fa46b283170e9607a4bd8957315ae525c161826b077e108c02f425980e226e43b898491eba1cec37686c104b21e6c4c68c0f0fd617fc3008f651cd5612e21d973500ed61264dc8fdd02c21bb436082592e3f1e6c4c6898b132a316462f8cdf1d6e3d44a7b89f1145a2bb455c8ac9154e5c5c30d886327220e1c18b949d0aca159c0f88491167553de4c68c0f268626346078f35963e2a5a75ad641174b15b42ef8e9f0b4526e679a825900e21cec75a8f09174a26e4a7b876d0fd618045ef97bb0f3624fc4818933006224b446c8981131a262c4ca838707fe270430d8c5918be337c75b8343238252749db84af03e244148d38b3aa9ef1ceca4b85e72efa0c2c3c14ba580e2096479a8eb529ee5c7c3b686012f7617fca36873b0d1215443cd8783131a262c4ca8c490612303c62f8cdf1d6e39ac7a88ba4ae3f1804bdd85ff28da1cec2f4949730965c7aa7bc071308e3ad679a800d04b201c439d87f70ef253dc20d86891d6a17fc30087e72f761e6c4c6898b132a31246078c5f19be3adc7a898490eda5684bd08ba51cd55e8603b97a100ce035c98a57a18ef6613c13f97a0974b0044a3891d5127e00c449688d9070e2e942578d39252a48f40f88567100d612630085ff292e172c82598509d6b53dc3bc8f350ada0034038873b1d6a3edc2ef95a12e293ad6a7b80710fee1de479a873b292e22c475a98490f36263460798512dd257f423d8040b0a3004400a98449d6b01c421f8eb4b09f09fca7e571f8c0217fca4b85cb140e412c319971eae2b5cb474f9314a9ef01c43fb8f3504b21ceca5186010fce5eec3cd898d1326262c4ca8c49181e317c5b58cdf1d6e3d44a7b8bdf0eda24fc4998031125a23644c084b71a720e1c1ff89c1252a186c25786750ace0d0c0e19714a9ef525c2e682853085528e21c8eb493733cd42b6825900e2415c82794a3131a525ca7b8c5f17be1db430097bb126624b4495898107fe26e2bbed8470bfe1542a36c06300ca51b279ac68900e21cecbbe8f3526623754c26cb530bda612e18595938aa21e0a79acf3504b2564ac23c73b0fd55df679a825900e21fdcac9c79b131a262c6078cdf2f625f3c98bd13315ad1db631984ed0ed93cd6038873b1e6a1fdcac987f1262e3752ac9c7f70e7610ec21e97bb0f36262c66f98469e6b0964038873b1e6a1e6c4c58cdf0fda1cec21d843d2f76611a79ac73b0f362634c258f352e6a5df4ac9814d30860a2c02f85ff0c022f7c00a984d1cd55df639d97351fe632bc145805f0bfe180400a8011309d3cd621d843d0fce5eecbbe8f350a0a613a79acff3309e15d41998f350f2d613ec2689809e6b1e440aa8f35067161366ac8932b0971cec14286b90d7613ac3b9843b087a47546ac8e6ab093110402f49b9938226e2c21c6b90f260f92c1ec0712d4310e402f560b80226112a51c0710e760a1435c86bb08721dce795805e84b301c439d82590ada1dcc3b88fdd0de21bbc2f5903b1fc6194c91884a50d7e006cb50477384b20034344879b0ee640ee030960a8ee700342b680710ee6019427285e72b2660ca3b9c067041a5d4c39d88b1131a303ca518ed105662d0481d9844869b004400a983c84b301c4a51873b04b21dc43cd898b19be26346078c590dde1bc47ee87730d821a242d9984930865ec4bce87b907ce612c00d8327040618d402096e90fda1fac30088e90699612ec2687ed0fd651a43008f8901d6612c0de81830bb2052c35f86333089612e1d2984b0251613606a984d0ae66112c26c0d52e4613b4c2258438de23f743b8873b30861fb43f593310c02172c35f94d728d1612e12d8362b0931cec192814d2d4a4f7c9b7828d308f10f43f593312d5a0044c1ec983226624fabb9c7ed266257dab50d4690fd951b6c1e8066933715cc4cd425980e2528c39d96a128da0184a9382590d721a243cd898d1316303c66f977323b2005c193820307323dba8ecd84501aa4762bb9c0612a4e528c06d91d9064e080c70551d980c20a3cbb998452c420ca405d80eb20a649642d64259ad4251b4030952704b201c4a51873b0f2218d459186890f36263460798450296177c2f186010d6a004418491d92d4f1f9ca8a546dad42096400680712d4e019c27295a10ef251b2b53c07129461e6c4c68c0f2d42) (q (ReplayFast.packedGroup 6 0xae415e85510cca1e0c3c8862f0e86017c6ef84f126051de6038877900bd05be0ca816f2d755d363cd899316d62634662974caf57084ca4b8dfa8ef301c409887792f5561860b9841eaf573c043cd899316d65694220843f26621fac0088013002a1c5c4b28cc5127d5c6e8ea83f528e1569639d86eb1eb91de6bd5879b131a262c6078cdf2f621de498b512f872235948978503229e07ac8b047798ef201c409887712bce1e6c4c68c0f1e021eec1f38441064661843c886512e36177a3bcc0712bce10fc09880712f561e6c4c68c0f0ed21de43b88f0108820c8cad298618f2e19942b9857504166112ad2c62f0c62194402098512cae569429c57ab8ed201c43b88423026219f4780856d1eba611c2f594970bce61844f88a2d14c22ae457a8a931592188c1c887a3131a264c4ca899716d631444109577088210fc6ef851b2f5629f425b8675290a30a4553548586465212bd5d1ff0372011455384570226084c19197aab0c304c47809847292e1dc4c3095e704263554b71586182623c04c2387710ed23d7469097f8b08f344c98a819f1d3d5fe63b894972f9e1eec10983e70cca53f4b8ac631052d3d76316960104b31ae44a48664826301c4098986904b138b65a987052781096612c807102625c5478a8773058a18042ff8aeb167a0c94716986b2f3938b656a8e45158d2cf657f8aeb15e61b2c55280a7163e60444d1894719c634cc9598b3d15211dce3b987711eb91dce145874308764cec3b986ba97bf3c543a1843b1c5a2f7cbd0c3332b455c5603896a102615afe27597f88263096403881312d7e017caa48f14ad7f096403881310fee38da173c2e72932172ca1d56418fee611a8c0d6bf2c8104c612c8aeb02622bfc56a861b156e0fbc3dd89a3128e4d144d38eb719c6245c4ce8a2913da1d4c703855b1bba124c2468e511762026c18e8809121e1534306455f8c361eec4d18947268a2674465891709262e7c695857d0b0a1b843c6855f07820efc0b281c52f0d04c612c8071026238dc02f8f151caf1d0c3f64e37888210fc9988e88826338dc12c8aff15d62adc1f78d971346251c6998ce31b821b2c038813100be3c541628689167b28a44f68233158e12dc2438d391902159ca308d80826338dc12c8aff15d62adc1f78d971346251c4ce88cb1a66370403887e70d12108c57f846109061b2c2b68ab707de2b1c25b8cc509223204397872d28c204c46898dfb1cad04c60f48ab715fe0fbca4b8299043e08cc2118ab714ba28a44f68441044e2cf45e981312cd538de12c807115e61cec71b984723021fb28c6c3ef181e22e49a183bf0d8246328c0c25900e210fc78a4e3780e20964579873b15d61dc4bd089511c6e18043f38f152f761a243bd8771158e12dc640821f05e209fca4b95272e2938de038805f04b22bfc579877100e22bacbd08951001a1de439d91810d122bccb579497116225dc006856d0c362b1c25b8ef519020b5c71b820d06520364705984d8b7616828c0c76d2b42460271bcab7154a0c5c2118af3145227b4a4b96af2dbe5b1414c88b112ee268c0e58095114609e42b28e36af432adc8c88afeae2b1de43b8800d2b4215b46fd841b2f414606b8a8d1293730cacbce4085810a291212cc071230226e412c832530c217fc300979d88725404a444f6580260054496425980e24604bce98610f36264c5b586010bfe26e412c86891eca6164c2694aeb0d352bc5a987050822373ac30c0712d4226e2bcec68900e2460478489b904b21e6c4c98b6b2f3a17fc300985908726182bcec07123023c243cd899316d626e412c986f2f3a2bb4c348ac8af3b264c5b5807113720964858912115825e74661586f8f36264c5b58ae7158661a677a979d8e2e54228c0c9b904b201c43fb979d30d261ac3cd898b19be263460793d1230261b6c338ac0b0d70c9403887e70ee200342b68dfb2b471734ad1586980e21fdc12c98691ecb1e6c7b2898cb0d301c4bce87e70c0217fc3fb876913720964038868930c315b4195917d0d324af41ef83e51ea6525c21082e50bc6018ca569855803213c2bcec0710ed254244dc5573a62a27fc1af8207292d460669b91809ecb42c4ab98f652e9b2bd46ac8aa0aae72bb46ac8a9e9ecb303c62c8d3713e228b45308ad715925e7455386cf2ae526e603889b91eca3c243cd898b19be264c5b5825921621a24c2a85ff0c024f1cc2c984d30be5d34c32986130cf44cc5675865957a2a64c31c55b27e15d366ea87032e9961863cd898b19be617c4ca8eb71ea2263462f8bef30c227545088abd1532508c4858d64b0c31e6c4c58cdf132a3adc7a8898d18b212bc7c48035176a37543608c5710c6190c6a2816109222a6cbc0874b03e2159c59d585f9556574c69c584d96a61c14c2658598e2e1d0c0098011002a24fc77a892cb0ab01c44dc8f651e121e6c4c68259216261245a98299267e6164c2a585d99862b02c2dcef515796166c248b53267e262c99887eb00be1d0cc2c85591ca20c5c9c758598bde17b4c2bc4411bbf5aec00a8ddeb0ab2ac44e88a0d152e29045598aab2ae62ab2c24c7eb0eca3752a3fd33130913d9612c947f1ec961263f5805f0e86575e2208e6aa8ff0964858984915da01c44dc879b131a316473389971042264c5b58af51572298451689f10ada1a2456484b71986) (ReplayFast.packedGroup 6 0x5f841e083172ac22a02c1ecab52ac22a0ab01c071069a177c09897792c065d32bfec1b914ed580e09797910fe63a7c2118e7527a30844b6d4e758f36580c4c995e5119e2dac73095e0869b04c414b977900e25d34780825d16a61c242f785ed2f225e743f58ddf06221f1c273834d2d6a39d212ecb530e123c0410786650fd61fcc3e384232dc60d34179825d27a21e6cb0189932bca237c5b592c92bc15d8e2f48ba49f8f15d42b9962f1f8d5396bce976307321e543c8820304565392bfcc88918515f86aec93f115455f2e20a8ed0af672ab4ae9857eaf573e3c3e8579d887e1fcabc8c4410fe5139e03e801909ce055c2f25459953e3cfca2c8aa2aef304c4bbc868aaefb47942ef82bd02e6019abbdd1d51aca51c2bbcc2972e9a3c04379862d29fa19945a9952703d2084410291e50f3610644c6817318be177c2ba89271aca24cabb0c7452ec22c9435285e1028e05cc8be87e50f9d5d863a387450f961f443f28f770d323d4c01e979130392e9e22a8457058e061c5d3574d82621a0ab94d6b709ca1adab8fc61b153d5c5618d8deaad772ac4556861b1bd55a865a987c71da1596e1f48aa2ac170e6c07e55fd8aea1e54298962f0bc2082c1b34cb999722672af2cab515564e8c55955d78bca5c64ba04feb8e8a3faaadecc0f2cc53cb60598f2d0bca14242ef551d9ce6547214bc297026256963cd9593931a264c6078b6b2f95557631687972a9e3edc82c955cab230044c2055898ada557437b914505622d0214bc071052e3c04098868b0f36262c66f899316d63a043a387450e2e13044cd95891cd62b247ea84412a9e5d82ac4cf0102621a2c3cd898d181e18b44aa866504225f3aaaec4ed1f6e56f4a9354fd841e4512a36c627286731b42d353d18f2619441ad42598c5a09629a3d6b92ef201da97fc01300225eca8c8c62d00fe13ac34286bf0d6e0a3c37a801b205b155c4ccc0412dd11c06311902c8d0b13ac4cc434da28a1994b8a82c2852f0a5c0988685046601c43808afb15da1e6c4c6899318b225747838dfd0e2e45047a68aed0c362dac38b932915f616f428d87452c0a2bd4af282c928c21a6c113834d1d213d363f782ef2bad3a060988dfd00e12c462758a1a8e030a5c09880710fde1fac177879b131a303cb8f87452a861104380481990321e6a50bd7ad01f20c8c34c488b969a0acc20f48458332068c09548238daa4d0a40cc98d181e1dce3db87bb07de40e2380c7b70d1f004400992ff1259101e2729588869b222c48442978262200a14acad71a922a9a098c07102623c041a68ac7052a1a3c57f82971e2a1c0421d877315aa44cc41184071032248214bc0712d420a561a6813100e20a5c2ff8f150e860a5437e87f71baa373c5a985ed0572564a14ac131069a01c414b8f150e863c0414a85d59c6e1fb214acaff156e2b1c14a8ad52266464449042958fce1dec3b88ac7096e3c543a18ab70cfa16f42b68b1115e6188c14a821f0cea25444ab895916d634cc45c88a71d6e34e425790ff0f1a159c1f78a5d145227b4b118f830da620b4433880704ea063c422429585e20a5476e8a16852b1e4c31786310ca25244aae829501b25c0214bc34d00e20a5c5b985d4852f0d3414b8aff09b72adc56a8c1b1346338c26d429780e20a5c6b8c7f71e110a5e1a68071052e17562ea805f08823a222eac43f00bd0a5e038933100e20d340988f0100fe01f42ea856d00be611c2f594970bce0a5c3cb96b51e3e564214bc77b0ee218c43289491052e53f4b2d841b0b425b2c2dd45d58ada18b439d86eb2b4a19943f897ab1e990d3609880710baa35c42ff86010e021e6c4c58cdf069a3a044dc434d8dd61dccbbd834c8e0301c430085ff0d1e19f4780856d16223a049e884070e021c34a4b8fff268e4c529e8c0710f265e72740c0710d1e3c043b887e71046101a347c6fd0d1d35c6c1e85d4993710f403a87798aea5ca2347c7f71935176e31695fc8bab04c403887790bfe18042ea86fd0fee37546e78b530bda0ae42a8879b0f06264c4c58b6b19be3a022eac0710ef204c430085ff0cfa3c042ea8d710f36262c66f961926061e6c4c98b6b131a303cbd88f8901d6176c347843f2a8657dcb0545dba09e32ac2ed53038c5a1cec375946d2efa50ca6b8c6010bfe2c446b88e6b087e5aea740c7170e8600440098015248224fa6b8c79b131a303c2b685ff0982579c6fd903b2f56172c38686650f7628ec3c9863107ce3a04bd44b118ada18b439d86eb0d72281c98145d580e21de409886010bfe19f478087710ed21f9c2ea96bb16221e6c4c68993181e2dacbd88f8901d62ed42ed868faf620c8c1bf821f103e08bcb108edd0c3235c22edc79b1316337c4c68c0f2f623e2401a985f13263374042899710422dac9e894f707de5d3434785db22661cbc3968c2915355aee4f88a2d14c22ae457a8a93159239ac31182c5096e0e443d1898d1326262c4cb8b6b19be323441086750b5a1cb410f80eb18520dfc1918aa6962301c43bc81310f362634607856d1e0219f43b887690baa579c6fd8edd2ff2521431786310b762c4403b51d9afc226322eac6010bfe18b435c86b72d7213b42ea85cb26061e6cc20898d131600446078cdf04fe5ff48ec8a16a60737ec50b477982623c0403887790dfa1fdcb208dd51b9e2dcc5a985ed0bde)))) (q (q (ReplayFast.packedGroup 6 0x75410395f9251e1c547f595f69623097421794192ab20e7414bcbd7052e15cc2ba8b112ccb1dcc4d18947122e30fc6d18ddc96230c8c30d89e9144a2964547801d0ee607044d1899d128e245c8e993451c0e377424680bd2aca33ac1ae882d040e57e40b08066852f15cc2ba879115a62a1c4c186d52a361c5c3f98297088257dc2758b1100c65ebaaaccafd15b248a436a87b71346251c48b839d187e15fc6d1c1e91b455066217929fa53e4a865608ae922b62b3a94fd73b251a484e7228ac4a3bb4a34b0a8af0991f2f5c1ce94f30aea15cc4a693a503aa4bf2217c42f04ba32c4340867b191e47742b68bd72ca1477612e842f1962323c581867b15762b2c8ee89a31835477656c8aef0926245cad74cd1817a5faa647cc8f04ba19ec5648ab9085e32c4340804f2dee2f5c2ac97e6991f10bc12e8cb10d0219ec668856d191e47745584c8f8ada1a0433d91dd13a229045418a0d15562f5c54b907707060ffc647939314d9323e2b685b1214a1dc400685a1017a5f3c647834aa3bb2f5c0274c9389260d741ad80bd03d2324a8dac1d5007d334666891891bef2ab46e3ce4515552f5e1ce8bd699a3097433d89e1143a2b045288ab130ce24846718c0f127226c48ee4bd7a02e0c8cbf58797023218ccbad442f84ba4a7c33d90b1085e2ae45818ac923da5aac68a442f885e1dc4006825d0f4a4a7c33d868119a215b42d080bd17ae2a545658abb15de2bdc8178d3714be268c554885f1616371c53f4bd789525c144ce4963958212dc573966512c510be950929f04ba19ec858868117ae2ae45818af513e228b45308ac915da2a4c8f684b71986429464690c116d629f445d88f501d626cc02287e1098e4714211842f092230749098aa697af4a8494f825d0cf642c43408e2117ae2bdc55d8a952ca242941ce832314fe30ec46e89512bc60e3caac91d698d7330c72a895097af097433d8681253e4a84710856d216246d46fb8ab313ca288452a921718d6013c5eb84b7151a295451089e514ee50649838491128626748e98e6307f21f6c41689b119c634cc2d6968b01de20e26fbc25d0cf64a7c71090b11bee46d2736ce6d198558561918ca19caa25444d78ca1223e556610f8423251d38865778ae72b9e388444352a184ba19ec94f961519a22bd45648aed2dee47b488f8d2d936234cc77a4cd184ba19ec94f9615254242c425489a3133a251c6998be519a259c44b18d2d15865ed488f4d2d9a5a2acc52a8f6d2dea157a950cad7155a2b445678ad928fe1b2c95054e5a5b616ac10f892106ee0c5446854e395861cac565509fa13e2bbaa3fcad10e562b6294fc25d0ff21fbc99887eb0e861d94006929f0ada611c2f385eb30ad4a7e12e87f90fd61d0c38b93310fde19eca3f84412bee550c008893f125a25944c184b70d964a7aa6ac56d0bd23e2aa3dc707302d47eebc585a09adf1774a3d85e489b7152c8fd425d84ba04c426d8af91ade2b1c2a5823315e647ee38c8a5d13da331425b89571a662f0475b8973099247ec740d79711ae185a6b7c1310d15255618b90c310421e3a26dd74d1e02097409884db0d1618b4379866529fa08145a9952712ee51cc2ba84e52ef9136eba6862d1e0204c412e807115fe136c3ca85730aea25dc4aa8e810e2e1d143a38e8915222adc57c951b08821b043328d6f03aa0ddcaac837e92ab097426d85730aea25dc3ca8aff2e9a18b47808205158e199425b8e810e2e1a9c0f38955043e268c699867689b701c412e974d1e022bfc74087450e8e3a2426d862d2b125e32979c22b2e92538ca6a524396a6173c37d97189f433edcba085de916b0c5c3c788a1116a25847308701025e4bca50dc57f1103032cc1b4407910207ea1a6c95b12dd0a5e3c885cf080e286a149c2f90e4a3e8212ec131052e5de4ba68f01069a1e4412e95691f8e3b3c5a982932bfa082cbba874c85270a5c03881312ef25d34780834d0f2209747e38ecf16a61c5c2b685730f2a1e6c4c9898b1e0e580c03197910bc205cc84387d10fca1b0432c977505266074c354ecf8e120824332425d869a01c4098977904ba1a2c2ba857329c90976038834d0fe6108c3f5856d02620a5cbbc974d1e021e6c4c689931316265c62f8f07104209748278ecf307a1b04c3798692c8a443c921586f956a2acc38c9840b07b1f441f3983d30d25584b224ecf8aea15cc3c88b530f8619940f482092c5e588403a977a84bb0d340388131052e5de43cd899316d6263462f87f308461e543c8974d1e02097473a95e52bc2580c0978d6500c6018478281e900fe58bc1498eceb0d76104b228def30d3576457890ad1545610655a97e19bde2a0abc5ce9f0bc90d36098834d0d1559366b28aa0a4872bc49218aa0ac8b2a343118a8730c62a021a6c071052e04c4bbc834d2ad21c5cb228f8b0bbe17743f284cd0a6245f43cd978b0fa21b04b26564582620a5cbbc974d1e020d34ab48b530bda17bc384820f0cca1e4c31797910bca3a7cb6d9644af2314c42785645825e3f4cb228e74985730ac3e85603982e1f4433282bd08310d36b018297069a177c097807102625de4ba685dd1e025e44bce87f32ec64b0c2118f1f16ea1e5c32687d1220e02cc008811909ba0e0494387a3131a262c4cb88b910425f8278fcf1f2d6a018c27857e18c3219343e883e7307a) (q (ReplayFast.packedGroup 6 0x9743d2867f07463e9c3a387e50e8a41bc07c97ac9f4f09741d1867f20121fcc8c8843f08823d4c00895de9d6b1fbc3f58eed084611043a290c32a86451c97f4eab956a27a45128a5915a657645478ac52cb65d1418b83831346228c8648917117e189406180cb2852465a740d009152e2a8c5408a9b15320fbc2a584b70ab60c0460d89a3134e26a448b8ce31d6e20846ee85ab0c2e264405e80eb035629ac509812294a70974149867f1e021944529856d2bde594431695892ee21e5a529c42f0ca20974149867f009e2decbbc429394a62b242178afb0a9612dc576861b14c227c4343823305263bd496b89571a662f0475b89730a8e3a02149c42f14a62bec8b682930e2e1c643f98af5087e110475a8e6b0bce5abc27585572b29294e8b68293085e19449cf8eab158209742a584b70d0e15b41d08fa71fca460466186770c3242c410f87970e8e0cb4197892d1f6e13b45298d6f06f94606bdb89509fcb2ac454f83170fe6108cb6092752d8a268c360900704d634cc35c861919853e9e38b87190fe62b9c21f84411d6a179cb57855700823f94c3a4eb5ac1a3ad2755d39f04ba45b4149842f0d0e19441d086d504f22aac2a58fa71d563bd27d3c56d0e2e1c643f587f315661e9421f844128e2460427591fa84f31b5430d82332686268c4d2899d128e34cc16488cb0c9630fcb388fa7062e07c40fc88a30aca159c40688091136221411386750ce62d1425b852704f2291441e842729913e9e4d18947187e07a44d28f071a663ccc36a861b1532152c6c784b709920bcc33a80431f4d4e7e149842f15d2194455195b3158a28944f48ab504ba45b43438233273e3bd44a88c0f2e894e7e1fa83170c3615b438b87eb0fe61e9421191810b4202f4be796c513460b4c45f8d3311460d2433a85650ace07c46c04293885e0a4c57d8aed15922c0c92dc4b727f10a4e217829315d22b0457795d50fae50e492d89b0852709748b6842f2be2194430d83ef0ffe4294c3b86d5251a4d0c4fa8a3114ca2aa45658a7f1346269c4d48317052606e41c29289117e228c75b88212342140c0f89493273d61de5518afd08521ffc3ed90a5136e29e4410838523bd45b612e8651085e45b2c3ad5f730e70044496546da186140c212946cb0d734cc30d96710ab6228c18f8317150228f4950d10503e9246e569891b155945b634383a12cca3b169508fa922da1b547628d2b15553b1636a861b2686268c4ce89471d8a61927d4cfa915595de6bd38afc8b6f2b4c57485b715895c8657d872116055756574872115dd3da67b48a9e852b0a5453e529f8a2e1c52491d665253e2bf456c8aef12462b2a8eecad3107629e26fccd851bf20dfa303c6310c0d31ae03a807900ee377a588c99b09ce1302407c06f0e322bda328cb110ada09741ce832318d63c0433f903b0c9a203ca4b80671c8e166c2d8841f06b6082c08c803d09c25c82326c6510c9a4d5a635c32304ba0e74588856d085e31ac3cb91dd0e16393c006903b25fa18dc0f081db17564a3c675844101be03f297ec3230f2e139c23f95431ade30728eec3230ada405c80896f923ba1e942d080d92eb600fc5d551ddaef21fba635d2fd2b8a42c48c98f3d23ba2bf4565871918d54bf6191839d0ada405c5eb90112df24bf4677ce4701b233bca4b4b1184ba10bc5888f010cfe61ac56b8ac930ae5b642ad84b712ae229c2d580eb073a0c8c08c820b279257549e958578cfe0e74c2b587195a24fdc55e586b84ba2c4433f842f073a615c93bd00924ee61acc37c7190d8a4fdc555951b150961ae5618ad11eda156c25b87bb20c2268c4d3891719c63adc6ee85ab0c2e02f407581ab02465ff293bd5d9158a49dcbe0585786463c043168efb1dba4d5c2ba8573307b082cb1b52d7a5ae19c2c0bd68300de5eccc0b86c51d4960765d58c1d043e108cb4b8b44b02f3cf43c49652af675764ae0578d864e015a604c62d0cfe3c041ce83231dba3bec2ba85730cca3024105803d17555e2ebad89feaef31fac3a387452eeb11046e9974d9ea62eaaa72cc1d01d6539293ad2750f6d5d26a8d8a86ae830c8c6048bab251e068cb9dd60108852c462178b112ccb2bb456b94198ab62bec7548ac89f030c8c1ce95f7183a4a3cb8781d501f22532588c42f162258147c089d114822ad45598aad2ba62834558871924161edc4d189a719c63adc2d481890c213e06588842f1f022b046f08ae89f0309747c083a7085e50627c0c42f16225814b328ae915ce3e045455665885e09745889605216212a44d189470c8a07a41ce832319d60d6c05e83e72e7659945688f81150d5cee1b78ad2962310bc12e8b112e0a2ab45558ab109265f92b82c3a72e0a2b045748acf096e156c2a596c11346269c48b8f3319c63adc2bf84c90b56185c05e804301d6040c0d5812314e93d960088f64ae0b0e9ca0ccfa925eb59948b6cac509264bd43b94fa995a62af42a586d5096e4d0c4d189a5128e3ccc6998f07187e13246408d8f03d2010c7d44b11a83210bc12e8b11156a2aec81c916cad571d14a38516d95622a0c1ce8bd70f2215d42b9892722da251c48b8c3f1b465eca8b6c32312e6268c6f793610e2e0f9c3f9835b2bee075c8b64b11885e506412e8b1115de2b3caacc39d06462f5c3c885750ae65b0449689a3122e377405e8ceb06ba) (ReplayFast.packedGroup 6 0x26944b08aad15360bac73093f1099a04bc2ac85e485d72b3c5c58ad084db0bac136839d074257d2175c26d0ea60e741d0804f28724b42136c26d05d62ae456b8aed16062a9c30d855f8ab60f0e6ed9089135d0bae13687c915762bbc9148aa9062e41a4673426d8b7a157c55c89f1145a298456b8aed16065bdc30d855b1bb626c44d789b5122e338c45188b91d6e417440d85a7063a0c7c88280eb097612f460e8bab10222034175886d1062110c8e583eb030a0f0c136883c9edf0c8c2ba8573274a46d47b7455f9a261f244fa8a3114ca2aec577922915960fbc30d84b70abe108ca7247c9a3121f2265cccb91d91540e056817101c953be18a878d16d20d72a1ccd1313a2290455d8ab92ba62ac496a97cf0fae1f6c4d18737085a245c671929b230a50ca9fed189154d344e6898aac9917322c0404e3d96065bdc71e53f9af9e452c4d14df79c8a2b2268dc61b27f1344e56b8c0ba3122b623e4cdf715610a4e28b850f0f0d097612e82930eca15b477b85e90f4a167c689859b02e2003459297f08ecb0a4c12e8d1b0eca19ec3e487f528f6421c3f7893d1f161f2c2b986f3182e5e4473981731b711f2612e87650cf6346c14987f5210e0f9c328867f1e021fbc49e871716a61f2415e9145279219947398fc70c321e4c2988d6f02320e041d191dd25fe3fb49fe83170ab620ec6058a6ea7fb2a0c555918114d93fb655e8a871e6e29c425b8feca5ff2a0454c8a13230312dc2a58fed808a4b5a3b2d1811a363fb43b252f3904247fa7f6c25d0d020a4c3fa893d1fda3e2c3e587cf0f221e542ba85731eee0b04bb0870e9fdb09741d082930fea1fbc2208681127a0bbc2f68b531fda39cc97f853107ae17943c8879525e63f1a7f6cb530bde0bbc3a296af164a3f6c7f6881f002242a415e9660a7f3124c8c8539fabae1e4435e47658eca1a1a8eeca8f156a2a8cb2d8383062e4772993ca9f0d862a8297fce7b1bbd2dde6f78a808ecb4604149825d1a3624f43fa87ef05de59043b28b733092373c2f685ef07ce2dda6efc0190aea5e442f24b77a1624e3c22095432bee377c7a994710022260c3ca8119062e24b449f892b07022dda8c0cd1b052609743fa87ef127a294ca2e8e730a6246042f6928f250e380c149825d1a361fd4529945d127a1fbc739853123024a3ca79839d129946063fa87ef0f963e3c8c0528f8bda2d4c94382bf0f99346e149825d1a36486633d867f00ae34c6bbc96510e42013c5418aab096e152c6985193991a25bc3b04651a10e51ec94340578cfe3c041ce83230ca215d42b996370646082c02b951126ae036c60b4ed795a62ba430d91929a37486476b8d1b0c36023c55d8aa915962b6418b84930a965602047c61b0e4249dc97f928f0926023a97fcebf15314a3ec148aaaa4ef50e4c2d4ed79a36097476b868124c32b4c5748aa30c362ad418b9193ab66540a8c8d2610af93b5e68d8ed72d993cf65428a5f15313b5e0278df69a37097476b82330526294c8c88d1b10f3203c858833523263cf4361928f303a03ac93b86c31a2a26c44d7894719c634cc4ae864b2ce2616c3398b8d28c209c45ce88790b514a3e56593fd15b1346e8c88ed705265174b508fb7094e346c90ccac115de5bf4567855b2fcd346e149825d28ba5a841d392191a3649de5568ebf1555486630d8323159648a456c8493096e152c2368c9301d64a1c20b8c1d09ca460268dc61b28ba5a841918a530e4234544d889471a6619cc10f8bab251e068c221807f097e47ec36086f91a3653ba8fdd5a12d6d464676b825d074e0a4c5298ae90c3609741498a5315a62b1419195d92b66324ca729287082e17b48c084e52f654606afd97aea2db414c5684fa78d862ee276bc25d0526294c3434b43a8ba294c1918bd70f2215d42b9974117f21be459287c527a60d740ea80db2749294e3fd933f16a6536a381c7030f9d194633f839d0c9a3b72149c25d05263c045a1856d085e19fc3288a5315722bec5648a93154e152c25b83e906023ad42d8859b0b42525c0698ed72db22bd4699871912e61d8276bd589228a08244c04a5384ba0a4c7808b43085e294c33f86511fca3e9c76b8ab515060f545594ed784ba3e9c1fa916d1dae2a145468eb19d623fda76bc3f5062e09742b6918108461fbc3d285a1017a5f3c4d188bf1dad4606ade88dd218545b61fa83170ada2a3c5628af1070645b43d285a1017a4864be7516d8fd61c5cade895119893e9e5518f3f1f4d3f962b6862d2b121e5c196832f2a9e24ac4938933174a0e0ca4b805d03d245127d5cfab2e913e9e54b8a812a4a2a825a1c651085e2d0c55c8afb15ae2b2455383170ab612dc7d38f2f9e5e2bd27d3c42f04ba0a4c5298b43159219fc54984b70ca22a9c55c83e91d6a3e9c7404eb595f60c0453e95551d574c9c4c84e818fd61d147a64b43885e09745298651052619fc7408eab1d6a2ab45418aab27ee0c041ff8ab31fca3e9c5368081168626427f2c7ef0fd63bb422096aa9d6b10bc328825d052619fc7408eab1fca3ad4543915b15093f9618b83f530e249dcc378381074620ec53b4eb584ba10bc32882930cfe294c74083171d563c0475a8fa70f4e3f9438b87470fca1d1483797ad0982557407d899b274a00f40ea93c90d8236527f2c7f3232210fc22095432bee4ea4008903e9f4f))) (q (ReplayFast.packedGroup 6 0x154ca2e955d083923e6aae88792b0209b412e88f91d52154e31686f316b2198220ed581073a0c8c7b78b430f2e5a842ee8553083a1aa48fd48f9aaba09b443c825d2ca2258c31686f311f1258eaae95811d5121e66988c5b04da5604aae825d074659d44b18bb9217621e48b44bb98646358c9958211023203dc01e819b0ae63b7243cd0bb2b4201bc68a89b11a6610a42ad96531fee2b043618bb910f142ee55a95d920ea2b124b1cd3107460974ac0955d2bda59d40378c5b2176258c8989169956656fc5555131809e44c45c89168a26310a468a91311cc12e463ca85750ae62e448da8205007a0dea4b1d5ed2176023c4b150bb956a0c5c85d532b97221774b3d86630cce1e4c38393d297231e442b98b90a17757645dd8af09a63560412e8d311dae42ecae9931987662ad276bc39d1dad42eeaae825d009e0e8476bc5b50f6534c6aae8d3118b6097485d839d06463dbc6b187970bbe18bca81896b19d63b160598211023134c67628c5b073a0c8c7b785df0bba1e5ca81847f0c6e076c1af4c5b84da316c12e8d311dae3e2e1d487c716a65a8419187b306b60d74103811702313b5e6988c5b04da1f0c5a985ed04ba3b5c1098f8a9daf34c462d826d0f8e17bc1ce83231ede1e5c1ae8e4f01c934c662d826d0f862d4c2f695812aba097476b932b1a6142ee56c95df15753b5eaae9581216257b4754806f1dae56842ad90bb011e2ac276bcab5062e3b5a754cad91d522bf2762d55d2b02563476295df00de57bc5358c7b263157be8589828abbf29fc7ac8aa8a657083c7c5c6610cce18bc2514c5baaba5604136825d1a9641f43d783a118b61f2c7c587cf0f2a15d41608f77083205ccb288f0500fa01fc22180fd2e8e0dfa62dc5ed0bde2d4c9959087182e0af462d86672b5718bc6844ea995de48a47548acaab432b64a3f9277159d563655695d3152e33fc53654818ff6421c37e94810f9618bc5a982bd05723d1cac68786ab0309b43fd825d20fa5602acac2b91fcf1e1c7f38550ab031fecaac555d84da1fd412e907d2ab316d43d65555a7e222eaa92d3f1117634baa40d47b0dfa316aa36c867027d477e60d914723bd0bae56b82eb154d51069f389b1135e186448b88a3181e50e671d94eea7ab08447014db38ace36ca6b1c20b27a928be390925c907728bc31686eb0cbe1984b3d8d6284db09b441d8b0315ae156cb7b97e7159120ee1368ad710762bec864d15b15913d661f4831701920e14864483b970e1fe43a08f4c84db09747ac883b04da4bd63ff8d4a84db3d6441d826d04ba42b497a8abb2e062ef4c2f52f584ba09b47ac90ad1076306cad5899ca15b18b4375865f0cc259ec109820b28e53d6641d825d2276013c7ac883b227609b412e90aca2775f3c4d18ce330bd42b668997cf133a2f9485686190c5a5c0c91493f1155142b6be7899d17ca268c48b855b1c0e120c32f86eb2e062bdc8568aa8945f18b437588f98cbe1984b3d820f040a51ca41dc26d04ba467c47c839d06461ecc2da90890f2218b4517883b1d3e5b2c1ae821330c142261918edd290e15d42b9983d172123e612e826d233e23e489d89d114822a5c5558ab5096e152c9fb97e51566120c247862d0cbe1b0458f89a3134a269c7998f071d6e13246c790890c2d4bc6be792f1134544ee12e826d233e23e4be789a32276186431696550ab60c5c451513baf9e269c75b89a319c63ccc48b899d134a09746138f070c72156c70392490906197c36092f5227650e2844cf45211150e66138a9930ca46143128627001223cc24c84fd208d4bd68998ac4a33f38cc3fc907d0b6944ee25b854b285213247a287630c2e0214844c2ff11ad23e6136825d11f2352c3fc8ad330e218b476e85750ae6260c834c20b172123e612e88f920fa1fe45698f371536411c556503facf6246ebaa89490d7923e655e84b7155a0fbc12e891b14e216d456987b31e6e0e845439795008a23e446f4fa98ff23da61d587ae907720ec2ef4f598ffe3d6279dc9a3133a2f94b819229233e2bda762cad9153639269018a70978b18b476e4b8b9e765f3a517c07d2ad21fcc0cf8bc50bbe179482c85090e2213c4505c62f0cbd06660c18199037907663cb81d90cc1246e3fc87ef170e1d043a1825d1a9657dcaa18441271e4ea40088317207d007e1c4801e917b19041a447c99a664a2464081e911790bae57d8ab922760fa418b8381037203241a28c5f074223747248a9284db09b45768ad705d6506214bc1e9173d09b63e4839d0f920bac136829715d22ac456796c1134634cc5608ff715ce5c14aac42978f920bac97a87c904da0bac5568ad330e23ea414b483b8bca41642849481288217f23e4c2eb0f92246c1c08a2f15622a7c1f783171076282a517c91b0746186c5c58aa3152e28bc4d189a71a52251c75b8495091a30fc1d0986a97170ffc3dd89a3122e0204536831727f1246e56783a112351f2617587c92f9e268c4d4891719c620845c587890c365c7c4f08ae914a22ac48c28ec515160e0ca364b8b85d61f24be789a3122e251c9fc878d17162ad45588a97187e0cfc2bf4b8b862e3da23e4cacf1d8a246a175c26d0ff24cc45c38f4d04da1fe412e87af073a09b43fc87ef26622e1c3a1825d0f5e1c5c65890b10952108c4d1891705d60e8c220938f01024ea2175c99d1196) (q (ReplayFast.packedGroup 6 0x57f630085ff0bda17bc2e58b5309562c9482597191336585aa03c7190d861d74646896ea7c31fd41f48a710372371c4729794a3331c645684dc78742016a52fc679142a297c55c8aad27f2371c5584e3d8dd6580252fc67927c2285419a8a5f009e1a0471e855f0ff641f22afc55f160538f619a8e3d1ed3013c632c7fb1eb5297e33c93e1142a17fc30087f914be19ec9fc87af0746319252fc679142a4f8418b9199280e3da450a831727c217fc3009407062e0fa452f8a1d30da2b044f08a5115164eb44908925125212dc1c18bef18be33745b588210686295c92686750a0620b44448237238a20e252fc7f914be17b42f78b531c8a154462b8a851b9e26f415c88c10f062dacc2c4a5f866a1f2ca1d8a5f0d82250c79e84931b21501eb168ac8a3331fe430085ff18ca1fe418b83e90b6a38cc3d8868107024664a03986d14ea248462f8d2ea80f5204a0397ff1175501e2ad8753290222ec4618cdf17fa3adc2d38f51097a297c82e940694bf0cd43e5943b0d82297cb22548187d20c5c69789bd14d13a1e3fc8f5a98cb0c5c53e8e6b07d231943a18e86a2070bcc88153e1942a2b5c9f087fb066a3d6c02753e1a7c24fe633d9480a7c318042ff87fb13b2292418b8acf27f22af425b8f69150e26f49f08383118222ec62f86c116d6323446e87cb1b9e616464085030b962d4c15995fd29322b42afed5df1c9a159c3968bea9ed31fec3408f68a7f31fec53881b91eb62a1c4de91af1185285650a93f916f72dec55a55fba30a60aa9fcd3f9062e1ed42ad8e5111a2267449091332f614fe650a8ad31e6e411a89dc013065a57dcbc18796a22361c45694a15866a285489d4c0b8bfe18043fc8f5728e1285650a95fb1815285650a85ff0c0257ec3fc873b0fda1cec77697732a86585a50aca152bf61ed46894a158ff2285418b833527f24442afdc55b21c1444633d907d222229c2aefc5650976393250ac3170952268c4ce8947117e34cc451855b066a276450a8ad1159e26f42b2856730ca12dc77a8c8108c20b5c0e18d80a5e3109c730467984da19e43118af30c362b543b28335158e4bc4aef55f5a0ba2d0c5a395ef819615fa5a1c6d903f22e7233cc26d15aa156c55b90e104da2adc19a8ac715aa1d9457f8b4315f219e475f95df95fe258c5754b438b7a09b455b8b4318b5574601c95d0a78715749e152478046491a50bd515142d44f6191913cab431bccb4f415d802e0572326c64f0c99235e2f495a0810f553c46b4021810e0082aabc1a72aad3c7eaa78f1eabb715742e240a9863602a2407c753101d54ee197953a877755bc1dd4c29806e30a2025c385009557467a89750a787008c9e149cf984e273a0d7cf51035d34c60438d30a48f3d4492353b59ea24ed24cfc793133d261e32589869217009c48549fb80c227eaae5c07d2bf93f8e7f1806698cb0e146324d8d807236329cfcb41273d285e1d28a16a94f0c5cb62415da94e0572adfc6392ba10a6e25e829aa0530c9481455a1ae1a498246bc19f2e55008601088d6aaaf01ecaab4ee1864a3b82a47c065291d4ade19292b6844b189c112468f802a1a3a78fc32b1e3d563617797749beb01946fa55818b325fc2abbc1a72c2555762b9979aaa5f0cc4b0455118c4655da093d52f024d26fe18b89bea6f70e1c9bd40a98ac202a2873c3bb21cd50ce3a3984aa8230c5cb985401ad5e3eda977c1a72d5949b619395caa07b18d481e4ecf8c623b3a930c5e92fa5472e1939510a2ef01fca084e9189f23a428b4c3252801453e239926c80ab0b0402a5131968e20b458d8225100d438618b92ef1d9142ee416963f100d41fe9158498988f109c0d88c468113021c044845ca07f199c3318c170f2218bc31885ef2bb625927c5c6f322ed3aa668289971042264c5b5898d070e0fa450a8a4913b22b447cf8e8d168a12f4bfc4e379b5e08ac21f95189a6306c4a194b8183621842112c725044a19ca59fc725111219ca45ac723163519e61368ad5154a156c579862327e2244c33c82ad170119e62de826d18b62a9433c838315220e0418b8ad515e6188c8a5895f0ab62be469886c1182e1c042f784cd116a17742118b3f1b5e3f1a698ce37040a083c5a987d11eee10640b98f052c5e177a5c0c55b0c464fc44898943230a34c233cc26d15aa156c552831715e6188c4508b6b27e222ec4a1914b12be237c57c871907d216f462d8a5d13da140c1a2914f1632030c0f48d311c6e1b0460b87010d3a17bc266826b04e609d445a85dd18da2cfc3c887950cf22e047e34e3784da097433384832d0934c657c8a5d14522bac361982a90ef030c2ad905d293a07c4c1b8053105a242443b4c5b93da28a456a8aa51602156c18b83e90852376c4d889af136a338c45188b91d6e414c31286272cd644148e5919520fd2ee65b9938f13952d0e1368a5b8fee38dc4e548ab8ace34144c68c5f1aca265c4108c5907d20c5c1c3913f293a07c46d988491156608c06745db8dd6176a47cc0992f2521e697797ce897f0c5c52d83e916da2bfa20eca99240229ba136d58104da21e4aae88f904ba258c5dc945d083a0ea47c5832316863edcc0384a70f8a4a1c20b91fb09ca5ebc03e84be883b5604136887911f209744b1841d17734984047c08f159e438456049638c5a1bcc32f903f0cc1107612e826d10f2) (ReplayFast.packedGroup 6 0x285e13685ff0c02285c13686010bfe18641ce83231dba44e42b9970f11d210fcba64bcf8c4e189430d878907de1eec4d189a7122e338c75b8e07184e3774899924920a6183404b934f2121285e3118619139a28f454d971f154247541628a17154e1fd469d4a178c4e1e241f787bb1346269c48b8ce31d6e377482985a71702025c63645d58c36186413685d52c363dd450b8a5314be19ec1ce8323289a358ca438230942f2e2c9fc971e8bab188c13685ff0c0219e430c971f15422f3c8ea455f84da023c2af8a972ba62ab42ea8ab5142a586c55d8f750e42513460e821f01d642f48294a15873a09b42ff860128e210fca8a91e7289a3074b1082ed01d61fb42d487f512422ae46078f692f8117561ce8aad2ba6294c55c8c0b2c363dd460e80eb1e76414a2afc08f0baa157c136961b1eea2854a268c1d043e03ac2ad85a9124a338c5b589b11bb6578a50ac55b219e2aa22afc55f04da40642ff86010fea411c3288a150ca25174191839d29e625347b7928f0f2e5fac3e78e4f02fa039250ac7f51a96371ca0c8a17087e2852823c55b0bfe18043fa91d51dda4b824bcc6c30e32156c7778def097625cc4bc894711463adc6ce8645063e4a8280cc26d0c0217fc2af8d13154e39ac57d855b073a10fc8f39515289a3074b10821f01d616a44928b6b168a2bd47b4cbc517ad3cee4908f2f97de303ca1c88d09a27156c60d89a3134e245c67188a31d6e309c7038ddd2492434c18f831d220a184440381b918b721240664bfda61a306a2afc26d0abe2ff45298f6897fb586c7ba8b8b183a03ac1ce855b0b52248460797b1096e53925c5d3fd1551157e13686010bfe157c33cce3d1ea6207c5d5455fa3aa4e3c2af45d5811e2a6c2ea8ad91bb626c46898a5309562b4a2eac26d0bfe180445d85d515ae1fd421f90192899175613686010bfe22ec71e85d5159e4444316839d30ae42222eacad304da18042ff88bb0c7261c41ce843f23ce58840c6d51517ad023e047818d0c462bcc30d8aeb0c322adc56a8679066a16f462d85ff0c023c543a385d50de65ae479745d5956e2e2c57f418d811e2b542ad8ab721c2063431c86790b7a0cd462d8aff0baa2be478a86010bfe0c5c45288a720a603ac5fe8af30c5a1bcc89d8f2fa2725d0ca93897697fb2b5455b855b062e393425e84b7229624e4aef82c5066a1a345fe4e83873e54fa5feca2914ba5a143068b810a9244020c6c08f15aa2adc33c85bd066a316c2ad90e115fe175457c8f15058a2bac55b83e9062e156c5148a5d13da0cd48a588a51ca239344678bfd114e250c25e90532bea2c6c213818d2cd5175678a87430fee1752173c2e72a9134be57786f315ed09666978a74811f19e4047825890771e2486c8b0285d71c8453c408f85d6188c30d8789066a023c55d8ab115664c6433d883a9caf1bcc7c5878592921ae2047c2eb066a395c02787890c46186c3c2808f0cfe258cb298af6811f2bbc0478ae88f0b0cd402787890f0a186c3ff8e83280e297a741cb8b27c1395e17586230c361e2c19a8e5727f21fec7ad96cc9caf0cd4027868114be20ec79d8b7b9d922bd252fcaed23122bba3c2caad15b210a4bf38abc85d718042ff86230c36186452f878505d61fd45bd8ab1156634eca384b7b96f61fd431186191cae3cbca038d3b158641845468af1096e0c048c9843f1d053cbe3fa8eed2161395e0088015002600748ad952496f71fd45bd86230c361864b098d3b1eb229da69dc6f30e8e58043f64b7b9eb24ea2175c78514be18042ff8b7b0c361e2c3c483351a760bac7978aec9a77186c5c5c789066a5f3c5c590471346009c48b8ce31b1a169a3c2c6010bfe188c30d8e3d1cad1dfe3c28d3b0efd395e3fc8011002a004c4b29303125938f621f855e94bf18042ff861b0f1218647cf8acf11761d1c71e8ad70fea1bcc52f4e3d91762f3c5698747066a3cdc55e9781096e24844928c0f19ba2c7c26286c109065ae4ba18b54979f38f42af4a5f8fda5b843e54a158022005400995251d7e24b245dc011002a58222afc7f91cad096633c8a1514be0964ae98ab50abe0ece1d98aba8abf2ae42ff86010fea51c4776985f179e5c7212cc67914be096450a88bb0abe156c1e18afd159659d475f8aef2aab48644b148bb8cf2297c12c8a150bfe180445d855b062e57f41d18f2f0fea501cb0b9555096e44cc77789290e2e20843f68423087e430c8df55558ab6549421f87ed1ba65552b0bd5b31c993cbe2608afb1cd62b24b8b843f096e248449291e71e5e303c66e862d2fa244e4241899b308957f618b83a312aa1fd483e86872832456c2ad9525087e08b4aaac37d01d623444909052aa4b004400a8013127d50669098ae892ab506457648bb8cf2285430085ff14be09649f087f52aaa421c1f3855b0fea0c5c6e395fd2a4a156c18b8a01138a4ea4534960d275a0b14180871927e225544b788bb084e1d8452b889caaab1fd46e395552c273d6453a55558ab65554a40560da7523bb453b55fd866a47729f0cf5914f90966569825915b228be6ed89b1095728bc55e4259942a2b5c3fa93e109563cdc55e84b7280e2a1c180907d1e02464c38b87190fda2b4421f86f304b1501e1d58fa289571fd430085ff159e3cdc55e84c1096e501c56895fd0f961be4255899b1dda0044b04c0131305))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e3c9ff801ca43707dc1c1861b14b228944f4855b128e245c44888bf19c6191c82e89cf20a6123406180c901d6522c53c882707460cac024837b043e090a405c9e724124eb430d8a5913d2156c1199219127256cc56285a7092643fc490892518b22fbc66e8643173e202c26382a9243548de1168504a433156c671920b9a722b12904c9e7068244065678ad915a61c8493b4dc7a55e39e21a0c06b13ce1e6404787f51b8e1b04c17834115ce2ba440e8ac0868301ac3cc808f0fea371cc1786c113ce0d0479f8a9b21362a621a0c06b0f32023c3fa8dc7305e1b044f383409977393c89c404b922e217c45f804a868332ec880893912e60d04a0c51e79e8a1d7438c8a8ca3630be43af5181807200d401b92da86833afc5c089d514222b0c38c875f0eba0bfc17c8340a20342c44a3891710be22fc6718d332202156c6138e790c8649242498ac3150a012c5a28a6f043e0eac5e65101928e44043214cbb95a62b4438c8cbb12e6436679b875c9b8f60843e54cbb9a662b4450acff7157901ae4f38799011e01ac54d8a9f154e2a8c9468aa9142a38b48568c1f8112475250acaa3139a282451e8aa12d623cfc8d8920a80d7279c0358a1515ae27c45168a612e4232ec576406b93ce01acb324341a75a2272044c43d0f8101ae4f38799011e16f46e3808915d2156c1ff8341200e2b9c58f8c1f134601ac1b74341a15a0d02035cae915ce59744d289a71e0e258475b8b8100d50d061a087c11eca38b686c833302aa4dba3e0c15313fa44421a0c43b2c0e10f400a987280d7338c52889e121620d04451806b063238b2044c9e71b8e1e6404787c10daa0224a1f511180f618040878c9a8113338c48b89470ab615fcaf79185249202223e0c3ff2222268c69b87c115e21b04856918123ce1a3c3a3828b21b20554c2151e780f618040a9877913fa0074087c4ed021d460621d843d0d1d444648b8e072203124c5624dc78f32023c5678dc715a543663a3828b286618cc27686bea15b17fc1b884eb0e8a2e3cb1796310bca416494f83d90d75220e30d8673110637da823c43b307538b62d391a718d937de30d8cc30ce2450425d84969b8f1b5459089a31a664acc54383a1179a087c92c8c8099772bec2ad861b16064eb477784bb1975356e30d855b1dde12f449c897313624e9c9b689ef107248dc4164cbb8c361f5c4d88947122e4a6c4518b4320ba4f3250aca152eae411caea8a1b9d46339a50acad9146229949148aef15fa0ffc36a87c11346251c48b8d5b143630fa1a0cae915ce401c7b98b970e0102261ff86d526c230fcc1589a90682208404449e78f32023c4f387fb1c5a4ef24f3c7530f32023c50a8dc713ce28f44e68a9b153e2a9c55492d50fb61f5c2119109065613ac5e193ff02aa3fcc1ef49e79bee285465d90ad13cd2f0e275873d1b7e2e3c03c49e7942a32ec6e38799011e2b3c5e184eb0e7a0cac5c78dbf00f24ffc0aa8ff319ce0f7c4f3899c9b8f28543cc808f1b8e182cb0d81a1034a069c77cc32b06f23be41bf50cf86f20dfc1d082309b8f28543a98799011e371c51e89cd15362a7c5538aa925aa1f6c3eb84230e2e44241958779217b5cd46df89329b8f371c6fbcaed1bee2b5a6e3cdc7142a32ec856d04719ce268c844cce330d9412e3ed87d708461c5cb9a50478ab6339c4d1899d134e245c671929b17ca3adc613918526da406669886109b8f285465d8799011e2b3c5e1832b1b7e3acc3ed87d708461c5c3bc9735130536fe319941499772bbc56c8ce71346245cb6a95ae942b1e640478cd30ff24cc450a86012c56004445d8013125a3914a924a158ff2334c3f7843d23aa28547354bc3a8fe2b441ff87d71786365a5c5ce511776267465a4b599cd6004445d881f1ea60054009837f125a236448192d51975297e276828d00e928563fc8cd30fde32c4b03843d2162004445d8015138224b44b2855b0d9641ea3b2d75715b109b633f92b4826f2fbc60793cf1c0d023e1368ab7011e2c0456a855b08525fa2047c26d011e2a9455b8ad5026e186430d862315d62bcc2ea8bcf15fd17563798b590b92154a09bc26d011e2a9455b8a2914ba27b456a85bd0baa2bfc3818af9142a194452f8a910eca3c543f387e3058a2e2c1cd8a7b026e2bcc31686f3142e5ca209bc55b0e3204dc77780ef01da12f425d8b1b18da239c13a92352af235ea5c5c323145229744f691e706f258840758bc5026e2bca3b2c26d011e2a942ea8aff0e062be450a8a5f15221d942a98af30e322e2c1cd8a7b23022b1a5c5c3231ac604645c580f7033650544bb4b8b929a3dbc0148213107f2d4c2ef41378e320c042ad8eef0b5212ec4928ce31e0e2dac49c8def0ec2544491a910509fe1b24416889d100e06c42138137107d297e328821107325a8452f96a71e29297e3b2932a942f172c5a987c320952856136808f154a175457f870315f209b45758ad51d7e2b1a381c7f7267e2d4c3818dd48bab023c1368ad51a262ada2afc62d24110ece28f924684db157c3c4808f0c36188c1368a9715622acc2ea8ab5142a0eca2eac67b215909b62af86230c3609b404785d5142e586c7ba8b8b14be371c90c85531f3e2bdc6df97029b8f586c7ba8acf15de376c6dfc9b119c636fc8294a5f8c361ffc52f8d4b181234eec0b95c497172e2cb8f95551541) (ReplayFast.packedGroup 6 0x28d63908a3496ab1214a454a35a2b62b2a509c71727f2284c5aa8afd00de18b43798a3496ab284c38b86390e321c844078d2f0c5a28d635b86b92cf60a141468b54852b4af4148408d8f32023c0258a3514262e4404689a312e60a545408d31154e1d4c6f796b10d8218b47168feb183d0a563cc808f009628d45098b91011a268c4b9829519ce2a4c8938afb0cf6467a51ac08d1362359c0258b91011a26c44d189730f32023c51a8e531ab6152c3eb876106022a52729c7d71c5f339c5814a35811a26c451a4b91811a26c449c8799011e2e4454c8d671bfe34c26b3c7d71551356e9fc8afd110e1f7c9238af09723012c1a08295172235362da8bf787423fea233c54b08cd2e461d5867f0f32023c5c88e310c321a8a14ac799011e012c04689a313620a5451ac7d71595286e195837688cf20bc3b042959426339c564408d8682356c6998341011a0a54671804b0c721e640478d67146a286c23384b71faa19dc075821f1c5d119e51a8466895712ec6a644679a662a1491a855b19c6492448b8c270c7215f48c28467095620440d8885901e616a251ac9171a91286e48b8a1b0ab6338c9248c2714fe28d45fb8a689acf1e64047804b0682359c1d5867f1a66338c1958b91197e414c93b8c129acf34cc6718d6720a50a561a082951ab7338c8998a9893bf12dc80f44ab900e23b4848907f0a92277a14ac799011e012c50984ab052a34cc671832b08720e8c1bc912d15910a5648b82948957023402584ab06812e2e24184c68957245c8c2855b19c649247038081184e57bc3cc808f1a6618e425589e708ce2e2c6ad84b70cee087c1d18bcc9ab718e4848923515092e2e6998467117e29a451a9235100e42444168cc30f16295a233c4bb08ce19c2255c799011e19fc25583ab065610e45c883791c6221ce07b819a895734cc1d08bcd1ab6087c8fe408d9a66338c48b83410ab6012c3cc808f075e02342558e53141227345518aa9150219ec9fc9053246a2a9c2d38e070fae12ec6ee848327ce025c7908619102621cc5c54e53868212ac671855b0096394c8438ce32e2d394e48b83ff1c0e120c7298f2115fa3e6e75187ba9e4319ec2af4e539a66411a255c799011e34c43cc808f009602341a084ab1a66338c48b8e070906394c195843907460de4ad980eb1f35394e33d8e330ff24cc43d78f210c321e443c9862f0c62330c49f81551ca53c86331865f21fa26243869607066205341f244ab8f32023c025808d122e0d046138a1310be12ac57d8a7d19a61fe4790933101d639ac21c81531df112ae69989170102381c8c28a79146a29a4241867b19a61fe491a855f266229dc9d486232a220614b34408d99c60d042ad90cb0956012c1a08ce30ab60234843d3f924150236671855b2e2e19fc69989170ab6381c24190470c5a157c0468afca08f339c4ce8be50fae2b2c6628af69acf356c07586191acd286e0408a1b14fd12ae1a0804b0f32023c50984ab1a632a8c66987f9266247542bbc601087a1fba255c4ab280e1fe490c44ab89563a1c57d44ab922e02047438a788683012c3cc808f15360d042558973134626c42bb872115b2284c6988b1f15ad15de2bb83409a63284c69845778fae2b645098d3121b112ae3cc808f00960d0454d84ab0f32023c3908ad9142634c456b9047150e0c0455e85771b1d411e3cc808f0cfe1c64568862d1ab60eac5c88e308957012c3cc808f0682411c2558ad89acf359c90d504786822a6c5098ad71a62411c6ca8a86a08f19fcc388abd1e6e18b425b8cdb27dd356e71883a129d534c656b86c10d8a2b443168e2d1fd6411c3e088ba94271fd484389efa8f652fa4f3c6db0a9215dc3ae434195362b4c9fc8ad726c62b4c03583410e2e51fc31686eb0bb64cec35b86b91176273e52f85751c610d066998ce324822af2035ccd30ff24cc482388bb0c021fba025c799011e279c1a0804b147a28244e68a9b153e5c7c5518aa90ab645fc777806b127244146ad406b8ab6273451e8ce31a66414c63a80eb043e0cac90d837b1502284cb459235281e548a025c9e7068201ac3da8799011e48240258aef13c2287452895d515d24eb44e78a8b06022fdc4b989b110161d7c5e889ef26da1f7c3608ae7113a108c14c832b2b1e2d4c6df84e52f1e4ffc4964bf786020e0c9d6855b117e338c69985a7246a12ec3eb89b3136a26dc7838eb710421d7c9d38bf7141e514c52b842b063634c25fbc835105a259c40386e706362eea4e7d08913622f443ef8ae708460cac1d08fd92b1e36bc6df837906ee2d4c272892d245e48da0dac1b50c21202e4d88973127218543ef844d0ec1012e405861b2412156c1a08799011e460494d89cf25421c849d68ebf009624e47a88d5a939f309c5fb8c908097251c4488c91009628e41c1916a809734cc63a821f19c6414c075861b0ab646044e7804b14d238be19583a306f5273e1c1830103ee186c2ad9181128e245c44888bf248a273cafa8247019238ba94dc61b2412156c405918106821e64047929b12724a8439093ad1d7e3d444ea8d5aa5433afc565529b9e66338c69994091596414c63a927781d6087c90dc32b1a69202e904834100d6279c3cc808f0c36202c54781f7243644cc9418b9ea4374eb457e921b1362221c57887db248f108c1958fd92b1e36fc5a986f909ca)) (q (ReplayFast.packedGroup 6 0x26bc671895d20a6169c34e80a10976073c190436f86da156c858833506de40bc36586df0dc2279452a8f2f1c8a4b54490893726da57442d3436f8ab627c45818a6115ea47b414d87d717761b3c36689b1135e26d4671895d1d6e414c2d39105014212ec418882d10ea24040e78d7a86db156c8588aef15da427c69787d68673015c0c68799011e012c1b783392c0a16dc1b68acf15a62b4456b8a870e3225aa5fad7fd1f65267e5458aed30062b9a1b6c5b7031a015c3cc808f00960dbc19c870b064a0e7421c8bcd183a267c00b801b03ba07540f0836d1f021e5c1f293d9129a17fc26e85d1022e54243d9852d2729267e0258799011e0dbc21c8c1d01d60e742db8057064a388c4ff45b786de012c3cc808f074e267c2db8bc3887236ba4cfc04b031a015c3cc808f06de0ce46ad45b78096063402b85b706dd248e9c587f28b6f1e640478325087254542db8291056249922dbc799011e0e9c5e6821f0872307419c9605064a0f94ac1917d0bfe58bca848e310e2e16dc491909b133e2b22491caed1bc22b0219cc325081e1fd43e687cf1f1e2d4c94782b50672446a1b7c05706de248a4b5cd3710e73e546f74511a4aa2bea1b7c36f00961e64047840f031a17e4192839d201a0d6c2ac820703ae07545a993df1f5a0f8c5d588d30a16108c61a85d701d6144429c84ad0b5624946718b6b136251d457e8e8d15ed0dbe02b892300ae06344398799011e012c192836f1c9e103c4b5814d223633dc7d6842317861e441ce81191c4a5faa5e1cacf15a62b645688fa7150d21ce0c6805706de18dc3cc808f0096103c85883252b6207a41068b5311a658ec360961b1ff259d47d6806f08461f7c61889b11286338c322986c86df1e64047804b064a0dbc2ba879686df1e64047804b031a015c1b7887292d70c9481483e300ca018467b8cc890e70c941ce8e31023215ccbc5436f8f32023c20783252b6208345a98d312052234c28a850b02a614441b785dd1c5640521b7c799011e054c2b996210bae38320c6c799011e012c1b78873031a38b43fc8cb12662180419b4873864a18d41468bf52b0a1cf4009815307c65dbc9eb418d8096015c4398791031a2f5a124c4b719c10636439804b06de015c319879114a61e64047832512d6092421a818c84932d64a5083a70c660c94008850509d60924ad8956300aa5d6c35d83cb183909265ac801102aa1e4427585e50a56528434083a70c660c945e1833906ba1aacbad878104922eaa5e1cb590022055427585e50a561414a508681064a0d6402a80bb2ada1e041e5824928992d6621b80fb183925ae3a98bc312d601dc03a8b5899c3156c6704bf58e7e0a2cac2436f80ae1e64047804b06de38b45fa90ad1ca71f04647d111066d1f0671680132c0e1f025fac7f528b90dbe02b8799011e012c1b787910c6618d44918955881e2554c128bf492ab2d4c46986f91fc50dbe02b8799011e012c19288731ca61ffc7869643191e1d943608799011e0c94ad883a707ce0d7c05e836f12a93c363cc808f0096015c4398e530ffe080c6474e53851a005c192840f1f5a49b41f1814d164a446cb73976a90e71e640478873009538ae299860a90e70c9489c8dbf17e9015e025805710e6359e33d87f91a95326e3008c9a939f018c4e74c1f95f62b2440e8af4939f018438848738f32023c025805710e60c941ce8439179a30744e7862f0c62066cbad81551bea4d641f249cf80961e64047805708723074075839d179a087c439832514be38c489c8c1f0ab215cc8da8f811ac617fc780950926ae1c5c36089ce9ab72b4cc388ad6939f304c4ab8d33114e25cc2d595b3096e37bc54248738c5a0e74c2b8d63183d015e02589cf10e6015a69dc06104262e4a698d3d700ce05348144d2f9e5e26ba439c67b0f32023c1ce87b30b6a19ec1ce8d63183e18bc3c883251a5e084443981189a5f302437f867b073a358cb658f4701a2144c80a9692983f0e741928a5f1c6244e408c85730079015e4e78799011e012c02b8d3a939f1e64047804b00ae0c944e74c09875228d252fc67f074e521a51ac32527ae4f641ae821301b6019a509c6f527bd273e316839d178a44e46df8f6f139e19ec3758d63256a58da4e7c7ff1812112202bc9cf081e0c941ce80571ac60d6c8d28c17029a4ada4e7c62d0de646941a0c665001a1982046cf210dd63f84913408186324242025c799011e012c0468a130e2e0d044e78a35010234c41ff855b2a1217fc300833719a61eecad98f0d13450cde40f8f53065623f2040c7190f32023c38b8081154218b41958439227242f2040c55b26c6245c7998081230a02149b18ce324921c8c39285a907fe2d740d88b81032224dc4a08c0f10420cdc58f4a358e2e28d457d8cd30ff22e1c99886011cd528d638b871915ea18b451a482999ba20a441e4a35865610e489c8dbf2e6a26024e7c3410f32023c025808d142628d44e78a5f15522bf45328a310ab638bc4d189a7122e338c75b8e07010246146728b8109063c845658af7096e1cbc5ae85aa94bf1c5c39a8737172244248bf862d0dd6176c790933b0d6e1ae48ea8b1314be45a42ba8cbe9723156c6738e2b1346269c48b8ce31d6e4614924905317023d445ae49cf8f32023c025808d14261c5cb908b0323da18b437585db26761adc35c89cf1cd5) (q (ReplayFast.packedGroup 6 0x4acc7838a8f150a3dcc54649d38ada0c8c1ce87971c9e465c0f0803f08fe274c11684772076491c97e97990bb9491e2ff86010029274e11882ed13a6046480787f2a32f0e741918bab252e0dda888c56d1c5a407c8888e6b228f15b48a3499fac22267a8a3c5ff0e8a13acb5f85e50c66607a01dc011002a00ea888c07d222143062a589370c2d417e8588a59144a27a453c8ac515d22bc4bee8dc11b2e289c24889a3018a4aa44518fcd905a3d560f88db29c0b30ec4a84cb98ada46f4a4b982694a71fcc12e8a5306e214c42f28e7b20d9294e7ea8dd314a509fe13f830505e12c2e06985a0929f16c42b693e501be0ea4bef85b107522c2c00687b285c70b8c4a78cb91c0a3bdc7768f6f07421ebc12e85ff0c0239ac008881f002a3d4ca3880131eca00745d582789c0b0b8c7168e049e6b3b0c30a4cb985c63bb465c8e058aee10e41b88336997315b41718eed214a253c77b8cb90fde1fb41b886010e2e51c47358011237e00549d4801307de0074180899111be4974a924cb99ed23bb42208cb90fd609743a287af00220d94bf7906c9973110421185ff0fd251c47358011237e00548ea95f7275247fc00e838f062e2374515918d0c5a3d92605c4b70a96464a1b7d23106de1aea4a7cf5b05c632c4300933113720b8c39d87ed084632c430093311e121a342b69303087e2f5c85297731816550cb068e6b2a4a00448df8f65271e0e148eb88d90062240c0fb928911bd23a69a18f3486df48c432986be85c70b8c2ff87ef08720dba471c5b1263d19e61d397c686df0b8c2ff94d5266215b43f585310bca04bc3f78717084609746a587af07424dbc1b78afb15262b24b6c894f224d0dbe65c965485c70b8c1b7874d0fd61fb430080150022004c4b2801d066e3d4c47484231dee51c473590a517560fbc36293a9271e3fd48a38dc286df429478482e31eb60dbc47187ef0c02302c9d48e6b0cf206e482f91d491c7108c22095432bee00449d48e6b28e219e48df838f12ca2364018890323ae06e41f791d50c46237c46e88e3062e22fc4518c0f1d6e4d0ca498fcd0aca51448cb42e39c7a0b8a177c65300190b8e7aa90a50ada38143cb807b0e2e0bbc6e982e305d2430496787ef201e0cac89d8c1d06fa01dc20d838107424dbc97f96050e16491c10c93432caa0fbc16189a3137e267ca4b8947017a56fc2419314a5ff127c87e87ab2a81381603d871705de374c17490c10f263812967c56d0bd260d43e792cf25f6168a860cc9f2272393c7b787930c323bdca44944d06ee03ac97f8af521822b2297fd2ff158a430457852ffa5fe4e54362938aa72b2b0c786925d12714e2e5938d9515094dbe55a8a8315662ae4aad8a9698a7314c4ff4f818ae613b483644e78bca17740ba84e69937054c21e860100f601f464d82950ae60c942ef8f0520b23e029b1d59703754d86bca8ad29d6b2a4c75a8ac89fe701543c04d259fe23fcc692535985ca327a9abc07b00ea0ccc14a533b99ee0f8a98cd5d90b4d0a5614a83e4a5c32a8c56995d9003f2ba453c8a8f003e2b12957c2850de21ae2782cff31e0a3fc60318ff0a547178419885ed16a652fc140c28107c52fa634d8be90fb148267158f53241138ae1d08e2aa53747dc53e528f90ea0f7293bc32527ae4ab438852659b262bc292ac4e10a3135de03d807f2c4208146bb524795da2bec5538dc715254916317863100ed48de317863100f1327e1998c9ea46b00a41f25227861a0abc15c83dca43f1bac316933aa4332d84143827d2c7601da86cc32b1c624694317815521b24ffa905c62d050a45ec35e520986560e8490d88e906f1436627892bd21b127be4f787cea3fb467c32f850b00cd47de53c928d14e9469602c832b1c6218bcaa8519f8cc60afc32f5181821e054c3bc89fd00e9043e03d807d021d45a61098360a25b0eac7fd50d980c610824cfd605133e2ba2865c4390fdd42f657e86d515dd42b69ed8aa8a1370bb435f4d9f9b3e1eda84bc9e5144229545a4508993c228745288b48a10f110cbd640598c620162840d53707c51e1e3c3877d05c60c32823c6cb1541407e19891f69917322c6735015952e3764535500d8c362e7432386c1090647ea7f1cfe317553fe6555912715053f8e4748c1c9fab207ca8c4f8185220f827b7c3a11f453c962f290970bbd31be5748ae714ea2b040dc854b18dd3c36bfe90610c2d3b4e36087c5254538ae19584351e493896b4b8a4a9c47203c7794e0d8fa21464a5f4c6f8c2a31bc4434de189c252fa650c5ef16a6305c107866099270af410e4a5385c6099a43ac2c1084116de01e803f06f50db630d8c9286732bbcaea87d6831b108ca3b406ba886221a02bc2112b61012e3cc808f00960c9402b818d0672294c1b68acf15a22b5c0358ca115b10db619c8799011e0db466987f926620dbe2bb833686db012c19c8a53031a21d402b87530f32023c19283af073a16f41b6855b21620cd41b785b721021edc79789a31242245c9248c271c0e377424680bd013627fc0e0832090eb015c025833914a606346648875159e2b64a3f8ad1243e2b5a664c7f91ecd25ae5d884d690eb16f43cc808f075e012c02b818d06721d4c52983a71eb61fe41b7836d21620cd42db87b71346251c48b8ddd017a3b4c67545b78ab627c45818a2d15ea47b45dd88871362) (ReplayFast.packedGroup 6 0x491c24d86c10e1e0aec178821f1b0a37865638af3103a2be26c2d0b10f3626344c98c5916d6190c5748b4515cd347601f880319df17fc260803f0ada1e5c99b92610ed616ec50380dd248e12042ec84e116f2019a65ccab923fe2a9a647d48501b2613260fd605183e1e6c5638af915fe2adc552854b07ea3e5a60fc98d1326257478396330d3618745748d9b15812c464c68995181e3adcbd884a91ea227c451686110c1a2e040db854521a92c3eb028b0f158e2be49848afe961f1e6c4c68c0f0f6e294e57d8a339cca2b22515ce611571288e21d97a100ed281e198877693a736cc91e49bf982e1f446f08e0c933f2c3c2cd49759b1e2a62498c5510f0124ae5798aeb0d962bfa13ed4970bce173413e83070aa23fcc1f0470b83ee2a921ebcab120ee19221b2c1b708ad0b8e60790c084ff0c94b4c840b05620f8a0abc1b914e9039ebb28a7513222a2a021c02906fd00fe17187f90fea15b401f8ac9096e010c88891f91572039c5e2862d133e2a9c89c83e913023ad424f958907423dca073c03f05c61fd4021911115722b2425b87f90ada09fc07383a11ee6274a073cbd71d6a0fa4553404385c61fd401f87f915f62b242a584b715ea5b6460f98150e32188c699960509064b5c4b9899f0086449c9078a9305e619fc1d08f7304d2084486c403f85c61fe43fa856d02ae0f5c8fc80e7178a18b44cf8797227200fc1d087a706ca4bfc87e837100ee553c4d6801d125624c4241971b0a960c047559142807f039c4cf804d02ae18b489c856d178a47e417187f507ae00fc38587e70fc64014511470b85c61fe42b6862d0f2e0c5489c8bc523f21fd41eb8fe50906127c51189ad003a24ac498892708461f942a59143231a23da01fc2e30ff219fc7b990d9093e01dc01f951881cf15b40ab91f905c61fd41eb87f904fe1c2c1c083a10f520e7410c841b12ea17fc30087e313e65fd4a4b85e7140e039c3c9863327ea28ac2d08011017a02ac6fc86c1137e2a7c5358a9928be2a024dfc9bf163e2ac468e8a8292eb0b8c3fa839d0ada47e41d082190ff21ea41c0827f07ae32e44ba84832df248c400c9011146617947c083150e2e04bc0738a532e3e34a454f4a5385321a341ff87bb134626744a388bf11960d0c83b8e612822109413581c524f24e7c44d86c110fa36549c881fc92eb32e42b682e30fea0f5c20d87f90b42550484c91390bca1abc35486b50fe60b0c21f83108e17055c13f856d23f20b8c3fa83d70ff21c2c3d989750bfe1f9c3f18f7309822f5c52992310b2628cc2f18a2b00520cbc08c4a53883608644cd8a2b065e04641bb80eb01564c54a4b80e71b0a1b043db89a3134e3adcaa38ce30b5a12dc79e8ac092eb0b8c3fc856d0fea055c1eb827f0e161ecc8fc8a5313a62f5c4ba806500c2155c58880412dd228ac1979139023235bc07d86af2f3a3d4a515c01d125624b44988933124e0e3c51549d385c61fe42b687f507ae09fc38587b314a647e44e9832319de40442db4a538ada5be42c98fb693a70b8c3fc856d0fea0f5c13f870b009a38dc4ba806500c2155c58880412dd2274c529954f230e01d24e9c441087e3f52385c6871ee6097213fc56d05c61fd41eb87f90b620e8c3d9868704ba17fc30087e70fc627ccbd697f5045a09fca4b43d7887238b480f8371191d055e17187f50ada055c38591f507ae0c8c1ce8edd0c5e16dc06c8ceb06ba084c32a903b083d0f5e2b6815723ea0b8c385899f0ff20f5c2ff86010fce274c3d287a91ee65eb482f913921fa127c03b505f85c61fe40ab899f07ae1c2c4e987a90fce18643c98377043e598c4d189a71a663adc786905f2b6619d282fc7191825274eb2a83ff0ada465c1c083a113a6120cb3189a313523ccc4108bf50c46417a8cbc3ff0ada3fec3d98f0113a60e143bcc38314d10f5e17187f92caa0ffc2b6815723ea1c2c4cf804d04ba1de43d4919712ea4364032919f0f2618bc08c85b7005235bc6ef84cd0fe6598c21189a713523adc4108f0d07ae3fd453c43d78d8a0f5a8cbc2e30ff2055c4cf870b0ef259542b684830b265cfc2ee8423099a465c55a8a792b7a23748ff5197acaa0f5c3628ac320c256f425b88f7098943664ba820f04d20aec33349758ada25d21ebcb1f134a303c4b083d68ef30974b2a83ff0ada47d43d9838107421de489c861913a6120cb3189a313523ccc4108bf520bf4364362905ea1b32b14ad98a7923d62a3a82fc7192715274e2d080bd2cc64d944d183171a665c723bcccb900c201942b69541093e31aa385c2e30fea15b421c832b0e1605543bc8c730bfe568cbdf90d8933f0b8c2b685b107461ecc780859b0b42034c385825d0bfe18043f385cb09825eb451d97f28e1710e48d2415785c61fe43fa856d2c0a1c2c0ab85b1129e0e8c3d996550d0e00342cd85a101a62c7c4d18d33133e0974a848bcd0e2e087c609499f8bfe18043f385cb09825eb46d7822d00ee0ddc3c9848082af0b8c3fc87f50ada274cb2a899f07423dcc0ab950908720cac3b595692b51055e17187f50ff2274cb2a899f07423dccb028157099a2c7c4d28961181e417c1ebc70115865ff4860415785c61fe42b685dd0bca17ac73d83d72f12055a82fc3ff156a29e418b838520bd3dce2ff86010fce5eb4116837d06ee0cbc807499fac0a267c58f89a3134a)))) (q (q (ReplayFast.packedGroup 6 0x1fc2b6803b0bba3b5403d85df266e49845d28171015a10ec90c8fad01c6048403d807f2a12374c5e6403b8bfe00ec2f38551292e0aec6b8803f0c0204c40ec8e89158e2bcc57f8743060e05bc25b86230efe1e0455b83ef0fce1b0415a87bd05e23a9c4d141d9857600fc09885ff0076179c2a89497053217ac6b881d9058a1d0c183816f0f021c34588879a83b318042ff9247002254940098e6b096e259446c803112061e6c4c589951892323475b923d0e5a1cbc5c0883882df17fc3a1843b04f900ee18282bb1ae218042ff803f0ada04c401d8e8915fe2adc16283ef02de1554ab8849f094215440ec870d029647d44bb416f958e133c6fd8483302100ee15d803f02620c146b8856d0b3a24ccac09571093e12842cf85bb01fe18042ff8229002254940098f5328e200ec735816f1f1212dc4b280311206048c1f7879b0702262c6238cdf191a34e4396872f0ace2d72114c5ff0aa20764360870d0cba052c03b822902e60c9c1b04229858a273ca7b879f0702413c114830904c107663a18781060e019c0a5924503b201da4e7c9f114c22b2457a8ab9154e12dc3118d05131a264c4c5899716d6323441088d70ce924ce2b68dfb262a166cb9185bb01ba034c8fe862f0c6222ae493984f1265167618282bb1ae21d4c01f86010bfe167416292470022004ca388e6b1eca1e6c4b283ef208916762b6859d09065604ab8812f1156167c2dd8a23139e2b045738ab1096e0fbc3cd898d1316303c45c8cdf191a4d0c69c86930f1a0f124e7d0b1139d288e8588aed139f08f449fc1e92d9522ae858893f1446008c4558a5515862acc5738aa10f3612dc1c3898d1326262c4cb8f7119ba32344108c290a421312455c9cf15822a7c55884b7070e34149a0898d131622e464686932821167685885791bf624fc5118023017a16742dd80ff161228845618ab315ce2a8425b88ab062e3932584c023139e29445608a9f156258447c483871a0a025c9a08c47189203cc36988532479288e58489cf1566288c5504b09953e2ac4511c317070e3a124e7c6cb137f53dc3cd493fa16227c45308ac915ea2bb455c8aa7096e1e6c1c3898d1316265c7b88c8d1042235e3968c288aab15b498a859b0b760374069870d2922197a267caeb125612dc579862315fe28a44f68aa5014e2c7cc0889a3090e251c6718d332566118469c86750386159c6c043dba2421e6a182c6010bfe15b418291372ae24ffc1ed849f00b201dc19b43db8c0217fc2b683db064a1e5c6fc84770c6e078421d970f06fe0e6c80743db829a0aec01f81311ae218042ff8439065626e48be83370fc6133c2a883db00cd133e241849b1fe20a1c26743db860e1dfc3c087e710ea4ab2182c03f0ada4c542cd85bb2a7a048461642878662004c143960707b90aee01f83050bd20aecad2967285770c142e694970bfe0aecb038554857717fc26082bb060a172c51d85e90c021204511801086270e94a4343058ada0aec1828313007e0f6c780849f2ae224fc30085ff1006235a49fd02b0902273c31881d891af02dc059955300210f6e182856d05764c54b9185ff07b6006c31884f10f2e142c6a743db85764c5401f856d0b3616ec06980dd2a7a0c14b9183132ce612044df862f23fa1a2c21f8e8286270c1415d803f11ae16ec189848307b62b1c5798f2715f10f6e01f82bb060a235c2dd83132ae2128424f84830ada24fc30396b707b6052c60b493f807e0aec18288d70b760c4c24f84830ada24fc8fa83da927f00fc15d830511ae16ec18995710942120cab787e30fce18042ff856d016e052c0088797182e019c30c87d105660ae4178821f161224fc56190611d5d2c26ad98aa30cea2f8c682493f9612087c5a243138ada37ec98a972301ba034cb018c170c5e18c43e88f772f790c1615d86010bfe0c4c1828f01226e127c250957127fe053403384810662082400982872c0e18c433083dd24ee21d2240c965003a24fc9fb8980860b0aec98a803f0ada166c2dd80d30626016418289bf1e290c162b68059262a00fc2cd85bb01a6047c06e81210bfe1304300843b00ee491424084e123fa200c033868b0fda083c1828dd304bd26fe30085ff248e3472189c2bb206200fc2b6956f0fce01641898483226e127c9ff83db92ca0074793893e862715b498a859b0b7603740698c17137e383450380770bb20a5215dc03f06260aec300803f1b0a120cab88e3721620f6a71bce7b220e5eac8154d85857600fc2b68b0f9bf62fcc3cd95e513262dacc2795e0857700fc15d83138bd22c3a15dc03f1b0a0aec3c98df91c6e120c23b8637050e0f741f38313302a60443cd980513190c4e01f8d8505761e4c6fc8e3708ee18dc14383dd03c24fd403295710c0217fc94e87e327e645f41894e3785761e4c01f8d850ada4c542cd85bb2a7a04841bc4df98c0217fc92380130c6d2fce5798af915d61b0c6f042bb807e361485882bb0e2e1f8c5f9848319de58146f0879b131a264c62c8f070c8658cc57493a3158133be94e87ce97e700fc6c2856d1bf633bcb028de10f3626344c98c0f16d62fca6c2c6010bfe4bbc21d96071e2a004468ed80b2a490aee01f90b10fda347424182bb07b758146f0879b131a264c62c8b6b0c86572457442bb8fda3474ab8814d226e4ffc241803f0ada1e5c50394bd07b6) (ReplayFast.packedGroup 6 0x17fc05b873b007e04c42408d71098218042b6899b1bf605bc1eb44818bd6525c2f385cb1fba154435d82af0f010f5e260899b0f360f5c564952529ee1b0413ad7bb04e90f5e09889330f36264c66e8085132a3adc4c58cdf131a317c60784c1133615b4c2994f70d825eec13a9471002247547b2977b07f243fc46c80311a724a547e6427584ea01da1e3c2dd0f0109d62b6899f262905be71687c1002254948ea8e6b1382240c46c8031096e34141c383ff131a264c4c58c4918be2dac66f83431a721e2470086750552070c4e940b7807e17fc260803b016e28a452e8ac71e2a2be41628e2d0e8e12dc2a58275098a120c0b7830790063bb213ac54b096e23d466e8cdf191a24ec69c85ad0e4618542b3818903722d720b7c5e90ada4cdc930899b2e4616ec27280d301ba01dc592964a816f00fc30085ff007602dc401816f04ea294c3cd898d181e3994b99416f8c0217fc0b7803a84eb3bb4a92416f9c5a1f0492380112dba549205bc03b0ada17a405b956f0f961f3c592817302fa178c9189336816f17a4818803f007615b43f3816f016e37ec13a92312e465fd42dd879b131a31641838ac1127e4032183cf8901d60c8c15dc39b06f109d67808552816f00ec0b787e30fce17a430085ff007e02dc27282750b76498491089f30c5a4794780817d05e109d601d803f0bfe18043f387e302de02dc27284ed0ada09d4918862d0de61e5cb5c832f0eed09d62f4856d266e034c06e8b2500ce22c445540b78bd25fd42dd857901fe02dc5628a11148a2a6455595250f360e1c1f48317058a262c4ca8c472382337c75b9105234e033c42488390e4612f464640b789821e6c4c98cdd010a15b48fc879b1316337c4c98b6b19ba263445c8c5901fe17a4b9193370906178c09784b71f1234e42628c8d01d600d43c4878d0ace148433a821f05ae0dfc1be8b5d0f2602dc3bb839f03221adc35f89a10d8209ac1e383d682df1f8c3f385e90c0215b47168505203e491c3bb87972b1e3cac37c86bb0bc60f4c3e8403b807e05bc183967302622b1c25b8aff15e6188c01d856d05762adc13a84810bd6525c267870d1a76084c3338793090656041af83810a52237ca4296db14f62a448eb80450846131c3f988f50e2e2ca2294c4b71e665214b6d8a7b23d62a42267caff156e0fbc56384b715e6188c575892b0952588c4d4981116d620842419485191e0c8c77a8a7b25321c5c0dc83811245120601d803f0ada17742ef8dfb2b0248c42cf85bb0c0e593c1cd96cb06463b1213ac03f02de0aec55b83072ce61d4c5798aff0c462b1c52e8a2913da00ec2de8aa5062e09d4a4b96df10f20a644d1899d134e26a42b285671a66232c75b8821170212dc3118cc30cea1c5c397872d17d61fcc0368833084622cc4368303285909d601f816f05760c1c57f8af30c462b1c01d856d0bbe04bc55b8aa5062e297451489ed2dbe21e44ce89a70aca159c4658eb728222e041398275101245bc58d42bb82de00fc18396730076120415d9496890305bc01f83072ce600ec2b685df02a6276c74487412a110c1e0b7803b007e53543fb8ac715f22bcc38c854b0c46378425b8ff70d921b1c96b89571a663adc4b991270043008430a42bb88720aea114c803219505be183803b045209740b785e90902133c69085288b3b0c2c10682688a53179ca4b85eb0ada12a43dd8d3b042618c431783e71a8631aa267c16f292e17a4114803b060e0a645648af50c462ae45168a6113e21e6c4c68993132a303c5b58eb719862e0438b872f0e5a20e4a4287f31d32108c0dc96b30c2e0fb42a2882c8903583cbe09593134a269c3cf8f071d6e52141c990331e19024e1098092860f05bc2f48229060b579c4f88a6115922bd45538ab90c46341425b898d1326265c5b58821198a19d439788d6845305bca4b8229087200ec15dc32b2a124af43a1874102a60cda13ecac31dea2b9a114c03f02de17a4401843900761fba0b7c16f007e15b401d85dd04fa5604918859f0b7608a476e86552d9508a601f816f04fa15b401d85dd24623b54294850708e65cdc1148d710262177c097973f08463c7c8fa879725da194c0a5878100ce0c2c827879f131a303c45c97cf14562a9a13ec16f0076611c01f82290ada37ec098816f126600ec2ef8ba5262a166c84c8121216254e43f9821f0e2e2cba0b7c03f045204c42b6803b0bbe17740a6816f0ada48c4b49969b0e1a082631882090cc105be2b6803b0bba05bc2ef8153258605345b0803f045204c46fd827d0e1a4c542cd91fd0cce42640908793033646d41bd427d845235c42b6803b0bba05bc2ef815325862d84a84874130b2004c7b28e6b12a239544b242298ada00ec2ee803f04fa08a4b9b8dfc845300ec15d825d04fa00fc2b685dd099a37ec49982291bf90aee13e803f02de15b401d85dd0bbe2d840a992c30902004c2988dfc84fb00fc2b6803b0bbe04bc2ee827d04ba0aec49997371daa11cc28387f308465ad43cb86532d6e39d2178cc1700ce1f4415e8660857748c4587427d807605bc2b685df0bba2d840a681532586281c13e843925860f74a5f84dd2a4a004cc05427d87a62e0c3e842298e2e307a0b7c16f0ada00ec2ee807f1daa01ec4ed8ba483b30c1c498416f807e05bc401856d0076177403f8ed500f62e9421d87ee82df)) (q (ReplayFast.packedGroup 6 0x248c8828287297e1f142538e0d24aa17645bf8076894f11dc253428799221d2c6ce882d1202225c5b59671075e1f4414386c100ee19146a2982b08be07c4562856112d6174a46bc43b2f0a235c19886830d1635dc5ba48d7a06200ec46b800d2982495403b83330d16136e1198931158e2bcc26d8af892631e6c4c9898b16d6337c9e38923265e1bc2491ca1515a5235e21d87ed0f8a60fc60b8682917b0a4451f48b18e865e72455ce4f1ff921e610986668f8310fc117832d06fd1ef651e916b14711e163a3979c81cf039c574477d80fa13ac83646f1887e5512184d56906111a3e10593c88ba71c6416482770d3d172e4ae8d928a5310fc1bf44e794862e5474844818a463a421ebc61d1eaa4fc213ad6b7250e52320ecc4fd0c1905be55c93f1154d02be57a861d15d902267bb87d0807f1c64574403b807609d439d80af0112097401f862d0dd6176c87c86b90cc21e0416e8948807f00fc0b7803b015e09d4b208aff0e76022455b825d0ada2bac0ec807d0de21e142f594970bce2a94b6f8fdd0aa2268c3c088bf061626f454841d9807e05bc01d80af04ea590457f873b01122adc12e83d70bd6525c2f38fdd03b213ac27386bb154a09ac1b88423294d07660ec8e8887af00ec05780890d1d09d601f816f011202bc12e803b0ada09d403d83d70c5a12042f5949722f608248cf8661093e083c4bb82312a7512067db85dd0bbe13940a3815100ce45ec104897687af00fc0b78ac715f2152c0578aeb07ae17a457f86d50efa49d21ebc03f02de2bac30d8275158e2be42a58089156e02bc01d856d1f6e1774b7c8dfb096e2a9418b83d70e2e1a945938ef50daa25444ab8aff18be2f0499b87d1098a02f41f388bc87af00ec0b780af1f6e00fc2b685df02a225dc31a85dd09ca051c0338283033e1fc4a3e880284eb0224240803f02de0224057825d00763a243a38274811305bc057803b007e53e4716852907ae022474445559592320c576426395563bd4558416f815e00ec01f816f0e7604c42aa82630f0a172c31686eb0bb6157c69d8fe10cc21ae42e991bd268e25223c2c56d00fa1bc42f594970bce3f7445885510f020abc15c82b71682350c03a45cb84c605bc2aa803b0e7602bc34785eb292e3f742e584e7916215b403f84eb09ce01e435d903701b22524b8046f19f6e17742ef84e5028e3f74b96426384c605bc2aa95e68b9705bc3cd898d181e155401f8131007602bcb20873b0d1e17aca4b8fdd1162614401d873b015e172c3f9468f8ada3edcb7c8ba48b9715b4a0082e12df2611c2f585e71fba24c2131c03f007602bc0b796410aaa04c439d8ac9096e1e6c4c98b6b04c601ec2e5862d0dd61e1433045cb807602bc0b7964115da32042e5821f007602bc39d856d0bca46f427686f1116254ec03a45cb82de00ec057873b0613067c3f94263807e00ec057816f2c821e6c4ca8eb713262dac4c68c5f0aaa2ae4098873b04c62bb431686eb0bb643e433086b91cd6541c4c44263ac822b2425b8a2d14c21d4c34687d51dea320410f82d704c639ac28d873912da2e040364263954e35940f4965f0612098c130839f0099155601d80af2945133e1099144878f29f45648ee915f505be0b7803f007602bc2aa825d0b960f1c24084cf0d1e02bc01d803f0ada37f419191f920225b0c03a86af02a21792347c25d2a4a00440098015096e00742a5879b131a264c6078cdd098a120c5d294970f6e1a3c316919e899f00fc01d80af02de155412e85cb0f36264c267877d8e2e37f22e5c56d0bd2154c7db96f91bf515560b783c7007602bca7c840b00ca0c94b4e843d066e14a63a284eb171e451a282c56d2459133e5b58ac915f612dc6618ef50a96186466d8aec890302bc01d856d164613ac27385e7205905be240879b131a303cbe780af090205bc01f88031d0200ea0b7c0af04ba00ec2b685e902de47e47d04481807602bca7c83d7078e12043a28e52890300fc01d80af29f20f5c40184390fe10f5e2f486fb25090f1e01f80af007638b412e874700f609d66fe816f8ada17a4bb18fb72df21284bbe8f8a816f1894aef40af807e00ec2ff80b70e7604c40b78f1517be2adc6b88aff090218042b680af1bf6120c1eb876d2f7625dc13a862d1ff909d691884a50d7614341e340af82622b1c25b8ab709822a9413a8483156e2b1c09883d7015e2694b6f40af96be3374262853b0f02541c16e8cc1015d0f5e36086eb2c4633cc5754275862e2b1c25b8a5d145227b44cd855515d6186c72682750d820f5cb118b5f276d0f5e3608fdd2c4605845af864503f23f320b7c03b007e02dc6b885ff0e7604c41eb8483099e05bc300856d0b961e6c4c689930a0a303c66e94712a4a207c7a99343096e1b04262853b06460dfc3f3877c8a0b00fc4c68c0f18b215b401d85ff0c0202dc6b883d7090605bc2e585050e7604c424084cf0f7a1b04bdd8077065203642cf85290b751ef69a19391178a2ac22e5cac91cd612dc7c4879b01d6264c5e28323087e2dac576837f043e3202294c43f01ee0aea282c03b02de0c8c80844cf8c0217fc716833682df0f5c241803b0bfe02dc6b8860102de579c5308a2d159239ac55c8aa7096e3e241628d05070e0fa418b91c11326311c04b8cdd098a131c2a0810316b905be30085ff1c5a491c0b743d78076) (q (ReplayFast.packedGroup 6 0x44141738561073606f481884a723f62c943e2814b01aa060a173c55b00722ad45588a830976417418081f5047d08be01682e7026208bc01d8e2d011e0ecc2b0c4ad007210fc3cd89951d6e3d444cb88211316337c4c98f07058a414c07587c1097a12042e485611546596c18b850316da2d722e4c3812a7e413a2b0c2c50b92140c2b045c99c7e2d722b0c0eb0362109c077861508b629ac3ad87591d062dda240c55b0f36262c66f8095234e01dc67c848313350f6e3cd898b19be414c4cb882107d23d64281827723810ece876879a860b17247c542e7826200ec0168eed142e08bc716808f0f36265475b8f511316337c4c68bef18b2574c4e88a0d156a120454b85a9220a12ec07587c105ce2ac430d8b4320ba4c8441680a113ed0b9e379876d2272249a13bd1a716b900b60988e2d0076023c569843f04ee18643c9879b1326262c5b58cdf24b216b4016867484ef00ec1628e2d155a10fc3cd925905cd08be7768a17087e1d1cb94832304ee44e46df822f17f10b9e4cb88211316337c4c98b6b131a29244ec8c8d0b4e1c8c3c48675043e30a413b8a9a85c31d1c3fb82e684ef5c4c76e41318076012c098416f931a262c607816f15662dec550416f8c465f3c0b7422d95a22b5c1ed8ace826316f401d8277045a1c0c098808f05c2156c3cd898d1316303c66f8d392f610b864ec8a4915a22ab455e8ad707de3e2425b879b131a262c6248c0f1172337c6468f830f725e0434986d30f1a0f14935923c826309dc1168703058a0b8409889ed14522b1c57f91331242338c60789390f762e0420093b482630b841168325087600ec13b870302621d4c2ff855b060a0ecc3cf83811ac6158464f83dd07ca491403b93d70b9a43e437f849d24a915861728bcc8767156c4c6898b132a2fbc6078cdf1d6e4f1c90897171c0e1edc3068ddd03b23d8c36983b2860b1e6c4c6898b181e337c9e397171a6e61b2170c43b0ac208b401d82770e062b545688abd15ae3e243cd80eb131a39542ec8ace845b00ec116808f060a09dc09887430bfe1fdc3bf82e12a9108b613b803b0876175c2e9822d158e2bfc053959a845b09dc2ff897704ee1d0c4cf822d20ad267e2ff8277133e273c01d85d30876175c098898d1316337c4d049cf92ee49124d0c55b026e5c5a4cfc2770ba60b1459e803b04ee174c3a18cbb045a415c4c6898b19be4f1cc368e552c3108b6195822d2959174e21d85d3295d175e56a8f9f157a2a6c7c484b71a0a03ac4c98b6b0bae19d2240cab72ba62a5c24085a692ef006401d843b02aa0cccaa48d25210125ae56a8aad159e2a6c8558a8684ef00ec025827700762b5457c893195e61c6431186a3158d09de13b803b12622b443cd855b1316265466f8eb70b5203ac191843f06f20e6c49fd7fd0c2124c613b803b126257643cd898b132a337c75b85a901d60c8c21f8379073624ce7138a78926309dc46b85298ab61e6c4c58cdf0a5216a2485c4bb0e32156c3cd898b19be49244c68bef184e264c78388d1063e0c744038c6d109223b407780cd20fe33e246bc03b2b3d220e16288828a5303ac4c98b6b168a087c1918528880f1e6c4c98b6b1e0e263462c8ad115a62b3c361941b1b0e1c645a28df71bde1d7ca3088f305fe101a441c79b132a3adc7a8898b19be264c5b58f07131a3164c3693c71922248c90891051b3a56cc3618719168a37bc3af946105fe2cda2ecc32b0bb121de5a3934f0c191dae54d8ea9155917663cb924526b20dfa26dc2c50f36262c2ec84db30d22ad226dc79b132a3adc7a8899316d63c1c4c68c59131642c426d8a9b154228244e68f3f264e2a5c54f94590ce64504255910505fe5184bc344db8f36265475b8f511316337c4c68c5f17de316485884db15a227945108ae715665934156838707d20c5c34fc8772381136e3cd89951d6e3d444c5899316d63c1c4c68c592162136c34f986315611a7e3cd898d17de31644c5941b1b0e337c2ad9249121517663cd89951d6e3d444c58cdf131a2fbc62c82c5087617645698a2513d257645788aa315d24c64156905d0e965bc22ecc79b132a3adc7a8898b19be264c5b58f07131a316485885d915362a8450489cd1e7e4c9c54f94590ce645042558c8d220a12f482982ff105e518441680f1100d17663cd89951d6e3d444c58cdf131a2fbc62c85d915a227945108ae7055a156c9089053168612f482e84bb105a425c0789291100d17663cd898b19be264c5b58f07131a316426d9053168a03ac2ebc21f1e81136e56783870d8639e4a0d93b10e3207c444144819c3e341213bc03b04ee023caf2879b1316337cc3493c71cca188cc3242879e6e2b4a13bc2c50c0217fc01d843b050e1c5c3f18dd30902174c13b4481ab32356cb398387065649c41bf4277875e16f43e789ef07ce52fc5f990b10f3613d44c68993132a316462f895d19ba2dac75b80852bc209f4339985d0ce20e1c1678c910e9644144168897120209dc811869f09024082143c43b0ac200ec2ff87ed1006174c46b8287003205541998c9f27fe13c4bcf850b0ed6199c26d8988850f10ec3f688030ba615841438e308ba72d4c2e68b788ac31e542eb8b7f2c410a1e2ff843b0fda200c818803b0c0216f430c8793248a2fcc3cd898d1326262c4ca8c5912ba33745b58cdf1d6e0214af093c730da) (ReplayFast.packedGroup 6 0x262c5b598690c0232ec25f4651815200b42038b7300fa00ec162950908721c5c3548aa31a0a264c5b58480880f188c01d802d058a0c4c2ad84070ca21c0c5dc89cb08824234a3846518b925312203d5090872272c3a6431395a6272c5b9844111750c169a892b8815300ec054802d058a0974378851b080e1e6c4cb882113263c1c294865114aa2acc3ac83230ed6024c30087f308460c4c1828751151a37bc8f995608ea30e643ad431387020e44a768d63151a0c4c976821101a2558a182c7250f36265c41089931e0e0c143a884f50a92479c94393d48ed700b405482c50de2101c328879b132633745739409158512fe3f98d69097d1d6652a879b131a2fbc613852905ce2a82328c5bd0a361e6c4c68bef184e265c410899316d63c1c4ae898b0a52156c3a986230e322d1484e84ab2bca0ed6728831f063a457c1da4407807602a4016825d0ea62b443b58335080e19443ac838107222a1cb50875b84224caa3acc03b0ea61e8c4c98b6b12450ed618f831d1012002444289091af609cc1da87588c031944191803b0c022d4c2f785ed0f8e084c89e8361015a377a3acd561044d1bc63a9874d0fe61104afb95430022604a049c65116a61f0c04994228c0314c4ae585dc860b265c410898d17de0c144cb882103623c8c2dc40a980760b1421c8753005a5424ab486a90e2e1e6c4c98b6b09563c1c84e898d17de1d3428d8531065602a456889e514422a841c382ad0c02174c36086f10bb23f1c95185d10fa252fc27a846715851bc63cd898d17de0ab42ad8a2113ca264c5b58c5921622b9c5a1905d2e2a44c2054c03b058a10e43a9802d2a1255a435487170f36264c5b5874d0a360cac1d785bd168a087c5e6837f070203ac65588d70c0257843cd899316d6188cb388f070baa12ac84e898d17de265c15685d30d8e44c44168867015117663cb85d90bc91aa62078fad185e05340aa84bf2c4a0774349c2b1052118063cf89950bff3adc5c045d982aa48da2e6c211074a0d6a0a0c74d0b9a3a22054c2ad028202a22ebc4bd2421175617f86c90ebd174e84e8c270ebe1d749a7882e8b9b10f43f945c9888257dcaa1963885770c8c15d45b9932a3adc4c58cdf20a6062430a42bb81f20aea2b0c039006a492a17ec6c905fa1d7a294c039006a4d4a26dc1b914dd129e05e938687b72b1c2498aea858b00ec02582c487671aa488642c5805a22c40168785005a0b1403f951d2f390c1e5c9820f00cd0b1601683b3007600b41ed825d011e129c18382c5156a1e6c03d807f0076262c26d9868860f01ec03f87470c5a1bcc7f096b92e86549c9a39621107d0b1601d830707b6023c2538639005a0974162879b131a264c62f8f070a5215842dc81e92c9a0844546979d06021c5c9078ac28b730c1c016903f0906508a2b0c55b0f36262c66f89951d6e264c5b58f070c461c649d194cf1d1a42742d49105121514a601d95e5011d136ebce843f0646374c25f837f0aea3cb2253c02d0f0a129a182cc27060a2c6a253c03b07b6023c3cd898b00f601fc01684a7156a14a4c3444a780760c1c1ed808f0f36264c66e807b00fe00b42de84a715ce502426d8529af3a32ec6e9843f097f0c8c1bb960b06fd129e183803b07b6023c2de85290f36264c5b58ff709b50f6e18383db15f238b44984481998a2b121edc3070ab61e6c4c58cdf07b610ec2d480eb00f601fcaae85d887b738b401d8882860f00b418383b38e862dc2183c307005a1e1421f803b15a62b54016807b00fe2b447cf876b0e325e7419195151ba60ddc1cd8fec860f00ec56a802d007638b4568843b2dda1d0c3fb87f0860b4d34b68882f168e0fac22a42778c3a3932016c03b009618042ff802d0026491c008890311b200c401d88bb1e2a09dc735833728e22f3c1738d1284ef00b42ff86011e2a004c923801112062364018803b11760cdca388277003a1c0c8ea82e7862e4eb4682838707d226344c58995132e311c5b68bef18be337c75b8821068a414c90880c3097a2d74079842510aa4dfc43b4277805a3c5401d85ff0c0222ec3cd898b19be48448999053132a3adc4c68c5f066e51c40098011248e44141738f6504ee259431686f30baa5dec0f4830484ef1e6c4c98b6b1316004c00889030ab63d4c40f862327e2242c8ea951104ed0b9e01d85ff0c0222ec3cd898b066e51c400992470022240c0188f53103e186c1738965060e4754a2e83230fce0dfa183c79b1316337c90884bd132e20844c98b6b062e0e1c1f48b3f07b50b9e30d855b1ea6207c9f8897905c3475413bcbff237d00b601d804b005904c601a8b5c805b00ec0988e2d011e1e6c01d82c5026238b4047802d0bfe180418382e1087e09dc3a9898d1326262c4ca899721da31645f78c0f1126337c75b8821007212b425e84bb20a603acaae80eb0f823d44613855b087e12048828c1b01d61a34173951506462f14549837f15da0e4410f905d267244644c342e781d60b1455385c9097e140c5ae42778f3638fc5208a0d131a262c4ca90ed17de337c75b84bd1bba414c5c0827685c300ec0988e2d011e00ec0988e2d045f2ab42dc8ad6805b04c41708131007600b4117862d0c6a18cc03b8e2d011e1e6c4c9898b19be26543c9843f1dda285c9088eb71ea2224c4c68bef012a180482980eb06f21bc41bf8381043e))))) (q (q (q (ReplayFast.packedGroup 6 0x24645f78cdd126e00842654407864a0d749ec80e1057e019a1f8c57900950ef61ff830126e611521dac02d155d0ece5578dc315390dc601686bf03c640dca34807f00f6534a1b3c62d22f61994109820b28e614240334313a162190a17ccad92daa2bba117c22f15a50b9e0be888a85c3084c33042c59ea6207c170418f831e07f2156c0150022004c4b242638e324aea130c20b068100ee0f48b56805b00ec025802c845f3eac56b422dacae446a0b7c8b91cc105460a98f24824f2b5c049cad31e2e2b3a043c741100500b601d8151011e0544049802d010e049c3a283710fd65004401816f0f223fac3ba899882df13ac3a2803b0efa2c8c2f2905902963f74a354127805a0b14049808702a205bca0095f708825642043c093010e049c31686f31fd5049e01682c501260544043822d0e8a1fcc01d825d024e00ec294802d058a08b4b20822f0f3626345f78c271316337c62f8c59132a00b4162822d2c821a342de826114b22ba4551965b0c360e1c18b82ad0d3e3592130c51b0e8a1fcc211822d0f3626345f789971042309c4c98cdd1172317c2de8261153e502454c4261870e0c5c15683e91aca140c964937f2da2470417c80c322c22c6c0e28869027e0ef2117c79b131a2fbc613855b1316337c62c852914822ad45588a9720ba0e1c5a182ad2d764a4418d90ba845b1d1427587f30fd65004b5a807d045a1e441d98b230bca1aec3e38e9f12920d82116c4eb0e8a01f434286bf22722d4c4a483671b71049e556879b132e20844c68c5f08462a6c4b5822d045e0e1c18b83e9259207a41cf834508ae0bcc13080bd03560dd42d98126845f2a6c8ff8a70810f024c0168151007609744b18086845b2ab45d68a9a810f024c0a8822d0e2e00b416296410f3626344c9898b132e2fbc7838cdf10420c4c2ad8529184e021c21185c90fca110484e945d28e23d949c785d720ba0e1c28182ad105e4b22043c093005a5904162879b131a2fbc1898c270a52264c5b58cdd18be054411687170fde08bc23682631562101c528879b131a2fbc613808709ca1a941da91f90b9e5adc1738a9e810f021c2f285e10aea490c03a4263aa9e1c5c77a9329043e54ec1bf80750c6a098c24084e50d661a940f381e91aca2a641f896c2890335bc921922e88db0b147a98011103e004c7b2837f003a50244d6422f8f36262c66f85d713262dac255855b132a3adc4c68c5f17de15cc7db80150c6608bc5a98185095a37747a882991dba16ac3388677012e186cb8f8beb156220146b244078f2218d435783b31f42575c5a943f18b9e5ada1dad13900e9021e0a38087164a1af2189c03b01261e6c4c98b6b02a208b438b985b159d08b601682c504ba590401d87f328021724afb84410f36264c66e822d002222ec49694092a4908be4c7899a845b18b472b415181260b14016815108720dc48c0833682df1fcc9bc87ee82a3024c162802d08720cac1b88fd92b1e0cdc5a984e502a61782054c807101a20b4435827107e204fc1e2409381260b14016803b02a2023ca84843906561fbc40187411d1205bc0a98f05015105be1928aff15e600ec162802d1d12326c0a9843d01520f941f3840d04d6075c0f287bb134a15dc3f9896110061da438b8d93172624aa0a8c79b045e156c189822d005a0974049898d02de054401d8c0f09520c8c5f782c5005a5f046ee8e070f761edc3a080bd09060f9c36081370fe64f44236835d0f2248dc1b5905901760c340a587810a9e17f20a8cc0f09520b1401681370f2218bc3188f25308a0544c2843138f3600b42de82c5012608bc1168ab906260ed43a087f30846146c57a86230ab626344c9898b132a265c0b78bef12ba23445b593f11d6e208418f831d080d11b62368791246e177c2ee814b09ba1c3443c806688db3b74331820b2c5d101e51689f114c237747038b81017a101c57693d115260e44a88934d107a45d442683eb27360332203c48d001220244848b1b1d2209cc3978b84876b024c1628e6b08820ed46e58d0514fa0aec55343b5805a0b140498e6b08821fcc38b899316d65f62189caf50c46156c51689f114c22bec6fe874d0f361c6428d898d1326262c4cb895d16d62084aee84ab076908be049822d007608ba116c03b01260b14016950908720cac38b87ef10061da43a083371936054c054801b07ca3c941f38f05081a075c0ee81e50ab22e4c5e690b1045a0e043cf898d13262fbc6078b6b2a2615f4249985c8283084433340a982a610f41ef4093812600ec162808f005a542452d8439028214b42988af906562b542ad8bf30bb21e447e392a3029a174460b8e0d09063c0433081d5158e0dfc25b854b01d611b2049c2c5005a02a40498af113962dcc22095f72a8600444b24093815200ec01682c50c46101c5b98651156a180425f842304ba00ec1898481012616e400b85752c62177c26e814b182e5ada2dcc323007648dc976820b1ac627ec1b4957c890300ec189879b13262dac5b98ab504ba27a45128a590a362ba465d85b9151e1aa43f58717090116e63cd898d18b236742ad862311a20c7418f89971042264c5b58bef072221bc9a68053122216e4a8891748b73262c66f85b922661532354c3992d424bb4101822b1c0642a41304601954661a482d44bf805a2dcc3f980a9156a01f401d879b1326) (ReplayFast.packedGroup 6 0x266c11688d3133e26144c788d30ff6273c387851524c2249c4c187a71945273e59286f901c23c6a4c2c98f0ff626142548325081e1ea43d2835b080e01340eb8cf70df20a441728266933f263c11688d30d821fec3fa84a9064a103c7d683e30846067c1ce835d080e4ebc37c856d0f2e2c1430c821f133e270657e8af7103a2b2a4cfc06f1c9651d23a4c59b0b3e14543a4499b845a234c2078065073a101a116c98f09520c9420787c31342527c1168f7d05620e741ad422d845a075c15885b7133e05fc4cd835d0c5e1e9c4d6ce0f0cbd267e2db80e500ce0d7459c85130f4e282a4c7c40f0f9e267c4c789a18bd2012a4cfc40f0f9a1f3c28b8193064a005c4cd8fdb00ce4adc056948e933701840bf8b38931f103c3e687cf0a2e064c192949f056a3df4033822d02fe075c59c44a9864a103c1d493c506b60d7402580db01a22594158806709521f3428b87ce8b6f01e403b8075046912a63fd87f5064a103c1d4835d01a2036c9e2804b06b625940eb82b10b6e019c4c78ad915fa266c67b8a95182e18bc24e84a90cbd266e02b92a115dd263e192840f07520d7406d835b278a012c06889650562019c0eb85b7131e266c67b8e2b052218cc592980709c61adc38b8e09239a0aec0ac4965864a103c4b2499b864a103c1d4835d01a2036c9e2804b06b628d402b820b0426305c2db88d30c5e142408c80f902b231049b5842326921ada4c7c3a9081e4f1402587f1131d26666ee8acc931f26d475b89b1122e0c9420783a906ba02f43fd860d0afe0a1a4c1c325081e0d6c1ae8a0319ee03844b2d4cb1f59249e192840f074e49b4b9e835d080e036407086f9256e056403d819f05223eb241bcbe5116e4ba240fc937126a23345f292e883270c9420787cd0f9e2efc60b870902ea595c105902880632b043618ac2802b3ee456740138da21eda008c0150022004c40f803108463d4c0c9952d08523d04493433783b215f2018c2351d1200c48df8391032630dca9642c58de618b49034193806246fc11a8e8907221e8c4c58cdf2a4a00b46dd8a4e80630b1441b8965032654b400a80130022270411a8e890f3e265c410898d18be4dfc45c8335005a293c11980310ac60cdc493977b07d239844688345013220124c0cc631b310b1611982c492cb08cc11a8e89070e0b1241bc1932a5a08d474480150026004441b8e6b0f36263460783372f5120de0c9952d066e08d421181932a5a08cc7448f53002a004c40f8011124e0df4162837f073e27041f487772b1506b62b185bf0b4e11a426c4193846a3a243cd898b17ca1f547a9881f2f4a1f6c1958d8282df04e40d6842701de05bc0c940bf862e158c09d80ed017e4a2c41b88c2925b436c8284235aa4a004c0088015046a00744968e692a5924b60098011002a08d400e854b005a293c236ce591b750ab636b846c846b004400980151ea6207c5d591d50b9e08d4658802d13820ab452795250c46158ca544235925a4ea40dc8011002600544b28f53103e2eac8ea83852a5a263c1d0823513021ddc1bf842318fd08d611a892706560dfc21187db21ba54d24b2c92d27523d4c40f8bab23aa004c00a80111306012c4b28a4e925b005400980110746263c3fc87af214a549433d89831c8a24b24c7c015002600442db832b210d261e37e8dd492f30184142947c8c53159431488d092ef1ec466587b291af0c8ca43477f8efe235ca95496b953215e4537804b157e25962ae8cfe92934f0c3eb493b8a260d84b2b85990bed1b8e269872d0d35049602a81810c66049234fc055030218cc33281258a2611cc09280668c7715bc24f85a300aa1992315cc0f17de15743dd87b70afa0aac0b68501105a2054029884f11e625a4371863b019a0cf4315869f11a118ee002809b0c751b8e5f7855d0afa14044668493090a1b8c31580cd0136026446886952bb518ae5f7857d0a02461431588069263026494046f18de2277a491c3010a9601140dc8617127224ec4488f331e0e38d4264866f241d242e2b18ee49207144c2cf48d9a5524b1246bc55100ca0c3245dc0610bf522c653a930d2d8122164ff80ab18a5220e19287fb277a103c3e68c572cae05d499d48798fb62ef49084877a45200b43f8486fa05e2c0a41fcadb15c61b2c56e47f18ab63e723bec07f061903a607481128eeb1a045f64195a57a3bf41ef417982f206540dd428186620a023b5d73d00cd1d6e5558dff156905ee2d88571161504b62d8812d025216940bd8b068ea31d4467847598dae51123a8c2f915b2245c2be8ad90aba012c57247039b762b92378c8f50d67337c6dd46af8426019a354c1f70daa4aa2258c4b1096a2c7234fd3230c521b8a315d29106321b8c31588d08d0b0154a73460586460e8c06f85b11c361ecc127825b06ee181409646519b762b12302c84526c518066d185808bfb3ab468a45d9946e426a2e8c1a50b9f1814016860a8b93145c2fb4071805a01c22dcc203045609922bbc2f7084a48e2296c1e91236186432345298646137453f8acb01c2018c0dc93d1073a2a541ae838f008a4a1c9eb8b031576184449c894110be20840888dc523ad13767659009097f03841d485b1292a04b2254c67b15962bf4add867b15fa0c04565854b0cb2084c10582331efa234c25b91930e2e203c7ae8e93289912062ae8ae488db)) (q (ReplayFast.packedGroup 6 0x2fce9e585c097db006c3189068935b1274332419b823203de07b819b135a01d25f1ced90c0d2f7e0d385ce978319fc6f94bb998f6376a5d6c7cb21ca1f32194c327065201d25d2c7cd0f9e305c32c96569727036c5c2c39b06b924ee49d87d086cf064c37993bb177e002c0c0836685c31c241704b839db201625bfc7f50fde1fb4ab48b7b8a6e173a357c6af06b52de60758ca488e70c94194947308e601d25bbc62d0dd6431234fc62d0de62efc3e5818100ce0af434f921c8bfb17f48934b718df21f2c5be851305892db61998074938731940dc89c316052d7632a85a2820f2b2c57e854b0ada2d746718f3314fe12dc26481070b592d7679988bf15760fd418b8345017a168c2418fa496b34c245814b41840a198c2c48bf6967b453c29886b8966f18b480f8cbf21fa0ccc597c49f00e92ca639e873f0021003e007834713760d2c18d83fd25f12c8e2bc8b1180962b945888aef1c8a2b2a588c3a301fe299451889f5159612dc6dd8ce11242338c49c8dff15fa19ec3d787fb0c562c0a587cad900962b945658dbb1c8a338c57789390cf637fc57e4b0b8e465b243ae448b9012122c5a34b09864a0f8a122c245135d2c1e3c88a618d7214c435e4a538d721afc28584ee91d710d49bb489ba97e1fec2f893bc908f01f4b51481f95fa2b2cadd8acb15fa152c1d585b10f6644b4577881f0c3612dc24184c511ee23d462c8cdf1cce3f2c572481fa4c23bfc57245f58c36123424a80271a66157463a87211912228cb3887d7039a26bc4d988cd12ba3c1c94085bf213a0294291880d1136241426c86c30e362e3468c8b988ac32b14564928d15810bae5628dcd15d1020e02585f501061f1c3fa87fb01aa1fc4475938914a60bac566881f14e10bae52483af05d626c44d789b5122e338c4668eb71a92309c8c295ef1c0e15842d3928114f2434c0ec8f631afe211c0408bba85d71f5c67f82ea94a71fc45358a9d103f06e4308832b103d23ae02585f501061fd43fd80d511d62a8c5548a5314b745fc3eb4a53936a3adc6ff8a9891d7294c1d5804b0fe217d404187f50ff623ac52d8adf15fa2b1452ec887177a36ea52dc32b22b628444ea8acb17a201ac5dd89b1136a03ac18d8319122e338c75b921b06f2381c9d3821f0846434c627909094a7012c3f885f501061fd43fd832b11d6294c02585f501061f0c3fd8af124262ba433f862d0cbe32fc23a8d0894a70ebc529915b157d294e8ad8acb108e30e2475ca3d15a5211e9d689b1135e26d448b8ce3119a3adc703918521a64a042df93a705a72e04306813d050f14744754083809617d4632804b0fe20a1c2fa80d514a6291450889d5158a2afc54c832b07423dbc5608083127224dc49a891719c62f946ee857d20a21234075894906f210e45654083a75a33fc1958b810c1a15242a1882f05a6244c48c8be519be2d7c7839051168603ac44e83790e4a4db421c808285a718342a18b810a9220bc30d91850afa12344f188471686251c1694847968e44c442a895701e6229c82842d392e62d0c36c83fb108e250c3af82d319be2d748284a539c8a3dbc8ad8ae8949f31645f795fa94932a7467f8a7288db10f421d8010850f0a1c2368abc947b2af451cc7f11cb911b6025846d159928de5518a6b1dd22a62516cee915f928ae2f5804a81af035c03a4a239f6e2d8403a4a1799c6245c3f88ddd2f0128561ce8d630422045c19180fd0231282e9aa87b6822f0c8c1ce811900f6068c118944c8157358c1918ceb0232045c055975b122a066c24f86628ae715cc6034a09851a561a503d2690f6d065e312910a830700a407e81970305280e8128afe8e2b198432f82130942019a15fc2bf0e2927ee3db8b0293ef192c4f040798aea15cc03a407795b62b74a0d8ade80eb01d403c8077002127ce2dd85a493df0be4ad74147828e178a4edcaa314f22bec4e9c1b91385273e37e8cc693431f6c4cfcbbd20a1266e0f8800313760d0c0b691ba931f0e64be38f7d11a51c3e45b899c8b6f1a542df44ada92e60ca254c3a1151911e6220801084b30cd41f4834304b25204aff410182022a2212cc259159d0d368cc8ad2837b3df42c794d082bf057c0de818281cb14542cd40d5881e0c9407280d501b2249a06ac40f0952263c3fa80e5045a0d3423c80b10156005ca81870f01aa2c94469832507c616dc03385090a1e1e5c30c86b1095925562498a6e895b180c3f88b5917563f8c10f8539095a4b642d3434d845a039400b8325081e0d344aa90810e1e18b4718801700ae08c405a8baa92ab103c19280e5015a249a387c325081e0f8c81480610b6f019415a85f711a511e611680e5002e0c942078b3900ca01842fb8274869b03944c78325081e15c406c8d4306ba084c3d48f7d0b3d08b60728019002e012c2b689a116c24ffc7238955226d03964c787fb0fea12a4192840f045a234c387804b069a0e741ad835d01ca540c0318f8f07c6310435586a7051a1ab467b85b7086e482471884790c0626162ab853893071c84496434d930608b446986f3081e0c9402b870f0d82263c3fd87f50952540c1f18c4104d6108c4c28afd15ee2a544078d93069a443a4c2c06f0fb226bc4d9895d1e0e364c62192649307103c1928927873a0d72387c22d11a6263c207870f182e1c1c0708407270e1ea432e85a48e1f) (q (ReplayFast.packedGroup 6 0x42384d4bb1efa1c249e040b3865610e486587ed0a6e55a43a6948905d228fc1f28413016605623a1cac3224e2a32354c38316420ffc35489a28e0b351c2be895514e919ae5508aa31f4e2a7a243d29b14fd114e229877914d5114e1c2838f150110768ff90c314d10bde5518a8114d6248c54c42938e8a1d1c00842598a963c743ae4257994e3ba2121c4d32971003e00782430cd60a4c34082570ff6096444193bd090e2a6c5678abd159a2a1c6dd81f70c3612dc77789210e2e316489a8bad00ca2df42878783061a0b7471e86bb28fd096600782430cd60a4c34082570ff6107412c8ab1148227445418aaf155a186c8528a6d008a0e3c17b8a9720ee114c44d890f1a221d0c1f3851b037236ec3de89211252316462f88651c86524c6354453808a12dc4e88a0d1482518c778930715661c5c44688f50dda2d5c88184c885ef1fec00794e91559096620e800f04860a4c34082570ff609643828c670b6a231483a8b0e84b3090c33582930d02095c12c82f7123e2b6a17bc25705261a04121841d04b21fec85284b7105634441f3890f0e86146c3a087ed084634e449089251252229c62f88cd19ba2dac4328821010a26ac5228a9f151601141c4816f037247c426484530a8a0bdc17d9088948b12dc30d8c81137a2a044e68045071e06e46da81130222025c63249bd862e22924d5ca7514d226f4535490f896e31ec38b873b21623bba415c2930d02096402747bd896e4b6469c441d801e090c149868104ae1fec55e94e90f790a5e10f94e084b31feca74423786f20ddc616900e801f1fec14b8237001e15e412182930d02095c2da8c6704b10a5e00782970af21fec48784390fda1c5c3514237852e1fec20e800f052e15e412182930d02095c415890f046d25ae3e68f771759243e33582570ff61864858943b0dda1cec85a86b6846f12dc7268237153e0c5c558482b852e15e4462400f852e15e412182930d02095c007882b0f7a23163fd933f29b60ea433582930d020c8c7ab8e7f061a2eb428787830e821d0cac682ba90571fec20ed0cb07460cac21c8379034a5402007c29304ae2b0430d866b157e29143408a8513aa28442bc824314de0e3c20e8883153207dc96580c913562474462800e883b0a4c121868104ae1fec64487bc852f0a5c565841d14de06e44b5861101aa24d46768aaa883b03fc149866b052e2afc56582571582186c5228681150a275450882430ea610741d78883153207dc4d5829b275a123424a882b0a9a183449c8937122e338c8c28d7290570e0c4878911168e20ac17d8049048e223c5f78c5f230a522a20ecac10c362a144ea8aab1bb626c44da8ce31a66228c75b968b063e0c7480c4297848619ac20e80d5052e2b9424897e6852f2c8c20e8a5101aa0a4c3408b55052d32262da8c66852f15e454a8a7f199e186c1ce88f7129a316414b4b23883a294406a8b2316ab15e46e6891317ca337c6ed985e94a30354121825715de5bf4bf3441d8af2090c149868104ae10745548aef152a0be40fb861b13551076149857904861a0412b8e4513c228745288a9f1516619c25b8921124a5f9c14d93ad19c22fbc62f8cdd085610b40618e07249a2d5458d42598af234e44908c5f046e2a7c5588a75062e0e1412c42379a7224945b58cdd1242316425b84930c363dac64084c7173e08dc20e42438cd6090c3f84c83957e157455e4a4d95b6157456748c39512157454348c194e2157453942438ff653a43fd90a5090e19ac149868104ae158c2b2856715b62afc54489dd153a29cc5268aaf070626f402281b91182230c4498cdd18a2090a635cc650221090e0888243238a31960778bea98c7158c5724a059a722a1244dcaa915de2aec8328a948f7b2b0454c8aab20ca2a12382cacf155a2a1c8328a9a8cd71fec784804a890f1fec44d8d1085271fec3d783a30ff60a4caac441d95060c5c54042938ff61eb43d7838118ca0a4c62b8c6b0f9e0f9ca6d93bd02c21bb436082571e1216c4243841d2dfa5bd4bda8429085a2a5c5208a0d13a22a0c53692b111be24e44d887d7132243fc399866a892310a4557448798ca1fec63587af05263c241c087050dda1b0412b848715b62bbc56085631eae0c34631877f0e2e42c477844879e1242c42438a89152a124454244879e12536c2438aa9153a2a64248cf570ac60c34631940d0efd121e78487cf07ce4ef40fb84871a2e2c62243caaf155619143598942883b1f6c1c089b1135e26dc42f88b91042467480a841d222e2ac220ec8910f7a22fc4a392a920ee07c40fc81f71b220c5c1e0841d020228142488487214131fe54695c7150902ee05d807498f71fb40d387ea8e8700442e78743170d31ae3fd87ad0f5e0a4c3828f7d074616d2631cfe916e503ee55d8317155100f607d803c8903120456c4c53874e0d72149c7fb0f961f340c082932b2a019a149c7fb030201942f8850f0f0e020c7b3841884af1fec33d86fd05261ebc3e587cd03020ae403385130a1e3d1c12b878685271bf433d87fb0f960a4c7f34975860225d2621ca8d0d962a2a61bc2e5046130b600b82309853189c46881cd0ce925564aa8a70983f51349cc8baa980f2bf46ed8ab487d7109421383eb2a3d11ce193847297ff3b74b8987848b931f3c2e487cc97f334f46ed4b71805a2aa234fcb710d3d) (ReplayFast.packedGroup 6 0x41c256804a820f1bcc01686eb020e2bec5818e9b15fd041e37586c11a46041a256c62d0ada12b47fe8606820f00b40838af8811f00b437986eb0ae6007404786c1137d023e2f28b02803b1bac2b986f70c5a023c57c804b0ada12b48fa91390039023e01686f30ae645ec047883b00962c043908a02907700b42b6864f0b62041e5638e691601023e0838573011d041e37986eb0ae61bdc3609497005a20ec55d8b031552370c08389a2907700b441d896513552706581883bae422b2441d8ea093572aec7348aaa92cb1c843eb89af1366303c7838dc31b362a62303c60700e917963cd898b17ca4782256c56d09da127c25645738ae6179402545738dd61b04356857315f21edc4ce8be5005a30e458045738d5a15cc4b28ebb005a1b04baf8c690fb525968bd814d084625941f38c8492cb1ab4360932c8bcb45ec0a686f70bc91ab637986eb15f628cc57f45e58ada525c2f184ed0aeb247c65f4573a2f6053437b86f527ae26ac50486ad12ca17942b9857500e925968bd814d0dea4f5c504832521023f7c4b28010935718b4509977e92cb0c94b178cbe92ab16648b49496923f0cc45b6488382fe3df42f480d905622592247c79306f6078408c417b82f62b4c562804b15be12dc7e5892117de381c24784851c8a2ba467189b11272233467080ff123e2bf44419407151e2b4c56f84b71f9624845f78e07091e12146718939124a2dac6708a59144a27a43068b810a8223342ae92810b7e30a404c880d17d6241441e86770e5e1362441c7f51105247e2ae92810b7e44144438ddb01320b4a327c0dd0bd6167a1e1c56f0be23df437d971905062c1c277417b8b620e8c3d983c302f6193c55180df0646240c2d0856f003a082c0a586868c9f193c1e1817b0b62429457e8ac50ffe498456f85631b765f9cae08ce30852400c4d88ab51c62412c2b780748c9f4294562802d0fea2b7c4aa8afa878716c41d187b3158a0f0c32d8f0115be193c57d8903123d255667389239f8636ea481c0df2d95193e2d883a30f660f0c7808adf0c9e196c32b90a5158a1fd46dd8ce31362301c19594c30f2d0f0e2d883a30f6642945628ae90d0e240c30d87f50c0a2bf455183c315be226c3e2800c8787158cbf387bd0786108c10f8a1b1569240e2d883a30f661a1c5628afb120600b456f8605123f36ec78c8aa292072ba42418ac515fa240cb02806f1b79240e2d883a30f661a1c48f8afd15f6240c71889229207400c9fa80d31205248e8c48ab4923f2bf457d83a315d2186c56285590f2a15c42b6856f0b22129400e814b096e018c7f88daf04562a8c2118d350786389407c95f115e20564504490f8b8216fc0b2846316752316455841116a23df43e548ab8f9e17cc7ed4845882e402a095c379025604a442280dd0375226e2d880e30bd2488406e980c911b16c43d8488395a62b7c57d8a59144a27a4315cbef0c563772415cc950685202e47688f3112e201c0298b990ad647c23eec7b301c600b487a87b08ef3012c4a7802d14fe2b2c3d987b101c62c0c57b856d064625dc3ff81b9152a19ec3b8838f008a2bbc0068c3b1c2e16823bbc0df21dd182e2708e051de9141601681b9152a0e3c0718b0315ee427c025856d06460e7461d885d29c60114668811289c300b484f90b10096038c27085b107c22bdc5818505074e0c8c61d89510c16578a282c04b05e200b427083e10b6229fc4e191d089c30e8417886810f650f8601694e301c6427c8f682f10d0242c4025872b0e6a1cdc1f091090a0a362453b43e1805a538c25b87370e6a1cac071909f23da42c40258233129e0f8497184e10cea182e10f88ab183d13865b58d3313663e0c2704505896e08cc1f08fcf252a13844d8894719c64edc2d680ef212d13864f28a5514421f6ca86894719c64edc2d68191212d0f864d1899d19c634cc5f285ad0cea1f6c07584a9043e340a199ce6d15850bc601680e32c0a2704c0d8561136234cc1788e6915d10bc60378ef4845b29dc5688c3d1541038e071804a82970e9c58640e3801e00b42b685e901c6052c93093370b625c8c266822d0fa21b044e0806f303626bc4da895d1d6e4e14786422d829649842d885e90ada038c99b97231dee1e9400787c50412199c1168e472d6e0d44270879700ea078460f422d8bd215b4b9190990fba3ddc9759854841305f415e83590831052e0718ef70bd25604ab892210b621e943d48029009a08b4250814b0f8a4a1c0b9841905e20af415c82090f2609a408c414b8bd255c424f856d0fa2194c60b8797029647d43bb422d81c617a4ab8856d001e48c48f48e370bb9038e071802d001e202a071c0e3001e08b4574802d15fa606c03789b11a663bd4562422d8ada0ccc02c80750c5e38c2071c22d0bd215b4007802d105616c43bc93370a0a4264b0d92eb0c164e8419980e325f61f7403083e100b20a42199c5e9002e0cca3eec0e325f65eaa3bcc82b0b621f742f4800f090655c40a6877924ae31ba415c5e9045a15b42cd92212ae242641d18e3105de1eca3eec22d0bd215b40168aa90fba166c9109571029a42643bc8aef103e388c54a481f801e207a3eec02d0b6229fc56581b90a961f747fb480b95e22bdc561906100de1fee92e880a8ef3128460b94c0866715b4016815506662d84975961b0c164e8414a474d887a)))) (q (q (ReplayFast.packedGroup 6 0x108c223840906ee0dfc0b6839b01d604345364755956a08cc5588dc720722ae43fa8ab7283a264c7838ff885cf1f5455a8ab10c3627445208a0d0e461c941738ab7283a26544cb8eb71042284450a83fd14ce1d643aa96ef1071285655a87230e4a0b9c558861b152e28345208ab50faa2adca0e8997104228444ca8eb7131a303c1c889d1115a28546f686d70db21d54204816b0c2528561918a0d14821f54a0e8997104228441f389951d6e07a41ad839b1427389c5364a1187220c04ab0845d03162352173c71915661c5c1198ab10fea2ae445689a30d52251c54b8c3f17ae0e740f487911b420b9c6754a0b8af215742bf89d11482003c55c8aab2852617c2ae892119c6303c46689391f061eec3db85c10c220aac04c81872a9926fe24c8fbb0a9901a62ae85c10b7e24c409e806909b125f6a5b820b02b125d6063897c8fb31e7c4c68c0f2af63012009d305002620b4b9387330fb1252eb3b97a2921f1b641fd81f9254d1ca6394966684031e243c6820089173e34322864303e2122a475c0750b45050e01e8143017523a6261857c919705643cb48738c361ef2074c0e90afd20eeb3891308fcf008c48740b3805a02ca3c2d28d25a91d6e30d8b0a8def003c5bf43bd87060ef2184c1a106111b8e194978a8d5b0bc403846a58c461b8a32cc14f26ad193e03c96928ae70c9c2b943c38ada193a197c32f0785052e193814a8caf0c8c5c94571865623aa197d24300f105662b7832e81b30cb40ac407581b201d20a4c14900e9050e0a18074829f053c03a40d381a601d2068c0d100e905560aa8074817302e403a40b1816201d2197c57100e902b6056807482b30cbc03a40b5816a01d204ac09500e9006600c8158802f005c0ac40fd802e03f2117caad069a08ba303c38f2639179625c8b068bb325fc578458994f229a48618a6c8a230814026825e89833ab46cd44b987661ab21e3c07f00f6173c3c243b38d821bac379917b02c2023c083805d0d1a0b8c51e82e307661edc86443b385c6432417187f11346245c2bf80230afa269c75b899d116e338c31c860d03b237fc54c8abf0b4e469c8698d8d137e170487082d285c705ec4ed405d81163b2c04583c70c5a38c433f8107011e1bcc37586c113b647d43cb832f00ea127c33181e905c6158c1d98dff15922a645378aab070a01721d9c939126e338c60788e92e2d0b8e5718abf14e60ecc0dc82e288372b7c57283c99cd22afa1e3c08b0cfe18b42b8856f168201d2094c7d71bb659e2045c6eb0de6022c17b8129011e041c360862d0ffe42941e383c913b60cac71890110ae201d482589af0bca26ca1e3c04f13565e9a17bc1290de6022c37586c105ee5c8428884b912dd0bde09481070dd61b0417b8aa322fe2a0443987b685ef04a437586c105ee2b4c98d8a8685ef1bac09486c105ee1edc4ce8be518720dc60bd8a7885ef1b04375808f025203245058adf26362a220c1d12314dd057e05e93808253022c56586f30dd62bf43608b58811704a40458107011e1bcc37586c10c5a057c2da817b05ee1f5443b87b7134626944d4891719c63c1c4108a052f0225d418083831c0e0ffc73884830f4a43f2094c6f3011e022c08386eb0d82060c0bd83a302520bde8648ad6825305ec804812915122a744a58abe846b3e546c741298f6e268c6718a1720a202f407581288307022c37586f3011e041c36089db0792114c17b8b1f07fe268c4d389a9122e3adc41093611a9237fc537415f9db247d2096c1b914f9022e083808f22f61bcc37586c10c5a04b42d8815f0f2a15c42b7858900ea022c0c187a50f5608d43f587ed274a03f489d852f087253d20c1c075020e023c37a86f30dd61b04316866308a607a40eb83c68117276c04583c882bf04b408386f70c5a38c43cb91f9065e01d424f90fd0f4a057c3a286a5098228ea0afc3710fda13a4aa1412da2f618b4096879723f23ffc1978b2e825b1bac3798107011e45ec360862d0f2a15c42b78075025a195c2c685910f660e8c4ed83c90116057c21c904882bf106c0c185d90882057a2ecc7950fe60dfca7a852f229d04b6804917b0bb203741d1812c8bb315bc2b887950dea1bac2ab8107011e45ec37986c10c5a20ec32c856f008215c403a87950792276c045823501fa1f0489d8607084610e4be687e70f620da40f3826b0eb61ee44d1899d19c6232ca6485d9140736ec55747e7887215643f38539099a5f343dc89a319c626fe50389659a722afa303c7ed0f4e41ba11ac07b08821fb43f987a7046d022e0b087170e8e1d14afb8235030a2594be684530eb63e5c3038f990116152c2a48543004a28444174965828a27f241dc0750dd6041c04786f50de61b0431687ad0cc6114c0f481d503ae0f241e387170e8e1d143f2823506fe560cbe686070eb72a8c54e8a8114d61bc454c46078f72268c4d288bf1e0e2c64c2043c78d7e13bc29787f32a12108c1e343c995f62b8c5498ac90de229f21e3c3c7126e2504607882111d20f221e3c3c7146e01743ad45e5981e3c1c58f89751501176654c94c91555041e19181068ae7082c0f344ad9ffa404403a41078c5a041c3cb8a5f0dee1bd41ce8efb27a6358c08b8119016a285403a8c0908fa12b421f85d917fd12b614782350e8a1afa083c3230de61bac1ce8efb25e9023e37b8573011e) (q (ReplayFast.packedGroup 6 0x2cbe362910e8d3f0d9c34f4b2394e603245664b2184d60f8a3a6c7410e9a1fba58cc5b101460e8c85287b30ff242c43409009097e2c6459091d11cda2aa2590c0a3163e268c6998b212b9e2bba590cb1f134634cc7098c7f15292c665608a851c262a6252ac563281d294622e82f30f05028e0518b2e8f93100c60a40a38f921ed443780a312561e6c4c58be5289e1ed43e4886f13162f949b690b113262dac585898d181e2d849828b588f931ed4016883f014624ac8588cd716c22e4a338c67505ae19c2351c39b25bd0f86a0287ba814712dc85887b507c22c8c1ce80a3107e158c7e589d1124206e47978b1916aa138625f86052011028e3da83e116460e7419184b72162335c016804b129e21bc58c89c71442295457386e11cda485c39b84e11476310c79980a3008a36d21f0c6a3096e42c43da87c90d962c84437833307c22942590c4b70f6a00b4528ca4d107d1f26351900714a23d6a351c7b518862c845cc803704421a8c58c87c921621ed40dc89d1107e00b459d4a51a162401c3da87f916751f2602283ff096e42c466b8b61200e1b043da86cb0dc207dc52a92890f92223c47b8951048e132466182f30a761c5c3c187f914b221ba351cc431732088c01b87b516420ffc8588cd7200e1a8c36581f714aa2eb485287f910de485c5288bdf917e338cbed8342975b310c8588b5500961fc47a74b99896e42c433a8d5912a12e4e3cd8b7f931a262c4ca8c0f19be3adc3dd82ab119a158c2d48f310c223d4446885c10312028441683b72a952db61f392e496c31b7c3688ae6949b158c78c85a68d470e8c5b08b550f6a012c41f8a4d21622b9cc368b2f12421a8c46686910b7d2d8680390b10f6a22343fc8b3b165d2d665ac8ae70dc2425a5acc6d30d9642225aacad10d962b3a597cac30d962b02590cb2107022cbc5768a9307220e0c4958aa720122b2425f8b419c8a2b5a597cb210702310c5978391070624ac59190b120122b0425f804b159e293479d8d38967721bc84f8e6c965f310c59083810d960e441c1892b164640245618e4515a212fe06f85b1097e43ba590cb2118860e3c58c4b23a08e2a7a590ca93071e29f258cca770d9629d2587cb0f033a005a587d74f033a0062412c60d0c2213fc67a44cb813a4452023c4930f1208f46a281f703f207c48928825105a13fc2c284cb0192011a586c79b18223f3a585c73517b529062978bde943f0e7419183771756068c9f54a0b834603f24d5d01700e90d2e2d88d6a85cf0b9c55a8aab0696287a173c34b00962abc556800f15720b9c33d8a411a961fe455d8a0b12262fbc48b8be5126e268c3ed89ab0c212906555834b00962abc0078ab912465f3a4d5c4470f750ed606c879686970d2c55a8aab135612dc0168aaf21a23f2a1a5caab05ce003c55c8a410b6229b40dc89d106960ed2520c00f15720b9c33d8aab1c661ecc55d83a314da0d2e0dc89d1155e15b41a549c7910e26c46718d330b5a271c6254a1591ae4f446b183c38c5e01d21a5c611126e24d46078be519ce5c0c5e28a9685cf2ac450a834b05ce2aac7438ab514821fd41e18ab9262629b2520ce87156a2aac0168aaf0c36238c53685631b763bc49ce892112521c5c5598c0f104222b43f68ab9084622ac34283e71fea2a5a173c34b142a0b9c3fc90a5069600b45578aab14da28360dc89d198f236ea173ca83069600b45578a15156a2aac34382e70f5a16c43788a6c8d0b22ac34293ba8f93186c62c93b71c86316462f91d321ae4a2c59d40a399c634cc2d385ad1902028c632434b9466003c55c8abb142a2ac430d89d1148228341a585b114da2aac02684b71cda485c39b8a5119c634cc2d385ad095e320405180eb01de087c5f58bab15062a5c34083a10f9129464d192e3147726c4a2d923c869728cc0078a51157628cc0078ab915625bac1a58aaf0ac628ec1ce8323155610bebf38f1110e50d2e1198a33142a2aec0078ab90ada0d2c4a7839d0646328c2178237ac363dd411b434b95625bac11989d11482283454b90772f9a384c1c186df14b222fc9dc8e7d069529664d189b11f9e3264a27936d169129465418a45874225da51dc23315722ac45208a0d152e41dcbe697cf1c260e0c41589a3133a1b7c3c6831b063222fc9dc88b70fce0d2a519cabb156a2ac492d8aaa8beb157461c89b1122e17d42be42578926157412b857c942b2ac40258aaf155a2aac249855d0afa244c501ccdf30bd0f0e1d58a030d020f0c5568a118b621eca1e1cab114060f0c5578a1115762d545554a118d023ea2501c3ab156a280c50887f5111a3e8c5558aad1d7e2ac2501cab91406268c50a4a038786280a50ad7cf0f6e5f043b982110d8218b433f866094232aec1e18aaf001e04a44d88ce3113736ec55543c3875600b402585b112ee00362d883c301c6226c2f4926124425fd45928209001a3e2c918476d929e012a00ec79901c600742f4856d0eda036465f4a0399c6280c555420183e2080494843b5876a2aea4b9c4930db20bfc6f889711b1d1d56194836085cf2ac455a823306020b9c3aa8a9714222ae481c97e11f3225cc1f38947189230fca0e81e91b422ada508ca9706462ad418082330faa27445208a0d0f6a1fd455b941d072223ec4c98995132e087c1118f0718a22084c20876122821b642a183051422) (ReplayFast.packedGroup 6 0x188418e8e50960b2b2c5808e6515f904962cf85a1024a12924efcbef1b4a37c24acc4f90b7d23fe3c9831516cd2386c1687ca91ab20c440684630b7d051e03c818102fa051c27680ba82d705ac0b68112912b034c2d0488f99222aea3bcc01b0c6a31ba294c2bd02fa019a282c21f160913767ca910e871318b47c586f31312197c59e86bc810326d475b89b119c6245c7038c27274e434c8c28081211d0b2e02782e6825717cc7be841106560a148088c651c2a0f8c5838635015a1682074c91f0f2d03260648aa9025629fc56581b901d22744572839d009615b42948bc5101e1de433d870d01561c541098655078658f2074c0c915522c4454a8aef025629fc1c781b91596011425b89d115ca0e74191856d01d22e8c77a8bd70a0903a642d88f50226131c05e84832ae5032654a8acb025629fc022838905962b6443b80c9037203a2165c12b14fe2b2c26e880f001e2c0c44780a30595223e26e880f001e04ac53f8acb111e23fc36082cb96062a541c48335008a299451881b907fe2c7c4d189a71352217c75b8821234254d44c882cb009e2352447c4dd101e003c5818af7152a04ac53f83891596011453289f51462223c44a8893181e314475b88e103720ffc58f8c8f1f9e4684a9a89910da21b4c07782cb169123fe26e8a95025629fc56589df12b223fc407867b15ee011425b8cc50992131c38b853b09061e047a382f30075277e26e880f001e2c0c54a812b14fe0e2419a8acb008a29945188865104206e41ff89df2a6a2644165804f238a23524efc8f5174613744108865101e003c5818af7066a2a54565812b14fe01145328a31198a5444027872d11a9137626e862d066a2b2c4ef88f519be36ecb288fef15c9277e0958a7f15962a544ef8a95159604ac53f8045096e2e2c79044dd95962a540958a7f15de07dc26e8ca7160513760078afd19aa137444a4ca7952a2bbc0fb812b14fe2b2c53289f514624e4a4efc9df15f923561ff8c8f1fea03bc46a4c9f964a52f2588cb111595326eadd8afc962327bc4898cdf0e07012c381412b82562c4456c4771801e2c0c3a98ad914ca27d4518804b15ca36ec315892082570e8c80485b1214a312c25f8c9b001e19ec3b88b031632594419590110256541407c86352f7631aa64dd009097e312c8528acb152a2bf440787ff0a960c043da8687097212dc00e862d15ca36ec8c989250e2e337435c84c51312120c6b64bff81be2ffa64accb715f932467648aa8991f06e41c78110990b034c2cf4c6b9c620cac8088159051a31bc5838c6a98f3067c00b4c6f8d721af429884ee98d73fc46324c6995c62a2436a8d9498cb0f7421b8435002130f61ce8c3a98130e9c7fd480fad062bdc31180e304ee2b2c6318ef08f5b03bc0768b1c8eef17441bf46f1a422387449042358d8a08d226eceb71dd112a603a835c869b1fd43d64277987a203c38c84dd005a2b7453b834d185a09dc3fa87af0eee1bc425444dd987a203c1a68277185a1fd43d685b109b90d3661e871904ee30241a68c4b874628421a6c34d1585302661e871914ee30247748ac2981330f438c8937181e45cc61e880f0e3224e46718937181e339c79f8325005a2b74828839d0872428a49ed44f177a503a3ded26f20a1180662c8bef0c02191a13bc06f04ed1dde6218ac484ef30241de87f504ee05ec85284dd98860d368ad834c84ef1c5c1de87f518f624f407184dd1ede42c413b8777043e2fc462187190f7a2b725f8cac50f7a2b7a3bbc3231a6a287c9d580fd0c6e3b7213bc03f0e2e2cd421c82e701c63cfc18b877715e22b7cad9856304ed1dde0718c430e322b74bfe89d089bb0ef438b8b3508720b9c21180e309ba3cfc3bb8371158a2b7c6dd92f312511dde6218719151a2b743788a7689bb1fd41ce8c670b6a1a1c326897d1db900fe01f8ae6846b08d474744bf875212fa1decc2d187a310c625867f20121c64546930114ee0ef45508bf10b620ea426e8776989730f43569605188630b438c8add12461eda621c71915851ef62b187bc987b01bc57e8371158a00b45068ade985b2bec38c8af49813203c57e440b8ada00b48fc8c2d0656288c6df85e9292e055457d828507c6302420590ac985b00b457e837117722ad2615c56d23f200b491884a52df2019480d961b2fed288e1958dbf0ada38c48fc8a2302aa15c42f192eb002255dc7954c1f817a307a610ca2d15952e565ca84d8983f0f9c4934c11891a191a5b1cb632102177c2f1852f00212d8e0a98b629813274c1b84c07a13206525ffc63b042630842d0835d093e0ca231dc35f0c760d8a47cc0cf000623e20e8c1d11871249e19189268c771e4c31d8328975b2eb45aecf7d082a2d725d6c97d175a305c07084170b46197424f8754975b2ffc5d68c2b078718c41e14bff92fa168c5d6c4a12d6d2d762f98f7d182e084c5ae83610f260ca45ccc49f0cc92d767be82130be6305c2cc8b9892771c241928b5d1efa17a43e1821312760d845ccc6651d9e0f0a5aec32512fa234c60b870701c25a645ae879696c34214828453d8a7a1832307c0650e0e183a5acd051114e265482b474395be0dc49658aa2877b1d4c54683bd07060ffc3dd89a910423ecc0c589a51e0e06dc546830115861d0c6c787230e4a1b6c36e909696ab05c458748b58e4a22d259dc0b91b91))) (q (ReplayFast.packedGroup 6 0xd7201ac62f0dea138c48d4033806628642b18037006a00e40388a290b5e248449288cd16d6320433a8677143a1864311871714420ecc40f4829810a1edc3dd85bf0b820aac27d81672765207ea9886b680e3207c019c035007200cc7c38a288067012c019807119c624e46258e27140101c601a80390b5900ce01b8035007200cc50e9435190100ce0388a29006e00e433d8a25006623d45d18cdf0cea1e2492440718f3201c440fca190ac62cc492446cb88c623bc47384990d961362407c39d0f2a221408c414f94922b320a2c43d07ba0a141ef81451f5e053c319819d005a2c94407881f1efa1e5c3cd898d119a15641ef812f1052170456648299f5e1e5c3cd898d17de15641ef812f0afe02f4414835d06fe0e6474948298ea21e6c4c68bef0afe23349408b231539207e0a2980c901f10f41ef83dd0ee23ebc0a78633028a2c9435b87cd0fea1cec14287d115f23df49928ad48ee30a34142814f028a138c033475580fa31923a8c37f06f20e7c749470395be003c570460b921213622edc8ad158102167a889391e6602122cecb5d0b46128424f92870ea9154e36192ba8a8f0f0c2d144818292019a1f9cb7d297d0eae70d820302b10db680484be85c30c946d0944d03aa08c403f82e518c902ae1ce80ab19450ab624f8b4882ff3e2c17086f30cbe246c283967b1efa5ada064cfcb15bd01563dd87b708061b7c41a401d855a0db44078afd01920074577867f00ba18b432f8acb09064bdc781401d855a0db4407801d019208cc31c861b02fe2b2c1d580550ada498491885dd0bc65fd480d814d171e327c0aa43ab896e2bf42a58a3114ca2b94631859d1b763bbc0d881b9124a1c94391882882ff0db40bf8afc855b0db457e801d019208cc56c804b15ca0eac240912d15de2b2c17c854b1b9a347c4b982ac875729fc1d5801d29e203221d5c36d019219fc3a8893918410db600780c9003a0db41d5897686db032453f836d13862aa21b6c0c90d02007465142618cfe285200ec36d159616c453f80c90372098455483a113862bf4407859d00aa288c55d801d16061ffc13c8f6f15dd0076064836d0b6229fc1308aa91386203c56581b90b3a01545118abb003a2bbc30d83e915fa0e140dc84b713ea299464a89391282251c45f8f3319c634cc92e882116860fcc9458547095e1c8c281883a84c30db42d88a7f03722b2c130800f0aa616765728dbb1d8632522a9c36d04c2003c40786850f4a035402a856d0aa6405c191901100ea249c98a87c5185509861b685b114fe06e456589d115ca0154130880f0ffe15b41918d4b23f236fc3cb807505de4c52130c36d159616c453f81b916062744572856d00aa03241d3804d0d020c8c13085b90b3a288c6df879700ea314c98a95f927e916765658aef01920e9c3058af686db176c1b6859d1271176e2da859d134638bc40f80c88b3b2b2c671870286db2b2c2ce836d14fd167607f877119350db65548ad901920c8c0258ae5090228b4007836d07ce5a444d189171b9a2da49e88aee86db032455483a706da015c57744b189623202158c025102a20c4158886d101a23442b4813e88cb2b4c36a8ace87eb28a44f68b1c85630aa4a9482b0871712dc4e343418b622912158c63d24e5066e232916480ab00b406483a100aa1a040259497189629fc02689c30b3a2aa202ac02d15fa0154577804b0bd205fe58186d526122b2a047d01100e90156016819b00aa03245fb817f101e18b4047865f0b26012a0bfc02d01920e841308aa902fe03fc5658a110ee109861d08a15009505fe53f89c3019101561c5817f005a2c040cd8b0300aa2c141a08261292e083c33385992db62aa460a83e707ea0ac455d4261805a2c0c3cf898d181e098444787bb04225f8a130cc0f005a2c0c19587bb07ce09821c5c02d00aa05fc5818b010f3a26346078b050f760f9c1c5886f06560986130921f0bb654b421b8c9090df2d6c581438b805a05fc581805516020d043ce898d181e1eec1f3819b292e0ac4b28832307150ac60cd8341292e00b40bf8b0300aa0cac1c582b115510d060bf802d16022c0c02a8eba856335e4580417f833621bc5a98ecf0bde00b40bf83410426083c15882bd0f2618bcb28895582aa0f8a0cdc02d00e2066c064438b84262554333434196a621bc8cf419b8cfe01c20bfc86f182e199a02ac02d00aa2aa40bf838103362c047fd804b0b620e1453f419b805a0154baf417f81922a541c58b0080ab0e04016817f23960d0410880c9152a2c041ca807116c629fc02a834f03350d06ab1836300aa0d020bfc02d02fe2c040648c090b2a012a0bfc17f005a1e64655820b042608440338a950a2e144c1ca807114fe2d9c32f4cab82fe0e040168cab06b61e4c1a0808f182e1c3457b967d160532ae0168055068218bc31880d119430e4c53f4b6387023d2a437c86f0bd256aa437cf0116a600b465082e101922a545548b0107161e7c4c68bef005a17a456c848310ee15f2327c0790c9e44dc2f14261805a012c5828cab15522c0c60787b70d8221bc5b1863104c12d8e0258071005a1ff403c8cbb0c5e05545b19059205132ee6638d3b0f0e343c6984cab805a2c0c0258d571601329e19e981899233f7c8c04bc58a8618325c5c1b501da20ea5b3c62f01a12d264be8b5d20d52cf60708c169623) (q (ReplayFast.packedGroup 6 0x2afc08a8ae30faa03144ee87f10ffe12dc69c97e705362ddca158ce308562b743698a3a8fd715d4566811515c61fc4673899d17ca30cc9b68b908aeb2afc33f811515c63b2c53983a108f22a741ff90df084612446d7832b02b232fc1c58adc87933fdc55f41158f320f2438140c5818a00743cc811515c61c0c55f8575214a1fc4772457594e63dbc08a8ae3157e1e64381841ba6022a2208ac115018a106a1eac0b50ae9045633d907d1a9629cc4e98a9c818b1fbc0078ae307aa1d341f78a4114e606e433d87af0702045456e89dd1ede359c5448a9d2366217446e8937157e341c4c885030aee468406282fb107220b46368545261d1d361738cd30e9a1faa520d1530fdd0f5608a8add1ede2a2452082e708721fb429b89b915be02ccab48ae31ba60f54a268a9c937310e43f685371c7a26e40d281a11df129063f7800f0cf6359c571907d153a46cc7148a728fdf3dbc5448adf0602045413b87ee822b18b41d98f6f1512110c08a87170e762b7c18087ef98162afa221d0cb1962110a08ac7ed14821ada080c3e91512045408044439dda1fac22187ee9adf3cd469c469f87761a7a6b4cfb51671356e03f807b0b9d356676c901685b707340e782da9a9f589c41e486f919a24820dad1f1242a06d2121c27304e2090a221c4430e8a10fa196c32d10dd352691a8c1c9a8f0f9417282949a8701d408b93ea8eff1fe45c3877f0a5654aa69ec325051a232a5ffc5b107522ffa69dc00f2b65335e66b84d89a6324044164443a03a110a373c83512ce1b9a693ca4512dd09f6361827c9a4b420464f4d2199862b12676ca5516d131ee37b87f5001e33b47398c7a9a3b10941214d198be23df43e39594898313044434d1782b2168a0dec1bd02b134563179505091d22ee03288ba9a1f080cb6d4d0386461a8a021c439008631ca67ac0750b3d2ffe06f8bff23960562679d6e3215d33c624f891e99db173c00896d70fdd1626173842924021622670c5a50b423df4767815899b71e541d54cd791ce25da3bec0df074a084431d45518f0e3f9c3be8550995712846554a158cfa11e61cc8a14887f10fc23c4cd58456603a668c62d12361992104c2090cc9333e99a8aa8999706c441740f1907203c44034cc58f2a0e4c1c88a7507562a2a660c6350d79193e0aa864e997718bc31880d0993f0cac64f801099571bfc333414793ea1cac4f2410f9956051c2b6810f09da18cc8f49497050a5a1c16093329957051c00d815300f60cac64fc43705292f9e5f38d0486af028c3db414782a6051c8de891f086e4af20a8cb0111f62bba0a3c151123e15b40d381a52b46051c8f441518ada247c03e8151034e568c8f484f100c6054c1f2865903ba3f7c2b681532ae2168c0d281a7193e0d5c1be4c9f8ada054cab8859b0b4606940d38bd502420df264dcaff1b2e2baa0a3c15307be4af427289fd028e019a02cc0590aea19624aac62f0c6225520c6c37b06f2087c0c64c958e4a46c2648c28d2dc9081e06c8207041a0e6ca82811898db1b4c368882c8dbb51b4416460b919a303c74787b70f7617042df86dd0db6059c234852300a6182a631c81110d90d961fe83649857158c54e4c218f6a186c5fb469fa1ce19fc34f4c17900e20b25fbcae9001e2bb25f5c83910592e3e54e890b9b762a62258c61b1dc502165428a8f12162a2202ac08500a900ce019808509610ac6019808505610fd604283f4971702149d94b69810a2e2a4efc0850066277a46ac033010a2352023c033010a011a040c03301011eb601980850f5920960198085104922d601980851169202e01980851015090e04280330485122e0428033091528ee04280331475252e042803312951f9e01980850fcd2966042803314b118ae01980850c55004e019808500250fae01983ea8eb302143ac4a4f80660214527499b810a266a5b3c033010a4be2054c085006602a25b1c0852ed10f5e01983d6860b00cc18245d38066174a098c08502612d4e0198db288cf00cc04284669077021441d4b4780664242595c085223120be0198085105d2c8e0199564963b02140198e6291030214019888096370214019982a95fb00cc042912e835f00cc0d74a6580660214b934a53806602148504733806602143994785810a1e12204c085081129260428033165529160198085210528c6019911c945b0214019930683eb00cc04281f493c700cc04289e293af021401989d69453021491d4a25810a31b2510c03322f128760199124943300cc0429160941702140199162913b00cc44e48138066204a004c033001120460198810901300cc4044a01810a00cc87149c38066021484a480d80662032403c033100d25de0198085163520f60198085107920e60428033107120ce0198085106501b6019808500d920560428814906b021441a4053810a014a418c085106125ce0428b46905b021441649498066423a40bc08517d5201601988048e2b19ec38687148de30214019829b0fb6221c9b6944f102e24244b98ce124221bc4490848d129125ce04280330c3612ec69384d9140e16fc37088a9134e5c9a190c033064123d64a38bd888c32bac2308af2911f291c28487788f071e0ca99830c90df0dec5058376903f2eaca26844101f919de20792bf0b9101c635f852f14a500de1948036807353fc033403781a2) (ReplayFast.packedGroup 6 0x26e63bf80c51606266453e8aa724062ae42b1897b2e2e338c4d8888715ea18b425c8c6a93332504625897b8efe5af456b8ac91606012c98b97e7053603144908ce3085210b42158249119a24e44bb85c110d244149ad49418efe19ec494c9c115f5142e9e88118857f00b41918bd7057e36841af886502fa10e45e68c1d04622c3c4fe42bf97ae1e4467b888b289a1f9435f86b90a160afa445c1d5046121963c88323005a36841af817d2bf2222c20f93d30e8a0acc59686bc90bb10e4b9a477f90ba3a1c4328ac9005a00ac2b1885d2e2e24945b58e3d0efe1c5c39d97d690cb2b24016802b0ac621743fc86810cf62a4c57697170c36573443989291dde087c4328717170e26e41739065154e0e745d580eb115629f44468b4091570114647485d95922bec0168eff005520d657f8af315f2188c38c8b8890470c9c9f646a98f261aa2407c173161d0ece31683b30cc1202e18d8e508fdf0f9c1f7892705ce10e46398b5518391d36417845c8197030c0658c168e23012c2b68f688e071aec0aa84eb0ae20042354c62f02aa5ce2078c79b132a3adc4c98f490592076424b80f111d9163e6f78d9b150915d667080bd0f22163c33287d103d20f9c6e842818be6315a0aec5f11efa17a4a5f815d050114162f88f7d0bd20a0c3bc441b873e54141bd42f7906a22ca160c85710790ade00c80ac84cf1c643808d9322821d7c4058a42829f099415b826682031004a298e00811700ac3cd8ae080570bdc571810115ba0b0456f808b15b600ac54480c504ee3bcc54e87f50d0e352a080c2c115be00ac06282f715c61fd4045814f0d0a231454e82e702024294539414f858200ac06282f715c61fd4045814f153a53cc5eb8ed9101d053e04580c505ee2b8c3fa82c100560cd420d87f1029d106e343907c85ef0b0456f808b15b61b543db89a71d6e389c539802b1512022c56d82c115be1aa454e832305822b7c0458adb0daa0bdc3db89a3128e00ac54486a9153a0ea461f81e9122e0d7c05e899885ef00ac544808b15b60b0456f86a9153a0db40158a8901162b6c1608adf0d522a7418082f70daa29cc20d87170a0a363c55f450586021b544b8897b181e208441187b924720b9c1f38423064a5cd41ee9011095a01d4142828b1ad1106e180951b1bde3e64173897b07ce0c9441090112472108c1ef83dd1f5e02b41428b3885ef0b0456f808b15b61b540158a8915ba09dc17b8a9d2a3637bc1738971064a30f217bc2c104ee2b7c0458adb0f6a00ac63442c180562a240458adb001e2b8c17b8a9d058200ac54482f7153a022c56d800f15c603143fc873b0fda106c21c82e688370e0c8c742f7801e2b8c17b82e708362ff4539441b85ee0b9c0159009157e003c571808b15b612fc56684932f910bde062828f8ff20ebc4dc874c846b0c941ae835b19ee2c243aa950302e2005c00c80d0818b00ac11a82e7009e0314566802b051e0db4539428f803a1e64147870315c608d4173802b15120e3c8ef42c1907e384a11ac799051e1c0c11a801d00562a2454e838301162b6c0fb8ae313ba2afc70986e10dbe0ffc5ef8a58846b00743cc828f0e062b8c04580c5159a00ac1608add046a2f5a160c08b2c2a2b6a11ac55902b2412c5de8964826f307c3dd41158fb64db4216883880570314566823511c629cc55f82c115be045454e808b15b6496c00e8adf1dd2250441089391a66022c56d8ef5026e1c5c13b8ae3166a22ac211802a85833d6c11ac115153a03145668235001e1a045718ce7134e3adc6c48e2714e508d656f823515c61fd4147c01d01162b6c92d8abe846b2b7c0458adb0daa045454e8b1f1346303c4a38d3316862afc56f808b15b6277430d90c1276e3bd40d881b712e622d208ac235018a2b3455f83a701162b6c08a800f0d021fe45718a11003a29cc0dc84b72312184474b82e712720f9c69989270a0a320208acadf157e08d40458adb24b600743fa811515c508d60628acd157e022c56d8f6715be186c09b8ae30d0a2b7413b86c3164d04de0458adb15be045636a9308818b022c56d8e45157d022e55f8115153a04dc04583a704c1022e062808b003a1fe456f8115153a04dc5ff841b14e504de08a8a9d018a022c00e87f915be1fd409b8a89046a4c045394235818a022c00e87f915be1fd408a8a9d026e2a241808ae3046a2b7431683a905ee0b04b3d8665099e082c74985750d722f341e3828e8aeb1f94a2642c1818a022c00e87f50ff2045454e813715be2a241808ae3046a2b7417b862d2eaa1adc3f287450576004209bc67f074e084460487eb009a047c705956306c60ca41368663058212740838710822b0314045801d0fea2b8c3fc8adf19ce269c75b8dff157d022e08a87ef15be19ec625808a822b0454571857501161fbc56f867b026e1f6c4d88ce30fe2259209bc42309220e8c625832b159a0de40759053124204dc3188d148fdf04543ea80c50ea61ffa045c7ef011629ca088c98923c5022e08a81110aea1f5402782e70116216e56e86230e5639b455f408b8c5a022c6354111818a04543ea87ff0cf606e42ba8a89071e2a244ee839d0646358c08c8abf01d6011425b8111145a216a3f7ca73018a04543ea87ff159a2b8c6458a9d0cf63b5a3f5c2110cfe0e9c132826905be42a46d045758fd62a741088575159a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e41f1410b909a20f200fc10b0af216d400f410b821606ac09b802d0fde0ffc54c4137835603fc085802d005615742bc81370f763a5c4d189a5133a245c6718a17116e15f482985d7234e16fc27c8463031203cc098885511de1b2c1648498826f06ac4ea80ff021600b4015855d0af205ec09b828f15820b9c30d8c0d1242484425d87bb1346267450b88a3116e2c448d3831723e22c8c62d41ab821615e40d581f305b604dc766986c85b73a546ff41f3821600b4015855d0af207cc0bd8dff127224dc48b8d33142e303c61387b70c160aac614848483e70a3c16d41ab821600b4015855d1b9a244c48b88b713461704456817b051e0b9c3dd83b71a3504de1d1817b0ff2454200fc01f021604dc016802b0f6a0f9c0d581f32f9a5844639812f250222dc171899d115907ce01687ee83570f9c085802d005615740f989370356244c45b85c1025e31cc16dc3ef05cd07ce1f3802d0056303c46687b70b7e170436084cd025e31ccbe697c11946368432d8cd083570f9c16d8dff07fe377405e89271531007e09b810b005a00ac2ae85790f76268c4ce89a7122e338c45b8eb70b820b6c6ff801f03e6394405282e115320e7450b8e97017a389c0d5957f14dd0b8631c8319184e381c86981d9168d0afe9088c271b1a18320f9c10b005a00ac2ae87bb133a22dc2df846f134e3adc2e089a3122e15e450b86231d2e15f40ec809902d22f3c169401f826e042c3da87bb134e3adc16d89a319c6245c00f81f32e3e42c4191839d1946319c1e390531bba0afc07580bd2db6093c69a42db9c4e0dc20f9c10b005a00ac2ae87bb133a394400f81f284af294c19041f38aba1eec4ce88b70b8202942df89a71d6e268c48b89a51d2e309c2bf857d178a07640b1818708c6059c417884910ce240441c880702ca136438f842505b5007e085802d0056157409b87bb133a269c75b89a319c6245c19a825721c2394417383150872007c0f94257a422309c306861b1b1907ce1bc80eb03d71eec4d18ce320a1007e1d183a1003d04de085828f02161fe463397cd05ce00b40158e872116114c09b401f821600b4015857904ae042c016802b0aba15e438281eb003e247436a88212c22039a0f5c10b005a00ac2ae857917421c1209bc13722aa3a5a09bc3170aba339c1ff8cff271a268c4ce882b14d229bc0618917116e07cc0f594290fce15f2085c10b0ea600741f8802b026e0e7417083350f7a1f6c3eb936d289e1c5c2ed89370c2244ac223883d0f7621340b345db8aba303c4668f2f0f6e0d5c2df8619283d0b861ce855d0cf6510419a918905ce1f6c9b6944f08460b841f387bb134e059c75b8849225620e2170c32b00ae0b820b3c55d134626744d38917116e3adc2bf85c11c4e441404c80cc826f00741f8802b231215740858167026e46241738753139a14944d789b51d6e1dfa292c32b0fb61f5c211871722125cd43758f210c5a32fc35c8b1301720a2c05a8ef882cf0fc40158525139a2a7c4609305244a4b8c4b9801d0bb6059c46bc73508f123064d189171b9a2a62292c01d07e200ac8c485248bb700740b387d68a4b157409bcce707fe26747cd8be5116e4db4a2785bf0b8214944bb886902ca4e32085c579009600ac3f888c10bb6042c4d78137181e233419587bb16da1702085c10b003a1f5c8bf8ce70af2012c4d189170e421d0a460c01d0af2042c21187db009626c448b8743251a1c0e4da8eb71bfe020454c4137935e303c2bc804b0fe2042c1739663009e18b433f93e682170e7400e8579009600ac38181370fb630e42118ac513d205ec1b88a8f2b6651344e88249129a0114516821f021607a462a41378af2012c4d889af142e303c09b47038af2012c3f8801d073a0cd42ed867f0e06235a2edc579009600ac00e87b50ac2176c722833882cb02640b2813c8bb726c44d789b5122e303c75b82eb1bfe176a27dc2771d460d5a0b3c9af181e0d5c34687bb0f6e0aac4da8eb7119a15742df85c109f6059c4608ac113c237fc5c548c1803a26c448b8dcd13aa1e123dec9b1135e26d448b8eb7175e1dfe30881b90c551c0e30c862d1b3e606c69793e8890b15745f78c0f119a50a42be87bb090a05b441889311019095e5518a6b15322a6c12b8a9e837f29bc5388a751182346a0bbc177037d1b8e4ad8e510d361a7418e84d509a209c460b45af935e23344d889170afe05942e04479a89e4db44bb40c59592031456b84791c8a2bb22aac22b192104b6096861085df373456b42659fba0a14381421b943e1b8a062c4790efe2c0cae680c5009a0bbc53e89f1037210bc54986810436087c2aa91af12ad086e1d0832d029e099410d8bab289a108c5bc442f837228b463b434198c220e4b5442ef8efe24a2062c0c50efe0d02062c3a30b5e10bc19580c50ada38c462585b10efe2c0cae682ef138e2bd480891f9112910be3bf95ea818b0e8c3bf80c508f22bb45818563085e2b222d7c77f074611e44a7832301be240c06289ff03aa2eaca2680eb0846158ca4d89b119c657342d7447995921dfc581897b0f7a15b423c832b197e2bd48f687d288f357344bd877f133229f44a08b0305ce5bdc6ed8ca5136e03ac4108cb908f20e741918d6302311ef63bf80c512f626640968a7d159225044dc8479073a0c8c6b18a9302320e3c02280eb0f79) (ReplayFast.packedGroup 6 0x156438b8293176241cc2559329030a0c7c10f88170eae079a2afc28d1f5912461fb87f715be081456d861b00562b8431a81c113ba04fc1c38d05155e264c4c5899706625cd47d78b6b10421c5c14983e7190e06143cb8b3f144a156440543f7918a1a144e0420580e218d40158ae107ee0814557813f153a0c9c105849115c6157c2a989b915be017e02f866089231bcc248455f80562b84571855313721e7c3328993090633747818abe840b0fdc31a801b06625cd41468faf13fa1d1c14981732b0645ec3b884a10cca0814445837e87ef18d400d83f7155e5cd41468faf13fa05cc00b917b0ee24074447806509422cb42af87690e1210821fbcae507ee2b8c25c8b390923141410596b7094235b21fbc553058f00ac57083af0f3a262c5f284910fb50a261fb894a80e301c47d789fd034203b60b9801680e301c438b81c1155e2d2456f86090fc60a4c076828915c503b60158ae113ba154c3cf898d1326262c60791b316d6337c5148a9d09562d4c40385a901da0b1a5a4c73b0c052d0680b8b3885131a1459c40718c6a006c03881e303ae5cd455782890a5e1adc30187ed16821e5c59287c5298e2ce25a0c6c1155e00ac5708ae30aa63542144c635003601c40ee81e3051200440d2837e967304fc54e4b2da7ae1284332820b06b2345a57ec40f00562b841cc8e03080e07a437c807694b3034c03a83ac92cb2afc0158ae1095e27744b28f89096e32643c4856701d619d410f881706fa0e645444a57873630bca81938694830cac632880f901e0f924e0ca9d027e2aba4bdc56711a11dc6b408c6e89030a2c14287710022137c8bb848091f334c426b48978aa6285a43dc6df12e51d5e1018a8882d71e7c4ca8c5102d6305238ec1591832270231ec0bd0cca120c67c455380562b8429fc79b131a26546078eb70f76113c30844559932252a163c2bb14e50ac60158d2315c107f61ee83e508262c3a0c7c32b05d20bb42b883dd101e0dfa0b4c80f07b904fe520813f164e265475b8169089a424c30b4169964e26340fe813f084a109c0158ae118be35941c3831707d20d144cb882113263c1c45c8a4113ba11740b481b9031e2a2452b889d0ec23d1418b8a57070e0fa41a287190eae1c8c425889915fa23e20c7c45d02d218e44ee8233031e0aa414e875f078a296445a418f913a1d843b1875710d221ec0c741fd827e1094213802b15c20e1c18b83e9164e263462f83451aca265475b89931e0e22e452089dd15b644fc0f881f903fa05a4226889d0ec61d6436b863d112e23443619793013a0ac20fec9dd030f44144bd413f87d200ac5708387164e265c4108457062e263462f834502d22904861845526fe359445c89dd077e39840e2818701320b1c5d3813f10d621b443e8815106607f429f871d0aa5290656f83af14812c9e0158d0515c12c8e6f58acc94b302648e14a4180562b841c3879d0b5b2abc4c6898b23662f945718ddb15ca0f5e55787f700562b8451583d70fda1cec5bd8add14822a7468285ad096e2afa520c02b15c20aec33bce3f14e50f5e0158ae10fee28ac21f87e90a560f5c54e955f267e2b3433b8adb1ec2508a1ebc43f084600ac57087f7155e277418b838707d234149bd898d131626544cb8c5918be3adc4108d6526fe115417989290d821bf43768adb15ba0f5c8108a3b83b220b2515c9cb16e610fa2d6c98d18be00ac5708387062e0fa41a289971042140c4c58cdf117228ac8d385ad14761fb4211843f1fea0efc28d8273026128ee38b8c8c945700ac57087f7236e2b8a460c43906561d045bd85d10342230250bc02b0f3a2b82500c98b19be33947bc92ba93a71e7c4c58c330fb22faa0d9c3310365271e56b8d5715a914a684c852907c514c635e86b9203a14c46e94835814e20d24e0c15919e910ce03684328b6f26344668c0f0f6e16dc5bf48ff99e223fa4dcc6c122f6380407092dc9333186c64086711a9d25ee44e861492b71b7c30d8b7e92af1a046c449558e02099e26a8266929f1e2430c8c0f119a50824a6c4a1169125064518a00850353a448e8ab7005a2b841f382811efa0a6415c8941129a2bcc31189291eae00440c28563154a0c5c4f689bd114622a450091f11a3a16fa4a6c73b0fd925067be82b9050224c621f8929a3522dca48ed4b3295d10ee21e843b00221d043768b730a5e1aec1e587cc9183555ca0b837e8f0721a40b246778dfa1fb487d867d0f051726a6d802d0326103c1928dcf0b9239fc33b9657074a33da42ac7b70f764c14155850117151d5e3ab88b5031711540c5845c905732ecab147e78a962fe23bfc2111aaa380a38fc6310f26262410a895511751c1626885be8c17283c15089448bb7376c30585db0055182ec0d860b0d97012c58c85b107461f72305c7d70e560ffcbfe8e968bb700743eb83ff003e051c64c8003090b06dc74b400388f2212c67389a71d6e268c45f83ff090a000c18c83450b07389c067448599ce267445b87db085a4db41ff8479107a21a451885c102ca12121f8cc070b3e0fc42d04485a6ca11be18d813c87e3144c2fd817516c90996195810f0ada407c5948a23202228ac132949686430a347d78ff10ef10b8e5de8fca85c3203448242db8c362e8c66f88b7145a5a2cb92940f0b7e12ec66b41f38416472c9e480bd0b0506ae26c85be826f)) (q (ReplayFast.packedGroup 6 0xac5708639000a2a74074807715c6154c038818b0f3a263462c82b101be0cec1f383ef155e0c941b081e9042e2f6445d8da8867700ac57080e900ee2b8c2a98c1485630ac453942e180ea18cc76e42b180562b840c58d8b1511062e074807715c600ac5708005153a225c4c68c0f03162abc19287bb07ce19dc0e5c0df2c8d062e8e4889680e318e4074807700e220fc1588ae281d303a40ac40778c3600ac5708005153a01dc1c88393151229cc19d8b6f011501de0158ae10c722b940028a9d2abe2b7c3ce898d132a265c62c8c511d6e20841918edd03962abc1708399067629cc0dc807706b65b6c1f3818b1a02115a03bc02b15c218e40f481db041a191c03b8f7d09064044475433b9206037c0f4820d0c8e3df46d442e1864600ac57089dd15120b84539890301be0e6cbea42e183720b1e62290f107d6185a0e5c3232abe103c51f8c73039633dc9c393af028a0c220e5cafd131d062e05e80df1b5a29ca09fc1d9092d00be3e883e724f900161638ae300562b8409f8aaf070e2b94017868d0c4600140c58adf0f3a1c6436186c7131a264c56d895d16d63a345a2821f0396300c2ac82e0865f18bc5cc42e188720cac1bf91f50f2e07f4317974f04c74af414a8f7f03cf356cbce41cb827e2abc4ee831506320c6c21c837f03fa09ac350852308d2066e17084d6831704fc04e8aae800b1a340158ae1027e2abc1c389dd000a0c6c0868adf013b10e43fb89cb11821fb2002c62300562b8409f8aaf070e27740c58adf0f3a300c38c8263021a26344c985490a86001404e895d1e0e470438085d507fa23e20c5c02b15c252d4591410d8c461e7438c8263131a264c2a4854312ba2dac380869d1d1a2d1423484d703960b82017c13f155e2b9421c8ae500562b841638ae315ba00bc1c3879d132a3adc4c68c5913ba04341d5818b07f60ff419786f315b6186c3218645067623440cd85670c3619140f88643100e28ea0c5c02b15c204fc557828315be0e1c3ce89931e0e32544cb88211316337c4ee818b0f1a0c6418d85a70b5228940d8819108ad062e1d5802b15c20e1c3ce898d18be31648e083cf03ce2b340618b1b15b61bcc0c541e780562b8409f8aaf070e079c0e991e524fa483456d41d3918a1f0c0e943cf80562b8409f8aaf070e05848a68b25159a0f263e881d3995e0a147be410d95ca00ac570813f155e0b1c5718add05062b7c01783870f3a264c7838c95132e20844ee94bf09ea043438b82930eba1d7c0c28543105e10cc1b2410d80562b8409f8aaf2e6a104ca5f8b5107ce2b941418adf070e1e744c98f07192a265c41089951d6e31445b5898d18b21fb43e381d30c321e44316863315b6025432186450eb6120c1e48acd24fa168c19f80d314e606e47fa810d032210ca1e4d1051635074e0158ae1027e2abcb9a84f507ce2b7c1c3879d13263c1c64a898b19be2dac4c68c5f17de27745a686b704d60a2c1e784df09c6004404a81850f2e15640f38a010b4e2b3451284bb2bde0c6431382cf03a607bc41d402f858e00bc55f418b80562b8409f8aaf195e0e1c0c543ab827e2abc149832b02890cbe1f3802b15c204fc55787d1070e1e744c68bef195e0a147be8acd194e062e0c586b70c3237aa0c5c13f155e3ebc2408c72805f1b04571802b15c20e1c572879f132a3adc01783e71b9e37fc56f402f80562b841c3879f1326337456e8ae315ca00bc0c585450a023e92017c02b15c20e1c3cf89971042265475b8365036e108c0178cb715bd00be39d802e831700ac5708add15c604fc5578ae513ba0cbc0c58adf05071cec3fb843b0fd9062e1c3879f132e20844c98f070a960a0c0c586e6865f00ac5708add15c604fc5578ae5159a23143fb8e6515bd062e50782ff2f2e062c392872308650c9e18d880c858f3b1c44b42838926186c3cd8d7d131a07e40f889de83cf01c40ac41e38da23a72074c02b15c203a457185530f3e263460780710f220d5c3db87bb19ce1b041f38a9d1046082c2c8866481d300ac570807115ba03a45728de31316078a074c08b01d22b7c4c98b6b00e20f2456e415d8be60572074c08b2abe1fdc54e8d11123a16b2038c02b15c203a403881e38f3e34141418a9c81d318d400d80e916822aba038c9971042078c03881e7153a04fc21c8aae83cf079c197802b15c2078c03884232776557c56f82c714e631149cd8a8907ce080c10287d0858f1e540158ae107562a24ab083e70d450a0e3ca802b15c20e441c98a89075629ca102cb250f8a531a0f3cae30aa600ac57081e71e262aba0f3c1e3087201c20f1c02b15c231c403884230fb62b92038c20515b6078c571807103ce1fcc39d8adf0daa0ac20f3c02b15c2081456d81e315c6154c3ce898b17ca263460789dd15ca59dc64c87db20962c7455741e38116262c5f281e303ce2b9431a828315be1bb473786b8850730e457241e383ce0a340eb81e3155e2b940158ae1027e2a74163838107260d7c06f8a7283cf0c9c0f382831efa124454e820515b600ac570879b132e20844c58cdf13262dac03883f70fee2b7c30d81c1202e545c3f9855929ae1c5c3538bb1030a4ca43e883e705762cfc53990f11a9d0c9e0158ae107020e446d78a8883cf124454e855f155e081456d807100562b843cd898b19be264c5b583270c3618d44ee90170fe6) (q (ReplayFast.packedGroup 6 0xbac3818e071b9a17042468d7f15310d2e0d8842d08ad0b5e85880e30166003c3cc845f303626bc4ae89b31e0e0ad419580d50692124c09b83e7136e2084002827704d607741e5837707020e841d180e717ea2e3416b4137801e09dc071832b0fa21b0409b826b0d3a58ca09bc13707b90d2600d856f119611dc2cd834b0b450ad607180b3001e1e6422f82b5303626bc46686030bf20cac3e385f102ba232c31b847b08fe0d248408985193d0d2600282f3825e32ca15ac0e306560bcc7be85f302ba104446587cd0c6e0ad41f1875500310bce07180b3001e1e6422f981b214a001419580d50f9633bc3608f8f05e60b5a059c00f0fea02ca067c0cf06910b5e3cc845f001e16f457489e915462b141b88c21242e56cc0648bf10ac63bc4217892105ae4a4449e8d4e856f1e6422f800f0b7a09dc15b8ae9158a0dc457887d7037226c44da894719c63adc81086150986032215bc00f056e12743e894bf001e09dc3cc845f136226bc4d98d3312ba3c1cb19875d0a7642c4ae7869b24ae13342418518856f003c13b832b0f32117c2de80d51f1e12744d889af136634cc4ae8f072c660adcae7925709060bca15bc7c5001e3e3c13b832b0f32117c2d890b12b9e1a74769925704d610dc24183e30b4a31e415b449d8f32606c22f42f393663c1c13b875f05e626c469989470f32117c02684d7074242c424e95cf0c8a168c0f48ebd02b1135e4d98f070b1d12765ea8d6b092718dc465449185ce2ada235c3c301d1117e00e8b0088a313542688c1688771e7c012875303f207c40fb898b20ce265c410898b17ca263462f855d146215a42b588af1012204442783f715760fa4a058345037206dc06743f791ae1f5a1ebc3871ab90d9659586e506ca06dc4b3842d0856468403642f587ce52fc22e84f5036e20b213dccf7147d094e191837b28ce0462074c5a30b3a128432e96b680ef25cc9fd402b8e464e5a002c02b15c201dc54e80051aae2b8a045c6eb006718b435c86b725a655aa002c02b15c201dc54e838704a62abc0028b27131a264c4c58c5918be2dac5f2944f19324db44bb88990116186c074868d05ea23ec63a871715be1bb41e78033063207c4420949d04f50f3e31a8fc8806700140158ae100ee2a74593898b05ea27745f2944f26da022c30d83871ee2094c557832b01d232644bb899316d60f3c728831b00662afa1e7c9dd08d628844048acd202202521d5ca25063625ea17ac0e90d1a00ac570808b000a01dc54e8b2713162f94a27936d193220f442b89951d6e337c4c68c5f18b21ed44ee87d71d3619bc17a8d4f069f28b48d542f58c360e1c18c81f128c25274882823d046b140459540e990b60012045cadb00ee2a74593898b17ca094c557802b15c200143ed87d7110e3a6c211871715ba2b7c195904b0dda18b435c905509020f7ca5f85071fc219f4307407781d200ac570807715c6111400240778736094c5578077146a00ac570808b15120e44192840f129a0fda03bc08b0736094c557832500ee103c351823480ef022c544802b15c22b6ca0e898b17ca26346078c590736094c5578325066a0014571807701be512c4ff904b15b9022e002802b15c2022c57185530f3e264c4c58b6b17ca337ca2787db0846259203bc07715c5022e1a7821115b60e6c1298aaf064a103c1ae86a3017a2b34045898d17de0bd21a7c39b04a62abc1a789a31892225c6f48ae2869f094c5578325069e0d6a03bc0770f750d3e1298aaf07ce103c3dd8ae284a70014826808a821b0c8c94386570ed501c61cd8323250e195c357400580e22b8c44b898d181e306c557800501d329cc0158e3f15c100165728005153a01c45718897131a303c71d82b081a30f0c32a825280e3001454e807115b60eac55783cf250e034457280e90e0e0d3c0158ae1055a29cc0dc8393021a1e7a163c79116ba12842a342ad8c6232eca82823f8736142a086c02b15c2265c41089951d6e2b940028a9d00e22b6c1d58aaf079e03a40688631012a18b456e83e713ba0f5c56f8b4f021903460028a9d00e22b6c1d58aaf079e4a1c383834f07ce2b940158ae101a229cc1c981b9142e265c41084571dba108c4be83d715be0b1c5448211256a0e6448a869881a32b940028a9d00e22b6c1d58aaf079e03a49438707069e25341cd8edd1db202d4068850a81d34a1c383834f07ce00ac570862f093a19940f4821106aa2a241c8843b14e60ab43ce8993132e224c41080e915be0c04ab08f11047d10ee0158ae10c5e1c1c24e866504222a241c881e908be27740dc87a3132a265c6288eb710422afc2bb861711562f1c11085410f590d3e3c98329069e26b21e7c32315ca0f3c539802b15c2173454483910d460e6c1fbcacd07d739041ae43cf9dd62b7c16393d515110b1e0158ae107261e8c4cb8821132a3adc0dc802b15c2277416343ab800a2a740388adb15ca00ac5708325081e064c49d87f715be31cc158950314e61e6c9e8938713262a240f488930c0e087c021433b8f1218fc67c42b1864a0e6c21c865718e62c3c1bc423996ce325a0c5c1b10472115a074c7f70b920f5a038c07100562b84566879b131a2fbc3f88f610af901de07f802b15c22b344ee85530f3e1004201898d17de303c3db86df106221347b0857d2f8a1612024d1670c220124228824680e3) (ReplayFast.packedGroup 6 0x25747838821026e0f9c209814907ca108c3358ff5070643dc1b8414985ae000a09bd0b100060cac0ae800f0fa23e3c09b405d810603140078005003a0cac10f81e103ba08ac3cb855900ba05248258531135e26cc3608b51119a3c1c7d78a0906ea0da409785c7099a1afc38b818d2ece2fda0a4c0c5001e0074ad681d12b7101760418003065603140f087970c0607740ea815d0036003ca5d805d298617e402087c50e0e31942ab84f30a7102b6284900080bb000c195805d0c5a232c146853081071ed4002801d0006020c05687ff214a47dc0dc8611127224dc49a8ce3181e2f948288ce70fb603ac65490ac815b020c00180ad163200740518eb9135e24dc3eb909f127e587c00e40ad81061ed4001832b2022063c0a48c6b0c6a02b47f8821724621434301804105ba0f741ef828b2e9e433a16ec437086a0b7210bc0ad0006063c3da814918d618d43c8832b2022085c44a859b07e2143c2848437086a180c02082dc842f1ed40c780ad1fe2000c0a48c6b0c6a1e441959011010616c43018041009a0c3c2d19099180e15c41f1843700221ad43588216861f000c2d880650656404428785090b2a0c3c05d834d07421eac3d48786869b0cac08c83791eb61a04a1e83d90ede1aea187c029007a15c416ecb2903fb14e400840ad8006063c3da814918d618d43c8832b2022007400281fd200202b42d8804d05ba168c2fd8175030202ec1ef80eb0846268216ec0030656404406b975b00ce0464142830b0d0214a413440ad80064004195901107421eac3d48fe70aa20ae445d828507c602b42d141fd80060cac8088083094905263608fdd0f6e26745f280030656404400e904b0fb6232c0a484230d560f920c7c08300060e740fe818f0dde4f5c20341fd80060cac80887910c6a26ac5eb8c530c0601049eb81fd007a482459484df042f153c29c41fd865630741e680ba831f000c19588cb0f2e34f45838c3514823072041c7b500060cac0c7805d0c5a31ac465808304162dda0c7c7b50006063c3ff8f6f010b00743da87ff214a606c4da8eb71e1a0074c0d89b11a66292c4d98f07010a2cbcad9418f803a000c0fe8a15031e339c1ff899d1d2e2f94618844b0bb507f600e8005000619ec625832b03fa0e746b18159023203ac6a1802906ba10349eb870d0942168c287899f0fae1f6c38b84230f02352416e829483fb0074001867b1896114c0c78eb30bb5063e2928bbd171d046e49680048107000c195805d1a7a232c2988572802b063c3a7400380960ebc04180c5003e07f400e801500062a6a00ac2170096046c187801506560e7408b825327d60f544424003818a007c4ec80030009085e1d181fd01060314025811b061e007c00a8a87000a0cac08c80eb01f25414319879708fa11d41a68b29255e3c8435b8acf042e1b043778e1327a62a6a1a6c0c5003e00744c18ad283fb012c04180c5003e07f424989a283fb007c67387bb0fde2a6a08dc0150106031400f8a87023607f41478ad283fb007c56886c509ba3a3a08dc04b0106031400f801d0fe22b4444389b119c65e02041c083001e09dc08d80b3003a1f5ca1b8abc8237020c08d800f04ee03540258005016600743eb85f50e05046e02587f101aa003c569837119fe2a8a041c04b01060c3c08d800f009600140fe8423087210bc00e82e30e4256ca0fec00f002a0354025832b166a00740fe834d14360e8c39092e0869b0054025832b043e08c41458f930c321c845f841fd800a24b43eb80eb13620de41bf8ce30746087cc3681d125c1046e025830f0236020c007801506561c5c0c78231085e0dfc50d81fd07461ac42da8797069a02d480e93ea885f003c02587f1000a108c21c801d0fbe26c41718ce32b660e26c3685f52f01063e21a818e861f3b648fc42e385c61f6a08dc00f0106005434340f7960e2d441f1408381aa0054025832b17061a7c1c48cbf0c5a1bcc3d38e9306f602d423e84750589015e20890a92879005602b87b5010611ec025801511c2135c3d2842f003a03540078e2b07420cac2da80f706f2127425c862d2b42197a07bc7b50656046ca8c822b06ea3f64187943d097203da26bc057010611ec217804b003a035400783a106563fec24e80eb001e00144d0842306ee087c4c18c2117e112761d08d3506f2087c21187db1362245c671986d189e1d0a23dc7f511c202ca217c057009600740078ad30e4212743eb4057818a007c217804b00ae2b3c4ec800507420cac147801d08f648943dd92e3080625cc1fb849d9362124e671847f8fe25e0223dc9a3133a338c5f287db052f108c14b400387fe339c7cd8e97133a1cd40db8be50006112c3ed442f818a007c02b8acf15a61b543db89a319c61d941d0832b08720de4075804b011b41440024057818a012c00283a106561e6402b87bb1346338c046845f08720a5e8138378811b1f547b7832b018a007c02b867f0ffe3e6c38b808d28fd015e00f83e707fe015c54d40158656001400e800f01aa09dc00a8639303610bc568892d01d60a5c69a442f9362245c381874285ff12ec5a34015801e09dc002801d085e2b3c4ec8ad315a2005444384c129c21c6c92b89b1135e26cc17f8947119a2574783946112a910be00e801f018a003c13b80d5075e1e64002855d125a1f5c12089b1135e16bc48b8ce3119a)))) (q (q (ReplayFast.packedGroup 6 0x1e64a6f8991084610a41f383ef289a117c6d080c511160bb459a410f81463ae207bc4290fb626c467187b51b761582073c1d70d25039607083c30e29038e49b80d78c1a18442a584da81ab118c27c82d280bb37fc560403d8a2e039200ac563259a16a2001c32b00060054016856d003a00f48088a2323f232fc2f485e7292e09940aa82850ffe4af41f190a508460f9c9eb848721be42b201ec01500060cac07180d5073a0e8c02e8c07007a4af4a4b857a807b005407180c50656000c2b6879701ae03541d1839d00ba301c016803d003a00a41bf81e102aa11dc11885a105be0bb43d487ab217213ea02ec01501ae108c02e40d781aa0e7400a80e3018a0cac001856d0f2e00b400e80e70846035c61895ed133a339a073c62f0c62055414a8d5b0d51035e00a802d01c60314001832b0ada1e5c01e80d5073a18bc3188155003a043c211843506d630c400880bb133a4bac2cc80d70e1a1eec7a383e70e3d03560018015065615b43cb803d01aa18c4317848f0fba5d6c07387af01ee164c32740f7802a0cac001856d0f2e18c43178155007a038c01685a30bce17aca4b827f0ffe1c347a38b4b0e3d039e01680e3018a186400e867b077a606c19989b11f8234cc69040d5807a005407180c50656000c2b68797021e123c06a84231436078431b93eb18962c6435640d5802a017607180c5005a0074618899d06ad00f600a80e3018a00b400e800306560e8401e842300ba312c3d7804d0ffe30c44ce80d5292e19e41858cb504d234dc10780f71581035601e842300060e8400a805d005a0074195810f2412312c02680d51862250c2b687972436078407180c50a3618642de857925d605340aa83cd0c5e0d240518e0303d2039c32280f787162b9a073d4e315822b0c5f484e70c9103561ba8029029e529202ec67f0d021ab201ece2b0742005407180c50656000c2b687971b5e0de414a81550c5e0bc43658028802b0cac00a8439007a0e847158bc306f20174059c295161e020e030817311790176002805d018a005421c832b007a0e841bc80eb00062f0c808974f18e60f9c0f5405d802a0174001403d802a000c01e805d8fea2314059403d80ba00f400a8439065622ec041818101aa513460e8b0f1f61020e21c832b147e31cc0ba8b0f186e0dfa02ec03d002a0a3c21c80030656057445d805d01060354639830902ea005a06ac1810841020e00a84390656513402b8c1c80bb3ebc31a828d173500f600a8439065611ec02e803d10ba3ebc4fe828d052605ccac18c1d10ea0c8201ec003002a0cac02e901108f610e40ac88cb007a32fc5eb8c070b460f1c9fa82311fe2010a02ec0150872000c195805d1196020c0ac80d52e9e00a423b953c81ab098c1f24083802a000c19588cb02b211ec21c8c1d06f20e8c60383f10b461ea423b90cb0fda19645bd405d802a0a3c21c832b00ba0dfc3e081df1df205cc184801680bb005414784390656015c5e683a301fa55a40d2950880af077440781de807b05642d88c84802b017400a8083018a001400e8003065603dc462803d0f8e3df41428fd907c6108c09787db135e2334659403d8006020c062832b002a017407b90111196056401e980d0fa2035c32985a2807b000c0738083018a005402e832b01ee404402088c50f4a1ea42d8804d0c06056400e94bf00ae04640758029007a5d6c08d85710022168c38b84df0a1a14e202bc0d5001e38ac02b40f780060cac46580d5001e18dc15a834908265eaa073c05d01060314001832b002a232c0ac81370006039c1d087b10106031400a805d0656232c00e80f70be21f0c9fa812a81ef000c19590111c56232c30c81590b3e166c06b975b301a433c90d84230796087c3ed836f13621c5c4a940e78106031400a805d0006056406a800f003a0cac10c86871896114c0a4901101ee3df42cf80bd2132035cbad8571301a433c1f384230fb626c44da89b7117e3adc4108a3701ce38e486f8a688293000c19588cb02b204de31b8477056a166a07bc4110df60a141618cf30621017604180c5001e0cac001801502b232fc00e805d30360e847158ecb0cfe26c44da804d1a663adca8c91591e19017604180c500060cac00a88cb001e056465f85f904ee18bc38480d5000a00743018041303626c44d78d33119a304c10f8563026e1f1c2f885c109e6155c09785391a49005604180c501aa003c001832b02ba017407b8b750ab2052409b828d0bca005464e4137818a003c13b81372bd905261d08ecb065904de007801d303626c469989b7104226cc78395c1182604dc63f83a3224e0e0c180822306ee2b0c4ea876108460bf418241378b1e31fc360912706021f4453783e7132103de02e80030656020c062815d001e001400e813707420ddc196818d186a42940bd89b1135e34cc466814923f20a342ac8e8b01ed0526062800f003a000c13b82b704fa573a09bc05d0106031406a801d000a003c0c68137192606cc0c789af18b226cc783895d119a0704001857902922a045478a8b13921c845a18a8d0d86298c260826724ad06ce31a81b2826f26cc78389af12ba000c195815d01aa1f4409b86fb0c6a08740d9418f8656104c1e68b0f06fd0636825981a8293017404180c501aa052431a8a09192606ca0a4c083018a0354007801d0656606c4d789b3136e) (ReplayFast.packedGroup 6 0xc173801d1bb643742c44031a0ca29d2014c00302920b9a007c00f005200c40558957003a005400180c52f9a0b9c05689cd14d62a64667842903725f9c25b89af136a27443c68567194a303c45c8eb701de0fe414f83c121fe1b72056c00323160b9a055c031011f005400182ca806300a43fc80310b623d6c02dc015029d00c63fc80291c661a0400a90a5029d00a600780c5003e005454d800305ce003c06291b31242012c00f847e802b000c1738015001e0314014801f00962af460d892300090056014804b000a016c13b801502f6000c17387990062112451e87f1003e03143fa801d042e1f5c2148bf9130618e473489b1135e41842a48241122e25fc43c8e07063a0c7c17f40318052016c0018031011e031400f822e811f00c434386390052012c002805b04ee00540bd83a900060b9c3cc808f157a27545618c830c460c8c03884f51dde12ec055845f0fea1bdc5f18ba5084604641f380eb1282414c18e831f12422d1c4f540abb03a03ac4c140318cfe00c4047c0290096005451c817a8063016c00a817b0052012c002808f216209dc00182e7157a27545618c83006202ac63d851b148a24d44b78913170244142e940ab84320052047c277018a581400f9251157900a600a83a909c10056014805b00060b9c047801d002a003c3ba80c50b6a285405190f2802b016c0478003003a00a4b8189b119c609dc0558005015a36ec562856100620052056c029009a1faa055c3a700960984178408f80520e9c02d8cc9011e031406482612c0a3ae449b89711c4e56da047c05b0052332413b802d000a0e9c3fa8fa30f6216d4a7386c1002b42c4119833500060b9c2b18eef1a7612dc25d8a6f13aa2b0c56081b50ac6005418e831f10261b8c43f894312de19142ea81fa802b158c00a88a301de257c0e84085805a0012014c05b011e031404280291ace028c016800501920e740c7818d03aa36841f387bf1346251c4fb899d116e303449b800319d6038420f829903820b9c30888b10c1a158cbfe8dc109fa16fc2e0846314a500a602d808f018a021400e839d0646000cb8189af136234cc4db88212f72035c39580ad0096304c61d821f1c422eaca268a1f01ca02ac0148847124e1744a4195f909e2178206bc67b1876573a042c08f02361ffc00180c5003e016c117839d064602146a5823704b9023e07b87f501ae003c5d6808e81ef035c191839d001e352c343864d12fa1e5a06bc05b001e09dc644800f0fea060c00e408f80b609dc1ce90b10006007409489b11a6619cc10f8bab289a068c07e818e80b7023c086805b001e0324062405b873a000c047810d01ee035c02d87f5018a007c3b98a7115a63cdc98840f786460e74047810d0c5a5e3452f8253022e32fc9f580b481af012c002801d00060b9c07b8129136226d448b8eb701ae0baa07bca2f15a5032600f800305ce306c4d38eb71c4e29c2047c08f01ee043400786850fea000c00e81291362338c06489b51d6e035a064c3a704c2003c69d840b0191041e3909437025103de047810d001e0c8c07b897d197d03de1ce868717ae063c3d9858b065a0754675408f811e043400180f7020e04ac1ce8d6717ae063c0c681d510c904ae083811b805a00140928ac514de2a1406b92230235049677f89d103720dc2083c0c5005a00140018bc1199204aa07bc0c5011e000c173801d020e2f047b3856101ee0014734840a811f000c17380c5011e00748ed80031bb60b9a083c01d00060b9c08687111bb602b60628005003a000c17389b7104226c467185631b76281491f8a6e811f0e743fc81250296000c3d980ad0d0e08341018159011e16842cf92310a264a7cb47408f86a6023a056c02d0006041c316820b0cb6246c0ac80ad0b35052e3fc810d0f4a052c083862d0416084c32f84730959052e062800305ce1dcc1f789a71d2e3adc0dc80d706e10496062802d000a1fe4001810d024a1e941d9812b8ee6268c4d38ce31d6e035c3284125800604946d080e1005a000cafc8351083e40449e982b30ef201d2092c63b06be0d8c3ca8124821b000c1d4812b021a12fc50885b101be2ffc44687f52012096c0a5836302b20496afc8124821b04ac0f587f5075200b434f800f29e6000c0d3810d166a0aec14941a78fea110a086cd5b034e1fa4008852f021a019437c946a83d7000c173802d000a031400f8abd1246306a0f0c1b7199504ae00182e7003a083c0f5862d020e09b400e8bff00060b9c007817b02561c840f0412b80060b9c00e81eb17fe18b4083826d0096003c0bd812b000a04a44d788cd1362245c1d481f30b7e1334b1a80708257320c09588c283d708640f54217800a1fc410b4219803a1db4002800305ce18143f88217001e083a10bc01d000605ec09489b119c60e220f5c01d0752000c388821706da07ac5eb8d59164a1e4474981172e76513210bc00305ce083e8c480c483d7018406d88448307000c17387d7136a3adc5dc818283c32b4c55e85fd150d074634e82430d35063e19189ff1a8604620c6cbab103e086a0a7c02d000a053c0c684b7031e0dc4535800f149a03120c7c02d141a00120c6c00305ce2b1454c8a6f001e0fa40dc8e970189053e016800500060b9c77f8a8514de2a640a4c1b907d223948784137800625aa095c7210bf9046e180800305ce)) (q (ReplayFast.packedGroup 6 0xcac016843900ba017c02b8bcd070203240f28797005209ac0eb80eb00b200140ce8b0f02ea54bc03181712d32020ca8493ab1db204742d2848300fa000c6b040838006016438b87412c0a020c41a8afe810742c43ce898d12ba1a745468ae714ce2a82014c029010631ca014c4391b5e0e7c9d595090e2e0e04195802d019209ac02c83e7010e00a4047c0a31c01021e0018aff15e652ac5754083800610e46d7839f2756432ca84832b005a015c06481e503ae0674043952e80bf0a54076816880bb016421c832b005a0dfc02e822b052a017c1848b3b0106006202fc32b087201641bc839906fe08ac04782510d32017caab88c1020e173a047c7131fae4a3a02fc003065610e41bc839f07320e0402c83af2a121c5c3a08011030a023c05187b7134631243ce80a700bd023e0478aec80bf000c01680050faa2bfc5798aeb125629ec3dc94ab037226941f0896105a21a94219405d80060cac21c837907020dfc10f8059005a08c485881dd03be03941f283e70342542438b805d15e63e4464d405da162308a02cc439065602cc1bf805f03be28fc1728231000602cc195843906fe017c0ef8a3f05ca3f5c148806500c20abc02c826b06f20e0410f805d0732016c41a87170f3e038cbb6899280b30cac21c837f04621a6418387910c5e016400887412a12041e295878080bf0cac21c80b306fe017c0ee82e507a60a5202fc05f065610e41f380b306f20e041bf821f00ba016c38b80e38006038c5798af91d622b1a071c79f13262dac609405f865610e41f28173016601743868107065610e41bf805f04620bb4071405f865610e41f2837f005a18c40ea80e50342017a083c003025e0f9c195843906f20dfc0168399073e08ac08381590b760fc2083c02d000a1f5443b87bb133a22dc2e040b388720cac01680b3101e0f72059c0b308720cac01680ed01fb0ba407140f78c5e11d433240ed852a0a440308b0e8193560c07240b380ba0cac016843900ae2f341c081c101d602cc046c79f1316337c075802d011902ce001802d000a27b4579856320a2248467188cd1d7217042df86d30d2a23447c180a508a101f65ee879e80bb000c21c832b005a001457f807d00ba03940ee837f179a03f4075839b073e2d6202ec439065602cc1bf8d47019254246ad832b087202cc0648f392a1201f4008852b01da0f740b9805b0e1a0172076c0c92a1201f4008852b065610e40598f391fae0172059c439065600b405980c901c7356ca8440c988720cac07180c901da4d9c14a40ed805a2c3c03081731efe28fa071c07d08720cac01680e301cb0f7407683e481c7000c03e82e900221d0429b822881af000c401407d887200b403e807b01ae06940ce8a412a123d3464f80e703ca55a43b387690cc1035e21c832b06fe0324a8495570342505a064c003065610e41bc838106fe087c57f8af50e2e3092062c0f90ea102fe12796f2815b0cac00d843d1dba0aec23a866504223a4c5e683550085023e001871715fe0de41bf83812d9d020635c84810d6d0176001837906fe08c434c82510f02200a02dc0032f09012e0018b3315fd00c6145843506e500a6001950b15fd007e2be857f018e2d9a00ec0a509aa134412b4015800627b455b8af3027604d4228400f881e24ea006cb050007003c006801d02f6000c55e804b1dfe0012001c01f018a00340258005001e00740bd800305ce1fc402d8317002a1e648ad83e9275a00a422f87f5026e275436080310d3e2b0430d8a4f114224dc5af82c9170218345a1889c8063275400182e70dee2b0c2118623128100a68ad8ddb0bea020200ec00d00060b9c02580050fe2016c18b8799005200747248ddb1362267c45182410c362522014c00d00b600a46a6800305ce016c1f4800d009600143f88317001e00c456989d914e23ef456781b9070a05bc3c788a1114620845af8b6b12722cfc5a181868063003402d800305ce012c3f8831719fe06fa014c00305ce012c3f8802900ba33fc0188a6880bb00a400f80c50fea000c173804b0fe2005400791dd0d3e1bdc2118317083a08b44bf88dc80530054001800f23ba29c40148a8680b700540068a9b001e396a006c00f002a00345518a990a96016c00e917f0ff5016e007802d024a0012006c05b0466003c00a800305ce1e64006817b06e2596c56295b30372017422f802d000a276c0b785631b761fd46b78921124a3dbc2a08b6b15d230a44cc405d8852437a006c00305ce0c5c02d800f011e238c765805d003a1ffc00680051bb626c46718dbb2f6a12c4560405d80b6023c76588e30742005400182e70fea03148d9893704f20172047c00305ce016c056802d000a023c7b783170ac6035c53789d5158203241c2816f036a0fa405b861b0dae1b643ac80bf11a239344b9880712a212f4112897681af158c2a58dbb1ade229c0ab861b137903262b1831714de27545608385037205bc0da83e90c3626f492988a31c9a3adc0ec88df097a1d32056c00305ce00740078107240629ba047c00305ce1fd406291b301c5016e02d90a5011e00b400287f5018a003c0bd800305ce306c4ce88b7134a3c1c4d185631dfe47c42e089d5027204ec056831711461894313880d101222d44f39425106102b600a8a988157294c2e1405b802a000c055805b25a102ae00a814f001e) (q (ReplayFast.packedGroup 6 0x2a620f0c6b3131500862a58761004212d40f040218a965e5c78584c9098a48ac01041e18a96185487f81e081eb03d400842b18ac626342db86d11d7102b631680ac80030c64000427580ca09d2040c3cf010103a64be80e8845b18bc116406180c2482a157c5bd0bed005e2de8016803316f400c42ad8b7a3b6214fc5bd09dd056e2de815a852b16f430140058bc60012148c5df000905560aa8004851f179c00242838bd60012140c5ef000905360a6800482a7054c002427f8bd2001213ec5ed000909e6275800484ef13b4002426d89ca001203cc0790009099e2b6800484cb008c46a40a9862e02a2000c0011335021e043812a84c7192c24542618aba16ba12ec7f71251010e195804284b70e1c4874127824e046a074cb5d01d100b601682b084af13f44df42538aba1c12065c0230195094606c841a828703640a1424f90c21eb2121c02716cd09060128b62846f009c5a3422f8f3604aa116c329055908a6198855482ff18b40bf42218656319210ec3990b710576198815c84375d7c22f4219a9da04ea10bcbe10295083e2ee800483f717840024073870e2a6403983810f363e244c580eb17ca337c1be8d39084630ac3ed8b7080e7087c54c84b70f36264c4c58b6b00e507ce3cd84b71316337c64691ab0e6a1cdc16041eb954e0e1c09541e595f63a6c09540038006468a0efc00314b1077600182808397000c4e34151800605420dfc00313e506d600183f4834f000c90241a580060f6a0d1c0031255067600196fe814f000c053418f800637ea0c6c0032805060e001966a82f7000cb24416f80065a220b4c0032999059e00185b282af000c1d6414f80062a420a5c00313d9052600188008277000c579413780062be209ac0030ff904ae0018afe824b000c563411d800616ea08dc00315a9045e0018aa4821b000c53d410780061a2a07ec0030d05038e0018aea80fb000c344405f80062bfc56a801b08be27b434687530ab603b48c4849100be001404f840100fa13d4416829b022a26c44d78785122e303c42a8e06813f156c3dd8e97134626740dc81b1122e338c5f28c330afe16a48d3807fa6da04c203ec00313da029c20096a508461f6c43c89b1136a245c75b8e0703b21834261851f00ed017e001801b08be462424887530f7a0cac3ed84230fae1c5c825936d0ab627b414d83f70de22e444258aeb02ce18b437587bb01024df200dc68d00be01fc00d80570faa21dc01680050ea633ec043807d1f7a038c567408380ee3b9a03ecd571c7e18ac49b898d0c2218343cf844f0f76268c4ce8167122e22dc4248e070b7e24040ec84632251015e00184708037020c03f805f0e7601f431986b7099a015c00186330d6e13a4266801b005a001457f8aeb00ba023c30d8563125e22a4040846d1146269c18a8da680fb000c03e802d000a01fc04f8aff014e1eec4d18ce31b762b1a04fc79b1316337c03e802d000a01fc0438d57121501f6016800500be01fc041873b0ea60ca403e809f01fa072c1f38d53010d03f601680050e7601fc02f80830ea601f404f950b0ac638fc4e28a750c36038e3cd80e5019326345bf8eb8813f000c1948aff013e29ec06481b9079e3a5c03a83992a41027e00181cb158e0f9c7668dba80fb000c01680050af2027c57f8aeb1522000c2b1861b13da038c04a80d5079e248403e8ab681c7158c07296eb01da20b443380e309763f2c4908ce3181e233449c8c1b0b822e0409e40e3906223c42b181f5101a0884439849701c62f649418bb281db100c24240e58dbe3ae45038937239d038e0fa883100ee23c4306849711ea24e206ad0510ac602848ca88a51152170203dc4bb00f612aa04fc79b131a316465689951d6e262c66f899316d6224c466802d000a03545768a930c22158c7e58bb120a22e043068391036e16fc2e084bb013e13dc4eb40d58652354c1f380e301aa0f3c03a827b06c1038e19486a281ab38fc1d88a7d1e2629b2047c00315fe2adc02e870f1835020e04186c100fe023c064950b1a4603260018aff156e2ff453d408f800600b4002805f00fe1b0404180ff011e27b457f8aeb156e1edc1f7861b0ac63ae474b89a3133a228c588892103620c7c7e59051016703cc25d881110b1023e69180878f36158cb0e408381061b040168005010e348c03f95cc810f2cc47e540838006017c57580870c36020a043c02d0ac60012041c00300fe2bfc02f86c1005a41ec00287b7133a22dc2e080a500ba269c75b89a3128e2bac1d78fdd02c21a3406a864280ff1bb46e787f7287601fc37682830e7600b40c0841905720acc494947d0c663434a4c407f8dda1fdc141873b267e1f349dd92870fda1424a35407d919a1704607894f0f760edc468407b8ce21ce202fc73b0c5a1bac35b805f099a015e01680050f362634466805680bf18b439d86eb0d6e000c56384cd005a00142b18d3910de0176016800500af158c2df402980b210e4195802d005201ec02b837f0f820b941ee83e5167605cc00c4057805200b403f843901fa2902014c003065610e403e83df07ce0174016805f019207943cb802904d6015c02c808315fe2bac4958a91010e1ee438b89a32a12251c23097130e15020e195802d0872017402f8057179a01f41ef83e7070203240f28797005203ac02c8005011e2a4c5ee941c80fb) (ReplayFast.packedGroup 6 0x8ac196423baabe04dc042812501c6158c25b861b25b616ac11d89250a963f121b6c0e118ae05220b8c45f070209d4191892d1342108c2148491081e31041ae835b02e2220cc06800284eb0e0413a80df021a0e3c0a780df04ce09fc08e818f24620bc400297c70e92234a13ac26704fe117c09280e306460e041ae82750b46103c94392310a2a001410781a116f6356c9af82e686d7186c3918bda86cb2b0c3ea89e502921d4c1b242718cca07a46e84259826e04ec00a810d024a1c6412c40ab88521f8405589af04e2172a1b4c279041d050633e814086530ca4a6e807486bf1e4c31a863309510d5613686bc86a705341a9903d02a9067e0cf81fa86a709dc31986b686a3489458b93b6869b46e47e743498d6e09b40334333825604949848136866309b41074311a52a3f3c4a5430f900e1d62183c14d00090bfe0a487ce85db0e14086425780522ae2129d4bf07bd08fe0aa82908157157421487e1135e233412980aa83cf0e6c51a41dfa84e17020ebc0d903be5d6200ac13b0c46034422f8085002a068e2b188a5114e064e6dd812482cf1fdc4c381dd1dd502de3a9813b0c46034422f8085002a068c08d855d2296464405b89391c9a183425b84bd04ad02262518d09011105763188f5e81f318bc24f865e81a3049409d80030fa5023e33e8211198e0344333401785020c1a007c00f081e0d741ad95030609005600a810d0f1a389c49c8ce30b4e12dc09240158346038c09d814b0d82005408d8193010a005c09580290da61244047831f063a0fbc2428450802f0c540b380850872079c3cb8159298605740ea81d70fa20dfc1f2841301f2005a0f3c62f0c6254141bc837f073e08c417681e68327117c3c6813b218e04920b3c491062e045c038c94d00e101fe0148490802b03fc3c683150346038c360830f02560c4408b807f08be005448b8ce30afe15f42d480bd090603ac347823e802b021408b80ff0f1a04ec0a588df125e24e42e085bf17020294348869709aa134c0b38491002a0c741dc82a5141e06d440488711192088c1cb4167881e00b203fc0ff061e0c4408b81a302760d4c3ea812b01fe1e340718ce30b5202840b3819300fe18320b3c0a101d60d243ea812b0af203fc3c580e30d8212442148ddb073608b403f89b7220a20840b387530d92052417f41678256038c0a581370662273c15282ab02ce402466684588327338c2d3851f122e064c0a4857d11d21d4c8698256862304ac3c6813b02960c5c9d68491062224341998137013a117c1a4834d06a226c448b8ce30b4e147c474854c869b0c6c18b8491013a117c03f96ef069a338c1a9c9b106a3000c3eb434d86360c643c6814b0b4e02cc2d4407f8f1a24e449a8ce317ca30cca18807e869313fc280919b0c190cce36486c710590c4618b8491275a0c6c18c812b0f1a068c09d814b100e0c441fd82a50d9204dc199809d08bd0cce19088db066610b40d884588667214c079873321b6414a190cbe518660452188c31b0632052c190808506220cc427f8cd909110cc602989690dd10c863c684510b7e24bc48b8ce321a615f2188c33508be1c0c5e8430f8276052c3da80ed18da0c44248830f07fe027c014845e861f045c18884910f6a04ec014839b08be0c3c3eb873102290c463c583171a2501fe3c6807f0b510c3e3c6878b136226bc48b8c0f1e5e15fc3dd833d022d0c2e197807486131e345f987d6860f09f403343059612420407342ff862e045c3c6814b0f9a4a1c3e5827d1bb602ac4d742fd8342056a0d1c1a305d10bc6107970b00090bae89b8ed52fda0a42174c45f024a0b9e09d80031a5a221a16fc32b081e1a8a16bc1b703622faa0d1c63905ae068c36087f705be046c68881dd1ba90b7e7228124802b124418e80148157233417384d50b7d021e05186c1010a158c0438aed2abe28ac3fb8dd51b9e3d5c56781811c7e4b9c16f8a74810f028c85880ab05d2021c04242e9810a158caaf87f70b920ba44ec8ad1155a1b3c3cd9073131a0c7418f88cd0b7e47c422842e98d8237546e78a2b03024b9c3fb8f57010a158c16fc2df0f350b9e46688d125020c7452942df87360c8c4c6898b17de337c6ee85a9017a03acb65837b0246093444540ab8f36262c66f80851c7e36ec537403fa1620adc191808505ae0bac2b182f105d2264c4c5899501562dac66f8c511d6e0e041cc90511f96467401f86c30db21b5c16f82e714ee06447bd84bb16d100fe7e59051216200fc5738a7509561b2436384bd19d90ba616b87a31b960ba453a42f185ae0c8c1cd879b015742c4042898d1326262c5b58cdf20a203ac5da837b06f2087c21f84390a3602ac01f86728157337c7e59051119a158c36186d90dae234455980a109762c448f889f901550bae15b82d70646021457889e915d2158c36686cf0f360bac4c6899313160e6c4668b6b19be3f2c82884bb01d60dec1bc821f0872577455a8691162202aa175ca791c7e0b5a168ca7907de0b42174c21907261b0c53c42e7affa1b0c0dc8a7885cb1f1ca7742df8d8629dc6228a8c85bb18742b1879b131a262c83988cd19be2c4418f91f1095e114405542d7827604dc36180e285a30e4c60a413f916a23bc09f983927210b2e0dc8130859336ec04242c38c462224aba42c18c461cb45ed42b7822e021403982b59cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x74039879f1316337c4c68c5900de4ef43da807d02de168c24181bb0fa252fc27a82048377120c3608313022505be00e81c1017a0074039879f13162f9403e87db08461f5c4cb8821132a3adc66f898d119a317c62c806f277a1ed408e90990b36120c19583df07ce52fc27a8113216205bc323864303f20d941a286910f1a16fa03ec06f01ba315c0de94bf0376167c2d1811d2462077ca5e850d041e0f341e8815302aa356c5bd8209244e01f43c04209873e36ba0ddc01d0375081685880730f3e265c41089951d6e262c5f2899316d6263462c95cf0c8e317432182a923a2221c1b241bb8376070607f80730f3e262c5f28c5d289e07cca7141bb823a42640ef859a81bb05340ef85a30b36037408e406f80de003400e81c1001a01cc094406f8292003446281bb003a0524462806e8383049409b87e7092106ee092813701c6444c09d4179a0e22a5a0b7caa114ba2a62094c79d13162f9409441238a0e52fa037c16f00de606c62e89b11a660e1caf0408d9f9612dcbda407182fa05cc2d19231000900fe91893f50d7900f6133817d02e6077c2d1401d807e01c400e9287082a105c2f88209007a037c0bc832312060e6c046837906f61104a2381bb049a048a0bcc01d250e01c401e8415081e00fc191839b0f3e262c5f28cdf02f21a140a481c1052e1f6c0e3cdbb159505e601f8071003a4a1c2f88209007a1e7c4c58cdf17ca240c0f4839b09ea103c0bc81c70846158c82880eb06fa087cb81811310e62b2a0e3c98d1316265c62c8be510421f6c4fa8aef15762b2c57b82dd0c3a5a520bcc03d0736240c00e92870be2037c1048417081e099c2d1923103be083c0bc8fd31ab63dd4091837d049a40220e0c6f90be2099c136820f000a356c0d08b2926bd06b61cc837081d3071c120403d803a03a4aaf8085250e0f9c038803f0f46262c4cb8cdf104200f46dd8a6f158a43c4542403d873200f2074c01d250e17c427a840f07ce01c401f811d0e3a0704074879f04a21a344c58cdf17ca2634466821d040a08ec3eb81ad0a4e3f2a128c98b19be2f940e0821d040a5c0c11dcabb159610947e59051095e12cc127421d9316265c5f288211bae0812074c5f104ce03a411d859e840b29b46ed8a7e835b10b4215897711ce06b2074c26701d2167a0efc005226e0a420dfc5630fb6108c0ef41bd85fe315c3e841898fb60032074c26705e20bac2cd401d9a06007407481891efa1bec5ae81bd0be204742d093f524625a1c48d8daa831300740748f7d0df614140de82e0803b340c00e40fda1fe0b5c308401d81d22d747be829904fe00fc03887a3132a31448ce8eb71316337c4c688cd066a42c408986110ac64144bfe8189162a03542df85c109a200740b1881516224efa074c0e9010a03f48f287d10d821a14038803f0f46262c66f81bf031e08140f48945022506fe07e91e50fa21b04038803f01d21e8c4c68c591316337c04284832722044e6dd8ac081fb03a43e88d0300e200fcaaf8bad0f46265475b898b19be264c783804d0d820214089855902b203f410e8fcb1e1a281488795b282270c8c3cb8653031d03a63e880e90f9e340c1b6811281d32cf40744113823a09d2038c03f00e21a1408983e7081e1f1c10487c5024a06fc042955f03ab3bfc09b41bf8922117c21483230fb626c44db8ce310423764086890301be0e6c0df855902b216a40ea95c2837f1f6c4d8894701c6168c24192310a59044e038803f022604dc0928d03021a0c8c5d69011037e3df47689301029d06fe3e8980d206a03840df4113824a340c086955f0dda117c3e881b91efa3b44308814f127224d4022885f17ca044c6ed87db017a12442118df484134a1c207897d0e0e1284163815b8412168a038c0150276056c038812504a2207409b415b84b204940ad825184a2038a13ac1bf0b3e11d481a4251aabe0b9c22f423b84da0bc2106d01113560d820adc6fd16ba25f4b5b80e908d61f44031806506b2410a079c39314e900fe1c080f3007e0ec40ad803d865a17c4026811d031e1c7401e84a10456080c10e825f01fa1deca73403f82b617c419183811206037c681803f065a080c2d1849b2a0a02ec0bc8123049a094201fc0f305be00fcaaf81db82e20e448388a8282e30e4454a403f82b62534481832301be0e044ff81db0f2e056c4a683230702240c032944719ee03cc0f4806304ce0dec1bb80eb08462684006843f007e2c94583403f866a42c401f88631989056e079832307024a1c681835d06b60384033820d076103ce11d8323070205c407583731206340c15e80f3288e0dea079c37301be340c48182bd1efa105c94382df01fe08ec0b880eb06460e0419a8233065a080c1cb85a3118e126c4298095017603cc0c2815b010a09d21b9c323070204341c7814f2f960dcc943806701c20d721b9c381021a0e3c0a7832d2f963df41b9811d0b3d0dce086838f029e5f2c7be823b02e203ac191838106e6165c67e871c86e704341c7814f2f963df41c0832d031d0dc6191832d0f2d08ee038810d071e053c9e8821127aa0f0c0709041250d05c61c0812502e20214aaf81370476053cbe58f7d065a0dc406f85a30906158cc04437182e20c8c1c0823b029e0cb43cb8619010a04942b18371043e4e0a1b8c381009a0c8caaf950f01fa5462196c15919b6) (ReplayFast.packedGroup 6 0x3f8433e811082431e7c4c58cdf17ca048444381c6824336ec561411f86320c9a089c07d000200ac37e801d00e609fc13387d107ce52fc25085a3017a374413881e90c5e18c4655867d03ad01f603e801d00e61e8c4c58be5199d01f600e8073056a00740398267008247445508a990f465f0c4c9402b803a01cc000800d02920eec384802b085200740398c01031100ae5598f291569000600e8001010a0adc03e802b0296038c24883170c36044c3fb801b1a22005409d81dd0ac6375446888a31142315c4908937119e257c5af8161176604740e8872f12ee494c3a581d912e5044e01580e30c36007400082b700fa12441f48317010a052c09b856311a2229445188a112a225c445488cf16be47c408e8b43022610943388725044a060c25d914114a5044e30d856311a22544089411d82724bc2089c89d02261b5c3ac8973107222d425e8c868227186c45288a911a225c44a892530eb61d8c4ac882e81eb109492f408d84c625da015c07d003a000415b80850af201cc07a8ab1062e0fa4046801b15d21e748e0898d1326262c4cb8c5f11723c1c66f88211aca140c089811d054235d4154829d084a06e401583c51066213c931411d9aca02140e489e11f96469c4028a25084a430a089c5632119023600e8001056e03d403e8073010a15e404640f5803a01cc000879d131a316465680f50c36044a07ac01d00020adc03e807301ea006c3ce898d18b232b44ca8eb713262dac66e8f0718be2ad412d811c8123186c048411d8c36006c55a8aab01230084392809081eb0adc858879d131a317c5e580f502270adc1f4913f062e02142bc8c5f11a20f5c6b283450ad615a40f88a311022213c05d879d115e0fa44ca89971d6e2084281940b08ae10940c340f5a16202143ce898d217e2acc3ce898d18b21d2c4cb8821132a3adc4c58cdf13262dac783895d119a02142bc878d06320c6c07a87f71a220f9c7e59051220a0b0c22890b3075503d65598ab502f61b0c38c8d9b12a902462a5809106d603d205dc1b7099502363cf898d18be2f2c4ca8eb71316337c5588ae7220a158c18b8d6507d24fc431483450392469c40388490b0501f600094b5010a02a40468001296a1e542ac801d010a01cc3ce898b19be03f4089879d1316337c042905101d615e403e80d3017623ea07ec651010903d616b861681e307c411e40d38f3e262c66f85a70976265c41089951d6e263462c813f285e06c465e40bb843e23f2046c001296a021404680a983aa0492048c6d71b6d0236000808d00fa2b02046c01d000252d4039879d131a316415b8cad06561e5c30c879d132a3adc4c58cdf131a02142bc85631f964144882929111a256cc18d807d176612ec18780f080fb350404240718fb61f5c21187170791010613f88c502921bb43e881bb297d000600e800104ce010403e8aa908be086c07d8abb15de01c4006407d8ab201f40929075092101f6133806f80e61e7c4c58be519be02343ed40418002156400e80411552117c5658d3f1a0901060208001024a15648c181590fae412c001404180020564133801d00e61e7c4c58be520961f6c2118cdf20a203ac3eb87950ab20dfc10f811310e6538a01fc2d502a1000600e806f000200fc0208aa908be086c07d8abb15de01c668283e9131a10ec0484041807e000400e8041022e038c2488317085212c2020c06f00821bb401f8001003a01cc0bc879f131a262c4ca8c5f17ca337c75b8bcb0fae1f6cbda96fd05b243fcbed843b06860d1c1f3816d0fa23df4895945505322faa01fc001003a09fc01f80411552117c4fa821b01f62aec57b8aef1a0a0fa430e8c47131a265493e907318b2317c45c86291d6e120c2b38d650c8607c43669105015100fe13f800100de0074a1d86ed0fa20f9c7bb807108323d0c15982bd007e168c2cd80bd05e2047413b811f0242034c31a8b4d0ed209a4027907709222a5c0398dd0808301f4000801d00e65c1c3cf4001803a000413f804101762aa422f8acb03c2341205dcf7d04fe02ec092856306563f6421197e681773df4208801d00e630043eb87db0e2e108c0e9404180023df414c827f003a0104554845f13ea086c57b8aef1a0a18742b1933d131a265418c831b119a3adc65985bf0c22058c2284041808201f603e81248083000400e807318021f6c3eb82d90f3e265475b8f7d0532538c0a38c9901f90006037801d00021bb43e883e7297e104c0dd8041024a117c08b80e3017602f42d184831b76186c0d18921067e2fea05dc563003a045c0928dbb2fce186c14d887303462484216842b039a353c62f83831c7101060dd829500e61e7c4c58cdf038e01cc3cf898b17ca1f6c3eb84230e2e5cd40d4891f02ee167c2d1811d246214341b7828b07a6010405d853901e905deb9a80d302ed06a631984e30d6d05de08e8177213235ac93f859b035248c4286836f051601040fe41bb84da00140b7c35302a62ca2000c00101bb049422f807d85ce038a000c01d00e61e7c4c6898b132a316466f8eb700fa2aa44fa8af715de2b2c30e874b000243fc8288563267a12bc0509291101a4414418400180fa2bdc00e8aa900e61e7c4c68c5915de2b2c3a589f5132a3adc4c58cdf18be15e406e81bd07ce52fc27a816f017a167c08e80ff000212bc88291a7182d05bebed834480fb)) (q (ReplayFast.packedGroup 6 0x5c37e8cc727aa4f440a087910f8e0582015c0db014a007c01580730f3e46b44c5402b82421bf404a88d302e20a0413e8e190056019a0b3c0fb00e637aa06dc0db00e6379a06dc0db2e11058617582f081b70c8c090801f0dfa000404a88d3050209f40f38067001e0ec4109879f14ae262c21195e8814b000456c80a1a8fe39da00fc01f0002046c050845f01c6048405b87530aba04ec0a58003110e2eec68f8309136226bc4da8261014a245c4ae8eb720ba15f43528d93170218342468077039e09bc0da40a1803e117c09d8001023602843c690e88143007c22f800301c6069c09d8121000202dc08d806b829643a40358887053602844d889af122e338c4ae905d2422364c34d84bb039e066a00fc79b0002058456c8aef131a2fbc00f8dcd1595007e4ca8eb7131a00040b08ad915de2bdc4fa9105003e01cc55480d598b203543a58bef0c3a08040bd401f82c22bbc57b861d003e00fe4c6800115b22bbc1c0887705f2180200fc16115ee26340008ad915de265475b9105131618744fa887711a23844050803f1576007c58881b102f208e201fc00115b2499c25d8e110142262c66f85d7131a31645778d9d066a265475b9105132e20844c98b6b112627d409087b5075e00fc53f80db152a41e40b389d6807f03bc01f417b943a234418d82430b020cfcace40db864a103c1d296471dc20d6c06d827d300105e64cb8821131a31643678d75173900fe55d800115b2262c66f85d7131a2fbc09087b5066a005c01f8171072605e453f401f8c3a262c66f85d7131a23444c98b6b12ba2fbc62c831f063a05ec9a98671133204c483c801e82f712ec512880d04e61cbc4828d7a807f263462c8aef1b3a265c410898b19be264c5b58bef13ea00fc305934d081220b4161883882f30e941728ee082ef23342bf8165250105863cd898b17ca241c4c58be5000204843a990b102c237949b689951d6e337c4c68bef22da156c2eb913320ba058a0b3c4090315058ea2788d106820284165861482c33b6c56840d59b3a035200bd4db267e005a090c00d0242056e09b81499cd2049209fc27d066104860a48121027e056c38b836700e63174006415b8de61f2c5df81810c5a1ae435b82b316fa019a0a3d8312bdd04fe006813f028e01cc62e4147801a1c8409f800d00023efc09080730f3a262c5f2814915d229246ed8ab511c20a0413e94bf1fb504fe0908149001a000409f8fbf1ced04fe3cd898b132a2f9475b912b027d009637986b90d6e2624b3d8d6c8047009c011802527c6273209fc79b131a233409c944f1bb60e34940878308f104e69dd828104fa4a1c7ed4121824204dc09d8015103a0492090c79b13162f94c0d800c8227316462f825b17de1ca4a278727040225dc50c8a212bdd03f60fc8b2a815704ec3118015029602aa01fd42f08660b6401f40f9862e0fa493d8d6481b30c6c12197fb0c8d03563a5882c81a31574af74095881e4f5203ec45b0546115a01ecb25007a0194b5b40718a02381a037c1cd044d01062ae905c807b2c941a4402f92ee030c404402b8426129a00ec079047d00060158001003a059c09b81251dfe021200ec02b08be007408b8001005e1bcc1dd862d029200f4248831707d210a40208ddb135e22e41df826b0d7a1ae4530876901f2197c250829e808300f4000802f0c5a1bcc13f826723ca056c24f83b4807b00ac22f802f007a00041dd81490c5a1bcc092801d096e36ec1718ce3084626c419587d700e2412c7ec8717297e104c82182150cfa3f8201ec267008100be01580d108bd00ae017801d00560adc039803d0f3a262c66f807d0f3a263462f8bcb132e20844c58cdf11720214037889a80fb0adc0428317113501be1f4811d01ea47042b18fcb234e23443138a24807b0074015802f056e021403980010f3e262c66f80fd0fee261c77586fd14563df42f98d19057a0ae419782fd2352173c33e803d0b0e16342ba403d81b247d40eb972e805f0004384801d00560adc042807300de1bcc01e87e5005e15640ac828d198227f468284cd025e47bc4c6403d8c5a1bcc1e7897902b23df401e406f803a00aca5a82b7010a01bc4ea8ac51586341462186231326262c4ca8f0716d6337c75b85d5220a2ecc2558b810c1a03542a4883a80df0074039802b0f3e262c66f82c8805f52d415b803d005e041c59b403d8c5a1bcc3e883e7297e12842d180bd04e100be31686f3010a3df42f8828500c253f4530849f053d00ae089807d000200ac37e8753003a01cc2bc802f007a27d45658abb2ca203ec1f482330cfa05743cd91c101f202544c68993132e317c45c819716d620846b2811d03d23e2c57b897f05860b0441e806d109a203445980bb03de4b0201ec01d00dd00be089807d000200ac37e801d00e618e413f82670fa20f9c7bb879d131a264c4cb812118be22e45b5882115962aecb2880fb1aca140c119867d005e07a47c5803d03be2bdc033812f05860b0414c83c5107a07149ba4121803a01f4089827f000200ac37e87d107ce01cc3cf898d1326262c4cb8c5f16d62f9466f88210696376c555936d1f1212dc69c9241095e1e242b387350cea04c4167824e8227044c03e802b003a01cc000879f131a262c62f8be519be04840e3862d0dfa1f6c3eb80712096108c38b83e7082252fc20988ff2086) (q (ReplayFast.packedGroup 6 0x43ea88771316337cbc0400f8646005c000840f087200b451f800f14ae039c6ad9478802f00040908017005600f4012811b08be00fc07180651bb6014424840658c5a157437689b1135e245c466857d0b7e120c266865f0cfa0b12028c62d0dda1f5c3ed871708460194040403f8aba117c08b814b0ea600fc028849120c6376a028c3af065601444d789b50bfe018a028c3af0aba513c9b687db00c6237449b912b0c22183408a844d068201440208913106e112c17a406397de4614031403f9b9a244c48c8bef17ca2d7c49b936d2256184487f82d70c3607e45cf4025807a01cc0158121002e1bb4000879f131a2fbc01f8ad90aba15f424180950c5a197c6b6867d13125944162802514c21da41f98220812b01cc3cf898d17de2b642ae82f90af9018e5f7855d0afa12349488c63014100fe000803d00e61e7c4c58be50056048400b86ed0d1a00fc31687db0fae108c38b80650102018c04a40818656020412940658c5a3f8433e8024807f01cc3cf898b17ca1f6c4ca8eb7131a233462f944f1bb600fc54d8acf225638fc3088479036e111c434884b0c3601943c6966f068901962e0846f20e500f600b809906ce18b40158001007a046c2ae845f02420194248817f1bb6404c4d784cd28c9026601e80e30056000401e811b0aba117c19a80170d1a01942488ddb17f226c44d789b504c2245c4668eb70afe15f482e92810b7e389c24680990a3a13640668851121101960158001007a046c2ae845f0646103c41b8913126a15fc71380bd170a043201ec02b002e0484000803d15b21574032817110862bbc9b88aca80cb00ac01e90b680c715744c6898b132a51545f788cd17ca3adc19b857d0b7e4db464c846319ad00f601580170d1a000401e90710aba02944d889af136a245c4668eb7066e15fc2be85bf25022e043068463050e059201fc98b17ca029201ec79b13162f944c688cd0fb6376c2118aad05e630ba015c0170242000401580b7007a018c027803f0921018e05b867d12c5011e0a185ce807f00040908017005602dc01e8073027e1e7a01ec62d0dda0d9c0bf901304da59ecb5b84cf015500ae00b868d02421d4c00087b50056052c22f811b01c602dc2488429007a045c3ed861b136226d44a38eb7024a069487f91050c8e03f4321403d8056048400b80b70922038c22f87530002186c01e84f508521f6c4da8eb71362046c0a5914b0ab621e4bf3829b063e0c7425d800912221534b77861503721f6c4d88ce30236052c8a5855b10f216a418f831d016500f6015845f0242005c05b849108521f6c4da8eb71362338c191800102361bb494396b70502389c033810d1da24cbc1cd848f06b6081c13b891a8057048400b80b70d1a1d4c00087b502ce27d456c8aef15761e6c4c6899318b22fbc62f8cdd005601cc07d8aa907ae45341f4834501862c6c595905d008e2b2a015c16700022b6400b8aef0f36265475b899316d6048405b8abb066a00fc0158423084e1094882803d0216018c3068521190d00f637696b7007a09b40328717165205440d0821f025d019637680b700c900f6376803d01b61c5c10f8150807f059c577861b007e1e6a015c32302722b64577879b132e20844ca8eb7131a2fbc62c80b7157600ac30581770f8e389c53f839b238e0d720bbcaef13ea1bb434687530f6a5adc27a8b2b05f24e4206dc6ed2d6e036c01e826d033e2ca20b3c121002e00040b39170803f051c30d879f13162f944c68c591932080400f883d1432047c0fc8c1082cf02dc214879b027f280c4c5412fae260012032c0652d6d042e3cd89951d6e4414b63806281b70c8c37696b7007a09b459494b103f50196032826d1ab64d7a031c28104fa5b4c41c88490f3e26345f78217141620b4a2b968d2f8900f6b5b8063027e1e4401e40b78dda05bc05b827d04da06ec5238078816f15c419594bf14120f7c1f18079086e0a14008806704f20a0418340ab8502019a015c1b707da115a00fc61b0f3e262c5f2898d193208048398a2112ed005e00b813b0242000405b811b08be052c00f855d0056045c001888701562eec4d789b50bfe0582015c11b0aba117c09d83230006188c44380ab17760c244d78491025e25742078b210d39007e00b813b08be048400080b70236007c31c80030c46221c2ad89b1135e431c14d891712ba1a6c5cb8e06802f005c00f80010056036c56c8af70f36157455d898d1326262c4ca8bef119a2dac75b857f170202f4311897f27e203ec18f93d1152a544471f85bf23e20334269810a81b71e6c0159706812b41c4556402b803e00ac06d879f00e602540b840db8056005c0008ad90aba2bdc4fa83af131a26544bf8eb71702036c5548161919a15742df80a109aa047c43540db8aba26345f7857f017a2334195840f270e0c14097928080570ebc00b8121003e1bf4015855d1db602944d88917189215f43cf941d090601cc0a08a8c814b1f6c1fb944f10d2028449b898d1dbe1842050c55d17de05da015c0010141005e00f812100562bdc052971113622f9c6248aa10f3e005c1c88a8c814b00ac0008ad10242007c37e80a500e656d493340a591a609f471f81e714ed00ae31180db014a007c090802b1576058400b816682c327d40b88a950f3e37ac4c98995063e0c745b58eb72a222e045129266802f) (ReplayFast.packedGroup 6 0x4451886a50d9a20c2025c00100961e744c68c59195a262c5f2899316d642b40068c99289e0234b908c5c811b303c188404b80021e744c68c59181e32b40258b0319ce2aa2025c0010f3a262c5f2899316d626346078c590c36012c5538095289e0262025c79d13162f944c98b6b2526326466f898d18be31643a98d79289e25dc02588870aca159c046880880a30004b7b911f00a1028636f8e9c813f0a3c37781ba813b00044438af48097186c46892910636000458189f1009650c4512407d8f3a262c5f2899316d64a4c4c696770c3631646078095132e208404c8133085a59fc17b807c81331f2422a40958dc21ee41538644811b000430d89f1063207c44dd83d706862e74323816d0469022651888ae810300044c593f104ad01460008ab92dee03e2011c6db1d39007e000801f0046038c0c68137000204ac08d861b0daa045c69487b71346251c48b8c3f110202149c0811a8083069c03f8e50805710140fc92a88047000400f812700025d7400f804100e6008c01540418002007c015822f131a262c4ca8be51d6e01cc0008afb13e2010404281130019010610088cd17de15740288041178a457464b848d101a24140d5402b80022a9c78b8aa2803f000400f812b0236017c00a80e31a560492012c00108be027c09540238f3e26345f78c5f181e4a540128c59004600aa012c78b0049007e0398001003e2b5c6bc8a9a803f0004044801f1aae2bb200fc00101121e7c4c68c0f003e021400d855d06ae02bc46880290119007e3cf898d18be303c5f78089010200043cf898b17ca263462f8bef13e22c0c9b6944f003d020694a80811792009401540818f3e26343c5878d010102360008317157253ec051833d1c0100963c486210c3e4174012408980020adc55389cd153e2aa474e879f28aa1b844c68993131626546078b6b17ca3adc3dd912b0806252a03fc001062e01fa040cc5917de303c10088d1252a3f3c06c406fa2e206447c4406580a620b44798807092e03c2031c00103d500fe0a68fdd02dd00ae3d0898d04021e6c4c68c0f252a31645869345105a2874839831b048657cc11e401980321e6a010c23d27220aa4074401d8f3e262c66f8be52862274a00cc62b1319005e1078277003900462b589c308a2170a007c54b092d002e1b4829102a60042004cab1155a351455540018016002409b8001001e046a004c009001700ac00b8eeb130e060400d800b010a0004157809d1eed00260058017056e0e1c3cf89951d6e262c66f899316d6263462f8bef005618e404280190aba53ec9658b81018615f424180090d1a35b40f48d6500c602041958ab48013005c00582b7070e1e7c4c68bef010a00642ae857d29f6030c4ca8eb71702317c0a3803f1792264c783802b0c7217645e2800911a100660058001002e0adc1c3879f131a317c01f8bc9132a3adc4c98cdd1e0e00ac56980650de600641a181e91ada01bc0448b130e2e0082037c02b1f1635b431686f3002e0cac21c879701ee01bc7d78123148d01be05a837f0d323a4a00cc02b0c5a005c00582b7010a00041f383e923ca2ab4195843918e61e5c0a28faf017205d400c40658002005c3ea8ad110ee25fa01fc00b002e0adc1c3879f132e20844ca8eb71316337c4c98b6b19ba3c1c4c68c5f17de02143ea83150f161e3418b831900ca051ca7d8baf17020cf42be848300de00fc040c0170056002c0428001156a2bc421c86f30c5a32fc6b6865f017e0ab4088403f978a2cfc01f406f802e002c15b8085070e1e7c4c689931e0e33744c58cdf132a3adc0328b8117de2ebc18b816080cb005c00582b7062e0c54015808500022b4c556843900ca2b44379862d197e0ab482880eb0ea20dfc1bc8157049609547c540658002276438c802080af0c6418b878b17660eac41e84330cea2f4cab0806e807f28642199368807b01c437383fb1fa100ae01e8017001601cc01f82b700ae00ac3cf4063978a15742be90511a72434c19b8131044a08da015c085131a265475b8b8122ba262c031868d0055002631286271012002445a88f32456119c24c402b931a2fbc2ae857d01a2265475b898b19be23340158cb321a6423419b82d30b7d018e5f7855d175e2b9c85893f102c2300a02bc03f001601cc00b82b7010a1e7c4c68bef01a215744ca8eb718be2e048ae857d13c635945f78baf00c501465f780d1175e035201fc001002e1f5443b80011f7a002c039879f1316005c15b803f003602749f88aac807f002c039879f132a3adc8828001002e002c15b80730f3e26344ca8eb715a62b3c0428c5913b2317c12d8fbd11a2423418d8b81131a4a444ca8eb713263c1c62c803f0dae14f464a808c807f264c5b5898d119a20b44b98867100e22d409e8c8708d21712015c9951d6e262c66f898d17de0afa012c0cb06760d1a005c001004a046c00b803f0016006c09b800fa2b60492005c0250002046c00b808500a2053c191855d0296003c00a813b0922015c09b87f714563d5c37e933f001600aa02bc6230e32349c8874051a7a202f41248124807f009401ec00100ad00b69e8821101ee02c2010c02115790096012879a80571a3c186823104ba24c43bb40258002005c04287d510ee00944c68bef0afe265475b83351702265475b898b19be41448828b61234e51ba012c79b002e)))) (q (q (ReplayFast.packedGroup 6 0x94015403385f60aa41234025804a00cc006403d9f7e5962019c129004b59b401280bf0f3e26344c58c0f17ca1edc3eb86c10e2e1cac0199710805f51fc62e4025804a00ae03290a7014900963ce898d18b2303c65696c12cda263460787b700231b844ca8eb713162f944c98b6b2526326441287b680170cd4002c02b010a002c00280a8801700ac15b8085000a0e1c00886390016011c06580ab015e34142ae898d1326262c5f78f0719be0164346862d09722ecc068802f07ce0fa41fd806508720cac02d8faf0e2e0a4c062818501ae00942e9402f800a011c055802b056e34144c68bef010a002c05780d11316337c5d9855d00b20e1c008868d132e20844c98b6b1e0e317c06586390faa00bc032843900b61c5c14981850ba600f43c58b3f00ad00be01582b71a0a265c410898d1172317c042855d070e0c5c846811d01ea065c1a28627005d01664c98b6b00560adc002810f01ee03c43368080808f00ac6ab82b6801700ac15b838700220214002800b00b202ac0328d0507d20c5c2b191c1131a264c4c58997008e234462f88b919ba337c410862d09724a9408e80f503d219942418099022626042638bb3012e040c098405980560adc1c3801100164764682400b865600a421c80852022007c0ac885d1f5e27f43a280e902e60a7c005402b800a0034015800502b500c69fb813a8057001400680730f3e262c5f2802b000a296a015cd57000a04ac00640258a021b9a00fcd0b0051002e0308066800b002c002801b00520adc042807300c612448d9800f9242064a002c00b0056045c176802b08be045c05c800b000a0e0c053814f2316003c012400581fe00ac22f8117029602e4005801f01c615e430d8125096e0d441738e6d0e2e0e0c053814f149a462c0768491006200144d889af128e22fc6718d33181e025469c8c81102a20b43c6856716a6070c42780ce800b1f6c82584230009014604c806f03e500ae039800a802708ac288400b801602e405380130036005409d82b700fe02143118563258d002e00982b700360214005879f008e01640154047810a030c2b18623010100ae4c68c5f23662f2c1588ab2804b009408d40138056004c05c845f014e017c0018f9a8027004c8ab80a4802700ac02380130ea61e7c4c6898b17ca337c4ca8eb726da013e64c8bef01f2033490891330fae0cdc334816280271e7c4ca8eb713162f944c68c0f17de002c31c87531d3a309ca2a87bb22560aac763930526da004c41c8b8b10921404a28857d0b0a06e4be2404782422a6a015c00b005602e408b845f008e013c24880bf00a2045c05c808b024a1cf439f84b7033a293401f89fd0009011e22f80b9008e003e248800f00a304ec00a8245110d011e8c580b8805700ac0528d79155100ae015800b0f3e262c5f28051289e011c64c936d106621644438cdf13ca2b0c25b834e80a302fc737808a808f221c54640418506019a007c32b001d00ae005802b15521e6c4c6898b181e2f94020832b001e221c5504041af9e02da015c00b1aae02943cd898d1316317c45c8be519324db4a27806d113e0144195809d001f19f43758cbf02ba0562005c01101c6002c04280b9005604dc45689a71d6e268c4a3899d0daa045c0a5801f0af2029c95481f1008e04ec03f80412042289c2b58569100e212447680bb0c2615240074047826e1a3405c88ad134e3adc4ce88b7134a3c1c4d18d33128e1b549c8875b00ba37fc27c8463172a290a015c0110172002c071801f0036069c1ab89a3135220844a3801b002a045c73c8085017201fc83d85690ad61d4c0a5857900562e740f88a31100e22bc42480a7144e02eca05400b8022045406c400582b20cac04f803f01f64af41ef80670302002c002827704f2011a08ac0bf002202e4053845f022e038c0a5861b022a26c44d789b71a66303c4109725025a0d2c4bb842b0e6e2224a3b41158c363264a27936d022a20f47098b1f11b2268c0f88d33133212ec512811f0ace41ea08ac6df0dc21b04a278c9926da1f5c08a82d712ee1c5c416812d069a26a429d882114a104b694a92251f9e25ca000c001066504ae00081e480bf000402f4029800200a202cc00100b1016e000805a824f0004096412380020bba090c0010395044e00095cc82230004a41410f800230b2085c001090d03f600089fa81f700040ca40f980025af207bc0012c5103c6000977681d300047f840e780025c8206dc0010a690366000818c81af0004ba540d580025bda069c0012bf10336000881a819700044f840c380022bd205fc001026902e6000812a816f000455340b38002035a058c00114f902be0008ad68157000457d40a580022c0a04cc00115910246000841e811b0004576408980022a4a032c0011571012e370887a80230004bae800100960adc042801f0af2186c008879d131a264c4c5899518b23c1c66e8b6b19be3adc656808915f62d0c04891051f96158c25d88d101a60c6c8a0806481131e744c68c59195a012c042879d131a303c30d80a116fe1eda008c0010096006c3a9861b056e02143ce898d1326265c62c8c5f16d62084656810f15ea02043a5878d00220ff40db82c3068611740fb81f101120c0a008c001010a1e7430d801b0102263462c8af50e96265c410899316d625744668c5f04ae0fa46b282c303e2) (q (ReplayFast.packedGroup 6 0xae003801907621e744c68c59195a262c5f288cd00123a7460a83e70156256c577400b8092099c04f803f00e6313467b80a8800f00240038029000e0214346800b004f157400483af0f36354c64b898d080610040138bef181e23349c087b70a02014c40a890910da16fc23180688017002c003801b0125001e03a800b0032001c03291010f3626346078bef2696156c62c8cad13162f944c98b6b0f6e354c85e80710556513c6198a6500c6493c056400780161e6c4c68c59195a1a341198753005a00d400c879b131a316465688cd181e2fbc00483af0ac64e043dd802b260a10042be87b7018214041328053102a001c484886d00d100d6119800b00321e6c4c68c59195a1d4c01689951d6e262c66f8c0f17de004443b8aef14fe32844ba92e320ba4dc45d88082805b00645388ad9005a2b3a00bc267009200dc01a8095009a029c00b805d013a3f7c033849b0a66173a005cd2300161e6c4c9898b16d62f9401e8753001200dc0308bcd0872186410f8db100b500f636a87530671002e051800b010a006c4f48ae90dbe186c064879a805b0e4c03e400b805a006400580f30dbe186c1c989c51725002e016879d13262dac4c58cdf131a316465688cd181e028c34685790466006401e8aef14fe158c37086df0c3601545d98a551ca225b403d967f009620c4005897711e2125c25b8670807b08cc03e8563105100b60518233003200b457490bd00ca27a403e402d84ce002400c80490102027c01f807300ce0f7c02e8283033100660048019010e00b401e4087805210e4043829300b502b657486e1129500b600c8009016600b421c90cb1e72021c5bd402d80321114006401980120064010c01b0051001601680048017002c010408f811e0012055c1bf000902a61068004814f0d7c00240a1a7aa001204ec329000902662568004812f02b400240959da20012048cbed000902369e88004810f0aec0024081aea6001203fd7c7000901e6b4c800480e74f5c002406f922a001202ec0e100090166191800480a3002c0ff404d86ba0012024c3250009011e105800480730844002403787320012012c39b0009006601e8005088a2b2c0048325003200940b8879d1316337c0f386ff007236ec01b4039800a0e6c0b88009064a2b646a983e707d5004e002801300f23c3a01bc00503ce08b4681828f1659009600283a5008d006601e875301fe009400c80390f36263462c8bef181e264c44989951d6e00dc07f8aef152a05c402440398032001406f8009064a0e6c68189ff07ce004c01c4049814227d456c80fd25c63054982804b105a209c024864103da287464b4019807a00643a980ff004b0144026802515b101460028d551a0501362ae807e8033006401ec0a501fe0142009c005007e004a01cc0a32659006600480190f3626345f789ef006f004403a4035800a080c11440119aaa0042012c79b131a3164656898b17ca264c5b58c0f159e2af47de92e31616513c076894a8033001406f8cdb1a06343c9eb809f051e168c0ef849b02a9004e1468a090c6a4f5c377835480230014004803f2b4e3102004c005004a0e0400483b106460064008821127a24f5406d817d07ce024415c8013005a32fc10c8035006e536402c4037800a4f449ea817d27ba034c10880db0946050201ac30b0009004600c8011103100660048025072602c2008c0110036028c012800901e6001401280090022006c10c861d06460e040264009800a009402e8019007a021c1c0800900de01cc1918d531a4602041f386c50426082c01c8037006a3db200cc0110ea6009402e8087010a01bc03980ff176e0062043c05d00ae002202ec005001200440428025070208443be882b00ba02bc9e880db0aba18f2040c0050022021401283811aa61e6c1f3898d06c62fbc0af405d800a1dfc004c05d0012009440c806e80bb0044042800901021e6c4c68bef181e1dcc02e4081800a336c4818d0301a604440c793f500c100260088085003602043cd898d17de002402e4081800a004400d89031a0607a41f390b1010e4cb4431808c80ff325c013801880eb028c691404d800a4cb4a2488628023009400881da807b0e445474011800a00941c0803d19420c8c03a801104224f449ea80d302fa02449ee82b9009a128c12f879b2292087c4c996fb043101d60028025007a0e04008821127a24f5406d832f01c2013403a8cd501210046012803d002201961c9810a807b0014032807f04224f4411680db017a19942418011001a1e6c4c6898b17de2f942c2803c80ff004451990710019019600280ff00221df4006806500a1017602e808c80e70e445434047845a011a037c3910111004601281db0022029406a9170802300440028a1500cb00143cd898d1326262c4ca8c0f16d62f9475b80651c76340a008c0050f3626344c58c0f17ca2d6c3eb80110e565b04421971080231e6c4c68c0f0f6e2fbc63e801080cb00941c98a1300ca29fa036ca95072a29fa032c431181e0fe44e28a7519320a22031c55b003900260518c59181e1ee47b683ef156218740044061835a001202cc2d115690096012808500b200943ce898d1316303c66f80851836226a02ec1230131016672f809880af00141cd83231206340c06f820b022204640ac85a3093e5412023d567000900ae00c8a70804b) (ReplayFast.packedGroup 5 0x117c071800b002e04ec00a8003000e046c2ad861b00d5005e003805e8017007400b800b003d005e003801d04ce038c01b807f0032027c0208267013e01cc00b401f800e037200ec007001212448c4845e8033001c174400d800e052a004c0b9000f00240068029003a003404280070032002400f82ad000b001437a80730142010c61b8a3e800b007c21c801b0c5a01240028e9300b60dfc14980970169007600680090052003400d8009000e004631680b3009210e48658f3901320a4c0d089fc801b0034052812b001a00443a980a5003202c46e5898b17ca4db44ca8eb719be2634057804f014900460068011001a002400380230112029400c80b10196044c6e58a2d1315003629f801d001a00743ce89951d6e48cc00c8932803b0084013879d131a2fbc61389971042264c5b58c0f000e007457b9305175200bc016802a805f54441618a9507ce0282016c01914fe03bc708401d9bce1e744c68c0f260a00645f78c270af2265c410898b19be2f944c98893000e18e453b936d1932156c3ec9431003a20e4200810111da4cb45078423005e2a3401680330212041467c935309761262017c0190012012401c803700de0de2015c83918da3a72013c021004e00bc56c4027804e0024003802300421d4c00c89f514fe2a5457b879d13262dac5d49511132e20840dc81e3020200ac02284b702d63e145f5402b932a3adc6248f83035d009e010879d13162f94013930b1329009e00c888714ed008e01c867d011e32ac386805d00f10086003879d13162f940048013003202fc04587170fae29fc5068aca8023006405883930f3a262c5f280a501ce1f5a003c007003202c41c9879d132a3adc09340078022002401480210022021400380190d1a008c1d8879d131a303c3db802708c9008e0048011000e1e6c4c68c0f00461ee41f3827b009210e47d781590151008e003801907621e6c4c68c59195a265c410898b19be264c5b5889300420044042802b14ea2a2c57497652826008c52a8bb3255642244188225044621f40288606805700443cd898d18b232b44ad8084804300440108008802301d4008879b132a3adc00c8e27021500463468007003200ac0088563006a1e6c013898d131627645388acf150e59dc16d40358032001c56c8a9515de27d453f806d180a38643d0861b092a123406380c1131a264c4c581f518b2224c5b58cdf0c8a0b349ae8bb3009625da008c00700320ec43ce898d18b232b44ca8eb71316337c4c98b6b1126303c5f7802b00222b6454a8aef14fe56bc70c93050c36175c5c0968d1bd6123404d89d680570024003802b001500b615282a916ad))) (q (ReplayFast.packedGroup 3 0x198433186c1090647ac86688f6801f000c023809102d206ca006c00b000e052422f400180060024005800701c61b54000400b8006001c09b4003800e0024001801b002a021475c800e80070024003845f001600540018ea48017002c009800708be04940068dbb0e2e436a009c0070012005c009813b002a188c0928ec11985004e00580130039005e003845f00161c5c001800d817e022a005c00b000e038c003845f0ea60024006856301ca0a6c076801708561cdc9b68ce92fce26d4200807721d5005e00485630536039400b8eb9124224dc4d78dbb17020d043064017801200343708825105a0c8449a400b800e) (q (ReplayFast.packedGroup 2 0x34cc0098ff70275004e00480030016001c248800d010a004c08d8c1b1346338c44889170aba04940008059197e18b415684b71bba357c2d580bd090603ac0468119029e041c01283010cc600ec08640138012002c00381250062000c00380090922049400080590c5a02640308047029e015c08384b7021a) (ReplayFast.packedGroup 1 0xc000800d000e00a40438009001e0012004c0030002003400380110051001e004800b000e04942488c1b1346))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464242 : (runProg 6 (evenMask 217) (s2464242,get4 s2464242 0) p2464242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h91 h100 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464242 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3315 u96 96) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3943,Z872,Z872⟩,(R u32 Z1496 32),Z2424⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3496,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1687,Z2691⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨(R u32 Z1181 32),Z4166,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1924 6),Z2792⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R (R Z2141 u44 44) u58 58),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z902 51),Z3969,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1533 u96 96),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z382 1),Z3530,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R Z2726 u61 61)⟩,⟨⟨Z569,Z3718,Z569,Z569⟩,(R Z1237 u27 27),(R u7 Z1968 7),(R u51 Z2811 51)⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1410 91),(R Z2167 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z3987,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u91 Z1579 91),Z2560⟩,⟨⟨Z425,Z3568,Z425,Z425⟩,⟨(R u70 Z1103 70),(R Z4106 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2753⟩,⟨⟨(R Z604 u5 5),Z3764,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1283,(R u48 Z2016 48),Z2840⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,(R Z1451 u61 61),(R (R (R Z2299 u46 46) u47 47) u61 61),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4011,Z999,Z999⟩,(R u1 Z1644 1),(R Z2589 u122 122)⟩,⟨⟨Z466,Z3617,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2771⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3947,Z878,Z878⟩,Z1506,(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,Z1698,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z538,Z3670,Z538,Z538⟩,Z1196,(R u70 Z1940 70),Z2797⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2145,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3973,Z925,Z925⟩,(R u32 Z1538 32),(R u57 Z2505 57)⟩,⟨⟨Z391,Z3540,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,Z2732⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2815⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,Z1417,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3097⟩⟩,⟨⟨⟨Z163,Z3412,Z163,Z163⟩,⟨Z978,Z3993,Z978,Z978⟩,(R u32 Z1592 32),(R Z2566 u58 58)⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,⟨(R u7 Z1116 7),(R Z4111 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1824 u44 44) u52 52),Z2757⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,(R Z1294 u58 58),(R u48 Z2025 48),(R Z2853 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,Z2303,Z3204⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,(R u1 Z1653 1),(R u51 Z2606 51)⟩,⟨⟨Z473,Z3623,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,Z2779⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1353 91),(R u57 Z2081 57),Z2890⟩,⟨⟨Z845,Z3931,Z845,Z845⟩,(R u32 Z1482 32),Z2361,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,(R Z3955 u100 100),Z886,Z886⟩,Z1516,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3510,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z4045,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2703⟩,⟨⟨(R Z552 u44 44),Z3696,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1214 u96 96),(R u70 Z1947 70),Z2803⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1393 32),Z2152,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨(R Z947 u115 115),Z3977,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1550,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z403 65),Z3548,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 Z1749 51),Z2739⟩,⟨⟨Z583,Z3739,Z583,Z583⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2820⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3883,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1429,Z2265,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3420,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4001,Z982,Z982⟩,(R u32 Z1601 32),Z2571⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4118,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2761⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,Z1301,(R (R Z2059 u100 100) u112 112),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,Z2309,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3463,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1661,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u43 Z487 43),Z3635,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,(R Z1901 u69 69),Z2783⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1360 91),(R u121 Z2100 121),Z2896⟩,⟨⟨Z854,Z3935,Z854,Z854⟩,Z1486,Z2372,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3961,Z895,Z895⟩,(R Z1528 u96 96),Z2488⟩,⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,(R Z4051 u100 100),Z1057,Z1057⟩,Z1716,Z2712⟩,⟨⟨Z560,Z3712,Z560,Z560⟩,(R u57 Z1225 57),Z1952,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1403 91),Z2161,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3981,Z957,Z957⟩,(R u91 Z1573 91),Z2541⟩,⟨⟨(R u65 Z412 65),Z3560,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1757 43),(R Z2748 u125 125)⟩,⟨⟨Z596,Z3760,Z596,Z596⟩,Z1272,Z2005,Z2830⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3896,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1440,(R (R Z2273 u100 100) u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4007,Z992,Z992⟩,(R (R u32 Z1611 32) u64 64),Z2580⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2766⟩,⟨⟨(R Z628 u69 69),Z3792,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,Z2064,Z2869⟩,⟨⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2317,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z4028,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1681 65),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u91 Z506 91),Z3654,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1172 32),Z4162,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1912 6),Z2787⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u91 Z1371 91) u123 123),Z2117,Z2902⟩,⟨⟨Z863,Z3939,Z863,Z863⟩,Z1491,(R Z2378 u112 112),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3316 u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3944,Z873,Z873⟩,(R u32 Z1497 32),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z315,Z3498,Z315,Z315⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1693,(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z529,Z3663,Z529,Z529⟩,⟨Z1186,Z4167,Z1186,Z1186⟩,(R Z1926 u46 46),Z2793⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,(R u32 Z1386 32),(R (R Z2142 u46 46) u58 58),Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z905 51),Z3970,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1534,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u1 Z383 1),Z3531,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u100 100),Z2727⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1971 7),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1411 91),(R Z2168 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨(R Z975 u52 52),Z3988,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1584 u96 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨Z1105,(R Z4108 u100 100),Z1105,Z1105⟩,Z1800,Z2754⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,(R Z1291 u58 58),(R u48 Z2019 48),Z2841⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1452 u61 61),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,(R u1 Z1647 1),(R Z2591 u122 122)⟩,⟨⟨Z468,Z3618,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1884,Z2776⟩,⟨⟨(R u6 Z635 6),Z3810,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u57 (R u43 Z2076 43) 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),(R Z2327 u125 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z3948,Z880,Z880⟩,Z1512,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3506,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z4041,Z1045,Z1045⟩,Z1699,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z539,Z3672,Z539,Z539⟩,Z1202,(R u70 Z1941 70),Z2800⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2147,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3359,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z926 91),Z3974,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1543 32),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3545,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R Z4078 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u100 100),Z2733⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1993 71),(R u51 Z2817 51)⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1421,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨Z164,Z3413,Z164,Z164⟩,⟨Z979,Z3994,Z979,Z979⟩,(R u32 Z1593 32),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨(R u7 Z1118 7),(R Z4112 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1825 u44 44) u52 52),Z2758⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,(R Z1295 u58 58),(R u48 Z2028 48),(R Z2854 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,Z2304,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,(R u1 Z1655 1),(R u51 Z2607 51)⟩,⟨⟨Z474,Z3629,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2780⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1354 91),(R u57 Z2083 57),Z2891⟩,⟨⟨Z847,Z3932,Z847,Z847⟩,(R u32 Z1483 32),Z2362,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,(R Z3956 u100 100),Z889,Z889⟩,Z1517,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3512,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z4046,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2704⟩,⟨⟨(R Z553 u44 44),Z3707,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1215 u96 96),(R u70 Z1949 70),Z2804⟩,⟨⟨(R Z709 u47 47),Z3862,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u32 Z1394 32),Z2154,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3978,Z951,Z951⟩,(R Z1560 u27 27),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1751 43),Z2742⟩,⟨⟨Z586,Z3756,Z586,Z586⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2821⟩,⟨⟨(R u32 Z751 32),Z3884,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1430,(R (R (R Z2270 u100 100) u107 107) u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z4002,Z984,Z984⟩,(R u32 Z1608 32),Z2573⟩,⟨⟨Z451,Z3602,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4119,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2762⟩,⟨⟨Z622,Z3787,Z622,Z622⟩,Z1303,(R Z2061 u112 112),Z2859⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,Z1462,Z2311,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3477,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,(R u65 Z1673 65),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z495 u27 27),Z3641,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,(R Z1903 u69 69),Z2784⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1362 91),(R u121 Z2107 121),Z2897⟩,⟨⟨Z856,Z3936,Z856,Z856⟩,Z1487,Z2374,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3962,Z896,Z896⟩,(R Z1529 u96 96),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4052,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,(R Z2721 u61 61)⟩,⟨⟨Z562,Z3713,Z562,Z562⟩,(R u57 Z1226 57),Z1958,Z2808⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1404 91),(R Z2164 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z959,Z3982,Z959,Z959⟩,Z1575,Z2547⟩,⟨⟨Z417,Z3563,Z417,Z417⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 (R u43 Z1760 43) 51),(R Z2750 u125 125)⟩,⟨⟨Z599,Z3761,Z599,Z599⟩,Z1274,Z2011,Z2834⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3897,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1445,(R (R (R Z2274 u100 100) u107 107) u112 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3432,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z4008,Z993,Z993⟩,(R (R u32 Z1612 32) u64 64),Z2583⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨Z1132,Z4133,Z1132,Z1132⟩,(R Z1876 u5 5),Z2767⟩,⟨⟨(R Z630 u69 69),Z3801,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1317 u122 122),(R u57 (R u43 Z2067 43) 57),Z2875⟩,⟨⟨(R u65 Z828 65),Z3918,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2320,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z4029,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1682 65),Z2684⟩,⟨⟨(R u91 Z512 91),Z3656,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1174 32),Z4163,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1915 6),Z2788⟩,⟨⟨(R u70 Z674 70),Z3832,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u91 Z1372 91) u123 123),Z2126,Z2903⟩,⟨⟨Z866,Z3940,Z866,Z866⟩,(R u32 Z1492 32),(R Z2379 u112 112),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3945,Z875,Z875⟩,Z1499,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3500,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,(R Z4036 u100 100),Z1039,Z1039⟩,Z1695,(R Z2695 u115 115)⟩,⟨⟨Z532,Z3665,Z532,Z532⟩,Z1190,(R u70 Z1935 70),Z2794⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,(R u32 Z1387 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z911 51),Z3971,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 Z1536 32),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u1 Z385 1),Z3534,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u100 100),Z2729⟩,⟨⟨Z575,Z3721,Z575,Z575⟩,(R u121 Z1249 121),(R u7 Z1974 7),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R Z2169 u122 122),Z3095⟩⟩,⟨⟨⟨Z161,Z3408,Z161,Z161⟩,⟨(R Z976 u52 52),(R Z3991 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u32 Z1588 32),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z433,Z3570,Z433,Z433⟩,⟨Z1110,(R Z4109 u100 100),Z1110,Z1110⟩,(R (R Z1820 u44 44) u52 52),Z2755⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,(R Z1292 u58 58),(R u48 Z2022 48),Z2846⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1453 u61 61),(R (R Z2301 u46 46) u61 61),Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,(R u1 Z1649 1),(R Z2592 u122 122)⟩,⟨⟨Z469,Z3619,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1886,Z2777⟩,⟨⟨(R u6 Z638 6),Z3811,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1349 91),(R u57 (R u43 Z2078 43) 57),Z2886⟩,⟨⟨(R u65 Z837 65),Z3929,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),(R Z2328 u125 125),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3951,Z882,Z882⟩,Z1513,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3508,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,Z1701,Z2700⟩,⟨⟨(R Z550 u44 44),Z3689,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1210 u96 96),(R u70 Z1944 70),Z2801⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,Z2148,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z929 91),Z3975,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1544 32),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z399 65),Z3546,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4079,Z1079,Z1079⟩,Z1746,Z2736⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1994 71),(R u51 Z2818 51)⟩,⟨⟨(R u32 Z745 32),Z3881,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1427 u96 96),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3415,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z980,Z3997,Z980,Z980⟩,(R u32 Z1595 32),Z2568⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2759⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,Z1296,Z2034,(R Z2855 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2306,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z4018,Z1006,Z1006⟩,(R u1 Z1656 1),(R u51 Z2610 51)⟩,⟨⟨(R u43 Z478 43),Z3632,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,Z2781⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1356 91),(R u121 Z2096 121),Z2892⟩,⟨⟨Z849,Z3933,Z849,Z849⟩,(R u32 Z1484 32),Z2363,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3957,Z892,Z892⟩,Z1525,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z368,Z3514,Z368,Z368⟩,⟨(R Z1055 u69 69),Z4047,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,Z2706⟩,⟨⟨Z556,Z3708,Z556,Z556⟩,Z1216,(R u70 Z1950 70),Z2805⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2156,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3979,Z952,Z952⟩,(R u91 Z1571 91),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z409 65),Z3557,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1752 51),Z2745⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,Z1269,(R u71 Z2003 71),(R u51 Z2823 51)⟩,⟨⟨(R u48 Z752 48),Z3885,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1433,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4005,Z986,Z986⟩,(R (R u32 Z1609 32) u64 64),Z2577⟩,⟨⟨Z453,Z3610,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2764⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,Z1306,(R (R Z2062 u100 100) u112 112),Z2862⟩,⟨⟨(R u65 Z821 65),(R Z3915 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2313,Z3211⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3483,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4025,Z1022,Z1022⟩,(R u65 Z1675 65),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨Z1164,Z4160,Z1164,Z1164⟩,Z1905,Z2785⟩,⟨⟨(R u70 Z668 70),Z3829,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1365 91),(R u121 Z2109 121),Z2899⟩,⟨⟨Z858,Z3937,Z858,Z858⟩,Z1488,(R Z2376 u112 112),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3965,Z897,Z897⟩,(R Z1530 u96 96),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R Z2722 u61 61)⟩,⟨⟨Z563,Z3715,Z563,Z563⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2809⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1405 91),Z2165,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z3983,Z963,Z963⟩,Z1576,Z2548⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z4102 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 (R u43 Z1763 43) 51),(R Z2751 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3762,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,(R u48 Z2013 48),Z2835⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3898,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1449,Z2276,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3433,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4009,Z995,Z995⟩,(R (R u32 Z1613 32) u64 64),Z2586⟩,⟨⟨Z460,Z3615,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,Z2768⟩,⟨⟨(R Z631 u69 69),Z3803,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1318 u122 122),(R u57 Z2070 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R Z2323 u125 125),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,(R u65 Z1684 65),Z2686⟩,⟨⟨(R Z522 u107 107),Z3658,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1176,Z4164,Z1176,Z1176⟩,(R u6 Z1918 6),Z2790⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2906⟩,⟨⟨Z868,Z3941,Z868,Z868⟩,(R u32 Z1493 32),(R Z2381 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3946,Z876,Z876⟩,Z1500,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,Z1696,(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z535,Z3666,Z535,Z535⟩,Z1193,(R u70 Z1938 70),Z2796⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1388 32),Z2144,Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z919 u27 27),Z3972,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u32 Z1537 32),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u1 Z386 1),Z3539,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u100 100),Z2730⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,(R u121 Z1251 121),(R u7 Z1977 7),Z2814⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3096⟩⟩,⟨⟨⟨Z162,Z3410,Z162,Z162⟩,⟨(R Z977 u52 52),(R Z3992 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u32 Z1590 32),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z434,Z3581,Z434,Z434⟩,⟨(R u7 Z1113 7),(R Z4110 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1823 u44 44) u52 52),Z2756⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,(R Z1293 u58 58),Z2023,Z2847⟩,⟨⟨(R u1 Z800 1),Z3904,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1454 u61 61),(R (R Z2302 u47 47) u61 61),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,(R u1 Z1650 1),(R Z2593 u122 122)⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1889,Z2778⟩,⟨⟨(R u6 Z641 6),Z3816,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1350 91),(R u57 (R u43 Z2080 43) 57),Z2887⟩,⟨⟨Z840,Z3930,Z840,Z840⟩,Z1481,Z2360,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3952,Z884,Z884⟩,Z1514,(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3509,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2701⟩,⟨⟨(R Z551 u44 44),Z3690,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1213 u96 96),(R u70 Z1946 70),Z2802⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1392 32),Z2150,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z3976,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1549,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z402 65),Z3547,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1748 43),Z2738⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1999 71),(R u51 Z2819 51)⟩,⟨⟨(R u48 Z746 48),Z3882,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1428,(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3417,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z981,Z3998,Z981,Z981⟩,(R u32 Z1599 32),Z2570⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1853,Z2760⟩,⟨⟨Z618,Z3784,Z618,Z618⟩,Z1300,Z2040,(R Z2857 u115 115)⟩,⟨⟨(R u1 Z809 1),Z3908,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1459,Z2307,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3462,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1008,(R Z4020 u100 100),Z1008,Z1008⟩,(R u1 Z1659 1),(R u51 Z2613 51)⟩,⟨⟨(R u43 Z481 43),Z3633,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),Z2782⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1359 91),(R u121 Z2098 121),Z2894⟩,⟨⟨Z850,Z3934,Z850,Z850⟩,(R u32 Z1485 32),Z2365,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3958,Z894,Z894⟩,Z1526,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z4049,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1715,Z2710⟩,⟨⟨Z557,Z3710,Z557,Z557⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2806⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1399 u27 27),Z2158,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z3980,Z954,Z954⟩,(R u91 Z1572 91),(R Z2537 u115 115)⟩,⟨⟨(R u65 Z411 65),Z3559,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 (R u43 Z1754 43) 51),(R Z2747 u125 125)⟩,⟨⟨Z592,Z3759,Z592,Z592⟩,Z1270,(R u71 Z2004 71),(R u51 Z2824 51)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3886,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1434,(R (R Z2272 u107 107) u112 112),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z4006,Z988,Z988⟩,(R (R u32 Z1610 32) u64 64),Z2579⟩,⟨⟨Z454,Z3611,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2765⟩,⟨⟨(R Z627 u69 69),Z3791,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1307,(R (R Z2063 u100 100) u112 112),Z2863⟩,⟨⟨(R u65 Z824 65),(R Z3916 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,Z2315,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3486,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3653,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1168 32),Z4161,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1909 6),Z2786⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u91 Z1370 91) u123 123),(R Z2112 u107 107),Z2900⟩,⟨⟨Z860,Z3938,Z860,Z860⟩,Z1490,(R Z2377 u112 112),Z3292⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z898,Z3966,Z898,Z898⟩,(R Z1531 u96 96),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,(R Z2724 u61 61)⟩,⟨⟨Z568,Z3716,Z568,Z568⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2810⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1409 91),(R Z2166 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),Z3984,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u91 Z1578 91),Z2551⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z4104 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),(R Z2752 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3763,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,Z2014,Z2836⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3900,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1450 u61 61),(R (R (R Z2297 u46 46) u47 47) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3434,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1640,(R Z2588 u122 122)⟩,⟨⟨Z463,Z3616,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1881,Z2770⟩,⟨⟨(R Z632 u69 69),Z3805,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R Z2325 u125 125),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,(R u65 Z1685 65),Z2688⟩,⟨⟨Z527,Z3660,Z527,Z527⟩,⟨(R u32 Z1178 32),Z4165,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1921 6),Z2791⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u91 Z1374 91) u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2907⟩,⟨⟨Z870,Z3942,Z870,Z870⟩,(R u32 Z1494 32),Z2422,(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464242 ok2464242)
