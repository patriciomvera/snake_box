import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2462266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 139653681234026) (lf 1368227) (lf 1368227)) (lf 68723570810925) (lf 423388948615282762)) (node (node (lf 1433745) (lf 3277139) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 1515681) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 14630838362) (lf 47832446984211) (lf 47832446984211)) (lf 7449600047) (lf 1044953874766004360) (lf 16712016101)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253416822489110) (lf 663631) (lf 69826438291503))) (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (lf 125906229436579) (lf 12685058221) (lf 6241869909)) (node (node (lf 1450129) (lf 1089553) (lf 1450129) (lf 1450129)) (lf 58827831894059) (lf 1613893) (lf 51683221176352)) (node (node (lf 7895918115861830975622) (lf 11275477032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215841098488869093392) (lf 129207314768067) (lf 16040943819)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 51132995624981) (lf 60480387940400))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 11732696719070832476190) (lf 105181121517887267174711324)) (node (node (lf 1220629) (lf 14630469637) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 1630279) (lf 7248584740)) (node (node (lf 101715094462601) (lf 15436226662) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579237) (lf 15906480331) (lf 7315693645)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 52232641470535) (lf 68726725247036))) (node (node (node (lf 1417361) (lf 3309887) (lf 1417361) (lf 1417361)) (lf 8486322021408760414342) (lf 140200551833759) (lf 8523604059)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 12685025453) (lf 14564253893) (lf 6912786470)) (node (node (lf 50031738707987) (lf 125354526933016) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524836) (lf 6375989319) (lf 1135037413930401964)) (node (node (lf 2214830105) (lf 126458467762266) (lf 2214830105) (lf 2214830105)) (lf 270248416591036442) (lf 14564384981) (lf 17114833145)))) (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 11658900734477227950108) (lf 414381199000682522)) (node (node (lf 1695879) (lf 3211615) (lf 1695879) (lf 1695879)) (lf 128104447385737) (lf 4765294659) (lf 140202699579599)) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819243183) (lf 58829979607107) (lf 1117020816129425576)) (node (node (lf 4093878299) (lf 116560312827956) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 5839167571) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3277079) (lf 172037) (lf 172037)) (lf 125906229502117) (lf 16980091037) (lf 51133398294605)) (node (node (lf 1812111379) (lf 11274616837) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318609451) (lf 55531042086981) (lf 1925349)) (node (node (lf 18143619768341) (lf 12215001142) (lf 18143619768341) (lf 18143619768341)) (lf 11879686313) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 136351656640566) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 50583239802900) (lf 671794))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 17114325179) (lf 139103053766861)) (node (node (lf 46731190509587) (lf 15435874309) (lf 46731190509587) (lf 46731190509587)) (lf 7315234859) (lf 12027664488512300269574) (lf 15906709733)) (node (node (lf 101715094446217) (lf 16644186232) (lf 101715094446217) (lf 101715094446217)) (lf 29140480991253) (lf 14832738501) (lf 68726792429645)) (node (node (lf 12819112095) (lf 128657088397396) (lf 12819112095) (lf 12819112095)) (lf 12416524441) (lf 51682885648406) (lf 139104060407996))) (node (node (node (lf 1679493) (lf 3227973) (lf 1679493) (lf 1679493)) (lf 22542605918217) (lf 12819341473) (lf 6376054815)) (node (node (lf 117110136348821) (lf 11275395112) (lf 117110136348821) (lf 117110136348821)) (lf 15906349229) (lf 15637995657) (lf 15638257831)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 14027448519) (lf 8523735147)) (node (node (lf 725166411895472272) (lf 139652607492186) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911211163) (lf 14564384921) (lf 17047716088)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 12685107373) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123428) (lf 5570617411) (lf 1144036915530088606)) (node (node (lf 100615985504407) (lf 16644104312) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 120410416455883) (lf 60480388161578)) (node (node (lf 6241394717) (lf 126455917625396) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 6107619411) (lf 1076488969238724782))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (lf 8412526040113757855876) (lf 34638576148527) (lf 68725718605853)) (node (node (lf 3422740499) (lf 12214255621) (lf 3422740499) (lf 3422740499)) (lf 129204227498147) (lf 14295802051) (lf 1892547)) (node (node (lf 252219172996694024) (lf 14228267092) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187619) (lf 6241787981) (lf 7315742797)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 12416639145) (lf 121510599237781) (lf 16711884985))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 17114325167) (lf 1135028616763703500)) (node (node (lf 46732801155093) (lf 16643981317) (lf 46732801155093) (lf 46732801155093)) (lf 4094009381) (lf 15503777987) (lf 130307766132933)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 1695823) (lf 130307900350637)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 122610110881943) (lf 8523726910))) (node (node (node (lf 918828892453732484) (lf 3211591) (lf 918828892453732484) (lf 918828892453732484)) (lf 252224121671548936) (lf 12819243169) (lf 69825364451415)) (node (node (lf 7822230220957885309060) (lf 12214919222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288719399) (lf 15637979273) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930775) (lf 14966972619) (lf 7449927759)) (node (node (lf 3422855203) (lf 138553766936676) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 136903762026649) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (lf 88255274378863047984037892) (lf 103916399665309) (lf 999920078253801626)) (node (node (lf 401425) (lf 1105925) (lf 401425) (lf 401425)) (lf 8560118009301034107016) (lf 1614019) (lf 6376103969)) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (lf 8781505959783715651750) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 6107586579) (lf 7449976881))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 69823216705567) (lf 8389369933)) (node (node (lf 10134659219) (lf 14227767301) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 15369609413) (lf 1053968771944300706)) (node (node (lf 101715094462613) (lf 14630920282) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 7315628109) (lf 59930565189677)) (node (node (lf 4228112411) (lf 128655343566906) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 120960776315028) (lf 8389492828))) (node (node (node (lf 630813) (lf 3277117) (lf 630813) (lf 630813)) (lf 127005875298467) (lf 140200551866551) (lf 1135028616360984732)) (node (node (lf 86321931657363) (lf 17046683653) (lf 86321931657363) (lf 86321931657363)) (lf 11611234469) (lf 118211393151171) (lf 1892455)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 7449747535) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 122060287959190) (lf 17114718399))) (node (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (lf 101716168335525) (lf 12685025441) (lf 69825364418639)) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (lf 4228243499) (lf 972891882010476680) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 16040845519) (lf 69826438324327)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 52233044189267) (lf 3326211))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 138555109113976) (lf 1400995) (lf 1400995)) (lf 68723570810909) (lf 3468402267056396386330)) (node (node (lf 1695889) (lf 3178845) (lf 1695889) (lf 1695889)) (lf 128104984289445) (lf 1450145) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 15301640199) (lf 47832447049751) (lf 47832447049751)) (lf 4058562945784431853606) (lf 1663051) (lf 136904835899561)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 663629) (lf 140203773485287))) (node (node (node (lf 873787397950718084) (lf 3162391) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 12685058205) (lf 6241869901)) (node (node (lf 1712273) (lf 1187973) (lf 1712273) (lf 1712273)) (lf 58827831861283) (lf 46734412128323) (lf 6308888608)) (node (node (lf 7896026205551489900678) (lf 12080021521) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 1053955576194228418) (lf 16040943787)) (node (node (lf 12684894365) (lf 125356540198966) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 46734814781461) (lf 7382630448))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 12819325111) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 14630821978) (lf 29138736029715) (lf 29138736029715)) (lf 3288703019) (lf 56630151012419) (lf 6778552356)) (node (node (lf 119309428007063) (lf 15704342545) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579221) (lf 14027432133) (lf 7315693613)) (node (node (lf 3468267126628559306774) (lf 119860995244116) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101716973658265) (lf 47834326425623) (lf 68726725247036))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (lf 8486322024707295297670) (lf 9371806279240076607646) (lf 6376087583)) (node (node (lf 99516339658901) (lf 10200743943) (lf 99516339658901) (lf 99516339658901)) (lf 15906250925) (lf 15637995717) (lf 60480052314150)) (node (node (lf 10404224882845128286226) (lf 126454038577176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524820) (lf 7449731143) (lf 1135037413527748780)) (node (node (lf 10625473221738958618640) (lf 128657491050586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279255615845777434) (lf 136903762043093) (lf 2089213)))) (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (lf 55528357404707) (lf 11658900734477227884572) (lf 423388398255423514)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 128104984289417) (lf 5033730115) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 15704342535) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 6241361947) (lf 117659824472116) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 6107603027) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (lf 6641602578041397330052) (lf 139100905971885) (lf 68725718605909)) (node (node (lf 3422724115) (lf 11275378728) (lf 3422724115) (lf 3422724115)) (lf 102816082665643) (lf 11953868503918561476612) (lf 1876163)) (node (node (lf 18143619751945) (lf 12482723857) (lf 18143619751945) (lf 18143619751945)) (lf 797232803100295312) (lf 6241755211) (lf 1941613)) (node (node (lf 14832607389) (lf 138550679928886) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 46734747664404) (lf 2039929))) (node (node (node (lf 9739988966106397196292) (lf 3309867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100616656707747) (lf 12819292335) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 15436128358) (lf 46732801122323) (lf 46732801122323)) (lf 3288703013) (lf 12027736546106338197510) (lf 15638241477)) (node (node (lf 119309428007061) (lf 16912449553) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 15906480325) (lf 68726792429613)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (lf 16711622825) (lf 47834259308566) (lf 2089087))) (node (node (node (lf 1417373) (lf 3293509) (lf 1417373) (lf 1417373)) (lf 26940786663433) (lf 1564861) (lf 8523604047)) (node (node (lf 6641530511650192507012) (lf 12080021511) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707709976289488486564) (lf 15638077637) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 139648178307096) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 14966989007) (lf 7449960527)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 136903762043033) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 12685107357) (lf 122610245001371)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 369335856072785987) (lf 1144036915530023070)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 12819226791) (lf 129206509478091) (lf 495455339819909162)) (node (node (lf 4093878293) (lf 128654940913716) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 5839151171) (lf 1144045712696787118))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (lf 1368103) (lf 34638576148511) (lf 6241820749)) (node (node (lf 5570224147) (lf 12214902838) (lf 5570224147) (lf 5570224147)) (lf 129205167038635) (lf 15369543875) (lf 1892515)) (node (node (lf 252219172996677640) (lf 14362001425) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187603) (lf 7315529805) (lf 7315742765)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (lf 12416639129) (lf 121510330671253) (lf 136904768684216))) (node (node (node (lf 630801) (lf 3326257) (lf 630801) (lf 630801)) (lf 127005875314855) (lf 17114325151) (lf 995415378645057692)) (node (node (lf 46732801187861) (lf 16644087928) (lf 46732801187861) (lf 46732801187861)) (lf 7315234853) (lf 14430101703) (lf 130307766132901)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986916) (lf 5436465227) (lf 139104127639757)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 122609976533143) (lf 8523595838))) (node (node (node (lf 385031) (lf 3227975) (lf 385031) (lf 385031)) (lf 252227970163589128) (lf 1564849) (lf 52232909938719)) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 15638143185) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 16040714443) (lf 7449927727)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 104466155389082) (lf 16711884953) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (lf 95119098552483) (lf 139100906021045) (lf 120960977551514)) (node (node (lf 663569) (lf 1089543) (lf 663569) (lf 663569)) (lf 1400875) (lf 13624729795) (lf 6376005665)) (node (node (lf 118209782145171) (lf 10200743953) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 120410416439491) (lf 15906726091)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 102157552558725185994768402) (lf 7315529777))) (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 69823216672815) (lf 8389369885)) (node (node (lf 10403094675) (lf 14228168788) (lf 10403094675) (lf 10403094675)) (lf 837765199746654370) (lf 15369674949) (lf 1876069)) (node (node (lf 119307280507029) (lf 15301640209) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 14027432139) (lf 68726792478797)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 118761551593620) (lf 8389492796))) (node (node (node (lf 630829) (lf 3309885) (lf 630829) (lf 630829)) (lf 127005875364007) (lf 140200551866543) (lf 1826911)) (node (node (lf 99516071190675) (lf 17046741118) (lf 99516071190675) (lf 99516071190675)) (lf 12684992683) (lf 127008023044291) (lf 61029808136231)) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (lf 270246767524872212) (lf 5302214727) (lf 1135037413930598604)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 118761685827734) (lf 17114587327))) (node (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (lf 92919941079177) (lf 1548465) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 14362001415) (lf 47830836387863) (lf 47830836387863)) (lf 7449468971) (lf 1044949476048404616) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 8781650092566125297862) (lf 61030076833871)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 52233044189259) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 11658617006051033448476) (lf 423388948615282714)) (node (node (lf 1302663) (lf 3342685) (lf 1302663) (lf 1302663)) (lf 101716168319113) (lf 855787295642878112) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702699) (lf 58829040083011) (lf 15638241449)) (node (node (lf 2214830107) (lf 100067638165556) (lf 2214830107) (lf 2214830107)) (lf 101717107859607) (lf 14027448525) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 16980091061) (lf 8389369947)) (node (node (lf 1204243) (lf 10200743941) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 55530505150531) (lf 6174670880)) (node (node (lf 7896026205551422750854) (lf 12080783412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879702701) (lf 1679437) (lf 131407411765419)) (node (node (lf 14832378013) (lf 126456051843126) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 51132995510293) (lf 7248412720))) (node (node (node (lf 1368199) (lf 3162411) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 12819325103) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 15301640197) (lf 46730922074131) (lf 46730922074131)) (lf 3020251173) (lf 56630687883331) (lf 59380406452260)) (node (node (lf 88520954912905) (lf 15704662122) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834789) (lf 14832771277) (lf 8389501005)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 52232641372183) (lf 16980484317))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (lf 1384489) (lf 12819341497) (lf 6376054863)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (lf 12684992677) (lf 15638077639) (lf 16040927463)) (node (node (lf 10404368998033204142098) (lf 128653061865496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 7449862223) (lf 1957999)) (node (node (lf 10805829785) (lf 136354072559706) (lf 10805829785) (lf 10805829785)) (lf 105016045559963) (lf 119311441764505) (lf 2089209)))) (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (lf 55528894275619) (lf 11658900734476825231388) (lf 122610379350219)) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 128105521160329) (lf 5570601027) (lf 1144036915530088654)) (node (node (lf 100615582834835) (lf 15704580202) (lf 100615582834835) (lf 100615582834835)) (lf 11745452199) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 2214830101) (lf 119858847760436) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 5704933443) (lf 1144045712696983758))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (lf 8412490009117514285188) (lf 139100905971869) (lf 51133398294557)) (node (node (lf 5570207763) (lf 12080021509) (lf 5570207763) (lf 5570207763)) (lf 129204361732267) (lf 11953940561512599404548) (lf 1876131)) (node (node (lf 252219172996694036) (lf 12483436602) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691421747) (lf 7315497035) (lf 7315742821)) (node (node (lf 8117414157133615939732) (lf 139650191573046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 50583239688212) (lf 16712016089))) (node (node (node (lf 9740061023700435124228) (lf 3178801) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127004935774371) (lf 12819292319) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 15704342533) (lf 29139004497941) (lf 29139004497941)) (lf 4094042157) (lf 13893165251) (lf 15638241445)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 15906611405) (lf 139104127639781)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 16711622809) (lf 51682885550102) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 26940786647049) (lf 12819308721) (lf 8523603999)) (node (node (lf 7822122132367603810436) (lf 12080701492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1433647) (lf 15638143173) (lf 16040911015)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 31339772796951) (lf 16040730831) (lf 7449960495)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 16711885013) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 16980091067) (lf 122060556427466)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (lf 8560118005452542083208) (lf 13356277955) (lf 1144036915261587614)) (node (node (lf 118209782161559) (lf 16912539772) (lf 118209782161559) (lf 118209782161559)) (lf 16040452263) (lf 120410282221763) (lf 59380809154602)) (node (node (lf 6241361941) (lf 136351522422836) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 5839151123) (lf 1144045712428351662))) (node (node (node (lf 1613957) (lf 3244321) (lf 1613957) (lf 1613957)) (lf 30239321546787) (lf 69823216705591) (lf 8389369941)) (node (node (lf 5570256915) (lf 12482723845) (lf 5570256915) (lf 5570256915)) (lf 102816082649251) (lf 125908377182403) (lf 1925315)) (node (node (lf 88520954929301) (lf 14362484822) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 6241755205) (lf 68726792478821)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 16711622839) (lf 120960776315076) (lf 2072701))) (node (node (node (lf 368645) (lf 3178813) (lf 368645) (lf 368645)) (lf 100617059360931) (lf 105015911309487) (lf 1135028616763703452)) (node (node (lf 83417800140907063963435012) (lf 16912449541) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315365933) (lf 15503843527) (lf 130307497435301)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986900) (lf 5436465223) (lf 139104127639725)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 122060287959238) (lf 69826371108926))) (node (node (node (lf 647175) (lf 3342663) (lf 647175) (lf 647175)) (lf 252227970163572744) (lf 1564833) (lf 69825364451407)) (node (node (lf 30238247673875) (lf 12483354682) (lf 30238247673875) (lf 30238247673875)) (lf 7449485359) (lf 15638143113) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680279) (lf 14966972615) (lf 8523735119)) (node (node (lf 3422871587) (lf 128658296356966) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 1117012018962530456) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 139100906021037) (lf 122060489179290)) (node (node (lf 1187977) (lf 1106053) (lf 1187977) (lf 1187977)) (lf 32438613270563) (lf 1630403) (lf 6308986960)) (node (node (lf 118209782210711) (lf 10201735192) (lf 118209782210711) (lf 118209782210711)) (lf 3288719401) (lf 129206509461699) (lf 15906726059)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 1744981) (lf 7382859856))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 88520954929289) (lf 15302008932) (lf 88520954929289) (lf 88520954929289)) (lf 3959840787) (lf 13758980293) (lf 68726792478765)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 120960574849172) (lf 8389361724))) (node (node (node (lf 9887797121271134814212) (lf 3211583) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 6715398561535624495238) (lf 140200551866527) (lf 6376087639)) (node (node (lf 117108257235091) (lf 1187847) (lf 117108257235091) (lf 117108257235091)) (lf 15906218155) (lf 127008023109831) (lf 7382818886)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 6375989323) (lf 1135037413930598572)) (node (node (lf 2214846493) (lf 139652339056726) (lf 2214846493) (lf 2214846493)) (lf 279256166205636650) (lf 999917878962077846) (lf 140203773386943))) (node (node (node (lf 9961593105864873607174) (lf 3293515) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447402149) (lf 1548449) (lf 105785658223678075989245982)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 1044953874094915720) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 128654135607336) (lf 981886983952629915) (lf 981886983952629915)) (lf 252231819058266134) (lf 1712209) (lf 61030076833839)) (node (node (lf 1351843) (lf 136355146301546) (lf 1351843) (lf 1351843)) (lf 68723570860077) (lf 51133398278219) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 139654889193596) (lf 29139809902627) (lf 29139809902627)) (lf 11658900734477227950124) (lf 423388948615217178)) (node (node (lf 1433735) (lf 3162463) (lf 1433735) (lf 1433735)) (lf 128105521160357) (lf 1597507) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702695) (lf 58829979639883) (lf 16712016041)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 114912791199888) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3227927) (lf 73733) (lf 73733)) (lf 125906229469349) (lf 16980091053) (lf 6241869853)) (node (node (lf 1543675923) (lf 10201636888) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 55531042021443) (lf 1892581)) (node (node (lf 1253401) (lf 12214255633) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 5436448843) (lf 15772246187)) (node (node (lf 12684861589) (lf 128655075131446) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 50583239802948) (lf 679987))) (node (node (node (lf 1630343) (lf 3195179) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 12819325087) (lf 121510733455517)) (node (node (lf 29139004465171) (lf 15301910628) (lf 29139004465171) (lf 29139004465171)) (lf 4094009387) (lf 56630687948871) (lf 59380406452260)) (node (node (lf 119307817394325) (lf 16643981329) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 15906513101) (lf 8389500973)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 51682885648454) (lf 16980353213))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (lf 26940786663461) (lf 12819341489) (lf 8523604055)) (node (node (lf 117110136316053) (lf 11274616839) (lf 117110136316053) (lf 117110136316053)) (lf 15906218149) (lf 15638143175) (lf 15638257863)) (node (node (lf 102815008792731) (lf 136349643374616) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 14027448523) (lf 7449960551)) (node (node (lf 10805813401) (lf 138553095848026) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 16711885015) (lf 2072825)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 12685107381) (lf 122610379350171)) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 6789194545579406164104) (lf 5033746499) (lf 1004422578034032798)) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 12175328519692063703115) (lf 60480388161610)) (node (node (lf 4093911069) (lf 125356405981236) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 5704933395) (lf 1144045712696983726))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (lf 8412526040113556504708) (lf 1564735) (lf 68725718605901)) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 13758931139) (lf 1925351)) (node (node (lf 252215324504653832) (lf 14227767313) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959857203) (lf 5436448837) (lf 8389501035)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 121510599237829) (lf 16712016057))) (node (node (node (lf 11342651529) (lf 3211569) (lf 11342651529) (lf 11342651529)) (lf 100617059377319) (lf 17114325175) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 15704563818) (lf 46731190542357) (lf 46731190542357)) (lf 7315267629) (lf 14430036163) (lf 15369543845)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 122610110881991) (lf 8523726942))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (lf 252227970163589156) (lf 1564857) (lf 52232909938767)) (node (node (lf 7822230220957683957892) (lf 12214255623) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719403) (lf 14564237449) (lf 15503777959)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930791) (lf 13893198023) (lf 8523735143)) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 14564368537) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (lf 88253503491431971867082756) (lf 103916399665325) (lf 122060556427418)) (node (node (lf 270353) (lf 57349) (lf 270353) (lf 270353)) (lf 8560118009301034123400) (lf 13624713411) (lf 6376104017)) (node (node (lf 100615985488019) (lf 17046683655) (lf 100615985488019) (lf 100615985488019)) (lf 16040583343) (lf 129206375243971) (lf 60480320782378)) (node (node (lf 6241624093) (lf 138550545711156) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 6107586627) (lf 7449976913))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 69823216705583) (lf 6241820701)) (node (node (lf 3025491222364862709779) (lf 12483338298) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129205167055019) (lf 14295867589) (lf 1925283)) (node (node (lf 84122774184073) (lf 14630469649) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 7315497029) (lf 59930565189709)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 990910679573102740) (lf 68726792364093))) (node (node (node (lf 368669) (lf 3244349) (lf 368669) (lf 368669)) (lf 127005338427555) (lf 105015911309471) (lf 1135028616763637916)) (node (node (lf 83418980732527781374738436) (lf 16912523388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686315) (lf 15503909063) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 100065759117336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252230719546621972) (lf 6376005711) (lf 139104127590605)) (node (node (lf 14966841503) (lf 128657222615126) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 999917878962077846) (lf 17114718431))) (node (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (lf 97318121824421) (lf 1548473) (lf 69825364451359)) (node (node (lf 47830433718291) (lf 14227767303) (lf 47830433718291) (lf 47830433718291)) (lf 3154468903) (lf 1044953874766020804) (lf 15638257893)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 16040714439) (lf 8523735087)) (node (node (lf 225203073663139875) (lf 136354877866086) (lf 225203073663139875) (lf 225203073663139875)) (lf 33539064504365) (lf 1794139) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 139100906021021) (lf 1810525)) (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 58827831877675) (lf 1663171) (lf 6308986912)) (node (node (lf 6715326495144419672198) (lf 11274616849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288703017) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 14832345243) (lf 117659958689846) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 51132995625029) (lf 7382859824))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (lf 56628003266595) (lf 11732412989545260630046) (lf 68725718556701)) (node (node (lf 84672462880915) (lf 14362386518) (lf 84672462880915) (lf 84672462880915)) (lf 1053944579064422562) (lf 8412670172895966150788) (lf 7248584772)) (node (node (lf 119307817394327) (lf 15435874321) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 14832738507) (lf 8389501029)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 1761367) (lf 68726725247036))) (node (node (node (lf 1286289) (lf 3277119) (lf 1286289) (lf 1286289)) (lf 8486285992611741450374) (lf 140200551833775) (lf 6376087631)) (node (node (lf 117108525670547) (lf 1105937) (lf 117108525670547) (lf 117108525670547)) (lf 11879686309) (lf 8486466157489704943750) (lf 7382818854)) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 7449731147) (lf 1067481769849749676)) (node (node (lf 2214846489) (lf 125358956118106) (lf 2214846489) (lf 2214846489)) (lf 279256166205636634) (lf 122060220711062) (lf 140203706269886))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (lf 128104984289447) (lf 1515697) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 14630469639) (lf 47830836371475) (lf 47830836371475)) (lf 7449468967) (lf 1044953874766020744) (lf 15638257833)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913847318) (lf 5436465229) (lf 69826438291535)) (node (node (lf 11476983971) (lf 138554169589866) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 51133398278171) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2462266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28404e8a391252094c1d8828e947312844a08b4914711fbe44a87ee9693028c04e86ff09ae13ea5a3c07d10221fb442683209473250410280a1013a28e411986ff052528e649a820509422d1c07e891d07922d223f8c7f1094e28e2518ca3100f92d2e1fa8484968f2d1c48e8b4907260f0c1be832d12492d26050809d051e1ba414c4b47926a028c04e839f06fa1bfc27d87a70982172a5a2c0fd0b952ca65948714968703f41be47f7928a1cb43b38265040a237444f80a1013a024c35f86df0dba1e743cf823303da1224297855505960a3c5a18393124a085c1e183ab107220ec41f891d12521fb43f887f716761fac3ff886b001e013425580c5025d2d0e13288dd113e028404e80930dbe1b743ce879f04661224297828f07262d0c3f887ef100e219c007805d09560ccc064858f06aa065c2d44b4385e2024c427832096830cb41bd4b3f8e2e1c44296850a967b03341aa4ac981a22b2259dc8dd113e024c07a80f914292ce611986de966f196c30b4b35900a0172599c7e312a12cae32d866116552cc639787b8965f1624596c0d10b512cae30a893896530bec1524b278fa210bc1f54a298fda28a2592c0d106a921de44988769647125c29e84be870b07e41c28364953710a454d4b2187620e2258fc549097d28de3258a36963310941b14b118bca176a587c24905292bee32e869e95d310d456a4aa78cb61a7a551c5eb0f652a462f987b2950b076c0aa481b81e62a44468881b01fa22c454283a5115a2aa42178afa953f01f421f885f902e223c42f4a85903603f445880f3150a2364227802b004e0e2c1c883b104662a9a542cb11153e22b240dc0f31522234440d8a8511620e9454fca81116a2bcc22183b1072222a41198aa2950b2a4446883a51565206e54888d1150a22c407988ad15520ea440d83a7115211ac5448a9e90372a1445880f3115a22f4554844f11b210bc01480270fa6206c0994abd8aae2ba2443c893110d2a1654888d1117a03cc54288d50fc623641cf8029004e04cc40d87cf0ede1da446486af11992a1654888d1073e22b4079889f113200a4013813303b62c3c46c8abd1172178453684d30bb2135c3ed86810d162324460809116322a1445483f5077a2c761938484957b00b40148abc9637103c1b04b19847a2a8a587c7cb15222b8e3da87e8903700b4014865b0d3216b445c85e10bb11fee03e87fb10352a4657180fd116203cc5488b0e962f0fec1ef4a9195222b342f688b895230e4c3d98a91115a0e844548703162b2a244624a9187261ecc44c8ac714d60c4c548846b06c207e437d825e961f2b8c07e80f3161d2c4e2c8865d0c092c46554842f15a92c3e45887e70fca0ed446a88d915e6199c45a8b11161e22b2588c02b14d12c3e3f288d915522c3621787d2961705dc30e4b098f4e16aa571c8bd0bce22f4079802d00521f9c46a8ae30fca236453185db0cb6135c57f88c88eff1dfc3e74b078cb6177a2eec65b0bb92c1632d87d296070ebc3d94b0182ee0fca57fc76f0f9d2bf6212836095f72b5446c8af9889e2aa257bc76f0db92bd63b786de95e7110c1c54af188b20fb2577c7810fa12bb6189809095d719ac3518ae98ab21f3a573c66b15752b961e587b295c72af445c4ae18052009c0994adf896e16d2415c89310552b76344809095b701f40b28813105b22544164ad9882a0fb256bc73f0d812b5633387d295a70e2c23b83ec95a3171c2b187ce959f106c1f64acd805a00a45644acb897a01c2564c5890b552b1e1d7838a958b19fc561c51f0c392b063ac8070957f133c2ed4abd8c6a16b255dc7750f9d2ae632d87ce956f11ac1b04a6f805a00a45374ab58dea1eca559c02b00522ac61968356955f1c1c5494aad8892286a548c70715212aae33087d295530ea41c54aa784e222a2552ca7f11592a8e015802704e12a8634185de953f231454ec22706c12a6e213807095330eac1c64a958e0e2a5254bc4c10bb52a561e58a938bce1eca548c3c50f652a3e1de822705212a363b787d095171c1439f88c4951300b401586c2950f1a042ef4a858fc62354541c6250f792106448884095030cbc53fc02b00520d5a53ec4d714d929ee25d850094f31dd43e84a77898e171c2b286dc94eb2054539c89110e519be2c8866f098e171a538c4c10db929be2c585aa94db17842ed4a6b875e0e32534c32f07f60d4a533c7450e8e0172532c42100e1298e2f185d885df0bbc1524a6190ee224c4324a5f8f1615dc0484a5d8e5a1c4252dc7350e1d296624f8a578d66008a52ac16f02ee05d452a8023055e0ad40388511012129560b781750a2a146c03882ab0121294e2a082dd00e1294635586ad0045293e15583ee949b040c0808a14949703042d44a4988ba1a2c3ef4a4781820d5a522c3ed03ae185a521c1770c2d290625386be947f03f41bd4a3d847a0de251dc6870d0a024251cc7ef001d288e0078215144528de3248070946b107c5104a338f0e1e140484a31902628be02e8a2d8fe2201a515c7670dbd28a63f5800e944f1ad435b8022944b003c511c05d0fd6224c4024a218eaa1d4c0384a1f8a3e287634286149437103c1f64a19886a1f4250bc4d70ba9285612082431427003c03e87ef112a204a508c81300f9283e1db8154941b04542ed4a0b81ce16ea504c0310176066c0bc807f00e1) (q (ReplayFast.packedGroup 6 0xaf2439cb8d0e462e1443988a311c22e642ef811b144e2d945284b999282130436e876f166521ce5c284d70bbe046c52b4723970a228c470861f10e6253439185d902362e625dfcbb712792e665988a2712891c8e439894d0c3e1c8c4a08b3117311c8e4948bdb01e621cc4a68b850c3e17545ea8951177e29c43b287df085e0dec19a872312592efe02f8063177e19625eac4c11252028404f876f0f7a1b8c3e88a1907ea08f4217892d12422f545eec3c909092f6e5c285d890e72e142ec87e312a22e14439811b0baa130452b8bd995ee25025ebc42f0fa121ce49487e312a22e14050809f010201fc45188e10baa21cc1c9839d073e0e64490891d124a1094087848508c62c6c10e849d004521ce4398ba58fa22a343b48b99128121ce49480f3102a191449880a1013e187c2178435125a10542428bd5021e2e94439837c97ab01fc470811f179702f41f64ba5821e0f24490823d14ae2502439c8a311c21e9c19683350b52249449680c108360d9c24e81fd004520565c28bcb0c3e24e45ea8b330cc22e9436c8a17126a164433088dd01261f3c3bb87750d3e1f4c0d9807d102a224443985c70c02123c2654bd580be018c32b4bd38c3e2eda5e8c70114f7028c04e8a7a979f1cb43604bcd902a01f25e5c93900be018c32986570bde2ccc30f85e1123a24d456a86610f9e0c042c888dd01261a7c34e81df157a01f4409889510f218042e38527091e2dbc2864bc980fa205c447883703c51c8e22487229787007c0bb8b6894a3294449e4bc18c3e1ee2391cbc3170a020403f806100be1f7c1f583ed178205ec00e8722978305dc5e04bc78e561ee25e1c7c7170a020c031805f1786195a5e2c73f0d7d2f0e3ef8bc1003e05dc30e83f30e4a148a5e0c083010223844518a57144e1e42391c72305792e1630f8b85129a1ee45db872f127a1aa44a24bbd87f61ef25d8c3f50f792e165d88b85010601fc322868e9777020c03f8694976f1cfc3dc4bb19762020c03f86930c1e2ef449489510cb62edc23784770fa610d45dd4bb797622edc4a689510cb6187c050809f0fa61ef42178b4a977f027c04e839307320e7c492891d0bca039c0ab4bbd97622edc4a689510cb6187c050809f010601fc3e987bd085e0fd434984850c1e0ea449283fb17770fb44964bb9888624b25dbcb85010601fc3228692976b1d9c36e4bb38f2e1a725d8c05f00c61a043f18656975f05643024bab81822eaa5d6c0e106cd2eae25085ba9753084c3604b8580c6017c5c28ba10d02194a5d3c72307e52e9657f8940974729c427c4ba192a2196c5ce4b9f8e561afa53aca7500f92e7657f8b9b92821f3c3b48b998d5e25125cbc0a3013a135c37d85e709fd2e560688356972708f436f4b91822a0ecc0aa4b8f822a05525c6c06300be19625c5c01d003e1ae25c4c49d093213ea5c3c0a3013a020c47080631146137c25f84fa94af238445186b114ad2e16041807f00c6017c34a87e30cb12e0e109835a9703130427c4b7f81fa17225bec95116b625125bdc5890b4d2de61dc838c96ef0fd43e44b758b1216a25b8c7e512a1201602e850b10ee20125b7c7690f9d2d965b2835d0d812da6291861c96cb1cb44a24b618ef21b725adc769154f199c3e747f78b1218d42d447eb866a0dea3e0c41512591efe3bc86de86bb25143fb8921042624943df87eb154e0fd41ae8425129a1cd435f8b6f0f812d3630f85bc954f1fdc49087eb0426249455383bf12392a9e3fb8921042624941028367154e1fdc49087eb042624944a280c1169a03f45b04b558b2628a25a8c65b0c292d361c9812f025a09a41d4892906fa1e9c2e486670d3225443f18b3112991fae3fb89210426249410287eb06c11fb621289248fd70fd43fb8921042624942128b6912891efe4a287f7124208441048213124a2d4455389310e6e24c42c485bf040a17d43f585a70b521af4060836506ce2d341fa87bf12991fae2c488dd113e024c31a8637129a017440287ed0fd62d345aa8361094e106c007892d16b30cf43d44b4d82960eb41b38b4d12512a9e3fb89210426249449a8b59077e25145b88931154e253439a8b4f8c6a1ee2553c7f71242084c1088209126a2d645b88931123a24944a2808300c6017c4518b5b01820d74076801f014a02ec291873711ba227c0498b4f094e003c3f587ed100a017431b81e10b52162c49c8aa70c392d3e35f8b4f0e56187c3e44b5b8fee248410989250d762d94212806300c22d6a5b2c7f71242084c492820516c92dce212836696e3178449a4b6f8c3e2db625085bc96d71cac3e44b69929a2d9e39a87ba96cb1f1c1b34b63847a1b825b0c3a912512d663fb892104262494102894516b2253439a85e112620d841fa8b5f8c6a1f025aec58d0b1e28925acc7f716b224825adc75f0f912d661098925040a2bf239bc73716af12a435f4b4f8d7e16b42d38737169d2d464a28b5116912d3e2c68b4e96ab16242d58b5381820d925a8c7f71242084c49282090422081446e889f0126017c45185e7126a17b42f98931123a12a42538589169e16a431b805d100a1fb43f5800f014a03b41b283af12520ce43d44b4f91ba227c04980c5019e28925a6c41b125a28e619a87a88fef0814050809d0fee250451c89490dfa1ec414c4a39947225145a4c72d0d7d28e63fb8941040a) (ReplayFast.packedGroup 6 0x291e18683f285170a2c4e386a711f2270414589c709ae24c4523832714a2177c32d8c53139e31665b78c578d5e2722629c7d70bb92946523847b064e270414589c70dfe135c08b88f914a2312a56ec23306f9294647c89310bd2013c08984ff012215ac2ea4a4793820a2c4e386ff11f224c45238c570dfe135c2f4804f052e13fc12885db0baa044c2b58090948f27144e0828b138e23e449887e3139a1cfc52886ff09ae17a4027829704a217743eb85d4851727045238add051530b612086de95bb1c145498931117630b418d832908f62b744e7876f0f3e1cac62987e895bb23e449887e315ba27343978c2f8d522722616c705188a262408b899d065a2a4c4e58399185a30bc62bca931262315c3f44c3596de2722617c95b0e0a2a4c4e58117133a31144c48399065a0f4449788f712621f2c61d8c4904660df41bc80f90dbe217e3b8877300fa217c2204c2d8bd2013c0a981550182120c1ab820505310a2e6168a47138230bc1458c3518b2273a62dc7790f9d31664e2893111761dbc57a823318b20c6c194847b0f3e1cac39f8c53139931664e2893105220814360873f139a315e20a8c3a98ab0acc1f74c35938a23e449887e3139a1cfc360820515ba0a441198c350dbd2b7618d83270f3e1d942eeca4915ba1f7a145c9c5126222ec14589cf0ede2bdc26085dd09ea1fa461b84150e5630ec1948c538f9228dc628c9c3189f19843e74c4d85720faa2eec9cf0bba1f3a145c9c50fc6273439f828b14a31f8c4e6893114a230ee1f68c2909090a2e145873f187530fe38387b2948f27045238c3e94cf201c41d8a67043203341ab4a478e0a045c4ce8c4513120cb40798a4712b60e5c1be8233189223e46254a47988a262438285e9009e1ecc4e58399065a0df41198297052a120c1028a4702ad312e5e5811f039a0fb2624c3f508f6311a622c227163530fe4e28c2f187e30b46224c4786a608141484c45939e1dbc6228ae31399311620a811711f224c445d8bcb023e07340ea81c70f9e12143308329138628dc30b4c438ede30da616c9c5187e273c61689c09883133c2ea4c2d8bd230b261fc117133a27043f189cd0e7e1b041028c3d0eca1e7c36f831b05e208cc6078290987b30cc3ef4c3b986a30de360879f0dbe081461b4c398d021f7a61bc31b04660a3a619c7e31866273261ac7650fbe30ce34089c3186318945db4c2f955e2702616c76f0f9e196c2ea8c2b89822bda614c1c5033207a2613c61f1661309635f879d18471284610c57d09f130663cf820506360a3a528c3f50f75289e39f87ba822f045c4e083b1071208cc12989c715e6047447c8931049e024452889cf0dbe23e41d8838915e6046c45d8253138e1de45134a518d12308a08bcc19139e0ec41c48253138e092c127823315e603cc47c88bb1842073408b8af107e610445284c2191f224c40488c2118471f7c3b286de9843196c34285c9183f16444e14c1987620e2460c8253183b1dbc4e34c1b8afa13fa60cc3b10712094c4e38c1796720e2260ac3930732262420784848ebb01f45f787fc8eb71d6c037875c981f1f8c4e68765125e23dc60789730dfe1c144e389c50e7e1b0435f86dd0f3a1e7c244855505960c84609c4c918232134437c89310dd303e3b2823d138e1bdc4e2873f0f3e099c3604c0d84a60e22513ca271391302e19a843507bd302612c8390980f01b4035875e97bf18ec5ef87bc980b10f433d87d2850f193c3268070850b0a1c14285009807199435185550b8d300623b846b07112ffe27485da97fb0d941b081a701d92fee226811107152bb60228aec97f300c401a85ba97ef0cbc196899a97eb178c2dc4bf3922202425f8c1d30bbd2fbe449881097db125c2914be78bda27925c2c031006a16f20a7c4490fbd017e49e805f16fa20543918645126216242df80a3013a187c2d3814f094217d427c84c10b8e199c599414f92821c8c40a864512621624051809f013a187c2d384a10b5203045c284f9029e13045f34b858d5e2d9202fc723102a191449885890b7e2df449e8b8511ba024c44f861f00be17d40938bed0b4e129c2d486dd14ee1b842e585c705fe29340538669105301f40828817111e20a25f6c4c1102a19145be87230b7e187c5c2805f0bea1b6449885890146027c04e87e312a2199c2d385c9094203cc27d85a9018205341e4870897cb0cbc1a9405f927a24c45f2805f12a12f9e07985ca80bf1b642c485bf11ba028c04e809300fe017c470889f0106169c25084a717ce13e453b86e10b96137c11980f3149a007c24d89290c3a05e45f4c45907212f962c486670b4e12845f385c696fb1f9c5be4bd1865a28fa5c6c7350f712df65be894117a22e325cbc2330dc12e364a68b8d17ca2e5c49e873f17d22f9c5f5c4a10d7d2fa65be86dd12812f9e051809d17012f962f68b8c97a31dbc5b84b7d8d5e2df25cbc5ed17a12df63f28b7d0e471c8c4a487e7172d2f8e3d385a8972f24d43918949170a017c03186590bc617543f28951172e2f662608bd897c3178450b4bdf831e1a7a5edc77917252f5607083628e471c8c49a4ba5803e02f45b4487396622512391c8730bc21c8a5ccc7ab0fd121ce4398929171a2e645d28b328e4f1c9c1f94b99902a020403088a311c210bc3f18951086a24b420a83ed07d605dc1018a51944e))) (q (ReplayFast.packedGroup 6 0x3a42fc76f10bd293601d8a4c942b00f450a4ad388b22b4a623c3cf188d2fee1d98bfa95670e645594a5f808e297a083c03b020d078e04b81e281af00a406b432181320c8210bc02b042d08660158218821300ec084410580760412123c03d048d091601e8244899300fc26444cb807e132a256c02d095912ae01684aa8097009c025404d804e013206ac02901a931de3808a9298cf0b646334c4587822c6a58fc3bd1889161e01a8b1e89bf011c26f432b8146161a075c03101d503b601880ec81df00c407742ef81420caa028c04100a10b0e16182ee83d3027c0f4411f8086047a090c0430241048e021812284bb011412e412580860492078c03101e108c6019823084c301141304263808a098a12fc04504bd12fe01a84be845f00cc117422d806608b2115c033045530a604f8c2898d300c46344bed8a7a2fb2591c035164531d610e8223057931ce027815498cb161427c4c498a3e185208bc1170892273c21787d118ca045c2248c49139d31c628f857a98df19b45a34c65938e045c22489cf085e2a32630c27b09f5312e21d87d0987b013c0ab4c378ce2270a619c1d107d93096395879e98370acc1f54bef97de01f260ac2dd05792ece2be86a2960f18ec533c4030f7928ce18082ff06f121ae21e885d8cda1f4a409c19506a9203602e888b1019204633885910b8d201e4e487ef8e5e1eea36dc6251385177638187b2851b1fbc007428b911621aa08bc117133a0a2c1de8989065a0f244ad8393051a271438285dd01fa0df41bd8807139e2a9c11987650db5201e1458393022e26741e589cb077a262419683c912b6177407e837b06fa16fc14689c507a21f8c4e685f510222714403832d01fa0dec1be82fd138a1c14132892f117223dc61686dd09821314263881316fe165450a81b318c2306c35148138f9624bc45c866908822ecc42e889514cd20463e5892f11ee3194403c6a7138d177614583c912b6045c4ce83bd131211fc1c9828d138a2704403832d04ca24bc45c88f70d4e271c2ee89cf0f9e1f44336866b087601f4409881106ee224c3fe804d025e030c50a86dd09221ea2409c37d0dc603cc2608b070f9d17763f189cd065a23e449788b911ee24c461686df0466090c2ee8bb30e8e1cbc4e48a33035e299c44a8813109e01f419085810f45299e3a38a66976724bc45c8c248bbb23e449885dd0fbe0c6434082b71386272452cc6251661201e4038c15139d201e3b287e30fbe273432d8681138618945d987b8851b0a2c1c98117133a0ef44c4832d0792256c132828d100e03f41be837b05fa29646198aa7139d30ce49788b90fc6273439f8c258f3e1e743dd858308061004516c32100ba28b44274a59846603f43b28a59139e1b6e3e685cd09821b6c61b4a59925e22e43f187df139a196c39f8a5916fd304e36e87a90922132252cc7bb0f721afc20184010c72123452ac05d09562024434c89110d1201e4e0828b0796045c4ce83bd131211dc1e4826511f224bc47b88bb100e273c60a87e9189e270c52a8ab91826271c26b85df1796047c52c81cd0c39304e57a824318262bda52acc4f138623e449888bb0e5a27241f582b3157228dc30a8a550c2d201e1c98117133a0ef44c4832d04ca24bc45c87e3139a1cfc61e87650f761e7c3ce84030802160c02e8807112a213c1908c0f85e60bc41bc428d85160e4c1e58117133a0ef44c4832d0792256c1e886ff051a271c60780fd06fa0dec61289cf15ee1dbc3e785c10f5130962df892f11ee1f2c3f18c65139a17d436e873f09823092607c6ff138e0a2c08b8477079223e44e08c0f139e2bdc3b784c11572312c2ef4c138d821afc3cf879d042a122419085811825303e4e086ff138e045c4ce88f9126230cc2ee87650dbe090c6074c3393821bfc4e38117133a0bb461987df0eca303c36f4c6d87ea31ae060835490cf22544334c698176066c0774c6783f608ba548c04f02990a2e5488327065211ec1458c571389319642f86db03821732631c1ff07d5315e35486ad057a0faa60ac76f14771da462b89c685170a2c5488327063628ec4e7866716de272460a8c598d5e271a624c76918ad311e02785f302a930566318a3b91f224c43f189cd0e7e1e7c3b287df1476270c56ec6250f712a4608b899d05162a443828c4513120cb462483f508fa305419687050f6617cc4ad80fd072e2b741968c469893045c4ce8a91188a26241968705051624bc45c8931117612140ed8c4913960e646308299052e0814112823306a60d5c1be819301fa04044ad80d703ce207c03888910a4a202402e8401139a1f8c3ab89cf0f92199c30f869e98930cb438287b30be6256c07e839706fa08cc14b8049026130de37989c695232a441fa8415186e273260ac9cb182a0d4c624820504660a641be804f187703f44ad4c37944e2712548c9c5186e045c4ce828b090a076c54889cb18c20a6414b82051876273c1198af5138e199c62c4c3b8fc62b5c4e64a91938a30dc4988a91187530de61b83f5082a289c4e64c37822e2674145870713961bfc4e3848503b6318461b8c6394a2273a61bc48503b61f8c61b89cc98c30124027895b01fa0e7c0984c378e7e1b0410288f912620a3c61b87650fbe196c34f8625138628ec62fc30d07d5317616c83ea8f071e0c3ef4c538eca1f7a528c76f154d) (q (ReplayFast.packedGroup 6 0x176c2608b97072135ae08a8d669ad3359412c85df0cfe345a6b3c5e909ae176a6b2c25909ba345a6a5c76913f92bae6a581e315d5358e197835701a2340c69f8a7f0fa21f4c336866b1ab235865f78a1110622cd46968d5f83c6160c3524d5d812a026413a429d853a0f826adc58f021204b26acc2f505fe09ba3fac7d30cd619b43e88d3f040e00ac19787f500560cbc3198d579a461ea23facd4f0fea16343d447f58fea1fcc4178bcd02ca0bec1f14d5597de284459a8d2d095216b26a9cd3f0f9e1f44336866b086e35465f78bcd14222cd469684a31a9e1fca694c32f042634a46704d4f8b1e032c2d444a38b1a128c2d34d4d865e0d54065890f128e339e1bd8a3319ce041a6a5c83110662fbc6968d49957a1a726a3c76913d935161e683b512ad350e3cf879d063a32fa6a0c5890b9134fe19783f901a60d5268bc01b002e0112282c9cd1a2e199c335866d0cb614144ed89cd1a7b2f843b789f88a0b276c4c08a03139a0e8c69585f711aa252c489832f0fa2286421b89ab142234444b48d3d06a60d5410380c3019a34ec1468a2f0a0a1cc43874d3d9296244c3e88437142226045018d2b11aa0fe41e98a2f0a5a1aa44ff452d8e2214b438b4d178cce276c335866d0cb6260450183a31a5623544a5891313e234d41fc8d3d1a2e2f844fc4d3d91aa252c48987d1086e284469c8a2e9a7720b441182a707c202a40b24d398e82160c3ce4d1784262ea43c08d169a6f078c3504d3584262f92699c2130d8d221602e88850c812b6e17d8ada9a6315c45f646298c523372697c769143134b631b8633145d34ae1d18d03865e340a694c3570b47168c3614d278c4628ba692c76f1431348e103820f16b93486310858b1659347e2a9850c9a3b16342c78a289a3734343d48d198b321fca68bc6c3142214dc5174d15927e241c5184d1384262eae3618bab06ad34462f28d0f822a1762686c5970f51342e19787a90b32165c68486df0efa2f343f982a3040e07da684c23b046e284a683cbef10c9341608a838a9a070fdc10783529a0321bc4324cff807a0cbc53f823704ce1fcc5f283f9101133f631085a899f710d41bd4cf98ed2313a67bc31d0f4533d621c8437146105860b08a2499e7207c4044cf1807e10dc3e7856314ea132a677c09b012e1a8a676c9390036005c00c887c99d712b4007886c99a7334c0b14185836202bc0c2816299d310dc4144ce7904e2f32672c1e30ff220da671c03f0ab6132c007887499c30cbc3d44cdf8c66337625485a699b7263432e898a99b3270c32e89c099af20c40f14cd58b16188434e869f157a202c41b81e3030a1812669c82d142133462c885c895d71a7c57586331461333e667839d07462612667c96d073225ba666cccd0cc2199c4e84ccd93ba19744f44ccb866a0de2664c2ad0e51331e31289e4998b1a24345801a998715ac2ba84fe99832344487894712ce1a7c34e81e103be32fe2c18581146132f6074842306c532ee07e85cc997332e44b783a712ad32e61cf839d12a532de31289e8996b072c0f44cb3935226ec64d8a049963011c02185da995f07540914cad8aea137a650cca114021cd44f94cab993632a65b789a6994f28044fd8ca58ece1c3a651c1d102f1328635f89f2993f1cd435f4c9d8d7e223a64dc4350fa52d8e4c189fb16c626b264cc5790f2a325e04586948d2300cc01883648d1b1a44046868c992b02240428694992707540904c91896e13e2647c4b109f132360fe8360991716ec2dc85490cae0694278815699130cd4643c23506f93216397873f13d9320e0bc861a990318944ef4c7b92be03f44d048f191e231ec3dc4c7f8b7606a42da4c7d82360e2a63dc7bb07f618944c64c7981ce0542633c62510f9242600e890895b32ef43dc873f131d16de01880350b6d24660368178922b1ea437089118b860df2486c21314d12426070890586ca0d8c172822c91e323c43dc49018bda23f637d87b291f317b447ac7010f6523c631289b291db08443604023917e008a474c8bb11d9239645988e891af235c47248e191a6238246fc8db11bd22664678898912b22bc44a4893914e224a448c8cb1121223e463888e911722ac4454881916e220243ec8c310f9228e2218ad88123228c0484879914621e2431c8a110c501060178040806f226c01b4853804a214a44ec03318cd0146017805080970254025404d812a0132025c0390095013601c804c81232274048401b8036024200cc0190121005e00b8090804723f401148ed91f2008a474c8f10045239648a802291c3244401148df9232008a44cc90d0045225647680229127239401148919212008a447c9050045222e4748022910323d4011487d9202008a43cc8e10045218e46f8022810f021c0114085810a008a023c047004501160228022808301040114037806e008a429c8990045022604480228087010c011405d90c60172007c863001d211e43188529007218c401407d911601f2422c88b10f9202e447880a8ff3223c3fc47f5911e1fd23f9c8910fe520f6448883c904f2244413481f9122207a400c891100120ee44a887890472254423481d912a20ea40cc8951039205e4498844901f224c411459b9102166a03ec81900f9202e40b807c80bb203c02e4809901201723fcc80b00b9003e3fc800e8feb1fd400747f38fe6) (ReplayFast.packedGroup 6 0x249c48d8933074610d41bd8ccb01e608f46b3893e9a9b199c335866d1abe234448789a9086a0e5450c8d4d07ee34b43bb8a109abf19ac19783a31a562a046968d63086a23bc6ed4cc18cce196c6f38cc1123637944994cc18cce19ac32d85f7074634ac5408d2d1982354c4718de511f533062178ddb0feb238c6e788fa853b0f443fa829d193632cc4b7899d124e33046f8429d865e19b43358667053a247c45488e712fe25cc4b78ccf086a28646a78ce7199628cc0688b2d14220d5c0f68d72853b19ac33685f7065e357c1d0829d125e23dc4e5899d1a5610d450c8b3d06f6332c51980f5046a284441688230ed2059415383e2853b17dc6f68073140626a421a829d143101ce335866d1bf610dc0394d5f8cce19ac336832f1abe24bc47b89cb133a0e8c059c4351432339c1bd80b30f51357e6f686670cd619b42fb8d5f11a2243c4d48435072a28646a683f907ee1ddc6ef4d5f865e37ac6af8d639aa600ec01e838111dd354e1d18a811aa5357e1d18a810cd619b421a843711de2fbc6ca88311abd1fd61978d630fea1f4c21c84371982247c45488e712fe25cc1d280d11a7e0d5434e83f7197d33063e9843708720e8461788b9125e23dc4e58d2b167a3612617c3a10fa610dc21c8c2f1a06049c6604d87840e0d5a617cded1a9237ea3fac32f0fea247c45488e712fe25cc1d280d10b5a34fc1aa83f7185e35d63e88a8d0ed237fa617c66b0cda10dc3e68ddb17de32fc517884d0a6e0c843d047f587421fd44e58d2b167a30bc51dc7d1151a28ea617c8f7125e19ac33684370f9a2fbc6174b3d865e0fe459e4c2f91ee24bc45c8b351a8634e43988c2f13891fd62fb8ded1b0e1f440398a03053b1ddc32d85f71bda01cc46888d31292243c336866b14220a7448783a101a237b450888d1065e0d5c1038d7480e703441d0866b0cda0cbc6fd80730fea0d5a6c3c3a11a7e19b433584371bf6234448780d10742361a14ec32f05820fdc51b8b2d0c2e35cc0ac829c9b0f0cbc6a78d0306ae081c6c34dfb81a20e841978d2b15020d5c1038c13007600e40974d639ac637ec701c7cf1c032dbc3b78dff92fa37f6357897a9bf7254c32d86671bca25d26fcc66712ea37de2178dce9beb08cc3714d639ac61f3c6fa8c350ede31626faccef0f9e37c46f9cb6f0ede27f435789f69be31f4c21c83a31a5637ac540869f0d3a37be0f188330b0628ba6b1c65b0cce358c4ad8de19bca27026b1cde11bda358a6f0cde11bdb026c04b86a49bcf259c6f289d89ac717dc6b18967114a238c6a94d638cce17dc6f389d9117a23ec6a9c3a31aa6358a6f0cde10cce37ac4b38de713b137ae1d18d3e9bcf196c6f24de18cce378402a805b1bce276447d8de9874636526f3c65b1a56259c6f2c1151bc717a42ec4de1886e199c335866d1bc222f447d8dde9bc3378401680290b59378621b866b0cda37841d988e31bbd37862178de11a0a238a6f0c4370cd619b46efcbef106237760f18cbf0d490b261fe87bb05920f7267bc77719ed376e21c8437142133ee19a8cfa9bb317bc6cd4dd7886a37561bd80f30bb1374e49280170036006444a4dd182521a7a36dc6350db5335e6778d490d3e2fbc0c68cd69b9f0ecc6824dcd8c4a2ef20dbc1b7015e05926e5c61f1b8937265de861f07f6273c69a89f3065e371e1aa80c11b8b12ec2de4dc38032222a6d8cccf074a36e44a94c6b8032238253fc9a91b62259a003cbbd0c3e0cbc1fd8667000e29fc6e1893318d62fd26e1cb07065e36fc01d837b11dd001e5de86990cce196c6e18007012a24cc6888a63123603cc0984007977a19b41fd8d030c722c1c1978dbf0ff2001c417816507bd2ace55988b09b872b8445e8d11114937063e988f7125e22e46dfc66b0cda2ef431c8d03145e28446dec7770fa133ce67980d69b7717342e380b3020936e632d86671a2225d26dbc0a70b2a17226d5ca2f1b5628426dac77913ed36ce10783589b63196c3338d1113b136be1da88f89b5b178c2f8895c9b5719ac6a48abd1b5318e467286a29b4f20dc0f14da58052009c40d812e9b4726744ad85eb1381368625d86d69b2b10dc21c8d949b3f00fc6cec03b0b99366e25d85b49b332f9468182071449365e2ca80af0b9136566818a2f142219ac6ca459b801200342cd4d959066284455e81e30d45364e0d9869e9b23078c6014d8f81a60d622f5c5eb1a1d36361978d3f06aa032c0b24ad18cf22b426c5c5630b8d362633c877e9b0f128c6a4c66b1a91128e5f784a31421361665f869c9b071dbc4c84d818ed2264a6bfcbef142234b46b985a90b4e12a42538b3501920a323f5c5e90bb203cc08a87eb130935ee1088c1397de28446968c131ae616a2609c0cf018a128e59a84a305191fc621b84350872248c47588ad0cb619ac33387cd14221fec4c588751af616a43f88699067a04b460980f3132235f626b85de9af72f344138a11105a1e9c2c786c1021204b40f08d5502ca0b241f047f18f521b0c19d87f09ab719ac3338bef14222f3442a88271af61034696818f0326356c2d44d7b85aa1b026bcc6671a8135de0df837a9aeb34b45968d738b1a163c1464d7183fe0aea674c43919d1354e6818d3f040e1fd46a98439086e1f345754d6f81a6032c59a88091452200411b804b04e135b62c489dc972f04546b385e913f6)))) (q (q (ReplayFast.packedGroup 6 0x1a7429a85390f4a34cc28289398bc216e46cd80c113d60d5c53e826d01e604ba282ccef167a376c5178437087232fc34e85350a7234cc2928645170a0cbc5dd8a9b1272247c0608504923f0d5c103826d123e04ba49cc9d71a9a274a48fc0f7051a204e2c987a88a0b191428285bc8167014c03980b31026326c1d1891f150234ac04accef0129247e47188ef1a220bea461c2550711204e1d18b3d150234ac3e787d316de1dd43b7864105f62f84483464199de10dc21c8cbf1bb61a74517861f0c4614d42928539118624e44f18d33153635344ef40b387461f3c3e9832f07a2191430b80b3024e34ac5408b3d053a0d442de8b6f0eea1dbc28285e105f514162508cef086e10e465f8ddb0d3a28bc29c84bb1a6627ac35789ec86a3066c05d80ea816733bc1d180b305f62a04695809485f7367c47d40958f9e1dd43e9843708720252059c3a30fa610dc21c87cf065e0f443ba8a811a560a742f28cef11c6025666b880b102620dc660405380e6196c333805312fe280c4ec80950fa21dbc5f089f6812b196c33089e50cce276421a8a7f07420cbc1e8809480a71984039859d00a614144f3405381660e9433386610cb601cc19783d100a625dc4ba80958bc20a72029c0b30cc2196c0398d2b00a61f4404a8ccd0ede2f844f04095874a196c19783d10c8a0a7430b815907c60f7c1fa87c905f6025c04a813306a2357217dc2fb0cb6191430a8617170a199c335866d0bc223ec49a8a1110461da44eb82a70a4228840f5816d0045014e69583a5167a2a04333866b0cda19842ce84350f9a014c32088ff1bb628bc6a18d390e62220e4ef880f8d52278a320c3a5167a2a0432d832f07a2247c14e4053874a025c02980951bda04cc09886410186220c4078108923f19145c287cd0cce19ac2f088fb126a376c51785250b062a6c5b5879c915308f4665429d8c8a2e142da85b90c2e1854060819b017605e424b853d06aa023403f83f50a4628843e440b380e61fa414e86670cd619b4330865b065e22a466688ff126e02ca454c61f0cce196c19783d10c2e18540ac891f074622a448d89331a22179449385b50b72302c29e80c114120fd41ab87c904261d6449d491f8cb6185c0ac8615170a199c1e8892112ea254c68885e512de16d42dc8c0b092e14f407280dd07ea05e43e4808d1442148a454c6670cb60cbc1d1891f0746204c5408d2b0cb6187c30b81590d2e19ac336859d065e358c3e883e305f6284440c88230ed20a9c004820701ae0d5a409c32f10250a76333866b0cda198432d832f1bda0a7466688ff016725dc4af8d11074602cc4d0429d8cce196c197829d130225a44ed83a31a2217946eb89aa853b37b432d86450c2e18540ac86670cd619b432d832f053a22a44738db112ea254c688896f143228cc605880b07f20fdc51d429d8cce196c19783a3053a247e01d803d11c623ec1be8d1111dd0a761d18a811a5619ac336832f053a1f441ef83e307f20bec6ef429d8cd619b421b87cd1bb6202c41b88230a062e141978ddd07f22f941aa83e1040e030415385bd0e1614f45f680830e1e2a6c5b54075865e0d541ef83dd019606ec56d4073853a01cc3e98439086e01d448f88e712ee25cc2c58621165a335203ac7d3086e10e43e78aeb074201d445c892f11ee272c4e18d2b0eea2cf46ed8a2f197e188c34e40759a4230bc4f286370c6601d2575c7d30f9e2bac45c892f11ee272c4e183a30eea376c6958ce90c4e349a674c8f7125e22e466bc7d3086e10e43e78775101620dc1978cc119ae0fe41aa4aeb8fa62bac31086370c66230447f89371bd22792575c7d3086e10e457589e5121e251c66a4aeb99de37c2039c6610cda19ac46088ff126e25dc4e189e500e634ac6f58d53086e376c4058d2d147720dc6ee429d865e17dc14e8a3b0fa61f3c21c843715d6247c45488e712fe25cc3ba8a11105a34b46c683a519d1363664d896f0fa610bc4a983b31a0a25d46c2c5890f5133a61fb832f17ca363416283e095d71f4c21b84390f9e187c57583a119d2273449888bb117224bc47b89cb1a5630d43ba8b3d142228bc29285390a6a2a6c6a68d33138935363a687c899d30e843e9843708721f3c31b863300ea234448789470eea353203ac0d107421f4c21b8439065e2a041ab8cef1bf601d46ab4aeb8fa610dc21c87cf065e2bac45c892f11ee272c1d18775101620dc6958cc110270fe44094cc183c632fc3514aeb8f9e1f4c21b843919360cbc31b8aeb11a2243c4a389a912ce1dd45088d2d1bee0fdc10789d90b120d640658ce90b912bae3e98437087210bc64d83a31a562a046778aeb0feb23bc6cf87f49477187c197865b0cda19ac51d891f1152239c4bf89730c2e05646608953074a03441aa83f71a5a376c6c24cc191ce22a448f866b0cda33046c2c7d11abf0f8c1ef82c705f634b45084cc1886a37e44b74a3b8d2e19ac66083a11abe22e449788f7139634ac59e8a3b1ac71f346ed879d0a7228ba6afc3a10d3203446af80950265357e1d0866b0cda17dc03988d1121e357c3e887771a9b35345084d5f80e6243c46883a10cd6376c6a6cd031a593306333866b0cda196c30f832f198224bc47b89cb12b627041d18d2b0c2e05646f2899d086a28646658a3307c61da411a8a1110460a9a660c6670bee0cbc6608d4d128e) (q (ReplayFast.packedGroup 6 0x33342f285b8906b25ac30f8983074620d42fb8ccd123f17946cd483592d6196c503832f07a227a414ec5ef053917e600389831a5616744a788d9065e20d44f98cd10bf21ea241ac0070c3e196c4c18a07129e245c46c8d4d140220d42fb865f199a22166858be113f520d6093861f13d233a46e547f5800e260c1d1891711b20cbc3fa8d3506aa27cc0608835097622144b585ef0b75221669583a3167a1a7c34e81df025632fc17e82f304e520d6003898307461fd469a89f313060e8c19783550182372a3fac42f000e260c1d18d2b140e253c48b88d9065e0fe41ea891f12d622142f78d1313e612ec49c89e90c0a16442cc85970b7627740608b9706ae26b4103843108661fcc41a87f4957719142dc49398c8a366a442c00707ea260c695859d140e253c46c861f157622145008d4d1a7522161e983f9065e2b8449c88850a561c4a55dc007123e0fe41fa8983074634ac2ce894f11b20cbc55d89f304260d5c66886231012207c06b85990f51334649c88850a6a34ca55dc3010c3e25ac2178a07129e245c46c8d4d14021dac55d8623145e284421981bd135a0ecc6828cd113b92aee30f896b085e281c2ce8951129e245c46c88db1272221429285310f921e943ac831b00e2079c24283b31ac210cc4d6491f87f2260c1d18d2b122e236448f869f0d3a077c65f830105fa0bcc137821313e61a9c36f89fa923f0f4c1fa8983140e0cbc30f891f157634ee4f982131a6f1f24693c72b0d81322e2f085b89577187c6a68a0115762b8638b85fd0f512aee3b38a698d4e27ea48fc61f07f20fd41d18d2b140e16744a7891711b20cbc49c88850a6a14c403986a30f3a1e944f981df0602353425d8d9b140216f42f0876b0182277448f8a10926f03040a945eb8be623d2029c7450f39001e2f5800700a62bac4b94053800e35d4003843512de014c4a98db91c05014e0038053086a25bc1da81271c06196c330866712ee34dc4ba493390a2246e19087a2800f17ac029800712362bac49987d30cce196c6d18395160e3702499c3fb065e1f4c49383a112662c1c45c88f71b7d249e1d08b24923710d448d865b0cce249c5de86351b45249e499892715d623da499c92f0c6a37b2493cbbd0cd618e431a88b91b99246e58383fb177a1eec31c8635117224bc47b8747157633d247ec4bb0b7523c62c985c6800f014c2f583fb0f6a0cbc47e865b0cc2001c66685e311e229a44af87b31a22322c4d080c1072a0d52478c661126e23fc460866b07422c1c4788dbe800f1984570892712360e54003491b9a8a2ef43338dad0cb624cc48d866b0cda18e431d87d107f61ddc3b78a110f661eec3a3873f1a7628ba493c6671b5a196c21a8d451266249c5de493391c623bc68888fa924f10d421786670c76196c48d866b1ac6376a48dc91b124e34444994ae18cc20e840038ae11779335e04c87a295c30e8409386670cd6196c30f86390d322b8466b8dcd1a4e23ea6e6cdb11bb5335e693893291fb17ac47e8cd71b9a23fa66bc7cf0eea1f4c2f588fd11e30f445de8b0711e218e43128747118224dc67a4a69879a37344af48fd80a617ac53488fc997f026c65f48fd99361f3c6a28cd711c61dbc47e89069ac7187c31c85b91bba03046b18a2e9bbb22c445e8d051149335e64d8d450fa61f3c3ba876f19ad35866778bc90d4534ee46286f51191335e21b84390bda2404464893f17de23d44f583fb177a2c1c3dd86390e962cd2534c0530bd617dc3e78c9b0fa6335c49388ef16de1dd45344cd78f9e0e841da8cd694d30e8453482071a060fec1978355086e10e45838d3b1bb5335e2f6890111ea24343b789ea8bd7014c2f587e7130117ae0298cd70fce17ac4e64cd5879a23f2660c0f31a8130be2c485c68bd723544a5891319aa19b43358c2f12d217ac4d5839514321ddc6818d3f1ac130be61787d10ed23302617c0d10742199c4ed832f086a30bc63b89f11baf084c1ab4cd599aa1f3a6d9c871099123f62f988fc9b3f35cc3d44d5d9422202c69688370fe92a1635180f31509335e0298cd71b3e279c3308c9b0f9e30bc6ae4db187422cf46818a2e9a7b15a41954cd799ae367c56a89db0fa6196c69e87d09b3f1f9c0294d9587ea2dae5b5879e9b1b328c30d4cd799ae014a2f5c65b0cce17aa6b1c32f07ee36ca6aec76f120227e26a9c5ed1b35335e21a8d5319ae196c33387e7135625a42f5c5eb13b5354e21a8cd70cb6199c09387e7185e26ac4ed8d378bc6298c2ea87b30236349c32380eb09c616ea693cbf519d30d4430b4cd78f9e1f9c66acb6f19831dbc4ff86af13f1025604a8614985f0ed4605c7e71355014e571805295d718d45de4adb8c6e034c5ba4a7f9a46167c2c1869c947716b42d586331a45282634f869d036237ba49cc5391109190632285e50b72037407285b5170a344433f81150bb61254320804680e70e8c69a8d3307ea2daa029c0530f9e01cc6f942fb8a1a182a059c62702ba1812039c7e900a61f3c0398e00812b074430d407380e6014c05982fb01291fd665f8d36812b0e8c6958a810fa610bc64d87f501291906651861b0d6e2fb2282c5350d390bee1d18b3d150234ac3e787d316de1dd43b782fb0c82242c357890685f70cbc3228505007200f417d827304e2084c49c45058c8a33bc59e843708720cbc6ed8cbf145e) (ReplayFast.packedGroup 6 0x329e06085aa972f00e401e890315c7084c1384ac18136335a53fc4371b7928ee3ab8ac0944f00fc01d85ca942f0cbc1fc8d8e8fe312a43a08d32820b04140398999142e196c33387f1131522163208837166a18e43a287b8906f18ec1ff87bc8fe3179c2ea85d909ae134c26789910ede1f442178435130a0ed408e811b1ba6230c44a47eb90d22022320c3fd053b1d1c3dd410595c601cc4cb87e70209029e19a837b19ce163c05380af1abe16a2082c073132a265c14e898912da26643208393199e0e741d389550fe2255449188eb0fa61f3c2178439086e1dbc3ba8bcd1a0a209c4c58d411b7604140058cf08c8301cc4cc864112aa1fac21a8985110a1fc632d86671bca262a3f5c7d315aa196c3f5898a8c8301cc4cb829d131226644cb896d110a20dc4c78641143234e43e887f1063e1d0c3cf47f18cd6248c4758ddb086e198433688ad182628bc10480cf1ab61fc241bc8850cc22634335866d0cb625b449188eb124a22b445786410fa210dc3538991110e304c1608a37106e1852443c2370dbd20de49288af063e1e7c39587330f92264c28c8a9a8c831da441b429d80e626641e8829d12aa221c32d86610cce26344c58be10c8226446928984853b01cc4b6829d131e248c47588ad1332049c51d8a7f0cb61984333898d131619145134a7f9a921f4c3e7869d0d3e376c2c1879703c223b45174a3b80e6266430f8a170cb61984333898d1316289e30b85e106a22aea50bc073110f2664442c7cf16de20de3b789930d5e264214ec073053a26623acc61706a216f214ec7590c8a2634330829c8eb312ec69a898b0cce0a763e7876f02bf1a9c4c84073800e01cc1fd815f144e27ca0afc98302be281414e83a112d60e4c2f5429d93060a7448689f2853b0a7457589ce853b260c0af8a0507f60cbc1aa80c10bda23f20afc3a315d63722039c007140e1f9c0038983140a0e8c03989cf02be34a44f942078d3a06d4352415f800e281c039815f130628144e78deb1a560cbc3ac861f13060e8c570870b053a081c3d4429d8746253c48b88d906ae0a742d485ad0a6e348a41ac5830a6e1e72103c0d112d6196c4a7891711b216242c5858d13ba081c41b85831ade20d241bc9dd12d6196c35281b503c620c4443867d0ac2159436e883593f617a450b4207840e348c68e8583106220d23acca07130637ac69583a3065e20dc3548a01110a0344065896b0b421ea44c1894f122e2364197858d0f921d641fa87311b3122165bb8354906f260c197872b0e9a280414e80d1019625ac2d087590f5120d635281b503c51d6632d894f122e23642c4858b13ba27a430a85031bca1c5438789ad05420a8c2b284a3038235da14ec94f122e23641ab8a3b053a16a469185290d4e329a14ec59f0f51057e0038983140a273c14e8deb1a560e8c4a7891711b20cbc41a87590c3e18cc0af83f51aae0d4a3acc96b129e245c46c8a090d3e1a740ed85830bd21fe441b81e303660dec4d683b3022a054406083571a4616a20afcd4d140225ac6f58d2b12a2253c48b88d911b60cbc3e4872b0eae1d6403881e702be03040d6815914fe0a8c44283e294ff168434e8583166a34743d445a18b421ea2442c96b129e245c46c842f172e26b421884331a861dac6ae415f9bd60e8c4a7891711b20cbc0af4835939e27743fac58919c10a766f583a3129e245c46c832f01a2057e1ab8a3b14fe1ea2039c007140e260c50283a3065e0a740398cd10cb6001c502898307460cbc3fa896b02be33342f28d111baa26b23fac007140a1fd432289e90cc620d23fac00713060e8c25d81270cb60cbc2de80c106a20d541fa8d4d1402185c66689e90cbe198c4424073800e28144c183a3140e0cbc039896b0fea27cc2f78d128feb001c4b58983074634ac0af89e90fea12ec4b585ef0c3e253c48b88d9065e1a742c185bb01820d541ab83f9040e346c40447f5800e260c4b5815f0fe9247e25d8d348feb001c4f4896b063a247c4ee431d865e33a20afc3a312a2236c197815f0c8a0fd454d8355097a1fd20afc64512a2236c3e487570eb201c407285ef157501ce0038983140a0e8c6958a07122e23641978b3d02be27cc109835700e6187c34f869d03be04ac65f831d04e901ce1d1832f04260d5c060807282bf001c50289830746281c19784bb02be0fd43e38d0b86aa1fd606085bc82bf001c4c184bb12a2049c028829d0fea342c0af81df03861a7c07d861f1a6a2772685c8d9129e12ec48b832f1a8a187c34e857d0b0233a44ee85e10d5213e450084d71a1627ea6a2c4bb065e34d469dcce913b934d62f085b499d316443d447f58976049c50389e90c8a16f46a687c906a21d5c30b861b0ae217e63558522853b001c50289830746281c19787f5053a34d41aa89f3018212ec2de85bb0c8a1784666429d800e28143fa81c10cb6260c1d18d2b140e253c48b88d9065e0f441fc85f9106a25ac14e8ccd13d2344432f89ad0862377a14ec96b0cb60a7241ac007140a260c1d1832f106a33464f9821306ae03046688ccd0bc22eaa668c64500e72db40394835800e049c32d8835199a27a432f888515c31aa450048859306253c48b88d9110920d632d86450c2e0d446e245f987f20fd40e0800713060e8c695859d129e2364197861f0bf225ac41a89f3042633441ab85f70182))) (q (ReplayFast.packedGroup 6 0x1b7c3d488cf046612441c48391076603cc4498e650f3e1c3c1358527025e02b467f4dcb887e005400980111cf6222c71d8e47112a029c2278e7f0f3e0c7c44380a711360054009802500221aa436e86df119e08cc13587110e1e0e241c88dcb091e0ecc07988490fe6224c061812e9cff005400980111cc939ce00a801300221e74732ce731c4910fe73d8e47014e0dac450889b11b61dbc0828a8d0f9e070473e843f10c2399403e4e7d85fa1b7a71dc393074638ea73dc0a707621c1400a801100261a9c4488035005e00cc36b82990e561aa418d88cf0ece1e7a73cc3391cef163c3d44e73802a004c0088e729ceb106c1b34e738e5e1cfc44c86a9118d39c631587bc9cdf162c31585a89cdb116c1f54e6b856e0fca734c5d309f1399e41e82189ccb158436e4e53856e116c1f94e0b8ed21f42703c6fd0f65380e1468d5c916719745bf40a7802a004c00880a711a638240098011002a029c46988b31c0623a2459c0130022005405388d31c16224c4598e4b118e394c46d8e6100461c042f38e069cc3199c6fb4e0b9c96231c05388d30be6029c46983cd002200c4017815302ae079463b8124827f17cc7038d751c15029e0538031006604fc457840f06cd397e3b48a5c827f029c4598e5311b600540098011027e222c72f88c71cc2398e35388ca9cc300540098011047a1efc1814e5f87a239741098399065a0d5c1a98ba90326228401282d50816216c3a0880c9cbb1cfc5d44e1d887a0dec0df87d29b3f02a40b145a38b461ea209fc13f1c3a367a72dc32d0f510a76200829c9c9f10f407cc0f906f5367e09f80150026004472743038d52226209fc2651166029c72988db002a004c00888d7027e224c0088013002a235c20a83d1006a00c418188e91b3e38c443e8b4d1c1d38c601a80311c35383e33087d30c0a10bc0ac83ec9b3f00d40188015002600445c285bb0c8a21f42c88e3086070e6419688a1004a0344592835705a229e418186370c660b22181c86b05a2352418187fd10aa367c0f0840a9b3f013409943039142226c0128d1d17de07b40f7843b181e28cc1814a7981a222840128b2d0b56065c29a82c988161fe442c413f879222cc1cc832d006200bc09f814d0906004c0538415116600bc019828f053208cc1bc842f07d60c3437f8262827f0f24053841511660e64196806700ca00d40178013002200cc079837b06fa10bc11983ed07d60a3c0e68305024a05ec15e80910cfe147c30a861f0592076c09f86a50afa134c27c42c9806200bc2f48156814f22cc72988b70592396c6cf88a711b60054009801111c2235c71e88950732383c21a88a11136009456a885d0fa229e40534e0f8026004400a8e3d112a0e6446d8435066a00c401788e9000e0f241bd80f302a6179456a88be9b3f0054009801111ae367c70788e89b3f0044009801511ae38f400a80130022238444a88db01a20e7c21a83351142226c012835719361f4453c837b06f207b40df8a331b3e2842707c8db006a00c400a80130022383c64d4e5b8022004c00a82c91c1138ae31e87b8859322dc00a801300220b2471588948593394c46d88b7116610d419a88a1113600c4012803306ca0d9c1c983f50f7a20dc16483dd10d629e41bc8639166a0bdc5f7446586ca11941b34e598abe395e245850a9cab2ec41f64e538022004c00a87e311ae394600a801300223874727cb3111321aa45db88c688d300c4017846908ca05326c9c6691b25393608185c89c9718d45db4e498ff221642024e47806200cc1b28e4588ee0d9a721c6870c293906026812e9c7300c40198e389c7f10541f54e3d806200cc5b94e3b8d2222ba71cc3c106c938de3f288d29c6b103c1f54e33802a004c008861f0c2a319a185c30b05dd217621c885c9c6317840114e2f832e064c5ba4e2d864e0c62715ce1d177938a61fd87ba9be337c430b4e27849e112c1c74e258fc6235a711c79d0d2e2dba710c71f07dd387e21d8a330fa1384e6a487cf0fa6228444d80250f9a0c045ef8e130d3d387600a80130022187c31a8b8511d1386e32285bc9c330d5c70bc6bd0b5938560f086a49c2706cc5184e1183ae07441f74e0f8b7a1914330887c9c1b0f343d94e0b8df6232a704c7e711ad381e01a802f00d234f627e8d3d0a0138163f288da9c0717b45fc4e018c6a1ef26ffcd4f042a08340698dfb895237e62538a249bef16245bf4df383b61a7a6f8c5710c3537be018802f03ca04440a64751842a1b023a7c7510e9e01c26f5c0e706c537a626284c71425379e215842d00e1377e24a84de9bbb199465d4dd585ba0fc26e6c3ed05b60fca6e5c2f703e60a926e4c3ed07e20c3c60a4d139a261afa6e0c45907d536fe29484aa944708345114dbb88021d2e3a587ba9b730cc43d44d758ede35d436e4dad875e0e226bac76f0f9e158401f87d11aea070439f8ac10ff621d435f85610912199c2644da3909e0c826c7c5e30ba935d617e8af49adf0efc58d4d638d121e243ef4d61839a047a6afc6b10d6622626aec5611ab707045084d5786f60bf41be4d4584a60ee414a4acb8b7216ec0d58aca94cb32f45324d298e0a013c27e4d23896e34d268dc0190036010a689c4a10b6934462c5860499e302e407542c583de0b141534ce981a204ba673c61f1779335e1098bce99a31f3c5b7876f13e9) (q (ReplayFast.packedGroup 6 0x109404383bf075211bc4728bb311022e141f587c9119e30525c2c011159e021443c8b85033e05ec1f58a3705b20d9a5d9c43514322a34033c76900ce22425c2c011010a06a4076864510fa05ec3308acf193622020d2c1a503d12d2e1cc832d06a52c9e2ab8d5a919f004443c8a210e9a1d5439587e3119d29e61b18367078a08b2467c8df0022011402188cf11ca0ea41c648cf919e220450c8a238ede1abc44848cf885a233c1de822d06ce066c46dc46f159d233e4478b1b1197081436048c78022021c60a8b26917f07cc12348bb8cce1a72457c4a9094e288a450c6450a1f1f2463685bc892729dc262850f09250c0e33c8303114222ba45bc5cb0ac21722181c6c111da0c0a457cd09142209bc1678a2e914308ec6ac86de913703ec2e481b502591fae136812e8cf30844181c209144909fe1d884431819029e008804500860cb419788e517d22202039c20d06620d5a034c44f005f0ec41c7402581fa04b2008c0a7005e00441d488ae802b073409040138ce22dba008c0150026004401780a700d2231c1d8888b004a232c66b80678d5e2262032c5910cba171a018cbb309f1009603488c70db200bc0538065002a004c00883a9076222544458ba9004a008c73f803100ce2204221807302f6228c1f688d707ea319c3de4073814e004c045811d0605019e01988da806300540098011005e029c1d488950766224c03488c70762222c10980311752019c03980150026004446b8e31117603441ab835b0f4e0cbc53c4091823a0e42039c0a700220054009802f075222541d8888b00d2231c018890d1102110c5d48735113200940118e7f11b60ecc449821300ce1b0c29b847707d60fb415b81750122154433f851f00e638cc3368e12804b01a446380150026004401780a7075222541d8888b1752009473f88da804b00540098011005e029c1d488950766224c450889b004a09fc3e987cf060219e443e85910b6e36e42e380fb01ee37a233cc069118e00540098011005e029c1d488950766224c1d8888b042600c45d48d8904fe1b0c29b88a1004a01cc03380fb1a5617346a0812d098a12ac06687ea84ff00bc05383a9076219e433d8073802a004c008888b014e0dac450889b00661dbc36f87d104762a7a033c069118e0054009801105aa36ec1ad88d701a22e12019c7cb020900be72880150026004446b8e3d0fc6236c13f8067116e0414053802f002a004c0088033052a094c11988be80cf005400980110fc6236c03980a700ce110c451841507d60e241868233185212141778253117f2bd4448427f8fc6236c0098011002a38f401880a700e622fc13f842f088622dc08286ff151a224213fc06503d21f8c00a80110026224c71e8895014e0e2c1c4812104fe22dc46788e90bc22fe213fc067082a0fac242830d04fe0bba467c32f020a2c9413f8b4a917f1f8c46d80130022005471e8895014e11341c580f3023a073445f88cf1af222ea039c7e30026004400a8e3d014e236c039838b01e6045445f85b71af221f45c2ce3111d1234e5a687bc919f004400980150b6e21f471888d7014e233c5c288810c3e110c72a48cf802a004c00885b710fa38c45c28ce711ad16de2c885b691571de43e848a78fc60412348c57d09f516de33885c888d31bec27d435f8f4e2cb21a1c6710fa504fe2c880358cba1722018c0150026004409f88e9068623841c98691112a0e9445385ef002a004c008813f11d20d0c470835f11220e4c3488895074622ac0178033074a229c234828f04661b8426080350062055c2db81db0c3e30843524469806200bc24185ef02ad0d7e1c980150026004409f88e9068623843488895074622ac1d288a7014e3034227807286870e4c00a801300221a4444a834311260e84455835f112201a44638015002600443f387e511ae35d446d43438be22fe2039c0a7088622dc0098011002a22542348072827f0d0c469813f1c09119e31a8b7a827f04fc0098011002a0e4c1a188d30d2222540538443116e1f9c57588d6827f004c008801507260d0c4698691112a119c44583a1114e3824034813f118d119e053834311a60e4c03488c7002a004c0088c0d112235d4704435f814e00bc01986fd1a890d0e71d88a708ce0e4c0098011002a00cc018835f112a0e8c4558069118e228444d802508d2398c3d3833306620d041a186c10d8616a429c84a70c6e1fcc3a1880888d3029c6f78065002a004c008842f089e110c22588db02f202443e98ad50fa21984011887d022a2b141c688cf04a61de444844679c76229c1c98015002600447238895074622ac71c88d7082a22dc1978e63014e00bc019846708d20e1c1474e63814e0e2c08a8d85117d391e1fa80150026004471e8e0111ad38ee1c98031002a004c0088033074a22bc71e835f11ae38e61fa8e009c6f16242e54dcb8f0a1a143ef4d2b836606d43e94cff8766305e08a8af2815b0e441d9812080d302b446987e700d11c0e189825e80d3004c0088015015a234c71c80a719fe236c03487030dea22443b7810511020ed42218c1699ff02b471b4527862a097a034c067006a01a401986d70d521d82056c0ad1cc510fe19987a88607097c1c840ad802a004c00880ad0ece0c0a056c0a7087e113c00a8013002239ec4458e3b1c8e22544508e731b9634ac19786a90dba) (ReplayFast.packedGroup 6 0x137c36480a3013a13ec25084bb16f624c2364c6a712821ab43558879014a1aa44a286bb0f5a253446e889f0ece1b743648723102a1314322893116f61c1441a84ad124221944438a288d931a9c4a086a9128a1d9c36f82330d9a1b243d6894d014202743e48b71124211dc1474b718f5a253436487c90d4e250435489450ece1b7c1198b9314f7300449447ad8f5a29ec49e86a9184e251253dcbd30f5921ce0bb83f08f5b21cc3d689310b6a366c5b847ad94f603043d6808100fe020c0318bbb0d521aac291861517b12eee31a8a7b018216a453d87ad0c6a167449e808100fe020c2c587b919da1cd430b89451c8a31a253dc8730b7229ea5d0c0c11cdd21ce03f808101061eb40318ba10d521aac291861519da2eec49a85910d5a21e403082bd10e624c43d484bb0b7a02ec0708dd3065a0cbc494892d08860fca5ddc07f0102020c3d6806317421aa435585230c2a33b443985e1126121ce315887297431eb4040807f010624f45d086b70d6a21e40528bbb07263a8c6e98ea7126237e449a85e9123a03447378ced148624b4755c32f07f60d526fccdbb1bf2034c46e8093113e2f144578ad69bf3162446e8093113e01cc5ba85ab0c7e18f46fc4ea78106020403f8ea31ba62e8435b8b71127a1abc4a08bbb072636ec35a8879014a1eb42de80c1017602e4039861719da178449a85910f520cbc4968ea70e9218be31787b89d4f16443d4832d12523a9c37085c7046619c41c8845912a13a9e46e8093113e13145148b0716693a8e5d08e458d6a1adc43c8ea3177601841de822d1c892eee49e86b50d6e21e45dd8ea306ca081456b4ea38f5a020403f8083018202ec070861712622f667378cec977724f435b808100fe01840418dd3045e1cfc5dd4bbf8236177a5ddc6af12821ad435b8879014a1eb446e80a1013a024c040807f113e020c3dc86c10d7e2ea410a820d094214d4490828f04661b842448a29166a18fc318893119da16f405d8616974324f44a2835d170f1cd436047e187620e2a3d6c7ad17411c36300870d0f9d1eb63f087ad0b6a29ea3d6c08300c62e1c5dd893d0d521aac35685230f592eee5c389350cb61cfc5b286bf0d6e1ad447888790f7214d4049808100fe227c04186350c7624c425585bd01c221b46e98dbb00b92e1e69a8a7b926218d45df863510e71aa443947e1810201fc04184a10fc21a04676862514f617845c34a7b8c4a12845e2893d0d9629ec5c3c93116fb162c2d347e18fc22dc649e84a117891f8624c80830d521ab45f687ad90f2029435489450d4e250449a807f01061a3c75588dd0126227c3b3872f0dba221438884c5054628a2377c0a3013a020c5be86ef0f5a24f435386ab1aa6179c3808931126a137c2c484fb09422dc45dd87e1129a18d42d34b718f5a24f435386a90e02028c04e86ab01061bbc2f384df09f6128449a8b7d1aa624c42c480630a46020403f861519da18842d34a578c561ee23d6c6bb0dde17b42f38b650d5e1ad43d68b868ddf2df405180a1013a020403f806101062f6449885b91d4e24f45b886af0d66295c37d894501c213fc6e9822f0dde0a4c66b892096e325045b88ea7127a35d47514ea796fa2f646a9893097b3018c2ce8ea71d5e2f645b84eaf893212fa5ecc0a3013a140427c86e717b13ab6040807f0106018c32d8667126a17542ec86611656127467685230c2e1adc05e88789d5724b4754c1770c353a9e35489450fce2534752c63516613a8e3f3894c97730cb41978bb91251361e1988d869d4310ec3bb87d49d3f03cc5544e9d82ae055405c8124973729445cd4e9b84261b0a5cdc66717353a6607385b89d2f13fc6ef85009d2b01f442182449d27110c748819b14353a461d483629d1f10a45104e8d88360faa745c72d0e1d24463d389109d13266c4df8bdb13713a1e1c6870307153a1600f80ec9d070d84740c417083201c273fc6670f9e171c2b184ca9cf71e1c3ef4dbd85e636f2739c7b90f7a1d141ff8b349ccb268c6ba89a49cc7178c2da4e558a9a06ac0384d198b2e34620ccc19902f5334e30586010372062c6694e519252006400b801b11c9391e35586ad11c938f65f08a7d03aa047a363c02d00561b1a71dce79066e1fca719c0e101d205ea718c91d0032006c00b88929c27160c31988ba9c13069c0754a658ece264a454c9d5115226c2478c48911e100460088a649bcf00446f34d1b8022346a51dc01114751d3e008874e959700445654d658022359268bc0111a2d35a60088d68810f00440434c9580223252042c0110109010e008804281130044044404580220112658c0111961011e0088046850f00441434bfd80222ff254dc011153528de0088a3694a700445294071802201c2510c011144128d60088a349c0b1f8c4a64dff829612126f7c1ab033e0fba6adcdff16e935663d487b9160e123431c863514a935165a4889899cf19c43e74c6d8a82148a610c5ef01d52fe669c8b34970b06740bc487d802201140218b85071a21f25d9c1a90ca616cc2d884f894470b6415d487d8fc6239446f887d1766220243ecb850fc6237c2128b1b06c600440428879118e1f240d4887d11322fe42178a230fa12fe60088acf07d62fe40bd487d802221e43b48b6f0fa21984217887d07d62fe616c8a36918f233c463876911312e1600887e311be))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c5e8478f8e721d423c6c035033601c232ac78d011e1e3a328c65100da1952504ccef141137a613281048cf300ac33c48af805622ba684c03f1bd1001e3e58006979300f46844097812e2f2268ac8c91a29338e2478ce2964f026c5934d5d807e3572713c3b11c4d36fe2458dbe9ae30c346b84a2383f6288a6b0c0bd1ac1357e3578d5e9d5b13f42b485009d4f00d400c80170036224200ac0bd00293a8e06e80be95db00d45764d178032345a722c9cd140e35e44ed435f86be2e5270ac33506f938161d4844f071137e621a8cca9b1703041b14d7b818216b26adc6610c4a1a7269bc0c306ad312e22c838897b304541d6838c977700740754b9d8bd214025cdc0f31af12d96068839706a91dfe335877e96770ef41b043cf879e1eca599c2d1059a09ba584c91116fd29ee079813e92a307ec116494d88361f22261c4c30db925262f785b89283092c1c4493d803a03ba49ac3c30bde039c61e493197de131c6ee4847895621b44238320925b00740fc8bfc9253008425f4925865a0df2490c1ed0d8124762278b2091bb10543e448c7859a0d4a450cbeb0b79227e2c087750f39168e2d183568e970ff43a5487986c220561028d3685170a2c42847ed803e03aa3e0c6210d3d1eb639a8b670e471b041fa820506c11bbe3a18b348d930a6414b81f9045d0d76196835485a71f4c051c1bd0b91028631f87bc813f055c0aa80b901dd02763bb8c4a81270ec460640838aca362a031c5570aca1e72030c5210c2900d604180351282018c36480611d5e028c04e85010dce13e2041c03512821abc3648b65127900d601a881512a100d601a8b9c81030d9405c8bfc80ff0e9459280d11611017e0ef869e806b01fc364893d00c224c432d8035014202743e0820501021afc253805f06ba024c35b86b5041207b40f8887912421b8426085df0dde046c147892907260df202fc6c90f5a253402f80828127027c2b280350b7e1b2449e88dd0126227c1ae86b70d6a21e4052828d0fe621c426486e105fe1c8c5e6409f8cb600d42df86c9127a237444f86dd0dbe13042b084c903da1754438835d051a1adc35a80a510f102063e086c9127a0184498865b006a2374049889f05a6020436e86df098215840f685df0baa17a41ae891d0d6e1ad43918879023624a41218c1281031b2449e87410aca1f04364893d0d7a0184498865b006a16fc46e8093013e1b8426085d5010221c444487230992284424887810b4e188433e47c18d9224f403089310cb600d42df86c30d8212a425387c10dc21b7c26085610992175404088708f831eb44a686c900be24f4360872b0f92018449886c3094e12a401a85bf11ba024c119809f0dba15842648a730e462f341218a7a813f0bfc04f8723902a19b44a8409f8aca1eb44a686c900be23740498a110102020e7568b32810317a448e806112621b2449e8093113e1e5c3a18d2d1c2a28ba03fc6c9127a0184498865b006a16fc46e809301e606fc2ec85df0982127427386dd0dc217a42b282ff123a2f34413807f0d86129c59d8109014a2d9435b887880ff08cc03089310d9224f446e80a1013a024c44f820503da0a4c6bd8920806b020c36c84930d9224f40308931126a16240318eaf0f5a253402f80a3013a020403f84fb09f2027c07985c90cb62d9435b80350d6a21e467680bd0c2d00d603089310b1200d2377c6d9010208cc10086df04c61d941c387df15ea2542249c49d09bd027e3d6894d09260e4c04f838d04662bd4599409f87261bbc4a486d90f5a2534364805f127a027c04e808100fe24a41cf8399123a24945b2814d0fc624b421286b70d6a036c4a88463118e1f22249c6c9126a1eb44a6805f0e46228439587c90fda1eb44a686c900be1cac3e483f509262f943e044938d9224f403089310b122374049889f06ba1af4169820d0e162dec2d5853901a6032c4048b350fe621dc310849291431b2449e8061126224d436c88dd0126020403f889f01061afc360835d0d6e1ad443c80a511420e444948b9b1ba6356c457832d0b4a2ee60cb835497371b64496c7ad129a1b2437780a1013e109424283bd0e112286364893d06ba1adc35a8879014a08143778935125a24944508708928b11ac3e448a181420274450828e925b018449886c9127a2374049889f1ab622bc2d2819717720d52450c0610dde0f0c2fa47238db20204119820104be098c1408af50716113c4a840618dde2524364893d0f5a253402f80a3013a020403f80830e46128424c88a10b7203044a286b710f202e406e80e1123a374c1d286bf0d861cac10987c912420fd41aa832f065a24b4494806109fe29b449a8b9b12a211645b8c39105020e2a030c6c9127a020c040807f0f5a253402f88a10b721c8c24c89450d6e21e40708dd30d5e250425086c304262484030822f0142027426084e30dc208cc1494945928a1b2449e8723165712845a448a18bc224d440a8b9b12a120563d68e048e4701fc04080830e4633b43d6894d0d92017c2da85e1126a19743d6894d173a2cca391c7ad129a1b2402f85bd127a16d45b286b70d6a21e406e891d0dde2524041808100fe03846e983a50176186c38d88a10f920cbc3e046c98f5a2534364861f10291b263d6894d0d921c8c40acb3300c6020c35486ab0a4625145958b6e8d931a9c35580830b7e) (q (ReplayFast.packedGroup 6 0x13b42dc4b17865e2c5a7f3c6ad1fcd3fee0a98155034203ba7fcc9ff130226ac4fc8ff78ece2e4a7faca9b0f913fce7a68ff187520d827f7c9b10b1226ba7f6c7c90fd13fae27684e30ba93fa631a89c49fcf11b40468b23003a008425f8c8380da320a7f2c3bf1bd532866508a069b6b36d44fe4fe18d8627c27e9c6c313e53f361b38d6f01d911b67e68fd31be20f940b783e9003a3f8433f84ed09e212dc2dc846d00e13f8e1e283609fc33f347e98df107ca05bc1f4801d0c2a14442b780711b1e13b427885b908db07f42364e9b93e2260474d89969fbf08f457a4fdd940e199c4ed4fdb8cce274a7eac66713a911c64c189f31cba2662236c08d05d611b42388443188a3a740754fd38d5a3f342248021094212fc591854309c61bec7ea8fd29fb327b43df89ea9fab19fc35b861b07ca196c3e48fc5085e1f4c7ea4fd7940e27fc3df89f89fab3f544ee4fcd8d5a3f327eac467139d3f4e35b86550af53f366f883e907ca3f34288816f00e21acc384821b1f9d3f4633389d89f9f0ca41754fcd9be20f943e4844909421adc30a8fc50cb610bc3e98ca09f9727fc5e789f09f933f147e184671f7d3f1e1b08367078603b27e2c9ff169227c27e1c9c5169227227e0ccd712e53efe4e98b4913ad3ef659186149f770cb451e40678ede019a7dcc23d16853ede6ba888e9f6b074c0e683f29f67073405e81249f6310c42198a109f5f077c34f81bf02613eb611d877d0dbd3dee00c8f7a9f5737c45f6861a9c5b08747164fa98a923d327d3c1190bbd3e962f2816101ce16e42a482871bce3e8e11183689f43044c7684f9f831a025a0b0c0e71e4905760ae81609ebf135c7af4f9d964613ea7c2c68b1f093e6e5f08a7d0d161a247684f87821e02fa7c2c6891a2d3d76583829d1a851b9e37386890fb63adc604c25b1f091b9e373801d177e302422f84611ee530265df87df0de23bea373c6e70fbe3d746048f870bbd1b9e22f84610fb21acc37386b101111b9e68d86e69f3320ac0b14f959f2a0fca7cbc11507660e3a7cac30d07213e4e1fd87ee9de317847784f91849e0e427c7c20d14513e362dd8c7f01d53e2e37f8f2a9f130c9c1474cc5803613646624f2b8f123caa7c3c4db008d3d7608e8f5c9f0b0e4477d8f64812311840484f7789ba11342258f769f070ec47a84f8188860fb27bfca7d1efb046c7b24f7b802e006c46f4f79889a2bb41d4844b1da20e327bbc0191ee520f641e88089eeb0eac6064f7389b6137400b80469ee3006c00b801900453dbe1d58f508dcf3ca437385de9acb096c6b285de9edb2fbc7b5c7fd00993da63c287de9ecf0eac7624f658d661ac40214bfd97fa03b4035822c9ec71cd456e4f6185be0bba7afc6ff0de53d763c4878b1da1331666285de9eb7134c2eb4f5988b21f7a7abc9af133a271c13f89729eab1ca410182ba9ea70ecc5794f5184a60e327a7c62b0c113d36211842100e13d2e2c58cfc9e93185c30a816f0a3201c27a3c41d18353d1638385ed07721eca7a1c25312393d0610e83609e7f2fbc7394f3d80a213e279dc3f1039e05ea79cc413082201c220fc41f083a01c279bc44307113cd60bd8071039e1074799c2af07d53a3e06e8948806b00d47474e55806a3952741c0351d05004601a80109bcf00d46f34d1b806a346a51dc03514751d3e01a874e959700d45654d65806a35926b4c0351ad1006601a8018802f00d400b401b806a006a662c03519890a1e01a8286953700d454d4a37806a28da52fc03514bd294e01a8a5280a300d40284071806a01c2510c035144128d601a8a349e630b547244f2f8b1a163c50a4f2d842a1b0416a83529e5713543794f29806a345c00b801b0032011c3794b8f876e2e3a793c0350c8e190c0384f258bca16ea791c365043a010a790c2e5045d3c7e35986b111c13c7635586ad11c13c6e173836698d700d400d8c6a97e700d4342868717e53a0601a8e809e330ba417383689e2f038c1df83629e2b199c2c48635154e2c1c34f8b2d1a921f4c6958301012d3c4e35886b311153c4601a86fb09f613dc2f980509e1f17542ef85e9023d370e01a801b1b853c362b98f0b8c3a2a1c30a8f09833e3b4a783c0b9023d3c1622d83eb06221f7a619c1d718653c0e00f801d097e01bc1174f018c86186a77fc0350032005c00d88809dfb1ca435b830f05751476010851d05790326517828d0192056c05b4efb82360e4277cc01f02413bde3c587de9deb1dbc6274ed3839a3b4a779c1d7039e185a778c4d30ba93bbe4c78d75132d3bb61cf89849b3f08f412082168377182430081bb1b3d3bae2c48a389dd3074c05f4ee7886a0cd41c04ee5849e2c82716c24d052908c60fc8e2d04613b8e1da8388892b12542c34ee1930e0cd44c24edf8a7e148a76ec65d0d393b6e4da821312e13b6630e8615033e05e276bc06b0cb13b5639f89b49da702f40bc4ed1806a005c68d4a6594ca2642767c10f01de055a766c5670c3a18540cf8ecb8a8a19622b3c5670a760caa764cb230c3a18540cf85490cb13b1e08985d89d8b093c1c44ec3862e1e42760c0350032006c00b88d69d7f137c75ec4fd09fe150c25f4ebb809e0a6275cc3151a2f00d468b4eb7806a1a2c6628019002e3944022804307213ad636d87b89d670cfc6f44eb184ca00ca592c3a51649001e19f800697a3) (ReplayFast.packedGroup 6 0x16e2808d0132139346e8088d1aa14b26e47148992a033404c7e286bf20314046127838907220edc808509f8fbe426c30a506989423ef484f84ed20d1428e1118360a14335d44d1509fa026128484ecfe71f8a1afc7f45069a0d23eac84385b8a13715cc5f642db85b60d9a84cc3fb07c1425e2ed80b91961425603882bb01be021a849c5db2123046c35b8042a11f1854843861aa11b185c82a80bb20bd3b86801836697ef2fdc770508b87160e2402182551da1422621a899c95773eac55d908783a2400a842c25b0721346e00b8d1b1a2e0e42841c9bd086a26aa840d00501c2010a83fc61520d22c8a83ec5490c2941ee7698b70a0f3084c4cb50778c8a161a83ac01702f141a630a9055011a2fb2815c9c513a63fa45bd4e9b971605e2585c76f0ed227d21f2c3c106c50c2624c86cb20ea0f942a49069061210bc25084e3097e191479387070df60acc22486b7161618343088d8f07e23a0474d900d08e12c2e3948317205615e45858088a0eb1b2c1f285490c3e128425f86451fcd41ce35f89ed194a27aa834c49920d13f0e7e18b7b1f7d41b64d18399131d41a61f2906d0c8a41a43f44fbb93ea25f47dd89a6a0e300648194c718d0a1e14638506f8d021752836c3e50d96161a835c72f134d41a622483098d960c22833c9bb177a2652831c39d1479410682e90410f7141864e6858913b541765de90079662264a7f5c36706c20eb40764eaf939a2dec4ed4b0587560d92236c9b101fa25621c1c3ad06c90c2624c846d07ca0c24306904b03ae1c0c79386b70c8a16cc3078feb0a9212842788b050d2a118c64a86af0af21ca405f8a2305ae0e0c1c39045051e4022582c64503ae1a1482e47038a923aba184cfeb08da0f9427184a109da13c42758b050c8e16cc32284b120c61c0c18490670d6e41841e684751d390c2683383089fa71ee456c8ed4861310bc231831306121adc35790610e120f241478205201a3f4a381d0670fd21c1c37d9007062e40ac35b851f076a1c0c30e8ed30719401e638844b1d823de480350678d6e419a830d06108c5419e0e981cf017e0212831c3e508da2c14258864509d6138c30f845308a2418a832c01920b9418e83287850032418a832cc710d6e418e7608017176e223a830d04b010e048c30880bea0bf1adc042505d9d82005c82dcbc5111d416651e89709fd711b41f2854909c63fac0eb860d0cfe412c00d8ed114da12fa82bcf4d06c5414e2508fe6a04b175c769861c88db11b41f2864509423ef280ec9ef0fb72f14501446d87ca12845918587003e11b430e87db20493f9e6508fc49f7b3f1430f8ca1990a1ee2582cb230b0e007c236861c8fbb1ee47e2446d833e073c0bc43e58d960f921f4ce8106cd0f9665083e91de63ef41f287dd209211b421784b1160932863ed83e48fbb11147de43e59de63ef4650846d00c2290c30b8087111e02241f287c91d821f7446f86af1aea3a9a3eec4491f790fa67de8ca108da10bc5918fe71d52185480e83e90fba15e400d8b04a0571bec3ca43e98e520fa430d4fbd8d963ef2624cc49002d3ef68298ca120563bcc82a9057002e3ef46f85057a0a611b4650902b1de6415c27684b12066325282bcca120563bcc3ed90559f7a185a829c46d194240ac779808f0932021c27684e30b72400c05c861714da1f6c34a5051937e26641978354a09f27bc5028a031aea27da826c9a3073e2582815cb231fce412c81586150af23abc0378efca0572c8c815504b862e332477e4b05960a237a824c0170ae23aa2823ca43092e18527c9c9bb13fa280c7c98994a08b3d345d64011875200441b048078f7a18d44034e89936e3a244b84ab7876a2ada6c0cd81133122a64cf88a912e9410e7a683669b4b369445250418e5e26e281fc72f140140f67f789b116fe256281dc105137d2a0654088b499431b2c236842f1de632847d58177092e185422284492076126464a503b8cb619fc3e98f7a892f2fb424b8088a0733b6c4c35037935a0e644cc503587522412819c67f0036005c65850318baa3b4408d84d9008d40be4c78b491325404605e8120a0170f0c1b14ca199423eac0e78fbda0063ff2650d00b16464044817846d206210bc2508ca11f7940c65918fe70942287400d80171d8222644478735193940be8058b2308da186c0bb901d8932021a805cb23094240748058615204b196c2179024a05b0414814c9b9169226d2805cb231fce2874814900aa057186c814c01b002e246425f5027820a26ba650c65b194140963e9901aa0470674769501d9646186c80e8614a043081414750038176400a80fc5db017a3d9280ec08b09e213b404784e30fb6112c23784750d2a176c80ac0bd1ac2400c0ab4d8d990a1eea236cd8d08da3bcc80a4d8d88da3bcc00c86b71b19406e4f98b49140136360458d8d003a13b42dc90031f55404e642901313e140663dd89b507f6263a6c6c6ad1b19405e22d845d003136366c6846d164618540eb9015888a0062650c7d31941404e39689fea0231f241f2861aa01f27ac45589ec9b1b008400e86cb097e2c8c0368d8d0c2940363e987d10ede3f52805c7db0c313f9e0eb81cf0c3111b62368fe709da023400e8df1200616e2804d001200f04144df89b51aea26da802cff301d2087c0385003833605e2800c10513793ffe08289ba9ffb))) (q (ReplayFast.packedGroup 6 0x3acc8a951658a061c3a8b1c7e9225a28ec325816f0e9a45728b0cff71351457e4be89a7172627d28aecb0b166f2cdc3e7515b8c7e18f459a51598bde282a8abc10d00854556835839d0e5e25f28a9c9b722a325c45c9899a89cf177c27385d8a29f26241cc899ca27b03a489e514d81862f228a5c3a3074e2552759ca1912de3acc4c246d18da20c228a4c97b13223acc4db51479e723e028a2cb0b0fa10b7620882dd07d5450e2a68614a2833c9c30b5049a092290a896c6a90e0a1ab489686ab11be05dc3f488a321b944b638287e911ba28dc20e8b0b17ae44b4445513f87e60c640ba8018a27b3c9c2de513b8cb6334289cc6170c2a05bc28a8070a26f2ed44ff51358c3e44ce28186149c8f05dc5218dcd07da187479381ab0a7e1962445c6ad0d564494448804511160e445c98e46a2633c9c610c5bd184216d2635c01718d544ae20087bca25300740bb8a4301c244a4321822907d12efe5df912aa25f146c00d512d82ee0fb276bc06f1dad44ae89285dea253187429f8e81224f0fb41f8830f0579449635586ad00852cae1e089048e07006c0ba861c8d9728644ce430986121b2c3818b2aa24725d44ea8b93133d44864b9823d133913ae111836486132cac3228f270a920c2425084bb096213ac6e681771a360abc79c83eaa23f011c02185d6a23b199c62d4a4f883a293a757ceaf1662439a88dc2ab22333ce41f751178c1e37347934b2b89322caa871c22321c515e62bc8792a22b18d44ce4ee1970a3b82140c327090a0a0418c50c793fa27bc39690c6a22703f449250c78d7e27ba6a2c4110556431a595cb2b1a8a13ac18491130d6e44543938ea90c36021c04483e70e521f5c3ca51158d960c242758b2b22261adc25087270f923aa468d47278c261c9a889cb2b09d60c247a48fc9856610441f54f3384920c62595c4eb06121b2c5958f331a62186c0b7809511ba12847e28d8d07ea0fac15782b500e2006425b867f1f913cce7999112965713ac36590471a623aa444c8b2b111d444e30a86170a7a05bc0384d458d5e1bdc2758fab02ee12843598d45111d444666b896ea0f341e44c0510f93e226045d48996a21b1da45034f3388223cca885c2b907e531767408c5d07d144262078fe4a20f12f41f45101996232520a5c36702960d8287dc635139140ae55389d69f9b40ac4f84d1b810e022404290649933103c7e644eb89d61f9c27586fb1a35325e0478c9698e3185430d80951932328c34a801d18e22e2a846d08f0b71346e88090fb09d61c1c8048d1b096e13ac383910121f60f047a68909211a16cc7938369043e44160438089010a35c2846cd1b09da16e484690fea20735d44da508d9a3613b42dc80e109c643ec84691030d6e425a881c6b71929346e27591010df613b425f806d09c62c8c2c390fb0c2a186c68d8b8b1945403e4d18435201d440638084eaa1ff423c7d58bed21fb023480150fb8fca13aa87cc3af06ca07f448250f7a1ea271a858d0b113b543d631a89f889d71b2c27550f3943226a2878c8d721df2cc444c50ed89822d82875ca1921a343443e750e981fa33ea873c9ff13ae119c4e450e58e5e1e7a871cf4d1675438632d90df99562dbc4dc50dd940227ec4c18ff71359436e3978964a1b326e43df89b6a1af26e40038992a1ab02f402150d3937a18d44d750cd83aa4332868c667133d433e7e88a04a19b073430c4d6d9ada273a7dbcfb70f9d432e07285b8a1930ab4863c32505d543160218045005d430e33389b0a1830eac1b050238c2e408c2eb50bf87ba06e40b250bd93aa2dfc4b150bb93ae2dfc4b242cf8f460b3c3ce43e187c20f7c17c82a6a17305a403850b7936242c45de50b5933a42ce7fb8972a14f429c4d750b18c6a2702853c3fb131141de41e8216a07b16ac0ca85a695770cd44d444eb89d641dc55d808d012a2fb4816c5191fe93a6e81e899a95772aec27590771d3613b4271902d096e3fd283fc0b9008540b683b8b230c2a1f8c68d4e9b8d5e2aee275907720fe40b42768abb097e2c8c0368e9b0c35427676985daa05b4274275907709421bfc3e48425205942763f184eaa0d30e641d28956a0b726d47e9ca19134513ae27587e89f6f1dbc4db8c9b134935c600b8ec11d4e00647db8f7a9a37161c25f8b2300da01bc30d80951da6328c00e85db19321a54638c729011e0aea275c4a1203a41a484e830909da13c485384e309d631c48378d1b096e1a1c82d8d710c3e3c9c30690af1fa63b02857c787199135c6834909d09da138c2758c7120de429c343830909e2346c25b905b094216e40608d7100e20c2425090650f0e0c8c156831904fa093c1758bf707ea42cc85889ab215e265a859c9a3215e263a858c73f1a2542be1cc83549ae3037c6b8505b8942416c2d990af1e4d416e2dc80e11ae335c4781c6b7010d35c6760801920b5346e34384a10b0e12fc591806d00de186c8478159194641d43c38729053635c41828d1b21623c0c5fb828f079242cc4ed89cd132e2b244b450b39fa63fa435f8ed50f6e0f82858c3bd06c60d941fa82050d863f847f487bca14f429c3f450ab8792054a853d0691d9213ac2718309214e191c85550af8446410a856cbb7136942ae63887df0f0e1adc390861d20ea05cc04250a98e7e38a2853d06909da4234764509da0d21abc384508da11a) (q (ReplayFast.packedGroup 6 0x21e4018864b01e239a433f860f0d060cac88080bf002e174c864828909f139a63f486491536128c3848a3706520ac435a864b223e109c8e384e90512175c81290c90232147c7684d89930e0e944ac4427856621ca018c7e9006227dc3b7842713fa334432d8d890f8a44ca6c4cd890062109c4fe89f71bc31dbc62d865b22653626018842713fa27dc25187090fd20f243248a3715360ca46c48fd119a13626396804f0bd21b0462d82050cb60bac1478d0f18df0c340ff826298331b0445781011af1109e01889f7084e3f4457f4ba3882a28dc19486b52335109e25187090fd20f2402785e91832128c2f4803113ee1c243f483c9009e21e45d186b50bd21dbc1e4804f0c8a192451b8a9b06520ac48cd88e11376043c0a9815518d2079456280171c4e43ca018c4a30e121fa443c8427132200c44fa8b0b18861f145a84c4398862d467458b6f0a062d42621c649146e2a6c542c329179e29d610282eb05362972018c907127e0f24093803109e617bc27685e9138e3f544ea85890b92310c0798a851442079c54880c10b56129c573900d0f9e39fc0de8a74950b45cc7fa40318792013c0938a851faa275462191710b6a271c6a0858901e6171c0aa84c103b600c2621c8c90c3e191451b89c705824722542c3c9009e2a1460cc7531442192c0f3815702aa03940cd8ac51cd12a161e4804f0d6a2a145d1c7c9082a2a6c21485190c36423c7698152950b0f2430f86450c9228dc4e38a9b06520ac4448810f02a6055406080bb03ca16a456287a71d4e43247138205134a0e642d1442789461c241e4804f084e1cac6214427884e1dbc25187090fd20f240279023150a17bc5448ac115ea2bdc8e6823318321cb44eb86671af2362426287d501e629348ce4a8589461c243f4842720460c241e4804f024e31bc2da8de123821cb45d189d70afa199c5428d7898df128c38487e9009e31ba811c04f0bd231bc3e4841515ee3344260865b204531be3b782650c3e192451b82c1158245dc57a8ba30afa0cac3d1869d0aa20bc46374de18ede045c4e489af18b628646f0442789461c243f483c9009e21e421384f309da17a457a823318321cac8e58a9b0c9245ca8e5c76f15ea08cc8e587c898331dbc60c86c0a39b2a9c4e051cb879228dc3aa832905620a3c44e86b5154e008c43989b1143240344cf842f021a0e3a8e4c6671af22dd434f818d1411109e25187e92392105454d8427085200d432485190612153c2728c71213a186a8e4c4a30e12013c8e4872b238139a6195861b0c2e2c8c73451c9a3923fb25b8c47516e1472625187090fd20f2402788790c9228dc3aa832915ea2e8c119856706560a3c2b6889d0e5140ce68781e52065471e57b8ba30982159c195856b0c3a40948e2c1770111470e2f785b485c30b94170828ea3831dbc3ce857d17471dbc8b88ba2a37f28843e44815902a1c2243cc7e9084a128c38483bd237a21e253ac77714e920561de8afd084a20548dec3bd084a428c51b5133a2663a2a8ddc7c92016038c51051b9885e3a328dbc32b09f13ea66878bd91a0a19fc3418aec9f0f05dc7c34345868a1eea78ccf191e4d3e265bf89ac926701f465f8932805f00bc3ea437782c246bc7d48fe4805f10bc11980f306ee00bc4d5424984923e2274ac7d10f520bf40fa8e949683227414741a387322d020d0c1a103460d8a8dacd75139946ce6ba89daa3630cb42d151af8bde3a625accd1d16b228a28d6c3a512d50c3e18783eca3570aac1f551a98b1226728d3c01d01d946961de8223051d468e4a08c7d218946864d8832f1315467e3fd887522d94676217802f134d40ce7139032a2f3110c79c91789f0f03747c34b5d8b5a169c0698b5ca3370acc43982b111c1466603790e2a32f44e444c51958112148a158c21b05620baa8c9c63511d13ba67238ee9002d46460bb8e47158a0fcc34182b7002d463e12f838ea31b1adc88f518b91e212aa8c4c3a90711461e222844718d546167938f489ffb3c9c89e80e91ff9370e00b8dc2a307155436e51819bce1f228bfce8122f30fb41f5816f22f1378632d899d12b6199c6f0517d8752134c2678f7918fa422a8bdc23b0f021b7a8bcc2b300e145de01f803d0dc145d651b8f48a2e714642a740a1880602828b8c4a1173e0c224a8c2d912a135fe3368d7ea2df157472b516d8ac2170424884c8a2d73f6c3e7516590da12aa6acc86709550d161a28d58a2c7084c5c3513592f22e4c4d14a5b971a44d452d512d899e011a86ecf7907151b4e217914489471aa438284a30fd244b436990dca25b128c8968705207544b625187e9225a28ec0b788a30e0a4372870c0e10b79128e35484a29d6701b47fa44a39d661fa425186d3875210941b086d321b308a451b87c889471c1475991630fd2128c3958a3b0c96334432d8b0b22ca435a251d145085e128c3e484771616435c0828b5b136231f444544a399a245140e08b0b0c3e28dc32282c1204e435c08288b511e624ac4db898712e22b9c6a790d90dba221c7d68bc909461634244903c9d671fa475990e122d3089c1de8afca1c33acc8b187e921c21cac51d864b1616454c58590df1432196c4d39165a2ca1852870d0e122cf10943e450e18c9228dc6f382290d561ab4821836110fa11fc05d82eb057e023c29190e10c393ace8b187051616) (ReplayFast.packedGroup 6 0x13c6b685e9022a2dc45c748439332273c6a789f3122e23644a78d3f09ca1d04421820d0d7a2d72421c999065e273c2d189f2884f109c35a88de902b00c425189f3102a1fa2078c0cb115d033627283331ced00c6251870904ca00c449d890313d61dbc06689ed16c228ac62d88ab15ce19b417e87fb10ea45b43d483731d29033601884a30e121fa44f789eb0ede240c49d88c504ca03344b080f1131e0e9442188790e561d4c51087550f3e227c0c18893136a29fc42e893307ee0b2c5f2489383061cac3cf83a5120624ec462816f1e92451c32d89a3065a393c7508933059a0b2c5a5487989461c243f4803113de27ac3b780cd01e2263c4218961074a240c49d88c504ca0c2446e89b5065e29fc42e8b3d0f9e2b9c4998fdb07ee34d459289c4908725844c783a5120624ec462861f0c8a192451b89c515360b043aa80d106be16b44da883515ce1f4469f8cf481e346f43e784250f9228841de865b00c22bf430b821d02da21f2066c03109461c243f489eb0ede013c0668a2103ce1d543e7865b1fb617a45c8917520b5033625187090fd200c44f5876f019a27ac3b787cf0cb640b430a40cd8792013c09388c50c3e19143248a37138a2a6c160875506520ac48e489d30bd21ad4447810f084e0554819905a80631fa406689f7006227f407887c51bc1200e422885081e3033401889fd13ee1fa425187091bc2192451b8a9b065227f439686c113fa27dc3b78a74806303344fb876f0062259c43c89950fd203c451087550c9600d440189cb10863f443e748438ede17842dc8351166d200e0c1872b128e243c40189bb19c2163c272480382de3d247c0865b1352200c6fb89d890072b1430d91871c4103c63f4830901e20bde32285bd11ba3fd428c908e81e3033443c89950fd2272c07888dd13760bdc36544e58d8222bc35f42f781e21fa446e8eb306121fa47f68a9b0a3245cc30d84e509e64272078c031019a272c4fb876f10f226543f484a30e12192451b864b01e22a6c1948ba3056226ec50c89a905ee1b2e3fa89d885ef1ad447082898236139c30780be819b17dc144872b019a241c17b8b0b13ea1afc3ce879f1d162dbc3e8852f157a36f472b850590762c9a17bc879019a2644018896309461c243f482890d961cac44f82f7138e14143e7865b1faa185c2f089228a0b1fa4066828909461c2443c80310d9626444b1872b113e0bdc4e38a2103061ddc4c8889f1192241c36091710d7e085469a85bd1faa0d4430b8df10d2a06bc65f85051a290bde3aa8a21074a2324483893f01a201cc6bf89b7146a05bc7a4865b1f0226941968ea11c9e2c945ca82d11825033625187090fd221e401882890d961cac13285f711262c2c54282f70b3a210c5a8805912ca1afc57b83a503c20334244813309560134401886c85ef2c2c132884300ae1e7417b86370d2e316c4e4492386a216e2449c4a30e121fa443c82890e56099451081831126210e3b78a890d821afc560879f0f3a20d48bb8af715ea083410a82f10b020174406848910da21d442184ab0992306412248939b06248c45686c10f3e34e457a82cb124241da365c72b04ca17dc30f8645146e0b043aa82f70d96264217bcb0b11260bdc4ad88f7125e22e44e48117074a26bc5a4889f151a376c41a8b3d145d224e58589231326262435f87371d161e7c57b8cd111562b9c72b8dbd10763572144c03110f21fa418482891616224c6218b5113e9310e5858a85188616f41a8915c98872c2c621872d1d161e74281857d0a9e3fd2621caf522ee2c2c544896513920e9417b80d100e62c2c5608cd1228a2b9c34b866d05fa0b3c6094a8596a2264a449c2891616128c01888790fd21c2430f86450c9228dc4498c4313e9224e5858265150a224c17b88f7125e27244d7872d065e2d243d48a8d0f3a227c2468ddb0a5e3562449c92311d62bdc4498af4950b2c2c20f8a85022e0bde5448ac122ee2bdc57a8c7112ca1cb45a48a5d18b622ac6a78921094e0bdc7014c71874a034459680731ae63344438916c950b2a144c94289806221e43f484a30e12099414489910d9639a46388ff49cd3128c38482650fd200c414488791322258c1d286cb1192241c49f83091a6a271c06880731afe23744db4d7f874a0cbc42e8a7f167a2b9c5928b9505a23542365c963074a2324483893f0c3e191451b89c70582034459680730b5a35cc68e84a90ffe2cd402681e102650a263f484a305121b2c6bf8c7180da01bc28c88dd18e135fe3f482891fe9224e44987ce8d970a2418480310fd21ad47fa851922e6186c27284f30bb6424c6b04289806221e43f484a30e12099430f86450c9228dc1608289151245dc54d876f15ea2bdc56091cd06be1f3c2b088930cce25744d8866d01a20e9453f8d3f1aa90d7e35a835e85131fa451b82c10c92191430f803110f2128c38485bf0d6a2a6c194828909ea1dbc1af87cf15ea08cc3b78ac115ee45dc54482650ac2224c7348205041a0a3c1d88d7f0d9626ba6bfd02314fe35fa811c99b048635fa734caf70ac21dbc5608af522ee2a2436086c30e821224264887110ea219c2558d4f051a08fc3e881c10ff5224e2b089870cda29fc50c919f1d290d7e19482b10566045c21382eb1126225410283a506bd0a263f486491536128c3848a3706520ac418486b50c8a)))) (q (q (ReplayFast.packedGroup 6 0x3dc400b8e511dd623a2064c4c51499031e0e481d302a902de05b870904ca17dc0649013018e27e44f889bd13fe27343b382f71f8a1cdc38787110f3a1e7c2a98e57053e03364018320818f032405b828b018e1d9480987b90c3e3fa48998afc819302dc1458709006229d43b287870fb2056c46a8913129627e44f889bd139a3b0436f8d39035e1b741198b211356033419a8c2d048635fc4ed8589098e13145088a4d01921d0c36082cb0f3d033611984c1164231c430f89cd137a252c48986b51e16177c7d38b210a32044c04289ab0cb225a419a8183035206ac1cf8c43132e03340688e1882b70a2c05b803114ea1e1c3b28709143a056c0308a8b035e35646bf83ff1fd21904544873f22ee1eec17b879d032e32fa1ffc3ff0f7935fe30b81cd09cd356686990ac9517005c00c8d5d23261ee20adc61f0eca1ef46ac815b07ff0ffc1fe87b915161cfc49d8fcd0e8a202443484ad09121b726aec01700321cfc4474d598c3e1ef41fa878709ce1ad47688119039a021430e85190cb206a40ad8bbd0f721cfc4c78c43877a08741b44bc785a2392253ac28b006229d45e34b69877a415a53ac28b018d28764f590f7176d1c961de836282b726d472589ae818f1c240638030816f02dc0ad89f913e227fc3b3913313fe27c4809859d0bee187c7f3870f0f3a34e42a98dbf14c2395a170c6430c8e1784392415b816e0a2c17087910116056a499d01317811c96273906f1da6133c5b442e180620b8422987de85c302dc0add01317822e02063ca750fbd02de2ce828b0e1209940188a1d05c227e44de8725018e185c30a85190fbe1d943c386df1d8208cc0d78169164201c44d582c1016d031e39289f9143a26f42ce82651e4e0b045e387650f0e1b7c7608233035e02dc59089aa816f276c4f886dd098a131c69c86df1296244c46a8335185a090c5268a1512662fbc2ca815b1072219405b84ab018e085c7f04bc78fbe1c9622884531d810b860188709051629d417089eb136e1cfc5db861f0f7638a430b861507ea264428c83bd235e205461484f586521212170c7df0eca1e1c6218bc700c2185c721817302d2146438c8725010a01c4184821b06520bac23b8b3905c213d42da4bc78fbe1e1c621861f178e187c3de83f51e4e0ca415887210c3a05cc35a80849887006c00b8019111e2edc30f8b81a0aa28d253ac45108a611cc237801b002e345c00c888f0082408456b4a1d8bc2139c35a883d18721e1c7688119231920f62288a751da10aee0278b8085170a2c15d90130e1200c46219011005a356450e8b6118e21ee43dd90d31fd2445487b853507fa065c1fd8bcf145618d46cf892f107928763ef85730c3a28740cf907a9ab3404c2278b6118e21ee47f490f71a2b1d9c52d4c71937a27344ed8c6d9dd626aa621c2bb2026023c04687090062139c2698f0b0baa15cc2f484f50fbe11cc227846f1e1e358400e861704c6187c14784f18f7208147e5428b85761d6c184828b0e110a862198a148517023451a861f051627ac5db89f88517167480982650c3e3c9c7f382c10f7227c44de89ff0ece1c443cf8e8b05420c841458dbe857700c428f84f10576450c6218762857713c428f80310f0a023c39486b70576310e76b8a1e89e3147c0188785011e02343848a1f0c3a191c793900302f2007419487df089e11bc235826306c6310c173828f09ea13c42dd4c4386121ca42dd889d09ea0a3a60cc45d1c8e0212609c32f1a152e466c28b90974714fc30e4b91935e4484665899c915322a44ba839d133d2e3e6e983fb1dfd2dde30b85bd039e400a51aca350c2d2dc635682be96c327244eb89b91dd6269a48ac39d047a0cd448a4b518032006c4474b47865a342a59bcb8d193e2d9c39a8b87005a14d41fa819705a20fac59a829b10ee1c4472c871495fb43ec4ff4abda0ea006c5b44a85a25e148a53ac68103a6139a51ad0030b79248e035913c902b3ff403844a3821e010a04fc3f5082a0d5419789be806300c425189f313f61fa43848265013e280449189cf0c8a205451a8c0714ea2d2425085bd06a203ac6f8861b003e31b253ac5ef0b6a128480d4a35806220544cc87e909461c2413289fb013e248c4e78645140a0c243e488dd0b6a16f41fa85ef018246b4828492394021d9c4f9872d122e23644a78bcf05ee406c3cf8a2b094e0b2c19081ed109a213c514881d1a5a353c10b409f8062128c4f989fb122e23644a787e90e12099440a8999013e1cac51081830c9603344e788790d82085417b91711a6a16f41a886171be21a540d78cbf0f3a1e943b88b4690f303944a4435f809e0f242f48ffa85ef1dcc36f82f10f3d027e3f4830905ee00c440a8999094627cc50287e90e12273c04f896b01a20e941af88dd16ee4142421c74110862cd21afc99912d60e944e780d100e6245c46c894f0c3e192451b8b2d0b5a2a6c160835f1a3a12a44df8289967a2cd204fc815094600c450287e90e120a241e4804f06123fd43e4806d22e611f4279809e908701cc1ab8d1d0d7a16aa144c9fb0c9228dc54d82c106520ac421389bf139e266430f8d4f024e27cc48b88d9129e210c81b88790b4e16a425380c101a60a244ee8a771126337c2728a2f166a19a41038a291422237e11f86de912728246a042078ee61e5c1038a1085131ad414488de90f3) (q (ReplayFast.packedGroup 6 0x3c2e3408f0a9ad3096c6b448798c8e21e27d4c3ad1f51461e19491a49e7b1b6479e4ffd80d63ff284cc32f2131361e1d18d86a2df19142da45298a5245ba8bac3a916311476047851c9caf14a472b4199838a066272ac2e91ca945ce5178b351422237c5144ebb87923aea8b0c589165a1a74352866903c5457641a84ac89873cb4272820d0e82354459a8771098628a246fc77311bd45563b88a108efb1df48a9c2430dbd452605483e0a0ab1f9c82a505d8be618542b3905c8d23130434850bda17a269289ec5410ebd03b61d78363171603b261dcc3b138143ce08d9124a0ab43cc82a83b507820f2c3f29149227a1754260903b020a1dbc4cd8971047a1b8a89ec5e721e541568798c7720a944ce356822705320a541938262a1e71f9472c905521e642c4881c6a91662275a879d05521e643ee354907aa1f32ec481650f3a0aa42743f290c98d5241ba85acb31140142763f289cf138e1dbc8e64b558b2a2d5272cce5913f1422e87b8bbca113273c5758998a0f72c2c553506fa07e2d3a82ecb2309ee126c2b784dea0ab1f9482a905b87820f2c8045055a0aa287282cc7f513b5415682a8e211cb1415e7f087cea0ab00445494e219c4235d47e8916aa0a346d44e250338176066c076502d8f4e40965258362a04731a40a65021931e1cb44c94ff9803e2e4430e4eb382363a1a273c9c91af2275a008c0110fce3acc2734f0d800e2642273c4e70e020042273c4e713f626dc0088f0d13221c1c0034f0d89ce27e44f589fb1ff23c344fa8b0b14b540464fa89f90e5e2d3c4e34ff980221c042738a1d943a27e2273c0110e0200443f2801109ce3fe2807c017111d3fe638390089fdb0c4c1314fe18ede281a7e8c76f13e53f362a6876289cf004438084e69f77021404480871579139e008870709cd13ae87080e109d63c9a273c0110fca139a7a4c047011246da273c0110782139a79fd05b13e5139e27380110bda3c343ad83090b7603842da864322b201444918f4d191a44140bc832b09f2130436e8f3d96161d9c5004f0d9e1a0c2425b84b10ec60ba41738bad0d6e4412786c0110bda16ec07086b71e131ad48824e958116113412f8dac94d729ac6acc2331455139e008870109cd2cae09180be89cf139c6ac8eb3140e1dbc00885e714e21752273cd591d6639a474a80110e0e3acc4f980111656179c273900f1cef39dc2ea4eb38fca0042757d07f12093a5600887071ab200442f385d509823a546ba8b629d2b00442f385d509ce39de08e917c965700442f385d5099e139c35b907f165539a688189be9ab300446ac87e51cb3281c7ee8afe96a3005c5a84e219c4227ca721c7e5137d35666ac80111c861f944f94e439ab200443f28e219c96273a6acc0110e0e440c6ac8d751c0727b46fbcb5b13a535663688d751fb6326c4d1488b83f2011240acf7921151b461d786b721f23a1c35a907e872b42244d740b7872a2652008c8150e0a02dc6ac888b102a1b446fb81c9002135fe30a8f090c3900464bf89fd13ee35fc51a86431e4e3e4c114801122c135fe6bf89fc97031cbc5c04df7816e25fc6ac803113fa27dc14591609bc30e6c1be4d7f94061cbc4e58b4f140535663548814974b11443ef4815816e00c440a87e313ee280c4f78d1513f903c606980f0902b00c43f180b713de280c39f870900622e9430b86150a3235644ca881517032d3c4e548159e9a0ef45c0881508a6071427a4d59816e33064f78a030e7e38a44dd4ba5816e27bc5e98a02972315cc2914b7180da148a582c22716092d8622f87de82f3023400f851b02f2187205bc0b711171f8c018480382323b42366c99d130a2cb44ab45f9946e1f1c14fc22321810726046808b0f21070e2bb8f0c816f200c0e48765016e0a7c3668ec30f220c540e185f9111626f44e689db1ff216246709189132d222e44582e107222d822fcc1c910061b34761829f0eca02dc273888b05c302f45d2861d0a7e185a0e1c1c910061b343c8808b053e1d9405b86d1006228d432182e10bf2070a366c29f100607243b280b70da200c4046856d0aee15cc78581c316e21b3446a894b13f226f44e6898113fe276c7fc8bb50dbe16247d6888704661ea4670833d132e34241d6866919820e32366c573011a1b3430e86152006187c3de83f506ce41020e1c6d1146a187430f864702b2400c0bc85bb014a17bc5c888d5129627e44c089ff13b625a45da8fad110e34243348d9301f6077c0e14b918c86187c366904520812dc62fa8f3c839302dc018828b0392200c3828ff8907b140c652429f8e0a02da0e4c031051602dc0e48705100620f414f8b6197222cc45b0483d80620a2c2a880b70e0a200c54581c9107a201c1fe8b911d5e1ee45b8802d20d610cc2188b311286242c79f4b91a1ee2bf431a90b496e322a454587b922aa41ac19a8b91166227d2545d153136e1d9c4dc4a758d9a0d8241ec08d1872139c269846b08de10bc8378f0f0bd202f405c8cb90c2e0d8c30f900716623eea401c6a9016d0ffe21787de853f0a7c01841c9839202dc01886d10fbe2ddc22984510c8e190c3548abc853f30e441e84e6839300c405b86d1011a28d4793861f05161c1404787df085e11cc23586a90f721cac8aa906b039208a482e8bf720b226da145c44f0fbd07263548b7105d5056e77f801b0032) (ReplayFast.packedGroup 6 0xaf40d5887297870abc1f844698a361f9c35784691e2205dc5d1cba317850c5e18b8792a3531da474544698a361ac435986a708d13c4628d86b10d661abc78886fd21f5441600d80192321440e4c7832d134511a67648ecd008e01042344f118a361abc35986b11486185482380470ace3c42880c769139143ee5218615208e011c020856709f5416e4e289d313e63f6c61750558ae618740bb8eeea0a30ee47624c83990625a2784c6ab0d5a021a777c6ab0d5a0222775ca43056a0aac89c80869d6746a44cf4d71a0a227525b2c32d16c9320e4b18d7512c12a8e4d68eeb1349195632a81751c8e442c04246558116023487d451b8fca03b6076851b20aa1a0c33f86550bce3bbc3f38e211ae2404c3ad905b155e1ecc18491eb15463acc22580511186441426784f90ace0cac2a28c829ddf03b428d90550cb63bba32ac0ed0a364154341867f0cb61f9c2f38eef20b62abc32a90090d6e1ad4482909709823edc5b14eef98ee0ed41e083cb1f6e40ea55fc9911dde266232acd71089631f44618f088a3703b432a86830cfe44043f391030a362afc710901323d72d3c8f4c9f9130226ac11e8fd6957f179c63b86ad0bd62afc0bb8017227f11dc187465581da179c3f391010a36311c2ea85d9022617ac26984cf05c23b4432a9105088a0ad41f5847b040244fa8f3c8cd1216250c51851e5918a240c49d8a308ec315343b05191808e010c2ef510181da1f9c8c891e50bce1adc35a9100a323179c2ea85d909a6133c35b911f20fe46442228ee8a3cb1a0c33f9191088a005a8f1cad713e5440e54a80eca18b265c4d5832d132e26ac4b48c45872e2e525bcc08d011605d40428703057a14fc88c451b8886146c3f383b501da0e241198c7d0402311412f86b5061a0fac1fa88071fad146e07683b515e604742218c7d07122de476289411a2e431428d84d90c3a18540b787e70cb215142bd86b50ca93fee1278296861f0c3c1f84ee3823a3b4255fccb1023e2afa5bcc3b91d8a3b8c1dc8ec516f1311e2ea85d9188e134c8814fa984ce28b25ffc4ff09fa150c1954aa38bce04541dd8aa317fe3ea408a83bb1d663fea8d9c5e7077230fa881cd611dbf187476f861696f319fc34185d11a2e2de2838c4fd09323af2771c67f0d0641c2762c4551d8931d64d1872d134d311e2ea85d90936358430e4c45808601141c640ed8fca03b462289d313ba27543f391b2988b03b43f390b10fce440c4ed47f7885e403224acc7512a103b63f28c4707821eac365840f06c6030477187e7188a43dc3fb84190886478c07683eb092a254287bce2121ee2dd23fbcee3188e1f9c71083c10f561b2c207836301821fdc3f38ee31c42281c7ee89ab23ca12547ef8980a3cb16245bf8968a3c70f04207836308862b1c35a8c4d20fd311e3f28ee3188e1f9c8098e21169e3962623c7e51dc61f9c7108e590c6a1eac3658c4723c626642388495236d478e2c48a511322396c4d24c478c6a0ed457986b501e635e44cc89f30e7e311c5d48982988f2bcc2218941218a04348db4495988e3b3424a51e18a3e186a837d0bb223a3e22771c7e50d521eac36591e120de045c4e489cf0f7e08cc89084431dc547864fd8b5b13e941be3f386a920f641bc50345eb879a17aa8ced1c1233a3dc28efc4a71c75465e5219196a3bb0ce43f951db81b6042c05f51c19ca6006480b91c09c4338844e351d98d0e30628ebc06d00d61d828eace8100e205bc89351d39fee254a741ce811d060d8c11480e300e147467298dcb23823a9a8e7c8f109952fa668b8ed117d239428e6cdcd0579472e3e78a06a393131436e404b8ffa2cd4025820f04e9471e31b905d83c21a7a24ac707009e17cc24a905ca1f311748e0500fa01e47045a88e53a1f205dc72951c182ea442c8ce500f88b6405c22e801b201d4676045868721f630621e7c5f30e0e0f3a87dc5210e0543e635a8f02a1431b7469c84c5095541468d989d29dd742844d54e21a0a2273a365ce210d9628148678aff13ed1b2e71086cb132a3bac4ec50c9820228a44424eeb93961f8c50186350b123bac4d483a921113bae4e58eeb137542de4f789cb1c96280a710d0550cb638843f387e513f6287484ec6a919a138863f387e520aa196c82b90550cb6470484e8e2121f64322845c6a90da1422687c87a88103089c04046cb8d9646743f39089136e422c4fc50898cb61f943f3908915fe26fa844d089216e276a844c7e50cb6422482bd057140d422619f8a512111470657f89dca36f2cbc4b54f899f1225aa8dac017003646d2623c5f3009e1c1c661869503aa072c62351b5803223a2272cd4f09c946b62a3832aa34b0ca41128ebaa33f12e4038449589fe12542805161945220c443291610a5e12b28ced0550d97272c36589baa337034c31b85a8a31b337c7a48a2f1a5a3e9606985a89e931d0c3a8434580560d12739c6411ce53c5e0278f48913b007444e4231846208ba759c01d1d65302622f8c088847108c78b4f4f87863e92749c58b1e9d106620c8e9290871d0c42140758aca01d26a1cac11a8542ae00d90649dd305dc7744f498bde42aa79ac0411e91227679a817e8463227411848158752205280ac1cd202935c600d8d709d6f1a2475b4eb1867e3ac26aec01b1ab92c862268b2098bb01bc62e50ff8b6643fa76ec6211db9))) (q (q (ReplayFast.packedGroup 6 0x3b8425087e5017a431a64fc9ef0d0e1a1475488e1241e107c64f8a029dc31f9405e89ef13fa3b847d4c61f0c8a2e345014ee18fca02f47708f8f8fc63e4a770c7e5017a27f43f289ef0e5a2fcc22d8ee11f1e1f944fb89ef17e6116c3b3872d1dc21f7414d87109f1f1f9478f4ee196023aa414d85030e2902f63eb80bc9d0336fc5308e569c132e2c04381fd1dc23a049074b43a0261c3c85292028fbb16d42de85ef06a2382205ec6870d0a02f430f8645193a2d0c05e86450c1e187c34087dd003a038405f8f33195e414c8ac4f3388be3d9c81a47dd817a1914809861f1e6612843ee4f33817a19141768b4320263c9c160861f0cb6456489887b9244633bc4ff8fcb11aa25a47e2876714561a7c8ea879f03c23ea25a1c0bd0c8a1a1430f86870d02196c5a1801723fa167436280a520263ccc22f825b07120ec41184f338b3a2fdc7c74b43817a191430f86870d0a2d0c64ecb51176e3b025a1c0bd0c8a1a048fe861f0cb6167489886c5a0261ee44de8997065e421224fc7b9226d08c63dc910e817b1a1c34286810cb6167411880bd1ee6005c00c8f711dfe2d4444c8853006e1cb435f84a111e24754255886510de16f484785030e2a1c3c65282a30ed62d5426585c6817b08c43408c9d235e127c87080e1094212dc7d585b902da02f427084ed00e22e1457c90130d8a1afc4f689eb16d21d9c89a46c5a0261bcc1198251197240a482182050d8a3efc4d18961066a2d0a5c2d1811bce3c6a24fcc9d235e1a046498af904621f8c8098681193a1a1c24f84a1096243fc7d58087170a0d9c3598205043a1b0481489eb13a6268c48a8978893f1f943408c9d235e08c42de908f0ace44c465687eb08a2127c193808704063cca656c49b195936764378b5509963672917c393199e11441c5522b937a484667089969f1f40647c791d58a6a14bc34e50858f5227fc4ed92290b2a160c7c7487390e627e264ec231193a421425087e320314216052801f003a1a1432d85bd211e02e429185250fc61ae422890850b3a2fdc7c7d019005a1ea42468cef095621944348ca32082363431d880907fa10044c34ca39f96244c4f88f8f132d32761188687193a12847d58ca3170a301c3e49018993b1a1411885b501d717bc07547eb8e12014427d454f80da12dc61042318d0e1a14340865b04623dcc00b80191ee22d445f488990e5a2f3c1028c9d0942153c8d785bd1c6203041cf80fd19762dfc097891104d22c6c1de8dc28a9f128434386850032005c7b9889910c6374c3c783451d82386c610806d242108c6343868508b608c42a78e81241e0fac15591d48a9f1a048d787e3202648ac22d86870cb617dc03684b703d243842de8c93018244c46778a1b15f2103c30983eb0a9e0a6c182857d090a0e4c1de922f13ae27b44b289a713fe25f456b87a501fa1faa917d229166e1c443b389eaa45327e44f88767240144c635886b3010d08c6118913117161a143438f39241e021c25885bd24223082898c2312261482e4c987ef132d44c625b806f00da2e2c89842318fc6116c34386850d6208c42918f39245108c6809806f04621acc043817716020c3c186830507ea11dc905922d8dfe0a42915c7e30eb5367e3b38a2b0f3e0b2c6cf52299d52483c0435227839e1f7a511d0f918d521ce4c889b7215227aa16dc6b7011e147c43980890e52038451182daa44b114c61c493181fa0e7c6ab89309e331adc78c52238f7227e2910c66917dd487e3c38ba4a43b0eb41c5521b84822d5290ccbad1f75485e4fa8b8d13d52dde51a81c916ed0f9e1f38a530f9148566008dc0a427039c1b452118d0a05bc0d3861b061e3dcc291520f80320ad480b83eaa41b26441fd89f8a4171eec887520982e63b7a903c681029d09e6194848504f20baa902c6b10d66021277bc4511ded480e4ff8e8b13e12dde5bb87dea4031cb43ce51ff81c247da8fec45b222d446e79386430c1e446a5eec1e517b947ee6bf85231dbe01b476951f984a21bca8fbc3e9082e0b641f84c19872e3aaa091c01f02ee30640918a430b6202fa8fac45f210947168b785b51f1a445c7234ddf9bbe2ffa89fc5b50b76190c06e86b51e69412600a83909ee71a14343801a9ed72d547b54f198d0a147c30e86b52389225635a88949587005c00d8040912b394c8ec88951ba605dc5614e99855a0c8c18c4a0b81ba16ea1e3c5f11d32039c1e38f190be20f1c50583090f65378619a80fd047a37825b8c60f0b621ad405f808681d716f484780eb093e2dc2704ce0907dd2b0e3428ac297fb2ff44824c978a423b6264ac047008a021c37987938d5e1e4a439c61d0c2a067c0bc45cf8fca0c5a2bcc6b1010d11a622d8ef6862f146c23486b30d5e0c5c0ba81d723e1050635384d70bce41c42ed87b30282014218bc51b0df6146c35786b30d6211a42bc867f062e011c2e78f7302ee44fc3d945798a361abc35986b108d2325c64a8177209247343f3846b1dae21ca18bc57915da0c5c37945798af23ca4379808723e70c3458045798af20c445808086a3e3022c8e651ef933e3acc2e351cda39a0fca439c2bd10e547b64e989a317a225828f5c9dd133226b45e8896aa36f21fc72b4f11939e46dc4ee4d479a8e27ca5d1c1771746290a234c51b08d2023c35886b30d5e02240bb8a430c3a14fc3f38ed70cb2) (ReplayFast.packedGroup 6 0x30a415f82250dae1cac72a82e309e21d9415083930fb21212150cbf70f5241049118aa51296265c4de89ab12d2276c24f86df17a2164c26382a089e31f7c237845104c60a4215fd0410a9d08c61128290818703ac3f287db0c8a3e4c3ed86450c3e03ac05e859d0bee0afc00882310ace184429184f70bc2030c27887650515148e2b7849b1dbd08c615f8b8b046113c63629019168614a45308dbe846303ac05e8d7f0c3a0afc3ed86450c3e3b640e481c5051608c4061835d1f19030e2ce85ef2082030a15fc0bd09e218742b387db0c8a3bdc075875b0c863c9c30f86b3057e224400f8ff90a461f7c2b7823108e611ac7c586ff18c20baa448c0bd09e218743ed86430d6246523eed0130f72480a278c7db0c8a02f477b80eb20261d6c793861f0fba00740b98017057e1e243ef847308d613c417547dd8fb6184405e80eb240a3b62118d01304611f6e05e81228e2b0724913435d879231ca091d1c30eb103ae05e80eb024644a41ae814989763c9c3218229082e05243728eef07d2483c00d85b11e690d7605e812301d612ec491835d0e2a1a9c89486150c2e16f40ba87db00de105c3728eef15091f6e0ba878d0a221ab489c919711ca021c44890fb0ece1c145c98dc286bb191451d894c824703ac05e8123096212dc3f1901306ba3c9c2d991f707d205dc102821f0d82223a1aec4b709621f6c30a412381d60d7479386430fba048c0bb91fe8fbb105c157844907d5048e075835d1e4e105c37281490c86187c3f287e3017a048c8ac8c9d011212740a7856d21c61faa372c45b23550d763f180bd01d6048c30a861702ea0d7403784170dca44bc3edcb91029d1b967758e6c86bb185c0ba86150a0616f487090130f1a14441ae840f241d0d7689c9197194a2242091c4690d661ac4091814f23b21e243728b511d822f4c87d41238c8a253430a90e10a824652075c0bd01d612ec1ae864502461c56353828b08b241543c88e471e11048e05e80eb0976048c2dd87151dde05dc06e861d0ace15bc27b84f90e0a014238ac0eb0976048c05e835d0c862e8c35686ab1e690aee00d8f34824702f407584bb06ba191430f87db0bc217bc00e812281d702f43f280eb13fa27bc3f18a03057634544fb435d8c2e290c0b78c2085771f945018469029e1e246358175184e185a0a4c45d02ea3732075c0eb0c8a187c82980eb0c863c9c05e814905760d741458459171607248e285e11e7204847828dc107221f84157825e86bb052415d80eb0c8a404c30f859d0f72030e80989ff11aa252c48989f1132e25a44fc89ab0ece41a436f879d1692090c2c08583226e1224255886510de328c5f784c90b2a030c44d42bb81d61914809861f0f7202f40758645029e1e243b284692026190c4ff8ec108ba05d430e91190a060a6c389414981d602f42f785bb029203ac32285ef057603ac3228932857727e44ff876720260aec2be879c8577404c88789f9057644da0a4c5ef0c863c9c0a7878906560d7422e81750c3a3b7c24d8c8f22323ce40f2814905ae12121aec46914be006456184f881d702f430b816f0c2a290c610909b029d02f63f280bd01d60d7438a87dd1e4e190c11490451e391f7625d87e513fa16f43f1908f14061a9c281872f194a27da38ac0eb06ba1f947c7435d8fca03ac5f980bd09760d7438a90e11e110d763f280eb17e6116c88d87e501d62fcc4fe80bd0976366c2de85ef06a20c3c1fa87e30fde280a075c0bd01d6187c79386430c8a0d7411490450fb71aac35690f08e2b183c3218f2723ee47fc20b830f0b621c521aec0eb1e4e0b04322861f017a1a1c342865b06ba1f6c3ee801705da410446a89131e3e25a23eec6870d0a3c247b980191d8222645c787ee8fb703ac32180bd097617bc2dd80dd1e121c5634386851ee6006479a435d81d6112488b40eb817a12ec34386850d02196c6cd85bd0bde03ac8708c930fc60d7484785030ace1a9c6568af90e2a13ec3568f0915851c563828cb90e2a275c4dc89f512ca269c4be83351f711c5665c854f0fba1cbc3f78ca513aa26dc85e89a50f4e28fc1e987148a9f276c4fc89ab130224544de435d817a03ac34384bb21c21a14353840f163e483c7848f7317d23a9c6e18ff7113103ae05e84bb0b7a03046cd85ef0d021a141a8861b0a061f8c353854f0fb603ac05c835d132627fc4dc8965065e0fec41ec3a51a150d76228835d1c4e0e449178233145627e44c88eab136d0d761ae883d17ee1d9c65287170e5e276c4cb8969135626f483483d3147d20f690689b681d712ec0758d9a8fb702f425d85bd1b3617bc1a8861b0a9e1f8c060845b0fb602e418783f515a60d761ae8993134e41a45a3435da4161fbc834835d13551f6e25d87db056a1aac043454f8d0e1a147b980170a9e148a3eec96323a6255a3edcb010fb902f63f280bd13de20f425087db107a34c425b84b109423aa43f280bd13fa2fcc34386850d0246bc7d58967193e26ec87f908d09c213b47d48e09140627644a3890f11a21e2c35986f31e6609444d4897f01fa0e6c51c8c8916aa22127d4d181170a1d7a41ec7e5017a27bc4fe8fa910793c7e34e869f03c23b860ef8cbe907b3aa405e87e513fa27bc39690e10b7a3c7c4fb8ee1107a423a770c7e513fa27bc5f989470bee116c3f18b3714051f6e32287da9d53)) (q (ReplayFast.packedGroup 6 0x1a140a48687002e394c340865b014a03ac25d84a10fca1f8c357901d10e633bc1568179064645dc13c88c5131e27c44e98979106e0cbc1d18e2907f61d144098d9884f31afc361873f20f105e607584a1097602f434281490d0e005c72987e30fca1a040bc86af203a21cc156865b19de1e1c00e8bf708a209e435f82930e563c9c30690ae84f32314481898f12c227c44e989a323da09e44424293894212ec43986bf22e20a4c834873f132d0a4e25086bf0d8608145448cef0542084c1718327052608cc39f84ea852712dc2588e9906320a4c84a84ee85c71cfc4c042ad937a2f144da41798fca03ac25d87e3017a1a140a48687002e1e1c72984b7094221e474780710c1e183415690af0e560b8c751901d01e604345fb8451063208cc0bc86bf20d905e635f837d1345052605e814902f2153e78c849e89e31d942b74179817a03ac258905f02f113be27785b8857742e48a041a58a9e1b0c81c8ad920f105e63f180eb0976052425884a1017a346c90f8018829302f407584a1097612c43f181491e0613c20a4c6870d0a394c8078bc51d8103ae05e87e501d605e479386430c8a1abc0d291590292007c07085bb0bc20aec35485b10c221c843c282da8e430cac26f87ea8c2303845b445b19caa3c6a15dce531e323ba20a4c1a5017a03ac0bc86450c3e052424f86a905761842232c6dd13ed0fa636e89f88577022c64b8f028293191432180bd1ca63c6487c82bb02922d4476085b115ae08141f441a581d60a0405e81a50d52119477885e110061762232c465017a03ac0d282810ddb1e1400b81730e421872232c0eb02f2069423286450502187c145871a87ff0a2c1ff86ec8e3702f436287e50fbe10bc3768cc113291bb65fb86ed15b2261c4d8895917a2266a376c9db12d2265c4d583a5147d1b1678c90f9002d11962f78a0a834b02f43548179017a03ac0d28f8d0bc2119424f82810c8a187c308cc9d0d6a417a144c87317ee0a243de8ad9158222d44c389b112b2266c4da893108062fe2144cbf711aa252c4f889bd13b625a44cb89ab126234e41d282888adf1b74439454f936a2b644f8452789d62b644c389b112b2266c6c4911289d7276c4b4899713560e9488944658fca02f407581790d5e0a0479382c10c8a187c78c91c121f238c444a8c6b1d823a9c00d8be91ee20e941968853006e218c07e8b07147e24946ab8d93047a053c4988cbf0eca213448d41a581d605e414080bd0d5e191432185ef0576127c19584651d8e069224fc08d0a3e3b62232c0110656124c27b42bb817a3c648e090f905750a0690f80bc834b00442f785bb09ee140406e8137192e176426f417981d602f403086150a3205e487081a520be28d20d2c0bd089245fa0bcc12301d702f4342868702f23c9c321832b0d5203ac8ac81a51ee6006400b80470d5e11920d2d159017a18343548f270d0a1a048578e5505ce1abc35a8493175a1192075c49f0fca1f8c34281790c860cac3068f2701d61a1c34080bd034a13c43c382ad215e395435784930fd60c8c65784eb09ee114414044f18d0e1a147608eff1ba6357471444eb8d6e2dc224fc0bd0bde1adc89f417981d61a0405e827b02f246bc49190e10b7a423c29085190ace32b403886a908cb1a1c34280bd0fca1fac7818d1700322b0c8c34323849e2472150cbf711d625544c38997131626144428a3f04f310cc498417981d61f8c34386850fca16d42f7817917e63b0477f8dd31c622e3c197883c82f302f435480bd0f0e1a0413d80eb0b7a423c65685670a32148406085b50bde1f943f1865b0fd63c0c06f80b9196a01c4156871b054205e413c88728543117c7c8427986462fdc2288319046609e437083f505420afe8348eed12a90a86685895513162c244c2427b8d5e02f20bcc9951376280c4d48c1912cd03ae3f186870d0a1a0432d80bd0fca394c8e08bf31ee63b0400b8f7110c6214c35780eb0c3e1aa45db900e81d702f47298ea723822fa40bc8895235e03ac1cf8e3082f302f47298ea717d20e64075c5b50b7a17bc0608e3116fe32ec01285950922244426381df1429030e3b28a5a817b05e425d80bd01d6030c13d84b7054212847de90130c2a140c839427b84f60a2c84d86150c8e0afa13dc4bb096e0a8477b875b061243fc27586470b5e127c2b3861121362fb435985230fbe3cac27f846504f6097224fc61d093e187476c9075003a3cac5b4825c89d7427c7a6846f06c50a8687f86451f5105e606180eb017a0a840bc42bf85163bdc3c486b10dda3b7c8fd8391039e41d2150c6a70022248c3568b771e4e190c11486d70d56395490c417985420afc321861f0fc603ac0618923017a05e43b281c9171613c476c41798fbe11bc235845108a6323455e81790d710afe07580bd16ed0a863f180eb0186248c05e8ef70542187c32182bf0eca1e2455e84eb09e3140c3ee44eb8c3a127e0b99204857f248c3ef846f08d61ac46468fbb09d62422150c0eb018602f487092051469030e06187e3097612840759018818703ac05e87e5024619147c980bd0186048c32180eb0d4e1ab435582a105162e446bf844f07221f8429342a1817a030c09186431e4e03ac35380110d5a191c3558fbb0c8a0a8430e85231dbe159c27b808d1de217bc2d88b2a8543029435686a70c3e02ec2dd85ef0bc2) (ReplayFast.packedGroup 6 0x24bc4e389cd13921cbc44287b9194a1e745da88770c72123c2a9850a867b26bc4de8ea513710ab63f1845b1ca60324045808f017a0b6c61c8eb9062248543f181a508b602f40648e53055a0b6c61c808b0eca391c36e84c11e1d0ab60d287e3017a11a47299010842f133c78740c9842e1aa405e81a50fc6156c06482170bee0ab427586bb05da023c5d287651d860cf42df8ea521ce26e441b82bb106a1904309433d93fe252c46a8913067a19948e4854e89d71aa430842ad939a26bc4e388f7125e22e4176856f0f0e2d844ce888505d219949104217855a16242ad81a5019202f43f182ed159a289c10b878716c20f5c31a8e4b136a24ec4d18e7309d615e43328bee87af16fc6384217943a162480987a9042e36343dc8afd21a63fa43b383d714b9085e176821713fd0ab605e855b0fc627340d285f7243e15ba064c0bd0fc6156c729845b0c1e0ab435d82ed01922bf44ff87b90f7a0aec3a287471c5e184e334866523cd0326308858914ee1d9c5da91c90b12289c5668ac10a9e03242e4461193f23a944fa42ad85da0ab410b89ff1c9627b210bcacd0ece28ac752821713e10ab615689f88c1f1f8c729855b017a17dc2d7c56f139915e63348e4c8adf27244e3892f11721cbc3b38b31100e32943cf879d239218e431d82cd0aa620122adc1a51ded085e5608bcf0e5a1cdc0f6879f04ce0b2c1908a2d109e2b6c40e82168a9f19a43fd8a1110da45745bd8697059e34b2293c5671f39148e24d8ed8834b1a1c34281a500323dcc00b86811ee202f48da865b0a461f8c76091930a4e39445f48eff102a2bac6e945279d4e02f48da8019002e218c4298037041716242d388f123aa2dd46a08c2f16fe36dc34f8103098e063404b820b11be33aa105c101098e13140818a150b12337c10587730dbd148e0d280bd0d0a1a1c00c8f73002e1abc3f18ec1232613be00b801921dd0ffe01d8828834b069434080bd0fc6148c1ff82ed0cb60aec32d81a50fc6394c1ff84ef0b1226f46a080f315f24842277c1a50d0202f43f184ef0a4742c44ed8bb70d52274a277c3ff034a394c3f1865b09d70bb427582bb8c6a16245ef8b75185e3504513869d0d3e155415d44eb98da26f21ffc1a51ca61a0405e83ff0fc61144176865b0bee22e449788f71382271c4e689af05d226745ef8885105613ac2638bef09de17245aa852313123d9c3548973138a082456b4523817a394c4d789cd1c521cfc35489c489df03cc0db81bd15f22c5c4c444eb91ee22e42e385cd16aa03cc3708e27046e25ca174c33517be190444282e9098e2fbc08184330b92486c1c043ff8d5e0692174c5cd1976040c5048cbf1b510a4e2fa80511d79069605e8681034a275c3f18292834b069405e845105da196c17487e3067a242c4fa8afd16ea3504617869f0252131c0d88f9e867b35046178cef019303cc56685891d4a27e451580c904660e42064c9f9019226aa174c0bd0bee22e449789c9138e1d9c36e84c7098a1f8c4e6872f17be2cc43f7870f21ca18e41668804834b02f434087e3034a0b6e14989d684f70ef419382512459069616d81a50b121f8c3c586810cb602f46a08a27185e33bc07984c102f20ba4379825b0d4e31c4809827a85d316243f184510dee404c174827b9b1a1ee47178afd21a609ec7f442e9a21e2aa463842db8fc6069405e89c9135e273405e892f1172196c5ef8641166218e440486a710d227148c58b48834b0b6c3f1878b08a2196c61784c10d6606942bc91f30de5069632d8c2f098205e437b9013034a2d3c88741a5834a286a16dc3d1017a1f8c32d88b9125e272408b89cd12e62f7c59887ef0c720b6c171c6a713890b6e5e78cd7178d0aee0d88129012d0ab687a9216854324bc4e489cd166e2712149d0b11662276a144c58f0b1a35cc3f988710992160434e82cf0c662022140c5890b9204040818b7f144e30bc5088bcd103229cc06a84cb11e216aa064ca77019228aa105c4c5020604048b98d090e86082c360427b979e2d2439b87a9094e0cf419a867923ea25ba13cc86f0b9217345aa84cb05461dac2ad871284ab2b3c0d2c177226105e637f91f882e728dc3078a4e82932fdc1bd89ab130a2ef44cd41198a461872075c45f04aa0e4205ec0bd01d612ec25b814902f209ec0d280e10fc609e4008828105120a4c04681730c2e476c05f85af0232377c30880508527005c624878505b63c9a144c0bd02f2487a140c2890ec506960758179034a02f425887e30a9e12ec250905f215506960d280bc82f3052407584b7097602f434086850d0e05e400e80e1002e1e1c79982811d1e32bc05f861302da01c4664828985d20b9c5d642819e4e18342d88cc882f31a1c342814901d612dc25884bb094202f40bc9065017a03ac0d2c4b11e0505e632291810d6e233a0a4c179029202f40d28ef10bc2176408c921f002d06960bc8149017a0a040d286ed0515069614087e501d605e413d84a109761f8c05e814904f2407400884b705261d943c28017035e05cc15d86170582187c2d78ddf034a013c293803d05110a4e14087e301d612ec0bc8149017a0a4c1508c490c3e1c6a150c7e501d6128425d8179017a052413c901d02e6185c30f83fe852702f413c85ef01ba1f7c229846f08ea005c0a8851f1afd0a060bc828084f3394c3624179817a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7240e781c318721f8c05e81490a3e287c76b8fcd1df905260e480ad039e06940e182a10baa2a1c0798c3908d611bc21787e3011a17a46b08f070c2e187c1b1814920d241044cb445d939a0e065db89c48543072426980ac839f02f43f181c9015a03240d285f707020cf422c8f591ac615cc2bb856d0c2a1874543816f022a19642a481cf1eb21d9422c82a10fd612a4119891c87031f8c0e4808d015a06941c084491c8e3c3a1c0c1c9015a15dc90341cfa0aa3d620e4c0ad0192069412181c90fc643e40e780110702118408e8af9150e176422e84e107160e441d8848104be07640fc81690e9e1b5a22ec11d150e130423084f118710e060e486a9015a072405e87e3034a3b24064824321f2073c22984310d6a30e43b28ecd035e28741c0845d007e13047d38f0b15421fac8c8851901e6073430b861f0cb2060c0d581a918862fdc2ac8ad9158223544d589f1218a265c1cc8d571a9e130a22ec6dd143910c60898de2839f069406480ad0392090c2298782839302b40d280c90486073c61c81c90f210fa61b586e683931a9c0e443d789ae02b20e4c1c9034a02b40648243039e1f8c61c876509ae3c2c5508503039a185c30f87dc852726d44de90d3176d073e0e981cf02322a1a121c0172209072605680c9034a2e8c0e48c390fc6056e3c880ad034a03245d181c9187202f40ad81751dbe185c0108ed716f1072622e9017003646420adced114be2a1a056c0bd015a07240ad86af0d95056e056815b1b96113c0ad80ad034a03240e48dcb085e02f43f185af002211cc12189c12162276c4d889d5133e0cd48318aeb176e25d44c5855b13a5090e05686a9015a07243f1815b1b9611bc12182930b12156431a8bb7177a42244c74293817a27145db861f143d090e05e83d682b702b4354815a847f19048ad8e7282b71f8c0e480ad017a03240d2815b0d5e113c3ef8765048628741c0845b00224724566855909d60a4c31a8467106e37b43de87b907fa357429b8a2f166a06bc50886df047e2d62149cec107d21b7c26082330d6a2c845fd8292870322e449788f7139a26bc8da89c5106e06bc36f8d390c821cfc56b89211c52350c83b415b817a1f8c0ad8243a162276c5db89d282b716bc05e87e30192072450e843108b62b3427585590b86056c31a84670f7a20dc0d78ded0f720ff429b8a2f14222edc4d1820711be0cd47d88243239243241c045c3817a07243f183d68b831dcc8a94559937a392c4da4431819202f4174c8b9125e23dc4e089cd135e26748da89c7066a06bc3d488370ab21b842e185c1070210c417445598b2a164c1218241142a2d5468486651bba20c436e81e30ab21a8a2d7c6af015909760ff825c839302b406481a50fc60cf40e4919d0a3e1adc30e81770d6a008a19ec36b08b2372c32a8be885b71e140a741c988921f8c0d28e47015a195405e80c90d5e47446e587df236a3b04728801b00321d94429803723262dec5ba8835239230b406081c90d761bb46e9840f06c60efc71880c519d5072605e91b51d82392c80740c38fc6280c4fe80bd170102b605e87e3019206942fb80c3067a113c3ef87650f2215cc16d85af015a12a41198d7f072102b619e80c3034a113c3ef81c90fc6391c05682330eca02f42fb85af09531b7c30840ad889e02b4625433d817a1f8c16d80c309521f8c05e85f70679184e75d81f904c5156e54786ad04c50cf62d78c710b120cf47528a39134d12a63f180bd05b602f43f180c30bee06942ad86130892391c06484a90d02103c50d83eb02de3264110822905791a0631a85891d4a401c72d89a6895318d42c490131f862dd475292170f8613ac4d389ed032615e417b8ad709520b448f34613922627fc30989f88ab716bc4e040c38186156c3538635194117d64cf8399131513be00d84ee8ab7030c0d280bd0fc603244ed86c5089e0a2c3c48ec10d0226f43fa899707523dd42ad83890bea014437586f117fd1a0622781750d02473412c8c008d8b1f8c06189db0b121b1438989ab147226f2291c809166a1fcc29181011aad1c4e0d280c9029e103c3c486811d811b162c486c524551bb656d8d4f22c22dea362c1a5019211240a78e470f12481476040c38fc602f44e689c9034a032436286ed018602343c487df08de11ac1718bb715ae187c10283692006185a061c0bd139a27240d280c9236a114c3ef80c305c51bb60d280c9017a053c20787890d0246d2362c72f131238a44d788f7125e22e422481170fbe25cc3b287890e5e46d40d78f5c8d0f036c58246858d662412340c17508ba0fb2309cea50a9e26aa307c2d905790f0e11383c306c113ae26384ea8a9f1d9c560858914ee47245158acd0af2090c5268a111a8220742a7872d179e46346cf456f82de28ea2adc11124390c7e399831f0f3d148e5f78a29020222da275c665185d116e01f803b1c6e23ea170c32d1b09032605e80c90ab6146a156cea513f9085e00f82168193069490f81a5011e0ab405e80c90fc60b6c0458ef71d9a2e943b28ec31d720b847cb8efb1db2140c5f6845b0a461aac3f58f671685116e04791fb01d6021a170c0bd055a1f8c0d28ef7067a032416d8ba5011e1d942fb845b0c2213ac1708a71150d13ae05e87e3034a023c15680c905b6022c5d28ed909d63b7c48c8b9089d7069410b445b9172) (q (ReplayFast.packedGroup 6 0xf2402786ff1c5a09442a18ed109aa120427e80e720fe12cc83845438dfe0f240278e2d0276042c0e981e5010a30f426880e309fe13f42a1855b9e9a154e27a807084a3094419382968a9f135423dc58509f504ee09d847b079217cc261cb190fd111ee26186ff02760f242a7847b06d1153e26185ef040a089c2a783f5084a154a2acc9df027e274a2a9c0ad0d5e13c47e5454f8276402a261c3c90276130c1b1420b8cba082a150c6210cba0a82261c4c3015a17a42f780f307ea1094282c4f113b604fc4f344f18db61ef223dc47b1d75139e58287052265130e1e480f3027617bc2f483651632081411383d71c4239146bc91e289531b6c31089e6870f127c14b8485070e098a24fc08f01160c9c14b8aed090912061e4804f187a13fc27e81e70a8611967a68fa300e10cf6131808f01160cf21ebcd7113b90dee0218125043a092c14a433d89be007c09242db874a0ccc69b42a196f6019434e84a10d2102ae055819314490a262c589e885031e9c19c83370b9615e468442798b2222ca12ac6450cc226ca0a4c149015a281c4ff876913e2404c48985f71d1648042a98fc50e222dbc3e88e5705f214120e4c72b1fe9052606186450c2a140c0568149135a269c8d489a28293030c3228615029207244f682550cce275c69a84a10a7a2e7c7fa425593da191486f88dd0e5609545f58d3484ab2bfc13c41c98292030c32286150a061da47458b6f1fb634d40b9cef117d9052632280ad122e253c50089f30e5a2f3c80d84a122de386c060814900c634d42f789dd12d619a41cf80fd004a04bc34d92010f4a1db41368f6c829302b44f9901b09422804322859d1a6a05240e440c384aa05cc061865b015a0a0465489ac85030a0414480ad122e28044e782a10d4e00c44fd8b930dbe153c4c1823313ba2a3c341867f064e3dea150c0ad05410a26140865b015a236448b894f1402273c81b8999065a0a8435389fb0dbe30b436e877d0a9e0a2434e869f0b0209a416d8f2f16590a2631b82890f510bb66b6857913b90b6e1968269012e0ab6069818f06a90a8679e8a6884d306cc0d8837a82e7196c0568173018609a4140c65b04f71a9c66842698186196c13480ad13f63cf44d686450dba1b7c13d9037073e46bc4b5427b815a26b44fd8f3d172609ec2f0893884f702b44fd89ad185a253c48b88d913ba24e425d91c9098e17bc70d8a4d12d641bc0608f6b025d09a635380c3818609564fe80ad140a073e32d8b6e8187196c05680c302e7281c5b789fe8187030c32d80ad039e05cc4f941cf839e196c66880ad13f6245c4d68a01139e3cf45c9872d0dba153c5e792010b020bdc80d879f094e0b2c1908c110991073e89d859d0cb602b44fd89ad140227cc0e781499e7a27cc4a7891711b2277436e84c7098a406c36f8c2d214229344328b550b91030e134865b018605240b9cb6f13d9052606180ad0db20a0433f86830cb605cc5b781a50292111412a4173818602b436c82810cfe1a0c32d8b6f1392269c0d28149082a11140b987c913260e6417684451286242c466872b113e09ec4b28d67179644c213dc32d172a03447278215238e355209bcba912f9030e05686d9050219fc341865b122e253c4d68a0113e6273c7bd8bcf040a406c39b84a1094e135c1508999084a09ec4c180c30f92192419581371cf225ac8e38678818727cc5008bcf04220824102872d139e253c48b88d9235a04dc4b591c7166a202468e80c2826f135c2f48d67077e13e409b836885431cdc176872d129e23643c78cd713061bfc19381791d761d944b5879f238e28b2140c65b19de0a8486f8b6f082a27244d389ed13ae139c750858916fe040c85d82ad13260efc6198b190d2a03042a885a90c6e0a02156c5891c26233456d82ad0e8628bc8f388331b210ab644f875123cd0a8648b89ad140227cc4e78d6d13ba406c5e78d411f12081408082a1133235bc51c89be85432b6c45742698cb61b6413482790cfe1a0c36c827921be2dbc0a48445082a0a8453e8bcb1c790a867c38d5e84f332a432290df16de23744f689d70e56227c6028b6f04f22fac8b7427992863a844858bcd14e6275c2f790bb12ca164c2658cba84d3196c0568a0113e607240e7c6451692128469a41c9815a26b45a484a122de386c0e49037073e039c4b541c9818227745a488f123aa2f3c39689ad122e23642ce81c9133212ac0e780e710ca26fc4b580fd04f1073e10289ad22122c6c4b58f89077a03f465d812f122209a44c141c9969223c48ea8bcf0e5a26b42ce878f065a335c10681c90f3e303c42341c991e2475446c859d0ed612ac2f788651b3a3e220d2d0df1401056e3c38b60829f212c15241498036005c00c889881931d1471540c38d7e477c3d440bd8b120e647968adb19be13ac2bc8a30815b1f9406481a5015a05240a787e301860724635815b1e163e9c29088e10d5a02f43f18149216d072605e8dcb0f0a147c5628a1f093e05b476b865922863bf20adc0c9029231ac1eb84c1029202b4912876508c9030e0a480c2829f02f40a489cb019206940a787e314060cf4156414f829203240d287e3029e0b6c511414f8fc602b40d2814f02b602342b985770c3a05dc787415b834a053c064815a838705d476f4149839e069405681c9038630e422782a10d520522150c1a5015a) (ReplayFast.packedGroup 6 0x51c0188425079209f4131814b0fc61a341418b1b051e05fc23981d8850700c43f18ccd011a1e5403782050506121422381a51442145c7aa41a5834a2f3c4f58fd11e7d052e06d833d028e01bc21283c902f6052c1418485018210943f18463022e449c1bd91bb0c3e16a213ecfeb04fa2a6209dc02f093603b42f7804f02760ca4038827701b60cf443e8125171109de1e48b18827700bc1e48b1909363aec1118071043a0f240278297005e109407680db028e222c24f8277027504962128124808b036c43e402f879200bc060804506c50e0646b888f18ce2eda09dc4af0036133423d4045805e030402183c908fa2a42017c0430792013c09d81db029a036c01782270e0a1ab414a86ab008900be09d80ed0bde17a41c08e2107ae162487b85a90c6a1a645038fe11c8a00bc57a438181da17a42f780ad070212044e643818db612041c0413b81da17a42f785f302760ba605687e884ef09dc17482628937010c1e480e303ce2a42174c44d17b909261e4804f0c260a5a09dc4df09023362076c0430792013c0a9835d0182039c06d81db03ca04ec24e85430492156417484a9093602b4076803117fd12a6174854300860d740f2804f0792054c07386ff0d4e094400d8ebc893712a45ff42e98086013c1e4815301b612741ae81e50a8609242ac813b03b6039c0608505008e134424d856d0952010c1ae804f0792054c06d850501ce04ec24e854303ca09242ac804709a2126c2b6801b1c4e076c060913305d115b605680ed006218547658e968ab3175c267911e8a8712740218f5b0ab2127402783c90086054c07385050a8602b407680310ada0ca403885850a2241f4280456d8ab2010c02783c902a6039c05680ed0062036c14b8ebb03f2011411384cd20e11566282804f0dfe135427f858500e2151e11183291d75150e09d804306ba076c02783c902a6036c07380c11dde0ba2254c70505d30ba426f84811382270c2e28064893b04ec021835d03b6013c1e4815301ce030432d849d198615d42b587050dfe1c1c01884f9094212a434484df89021a7c36d89cc895338842d5858b13d2279c4f08d7513bd1276021835d03ca013c1e4815301b6119c124912d00860d740f2849c849308741248018893b176c233c68f015a1a5209dc13b0086013c1e4815301b6039c282833d093a21f209dc04f0792010c0a980db01ce141419e887d084a04ec03882231f8d04ee25784f9024b1614085d1ad0a8a1f22021c13b02160ddc087811502261414233833d0086133c787813b0a860494383803102160ddc2828467021e0cf402184cf0fc6044c08a804f0d26023c2b5826309f2461c257807088cf119c254810b0226043c2a181250e0e00c409d850502f604541e4804f0a8e15641938313051e087426f80428ab33b4423184d3081e0fc415982b900e2010c2578c648a8f114476884d30a8d12a6233813b024a1c1c2a1810b0e0a0ddc089810f00620f2402784df095212847f386db1f89151e34485d48a0b0f2407184e383ce30f226fc10b099e044c08a8543024a1c1c018813b009e126410b84f90ad63b44228869288cf0494383854302161c141bb8113021e00c409d83c9009e119c25484cf09f215f426f85851da20c9c35a901309c612141fa84f10a0914ee4fb8a2b13f9141691489fe89c704d41b28363040a0fd436084f113e1137e09d83c909be30f40f3846489bf0f2407181350ab512a6021821d04923b4426984f90b0a3d341b044678216044c08a810f0a860f240278467026a079c2548ed108ca12bc021821d049112a60478f23004212bc131918700e1119e085812509c61c1c08a8113021e04ec1e4804f187a038c2ad84af20fe08741248ed10fd21a24787410b824a04ec1e4804f0216043423384a901c604d426f8425067a3fac83f8223050601c424284af1ef2133463244df895203042338543024a1c1c01880f30ad912a608584670a86049438380310e0a04ec07983c9009e30f48ba81db05d1119e09d8466821704ec085846781ce16ec8d7854916d1042e2a181250e0e00c4382813b01e60f24027810b1d3a076c09a8b1905d314142ac82e913b60e1e39f8eb485d338dc09f84c113ce1b6c2338c230d4900c60568030821704947d98543027603cc1e4804f011a022c08581d303ca075461e80c101c60e1c26f849b05d212a429d8703159e194229dc61f00220dec2d444a99382045c00884a885d3074c045808d1f66433429d8a1b09020ba229dc425090a0a0c7e3438783a6156c06080f3070e41fc25784f90a8a151c29d90cd22ce15b21c3c1d30ab61c14079833d070e13e42b38545219a15b62408505938212a609f89c289030dec25485a8870f0cf401080f31646161c866838707ea14121c3c21d1f8d0dee2c5858913a10cf610e84251f8d04962a1813b0792013c092808d022604440f29133126a0cf40108ebe867b04ec1e4812503ca30f407181130a86013c0468387092613f2092c54302760f240278125187a120419e8ed109a613341bd801d021a098c2418296867b04ec24085430792013c1938ebb052e0874127833d021e133c2e99190824b150c09d83c9009e039c06d80e3026a15b483f838709fa13342678ed1024a0c9c7fd456d804208743568b0f00320dec2698ebc870f41fc2578f4d00e20ca41c345438276))) (q (ReplayFast.packedGroup 6 0x113c2218983000e25c2402c39b1479200e34f8ee10d391fd64c58cdb0cce02b44cc47dd803217523edc10d22491f66356822a8dcf40cc1b14131874204c409781df229901fe06883a50e861f642d5807f0f4e1b9a3ecc0d1074a01cc35e82db06b6065c6fd47c38ee2460c3ce47c1851a129451745c78b8e172c32e8c7a8f2b0ec4579479188aa39aa3c0c5f11c191dee31089e884ef3d243a182768ec72c341f647518ede339a39ac68b002d037e06f80848e6716d42dc84b706a23ce41f64721865a3112030c061148602120f4d05713f106860d081e88e370ae41f844538f0210dc3e8403788a6114401b471392d61da44b2470385ce08b237bc9f30cc2277a378c44707d51bbe22380168ddb008c37640458d621acc0228b188ddb1abc21283bd191a1f8c043872b16320d843539033040a1ac46e4907f1f061b040a3454b83ae2fc2043c3bd0112152c2a690e1010e10941b0821d0d620212240c9df179e278a043c6a70d5e1d6a042c085010d02261de8cbd1e9a1202043c089010e005a338c67119351bae0b4861a8dcf065c42146cb939618ac4f246c58ce2279a34cc0ad13a11a56344868b09ae05e400b469385ae0bba348c3ad1a091a3e19b83390fe6142466946819e4e46ba301c20d001201cc1a9819319e513be1468d73091216aa273c03b007a249447743d58f9e0c043e943818a9616d21afc6531709090e2c88604841716d42dc854b0f19019e20d8066829710bc68240679e763a3200dc5e309ae1bec5f0801999862ffa00bc0190036005c0a588d700ce1f8c7bd414b806e3a9c00d80671ef6005c00c80ad0d5e319c277410388de2c6a053c35706a6064c16a82c880cf019c1054037806e3dec08180a70f9d040e01b876f1ef5029e32d8037014e3dea023c443072101063d38b930f9a418a01bc01b0032005c05680370fc60e0201bc01b002e0064712814b18d601046e180190036005c02388e9015a33b42c5886310a600dc7688d170c5639bc73887b90b4e064c16a8537145e040c44086810486394411e8ccb07aa3ec4749855d0c09040e00c801b002e011c47480ad19da39c473781930c561ee416a885310c6162c2d38537166a20ac40488690d760f440dd848b0959011e0568ced0082370c00d8019002e218c01b87e31d82011c1e88be918ce3fdc2738065027e16443378b930206197426287730c05011e00d8019002e011c1af88e48d03006c00b801911023b445de8af91ba50d7e0568ced1da22a0c57c8b8e808f006c00b80191102052c63580411b86011c768891506bd139e00c801b002e011c768835f94da3dc2121c393073a1a3c472414d8b2219c466985c7091e1432020c14d00823dec105c7cf0cb6029e33380a6829b01047bd80678032005c00d8066814f090c7b840699a92025c34f40419da2345c03480ad19da006400d801700823a9c357820b11ae21f46e980a70f5216442c5814d1ee238f4474420b8c4a13ba0a6c0190036005c0238ed10b22162c7b88b1111d1010610586d91da2345c0348e51015a33b400c801b002e011c020814d1c6209e47b88a6d11d21884690858b1ba616a443e83bd0182139c1c0414d9da202b4676801b0032005c020835d079205342f485ef01823dc4474862116e9082e7688d1700d239440a58c6b0036006400b804103b60d7c71880230792374c0538399041603041ab820509060a3a1afce51015a33b400c801b002e011c76882791ee23c3c536865b0f8223a2105ced11a2e01a472880ad19da006c00c801710c6214c01b80231e2e0d7c4748f710c42082a0a5c7e50032005c00d8f7b0d023a9c3b7814a8d031bec64a414b8d02052c7b846818bce1a02347c44f071d1a0600d8017003232c232cc6f70de5180e34e869f1422160c416883b030a143430146558b7615245fa4641939e18d45034613819e16a2308c0c101ce16a44e745078a0e1dec38745c5801602a47498d110aba14322e1c6670cba16be4d680ad1341161e5fa85bb097a195a2bbc9a51dea26b22b9c06b0cad15b6503866113cd156e65b8a068ab3241405c8bfc8a8f3d4430b861b0ba215c409d4543a22a26aa268cd6d015a0dee268837b138111b6665846d06fd14164ef89e70e6a278a26fcc7b13a113461bd8c1e899b19844d044b9883e0fb2254caf7136d127630f8e62893719844f04481a14601c223dc7410ddd118e102835a867b1f9c50342838c4e417213ec489099109de360879f12420b2c1339076834b1b6c4f38621139905fe09f80f315f1051e6a38f3e8277075423341258ff621d42c48d410b8e20a400584ca81db46948cf4043939e35b42d5402f852e0a54194822e8047010c1e4802301b62a4423e83c90046036c1b14023824a126c09d8071005e0f2402786ff1c5a094407685e9028e1bfc25c84af0112008a0a3c125093604ec038802f0792013c37f8e2d04a203b42f486a70a9e051c011c08500460e0479480ad0eca052e5538f7a828f1ac40174125893604ec038802f0792013c37f8e2d024a09dc06d887d09a212bc27d413b805e1bfc2a3402f893603b42f485ef0be6010c1e4804f005e109409d87050296119403880db028e088c8c3833d0ab643047f6414b87922c6401884250792036c0a3833d10fa052c1938e27090a0c4c2228451051e333410286b50349052e06d833d10fa) (q (ReplayFast.packedGroup 6 0x5d45224aa1877e31e254ccc1507dd2a3e1b2822915960d8a543c79d0f4a0b2c17a8a2c81af035c00491488fb312ec38085ed0a0213f42b487d8950b143430046758eea19d43e74a798daa10ae143842b14f11b565428a3b01d210b42de86d506cd2a164a485bd097a460253cc287045225241b34a718cba374409f4a678e861b02530c625225515fe32f86230afe1a7252fc10514b7173c41e4a4f8d56046a526ce5f13fd290e3b489a68bfb17f46524a3f8ee6455251ec0d112c528d64af80d1138500ce019883c893b1afc3dc84a1093919ce2c8867301f6172217fc6e105fe1b72519c3ad1bd521f606e81528e6b0dcc3d440b18cba18943de82d5016106c63448734816316442e4887d0d3e37b43d48605036202c459a83d91f3128c63188a66944f05d450d4a25885e3a7c2db4a238d0619fc00b4a1d820a20f2386c3370f511a3e1db868e821f043c2ed468f822a3d4233dc4b70b750b4e33d82d28a67112c22680168a0b06941c98a1d0a0a1a3c29989ff139a279c2c586610e1914ce6d281a50f7a0cfc6f68d490a661cbc4f1453385aa356c330853317be3cc467a8a1f886a23ba347c1a50f723694489894b210626ac4ff89cd13ce0f4421d843d0b1615b46a48bcd0d1e1ea2282ca1d034a14143dc8aab13cd141650e87d30d4e19842824a1d834a42d450342fb85f6073400e42fba1aa07340bd414d8b2205346cb800b05f5283e36187a9041a3462484cd1d121216aa49cc0d307320cb45dc85ac925f0e641968e1c907b1f9c4de892f215a1a9c41e42918bce135c3ee829100a11bd637a85ed097613f428084d50fb1074e0e9812092671adc042492f925e24e44b88933135e187c41e85ed1202354c2da83c1136a3b542508d33130d24e649989af092e20f2499c59d0fce434a41ec939141e146c49983c1107924ce50789330a3626cc4db87e518ee26fc3a889b0941f24cc6d78a0e8fb312ec8d6832b0dae01bc3ec4a0f941e24cc3f286a91d1124e649c8932941f0f2c47c893294172c144a4c6ad0d5602124a3c28106f924ce3f28933136d24e64db89350a36390c77a89b280f301e44de4935879a23e2499ce69125f1f9c4de492b841a168c6dc45c58c8a3fd22b2c56505ea2fba03cc8b50b1618842d487bd0326169c3dc853712560b5459a8877105618042458b310b16181430085c502c601e42864923945e20245088e3b1aad246e31f8612923319b4695869e80bf19b402f490986921ea2065c33301960d5a2d1c7a70b451f0636086bf041a1f02472c6b10d6641fa38ad17722e501d669f807484ef016c13b40ab805202aa213c0ad084d05de0e8871481c305c48f8408581c202120b5c16b010905c60b880848237046c04240d981b2021206ec0dd0109036e06d808481df05dc04240bb81760212052c0a50109007e00f80ee82f7007c0bd4181803e060200ec01d02f5047e00e811e82430074090446191ca1184474c38b18fa4492230c46115d9239657c811b1ddd1a1e348811517b2118422f8cc51f0a3594356825f0d0e0212470c4d30bd2175a46bc61f123d233e2f084bb18fd056e047808b08ce056a45bc04f141d22ce52b89d0913f279c32e89da83d315b40f4489b999a1f3a44cc0f306b905b60b68084912b16245684463877e3a0a16cc3f508c5019e0d482870c8a038416c80668b3f1ee42cf86be906310ec51987d483c730bc5bd869f0d3a23c40f18555106221bc26548918d3e187c8df488f871a0804743488b8d4e1ab43ed8e8685770f5415d488181ce45d243ec18f032e1a7a43cc0e50c8e16e21c1c0e7070521ce2f887b284c307e41304863801e4592087c10f1ec9213e4a8831885872194436881717de28a402e82c30cc61664059484791f2146a3c6cf270b6a16e47d584b70f19211638383cb017217b43d945c38bc62b922a3c0b9092f17b414843c597aa211218bc5c3133d0a461e58e06845f213c30e84971f1902e628d8cd5152a218c1e583c5003a02e428d86fd015a0c5c3f3884704a63e0c1488e07002a08bc76b854690c70f2c05c851b015a0c5c3f38473181a2abc423484f803e02349044847909e211c4e689bd20b2265a423d013169e429a1e2c8450a3502e628d88450fce404c05688530a36211c00e886314f202e47b780ad062e1f9c43983c5052521ce3f389ab0a86269c5c689a2878b146c423801d10c629e405c8f6f0fce404c1e280ad062e2abc86f8a191fba2d3c88048638fce02b428d83c5062e0fd42358f75155e213e809884f10a7281c320c6410f71213e86f8fdd0cce42c43de484780de088c7a68fe2908b1ac435980848f0f320c4b547858f0a1e1c00b477b8ef6273a41ec9b3135e2564690898690670e2c1c48c93003a097a414c9770b1625ca40cc1d51e0e16ea40ac9dd0b2227a21cac395139d02fe05f8084900f26fc197899885130a244e7441b883639d41f880bb0336019a33bc55d054a212c422807d0cee14a20cccbd9022a2fec6b4410d8726333c4b683a512a606640568983100e04144b88d0512ea199c57f897b1ea60434789419992da201c682819885df17a4506419992ee25d432e896d100e20544c087e3020a25c420a89770cba228c17781db03321a7c05d861f0c4225244b948158c4a1a7c3de8bbd03b60fd44b882ef890a0bbc16b83ea85df0bbc18283ea900f) (ReplayFast.packedGroup 6 0xa243ff804d03ba25ac0278a5483bb0784590413393060cfc0c184a1129e245c4e7843f0bee07742f08d350b760a1c32680c106520a3c4b58cf103c20a0c1d28a7d0cc604cc4fd804d05ee1d72147c28f009e13045d941dd8bee01644a7891713ba333403288f10d3e2c4425581dd05ee341a21fc9e90c8a45bc09185ef0cb641744b5440d830601642508205140a1aec46c89170c3e1a5c313863713d2273c70d916f029234d42f789990fda27745dd820d11e2029443141918306015c50286bf09421b0410286bb129e245c3d2879d05ea103430f81910c4e18dc35189e9139e196c8b7814913321d6410985e50642277442686690ac905263da84251fe246fc0a4440d8f3a1e9417a80570d8208144a788d9122e1a9434e81e103ba018c4b5807d142221441908ba90412266421283bf06d2039c3088d73139d099e50286c1040a1afc4a788d9122e103402d85250a6a12942978d3923aa1a943d28063036a0bd404b8bcd00fa21441908ba904120e9c13389990fe63fcc4d6833901ea0df2206ca050d7e1b0410287e9129e236448b840d0426083410a8983150e2cd44048801009a216c4e788af1a3a10fa590c3a5026529562f484f90a02135c018485b91b2253c404886909421674255848914aa030442d896b051e17bc19482870b690a3e1e4804f1d760a3c37f82330dc227ea42dc3a510b5295670d89e900ca27742f085ba90b7236448b812f026603cc0ef869b197e23c417b89dd14fa27ea206c6c1040a1afc3f48999084a10347f889ad10b6121c246848906ce3f941b0808512d60ef45b18a55168a277252acbe114fa075408f485b8b3a253c46c8a55084a081416082cb04220a1c3cf89830f92021c1de8ac506d203a48df440d8fd2266421286c1040a10341088b3b1305103635f89cf094e266421286c1040a1ed44a788d9122e2cd4404880d145e216c2068b210f52163c68e867903de260c54383bd2182160458d89ad137e3ec41ee4b2191b2245c71d8361075226b2368c5e102c234d42dd8c7f00a2021403884cf0da12c5e3fc81b51b4d2c462658d0109552c3619d87a8960316043b5920095271afc3a08b5c94bf2034404884b0fe6122c5948e8a90a71fe4404882f0fe6122c0dd42c98426299c164455b8ab61ef450346eb8356069c3758521017d1eb606e85ba8def19143e445f38dea380c5c6902a889b1904140844d0df6146c3f381a50ada07a45db8aff13d515b637b86610ada35d44f0444d8c821f9c1e08a930f6617cc3d6851b0f0e0dec429844d1b5a2c045634853999a0f5c5bf8aa28f5b0f0454986af050219043f388530f5a3f72429c2810dea214a3d6d0130782380c3dc87ad15f9214e3e782808c8319041e08c77128e1aa44298280928f1a9c28d464194be1902429c6f5113519063f386a90502251c4e6864113ce31dc2c583b510a5251e3f381a50d520a0437a87cf0cc22cc44f14853932e396c4d5464193ce276c00989fe88e330dc4e0428185020cf6354885285030cf4140847086db0db4503428193e60a043f383c1140e24041b6c73f0c810a061b682808da3151427c42818502179c42983c113f61adc37084c10bb61ad4757436d93f60db44c1428193f6260c140836d847a0db2140c9f313f62c343f386e10dbe1dcc140836d8da226b2140ca070e7e2c444ee894f11b2251c1b6828096232d3c3d489cf078e20524a3c9dd129e236448889470af204043868d08928f17044a34b0d93e6260c4fd896b0da226b44ee87e710a6281c39f8b0d0d6e37843dd87b9107a0fd430f83e5148a2c3e35a80ba961b30c44f44b01925a1562368c6d110a511361e0844d161a3be45804b0d87820e347438ab783f22ada580c1211d5d2a3e0738a8e95870fac22b8455002d24d62f58b0090a7214c4e7893515862c0647c83c1079601443ec4ac39402214c3f38a070e5e273c4f98b8d0c3e17b4689493590a6273c49a8853139e17c450087e7140e27cc3ad8c31171a27a430f8abd8b6a0c2470640fb81f603dc509485394021f9c7528a068e671f9437a8abd14ae1ed4399903f07962404429473394ae1ccc37a87e5207d1cce52b87b5157a1bd45618b01015a280458689010f020f0481d8c270e652c3605688529603295c37a8add16012c263f289ac96031f944f44a578fce1bd452b4873877621ca52dc08506c51a1635986b1010a1a1252bc7e5140d1bd65618b090f660f3437a490d8d621c4e35980848deb1da43f389ff0f962c346c087130eea1ddc37a910115fa0344580805f13ae295c8d989a7072e1ef4486840308021d148f34a5796161da43f389ff0f961c4c37a9101161a3604068897d074224343538c84921b295c7558a5b13c51bd63e58b0d1b021c4c3b487e713fe2334485877716162c3c4be805107421bd48098d47121a1eec41e84030802006c4eb86671006187c399c90108de17b439946f58dea2c2a587c49716152c3656183c10f662c263b487e713fe179c2f689d722022bf4580c8bb0f2e2d3a569c76913c52b2e2c88e5a958b3cf44fd4abd96162af43f28f3c95871bec5858ac30fca2802561c6fb16161d9c55ec7e513f52a964fc876713fd1c9e393864322f11c9e35a87268f233f844fc44a996c6286425447278d6e018407787910c3637c400b8ef30e4d2916522830f0c2e186c2b88016948b)))) (q (q (ReplayFast.packedGroup 6 0x273c758818b816a062c84c82c503de399c42440b5805638a439f83fb0f7a14e414e87ef05d60cbc3fc880d105e20fc42587a904320b1405a84f0847f06540158e290e7e0fec3de8539053a1fbc175832f014208fc406882b102e20fc16284cb06aa0e8c10c800909e307bc85f44cb87f61ef419785a0832b0fec3de8e290a720a743f782eb065e2f941ac83a5005206543fc880d1042212c2d080d6884f0fec17f87bd1c5214e414e87ef05d60cbc2fb8e710c621b2c45c88f70ff2203440488211096109c5f28359074a035a213c3fb0f7a0cbc21387a8858b0fec19783df21320be4162448d8e7e271221fc90f11a2284a213c5ff1a3207bc84c434787f62a0c05683fb0f7a42a464087ef101d0bfe21382ff068e02b485489f2884f0fec1a387e50f6a156a206c3cb0bb90d1e854834705c624d43e582e313d63f440038f451fa50d1e1fd82ff0d5e363217fc93505c72bac17f90a905c6146a17fc3fb09e10bae1fd8e290fde1cfc4a186a912750b8639f87a4851f02b447f4289891a1ea2139cd4f0b4e466c6fd4267879607ae2f68c3e83c33c9c88b8dcd1ac2298a0eec4b10fda16ea0dfc6b50109064607783f08293379c6bd83668257411c698861a82530d1c5f140a78b02197c34e409f8fd2187c04f84250f921cac099409f940a273c4cc894f11b2245c099809f00fe25aa04fc12902661fa43da8a05013e029a094c0a5139e04cc502894f11b2245c4cc812912d601fc1d280d117c63862094c3b3024e26644e787e902661cb450087410e861cac04f812909a204ac4ee8adb129e23644498b1713ba300c56d894f11b2353c2d3869f094e19a4357871513f504ae30f8945071504a61d985e9182e40ec71388b703ca005c50685751a1d029e4e789990e82253c46c8917135a40dc19681290bd2052405386bd042624e40958982829326644a788d9122e041469f812b8792013c49b8842825326644d689cf05c2277207bc28301ee1c5204fc0a50fd204cc3968a010e5628140798129013e04ac3e488dd08522a6c76984b71a6a277409f89e90a32186a095c0f30c8a193c4f4813f13ba178408a8cf10d6e16ec258811a813f04cc39687e9014a266450087410e861cac502894f11b2245c4d69037065a04ac4f4813f13ba17845d582050d7a084c1068983013e0a1c3e3832905d60acc4df87a9141e165c424880902ba04b61fc83e0813f1f242dc80c1013d04ae32286f70b8a0fd425b8d0a825326643a1894f11b2245c4e781290d8608345498637121211ea094c743139e03cc4cc872d1402253c46c89170d7a129c094812b0b4a01fc31b8d2d12d621c408a89dd1a82199471b86970cd2355426587730dbe0bc43d1412b939e253c46c89171a9e04ac0f58dfb2336034c50b87a706b226fc1fa8443189904ae35a915702363c42094c999135a40dc8d840a58fd204cc3968a010e861cac21287c90c3e05244e78129025604b405282890b4e40944a788d9122e0efc237896b1ac2286c06780c5137e2c346fd40a5825626b44e784250f92192451b80c101e60294361820506cd0296060894f11b2245c35a836706c62da410f8393077e260c21380a512d626fc0678335190e37ea096c72d14021cac21287c90c3e04ac4d680f3139e1d0c4a788d9122e16b42d48be30b1e0a2435a864b146e19240c8836316d20e4c1df898306fa25ac11a812d03c237ea0c8d07f234e087c0ee412ba2ea1ad435b907e8253273c3968a010e5610943e4861f02520ea48ba80c10b520a2435785f9111d04a64e7872b084a1f2430f87410e86281446c8917135a064434e869f0f361e5c0df91c7073e200c0958983077a46f481682891aae04a42d4412b847209cc137812b1c2d06fe4e7894f11b225ac1df8023205a260c1ce8b9304d227ec672818d0b52359c26841918e5610943e4861f0cb606444b583bf004606fc268861106c506fe2f485d70982135c5b141918cb626b439584250f92187c3a08743140a0e7c0c889e9237a260c13382ed037e07046be837f047a27ea133c65b135a273c3a08743140a253c46c891704ce27746be89fb16c617042b087fb111a19f2133c39f16ea2dec33280fd019e129c49141918cb6273c4a788d90bee162c32f8663199a169c2d484a7019e031438a8d7d13f505263f481330e5610943e48a050dee19344f481490bc20ddc4b581910cb6198c5f089fb0112260c1d385d9129e245c07981df1cee26b20efcb93047a0df41bf833510bd06461bb896b0e56109437b89e90e5a28043e4861f0e86281435d894f11b2245c34e869f050615f40ef847b100620ac0c880f304ce26b41cf8d5706720cd40b187a70c09099e1bb864d22ea1abc08e80890b6645f43f541918bc229f44fd8a9705fd05264f4864d0c3e2774666881500ca04fc34f869d098203cc0ed857d02923e248ba808900a22eca0a4c5ef154104ce50286bb0fd21b0435f82050942099c0c181910afa16042068133133210940ee896b03c21a7c21f828f199a19140a4428f8bc20a3a21fc7e9084a07744b581e10d3e196c35d89cf019e16a4268843f06c20e4c1de812d0fd612960798d7c887f130426b8361077a0ea45b1428f86c20ef402884f90a02135c38441dd877e0d82099c4a1040a28144a788d9122e084c1068983026616742538adb01e216a46a7828d13ba) (q (ReplayFast.packedGroup 6 0x42c444a8c05159a16242d58d85066a434c03086a906e901861ea865b0d6e01821bac099005e0ce419b8bcd142214bc27784a720b50cf630f8069032340b40a6c099005e387c70e8d49179a28444138d85117a25d43d4858f1ae6041c643406993822734602866700d1011601f80b3013e10940a682e50c3e28dc0c8804513822ba44d74045884a0efc816833d086a0114806433d9b0a26c20c8cd6f0566087c35a819085cb109421191be829b00fc04f814d13ae27242c4866706e9053601d80b3084a00fc04f82e5029a187c3e4872b0ed2388a172c099005e17dc3d38e1d1c3e2d6c57387691c1634bc4e087fb085e3fbc2c6887f07d60a6c59f414d807e027c1df81990b522d6c4e0409f8f5613445cc809f029a280204fc425077e027c3088b18813f187c04f8d4d13e505360118983077e3fdc02289fa80d300bc1ea8bdf00d101e64d98079135d02ce01f802305ca33341df812706f62e6421280b31ade2c6406080e3029a0cf430f81e2867b1f2451d87d312a246e20f1c5a91c1e270a0a6c77b0c2102ce1bd8ccd029a260c4f4877b139e27744df80b30af224540f1414d805e026464d87d30f9e0f544d989b1135e10f43ba87690ff6384c43f814c85cb0efc3d580e70985021e04c8acd010d0a3e3158bb6836f0f741f18189036d09c622283eb060a1212043ce2f1e6100fe01f80870c3e46bc2a14087807e26ac3de83f5077e00fc4d58fe5133a021c172403f884a0efc01f89a116323f940608f4b133900fe212828e807700ec1ce803f04e20b964d080ad0f561fa4147c3bf16320d84071820502f2268c5e789a7237e1ad451b821f01b509c601d839d1fca26741df86210b1616a404389ab0333030458c417994764362043cd8b1cdd00fe01d839d07ea109421089ab007e1a0454189a0807f00ec1ce842513560fd42a187bc8077008c01c83bf007600fc4bc819904e2260458c836108460304102821f010e28dc8df8178810f008c0434271807e00e40118979176e18d44b9419980760efc1b180db004600fc4bc803b077e0d8410286b502f32f3c4be408792e625dc4148cfc807f00ec1df803d86c20d8c11086ab01b500ee01c8023084a26041fa8e0112e500e62f780e71fca19ec7a6402f8ac6243c01c802f007623bc1ce839f11ce008c471403b805e00e42b1890f010e244c8bb89070076238c1d388e70d4e145c48183f50d5e2d9c485403b805e066401d803f06ee0e0c51988fb05ca1a0447f85910b9500be01c83930ac6243c8bb890711d60e8c1cc83a511ce23bc47186ff009e1a9c12986b3005d00e601c833d1206021c39f8912807302640cc9177120e0a3c47d8be10cb60cf426b8087122600f401c889715ba23fc0568a23122e1ee43dd87cf0fa62f7c31c83f50eca05e44738b9704e22ccc47582051c923fc450f4087810e0cf68bb86a7120d021e0cc8563121e0cf404388e7074e0e8c1ce88e311d6220447740878ac6243c8bb890706fe238c04388eb073223bc3478564810f06648bb8907084a021c3f18f4f2212145c37b891711f623cc477867111fd0dfe2b1890f22ee241c1cf83a511de23ac2128516867b240c19e88eb09ce00f401c837f15c6239a1bfd177120e16042b2433d807200ec19e88e306fe0304097437f807a00ec8ba88ef06fa0dfc19a842f16322dcc4798e3f077a254219ec4251fca066647b8563121e156c471819911ce15d448b9177120e00f401c803b08b61604477839f1dce139c09788f311d6030419e458187623df47a8455b91ee45dc483810f08b5066647b845b0aea245c2b1890f22ee241c2ad839d074e0e8c47788e311d6066434888ff085e2aaa2adc26511ee156c477858111d616844718cff11e615d400389168b4300e401d8ce88b03156c4778039007a09c410288f722ee241c01d83a905fe244c2c088ff0332238c09780c11c720da22c0c8f70b1618ac73883f514960da22adc039007a09c42ba891700763b9c49288eb040a23cc207803900760d9c6b7855a8aeb45dc48386a712061abc48580ad11fe1f8c7b18912821f135c2f4810e8ac7158c2b2c8fb051f00ec01f85cd027e199c14789168ac745dc48382918df63354148455b818204bc47145399b42089414345358d5a1aac3d6452f866e47721bacd410fa60dd43d4451787563dbc472836289e326bc4de8e711365059e15c82b302e2059c28b807089971b144ed424d852e0a641268f20884f0c5c8f7436d8c7a33721acc7670f390cf62078724858b05ac03840998132252c3f1833d129d026e11382fe81330b1449d809901361e9439786a912850cf656087690ede250c357893e85ff10947f842eb8cc23342170c4b10b690b1604c809b05c10a066de8320847f221c11b86e10ac613220cac3bd1635062e3838ae481af062c06b8ae50501062e383828081af17b419e89f30fce0db205ac2ff05d60fec1978e290f7a1fbc14e8539016a16740c585f70c6206545f2835900521fe440688211096035c1d28cc6832b062c1fd87ef053a1ef4714853905d618c4015880d10960b142ff8ce083170d1c19f8de9047e0654714873f07f61ef414e87ef031508fe1e8833f0f6a0bfc714873f1f261aa44f740b585fe08fc1a389cb0142281421383fb0f7a0cbc75880b50b420d6211fc427068e38a439f829d07f61fbc3de8195047e) (ReplayFast.packedGroup 6 0xe341198af48c1b03bc30d460b93b2433c32e80ad13c9180e305860708fe189c0bc40b7999e25fc05b89a88bff08846b7452f926a190221fcc3113d500be017852e8133026421f4273805e026413940f7813203da0efc02f0132077a2fcc09919c9177604c802f14bd176e017809910a50b2604c82c881f700bc04c80fa8b9700bc04c8a3e858700bc04c82c28b8b026401787c08b6700bc04c8a9e8b4b00bc04c867684ef026413b407f805e026403f4131813204c223dc09908f51396017809909c9168604c86028aeb00bc40140ab805e02640554125805e02640924565805e02646fd4563813200bc4984523805e026429140bd805e026405e43ff81320ffa2adc02f16a9152e04c87148a2300bc6754505813228b2025c099009513de0178b5881e3026401780f0840f00bc04c820689e30264724434581320d12277c099005e2d72274c099005e3ec20aec02f01320572273c02f01323d72266c0991e61130e04c8f2e896700bc78a44a9805e0264669447f805e3462231c02f013219e2181c099005e0c0a22dc02f164d114604c88848847026468443df805e35ca1eec02f1a390dfe04c8d2c86eb02646d84075813200bc03a435f805e350a19ec02f0132354219bc099005e3552192c02f0132376a18cc099005e33d2185c02f013236aa04bc02f012d0c160178cbe801f00bc007428d805e0a32173c02f0fe509c60178a2884c300bc04c8a10842300bc04c8bcc83fb02640178bee83a700bc04c87fa832300bc04c880a80fb00bc04c807c830302643fc417d8132203202ec09900b905e604c8808828b0264517413d81322cd2099c0991791047e017809910bd033e04c8a14818725ec6ba89788167103c37840a5871a074c1c4409f957626ea043c13313e501e603c81b100321e2c34a805109ae1acc35384510fc602b435886af010e178434280850fba11fc23b86e9109e0d9a043d013034a021c22e87b91356279c19b804480f31abc3538078810f02640178cb91b4a0694809845d0f7226ac4f3898113e23f2c4ff89691f8a021c2c58f4b042239e439b80cf10a501e603c80ad00322f8426b85df1ac22ab43f181a520260a4c22e87b9010f26ac04f89e680f300643d584d700f2021c1de85df1e0e130a043cd7d00f2085c5f080191ac2047c78386af0d4e156404380a516e6410c28291fb0a2235fa052c0790032358478386a7010e2f8408f85590d5e0814116806f00d602941af8504814b01e410b806f003203cc3d58d7f1722051c05286c118ea1cb406189b8810f103c1f8895106cd01e600c84d70bbe35842a58a1b00321eac03c86a709ae177c07981af0d5e051c05290df010e17dc059813d137246a42818d7e827b02640178a1914fe19ac4d38c750ff646a48db86be8167437c3e680b31486030e67d8ee7197208cc7af40b39c1626e2043c03121be19845694079811602343c9403f9d0a41fa01cc3bd153900c63e78c4f099a28644d9401980720ddc01f803100f200642078086813f162c51c408787ea13c419a81a50f7a279c4e680458b161ea200cc3bf06c200640378023077e011411686ab00c101161df8c8c803300e403c8087008a17a41bb83bf013e1a240d8868b0166079c038832b0032133c2e986e502fa030c0a280db0a021ab425f40c386d2087c05f40198bd2176c09e8018816706c422886890bd20ddc01183bf090a0c94195807101c605441b485d309ee030c35684b30165030e494822c813f17a41bb8023077e175421882170bb2134c25180170d5a114425f832b0a0204f4242832506161f7a043c03900460efc3d580c3008a021c0f3807100460efc3d58689065605e41df85e9013e176c10f813d0946126427c4087810e05e626b8a750e11027e04f8368818700c401c85e9077e1eac06184d309d205540ab811301c6005c0388325090a11443f440c380f200c401c83770bd2008c2ea8651077e1eac5cc81b10d161144242832500e2038c0d6901f0e12118c35681810167036c2518150813f04d42ed40878bd2175c09a836280f302b4022cb99006300e42f4803f00460efc3d58425008a02b404381e703ca2c640a281351ace00c404f88e10bae0d8400b84c102f2098423a848312a20fac03c409f8bd200642678c8d01b5021e1df8b19007210941df87ab01c6021c1b08179013e1f24172861505ce44f204fc425077e17a41b08a37043e310406d4087884a1ed41df80c314460b945108271146e1834192904b090901e618c8765095101160228023077e109458c836105ce00ea022c02300720ddc21283bf0f922c641b080e30ca601bc01dc1fd01b61aac116403980761f8c01f803b0072008c1df804480c3036c1b14045815a0694022806100f2103c22483eb00d237cc2424069860a1a4a030c099015a06941bd833f113e018445e89c113a216a47388eb5032603247984061815a069419f80610f7a1ee4064808680c319744e14045866a0dec3d4403b816600ec34084211fc900ee059803f0076008c1df8127013e0114030806921622d6c57e414d86720cdc5c98ce30e2d01a6034814d066a06441fa840f0f7a26f2030c06107ea3d342078519067a01a43de814d066a26f219ec61f21a60cd421a8c9b07be196c0ac861880c301844e080690cce2ba43e990d3085e1adc1f686b501dd018619e81911b16))) (q (ReplayFast.packedGroup 6 0x20f43538ad883d3058c0f4854701ae1f3c35786f483d3058c06b8547213a058c3da83d70172035c806842f17362b1a0b1c0b90b3a058c1d78aaf0899058e0b180b903d20b8c67f8a1c83d302e431a81e908431abc65042e38f6a167428d867b0c822afc690878682c746cc05c40a98152061c0b140b981720b8c06b859d0a3619ec330864115fe10fa171c29108420b8c06b44218172167432040b981722a5406b842105c71abc31a85f28173167417185cf0cf6162c05c84210f6a396c55142e381721674171883c817310842ce80b9079e108406b859d0cf619843e9842f0a5e132c618898e8a5f035c330883d193630c44d144cb9436103c81983e48843035c20685e70a8e1a9c84e4239a13a035a0f4c3b50bce2ad200dc01b0fca08e4148851b03d108e600d82390fca281c29783858b9e02e434542398fca281c26582390f221f3a11cc2390fca281c26587ce86f305c41f642398d5e295a0c5ce850d7102e628d86af0171038611c8378803703840c5801b0dfa170a00dc18b01c20e14028801a87772ba441e418b8fca3f740708a070f56062c357822e861312ac361418b8fca472a070c7e503d217b40c587e50bda27e43c8898101c240045c989ab0e4e1e341da81199e6e110c208820118be097a070c9810fca27e43c880e121162e4c4d540e18fca14bc4fc838513fe47a43ad85ed075e2c0c53583091ffa04642da85bb00223b4c7938643200a32d42108ff309fa038416f844b09090e161e786eb10e61bec37583bb0a5e1f9450389f90dda40240738deb120a30041c286108ddb27e41dd87e5140e3cdc67f823313b61d447eb872713cd1bae4c087e5140e26ac3758fdf13f11bae37d87808a5f1f9429785e708191b9625d85348a5f1a9c3f28e58881b10342974685960a3a1a12ec30d04b918c60fc825e8a8f1a142a387e5128e33322a3c5470c611a163f280d7126a151e34285471fb51a163f280d70d523f6c3578d751fa9151e6ba8fd50f96333437585470dda1b9441e85cf0d0a335c3fa468587821a12372cd751faa1f2c6668547020a1b9422647079046098237bc19d05f51bb624d89748dd7275c24dc6670cba035c056867a88eb1df421140ff8d7e0bdc8ea84ab01fe219220dc3bf2425019e21284750936237414382b31e8e106c23780671631126e3a68a210ea632f4074808908de39d44a88e8c88eb19148df816f1489115e0a2820682a31dbc24d40dd8bca115c37588dd082a0a1c35b82b30d6a037425183eb08ea11bc0a846eb8bca1bb435a87e3137e179437589b30cc21adc2518a7d15fe26da376c8a70792013c35b86b501ba128c0a940e581ca138a375c64510f242348df851915351ba621286ed0f911b1619883330d86003e00791648d3319341438645083e22745e145018746375a271c3c909c50ede4ed89d307ae30c434c41c5838a07340aa42c3801e21b2127c767194a1c4469c879f058636fa125c04f076e092c00b824f0dd201c425b85010a8a16d2088c111116d092e02783b70d8a01c475684b10dd2092c8ab887c8dd30a5416f82968d8b12dc2c285008d03279c0d28bb68cf71f94362898d01ae19ec4ef87e713ce35d44f0868112ee1abc8b189e28d8b035c33d89df0fce279c6ba89e10d8a270c372c3c112011b2e3ba82608d8b1f9c33d89df1c96279a349c0d715e61a2e22680328d031f9c34581a50d011a2e1e587ab17ce30fa340c68b0cf61a02345c7e713cd1a065db89de8cf71f9c49a89c3034a19ec34083cb163e26342f58aaf12be2cbc4e84681926a1f94320467b8cf60f0463b87e501ae33343e786a90e6519ee41e87e7126a06944f38bbd131919e6047808b08cd10b60d4842d06c519de108884104890e6e1cd90e88ce32a6c7e7466590ce0982329ca730421194602e886c8c7b0fcc18691cc8ad3046c74344fd810a3a5477c4493897613f42808569092518c63f280d68bf70bc428244478e0a111a29cc705123e233c51d85388ae71a24778452b80de15ca285c45920922bc224ac0850b71115e3e290cb1441111e3e28538879b20ec1304285897615342a282851b410ba611387051b4103fe0fe80ff04e10b5e4c68e8d1365001600282c78ede018c3e7400596de0b5c54681c103a621fc130876f194a1c443dd87b9032e0b1c29585fb028a001428542d78ede1e7c17887be825703bc095422f8e66352a0ebc6ab0d5a036a0e5c6a71615070e04783b10a662c7204ac095002d05d646c88c90ef2233209cc21d03290466221840f07523fc41f58389061a1252070ca230232363a04ac45723990086070802102ea02b42238a270386025430b86450272079411785ed0fd1050e4fe89930732269a09cc447144e05d404a86170c8644648a082d7038602b4322808d0c3a2fb420880e100420764242813905d208ba09cc143027216ea04ac1c3088e289c070802102ea072c0eb8095025614542de85b50c623ce488c806b05ae37fc3f641d7815a03840e5844702ea289c3228f270c8e190c208911905ae12140eb82e98f621fa20ebc1cb090a0ba41e681dc8387111c07081750a4202547808f2705664462070c17501c245042238dcc81c303840eb81d5222e18f404a40e1811a070c0eb817507e6080c070463d82ea0fb46e6851922161bac03846318042022c79382bd012a384428a8f388c23) (q (ReplayFast.packedGroup 6 0x53603c8346806301e44f187e313d200c40a882330d5e2bd44f0405f8d5e2782018c07913c61abc4d087e313d227843b78031172625da018c7e313d227843b7805f13be2c7c018405f829a03041de807913c61f8c4f489e10ede2684212867b13ca230401880671636270c1028af50d821cac4a680190c3e257c0f1805f0efe130a0a6c3bd163101e603c89d10e160cfc460814d13be09744f3803d19422d9c5c382d703be069431d83f5040a106c2788ff109be268419a881306fa07b40cb414d829a26841ac89e91c0a08cc0dc8a2b13c10d6603c8b5b13a105360a689e704bb01e44e887e316b627a20a6c07913a2230401e81df029a0ef458f822713660cd440981970e1a0dec4a48364832f20dc0cb813d066a156c1ac414d8cf6279401e81df06d601e44e888c112ee006426f825d0e1a05344d9833510260d6212ec7a706fa1a9c11e89e0829b01e41b5867b13ca00644af897713a215e42e38b7f199a112471a829b04ba1ea426088c1067205343b2865908ea27821acc579106e065c29142d78e7a0b443dd41df8c721cec3dc41978e7a0ff43dd407980f2077c385833f032e2b4c7058d2f085e26cc16b829b14ba277c58f86a712ee3fdc4f041978fc627a203cc67b13ca077c1b5870b067e279c39787b90c6a1fbc1fa819713d201e44f083591fee2ed4652855512ee3a041de8a9d09cd065e3858d2f032d180630f85b50349077e300870b134218140dc825304b627a40ef82ff084a3d840d0842f1c1506861d486911552121408e81a083bf279c0ef86db0d4e3282302c9e11ab218064d081519c0a27a48c4842f1c161f443e989e30d5e05422f9cdc11eb20adc0d8459f8c9e1a622bfc73f0d7e03e43dd4531833a0072273c9df190a1afa0e6c2590d62455a0dcc7e313ce07344d981b9131a116404989771cba11a635389de868f1abc4f141cd8fc6279c1a3898d03731f8c4f381cd0372274432d844f155203cc0ef8d41138507363f189e7039a26cc1a3898d089e077c3c189c31d4a278a0e6c46908b23d643c4801709ce312c1c881cd08ee2bc2273cf5908d21e2400b84590f0609648e681cd09ce2aa44c644e79eb2094c4bb84690f12005c22c8783035e278c3b288c10fc6279c39784e68a5f06f40e08d40812308cc048451d8b1a0b9a170c2e10afd125617084948a272b0c222c6f707e50b162ca87a8819b3d2466b872d16921c3c3cf87c305ee033472b41e99182270c51a85a90b1a16b405081e882cf0adc1598167002e144c28e82c48833111437741979182278c569872f0fde2cc4872879d032e0b3429884f08617110c1854387a0663e02185caa908320bec50d424b8bde2a3a0efc3a903be0d841b283f50f76252439f89de83bf077c74883f51e9a1ef425b8b4c83bf0ea40ef81f91c0a27a41c4842f0a662b543e989d10cb63bc20efc0850d5608144ef8b870d6a278a0e3c3a90a6612140d081c721b900f60ef867b13ca1ed41258977074e0e744d0803d13be1a044ef895f118244240738fe5070640d44d98f4d03f214947028bd913d233345ef874b10ba0f54185403d8cf627941258977074e257c0ef803d07ea3d3470089c301ce12f4469403d83be19ec4f2824b12ee0e9c4af83930079092e33d81df072627941c389df044e092c4d0839f0a5e257a125c1df070e277c12587b5034a089c5d890c0870f0e1c125c67b13ca077c011895f073e268450589df0e7e1eec1fa88cb2181077e33d89e5131a0e8c1cc83a512ee257c0ef89a1131a044438289df0e7e1afc56b8215068904462f780e50496079408841df8cf627941d2895f073226841c981df182e0db605a89b283bf270c3da81a513a21ef41a68b7481f335d44f4867b13ca0fd4460859f131a2b5c10282f70f860db44af8eb51fe226841cf81df1366114419a81fd086603e20efc95f0cf627947f889a1073e0654556836712ee38cc5c981af0eca077c52484de8b87064c278436d840a0fd41b6841b1385167e3608401068913de3cf88350a09101637b83ea805f129c01787a886db19ec4f280190e7e167c1b6833f05a20fd410288c1075a0da406085ab0b52129c31f87a9027a06040f8885909ee10122dbc9fb015a278206ac5ab207a0352091c65b199a3c9c091457f8b6a16e425b80df00e1157e48c8d490b65142615b801684eb09d44d380ad1342296428442758bc2267c05689a10d52268c3f182748a131f8c4d54275916226ac56e87490161093e5848c0b049e09d4732424f926a093a283c5ed081909d612782750a0e01444b7890107821f9c4c287d91356268c3579163134d141e133824e84eb335412787e504ea1ebc3f388f9154509d63c0824f933a02e4605402b994a141c284824e8003002c00081e8804f009c01582748a5f075c1b2422b84563682190c32d1aad0bd602d857f1a721d042c186230f4a1a7417a86630642132e03e8850879f2b744fc43af932603444b2438585ce21ea171c01f094508e6109872083d3194425641b9981206c205cc7e50171058e3e987cf07aa180430281b90abe16ca05cc0b902c6151c0f482e3070a08e43da8635157e328431a87bd15d60fd441e83eb189a0ed45798f37056e0fb412f83cf00290e1606b81630fee0b8e05c859d01ae058c0f4863505c60ed432083850d2619ec07985b711661cfc4e942e384fe) (ReplayFast.packedGroup 6 0x35a0b1c1fb0c1d046638382a4817f179c3f380bf0256006c05c81190fca388208cc0bf0042404c3ad801b02c600c408c8bc1084504660108119188e1e3433f8a2308220aac20c83ea82c7008420d40bf817e0d640b880bf0256008408c824f0283272485989c6817f1aac35681410bc6008405f907f0b72058c03581ab224d058e05f907f02c6178c3f3858682c702fc251907f0bc616e40958119108e11bc0f040bf8282178c05f808501be23e438087e702c602b428341639b3614ac32b828502c608aa0a0c6ad0176085a095c6a70256008464281fe82571a9c3f3841307720504010801b0bda1bec229878d19aa1acc037806b1942014469e81dd0c3e04aa229c01b15ba00c2211c5f11579106e1b6801a8827050420783c107890ff64a9827912e90ee624b814085c3262c13c8954828305040b8c0b903fd05061488119049e045c0a089891382173c4b98021139200c466b89c50bd609e44ad41418fca1132010c1410fca035c3b787e7003602e401085cf18a105063f3801b01723164010c2e100421d9435b81410d6a03bc0b887851136035a0a0c02102822e9a1c0c7c718aa0a1a170c02102821adc170838102d62e9a1c0c5e3096231fa170c6b700420504170807107722c3c5d342e18d6e050415982e108362fd2170c14118361074159806f0d6e108c32b41638a9a0e02010c6b708260acc22982e10fce1adc20980210d5e0ff435487e50bc604640188141049e286c0b144538282104c159828700360ff41f6861f17610ff620986b70d6a0acc0b580bb00e20ff42a485ed0b750ff635b86b501760ff2010c2b7056600848c28f27002e15c435a860c8827050435b841308471ad407783f28827050435b841308371ad405d83f288270ff4209854d0a7e1ca2209c14107fa37bc0a080711e8e195c1fec5ed0b7105060a086b70d5e1ad407780310d5205ac05d842f0fce11241fe80d706860f5a1fecbf50772195a0a0c44901ae05043f3842f0d521abc2b687d28773178c32a4163957e2b2c1eb4141883247843218f271e720acc1f841198282058c39383b50772058c0a085ed120204643c643b9888641441dc81631282473407786ab1089058e3f2816303ff1f9c00d416382c61aa41da8af31e6e110c0ff86ab21aa18f20ffc1ff18c60fcc7da84130039058e1da8af307fa1ed401880d70ada18940b18ca108031ad484841638f6a035c1b583d11ae216440b143fd8d4e00c41bdc6af06db189465041418fce006c05c85cf02821f9406b847106f600c41b583d1034a058a0a0c14106b20ed4357836c82831f943f383fd076a006c05c814118ee38821fec5cf0fce006c05c80d708e230d21d6c6b50e3a05ac1f8436d8d6e0d9635a856886b31f9c00d80b9022d050637d91b302810d1e3f182f10cc200c432d84150f9215bc30b4345907a26ea178c0d714090b5e14382e0858b084c5d4850106a6064c23d425d871a24b4743423b88460ccc16241f3848a07cc0068b3e846f25243679106842f178447e41d78d5a1a9c0eb9157075a1a12103c4d3002d032e8ea84aa80bf1f2401ec3eb05660a1a018c031131a00f44f080cb13ce017c4f1872f053a1a9c240834509cd07a6224878283c70c142fc86a2819700f44f087e3019627a45b78346837301a424240cb8cb61f8c66680cb007a2784018898d0cf627941cc83a3074a26844bb895f04a604547cb8f770bbd032e01e89e10cb61f8c6668be1019506de45f81b6819700f44f087e3199a27a4335866d00be278c23489c30062263401e89e11182032c4d0832d1c3e1ea413083df00e6043c51a40cb8062263401e89e11182032c2c089768197084c2d186c3019624ac3c7919b0ac9017e02f803d807a279c0dc87e313d21dbc018898d151a1f3c0e0866b03c60cb421d821114e61b748b687a883c70f4473e85b2817b170405e41b9936600f44f38031131a1f8c4f48ce115fe114c42e877f03722bda0efc13d0e620d7a0dcc65322d900f6018898d007a0db20a7c217094503e62f782e0807b00f44e180c90062263401e89c302a21ed40d280f91182053c4bb8eb5014204f40a2814d0f52221c1ee415188021d1c5af414f8062263401e89c30f6a069407c80a111823ad4064829d176e051409e81e9079205343d4837b07ba305c61689a0829b1dc410340f982521ef201ec031131a05340dc87650ede27a401e87a7065a26841d8832318963d643ca8f850cb603cc2e489d0807b00c44c6803d029a06e407c87bd0f76187c39f8dc713bd03e6018898d053a2c1c3b888c101f21d143db845681f309940a780f902a106e60a68265029e00c44c681b900a60a7458381de80a7160c02941df9182141417886de83731e7c39f8150829f00c44c688c113c628ac3b381df21ca0a7458385fa829b00c44c683d1118225dc12e8237047605344f1876703be1cbc18f8711160e05f40a7414d84ba08cc4bb814d1342110c36c86b70372078c1c886b50235078e4e88aa703c627a212ec977029a28ac4f186b70dbe06e64d084430db21d943b789e91eb206e40f18eb70d120adc28941e382b6097c6258c010766142a0dcc4431eb22bcc1c8847704be17cc33c414d806226347fb8e5d110501e621d8aee806300c44f3807913c605344f0857f02a103e607c86be832f103c1b38363077a08b20a8c6a913bd))))) (q (q (q (ReplayFast.packedGroup 6 0x33c62d82670d5a145a215c42b0a3d14ae5ed81ea8a430a6c71a411985f2046213dc66104f5094e06781fb0402094c7fb823303d6110c28ad0f3072110ae27380c308561a9c06744319a5e07aa215c42b09ce030c39584310f92109454d84bd0b7a14541b280d68a2b07ec093835108d2196c62d44318cc21b64668442b83f633e422943f388ae14520cfd0330a21053e2f084bb1a6a1ab463f842b0da201bc23a409f9a1e1764218814e80c3139c061819f013e067c27380c30e5614840f5832d01d635bc20783bf0bfe3a0c030806d0a3e1f2428583f30a2114860cf84e70186110c1d987db0715027e1a2809f065e075c075419f833e07ac27380c3013e0cb40758b1f04021a9c0fd8ff7019d067e0cf851f893a06aa28bc6a70d5615a225ac3510b7a12d435680ee88b3140c18841b98886119422c8f39228e01c428d83ea833f139c061872b033e0d1419780eb075210943e4861f085640b408d419f81ae105422188a30f920fac0cf8c290fc60bc41178c4f0a2e112c2a981b88a2f10543e488a308860fac1d480eb0a2e146e15785198d5603ba28bc61f0f4e0a1c596811a803b067c00e821f0a2b112c038451382f6007406d451187e20c3c0b1450b8116058c37843f382f6112a010c94d0d66115c22586b100e203bc1f9802111ca35f4211c4450846005a1d0c3a101ad141e31b861289cf1aec273445f8bca177c1a884db0e2510b6188908700610eae6988bed21fa11a21b2c5ef15bd088e25580bf04461f8c22f8f6720261adc1d48364844702fc3f1901303620a2c57c811d0f09062e1d587c921820d8c216821d04460a1c0c544fd93ae1cbc4ed44e783f61cb406144ab8fc612aa26fc13f12b912ae35786a72025127639781fa8937043c02782a113151266264849790e221d414688df03a502fe05f898f02e21f8c6188996817f05c43f18997017e1aa48034493836204748184481867e0e941dc80b512d10cc62c4866716ea2b4416983d506fe0982189cbd906261a42025c0570095000e19880028577199c15d42858e0a0a12002c72f0009075e35581d688eb17dc32b401d8bee00720bdc5f702f511c62fb868c8063186c01844698c2e00c2077c0ef006105b60b6803088cb190c01844598c8e00c222bc64b006105a60b4803082df05bc01844538c8a00c2226c5150061112e3248030888b1a0c018443f8a3e00c2211c67f0061106e290803084ef1464018405582e20782014c0290bb5012e02a8276804f009c025423f801a08fa001c0030b41038621d80e0882f1b1c2e24285850a366a209c8a9033910460378670881b122458840fb903603ea076c70501d91016016856487e701bc8fb43e5805a14421ebc44b1dc903962f780e487971c148d242b9877a11920b3c2b902cd0f1e55981fe8783193469143bb8bea06721dccd8906890ed683680c286ef453c08d4359a06e0bc2086c10d04010c4630a80308617186401842fb8c3a00c215ac0cf18b607ea155c0e919150a961cf896285230e241d483b1020900460088db4828700440a140b7802202da133c0110c15027e008809e8133004404c425b802232ca043c011010d094e008853a849f0044827422b8022419a101c0111ffd0806008897e83ff004446841fb802227f20f5c0111351078600887e883570044501419d8022276208dc011139503ae008899481af00444b340cf802227da061c01113dd02fe31289968177033c37040ad947226aa052c0c308b202b4052808b01760e44075830d04b60fac1f986b9033a05ea05dc0a5011e030c22c80ad0a260c3418882b51eb202ec08d85d1093218041858ca101862474809910e81770294056808f08b2144c18880d6814b02b422c80bb017e080c05241a58e2225f44f68ba9132502fe8e680bf080902ee3ca84590722030c05680310402473412f86b10176404c81a8add221d030e22c80c3072206946318dc1061a06ac353825e8357030c3ca41a58186116423b838a81af19e47ac40c388b202b4061844507d5030e3568459015a02fc1888f59149e19e205fd1cd057a01ac17d40a59f6a029205cc0ad006227340d28d10814b0fac29883f2806704fc4ed4021882e0aac1f8401b8bde124a008c7e50022035c01980a5049e1904010883d07961f9c63b801b0a8e326a052c0d7076a1a9c3f38c770a36006c01880b913821d444e340338022029401980bf089a145c1298c00817f1f9c00d80b9004220f405a8988814b0044052824f0fce006c00880b91382035c01083ba814b0a44019c7e7003602e4710401180221f9406b80330522029449a80bf018606ac133837700a217b4299846b1de2134c2b583e514da3244647908083571f9c00d8d7504ce36b4119908b1fb1030e14887e7003624d406140bf85221f9c49a801b017e030e4f5873f093902fe06b8021107a093c21a8335052202943f3893506ee1e1c00d8267100a030a052c26700422872019c7e501ae0084052890107960f0401940a58fca17b43f3840d07ad00462df81ab076a17b447a89010fce1f9406b801103c200c2008c5ed076a23d4010883d03d624043f281050f660f1c00880bf0cf220cc55b80a483c3006c553876f087d06ae24d8021107a093c3f28c9b01ad05c605680308257180c3118606817f241427e8e86804302fc3f3801b0a8e04ac01087e519a2) (q (ReplayFast.packedGroup 6 0x2345ff4013801a07ac15f80b7021e0d641dd86ff009e0e4c1bb8eb300260c346bc42bb83d60afc0068359016e013c1c980e506ee0aec18586ff021e0eec7598427002635e4260830d89f603cc2508ca715210c2e00681eb057e02dc0728359009e0e4c4d28aa30aee1dbc57b845709824344169c5e902ae31a40188b230ace13e215dc1eb057e02dc0068359009e0e4c382849f0d4e2694124876f06361e8c2be82bb077617a41ae84ff0226081a15dc1eb057e02dc0728377130a00341ac876f189e447425981431356115c6a641d18ede1e7a06ac393016e0afc0278705093e0d6412481e1021e1d341dd802996b6050a006c1eb057e05c43f189ab0c4a03540f380b7116226145db83b50796139c03883770a4a162c3128bb702a202842d3805d000221b405a84ad0b52003401440d58fc605c406a8985135618940e884e7176e0ed20e8c1711356189406083770b1616a206ac0b7072630f42f785e906ee0eec18b862101a906d615f83bb0bd202dc02788b1130a0e4c7a48d4f03a206d4352857d0aae160c15d80d3069e139402e86c30f2e21d425384c90db90aee2d485ad0b1612840b884f918560d620dac2bf0726076c0da8157018216a42c6858b02e20d646a4826d89322bda0e8c69f03b6055c06085a90b162bfc2d740d583d60afc1bb80b7072616242d48d410d3e030407981db1521020e15f80b7024e0ddc0278c2f09822dbc0a182bb002616243b780830eee035442e8579134a266c37f84fb09422dec4d584150c3e18848df8d4d164604060b7803081ab30bc6a08589024a08441cc8101103e29cc8e780d480270ddc05b82bf0afa159c009808d06561514027826d03a23b74018426d857e16fc16980f31f6604fc1854013802615ac1bb857d0ace09b405b82bf009e0b4e1bb83931dba05c41ac866711761a8c30f81db20460c2a009c3770afa159c13680b7057e0e4c2df832b002e119c0378545009e0c9c00986c909e6054c6348edd0615004e05b8017064e0afc027832b0a8a16fc23391ad0ace0e4c3828297062a2bb4186872902861f7c188801306b109b62df80f304da0e6418b8d4084db16fc07987f51a8105862c88ce707aa0b4c73f80830ca501462f08d3502c2135c5f0805109f215142b5832a804b1c2c132859d06b627cc4cc81e120361cb45e78425160212841028fe51fe225ac65c89ad004a47542068cbb13ba178453e881917c1009632d8be113ba197407e84530b7a0304012812f0d3609b43d2435b8b3a1da43e88b6f0cb607045f08fdb0e5a1afc8d48a5d00c636fc17c866482470cfc35380df06b609ac09181051b4a0e8c0f0872b088e40ec4c189fb13ba25ac56288dd063e2ed439891c908a6131c09f867301ef197407b444796161f446688fd50382430c51588dd0efe0bf422985b319ce0dac891412381be0d6c35384bb02460e8e5008131a0f6275a091c12313f63f54668412384d604c4091426b867e0e8c08641318ef22b12091cda5067e0414091898313ba25ac3e188870dbe47243cf8fad01f609ac098412398b64514388870f0246070417c855d05821b7c2d9824102310d6e35381fb019e0bc488e819c8247048c66842758fea2bfa10bc51f074a25ac528896281bf09d42238dc50d4e085c00d86ad0d561b5406f907f14761f241ad851501d6035c1cb81eb08d61f8228ac393057e11ac1c5435b84ea111c3568dc50d56037c51d87c907ea1c1425d86d7040a1b5406086a7042e0d6c05f82d99322264c4cc911d131509d616c827503c10b6625d82e9129216f42d8876084eb05c43538217017e0b6428a82750b22275c27e85fd0f711456353851484eb1a9c10b80bf05b205c472d8275014a2964298c0b5137109d613a906b1782366a28fc19d074a257200dc7050d4e013c00d44e7897607ac13a853520d10b660b889db0b220a163d4832d065e26ac05289bc842f14e410b89490d5a1aac2f09097098241fc2ec865b19a2139c298851f14ca2b140b88515006f178435682170d5641fc2ec81b1212e134c25d8535006e0a147c89068850b178435682170e0a1aac83f85d9212e134c29c84bb0a6a34d406088cf02e200dc0d88475196a0c9c2a682850dae0b6424245318bc21ab410b87050d5641fc2ec909709a612ec29a89491a6a14e446780cf01d6035c1788171006e06c423a8f91196a0c9c2a6828503d61b5c242832d072e14c228fc539042e178435686ab212e130483f85d90cb6334428f4531840a0fd41a9451f89ce1b742db851593ea1cbc1e744e793f22a9436e442b81de11a2187c39701ad0abe32d846880c31f8c178401180220bc424e87e30355004627380c30d4e1cac27380c300c210ac28a830f002207ec067851f082a1f2422b844b00e2089420882af0a3210bc45545198a320fb228fc4e701860184215851503f6046c067853100222c7c07581ab0a3e07ac29dc4430a570ec4474451f8e761cf40ff80a1028a22ac3bf886b08760982151ca1903d500461a2806108560c3c0fd80110236033c3d4858f0b1a316c455866b0cda10dc192809910760a8c59f430f808a046a04ac6ad0a320c3c04a842309a62efa28ac51f068a07ec067842b02360184273852b088614c43df80c304661452298cd85033914ae10081fb0a56033a28fc20103f6033c29581fb09ce030c3e581050752) (ReplayFast.packedGroup 6 0x2d02124c5e9009e3b3c12442d3805219341bb844b001a093407542bb8c6e18cc205818110b10a0631988350b59094604e87cf08b61f4206cc0af0c11020e3bb86ca80af027443586cb0f9d00a60068399017e0784014800d073202fc4cc80350106015c50c8ae91b0203741dd405793321ed402b8859013a21ac5738190810700341cc80bf133200d406c8377021e020a02bc40700ae102206cc00d073202fc1408998805300341cc80bf133200a46c18029001a0e6405f86af1b0100a6014800d073202fc4cc80051432261c06c8997082a1f240e8cc4f08a503660068399016e02fc4cc82650f7a1f443e78697003d00a60068399017e266401a80291b06043c0e8402984a200341cc80d9132e02fc4cc8a19130e10540028035189e0b3c15d816f08ae11a4014865b02872dbc0a142bb80e200341cc80b7017e266450c8987082a0e4c5eb84f484a3094415d81d0859f112c46e42bb872602dc01a800d0732120c027810f052e2ce44c84251801a0e6405f899904a20a064c88d830fa20dbc36f42518dfe02da0e8c00d073202fc4cc83770107262c3fa8d7901060dc43ea40d99c020dda002c005006b003415f830f01d5001601a87e301b2001401a8171036b0ed461881aa806b0d6406c80eb000a0ed400681b5006a050c72d8cf90e56074408d85ef08a6344a0e8c1ff0b12163c2c6819d021e033c16386bf0d8246a410683851cad00d605b800d000a0ed406c8359036a03ac1c98a21006a03941bb824d08ae0742126c32d0089074607281e7009e00a40e885e904920b4c80a85d308d107461a28ae9033906d60d580eb0e561eec1a586c081b3049c00283b50e5600341cc80bf133222b406c8997157e043c3fa8bb70fa618ec31c843b087a078c3dd82d10d81036606c8143001a0e6405f89991c162dbc1b787f5021e2bd44c840d9816e00341cc8a21006a079c072837701b206d422b8029130d06d605f8999001a28645748d83021e0eea06cc0bf13323bd44c886ff093500a60b7871b035a036420d8030800b0744002874d001a0e6405f81e0800b001400681d1073202fc6c04005816e00141bb80df000a0ddc0e882bf016e03943a74005801a07441cc88ad016e02fc4cc872b04ca00143a7874d030606d44cb4005816e1c1400681d1073202dc2ce82bf000a0e4c01483bb02ae043c0f281e705762642014c1d1001a0e6405f80291331055e2f4804f0492044c0ab801705c6069c24f41d183a207840e883590e9a050c006822f0f8a0932089c1130491093669787cf068e0d12124c5e906b907463f1872b03a1076602787051739001639580050fc6003405f839903a306ac0e2cadd02e10016395800d016e0d6400280eb072e035c38281e10e9a050c117808f01ab2d6c0ce408f809e023c08784d30bd2092427f831b0afa1e82002c005001a0e6415f872b016e03941bb80d50e9a2d3c4cb40d5857e00140f3800d07320d64395814323ae10a406a831b03a226440878b5b131500160068399057e0d6405b8a3b0e9e265c0a1800513221be402783cb01da153c03841b58f7603243cf809d059a1412063c16f08d1007e336866b0f9a1e8c1678dbd09960a02009c277062100360f582bf016e0e4c027801f001a269437f80c7002611e412640c7801a023635389a4801b007c0f582bf001a0d644c2876f011a0ed409a8377189e031c1dd90eb0966266c20a89aa818f0afc05b804f072617a406382bb034e138a063c11303ca031c0e2844503b104d62f786e4811b1b6445886bb15462a6c20a8bf7021626741e0808c82171dbc36e87a915fe16342c4858f0ac219b424c401f83d60afc0068359016e013c00f81e503ce094408785e9134a1dbc15d8aa3026a06d425086dd0982042c27c41b5801a07ac15f8251021e007c0f281e7134a0d643b782bb15460ed40da830d133906d60f582bf04a2043c4d2801f03ca079c00683590ede0aec1da85bf116226140da86c30d7e18dc1a7820d08f60c2e1ee85aa8217042c1954135801a07ac15f80b704a2043c00f81e503ce26941ac876f05760ed42f485bf009e134c18584f90ace15ac2eb81351e4a0ddc77a81b50c3e0c42185c00d03d60afc128810f003e07940f389a506b21dbc15d8aa3076a1284185830d81ba31d435f430b83d60afc00f81e7001a0d64128810f134a07943b782bb061601c41608551076a16fc4588377097e06d41bf84871b661b72185c4d3011e0afc2f480b7009e161464884f91646152477a842306210aee15f85e9016e013c1c9870501da34a475684c1002e0c9c6fa829684a307ac15f83170776007c0f381e503b600341ac80b7009e0e4c5ad869f0d46050c30f857d15fe269437f8251002e13548df84ff0bde150a00fc00d06b2004c4d2876f21a20034009830b15460aec0f582bf016e013c1c985e906ba055c00f82e31a6a0a1c27a842f06190b8e49e82e2861b07ac0068359062a0afa00fc39303d60afc05b804f0bd2055c1ae800d00260c2c55182bb06b20c3403884f5085e007c18ac0dd1c16050a00fc01f097d0c3625b84af127a128a185c013057607ac15f80b7009e0e4c38280ed093e0c2c2f4835d1d5a3e82185c00d06b22694046c31715fd004e0f582bf016e043c18b83bb0026130421385cd0bde2262009c1eb057e02dc08786ff009e0e4c00985ef1d3a))) (q (ReplayFast.packedGroup 6 0xf8c4f583f712560a9a223c987136e1dbc1b94445933a26bc69282af138d10fe193841980be0ed61e8811702020eb63108661123202a43e7882d0105067e2128b1b033e2c621a3d0c31d350ac664d8e9a855f326c32d83b4820303f420a84570896288403882b306520ac412440fd882a1f248df8101087e1c7c20c8e3e80bf017c07e8453055e0c342f082c3868e437a157c0fd08a6017c16182af064e0d1e18b844521850c9e3578fb6855f178435785b91f6e0d4415742c3884a0ef401441438782022207ec05f01fa198486f40fd80be021635786611f6d017e20a805f077a019c8cc819502722c6414383470a22142c0428cbd0dd205ec5858ab90621017e00283ab00be050c22988dd018e0de4395840913da269c4b289d7065a387407e89250cce32ec5bf87cf0106248424885950519050e1e8859d0286313c55583790f9a028c161832d133d050e20a82eb14fa2f846b0865b0ec5031e2f0819b0b71017e20a805f08a6050c06391be80bf2aac217841500be1adc01e83ad237d069e20a85e1034e0c9a222c435013d04368a5810c8853255472d8956882310444e24427821e258220fc993130a34bc4c3441d92fa34bc4b743bb932226146c186df151a2bfc0e083ba882327244c481171f8110364e483951c150b4e5b782d3235110265b78e0b0cb610bc18882dd2279001e00390d7136a3b6c5e74321851a0aa2134c66304d21a7a154c82504c2041c19041f784820aa40fb436f86de29bc1a4421b8cbe086a203c2a113b9004e009846908ae01c21f7c77f12561ea41ef82608153162c05440958d5a1aac87980ef012a10ac21184551f2902563e3809486e30fcc3e4434986e21e3c49583dd0f520ccc20285ab06921b0a1f0c73911d902a62d480a91a210f1e1ef87a88777130c39a43718e6e0dc21dac4a519f5004e225801286e72bd4336866b0fa2042c1b982fd065e16ca1d5c3c711590e8e5a48e5723510e5e67c8992870b09841c0c33d07be466a1bccd810fea1f3a1bbc36f06b60dc63c7813c86df162c3168fa486bb3c344db424584c207f40a2847b16ad07d60fa824480c724ac031435b8b1618a21acc62d0c2504660638a3a80c72dbc705876900c6070408c434fa34e40cc6e4415d89261762096c32f08fe0574424812d02f10c063eb87850baa133c1bc402b841a00aa161c9d3117a275c7df87a9179e34340658599041a0b0a11dc32d1a1a1ea42cc80bb893202ea0bac7d3085e017a051c3010f9a164440880a315a20844539834f1cfe1b640ba8db904750d3e005848f09510d360c98352869717542ec84db0d66128a1a3d13d11b9069e555842f0079066e2da84b7034e0d440cd432b82de28ea0cdc41f033637543e443278b72069e1a88327034e10745dd82d6864f46fc38d831580d60b5a08cc11914b909de326830d04ee16e2186c30d0b710c3e4ac827913610c3621683ab0b69090e4ee824305c7197433089dc85a7196c22c427784ee10b212dc6b512660d9a051c1c10145095e39582571616313c22987c911ba0b8c1fa8a9b137227b425e8c1284af233435389ed0e860b8c30f845304ae096c16989b885c7027c3a08743119a1cac3e488dd07ea26e45f28ae7065e0b4c192820d0632208c0c383e085a70cbc1aa83f908f6217453f8ae703f9096e0d988cd0e56237413f861f08a60a1c4d3866105821a9c19689ed0e820d543e787970d42015c0c7814483670cfc395800721ae25f446e861f08a60a1c33a866105821f3c04f8cd107aa1e5c35386a113da06cc12b8213156216ca12bc6610e8219d43e787770f2e027c350818d0366479a10dc66304c1066e3af819a836b07ec5da80ce83532f847cd878b0d29066e03882870b72069c3e4416d833619840b6419b8e1633420b6c17105e2112c38580cf223a2dbc8a2819d0cb610bc1888541089a23743e48345084a11dc6978105234607aa0b4ca9b0c9a0d9204fcaab08a6027c54d841508521f4c3e88ad50cb60c44234853d04ee3b4c2da85bd1616117c089409f813e1f4a0abc03114a60fba0a1c4530f9246fc3a9816f020215c420c84b8813f2aac32d8667013d044e70589d6813f114c3e484690622027c8df8755087e106c38c8169033605b410580170b7a322c27084ed201a095c379409f8a0645143538be11fb646a44eb406d9e820212014c6b70d6a296a006c1e5022500160028029001a0bc4036817103560ddc31580eb1cde0d343de406d816e01b4047c6a901bd01b6014800d05e205c400281b4806b023c0ab400d800a1f2c0f04005800a01b454d87c9005200d404f87e306b2114c330861f001a06a40ce85910686050c64d842f068a2ebc1c041a9821e0374668409f8fc60d641bb81a900da00a405b8035000a013c00680eb065a0e4c022845700e20ca4169810f0bd20b8c208821b04b6196c04f425b816e01b422b8071072600d4027832903520b4c08782e3016e115c03880050822086c3e58a9b0052050c124825a85a702dc036845700e20ca43e581a9153600d4002804f00520e4c133814305621abc12d82e304931ad407783f0835301b454d8029016e00d40028393079601c40f387c908ae06a461e8a910bd203cc09f819c80db0b4c0368029016e00d40028393061a0924133430d80520b4c00287e311ba096a124c3c1049211f43e442e398de) (q (ReplayFast.packedGroup 6 0x2a24573809d10d6015c13083bb00eb0cb402dc92b078d00f61e881270cea012401e805792e6009c4c4403d955610bc33086b7082a05d401e875501f1009e04e87b5065a24bc109850103fa2d2c0c9885508160b3402d80268083040401f83d10cea01042bb866115560f542d981bd021e04fc4cf404182020f4401f80490082045a024c66100ad010620a805f0cc205d40728a20807f010402481470082012486f8ae70cc200fc4d3899b1c160e8c41d8324807f0104024803f1972437c33686670cc22b9c04e81d310fe0e8c4dc8137055e275a024c0410092268c4da8435151a1abc4f54049807e010404188b11336255c53f885d15ce07f41088a730092267403a8317133e3acc8e38aff1cfe11ec520407595ce217453f821114e609844ab896f116216fc35789a50ede2a3457a823f1a72012c1ef850706310126041803f0082266c573885d14fe07f44ab88b10092109403a8317133e02a422987c9237e1cac07488a081530a0c2c8813f08f62c3407d88f10d7d01d621283270cc2114c03a4083807e32e402082471b4a05941a390eb1bf233ec19a8ae910ba020c61d80a912e9059665c8da5064e19b433586af088a059453f8d251bf20cd4130897b015308d41e340578c4221ac02b882d0151091e01f8cb90082012404e809f15ce21ac21a8261116a25c44ac8255218626c465d8b7f1222164c2ca824684ab1094193825500eb0aac8df404999722fdc08289b5116a261c4cd897112b2393c573809d00e901060248041054e268c15889a6854f0124020803f054e351c4f689791fee1f445b789eb085e19847ed8e35004225444868b72854f01240208415007e0a9c15889c912ca04dc15980211cc2275a010c4150042301c359834f0e062dca159c58b0c42383a158ce0b0ed210bc2908a5c854f00fc0248041013e10bc50d8e3512a22dcc07482a70cb6198422983e706210a9e5b7890d026d091e11a828c826f2c2c8af40c792fa2dbc8d48b4915ce19847404049807e010402489a3010b269c8888984809300fc02083d11972012420883ab00fa19b433580851a8e27b44b0898f12f21f44068831f0876361c1c24085810a36048108993205e25b404e870f0d821c441f082090b490216031897d04722592024c03f0082105465c809f010a0de41d58e030092114c3e482d30e5604da042c0851a8e313c22980c6810b027c21784151512012422987c905a61cac603815712fa264c699835116d9012621e843b0cc20e5c33a8b6f065a07f4162897c8083012404280410cc20912020c03f010a32e46d28041134626744c2895712de034428081a797c601fc5d44041809200fc65c8da507a21ed40d382a7220625844c789790d5e249c5ca89eb05a2010412342a7834e00fc65c82a712aa254c10985a308510a9e0d38049007e19ac65c8da5013a0a9c11c86af07750a9e024803f0cda32e46d2896d065a0fbc6fe41a7807e02144b986af183a2e4c4e340858092198402f4049809202140d38245882a03f422b844b00e20acc7a383f108de1b9a0d3c049007e069c65c89a3133a26144ab896f01a2084c8e3807305b61b0c5338404834f00fc0248cb9048a069a152c9eb0ede44d2128cd8317262642123c2bb1659091665c8da515fe2b9c35783bb12f627ac109872112c5069e7508da5138a26244b9832d1c3a2b9c03a4085807e01241e886b70fa610bc04280cd94363d1c8198196810b32e433a83d50fa636941d689c5133a26244b9843d065a01d60fe82c48093012402fc45301f90126033803f082a0f4433a87d307aa05d4395804900be255c4cf86730b65017e1fe82e11752258413c89d28093019c0d3403f810a01d402f90df0cce198432d814700921034122803f0199091686f866b0cda1984585914502ca286419289a710760e8a01fc6e90d6635f422b844b007e0ae2042c08500ea017c1228347062e34943578fd4848b01d4042805f0cc209943578b150cda19ac123825102ca29fc1088841048a34941524251933a26bc69289c6848f19ac3368b15088a059453f82110322210441781b7048b26943b781f58dbe07d408541b79a4a37e467d8335086a06da0b2cb15136a266c4ac89b70ede170436f804b0986141c1224085864e01d602483bd00be067c58c9033143610bc55581008093017c1d5807502ca437c0a3841f0cb6199c330840d010a0124066c34713ae34bc18b4085a1be198458584471432021406689a482cb01d402f800507a2045c03e866702ca0de44eb80631fb5059602f807507a2045c03e866b075a05946c0898f1326261490083a3107609420b2c05f000a01d41e8811700fa196c1d683ab00922c2c0428063220604be08589ea80c71cb43c78062810b0dcc4fa4049800a1bfc26b8d7d01e6358417d85030a4e012404291a919d22582042c965075e04ba03ec3ab000a1ed45b789a712ca264c1968831164a2e548e382d1057615d203ac05f000a099420c8075068e29fc875885d15ce1dbc108884114e601f43fa8fdb0cce0c5c3e689c108da24ac123407d856226744c28957133e3acc56488f11cfd01d602f800507561064042870b087e196c336866b088a1abc2238a7f077601d40c88d3f02b220bc23481650c3e353a03ac00507562fdc223866b0cda29fc1dd807d109601d41b98a19134901d63e6876f00ea) (ReplayFast.packedGroup 6 0x2c2c0048007088633fc71f802785362974815401784fe1a3c4dc90c316dd002e00480070016005c0138104801b0454177800d1c4e081a013c6af024e0dac58a8a7f10ba2b9c02d802700c63f543fa832f0215018e57f812513a9009e013898880b7379432d81150fa610bc3f0402795ce29fc42e821114e630744e387cf15ee45b467040178016001c0048017116a26bc01389b7088e2bfa013c9af15ce049c1b586d91ad6430c4d887d307aa14bc092400b800e002400b812706d60374573809f085e009c0828a7f10ba024c2f780e50016114c13b803d953646fa005cc4f0cc21dbc4ea813f02c2002c1ff402780120374003801721862bfc35789b6802f0dac1e88443114633fc0248e3f189e198423882b702ce1d943bb87750ede1f4c2d981af1a5606f400b86a3027e15f44ea84d50af50026003836b004e00f44628961131e27140688f4b001226d40248d4713da2dbc7058ae70cda16cc6de80f912f20a043d1831f1b0e1a5c6a78b2d09de16341f24009874a03444628eb114fe21741978ae704c207f41088b25172a20743fe882707ee0864198800902123902024c4150886228c62680ee807b009c003803d0092041454480cb0886104471f829b00b6360452e899280b7043454487b500c60ebc4be85011706084c5f18a6705750126013803d000e012458582eb01f22b9c8a2805b07720c9441d810707460e944b2405b804e00f4003804916160bac07c8cd1228a2b9c58a805b064a02a441d810681f30ec420a8443114630a40b7848509ea01c418d844b16d50126132836b0db209fc57380f914fe217413081fd1076041c0548049074a22944b28377074502a642e8ae714fe098441d8a8901f634fc054834912c9041e4c98397074503ee4e49101189e0e8a07cc3b913723d5c0318986807b009c003803d020a2a2406584150886228c62686af01de0acc60e8c4e81df1ad407740cb821a40e4813897112b2261c5ca80d1034d00f60038027076a1abc58a826506d62b9c01e83b914fe217410888410092032c1d2832f01c3042c4b1404992b60e944c4403d800e009c57383b50d5e2c54132836b009219b402d8a7f0422210401e80cb065e0fbc05489628197360c0fa899081530cbc69f80d1164a0fdc19b403d92b626244e38b3d0079016e22389ae80932b9c35787cf0fa6360c60e8049064a0cbc02d4027804e02a44f68b6f0cb619847ed84531a6a05cc18840a9804e001c0548105136a00764518351003902a601380070d5e27ac05180418ede45aa013c027008202a486b8105018f40e45e740a98082001c04f842f01523344175866708a60b4c02b89d68153027c2178093000d01060038041021a1abc051821704ea2642051c0570bc21adc29982d709a601ac0ee90928083009c003836b013e2b9c051810512e21abc1ae917b00822bfa051c09f085e009c2ce80070d5e015c13280490146258c528895c814729fc573885d03fa0c9454480a30f9e1fd400f8b3d1e920c12051c86715121f346c1832f167a11ec35f82890195021622984b1083610b42de407594fe2b9c42e81fd189e19843b789630152275202bc3b10bc2468c4a0831503b90126573836b007e26dc57a8aff05fa010633685b2807f10bc049403d94fe3d245468af50efe0c6421c86770e822482013c00711460d44614801d007a009c086403d800e228c1a8801d1852009c00384431c7e0a6c01e8b0b034a297412b9020807b167406388a30d661ac4077839719f206cc5d44027888610541d8827f09ea121458582870636309446e401d9146110c20a8c4d1e8e0a1c8df85bd096205aa003c03f0032001c4d1801d136a10d40028a8d13d60abc7ed8c9a800f00fc00c801d007e00145fb8a89004e437c330803d081a107c00382650082269c4cd8d3f069100f616184530bca0c32013c01d000a2a24013803d133626144ce8d3f14fe2174573892b067a0fdc10a8be4807b009c00e800515121ed401e81052072409c4b889871696168c66f919b059100f600e800517ee009c01e826500832a24573809d1c3a0984108882d108206dc4c38075135d00f63308aab193601241ca4027803a00fc06e809f004e10d418b8326804f03748618326803b00fc00c801d004e27b44d18d47118a00fc09380052206263c01e89790f9e038432d86670cda19ac7ed826104220c7c7fb882713d60104208837f1a9e041c4928235070101062f2834a807b27b46a38127189e00f408b8b6f1fb62314213812e807b27b420a845308121f22013c01d007e049c01e801907a2001401384110082015c0424041800a0e5c024836f134d009e00283d10b3a031c020845305a6269c4c98ae7004d010600283970cea335c01389a6807b00fc00c801d07a200fc002803d0082045c05189a700c62612051c3d1007a010408b805795122b9c04e886b03a6098443f80750746264a020c41508a6027c3e4842f180e055c2f782dd041500f61cb82eb0cc2313c5558b6f021e028c4eb401d803a010435782a4803b00fc020803d003a001201ec04107a200fc00e8a89007a261402b805f0d5e26744d2876f01670dcc57f40578cea198455583d50b6606f409f899f01ba2674310855e803b10541728d6f12a238d405983f1085e00745558248807b00fc02083d1024e00f402f86af00ad020e128896c80af)))) (q (q (ReplayFast.packedGroup 6 0x34c8cd8d8707bd038635380f8803f382c5b7896f12e6007c04e83050d4e466c4bd84c3145502ce353813681371054020809f020a002c00280c7004e001c3da88dd1476026c0c181e702de23344d3899312fa27240d6832d01820d541ab8d87041e0aec2058d4f0b52147442b409799ee1a942af8097065a0ab204fc00b0082031c013800707960fcc04f90df0cb6199c05985e908d20c44634856709c603b40ec40b3933e275c69789b0813f031c013800707960fcc02787050792002c002841511ba28ec0f3816f093e06b4060809b134e264c558820505320a542398c631531026e5b7865b01dd01060138007018e114c6ec40318766222a013c027000e03a4020809b22ea0bfc1d49033044208a404f83f30d4e145c01884690ae204ec33c8533231d027e01380e9008245d400380c10d52313c7a59100808303a401380070016010408280b3019a435c4c387690d4e027a066c8a3002e05bc51d88dd0a360fca059c041001602cc67c90d6816703a40058415189e0acc8804041801603a4013836b000e09940e580c70d4e010405988ad131226444c38aff021619b4335833b0dbe29fc33b40b3813e0cbc05980cd074a2c948a283f707f20f4c5408ae70632042c29689f4819b229407040b3865e271c8a287a915fe10e421b86670cd6064436f859b0ced027e45a89af016626da020c3b1082a110c4518c29038613d462b4027800e009c65c80e91b4a0104005827b00fa437c2068ae70cda1a9c5858a8b228a29fc20e8325143207f44ab89a5134e221c18f83df0a0e077a03ec425033e11bc1f6903302de317451d83f311b901060748027020a002c03e866b0cda196c0208007013e2c2c54580cd0c3e03e407d8083130903ee65c8da51a9e03ec36689a512de163409986de81f71aec07d896523a6258a07dc0d1165a16b4140858d095a027433240f98282267203ecb6f00fa2722020c00b008203a60038a79000e002c07486a702460b62074c007018e114c48f40c7813e002c1754027800e45a413280070d761ed401383ab001603a406386610cce19b433583170fea275c4ae89c1022610ec697876901a22d9439081fd03a60b4441c887f057608642d681ef0a521c5a077c7c5023103a600580df000d009e003800b013e009c17580c70cb6036c074841e81b7033406d822507e503a60058027018e196c04f800505d62c2c00380e9040a08941f980cd17ee10345ca895714322562074c00b004e031c32d809f000a0bac1d58b0b04ca001c06d8bf7081a451400f85830d2e1c1407486d70942042c51e85ac81d31cac51d879f03060bcc28282cb118d036e20a8705019a1f141f986ad06523514131851908de08c2066c41508d20cac3e440c7a1be32ac03e8116813f1a9c00340418cc2313c655807d2201009e29c800680171aa400340098dfe0442003c00700120ea40058027008227b45b78e0b02963f6a020c009084a001c0138a33024e002c17f820506d6008c4a8801700822f3c4e489b913ae199c44a8aff07aa217409240419ad601d2013c00b000e00241d482ff084a009c02089ed16de382c7ed842f03420e24049c3071ec10106005800700120bfc102809301b6001c00482ff040a002c0138951002e024c36980c7008207e41484041800e009c049800907520bfc212822d0ad20b7c0e384d90081024e003800905fe0814005802712a2005c06383a901262f3c4eb86670fa610bc148838b04b21ac47574093800e00241d4809304b23df41c64093800e009c00482ff084a08b416f81c709ba01060038009084a0bfc013822d05be068421783a90fa6196c2ef809f0ab1009e0058007001245d40668d47004e27ac02089eb13da109414f82ff043a0f5c15e801722ea313c0498423023a062c80187c508d1036e5e78130819b002c003800922ea009c17f8425040a349c0c540c7979e26e2013c8e51edd002e0038009019a002c01386af018e01044f5402780120334005800707521abc4f5876f004e0102066c00722ea1adc0094075862618c45ec40138d6a036a005c00700120ea48ba800b00261abc0638b15201a10bc03a80cb2066033449691a7071e115c09081d508d103362ac888e819710940748453237d031e1d480850153097435b8558810b45d41e09005037d004e00583d1000e00248ba80c10752109414f86af01522c5453f885d15ce08445398075010a40cc009865b15fe27544e38589185e16ac2448e7e810b1094042806c815345d417f821d0d5e109414f80c10752009c1eb81bf183a40cc7a580638846004a013c6b517ae468a005c00700120bfc102917501820ea4212800b12a2005c45a86af136e1b043b7872b0e86313c3e4845308ae26bc8d38e85066215a44d84017888638fa005c2ff040a109414f821d0d5e002c4db876f189e1b0439583708017110c03380cc8013001c004800b002e351c4f68063136a041401389eb008204547138093989e108c87685de80c733fc6fb401780160024003836b002e041413280271616018c6278a7f10ba2b9c668821103a6199c7ea884110fe275c0f98af480c704547138c4f08463792013c68f007e2b5408940178016002400380170126110c67f80631c7e2c2c0134093818e435a031c3b300b73d4c0e68f36802f002c0038009002e2c2c02d87cf0cb63794861405b8016) (q (ReplayFast.packedGroup 6 0x4013ccf905e1005e00b8001004e00f408d800105e2080c20a82b3009100f601380170002037400e8202804f000400b820105e207ac010c6af1fbe033a00bc00101d60084178801702361abc0678ef500920d1419785bf03fe00963d4858f0b1a1dfc42e826c8043000400b811b01d607ac357800105e2033c1968045020234941a2401780020bc435486af019e1dbc0e8800b87822a6c00080c31a6a1f242508b9e800f2df407c40018fc6001c0058425002e1aec01089cf004a260c013917505fe0ea4060822104523d2c1f985171a9a1f24353804314022b1451d89fb176a122418f8281110e060c00083e4804f001c0128983135a005c35389fb1fee2b82012c01722d2002a010c01714f2002a00bc00b084a001c4f9801722ea0bfc1d480c1040a00844e78f4b179e280401286af010e1cac3e4861f07e6115c5ba821f13ba004c7428568804b109414f83f3004d008617f8205075210945e780291401005e00389f3001610944d6801713060e7401289cf007a00844fd8087047a1cac5c987c90f32187c225826f040a1af40a44021807a001c01289cf13e626b400b8983073a002c46c801912d61abc500901b179e2c0439b83e1094e082402085bf004226fc19a8a391cf20f7c231888909d2471c6bb867c808327cc10489cf11b2277426882ed0a0e148c19c8462807b001c01289cf13e626b400b8983073a002c46c858b0c423d2c1ad85a7014e0064253896b0a0e03142318bcf008227ec04385c106061d0c3318574804b001c0058425007a001c4d6801713060e7400588d9004a27ec5b18ff7047a2e4c500877100ce00644df896b066a24546658e151a1a132421980f5092d009636c8007002e260c005833f004a01063578a00802f001c0058425002e009c1de842521460fca01ec453004f1f243958086802f002c1de8007002e273c0cc8f4a802f001c4d6800b002e002c2128fe4802f25ac13c814313b9002e003800b004e00f481d80cd007a009c00389990016005c4e78d21006225aa00bc03d004e001c81d80170536228c221841500161aa450086a713f62b143888a2b0e5608cc3e486ab0b3e43541c8403d804e002c0038999007a023c06689bf008200342688ce08083001c0058027007a266435389fb011e273c0668807137e23644b586a9074a03445ca8b2514022b1469f87a905020b44515813d03da0f7201ec0071332002c0138705011e273c2c58621165a25ac027800d080d009e0058007135a009c500805f007a01040038027140226b40058999079201cc4fd8ac5145608cc1e58705009e0fcc14a8297040a0c6c6ca8b4a80e71a9c005403d800e009c5008999135a002c03f803d00bd01060038027140226b4005804100bf260c7fb8a688083001c4cc896b004e26b400586bb11b2099401e89cf16ca034439082d10d4e27ec5628c2d0502086441c883f07ba466c0be403d804e037c00540278d52002e00389f3004e001c01e89cf0082002c02f903b0092228c67f862102b2090a02fc00713e600f44e7800b0082049c4cc88d9001a1abc4ee84d113f6021c395805f0c3e1f2423586b50d6e455c3f0405f89d63d2466f8adb1a9e169c44984a70cd2152a01ec00713e6009c020800b000e017c22980490079017e003804101ba2774005813f01e6017c7a9903a80bf03942f78169237e22dc30f81db15f5010600389f3004e001c4cc896b00be273c69083a5001627cc46c8049100e010202fc00713e6009c003899912d60e9400589f3003a40ec403805f08a6021c39587c90a1e12dc54d405f933225ac1d288d904ca028c17a89dd0b2219cc032813f01e63e0c4fd8f2d14ee131407b400b800e27cc005802794021cb4043400f9a1a0bd43d48599001d002e00389f3133226b4196800511b21ed4005805f139e009c4c18105042614043f8835301a60b22013c00713e6002c02f89cf004e26644d6832d000a2364080807313ba02f435789fa80e7013c4df8d3f07920cb44f988d90bd2043c4fd80871e5a17043a0847b028a01cc0608c3d02a602340ed80f30c3e068c34f845b0d4901ce55880730d7a0c2a046c04f0792049c0a984e301e63b4c0d184690866196c0f1405f804e001c02f8453007b40ec07283650079009e0038999135a0cb400288d90f6a009c4c18105042614041a98193011a273c1ad82c8811b001c4cc89ad065a037469d4027800e26644d6802700ff09344e740278792001c06e89dd05c604fc07980e50bde013c0aa81db08fa2242005c00713e626644d6896b0016009c4c1903b0472017c4e74027800e25ac4f98999135a0cb400288d9004e273c020c08701a201fc70c4027800e26644f9800512d6002c08089bf167a26b419688d908a6009c4ee91eb08661abc4fd80870ac611ea013c3c10392021a005c00712d6266400289ad04f234844e7800713ba0cb446c86af078227ec0438a9b0e561f2430f8269014e08ea003c007004e002c0eb80270032002a00fc3bf1d061d5c167400b800e002c06380cd0082009c35386a903961f3c32d86671bca27047ea91a1117a042a005c09f020a002c003801f0d4e2a2a00fc041013e041400580c7004e001c04d861f07e60b0400283ab0166038400f898512da3fdc0af401f92322b9c5ad8e0b024e007c6a78097013a157c7d6808c813b2b9c04e82a9060a) (ReplayFast.packedGroup 6 0x455240798002117203ac0011f9501ce000824e80cf00047e240658002404a031c00111a9018600089fe80bf00044d54059800206aa02bc001132d0156000896880a700044e6404b800227e2024c001140d010e00089da805700044f8401780022602009c0011379000e000800313e2003c0098171002223144c7829d1462060441780b5136a002c00b8625190a1ef422483f5004a0edc013c13f15f606145894025989a17842b98301149214241f540138006263c00789eb13e63f440008a8d13e21f3c0e0829d0efe2c1c0298012802f000456e89f080070004007801d02e2000c61889f880070004020800f162a007405f81710016167400183b7027e01942c8866f0cba03cc26287a91b7203fc197832d0e8226f44d586c50f2a41e2001c0010b3a05c4013870b1e922c5400b8059004a26f41978b3d0f523434001812c804f00047a48b1520263f144ff82f700561b02012c00102e2189c02c8f490e16009c4d5832d0b8200943d48d0d041a166423f828d10f6086c02483550312063c02140498c4e01640c6818700871a8468f812a802f3d2458a81710b3a005c3858043065e1ea42cc804b0b061d0417b804880970cbc68687a91e9205e40968869041a0c2200bc001162a404c55282f71752005c36f4043800226f47a481710e16009c4d5832d0b821ea42cc80430b061d04024cba9082e368c3d24043865a05e40be847f109608340fb4027804e11dc2008af28083007401ecc3102e1009e2f987650f0a024436f4025865a0d34558400f8d5e000400e8171001e0db44f8400f803a05c46188a89003a02fc005859d004a1abc000826502e2404c7e286c1004208343d3800e804b007400080bf1302335c35789fe80430004142401f800227c44ff8fc5149a46a45b78e0b05f2157429481c1079900463a2862e8017000400580c303561cfc5a7811a80170004008800b139a38840b8862508b9002e0008011001627c47f4898f13d6054405087bd019204a40228171000227c43dc88c5028a05344f98919151a2b9c009ce7d23c9002e009800b003a05c42c5862b1b722c546dd82728017000400980111e92007c002826b074a25a400683b720c22b6c6dc87a906661014005401f8002235400f4011800200444e68989016a0a4c35784108023004400089f11fd21082008c00100220a3c02a40118002004c010800504d60e941cc896900221a3c19790610f51008600088d50026007e02a892b0b1618847a585a704e603c4533401d80020782009c0011c96265a008c001137a09fc4d5400b86821b0a000c02100221f8c005800105e2004c13386610196114c6454013804200443f1800b00020bc40338345003a326c0f5400b8042004453c802100221f8c212801d0026114c00087c903d607ec1788fe501ae1024005820108a60d14186839b0bc20672009c001004e07ea008c0110d5200043f182f1003a07ac0fd80410002004408d80210fc60bc40098159004a007c03e40258c4219846884013884a2b3c28881028023000400e801100260d143f182f103d61abc69280ce80270044010802501fa09141f983bf1ade087c0098b18804b008400084250fc6010c17840118fc600040fd8011018600740f5802105e2010421286c1040a35bc1b083672066236a010c7e300421aa4000800b040600040fd82f1007a000401080250d4e0082012c00b04a500863f180010016080400e81eb05e2008400080eb001607ec1008cd701850076000802503f600743f182f100920bfc11083a90016145c06a40258d52012200ec7e300920004178801d03f600940ce8cf90002002c04a8202804b0004178801d004901263f1800100160bc4024842505fe012c11781fb16b61f440ce842f0342024c8c4404b80020bc4024800b05fe0ea435780cf0ede2a9c0ce808500ea02a2024c00101d6030c0058201003a335c0fd401d8002002c101804905e2105400e80438566046a00ec415088631347a3801d0bde0b5a005c0010016018201ec00101a9005e02584f70d7d002e0058001002e033c3b7803584ce1f3a012cb5b03f5005e00086af03f60004005819d16b60182005c00b084a00e400581430002009400584250fc60bc41de8023033e00d406782b51dea196c00b9175053e062c819913d05f500d6000800b077a00943f182f10046067c1a281fb0b0210c2012c00b0286000400584250fc60bc435780cf00463bd4080801722ea0a7c1eb903300c5005e1788345019e1dbc151400b8fc6002c00b802500020ec4178822f0fa210bc35591a2804b002c00082f1002e08bc0fd801101d600943538705007a0f240b683cb00e2079c01a403d800207ac178803d008334bc1a2403d80020bc408d80d71a42073c06d4025811e002e00082f1002e002c08d85bf01d607fc01e8581001a033c0208345065e0092020c3b1082a110c4518ec5128238fc61484f5057900f600080c305e2005c0fd800b02360044075800503d600f40678079058e396c2c7858d16de24ac3368098807b000408d80c305e2043c06b8d21039e35f46b082fb0a0646a2005c00105e2005c0058581001a1b4c02b400b8002005c17885bf01d607ac01e8e5b0082114c0054041802207ec06782c703fe06d42cc859709921efc4388241051900f60878001002e07ec01e84530bc216e40cd830c807b))) (q (q (ReplayFast.packedGroup 6 0x53401a91c90b2219745424037934a271c19a858b0b4e0a242564035814e053436f91210b16169c13e86dc8017000c0b883a91c0a2be423080f30015003e018801d006a000c00e81710c4a004456e8a830e560b54174814f001e369441b8745014e0514058899f09d2104a01ac00302e22be450580f3001a2b7409f86a9013100c600e81710062029456e8625150601e416a858b1cde169c29b8045067602ac1ec848b1d2500c600e8171014a18945418ca107ea0004046859116260f643d44001800605c42f0825b0d6e00a424a81bf077a16ec11684b700d60002011c00315f203cc002817115ba04fc111808c80230044009801d0046014c00181710b16025c00dcaf9003603cc0194023826a007400180e7077e008c00c844f1c0a40d41c188c30c61009e45a89af01920022012c1d70005004600183bf004a00740b8801915f2004407980270017000c541813f07ea002c4e040278496000a012c015003a008600181710032381400d8add0172321200ac023000500463438002801f0c3c4cd400d829e000a005cba11d2100260028e710b8639ba002c33f000700440068059018600f40068003000a003c178801504ce0024051820104fe00fc1a24009801a002c0018005001e0e4c004805b040500560078003000a00342c08d6b01460802007c00d00b2003c0b886250006001400a8031045500560068059001e05c461880c2801f003406782f100e61dbc01a800d00b2003c08d86350456000c002800d19fe028c29d8200801f0034178876f006a00340018005001e023c1014003803a05c400680590c4a000c24e87b880071aa40014011801a00740b880590d5229640fd400f801a0164354849d15ba011a006c00d0d4e003a006c00d0022015c0258055074a000c00a805f015a004402b800d00aa0e94001801d02e234840478052802b004402b800d00aa0e94001804b004a005c00e844f00420e9401880131a0605c46908053074a018c59e8015004e160c311869d0cb6314c1af873100c239ec2f086b702b9009e1d28b3d065e018c1ba81790b96221c23f87a8804b0044006805700aa0e94001801d004a00863548020804b004402b800d00aa0e9403d401580c601dc33188d70ae9004601b8015002202fc4c28083133100460068015003a05c43128011134a258c04880b50e5e1ef44db89f507ea11246908279138e00944ea4011801a005401b801d02e2189415f80110f721ef43a3872f07ea100c1fd83ab014e01740c08179028a21fc417814d004e02848a880c1089202f41968c2d1a1a09a423f80af05cd00de00e80bf02e209940068015057e000c35d8625006e0eac05a8b07053a2b7452c80a70e8a05f402e818102f2051441f887f105e009c4ea899f029a0cb46168d0d08fe086428681bb06ad00de00e8171001a005415f8003015200541d5801d02e2189405f800d057e000c00887b90f7a1d1c397840307f6029c09e882b10ee02840278037022d013e0068015057e00740b886250f7202fc3de84030e8e00441d58145029a05e405383fb17ee013c4cd8d0d04d230b413082e701ea355a00ac00d003a02fc00a809a815302a4048409b821a000c018810d02e218943dc872f016d005600e80bf02e2003400a83a5114a189404d851f0cba2f7c56e87471412137a04dc0bf001a026c04ec3b11d8a0254227809d03623da200ac01d017e05c4006862500f62cc43de83f5016e1e5400a8af0816f000c354853080f7000c00e844f0a5500c63548094801b01ec02b803100be0034135804b000602b600b8ff70d520182018c00d00f6015c1358031000501ee00680ad003a05c405b80030c4a01ec3dc80a98e5e1aa44fa407b801a02b4093801d017e05c431287b90f7a00443a3840300f60eac0a2814d015203064cf8b9312e901ee00680ad016e049c00e80bf02e218943de83fb08060fd43dc87470e5e00443e585bf00f611241d580a700ba06040bc814510fe20bc0a680a1017a0cb46168d0d04d211fc19080af8a1a098430480af1aad02f64d38025133901ee05b8bf7133622d44b88d0d02fa017411e906310c221d41be81bd023e1104371807b099102b6006801d015a0ecc04a8cff189602e60ad86b704bd02b600e80bf089e05c41d9801b016a26c453d838a8037113c6e7400d801a001400e80bf0036017c0b8832d015a02ce0228052815b023c001401b80360f4400e80bf02e2003400280030c4a0eac5188add14c21ef452c80a70e8a01740c0887f105e0284047811681531974504813e8143162c7a581290b4e06ec144850c8037007405f8171001a049c00d804f8b7e2fdc05f8171000a18941d58add016a28c45308a59133609a405387451a1a01740a2887f04c20aa42868d570b320362006c3c9003a05c405f844f1282003400d80951ea61ad48ab401b8036004c18e8042803702a4382804f0036028405a82a1136102a605a80a5986226d2051d14b074203aa010c1710086164401040a19312014c05a89ae808f33fc22186ad03721aac879842b096a011c5238422813f110c1f5404180b20104061403f99361f4c01f81ea813b1e541eb8ee28003000423a409b8002120204cc00109f9025e00080ac812b00040524093800202e2019c0010065024600083ce811b00041db408780022932042c001221901fe000879080fb) (ReplayFast.packedGroup 5 0x27b2014c171002a003c0288021007a00a435c817702f501b6642805b80021ad435b805b006b00d402b4003921a000a035c25b000500a6014800280d301b4001405d846e000a02dc9330005015e0cb800280a304e4001404f9c6a000a023ce91000501160ca800280873fc4001403f9292000a01ecaad000500ee1e28002807302240014035a332000a002c00509e1009662e8002804700142664021997a000a00dcb1f000500661b38002802b103c001400f877a000a005c0030016000420783c3077e3a0c1b1806f00760d82005c001002a007400183bf081e05c455684491c6a25440348369090a038c0f285128003000c0008393003a002c00c8cb9001e381423080030002002c00c801d19722be40798171027e137c1d38974801f00040058019001e007401e80128033000c00c80250006002c00e81710002008400d8034804300740b8800b15ba12ac010400b8006008c01f80150072089c001801d02e20004005839316a63d2a01fc08f007300040118015209a007401e801e8067000c39187ba8047000c00e800107262be400a80330102008a01bc36d02e100ce0018a0b0047000c00e8af901e605c401b8033003a3d0c0114037800600747a18e0504660c8c0d8828b0eca008c36f804a806b005c1ce805e803f017c1cf80548027005c1d38054801f25e41d38960801726741cf895a8003002c353800f0016007c01a80010086000c02f8171003209e402a4001801e004c005801f006a017c19a8037000605c4007800b0072162c029800100a100e604b8012806f05c40d480b2806b0fa4018c043000605fc0b8401f80161a9c00780490026002c00f805f1a5e009e3578060803f007c00780490026002c01380530b161abc0158061010e382c1ed87a8804f000c005801f001e01247bf8043144a0d0a00fc00f00160124357801e802305c400e400f801e1a9c005400f80160074006c37b02e1002e00e800b0026004402a8171001a014c2c586211e96169c0538a71018a003c0138096801f000c0b880530b16012c031802b012e2c342538e05051a08cc43884c90dc10036006800e804f000c0258e050d5208cc03e86de801b05c4013805f04f2010c047800c804f000c0b88af9141603cc09f800d0085003e0258171001e017c04b8279066a16642cb804300be018c0b885e1000216d430f80a704d202ea000c003094212dc0338f4d0001003e001804b02e2113c7028af9046603cc36f86e1027e01f462984c100861ad42e89092801700c4008801d02e2003c56e8da500061aec0b8862515060fd416a8039004e20dc0058a5908a2029c3a2886f10ee05140bc8869006e)) (q (ReplayFast.packedGroup 4 0x1aa404a8cb9007a00541e886ab0d5a017401f816b0b7a006401280710c3e058c29287b90f7a3c1416a865b1b4a2f7c0024009800200540058387008d000e00e800b001200040018013003e02740184003803a05c4004802b0006014c005805506b6162c031800107a2003c0068061012a019403a80670f52017c0f884a7005e0ce42ee827108c60b2c3fe804d0f3e1dac3b682110c423eba006c009000600740068001007a07a40ac865b012500360048003003a0034025400f8b160d62006c02b0002005422483eb053600343b38a5c801b002c000803d2066112400a8061189a3f2402b40038002005400680110892003c027895100060062008c009009200340088c4f010a009a006c001001a112402780090096005401080170066254402f8b9300d601f2010c029000100360048011009201fc6274009803a0034004400f802a003c01d4009801200dc00e4009803a00840b88009091a2b72010c0210002007400a8449189a3f24116806a8067005404f895100850086010801d0002045c004c1710c561ee42c5862b00020f443de85a705aa00b429b80088043000400a800f00a20114010803500d2016c0198171007a11240bd804f0116058a019c05b000200540078051006a01a401c806d15ba119422683110cb600cc4f589f318b6) (ReplayFast.packedGroup 2 0x740028001000612740e240058d520004020400380b2000600186a7000a012c000801d0006006c00b86a9012a01f45c9805e800b00340018001003a0014004801b02e2002c1e88add0c4a03e486d87450f7a001c2c5891b005a008a006c6a90005001600580030002006c00e8449009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462266 : (runProg 6 (evenMask 217) (s2462266,get4 s2462266 0) p2462266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h89 h96 h100 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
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
  have u49 := (R u113 Z2488 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z834 65) 113),Z4161,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1499,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3703,(R u71 Z302 71),(R u71 Z302 71)⟩,Z986,(R u128 (R u96 Z1632 96) 128),Z2420⟩,⟨⟨Z490,Z3962,Z490,Z490⟩,(R u7 Z1130 7),(R u100 Z1851 100),(R u100 Z2687 100)⟩,⟨⟨(R Z632 u69 69),Z4046,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u56 (R u48 Z2019 48) 56),Z2824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,(R u96 Z1518 96),(R u48 Z2330 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3901,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1019,Z1693,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,(R Z1184 u32 32),Z1895,(R u113 Z2738 113)⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2124,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,(R Z1558 u32 32),Z2354⟩,⟨⟨Z421,Z3921,Z421,Z421⟩,Z1057,Z1746,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z561,Z4004,Z561,Z561⟩,Z1271,(R u70 Z1941 70),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1414 96),Z2181,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3611,(R u70 Z272 70),(R u70 Z272 70)⟩,Z948,Z1579,(R u48 Z2385 48)⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,(R u70 Z1097 70),(R u100 Z1827 100),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),(R Z2803 u120 120)⟩,⟨⟨(R u48 Z752 48),Z4134,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1453 u61 61) u157 157),(R u100 Z2251 100),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,Z849,(R Z1504 u32 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),Z3752,(R u71 Z310 71),(R u71 Z310 71)⟩,Z993,(R u1 Z1644 1),Z2425⟩,⟨⟨Z500,Z3968,Z500,Z500⟩,(R u71 Z1144 71),Z1869,(R Z2695 u120 120)⟩,⟨⟨(R u6 Z641 6),Z4052,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3427,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z889,(R u96 Z1523 96),Z2334⟩,⟨⟨(R u1 Z373 1),Z3905,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1028 u5 5),Z1710,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z528,Z3986,Z528,Z528⟩,(R u96 Z1200 96),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z4074,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1402 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,Z925,(R u96 Z1564 96),Z2363⟩,⟨⟨Z428,Z3927,Z428,Z428⟩,(R u6 Z1067 6),(R Z1768 u36 36),(R u113 Z2568 113)⟩,⟨⟨Z567,Z4010,Z567,Z567⟩,Z1277,(R u70 Z1949 70),Z2770⟩,⟨⟨(R u71 Z720 71),Z4118,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1418 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3635,(R u70 Z276 70),(R u70 Z276 70)⟩,Z954,(R u96 Z1616 96),(R u48 Z2389 48)⟩,⟨⟨Z466,Z3946,Z466,Z466⟩,(R u70 Z1103 70),(R u100 Z1835 100),(R u113 Z2624 113)⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,(R Z1321 u122 122),(R u71 Z1991 71),(R u56 Z2808 56)⟩,⟨⟨(R Z787 u112 112),Z4139,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1468,(R u100 Z2258 100),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,Z858,(R u96 Z1509 96),Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z999,(R u1 Z1655 1),(R Z2431 u112 112)⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,(R u71 Z1152 71),Z1880,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u6 Z648 6),Z4057,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z897,Z1545,Z2339⟩,⟨⟨(R u1 Z382 1),Z3909,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1037,(R u100 Z1721 100),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3994,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u6 Z1920 6),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z691 7),Z4080,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1406 96),Z2156,(R u128 Z3097 128)⟩⟩,⟨⟨⟨Z188,Z3550,Z188,Z188⟩,Z931,(R u96 Z1569 96),(R Z2376 u112 112)⟩,⟨⟨Z437,Z3933,Z437,Z437⟩,(R u6 Z1074 6),(R u100 Z1775 100),Z2579⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,Z1286,Z1958,Z2786⟩,⟨⟨(R u71 Z727 71),Z4123,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2203,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3644,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z975 u52 52) u148 148),(R u96 Z1621 96),Z2394⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,(R u7 Z1116 7),(R u100 Z1841 100),Z2639⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1328,(R u71 Z1999 71),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z800 1),Z4151,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),Z2265,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,Z1513,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1003,(R u113 (R u65 Z1676 65) 113),(R u48 Z2439 48)⟩,⟨⟨Z513,Z3978,Z513,Z513⟩,Z1158,Z1886,Z2729⟩,⟨⟨(R u70 Z661 70),Z4062,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u57 Z2083 57),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z903,Z1550,(R u48 Z2343 48)⟩,⟨⟨(R u65 Z396 65),Z3917,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1048,(R u100 Z1731 100),(R u113 Z2537 113)⟩,⟨⟨Z556,Z3998,Z556,Z556⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2760⟩,⟨⟨(R u7 Z700 7),Z4085,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3602,(R u6 Z262 6),(R u6 Z262 6)⟩,Z939,Z1573,(R Z2381 u112 112)⟩,⟨⟨Z448,Z3937,Z448,Z448⟩,(R u70 Z1089 70),Z1783,Z2594⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),Z2797⟩,⟨⟨Z735,Z4129,Z735,Z735⟩,Z1434,(R (R Z2219 u105 105) u123 123),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3663,(R u7 Z296 7),(R u7 Z296 7)⟩,Z979,(R u96 Z1627 96),Z2399⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,(R u7 Z1124 7),(R u100 Z1847 100),Z2677⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2004 71),Z2817⟩,⟨⟨(R u65 Z821 65),Z4156,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2277,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z837 65) 113),Z4165,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1500,(R Z2298 u173 173)⟩,⟨⟨(R u71 Z303 71),Z3742,(R u71 Z303 71),(R u71 Z303 71)⟩,Z990,(R u128 (R u96 Z1633 96) 128),Z2421⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,(R Z1132 u151 151),Z1852,Z2688⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,Z1354,(R u56 (R u48 Z2025 48) 56),Z2843⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3422,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,(R u96 Z1519 96),(R u48 Z2331 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1022,Z1698,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,Z1190,(R Z1901 u69 69),(R u113 Z2739 113)⟩,⟨⟨(R u70 Z673 70),Z4070,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2126,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z916,(R u96 Z1561 96),Z2360⟩,⟨⟨Z424,Z3922,Z424,Z424⟩,(R u6 Z1060 6),Z1758,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z563,Z4005,Z563,Z563⟩,Z1272,(R u70 Z1944 70),(R u56 Z2766 56)⟩,⟨⟨(R Z709 u143 143),Z4114,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1415,Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3613,(R u70 Z273 70),(R u70 Z273 70)⟩,Z950,Z1586,(R u48 Z2386 48)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u70 Z1099 70),(R u100 Z1828 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z4026,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),(R Z2805 u120 120)⟩,⟨⟨(R Z760 u32 32),Z4135,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1454 u61 61) u157 157),Z2252,(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,Z852,(R Z1505 u32 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,Z996,(R u1 Z1647 1),Z2427⟩,⟨⟨Z501,Z3969,Z501,Z501⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2700⟩,⟨⟨(R u6 Z642 6),Z4053,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z892,Z1525,Z2335⟩,⟨⟨(R u1 Z376 1),Z3906,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1032,(R Z1715 u36 36),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R Z1212 u120 120),(R u6 Z1914 6),Z2753⟩,⟨⟨(R u70 Z679 70),Z4075,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3524,(R Z163 u36 36),(R Z163 u36 36)⟩,Z926,(R u96 Z1565 96),Z2365⟩,⟨⟨Z431,Z3928,Z431,Z431⟩,(R u6 Z1069 6),(R Z1769 u36 36),(R u113 Z2570 113)⟩,⟨⟨Z569,Z4011,Z569,Z569⟩,Z1280,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u71 Z721 71),Z4120,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1419 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3639,(R u70 Z277 70),(R u70 Z277 70)⟩,Z957,(R u128 (R u96 Z1617 96) 128),(R u48 Z2390 48)⟩,⟨⟨Z468,Z3947,Z468,Z468⟩,Z1105,(R u100 Z1837 100),Z2627⟩,⟨⟨Z612,Z4031,Z612,Z612⟩,Z1322,(R u71 Z1993 71),(R u56 Z2809 56)⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),Z2259,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,Z860,(R u96 Z1510 96),Z2317⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,Z1000,(R (R Z1661 u49 49) u161 161),(R Z2432 u112 112)⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,(R u71 Z1153 71),Z1881,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z650 6),Z4058,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u57 Z2078 57),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z898,Z1546,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z383 1),Z3910,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1039,(R u100 Z1722 100),(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3995,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z694 7),Z4081,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1407 96),Z2161,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3551,(R u6 Z257 6),(R u6 Z257 6)⟩,Z933,(R u96 Z1570 96),(R Z2377 u112 112)⟩,⟨⟨Z440,Z3934,Z440,Z440⟩,(R u6 Z1076 6),(R u100 Z1777 100),Z2580⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2787⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,Z2214,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3645,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z976 u52 52) u148 148),(R u128 (R u96 Z1622 96) 128),Z2395⟩,⟨⟨Z474,Z3951,Z474,Z474⟩,(R u7 Z1118 7),(R u100 Z1842 100),(R Z2645 u123 123)⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1333,(R u71 Z2000 71),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z804 1),Z4152,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1480 u89 89) u125 125),(R u100 Z2269 100),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,Z872,Z1514,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3897,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1004,(R u65 Z1679 65),(R u48 Z2444 48)⟩,⟨⟨Z516,Z3979,Z516,Z516⟩,Z1163,Z1889,(R u113 Z2732 113)⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,Z2086,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3489,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z905,Z1552,(R u48 Z2345 48)⟩,⟨⟨(R u65 Z399 65),Z3918,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1051 u69 69),(R u100 Z1733 100),Z2541⟩,⟨⟨Z557,Z4001,Z557,Z557⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2761⟩,⟨⟨(R u7 Z701 7),Z4087,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3603,(R u6 Z263 6),(R u6 Z263 6)⟩,Z942,Z1575,Z2382⟩,⟨⟨Z450,Z3938,Z450,Z450⟩,(R u70 Z1091 70),Z1786,Z2613⟩,⟨⟨Z586,Z4021,Z586,Z586⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),(R Z2800 u120 120)⟩,⟨⟨Z739,Z4130,Z739,Z739⟩,Z1439,(R (R Z2220 u105 105) u123 123),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3665,(R u7 Z297 7),(R u7 Z297 7)⟩,Z980,(R u128 (R u96 Z1628 96) 128),Z2401⟩,⟨⟨Z481,Z3959,Z481,Z481⟩,(R u7 Z1126 7),(R u100 Z1848 100),(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),Z2005,Z2818⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,Z2278,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z4166,Z845,Z845⟩,(R Z1502 u32 32),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3749,(R u71 Z308 71),(R u71 Z308 71)⟩,Z991,(R u96 Z1634 96),Z2422⟩,⟨⟨Z495,Z3966,Z495,Z495⟩,(R u71 Z1139 71),Z1858,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z635 6),Z4048,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1356,(R u100 Z2038 100),Z2846⟩⟩,⟨⟨⟨Z35,Z3424,Z35,Z35⟩,Z884,(R u96 Z1520 96),(R u48 Z2332 48)⟩,⟨⟨Z368,Z3903,Z368,Z368⟩,(R Z1025 u5 5),Z1699,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z526,Z3984,Z526,Z526⟩,(R u96 Z1191 96),Z1905,Z2742⟩,⟨⟨(R u70 Z674 70),Z4071,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2135,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u96 Z1562 96),Z2361⟩,⟨⟨Z425,Z3925,Z425,Z425⟩,(R u6 Z1063 6),Z1760,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z564,Z4006,Z564,Z564⟩,Z1274,(R u70 Z1946 70),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z714 71),Z4116,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,Z2188,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,Z951,(R u96 Z1614 96),(R u48 Z2387 48)⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u70 Z1100 70),(R u100 Z1831 100),(R u113 Z2621 113)⟩,⟨⟨(R Z602 u5 5),Z4027,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),Z2806⟩,⟨⟨(R u96 Z771 96),Z4137,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1457,Z2253,(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,Z854,(R Z1507 u32 32),Z2304⟩,⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,Z997,(R u1 Z1649 1),(R Z2429 u112 112)⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,(R u71 Z1148 71),(R Z1875 u5 5),Z2703⟩,⟨⟨(R u6 Z644 6),Z4054,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z894,Z1526,Z2336⟩,⟨⟨(R u1 Z377 1),Z3907,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1034,(R Z1716 u36 36),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3988,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1220 57),(R u6 Z1915 6),(R u56 Z2754 56)⟩,⟨⟨Z682,Z4076,Z682,Z682⟩,Z1404,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3545,(R Z164 u36 36),(R Z164 u36 36)⟩,Z928,(R u96 Z1566 96),Z2372⟩,⟨⟨Z433,Z3929,Z433,Z433⟩,(R u6 Z1071 6),(R u100 Z1773 100),(R u113 Z2571 113)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,Z1281,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u71 Z723 71),Z4121,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1420 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,Z963,(R u96 Z1618 96),(R u48 Z2392 48)⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,Z1110,(R u100 Z1839 100),(R u113 Z2633 113)⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1325,(R u71 Z1994 71),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z795 1),Z4148,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),(R u100 Z2263 100),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,Z863,(R u96 Z1511 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1001,(R u65 Z1670 65),(R Z2433 u112 112)⟩,⟨⟨Z510,Z3976,Z510,Z510⟩,(R u71 Z1155 71),Z1883,(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z4060,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u57 Z2080 57),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3471,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z900,Z1547,(R u48 Z2341 48)⟩,⟨⟨(R u1 Z386 1),Z3911,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1041,Z1727,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2758⟩,⟨⟨(R u7 Z695 7),Z4083,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1408 96),(R (R Z2164 u105 105) u122 122),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3598,(R u6 Z259 6),(R u6 Z259 6)⟩,Z935,Z1571,(R Z2378 u112 112)⟩,⟨⟨Z442,Z3935,Z442,Z442⟩,(R u6 Z1077 6),(R u100 Z1778 100),Z2586⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2788⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R (R Z2217 u105 105) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3651,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z977 u52 52) u148 148),(R u128 (R u96 Z1623 96) 128),Z2396⟩,⟨⟨Z477,Z3952,Z477,Z477⟩,(R u7 Z1120 7),(R u100 Z1845 100),Z2675⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1334,(R u71 Z2002 71),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z806 1),Z4153,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R Z2272 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,Z1516,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3898,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1009,(R u113 (R u65 Z1682 65) 113),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,(R u56 Z1170 56),Z1890,(R u113 Z2733 113)⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,Z2117,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,Z1553,Z2346⟩,⟨⟨(R u65 Z405 65),Z3919,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1053 u69 69),Z1736,Z2560⟩,⟨⟨Z558,Z4002,Z558,Z558⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2762⟩,⟨⟨(R u7 Z703 7),Z4088,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1412 96),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3608,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z945,Z1576,(R u48 Z2383 48)⟩,⟨⟨Z451,Z3940,Z451,Z451⟩,(R u70 Z1093 70),Z1789,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z4022,Z590,Z590⟩,Z1307,(R u7 Z1973 7),(R Z2801 u120 120)⟩,⟨⟨(R u48 Z743 48),Z4131,(R u48 Z743 48),(R u48 Z743 48)⟩,(R (R Z1450 u61 61) u157 157),(R Z2221 u123 123),Z3257⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3668,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z981,(R u128 (R u96 Z1629 96) 128),Z2408⟩,⟨⟨Z484,Z3960,Z484,Z484⟩,(R u7 Z1127 7),(R u100 Z1849 100),Z2682⟩,⟨⟨(R Z630 u69 69),Z4043,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1346 u59 59) u155 155),Z2011,Z2819⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4159,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1490,Z2281,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z4167,Z847,Z847⟩,(R Z1503 u32 32),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3750,(R u71 Z309 71),(R u71 Z309 71)⟩,Z992,Z1640,Z2424⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R u71 Z1142 71),Z1866,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R (R Z2061 u112 112) u120 120),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3425,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z886,(R u96 Z1522 96),(R u48 Z2333 48)⟩,⟨⟨(R u1 Z370 1),Z3904,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1027 u5 5),Z1701,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z527,Z3985,Z527,Z527⟩,(R u96 Z1194 96),(R u6 Z1909 6),(R u113 Z2745 113)⟩,⟨⟨(R u70 Z676 70),Z4072,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u96 Z1563 96),Z2362⟩,⟨⟨Z427,Z3926,Z427,Z427⟩,(R u6 Z1065 6),Z1763,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z566,Z4009,Z566,Z566⟩,Z1275,(R u70 Z1947 70),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z717 71),Z4117,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,Z952,(R u96 Z1615 96),(R u48 Z2388 48)⟩,⟨⟨Z463,Z3945,Z463,Z463⟩,(R u70 Z1102 70),(R u100 Z1833 100),(R u113 Z2623 113)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1988 71),(R u56 Z2807 56)⟩,⟨⟨(R u96 Z777 96),Z4138,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R u100 Z2257 100),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z856,(R u96 Z1508 96),Z2306⟩,⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,Z998,(R u1 Z1653 1),(R Z2430 u112 112)⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,(R u71 Z1150 71),(R Z1876 u5 5),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u6 Z647 6),Z4056,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z896,Z1534,Z2337⟩,⟨⟨(R u1 Z379 1),Z3908,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1035,(R u100 Z1720 100),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3993,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u6 Z1918 6),(R u56 Z2755 56)⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,Z1405,Z2154,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3546,(R u100 Z187 100),(R u100 Z187 100)⟩,Z929,(R u96 Z1567 96),Z2374⟩,⟨⟨Z434,Z3930,Z434,Z434⟩,(R u6 Z1073 6),(R u100 Z1774 100),(R u113 Z2577 113)⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,Z1283,Z1952,Z2785⟩,⟨⟨(R u71 Z726 71),Z4122,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,Z2201,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z973 u52 52) u148 148),(R u128 (R u96 Z1620 96) 128),Z2393⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,(R u7 Z1113 7),(R u100 Z1840 100),(R u113 Z2636 113)⟩,⟨⟨Z616,Z4033,Z616,Z616⟩,Z1327,(R u71 Z1997 71),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z798 1),Z4150,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R u100 Z2264 100),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,Z1512,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3895,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1002,(R u65 Z1673 65),(R u48 Z2437 48)⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,(R u71 Z1156 71),Z1884,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4061,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u57 Z2081 57),(R u56 Z2862 56)⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,Z902,Z1549,(R u48 Z2342 48)⟩,⟨⟨(R Z391 u137 137),Z3912,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1045,(R u100 Z1730 100),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z555,Z3997,Z555,Z555⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2759⟩,⟨⟨(R u7 Z697 7),Z4084,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R Z2165 u105 105),Z3178⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3601,(R u6 Z261 6),(R u6 Z261 6)⟩,Z937,Z1572,(R Z2379 u112 112)⟩,⟨⟨Z443,Z3936,Z443,Z443⟩,(R u70 Z1086 70),(R u100 Z1780 100),(R Z2593 u122 122)⟩,⟨⟨Z579,Z4017,Z579,Z579⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),Z2796⟩,⟨⟨(R u71 Z732 71),Z4127,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,(R Z2218 u105 105),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,Z978,(R u128 (R u96 Z1626 96) 128),Z2398⟩,⟨⟨Z478,Z3957,Z478,Z478⟩,(R u7 Z1122 7),(R u100 Z1846 100),(R u100 Z2676 100)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1339,(R u71 Z2003 71),(R u56 Z2815 56)⟩,⟨⟨(R (R Z814 u49 49) u145 145),Z4155,(R (R Z814 u49 49) u145 145),(R (R Z814 u49 49) u145 145)⟩,Z1486,Z2276,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1517,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1013,(R u113 (R u65 Z1685 65) 113),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z521,Z3981,Z521,Z521⟩,(R u56 Z1176 56),Z1892,Z2736⟩,⟨⟨(R u70 Z668 70),Z4067,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,Z2122,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,(R Z1555 u32 32),Z2348⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3920,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1056 u69 69),Z1744,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z560,Z4003,Z560,Z560⟩,Z1269,(R u70 Z1940 70),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z704 7),Z4089,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1413 96),Z2170,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3610,(R u70 Z271 70),(R u70 Z271 70)⟩,Z947,Z1578,(R u48 Z2384 48)⟩,⟨⟨Z454,Z3941,Z454,Z454⟩,(R u70 Z1095 70),Z1798,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,(R Z1316 u89 89),(R u7 Z1974 7),(R Z2802 u120 120)⟩,⟨⟨(R u48 Z746 48),Z4133,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,Z984,(R u128 (R u96 Z1631 96) 128),Z2419⟩,⟨⟨Z487,Z3961,Z487,Z487⟩,(R u7 Z1129 7),(R u100 Z1850 100),(R u100 Z2683 100)⟩,⟨⟨(R Z631 u69 69),Z4045,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u48 Z2013 48),Z2823⟩,⟨⟨(R u65 Z830 65),Z4160,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2283,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462266 ok2462266)
