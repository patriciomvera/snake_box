import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1080711 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139101174472885) (lf 16040960233) (lf 1204357)) (node (lf 7896026205551422750854) (lf 127008023044291) (lf 1106053) (lf 7896026205551422750854)) (node (lf 8486322024707295297670) (lf 5973286937) (lf 117659824472116) (lf 8486322024707295297670)) (node (lf 828761849185206420) (lf 57181517430822) (lf 136354072559706) (lf 828761849185206420))) (node (node (lf 1368199) (lf 106115691372703) (lf 1728691) (lf 1368199)) (node (lf 10805813397) (lf 14027432133) (lf 17046741118) (lf 10805813397)) (node (lf 1053944579064430763) (lf 6241869909) (lf 128655075131446) (lf 1053944579064430763)) (node (lf 66524279136297) (lf 15638257893) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1695903) (lf 292768064666533936) (lf 136904835801273) (lf 1695903)) (node (lf 1318945) (lf 8781650092566125297862) (lf 10201735192) (lf 1318945)) (node (lf 11745452199) (lf 122610245099679) (lf 117660629778496) (lf 11745452199)) (node (lf 136902151184553) (lf 15906726117) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 99516071190675) (lf 15235326147) (lf 141304358756543) (lf 99516071190675)) (node (lf 125906229436579) (lf 972895731106496662) (lf 98967321215016) (lf 125906229436579)) (node (lf 12148170915) (lf 8634112179769926238370) (lf 17046683720) (lf 12148170915)) (node (lf 855787295844155546) (lf 1957999) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 1335431) (lf 139100905971869) (lf 17248919785) (lf 1335431)) (node (lf 119307280507029) (lf 1035945575395639430) (lf 12080685108) (lf 119307280507029)) (node (lf 101716705222821) (lf 16644776088) (lf 128654940913716) (lf 101716705222821)) (node (lf 34088619008022) (lf 1071984270166999238) (lf 136354743648356) (lf 34088619008022))) (node (node (lf 756683911430455428) (lf 105015911309487) (lf 991317) (lf 756683911430455428)) (node (lf 14832345237) (lf 15906480325) (lf 12214919222) (lf 14832345237)) (node (lf 12684992683) (lf 139103053766813) (lf 105565599039546) (lf 12684992683)) (node (lf 35737953443865) (lf 136904835915945) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1319057) (lf 141300197744829) (lf 136904768684216) (lf 1319057)) (node (lf 864779649745649808) (lf 14430134419) (lf 15302008932) (lf 864779649745649808)) (node (lf 16040452263) (lf 140202699579551) (lf 128655746220096) (lf 16040452263)) (node (lf 9150449853405299277976) (lf 139104127639781) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 810733704834072708) (lf 14161633475) (lf 140754602934462) (lf 810733704834072708)) (node (lf 8412490009117514285188) (lf 5973401685) (lf 11274977320) (lf 8412490009117514285188)) (node (lf 12550824099) (lf 128108474425509) (lf 15435874388) (lf 12550824099)) (node (lf 68723839311931) (lf 16040943823) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1597603) (lf 1564735) (lf 1153052362330144976) (lf 1597603)) (node (lf 120409073885339) (lf 129207314784459) (lf 1089608) (lf 120409073885339)) (node (lf 8560118009301034107016) (lf 122610245066955) (lf 102266795671606) (lf 8560118009301034107016)) (node (lf 828762948696850582) (lf 1071983720075411622) (lf 136354877866086) (lf 828762948696850582))) (node (node (lf 1417373) (lf 140200551833775) (lf 1024053) (lf 1417373)) (node (lf 14966595743) (lf 14966989007) (lf 1106004) (lf 14966595743)) (node (lf 15906250925) (lf 138553297830044) (lf 125356808634426) (lf 15906250925)) (node (lf 101717107974297) (lf 16712016041) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10403094675) (lf 141300197744817) (lf 140754468831452) (lf 10403094675)) (node (lf 15235063971) (lf 1761367) (lf 10201137176) (lf 15235063971)) (node (lf 11879702697) (lf 15772459235) (lf 688200) (lf 11879702697)) (node (lf 103916399648923) (lf 139104127639725) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 100615985504407) (lf 112163408068740) (lf 141304359002305) (lf 100615985504407)) (node (lf 100617059377319) (lf 5973401625) (lf 136350717116456) (lf 100617059377319)) (node (lf 103916265447603) (lf 1062977070778040516) (lf 17046683732) (lf 103916265447603)) (node (lf 139101174472891) (lf 16040911023) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1351813) (lf 69823216705591) (lf 1153052362061512880) (lf 1351813)) (node (lf 981871590655615122) (lf 1053955576194228418) (lf 15301910628) (lf 981871590655615122)) (node (lf 129205167055019) (lf 999920078253801626) (lf 117659958689846) (lf 129205167055019)) (node (lf 31339772813353) (lf 66527500754985) (lf 138554169589866) (lf 31339772813353))) (node (node (lf 1302663) (lf 9371810785588751548574) (lf 2039929) (lf 1302663)) (node (lf 12819095703) (lf 16040714443) (lf 15436144742) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 8523604055) (lf 138550948364346) (lf 8707709976289488486564)) (node (lf 136901614297241) (lf 1071986469458690218) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013756563) (lf 9445602263833815416992) (lf 1153060608667254972) (lf 12013756563)) (node (lf 15235113123) (lf 122610110881991) (lf 125354526933016) (lf 15235113123)) (node (lf 12953460905) (lf 15504007363) (lf 15435874376) (lf 12953460905)) (node (lf 105015911211163) (lf 16980484301) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 118209782210711) (lf 125358017388676) (lf 141304224751809) (lf 118209782210711)) (node (lf 127005875364007) (lf 8120901717) (lf 102266661453876) (lf 127005875364007)) (node (lf 103916265447573) (lf 1062977070777794724) (lf 136353804124246) (lf 103916265447573)) (node (lf 139100906021037) (lf 131407411994831) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1335429) (lf 139101174472877) (lf 17248936173) (lf 1335429)) (node (lf 48930482233367) (lf 127008023109831) (lf 1187973) (lf 48930482233367)) (node (lf 57727649128487) (lf 8120901657) (lf 119858847760436) (lf 57727649128487)) (node (lf 846776247694688404) (lf 495453140528185382) (lf 138553095848026) (lf 846776247694688404))) (node (node (lf 1630343) (lf 140200686117047) (lf 15168323762) (lf 1630343)) (node (lf 12684894365) (lf 14832771277) (lf 10201653272) (lf 12684894365)) (node (lf 1053944579064422562) (lf 8389369947) (lf 136351656640566) (lf 1053944579064422562)) (node (lf 35737953542169) (lf 136904835916005) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1695919) (lf 292768064666533920) (lf 140754200363224) (lf 1695919)) (node (lf 4362346521) (lf 114912791199888) (lf 12080783412) (lf 4362346521)) (node (lf 12819226795) (lf 140202699612367) (lf 119859653066816) (lf 12819226795)) (node (lf 136902151184537) (lf 16980484331) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 99516339626131) (lf 13624729795) (lf 140203773386943) (lf 99516339626131)) (node (lf 125906229469349) (lf 999917878962077846) (lf 102265856147496) (lf 125906229469349)) (node (lf 12148170899) (lf 1876069) (lf 14362001492) (lf 12148170899)) (node (lf 846779546229620890) (lf 69826438324327) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1597575) (lf 7084401006900703232156) (lf 15906709681) (lf 1597575)) (node (lf 119307817394327) (lf 3837319124235667931144) (lf 12214902838) (lf 119307817394327)) (node (lf 8560081976655523119240) (lf 122610379350227) (lf 136351522422836) (lf 8560081976655523119240)) (node (lf 30790016876566) (lf 1071984270166999206) (lf 138553766936676) (lf 30790016876566))) (node (node (lf 1286277) (lf 105015911309471) (lf 991285) (lf 1286277)) (node (lf 14832607389) (lf 15906611405) (lf 12483354682) (lf 14832607389)) (node (lf 15906218155) (lf 138553297944780) (lf 12482838586) (lf 15906218155)) (node (lf 66524816023593) (lf 16712016101) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1450129) (lf 106115691389105) (lf 1153058409375531192) (lf 1450129)) (node (lf 864779649745617040) (lf 14698569923) (lf 16644186232) (lf 864779649745617040)) (node (lf 16040583343) (lf 1144036915261587614) (lf 136352327729216) (lf 16040583343)) (node (lf 1531963) (lf 130307900350669) (lf 1531963) (lf 1531963))) (node (node (lf 1237015) (lf 15235375299) (lf 140203706269886) (lf 1237015)) (node (lf 1368103) (lf 48934106603593) (lf 125355600674856) (lf 1368103)) (node (lf 12550824083) (lf 125909316706469) (lf 15704342612) (lf 12550824083)) (node (lf 106115557187765) (lf 16040943791) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 873787397950718084) (lf 35738356244535) (lf 1153052362330144944) (lf 873787397950718084)) (node (lf 120409073901723) (lf 129207314800843) (lf 1089620) (lf 120409073901723)) (node (lf 102816082665643) (lf 122610245001371) (lf 105565330604086) (lf 102816082665643)) (node (lf 855785096552431766) (lf 1908841) (lf 138553901154406) (lf 855785096552431766))) (node (node (lf 1679517) (lf 140200551833759) (lf 827477) (lf 1679517)) (node (lf 10671579287) (lf 16040730831) (lf 14362402902) (lf 10671579287)) (node (lf 12684992677) (lf 1826911) (lf 126456320278586) (lf 12684992677)) (node (lf 136901614297269) (lf 1117020816129425576) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 14161191059) (lf 106115557171377) (lf 140754468831420) (lf 14161191059)) (node (lf 11476983971) (lf 51682952798278) (lf 10201235480) (lf 11476983971)) (node (lf 12953460911) (lf 15369789635) (lf 14362001480) (lf 12953460911)) (node (lf 103916399583387) (lf 16980484325) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 118209782161559) (lf 1026932878448541828) (lf 17249067257) (lf 118209782161559)) (node (lf 127005875314855) (lf 66526426882121) (lf 138549740404776) (lf 127005875314855)) (node (lf 101716973740197) (lf 1062977070778040484) (lf 119861129461846) (lf 101716973740197)) (node (lf 103916399665325) (lf 17114718415) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 1613957) (lf 106115691405471) (lf 1153051262549885104) (lf 1613957)) (node (lf 10537361557) (lf 13758980293) (lf 15436128358) (lf 10537361557)) (node (lf 129205167022243) (lf 990912328639266970) (lf 119858981978166) (lf 129205167022243)) (node (lf 35737953558569) (lf 57731273269289) (lf 138555109113976) (lf 35737953558569))) (node (node (lf 1433735) (lf 9371810785588751483038) (lf 66527433523256) (lf 1433735)) (node (lf 14966579351) (lf 14966972615) (lf 16644104312) (lf 14966579351)) (node (lf 11879702695) (lf 69825364451415) (lf 139650460008506) (lf 11879702695)) (node (lf 136902151184565) (lf 1071986469458493610) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 14161240211) (lf 13356277955) (lf 8523726942) (lf 14161240211)) (node (lf 8338730055520019054755) (lf 122610110881943) (lf 136349643374616) (lf 8338730055520019054755)) (node (lf 7084346957107568115856) (lf 15504007331) (lf 15704342600) (lf 7084346957107568115856)) (node (lf 102816351084699) (lf 16980484269) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 6715326495144419672198) (lf 1630279) (lf 17249050817) (lf 6715326495144419672198)) (node (lf 6715398561535624495238) (lf 5973385241) (lf 105565196386356) (lf 6715398561535624495238)) (node (lf 103915996881045) (lf 1892455) (lf 138552827412566) (lf 103915996881045)) (node (lf 139100906021021) (lf 131407411994799) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1597573) (lf 139101174472861) (lf 16040960209) (lf 1597573)) (node (lf 3246879176145877778440) (lf 963883583311200390) (lf 10201636888) (lf 3246879176145877778440)) (node (lf 3837174991453258285064) (lf 136903762043033) (lf 125356405981236) (lf 3837174991453258285064)) (node (lf 846777897163456660) (lf 131407277777095) (lf 139652607492186) (lf 846777897163456660))) (node (node (lf 40134926082057) (lf 140200686117039) (lf 1024121) (lf 40134926082057)) (node (lf 14832378013) (lf 15906513101) (lf 11275395112) (lf 14832378013)) (node (lf 11879686315) (lf 8389369941) (lf 138550679928886) (lf 11879686315)) (node (lf 66524816023605) (lf 128108608659625) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 927837191354318982) (lf 106115691421881) (lf 140754200363192) (lf 927837191354318982)) (node (lf 88521357631641) (lf 14698602707) (lf 12215001142) (lf 88521357631641)) (node (lf 16040452267) (lf 140202699612319) (lf 125357211287616) (lf 16040452267)) (node (lf 136901614182553) (lf 15906726093) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 99516339658901) (lf 14161600707) (lf 140754603065566) (lf 99516339658901)) (node (lf 125906229502117) (lf 999917328870719638) (lf 105564391079976) (lf 125906229502117)) (node (lf 12550856883) (lf 130307766132963) (lf 14630469716) (lf 12550856883)) (node (lf 855786745484361882) (lf 16040943847) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 1335443) (lf 9298023808194401632412) (lf 17248886993) (lf 1335443)) (node (lf 6789122479188201341064) (lf 120410416455883) (lf 12483338298) (lf 6789122479188201341064)) (node (lf 8560118005452542083208) (lf 122610379350219) (lf 138550545711156) (lf 8560118005452542083208)) (node (lf 855785096552530086) (lf 1044962122311188646) (lf 139653278580836) (lf 855785096552530086))) (node (node (lf 1417349) (lf 140200551866543) (lf 1024101) (lf 1417349)) (node (lf 8117414157133615939732) (lf 14027448523) (lf 12886007872) (lf 8117414157133615939732)) (node (lf 11879686309) (lf 121510666272924) (lf 12482936890) (lf 11879686309)) (node (lf 106115288719541) (lf 15638241449) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1712273) (lf 141300197744825) (lf 2072701) (lf 1712273)) (node (lf 11208532131) (lf 14698569875) (lf 16912621692) (lf 11208532131)) (node (lf 1450033) (lf 51683221241888) (lf 138551351017536) (lf 1450033)) (node (lf 105016045559963) (lf 130307900350637) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 47832447000599) (lf 55531042054213) (lf 141304359002361) (lf 47832447000599)) (node (lf 56628540153895) (lf 5973401673) (lf 126455112319016) (lf 56628540153895)) (node (lf 6863008549520194945170) (lf 130307766132933) (lf 16643981396) (lf 6863008549520194945170)) (node (lf 106115557187757) (lf 17114718439) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1122437) (lf 69823350956091) (lf 1071986469257216176) (lf 1122437)) (node (lf 120409073868947) (lf 129207314768067) (lf 14362386518) (lf 120409073868947)) (node (lf 129205167038635) (lf 999920078253867210) (lf 12214403126) (lf 129205167038635)) (node (lf 855784546461073558) (lf 57731273498697) (lf 139653412798566) (lf 855784546461073558))) (node (node (lf 1679533) (lf 7084410014100092207262) (lf 827445) (lf 1679533)) (node (lf 12819095707) (lf 13893198023) (lf 14630838362) (lf 12819095707)) (node (lf 15906218149) (lf 6376087639) (lf 128655343566906) (lf 15906218149)) (node (lf 136902151184567) (lf 129207851638955) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403111059) (lf 106115557171361) (lf 140754468700348) (lf 10403111059)) (node (lf 12013854883) (lf 51682952798230) (lf 117657945423896) (lf 12013854883)) (node (lf 11879686313) (lf 15369789603) (lf 14630469704) (lf 11879686313)) (node (lf 105015911276715) (lf 15906676941) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 100615985488019) (lf 125357547602052) (lf 141304358969537) (lf 100615985488019)) (node (lf 127005338427555) (lf 48934106505241) (lf 139649252048936) (lf 127005338427555)) (node (lf 103915996995749) (lf 1044961022799544484) (lf 125358687682646) (lf 103915996995749)) (node (lf 103916399665309) (lf 17114718383) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1122439) (lf 140200686117051) (lf 1859795) (lf 1122439)) (node (lf 12684861595) (lf 14832738507) (lf 16644087928) (lf 12684861595)) (node (lf 837765199746654370) (lf 999919527894007962) (lf 125356540198966) (lf 837765199746654370)) (node (lf 35737953558553) (lf 57731139051561) (lf 139654620758136) (lf 35737953558553))) (node (node (lf 1695879) (lf 9371810785588483047582) (lf 141303956185273) (lf 1695879)) (node (lf 14966841503) (lf 16040714439) (lf 16912539772) (lf 14966841503)) (node (lf 12819243183) (lf 122610245099727) (lf 12885491776) (lf 12819243183)) (node (lf 136901614280873) (lf 1062978719843958954) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 7748434236364146507923) (lf 13624713411) (lf 8523726910) (lf 7748434236364146507923)) (node (lf 1351717) (lf 999917878962176198) (lf 138548666662936) (lf 1351717)) (node (lf 12282405043) (lf 15772442819) (lf 16643981384) (lf 12282405043)) (node (lf 855787295844221098) (lf 139104127590605) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 7896026202252887867526) (lf 56630687899719) (lf 17249018049) (lf 7896026202252887867526)) (node (lf 8486285992611741450374) (lf 66526426865737) (lf 12080185396) (lf 8486285992611741450374)) (node (lf 846777897163571364) (lf 60480119693382) (lf 139652339056726) (lf 846777897163571364)) (node (lf 106115557138605) (lf 140203773485231) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1204359) (lf 139100905971885) (lf 17248936169) (lf 1204359)) (node (lf 3246879176145877762056) (lf 1035941177349128326) (lf 11275378728) (lf 3246879176145877762056)) (node (lf 3837174995301750325256) (lf 14564376728) (lf 126455917625396) (lf 3837174995301750325256)) (node (lf 34088619008038) (lf 128108608413863) (lf 126459138850916) (lf 34088619008038))) (node (node (lf 684626317392527492) (lf 140200686117023) (lf 991333) (lf 684626317392527492)) (node (lf 12684861589) (lf 14832738501) (lf 12080701492) (lf 12684861589)) (node (lf 11611234469) (lf 139103053766861) (lf 139650191573046) (lf 11611234469)) (node (lf 66524279119913) (lf 16712016103) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 1187977) (lf 106115691421873) (lf 140754200232120) (lf 1187977)) (node (lf 106113677910169) (lf 14430134467) (lf 1187924) (lf 106113677910169)) (node (lf 12819226791) (lf 140202699579599) (lf 126456722931776) (lf 12819226791)) (node (lf 7084382990303170461848) (lf 15906726061) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 702645114753925252) (lf 15235342531) (lf 140754603065534) (lf 702645114753925252)) (node (lf 6641602578041397330052) (lf 1777753) (lf 11274879016) (lf 6641602578041397330052)) (node (lf 12282388627) (lf 128108474425541) (lf 15301640276) (lf 12282388627)) (node (lf 1548349) (lf 17114718443) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1597587) (lf 9298023808193998979228) (lf 17248886961) (lf 1597587)) (node (lf 7969714099905612644488) (lf 129206375243971) (lf 12885991488) (lf 7969714099905612644488)) (node (lf 8560118009301034123400) (lf 122610379350171) (lf 139650057355316) (lf 8560118009301034123400)) (node (lf 855785096552530070) (lf 1071984270166769830) (lf 128658296356966) (lf 855785096552530070))) (node (node (lf 1679493) (lf 140200551866527) (lf 1024085) (lf 1679493)) (node (lf 12819112095) (lf 14027448519) (lf 1105992) (lf 12819112095)) (node (lf 12685025453) (lf 138553297944732) (lf 117660227125306) (lf 12685025453)) (node (lf 101717107974313) (lf 136904835899561) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 10134659219) (lf 106115691323553) (lf 141304224653533) (lf 10134659219)) (node (lf 11476967587) (lf 414379549934518292) (lf 105563317338136) (lf 11476967587)) (node (lf 11879702701) (lf 15504023779) (lf 139650862661696) (lf 11879702701)) (node (lf 103916399648939) (lf 139104127639757) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 100615582834835) (lf 125907840311491) (lf 17249067261) (lf 100615582834835)) (node (lf 127004935774371) (lf 8120901719) (lf 128654135607336) (lf 127004935774371)) (node (lf 1482805) (lf 128108474179749) (lf 16912449620) (lf 1482805)) (node (lf 106115557187741) (lf 16040911055) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1220741) (lf 69823350956087) (lf 1153052362329948336) (lf 1220741)) (node (lf 837756402579759250) (lf 981897982156300482) (lf 14630821978) (lf 837756402579759250)) (node (lf 102816082649251) (lf 999920078253867162) (lf 12214501430) (lf 102816082649251)) (node (lf 1515577) (lf 57731273498665) (lf 136355146301546) (lf 1515577))) (node (node (lf 918828892453732484) (lf 9371810785588751548590) (lf 696373) (lf 918828892453732484)) (node (lf 14966579355) (lf 14966972619) (lf 15301927012) (lf 14966579355)) (node (lf 15906349229) (lf 8523604059) (lf 136351925076026) (lf 15906349229)) (node (lf 136901614297257) (lf 1071986469458690250) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14161207443) (lf 9445602264933327044768) (lf 139104060407996) (lf 14161207443)) (node (lf 12013887651) (lf 48384350666774) (lf 119856968712216) (lf 12013887651)) (node (lf 12953460909) (lf 15772475619) (lf 15301640264) (lf 12953460909)) (node (lf 105015911276699) (lf 15906676909) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 118209782145171) (lf 1026932878448541828) (lf 17249050873) (lf 118209782145171)) (node (lf 127005875298467) (lf 5973385289) (lf 100067638165556) (lf 127005875298467)) (node (lf 103916265447589) (lf 1062975421309026468) (lf 128657222615126) (lf 103916265447589)) (node (lf 139100906021045) (lf 140203773485287) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1237127) (lf 106115691372719) (lf 1859763) (lf 1237127)) (node (lf 14832345243) (lf 15906480331) (lf 16912523388) (lf 14832345243)) (node (lf 1053937981860438178) (lf 1810525) (lf 126456051843126) (lf 1053937981860438178)) (node (lf 31339772715033) (lf 66527500509225) (lf 139654889193596) (lf 31339772715033))) (node (node (lf 1433759) (lf 9371806279240076607646) (lf 141303956054201) (lf 1433759)) (node (lf 8191210140627843104918) (lf 16040845519) (lf 17046757502) (lf 8191210140627843104918)) (node (lf 16040468655) (lf 140202699612375) (lf 12885590080) (lf 16040468655)) (node (lf 136901614280857) (lf 1071985919098699946) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 46732801155093) (lf 14161584323) (lf 8523595838) (lf 46732801155093)) (node (lf 125905424130211) (lf 999917878962176150) (lf 139648178307096) (lf 125905424130211)) (node (lf 12550840499) (lf 15772442787) (lf 16912449608) (lf 12550840499)) (node (lf 855787295844221082) (lf 139104127590573) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 7896026205551489900678) (lf 127007486173379) (lf 1157564759124410560) (lf 7896026205551489900678)) (node (lf 8486322024707362447494) (lf 8120901705) (lf 12080283700) (lf 8486322024707362447494)) (node (lf 846777897163571348) (lf 60480119693350) (lf 125358956118106) (lf 846777897163571348)) (node (lf 106115557138589) (lf 140203773452463) (lf 106115557138589) (lf 106115557138589))))))
set_option maxRecDepth 524288 in
private def p1080711 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x84416c82270d3a11cc346840505b2084406f83f5027a0894118869f044e139c239868d080a0b6410880df07ea04f411282310d3e089c21a80df044a11cc12281970336067c2238305099d09160768660844f0eac2a2851d0b0e13ac102c19b0b6d037e34684050b8e084404382d908e601141a48227046602e42328205048a0b1c14382e3060a100406f837d0756151428e858709b20e54275437d85b211cc04380df01fe108420e84050d1a01141a48627088a065c0e3837d07a60f6c24c851d0b0e155c26c84eb0242168c07680250736036c06e810481bf10741d88445037a122428285a307a6037c1b9440188e6021c20083b1088a06f421984fe88031014346804506920b6405c8245058e0a1c17183050466089c10884330a7e15a428b84d309d20e560d485b686fb16c420d820702b50916239834908ca0f8405c82330d1a10142e382d90cfa0b9413d8611050e099c21183950b6205d40b88691088a0e4c1d8837d04890e561f083d3080211140de8245072a0df61be869d886615a2273c4330a2d10d621984e8848b161c2ab84eb07360df2043c2d9080a11cc34682d102de021c19f82c508d2119427385c707ea011411980b90cf9021e0b78473086a0914004800b090212dc1d583d3088a11442d880ab0c82021c0fc832d0d220a8c073810908350916202868d08e617b4202868d0b8e091216cc4050d1a11cc1f685ef0c0a0e9c233834905b20e3c303c0210c0d184e1fa822d08cd10161a385c2848b021c20285b0810f021c1fa83f307ce1a3423982d10c26091419f82c5064e11a42738045016a02e418e82e504c60a62122c6130156091401a832c848b184c055808707ea0fcc0b7868d041609141a48045086e12c2348c3ab06f10916239868d07e60fd42348245044e111402283ab0d35184e346844d087216bc1e98612880b0f4c34c4205880a1a42043c68d08e6119423383470692081434e844508860b9c1828087036e08d409e869f882610641ec82c2810f065c0b781c70462011425684af094a12c425180250186017c043469d87561a6234dc4b7086612c234cc4370d2f10d42b3469185860a8c2284205844a080c1028247008a12042d4803708a20a8c20b468f8976011233ec67d05c909a618b831904d20a62341c25d0531184e34886950c2610d4341461388aa16bc30984330d1d184e24c86130a091a562c584330add1a4e13e833505a51a4623784730b351a3e2d7845509fe124c30946838b16126423785af08aa16a41048505086e159a265c68309951a36263867109911a2e239844283b7076c211468982ca108a343c0c304851a1623e8600876b0ed418e46838852131a340c34f0cd119fe17f843a8bdf11bc2f7467d850e003c00882670cf705b4211467983ee08d233bc33708bd19d60af84228ce7058c211467187a6013402584770756106a337c33708b50e961a780e3074a0dd2336c21508b919ae1d083708cd30574211466787c6116a31dc21908bd11c6238863a8ccb003c04a86528cc7057c0ef46618422061a32fc21108cd197606183010699188e18286228cb709b416744c98866132232cc00d001e0d8232bc0c3069919560de84448ca70a6418e465184fa0f8c1be464f8672116a326c3e306fd192e1d384770889192623b84508c8f0ccc1a6418b80da062a322c27d05a509de12e829b04ed17ae10285ea8c870a9415083708c6b0fc407a838a85070a0c31a4641854e09c231fc2c7050218fc1c482e507e20fbc03c80448c7f00441408389071a0fc407d463d87e21062273c01f00460b942594397872e0f741ef84e6873b0e4c00c801b09220e6c1ce849b093215661a7837489db0e5c1ed83d909cf16cc01b820508a90e5e2288453040616ca1cac3950ab20e742764395872a0e5c27345b3865216ca31dc22308d118e61cf8637835610ea31ac3ef071118ce09980368c63085c22e462f837e1112316c0eb032118ae18284488c53085c0c3462787ce173a312c2170bf9188e0df84468c43085c22f461f81c60eb41b9461d842a117a30dc3db0c33081c22946138412081c309461784fa0df230ac3510845184e1ec803683d7057c0f5817c8c23096c143460f83661122306c1f708ad182e1ea80368b530f642d4460984fa0e022f6c4670bda11a2303c147008918161d384428c0706cc22346018376111a2ffc33308bd17f619c845e8bf707dc0ef45f982ba06cc0c745f787be00da2fac33305bd17ce0ac82588be30a5418e410f8382056408745ef87da11922f6c34907ea01122f5c203006d17a60ae81af0321179e0de8448851709ec14545e5867e0b922f1c1b5088917860da84468bbf0f2422945dd837611f422245db82ba06cc0c845d9854e00da14fc29d053d175e1ba837305520f5c01b45d586ea0dcc15482708ba30af42e845d382360efa2e8c14b0089173e23984648b9b03b41bf429f853e11422e5c46f08d1172608981e08b8f08bc11680448b8b0d6c21145c388de17061f984648b7f11bc23245bd88de119a2ddc095062d16e603681888b6f03b40c345b580da0b522d9c327006d16c623784528b5f11bc22845ad86ba0a541de45ab88da11922d4c3db006d0f461e883cf006d169e10c845c8b4b098412e83b68b470b1c164801285df168c17c82ef0ac5168e2b682e90af1168621384290acd) (ReplayFast.packedGroup 6 0x128424084730369087610e847508d100be045802b005e113419841b58842001401785cf0c4e11a41fa83f3053201140b8c0b5063902c621884a68117124c0008003000a022c217849e811702c40458479070a1152045c0b10116128424a8005000600040b88193818e129a0b8c33902be0bd2063c437092502c62498003000200140ae80b0815f0014001800109320e8c32284aa811700b4015846d08aa02bc0ae8165041611c40da82230bc2119c15f8307018e01c40458045027e095a063c017002a064c0468149018e0112057c46d08aa124c0028003000202bc0af80b1886e129a057c3850056001400180010cca05c405780b109450e160018001040207c40b640b18cca123424580050006000431f8201091e084c0ce80b10b72004c19980050006000419f848109261244190865c8163122c332863f0402123c246821308da11142108005000600042d58469029608d402080b90162004c172838504e902c60ce85b8815f11b42238017002a000405783050d46023405880c88df710cc24c40af8b5611a40a58235017202bc04643cd879a0f2c01b46f9840e082401b45d988a6114410382090bb118ce229845106e602ac31946f784fa0e061cd83808deb09f403646f383be04a40f2460b8cc6078c0a1860a8de3038c1b946ef816601ea35dc47d0d751bb6004800b003d17de1ee85f68dd70e9c22446e98c3a13ea2f6c3510bda0d441bb8373080e169413846e78746112205bc0b706291b961e083708dc70ddc25c83bc8dc30b3436240b7816e0c6a36fc3c908ad1b761e483768d870b1436141e983d21a1a261c4c3000e002c00484a686470c9419146db8012125a36cc00909691b5e16283050d851b5622a845307be16ca369c35106e517d60c4845f00d617d2368c27106ed1b3e2a782130a4d1abe18286ae85ab0ce416a46cd8016001c01046cb869e0e841b9423988aa114411c83168d930f4422946c7856e1a0a362c16708451b0e03982de8c87190c06546c180e6063a35fc3ab08851af6076864c8d770eac2f146b985d20bb42a846b787560dca35ac1c308951ace15e82848d630d3c1d183888d5f06e422343c387861142272c575066a15fa270c1b90889069627281ab034a1382272c4e5034e13ea2c2c585066e0ce42b945858afa0cd42c244bb81ea0e421dfc043056e0efc25d811c8177008c00f82e080ff02ec03f42f585ea1aba289c2150432144a17ac45f0c760bd2357c5290c421442152c01905491ab601f834a8d57006400b81808d530d7c0b084228d4f00f401c834a8d4b101c20483b689b7136c17f830309a1136e26d83010ab91a8e05d8080808f05fc0c2816101d100a602380288ccb0004001816c8cc301dc0c746418066025a31fc019002e061225fc02300420e4225cc0cf097112f60c0817f026603a225dc3b702560efa25cc12701cd08161098204896f0d6431f42eb85d61912009c495002512c624984b0895b123c25644a9891612a224fc49f097912d624e84ba8967128425f44af892212ba253c489094d128e24284a28957126c25c44a5893212da24bc4870949120e24684aa8903125c25a40458906011200ec015003900a600a8028804f0054013404589020112005c00b008900260048044800f001c02240138966004a258c4b1002512b62568012895312a400944bd897a004a25dc4bb002512fe25f8012895f12bc00944a7894e004a251c4a3002512e625c8012896f12dc00944a5894a004a255c4ab002512d625a8012807700ec00940398072004a011c023002500860108012803b0074009403d807a004a00fc01f0025174e1af85d28c7f002c31f439580460e5231ac2cd0cc913b623d84ec8bf70d4433045d582be17ea161c35b0c6907ae23c85d481bf06ec0f5404d809a037a144c01b0c810a160118284850f008c144427580460a1a0adc01b04e900a600e8028819701341614067802e019a025c04b02b5012602480ca804f007401345d18046174203dc01f00f501fe00f807e80fb007c03e40ff804203fa07dc02101f5020600f808084e3006c13840c980920322080c021020103f601080fc84e7006c1394279803609e2074c01901d1039e00c80e680d3005c034468385361a0a13bc01b04ed1a861a883cb06e5068e06181a304851a7e0558331041f00d4107469d8ace109c2b6469b84fa0cea346c3c308a50ace20982b3083519f617285628cf310942b7466187960edc14d83708c2302dc0ef43c7878a0f1c01b460b8256047a2f6c2a706ed0cee19d82d286470c8c2b244e78382139a2eac1f108a501a6028809b00d1035606a80d303b9171e20f835106aa047c0ee45a783c205a408f45a3858a108a273c47d09b30ec422244cf875e111221ac3d70c151016079818c8803169c22e82f5842a144a11cc315026e027414f8036846f08e401f823680db01b417a82d6872b0a1415782bd08290dfe019803504150df605e823a85c706040be80a700cd0b662ea82a580360dd206fc2a50585021e04380df003e008401c803b094e176c16c82e30b620f4c34d42e3840219e216cc2d901be12e400f8021010e129c2ed84a908e6089c25280ed095e0e6c23383e106fd09161098186844f0ec432a40df880a1a3423985ed080a11cc34680df07ea04f434f83b101be04f41fa84730d1a101434f8231044a)) (q (ReplayFast.packedGroup 6 0x11bc104449387161acc1c644878926121a053c493014d1236249848c8413124c104416189260582000c493000110d62498434879b124c1e643c789260f1a1cec49307390e6624983988473124c11c439789260e5a004c4930011001e24980068017124c00542e389260b8a16bc49305ad12de24984b6852f124c14b428b89260a2a121c4930485090624982408447124c11141cf8926073a013c493004d174624985d0806f124c01b409983c6077405a8098871f124c16a800700160024011838e8ccb0d4c1aa84b4826b124c21a8453026a060a330c49300161b6232ec49306860d1434746578926038c37883750552029a245c49309151846249800b0db517962498191071a17941c54055813e0152253c0bd0c2102fe1de83b7028a047203ec07d017d120e2498009000e002c24141af892606bc228438181da0e02059c16b02d2129a02ac0b300a918fe1d0838a8c6702440f1462d87c614220a7c14f082d181e05c805c8bef0a7414c45f5863a0c5404f80968bdb00c4198405580aa025a1e8c493000e0f42078c0f103190ff611883fd08cd17ae24980090016001c24f45e5817217420a4c14905ab124c16a432f82ce1982195c32b00660cba2f0c3c10bd90c0e1818656877f0afc1df44bb87c61172244c35b097509d61af848881af0ad413a408381ae020a0c4c0cf0311176602a86ee8baf124c0048007001612aa1c2c493000e002c004834885f3124c30342d580120e120d4c56f0b3e0b542bd410585f210ea042c00d01c20a9200dc0c303520094042801b020916ee07d838c8b7305a421145b381da1bda2d5c47b08a516a6142838c89fb057403981b1032113b60ae82a50936003400144d987561772266c47d0d69132e0e284d88993033c07444c7858a1792262c2c50d110b5617482d484eb098c13a44c18592108a25fc2cb0845128616685ba893b0a5418a449b8302013c152449984ce09d2249c4930995125e04a81e285e70bcc32244958c5e0c1a249c4c7099210bc33884cc8923025418d448f876206dc222418f8a2214ec35e853480070644001818e8913046c1de40a7830205f40538488891b057c0be848b83e607d401b416182c20d540c0817d06e60dd405382a9091304dc01b4487855602ac01b448583f2114a104c45508a207ec14b41af835e082422a4481898a0024003800b095111d61a983550951056623d8159083511c626080090016001c251444d89fa191428040018002176221ac0010df10f4600086ec879b00042fb43c780020f321cec0010d910e6600086328473000411c439780021b521c2c0010d9900ee000803a86c700043534039800200e200fc001003d00f6000803c8043000401040bb800202ea011c00100450d2600084be85c7000421a42d780020f1a152c00105c50a5e00085a8851700041cb4243800217aa120c00109d9088e00085b2839f00042eb4037800200da0d7c00107a1069e14d8296810704a40414193813a025a0c4c1270239061e25a8103885212c204cc09f0131031e0cb843a816305fc0c181bd01d1023e1ab83fb008900ae07e81490205006e035862c8003000424c84330925006613e82d6802f11cc2224015857e0eda002c46b080e11a2000c01b0032023c24e800107a61a42001c14701f900060008003000a127c047849d016200540158017003206cc0c0408f892200140018001018e125c0c9867f0056065c0d3808e818f000c000800504ae00540158017003206bc0c0408b86a21b7200ac0c70912022c247848b0056005c00280030002006400a82130906060c0fb849f085e124a00ac015018e122401581970d5500be23b8604802b031c244808b091e00ac00b80050006000400c8015093a06040c181bf03ce1a1c2514015891606240c380c70912022c247802b002e00640c181e70486090401780150875050621b84b082170cdc310410382820ee200ac14d01d6005400c83930206042c2434193803600641c983990445022e0008003000a022c24f81cf0325022e0028003000202c400280030002022c21284b484af10ac25342238ab2126a045c02b002e006404541cf8056005c00c82010305023e3558488811706ec0c04083839e0472022c119077100be060806b002e00541738083011e1212015c0050006000401584b5083e006c00c8425084e127c24c83d306ed00b613a82e4805700bc063848902be0574246848b011618fc015822304220864250846708d20fd41f98349008900ae016802b08ee11f410642238116031c244815d091600bc0028003000211142238227074e0c1424b84ab094606d60cf85b68117022c2488493083e1104152849904da00140018001018e12240de8497037e128c012839d05ce0574245815f091a06ec2478213032e16dc24d828b083e0e24057c38d07e203ea045c0c709120574245815f091a06ec2478213000a000c00081bd092e065c04583a70b6e12aa045c02f0886031c244815d0916057c24681bb091e084c0cb842108e617d4250402f883e006c002800300020064045802f093e088c0578447089e124c1bb86fa815f088c24a800100060014017849f05ce124c0da8477015e1112111c4950002000c002802f093e11dc249841f0446110415286fa8447124c17481b5088602be37d8363015e12420dac005000600041998339066a) (q (ReplayFast.packedGroup 6 0xb2c18845ff8ad617fc2b842cf80be0b3a328c2350d2917fe25d85688a1b02a40558182847f010411f44ab8512004a24cc47b08c615b223dc42b085213fa231c4370a1506c60d886fa884f0afc00543bb82961aaa11fc043047d0c4612e805883af109c2c4842d0b35075602080b50d060c720e6c013028f0a9c13c4103886a19ea02cc31d013e02d404b4013839a02f4081801303ae0d9c38081d5028e084436283bb057e002c02c41d583ae0d9c0818013039a118c1dd83b90622075430a41cd8206004c36281cc884b122c0c143bb876e0eec20e81d90635073618a8319083a07641de4059800e0162081c01308f60d9c3808147039a02f41df800b02050736009847b06ce051c24c8102835b02d401c82cd062d040e3628271006a02fa02cc5ff0965004e0eb83ab028e075c1b78059084a1c341088103002606b419982b70e0612ac165826f063607640e68091006e055c09c44ab88be12ca248c4a10e060c52009c1030e1a004c11e44258086050c09e87090d060ac418d803b039a02441378678856f001c15b82b080270d9c0d6833305e60d9c26286c5056212d41d0801285e7059425f42b1859a1242009c013095e0bcc25541ad89421c0c18a82cb030d040e386822d035a0d0c32e800b000e040a0d6c22d0e1a128438187170016040c330405980b21bbc0d642498b2e15742c886510af106b60eb83ab035908de2cc85250b261af4279421f843e15bc21b850c843f10c421784fe83fb0b9416e83050bb106b614382370e1a06b411f80430d06051c384814b00b2075c1b781fd043e162c126421f830a1be418d418f8a66063c27141ad83ae0eac02c81d706de1094143815d043e06b40be82bf0562091c1248416884b016438681d706de051c36c842105960b3421286f784ae12d236cc1d706ce051c38546c58536097413844258dee06b414d86fb0df20c6211bc05903ae051c1128367084a0b2c1668237093d1096386870b0686002c00385eb046f10bc25840598e1a075c1b3814700b208dc11d80430e121a0c21284570636027436280968cf304e401b442583ae0eac212447f8e0a166a212c0590e1a08ec09e814b008605b211ac4290cf105b62c5847e80b3075c1d586d903ae0d9c231870d0686162c341846108a2051c38884230636016411a816d046217ac212865c846b0d9c33486ab04691c4616582cd030d1c3602086830df91b660a386d90e1a0b2c1668709007208d2386c317062a02d4341804304691b660eb8367028e08cc38582cb059a1c0c36c470b88460c5c18a80590e071a0c12e803c8df705740c0462d8c5a141a320c59907c6164a2c5c2a1019502ee05d836284ef007c00141d788f609dc0ad82cb04c20c6c0eb842288f709dc37e86fb028e1c2c2c5870304761c643208715062a0afc23d8711048e1162381c2770dfa1c5c320870d0631162e13b86fd0b161c0c38cc27706360c6416582c5059a0d8a2c5c2770e2e19042c5471786860c5438ac2cb059a00f22c5c58b0016001c2f58713885a1292320c00b000e1904139471188f6105a0c9c19308ad1c3e21485888e1b1184228470b807e09dc0a387090e060c6a37cc0510df11c2616582cd00751c1e2c684330ae11c16214856e8e07056c13c800f0c811bee150827883fb04f40a581fd04920a8420b468788be1672143c287084a10c428542878b3610ac2864147850e004437d868706aa0dbc0a38009012602f418c8683052209c20a3c169028e045c06d46fb850e1bea380c14b02860ee237fc4250ddb10bc2b646958dda167226ac4d50d291bee008815b04e20d541b7803305361bec37ec0bd016a0c6237dc00d00120be404b81430636108406d46f98136025a090c03102410a1e0088287051a09c2143c68707560a1a37bc1fd035a05f236cc6f706310a1e02082870df20044006821104e200cc04b831906661b6237cc28700820044006858b0def025c01982708ddf115c12484508b170d0c18c4427884a109c2c5424d849a092c20b46ed8b2e12ec2c8428780220a1c36ec3ab02b50a1e34386ed050e0ccc36e41a5834a10ea36ec2110db3117c1c3c59d070710a42b842878d0e1bb40088271053609d41d0836f06aa05a41c983870db20c6414381d907c2036c07586ef07061b72377c59d084a167a376c34307e61b64143447f88fe105a36ec591085215a22adc59f067215ea1c1c64d0706156c13e85768db715c4174857c8db30d540b485a28dab0ce42bc46cd86b616e2343c01102b51356216842f0acd0bc626a82e905e2134a26ac56305f613521c3c387051a1a1a1c3c319039a115a143c36f06aa05a4008827105360a8418c82c103b20a1c1c380da8d930a84138463382be0ee41e282d7093b122c319449985961272170c41d069e0b8416f82bb09310886004822088d70fdc23546b5883e06020e4c06f039116f61fa85bc8cff08cc03a819485fb15c417e8560873f0e7c33f46b382920e32355c13d082d0886003800b0965087e11082f902ba06b410f83d1032104c620c84110262012a353c00b000e002400940e9854a019c01880e8881f0abc142440981c2060217ec2fd087504761dd83b701b204720ffc40f081204e20fec1ff03fa00da351c317062a024414880368d1f115422881ef87b210d20f6c1ef03da00da343c45703f707ec0fc80368ce3) (ReplayFast.packedGroup 6 0xefc1e980c70acd02ee05d82ee831b0efc1e980c70482004c0c684ab04a106361e9835106ee063422883970266088a05dc2e7058a19e41c382e106a60d5403b80ba842705741bb818106a60d54109438785ce1b0c26d41a1843206842db436d82ba0b14334835306aa0da410986b480270db400942b7856e12820d2c3430b81031e00a83bf018e0d441bb831302da06361a883ad080e12e41dc416d82da1142082c22b04520022063c3bf07260eb41208105070e0d541a9841f077e09041d68393018e199404a818d034a17520c6c59709e2164435e85230c9a03ac0c681a584221a52063c38706d2107c1df8393034a07dc0be8273018d06961df8241075a06921c3c387077e167400a83770626109a1c3c3ad07260e1c2c8859709e20f8c35e8523098a1b5422d4387875a0efc00a8377062609040d2c39304e606921c1c16b092d0c4e30680e50445048e0af809502461282186c0950942077c18e80ab05830a741984279800e1982022c3eb008907fe06b82e4805b002c1e8802c829f0a4c1f483b6828f00d42f6414386a60d5401d85c6825302dc1724123863a0a7424581038cc6078c0a1811e816f0d4c1aa801e812f0b2c00580930639005605b82a704f20e84009c013028e02da009c0b7029e00540098005016e0c34160842506de004412e8223001e0ca41658015063a025c01f8241020617842d6812908a5040e1b783670246040c334847b08fd040e153867b020607fc00043118a261182186c2c1084a09741658015016e0a9c18842c186de005405b82a70d8a09c4165825b063a027c0498037061a07e41cb840d080e0b040ff430d816e0a9c362801504e20b2c188430b89d203b428b42ff88621422160c11305810a1e09483bc83db07b40f042498a56191429941d18d3213fc2198504802b005405b814f854e0eac13c4015816e0a9c13c8015029e004c05b830f077e088c0e882490326098419983a104820a1c0e6859c850f0e841df824103a2005400980b7061e088c124819304c20ccc0e6814f070509860fc85c88493053c05b83bf0446005418780130491053e05b83bf044607441a1834508de162c00583f5029d092612b82ef07260eb41d082410492122423f424983f2198c124401583a2098405b830d0b4a00540a283e100160d14199845b070d074614480b683270cf41a0800a816f02dc32480b702b70eac26a40b782b60974165800f03a20efc18d80b7032509ce21482ff0aa1062e28b818b09a504162ce85710a9e13d40d58104839b073422d41d1877e056c130825d05960c6c0e8845684af0c2c2d084330ad907460e8842283b71524310852083a711cc309415b8dba056a0c3c1db0779056e009862d02b6095c0e98651030e09cc14d84b483a709d418985b8830f1b641d9815b0ca2061c36f8286830f0d9c0ad81870c5a19440e9829b03f60a1a0e9c31b03a60ef22dcc1690d55095e328815b0d460a1a0adc25702b512d615886f684af061c31683670b7218b40c384910d8e0ac425a865104ad1ae604981e48d47061c31686b90d451b661d0815a8d9f05ac21146b983f2115a0c3c15b0756061c0ad46ad8a8e085c28f41878742194414382cd030e18b432886c5072609d42d782c5049311ec124859c8d57046c0f246518512056c1d586508d0f145c21785248d07167c21785708cf30b1433446518c5a18341df464f80861ab2109c213000508de11b859e89d713ac2a282050a3918ee0ae81b30df6108c06884bc8c5b056c212c3ab0849154e35c855305ee158a24cc18302fa06fc0334489893218dc2444577840a148a24cc4290a7d10961448424891310a4274442582b60e842128489077e12642ce85678482094224cc425091212641df44ab885613e427d862d0cd912661208383085214b429f82150bfd12260ad83bf08a20d9c36286a488ff09442ce44278856143a0e6c45f039a0f8c21344618d9e14ea213c533042a151a1c8c6d50b3909361c8866d049900561498014884b16bc1dfc6ff08fd07260e4851687770e1424483488427013c00f41c9842614fa0a2c3b7028a0ef20cac5330c76147a0c6c195031a072400f43918a9e193c2a0434b8aee07342fe42f38a6208542a242518a6e152c10a8694839b14d410a854880b3001c04b40138956016416581d903aa07341b7801304a2088c0fc813904c209042d882f3047904e60a1813d027109460e68013054e01641b783310152094410f4311863a027c19841d984c2097416583bd0e0216940ec831d017a109a185c70f0acd0b06160800a84e70eb4139428b847a075605e81d484a3057c212416d844607e41cb4059802607341b3816d0e0212ac0088059077e02f4005424d8c9e14ba02cc2cb001e0a5402c416d839a0eac0b6423f88f20a2a11dc571030b10dc287416d877607342558011062202f4009836f054e08fc0b6818504460d2c021823b02460a2c121825102710616108865082db0eec0e684ab062202f4009833306de0a9c108833d0016050c09e816d044604e421a847b0d0d05b61438013039a12ac1538311066202ac05480bd067a002c09e814b0b160eec1b78185049a05b211fc3bb039a12ac12d801306220d9c1c88499017a0c2c340823f06950e4605e833d05f2002c0a58390877712ac18880bd08c20d0c005858b07750c4600984ab001e)))) (q (q (ReplayFast.packedGroup 6 0xc5c18e829d0d3e051c19881e30152069c0e482990022047a0e4c295023600e20d4c19b0c5105461d786f0818f05440638579072215b411b859081b7038c06d40c782a2031c28581a90b3606b6237861b044607bc2d741a982a21bb20cac3510dc905460638151002e0ccc0d48507035a16540ca84970b261aec1a541ad86860d1411285d6835306a412084d909a906a600b8501035213fa0a8c0c702a2141c2b48497085e164a0a8c1510a5e06b400b4151818e05440e441a986660ba42264151802e0ccc10c8151092e0db428741518c9e0df410f81510bf201ac21781a882a30544217857b0bfa167a10cc219092e01540e84219802e0d141a1821f043210cc2398227033a0eac275421984320f4416a85da8393005c19980c70a7e13fc0b78017068a0d0c0ea84730426089c11882ee818f07242b68579018e1644199823785d61572112c22504250756003800b03a90866118821388e610ea0f4c0070016002425741d5801212c20e4c437086215bc34b8055875601520e3c477099506b629682e9066609220b7c61d0ae10136209804d0831031e0b78017018e15b20cbc00d032d059e0b3867e834f0254186419782ce084a081c15f020504d601a813482db057c3054161817a06b2094c41d02510556176869282a3072c18840b382be02ca0a7c25d034d04de09b848682630f2436940c7802e118a05dc3c1029d02761a883c906e207241b9405986a20f240638372802f005c167847700b2032c1e14059802e11dc1678059058a032c11c405588ee0e5c1e9805508a20d4c1118133025e1a44364841a80b3005c23b82cf013a138402c409d802e11dc16780bb0196090423b84510472115414b83d905960274222831904d207140b68043055a04c2065c3270652088c14b8453025e032a05dc0170482125c23b82cf01760b142228239038e0c9c194822302aa0a5c065c41b0566032a05dc017059e016623b838680ab08cc1e98398802f005c02a81bb043d015600b805900aa016426a82cf002e087c0de81b303aa044405d85930abe08dc1cd84f281770b3c26a821f002e06cc02c81d5022205440df8197017608620a8c1510a5102ee05d854f09be11840f44055887e0152088c46508d206941fa8406802f0b3c222847d002e087c26a82cf03aa044412641518a6a14ec2998511042e12ea088c2cf09aa087c00b81d5085e044205dc02701fe02ec28984ba822314b42b4853f0ae20f143364017859e005a086c0e102c1016616780590bba087a080c007028103fe07181bd01b70584088810d02a2040202cc0ff0a72153415c80ff09aa087c2e7847307ea0fcc02c80db0bd50ae62cf855b0c3903fe07f8219885e15a207fc2cf09aa087c0ea80ff085e08642b841d586a20f041b883730d8a039407080be833b1a2c239849481ff10bc167819d01fe11cc27041c98d8a06260a28189077903fe07f852c833b0b3c2968121057211cc0e284448243072428b853f09a6067424e40ff88e611a410882cf088a065c217849c81b711cc23482cf088a173c1f983f50c4e089c07f81d5083a108416682cb007203840e7812101b5075605a81d5062e0c7414e829906a6108c0b98374893b14fc0f484d2881306cc2224407858a101c016409b8862143a033c0510136019a1c3c307088501a6034808c86cb10cc25242cf800a0eac1c3421380ee000a042c397046610d2009c3af002606cc0ae8365059a0b2c13b815d01c20214204821300ca0f32136c26d059d0e1e0e88005070e125e23b861b04461a3a0f7c1ef08a90d961d781b306ca19a2216c2c5062e0c5406b81fc86cb0da41b28212869710b42c34055858a015416f424d8a72167c320866d0a9908661a583e3049906d610c81b4857314fc15c852c80ab0b7406b8054878b15ac1f18570870f056c00242ef8a7e0ae628b820509d108ce1ee83c480ab0c5402a831c82db0ae414c40bb870e163a02cc23308d1001612b8005017605b41df400580b2164405d8005067e0bbc2bc83330c8a1572244c5770b2105b61e9816c84a308bc01c8171859a09420b6c46f02d9053e1a8814e80b3095c05d83bf07a616bc2d88223040e11ea002c257002602ec1df83d308de10042d785b10b86088c1938329025e04cc0658377082e10741a983f5000a016414c8170890b0a7418e447f88de19c4233c22307b61212200c46f080110ee1fa8466884f051c09144258b0e19142ba405980b2002c329440d8462119a119c3f5046617aa203c0b9016a07fc18e440187ce11921dac41d012a0ed41c143c5864e11421dcc66d0a6d028e05080a302fd09d61e2827485830c7405482c08767196436740bb8176095a1b6c6e909f109d61488274861b05ac1868607000d0bf60af849d006d09460b5830c839b08ac1148278822b057c2458114831f001c308418d886a115a08ac1df03ba024408a8036824f049c26440bb877e090405d818f0b39031e063818c831f0eb427a854f03560e4c17e418d81ca088c36f40c782660f241a880e1086a0a4405f40bb877e004c1e980c7031a02ec1a8837701ca038411180bf0dbe0a4421a40bb831a0efc1e980c704820eb41c98251085215a40c780bb039a0f8c2b541cd87260eb412083b30876065c1b681cd0cda0ce42a043b389c618dc294418f831e10041f1838789de1484102854884a3) (q (ReplayFast.packedGroup 6 0x4c1d3807d005a010c1f78073071209fc157803d02d203bc06980d503ca0244033847d0832094c2224067874e019c1ca82e309a901f61ac835b069e1c4c24f402d846205c400983a701a211f400b81690586002404981df0bc611140e1825500f9005e23e823102e2004c1d3801700420b2c0478147005a002c0a983f10099034600983a7012e00440b482c30012024c0f280cb81a616a204bc23102e2004c1d3801700420b2c04780cb04c6025c18e83f101220e2c198813b05560a8c20a40218042008c1c6408f862a0c5c049807b04c6008a00bc171002e023c1f282d7070a0d2404887090be1032e118814700260e9c1c6838900420fc40a482cb023e024c33a869f03c1007e0058009003d030e1ac835b003d023e0b88017011e002c00480230d660eea050c38b01ea034c35c838e80f70e340a4838880e70e2c15e838c80cf012c092812f03b9018e0508258802f005c04981710b7200e200bc03f008208da009c013002e0cfc2398110802f005c12084d5002e090426c821e80ab120c2408221031e11c40da85d6808b075421b84c2803f008c00f82e4805b010401f80930072025c08f829d03d9005e0228239092e00b400b833305ea1a0a022c239092e004c016801706820cf402284d502ba06cc1d5810d08920b6c00140458762179c16d8160805b015400982c50462050c0af842300ce01cc01680630ae2153c2cf84df0e0e0c9408280c30c8e0112031c231005a01cc00980550286019c162815f0846018c0788013058a0ecc033815f084608c421680d7028e01ec1b080d101b20a9417e843f08820aac04dc2a300ff106c208813f009501ee13582670135018e078804586aa0d4c0098139004604a2016c01300aa050c0338045005a0ccc38380cb00c601ea039c013028608c418281bf02b61122033c2c502be108c03981b3032e13b4068811506a618ec093806700fd050e118821e822f0d4c1aa84b0819714fc310851681370b140fe831c80c71884065402d82be086416286a90846018c112803b007200b202ac0550135032e219851c81370ec426a8477019501ee219854480bb11dc24740558762004c02a805d02f601ec2cf809b004e03fa078c33301e21ab422f407b80260ec40bd805500ba009c07f807b0a0e10c42c9407b80260ec40bd805500ba009c07f807a820b04142a882fb09a1041617b830109a5035e16280d680f7004c022807a81af0b7416f80d7022d01161628351049a0f043628045030e0c7418d8193051101ee078833300f503c633381da80f7015400982c5085a051c34f80f1042205c40a1807b08460b940ff816900460c7412d809105c60dc2078c45d09760bfc320405d858a05940db84c501e20d4c1aa8115012a01dc197805d0456041415b833d058106460df862a82f707143154179875e03fa0b0c5e905f217e209cc013058a109c21640b78d7a145a03dc5d9016e01ec211803f0172169a091c11f03c1046e0db84ce82330c742fb831681e3059411480f0822f176418e410582d601dc114822b05aa0642039c1650dae01cc0dc86c1067a04140014115803e00840c84013822a004c12084d4822b004c26c8013047e087a05dc6430835004e0098239092e15ec2178562810b11cc113407f82f6078a037c15f06be046c037863307d2002404981e304ea122a031c095083a0ed4031831c802708e4009849709a901d611580750bf101be1f581190c65018e148848a802708e400983ab033900561a28250802710e406382390026057c00a83ab00c6021417880bb00de10741a98355022a025403f86f307ae03940a381f302c204e415b411586aa0d4c23a84b309460ce42da407f82be048c04a807f020605e402e406f82be069c037801101c2073c019850d03ea024417e8663022e08f402082990df901be0d3806f0229069e01880e5039d045624580370122040a05dc08507560c1c224406f87aa0dc405d83d500dd021621c80c70472044c1ea83ab037e043400a8063010a165429380bb06f2038c27a85b30ac102ee14d826f054e0ac4259408584720eac0df801500c611241738339010a02ec312854681770ce431286450a79021628f86450a2901be1b8829b04de0a9c15884a90c4a12b2031c3ab0872031c0d98449060e0eac0d9810d00c60d4c20e815f010a038c0378002810b044c1ea83ab036604340d8869100c20a9c1b1849080c706cc0af817d0d121b8400182cb003d005621c80c70472004c0af8351002a0eac05d824d078201141b980e101ca021408a848b006e076411e84a700720b3403181a6810b0a4413782a7056212b404284a8822706fc089417d875e06f432b411382be122c246817f01ca019401b40858c4a12ca00ac35103661b8410c83ab0782043437882768027057c04281f704660054009817d089e0c9c19482230626126424682cd012a0e0c21e85d502260a2c1bc417d83ee18341e683dd07be024417e85d502da045c11e80bd008209a2009c01503ee057c0d98013021a05f418983cd012205b200ac35107920c4c1bb801506e50826379811e8197032c1044293886e13ea037c06f016d09361d5819484930d141178468847308e40e8423388da0e5c11981fa8473015410f4237852a025a118c47708ce0822112c29307d208642e9803c84330d7425f41ef8cce16620e4c03f0126) (ReplayFast.packedGroup 6 0xdc415383988047057c0fb81e3020600c401a812b065a1832006c477001a0054011400d83ee114c22a82ab003a057c0068045073a00dc0b680510269011601880a90161008e0fb845308aa0aac00e815f013204ac01b80b90152033c058401d82be07dc22984550bbe0f341ef809f0a1a0384081400b866e1872004c3c906a21b8a003c00b0012001c258801d085209e200ec0090016001c25883650012002c00384b1004601ec02a806f09860eac00e804501fe01cc21785ea80e70eac23b83d300e209c4150803500fd01c61bc844502ee114a02ac0090016001c02a85dd0282130a02ac2d500160024003801d00e2063c022848100aa02542eb80ed072607a403986090d4d01ce02a83ab010e135202ac2d500160024003801d00e2063c23e8045090201bc26181bb004201cc1d581e900f21a9c3118055016601f203cc5d7072603b4304407380de177426140718762043a022c3d105aa176c022406f8012002c0804041804206cc020406d84020f4c2d54065826e02ac1ae8377054e0974143803680a715142bf810b0a39008600780208093167c19b8582808300fc0078497074e17740208545086614fa020c0410067145c019857080830104219857e808310cc28e810b0b1900fe00784d48067042c2b240298a9a14942cf810b0b05008632584d4802f146c10b8542801f003c07083a700220d3c16c400f869e0e9c010800f0c1e06cc0ae808f002e1ac406a828104b609fc07c830700520dc404980c505c5005e0368021080601c2007c021007e0a04010803f04b60e94036834f074e0dc420180d501f611dc239827b0bba003c37581bf0c9e010400b80490a4a00cc2bd4049885e034a020c5530092014c2a08519021615ca01fc34f074e02d40798040801f01b41d38021060e10fc2a9847308ee003c1a783a506e2010401482e307aa100c032811301aa03ec01f864f0102023406080cb01de16141a6406d80420d3c1d384090caa1114020825b04ca15640b9842280a70cec28d855500da135a024c5610a4e15f403684de8067157c03684dc80430d3c1d3802102c605f403c8033081201042078285009203ec039404980de18f2020c34f015e02d2019c079069e0e9c010816302fa069c2ee84770846014c02b803305c600dc1b882a1008203c41f783f1050a16ea020c1630c1e06cc183817f012201d41064033874e0d3c0198041016a100c1388370808311dc1d3834f0042058c21182cd065601e4239858500b6015c029817d0bba0104048804905e202b40fa80bd030206cc34382f5014502460df8091014102f61958049015a05dc18386e6814715f406b84de808301e4020828480f702d41f7807a80f30e9c1a78021059219ca038c34f074e0dc41f883ef0de2069c12d826f00160e34014803701f6183c0d9815d014601c418384b700f202f42fc407180e203d2062c071018a03d6032808c81e7089c20186f081e30e2c20a806f01f503be1918583064215ba074c3570752023a021c0bb008604fc321841081770acc05d40df88ee000206cc20108f2114a06bc2d10b0a16d2068c351078e0ddc07280e1017e0a7401b409781ca0dca016c3f50819007e016801f012e004a049c00b012502e62868498816b0d3c1d08388803f0efc01685c3077e036406b802d01a20b1400f80b501be0efa05ac2c5017202d406484c6803f001c00f40df805a172a06cc02d0801035e1df80d701b211fc06340d9835a11ea06bc02d0bdd034601680d100260ffc2e740d5869e18fa068c3bf005a0fd42df40cb8596098c2fa402d86860d1401680cb012a004a03dc3a3069e01ea065c02d068a0d0c32e842903a900b61a183f5005a004c1098473074e04f4026402d805a06b41df402d867e00b4065847b018d032e1df822d019619c2016c0d107420d3c1a18345005a16f41df40d38a5a04842b740d181a206b40eb40d18d3a10cc2c4842b0a09032e111830f04c1032618e82b504c60462061c34f08450286014808c812f0fb42e74095874e0252049c28500f5023e07981b70bca101203ec0e909790056009808f012e01041a2822f0126092410e846b08da0054008835b02d217140f282c501a60a141c683a309a90056049822f068a00fc020801500fa0b2c0af831701a2051c0914097811e004c1d3847303a6069404ac3ed071d024605180c8811f08c4009808f069e1352047c0170666004c1d3808f018605a416180090682024c05e81e50142034c1f0838d04f6116c2be86db05a5023e15d82bf071101f610481e480df04fc09d838a80d3062c2b14017802608c400b841d06b60d5c03e8095094201a418e814700860a3404b4069812a0244250401780260e9c00b80c3001a00440b482c300de01041f7828300e60e2407780f7019a034c2078029047a020406f847d0832093c12582470896078c034830680df004c1d380c302d200441188017005a086c049808f058a01bc1428169074e0e3406680d303c607d40e784d480df030c00b823102d2004c1d3802d0436023c162809300de004406880cb03c5034634f82690066083a037c0c3046201bc10f40c380260e9c03382310cea087a04bc331023e02ac1c14091890a18d2047c6750391019e16582cd004100b603d82f90ba20e2a00bc013074e08c40b8802d058a030c14186cd002e025a016c23102e2))) (q (ReplayFast.packedGroup 6 0xdbc015859100160f9400b400b801210a41e9806d01ca0dbc018859d06d6152c070800b0a46008c1118457031a05d41378039059a030a011c0090852042c2c0400b801210a42ce868100ce097c2c0803900b6008c00585368057002421483d300da0004072836f006216741b580e309e20dec003815d0056004411185a30c1a031a008c00908520042015c36b06de03941e9801707d200ac02c814f031100ae0ae81f70c1a07340ef82a700e5005e1e985fb0b4a0a240c640078b3a152c29180ed03510006004842907a6001c06f800108de1674365859100da152c362801706e604c41a9859705120f8c00fc60d0771005e004842907a6001c06f800108de16743658591000a0d9c35280118b0201142cb400787a61b2c00484290d220de404583770b220e4c1d6859706aa1994278855d000e16741f186170c9a15e407580ed0a4613f403b830905c1001e278859100da152c1e985af08de16c400e8619086a14dc15182050a4600b407e804b02ce105c1f980068013002421c847b046a095c008841f002e15c41e9846f0b6200040ba8376802f002423d801102ba145c0af852d083e00ac2b4843904ae08d403781a109d1004600480110872095c1398551075a13a411a847b00da18e429f4011801210e412b823507a60044004843904ae08d423d8017005e0dc40188571003e14b43068223054e159401b809f0baa084433b401f801208d429f847b0872095c01780310ae2072c10a809d005617fa00bc011001210e412b823508f6007c00b8571006316c42d7846f086a0a9c151837901c601fa00bc02b0ad2002421c825706a215ac1f1853f046a11ec018860d002d00c601585690ad60f8c01f401f801210e412b8351022e1074008853f046a11ec01a803101ca081c0c6818300c2014402784d3003e01042b8401f803e0cb2020c31f06060cb41998339019219f201fc009046a088c3378564806700741e481af0bbe000405580d0805f0f7c04b402b8012004429f847b046a10e412b834f00de13a40d5839f0aa10046004843904ae11ec0368234801315b40048011007e087a008c56d00120e9c23b864b0056139c2ee81d1069e0f4c1b883730176055c12980e708b20044144402b801215b43258477074e00ac0e8834f07a602ec0218373025a0424025402b8ada00240178477074e18bc0208087060d00262b680130aca15a4004856b00aa15a4004802b00ea145c019821f09aa0eac225868b0376015a019c02b00ea0194342802b00ea019401985690616145c02f84e903a213fc1d58199099a01a203ac60300e90196015806500eb1afc0e840658a7e00cc2748517033615a4185800d048a14b202fc02b006613a42b480090ad6111c2218393075613540e88087036602dc2b8402b8056004c2b2805f00ba021c2b883370ad200242b886670ad5017e015830509a600cc27485690aa20e6c004856b0a2e067c35e85cd0ae20f8432f85b680bb087c26a83ab081100ce01984d503a20ec423b8654806700cc08d80130aca15a4004856b00ab11cc2b88045866e199a019c5690066011410f851700aa158c00484e7010e015e29f8571078a18c202ac4d30aa21bd428b40458066071c10f4033875e06f406d83af004e0644015c5630aa2004c2b281550ad1002601584d506a2087c004803301ca03841e0824d008a09c401584d504be1852022c15f02c602fc12e8038806700ac26a835107821ada015c00908ee00ac0e884350d1900ae1a883c90bbe114405580370266019436840178cda14b2004c02b002e07440198477079e114414f82a7001100ce1d784770089005e01583cf002e004c2b2800d01b200cc02a84e9010a15c419b82f480ab00cc28b802b079e036429f800d0a5a005c1028568806700ac1e780d9001a005c0098565006a00cc23683fd053e0f9c08e40338a7e14b400585708057135401583ab0d4100ae26a821f01c215441a883cb02a213a400b856900660f8401583b7051e00e40b1842300a6015c2b185db04fa0e0428b403389aa087c07080170ad20d441e5815109d215441cd8055051e00e40b1803308450156070856906a20544274839b031219d4019c0530c2e158a00bc3570066087c26a83cb074605441b88373053609bc07080390bf606240a2801707f2001c249807500a900ce1ab83cf00660e8c2fd837106e601141f083fb07ee0a6c15384790ae20ef402e84570a7e020c25c80e90c62145a019c3cf03a2003406c852d0a7e0174148829f0aca11b4019816e80bb0f3c06c853f001a14b41ab83b707c20fdc336857080a70b241638038806711b419b8570802f05ac2604015802a0cac23b80150656003403c801700660ec41c38015038e0caa019c05d010e014c019853e80a7021c02e829300a6188411d4053886e13da00bc0150656005c2b28337066a15c40438562802f0ccc00a832b002e1194234814b045e170c0034017802a0cac0068185002a0cac03c800d063e0cdc2c285030aaa0bdc00b86af0236135c136803a802f155417b8543002e071c26b805f0346079c22983d30cb6014a03cc015065607040f881eb08f20aac19680a50be501ce04f8036807b04340ae86fb007a000c044849a807b0d3c2ac83730552029a01dc58d066e15fa01cc039007a00ec003406f87a6187a02ac0cd01f501161a883c908a2) (q (ReplayFast.packedGroup 4 0x117a001c009086610a42c484d503a2000c2ab82f7092e0c1c27281bf00421092001c009086613540e884290b1211dc03a84770c0a161c0068531044e1804275400180020024217821f0852166c007859300260eac2af800508fa11cc34182f70092001c0ae800302fa0d440f74003836604340ae860f0a9a164c279839b007a0374001806b003215ec182801b09b9001e004842f00510016004842f0abe087c214859b001e164c00983ab00ba1a1c31784dd004e05e42798025073616cc0cf857b09b200a407681070b9a05341f0804d068e173a000c001001210dc214850b075611dc1e9845108a600141218203054e0a8c348837102b20d54073400587a611dc2298451075600140fc81fb002a026a002c3d308ee114405583ab06fe082c1cc813306a60a24348400187a6000423b83ab01be01c2000c3d3001210a400580010b220d3c3354001801210a400080e101c613c400580070b2e01b42a580e507a600141b480310b3a00441f18223003d00161bd80090852000407080e309e2002c003806d0a960f4c1b880050b021574008846f003a14dc24482f70cd2014c34985788023002421480110b39001e03680090852152c1a88033032a11bc1d080050b3a16442c0855d000e0cdc17b869b0c3a15e429b80530d11002e00080090852) (ReplayFast.packedGroup 1 0x4004843303a213542148589092e003423b82270006021c2c6803b000a17740dd820108a6080414b83db0816018c023400585e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1080711 : (runProg 5 (evenMask 217) (s1080711,get4 s1080711 0) p1080711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h64 h100 h106 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u65 := Z2
  have u70 := Z248
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s1080711 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1520,(R u120 Z2886 120),(R u65 Z21 65)⟩,⟨Z526,Z1786,Z3898,Z526⟩,⟨Z950,(R u48 Z2241 48),Z4053,Z950⟩,⟨(R Z1319 u122 122),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4137,(R Z1319 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,(R u121 Z2944 121),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z670 70),(R u70 Z1944 70),Z3938,(R u70 Z670 70)⟩,⟨(R Z1054 u69 69),(R u48 Z2330 48),Z4072,(R Z1054 u69 69)⟩,⟨Z1384,(R u120 Z2674 120),Z1384,Z1384⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1609 u64 64) u160 160),Z3098,(R u71 Z312 71)⟩,⟨Z739,Z2005,Z3980,Z739⟩,⟨(R u71 Z1148 71),Z2421,Z4092,(R u71 Z1148 71)⟩,⟨Z1419,(R u120 Z2780 120),Z1419,Z1419⟩⟩,⟨⟨Z450,(R u65 Z1676 65),Z3247,Z450⟩,⟨Z880,(R Z2220 u123 123),Z4032,Z880⟩,⟨(R u121 Z1251 121),Z2537,(R Z4112 u100 100),(R u121 Z1251 121)⟩,⟨(R Z1478 u125 125),Z2806,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1526,(R u120 Z2896 120),(R u65 Z26 65)⟩,⟨Z557,(R Z1796 u100 100),Z3908,Z557⟩,⟨Z988,(R (R (R Z2275 u100 100) u106 106) u112 112),Z4058,Z988⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z2641 u123 123),Z4150,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z190 u100 100),Z1571,(R u58 (R u57 Z2949 57) 58),(R Z190 u100 100)⟩,⟨(R u70 Z677 70),(R u70 Z1950 70),Z3950,(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),Z2365,Z4077,(R u70 Z1091 70)⟩,⟨Z1392,Z2682,Z1392,Z1392⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1617,(R (R Z3102 u122 122) u123 123),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z789 u112 112),(R u121 Z2106 121),Z4002,(R Z789 u112 112)⟩,⟨(R u71 Z1155 71),Z2427,Z4097,(R u71 Z1155 71)⟩,⟨Z1427,Z2784,Z1427,Z1427⟩⟩,⟨⟨(R Z472 u106 106),(R u65 Z1684 65),(R (R Z3260 u123 123) u125 125),(R Z472 u106 106)⟩,⟨Z894,(R u48 Z2224 48),(R Z4037 u106 106),Z894⟩,⟨(R u121 Z1260 121),Z2571,(R Z4117 u106 106),(R u121 Z1260 121)⟩,⟨Z1485,(R u120 Z2835 120),Z1485,Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1534,(R u120 Z2906 120),(R u65 Z33 65)⟩,⟨Z616,Z1886,(R Z3916 u100 100),Z616⟩,⟨Z1003,Z2313,Z4063,Z1003⟩,⟨(R Z1372 u123 123),(R Z2646 u123 123),Z4155,(R Z1372 u123 123)⟩⟩,⟨⟨(R u70 Z277 70),Z1578,(R u58 (R u57 Z2953 57) 58),(R u70 Z277 70)⟩,⟨(R u71 Z721 71),(R u71 Z1993 71),(R Z3958 u106 106),(R u71 Z721 71)⟩,⟨(R u70 Z1099 70),(R (R Z2381 u106 106) u112 112),Z4083,(R u70 Z1099 70)⟩,⟨Z1404,(R u120 Z2691 120),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z399 65),Z1622,(R (R Z3205 u122 122) u125 125),(R u65 Z399 65)⟩,⟨(R u65 Z828 65),Z2170,(R Z4020 u100 100),(R u65 Z828 65)⟩,⟨(R u120 Z1196 120),(R u121 Z2519 121),(R (R Z4102 u100 100) u106 106),(R u120 Z1196 120)⟩,⟨Z1460,Z2788,Z1460,Z1460⟩⟩,⟨⟨Z506,(R (R Z1741 u100 100) u106 106),Z3294,Z506⟩,⟨Z929,(R u48 Z2230 48),Z4045,Z929⟩,⟨Z1296,(R Z2588 u122 122),(R Z4122 u106 106),Z1296⟩,⟨Z1511,(R u120 Z2839 120),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1547,(R u120 Z2910 120),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z628 u69 69),(R Z1901 u69 69),Z3926,(R Z628 u69 69)⟩,⟨Z1045,(R Z2326 u125 125),Z4067,Z1045⟩,⟨Z1377,Z2656,Z4160,Z1377⟩⟩,⟨⟨(R u71 Z308 71),Z1583,Z3052,(R u71 Z308 71)⟩,⟨(R u71 Z729 71),(R u71 Z2000 71),Z3968,(R u71 Z729 71)⟩,⟨Z1105,(R u48 Z2388 48),Z4088,Z1105⟩,⟨Z1411,(R Z2748 u125 125),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z411 65),Z1639,(R Z3210 u122 122),(R u65 Z411 65)⟩,⟨(R u65 Z837 65),Z2201,Z4025,(R u65 Z837 65)⟩,⟨(R u120 Z1207 120),(R u121 Z2528 121),(R Z4107 u100 100),(R u120 Z1207 120)⟩,⟨Z1468,(R u120 Z2793 120),Z1468,Z1468⟩⟩,⟨⟨Z519,(R (R Z1745 u100 100) u106 106),Z3303,Z519⟩,⟨Z942,(R u48 Z2235 48),Z4049,Z942⟩,⟨Z1307,(R Z2593 u122 122),Z4129,Z1307⟩,⟨Z1516,Z2844,Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1522,(R u120 Z2887 120),(R u65 Z22 65)⟩,⟨Z534,Z1789,Z3902,Z534⟩,⟨Z958,(R u48 Z2242 48),Z4054,Z958⟩,⟨(R Z1320 u122 122),(R (R Z2619 u59 59) u179 179),Z4138,(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1567,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z673 70),(R u70 Z1946 70),Z3944,(R u70 Z673 70)⟩,⟨(R Z1056 u69 69),(R u48 Z2332 48),Z4074,(R Z1056 u69 69)⟩,⟨Z1387,Z2675,Z1387,Z1387⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1610 u64 64) u160 160),(R (R Z3099 u122 122) u123 123),(R u71 Z313 71)⟩,⟨(R u48 Z758 48),(R (R Z2059 u100 100) u112 112),Z3984,(R u48 Z758 48)⟩,⟨(R u71 Z1150 71),Z2422,Z4093,(R u71 Z1150 71)⟩,⟨Z1420,(R u120 Z2781 120),Z1420,Z1420⟩⟩,⟨⟨Z453,(R u65 Z1679 65),Z3257,Z453⟩,⟨Z886,(R Z2221 u123 123),Z4034,Z886⟩,⟨(R u121 Z1252 121),Z2541,(R Z4113 u106 106),(R u121 Z1252 121)⟩,⟨(R Z1479 u125 125),Z2817,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1528,(R u120 Z2898 120),(R u65 Z27 65)⟩,⟨Z560,(R Z1823 u164 164),Z3910,Z560⟩,⟨Z1000,Z2303,Z4060,Z1000⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z2642 u123 123),Z4151,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R u70 Z274 70),Z1572,(R u58 (R u57 Z2950 57) 58),(R u70 Z274 70)⟩,⟨(R u70 Z679 70),(R u70 Z1951 70),Z3952,(R u70 Z679 70)⟩,⟨(R u70 Z1093 70),(R (R Z2376 u106 106) u112 112),(R Z4078 u100 100),(R u70 Z1093 70)⟩,⟨Z1393,(R u120 Z2684 120),Z1393,Z1393⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1618,(R Z3104 u122 122),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z790 u112 112),(R u121 Z2107 121),Z4010,(R Z790 u112 112)⟩,⟨(R u71 Z1156 71),(R Z2433 u112 112),Z4099,(R u71 Z1156 71)⟩,⟨Z1428,Z2785,Z1428,Z1428⟩⟩,⟨⟨Z474,(R u65 Z1685 65),(R (R Z3263 u123 123) u125 125),Z474⟩,⟨Z898,Z2225,Z4041,Z898⟩,⟨(R u121 Z1261 121),Z2577,(R Z4118 u106 106),(R u121 Z1261 121)⟩,⟨Z1508,(R u120 Z2836 120),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1535,(R u120 Z2907 120),(R (R u65 Z34 65) u69 69)⟩,⟨Z622,Z1892,(R Z3918 u106 106),Z622⟩,⟨Z1032,Z2317,Z4064,Z1032⟩,⟨(R Z1373 u123 123),Z2647,Z4156,(R Z1373 u123 123)⟩⟩,⟨⟨(R u70 Z278 70),Z1579,(R u58 (R u57 Z2954 57) 58),(R u70 Z278 70)⟩,⟨(R u71 Z723 71),(R u71 Z1994 71),Z3960,(R u71 Z723 71)⟩,⟨(R u70 Z1100 70),Z2382,Z4084,(R u70 Z1100 70)⟩,⟨Z1405,(R Z2697 u100 100),Z1405,Z1405⟩⟩,⟨⟨(R u65 Z403 65),Z1624,(R (R Z3206 u122 122) u125 125),(R u65 Z403 65)⟩,⟨(R u65 Z830 65),(R (R (R Z2191 u41 41) u59 59) u171 171),(R Z4021 u106 106),(R u65 Z830 65)⟩,⟨(R u120 Z1198 120),(R u121 Z2522 121),(R Z4103 u100 100),(R u120 Z1198 120)⟩,⟨Z1462,(R u120 Z2790 120),Z1462,Z1462⟩⟩,⟨⟨Z510,(R Z1742 u100 100),(R u120 Z3295 120),Z510⟩,⟨Z933,Z2231,Z4046,Z933⟩,⟨Z1297,(R Z2589 u122 122),Z4123,Z1297⟩,⟨Z1512,(R u120 Z2840 120),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1563,(R u120 Z2911 120),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z664 70),(R u70 Z1938 70),Z3928,(R u70 Z664 70)⟩,⟨Z1048,(R Z2327 u125 125),Z4068,Z1048⟩,⟨Z1380,Z2657,Z4165,Z1380⟩⟩,⟨⟨(R u71 Z309 71),Z1584,(R (R (R Z3077 u59 59) u64 64) u188 188),(R u71 Z309 71)⟩,⟨(R u71 Z730 71),(R u71 Z2002 71),Z3974,(R u71 Z730 71)⟩,⟨(R u71 Z1142 71),Z2394,Z4089,(R u71 Z1142 71)⟩,⟨Z1414,(R Z2750 u125 125),Z1414,Z1414⟩⟩,⟨⟨(R u65 Z412 65),(R u65 Z1670 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z412 65)⟩,⟨Z840,Z2203,Z4029,Z840⟩,⟨Z1210,(R u121 Z2529 121),(R Z4108 u100 100),Z1210⟩,⟨Z1471,(R u120 Z2794 120),Z1471,Z1471⟩⟩,⟨⟨Z521,Z1746,(R u120 Z3305 120),Z521⟩,⟨Z945,(R u48 Z2236 48),Z4050,Z945⟩,⟨Z1312,Z2594,Z4130,Z1312⟩,⟨Z1517,Z2845,Z1517,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1523,(R u120 Z2888 120),(R u65 Z23 65)⟩,⟨(R Z552 u140 140),(R Z1794 u100 100),Z3904,(R Z552 u140 140)⟩,⟨(R Z975 u148 148),Z2259,Z4056,(R Z975 u148 148)⟩,⟨(R Z1321 u122 122),Z2626,Z4139,(R Z1321 u122 122)⟩⟩,⟨⟨Z161,Z1569,(R u58 (R u57 Z2947 57) 58),Z161⟩,⟨(R u70 Z674 70),(R u70 Z1947 70),Z3946,(R u70 Z674 70)⟩,⟨(R u70 Z1086 70),(R u48 Z2341 48),Z4075,(R u70 Z1086 70)⟩,⟨Z1388,Z2677,Z1388,Z1388⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1614,(R (R Z3100 u122 122) u123 123),(R u71 (R Z314 u69 69) 71)⟩,⟨Z766,(R u121 Z2102 121),Z3986,Z766⟩,⟨(R u71 Z1152 71),Z2424,Z4095,(R u71 Z1152 71)⟩,⟨Z1421,(R u120 Z2782 120),Z1421,Z1421⟩⟩,⟨⟨Z459,(R u65 Z1681 65),(R (R Z3258 u123 123) u125 125),Z459⟩,⟨Z889,(R Z2222 u123 123),Z4035,Z889⟩,⟨(R u121 Z1255 121),Z2568,(R Z4114 u106 106),(R u121 Z1255 121)⟩,⟨(R Z1480 u125 125),(R u120 Z2833 120),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1531,(R u120 Z2902 120),(R u65 Z31 65)⟩,⟨Z574,Z1880,Z3912,Z574⟩,⟨Z1001,Z2304,Z4061,Z1001⟩,⟨(R Z1370 u123 123),(R Z2644 u123 123),Z4152,(R Z1370 u123 123)⟩⟩,⟨⟨(R u70 Z275 70),Z1575,(R u58 (R u57 Z2951 57) 58),(R u70 Z275 70)⟩,⟨Z682,(R u71 Z1988 71),Z3954,Z682⟩,⟨(R u70 Z1095 70),(R (R Z2377 u106 106) u112 112),(R Z4079 u106 106),(R u70 Z1095 70)⟩,⟨Z1402,(R u120 Z2686 120),Z1402,Z1402⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1620,Z3158,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u65 Z821 65),(R u121 Z2109 121),Z4012,(R u65 Z821 65)⟩,⟨Z1163,(R (R (R u48 Z2458 48) u64 64) u176 176),Z4100,Z1163⟩,⟨Z1457,Z2786,Z1457,Z1457⟩⟩,⟨⟨Z484,Z1707,Z3291,Z484⟩,⟨Z907,(R u48 Z2228 48),Z4042,Z907⟩,⟨Z1263,Z2579,(R Z4120 u106 106),Z1263⟩,⟨Z1509,(R u120 Z2837 120),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1538,(R u120 Z2908 120),(R u70 (R u65 Z62 65) 70)⟩,⟨Z625,Z1895,Z3920,Z625⟩,⟨Z1039,(R Z2323 u125 125),(R Z4065 u100 100),Z1039⟩,⟨(R Z1374 u123 123),Z2650,Z4157,(R Z1374 u123 123)⟩⟩,⟨⟨(R u70 Z279 70),Z1581,(R u58 (R u57 Z2955 57) 58),(R u70 Z279 70)⟩,⟨(R u71 Z726 71),(R u71 Z1997 71),Z3962,(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),(R u48 Z2383 48),Z4085,(R u70 Z1102 70)⟩,⟨Z1408,Z2745,Z1408,Z1408⟩⟩,⟨⟨(R u65 Z405 65),Z1625,(R (R Z3207 u122 122) u125 125),(R u65 Z405 65)⟩,⟨(R u65 Z832 65),(R (R (R Z2193 u41 41) u59 59) u171 171),Z4022,(R u65 Z832 65)⟩,⟨(R u120 Z1202 120),(R u121 Z2523 121),(R Z4104 u100 100),(R u120 Z1202 120)⟩,⟨Z1465,(R u120 Z2791 120),Z1465,Z1465⟩⟩,⟨⟨Z512,(R (R Z1743 u100 100) u106 106),Z3297,Z512⟩,⟨Z937,Z2232,Z4047,Z937⟩,⟨Z1300,(R Z2591 u122 122),Z4125,Z1300⟩,⟨Z1513,(R u120 Z2841 120),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1564,(R u121 Z2942 121),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z667 70),(R u70 Z1940 70),Z3934,(R u70 Z667 70)⟩,⟨(R Z1051 u69 69),(R Z2328 u125 125),Z4070,(R Z1051 u69 69)⟩,⟨Z1381,Z2663,Z4166,Z1381⟩⟩,⟨⟨(R u71 Z310 71),Z1585,Z3096,(R u71 Z310 71)⟩,⟨(R u71 Z732 71),(R u71 Z2003 71),Z3976,(R u71 Z732 71)⟩,⟨(R u71 Z1144 71),Z2419,(R Z4090 u100 100),(R u71 Z1144 71)⟩,⟨Z1416,(R Z2751 u125 125),Z1416,Z1416⟩⟩,⟨⟨Z417,(R u65 Z1673 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z417⟩,⟨Z845,(R Z2217 u123 123),Z4030,Z845⟩,⟨(R u121 Z1246 121),(R u121 Z2531 121),(R Z4110 u100 100),(R u121 Z1246 121)⟩,⟨(R Z1476 u125 125),Z2796,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z524,Z1754,(R u120 Z3308 120),Z524⟩,⟨Z947,Z2237,(R Z4051 u100 100),Z947⟩,⟨(R Z1317 u122 122),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4131,(R Z1317 u122 122)⟩,⟨Z1518,Z2847,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1525,(R u120 Z2890 120),(R u65 Z25 65)⟩,⟨(R Z553 u140 140),(R Z1795 u100 100),Z3906,(R Z553 u140 140)⟩,⟨(R Z976 u148 148),(R (R (R Z2271 u100 100) u106 106) u112 112),Z4057,(R Z976 u148 148)⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2630,Z4147,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z189 u100 100),Z1570,(R u58 (R u57 Z2948 57) 58),(R Z189 u100 100)⟩,⟨(R u70 Z676 70),(R u70 Z1949 70),Z3948,(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),Z2363,Z4076,(R u70 Z1089 70)⟩,⟨Z1390,(R u120 Z2678 120),Z1390,Z1390⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1615,(R (R Z3101 u122 122) u123 123),(R u71 (R u70 Z342 70) 71)⟩,⟨Z771,(R u121 Z2104 121),(R Z3994 u106 106),Z771⟩,⟨(R u71 Z1153 71),Z2425,Z4096,(R u71 Z1153 71)⟩,⟨Z1422,(R u120 Z2783 120),Z1422,Z1422⟩⟩,⟨⟨(R Z469 u106 106),(R u65 Z1682 65),(R (R Z3259 u123 123) u125 125),(R Z469 u106 106)⟩,⟨Z892,Z2223,(R Z4036 u100 100),Z892⟩,⟨(R u121 Z1258 121),Z2570,(R Z4116 u106 106),(R u121 Z1258 121)⟩,⟨Z1481,(R u120 Z2834 120),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1533,(R u120 Z2903 120),(R u65 Z32 65)⟩,⟨Z575,Z1884,Z3914,Z575⟩,⟨Z1002,Z2306,Z4062,Z1002⟩,⟨(R Z1371 u123 123),(R Z2645 u123 123),Z4153,(R Z1371 u123 123)⟩⟩,⟨⟨(R u70 Z276 70),Z1576,(R u58 (R u57 Z2952 57) 58),(R u70 Z276 70)⟩,⟨(R u71 Z720 71),(R u71 Z1991 71),(R Z3956 u100 100),(R u71 Z720 71)⟩,⟨(R u70 Z1097 70),(R (R Z2378 u106 106) u112 112),Z4080,(R u70 Z1097 70)⟩,⟨Z1403,Z2688,Z1403,Z1403⟩⟩,⟨⟨(R u65 Z396 65),Z1621,Z3198,(R u65 Z396 65)⟩,⟨(R u65 Z824 65),(R (R Z2139 u41 41) u170 170),Z4019,(R u65 Z824 65)⟩,⟨(R u120 Z1193 120),(R u121 Z2516 121),Z4101,(R u120 Z1193 120)⟩,⟨Z1459,Z2787,Z1459,Z1459⟩⟩,⟨⟨Z503,Z1725,(R u120 Z3292 120),Z503⟩,⟨Z928,(R u48 Z2229 48),Z4043,Z928⟩,⟨Z1269,Z2583,(R Z4121 u106 106),Z1269⟩,⟨Z1510,(R u120 Z2838 120),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1541,(R u120 Z2909 120),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z627 u69 69),(R Z1900 u69 69),Z3922,(R Z627 u69 69)⟩,⟨Z1041,(R Z2325 u125 125),(R Z4066 u106 106),Z1041⟩,⟨Z1375,Z2651,Z4159,Z1375⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1582,(R u58 (R u57 Z2956 57) 58),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z727 71),(R u71 Z1999 71),Z3966,(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),(R u48 Z2385 48),Z4087,(R u70 Z1103 70)⟩,⟨Z1410,(R Z2747 u125 125),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z409 65),Z1638,(R (R Z3209 u122 122) u125 125),(R u65 Z409 65)⟩,⟨(R u65 Z835 65),(R (R (R Z2194 u41 41) u59 59) u171 171),Z4023,(R u65 Z835 65)⟩,⟨(R u120 Z1204 120),(R u121 Z2525 121),(R Z4106 u100 100),(R u120 Z1204 120)⟩,⟨Z1466,(R u120 Z2792 120),Z1466,Z1466⟩⟩,⟨⟨Z516,(R Z1744 u106 106),(R u120 Z3301 120),Z516⟩,⟨Z939,(R u48 Z2234 48),Z4048,Z939⟩,⟨Z1306,(R Z2592 u122 122),Z4127,Z1306⟩,⟨Z1514,Z2843,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1565,(R u121 Z2943 121),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z668 70),(R u70 Z1941 70),Z3936,(R u70 Z668 70)⟩,⟨(R Z1053 u69 69),Z2329,Z4071,(R Z1053 u69 69)⟩,⟨Z1383,Z2667,Z4167,Z1383⟩⟩,⟨⟨(R u71 Z311 71),Z1586,Z3097,(R u71 Z311 71)⟩,⟨Z735,(R u71 Z2004 71),Z3978,Z735⟩,⟨(R u71 Z1146 71),Z2420,(R Z4091 u106 106),(R u71 Z1146 71)⟩,⟨Z1417,(R Z2752 u125 125),Z1417,Z1417⟩⟩,⟨⟨Z437,(R u65 Z1675 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z437⟩,⟨Z875,(R Z2219 u123 123),Z4031,Z875⟩,⟨(R u121 Z1249 121),(R u121 Z2532 121),(R Z4111 u100 100),(R u121 Z1249 121)⟩,⟨(R Z1477 u125 125),Z2797,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z525,Z1784,(R Z3313 u112 112),Z525⟩,⟨Z949,(R u48 Z2240 48),(R Z4052 u106 106),Z949⟩,⟨(R Z1318 u122 122),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4133,(R Z1318 u122 122)⟩,⟨Z1519,Z2850,Z1519,Z1519⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1080711 ok1080711)
