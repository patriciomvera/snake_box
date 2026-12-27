import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 3441023) (lf 141839281733636) (lf 141839281733636)) (lf 7315234859) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 401425) (lf 17046683655) (lf 401425) (lf 401425)) (lf 1387141674337476628) (lf 12396716465226540220432) (lf 136905775456441)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 139103053717661) (lf 3227927)) (node (lf 15235080355) (lf 12819308721) (lf 136905372803273) (lf 3195211))) (node (node (node (lf 1122437) (lf 12214902838) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 1679437) (lf 140203907735787)) (node (node (lf 1243022086335799300) (lf 1785873) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 1396146674501730326) (lf 990910679573102740) (lf 16980476092)) (node (node (lf 10537361557) (lf 128655343566906) (lf 10537361557) (lf 10537361557)) (lf 11658617006051033448476) (lf 14967054545) (lf 3408169)) (node (lf 125906229436579) (lf 1017924579749298371) (lf 130307900137643) (lf 3277149))) (node (node (node (lf 684626317392527492) (lf 16644087928) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040468655) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 2080579607) (lf 100065759117336) (lf 2080579607) (lf 2080579607)) (lf 31339772813337) (lf 16711885001) (lf 140204243271870)) (node (node (lf 4228112407) (lf 16107864176) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 15772442819) (lf 3473717)) (node (lf 100067236438150) (lf 7822338331541218279556) (lf 68726792478797) (lf 3359083))) (node (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 16174686381) (lf 7449731143) (lf 1085497268139327664)) (node (node (lf 88520954929301) (lf 1785896) (lf 88520954929301) (lf 88520954929301)) (lf 16711622837) (lf 191323345494044) (lf 3178761)) (node (node (lf 10805829785) (lf 136355146301546) (lf 10805829785) (lf 10805829785)) (lf 17114325179) (lf 128108474179749) (lf 3211583)) (node (lf 96218878664867) (lf 1477224663142154308) (lf 139104127639781) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 1105925) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 113813212455107) (lf 69826572574827)) (node (node (lf 1450129) (lf 327697) (lf 1450129) (lf 1450129)) (lf 101716973740181) (lf 14027448521) (lf 136905708339384)) (node (node (lf 837756402579759250) (lf 14228570166) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 8523603999) (lf 3424537)) (node (lf 1351717) (lf 12685090977) (lf 136355080077512) (lf 3457357))) (node (node (node (lf 1105927) (lf 13422862408) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 7315497035) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 15704342545) (lf 117108525670547) (lf 117108525670547)) (lf 135802102669479) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 14832836769) (lf 3162411)) (node (lf 1026919682161262724) (lf 1459221259681832964) (lf 129207851638955) (lf 3375461))) (node (node (node (lf 630801) (lf 17046741118) (lf 630801) (lf 630801)) (lf 12819226791) (lf 15906480325) (lf 132507192107185)) (node (node (lf 100615582834835) (lf 14630977560) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 1117012018828214424) (lf 3162371)) (node (node (lf 10805829783) (lf 15302606948) (lf 10805829783) (lf 10805829783)) (lf 34638576148527) (lf 59930162274341) (lf 3408183)) (node (lf 31339370061863) (lf 8412670172896167501956) (lf 62129722662957) (lf 3244397))) (node (node (node (lf 1433745) (lf 1785863) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 16040730831) (lf 16510632114)) (node (node (lf 7969714099905612644488) (lf 16643981352) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 14832853149) (lf 3260685)) (node (node (lf 10805813401) (lf 138554572243056) (lf 10805813401) (lf 10805813401)) (lf 17114325167) (lf 1044961022799544484) (lf 3178821)) (node (lf 129204227498147) (lf 1477224663142154248) (lf 139104127639725) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 1089553) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 12013707411) (lf 12214255633) (lf 12013707411) (lf 12013707411)) (lf 846777897163571348) (lf 16174948557) (lf 2072701)) (node (node (lf 6241361947) (lf 131953610063926) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 17114587343) (lf 3277083)) (node (lf 29140078370853) (lf 104466222612656) (lf 61030211084331) (lf 3342673))) (node (node (node (lf 581639) (lf 1785989) (lf 581639) (lf 581639)) (lf 4228243499) (lf 6241755205) (lf 1144046262788374702)) (node (node (lf 117110136316053) (lf 16643981329) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 6375923735) (lf 210015244632126)) (node (node (lf 14832607389) (lf 128656283091016) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 999920078052524192) (lf 3326251)) (node (lf 3154452519) (lf 125907571876035) (lf 1062978719843958954) (lf 3506533))) (node (node (node (lf 1679505) (lf 10200743943) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 5436465227) (lf 132507057856721)) (node (node (lf 819742003801809030) (lf 136349643374616) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524279021593) (lf 122610245001371) (lf 3227907)) (node (node (lf 12819095707) (lf 16913219708) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 1603340847750348836) (lf 3522871)) (node (lf 10920688686960707141640) (lf 598087) (lf 68726792429613) (lf 3375473))) (node (node (node (lf 1695879) (lf 15704342535) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 14966972615) (lf 139654621749430)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 139103053766861) (lf 3211535)) (node (node (lf 2885984291) (lf 139654889193596) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 24025874502) (lf 3342661)) (node (lf 129205167055019) (lf 128107132035269) (lf 139104396091597) (lf 3391869)))) (node (node (node (node (lf 73733) (lf 1089576) (lf 73733) (lf 73733)) (lf 12685025453) (lf 129207314800843) (lf 7449960495)) (node (node (lf 801725406134829203) (lf 13422362641) (lf 801725406134829203) (lf 801725406134829203)) (lf 1499191) (lf 121510599237781) (lf 1711436585126035516)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 1144036915530023070) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 103366442483872) (lf 131407546245323) (lf 3473751))) (node (node (node (lf 1630343) (lf 15704563818) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 14027432139) (lf 1974385)) (node (node (lf 7822230218758660702340) (lf 17046683665) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9076653869361651826838) (lf 14564368537) (lf 140204310388927)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 12685058205) (lf 120960776274080) (lf 3326257)) (node (lf 88858040197222780681601030) (lf 117111747322053) (lf 68727060930667) (lf 3424615))) (node (node (node (lf 918828892453732484) (lf 12080701492) (lf 918828892453732484) (lf 918828892453732484)) (lf 11216124826914660876304) (lf 5302214727) (lf 1085498367919587536)) (node (node (lf 10330428900450345598996) (lf 12214255656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416639129) (lf 120960977551514) (lf 3482023)) (node (node (lf 14966841503) (lf 136354743648356) (lf 14966841503) (lf 14966841503)) (lf 11732696719070832476190) (lf 130307497681093) (lf 3522875)) (node (lf 1400875) (lf 113263121064070) (lf 132507057873125) (lf 3482023))) (node (node (node (lf 927837191354318982) (lf 16643981319) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 1712209) (lf 25233924152)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 14832803997) (lf 3326223)) (node (lf 12013838499) (lf 9371806279240076607646) (lf 196819963920422) (lf 3457353)) (node (lf 1053944579064430763) (lf 7969930299079227113608) (lf 9298240007368016167116) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 1663051) (lf 9298240007367613317292)) (node (node (lf 663569) (lf 17046757502) (lf 663569) (lf 663569)) (lf 1387139475112755220) (lf 114912858317001) (lf 136905775325369)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 9298154428528259072156) (lf 3277079)) (node (lf 12013887651) (lf 12819308705) (lf 1117024664621449416) (lf 3244363))) (node (node (node (lf 1220741) (lf 12482723845) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 5436448843) (lf 132507192090831)) (node (node (lf 99516071190675) (lf 1786001) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835849238) (lf 120960776315028) (lf 16980345020)) (node (node (lf 12684861595) (lf 131953878499386) (lf 12684861595) (lf 12684861595)) (lf 11658900734477227884572) (lf 14967054497) (lf 3457321)) (node (lf 125906229502117) (lf 1613893) (lf 131407411962059) (lf 3342685))) (node (node (node (lf 900799099506311300) (lf 16912449541) (lf 900799099506311300) (lf 900799099506311300)) (lf 11745452199) (lf 14832771277) (lf 1657386792527724592)) (node (node (lf 3691192343) (lf 102264782405656) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 14564270233) (lf 140204243140798)) (node (node (lf 6375596055) (lf 16644735096) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 15772442787) (lf 3506485)) (node (lf 26940786663461) (lf 8412634141899923931268) (lf 68726792478765) (lf 3391851))) (node (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (lf 1080961229026328720) (lf 7449862223) (lf 2023651)) (node (node (lf 101715094462613) (lf 15301640232) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 14832853205) (lf 3178765)) (node (node (lf 10805829785) (lf 138554169589866) (lf 10805829785) (lf 10805829785)) (lf 12819292335) (lf 130307497435301) (lf 3277119)) (node (lf 102816082665643) (lf 12101424440460528091144) (lf 130307900350669) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 120410416455883) (lf 8523751535)) (node (node (lf 1712273) (lf 1187880) (lf 1712273) (lf 1712273)) (lf 103916265447589) (lf 132505178595529) (lf 136905708208312)) (node (node (lf 981871590655615122) (lf 14631223350) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 14967070927) (lf 3490073)) (node (lf 29139809902627) (lf 12685025441) (lf 136355549880520) (lf 3178833))) (node (node (node (lf 73735) (lf 1736709) (lf 73735) (lf 73735)) (lf 4228259887) (lf 5436448837) (lf 140203773485263)) (node (node (lf 117110136283283) (lf 15704662122) (lf 117110136283283) (lf 117110136283283)) (lf 135802102669463) (lf 778311) (lf 2089087)) (node (node (lf 14832378013) (lf 14228717640) (lf 14832378013) (lf 14832378013)) (lf 16980091067) (lf 14832771233) (lf 3195179)) (node (lf 1026919682631049348) (lf 1459221259950268420) (lf 1071986469458690250) (lf 3391845))) (node (node (node (lf 237573) (lf 1187847) (lf 237573) (lf 237573)) (lf 16040452263) (lf 15906611405) (lf 132507192074449)) (node (node (lf 100615985504407) (lf 125354526933016) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 122610379350219) (lf 3187075)) (node (node (lf 12819112095) (lf 15705260138) (lf 12819112095) (lf 12819112095)) (lf 34638576148511) (lf 195720318328900) (lf 3424567)) (node (lf 31338833174537) (lf 1630279) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1695889) (lf 1785991) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 13893198023) (lf 17114800375)) (node (node (lf 7969822186296669536392) (lf 16912449576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 121510733455565) (lf 3293453)) (node (node (lf 1319069) (lf 139654083887216) (lf 1319069) (lf 1319069)) (lf 17114325151) (lf 1062975421309026468) (lf 3195205)) (node (lf 129205167038635) (lf 1477224663142137864) (lf 139104396091621) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 10200743941) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 828761849185206420) (lf 16174948553) (lf 208915598770268)) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 17114587295) (lf 3178785)) (node (lf 55528357437477) (lf 104466222612640) (lf 1630363545496281162) (lf 3359063))) (node (node (node (lf 1122439) (lf 15301640197) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 7315497029) (lf 1080995317913600174)) (node (node (lf 117110136348821) (lf 16644186232) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651925158) (lf 188022797156374) (lf 210015244501054)) (node (node (lf 8117414157133615939732) (lf 131954818023496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 122060556402848) (lf 3178801)) (node (lf 3691323431) (lf 117111747289283) (lf 1071985919098699946) (lf 3539301))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 5436465223) (lf 132507057856689)) (node (node (lf 819742003734659206) (lf 138548666662936) (lf 819742003734659206) (lf 819742003734659206)) (lf 12416639157) (lf 122060556427466) (lf 3350935)) (node (node (lf 14966579355) (lf 17047437438) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 130307766132963) (lf 3359035)) (node (lf 10920724715757726105608) (lf 647239) (lf 110016824881924623630630956) (lf 3408241))) (node (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 16040714439) (lf 2039929)) (node (node (lf 32437673631771) (lf 109963242962996) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559987) (lf 139103053766813) (lf 3244303)) (node (lf 2886000675) (lf 140200551866543) (lf 24025874470) (lf 3375433)) (node (lf 129205167022243) (lf 128107668906181) (lf 139104396091565) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 12080021509) (lf 172037) (lf 172037)) (lf 15906250925) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 34638441930791) (lf 119311307415701) (lf 1711436585126035516)) (node (node (lf 6241361941) (lf 14228602938) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 14967087321) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 13356277955) (lf 131407546245291) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 16107044869) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 13758980293) (lf 1657386792662171728)) (node (node (lf 7822230220957683957892) (lf 17046839422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9076653868811560468630) (lf 136903762026697) (lf 140204310257855)) (node (node (lf 2080595991) (lf 1786068) (lf 2080595991) (lf 2080595991)) (lf 16980091061) (lf 15772459235) (lf 3375413)) (node (lf 100617059360931) (lf 125907840344261) (lf 62129722712141) (lf 3457383))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 11879702701) (lf 6375989323) (lf 1085498367919587504)) (node (node (lf 10330428896601853558792) (lf 12482723880) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622839) (lf 122060489179290) (lf 3514795)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 12819325111) (lf 125909316706469) (lf 3178813)) (node (lf 58827831894059) (lf 113263053914246) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (lf 33538930286629) (lf 62127843434569) (lf 25233924152)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 16980353229) (lf 3178773)) (node (lf 15235063971) (lf 12819341497) (lf 136905372803301) (lf 3490121)) (node (lf 1053944579064422562) (lf 8560226109437932765320) (lf 9298240007368016167084) (lf 3359103))))) (node (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 181424653697099) (lf 1957999)) (node (node (lf 1187977) (lf 10200743953) (lf 1187977) (lf 1187977)) (lf 1387141674136010772) (lf 14027448525) (lf 136904835801273)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 1826911) (lf 3375385)) (node (lf 15235113123) (lf 12819243169) (lf 136355549880548) (lf 3293515))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 5167996997) (lf 132507192090799)) (node (node (lf 117108257235091) (lf 15301640209) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036613654) (lf 118761551593620) (lf 139104060407996)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 14966988961) (lf 3506473)) (node (lf 810742502000967812) (lf 55530505183301) (lf 131407411962027) (lf 3318163))) (node (node (node (lf 237585) (lf 16912523388) (lf 237585) (lf 237585)) (lf 12819226795) (lf 15906513101) (lf 132507192107241)) (node (node (lf 3691241495) (lf 109961363914776) (lf 3691241495) (lf 3691241495)) (lf 31339772715033) (lf 16711884953) (lf 140203706269886)) (node (node (lf 6375858207) (lf 16913170556) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 1053967672365564066) (lf 3522869)) (node (lf 31338833174565) (lf 8412670170696942895236) (lf 68727060930661) (lf 3441003))) (node (node (node (lf 9961593105864873607174) (lf 1736711) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 14027448523) (lf 2023603)) (node (node (lf 119309428007061) (lf 15704342568) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 14832853197) (lf 3195149)) (node (node (lf 1319071) (lf 139653681234026) (lf 1319071) (lf 1319071)) (lf 12819292319) (lf 1062977070778040516) (lf 3350935)) (node (lf 129204361732267) (lf 12101424440460528091144) (lf 130307900350637) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 139269) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 129206509478091) (lf 7584211023)) (node (node (lf 10134659219) (lf 12080021521) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 16174948559) (lf 1121531562716496056)) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 17114587355) (lf 3162395)) (node (lf 55528088969251) (lf 12416589985) (lf 1117024664621449416) (lf 3211601))) (node (node (node (lf 188423) (lf 1736837) (lf 188423) (lf 188423)) (lf 7449485359) (lf 6241787981) (lf 140203773485231)) (node (node (lf 99516339658901) (lf 16107044881) (lf 99516339658901) (lf 99516339658901)) (lf 135802505322663) (lf 778263) (lf 69826438225983)) (node (node (lf 12684861589) (lf 14631370824) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 14564335777) (lf 3244331)) (node (lf 1368103) (lf 112713432342723) (lf 1071986469458690218) (lf 3424613))) (node (node (node (lf 9887797121271134814212) (lf 1105937) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040583343) (lf 8707854109071898132676) (lf 132507192074417)) (node (node (lf 6715326495144419672198) (lf 128653061865496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119913) (lf 122610379350171) (lf 3195139)) (node (node (lf 14966595743) (lf 16107913328) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 195720318328868) (lf 3473719)) (node (lf 31339370061861) (lf 5302198343) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 14966972619) (lf 16712130743)) (node (node (lf 7969822190145161576584) (lf 17046683688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881812010) (lf 139103053766869) (lf 3326221)) (node (node (lf 1319065) (lf 138555109113976) (lf 1319065) (lf 1319065)) (lf 105015911309487) (lf 1062977070777794724) (lf 3227973)) (node (lf 102816082649251) (lf 128106595147973) (lf 132507057823949) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 120410416439491) (lf 8523735147)) (node (node (lf 12013723795) (lf 12482723857) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 8855378520966094717072) (lf 208915598770236)) (node (node (lf 4093911069) (lf 138550679928886) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 140202699612367) (lf 3211553)) (node (lf 55528894308389) (lf 104466222547104) (lf 1630363545496281130) (lf 3408215))) (node (node (node (lf 1237127) (lf 15301910628) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 7315628109) (lf 1144046262788145326)) (node (node (lf 6641530511650192507012) (lf 16912449553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651925142) (lf 14564368585) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 122060556337312) (lf 3211569)) (node (lf 3691307043) (lf 125907840311491) (lf 1941613) (lf 3359079))) (node (node (node (lf 1679517) (lf 327687) (lf 1679517) (lf 1679517)) (lf 11215841098488869093392) (lf 6376005711) (lf 132507057660081)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 122060556427418) (lf 3416479)) (node (node (lf 12819095703) (lf 128658162139236) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 128108474425541) (lf 3391803)) (node (lf 10920724719606218145800) (lf 113812943986883) (lf 110016382146554406048989228) (lf 3441009))) (node (node (node (lf 1695903) (lf 16107044871) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 16040845519) (lf 3080313)) (node (node (lf 155033153011739) (lf 14228553780) (lf 155033153011739) (lf 155033153011739)) (lf 105016045559979) (lf 14832804045) (lf 3260687)) (node (lf 11208532131) (lf 140200551866527) (lf 24025546790) (lf 3408201)) (node (lf 837765199746654370) (lf 128106595131529) (lf 139104127590605) (lf 3441021)))) (node (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (lf 12684992677) (lf 981897982156300482) (lf 8523735119)) (node (node (lf 29139004497941) (lf 1736721) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103861798) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 6241624093) (lf 14631256122) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 14967087313) (lf 3227943)) (node (lf 99517413499043) (lf 13624713411) (lf 130307900334283) (lf 3195229))) (node (node (node (lf 79790579942186610048679940) (lf 16107217008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 14832738507) (lf 1657386792662171696)) (node (node (lf 7822230220957885309060) (lf 10200875032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 4228112411) (lf 15302557796) (lf 4228112411) (lf 4228112411)) (lf 16980091053) (lf 15369789635) (lf 3391797)) (node (lf 95668720124038) (lf 125908377215173) (lf 68726792478821) (lf 3506535))) (node (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 7449731147) (lf 1085498367919390896)) (node (node (lf 10330428900450345598984) (lf 13422362664) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614297241) (lf 1810525) (lf 3547567)) (node (node (lf 1297054836638056464) (lf 139653278580836) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819325103) (lf 130307766132933) (lf 3277117)) (node (lf 10994520702001000833058) (lf 1646665) (lf 132507057873101) (lf 3375481))) (node (node (node (lf 139273) (lf 16912449543) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 62127843418185) (lf 25233924152)) (node (node (lf 120407060603027) (lf 131953475846196) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 16980353181) (lf 3227925)) (node (lf 11476983971) (lf 12819341489) (lf 132506789388489) (lf 3539273)) (node (lf 3288703019) (lf 8560262138234951729288) (lf 8855504637150434525356) (lf 3383707))))) (node (node (node (node (node (lf 1597573) (lf 57349) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 181426532761675) (lf 7584211051)) (node (node (lf 1319057) (lf 10201735192) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 132505178595533) (lf 136905708339416)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 8523604047) (lf 3408153)) (node (lf 8338730055520019054755) (lf 12685090993) (lf 131957033566408) (lf 3342667))) (node (node (node (lf 1613957) (lf 13422362629) (lf 1613957) (lf 1613957)) (lf 3288719403) (lf 6241755211) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 15302008932) (lf 99516339626131) (lf 99516339626131)) (lf 135802505339063) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 10805813397) (lf 138550948364346) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 14832836817) (lf 3522857)) (node (lf 1026915284114751620) (lf 1459208065542299652) (lf 131407411765419) (lf 3514795))) (node (node (node (lf 368657) (lf 17046683653) (lf 368657) (lf 368657)) (lf 16040452267) (lf 14832738501) (lf 132507192107217)) (node (node (lf 10256632915856673923078) (lf 14228324376) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 66524279136297) (lf 136903761928345) (lf 1148553160883421374)) (node (node (lf 10805829787) (lf 17047388286) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 1876069) (lf 3359031)) (node (lf 22542605918217) (lf 8412670172895966150788) (lf 62129722662989) (lf 3457387))) (node (node (node (lf 1302673) (lf 1736839) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 14966989007) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 16107044904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628740248) (lf 16980353243) (lf 3244301)) (node (node (lf 10805813401) (lf 136355548954736) (lf 10805813401) (lf 10805813401)) (lf 17114325175) (lf 1062977070778040484) (lf 3547567)) (node (lf 102815948431523) (lf 1477220814650114056) (lf 139104127639757) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 1187845) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 120410282221763) (lf 7584210991)) (node (node (lf 10403094675) (lf 12080783412) (lf 10403094675) (lf 10403094675)) (lf 846777897163571364) (lf 14027432137) (lf 136904768684216)) (node (node (lf 1946378261) (lf 128655075131446) (lf 1946378261) (lf 1946378261)) (lf 855786745484361882) (lf 14967070879) (lf 3195163)) (node (lf 55528894275619) (lf 855787295642878112) (lf 1925227) (lf 3293521))) (node (node (node (lf 319495) (lf 1785861) (lf 319495) (lf 319495)) (lf 3154468903) (lf 7315529805) (lf 1144046262788374734)) (node (node (lf 117108525703317) (lf 16107315312) (lf 117108525703317) (lf 117108525703317)) (lf 135802505322647) (lf 581655) (lf 210015244632158)) (node (node (lf 14832345237) (lf 125357748158536) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 122060556402896) (lf 3309867)) (node (lf 2751782947) (lf 117111478853827) (lf 1071986469458493610) (lf 3457381))) (node (node (node (lf 1417361) (lf 1187975) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 1695823) (lf 132507191877809)) (node (node (lf 711652314142883974) (lf 131951596797976) (lf 711652314142883974) (lf 711652314142883974)) (lf 66524279119897) (lf 121510733373595) (lf 3219847)) (node (node (lf 10671579287) (lf 16644784248) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 195719848296484) (lf 3506487)) (node (lf 10920724719606218145828) (lf 5302198343) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 16040714443) (lf 17114783927)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371881811994) (lf 121510733455517) (lf 3162383)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 7449665575) (lf 3293509)) (node (lf 129204361715875) (lf 128107668906183) (lf 132507057823917) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 327685) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 129206509461699) (lf 7449960527)) (node (node (lf 12013756563) (lf 12483436602) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 121510599237829) (lf 208915598639164)) (node (node (lf 6241394717) (lf 139650191573046) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 140202699612319) (lf 3277089)) (node (lf 55528894341157) (lf 104465954111648) (lf 1630363545428901930) (lf 3424599))) (node (node (node (lf 1368199) (lf 15704342533) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 100344827939109294114947140) (lf 1144045712696787118)) (node (node (lf 7822122132367603810436) (lf 16912621692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076626847213796245654) (lf 16711885013) (lf 140204310388959)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 12685058221) (lf 122060287901856) (lf 3309873)) (node (lf 3691372583) (lf 125908377182403) (lf 62129722712165) (lf 3408231))) (node (node (node (lf 1679533) (lf 1105960) (lf 1679533) (lf 1679533)) (lf 11216124826914795126800) (lf 7449747535) (lf 132506789224625)) (node (node (lf 13745439023113) (lf 12080021544) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297269) (lf 999920078253801626) (lf 3449251)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 11732412989545260630046) (lf 128108474425509) (lf 3440955)) (node (lf 10920724719606218129416) (lf 109964519030918) (lf 110016824881924623630434348) (lf 3457393))) (node (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (lf 6863008549520194945170) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 102815008792731) (lf 14631206964) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 16980353237) (lf 3293455)) (node (lf 11476967587) (lf 140200551833775) (lf 196819963920422) (lf 3424585)) (node (lf 1053937981860438178) (lf 128107668971721) (lf 139104127590573) (lf 3473789)))) (node (node (node (node (lf 565253) (lf 12214255621) (lf 565253) (lf 565253)) (lf 15906218149) (lf 1053955576194228418) (lf 8523735087)) (node (node (lf 1243008891927830532) (lf 1736849) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 1396149973103861782) (lf 120960776315076) (lf 16980476124)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 14967087265) (lf 3375401)) (node (lf 125905692565667) (lf 15235326147) (lf 130307900334251) (lf 3244381))) (node (node (node (lf 79791760533807327459983364) (lf 16643981317) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 15906480331) (lf 13577312605488510795824)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 136903762026649) (lf 140204243271902)) (node (node (lf 6375596059) (lf 15705210986) (lf 6375596059) (lf 6375596059)) (lf 16980091037) (lf 15369789603) (lf 3424565)) (node (lf 100066766635142) (lf 125908377247941) (lf 59930565189677) (lf 3539303))) (node (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 16174686383) (lf 6375989319) (lf 1085498367650955440)) (node (node (lf 10330428900450345582600) (lf 1736744) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416622745) (lf 191321264979996) (lf 3383707)) (node (node (lf 10805829789) (lf 131957099724906) (lf 10805829789) (lf 10805829789)) (lf 12819325087) (lf 130307766132901) (lf 3309885)) (node (lf 10994736874783114616866) (lf 44535120453701) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 270353) (lf 16912539772) (lf 270353) (lf 270353)) (lf 1387141674337476644) (lf 12396576851988690042896) (lf 136905775456473)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 139103053717709) (lf 3277077)) (node (lf 12013854883) (lf 12819341473) (lf 136904835899593) (lf 3162443)) (node (lf 3020251173) (lf 8560262142083443769480) (lf 9298240007368015970476) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c1b589ca95c3112c02c84fd0c012b7e22383c095bb111c1e34ad995aa17d42fb8ad895b72b542f985f115b3268c02c8ad7867e1a8a56ac69f0d420cf44d14ad385962b4601d80de934713cc4d14acf86ce1b0a516c4c30a6d1cf6516873c959b26f433a4acb85862892564c6d5158f1f7c33a4ac594e219d23bcc7d90ef12b0e1de84a89583087402c4abd85c61a2a406c2e30d111c9641f8725101927ee4fd85708e4b0af455e866d103e1c9440d82bf102d1c960258813098a1c9255fc7a90c161b7c3fd86b4957b012c40984c5057a1a2a55dc693153b284c3f7480d901a20fa4f1c6df0f6a15d2406c9e31036007400d8a9d0cda203254ec04b1026278c40d8a9d13bd272631089c8953b007400d82dd101b207c40b82830e7a1b54390880c94771b5439e89e8945b1fcc3904a238ffa1ea2406c01d003220323cbc7e30f2d278e025881305c6278c54187258e4a20aa4f1c04b098a204a3c9c7fd0f2520360d981d28e4b199440780170162278c148821d05251c8e4f287a880971c9441f804b05a2205a025c725107e012c512881a8e2701941ab86d98dea1f3c3b1404b8e4a030c0608a23103e19bc423883f017e006c00c86790fce1b6c38580df0cf21f9436c8723009620340ae87130d961bbc5168347153a205a51cc4790a69288e061881f0e4a20fc06080bf1472211c33c83671476206c00e801b144528e600e801b003219e43ef87e70daa1b6c39e870b01be28e4141881a9473012c406815d0e261b2c3778a3895730f442b84ab78a7619a2542c455150928e61328a2d068e0aec0d68a38956b099c192828e8df3019436986f88e4b030c40f8725057a2ad425b882a956b19b43454ab3862e0bba533caa70d5d209e3da87fd0ee51c96061881f0e4a206c16d866d003a006c141873d0daa1dd453347258186207c05f8ab105b619b400c80d5003a28ec4f5826506c606b440b81d30e4a1b6c3bd88269563280c40f4aaf8cce16b2556caa310652aae28286b2955317b402c472786761a8a36ec6dd0e4d2a9e50987a8954b1874357471f8e8e1b7c38f81d29547007c00e854e953b007400c826505a62a741584aa1877a159254fc5ed0cc12a760d681d294f717c453d4a9b8cde0d9c51d4a9992f21cfa4fdc9fb0f792a5e3058570952b0f442ba48279012007c00c8017037a003c0ba828f05260ce441380b69527182c2b94a5986b62962548c26d06e20c22501c66d14052a3e358898f931e1fea546ca810e0d2a2e124807895130b5c3454a878e161b6c3f38678950b115c357475b8eb60c8a541c2e10d152a063f9873c94ff289c3574a7d8fe61eaa53dc5f300b129e63f38a778f4e1c2a4f9c9f30d6129d62c0868694e70ee424f4a718dae1f82386c7eb0e1929be30586b094db1b5c3f0867694d70c443514a6984ce0c22387c7ed0e1d299e00f80190d1620ac413c4bb104d29962e2854c94c71b7c3fd8a618c161aba52fca150d65297630886ae94b71b7c3fd86b294b309b415a4a578ff61b7c3e8863c94ab189c246865c94a71f944da857294a30efc02c4a4f8db21c8a526c41909b5292e1d9849e949317dc02c4a4789fe1a7a522c67b0d2e290e3ef8a418fe61fc251fc9910e7528f61b089849477099416982b49473205c00e801913ff27fc0e94a0d941a1c8a516c80d100e19e43ee86df0ff61acc3588463145928de4f7827e946b1b7c3fd86b09467106c26d4a3189fa0162517c4e309a928b630f80648e8b1b743a24a2b8fbe19e2514c33d00b1289e50a8678944b007400d867b14471f7c3f9873d050528865098772943f1ebc3a04a1d8c3a1ac250dc60b143319f450bc6b1142b1f74509c7fd0ff528464f287dc941f1f843f187d4941b1f643f2471d8fb61c72505c2db0d11282617687538dbe1d4a503c7dd0cf5281600e801b0505280e16d868a93ff1c8c36c89fe940315f41de840093ff1f9433d49fd8fce27ee1f389f98db61dea4fbc5e10d4127d625d868693e71f8c40049f185c21a22413c82707a20f9a4f6c2d313d927be33d89bb93761cf24f6c33b073127ae132866d05ae0ada4f4c31704fd279e15f81b3050615d439d89e58ffa1ed24f1c665094612941488131088e01624f0c66b13bf131434549dd8156128a4edc3bf09360a5419c89d9866e01624e1c43d1385275e11381dc93ab15a42b384490bde01624e5c4731395274e0f985b293a316dc2ca49cf8b7a164a4e6c7ef0f831ff43e049cb849a01e24e4c66b0d7d271e21f821500b1271621f84d8938710fc34f49c185f613524dfc6270d7d26f63d589bb8fe61f7a4dcc0c5130126de3a689b58fb21eea4d9c27f136306242b549af8612056426a49ad820e13523d7c6d90f5d26ae061829e935306cc14e49a78612199436049a5834a15aa4d1c4f100b1268619a85e6933f16b42d98221087e01624cec249030d1bc637886e5809a1b3e36786e49337181c2b949998d9200024cbc541083616c24cac001009a1b243f586e2932719ec14e87dd13231ff43a3498b93161bba4c7c6df131b1f7433a498b8fd61e2a2f3c5e90bce01624c4c419130f1454269498584ce0c941844983869a1ac21eac3d5082a0e824c0c1b5036e25fe00080650d9a1fb4378497d8de201924bdc69312f31b5c3fa4977873e0e742d54975816212924b9c023011e0484084806700b1) (ReplayFast.packedGroup 6 0x1dbe3d2876e9797137426946cf84aa01343678734955f2abc183476d8fb61db23b5c7ed0ed52f2619586a0978f023c09080ba82ff05fc0be83068fe31fcc3f88694978b084418346d9836a15ca1acc60d0c1e019436c83589317262c0324bc383e60c1a5e0c5050d5d2efe1338306977b0c441c847d186221a523dac7d10f692eee249865e977318f45dbc69514821f4a554c3bb0ac9267e18783070246267a2fdc5ef155117e62fc80570bf51ee63f187b90ae52ed61a682ee976713b435182b989aa134c110812313860162158c2b90cca0ac2596c3d10cea2cb42594bb186aa142435947fd8ffa260a4f9c9f30f7128c627d8a30975f16e431d4bad8cee2846508857497570a4c147812d016d2ea61b280cb05692e9e013856893f700ec4fd4b8f83662e3c2b84a8b806e2a2a5d2c62906e61b025d1c57b0ad92e8619586a2973f06545cc8b4a973b21ec03c4b9b82461362377c7eb0ddd2e6650f827e972f0e7420f47238ae21c8c2a54b95804604b453d4b938046009c2534b9186e20aea5c7c9b705392e3633586869717228c271889e97131a141cc47bb89620fa23d6c7e30f591c263f187088ef71eec401474f8e9e1dea54bc5c5152d1dde3f18776970f185459d47518ece1d425c2c5a9061d2e0e04b8108970309b43344b7f8c0a16b23ccc9b50f312df650a86ae952f1a4c3fa87e30f722a5a5bdc6050d612de61338ab696ef022c04385368faf1f643eb4b7584d619a25b9c57d15412dbe2db854c96d715f433046f38de601923d3c2c9059e224c3d3888e8f771f643dd8570968f09943344acf8c2a2d1a4e6c66f159d225e2dc8692909f00440838ac88fc327342ca4747875e160a36fc5c50a951b5e05f84b28dab2dac36a88b30dae224c3358b6d116e227c26e87e1068e0d8444b86df16e21a5c447831105c22dd236fc7ef0dbe1d1c4278af9896e1a2a427c2bd05ca213c14f47e196d61b5445986d7112602240438397072a0af4172888b110e030c3f087ef0dbe1d1c58547e186222db445b84dd0d2d1b5e044808706ce0b6c1cb46d596da22dc5b584dd0daa19d43f086d70fea2be45b7889295f32db445b8b73110e19d43ee86df0e8e1f8436b87f509ba022404382c901861a5c57c829e96df0224043836705a62dba5bac089010e0e625b9c6d5113e021c04280b105be146c07746d5911e2dac26e8b6d116e19d43ef86d50fe22dc444b83610112021c599839496e30c5c34b4b6f96660e3a5b6c4f7113d2dae44f806b00ce138c28c497b8cee17144bd4b69862229125b3cb370aed2d964f287ee8ffb18ec3fdc7fb0fa31ff43e84b63816203ba5b0ca9d0d2d2d7e54e86ae96bb25ec33b4b5b94c61fba5acc50516af182c5a34b558c0e15c24e9c54313a52d4e136830696a30d1c3604b4d81362d325a7c0ab05292d361d184a4969706542a64a2394461d1a5a4c5a5061d2d1e4c786ae968b263c5934b438c0a1aba5a0c7b90dae20043574b3f8c6a16aa59ec5b50a952cee0d9857296730a74400874b8fc61d2a59bc801166b1f8c3dc49ed85b203b23d3c089010e27b23a7c7a70e9d2cce1888696966306542a74b2f85a219ea544c66d15112cb63c987dc9657143429a4b2982f619a251fca3f053d2c9e30486ae8db716dc36d4b258c0a2ae2591cacd0a992c8633e89bd0a992c6e27386a28db7182436d86ae962719e43ee86df0ff62c3e30a86ae9593107c26d49798a8a19a236dc7fb0dbe1ea42a641138c2a15c2028c70b1619013e36d88b3009e0b844458195111d013e4458195111e151c044808700a2013c1cc8397067622dc3008112909f030c44341139116044c36a87d30f6e22ac045808900d601a442788af0cba181431b857306ce06cc449484f8b7a222c30385730f57070c31e470b92f21eb237dc2d704ca0a3a36dcac902251b2e30a85728d930b4c1cc411391561eac3f8888b032a223c44f884f02260c44146833b116e16f42a58b1b0d31044e445884f032a223c08982df110d044e58288b31116213c15e867b0fce1b6c38587dd0dbe1d1c44f8195111e06340c4884b101e2c4c14a82651126030c1508001161e071c36480dd0d96044c37d4b13960a22cc445884f057a19ec3f386db0e16227c0ca888f01362c3c0618b12963f0e942a54b0f857a036c01d84b51135213e44f8b051166222c0ca888f0312213c44382d10cf61f743f386df0db61d1c3858b0f051e0a5c132809b1126030c15081c701b52c7619d888e961f0c444458195111e1fc419d8b0e909f021c0428067109e02c414980e704d609940694b0f961e22aa58dc4dd16330e8c2534b178b6a1a9a58ac1b30ae92c4e169889296230374382c7470ffa1c12587c8b7161b16f434a4b0b83660a82584c66b0cd11cc62db854a8d9b1fb436646f18de20192369c731080a1b4c3c346fb8df60282583c0c305412c1625b889e96071f7436f87b515712c0604e828095ff19bc1b386c08dc71b8c0264afd8a0a1ad2521ca430cf125ee4bd87e095f70b3c33c49998d96266257cc34706220e5257bc5bd0d252bd63498af395921fc23bfc7eb0efd2bc61ce843b078d291e5778a290be2291a577c6a30d42140453d4a9f89222a7a514c33f14512bb622284410ac92ba65748aeb89f617d434f4ae994922b92573c16b09fa14ca572c69f0d4213f45144ae38d7e)) (q (ReplayFast.packedGroup 6 0xda214c5950852165a649c70f0e52077c07a82f0992314ec2f2856a991b00ec1f54bb3832a28da572c1950aa1270e15c833f1452270c22484d9191a129a15cc6a305721a7a278cc4709e213cc5724b9b89da1a8c34f822117262ecc5cd85e10bea0164091812d09b2129c647c46d172d2e6e27686a30d3e08845c98bb3173604b402c89c309b232360478c14973708842768b930946129c25d8449078601641ce8b9a900b1ac4376880499170b3463b4c898c16260a643c6150d6132160ca8b4b154a153c4be84330dc9175e2eb804d0f99320e27f894a942b19dc50a8c0c990306545a6ca7d1502153c5a6828298ff026c2524c7d836206bc4bf4c7b8312159a63cc5690aca087c0d24c778626064413f4c758efe1b8a639c93f164e2502638c65908f20f82637c91518db30341a682bf18d706cc59c4c698af6159a633c34d13513196172868e941719b45054c63869a0a7a630c3bd1271317e629894e98bb0edc1d04c5b8c2a255262cc31518af0d441a786f098ab199c15a4c53859a19da628c841116613fc4b042dd8cda0b72627c66d097e0b7616e868a989702fc15a4501897e312a27fcc470a0213fc572c5e715c93136451800d0012002c3b24c4b85ca1a2a624c66b0d85311e34f86a3067e179a622c26f0379310e0008782988320045388c3f8cee30f661e82c7059a23ba61ec8d70586236261dc1e50b5d11c6233847107fd30e60f9899e986f02cc61ac339052130ce06184b2986330c446c82d1118130c616482c7117930be24e839d09b130b648785bd121930ae168803b03ad30a62fd8059077e15aa613c2470496061a612c1f317c216b2611cbe10b55308603b846d0b6620940fa4c1f88e20f6a609cc13183b25942de895c983730344888b27121d30664b2896b182f181c2c94c1582a60422609c54b12b930462de854a981f152c3c4497392e6257c2de8956974f00945d34c0d869a1aca605c8ed162a245a604c0730c69301e2a18c0584d219a2601c5410cd130061dc83f8810b021402149738b7217144aa4883908222cc02c487f8a760edc20d84a70b56209426c85e312e521ee474892511fe219c4ac48779192030c4854873894a04bc24f486f841e16b2435c39d07662182429c00f04d6214a433c3170b8a215c54c869490c7015408444af836615d425782a090c316ac412860290bb16b442cc56b103b05dc40e4857832a27a2429c0ab109b0a4c148821d034d212620d841309960f0c24f484588360e82346c4bb0afe1a32412c5ab042a16ca40ec211034920260c9854c802b20f400a47f3905a21323f6c82110111fae42287f28fb721043f647d990921faa3e7c8390fb51e9641487d88f3b20743e7478f902a1e923c4c8350f391e1640c878e8f0320943c4476590621e1203cc8110f0100ce01080328053202c0144017802e1d92021c021008501060108040807f01f401f403d80fa00f201fc02b007d00f6015803c801b003403c400b801601e2004c00900f1005643b8014909b219c00a480990ba00523f9c87f00291fb643d80148fd7220c00a47db90e600523ecc86300291f3e42c80148f4b214c00a479d90de00523c7c85700291e2643080148f0b21ac00a4781909a0052037c06f002901b60368014807300e400a4037806e0052019c033002900a601480148ecb202400a407180e2005201ac035002901363b2804c8e731d9439c40658f4a01923b3c7a50f1d1d663d287848dd31f3c37446d18f9e1b42000c7db00011c663ed87188e031f6c38046fd8fb61bf23aac7ed0f391cae3f687808e531fb439546f78fd61ca237ac7f30ea91bb63b38758886f1f643c4843680cb1bdc03246e98dea0192026c6ed00991b9e373804c8da31ba402640018da200024edc02713b50d663058358937300b44dc4981805e2602571c03915c52f9e29d8be697ff181c55c4ba985b22ea212bc08104ad0966040825882bb01fc0ae409f8036027a050c01b014109560408254833300740cc419b803a066a063c02d018d06e601781b8874f007c1d343ab803e0eaa1d4c01f075111fe041847e807f006401f403d803200f2240c08309012b7e1708ab495bb009c56f49d7804e2b721edc03907b50f5e01c83d687b300e41ec43c5804e0f12021c033008512560458494816b008c05a40b9804602e205bc023016d02ee01180ba84c702241314041806601020fec1fd13ad272e01c89ca819b00d406640cf806a033a068c03501a1070601b81c081a700d406943c1804e0f0205ec023017906ae01281aa837f00dc0df41bd806e06f21e3c027078d0f0e01383c28793009c1e441a7804a069a0d4c0250351069601281a4978f008c5e34b9788762e5a578c02715e12ff620c84d297f710642d84bf9868e2a3a5fbc32b16352fd629a852f02da13223fdc7fb0d612fce32d84690cc12fc610d839897df106423b47f1858226aa3e3c7d90f8d1f8e3f886788e7f1f8c39f47c38fe61f0a5f6c11f07252fae33586c097d3078c1274be78bc616ac21d85648fe31fc43ef4be582a60c225f1c4910a692f862ee85df00b12f7e2f386a097bb046c34b46ef8dde01925edc60b0c812f661d583ea847308e411b829c97af027418f828097ab046c14046eb809a1e943754bd38b721a525e8c52d0cc12ede5db863a979f2a7444b4bcd82d60e52366c6cd0001) (q (ReplayFast.packedGroup 6 0x1b544458a0314d6065464c833d14c220043d6854d0b6e2c5e636890e94d731b4486488b89821b542bf86870cc62e9c57484fd15ad171e2e388199032222c47582e911c2270c46f433d988e13f419e46db8e622a9c59345c794d602146a185c71a2e25b22e3c2e90db6171c6a24a4985d61ac2414c0831a39205604d84b90945202e1a786138c261ac22fac5f51491171e16686770fbe2a046458a050fba284c3f28a4f0fae1414174850716ee202c6418b17102a20a430486b10b7631444e185c698a30b344a4886918b22eca58bc2cd0cee1f7c53e8023106a20c458b882c9053202c2828b7705d220a46284c83993e06544524c518a0e182c2e3c2cd0cee1f7450986b1068e260c3f28a4f0fbe2a0453e893d12122ecc2e38311118e2b9e0b682d9072520a64e18c82902b0ba449689c31255202e2828b77059a19dc3ef8a81140a1f9c53b87dd14261f943bc87d70a8e2b9c41c860918a2139c4058ad90d3e20a42da863b0f7611e440a816d0a69314616686770fba284c282854715ce1f7c5408a050fce29dc3f287790fae24b443487bb119224ec0b684b909ee14ca5bbc0870116228c2738534907300944a5883915b127de09385388db7351c4fb8959032a1b6c6a38c51128527de459884115b2253a012c9f70a76178401280270ad51b5636a8b769a0f008c013882d09ee12a236ac08701161b5429c4a6b85d2341c6a18a6b1a8a25b2535c2cd0cee1f7c3f287dd142629ac69c433d988e2f7c19e8a3099eb13dc3514a6b8a0a29aa64dc6090d612b9e64d88a0807f1bbc370803e94d70b3433b87df15020ba45738cf5127624f42738a6b176535362158c5699eb12d427b8cf50a5e20c4451848f14521a8a573cae7113e352e4168ad912752b9e25a8cf515ce20c44518ae89a4f075c0e9822904ad341e6a18d4b1a4e341a6a5cd471a930ba46a2cd451285351e1668d2893ef27dc19fc33f15d1351645988411386253a2e3c2cb1602281463b8195193e21942e38c569a8720f44b44d3f859a28aa69dc165072920f6174883d115e25044e1894c9a2f341c49b87df0fca1f7454087d70ef2284c68b8d3f059a25a469d8a1a9a8312e427184d30a62106420984949a772544469816d0a0a2a041a3834d0d5a24544a282d90972138c0778531013611e469d82809a7f0b3463b8843116a21f401d8b011a2a34fc50d4d15950a117c1f447bb960200ec63b85090a0e34fc35886130dd225f438b8d1502ba11f43dd80dc9a7f1ab462b847d0c7610cc6464d179a0e1f745098d1699eb12d467a4d399a7229ba69ec17303bd34e63eb8d39069a245446982d9098605b43568347059a14144a8894509c634cc298895b08f22ecc69dc641062209441c74d399502322c53e82cd108622d443e8b010a0e315c2e3895b12a234de4a28d35896a34ce2718cb88b8f06542e3854c9a630c64697c5cd0d291eae54985c50f561532116c22d046e0752696c257040e0c6434a4d2b835e15ca694c6791a4f298c3ee4d25873a348e21d83c2963326ec6294b1789da2c6458b4a8d8dd61cbc18b8a8c9a4310ec26c4d1b8ace15ac2bf83c095332a645b84a8d93d22a3468d477b8c3a0f3c3bd8aa484a7094c2e6863c9a3f006c00e82849a3b02043204d1b85e2062c0ef4d199912245268bca6112d134561658b0118ee1b92689cc1509b1344625d8cb89a1f33ec26a4cfd99fa134a686c5d90ac9342e3668ce89a1320742d84d0798a625b2598c49f19720e8c59889588b7711f42dd863a9a0b09bc681c5430cd12c5e1668bb315ca0c4458b4d018c2a258a67fc03b07cd33f60a984d899cf00ec6734cfb8242023c05a4cf98242129a67bc1b303a933d62768b93093e128c26a84d3013604840478109073a10ec140807500ce0c4420f85e70d4d33c66748cf1085a1b92679c31517a933c63568ce90c7610d43724cef92fa1ca40ef4b01862a2c02676c2f103b216b2658c2cd196133ae18c869504020bb2674c351069e25f2673ca8508c20fa2672c0a90265338e25e8cb899c30d344c9c1b31325223e4478009001a002c3ce4193832617442a64cdf953a1aca09dc13b01e933765218b7099b70f441f44cd9846a08ac0ea4a8d827a32ca504c31716e21a5421a8a090f42044408d82ef05021cfc3ab473d862e2dc434a84350e7a1e8408b811b17ae2a3406f47a189be1b443d0473d832231dc103873d03ad335e08d8cd593de0a02669c43509be1e8c658804c99a3002c3c24ccf80161f6a51fc725140a28fc40f40c7818e12ca666c5d10b9a24f44a08ccb8af6282a664c53b0ad5331e04d84a2998b18544b0487f928622cc4208959197e14ec43f80af014a127c2d687db077e07a402c404b8036006402580da998705cc1784cc190ca216c6278850997f128c4a14cbd80fa020c33c87df0fca2a043bc82810136129c1d183bd07d70fac44c4cbb8e8629dc06d4cb9877a127a65bc18b132932d61db849e996731dc368871101e932c64f78c8a941331dc1008a090e7532be50188c0938713b434f89c30d4532b630588fc8bef1a8c35085f7134532ae29d85669953182c653c1b3194b2ce43584ca384de09c43ec4ca1931e1aca64fc07d0102075a64ec22d046e073a405c80b10962b644364c9b902201ec56c88a489e713cc56b4c9998da208264bc54303d216b264ac00d0012) (ReplayFast.packedGroup 6 0x28243fa87ef0e7e1d2c3a98a1313d231dc17682ef10161ac40c5813f0c12077c3978065005a0a7c64c4709943a2a74504447b821e018423d84c5096e130462c8673003215e644e88c710ca24ac01d873d0fea1fdc3f787090e7e1ddc3eb8a130f7511ee087806108f60d3416586ad0a0a0c5c65782330e4a1fd43fb873f0fae15e456a84e301360a140e6864108f214ba392c50516e21374410447b80c20d340878317046611ec3fa873f0502026c56a857888fb11f421b45799406242a23dc34d197e326455886ad069e0c5c5b886951a62172c2dc87a119e604443a0873b136a1d4c178850719d21ca40ef8173095615e2119ca031211043e030810f128208cc16582bf119e313c4884233915a20ec43a831708f61fd43f7873f0ea6284c4f482ed05de1ac450e818b027e08cc4bf447b915a20ec504410f98a22eba030c317021e131425b84c11282227423d86b310021ffc39f8a410dea2dc434a8d3105da0bbc2e585b918b2018223dcc59113a2d6c18b86950b9634c45b8886714c611ea00cc01b00321c945028cbb102511ee4638865105624ac3738c5700761db4308847b0d5e28845ec410f862e21fc08786b310021ffc39f8a410dea347c5b886951a620bbc2e581110f4231b465f4061862e27a40c581111a3e0182087c87f16b60d3418b86950b72172c6988b71021e0d3c1a88cbf156232643d0811b0222182c35788010ffe1cfc59a86f5050a34ac1788cef039a071430886af1002200c59a87d70c82114c2bb410f869e0d341a88317193232fc54687f50fde1cfc3a98a1313d20a0463b86af164e062c308897d0e52077c178810f192532fe5018890951b0c5c34a85b90b962dc4698834d156232641a78a6318ae184435788010ffe1cfc37a8a8c9933280c42d4a6399e6298c39d487f862e21d441d88ad175e1acc40087ff14821bd45b8869519d60bbc64c82bf10fd326608884350dce1cfc4f4818b00012ebe1a6887f9406244243dc02510fe347469c887b1a2e34e465f88b110f20c5c5d787f50fde1cfc3a98a1313d20bbc4058a1d031604fc64c4baf9a722ebc65fcd17197e1fd439f89e90316141c66e4cbf916220fc4a184b5097224d4468803b0e7921ee43d8d1d1a72141418b894f197e1fbc3a982ef01e228bc4a14cbf929e0c5c5b8869509ba17142dc8959197e25825d7c8b1107e282243dc87b1a3a34e416588d11a861fdc3eb816d0d5a14144a7894309c614c423c8baf12b2171431d4baf997e2ebc4b04d43862e2dc434a85c50b7225844a78d4512b121ee68e8d39062e0ba443d8d430e8a1fe45b886950b72253c4b08d4589ba141465fc943197e13546998cfb02da35026a1cd39062e0a0404d894f15aa250a69cc317059a19dc3ef87e50fba290454086f50fae284c5b886951a62202c2e585b914de33cc18b8d1f0d5a20a45464d1d92ce20ec4568c6f98a62c663ef8a4116e20c5c34a8a81059a29866798cd290ff009418b887f18de351c53086b310021ffc39f8a7114821bd45b886951a620bb417785cb0b72345c58c4a619a8e298468bc2cb19db2344639c4b9128529866a38c7313d2062c53084b5097224d4468803b19ba184423d83cd0d5e28841f44cdd869e0d44659c8b110f232663798879107e0002637c31712ce21d441d88ad059a2ecc6298cb10fbe1f745208a8114262dc434a86b30d5e33cc21a8c570dd6186c3e585d49633044418b8d1f13d219dc0c588b100c31b8c37b81df00c232ca43fc02510fe2c62441ca410dea2dc434a8d3105de172c08887a090ff31bc16682cb11a20c5c17488830e761d1450987f90d5e2c9c5b886950c0a258426e85b50b8a21fc4a7488398de0b344a18c6f059a0c5c174894f059a0b2c4688ad509c6026c05780a5093e0a140c4819512b234cc1db83bf0fb6220c29f8c990ffe290434a85b50b16159a64cc9590d5e2c9c30289610bca21fa637cc7318de2986530880114e219dc4a146ed8dda1fe2639c31705d21cec3a2875314261fe43f486b30d5e2c9c5b886951a6219dc302861112c216d42e5883f10f222c443d853b18ae04446764c6f862e0a0404d8ad514c22004635ca7116ef19dc4a74b1992ce250458c82cd062e0a0404d8ad51299206625484dd19b900960128818962f12dc46f482182da14ca2e3c4f7094500962e38821004920f623284949043208441e896894d70fb41cd83c2907b29ac41e4ad589c6128a41eca03122a0d3415f8ca8904320f456a8821096e13142828b77162e316616588c6962f316463587410f5e2c5a635cc6b10021eb458b4c6b8c121ac449e819516de09fc3d482eb0f82274262cc93f105a0cf256ac821096e14145bb8d4a9043280c41082bf140620841a68c6b14063224410c505104120c64188b1b129520c619e86a309ce20c2410c6d51042242c2738ad50d4614bc2228a2898a312dc4a04c4789fa1a8a582c5330a72119c24a488b966a2ae2012c5c71a8600944458a6b896e2512445ca0318dd0096012888b160a20043d68a6b096e24fc58bcb6f127929ae4458a03162e29ac5b7c19516dd2c5e5018b16960b306c50184b718e5222e44588390679222e68384b710590096530802510732c1436a402590022cd4012888b188e280c25b883902260f444954c47962e18246368ab9120d009601285e1174f2e2c34f488b8982)))) (q (q (ReplayFast.packedGroup 6 0x9436a8493062e2dc434a84dd0b6a14e40b680410465008e0308317004a18e401181ff03ae184425c8943059a2042308c8d111960ea61668bb283af0c5c1a782cb102212d40eb88571a3e25644528611125d07fe18b834d068e1a940ff83a90f9212e46298813110a1f7c5208a8116e2298434a46a5862e0b2c3528943113a20ac62987df14822a045b886951602334a352c4b5062624d435287450ff21cf6458883f00760b2c39e46a5807622c443c883f05962c0463b87410d4a2dc23a0c31718ee22c443c883f0e6a1a54352c7f50fde1ddc50986a48e6b31dc458883f0ba710d43d043138596151c18b863918a632c43ef87e50fba2904540877914262dc434a8d1f160210d4189803b0ba61abc68a831718a61f7c5408281013629045b88695086a137468f87e50ef232c42538cbd0746315c01883e68ba700ec67386150baa1f2c3b7876709022f62189c8990f41008e0308317069a0d1c011813f06260ea45d987c8827f00940308317069e18e41658811027e174c0ebc2cb062e1d0439d8745149e1d4c3fc87e916e21a5421a8677107e22c449a89590076065458685d103a6075c69687330e6a1bdc37281111a7a0bc22e9c3170596204442b8d1f050224bc04d803b15aa174a09fc13f0ff613743fa8b709023250c5d9893c8ff70b2c39f8a7110ae19dc4ac413f859604fc3a087450f5e1fa433b8b30827f0b2c09f402380c20d341a3802303fe0ea43e486770fbe29045408b7109ba04fa3e4c91315ce23421d4c2bd059a0e4c0b688d0827f0c5c013ccc70501008e03082cb027e008c0138841103220b209fc0250daa03540208061027e1d143fc8b7109ba0c5c34a85b504661fa416583a900761d143fc87e90e8629dc165804b18a622c439e43a98cee24d2119c6d5092615f41ff85390cc21964119847302ca097c130800b034904fe01286d501aa01041658061062e27a468f82810312026c09f83a90e05174e165894f1142174a381c2cb1286227449586118076174e33c87df14821cf21d4cad5094613745b88c6b0fe904fe249857d08f60ffc09f82338cc219642b3825f08e614ec31b413f8daa0d1c2fd813f09d224ea030c34d004a01841198915128a0cfe25b8a0284670cfc1a68d070c2208ca19fc4b70751018601280610ba60cfc4b6894518a61f7450987e50ef21f7c5408cb1059a12e44698b010e050cfe19f8d4887d7020c03e83ea867f0c441668bb305d20cfc49e8835114e270c4a4433f867e186e27b84fb09ce228c4168a288ba70d341a3861b12da174c1668c5319621f7c3f287dd15021de45098b010e062512392c50715491c0e42188b510fa12d449b803b0d4b0f441f483e7150a353230dc3470d4613dc29484e7114620b41ca82611461010e0b682d9072e08641a28131025a14e40778493008511762488538886f05b416c80ee867f17ac34f4313921a2b9c465413f8bf605ac09f427d84c20e52030c02500c22104459896d148e250a030c02500c210dc166827d0c3619dc166870284fb0b341a7834d06a20d1c1888315062609f40ca86770fbe33d454086a5050509f6188845d059a18e467a88b5116e256c2e980d5008211ec49b803b0cee1f943ee87e7149e1de45098a771a2a1ba403287170e6e057412b80df04fa30aa030c02500c2204403d88b5148e2272030c2cd068e00940308bb30e4a251444f882d127a17ac19f86a9146209841ca852b0cba1eee3028a7e8e4b009430d82cd0cee1c0e3ef8a8105021a9604d8ad512a1186e68386118daa291a2e9c91515ce234a2bcc2610cb911ee2498a0080c30b34188845d08f629b4030447b859a289222ec87d19ea219209fc3950caa14e2030c2cd0cee0d1c1a6831100c207fc4008aa5027d07fe4638ae7121104fe189834f06a20c544008311069a04fc4008b0e827f1ba438187dd0f261f7c53e813f190a07fc1e880c680c30b3433b880100c107fe4a8895b1a6624da09fc6d510610186189831506220b340308ce9027e026c0ff8437928a0ea644f882d15b624ea0ffc1ff15aa1a8c4a8413f8fbe2a04141818b0d9901863f287790d5e18e430d845708ba339c0308945127624fc27385db0d4901863ef8a810fca0b34030813f0506026c25181ff89ee138c4a8413f8316065400089990f921b9c3b485d3075210da030c7df15021374270879b1332062c6638282804b009400c88e700c2205c4448724821f05c40ff81de80c30d3446c8061162e280a030c8e711d2043c03088df10aa205c44484b9117a141c1678afb0fbe1f945208a810fae2dc46988bd719e10186356850511ce0c5c03082cf117a238446f816d11ce138c2988479176e239c2e285b911c623946998d4080c3290c40b8889062e2dc434a8d310b9601843d0410f91d2239c09f88df0972043c16788bc827f239c5ad88e7062e2dc434a8d310b6a172c2e285b911c6239430586af10021cfc29d88df102e222447087a11a66046c2c58c7b0509043e5218855102e222418b8b710d2a34c453f85cb0c22315c030c677137633ca00cc02510f619cc030810f08f604fc26284b7098215e440982cb003115e662c85788edb28d43f7413f827e0afc165876d0e121c923b6c82b1026313c40f47258e4a1ffc5374725862e220a09fc7250e1204fa392c673140628fa384c60b0ff620a209fc3170e12) (ReplayFast.packedGroup 6 0xc2fb44f1800613c264ac0031929270e00189c29853000c6144c258006309261cc003187101be001806e9847000c611406d800601b201ac003006901c60018070806f000c01b4039800600e22fdc0030bf528c60018a30933f000c4cf4be180062f825d5c00317552bbe0018aee95c3000c5704a7b800629ea523c003148d2b660018ad895d3000c5744a29800628a256dc00315b5268e00189a2938f000c4e349d5800627524d2c0031349016600180588bcf000c2f349a180062682595c08b010e2caa678c131024a0c2a39ac2bf0e6933be22483c299db19d43f289b517fd33765668cdc99cf12f405a4cdd8746152a669cbff0f49331e21d841c9983048c0844cbf89ee1a7a43ac80114e221d265ec21103e932ee2f986a0996f049c1ca4cb1858628da030c45500c10cf6001833c995f06c464e8572990b16046424c0b98160ad254cca9913d132660a780ce9927191c29a4c8589821a1a63dc6210d8131de18f809d050d2c5e58b81bc98e708f41cb4b1784962c5a636c4e70d3d2a16542848098d70dc43604c5989a6314623a85aa981709240de4bd985b205b41c74bb7846a15ca5d9cac50fa92ebe0a28712972705942984b5b83e20c3a598c71903352c6622f8570962f090c2d64ae783e20dcc1874191832232da560c4b709492ac62c08826953b030c382c0db0e0a0a8254bc5810d1d2a36542847e94df0d5414f81430d65298e2e78ae514c310c4349475d863a34ba191c3230da21d72528c0eb02c2034a521c7491355174e67985d286f70a4c1bd8294947f1d441504a35870614ca4f0c2e513c10c86368875d0641289628b84d29443144c3614a0f86d61b0a504c1b3058e2806529867693b30c9418349bb8482098a451c0c301b120f60b685330a6a130c41e48838cca0d84420c50d0d8520b618b87e284732bcc34a400786a608e4358400583e216b2001c841105a001c002800309c61d9243fc16d072d21ee0b6839890eb19d43ed4867832a2c82424c15902a60c2a420cb93105911ee262847a9077199441ac3610d8520c62ba80c118f9209e0508014903311b426c4811832e15323fdc5e50bc601623fcc0b105211fa61e8803b0aea1f2e41383e88f93160420047b587a625fa3d5c341068601623b7c6a10d3e159c0988ac08d072e6c27686a30d3e0ccc19a844900b100fe01f868312711d3e56a84e31a1d1a0e1e88683074619b448b82bd05ca235447680c3036600ec150874f07cd00fe01f895d0d060ef44a347678fea1a5201fc683074619b415e803e8ebf124c1ff43db87360f6a3aac4930a7100fe48b88b9110223b40d981950a9e1ea43d989e513221b7460585730542074c1e883d304720314061803e8d070b94341473d81862352341c68311aa1cf4336891701860af43aa873b13220a840d988ec8eab1a0433182bd050606242b4895d032a23b23a0c30904260c3a39ec09b094a251a39acb4b03661ea44f289910ae60a8414e814106b11c5631d8703941e19da117c22f02e6077237ec7ad0a991a9656a84e319f6135442484d88b8f13dc34f86a30442171c02c84450c230e2429c45c7825a171a2b6c371060d0c4e21283a684670c742e886948143171430583130d621abc0a282330ada15c43918a970f6e1ef459a801f086229f45208a770faa153434a88290c7618f408e82090dd61b9c3718a850e6e1d7c37e86ef04aa00b4015802f169607340508bad0642036c43c834d198115b6305831307c712ac35743cd85ae0aca189c60b0b8a20043ff88030f5a2cd452087d70a9a152c5518a930f561a4c34a88290c7a08242188229023a1b3a119c60b0b8a08d41158a930f6a18f20ffc2df1569075e22f8061828a25f2021c4a3094a04c45284027986e2762011c55f0ac21132010c061062e009431c80210046009c0218c730c21010e31c81d6804f075c01340238046010c676418b8016003401a4043859622c443c883f062e250c25a89350076010c3fa87ef0e7e1ddc50989e90502062c04d894f09c6129c1d181ff07c62a1468541ff879a342a021c03b059622c441f831706a22dc434a843500861cec3a1875314ee04fc56980dd013a10d426f87a10f360804386813b05e104fe08b815d0e2a1d5426f4043862e1a545b882cb16021cd2011c023004f314c3ef8a81059a29045b88cf3062e347c34a802709722274669402798a61f7c5208b71062e1a5454082cd19e6347c4428cd280470c5c62987df1502347c18984b5113a2c62010c02505d201843488023062e0d341a386d50042010c1d480271225010e010802505d2018434880230daa0c5c1a68347121a009e01380430c21009e09f8021804a0ba4030869100461b541a6834704660084489804311a10086166823305d201843488023069a0d1c010808503fe290c013447b82da03ba0ffc909118e0b640b6839701de08640ff4027859a27bc01341ff825a0d12013cb71062e137416680268043009417486910daa0c5c24981ff0fea1cfc4f482810312026c0108909118e0b640b683970a7208640988344804315f423d83bd004212a42b684f90bf508ce012806105960c5c11989430d4a1fd439f828101362b544a746a58daa0354020894308f61cf449a4233804a01841198313862620ac38142338daa035402082cb14860c5c0128b710d2a13742da823283ff)) (q (ReplayFast.packedGroup 6 0x1024e5c04f1395016602780588bcf013c2f349a1809e26826f6c04f09de13ac02c4deb816204ac25140f38dce03cc3794de98a7a14fc3ed4ccf809e00346674b9d809e145428b8b9c9bcf1b046b282ba9bcb279458a4de38cc6373a6f0c5330a6e110c24a4ddf96aa26dc14f432d809e0cb2668c221043e0a5a5f2c04f001a3342066c08d01991d6e0ac8be488c30afc0d981950a9e1ea43d989e513221b743a285730aea0a741508caf039e09fc14184610282081408c86ef0eb5377625184a7096a0f0a6edc04f09ea13e402c4dd98b6216ac12381f49baf013c0058009001a1e026e9c5ab1ba616ba6eac6630d7216aa6e9c5431ba309140fa4343809e0d0c34f44f1809e13c26e7c04f077a32e42b2856910e6112c10f80589b9b19ac3454dcb87a22ffc3ccc79909653726009841703ed371e027841300b213a407c84d49b8b09d4139879c9b8700440674d9b829e366a6e0c347155536fe08f85349b7b07ac2d64dbb8db623ea6d0c8fd11f2028448041b582b236820ccc1b3036a06626dcc16d0a6d36de11786f70dc536d6027865b0cb209842488a3114521aa26d9c155013136c623c86589b5f0d341524dad892a14ba6d5c1650a6536a6027852502d62f8432e4b5f96be2bda6d3c21d060d36966d18902933b013c20d841301fe041c02c899d00dd368e30a88fa9b43142c4474d9f809e160424984c1152e14bc17280410f920ffc1cd89d690bf248c48f88db112a241442f87349b3b248c2e2891e9b37024c084418b809e00240c54d079a0e23f26ccc1ed060d365e187817d037936561bb8d909b2718ac35f4d918c5a1b026c4c24d0c6535c6027800b001a00243f54d65849632560278c94804309e401044098a8210222dfc5bf102118c6027812100b118be31780770c611ed601887b4804b09e40124c7d805e31f2204c4091ac935b6166886680d30e7c0344c2188ea3082030c08300c1075e01881d69ab7150c6ad4af98cd62be22b6c26d0ad900fe335803e98bb14f462e45598ab235c265ec177197932660498c989517013c5454c9580163252622c34d05392e9e00781a117552e6613986688fd306cc3f44b8b976618ea5b6c81d060d2d861328bab1b12003c6054b5980220422595c3b7094d2c763fa8a7115f52bd626e8af495cb0c5c34a4a3f947e1efa503c66b0a0122ee2638586916f0afc0ca8b9915c922ce0bb81a6915f0cc435348ab83e616b2453c3110471227e53e854c8e6b171439a489b86c21b02443c32b0d4d21ae30f8bb70d611c7e38f82a09097140454180b49073004405a480f96c21ac21e6c26507991f462de8b0d0a9a0c443dcc189051d1e9e0ba81a68dab06cc3dc408b8b6a26c2044c4b916c5021e357806b91162002034c3b710d5019e0078108809f2e2c44f804f116e022c04480870daa14d425b85051166019c28688bb00d222bc33a87df0fba290450986af0d6618141a3865d072a16d43e840698116021c5c5853500ce143445d889f0daa12dc5ac88b280cf019c034806b18991e7e15a8c4505611e0e1e888310ee513861a38b7a88fb173434a82050c79118e0d0829488ab187c358440788aa118c31d407b8836134a027c6d5107222cc02787a7110e12e444f404f809e20e44598b2b11762e9c045808716da14d428285eb0bc222bc4558a27164d013e5b686a3163a20e445988a70116021c5b6853516561a8c18888bb174e16d428286d5140e227c25c84b5110e226c33d87df0fca29f4540854d0b6a1a44425880f009e063c0cb858f0bb6000445787831ada101c140879f113e01ec407809b013a129c37384e1074611f2595c06700d201ac5b68b2b1899363e31a85ac9b1b07642ca4d8b8c162a3a6c4c293011a2eaa6c3c09309a936162ed869e9b0719d44de854e9b03041c1864d7f8b7a15326bec0e501792f765408a41063e2f741434b65960619d234dcb650d3535ee1cf83c69af3041c26c4d7787a21c8a6bac39f078535ce15f8b9e8f2b29f43ca4d71873e33ba6b7c2cb173d35b65098a5c9ad703bc076808d01a535a605884a29acf0ffc1ed84009acb178c1da85ab08e60e826b1c35b1ac204844c24d6185a60a426afc5b70b25348e4bb8d229abb24144948b871241302e60582b69ab707cc2d84d5585260a3c0968d549ab3099c147832d865a0cbc02c4d5784d214fc149828f0ace15a409684491aab088402c499d8a86166410f899d133d354e13982750fd935461b981f10c5a1b1c6a7c6630b59352e6a584d309aa106408288931a9b07c4183824d0b59352e6a581f11a9a134420c830902b2224a6a6c5ab09b211d408288929a970c3426885b08c2708ac3094d498cca0c24187813104260162418c9e50f263514259861d106135164f285709a870b8c0204d418a7e15aa69ec44b0262016269cc3330d4134ce351869f066a29ea1a1c5e706861a8a697c4a70ac60a52696c493096a14ba58fc5cf163d347e13083909127224c0058009001a1fb268ec53d0a7e1fb200fc01f003a154268bc04d0f9a175268ac677137a1cc240cc81909a9343e443800b001a00243c74d0b825a02d2683c60711f51a0e1f98adc8007000c34140278006009a3d5c0030f55062e001818a8beb000c2fa47fb80061fea5efc00317bd13fe00184fe8edf000c3b740438006010a2e3c0030b8d0ae600182b88bef) (q (ReplayFast.packedGroup 6 0x135a1ebc00f021213620fcc3d71cf207e41f98075001e2064755c2ad09453a9e494891f0142248a74fc26f1d1a02cc0ce8058855b048408441f987ae3a7c75385610a162ff403a807706f214fc137800f103219a4084866d00a607e41564ea988de1972753c07507ae004c00783c300aa042440c4ea5952a24e274fce7907ae01dc03a800f0a2a26242698819081611bc0848053024207e474f8ea387e6128a45bc317116d3a7e00983c30ac23a7a750c8fb17fe23ca74fc53f1d3a199435f4e9d8cd2061c33781c09cf3004c73c840b08ca11b474dc3c107e614ba74cc5b917713a5e4b6896912c623ac48a8e958c0e282273cc3d70a1639e2746cabd1cff0b4c1474e7980ea004c00784d71ce7042402a811f07820fcc1f885309653141474643d780ee09cc40c830307ae14fc2b08e7287af39fc40c82f70d4e0f5c1398013068e0e8c5948581078610ec6ad898709a6141473c818902f619a43368e971d2a1eb459a854f1d253a5e49c88ed12ca25c44ae891707a230446f287a89cf3134c2828d5b0b02206417b86a705d201dc1a38e790cc60d6c56f84610a021cf639e87951d2b200435947958f5a2cd47478e928e7b1e5439e89169d2725544978e9187a2044a747c54f182223ec0ca88e48f2b24e44b883d118261e542594b2990320bdc353834707460d84594850508da356c746ce8719422a9a745c96112b230444b6438187021972744c2df0ff12ca61eb881905ee0d8407f830309a6102c02c827306b609843388b2904452a9e4b0895912da321c5538c109d0f25bc4b88675137a304a742cc5b0d6139fe1eb80131cfe16042bd83c49cff142c1eb8e7f002615f41e0843b0ac214fc139807709ae0c0c7424e7f80260e8c1e38af100aa39fa742c18706b6070273bce7712e139fe6ad84d909a60bdc28285151cfd3a0e0ca8d829cff09cc174800f068e1a9c1ad8e7f0ce22ca47384e7f88c239dc35988010f5a29c433a896118222562156c669030e0ab43384e7792de23b44ae8c1d1ada240a738c29503fe02da1ebc27300ee39c440c830307ae14fc2b08e770cd10f5e28583d6907b06cc5a043d79ce20f5c40c82f701fe0c0c009800f09a6102c1e1805907e60fd42518e7f033a20f405a446192b621f445a88eb122a11844804e8191722204476895d12061cd448b4e7f80ea088c1c0838506b62b7c6b580b49cfb25ac5a0895e9cf70f444994e7984e6136433483031cef19b473ac1c1030d39ce0c381c1055a19a2738c58507ae0ef42c543d78a160f5c737c3f307e214ba1ebc36100260f041eb843b1ab618ba736c96b12ae39ae3598aa70a9539a628584d29ccf19a41ad86709ccb19c43344e6392d225c44b186db12b5398649e8947127e1b6c4a043d780260f0421d844107ae11da72fc50f029614c272ec42d0f41396e07f812d061939662718d2c9caf260414e4827904e1e2272ac0590826308a729c155029e0c3a728c14f0126034a727c05500ae0d121a5c08501dd0d261a4834b12f939363e187b6988f09a41398903062e24a2574cc4715d118660d886190ae538be0058e2e9c9711042238538964717145914cbb86c60e5a1a0c3411975392640c8b9709b1391e70d82949c8b188c312818a9c23016455e8e109c8701cc03a8632945b124c5164e41806e0aea376c31715ca1bb41774e3f84de01b271ec2d9056138ee18b8bd29c63144435f4e2d9c5a38c271cc35b061138de24a85389c6b28a43544e33847e1972718c15908ea0934717c009001a1f62716c47502b209340054e2b86361b3a714c36515160994169836303160ada1ffc04107fd389e02c83bf093d2eae5d580b700a6069a53cc2d1007619f453c80da93ff0b4401d89fe9c4b085c1314e238972376c2514e2185260a4442680231579387e04280ec9c3b068c6aa856a9b8f143c6e34e1b84d609a43ec4e19847a098a70bc44b1c2e0e540958059042a0c2c183814704ea139c0854e178896086c02c812519e20c2411d827304c6176c0fb4e158b5e16ac0c281f49c270dac3604e11815a0a4255ec339066e016245dc4d509a603fc2098058901b203445d8abc943f2dbc50f88569c1f0b8457c4e0d8676199414786a10e4e087c22585fc968318545a086ca9c1713e45f04e098d461a7c2f887aa9c0f189c0054a2186d62882702c04107f1380e0f7800a9c030d740054dff8a0a2c3a6fec3291bf70c9c02c4df9866a0ccc02c4c0980ea30226fbc361060d37d61ad82b29be7079c1834df1857a0a4c61e4def8c4618940044d3d9a7a15042a187849a7b16ac2d882470c462f92027c04f1a79350e0278d429a93013c6a44d55809e35526acc04f1ab134ce0278d329aaf013c6ab433d809e0cf2001c04f0005009e02780268f57013c3d545f5809e17d23fdc04f0ff52f7e0278bde89ff013c27f476f809e1dba021c04f0085171e02785c68573013c15c45f7809e17da5cdc04f1735270e02789c29853013c6144c25809e309261cc04f1871308e0278c228017013c0054009809e0022006c04f001917ee02785fa9463013c518499f809e267a5f0c04f17c12e560278b9495df013c5774ae1809e2b8253dc04f14f5291e0278a4695b3013c56c4ae9809e2ba2571c04f15c528a60278a2895b7013c56d49a3809e268a4edc04f13b5271e02789c693ab013c4ea4041809e) (ReplayFast.packedGroup 6 0x344c2bd857f0aa2199426c80f1055a0dec37645518aa23574782ced7128d357628289dd06f201dc5cb82e11aba2af41da806f04d60dec0518c0e9df3258c48a8b8711d52e3e15f8b8e8ddb1bb476bc8f5004a246a376c92912e2240c61786ec9a273bac0da86711a253a6e3ef87dd1482284c35989291df225c2689ceeb036a09ec0fc83471e0e14146898eb5128639ae62086b29a2707e413d8eeb036a3c1c4ee837900ee2e5c2b08d130b160fcc1f883bb157a3b5c6ae4d139dd627740da837900ee2e5c13d8561068e0e8c2be8d131aba0af416f8e6a8fd324d447489130fd223426aec297055a136252dcd5d11b506d677589dd04f615841a383631e0a199433682a71d36296c1dd857d1d1a06d252dcf0309b203c41568ef30a0a296c4094f078aaa1542782c3631dd627747828f071e1206d628581b51c5e00946eb4eb7924a25bc75b88e89e1309ec78285550afa3c0c1b189dd0cd209c426c810900aa3b6c1e04f078a1638a2782c27b0aaa07e42a84f0388760e741e04f0192e225b44b4890111a60b3c50d4eff8c16248a77ec7df0fba290450986b11df724a477cc96512d638ec4814eeb84f607e477c83bd077e392477586b90cd61aec2698b9708ca0e0407e80590af2162a775c27b0aaa07e47754ef98aaa3bac35d8e9b89a62e5c21d839d08ca3a6a77bcabd05293bae28685509d8f0bbc4924eb384460162736c92712e200944804e6b8a0a204c33b87e50fba1de450986b3127223b446a8dcb87a233fa409c96f12c224d464383d1166e044a025c04b102536ee49085b9124530be4b285b912d5303e49f89091256231c6e5894093bb01d45cb8e788aa319a426a84d3012e0e0213dc1f9068e0e8c766827b1c92041c17b86a70702134c282835d06c215422c6c6150d6915462858e2f001a39aa1c0cb97073a01c213dc69f07023b340fc8347181e30bc75983791db23ba42828eb9074639b42c683f3075e01bc4ee8ec71cc61acc3ff8a4110021eb474585511da609ec6dd88f89d673b341d183631d6614142858eea9de709941494eb3867e3acc778cecd1de22e5c232852e9de33bcc26b4c2f981e0e047668ef106f2093411f8ed90cba3b8c1f884410786128c1568c2e9deb245c16189029de70ab42514ef1981e3b340fc834707460d8c77885050a1638bc00680091cd735c43c487cf0b7a39aa778c381067e34b42c44eef92ba25c449c8c1d1aed3bb6169884c9dd312dc773ce49055a2b52771c5210cb93b6603b8ec1972e134a759c3f30b053ab604980ce981f0e047248151055a303c28a8369001a00247608108981f0e047248151055a134c21d839d1d650e06771888707012e060d4822287033b6477181f9068e303c1c08ee717023ab276dc50b00193ab628283a31d592f1e004801497033ba4136866d1db61514413c66d17011cf63f588270fb10e060fc8ee31db23ba460782e915e239e47008347074616041e283c9010a003402b84d909a611d40d385050cba0e141ad8adf070239445e3846101ce1cf2774cc0f068e3ba2775ce2f001a00243e787890db60052774c3a316523b9e57884d29dcb1f3c3c48675137a3042607caf11cf20e8c1b88987112600340048d71078a1f3c3c485bd181e1ea43d789e50fca19d46678581002a2f94758c1b313353a2e7588ec30d66200453886771d153b8e76c8af11cf23b8c73488629dc72bc426c4863801a002443183c69dc30e8c5944ed998da3b6276fc37f0a713b764b78acd12ba2594398896a9db32bc42698505068e0e8c76c836906c63ab2763c96f1d8e240a156c08f05593b6e1cf86689db308fc1268e010cb93b5e1c185389dab256c4b1873112d13b4e4b986949da302844b34ec3982625c2755c3c5079200444314e0187e211041e44d13847e093455e84410cb90f5e2828ca083f30f5c0fc8ecd1c012e260ce82229517160432e844107850f5e0fc8d131d9a002c11f8245049a3b0c29f8561077a16b47558b971c92134c1eb80f10246047c3538b891516002c122853f030e093413782690b5a08fc1a3850d0a0a12e4290865d1da6296e33a8ed10fba296c4b84ed392ce24d44b0891311a2372e0618dca9da319d43ef87dd0dea284c35989291566240a767c93712c633b44b44ecd82b23b2e0a884d49d930d8c72f4ec792ba25944b5891705863452762c16b00b13aae0078eab1c913ae64b98eb912b515464b985510d2a247c18b88f89d873b0c2a18eba9d8701cc6898013001e392408482ad1d830154759cea30785344e0fc80131a263acc29f85611d7a3b04005810502b2135c5cb841303e60f042d6857d0c693b0613982491d7f07b40c34ebd86e60dd40054eb39a2607e45788eb309a53ab672f8ead0d6620043d6854b12e63ae64b185b712d13ace0ac8e009d5b238c4aa890d190e2cdc5c34e5f91da25c44b2896b122e304c0d987a913ca266a689c013001e397c2aa83c715e2015468984d29cbf07e475683f107e63acc2b0857f0afa3ae45cb8ebb1cbe002a75dc24d048a16b275cc34709a614140ac800b151609140c3826904de0da475a86b3100229c461f88e9124a3ade00c88fe9d6b23b44b78903059a23b44b78993122d3ace00983c715e201541eb4aa7954e25ba758c7a90f5e284c3f286b31d5f19dc4b74ead80260f0402a843b07af0f5c73cc15902a2))))) (q (q (q (ReplayFast.packedGroup 6 0x341c3498b711dfe30ba6f8cad91be13a8e4da8eb09be3111c68d84e91be22ac415684db172e11bc29b86bf02da0e0c1bf8665051e02f26f8c44709d2016426e8367068e3a5c1b4853707060e141bf8297044607ec0c189431be23a8c34b8ed19cf21fd2765c2d51de53b2655f8bfd0cd13a8e47a8317123527de135837a85ef11d4006427b85ee01ac4fb84cb04f60564271844713ae35ec0098c21001927de03584e313ed2fee0f4800b0a862fea745c2651dd93a064c988da9cf31d2c538867711d226a448942f780d6138c17b4e33957a0a426e9c24d1c65374655e8d609a4701dc1bc4d219ae22e74006800b00123b9266fc39d01e12ff6137827100e106d675c81b4957f2ac45cb800901e12ac603a8151172e136a17bc06b09ce0bda402c7af0fca19d44a142f780d6111c1e489d71c022bc41d182f71562056476d850509ba0d1c5fe85811d9220144b48abf1da92ff6282834717fa256c4b1897112da23ac5a08e8b038a360a5fec23f049a141426e83470cba3ae43498cdf1db92ac603589f795e2275c00880f181e2136a402ceb9068e0bfe34987f50fde1eb45098ec30a963a1217bc01101e2136c0fcc1590a2a0da400641b594fa29043498ed481e304940a8810880d70d1c0fc81b501e201ac2aa85611d7620141db8ecd077a0efc54782f71cd601c4559857b092a18d42d681eb05fe016455b867f13ee128a17bca8f1d7626b445d84d500e207ac17b85ad0446193431a4a8f951e1af435d85ad05fe19a2547c8bb09aa07ac18085ad0d722ada402c1b500d6155475d80f103f20d1c6e8880502b239ac547857f076221d2547c80502b203c40da806b0aaa3aec6e881f9068e3c0c5fe8475001a3b4455948059ba206d403585551d76158407881f9068e01ec4d684d31d9601c43ec84131e06346c2be8ccf1b16005219ac32d052901ae078806b0d4e0ccc19a82f71a420162035cdd1100a3b340788a8f1a4639ac0da81f9068e01ac1d787890fb21fac55887d900e21414786406b9d9a39ac28283471a4a2ff430284751c5a00343d2806b0d69348e1ae80f099a73a044b54a8f900a3b3407881b503f20e8c03d89ad11761354269806f0f1201c402b82f71a4a1a9c1f983f11ae237443ec8a8f0946028400a85811a46333a547c7d900de01c41a3860519a62a3c6674dd186c203c2402c0f1036a07e41a38af11cf235e4269880517fa1af423a800d0a0a0f140388ed919a7160431a4bfd8b5e0c0c26c4805849a25dc03740f199a6374c1db81f9077a3b340da85551d7615841df80f118420d1c4028379067e2ace0048874900b374c76681b519a615540fc8561076e0ef41df850d01e33aec1a384d509a62ff4078810908321e040298123023e374435385ad0fd6181475183790fb2009c447880515653b462bd86349d47134c20c8621092a14d26e9c1b519a6155475d81f91ba60564610800d13ba15fc0ac8009001a14141a3850d1db1374e0da8cd30aaa07e403d8e6f13b92ff65fe800893bb3c0c4ee83c099a73b440fc81b51ba63b3476f8f070022002440c8475055a3a8c6694f078a0a3b440fc81b51ba63b347838379068e3c2c1d780710fb20cfc786cca1199d3c2e69284d9021201540298d751bb13c1e0fc81b51ba63b342868ede9a4700340048d830cea1f7c53e854b0b8a00543c28195111e02cc6ae4cd39a46334c1e14edf89a6135469282ad1d453b460fc81b51ba60934122823f04f625dc691841300de0fcc1f884a3015602a402c81a91dbe088a759c95912de3b444b64dd395e239e413d886309a6308423a8d7b19a7015c6e9486395e2218c26c49dd80ae376213dc24d1876374a0dac1f904f606d42aa834713ba0edc72487e9020e0c0433486bb10ea15ec3368ef090eb1f64282887493bb07e413d8561036a3acc4ee834719a615ec2bf8f031af20d841ad8ef1001a142c3f44ef18fda1f643e780150f0a3bae7588ee9966e321a669c1f904f615840da8eb313ba0d1c66987e90a0a39ac76d8ed98fb632843ec487590ea1aca759c077048a08fc5cb8d7909b201bc17b80ff076a3aca735c00908da35e2669c50d0fd326b41c084d2836b1a7c4ee81b51dd209ec0da83bf076e3bac4ee856103f20d1c3f48cd306f201bc7848e6b0a0a3a6c76c86b30ffe290433a8e3b924a25844b689671c7623fa76cc96f1dea19da735c27b036a07e477589dd0fd23b64669c3bd076e27741a383631cd614144098dcb0d66142c4008009166a005466987ce9cd715841df8027077a0d1c4098dcb1de212e478086750fba3bf45098c870c16257a6e5c965127233b44b547e984f606d41df83bd076e3bac4ee856103f20d1c6e58379049a08fc0378f070a0a3c24771865d094611e405287e91cd63ad2784cabd169f09ac5a74f0793ba3b6676c83789b973bac13d81b5077a27741a383631b96141478386b3100229c41a3867510253c1e2858e2e804f09941698027051d372e0fc827b036a0efc2698e49172e11bc232838101fa35762bc80589a27258449a88e911a218541e889fa93fb25bc49c88ed120623541e88afb007627f22c8c8130cea1f7c3f287dd14821bd43bc89b51426164464386ed926223946e588cc8b2324a44b289711272240c18b869507a215c42a8c59105d906d677589dd04f615842aa81f9068e06d41bc8077172e) (ReplayFast.packedGroup 6 0x243a7a3c50d1e7a3d1631086c497db048c5f64f43936a2c527a0c50d09a639bc7814cb7825a32da79fc05301fa01bc0fa4f3d972e3c5428a86c495632ac434f4f3b811a00d2791c93d1e46251279ccf3708263c7c2d681e51dcd3cde2d582470b613cd648f898312193cce3058911181a248a566cacd0dbf002436f4f319e3e01ba36fcd7100161e2436f80149e5f0af41cb4f2d80e618d47434f2b8c5a07942d64f29820601b271fc2711c7d3c9e3638f1509a53c9648680a112213c8e05089409e432bc428684d2817b02f47248a6709453c562378b968c230a4c308829481e303c42c24e799cf22002078ceeb01e233f469283f31c8b05943aa4a518a1e1352431c31705e103c60788a5100d63c5430286251bde188c6b28e45001638bc3c287db10c63b7c2828a7f057a0b1c15888929e2b29442c483f107e63c541dc87550af23b1278fc5431c0616b278ac3c715e2015c2d585af0a860bfc0fa4e8781f2040c74380589dcf01640fa80a900dd3b0e2698a6709b13a1e64b806c9b370ab414a4bbd856a0acc01a81bb03152a9e16f80ec94db0d344844a5195b62942533c15305592946078806b07462944282858907e60fc455383a30a1e142c5de850514da25644b0896d182218545334a6d9dd6143c77383a31dd6143c2858bbd172e0f1c26c80550a0a366c13b825f0cba18146b286af0562200415e8a6c977b38bc76187af0fee25c44b2895d1cee2c34169825f17792a9e7438aa70cea1f7c3ee8a7d14263c5c78a86b29e3b0d344894f1b924e0d3448a4f159e260d3478a4a519dc23bac737485381de214c5284f1992ba25944b88ec30e162bda78bc92712c6245430a89829e2b3c5448f4f139e26243278acc1112413c4e616854a9e2326d43654ee19a4a0f0c22384d2954f2494489834d154d34860ca8900956313b44eb40f18b120fcc1f880f085ff097c32e42f78a2a145c690427780120422078c50d1dd614ba05ec4d31dbe01d45cb406b868e01ac22380bd01e209dc1ce839b073e0bdc55882ff0ac20ec42bd88271dc218bc77e835d001a0c9c56f850b09b611dc1818479044609445c78e5f0d622cdc7884e5f8c16397a788c6b110061f5c3208f0d957224ca72fc61512bd2e3e5c7890285ff01ac27180bd04ee0bdc558839f073a03c4035844707460f242c08ee109ba0d1c4138bc91cbe3ae417f81b50f6e3be2770cee10cd63c3213bc06b088e03c478885550ac209da5c7c93912d6245c4b288ed07a2181c5c74f1180d63bae22384e3078d3b6e3fa87f70f5a1f1c2a58955182e255a3a3c2671dd50bce2bd8581078503c607887470ac202f417b8ab1073e0e74035844709d201641b0835b0ce219a418082f309b63b6c594c245047e088a3a3c0bd01e20bdc59487471e210bde1cf839d0b623aec4bb830309b6056417b4f1196520e8c402893d12821cc449f4f0f8a961ebc53e87f70fa618f44b48af712bd3b861b9851500192ca6078839f073a02f40358b291bda399c0788b2900d613b41cf839d017a0d1c1b0835b1dc219c4786c4db060219a2733c1eb0b612ca656d80bd01e20e741cd8e011e1a0e7c59484db0602399a594c0bd01e20e741cd8e011e1a0e7c1d1815916523aec4bb862300192ca61a38b289e1b0dcc1ba800d0a2a189c23b40f180d6138c0784ab182b22ac2785cc3d187e1f745098c8711ca264c4874eeb84e606a25f7c5150c562fba610c6210b590cd6133833481e301ac05e844713ae2b742aa85610afa03c4274805918423b9675d81eb1d9316b42d884190c6930861a38ee506b617dc61f87dd14263b222fbc96f12c223a44b38eeb122509ee48785b9122107e64d183330bed03c61b080bd80d6111c13d85550ac202f475d80f103f209de2718d1a81e3004c0788c2102b200320fcc06b09c601ac13b80bd04f6155475d8561088e2b742be8f0b06f219c40fc8f049e172ff47824eff899616ac23a86348d07125c3414277817a09ec2aa806b1dfe09da783c66b15053bfe26586bd0b5509de05e827b0ac21554035844701e213a42718add0d060fc402c8eff06ce0dac13b4dd5924a2dc447f42779d762fec13b86691baa1064780c0090fe53bfe6dc8abd1a0e0a3c14b826b016d09de13b8b83149a002274dc2c7132507e63348c0704d601b2078c011083603c205ec27b0ac201ac22380bd02b23a6c1db81f91dfe15ec28584e9001a0164122823f04462af47824eff84f63a6c1d880bd00d6162c0ac850b0a3a374c0064efd89d201620fcce9b03f202f274dc06b09c63a6a6ddcea11b761a4a74dc0bd00d609ec2b08555088e2b7468d857d0a1a139c28283471dca3a6c776c6751d6d3b961a38ee504ca09a41358ef09dcb19a45fe867099bf19d44b740bd80d602f40088cde9d9324fc64389469d432dc447e889711f53a3614a828f05aa02da6f8c2df051d377e34b8944817b01ac27180bc9a4701d469149f78186230a4f6cea111f90a9e0618dde817b09ec2b0855500d6111c56e86831a360fd41f8857d1be2139c2238347017a27b468389f7157a0a3c04882a69a0f0e0c29b49ed868e27b44fbced71d6927b61a3837b13ee0a9e1348ef0817b111c153812f17fa02ec05e808d02da27b25fec2651d192afe0c3806e854f0d8c26e8347157e3b245fe82a7055e0dec0758eb71e0219d43ef8efd1482)) (q (ReplayFast.packedGroup 6 0x25604a8b39096e2b541388eeb10be160445b485f812a2ce425b8ad504e23bac42f88b79a4a3b0a42fc095167212dc1388eeb17de0e8c1f88ddf067e14e40b6885f12ba24a44b8896b11da240c45b89169bbf2ce41dc8095096e2b5403580b300b20b8455e8a830722199410b828e9673377c04a8271078a16041f98e0113ae2fbc29c816d1406251c42fcb391946217a6efc09504e20f141e3805515e238044eb83f305c22a0c73786651d861364710800f182909c66ef84e304e12ce6493896911d6240448a8f1b0366182c4c182bf1671328e01288fd11ae22fc47781b30c160b141a68b3913052a763328681052509c66ef83bf012a15fc2bd85610aaa2fbc6f78271096e3c5c2514271896e09c42518c591e5a1354282809b092a328c29c816b02da016405a80091e723d3c3028311153a1abc400873f1e3a009414088db057e241278ec88b11e52a7647689391206245c46a81b300760afc54e4f179d8639245cb8075055909c633682710cd137be6ef83bf012a15841708abd052e0a3c24d866515052cfe79b8c59167d377e04a85610aaa2fbc68d80550afe2b742bd8f050afe3c0c1f0856105c23b0c1494bfb898a2a0a42fc85f11e122de2e288b682f7099416b8ef30cd205ec4264bef80d603c404a4b83852a0a3c17180b687c3136467e8b8281e319ac4204095812a139c04a80f107c215f45f747639e123bdc13487da87c3025407883e117de0ef44a143e187c20254078876317df138c56e4763888e15841de8762944b0b3453f47639e0a246c5fe86750fba284c4a38941191224220b0c16105cd0f8604a868301e215842aa806b09c62b741f683f10afa0f84271894287c3111c274805909c6143426e83e1128a14dc361866502ca246c33a87df14821d8c79e8ea11b36136a3b1cf2b17de2fec78043e189c6143422384dd06221b0c3378abd187e1f7c5208dde812b1a7c04a409798fa15d204aca2501e20e8c04b80950afa0f846f787629df73be459b8f169bdf3b8c6f78ee31df637c461f89fd8fca26d452d89fd10293bee77186750fca1de44da86ed13fa296a66ac0c318c527f633a87dd14261f944da8113190e0d341e8890690ff24944b088e9122618545c38b371305205649088e51726243a3b1c943144a03c404a857d07c2251c1e084411ea601ac5fa85050a16306c12f865d0c0a29fc15e887f1861184603b81bc87c328940788095012e18441d185610afa0efc5fe88151c060e8c2be8561077e2ff440a829907c1164632b839687c319d43f287dd0ef226d450983eb07c21ba42c886b3097205b428285328dd3185408986cb0d5e00c411a845f028a1ba43b183571572237401088f287c319d43f2877907d61f7c5408a41106e24844b188e5126223ec64582cd07a220b45b883e1085e3d02071c2b301c60aea40ac92912de25c44768903062e0b3466a881513f93bb630a8b029be312e46b4461181e202542be83c108823c0c5128f53012e15842aa806b0c22393c5fa85050a16251c6f88e03924a23a4409802111fd37c660d825f0cba0e443028efa9837002c78046118c220ab426b850b04ca0b4c553825f0cba35946138f3b05612a9e64a818b056118461328ecb0992184204acf53012e28940788eed012927762dc863c87eb306c4ee8920812b380c1de8f5b154e0eec2b08ed7157a0fd406980d1012a37c2553c9251e3a17da1fac3bd1eb63b5c1fa83f31eaa05b45534f559eb6397c6188f5514fd3d6e4b5896f12ca23b474a89169eb3012c7a04f578d96248277dc2bd14fd3bb6776858a8127024c01a4eed944a025c078856107762ff47368eed0fbe1f745208a131df6397c3578f558a0a39ba7a9c09700ea2e5c67e4ee391da245c0d98ea592de19d43f289b51d49380e6e58def1cbe3d2433a87e50fba26d45098983124224645ff89229bdf249478e88129b97372c4b74a199e661aba4eecb271245025e51280f10ac21554035809713ba0efc62c8a191c063b8c3128def1126002c6eb8e2f17ca2e4c3ed4a1981e215544ee83bf144a025c2b0806b1c0631645fe8a191dc716b478f8f5309aa3b8c2bc821304c23b9e29283949dc707d4773825f1dc6128a50cc6050c4a37bc0058dd71c5e2f9444787db059a008450c4f539e7e30a40f282769c0703c44ee83bf012e143c26a8e87028e192c29a49dd81e2025c2be85551e060f044ee85ab0b6211043118e030a1e135c0a38534812f025c2c54f51815e388a62cc41918b13d3e0f28e7384b6088a5c9c2c719c1025e07883bd07e20fcc5128f4f0aaa2e4c04b86710cd239cc1358f049ce73c1470d82690f021fb41a68874812f03c41de8a250aaa13547398671012e19a255fce03157d3d3e7a7858a98a310646284f2d9e5a0ab27a7ca2501e20eec2b08bfd077a3c121a2c21906893d0667987a0994739a42878f2d09a909c6651826f04e21e04012879c9cd310647344abf8b5a359455f86349727143c5c94ec189aa136428a8b969b7f0bb409e80f483bf0bc4177823103bd28966df851701e23b0403985610aaa289426a843b02063a1c03685a71e82199474e4f4b87a215da7a0cdbf0a2e01ac3614ec18a2e01d47604dbf81e215540358f41077e0ef428684d509a63d1c7a58989092a3d346df81089e9b002407e8f2b00b13d2e2868f3d09a53d26483891119da) (q (ReplayFast.packedGroup 6 0x16413184b7196e2b522d4c06b012a269c0c282f70cd631ea17bc1850af602542c08d251af21e243c283a3115e1e740ca854f0f661b743d48a1300e201bc01a80371dc2141467e82f300ae015403587d916861abc33186670c0a0aec3f681b3057e073c1288a8a830b061404a88af00d60e8c17b8a91178616a45de8bc5170a35e467e87db0f3a01bc0388f630cee1f7c53e869f0dbd2f161d18e63087637e45e18add15622b325deca910b5201ac04a818505ee2f0c1d18bbd1af21aa45664bbd830a2a442d4806b012a0bdc5e183a309a21a9c1848275159916a62d4806b012a061417b8bc3152222bc5de4bc39ab613444eb4bbd86222ef43318667170a35e43ed879d006e00d43c287890576065465887ec970b199c2688b84977b398c21d8bc50c422ef42d645a9830a025403589a70b512d0e7378e55168638ba4d3c273178516a654882f7030a0254457806b0746269c333830706121d6c2d481071a7a1f6c3ce8e830f11269e548858907e60bdc0c28095115e01ac6c786210b5613444d34d8f8a0a37ec21d84d1061607ac02c816b0ea92b7673184d113ae316428282f9061e07ac0f88059025a304c56e8e6a98271f6c609879c85f309d417c8d4780de363a694c5051bbe134418482751b8a1f6c609c0150fb23d8c6944a918ac2155417b8185012a22bc0358c131a8e15f4548827303e605fc0c34a9198b22a442828dfb087613447818309061609d413681eb00b23d4474a4dfb9af233f42d58d3d0fb61e743ec860514492a463108517156216ac78f87db0f0a1e9426883d10cea2a443f28f430fd9351e0c28c130aaa316417b8505012a22bc035850d1bbe134418489d70cca351a609c55505ee061404a88af00d6304c6fd8e63087613444eb8bc58a0a2f143ddc27504da0be43ed87d9187a1eec2d64bc59cc613445e24e6389b20bf42d84dfb8aaa025431085ad03d60ca472a4c138aaa0bdc0c288af012a01ac2c583bb18b214346ef84d11826275e13989d6982714146a38665178b0c3c5dec1eb17892b760ab80989563145c13a810715ce39aa17bc2f7030a025445d81eb00d616141938307155e1d1c326822285ef02540c288bb03d615542d6856109a6106403582f7060e088c3268241110618d217bc185012a0c9c45d41859dda0612028c95d12ca01444b8418585ee3db4457809515ba323c67e8c13156209cc035858907e60fc45de830702fe20740c28ebe977b323c26c8e7701fe33f413982e907460c9c0d58059177a198c79c4bbd801e0c44282850b08ba0e2c1c4865d177a18142308f550d5e01444008ac512b12b7604a8ab104e601ac56e4c139eda0bdc04a8ab100d63dac6478cfd182637ec3534b7d9cbe2df26fdc09500d63db455882f71ed6323c67e832b1827141413983a31cc6304c76983111b4f0c1c0f6850b0015304e3fa87ef0f5a284c60985839cbe1aba17bc58315623db42c483f11b4e1a7c1d182f705ff18a417f4da7812a09cc0358f271ece198c0f38da71ed1160e04a8ab11eda01ac2c182731d8204147b58515001607b418380ff1e420ee46fd4edb9db63b4a7b6c5550ac22ac47b4809504e619a40358f6b191e33f479cc2730ce2142c79c4f6b84e62b7656e8f669ed30254286827309a63d9c5cb81e700ee3a7275fc50b1d7d3d9e26984d508763d9607f805895630254457806b0fd214146478d790fb61e743e78ab11ec700d401b82bd05860ac43f64d478cd209d46a34f61820a0c3a7afc09511763d7619986a69a8f1f6c3ce80150fb2351c3c24f5592c2255447d88e5121e0654658471f857e00ec061871e94af2c9c3048a569ea7079c0c347e18b721f845e94d219a4223aa796c7c30b293bb64438094978b0ca402c4add864e37ca4ebc1f3061d22be04a806b04ce275c4578447093a37b41968bc506691e0e4548871126220dc46688e50f061bb2457c9d715ba12dc56a80ab016601ac07880951dda22bc7968d2507863b8467e80570a163d4c0d38ade9ea7099c7a94f2d84ce0ee42c0832d00b237cc39e4eed84ce15542b083bf0cd21a046ac4b3984ce0c947444add93ae025456e83f309362ce42c44e958a0a1f6c3d2878f0fda030c5964b398ac22c4e1df833495bb275c04a806b09462b742c484a3015602cc6b4826707e20ee474a832d00b20c1c0f581e70fb61f3c3f4878f0f0a1f6428282d116252b7605580b304ce15841df8d59065a016415e830703d6079c3ed87cf0fd21414558c50d16261f624ebc09500d62ac422389d715ba0cb42bf857d14d2041c59c4e2192da25c44b189371dda19d2558ce21012a01ac5588f2c9ea7002c0f689d880a301446084f2d9af20f1c02b80551e5a39c27a4c00b1d7e309c11e865c9e73002c0dd8ebe959b1f6c037807100da2b32796c267034e05dc4ec4f2b90d61bc2710c0950ac22b7c7104ebf9d7e002a710c561012a01ac5588d791c4215f41e080551ce13c764da8b869e2319d478887e49ce3099c1928e709d2b14342974e6f8c423952710c09500d62ac46bc8b390b1537be6ad80711bbf16ac79b863497df3d244894b398ac2099c1dd832d066a0c1c53480ff0c623a340f581e70fb61e143e780151d2a1fb2558c26708762bc41968561060e29a419a81070c6207ac0f38380812b09c45588094953b3b0c251485f8cca1a0454e821d0521) (ReplayFast.packedGroup 6 0x9742c5483b8a560e5212ec3b5012a0144223806b0af615f441d83c10d86004c3378d49177a06fc0928105001a0164314825d17d120ee1da809500a2111c2be8f030782004426d81251612158419682671d1a19c441d4bc591be06cc4844bc384c237f41ca839102da0b9a584c3b50aaa15f47818051088e025426d812500b2399c082806b088e01642be83c107363c0c1d182611bfa2c241ca8391001a14ac0b682bd08ee251c17386051a260a6433e87e50fba1de44da8a130dda0fac37486b0977b189c3624b7d9cce133c3ca42f99cce07ac267841901c61d0417c830a938337f4183479989b6038c3a082750701146e2bd858107910f164738911036639f217bcab907a21e6204ac2f700d603c404a42f798da0f1417b80510996141426e83a31dd60e7c1998f371e32160c0da87fe878b02542bf855505ee0144265844700d6138c28d84e90a16143c28f83c100b2377c00680130c5e096c5018395037e084c12742f780a202542bd84470b02138c1e4418584860f1204ac3b5030a14141d1850d138239844e082f70129270604a8051030a143428f83b500d62702425cb5f11f51e566fe830a876b138c0284185812a0e7c02884cb1e6e0cca04ac05100d602544578447099a352428284e3078e0f0441d857d04ea09cc2868c1281c709cc0f3830e80a3038c1ce869f00a2134a05ec4b70a650146028879501c60e741cf8181030a01ac05e839d00220ed4700884a876b0ccc1ce801107620ed403b84951097212c26c4a9d85c20a3a425cc15153a047c3428538817b0edc25b80bc879b19b41e643338a16143c00641a984ce0c9417081a880a3038c1ce8cfd0a1600341cf818100d6061407884d901fe1e54425805083530c1c11d839080a32c24009801100a2099c1928e71060e08440d340519612141400981a916120e8c2c38051075a0c441994b098ac20ed455fcdfd06670ccc02c484b802212dc4254a9d97da305241ec26105e51e5634f80e3030a1e541ce850f0b0215ec41e8eab09b120f625b8a9c8f2b038c287850b001a06141ce84d901fe01ac078839f1e6e15ec2c0850500260e8c41e85250a462afc1e48057034e097c56f865d0c0a3bbc35788010f2a251255fc01110970ecc251805903c637f44258665060d20f61ce84d901fe143c285800d0af60e7c55f8e010a7219fc33482fb10792afe1cf8013096e0ecc413853900b206fc32b864b17d10616071839d030a134a548ccc11b352a2e16389089383142c287800d04be14141cb82bd1286251c53f8615127d0616071818500d62a2c2c2806b01c606144e04a8b8762162c4e0c011073a136460a811f19fa330441ec50b001a1b7e12f83948d4f23d40ca88de8a8b2df433a4185830a0cac35381858a1a06121e2c23d04450cce0f18e72830b0614071839d073e060428283a306663acc56288010b063b72199c0e3030a0bde1d8858a83572b3c49f418581c60e7426c8cfd030a03fc03581ab04ce16241d68059065a0c1c0f1820f001a0bce23384750cb906ae071839d09b233f40c280ff0026142c0068589075a01640d481e304ba37f4111418581fe15841da80590a1600340f1825d064e088a0c0ccfd18b23cdc00640e3830a025417488af00d60e8c17b86df062206ac4d684d309aa1fa47b389c1080610ec5cb82fd066608741798077078a3b845788eb907e6128c41e8d0b0cc606040718edb08c10f162aa883c835702545e480950dbe0bdc64784d905fa0bec07f8cfd1af20614457806b0a8a06ac3358515001620ec58481810f063ae418882e907462a441e283f314062a2c5f54a919d7219ac18883a30b0e0fcc1dc84a300b2342c10c80e3049e2a2e23086051da61fd43d68b350a963c4c59d88e29077155433447838cd62e920d5c095030a1b7c17b8c8f09b20bec03583110a8a0bf428283a303561e0c028c0511cbe1abc40087ff0f5a29047698ed48f0714142aa85610afe209c3348187107a1a0411e8dfd072e0efc0b68c0e83570bdc0358095115e061436f83110a8a323c26c82fd05f603fc67e8d790a0a0ba41d1857b0b020bcc1e2805100ae11040d5883b00ee11d45458387107a198c0c08501056611843ca87f510021a543578c5b0b7a1e0a41ec8271ce920ee7a486630a0202d42d4c4b7094515166478d7907461f3c03887eb1076323c28285450b511b7e17b8185012a01ac35386df0fd23d9c1398df28dbf0e8c6478d7919fa1b7c28a883d04e63664005483d8f9e1fac41dc83b00de18cc5f5483b8af616043c487a517d616f41e886050e451b7e6478cfd10761b7c2d4cc8f1af214143e7873d1af21f642aa85a89077323c67e85050a8a1b7e1398da68a8b15ec6bc85450f9e1f642d4c785104e20f43f642f7830a025403585a905ee26b426984d511763d7c4e0810505fa0874624843b05e6106436f8543157d1b7e21d82f3083201bc31a85ad0aaa1cf217bc69f00d602545e182f70b520614078806b012a2f0c41d8bbd0dbe025241dc0950aaa398c36fc43b1bf90bde2d48185012a15ec2c08d2509b20bf42d7862105ed16a604a806b134e16a435386df135a22ec037807103d60c1c557883b0c691b7e035818501e216a40358095134e1b7c5488bbd9af21cf2548c4d1061209d439e46df8b5201ac04a81850aaa15fc59f8f030876134418581eb03e2)))) (q (q (ReplayFast.packedGroup 6 0x14fc01b81070f760c3c3a083090a0a07640fb83110b06090c4008a71115e259c4b687e112c122be53f8c3f057a0aca01bc0371bd11eee08389ad0e8229aa01bc53f0a7a199c33180e3006e1e1415d8a091a39120e0c285f70b160144241856b103a22bc08287ba915f15ac40e85f716860694139830f060e13342688dfd091e1132241c1850bee014424181050ad620743ddc1b504e60c3a2fbce5f0f7617da241c8af00a206142c58b43034a09cc40e8307061e048c02c81a502ea20742c5862f0906002c127838b16d92f0e6f684a719ce127a5b6ca6b07ed120e02884829687207472f862f00ae085c10e819f07e617dc3ca8307020e09b43ed83d5037e093c00643f38f760c1c13a826d037e30fc12787e5136a0f540068be507e6224a1eac3d500e122be028856a8bef0d1c1ad85f68907120c2058a6b08990fde29a83f70a651eee1a386b106b631020c2c051030a14ec4c580050f7638bc287853b131600147178b6d0a76262c0028e2f020a22bc4eb8874915f0d1c1b78eb48f77061429d80051316014445787bb170604140ac815713ae06f45e1826714d22d0c2b54bc382b221d62b581b5903a06d40d247bb915e061429d800500a21eec133856b034606840de887502b2055c3ad8b4385160ac473248758a0a14ec002898b001a002443a83470cea1f745098b4301fe0cbc5344a2585be38423ddc53b000a262c42c8505132e16b42d8860509a228940ac884913ae1eec1874a258a0a002c004888f144a1e12457c1850a7600144c58051115e2e0c5e18b6d84ce15ac0d18b6c95e305545784bc38a76262c0028b830ad6041440e8997178606941af89d6978708740cf830d04ea1f6a5c1c009199d22be0c2853b00a222bc2b581a316112db60828ab71176136c338841306de3522584ca6b11752bc60978098915f061429d8005131615f4028853b0cea15ac3f289b5103a265c2d685b10c0a285c1a3881d115e20740058009034a1e143d283d1043a15dc18381b3150b09b46a940058c4a0012535c4e51df9262e20c86230b5522be08281b51b8d201667d830e830b20142be893911da25bc4b28847117206142828ee31d4a0f4459681ad0cea02fc3ee8d450c2e31f406088d506b638f236fc35d0dbd20160c285050afa1e6449a89610c2a021a3ccc5050dd11bb6271849e8dd319d43f287dd136a284c35786b3154a18544548837126223942cbc3d10b2e2cb20d5c1ab1285165e0a08096851b1bbc3998256830b06142be863900a2138c51789ad09a6127c2538105080612e404d80cf19f60eac14688b911022594476893911aa0f44168803b0cf61f943f38779136a29dc1f483e70ae2186406d8457085603044c58480875737a42b581a3034218c420787da851b099c2be85470dd218e433a87dd14261f943bc828d1262239437688cd07a200ec1f4842b150a1e343b583aa851b1f7450987e5136a1f7c3e182670c2a1b2c6438597035a0d1c0ec82b1051a0c1a374c671186219a433e853d0a7e34743f287cf1e3a1e1228dc24305610fce5c387ce878f105403843b5882a0032138c4db087a0cb40f3ca69061a09140fb418583ce26b42be805117ea124413884d501fe01640c281a31ce109c66fe82711eca13521c0c9b514260be63748c8683cf139427480590afa01446fe8271030a099c0d18d5903fe39c42648107109e1d042468d06830b06141a3835b10263c2c75a418584c237f45e1839504da2f640b28741060e3ab40f38211030a0aea138c6630cca19c42b5835b03462db20fdc7ed0fb63a6c3c241b5843a0c2a071c53d0a7e00d204ac11312c101ae006810509b5014602884e700d607ec07881b5076a014422380e307920f1c00883f31c022bc404a84db09d209c20dac3b500a2111c07181fb0a360f1c7008d7b15e229ac04a84dd00d60e8c26d84e9020a0164733862f08ee00340f1862f1d723c640da8e5f0f6e1f4c2b981ad049e0944787863d12ad07ee0288447076a038c1e3809509d22bc426d801107920fcc70081fb04e304240a3853683f7014422383b501c635ec57884e900b2399c1d18945100a24f4608893e830b06140de40e380a2111c04a83b501c609c41ce83b103f6146c008806b09b60494084805900ea051c6f08685072608641cb427d8cfe37820fdcad903f5097613e805884272ae449541fb81c609c41d8858b01c609c41ce809509b6004402881250212051c1da844700b2004c2b0806b03f625dc4cb864d04260e520fdc4db024a04240a38073088e016426e81fb04c20e5c11182bd128619ec3ef8a4116662512071c06b01c603c4071809500a2111c0358b0907e60fc41d888af1bfa13a402c8883139a36e418382e7041e0e42071c25d0ac215541da809500a2111c03583a301c615fc68d8f0300220e6c41384db024a041402c8e6705f231b40928011017618bc04284dd1ca237f455f800d08ee11e4293852b01d20e544a08251128a0e0432086431cbe30ba1c0c7d50fa61ddc52088970dd90be619682671705038e1da809500a2111c03580e300b203fc0988cf1061209cc13a84db0702106c20c81f100da2fa2071c25d0aaa0254028806b16120fb41f883b105f218bc0718477099e1e62071c06b00a2155412e8b0907620be402983b50ac20254223884f157e2fa408280e300d92fa600587f29613) (ReplayFast.packedGroup 6 0x3b8c75281b10cea1f7c3f287e714821bd452789b514ee2ae430b854504ae154434a425784ca0c4418c831b05a60a3c14881890346026c12b855311aa1fe44a34553818229e212bc881108e22e44be80650dca1cdc21082571c2230ac46a4545948206c40d68881108e22e41a385450d2e1a5421a85c30aa602fc0a082b112fa0af416a86e511aa046c08b8ad08aa72cb40a28c7c8a8b0d1c0d68265108e22e418882d3128e0ac414887f918fa023409a80ce875715f41d58e20878b138c6f843ab85f200dc2be8381078a151441f88791162258449a89250c2a204c55c87b7136a29043e188030d5e1c9428284290d2e1a5426e85b5128628bc25384d301560eaa214c31906360bac2148c568a8b19d42be87e5136a15144728e9111b915162be86390a8a1f7450987e5136a1f7c37a8a410a8e154c45488710e4a1ba4284855d0d2e1a5421a85f70c3e1ab437c87cd19d617522fbcb0312611576498883710e222a43f28a4f04ca0c4418c831b05a60a3c0c481a31606187c032897d0e6e1b9412b84211856384446645538c2a0f8c08943c590fe27f433a43818aba014217cc0370afa0be445c884712de24a44b888ed18de240a17cc2f9116a25b44b188eb12023bec1668299070219da17cce03078a0a6417c888d11f619d41c0c7e507021f7217cc675078a0a643ef87e50fba290454089b5142615145b88ae5086a154c44482f911c9154e0108c8b059a321c5028cf311521e822a2c7e507e726d448c8e9112410f1661f87e50fba26d45098a5b078a23ec4778b8711ad0f1640a8615190e260c01088d8835737f44204037806e06ac3fd85e50bc60f120fdcdfd09b2168420d8795061a06141a3827303f50f1607f8dfd14d622ec26c85a10832106c3ca830d10920d1c1ae8273156506ae01b855f03560f141698ab4878b06ac01b855304ce39920fece5f0d6106ae0d580370aba154c2a283c504da0d6c1ea85ff00aa10fc2258d791786250c01b855d0a8a154c0d583c504da0d6c1ea85ff089610fc17481fd09a50f561938215060d0f163178f5b0bee397c1ea85ff087e112c2698505078a160c4008b3514e230fc4b088e91d62244a1eac057064e086c10a8185060e1e54139810507aa06fc1f9824f170515160d5858a83fb15144b881fd120506ae01b85d90afa17bc2f685fb0ca6194407f8dfd137e21040d58985068e3b8c3cc8812908309b471c41ab9bfa03fc420815906ba06ac6f684d91032003420f41ab8a0a06ac77149bf81fe108c5358bf490830e441ca816705cd108e6f684d4878f198c42041f9806e0d84028856b03f206840d184230afa00dc192826703ce0c1c08380ff03ee0f1c02c806f081e0f641d041f980a215ac211803703f2069440e836102ea09cc18781051326002c28a8bbc932718a412f824e83f320742be8037042e08740cf81850ada0f1c0fc8987868e0dcc1ba8992878f0f1c4c349939126333c74d8be483f320742b68185036a0c1c0fc81530cca0bcc5d286c11126333c5f2800d0c0a0b1c33d8b030f491b4e00581f6899b14544df44cb87a224da211c0510ad600dc21184cd006e2074369881d006e085c10e819f14aa132c0c2837306ea333a211c0510ad600dc21184cd83460684192826703ce13341b083070d8a18a40fb4423884600da369c1a504e61b4c098805906c2110c18782ff099a041470386c48da709cc6fb44cb903a06d426681f8884720742868a6b042e08740c2856d187a07e41a3837306ea29545f28993112507e618386650d8500de01b81f9110d061613a8d80806f00dc29d818500a2108c133856b034606841458b090a0a31446ef8413099613441968d4d0eb629a473583471db1108e01b853b030a108c6288ddf08361b4c1a38ebb02b2002c55946d398a2377c20d84d10996104c4eb8add1a51120e40e85ac884701440c28037199214ec14584831bde108c209841903e6067c2d688bb00b218d475d8cf0890709d408387bb135a136c7728ebb0826106402c8af10011108e028828b00e201bc31a85ad03d62c22145c41b074216ac2398dde806f061401b897105d225bc476867512ca25ac3038c2f108e22e43ef87e514821f0c3eb89b5112e2f4c60c859504a615cc08e84271b6d07f64b2896b0c0e30bc42388b9158e29043e1889717a61d7460c8595023a109c375872f0e6e08bc4cd89b5166a1f943ea86770c7a0b341138254806f061472f848303fa00dc28285830ffe200c3e187d70a8a20fc43c896712da25845a085b90b26165431d8451084610140b98c42806f099c72f8037179d09c655d86b0806f155c1338037057a2ad201bce5f0cee1f7450986b1068e1eec01b41fd830a397c17482710a0a160c40087ff10062cd453887c30fae19d4474896712da258469585b914ae164c2ca863b03fa114421186d284e3120c028856b0342068c0c2828b12ce25b44b085b912da2f643ed88af17b21f6c13384dd04e2133c34983a10fea0f2c59a80948517397c5fc828a97d337b42534bd984ce041c13889ac8517162c0d082670f760f540d18e5f14d6135426980ff020a0164207878500de07dc50483070fda0a2c5534bcf92ce25b44b08de90f7626b41a384dd179e1ac22a2c5050a892d0e53584d4915f135426980ff081e01623f0c4dd0806134a241c1851cbe17dc24186630cce)) (q (ReplayFast.packedGroup 6 0x1b940868be10af229ac3c7487d913a1f944da87df14fa2a8c35681451a561ed42b8485d948229f42e78a610a95075e0eb894490ab00c4017857483af1f7450987e5136a21ac3ef8a7d15022904249850507ba23d4353889d059a35b442b8a630a9e16d448d81d70c0a15e458447e1806e24f23c7c05908261132189c0370b120c4c3c78955127e21244728677057a0b1c168890f119a09940a187e10ff121263ef8a7d103e1bb625a86ec903f0e8c59e8050902b0844459445b88b61012409c6af0ffe1f0c52088010f5a2d7c6bf8c11161a273c2188209023a116463a84048f1f2b3c33a87e5136a1e3a3e8ca7d14821f423f0cabd089201423b5c505094305b4516431395b60c4c43e88b512c623ac6808901059a19dc53f8a010fca1f740d881b3136a284c40a8112862700dc2c483dd10260c4c454895511f623946b68195059a16d42e7867700a21f7c3f28a7d1502293c4da8e8f10ae32bc49081d70c0a124c25a84e31c8a1d5432e8d2d094205ac0b6825f1cd602d23b4c5051cb1075e33b87dd14261f944da8a7f0ae21ac40eb876b074d0c4e3f0829907ba185440f8ac714fa29043e18e8f1afe2a8c57b8b0d139e10c4104811d06261da43b8877f009a017c202481f8c2a229443688e311f20b3433b8a7f0fca1f744da8a130226186440acc8708be05140108712902724fc49e8ac714fa1a9c6bf4807832a35fa3f0cc3f0fca26d43ef8c3d0c2a29fc28287990f8b238c59d890c8f331f0c5208af70fc2273a3c6ca130b051e0602b8e1c8dd3124402c45d595e62b9201bcad9006d10a64918983122104ee56287c4806f00dc09d858b1a6a251a1d5c53b08360a2c03d84db024a1fea01bc13b006e162c69a8942855f29043e1842917a5050e25e8974806f0eac0a186e9006e04ec2c582af0ce900d60648034855f0f744038d370a7609941c082af0c0a1e04145856b0b5a16ac0d181a1197a104c02c806f014e3742157c53b0fba284c13283810d621abc1a3834f06a21414157878d0b6a0a2c2b581a303423764209841900b2175407e8798855f1414132838105a61f3429d828b055e15ac15881a3034229ac6c38014900f1f7450987e5136a07f42c188070f1e258a403c7dd1426160c1a8834f1cbe0f7440988150f1b1f7c5208d310fca1f5c41487dd14261a54349863b080e0c6c2168a8d0f161e3437788070dc920562dc8d35127d204e3f289b512be1e3e2558112875700dc49386e9028604ec46d86751246182c1c087df0fca1f7452087c3136a284c35886af0a0a1e3c1d587818abe178c5fe43ab8a760a2c2b581a303423764535878108260eac02c478f8c1622547ab8921036216e408988970b26075c38784270e561012374c143006e04ec1c0878f0dd219d23e6c55f0bc63552374c6e90fba284c3e68d1912d11f363ee8a130f9a3ccc35688130c162442409c60b1d36239a3e6c7dd14261f944da87d70fbe29044c186b10d5e236442d881f112224441298d2b0f9a1a54349863b080e0c6c2168c568f9b2444448881f10b614ec2da85cb0ad6068c0d08dd90826016408689948f1f248c46d89050c162822374ce5f1df617fc37486748eaf09ec16388e70b722392387c40708be1f5459a81128dd3397c3ef87e50fba29043e187d71426160c0fe8983121e216c40f8891122209ec5e98407085117fe46d8a0912090abe58b85ff03763b22045ca8114822b9404589e8828700dc09d814284af24644918ced1241050e2c58d351e0904ee01b838104ae14ec2ec813b028615ac0d181a11bb2104c02c83e7128d050e4b889290bb214ec1c08903062e15ac4b788ed12060b340c48a368277095c2ec853b006e0e0409d856b034606846ec8413083601640a187db04d603f4053866901321ba43384143870204ec12b85d90a7615ac0d1803703423764209805907ce050c46f81a10a76068c2ec8dd90826106c1328757057a0b443c7853b0bb237642098059014e03f41328b4701320abc387478f9c221e3a3abc53b04ca068c2ec81a11bb2104c02c841b0cee1f745098757142e1acc30285050b5a32f479f806f0f3313545a380a70262026415582908eaf099429d85d91bb2104c02c841b13160d1c2ea80fd014e02645a382ab1c651c3e29d85d91bb2104c02c898b0836175405380fd04ca1c3c5a345d580da1752387c0990dd30aac61a45d580de0b4c55341439bb2106c0a186710aa62e4c5ba87848aa72dd43f643e781662fa21d5c0fd09a9050e3c0826b1cc904ee01b82570bb215f431c8381027625b40a18934838b1be43c883aa828723fc492831711d214ec2c785470042050c39f8b3507a2154c1f388ff124a0c5c458883f0d6215dc3ff81c514821bd41428dd519d61a5408d84351a2d154e39f89b113d1050e3ab880105da1ac40ec8b7e827700dc12b85d90afa0e0409d4139828604e209dc5530cea1f7450987df0dea290429d85d510aa222447588dd11ae0c5c5b88725160618142d681d90bee0bc43568ce902222cb4387813a8bab19d429d83e70ba917fe0be8b168bef0c5c17645d58fca285c4da80210abb2ae447945538a76246446d88f107ce0b3458186768aa310d47ac4545859a0b4445f43e78c0a217209cc13901b90eae1f383e90856120217cc5090d69095e17c80370afa18e41d5896f125225c44b288ed1272) (q (ReplayFast.packedGroup 6 0xf1a211c5ef0bf603fc2114c438a7618842ec85ad03d60c4a4c5c53b13152ace01b850d03260e0401b8ab30d86198c36286450c9619342b586c50c4e18843148b9d14d6310c637c21d1a752e7626a853504ef051c08f827682c30c445ce839502c20e42619c14705592ace01b819307021804559857d06d60da46218bf509a612442468c32988729ac27484e50bde098452a8c3498771f744c88be9978a0a744844b9d911e0c5c6eb46018c4217643004ab383260e044e3c4e30c2f135425381510559180629d8ebb07db16b465e856a83270fb462180370a1a064c4b683ed12b200dc1b08600812b106404a43ed95b6064c4a18193006e25b44ac83ed0a1a180636286170c4230ec3db43ed832625b44ac803706d60da45c18b9d17d213343318c6f12c216f41b38913124a162447481b318ea23fc30083cb07da15d463d87b68c032e0c2c4848b006e13343318c6f0cca189c5ce847715660ed4205865d0c02271c10f8e9d1e1201c263ac3171ae531be5f0898a987732744b046178d8a1b0c302866f0ae6244c0d988e88327185c49e8adb006e185c0c9893f187619d428689cd0fbe1f9453e8a410f8626d46378c75122a33044754c758a1a35fc57b8b0d0312137418883f709a60e0c20189cf0c0a1afc332828f0d4d30ee28686750fbe290461d84dd17ea192c248848d132a1b142698369186531be64e8caf11d5185e01b8c6f18ea14342718e5909a624bc692861706c20dac5e746178cea1f944da88a510662ae41e886050c2e15d43628aff0a0a323c4864cc18fba26443f289b5058e12ba63acc6f006e2a8c28684e3145e39642698d2518ea0d8408286c50c52189c61c8d71193a1eda63ac037154619d43ef87e518f626d449b8c75157132be4e686c5122a181459d4c9d8f3218143624c8f93722cb263dca4115ee13743cc8c758c0a26545e74c6f806e064c28684e31cb2134c4988d250cea1f944da8ab90c0a26543628361179d3166166885698af298444c4c51801600343c44c1986e23062621cd33134617cc69c4c41894e2134149819d1bd930ee57b894498731814314800b0012003455c87a4986b09dc0068ac898670ed420f437786ee1b0260cc66f0d85305628684e9182705ac29a4be989de2fa2608c373146e01ba5fcc66f1b292fa626a80f917b33b7c5e7c4d5055a129a0c0c541083606021f3c05307cd2f0e332829093270da44c94bbd86c2285a4cac36b0a2e1b120c9c0370c4214340c989950b112ebe4da87d70c1e15cc114863c96db07ac5b689970fb1270e5d089c2866313b4351869f06621eac224843f172b3b0c2534b898eb21cda5bfccfb1c912db60f5818496bf041c0384b3d815e2b5259bc5a1030d02564128312806f025401b858495e30b0c14f4add824e04a4148484989ca123c2974095812a2b7401b896f0b1223b44ae850b0a1e38bc12f8af1128e212433d4af185a20b1c46a891702da0d8c7974aef897a35a256ec03715ba39642c44add812a251a567c2731ea51b26139830c8ca319443648a7a848b09141844ac584be18946d44ab38c9a097c1308b8300b2102c23b4aa389da2bbc6c2869f14f62e540918e49094d208625c8820951b2f843128c3a94f337f41ae839494d3003c05b4a61810601f466d4a5b87a230ca516cdfd10fd064e2ee805103251c2e2df870b046521f6038841e9027150c4c587bb8016189478f47698a82106c41246c9825214d20fdc2750f7636cc00440058a82106c4c5800500d5064e248887c812b2b6c0c9803712b216244b68095032607ec4b68037145a191432985b512b216242ef8be10bba1da449288e914d605ac3aa84c311a21b2447f83171add1b2649283390d920e641ca8913057a0d1c73c8c0c8ed314144ca41fb832625b401b88e912b2204c51685df17c2177453581fa812b02543b489429027025428289610c2a0ba43cc87b7170e296a04ac9610c2a22c441f88130d5e2cdc04a4a5b92c222c443c87b70ffe025430c8c8708be2eba516c0370b1228b402886ec946f150c1398c38945b064c4a149b19ab6269c42ac4131bf91f8613a87ba88a718741e98570862737b445d41e983d22e220c9c0370b120c4c0c984530bbe19445f08ded0fc107ee07f8329108207ea3f0c4b50a72049c56a44538326014401b86ed0b11064e56d819286ab00245f241d788a615c20c9c037127a237c0eb80370626162424987e103260af416883550a1e142c4c784930d5e1acc3028347145a13a40b58755072e130c12f8d0e86ab124c3f086750fba284c4d886ae83270c4c01b858909261f840eb86770fbe1f943ee8a7d136a284c551885513fa227453f8aa50d6618144a2885d032628b40868c570dca246c4be80ff06aa06ac4844a2d97c2357250ec62504be0d746d48394942f0cb4133887f86120c1c07f887e83af2b6c0eb4845993a1ac41158235039d1f862ee805110f9075e0eb88de8f1f150442241d78cea00dc2c484930fc2141418987df0fca29f44da881f03ae21f43c78abd132a181432686230c4a2cec6b8891502ca1b224fec1b10c3e15ca4dfc4350a9526c63028995892625d42ef857892eb0164459c16b16d921fe0f5805890fb177420984e508991e3e3ef885d0fba284c3f289b510d629f40c98aa310fa1f7450986b10c0a287444e87e5136a2154249850912fa) (ReplayFast.packedGroup 6 0x26d452087c310062f4c5248594851716e449f40d1804e02f4266838101a20a2c2f28a6b00f60d2c70d8ac88697009c4ba80d107020a2c3fd89410bca29ac03d85b50a76246c305857f06960fb43fe847918250fb62a982e1075709a45d3434b85c6131405681690695034601389750a7615fc04283810cca1a0433f83ab0f021f342b581a11bb2106420983ed00b201cc0378add014e03f46b580d101312b2617087cc851714ec2b5828b034606846ec841907da2dd403743ed8c6a0fb24bac53b0cda2d1a266c0bd099a17e40288975004e19ac07886bf1c8636244e584690b0e20342608e0492eb02f426680270b0e2d3426082e1150621243328975157a014c42f828f042e0e441cc8d2302da059405b82ad00222b225a6c027017a161c2608a889393283c21149978826139426944cd817a009c2c384c11e0e009c05e858709820b8454188490cc619944ba8abd051e0674108821f042e265c2d685b107220e6439e824d08320594004417b8012314205ec027017a009c26689c9128e009c05e817b1289214e05882e3097e214a0bdc027017a05ea38fcb4d0f6d0b7628080b1097e35a442f8dec82f7009c2bd893d02f6133216bc4c505b905ee48d80270b0215ec0bd892b05ae1644353c8df12122f1447a86a70e3e231a2c8c581010a0b940b684c501da14dc6b581550b210b5e16b8a6d87a220ac44e886511be23d435388c7062e0b2c5cf827f153233342e7873b0e861e844188a77013a045c25680d885af0b6c2c0808502da131407680ef0a66032427480ba82f705ec16b892a909f05b426280ed1ad605541c942d787a2237c48489c7162a1efc4da87511006213c606417b8cda0b5c603826502f619a460585411e75265648d893f121224f446f88f50b7a31d2266c4cd004e15ec2c08995017b138c51784b7017a30cc2514995932a2514536892a95670cdc68f4a6d8c8a2ae43db8a7d05b619b449f893d1afe06243538bfb16c126564ca89f3928e271e536891a932b251c322892b13e62ae2427c909178a12b4152473f98b62572322c93f0c2a251a30bc4e50816134a266c0270cd6312426686bf0c521914028873f0c2e13ac277836b18691cfe01385858cd61afc31484cd109e312215cc217043a0e520e1c4ed0571064e4e386c482f3124455e41619c8626520a1c2bf11fd009e002816102f2064c2c283810b162acc72188e912ce25844a18bcf09d637b40e181430346009c468891301860b140d98a3f1d61070e4b3896112da16e430389251c7623fc3fa83170e7e2cd45dc85730386072413f4ab382c223a4002858b02f2064c2c28381006e25844b38943130e244c0d98eb10f6e1efc52087511c76050c46887db81860b14150419395b216120bcc58515b205842c28381006e05e403d898909aa134c20981930c5a2e0c08180f90fb5064e01b817909a6104c26a898900f605842c2853b15661fec07c8193170505e60b0896d0b0a14ec1c08925000a00dc26e8b890c5618b45c1858b11d227340bc891319b615ac47f8189057e2a625c4c1610b0a00dc5c48bcb132a2e0a5e5c193006d2e2629d882514d51f6e3ed8059033e32424d5c74b13552ace7438c7b170526fe1b4836b17051d5e33186be8d73068c2b54161886205822ffc46f083d10c627382b884f710c44df4161800a00dc0b0827b139a3a5a13dc675006e00142c5827b0b0a058469a89cd07021f7c5598a410f8617fc36186630eae134c20186b9127d22ce44b893e8eaf13745c48a6a8bff1f7c52083471b121d5c2378bca87ef2f4c49f427b806e00142c281610b1617fc1c089cd0d8a1afc4ca83470cc619941fb84dd14d61e0413d82bd1da10fde26a83f7055a0dfc1c18bc28bff17fc69a83810d7e198c3378c3f187a1f7c04588f48bff27342ff46b98b72305a0b0c0370b0a14ec0028ccf070222cc31681611ae205e42b58e2517ca1ae46378cae97cb161445980370a76333c31681611ae205e41c0856b197a265c3028c8e82c300dc459862d0b0a14ec667838102c219bc35c8be502f232bc2b58211042e067c0d1899700da30fc08187df09aa290426e8c3a97cb00244498be5198219d20b0c037116618b42c2853b199e0e040b08ce682f31fec2cc84e91939058629d8669195e17946488211042e05e40d1899700da38fc0818c3f09aa1f7c26e8a410d2e0dac0b04ce780122f9433a87dd132227343618893068e0b1c4d44cdb8a7615ac65e81a30b62104c4ba48b3806e161429d80050b16333c1c088b3070201cc1f685e5195d22ce66d87fb0bca22ca66dc53b0ad616ac2d683ed0826106c1088c7b1685333e3158419104a332653584d2995f29ac6e384d2993b03e426b4c8f91d619a471f8a09122930ee0b086968eaf1a4c3ab8c3a8bff17fc49186071241155e3338557051d0fb629d83ec98f73c7c7a6806e9567244466088e684f71a4c2da875704f62acc2b54b898d2616d42b581a31b75209620c88249567068c7508e80930f19bc1b386c68b0b00142c2484f86d6108e0068c1a878f2e2412a41f98c52064e1b486c4800b00142868036800b064c5598423006e30640028c7b078e07e42f68645109e261c36243c7878e00da63dc0371566189c1b086c4800b14ec31085d91aa200142d6898b03e63c04621c3750fc201b2211c0370846310c0fc83c786c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a745d04b998a7e2e62122c2450619306e2de88fa982309cc6814c059dd2044a1e4c44907912fc629d8b3f138a13625f2c41909b1271607f87fa80d729b40058ebd00d51ff630187fd1389145e28b8c42955317b45544bc780a6068c4ea432d84ce0cb46ac8291034602dc0f34bbb9af21f625c8c53b0bc6104c79b8ddf167e3bfc20484db020e37ba5a7c267065a356414881a3015a0162573c56b00a2159a542cc95001a062c4498a8517211d063a081f695b719b413682b289e315ec278437586ea1b0a56ccd7115930dd4035437386e601ac0bd8a6d94da09d40838ae680d704144eb806a86e70dcc75e8375001a2d3a035c0730a2e310c20d806a94db18b40f88bc70a82106c2d943ed898215fc34743798426143c28589ab05c214342bd86450d1e2b24291852106f2097c1cb824d0cbd0de631b837907d91dee109850d0ef603444dc49c79e4a24524dccf23128d1dee109850f0a1614343bd49ab85c219b450182651c520acc2918c73154d20465f0865c8ef71914170842304be1dec3368a031c52148c1cb477b9256251c282877a8f2f13146b5477b92120f44415889d181a1dec4008797166a15d44dc84b28c8b160426084930d1e350c6b344f18a7634321f6c57b05c227c432c86650bda0fb42fd40d195b213c4068454784d201ba279c4c10afe00fa1f0c91b10221434285850f0a0a151c273869f0d46088456c84f115b613cc51482a7088a0f844a384230c8a26ac26084c51256303c17b866d05b60d8c62549ab940614e448489c702da1ad44638801058226aa01fc03f0d0d265626087548a8f2044286850b0a1e09e42a3498b8982124c3f8c0411acd03260b682e5098a131c0428d6b01de03b4064818b0176097c1b18cb68a8f108c4a28f050a8e24f4665857b1316268c3f8454784be151c4ca8a6d02da0b942628397010a0d8c6b54a6d94da0a924cac25f0b0213045dd868f0c4a0b6c4ca403f807e1a3a5dcccbd0b592bae1b48d90898f0b942638a968f4b0024006800b0f49204610989428b931724408469d8d3a2f2230bc6390c2d0cbe1978bb886830d045188e0895d32ba45758a28853f0a7c0628e5683f7041c0fd4a8f8a762a3a5ecc66f1bcd008635580208b8f12dc2e345918b22268a328c04f0ca10a36040828c83cf099c0f3469d8d3a385a4cec5a11339006613c801883530d740d44bcb893a3c5a59ec4b916792a360298a8c978f18b46084ab1956226b25e2c5f30af12ee61328d629763150c6124ba789da127a22dc42508b52d0e03b8dc8941f109420245fd8d7a38b2218c39d198d013e110804e854f10fc2fe42138862084c01382a705c2268c4f8868f0cc619942608a0f157a13942698f03087e1592507c28f0522068c05b8b428b0b06846ab42a7804e282c1098945054e16145078ed71251283e1538585128e009c4d18ca2854f161401389a30cd603c450786bf0d0e1a241b484c1057a0a9c3158422854f0d1c15389408b0b009c2c2898b934614ec2ec8ae313161594260849307b60ffa2c2c91b004e268c2c287f1928e20ac44e886511ea24244e3893f0c8a231c3f882c10e921d2c54086f5100227a42fb86b502e2076c283850912fd2d3626282e30d1d2b8e29d85d90aca159c7818d08959314ec2ec85650ace3c0c0d181a11bb1272679b8cbd0b61084e4a2893d0426246a4d1c4c518c9084e4d18ac9004e250405085c5128e19ac07886bf06d218144e4846f09a613744f882129593268c0138ac909821a3c17280410cd603c45718a0f06d228d468383fd091200347754ac9969a25024d1c9a3127a0b6c6cf82e105ca1a9c49549a3804e282c4d14a6d925629b44a349a3804e1a3c26284c10b0a0a964a3882b113a231c484892b138e0f44061880d178a0a92406c74d0e9626d440084530aea2ec44c04727843a016205bc08f024202da1f8c339025e2f0a013c431004d03461f88c6d05c213cc19d87271c1a268c406821f19a2034414743f18682268c70440d1812202da013c02707e20e0426680d08f031f5432040d1817a009c1f8857f159203444e680f1068e1e044a088df13c223d45c482a79256231c484893f07a20a9a3c0c0270afe19ac3c04b89857e0b2c4604ac9804e0fc41c084cd15911a6e262816d05ca378403a8d6a87e31a6c1f88b88936f26dc4d443f189c61bb41f88535145e051c5ec481f903e13325c4c69b004e138c2668bd91a4a33f234dc0d1171202f44a2893d1282171448d88f511be31d4484421391ea084c18b869a971327345644b4f80121e225a6c0a1128d2b2606880bd1e0929264b4860b12e125d64ab860b12b91ff622586028aaf096c12745298b8a31d2068c55701a20e0429447cd8a7e30122abc0d1004e02f42c384bb1e0e034401380bd0aae17e43e5c05109991e3e79a895c8c2f397c30389648aaf02f42c380270a5201441dc83af0c06088410f8b4f0e7a09a460386811aa914a601384cd89c612dc24f40d181a2009c33584cd070202f43c780f10d7e3624234846f0c2e30541708a83157a01642698557034614a45f8856a8f1f0344013866b099a15fc3c0c3810d7e18b431583d90f1e19ac5078c1a8aa7002c5e343ed957a2b741c9428b8f9615c2068c94501a2009c266857f017a0a2a1a5c52f08ca10e424a428b928e24ac4a08e5f0516246c49f8bff0f6e) (ReplayFast.packedGroup 6 0x2a143378892816b143427180f1139a208405a88d1126a244c1ff88e8816b143427184d3038628bc07880b5000a07e40b080cd0c4e3c5413b8b9d179e124432780f906d601641ca833701c9033627184d303261b140668b9682c307e41b08107020a03fc7a386c50d860ed421f40b58a1a273427184d3038628bc0788161016a1a9c15684b9073e2f3c21d8f3d1e2a2e5c55e86bf08ca2f0c1c18534873f3b3c12b8bef073e22a44af88fb0cea0b0c18b8cb1105a1f7c3f3820b0b9629045408a771eb236ea1cfcecf04ae19d43ef87e514822a043bc89b51b76315c4f682c3062e32c44168acb19e6082c2e087a0816b138c2698a2f06c2041c44186c51e7a11bc319849f094e0e7c12084b9060e0c9405a46a789c62b545e5849e81cb2a8c26a86c50c4e09dc5e784a7093e03e467d80e5068910fe3538663087d067e29f819f0acd1a9e30286271872002c0bd8d710f6e1e643e7434587260d141cb469d92b624046b688ea8d3725844ac85bd12d9145664c82ba812b14543158419012a136c2a08b5e8ad32c540ca871e8a2f29b428b879d111e041c2b4467f8a76373a322c0a50949156669285af1a4a15642d9400380062e9a198c4ed06621a8c0018d0b094d17b62bf89f481e3138c25b850d01e228d457c40b5996e02d22b4c515149913c6335836705b61e7a1ffc3d103660b140618a3f16290f865d5884c878316d42b28eb886f31d041874213934613041ff41fb83d6177c2d641a9848a07ea0d2c0c90a1a084c335883481c737f41c940d18c0a203a064c6730192038c1f0821311ea142c17080d10c8a0fb43bd82a481c7032426081a5152e131c2c0849305c2262c2858d9f1a0e038a0d2c0c9034a099c56f832505c206a471283ed07320a4440a816d016e0c320d2cbf70192130450181a513720d741af834709820fb415e83790a160ccc717800b00120d54612889286f30d741af83471a0e28d42448b7d001a002c0048ef0869713044d187f0847b08ec18341a58d3a06944dc41e7938a234a0d2c0c9098215fc4d18687008219940d280e30a16143c6b3848f0a4a37f41ca83070476083c36940e3898215fc34386650cc621246fe83c101c60c1c07f83b1103a01641ea8d1a834b2e44516414b829614da0c2c245030a09cc03740e38ad231e440e869a819319cc07180c907c223d41bc877b1235032607180c904ce2b7c19282e1052206941ad81e7047a096e05b8815061908f6042834a83cf0b840d2835b06be0c9456f867f0342068c05b8a6b03ce136478184f0834b0c944c2839302da02da064c0e301920d7c1ad835d034a021412d41a58af6108c28580cd08de1b545f985ef0bf629ac0b58c92819b1234285865f04c20e1453585348193038c0d2807700e6032406685ed0cda0b6c11e8a590fc2033a066c25f0af6033454f82471bfa29e4183816b0cca17ec5e88686834b038c35381a50af62b8c31b850b08de1b5454f8bf31bfa2f342fd46d584c23322353c0e3019a069604281a504b7096c2f6c92b0d4e24f212dc5910a1e18ba0d2c66d04da0b6c16b8a59056632646cb40cd999615ec4d180cd092237f42f6865b04b6098440e81a50d3709cc18345ed892237f42f785fb0caa29ac0b580ff196e04ca12dc57b1746096c2b340cd8cbe196413085ed0bf629ac6fe816b01fe04cc29a85390726294405c80cd0a1620da340c6650cc607c44cf44d199320c3a1e0cd4909a90e7e4d681ed03c622bc037425b873e0f02071c67301c60f84109850b0a1e23d44d5825a854b247c49489230142249a12dc2130a1e19fc15240e381c6142c28784d10a3e1394535842304b629e2268cba11372038c285850f047a14142688c0f0cff0b940b684c5010a35aa317c2e502da1e5a268cb911bfa13441338adf05c206a40d18e2505220164093839889a3038c3178b911bfa14ec287850b0cca2fc45168f0309a20d74186800b03d6310a317c53b17e2106c3348b9904ea1fca2abc16b02650d2e172884e847b280c1ad82db0a460e5c56d823d154d0cb629d81eb0ff616c2071cbf7137222ec5fb80e30cda0d2c2728a6b010a1a6c19684dd0cda155c1a3862e8aaf37f4332866307aa0c1c107881d07221a042b3434b8cc6135426980ff1e0610fc33f834a887f30ec2b2843f00b1038e45d8bf7010a155c26e84e501c60d1c1ad869b0c5e0cb617083ab065918be4a28b8f1cbe1db431740e38aae13745fb88bb0fc2038c4a2894711be397c484862f0daa1fd2317c8b31281155e45d8557068e0d7c1ad835d135a2e6426983b51de1155e4d688bb0c5e2fdc6258b9909a6155c201853d1a3a1f3c3f580150fb21e1430385b9170e39342c94557935a2e6433484d509a61fa40df8267020a03fc18289a500b221f42ab83b4934b015c21f89a4989726b407148bb97ee22ec4dc49c5919e028446548bb8a762e445be807b0782271420c84950a6a14bc45d816b0cfe30ec02c48bb96fa22ea4e2c07b135a14ec6f789c509ad2df65c8853b09d229ac3fd81eb1dca2df2071cb9904da209c29e80e31c81310e2d089a4917701ec4d6853b1cd2135445d8b99156e0c142f28d46987f013c1864c3b8ad2087c2b24c35938e245a438cda1120520de13a810700120264122812d1af91bc641b887111521bc2619c83310da22943784c25836600543058ca48d3b)) (q (ReplayFast.packedGroup 6 0x343b28037170638bc1aa86750fba284c39287e5136a00e403c8033002e2d5c35983770b2e1e9425a875e81af0d5400a8b83031600340058c950012035a16ec1b314a5035e15e82c705ba1fb2064cbc9134217a200ac3fd066219ac34380150afe280c4f087a506aa15a444940159e0e223c0058009001a032400a803303161e241aa84f1032a224c31782bf0366343c06b8a6516de1fac19e821086630ff40058009001a032400a8e2f0662268c3478d0f057a0b6c1aa8893018606cc150874d136a2a4a198ce2f07fa002c004800d01920054198860b0d160af416d82e506aa224c6878423818606cc51f85728663002c004800d006619b4317800b0012003406484230eca0cc41c0873c87fb002c0068009096e1fca16ec36705610326064817b800a3132064c3550fb2224c0bd888f07fa16043d2800d001600243b280c905ba15a61ff8d0e87fb05ec44782e10d1e313425b80c882f705ec0d28c4c82f71f644498355057e002c0068009007200cc3f881b302f61e942c084c709760ff42328d0f07461e240ca80d70a9d05ee3ec8893057e0f441ff8d0f05ca12fc34785690af605ea3f8c3550fb2224c2808d0f0fc20ffc3d247e1897629d23ecc00d0016002419f87f282d313040b4468d88ca1a320b4c5810ebd03a6057816901d11f3e2478c0087f3124c1fc47b3934633ec3d5c2e10d1d1e7e33185e51b7904c609885028883110422385348f3b12e465a4401808210022c8c665016634ba13ec66d134605b42c8862f00ea09f23ccc2c705a2245c46a879784ca28923c6c3b7094e013c2b547858cf626f46bf477b83022eea3b6c62115fd1d9e450800511711d1651486a08e83127c34f86a3089228a21c0c38109991cd60ab80ec8dfb1bf43b343e1896e2b52046c84d011a0f8238fc9470ddb001449d46db985a245236acc1d12e11b4e4a489510b7a252a322c4bf0c8917a635185e914611b1e5858916879f068c02c41d3879e25fa06bc7a90f66264436e87450542074c06b82828d4f0d944e543a18cce0e82327ca110ce918ce4a8860f929202844a64553800a00da2a8ca7d0b7e290457b8b0d04f60c7c3d045478312153a28bc46908ea14da286c0b300a60b8461b8e1b076e376c25344658afe12ec6f1443f81660b8c25f8deb01dd0a7627d87aa844f247457288f68407241457288ee839b07341018ae912d9080e101898d000a25ac282878c84070734282800515d225c45a28962839b07344b68203128507362828005044e25c44b18969039a256a113c2030a0a089c33a87dd14262fdc1fa4227800a251a101c4e7138507363048b270db616dc53f88010ffe200c52b87ad0f861f5c2a68d5f13a218ec0e6820308a2283c11383c6800b00140d2829c876b177c437865a873f086c11083948707068c2b34377801a154a14ec29d000a250a14ec29d0cea00144848cc111bd0a7628689cc84230034004800b0f9d070e31481088333183c0cc41b7842207da0ccc1b70ae5064e0cc829c821319bc1bb40cd92822ffc4954005800a03342868e58820703f467240f1911a320c44440cd8a1a001451784b5019a023c56a40cd8206143451780051a6a070c271898900f6042407880cd0746064c28684e3000a12d451781470a65064e0058acc821301cc316810900de150c0c9427791a6240448a82cf160d04260398a6d0211064e02a805310c2180c20d8f3082070014271850d096a134c0668b97091214ba066c6ed000902d672181510d8d02560d08d408053198c361402792d223f418b8922800b02d40148621004e001428680f109c628bc4cb898900f60e7c35f81931706198c77085d918f500a628680b5004e265c2718989092a00a40398b9c805302d4286899709c6262424a80f1000a28bc03d8b830c5a00a429d83b4805302d4271850d00f6009c7708192804f001405a80f114da02545648b82800b143405a80f109c628bc4c4807b09a6104c0138621000a0e7c35f866300520e0c2ec8c7b04ed00a60fd8312804f02d428684e300f628bc01480cd087e009c08184e3087e02d428684d3082601ec4c48a2f179e145c31684648a2f02d427189890a1a134c20984951739119629d8c7b0ff6158c07e8547152110fe05a850d09a6104c1898a170bca2a3a066c029016a1434271807b145e0334013843f020732bc08185e5033e01b221fc50d019a009c05a80290a76138c2698989038628bc1568ad5097210fc31685991ae2375c4478d0f0ace2bec167818914761f7a21fc50d09c6134c0668a2f055a2b5425c8029038602d44c48413092a01ec21f86750fbe1f943f38a4115021de453b8c5708ca00240058dd7111e343c00a8d3116e22b94167855088cb14ec24a83b4887f14ec6b883b598f630543fd40cd8a1a02d4014853b09c62624517831314da041406681eb0bca1e9444782c30b5a19dc1b9c605160500a605a84e3131214342698413092a00a40398ac91739039654a893680d72ae448c40298a1a02d427184d3082600a45de8382805314342718029070602d2014c0b50a1a138c03d898905d229b40728ab100d6145c1b980cd00f200a400a873506a90e7e03d84d309aa104c07c8be11d0d0e0e03d8ee1179d09de5dc856682c3068c64840e58a1a02d41898a6d012a039456c40958c5610644e9809481cb13b42f48f5c819b) (q (ReplayFast.packedGroup 6 0xb846aa866515ba2af4030c39905c60e4a013c5e1000a04942f287fb0bb216d453580b900c234d40c181bb0132009c47f896d12de249449a8ae50c16222c3fa40278bca29ac03080b90bc202642ec87fb024a060c59e81bb000a16d4013806d01fa02a45178ad50a0a148c08183110352080e2a280ba83531f8c5ab8970804f17945358061013217642f087fb024a02e40c181bb000a16d40d485e514d639a413580090a76009c33441a99cda09bc61e86750fc61f7c6238a410c1606a410182dd11b509ae5358848813317940928061030602e42a98a6b000a1fec2f1853b07ce02cc2b1809900da09a42c287cd052a19c409182a9166e136204cc0b3000a03f41358b751aaa02641558670837716d44b48967124619d43ef8a4115ca1a5447e831102d6164408187cd00d9018605c85e10bb204942f285e30b6a06ec030896912ce248c20485d511f9102647382c705a224443cb88ce80c302e44a181bb0bc204943fd85e50bc616d4204886500c11026002892912e219d43ef8a4115ca240c3cc88ec80c32bcc4a2891b0b6a1a4c3058d3100c210b45c540618c1604342da882b00c22ecc41440618dca19d43f287dd0fae284c31d880b0d5e018435841bb8bb206ec4a041ef81fa01b20ddc5e1000a02e409287fb021a16d44a1891b128a251c415889d0cee182c3ef871514821a4c6988e5c823f16140538290804f07bc00780b9000a17842ec85e514d604943fd85b50a7619c40dd81870ac606847368eb7004e1664126824109b2048c08f8394804f00140138b3d1e09009e03980cf06c6093c1588251057a19f43f187df0fca009c3eb863d0c1624a40458902835300944778b9311ad060e20d83b706ed02e62f28a6b0172003c3f881a481731fec05c81a501660f8205cc7fb034a2cf41f087fb024e17945358e690bc6176405c8d11096e38da092c1250a1e142c3fd80ff0bca29ac00484d90836178c6fe8182824b1fec07f85e3024a37f436441258ff603fc51982750bca1fac092806d009e04bc0d441258fd6106426d8125020e0164204806c84eb09cc13a443f82da130c29843b1876201b2171c23f1c4909f66f287dc82930214075c2e502da18bc39a827c81a702c417184bf010a10fc5b180eb02921914069885304d60efc3fc87270525191607582e3097e2d8c0a4864501a5270e0588eca851b0afc640403383661c843a487b70ffe073c53789fd00660a324dec4bf0d1526b619c838e935713b41f049a5896e1a3a276c4cd09c62dfa124c1a5173613b45d041c1849207024d0ce4f071204c471b41e783ce23524cbc62b0c5a00222e3c4b70b8e1a2a3e2c73f0f89186e30d869e931b24b447088c907fe242a0c5c52714f6062c56b498b80ea01cc31b476f86d60e523acc24d0729062e29385f30316176c5704745861209140384689869a1632293c69f08b713ec3a2418b8af617ac22d818b0cc61a241c386a0831717ac2bd818a88b717ac2bd866108b617ac2bd86610cc61a1c293869e88b72bb43b741dd83ba1cbc3ac845a8257378402a812b1b5926262be8aa88387070c44947f3843628c2195c25f06d20e5a11ec8e50b7a238a107c44b009e1fca05dc8d7059e30f415e80ba82f709b41c7817b041e0c1a0bdc26d047a098a05dc8bd02da235c05d8989072e0e4c12889890432098c4dd8e19065605ec476432b86222624473802511b609b419582b311d61a043058e9911c926261b3835b11da009446d40bb917a05b44bf80bb11be12e46ed826107320e5c027836500121234179853681a3034432e40bb82da25fc4c4800906ca032c1c982b11316130c25c808501ce04b405d800f0379262e0b687551c3d26260b6848d0a7212e446f497f84be32ea449c66f139a288444948bb82da130c29c48b389ee1aa2457c2c5194d224e2888008911f09a4135806c910702b416a8290814f029c03641858a22061243ec0b7052121be29d85d918d1217e1c98399047e098a0c2c5130011060e0c28245030609d613a806c909f12dc01f467f897619fa0a6c64b0a72053429746258c46189400448499b8e33f241bc4b50e3d075e30681d70c7520ce15f8b4b144626a2416c317173d0d0e1b68b5a81d712fc17180b101d50a761a1829d012d203e4998937014224ba3f9c30907aa049402c47f1896e1d942518cb50fdb02a403647eb80f626b403646c983e61b223ecc61f069e1ac23d2c36b0f130da4004425784ae24923b2cddb1c4d1d7e2b3856503461d361df80588e7b02cc2f6c4f9094517a610f81a6885310a44b5401f803e20ca2cbc665051d01c61af800880df18244b3406d80da01c403780088ad31124253415182a20e3a21cc4390b5513c62ee84910cb113266fe835f072912b629a85330926132217ccce905f225f222fc4b51971111e5098991181a12b463143fd9bda2bba1bbcded17290d56335833194422bac00485111b250c8e0d2890a84b72d346f880b110be376a106c4650bd9062e34f8565088e1dba0bdc66f0d81025e35184fd17bd01e6224849e8073096c1484017893e128c2248630801b0a0c13f8119041a0c8a005c03b03890026006800b0012005c3f94037858e319a019caa50c3a117c2bb4017802a2e0c1aa817b1c5e19d43ee8a130fca26d4006800b001201e400b8725006614242558096806705ec00a80090016) (ReplayFast.packedGroup 6 0x1814112824d14fe1ac459d81450db6035c04e849905a61b22074c97302da0dec07484a10fe2208413084dd05ae19cc4b985b50d22034c2c48a450cb61bec188875885af1a441bd897301d2208425c8db9091a13743f8826103f2002433f831105ad03a64b986730b6a03a40c287cd84be1f32074c5b512e605b4282837b097219cc34886d501a629fc30280e90a7215e46ed40e989721244249848d0b12021432d826104be0164004815701d11fc66ed88208f9b0bfc31487b18926162432d47a794aa002204ec31f013a291408b8ad28f2f045c06f47358b9e17044aa46fb8cb62fcc31b42d781a629120e5c37b0d22072c4b98041047a0cfc36d87270b6a0ffc0728581092605a41a584730cb1072e33986910d360b94348869b0396069436941cb92e626f4336846681c309846ed40d781ae25542e886f081af170c2de8c3281a70234069823d05ae1a6c16386db0df6099415e87b117523ae43cb836715360acc0e583370f4e03844bf873501ad038654d80e11d95072e1c9839101c209840e5479781a60dec06982d70d361b5415e808d0df608f416386db04ca1e5a3d8c2650cde1b541bd879793861fe40c48311016219d43ef87e5148226d434b84dd15de129c74983a31b051dee261875485af1bec0468eb9098e021416b84c501d62fea37dc0d3011a08f424c82cd0d360af415f86db0cda26f41bdc93f0b7a24f2072c9310b7a24ba069c08d057a23ac0698901057e0b3436d869b0cda26f44a240d391d6023475c80e50db60b1c34d84c701a62512072ceb9057a02341bd869b12c61bec36a80e50ef6032c6b8816d12fd1dee24582b1035a3c42245c36306ca0022072c0e5011a3ae41bd848b08ea1282245ceb9091616d43b7c6590e83154c36946fb9d720af404682650b6a19bc1b38ba905661bec03b87358c4e1a3a37dcd651ae21b1419584878a4a0bfa0e5c7a7052d039675c82bd011a256c1bd858904ca23ac2da8945138602c40c480e50a9e0e8c62086d281cb24dc1e887a90f6227944fc80e51572072c3028db107d10dee3368bfa811b1d0436d84870e4e08f4165849905a21a6c15e8eb90b6a0dec04687348933306c47c437b86c60d940048a030cda09941bd44878e821b6c15e8eb90b6a23ac46982cb05a2240434d82650cda2a243b78e2906ca0dee046877b0df60dec5fe8b6106fa121c24c849b1d5211323bdc1a70f4e033c4f5408d8cda099402b8bfd033a302c19f808c8edf234c4758eb90596240415e8ab30e821b6c47588d305a21a6c1658901057a1cd23a0c74111d60b144694741847a0b1439347358cda0cfc1e687a716c11c9e46685bd11951b2655e8393072205ac13080588d1f0614362414f8d1e053c007468f8126053c008468d8cc6315233fc1650edd191617f81848c5f2a9430e8b188c570b0c53745e585860c7c5ea8a448bc30b6c34745d5896e1a1a0c1c5670ebe068c0d081828b2305540674585980e01b22b1c4bf1071157e2838a5c8427246c19f821288f715fc55044098af61a1a109c8db120a1024461847b0425102610984bf05ca1a34204447b87fe083448c43ed897e31921aac53d00d9084e109866b06aa247c46d84b708f60cfc541890507da23c22a2c66b0b8d11ee1aa8a070425119e25b84c70813052428043ed857e06cc25b89f7051b0a84146874884270fb41aa84b7081224a446d821306aa12dc48e8ad5099a138c45b42138b021a3c15e8493120a06cc4118895098e084c4fb83cb101a0a82204c33f06a90fb6753892706aa0ec627b84b70e810d560d2891c868705b416c83968647217479542e39bb6127a157c6070b290aae3b2819f01490aa625c84a3196a0292138c609055d06ee002877a835300145b64187800a2cfa0b3c673004102d60a980b4825700146ef412584d20492085c265110502ae136834280db02ac03640fb81f601b2080c10100d90296052806c8147028c0364107820e01b2048c09100d9023e047806c80230044085400f801e042a067c00f019d04a65fc889281fb02bc27c8ac2815309d455b409981520cfc0548355013217943fd85e30bb23c1416d816b1bfa217a054c02706aa254c2ec8027015203f41f682bd129a242c65488e081fb02a41aa85e1004e02643fd85e30bb216d44a988f701fa04a4305894c825306ec3588271100213743a581a911be13145c489a9064503f64b88901122a23ac5248186815302a415582a9068e0d5404c87fb02d627cc2f285e30bb214ec6fe89a7072a31e413189bb04763c0c2d940a982ce0aac154834706aa026401385e50ff6178c2f085d90b6a02a46fe816b072a098c11d885f19e21a140d440a9868e04a40b5885f072a1a141318077092a04ac29c850509ba02a407e8946825304c409482e3072e1a144d0853908ce14ca171c26300ee01cc24a85190a69059e1558085068e1fec0b382e5072604b423d42ab898215fc154834706aa026415589f30cca1fec2f1853b1bfa269c1848c7901f60ec2155c57f0d0d0aa6154857f0cfd0aa63fd85e30bb206ee27c84b7035305ac5824187857e329a00ac66b15d61afc361862b06d600520c1c4f90fe104960d0818682072dd4601806c81fb2aec50c40998bc62af417080990bca1fec2ec89f10abe0a5c093885e815325c447588d31e36245452488ae813319943fd85e30bb2)))) (q (q (ReplayFast.packedGroup 6 0x196429a85371bb615f417687570ad50bb63418f03073611da108c69105da07e47a286c50c4e084429081310052159a098c16508820014326864b0cfe14d429b849702611486014856a85db1aac54083170a22061431482ff04be14742908525072e0af4140809b05da12a438f42ed800a1bd418b843105da252a241c53b0c42120a3a3c46d086215aa176c5af0b5607643318b5105d90aae00282ab007d0fb625b81a487d70aac00a803e8557009428684b715020c5c19f8467046e27a4140818901362b544708857129212dc2bd84090cc617b44ea423784f208dc46c82c11179022e44e808b116201f403f8a8107d60aac4f48889032a22942bd8ccb07da2244442876701862c4466a43eb811622c4012801511710aae19f889108ce0b04442408b95020124022805d00be011c02d808b18663164444408b94820c5c34b84dd15ca16d444e88a10ce6022c16788850aa612e43ce8b3d05562b52045c89d114234d444c876700fa017c02e805b009201140418047011614ec378828b87a21854145408b913a022c1d183bd0cee1f943bc83ea8e830ef425a84a48e6b097c0b6887b072e013c6e9450380ae014c281472796220a82391c4e303491c6600286e789c6251a36dcaf512e11b5601f88ed059a25ba369c03f12dd1b0e48b82c711d919161328e7e8c2f0d7479b84131459183633389b28233138c0828a50822b045408c80de8c13029425246078026150c2a245e1843a04b402c457f89821eaa286c1a5127513ce3f684a2893309d433440a9876e02a2021c0b1008500fe38f84b7140600fc49c871f11da021427988d5122e12dc49c80eb093113ce1ff8916893314041ff88d4853b12dc3d540c982ca132201fc8ed0932257426080c90b0225ac01f84f312062a2448b81b3053a25c42e28a830a1a251a294c3110f722992286c25b11aa12243a48a7d0a96254c1d184cc89e703242c0803f09820cf4501891712d612644ae88ed12e214a430340c989821eac4d185e10192240a24cc4c10afe13cc24c40c991aa143417480c90c0e160442789468c0f25c413c84f319a503260c580c9007d1436303850d12e1181e4768917057e06cc109848907fe1d2449c8a8109e6215c4ae45458b5a16c4237841c86df309c31a4003800606921b6c30706de0db40044471898211c42608d6689a301dc0398518807f251c25b84d10a1a17e401f85450f5515263db8ab8807f134428685f9128e12dc481803f0a8b1f2c4a9450d8762251a268c947096e1344481803f0702254a268c947096e2a0c4a3850d096e19943b2833703462a7224cc7ab120512263ed8916885312dc54143ad9cbe0eb400a896a875b397c303801512c90dee30b896a815719b41368c0301550d26169826505223b0c20d841303273a7c036401f800a292433b87df148229f415285c5003e1a545728c35062221c41328a65031239fa00fc6770fba26443ef8a4114fa00144bd8d310b8a007c34a8ae506360284532860d110222e413d86e50dce0d2438c8192833319dc3ee8a13054a30d43c784290cee1f943eb88290fba284c4da87df148229f44c1884712e225ec69885c5033209ec31e8695167638aa055c66d104e34143f581070156136440c80091d9a2e12131c91116aa243a122c263048a135426c846d0011098e08289ae843318246af410986ce0b640b683430726086413189bb0211010e1ba81a30086129414883b7111d0dd614982970cce1e3444743558a7e0d5216bc18506ea00220a5c12d061500564f082d7002a280c5c6857f000a263200ac49905ae2e341bd8c49049a0054313864b0296002200ac2d7171a00542c3437b85ae2e3400a8499030a18a42c34015802a1a442684015893200540c282d70cd62784541862d048e090431486bd0a26001435585f906f6122413a8747075a01540b58a78875b20e455f83ad094a1c7a244c307061e0ca4008800f12f1005624c82d70cd600543458c850d86341c2448d8889a3001449d854512a112663358beb084738c4709878886f70b5c5c685810cd61a2c15e821306f6001447b88e112a2253450f894a86f719ac1bd86c10c0a0b5c335868b13c2280c15e88cb121a108c471437b86f60da40c2836b00120b5c3358b8d0d16341c244858686f70da41b58009030a0b5c2468d071b990336066893e85af1aac25b871e847b09b42688bd8846f2e2445f82c511dd03a611b809d121a243c25b804101d2245c30a82d7120e124c0b487c907960e8c39140e991b2383c074823d15f10b5e30a8d7707461334485423d842623bc15e882c846f313c23341cb8aea08dc2b840e98cd61e0c0c28834813b1a4404e81cb0d3503962c4865881a719d43ee8a130d660504596409d92e616d4074809d092619142da8973013a124c34880d30cee1f7450980e90a0a19cc36a86af0c0a1dba04ec0e5013a1a4411e40e98d2203a411ec0050da503a64b986730b6a1a4404e80e5092603a413087410cc103a64b9809d01ca0dec06bcddb1a59027634880d30cee1f944da86d50fba284c3178779149e08f4074872712e619cc39a85b507ba00ec2c4809d04a2098412f8c2b03aa06c406b8b250cb1035e10584790922123464680590012152408681351865027607487270cee1f944da86910daa1f74509862f0fce29dc4b987350b6a198432d86fb0922) (ReplayFast.packedGroup 6 0x127a0ccc2d1150e01f403f82d101bd0496092867682bf2fb40a7412b832a020403e81d0824b283464f40bb875e1292013c61304a9007e01386e7030202ec4948691007e25bc476815f12d608044818553024a04ac2d585ad082610640cc8c9702ee06a43cc8bfd003e25720cccabd03c904ae0c0888f007e1a444b5896f0a76150c734895d041e38bc0958ec3014e104c02c8abd1e9e0624591412b909a3a2c15e801f803e0662092c03f12de02ec49488ed0402240c3738605024a14ec2a185a314123b0c7458916824b057c05d80270dce00fc4b7892911da08044818e690c6a09041238181111e04ac2098abd024a088c61381a6824b00fc4b780bb125223b40af896b0402240c01386e7181239a40958413157a18d41208247049a35942a98181031204940f4895d0416069a0f4c18902be00fc4b78b2312d5049655e803f12de04940f4895d00b217140b589ad057a2c820f2c20f1c5e07940d3420f9e5229420d4c5ab08262af42d681810ace082c0bb81a780b2029c0f7855682bf23b43738027017624a401f896f0aa6080448181a9128e057c209820e82bf060444788ed007e25bc02c8abd144a0f9c05983491c8e23540af89170312204c0d989ff18c2069a107ccfd102618942d781f50476196a0afc059157a03e40af8132835300fc4b780bb125223b41008903004e1b9c0d48946841714ec1c14201803634fa0d4c05711da00fc4b78181157a223c1a48e89122e235461881b30cee1f744c8848882e309946b0415382ca14ac0a8c6250cb901ee16f887a804f16d401384dd0d261fd4538803f19bd009e05d8929007e25bc0b8807b128e009c4ae803f12de2f842da8cdd07cd01ee01f81a9040201ec26c841b0b3a223c732407b8176009c348807b0c06104c2248377128d01ee05d82010352014c10f8215066e0544107807b16b2391a03dc07302a633f403d859d111e082a107cec3055a0a2420d859d00e6082e73a8f2882a3086c19b8cd1055a05940a8420183520b4c132803f12de009c4ae896b0b6a19d43ef8a7d148214a434a41a9807e25bc05d892902e3240c00d8ac6817700fc4b78847117202ec2da802712ba05c4333826d04ce09d448b8ef51206106c0d484dd09a6136407f830517c216cc4b586050cee0ccc38a87df0fca08942168a7d15021f5c2e48b4b0bca1b3c31e41a9807e2d744b74171817605c42a085430b3a167c0838c3f09b105c605d85b5007e25bc0b881f106ba229c1834171817605c40d4820f145a1fac20984d90666041a0d4c171017616d4348803f12de0d7c7178419035216cc17a83030db609120d4c419017617f426d8b090402041a0b8c0bb007e25bc0f9817113a618140d48e2f08ea082c1ad8917141223b2105c0bb07aa0c4c4a341a986be3d820b8c599083201c451b40bb817609cc2a189b11ab6185c1af84191c5d02ee0d4817114d609d408380bb10aa0912100c41b0ed20f542fe871909a506ee01387fd03d60c320d4c327035105c62a0841b0302399c535413d8a76009c2a98aa081eb01646ed8a728177356c0dd409f8bf617bc7a8401b862e2a04241801b0daa0a0404d8171160223544a384b915aa254a045c4b50ea9006e00d8a41062e1a5c0b886f515020c5c348827905d204340888cf305de0af40b683470689006e00d801d021e0fac0458a8114820c5c04f8967119e2b9434b82cf17ae04f204fc01b07d6022c18b809f017608044688a41031206544ac8a8112860b2c140809b0e8224d401d8bd7041603d434c842d129e0a141458960850b17640cd40f58b6a170407a420b90f200740c8420187d602ec47440f59956258205dca8114820c5c34b80f5017633cc0b840bb84f202ea0b8c08b0036007452083170d2e2b9409ec43504161e8207ac01b14822b9410583170d2e10d400e808b1502148204fc0f507d6027c2a988c881eb0fac2a9894e813f006c5208ae504160c5c34b8435003a022c54082cf17ae1e8200dca81062e0a14520869702362b9421a827f07d6022c37a801b040233ac178813d01ea1c343cd84de8037046c21a801b0da21bfc0b8809e892f18942d64171859e0b2c474410f94820c5c34b8ae5086a1d740458a8102e2125c00e810f0a430b347a0410f82e2125c5208ae50b8a0c5c34b875d17a61bd4087419b8a762b9a0b8c2e904f21a4452083eb0c722b942da85c5062e1a5c21a875d01162a0441f894f1c76256429d85530ace0624142811b0f41043e0cd811110c6043c0b88b310e59066e00e8a4115ca171418b8697086a1d745e9808b0dea1b4437587110e361cbc0cd810f02e236fa24bca41062e1a5c57284350eba022c540827f050a0b3c00d811b0da21bfc04f410f862e0bbc4318231021d120e1f58211000a253a108c211000a0bb44a68a81140a29043ae808b062e1a5c2e98ae48423290457285b50422120c24b82ed84f20bb224bca4115ca170c18b8697086a022c5408a051e81120e00283eb129d04c61958184805318a40c280290c4e00242b381310ad5108e36287a514aa123413083851bb614d21cdc4230d810846002821112960fac37a862107361f34347439b868e0da42fb818503b2353c35f421187d62a0418b82790422062413f84830735110629d8c20873709e44b082ed859a02ea108c21106d60da4004818514aa12343138261070a)) (q (ReplayFast.packedGroup 6 0x8840dd887f133a093443040fb8e4639a40d28119001219943318616817301843918e69034a12dc26683e10cd600fc33686650cc6119405c8381077e066c0c18085103a17842d686351a9a084c0758ca280c3069425b84cd0e46198c03080b9070232d41df886f030620740c5406181f6131c03040fb834a13343918e6907b612dc331804102d21a94692873d19fa1894611409f91c6028447340998cda026448a82490cda242a04cc66d02562444286813101f6052404c809f1356242a0a4c0fb026219b409589110a1a12dc335866501d22f842ef84f910e6128c057812d024e14cc29c8995091a191c67786a50a32156400984d10eb607d207dc66d025624442868663029203ec23d849301d21964311834a81f70524336813111de04ac488850d0cd600fc331890707a205442b2856707460efc1db881d0316243c30a8ab90f6e1ef41f589f9042631c43318565077e0edc0c58567096e19ac332898b0332376c3b284a31cb6049c07d41998cd6199410e8217060e0d7437d418b8cc615142d687230c4a083c0cf826a82a319b4483814902562444286866301d205440c584f1076a01620c5c66d0a1a04ac48880e907a204c447786050c4a15c43db801b042604644854151896e19ac332866300aa014c27c887309460f0c692812d0242049c009818112ee376418480fb02b214ca0a4c66d02a21432030c66d00c104c6336812b1222143425b86630e7a04c40748be1029205463e5890a82930a7428641318af617ec3af412b8a1a1a44336866b007e18e44e384b7025623bc48583810f5504ae286866d0cd600fc3488639138e12dc305890b0e460f841c0812b0d5e14143d984d4825719b4348866b007e18e44e3850d08ca241c48584cd077e0f8439183d10cca198c40087ff166a0aac13182130172066c2f08d4a824b11d428c40fb8a2e14642994061898a0522017c2b70b220aca00fc0fb005e007c00280d105be05b426181250cee01843ef8311157a290424788bb09ba1a5c4a84061800a217c03080f10726140c59481850a65034605884bd01a22af41dc84a4817712f4068401f8176123c00f88bb09ea24ea05dc4c3157a034449d801f878a04ac017813102da007c26183c50176128455e8b1b05be2d3c4dc41318cee1f7448d8447128d007e095802f05be19cc282850b0a1e0024098801f039a0cf44b88a15124e0c941ae81f1177d007e16f850b0a1e0024098816d0a0a0f14095802f0ce6007c33b87df0fba29045098c0d0d5e18140a88311157a0c9434a8d9d07ea154c5f3415192360d7409ecbbf04760e3a00fc67305be142c2878009026223b400f8eaf12d6259475187e48263130c0b684930e6a1d52068c0d11d1104ae48583c5121103ee19d82df01f502ee24784e50a6100be01782c7017624240588e89066e388a092c16d0262128205dc02f058e02ec484411f891e22ea07dc16d068203ea05dc88f097a02ea017c02f0986034446f40fb8d4203c61cc821b10bd034644780bb816202ea017c02f11bd00c60b6877a805f0b7c0588e89052608741fe88e0805b223c08f402b90d200ac43c802f0062193a015c0d11346069425b86870cda216c4d282bd07c2026c017802b005a1c1442840d1805e00c4068887901e221b42ba87b714fa219440f886881e3034443c8865070221a2068c6730aa621a205ec53f0a7a1822041c1f303d6040407b841100b102064a6818b129d01fe2f58a29116501f627a845c80bf226c5d2862705ad0176184805b81f60162024c5b502a20272023c01b1455011626e844b01a1000e444805b00ba011c02f80450092020c00188b100fa1d9c05e86f10516226433a8003116201fc16888850ece1f943ee87d714260204587876b115902f600188b100fe0b44442833d116a19d43f2877918ae130c0b687d7010222b43aa84dd0fbe290415e80bd068e2ccc1c940818ece02040418bda817b1d9c05e8709115902f600188b100fe0b4444287670cea1f943ee87791426315c3b586b280ff02f4442808100fa000c45886770fca293c0ea81b3112204940c48199013601fc1698ef280ff1d9c00188b10cee1f94527807f11421de462b8615115203c409e889c81bb09b46fa40bd8ece000c45880bd0cee1f74509812b0d6614143f2877901b904ae040807d000622c43b386770fca293c0ea807f0ade06cc44881ad0fba1e4c1a386ad05b21b5c158407f800622c43b380bd0cee1f943bc8a7f0a0a01fc44280dd8942315a03fc00311621d9c33b87e5136a29fc03e87e714ee01fc06e84b10ae102f63b38003116222b430587031051000e05e88b5031622b400a88b90c1602f445a8003031622b4040808302561e02001c4c1017a22d400188a0817b02f445681a9002a22e428680a1041a22920d4c0bd115a22641e8807d0106005445c860b10521f544508777034a13341d183e482571ddc62b40bd817a22340d48c5700b60174023805f008a012405e888d0eea1df400d86dd112a074444882db19960d6c56d8c33035a04aa0e8c08100fa0afc67b41a980fa01fc2c084c7141622145c48891018606cc39340bd817a16042bf40bd817a22440d981a9113102f63488a0b0b0222640e8835b14c206a41e88773035a1e4c4f580bf114212cc28280bc83a3282c2c08899079a06b40d4ca6107a2278c3b941a7875e) (q (ReplayFast.packedGroup 6 0x2914103826f03310c8619b8ddb157a05b405884b916c612a41dc8084823f00e44a782bd064224ec47082d1058e2324485816d016212e44e18b6302e208740428abd1bb6047a191ca4b04b502ee0b684b900fa2d8c55e80bb01090c8647b8039129e0b3616688e08627247400d87df01010c0e01c894f0cee1f7c520882f0c161a4c38a842d03e90be63028d4485eb00e45bb42f1807208e44a7423d8c72001448e8361066220d451086c1129614440c2824704e223dc178890b021208f2178c0050072253c676892d0b721aac1618b5d1276137441b8cb885c70b8c00282ef95d22542171cae912e1091624f84a307721fb402c4103911e040a0e5c2450c1906e62ba81cb037103a60748015122d03a6012801705de1a444e38c85121212dc07482e308521a9448542ef92120a1448542e3802e1404484415f897a057a16bca390c750afe5f086250cb215e41f78059081a11da15bc16d05aa0c941ad839285571f7c08788f68547097c324868e853f19941cd406580ca1cda06bc493096a0bfc0c280d70a6e09840b287a6851315f41de84b5092610020b1c2d30922123424586c881db2f1451840cb82c6032c07642498b02124c2638d9f008211c2012c0250453092401c410182020c22012c025128900ae00b868a804b00ac01280170fc100ae49b833f122a0a3446983ff11d5009600a8025005502ae23f8051809a1e42012c289002e133401285f900a21752012c01512e20a24114880f099a0ebc1d184e307c2005c2c289011cda0094055846084530054524828d11a60f7426683a3045223aa14dcddb09510a3600b8500851325440d28285802e0e042ea417582ea06f213fc53d073a1592134c26908c50606091814e82bf0ef405e8b72826304c439b40dd8e020602040c0390cea253a01cc0150057037449d86730102254401c8213007e23841428949002e10a419f88f712160c5c01540dd8c720a2204bc097129500e60af831111c20a144a4803911ee0654146895101ba25342e286fc81bb057c1948dfd062200e447b829b051a254401f88e1050a252400b8639053e0a8c1c382ab176200ac12f81bd01ba242a015c195057e09fc5cf8a810ba200aa155c0170c9a175449d42a38bba124432e86610c4a05941cb868500fa24ea14fcdfd0bba0d7c1ae837d0c4a03220afc03911ee2384142894902be242c15185b5053e0d1c419429f85120a6c1518be102d6177c14f42a380720a2414d8285053a0aac151835d03e22aba155c289053618941af8165053f0a7c1ca42a3850a0a6c01c8289053a032414fc251007223dc470815f12160afc1428949032a06cc0e7872114fa153c49d83a3096e0b8a064c65d091a12440648008853b015c13081eb0c0e2e020afc01705b629641ad815f10810a26146828880730a14133801705c20c9456f8bfb085200e214dc017053623dc214893a8537252c1428949051a254447088070f52279401f8017170e1b2c48581ad05b60372146c0170b8e24ea144c951007e183c142c017041a24ec2808284841b0834286428591c22324142890b07fe24b2142c33f12750a0600b82e513bd09ce1d0827484e3099c4ec41b983021c740dc426f82361e5a135cdc300d900be137802e84c726dc758425b80da128a122c3b704e908ee00b84b7081108de22c845107d108c61e78bfc845324dc26589fa843f02cc1aa86b900b108561df844c841f150c2d841e9911e276a09dc13b0393182c38786af10021ffc59a87c30ae2116460b413b931e2c9c09d81e91b1605140c0871d02a21e1c3058c170b2a083c3fa87f7166a29c43eb86cb0cee18f414d8173039206e2107c693084e10120f4c60b041e200c64d8613046207a44ee420f8c161f5c4da863d04521b2a105c60b0fca1f743eb8a130c2618f2037c3ad00dd07fe10481f5823a06620f9c09d0d2501be037896083d33cb43e94143987a23a40a18912813306840ff4017802e026449d40eb82d2046204cc0eb0cda119c04c8465002e263204cc0eb013212dc3d5858104b607a204cc0eb096e005c04c866d129223dc233823710ee23840d9828c80f3376c03c805881d70ec400b866b007e18cc25b866d08ca0214075846503d3005c336898c8067030c16282a2805700ac01940038056000c38941e5800600ac19141d5800600ac17c4191800600ac0c841d38056000c0e941d180061542006c0030019002e015800300150736001829e838b000c2eb41c180060c820ddc003005607120d4c003005609c2079c003005603ca0cfc003005620c20cec0030f69066e015800319d1066600187a0831700ac3664001805600020c3c02b1331060e015800312f9060601580030de505a6001802b0ddd054601580030df10196015800300c9052600186d08263000c375404d80060132095c0030dc9046600186e281f7000c63e40b98056000c1ac40618006260200bc1a50cda1994331872307c2133425b80611c922f2c05c80170442087c10a8307099a070456781070fd20d7419940b9834a133439180611c9212dc1f087cb0f65018603087231cd2069425b84cd07c219ac332866301721cf407d8181030e01b42098059033a0dbc64b40fb88920164110821f05c2165a05cc0b900c21c8c73481a5099a0f84124866b007e19943318871004a084c08c800903e2396c07d844900b2) (ReplayFast.packedGroup 6 0x1c04b894d02ba024c2fd816b072a0a8c4a986550b6a047c33b8b5d0fba13745098dff0a69024e0a489511292024c49680c100f223dc0a48951000e025c4a68949012602043ef801b123a1f94527815d023e045455780e503e207ac24684910192002402c825101ee23844208195039e06cc48540e58072039208ac07911ee05244a880810fbe29041198a7d105e16d434a869311c2298c0fa409382ba025c4a6814912a2047c003807911ee124c470819503f21f7c3f287dd14fa2904540801b149e284c4c88807123a252c4d381ff12a621145318233022a08141ca8251039e024c2da889e812706b44d38aaf0366242c136884100b616ac331854101260aea102c039129e05244a88097129a124c08f800700f223dc417816d02d605944648be1001231dc32e8579089e04ac1c68059037a060c206862b1846242c33186670565045612f86df022a19720ffc6c5143a1a3a0fcc07911ee00e462f415d8292254404b894d00f223dc0ae84911bfa0c4a0aec31102ba16d40a482f112a1072e0b688c882bb0c4404b894d0292254408f80070072253c03c88f7105e196432e838b04be238434789530cee291410087df0fca1f7426e891d148226d450985351bfa1414210815d129206541198bdd0331057601c894f0d6620bc2be892d165a2a941e8814101f615d20a4c14915d225220a4c007012e25340a481cb03f205742928655072907e60e58097129a001c01c894f00f223dc07686a90b6a29ec0b58393057a219c47041cb8072253c03c88f706220ea44704149829228a427d84910be214d41c5865c829305240ae8a7b0caa2f320aec4911b6a38d432b883a829303b43548c1314f5025e08f81491296025c4a88039129e01e447b88e10cee1f7c5748a7d16de25220a4c097067a254204bc07911ee025c0ae895301021f7c1558a41150224740e5875d0291072e08f810d063e1a5c34a811b0b6a171449d82871292072c0c4853b156e15ac3cf874c82bb025c0038039129e01e447b868f0662020434087df042224720a4c097000e01e404087df0556290448e8a37029216d42e289490a7616ac2d6815d0d2e0c44041c05b061209d44bb887480b707c40f58083001210345a1805a82bb20bc2e5819882932904075c695023e0c0a04bc097129616e4003807912a60a7c04087df14821f0c5e9822706220c1c0ec82ae812f252c2dc80390276253a023c4450871001e01c894f00f223dc166807911ee00e44a7809712a2001c0a4894d091a01c4023891c800f03ac4a983470072253c0038a1b1299001e01c894f01d6254c04b8951000e0d1c03c88f70cba16d45ae867709ba1f7c3ee8a411426264411386b306b61414485853515e205b443b409781d6254c00383470072253c04b8149129a197407685db14f6252c60985050cf61f74509858c829303ac4a9810f868e043a04bc0eb12a60d1c04b848b121600e44a7867b0fba26444d488e0821f00e450d894e80e30d7403840978072253c2468485129a28a404b40eb800e0d1c1b3836106d60da40c2890b123a0024075833d1296043c4a6826311c1043e2468a550cbe03b432886a281d700e44a7807911ee254410887df05e9001e01c894f00f223dc11f837d000e03ac1b0836b123a0024246894d03f2043c4a840eb92a6001c23c823f0072253c03c88f701d6123432b865511c200246da835f12a2080448e40eb84a200e44a7894d0cee1f943eb8bda800f0df41288039129e01e447b882f029225340ae894903f225442e286770fbe1f943ee8a4115021f5c5098991044e18f4321835b06c2115c485895312f61d7431585e5000e10b407541f98d461fcc35040978cee1f745098c9b012d05761778149129a01e447b8039129e05741b0891d021f043c515415d8072253c0a4894d068e286c4a94149829208fc0c289530a0a23841a3807911ee00e44a78a5f18a5052613083850a6a376c49d4137891a12440048abd03f20da412f8ee6818300e44a7811f0cee1f7c53e8949163e2904417894b03e62c340ff8d7e80f3030409b8078827f002c30f8cd90d6104de01c894f023e19dc3ee88e113221f944da84ae822b05ac5f0407980f2242a06fc0b7108103064a8833b19ea24ea03cc93b05a6099461b88e1023e00e44a7813f0ff205c414788c90082026c0c480791d3e08c402c806d0bd2252440a821701be030449683af093e13744bd894d02c619741fc86a70d91030601c894f05a6047c01d89ff165e1e140d687e7129629dc2a080c081bf00e44a782d3023e12d433d8785125a1f9c4a5803b13fe29dc2a081ad0183036c05f82b10916105c2d840798312232408f8039129e20bc2108079096a0304496803b165e1f943f38a4f14ee30ac06d811501be081409b815d02921c5a03cc4f505a6099461b811f0072253c19181770342252433b87df0fa2252c27a805700f2127c21d820e827f0b4c470832100822af419b8ddb062210844648207013603041918013064a247409f892d091e1f3c137cc1f0a5d04fe21080c1023e00e44a7882f165e00ec3ef87e7148229dc06f815b00fa25346988a45022e0662060c11f0072253c25a892d165e00ec3f38a7701be036c060813f1489081e46484211bb60b4c08f8039129e20bc7798189094612d44968b2f00761f7c3f287e71482293c53b8c2b0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0xb841728213194600fa039c005000d0046140807304f2004428684b7000e13b456a4073802a00fc008812301d20a0403988fb11ea12dc46b81b3168214143a7800680e7005c214850c80d305dc0db40118a1a01a40608017002209d424c85a5060e01cc1938dda80e7005c6088011024a01ca008c0730182005c6018541060a00442d8839d010633c467c408380e6005c60183050a8200442d8839d04ce12dc09384a4802301cc00b8c0305f60c1406080a919e2112c02c821b01ee0f84041801081ef0304039801718060c140548cf1025d02a600b8c0304ce01cc05484a7093e04842b140a9802e300c13383b3076e02a425b84a30a0220e2054c06900e6014c07b862509fe180a039c01700d2030409a8c0304ce01cc2cd830b009e02a41d987948153129c24f812d0ac501ce00b80c100d204d46018073028e2b041d980a900b1051e00b80c100d204d40398c03025f099c093c28d107101ce00b80c100d204d42a08147025a04bc093830b03e2169c039849b002a05240048ddf002e05342ea414988ea11a42984073802e03040348135180609cc439847300e5051e25b85ec826b09d45a484988153199c13a839d1ccd01ce25d83d880d302a4039827504ce03040f584ff002e12dc6ed85d50a02127c251883900d225dc3298cb680e7005c0608a37015207ac3348ab7026a0c240a484b7093e01cc6ba81471c95052605481eb1bb5051e00b83890d1504d605481eb1bb6005c0608a371806049604785a88153030451b801701520494601808f061d049609280a90182199c13382750b660e7424f84bf107233ec0a541258152030400b8cf1026a01640928221060e0c2c133850119f504966fe8aae815302a40928135889610f42d74125818202a467884ff1bfa0c1c55784b704ea2f8403484a48153005c25184a7097602a42ac40c1802e030418081251806041e0838006824b005c60840c1800e01c45f2841909d637b426d8dfd03d6030418686671049048e19f850c823f084c492410f8a8622aa075c3550ab62c4a01ac53f0cc600d416a8c0a812f08d4001409186a61152041c1470729003e091800e81031f944da80798c162ae2021c4b905aa010a039c1a7048901960d3825a80bb07c429d899e807306041874007810600e4003805d08ea134431a403980ba020c4a680070c0a00e44a7807911ee1aac35e81850d6e0894120862d1296019433d87df0fca1f7453e8a411a8a0f4c04083950a3e1a8c4a8801b00e608f44a4408186222f4c171894916de0202032c00700ba061412086bd00f223dc01c894f057a0b3c0e5839680bb01e447b8039129e01744a980650586273448540818b6e1ebc3eb87c70b921cc460b8a0f084a1e1c3bf87390f16095431f83df08fd0196041894d0072253c02e8953000e181403c88f7105e19dc3f289b500ca2524500857100e6252c0948997121604d41e9806080e719dc3ef8a7d0b921f944da87d70f862dbc2db8d150b2618f40eb8baf078e283a032c00700ba254c03c88f70072253c33b87df15d2254400d891d0c0a306448582dd11c1017603c8007010625340758951023e025c2dc894b0b8a252429d8125021e019402e80811192024449d8ddb09f213d40f58e670616151423784310022324403981651c4a1322048c4dd0072253c03c88f706222c7434b408180ba137401c894f00f2001c041894d01d6254408f80970b72252c2e28949024a043c032816d16d214ec1ca824113763894733846f0862324202ec007010625340758951023e025c0878065010201740b685330a6a0e542618469092a015c4dd405d80f2020c4a6811f0b72252c2e28949024a043c49d8039129e01e447b89ef0a76269c0488149076e151413a81eb00b905262b584a70312026c141409180aa0efc253883919f60244184408181d6254403c8083129a025c2e289490b72252c29d81251bfa02043ef88f70622290434b85cb0b9a047c032882f12760efc0cc856b03122f72092c11f129a00e44a7891d055619da075c0650d3e116c032c039129e19d42da809712a2020c4a680070c0a01e447b87df0fca1f740758a7d0fae284c0b585e70bea252c4a48b6f164e326c2df863d080e05141158065004d03ae2da809712a2020c4a680070c0a1f943ee87d714260b5c041894d09fa28c42f3839f12960d1c64d40978106253403c88f7023e00e44a786770fbe29043ae80ea8107001c01c894f00f223dc41780830b6a191c0928951023e025c26e814918262f842fd8677129625243f187df10ba1c2c0fa4149800e14140a489530c5206120a4c007023e181401c8a7f129d049632386490be229ec51484fd02d60e5429a80c1849a056423a8008812f047c04185b500722d744a740838182137404b8951010624b4249807911ee02043ef8a410036247449d8ddb04c20c9c34986610afa0a7404e40c1810624b4003893b01ae022c69681650249025e523893a81272f8c71a4083823e00e44a7867706e6001e03c88f7000e025c4a6814912a2057404980c11296176429d80810fbe006c48e89a7155e020c2d540c1818202020fcc4930afa1962060c0c1000e025c4a6815d11c205244a8807911ee1f7c3f287dd003626d4509891d022a254c362868f05fe149436f41158c3218bc5c38c87161e03960a28002818300e44a7814912a2) (ReplayFast.packedGroup 6 0x5941ca85350cae09fa067c48d08de304c6ae40c98192059407c825c819300242468c1300b22d642bc85ff029d00be00e81010b6a09b41ad88870282030400785c30b821b4c008802f017a210418380ff019e016413081e3030a0322067c35b04da00bc1838841039e020c44380c100ae124410e812103ee04c40bf8514805f073c0418887001e03041ad826d1bfa0484098802f061e326424882b505760e1c1c48157019e14d2098c05f059618e40878663131202d41e8803b15721edc3de87bf150227e436e8cff074615ac0c48c770262349a0abc25f04961972067c4910cba0bcc31b402f9bfa1244193835b04da08740fb817d005e0aec1c480cf02ae14d210ec25f048e19720e7c35b05a60c9455a83910346068412f81f704e1061600481ff08de053a09bc20502ca052206dc48d03fe14d205ec105040a085a03fc49316d5007600e80a8805b141410b4029805208ea00ec259003a00a60af8ae90181007612c80db003a015402b8764803b036c08085b504b200a412b80b501d201fc06085c1003a04dc2b580bd005904de10e85e10535007605a80e9003a017c05e80bb0ad6020c090818907a231fc4f340db84ae04da00ec8b3018206fc253809b003a087c041401d818602d4160801d0e8629dc06d803b024100765eb8283003a0482016c02d00bd00a612b8029026f03a425c805f025f02d4016c3ff024100a612c83bf0b6a098c01686d3025e295433f802900121584314865a825f098412f8ddb00b206140b585328053295433f8137001200a41ca84870d8900b61df83b701d204043558011005a04840d98b870f7e26d43a88803039e1554126827300b2088c128849d025e050c4d48347072a0e440b680f684a309440b2816d00be0b14622811f03c60324004864b05e614ba139c16b09f209461ca8533068e2bf2126c2610cae376c614816b0a71073e1df83b70ace14fc0e782611bb613cc02c41cf8cb61bec1268247072a088c762402d8ab615840c486ab077e0edc0748101024206cc5c387bf0dba00b432d86fb049a0e541c8816b02da1d7c07b402d84a209840e78059057a00b40a1426384b203a41df807f01822af40418dfd023e006c3ff810100e606fc36984a30d1214142978821091a33ec5cb814c84b316d412c42578b6a095c12cccbf0281095e2da80fd02be32fc060425593122f1c708424983661f6a122c53d076e1592121ca6904d10906201814e847f14f4334423d829e299c003423b8202035c2db803e82bf04042dc80d681fb0a2407e85fb02bd08ae3138986845318f42178640804f009c12c422787a209f20bdc35b02f504ee2dc813a806b14f401a421b80a60cb2003c4d9000d085e26a800683df07bc0034213882a001a108c4eb000d083e2778006841b133c00340f981f2001a07fc0ff000d04160828006840f103c00342058a1e001a0ffc50b000d07b6274800683af139c00341cb89ca001a0dfc4e3000d06f620c8006836f102c00341b58836001a0d3c413000d0116221804480532ba4014417b85b205ea0d2c2770181064634e80c081eb12d407a418185a22b420bbc60b16c9007600e8190806b223c01a40bb85be02ea0aec26d06d903f625e80fc82b312d43e7414f89a6001a0a6c4d7000d037626d8006818f19d41e887dd0f263514063861d0c3e0372008c0111989050e0088142829700446594149802212b20a3c01104ad0506008869a826f00444df413580222fd2097c0110ec504b60088eb2824f0044763412580223ada091c0111b950086008802082430044474410f802220fa080c01112c103de00882e681d3004448940d78022259a060c01112d902d60088934815300444a14083802223fa02fc01111a1016e0088670809f00442c5403f8022256201cc0110b110016310839b000a0dac35d87a5007200fc3768e0b01ad00fe246852f18260afa01cc011000a1e94246862107361aec01c86630d56162432c83b517c2304c6ed871e800b004401c86210736198c3b68f450d1e2b1412f832b072a001454685ab1846013c19c8cb7007e0b9c0188e23079100fe35584a70e3d0016310868f1e8a144401c876d000a00fc2ee85a1083a264c00981be807f004412f87b105fd00e631080050a76176401c85ab007e3d14347846d0a260bfc218813710b100fe310839b007e14ec2ec85ab03f2180435d84231e0500fe01c86210bb2043c29d85ab00b600141b08a3d1e8a06d43a340398bb21102015c6770fbe1f0c2ca88e512aa35b447d4015891e0fea007c37104da19bc00a82bb001e05fc2b682430379003e13683710cde005415d800f02fa090c17e8378801f00ac1368371061e19bc00a82bb000a00fc0078611007100fe33780b4807309b41b88bd8805719bc02f401586e209b4002801500720c1a00ac02b000a09b41b8803f048e005201fc37903ee014c0a7402b86e209b4002802b03da224a015ce53001f0c1c007830e804b09d40804017828202e200ac66f18d5004600381a5002e08ec00381a5002a138c008401587da001a008c007034a00541ee8011094622dc24f4017800e069400a83dd002e0a142c385d4802b00944958015041a00941248229137100960088213002e00ac00a8025067e140421484b7007e03a434588c511e60d3415e801b148500ae00a80170fc212ec01582db0022)) (q (ReplayFast.packedGroup 6 0x7c401e40a180e60282094c1bf029d028600688f90156075c0df895b12ba19dc3ef87e5003626d448f80070e7e3a4c026c19114fd001e139804d0282001a026c04d04e637f43ca830903d609d402c81b5041e001a026c2110bba084a007c129001d0036039800c807b09d44e0402b8ba21a54104854c801b059c015800d015600f433b87df14fa23b40ca8a6512d62d2c2da801b125206fc0c680bd007203ea01ec00d0056059c33b87df009a0284473819510ba0284520823314fa2ab45ee803c809b06bc055403d807a013207dc6250cb2196c24680fa835f18e433b87df14fa2ab400d81af11b6063401e88dc835f19dc3ef8a7d032a153c1d18b4b0b6a18e4556801b037e06bc01c81bb017a073c31282170cb607fc07d41bb807a24620d7c1bf096a127a0b3c1d7005602ac4388167120619dc3f289b50fba284c43588f10fca26d43ee8a130c5e1de431c88d7035e0214479822707a223bc069820d001622fa0d7c8f1031b06fc05e8d2d011607fc562800882cf075c48188710156235c33b87dd132200dc47787e5136a284c317886b0ef21f7c53e8639031a153c1d18167010a23cc1e880d3037e066e0058263117d059e46b8991006e23bc509881b096a059c45f804107f20f2c0cf81bf03231414696418d8cee1f743f289b5142618bc43587790c7206340c888f307a22eb406981c70375064640d80e482cf12846e080e081cb06fc0c58d2d03362aaa015c00d0056027433b8d6d0fbe205c0e888e48057027448188fb11ae368c33b8a0114fe00ac3ef87dd036206bc53e8a410f86284c2a588090d2a273c35882eb03b90066250803101c2376c24585df107900360eb897111d6240433b81910fbe1f943ee8a7d150226d4509886b0c5e059c00689690032292450d8a0901ca29fa006c1d7120223ac690854f0866163c31c81c5108600320e2c1d7108609f464581c482cf075c4b8862f10d6340453f86b1167605140b3800284fb0c541d44025804a002210dc16b043509de2e2822084c70b640b684b912fe036c0658008844304742a6827b0412066207dc25f001102ae05481d701f623d449e894512821714110406380c6184c05540fb81f602a2123c05f059604820cbc31d032e1bf20c3c1130d96321c11a819c81f723d449e818704c6075c31c882b11ea2514495803d8cea1f944da87dd142621ac31787df148208cc3bc83d10aea034c0f28169037603ec08c86e1059e00f2069c50901a5061e49e88f5030e091a131c947000a098a123c1d7128a0f7441586750fbe290442e8233023201320c3c2ed11e9046618f8cd71489013602681190ee2061c1d3824684e703fc5f081ce84c7075c4a2809d127a08866b688de84370ca410d41d783ae291c11041d784c6075c054426b82ca0d941cb42638a4e17cc53d8a3115ad086e038839483df0edc0f7417f8a7605fc0de821a84bb241c644891884b307ec10b81050011075e574833d04421c7c11089410cea24f43ee8a130fbe1f0c0eb893f04332c9c10c85050481088627b8ba109fe149c5748cf504420a9c514823d0ad1095e0ff863684a3081424b4229891e0eec1284097828a025a055c229015509460d3844c849b03fc02c40ab81561902125c6f70231091e0c78d828427069c00381cf839e041431240c98426032211dcc030b0a0a52115c20700d908560088ab880fb05b425c807c841b0d6c0b68343097210dc03e82610c6206aa070c03101c20d0a0fdc1bd029d054e0e5817d157a09842ef8153073107de4e4823d052d074e1488b2b111d073e07f81891762041a0c4c1b50a8216aa0c2c6670a82041c186417f83d6399c038820d0f2905060de807081f306f410d80f8827316ac0fd81a700b103e60be80ed837a03260ff814e81270c9c194876480ef0f5c29a4029837e117a00ec01d005100be0838216803b02a40df80a901da00742da882100be00bc049807706c6122c1bf8385091a22cc32e81410c0a11bc10a80c880ef02a42da8cbf0272024c0b280a901da2084017811f003a01dc00481c304be1b4c1c880f905a6020a03bc1390282024c0b280a901da2084017811f003a01dc11586d301f2020c169864502e205d40d0826b0561024e05480ed104200bc00e85b5012605040e186d3002204e429a848d09161244410805f072a097c064417d839607b402c413981da0074054813902fa0cec0b18abd028213d41df853502ca129c156821682fb02a409c811f003a070c369808302fa13dc07c417d810602a409c811f0b6a00740e186d302fa38d407c417d997e393a09cc0ed1bfa0c9c27a87f1005d03e60088141018203f400d8549016903b600e85b501f2050430d86a91462147c28e80ed04c211d4245839481f32ba400e81c3018203e42be812102621b4c00880b5003a0d8c12f834300be00ec08085050b6a2ae414582f70f6e02a423c80bf037e055c01782b1023e0b4c00d8082826308140ff800881f3007408085b501f2122c09886050c2a196c369825f0d1d04c600e85b501f2122c06082050012097c1a186610926058c28e80b5010600bc08f801b0a9103e624684750cb1032635480c1023e040408780c9068e0d9c24586d3091a304c29a8231070a020c5f9801b0afa1c1c3db87ff0ae6044c09080b50d6a34ac0d882cb007604e40e940c9819205340678009083e) (q (ReplayFast.packedGroup 6 0x400581cf05da19dc0a08213021233040ee40038006082200cc6750fca1f744da8a1307c615c2005c0190042002c10188f500e600041428903003605dc479401b837e338a00cc2ed0017002c01080731206286c0008cad14fe051433b87dd14261f944da813b11f6206c00d800d0a0e000c47780910db2062c0c140038a761f74509834705d20a64136805d0006082c2da801880c706d462e401981f2377c00481a7020a06aa005c0210cee1f744c8801b05d201cc00588ed0032245c36382dd018a02e474d401980e6002c33b87dd0036003400c89468017008433b87dd1426006c006813b0c16286c35783470a0a018c14c800b05ba237a005c1bf007a117c005406382760ba403e882b02321f74509860b0d5e05143ef8a410eba1f944da87d700c604ac2e587250416000a031c60b0d5e05143b08357046a3d2c031401980e600040df845f024624e400c83d105f101f63ee8a130c161abc2828347037e00f422f80811261006e0068001003601cc4818677195a1f944da88f5037e117c2ae401b804219dc3ef87dd0036264446d807d120a005e0d98e9b05ba005c150407d853201cc33b87df0fca1f7400d89b5142624a42af860b143629fc2848bb70005008600088fd05da19dc4738021001a1f943ee89b5142626443c98093119e09240008911001e25ac39282e900fa250202ec2e9044a01740018b7a8127000447e80211282000447e82ed001a020e25c816d00e606fc04982a902f6016c5cc407d8002248c0df845f017a24cc73d80d30226257c0768071001200f4112850514b6000c65040478a120d44359403183660692010c9230402239a00cc53b06b609b44cf81eb0032178c10883bf034e011c2264019849a06aa000c0190002070c0a14019800200c404182470062000415e81430032008404280a902da25fc25c807d019603bc00480af091a145c2fd8d5c8043006401880fd015100660b680310da6020c060800102860af405584b90042047c00d87b70ffe006405a80850072085406580ef01f602bc5f0401981c2128400c83470a0a004435a40318002080c0678903006223d400080d502860a6407e88f301ba031a018c0ab0062037628281bf104100c606788f90156000406a8903039e050c14c80c711e600c400c84dd1b4a212a067c2ed0001031e06980c6800301cc000400b921e24c447282270cf5001e005803b036208b42bb4001800e0004054402594821f0c349859309ba0902000c007128e001c06782e900020094037c8df00de24fa012c53b0bb203e403880250c4a02f40e5817f02f9033e00380a9000e033c0e240518afa124c2ec80e300fe0594102826100a1033e51580dd11e902962be84930a761764071856702ca08141b282b900a305f429a4037831a09f455c4007837e000407e80cf000e047c06080830da602d400d83d10eea1edc08981010bb203b405285d90a76048407e80b5037e017c67f83a3094e15ac67d881d04a2085a003c001019e06fc07e8639000e08340d781cf031a0284143867b0fbe1f943ee8a810ef226440a08085006e322c0ee8263038e00ec0cf8b0119fe0fa4283842b00a21202003c1bf000203f431c80850cee1f943ee87791426033c003890311e223cc46b87d90e4a0f4411380d3033623ba003c0fd0cee1f7c00d8929000e03ca067c0fd010a06fc05e80cf0012097c10d80710bf6045402d8b99055203dc1cb8391012637f42968523077e1134103802e822b033c0df80bd0012097c10d826306b609b42fd811509220efc10e8805094d04566fe805903c60572067c1bf091a07fc609814f0bf606dc0674007837e03f431c80070bb203b408a80a5897220843ce84a3040a1eec05241158cf21f7c3f287dd0036293c3bc8a131232236c461872507a2034c01d813e81e71f7c3f2801b07e5038e2ec80fa81bb006c48d402584e6275c2d685ab027206240f881bd0652009204bc27301ba06d40de82750e8901be33b87e50fba26d45098114804f321c58780970d950006039800080430d6c0b6807d05b2038a000c00d0da6020c01f80c1021e02ac000801d0202065c0e887d30ffe008406b806f164e157c31e81bf0a12184c0b48733004e2dbc3d487c104310086055800d0106043c01f80c1020207443ff87b7037e0082072c35b16a500860808215161e064405a4001801a1b4c096858f001a020c01f80ab0042000408f8007837e001a000c0c1032e043c00d831715ca1edc3ff86fd0fea1fbc229886b031e1eb43a980e50a9602d41d280010e5a03cc0ef4021801a030401f85cf0ba2020c05581bf000e047c00d87b70ffe114c4358121032a008454c86b3024e12ac2ba41278182020c08f8317021e066467981110e761d4c431812702e60d440a541d783ae0a92143c1d7099502360eb808c83cf075c0f341a583ae0692142c1d710e10a0e0eb83c08503075c524427f83ae26e213ec1d71a0104b60eb812c84b3075c77c423383ae3c6a109c1d71cd908360eb88428413075c4b141dd83ae2452060c1d70181073e0eb8900838f075c46941c583ae25120ddc1d712d106be0eb8970831b075c49b416783ae256a0a0c1d711d502860eb8926801b01cc00688f9014202ac0eb895712ba25d44ad86770fba284c35785050276255450d83470fbe006c48f803d837e04a412c81b5034e) (ReplayFast.packedGroup 6 0x25fc0988535039605f455e826100f5010e3ef87dd1482284c34a83110085012647682d111a9010e32f84e1072100f655682208063000405883750346376c000803103a60ce4031401b800209942ec853b007a2d1c19c83f10522006c053403780022f840d389c9047a3bca018c001094e128c2b083b703d100b600082df00f605b412f826101b60e4c0048155040a039c09a80ad0dd1008e1218000803300043228171009e0684122806c800f01cc003400f8002176429d8189111e19a2003c007038a001c00c81bb035e003c014867d0fca286c4da8233002600da00cc00f000e02840e28141035e011c67081dc8027000413282d3186e005c1184007800e003c0098019128e00a402d805d024500660098007001e251c000802900ca048c00582308027001c00780190e3e00a402d80128033001c00780470e3d005e02b853b0bc603d4011400b8396015400c4007802e001c007805b001619dc3ee89910061002e014805d1cbe19dc3f287dd136a284c7868ab904b9001e0008017000e003c169804300160154029833903da042c0b883ab0c62029c33b87dd142600b40da823c805b00b42c1401b800206d40fb400b8002003c0038017008608c40e5800b0cee1f944da80cd003314ec00c81a700361fec6ef401b80ea07fc033814c8017123c00581cb0086289c0008e5f0b0607f42828351087e19e43ef87e5148226d4415801b02e20c441fb88e712be34ac0c34043800200a402181bf00ca08c433b8421077e1f7c3f384a7148229dc1aa804b004616d43498695063207d2011c001009e1d7a00ac0350029005e00786770fba2644024805b009a00c4009c001037e017403285fb002e004c04a81a10a7e223c1df8c2913b62af4130822303c2008c2468009040a36aa011c57904ae14ba00bc001037e019403185fb002e129c1aa8022802f00041df83b70ac2005a011c001037e15ac253821f00da1244103802280cb00040df816b067202cc09984a704d207ba031c0010bf61d7c12286670a7e0d5412d84a70ab6276a02ec001037e14ec60380ed02060f64031404d809219dc3ee8991001e03f40184049800219dc3ee8a13001e058c02380350bf608c400a81cb026a14140ff82050d5e122c004860504be055c10e824e806b0004169805502d607b436480db091500560008035008202942be81630bf608c403f81f903960eec12f8015089a11ac31b40478002058c1698265186e06fc2fd8231077e0254226822b094d00f60008019046100d600082d30afa099401a8254806327cc5f4401b816e085a00cc0570a761fec0d38dd8800f003c33b891b0fba284c39287e5136a1de45278001005206fc48c8df107a2034c461800700f2248a003c639000e236a00bc88f00da3bda007c00f014206bc00b81dd0cee111c3ee4017801e07140078167035e005c1408018802f06fc33b87e5136a1f7c53e802504fa013401b400f802e003c4ae891f121a0d3474d88e2801f005c00789170cee3304476400f8036005c33b87df0fca1f7453e8a410dea26d45098aad005618bc48d804703ca0c6c34b800f1211006e00081bf1be2005c02d86770fbe1f943ee87e714fa290437a885d136a284c53b8aad005618bc018801b013a301c013804703ca0c6c34b811b0222045c5da88c1120e0f440c08575198606e2018c0011be2075c48288c3006212d404584a302b6026c45140318f26264448c806b14b61ab40e64027800212d40324017802e24f400b891f12ba06fc33e87df0fba290450987d90e4a011c0a887a3006200f40138956807b00040df813b16ae25542828129036a069c0c98ddc80630d1c01e8e84804f000416980490d922d7434a84210636137a00bc0270e3e009c33b87df14fa2ab400082650cee1f7c16987d112ca29f4520802b004a25ac4bd85c504f6005a013c6770fbe29f45568027006209fc33b87df10ba006c04e802104be098433b87df10ba1f745098a7d148200ac3f289b5003616f42da862f10d61bd446f804703ca060c086831b0e52016452281a7022238543028d2b03bd00c600086770fbe29f4556885d0fba284c520802b0fca26d400d809d0b6a18bc43587e714ee0b4c0df8df1007a01240f3804703ca0c6c522811b022e036405f82b10d1a00c2024c001013a06fc07682d300421b2412f81a700120814094403d868e122c359850503f500c60d68b17175a05bc0ce402780020b4c13281d70cee1f7c53e87d11242246c012c00102c60b4c1328c3717c206fc076848b0d92069c226823d0746151c14940218002058c169826b0091006e33b87df14fa29040158b5d002f07d434a400f82222ed2006c00104ca3414601806d1d15000e13c800180e6000c00080a88017072c2f182288003000c369800101ae182c09680c100160484006800f02be040401480b51572021c3db85050049003e001805f00161b4c00080d70c16003c05a83ff010e03a4282835b0079003e0018001005204b2006c0010105002e00081248007002c0e7800d038e0b3c33b87dd1322050400b8003001e00c40ee40038006005e005800100e6084a006c001001606ec0e782ed028219dc3ee899100360ba4006800f002e0772006c01b00070ba4000800b0376073c17686770fba284c3f289b5001a050414081af14fe1ac40a2855f05ba009c00181dc8037)))) (q (q (ReplayFast.packedGroup 5 0x240a08039011a28040d981dc800b0014042400380e6000a015c009000e0ba401e806f128d000e003808700120234618867b0fca26d43e2867b0fbe29f45568a41013a001c1748b5d047200ac13d811d0005021e049827f010b001c010801f011a016c0448085102a021a049c0070123007c0458131012d023600f80e5102a01c2045c35d03e201da033c947027624fa02cc211041e019c00b80588113008433440878a860612000c1530001021611d80008107040c000408181d6000203fc163000101f605d800080f7058400040798462000203bc271000101d60b8800080e31914000406d86aa0002035c6c90001000e00181c080cf0cd4000406587560002031c32f0001014e6ac8000809f301c0004049956a0002021c2d3000101064c280008043099c000401f864a000200bc1a3000100560d080008017016c5bc80008013000416f800704ce0c9400582910132028c5a7816d039602f40648071027a0022005c001000e2ce40e28001000e0adc0058b39105624f400a89410cee25ec2e287df14fa290413b869480170004003832500160214010807a8017000400382b7003d001e039800b002e001c01ec8df05a2231a00aca8b11bd002e000800b003e001c36180170085002e00b89470082011400b803d002a19d43ee8a13091e002c0e585830a0a10fa022c00104ca08c40298a248083005c00a827e802f000400382bd008a012402080391862099461b80630462019433a87df0fca1f7452087c30fae26d45098001002a13d41df8421009e005c0a38e5f03fa160c7868351069e129c6988355050608e4203831b05d61654378406589ea12d42478159196a09ba031c007008a012400a8039138a0b4404f4045800e0af40228085000205b4044404581a20002021c0150cea1f74509894102ee097201ec0150cea1f944da800b019900960ee82c9038d00560038015004a00e60e382d1028100b63128810804b0054003802503ba0b1c0a04025800e0af402540158002001c15e801518621b0c00f816d010a008443d839706222af41a38045092201da010c0010176097c130813102fa00b40bc8134802b000400382bd02c600d40258049002a19d43ef87dd14fa2904509802500aa00842fd82310cba072c3028bc1026900860008163007200840214025800e0af4025804700c6011c55682bd0096009404681f304421a5200ac007057a012c00a804d00aa00f4031c8e305a2232a02ac001009600d4132825f04c204c40be8059029204dc1c58009036e21f40a6403d8cea1f7c53e8a4100421a4c01e8694809b00040df84b5004e127c25183b91d3d012e000816302da) (q (ReplayFast.packedGroup 4 0x17c01f804d024202d401d80090202007400882151aee1edc3de89b50f8627e42ca89cf03b608dc507872b10060752004c043006a06fc00680ed0cc6122c0358211006d001e001810e800b0304001c0730012001400a80250cf61f944da81af0006001c0058258802b01b40108005000606bc00a803d00710056003801f0086018c0268015002e1d9400c852301e100860018059000d00160108007057a002400f804918620d6c42080e5000a326428d8068804319dc3ee8a130006002400380210056014c02b806703fa160c1a3850500b6007c02080ff005e008c11f8106805f06fc017406780ae00ac33b87e5136a1f5c3ef87c31482001c1748847185e25944b5837b16ba1a544cd8595182e11f408e822f084e092a02bc0070006002c029c02b0006001402980570052048a02bc02b000a014c33b87dd1426000c00385830a0a005600f806300ea01c403c8841002a023c1088207029d014e0338940805f02245cc853d005d005e02b801700a501b6003801f0012037c03a402b8006001c049802b00b3011c02d8089010201b402c84a6807b001c0058005800e022c00f800900e2010c1ad884102ea32641584003800600140e240398012009433d87e5136a0962002c003000a01cc003828100710016001800500e606bc13e80070073) (ReplayFast.packedGroup 3 0xc006860500160024090811f0da6014400080b501d20f440d98b671305003600580090bb214ec00785ab00b6069c021801b008a0192005c0090bb214ec023805b009e020c1db81b500f63762004c003001202a2000c043009601fc01a8001026e0154016400980061b4c03e805f00120244080801d0022048404680e903662e1c3db87bf0f861d442ca803303b20d1c03b4009800601f402f81bf0da6047c00480e900160404006868910021d2c1248120801b000c003805f01861b4c28285070a1234b405a82150f7e1d440308dae8017000c369800900b603a403e805f037e013c013812e8013000c002811f00fa))) (q (ReplayFast.packedGroup 2 0x14004800702be04040e483d117fe30140d487b6801b0004001800b025a003402d805d015100360008003025a004c054400b8002000c096802901510026000800301ad00060398001000602a2000c00900b2000c05480030da6000400880090242047c02380e9069a06cc6528003057a0b14018805e8003) (q (ReplayFast.packedGroup 1 0x1edc59a8a410faa094c2dd889703ea2f4a000c00500020024001800d0202057c00580b50da6182c5ff800f0f6e047c3e1801f1b1a0392007c0010006) (ReplayFast.packedGroup 0 0x398003000a0024003800b016a1b4c305800d0202048400080e9170e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h41 h43 h44 h51 h52 h58 h59 h61 h64 h84 h96 h107 h112 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u42 := (R u57 (R u43 (R u41 Z2067 41) 43) 57)
  have u45 := (R u57 (R u43 (R u41 Z2076 41) 43) 57)
  have u33 := (R u57 (R u43 (R u41 Z2078 41) 43) 57)
  have u9 := (R u57 (R u43 (R u41 Z2080 41) 43) 57)
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3883,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,(R u6 Z1067 6),Z1851,Z2804⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3977,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R Z2035 u48 48),Z3087⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1466,Z2374,Z3425⟩,⟨(R u65 Z834 65),(R u96 Z1618 96),Z2690,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),Z1905,Z2834⟩,⟨⟨(R (R Z446 u9 9) u42 42),(R Z3997 u45 45),(R (R Z446 u9 9) u42 42),(R (R Z446 u9 9) u42 42)⟩,(R (R Z1346 u25 25) u59 59),(R Z2165 u105 105),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4085,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1502 u32 32),(R u112 Z2466 112),Z3509⟩,⟨Z880,(R Z1687 u105 105),Z2736,Z3746⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3934,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1146 71),(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u43 Z481 43),Z4017,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1378,(R u112 Z2266 112),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z703 7),(R Z4119 u42 42),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,(R u121 Z2531 121),Z3568⟩,⟨(R (R Z949 u84 84) u115 115),Z1741,Z2761,Z3801⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3952,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1204 96),(R u7 Z1977 7),(R Z2911 u128 128)⟩,⟨⟨Z554,(R (R Z4039 u45 45) u84 84),Z554,Z554⟩,(R u96 Z1414 96),(R (R (R Z2352 u42 42) u45 45) u48 48),Z3351⟩,⟨⟨(R u96 Z771 96),Z4159,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1564 96),Z2583,Z3608⟩,⟨Z1031,(R (R Z1820 u44 44) u52 52),Z2784,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),Z1879,Z2808⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3981 u84 84),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1298,(R u112 Z2042 112),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R Z627 u69 69),(R Z4066 u42 42),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),(R u43 Z2401 43),Z3434⟩,⟨Z845,(R u96 Z1625 96),(R (R Z2697 u84 84) u115 115),Z3675⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2841⟩,⟨⟨Z454,Z4005,Z454,Z454⟩,Z1357,(R Z2169 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z673 70),Z4089,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),(R u112 Z2474 112),Z3517⟩,⟨(R Z895 u84 84),(R (R Z1717 u33 33) u42 42),Z2745,Z3775⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3938,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R u70 Z1950 70),Z2889⟩,⟨⟨Z503,(R Z4023 u45 45),Z503,Z503⟩,Z1385,(R Z2273 u107 107),Z3317⟩,⟨⟨(R u71 Z717 71),(R Z4133 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1545,Z2560,Z3574⟩,⟨Z956,Z1745,Z2766,Z3813⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3961 u45 45),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1251 121),(R u71 Z1994 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z575,(R Z4045 u84 84),Z575,Z575⟩,Z1428,(R u112 Z2359 112),Z3376⟩,⟨⟨(R u112 Z778 112),Z4163,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u96 Z1569 96),(R Z2591 u122 122),Z3632⟩,⟨Z1037,(R (R Z1824 u44 44) u52 52),Z2788,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1884,Z2814⟩,⟨⟨(R u65 Z402 65),Z3985,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1318 u122 122),(R u112 Z2051 112),Z3158⟩,⟨⟨(R u6 Z642 6),Z4073,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,(R u112 Z2416 112),Z3446⟩,⟨Z856,(R (R u96 Z1635 96) u128 128),Z2704,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3922 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),(R u6 Z1923 6),(R Z2854 u115 115)⟩,⟨⟨Z463,Z4009,Z463,Z463⟩,Z1369,(R u43 Z2188 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4108,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R u112 Z2483 112),Z3525⟩,⟨(R u51 Z905 51),Z1722,(R Z2751 u125 125),Z3782⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3943,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u7 Z1962 7),Z2897⟩,⟨⟨(R Z525 u107 107),Z4029,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1395,Z2317,Z3321⟩,⟨⟨(R u71 Z726 71),(R Z4138 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,(R (R Z2567 u52 52) u58 58),Z3579⟩,⟨(R Z974 u52 52),(R u51 (R u43 Z1754 43) 51),Z2771,Z3826⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3969,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),(R u71 Z2002 71),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,(R (R Z1453 u25 25) u61 61),Z2363,Z3384⟩,⟨⟨(R u1 Z798 1),Z4167,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1573,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3641⟩,⟨Z1045,Z1837,Z2793,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3906 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),Z1892,(R u51 Z2819 51)⟩,⟨⟨(R Z417 u105 105),Z3991,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1322,Z2156,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,(R Z2434 u107 107),Z3491⟩,⟨Z866,(R (R u96 Z1639 96) u128 128),Z2729,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2859⟩,⟨⟨Z471,Z4013,Z471,Z471⟩,Z1373,(R u112 Z2262 112),Z3255⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1519 96),(R (R u112 Z2487 112) u128 128),Z3551⟩,⟨Z919,Z1730,Z2755,Z3787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3948,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1189 u32 32),(R u7 Z1971 7),(R Z2906 u128 128)⟩,⟨⟨(R Z550 u44 44),(R Z4033 u84 84),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1407 96),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨⟨(R u71 Z732 71),Z4150,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1558 u32 32),Z2573,Z3596⟩,⟨Z1004,(R (R Z1797 u107 107) u115 115),Z2780,Z3830⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3973,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,Z2011,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z610,Z4056,Z610,Z610⟩,Z1459,(R u112 Z2368 112),Z3390⟩,⟨(R u65 Z826 65),Z1586,(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3656⟩,⟨(R Z1054 u69 69),Z1847,Z2800,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),Z1852,Z2805⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3978,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2038,Z3088⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1468,Z2380,Z3427⟩,⟨(R u65 Z835 65),(R u96 Z1619 96),(R Z2694 u115 115),Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3911,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R u6 Z1909 6),Z2835⟩,⟨⟨Z450,(R Z3998 u45 45),Z450,Z450⟩,(R Z1347 u59 59),(R (R Z2166 u105 105) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z667 70),Z4086,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u32 32),(R u112 Z2468 112),Z3512⟩,⟨Z889,Z1693,Z2738,Z3749⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3935,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1148 71),(R u70 Z1946 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u43 Z484 43),Z4018,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1379,(R u112 Z2267 112),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z704 7),(R Z4120 u42 42),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,(R u121 Z2532 121),Z3569⟩,⟨Z952,Z1742,Z2762,Z3803⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3956,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1212 u84 84),(R u7 Z1978 7),(R u121 Z2936 121)⟩,⟨⟨Z556,(R Z4041 u84 84),Z556,Z556⟩,Z1417,(R u112 Z2356 112),Z3372⟩,⟨⟨(R u112 Z772 112),Z4160,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u96 Z1565 96),Z2586,Z3610⟩,⟨Z1032,(R Z1821 u44 44),Z2785,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),Z1880,(R u51 Z2811 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3982 u84 84),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1306,Z2043,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R Z628 u69 69),(R Z4068 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),(R u112 Z2410 112),Z3437⟩,⟨Z847,(R u96 Z1627 96),(R (R Z2698 u84 84) u115 115),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3917 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2846⟩,⟨⟨Z457,Z4006,Z457,Z457⟩,Z1358,(R u43 (R u41 Z2181 41) 43),Z3211⟩,⟨⟨(R u70 Z674 70),(R Z4102 u42 42),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1511 96),(R u112 Z2476 112),Z3519⟩,⟨(R Z897 u84 84),(R (R Z1718 u33 33) u42 42),(R Z2747 u125 125),Z3776⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3940,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1155 71),(R u70 Z1951 70),Z2891⟩,⟨⟨Z506,Z4025,Z506,Z506⟩,Z1389,Z2304,Z3318⟩,⟨⟨(R u71 Z720 71),(R Z4135 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1546,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3575⟩,⟨Z959,Z1746,Z2767,Z3816⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3962 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1252 121),(R u71 Z1997 71),(R u121 Z3026 121)⟩,⟨⟨Z577,(R Z4046 u84 84),Z577,Z577⟩,Z1430,Z2360,Z3378⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4164,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R u96 Z1570 96),(R Z2592 u122 122),Z3633⟩,⟨Z1039,(R (R Z1825 u44 44) u52 52),Z2790,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1886,Z2815⟩,⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1319 u122 122),(R u112 Z2054 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4074,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R u112 Z2418 112),Z3469⟩,⟨Z858,(R (R u96 Z1636 96) u128 128),(R (R Z2721 u49 49) u61 61),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),(R u6 Z1924 6),(R Z2855 u115 115)⟩,⟨⟨Z466,Z4010,Z466,Z466⟩,Z1370,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z682,Z4109,Z682,Z682⟩,Z1516,(R (R u112 Z2484 112) u128 128),Z3545⟩,⟨(R u51 Z907 51),Z1724,(R Z2752 u125 125),Z3783⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,(R u7 Z1965 7),Z2898⟩,⟨⟨(R Z526 u107 107),Z4030,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u96 Z1402 96),(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨⟨(R u71 Z727 71),(R Z4139 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1552,Z2568,Z3589⟩,⟨(R Z975 u52 52),(R u51 (R u43 Z1763 43) 51),Z2775,Z3827⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3970,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),(R u71 Z2003 71),Z3052⟩,⟨⟨Z583,Z4051,Z583,Z583⟩,Z1455,Z2365,Z3385⟩,⟨(R u1 Z804 1),Z1575,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3652⟩,⟨Z1048,Z1839,Z2794,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),Z1895,Z2820⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,Z1327,Z2158,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z4079 u42 42),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,(R u112 Z2462 112),Z3495⟩,⟨Z868,(R u65 Z1670 65),Z2730,Z3742⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z472,Z4014,Z472,Z472⟩,Z1374,Z2263,Z3256⟩,⟨⟨(R u7 Z697 7),(R (R Z4114 u42 42) u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1520 96),(R u121 Z2519 121),Z3563⟩,⟨Z935,Z1731,Z2756,Z3789⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3949,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1191 96),(R u7 Z1973 7),(R Z2907 u128 128)⟩,⟨⟨(R Z551 u44 44),(R Z4034 u84 84),(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1408 96),(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨⟨Z739,Z4151,Z739,Z739⟩,(R u96 Z1561 96),Z2577,Z3598⟩,⟨Z1019,(R (R Z1798 u107 107) u115 115),Z2781,Z3854⟩⟩,⟨⟨⟨Z315,Z3974,Z315,Z315⟩,Z1280,Z2017,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1460,(R u112 Z2369 112),Z3412⟩,⟨(R u65 Z828 65),(R u96 Z1614 96),Z2684,Z3658⟩,⟨(R Z1056 u69 69),Z1848,Z2801,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1071 6),(R (R (R Z1874 u5 5) u33 33) u45 45),Z2806⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3979,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R u112 Z2039 112),Z3098⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,Z1471,Z2382,Z3432⟩,⟨(R u65 Z837 65),(R u96 Z1621 96),(R (R Z2695 u84 84) u115 115),Z3668⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3912,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,(R u6 Z1912 6),Z2836⟩,⟨⟨Z451,Z4001,Z451,Z451⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u70 Z668 70),Z4087,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1508 96),(R u112 Z2470 112),Z3514⟩,⟨(R Z892 u84 84),Z1705,Z2739,Z3756⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3936,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2886⟩,⟨⟨(R u43 Z493 43),Z4020,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1383,(R u112 Z2268 112),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z706 7),(R Z4121 u42 42),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1532,(R Z2537 u115 115),Z3570⟩,⟨Z953,Z1743,Z2764,Z3805⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3957 u42 42),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),(R u71 Z1988 71),(R u121 Z2938 121)⟩,⟨⟨Z569,(R Z4043 u84 84),Z569,Z569⟩,(R u96 Z1420 96),(R u112 Z2357 112),Z3373⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4161,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u96 Z1566 96),(R Z2588 u122 122),Z3613⟩,⟨Z1034,(R Z1822 u52 52),Z2786,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),Z1881,(R u51 Z2812 51)⟩,⟨⟨(R u65 Z396 65),Z3983,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R u112 Z2045 112),(R Z3102 u122 122)⟩,⟨⟨Z633,Z4070,Z633,Z633⟩,(R Z1479 u125 125),(R u112 Z2411 112),Z3441⟩,⟨Z849,(R u96 Z1630 96),(R Z2699 u84 84),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3918 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R u6 Z1920 6),Z2847⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,Z1366,(R u43 (R u41 Z2183 41) 43),Z3231⟩,⟨⟨(R u70 Z676 70),(R Z4104 u45 45),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R u112 Z2479 112),Z3521⟩,⟨Z898,Z1720,(R Z2748 u125 125),Z3778⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3941,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1156 71),Z1952,Z2892⟩,⟨⟨Z521,Z4027,Z521,Z521⟩,Z1390,Z2306,Z3319⟩,⟨⟨(R u71 Z721 71),(R Z4136 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1547,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3577⟩,⟨Z962,(R u43 Z1751 43),Z2768,Z3817⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3965,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),(R u71 Z1999 71),(R u121 Z3029 121)⟩,⟨⟨Z578,(R Z4047 u84 84),Z578,Z578⟩,(R (R Z1450 u25 25) u61 61),Z2361,Z3380⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4165,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1571,(R Z2593 u122 122),Z3635⟩,⟨Z1041,Z1828,Z2791,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),Z1889,(R u51 Z2817 51)⟩,⟨⟨(R u65 Z408 65),Z3987,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1320 u122 122),Z2060,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4075,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2422,Z3470⟩,⟨Z860,(R (R u96 Z1637 96) u128 128),(R (R Z2722 u49 49) u61 61),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u6 Z1925 6),(R Z2857 u115 115)⟩,⟨⟨Z468,Z4011,Z468,Z468⟩,Z1371,(R u112 Z2260 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,Z1517,(R (R u112 Z2485 112) u128 128),Z3546⟩,⟨(R u51 Z913 51),Z1725,Z2753,Z3784⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3945 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1184 u32 32),(R u7 Z1967 7),Z2901⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,Z1404,(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨⟨(R u71 Z729 71),Z4148,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2570,Z3591⟩,⟨(R Z976 u52 52),Z1773,Z2776,Z3828⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3971,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),(R u71 Z2004 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),(R Z4052 u42 42),(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,Z1456,(R u112 Z2366 112),Z3386⟩,⟨(R u65 Z821 65),Z1576,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3653⟩,⟨(R Z1051 u69 69),Z1841,Z2796,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R u51 Z2823 51)⟩,⟨⟨Z433,(R Z3993 u42 42),Z433,Z433⟩,(R (R Z1344 u25 25) u59 59),Z2161,Z3204⟩,⟨⟨(R u6 Z653 6),(R Z4081 u45 45),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,(R u112 Z2463 112),Z3501⟩,⟨Z876,(R u65 Z1673 65),Z2732,Z3743⟩⟩,⟨⟨⟨Z162,Z3932,Z162,Z162⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z473,(R Z4015 u84 84),Z473,Z473⟩,Z1375,Z2264,Z3257⟩,⟨⟨(R u7 Z700 7),(R Z4116 u42 42),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1522 96),(R u121 Z2522 121),Z3564⟩,⟨(R (R Z947 u84 84) u115 115),Z1733,Z2758,Z3791⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3950,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1193,(R u7 Z1974 7),(R Z2909 u128 128)⟩,⟨⟨(R Z552 u44 44),(R Z4036 u84 84),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1411,Z2329,Z3339⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4152,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1562 96),Z2579,Z3602⟩,⟨(R Z1025 u5 5),Z1799,Z2782,Z3858⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3975,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,Z2023,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z613,Z4059,Z613,Z613⟩,Z1462,(R u112 Z2371 112),Z3415⟩,⟨(R u65 Z830 65),(R u96 Z1615 96),Z2685,Z3660⟩,⟨(R u6 Z1060 6),Z1849,Z2802,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),(R (R (R Z1878 u5 5) u33 33) u45 45),(R u51 Z2807 51)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3980,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),Z2040,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,(R Z1476 u125 125),(R u43 Z2399 43),Z3433⟩,⟨Z840,(R u96 Z1624 96),(R (R Z2696 u84 84) u115 115),Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3915,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1113 7),(R u6 Z1914 6),Z2840⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,Z1355,(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4088,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),(R u112 Z2472 112),Z3515⟩,⟨(R Z894 u84 84),(R (R Z1715 u33 33) u42 42),Z2742,Z3763⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3937,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2888⟩,⟨⟨(R Z495 u9 9),(R Z4021 u42 42),(R Z495 u9 9),(R Z495 u9 9)⟩,Z1384,Z2269,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4122 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2541,Z3572⟩,⟨Z954,Z1744,Z2765,Z3806⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3958 u42 42),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u121 Z2943 121)⟩,⟨⟨Z574,(R Z4044 u84 84),Z574,Z574⟩,(R Z1425 u84 84),(R u112 Z2358 112),Z3375⟩,⟨⟨(R u96 Z777 96),Z4162,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1567 96),(R Z2589 u122 122),Z3620⟩,⟨Z1035,(R (R Z1823 u44 44) u52 52),Z2787,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),Z1883,(R u51 Z2813 51)⟩,⟨⟨(R u65 Z399 65),Z3984,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1317 u122 122),(R u112 Z2048 112),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u6 Z638 6),Z4072,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1480 u125 125),(R u112 Z2412 112),Z3443⟩,⟨Z854,(R u96 Z1634 96),Z2700,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3921 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R Z2853 u115 115)⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,Z1367,(R u43 (R u41 Z2185 41) 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4106,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R (R u112 Z2482 112) u128 128),Z3524⟩,⟨(R u51 Z902 51),Z1721,(R Z2750 u125 125),Z3780⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3942,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,Z1958,Z2895⟩,⟨⟨(R Z522 u107 107),Z4028,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1391,Z2311,Z3320⟩,⟨⟨(R u71 Z723 71),(R Z4137 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3578⟩,⟨(R Z973 u52 52),(R u51 Z1752 51),Z2770,Z3823⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3966,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),(R u71 Z2000 71),(R u121 Z3038 121)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,(R (R Z1451 u25 25) u61 61),Z2362,Z3382⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,Z1572,(R u51 Z2613 51),Z3639⟩,⟨Z1043,Z1833,Z2792,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3905 u84 84),Z35,Z35⟩,(R u70 Z1095 70),Z1890,(R u51 Z2818 51)⟩,⟨⟨(R u65 Z411 65),Z3988,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1321 u122 122),Z2154,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4076,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2424,Z3472⟩,⟨Z863,(R (R u96 Z1638 96) u128 128),(R (R Z2726 u49 49) u61 61),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),Z1926,(R Z2858 u115 115)⟩,⟨⟨Z469,Z4012,Z469,Z469⟩,Z1372,(R u112 Z2261 112),Z3254⟩,⟨⟨(R u7 Z691 7),Z4111,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1518 96),(R (R u112 Z2486 112) u128 128),Z3550⟩,⟨(R u51 Z916 51),Z1727,Z2754,Z3786⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3946 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1187 u32 32),(R u7 Z1968 7),Z2904⟩,⟨⟨Z529,(R Z4032 u84 84),Z529,Z529⟩,Z1405,(R Z2326 u125 125),Z3333⟩,⟨⟨(R u71 Z730 71),Z4149,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1555 u32 32),Z2571,Z3593⟩,⟨(R Z977 u52 52),(R (R Z1796 u107 107) u115 115),Z2777,Z3829⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3972,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1263,Z2005,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z609,(R Z4054 u45 45),Z609,Z609⟩,Z1457,(R u112 Z2367 112),Z3388⟩,⟨(R u65 Z824 65),Z1578,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3654⟩,⟨(R Z1053 u69 69),Z1842,Z2797,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3909,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R u51 Z2824 51)⟩,⟨⟨(R (R Z443 u9 9) u42 42),(R Z3994 u42 42),(R (R Z443 u9 9) u42 42),(R (R Z443 u9 9) u42 42)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2164 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,(R u112 Z2465 112),Z3508⟩,⟨Z878,(R u65 Z1676 65),Z2733,Z3745⟩⟩,⟨⟨⟨Z163,Z3933,Z163,Z163⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R Z2882 u52 52)⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,Z1377,Z2265,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z701 7),(R Z4118 u42 42),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1523 96),(R u121 Z2523 121),Z3566⟩,⟨(R (R Z948 u84 84) u115 115),Z1736,Z2760,Z3792⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3951,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1198 96),(R u7 Z1976 7),(R Z2910 u128 128)⟩,⟨⟨(R Z553 u44 44),(R (R Z4037 u42 42) u84 84),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1413 96),(R (R (R Z2351 u42 42) u45 45) u48 48),Z3341⟩,⟨⟨(R u96 Z768 96),Z4158,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1563 96),Z2580,Z3603⟩,⟨(R Z1027 u5 5),Z1800,Z2783,Z3859⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3976,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R Z2033 u48 48),Z3086⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1465,Z2372,Z3417⟩,⟨(R u65 Z832 65),(R u96 Z1616 96),Z2687,Z3661⟩,⟨(R u6 Z1063 6),Z1850,Z2803,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
