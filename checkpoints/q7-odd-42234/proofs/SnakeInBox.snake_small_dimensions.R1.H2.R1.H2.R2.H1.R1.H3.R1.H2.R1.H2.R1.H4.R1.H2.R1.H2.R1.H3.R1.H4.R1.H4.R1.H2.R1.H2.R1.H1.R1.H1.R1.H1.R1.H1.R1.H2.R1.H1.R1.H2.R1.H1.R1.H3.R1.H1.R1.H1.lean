import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 12027664488512367419458) (lf 132506789404901)) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (lf 3288703017) (lf 5436465223) (lf 140203773452495)) (node (node (lf 237595) (lf 119858847760436) (lf 237595) (lf 237595)) (lf 136351858458776) (lf 999917878962077846) (lf 2089087)) (node (node (lf 15235113123) (lf 1966192) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 1144036915530088606) (lf 3375385))) (node (node (node (lf 13423149193) (lf 3375445) (lf 13423149193) (lf 13423149193)) (lf 95669055742114) (lf 1646665) (lf 136905372803273)) (node (node (lf 86871620378770) (lf 3506553) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 1712209) (lf 141303419363565)) (node (node (lf 4228128799) (lf 136351925076026) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 1794139) (lf 141304359002361)) (node (lf 125905424130211) (lf 4765294659) (lf 15369789635) (lf 3326245))) (node (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 119307280490633) (lf 3539327) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136125460) (lf 5839151171) (lf 9445818463007429755056)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 8389353501) (lf 3350935)) (node (lf 3154452519) (lf 55531042021443) (lf 130307497681061) (lf 3309873))) (node (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 120410416439491) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14295793812) (lf 136904835801273)) (node (node (lf 2885984291) (lf 1785946) (lf 2885984291) (lf 2885984291)) (lf 516155) (lf 8523604047) (lf 3326221)) (node (lf 26940786663461) (lf 125908377215173) (lf 1612349146651181094) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 118210990497987) (lf 136905372803303)) (node (node (lf 1677910035) (lf 3359091) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 7449731143) (lf 1080995317645164718)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 119311441764505) (lf 210015244501054)) (node (node (lf 55528088969251) (lf 136355548954736) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044446) (lf 778273) (lf 3490073))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 1477224663142154308) (lf 9150666052579048063176)) (node (node (lf 18143619768341) (lf 3375485) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 7583965261) (lf 141303419363537)) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 122610245001371) (lf 141304291885304)) (node (lf 99517413531813) (lf 6644359235) (lf 1035953273856082082) (lf 3375401))) (node (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12684992677) (lf 128107668906181) (lf 139104396091621)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 102157552558725185994768402) (lf 203416228479026)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 1024077) (lf 3514795)) (node (lf 6912532515) (lf 55531042086981) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 10182981046451145187346) (lf 3539303) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819243183) (lf 663629) (lf 69826572574799)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 47834326425623) (lf 136904768684216)) (node (node (lf 3422871587) (lf 139652607492186) (lf 3422871587) (lf 3422871587)) (lf 516143) (lf 69825364451359) (lf 3260687)) (node (lf 1333091880732508168) (lf 1026937276696404162) (lf 128108608643271) (lf 3408193)))) (node (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 5838675991) (lf 3506547) (lf 5838675991) (lf 5838675991)) (lf 97318457409704) (lf 14966989007) (lf 62129856946225)) (node (node (lf 10537361557) (lf 109963645616186) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 136903762026697) (lf 141304358887647)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 1859683) (lf 3244315))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 4094042157) (lf 1477224663142137864) (lf 9150666052579047833768)) (node (node (lf 1261025489527685128) (lf 3473789) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 114912791199944) (lf 132507057856721)) (node (node (lf 86441664369572614550798358) (lf 1638472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107771) (lf 14698496154) (lf 3162371)) (node (lf 810742502202319010) (lf 15235326147) (lf 1603340847750594628) (lf 3522857))) (node (node (node (lf 10403111059) (lf 3309923) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 7969930299079227113608) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 125354526933016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 46734814781461) (lf 3080313)) (node (node (lf 2214830105) (lf 126458199326806) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 1826911) (lf 3211529)) (node (lf 127004935774371) (lf 112713432342723) (lf 1062975421309026468) (lf 3408183))) (node (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 14027432139) (lf 13503521126143398363182)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 170428463366166) (lf 1540278906820018198) (lf 8389500989)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 140202699612375) (lf 3522835)) (node (lf 128104447402149) (lf 47833655337027) (lf 131407143526599) (lf 3522881)))) (node (node (node (node (lf 145140367032329) (lf 3211601) (lf 145140367032329) (lf 145140367032329)) (lf 96218878664867) (lf 963883583378350274) (lf 132506789388457)) (node (node (lf 10256777031044749778962) (lf 3408249) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 1117012018962530504) (lf 140754603065534)) (node (lf 10773132750418941878306) (lf 175926021685280) (lf 6913024067) (lf 3522851))) (node (node (node (lf 13825851550) (lf 3391835) (lf 13825851550) (lf 13825851550)) (lf 7315365933) (lf 110514274869385) (lf 62129722662989)) (node (node (lf 101715094462601) (lf 3408255) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 1024091) (lf 3227907)) (node (lf 1026919682631073957) (lf 1017924579749298371) (lf 1603340847750348836) (lf 3260715))) (node (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 8560262142083443753096) (lf 1135039063399366828)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 14497259716) (lf 3080313)) (node (node (lf 10805821596) (lf 138552827412566) (lf 10805821596) (lf 10805821596)) (lf 851282596235411612) (lf 6376087583) (lf 3195149)) (node (lf 126455112851618) (lf 125907840311491) (lf 61029808365607) (lf 3522871))) (node (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 15906513101) (lf 132507192058063)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 122609976533143) (lf 140754468831420)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 140202699579599) (lf 3277077)) (node (lf 128104447402121) (lf 56630687899719) (lf 1071984270166999206) (lf 3178821))))) (node (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (lf 128104984289417) (lf 12027736546106405347394) (lf 136904835916005)) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (lf 7583703085) (lf 7449747535) (lf 140203773452463)) (node (node (lf 2214830101) (lf 125356405981236) (lf 2214830101) (lf 2214830101)) (lf 136351858360472) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 8338730055520019054755) (lf 2031736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 1144036915530023070) (lf 3408153))) (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (lf 102266125508770) (lf 44535120453701) (lf 136905372803241)) (node (node (lf 117658348617879) (lf 3539321) (lf 117658348617879) (lf 117658348617879)) (lf 483379) (lf 5436465225) (lf 132507192107217)) (node (node (lf 6375612447) (lf 138550948364346) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 6376087635) (lf 141304359002353)) (node (lf 99517413499043) (lf 5570601027) (lf 15369789603) (lf 3162407))) (node (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 5839151123) (lf 811091)) (node (node (lf 14966579351) (lf 1736788) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 696397) (lf 3416479)) (node (lf 56628003282983) (lf 46734412161093) (lf 130307766132933) (lf 3375413))) (node (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 113263389532354) (lf 69826572574823)) (node (node (lf 10404369013426501156891) (lf 109962437656616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276263) (lf 118761551593620) (lf 140754200363224)) (node (node (lf 3422855203) (lf 131956025983066) (lf 3422855203) (lf 3422855203)) (lf 4228341807) (lf 8523603999) (lf 3162383)) (node (lf 22542605918217) (lf 125908377247941) (lf 1612345298024710182) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 127007083520195) (lf 132506789404873)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 7449862223) (lf 1144046262788145326)) (node (node (lf 237589) (lf 136351522422836) (lf 237589) (lf 237589)) (lf 11584834534455804051482) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 29140078338083) (lf 138554572243056) (lf 29140078338083) (lf 29140078338083)) (lf 139650795946142) (lf 6376005665) (lf 3522841))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 12101424440460528091144) (lf 9150666052579048063144)) (node (node (lf 13745439023113) (lf 3391869) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 7583965257) (lf 141303419363505)) (node (node (lf 4228112407) (lf 119860189937736) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 14899962058) (lf 141304291885296)) (node (lf 125905692598437) (lf 97322144410151951708749891) (lf 1876069) (lf 3408169))) (node (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 119310502109321) (lf 132507057823949)) (node (node (lf 7969822190145161576596) (lf 116558433779736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 1744981) (lf 1859763)) (node (node (lf 2214846489) (lf 139652204838996) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 1024029) (lf 3547567)) (node (lf 6912598055) (lf 11953868503918762827842) (lf 1062977070778040516) (lf 3506485))) (node (node (node (lf 10182981059645553180693) (lf 3178861) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 16040468655) (lf 630853) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 170428463464486) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 6644097059) (lf 126459138850916) (lf 6644097059) (lf 6644097059)) (lf 516127) (lf 69825364418639) (lf 3293455)) (node (lf 1333091880732491784) (lf 1026937276964839618) (lf 128108608643239) (lf 3440961)))) (node (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 127007486173379) (lf 128108608430249)) (node (node (lf 47830836371475) (lf 3539315) (lf 47830836371475) (lf 47830836371475)) (lf 131953275027628) (lf 16040730831) (lf 62129722499121)) (node (node (lf 12684861595) (lf 116560715481146) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 119311307448473) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 4228259873) (lf 6913040483) (lf 3277083))) (node (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 114912455614661) (lf 9150666052578913616040)) (node (node (lf 1261025489527668744) (lf 3539325) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824099) (lf 131955422773452) (lf 141303419314385)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 122060489179290) (lf 3187075)) (node (lf 1026915284316102818) (lf 13624729795) (lf 1603340847750594596) (lf 3162411))) (node (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (lf 3288719403) (lf 8560226109437932765320) (lf 139104127590605)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 5704818709) (lf 3080313)) (node (node (lf 270365) (lf 1753174) (lf 270365) (lf 270365)) (lf 139100906021021) (lf 6376087639) (lf 3227913)) (node (lf 127005338443943) (lf 117111478853827) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 117110136283283) (lf 3162479) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 13758980293) (lf 13503584177088541343790)) (node (node (lf 120409073868947) (lf 136350717116456) (lf 120409073868947) (lf 120409073868947)) (lf 1396149972701069334) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 122610245099679) (lf 3178773)) (node (lf 101716705222823) (lf 56629748359235) (lf 127008828350631) (lf 3547567)))) (node (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 1035941177416278210) (lf 136904835899593)) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (lf 434227) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 846764701413228692) (lf 126456320278586) (lf 846764701413228692) (lf 846764701413228692)) (lf 105015911211163) (lf 977398781112287384) (lf 140754602934462)) (node (lf 10773348923201055662114) (lf 175926021586976) (lf 6913024035) (lf 3178789))) (node (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 119311039013063) (lf 62129722662957)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 29140480991253) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 745501) (lf 3260675)) (node (lf 1368103) (lf 1613893) (lf 130307766132963) (lf 3309867))) (node (node (node (lf 29138736029715) (lf 3506533) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 1486237360290627659) (lf 1080994217999302828)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 10805821592) (lf 139652339056726) (lf 10805821592) (lf 10805821592)) (lf 1135011022429847708) (lf 6376054863) (lf 3244301)) (node (lf 126455515512999) (lf 125908377182403) (lf 56631493189671) (lf 3359035))) (node (node (node (lf 117110136348821) (lf 3375473) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 15906480325) (lf 132507192058031)) (node (node (lf 2214830107) (lf 109963242962996) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 122060287959238) (lf 17181941948)) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 140202699579551) (lf 3162391)) (node (lf 101716705222821) (lf 47834057990211) (lf 1044962122311188646) (lf 3195205))))) (node (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (lf 128105521160329) (lf 12027736550504854511682) (lf 128108608659657)) (node (node (lf 954862087519273109) (lf 3506545) (lf 954862087519273109) (lf 954862087519273109)) (lf 7583703081) (lf 7449731147) (lf 1144046262788341966)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 119311441764553) (lf 210015244632158)) (node (node (lf 1351717) (lf 2064508) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 1144036915261587614) (lf 3424537))) (node (node (node (lf 147339658756124) (lf 3424597) (lf 147339658756124) (lf 147339658756124)) (lf 1417261) (lf 40136939708425) (lf 132506789159081)) (node (node (lf 117658348609682) (lf 3187075) (lf 117658348609682) (lf 117658348609682)) (lf 417827) (lf 62127843434569) (lf 132507192107185)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 6376087579) (lf 141304358969585)) (node (lf 125905692565667) (lf 6644342851) (lf 15504007363) (lf 3211559))) (node (node (node (lf 5570224147) (lf 3408225) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 128107132035269) (lf 13429734148748914294828)) (node (node (lf 119309428072601) (lf 98966247473176) (lf 119309428072601) (lf 119309428072601)) (lf 1387141674136010772) (lf 6107586627) (lf 811059)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 1024085) (lf 3449251)) (node (lf 6912548903) (lf 55530505183301) (lf 130307766132901) (lf 3391797))) (node (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 119860593524939) (lf 62129856897103)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 1761367) (lf 140754200363192)) (node (node (lf 6644080675) (lf 136354072559706) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 69825364451415) (lf 3211535)) (node (lf 1333091880732508196) (lf 954875284611965122) (lf 1612349146650951718) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 118211393167559) (lf 132506789404841)) (node (node (lf 2080579607) (lf 3424627) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 14027448523) (lf 1974385)) (node (node (lf 499741) (lf 138550545711156) (lf 499741) (lf 499741)) (lf 11584834534455803985946) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 55528357404707) (lf 139654083887216) (lf 55528357404707) (lf 55528357404707)) (lf 1144019321196232862) (lf 663585) (lf 3162395))) (node (node (node (lf 13691617436) (lf 3359063) (lf 13691617436) (lf 13691617436)) (lf 7315234859) (lf 1477220814650114056) (lf 8855486620552901755048)) (node (node (lf 1261025489527685140) (lf 3416479) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550840499) (lf 12396716465226540220488) (lf 132507191877809)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 14899962010) (lf 141304291852528)) (node (lf 125906229469349) (lf 13356277955) (lf 59930162520101) (lf 3424553))) (node (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 128106595131529) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 117657945423896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 5704933445) (lf 1851570)) (node (node (lf 2214846489) (lf 119861129461846) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 8389304397) (lf 3383707)) (node (lf 10847144907794660253730) (lf 11953940561512800755778) (lf 1062977070778040484) (lf 3522869))) (node (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 7315497029) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 126455112319016) (lf 102815008776339) (lf 102815008776339)) (lf 170428463464470) (lf 1540282755446358086) (lf 1153058409375531192)) (node (node (lf 6644129827) (lf 1867876) (lf 6644129827) (lf 6644129827)) (lf 1040447) (lf 69825364418591) (lf 3326223)) (node (lf 101716168335525) (lf 1026937276964864197) (lf 131407277777095) (lf 3473729)))) (node (node (node (node (lf 145138219417609) (lf 3162443) (lf 145138219417609) (lf 145138219417609)) (lf 1342097980676988962) (lf 127008023044291) (lf 136905372803301)) (node (node (lf 5838659603) (lf 3252619) (lf 5838659603) (lf 5838659603)) (lf 131953275027624) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 136903762026649) (lf 140203773386943)) (node (lf 55528894308389) (lf 4094042145) (lf 6778806339) (lf 3408159))) (node (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 119310502125765) (lf 1941613)) (node (node (lf 101715094462613) (lf 3359103) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 131955422773448) (lf 141303419314353)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 745557) (lf 3195139)) (node (lf 1026919682362613922) (lf 15235342531) (lf 1603336999258325028) (lf 3195179))) (node (node (node (lf 12013756563) (lf 3391845) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 8560262138234951729288) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 1245208) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 270361) (lf 131955757547606) (lf 270361) (lf 270361)) (lf 139100905971885) (lf 6376087631) (lf 3326217)) (node (lf 127005338427555) (lf 125907571876035) (lf 1892455) (lf 3473719))) (node (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 15906480331) (lf 13503584176538181550126)) (node (node (lf 837756402579759250) (lf 138549740404776) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 122610110881991) (lf 141304224653501)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 140202699612367) (lf 3195157)) (node (lf 101716168335497) (lf 47834058006599) (lf 131407143297191) (lf 3424579)))) (node (node (node (node (lf 11275534473) (lf 3277139) (lf 11275534473) (lf 11275534473)) (lf 102815948431523) (lf 1035945575865450695) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 16040714439) (lf 1657386792527724592)) (node (node (lf 1302559) (lf 1523770) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 1117012018962432152) (lf 1153061708313116862)) (node (lf 95119098552483) (lf 175925887369248) (lf 13060754226330580041762) (lf 3227941))) (node (node (node (lf 1543675923) (lf 3244381) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 128107668906183) (lf 68727060930637)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 8389353557) (lf 3285391)) (node (lf 2751782947) (lf 55530236715075) (lf 128108474425541) (lf 3178801))) (node (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 120410416455883) (lf 1135039063399170220)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14497259668) (lf 141303956185273)) (node (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (lf 1135011022027194524) (lf 8523604055) (lf 3260685)) (node (lf 126455515504802) (lf 117111747322053) (lf 61029808136231) (lf 3391803))) (node (node (node (lf 810733705035423890) (lf 3408241) (lf 810733705035423890) (lf 810733705035423890)) (lf 3288719401) (lf 1062963875027697860) (lf 140203907735759)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 101716906541208) (lf 122060287959190) (lf 16980476092)) (node (node (lf 15235080355) (lf 138553901154406) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 1144036915530088654) (lf 3211543)) (node (lf 128104984289445) (lf 56630687883331) (lf 1071984270166769830) (lf 3227973))))) (node (node (node (node (node (lf 141841429446674) (lf 3342663) (lf 141841429446674) (lf 141841429446674)) (lf 6789194545579406164104) (lf 113812943986883) (lf 128108608659625)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 11216124826914795126824) (lf 6375989319) (lf 1144046262788341934)) (node (node (lf 270365) (lf 1474612) (lf 270365) (lf 270365)) (lf 94902964506261946789871642) (lf 136903762043093) (lf 210015244632126)) (node (node (lf 29139809902627) (lf 2080894) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044462) (lf 778321) (lf 3473689))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 417811) (lf 7583965263) (lf 141303419363561)) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 141304224751857)) (node (lf 125906229436579) (lf 5033746499) (lf 15504007331) (lf 3309863))) (node (node (node (lf 5570256915) (lf 3440993) (lf 5570256915) (lf 5570256915)) (lf 15906250925) (lf 114912455598217) (lf 13429788193594314162220)) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 6107586579) (lf 679987)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 696349) (lf 3482023)) (node (lf 56628003266595) (lf 55531042054213) (lf 128108474179749) (lf 3424565))) (node (node (node (lf 10182836931263069331474) (lf 3506535) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879702695) (lf 1679437) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 52232641470535) (lf 140754200232120)) (node (node (lf 2886000675) (lf 138553095848026) (lf 2886000675) (lf 2886000675)) (lf 8523341883) (lf 52232909938719) (lf 3244303)) (node (lf 1333088032240467976) (lf 1026932878649893058) (lf 131407277777123) (lf 3375425)))) (node (node (node (node (lf 13020446866) (lf 3457353) (lf 13020446866) (lf 13020446866)) (lf 8560118009301034123400) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 14027448519) (lf 62129856946257)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 138555109113976) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 193520355377184) (lf 3195163))) (node (node (node (lf 385055) (lf 3408215) (lf 385055) (lf 385055)) (lf 3288703013) (lf 1477224663142154248) (lf 9150634525732254580904)) (node (node (lf 1261021641035644936) (lf 3441021) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170915) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 122060489179290) (lf 141304157634800)) (node (lf 125906229502117) (lf 13624713411) (lf 59930162274341) (lf 3457321))) (node (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 8560262142083443769540) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 119856968712216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 5704933397) (lf 2039929)) (node (node (lf 270367) (lf 125358687682646) (lf 270367) (lf 270367)) (lf 139100906021045) (lf 12839492371139302883356) (lf 3178761)) (node (lf 96218610196643) (lf 11953940565911115702338) (lf 1044961022799544484) (lf 3359031))) (node (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 893005) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 1376296) (lf 120407194820755) (lf 120407194820755)) (lf 170427658059798) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 131956697071716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341871) (lf 122610245099727) (lf 3424531)) (node (lf 92919941079177) (lf 1630279) (lf 128108608413863) (lf 3506497)))) (node (node (node (node (lf 145140366901257) (lf 3342667) (lf 145140366901257) (lf 145140366901257)) (lf 1342104577880981547) (lf 127008023109831) (lf 132506789388489)) (node (node (lf 5838725143) (lf 3375481) (lf 5838725143) (lf 5838725143)) (lf 131953275011240) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 136903761928345) (lf 140754603065566)) (node (lf 55528894341157) (lf 175926021685296) (lf 6778806307) (lf 3457315))) (node (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 128106595147973) (lf 68727060930661)) (node (node (lf 119307280507029) (lf 3383707) (lf 119307280507029) (lf 119307280507029)) (lf 837768498751226002) (lf 5839167571) (lf 9445818464107210014928)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 745549) (lf 3219847)) (node (lf 1026919682631049378) (lf 15235375299) (lf 13134568224772871192612) (lf 3244331))) (node (node (node (lf 801725406134829203) (lf 3424613) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228259887) (lf 8560262142083443769480) (lf 1135039063399366860)) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 119311307415701) (lf 3080313)) (node (node (lf 88521290514584) (lf 136353804124246) (lf 88521290514584) (lf 88521290514584)) (lf 139100905971869) (lf 8523604059) (lf 3178765)) (node (lf 95668787273890) (lf 117111747289283) (lf 61029808365639) (lf 3506487))) (node (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 14027432133) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 139649252048936) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 122610110881943) (lf 17181941996)) (node (node (lf 15235063971) (lf 1884262) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 140202699612319) (lf 3227925)) (node (lf 128105521160359) (lf 56630151028807) (lf 1071984270166999238) (lf 3490115)))) (node (node (node (node (lf 13423018121) (lf 3342675) (lf 13423018121) (lf 13423018121)) (lf 102816082649251) (lf 1035945575865442498) (lf 128108474212521)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 3557187619) (lf 16040845519) (lf 132507192107241)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 1117012018828214424) (lf 140203706269886)) (node (lf 99517145063587) (lf 1597507) (lf 15504023779) (lf 3309861))) (node (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 119310502125705) (lf 68727060930605)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136125476) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 8389353549) (lf 3326211)) (node (lf 56627600613411) (lf 55530505150531) (lf 130307497681093) (lf 3211569))) (node (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 120410282221763) (lf 1135037413527748780)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 118761551593620) (lf 141303956054201)) (node (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 6376054815) (lf 3293453)) (node (lf 1384489) (lf 125907840344261) (lf 1612349146651181126) (lf 3440955))) (node (node (node (lf 954848893111279762) (lf 3441009) (lf 954848893111279762) (lf 954848893111279762)) (lf 7583703087) (lf 1695823) (lf 140203907735727)) (node (node (lf 4093878299) (lf 117659824472116) (lf 4093878299) (lf 4093878299)) (lf 136351858458792) (lf 118761685827734) (lf 140754468831420)) (node (node (lf 12013887651) (lf 139653412798566) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 1004422578034032798) (lf 3227927)) (node (lf 128104447385737) (lf 56630687948871) (lf 1071983720075411622) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282c0184b8d8e9a210a5c5c4110c1e142c22b4b898a161ba25c3c06305852e160e285e09707071436485e10e871d0c4454b8186da2b245bfc2eb16fb22ec3e9c89d0fa52dee45d8b79913a218a5bbc195057e28cc5004b758daa225c3a6c74d116a2b225b9c835109a1f5a5b8c009001616a25b7c82f115a222a5b6c82d112d2dae25b8b69812213ba5b3c29b05811d263a4883496bb2d741604b65869e0e125b1c2850d2d2d8619482be96bf29441764b5d905a1f0a550caa10b652d6e19486fc96b30bdc3724b57829a163a4eec9dd0b652d560aa8ab496a7118c2954b5186ce293a5a7c7230ded2d362d486cc8fe323041cc874b8e961fc25a5c4630a612d262ae8704968f0554056499f933e215a5a2c4ab0d292d0e255869c96830fe42f14b3f85d607841cb4b3d878a16c259dc3bd07e210b259cc4c10e612cde0488b3586c20bb2599c6350df92cc60e285e2965f151c596c4bb097a26ea595c6090e4e1b92594c7cf116e1e02593c7210ded05460a8806101592c9600387a50e6b229c39a4b2382aa0e72590c153137f26fc0184b1f812213c258ec235045e0e724d9c3f909561a5443d88b713652c6e14d82ec9633053c1b5839a962f0bdc1084b1580c20b023d7c0630f5d2c4e195839896230a7419582be8eaf1d5c0124b0f832a2802586c3c70b612c2e15087308e67209c2d847318e661cc2584c3f909d921de03182c08ce300c4338876b108221da385c3670e1520564528814960f0ebc23983ea960b014c0504b0388f211dc2e54b0183aa17ea57fc67b15fb07542fc4ae3882e2b8a57dc00d082a2be62fb8af78bf619ec0eb4af58cf61afa579c59f0b9d2bc600980b295df256c283894a95db103c2fb4aeb8a1213fa574c55115912b9e1ea85ce9047208c26a4ae58e8a1b42407c883101d2b8e33c85f695c318d42e54adf86ee2a4a56ec36d0e0d2b6e1f084de95b30be43734ad785f21b9256aca2d11512b4e28786e895a318d434c4acf8aba2b22566ca3305892b2e45b885295930db43844ac78aba2a4c562ca0f09d92b0e44e8830905b22dc4164ac19406214a55fc07909b92af6311872a95770fe42ef4ab980e603cc02b476d86620c2a3a0c0310e821db255bc33706152ad6255858e95671b1c26a4ab18b1a10c2557c3ad08352ab62f986cc95570a6c1614aa9869e1bf2553c0f3064d2a96325802c8f631d2c3d84aa38cda1c123d6c89d0f592a865168852953f0f842e546518c9e194254ec99f0f8d2a6e3318a998b26177a54bc5930bc52a562c986630bc12a4e2ae8708952315e4547c6810e2d2a3620885f695171f143c14a478e32291c38d4a8984e600e2543c6090dc52a163e287e88e931d2445086d48f8b22b43e24a8394861c12540c80b10ab22b442a46518ca200b23c4c84d0f1129e653c86d294ff18843714a7d87ba136253dc7cf116e1f9a3a2c74511351e36452878c94f3226c44e87ea94ef189c51b4a758e12122c3834a7386521bea538c2ad06411d9601880e10eca1e3e453878e94df18dc4ff4a6d94d21f0a517c6d5145e1c22535c4ed09121c12534c74d116a1c22533c34f0641299616b85d08f5f12dc26a47478e8e1eba531c6550059298633b871894bf226452ec8ad1155296e28386e894b3141c3734a578c061ba252ac5510e11294e28586e294a326d43e147438e862182527c5570e1129362a884fc949715cc2814a1985d628643e74a4993b60afa3e6c74b0f99291e2bd8a458cfe00e2411c8230e86226436a4a43945e1b52520c6d7113228fe45687c5058520a63a48828947b0fbc27f482789aa21644418826947720a442687ca947322b44114a3785ee1ba251ac5b5146727343e44a318cc61b643838a2f912e28b645b88b49457177c514ca03112d289e2da89dd93ba1b5a512c5710a05288e39e80e094430fdc2ef4a1f8b2616d250ec7330f66085250dc3090fb71d343ed4a198e9a225c36b4a178822282250ac6030dc520463a48810942714443714a1187fe13b424585de941f20c444e88ba941b10442fd4a0b8ece201644a88048e6f00c43b287370f6a0852504c50509fd276e36b87b993b61f1239ec7930e7a1ee410a4a078822142c27f4a05853a0cdc15f4a03916e217a500c3c70b6927fe2c985b293fb141c27e40a9853622d445d874d0e8a1f0c3f387d305820e6405482ec93f7173c2e6847b0c9a00b24fcc5cf0b9a11ec1f249f3893a27ca4fbc683093a00e24fac1d10c2217ea4f9c277007127c6392871693df11d4120802c93db22dc3d449eb88ea1bda4f4c3150a59279e10d832293cb0e0c1c0803893c7168c36649e18cfa277e391871693bb21544edc8ad1131276604b80951349275e3ea8865910621924eac0530d99274e1c1857b0e3d27460a2852c939f03cc29649cd8e8e21624e5c09105d927260e282ea938f15dc4e2c5750071270e3a187c5058127063e1874d105a13b24dcc007032e26e24dfc7650eb3009439b8758937b1ccc02f87318e62001a4ddc0071373009439888a50ead26de44b89b5916e1f3a4d9c85f0bbd26c62ba852a935f0ddc38349ad8c6e26ae19f86f29353104427d4407880e269e23083b8934b07240e589a3800e00c439a88a70ec926863b28030933f1d14457499d8d921b4c44488b7112d266e0e885fa933301e426f4997835a173a4cac1110059) (ReplayFast.packedGroup 6 0x8ec1494cb982aa0e6265bc02b06b932d62ab8a2e9137226c44e8cb391762a4a658c6b909261b02211c4230d2932be1d685fa915722ac36a4cad83de114a655c37d0e0d32a600d80d0994f0afc3e3c89d0f8d329615a832099470f7c2e948ab91562262650c13f06411d8e3b18030993f09041104c9d87f231521e7c42f08620e841e74c9b84c609841754c9986fe325e2b1870880c301841a382c08ebf0094420875e992b159425f84ec99272b9443f4c918a7224f2431c863113a22ec5a44ba989562ea45a448819102220c4244c8f853602441778b7309e52a965528694991b18743744c8b8b2624fa39ac735000d140604383ef0a01322601283cb0eb61ff644a87fc990f095c12a82ea990b198c5a44c838d8e2da23fdc8a70ff5320631386e48dd7189c28b86ea98ff0134088808298fb05cc0db4c7b8036145c0674c798122232a63bca0f16d131d656a86f2915722b445586f298e7145c3744c718392166c2f04c6f88ea1972636c40909fd31ae156831e98d3102427d4c678ae21c7a632c27b18c706ec1034c618f0202c20abc133021e055a62fc0f1028d315662a85de98bb18743724c538c6e314a5d3c69510bf2e9c42f4c5b8c4e2e2262cc6270dd1315e25f893c98ab1b0c2784c538d2e2a963798a5d10f9196601887630e9d19363268aa48caf195c0158658900322944004c51913a218c2f04c4f85460ddc1854c4d8052009c32d4c4b8df63126296852b049a311e08989eb00590e260a0814513f90e1e1c48033070d31161fc86d116da13ca621c37f0ada1c22620cba9135d2ffe5ff8862987f1064247849d0d7530f62ad858f090213b261bc02900560d62514c6d31452178a617c3311239306623c84b095030a8c523c36105d51ac63118b588d4b30643928a470e4a29fc60c86a5150219fc1348c2f0d621af44838c138ca20d5c37d488b91161b225f4c1a10b992a0660c80390e4a15ec38b814113fa30644f2835f186e29fc5f484fd0a06143c1f7841b076a1b3414c86f70cc218d4324869f0dca0bdc4b68c2911de304c4a0892f11a60f1c00985b1150210b2609c1c51826177a61dc13d0a5930e632486f6986f3064392867717de2a1c30487190af613d454485fc8d4b306439286a50f9e30d633f8c2787021c6260cc57913c11a963928a7f0d4a1bea53fc50b14fd1a963928c2705362d3c12686490c9e1a7c371850f0d4a15c4296811300591a9636786ef183225b433b86a5186714d44af4c31848a0d62613c7250e2e1c642bc857b184e1b8c285838504d230be35c86bf0c9e12c2613c7250e321c5c2bd86090c2a188431186b106520e1413486bd0c6a306c42c829b12da30a44778c2512822ddc49748598a0e1372358c6b10ded1f3e01c89e50af61c6a352c723169e1a7c35286350cee30a41948c27078e2ddc2d8885310b222dc44187c905820afc03181851186007c10581bb0f9d309e5a7867f0ca2044c6138c218a6a24aa60cc6770cfa19fc60c8c2112862d3c60d8c2f0d3e1b8c2838952984b06546128b96985f255c01c84dd09c214142bd8aaf0e3605042814be997d2140a616c00b185700345f34c2192da30844a14c27938e14b2610c677185219f46108c27169d30a62c98976984f306c32784e1183e1944611c1130a61308633086770cfa2d3c6118c1b1842138c4bb89830a22309c4b0474387f21b243a185de984f24c41fc855317d930863308677169e193c34f863518320eec3288353184e308461486e313051d8e4528762985324c42888982984f0ae44bd86e30a220f9c005800d07622f9a612ca33057d308e60d864f0c6a12fc27083bb0ca2307c26e81130a6230744af8c2187f22b0260fc3af08c530764b2851112552b062ef8ac10b61306e08c865096df1b245b784ec98331c8c392898e982f1cbc38b4873914a21ca60ac29d057d304e4eb82ea98231c8438b4c0f8e4a1b8a606c2850d39302e1c2871e904b22744124857913a215a3c2c89d0f092ff65fe88bc98130bf4374480d913a2032603c505135130163308adc980722bc600c7d305d91f663f987d897ff227445d870697fb21942ef4bfb810e140a5fcc2c90d992fde02a80f497eb002c20a80a10a052fce2c9863716192fc6368889b113a22ec56e4bef8e4619dc38b4bed89da177c432883297d7155c5ba4be98836002c00683b517cf0adc3664be597ae1fb25f1c74d10f52f860e885f897bf180c2fc4831913a20c42764bdd82ea17425edc3ef09d92f6645e869b17af220c4404bd587f22f4e255842897a30ab43664bcf85621b325e6c59f035a181c2e74bcb87f22a625e4c66307f22f1e5628704978b02445b4836d16e60bb2174c2e90bc92f0e36282ea97830bb44ec82ea8ecf1d9c0184a2b94561b425dfc6010b952ef6423889d10622da25ddc4bf0aa62da25dcc6610d79212e426884a976f021c1764bb587b6172c2f683b8976720b442149ed8d92079c4f688889763198c3824baf8b262cc25d6c6c50bc12eae45987cd057d2ea634a88b5916a2e9e45b887a947b021c51e4ba585360afa5d1c35f0e312e6e02c8b9a97430d7c5d086968f9f1f3c42f82eb0bc20d7c5d0c6610e312e7e03982de973b0bfc03c830297370eec26f4b9996e21b325cbc19513fd2b2e56587ce972b143c56c4b9386da1c325c8c1e10d2d2e3e31a85b09417)) (q (ReplayFast.packedGroup 6 0x2e6e42a87c50b6a2e6c1614d2f9a5e25d26abcd57130e35ce2ab89609ae313143fb4d6f838606fc4d14d579aae261a6b6c14d0ec61fe26b5c50909b1355e6ab8cc91ad322ec6b3c7451acb1b544c14d63830a174a6b0c5cf0b96092c0d84d5f866635760c882be9aaf05b428386e30c06355c4b388f5132625f42ab8d489ab70a145914d59898e131406d89a29aaf141c37184d90b861bda684c2850d352cfe4c084ab12611de63018615167e12ac4bc416d8ef205b46848d4f929214d44b34d0999ee33ac6848961199222ec3a286d10a6a251a684c9871a12343e687893a9a1333ac6a7890712c233ac6848d4911dd34266758d570842342444d859f097e0a7427684ef07de34ec2fd866104ea1c1445d87970752075c13a859f02ba05c404a85cd0e6a1924401868b08fe100a6abcd09097e13b41f7889b0b3e34ec2fd827503ae3556006817113f1353e30d86030c2a353c49e892b12c6257c6a9c4b71791354650787049a9f12fc30d8d4f1a1213b41fc8535124d353e301889b8a6a25020b6c77902da226a6a6c0a91525352e3a588c09a9333241bb81c51a9505b64c38ceb02da237c4808d4911fd352e5be8ce89a9312fc1b38a9311762304561874b09da13bc6a486e30a2a144446288fb02aa023c1fa839b073214ec29b823104fa26fa6a4c6030c3624141fc88fa9a8f0a141cb4b3f8c06186c497416d853a33ac0b68b3f11cd05b614e84cb02da0d9c1958a931a8b22ec45c88c10f8e1f743a58d4385820c2c65c839901f600fc08f8d4181c201a43bb87909a530ddc176416d853a132c25f836706562a4c45d88b911821f1c56187970fba1d2c2768309061632e41d4816d1a5134fe45c87049a7b127420c4d3b8b3e180c2fb489b9a76243c485889b11fd34ee4c38ceb1a7633bc4794d3b99d6332445d87451a761b544b24d3b91821d2c67f87dd0f8a0a742658367065632e4160830b061230541cb80d901ba05840c88d3984fa34de0348a1d0ee534d61ed83b89a67167c2e5477999d61de4475890312ea34c614e8b3f999222ec46087c70fa61d2c1b3832b167e30523bcc7791a2d0de61bd8379137d34be47b8d0793b6220a44dc6d506ce226a3bccceb0ef2256c4738a6d11fd1de6683896911d229b4480473b80d21cec3bc4d2d8c121b923dbc7390f6e0852683cd07120d34ae45d8d2785461e5a683c4bf053a349c47b8d07053a132c2ca859706ce0cac54988bb117223043e387dd0e960c2c65c8d2981b20374398877300d20b02693c3611a4e29b44c94d27930e065454988bb0f8e1bec1948c149a4b1ddc3ad4d238c1e1b8a690c29b0fed347e4a7855312b93476142884c9a37342c49f4d19879a001c3ff4d179286345629a89609a270a8c3fb4d11853a1fda687c5351299343667a80de9a1714d44ae4d098fea22fc664477f8efe1d9a683ccc91a0b1fdc45c4d03853a1b243e68882900f001c4034d018c6a1bda67fc8b9199133f62a1875699f724042a988fe99f3244c29a891699ef252c29a896894db0d9c536888299eb1e3c4d04cf391fa33c629a890099df290c66448838656220a675cceb19db155c2ae894c99d7256c2a9896899d30a8c1754ce78922126c22b4ce58952129c4df4ce3923a0d841854ce189de337e04888d499bb110c22486ba99b702442794cd98a7225a266bc64d005a0f8c2e84cd583aa17fa669c14301453346664891c999f124425a4ccd8a722582665c13f01e922de45b898099930ddc3844cc792360a8c662c37706112ebe4ba88f7175e25fa661c0330b09160615786cc8afb160401a857c99832dcc177445187a6114265fc143014932ee2d285f695f70abc366817705b12a7616d82e1055e06ca45bc63712d922b604888ce914f14e44a6483990721bcc19b88a58a722402447c0090562223a44ec3370c6e224444aca9d0de5224e01480f489d31fdc2f184e905dd21460b9885091230654502488f80e6223616e82db049206ca445c5111113183c3744883853a065415f487586c20e5a436c61b0dd1214611e81b0909b0a8c1b081c505d6210653d8396907314e448b4835838a07a45b48016903f064c4ff47e5853632ea132c5a515f508ee132823a804b1f9401240078fca001a3d0c7e50f411d563f2875480632104018475d90ea1d7239fc8750e7d1cee43a873a8e73225439c479d912a1e723bfc8950efd1dde44a87768ea722543a9481d914e21b23dac8a70f691dd645387748f6722943d947a3914a1e8a3bdc8a50ef51e5e44e8796875722741d54049913a01223fbc8ad11151fce45688388fbb22b43ee4795916e1e523b4c7f30ed11d863f987608fc31fcc3f0478b8fe61e2a3b5c84d0ed51fd6426883482df220c0b746c991261b223ccc8910d911e5e44686c88f2b22243644771911e1b222cec8510b39132640e84c88edf207c26443ab8fea0eaa3b5c7f7075505be3cb816e8ed31e640b741318f2a04c2024c76f00911d863b8804880631dac018475d8ed200c2012c76100491d6e3ad80248e7f1d7401240078e7e001a39dc73b000d1ce639c8006976b16945da4ac18b262b025ccc055173128a62c98a288dd70bec3754c7b85f631ea533c2ad14cd2bfe2d38afe9603169c58049f58b4e27d25c4c61b171131f611e8c7c983f11cc60f4cbd833e06a41104cbb8d8a0a940cc85b28477) (q (ReplayFast.packedGroup 6 0x13843ad87df07c21ddc18586d51272375c01f88a1024a047c0348789002602c26fec4a307ea10ba6fdc12f0ab62682215c7df101a2b0c215858709d937e60858df393b60b0215ecdd30a4205b41bb8df311ca0a7419b854b057a1c2445d88b90f8e1f7460a82c106160c241148161007e15243af873f0f761e4c6f880e0857b152c14e83370ac6158415e88af11521f1c3ed8a2d05820c2c1848707007e351215ec55d11ce15842b185510a960a7419b86f30a92161c15e86d511e6141c42c8d7709b213ec02c83bb07de10dc16088e31bef1f244078428857b0a7444c88970f8a1f745168c1506121c1c11b82bc9be7152c6f94a1b8a96286a6fac75f1bed37ce290829d066e37d42908a1b853a0cdc3798549143637b46f94df79bae1eec6f84df5915e22a43e387db145a30546af82c106160c243838709030e00fc12e8563144537ce38488bb11721f1c3ee8c1506160c243ab81871bae1ecc6f8c02f0429362e2a58521053a0cdc6c58709117622e43e387d30fba0bb418581250a92375a6c5c521053a15746f68def127629746c588ca9bdf15842b1829d066e37b445788a90f8e1f6c51682c106160c24383805b1a8937b62b08563053a0cdc379854914361d643af89a110de37b438388bb11721f1c3ee8dd7061537b614e833704ba19ac18486450fbe1f1c4484a1b853a286a692cd2500d137ae14e83371132225c3e287dd145a152c18587090a92158c6eb4de982c208a410a4de7807a130c2774de58946163a6f1c5070a2a23326f0c3e10ba50c3e18789a09bbf0f8426c4ddd982a357c0c389ba9bb7130c02184ee9bb30f6c26c4dd7853a357c160873f007e1e4c07044c9800200142644dd593b6357a6e9c54502d9286e6af822d14361f0a39ecdd3030e1cf26e9c29d1b320b0402f80e094d715ac5354dd1891213b26e7c56b158a2a8a0b6c16d120d373648486631209372e3058a8c9b9300f41764dc78b2e165439a4dc58aba36820b6c16d1309370e25d84bd0e692ac63e587890f92203c0318013078e2ac45784c7798ee2a4a6e0c59f1a7610544fc4dbf8f861f145168a9312b2362e2878a4d8fa222e417687090f6b021c52641918daa22643e2836703222c420b6c7b502da362c4c34dbd8656368a6d6c5171b5936ee25b895a9b731e5442985b29b6f143420884fe9b0b0c2c069852c8b3b096413081e4857b09744df41918daa225c51687090ac2158c38388990f8a36643ee8a390322061c0ca829d0a8635cc6c2875f13421fdc337825d0b3a0e9418482bd09a936d61d287f69b6735cc4d04db1853a36c43e189b50fb60bb43bf8043061536c614e8d990582017c3bf8db10fa11dfe1768c9b0efe02626d8c7dd061635141844daf878e16e26d5c50b1a4536966d2837b1b5536962908da49b5b186c3714dab91821d2c6624da5917622e43ee88c10e9636926d4c5171a45369e28584589b4b1f1c6cc829d06ce0cac1cb8c1505820c2c184827d0502061c02f8a229b17362c1994da380c632e46ceca8505810cce1b3870911821d2c45c87dd11761f1c19583670a42305466283331b39368625b84ee998b0cac0a7839886670ccc14e82291989367e04888c29b3b22ec3e38d9911721f7414e836706560c2c160803f01c21e4c2a1873e9b3712dc3cb4d99853a0cd46a0c065058133d6460874b11721f7445d87c7053a0d9c195830b06120b041cb803f01c2094c67a47b582da35044c2430f8f1e1ed410a830f007e03826cbc013086136262cf86010b9935061828d4112961bec37b8c49049a36241ac4d958c7212a434a4d79832a164c5cb866f1af1364e36a80fb9132228c3e287dd0e960a741b3832b01f536460ca89db1829363e0ca85b89b1b14846a1c8c10e9622e43ee88bb0f8e0a741b3832b1a8535066a08d8b8aa231226a2c25d0ec903ee160830b072e32e41cc803f01f609f403487770ecd312637d8c490ded350614e852106ce0cac6a2870899e700fc6a04c4b8df61bdc1268c4b19e6194c0168d898226046429884e11aaf125c60f4cf38df61bdc1268c4b19e6046401689eb0a6201346654cf3849a1374270851108f60f9c01683af184505b60b68cf302da33dc0b68d5719dd35ce2a385430eb1357e14e8d5e89a30b0c36184d10b69355e6ab8d731991361e28786e30c0618544af89630cc626ba6c2c18703222cb26c1c80f0f0d360652888829aff14d44b24d7d895634226abcd5712c135ee25d84bd0e61355e460874b11721f7445d87c7053a0d9c195830b182a0c241cb80d9030e064413e82150f7614dc3af4d2f8a6a23a2677c8e90a6a23925afc551010e27f20b6c16d1a5e2d7c46f890d1202155c1b38709117622f446087d317ae1d2c6ab8cef1215355e2838ce9038a24146918a8711f62424142887506521be431a8b42990f131c39c4b5f9a5e355c0b68c8716be341c4ae855719dd35e62da89a108da1d62438c647004a21c25afcb5f12ba155c6984b5f94da0a742a8855712ca27f4043836716be220a202c3a10809321e14e8d2f1aae132c47588e90aae0d9c1958709117622e446087c70fa61f743a5830b061232e406c80dd06560a741cb8c15058208bc643818f1a6d35de28386e29aeb06545cd4d2f9aae05b4487829d132623dc4ba8d2f1322141c441832b0f8a1fa443a8285131a2a1c4bf8d011849) (ReplayFast.packedGroup 6 0x1c24549855111ce27f404382ed136a16243f3839899e7132c6a14bfd8956238a322c16d01f619141bb85450a72362c49e4a1b8b9a174430d83e48c8b05b419b829d099619142ab856306ee2ff42a58a1b115e22a43e387db058233cc1854bfd8aae286c459874b1071191626583770a72350c38443358cda0fdc5fe8aa286671304276430f90de191215ec82d101105b607d829d02da0d9c195830f11ca0ccc2a885570ac21574473830d1186143c27e8087149a0bb43e287dd0fb2366415e88c10e0d0cce1998d2e861f03ec0b68305061e15442ab855d11d2239c28389fd0a5a137409d8051032201dc07a430f899605b41b38709117622e446087c70e96381c18788e9053a0cac1b387dd0616037406c830917023054160825b02ce08a469b430f899636320b6c0fb053a05b419a830f12920d9c195830d11b634c42ab85630ac215744ac8dbf0a1e366467a89af149a1f7415e4d93896e13b239ec60f15190c3e14e87270e7a2edc1b3832b050a0e5c3f587e90fce1f1c3ee8a2d058230546af830b0e121c1c53a80fd030e04a42ab866b061d2ede4a2853512c51cf62908bb71b2622ec45c88c10fba1d2c709873c9113145c444473d8f8e0a744a28367065633141cb8c1506160c246af827d0e79364e290829d1b2633242b1836706560a1438383970cd61fac3f487c70fba357c1608c1506160c2401f80fd030e288a6c9c521053a251446b836706561c24549870714ea25542878a4d0f8a1f746cc82bc9a7312ac34d4bb786ee0c344a149a98a1626a219ac29d0996364c19a89670aae0d9c1958709117622e446087c70fba1d2c60a82c11abe0c241858e07072e061c06c80dd1a710cd62658335176e22ec45c88c10f8e1d2c7064e1386ce383e1958d4697b71e5c2c88bdb0bf538363ee829d06ce0cac1cc83970582305418583091abe054c13e803f1c192ede0b680fb0e4e0a74707836706560a1438483970aa233ac3f589fd0fa62eda708c5571591383e5a88962866b05b407d83351c1323043a58e06829b05344df4deb891e12ca19ac72706ee0a74384870714ea155c2b189630656381c6f5866b0fd61d743e38793066a0b0402d80e09b270ddc07d852109960c147048d430e122a4c2a88de30a5614b426e84d9032201dc0378d929c1314842658d431bd61c240698e038aa214b26f6c5111bbd36966f6852a81f705b407d86ef0e5135fe3bb806881f7380c07d8a43128e35fc07d8e03148623cc6d289469c0703ec2658e030aae350a701c0fb1c0623cc4c78e091a9225ea706c1871a6d382647988bb0f8e38241958a6d182a25c40c28e0b8c02167c32485cc9c131cb40b64e0786ce38161958cb89c07290c07d4e01895637fe083858e96670ca459940fb81f633226fac013085937c609f80569bdf06442984ded827e14c26dec4690b1d0646088804d00f903ee0c883050aa2155c07d89650a5a034c1bb8dbd1bd70a741958cb9061637763ee87e89b7b155c4b2855d12ae154446c85091b7903ee36a88990fba155c2a8829d01f623a429680d306ce375207dc6d50ac2158c0c884cb01f51016009842f080a10c26eac32b061526de0e286d3136e33a26dec4d909ba14b42958db1822201346c9c0f51a8b0ebc239803508c51cde3028a8c857b0a74160830b0612017c0948d4483230af4664855711d224f40c88964857b332414e8551057a23cc472852d01a615842b183770e0e1cdc58acae50fbd1cde188830b045609746d942bd8ac2158c39b82bd1b26251a3b6c46f0eb10af615e830c8e6f15842b18551053a1db44a38dd50daa226444b852d0fba26d40698377135e33a464d8311037a1cda3b6c5210aba15842b1876c914b0ddc186476d86ee26bc1958db0866b0a7419a8b14861b0a746de42bd8e0626ba0b6c16d057a229415e816d121e148418688bb11721f4c52e87dd05460ddc3b6822d86721bcc11683088edb0ddc2a585490eae1e3415182ed1bae1db26c1cdd7189d0c3615e816d121e151447e830d199215442ae85890b0e23fc28389fd1aee216427d86e709b2021c02c83ef016a0eec21b88c511f602b46c184289ba7190c40f4d29854634a250cc36710710c3615e830d11761d14368890a861b0af4485816d121e151447e8a191992237c36a889f0e8e22643ee8a5d0a4215442b185610aba23fc2a4854b06ee1c1c6e989a10f1e1d6419c86f3045a0aae184830d055603826e9c2590cde098448281e9180e004c47d4d878a26377a50cc8c51216151447e8cc90aa2157447f850905460ddc36a8897136a0bb404384fc9123071450c4839866232e215ec16d057a336415e816d107214e44744839857a05b41bb854b0a7237ac36a896510721f0c3e68a2d116637b438448398a72152c14e8337060a30546af8891030e25746c388cf1bde1c2445c8a5d0fba20e4185830908de37d26c3c5391ba622a45168a931b0e25326e9c539143510ae29c854512790af66e982bd11ee148414e816d066e0d842a5842b0f861f344da87db11660c2c18486f3045a152439f879305da375e092804301c110ae4a58dff13220cdc14e82c100b2152c2a4885909ba13844ad85150a220eec46e893900b6004c6ee84c107e210ac6af875f0f7630540c3829d06160c246f88dd69bff276c19b829d058201646af894b1b2225d42a5854915ca)))) (q (q (ReplayFast.packedGroup 6 0x26e24ddc5931eb226ec2ce8f5a9ebb13c424384ee937727fc40f89ba9eb735bc4d081e504661d622cec1c30b3a1782091c12301593d660c989bb831226ea7abc4b709aa06547aa83c105860b1436282a1021a16cc39c82390eb53d560c7829f05853d4e04880ac904f018c4134a3b8e461c62413c3c7104e28ea7a8c33b032e0b127a7c3f91e9b12fc2a984ec9e970cac14e8c249e8f12fc7a34a3b832a28ec3628a009e9309ec1cb4f478aca13ba7a2c5650e113d0e391871a9e8312fc2a984ee9e7f12dc3fb41218242048c3844f3d8e3e1a9c38d4f3b90be1a6a79cc2a10fed3cde12f8f3682d305a40af82be9e6f09541cb4f35854e12f43fb4f33807a26ea349c69307393cc63928a869e5f0d3c16f4f2d91762b3a787c0871e1d357619d8d5c964b0fec59281cc9e570cec15f8769845e0e5a10bc7690676085a794c1d30bf93c9e19e815314f13c9628484de9e4718342fc4f2193420cec6b94f1f8e420d7278ecdbf00293c6e24385de9e331d2c5894f1784ee0e2a78ac33f06da0a6c45d88c10f8e1f4c3a582bf05d60784789c33f072d3c4614d836b012e0bb20c5c33b03160afa6a0c33d1a813c3e0a480c896db2db45844b1386c22c4a09ac13501493c3630886e89e17156c6f24f098e421bea558c063156102be0578b2905dd323e0e283f9191d3c1e0eb85fe9e0b0dfc1768f03825a1c22717c3451c5d3c061bf808d05d93bfe36a8b6d09e11f8e39f87e29dfb164c5b74efb8fb20bba77cc09709dd3bde2bb871a9deb16443664ef38aee14aa778c59913b13bbe3ca88969ddb0ca44554eeb8a120282662c35f0aa21c7a64bc36519890dee1bd8c96820b0e6c08283969dd30434773c10707313b9628684fc9dc719a42b08704978f09fc64d86968ad715ac5e34ee1866e22aa76fc19706760afa76ec37d19361c1a76dc36d05d53b660ca89dc9daf051409f83229dab021c0a480c694f329e41cc4c41878e12ac4d78c41117618ec42b8b790f2e16d46388d7b9af62ee63cd819883d3164c0e28ce90fa21f5442a8747101e21942d881e90862178431a827b09422ee2769c80d08613b462ca85970e612ac60ca8ab105853b3e106821104ce0a4a51dc195078e280416186c314753b3668085b09d97143c764c2fb0dcd3b1e3a3828503c93b1619f82c0912b22541604875850a21d2761c3f90f321fd458f4b5d896e018c5ae8b689d8306541428e7b1d7f1fac1cb4deb88aa37ac22c4ebd8bc6023c6b74ebb827614b275cc15902663ad42964eb7892e14c275ac13902b13ace0e2859905de025439c4eb180f20b6a32fc029004e197a757c32905bd3ab60e2809107f2004c58f8833106e1d1c3c587d903d202c41c982f0857b0fe40098b1f057a10ba755c3fd07fe268a754c35506ae00b2753c47b0ded3a966258ea38df63a8637b835106a63a7e23d802c9d3b0eb420f4e9b8ab6336a74cc7f70fa13a5e04888dc9d2b0bb44e1c9c30fa13a4e1b089249d230c8411f83269d1f0a6c19f8c249d1b23dc745c3311a393a26538832504de327a743c1ad0b993a162c88e5b9cb616c2741c36d0536300c4d54e8196c639fe42a887c9cfb0bb4733836b0ec539ee42b87c71cf316cc73bc6c5057d39061e384b9172339042d849b9831e26e2211c3450c861bca200c597053e1fda171c6370b26198c5c8870705c6177c4308b7914ba21fc379838f0d2d0b8e3318b910e0e1c142c986370846121c73b887f10ae2de44ff85b1152a0e8473c88030802139c1714e7988d6057c3fd8735079612f4171c2e30f2d39de3318b910e0a18dc739c5870d292e4633185930c6e22ec45c88bd10ae2de452e8bd713fe16c454a8b910de608d40af846b021a1d7c3cf89ab0331108e33185930c6e39cc38288bb117a215c5eb84230b6139d628384fa9ce7198c31b8b450cc6164c31b887f10fa21ec42b8a5d145a27fc2d886f30e0e08d41e2810d1ce61d647344e738cc618dc12f8257152a217c34b4e718af21a0438f4e6f82760282736c5a51cd7169c0074e69890e04bc4d04e6785da097c1774e6589820fc42784e6380b60a841604e618c3e006c22a4e5f87ba34c272ec4ff09362aba72dc3bb09b12efe1f18bbe9cb3012c03e4e5780c637ca3dcc7b905812f1e33483f5178d395602f87389ca702c4728c78b106d393e237830f8ebe0c3a726c78d1bad1f863f088b281b3037406c80689c9712dc4724e49849a0d62723c9a11b8e1e52722cb79158638e251dca3b09a9390e382866312ed39064e6877094c7194c53143c3878610a271fc74f002d26f64de87569c7b0f2431c8d8e8e6f167c39b4e3b9106257271cc3f91c6f177c36184ec9c6b38c4719414d895615242c7854b029938ce2a585490ead38c619c8e2f8c7e1bca5c8ca950c6e2e444ff4e2d877a1cd2715c3390de5383670689069c531d6431c869c9c4f05541cd4e25838a33a2711c63b0d2d06fe2cd81bf0bc1388626c8e1f875e11cc1f34e1d8652313a70dc52d0322138270cc3671971385e2a2894a9c2b016426e4adb8a222b6a706c0fb130d36fe3a9875a9b330af42144d8d895211b434a4d8b87e20cca6a1c3e11a6134de02c84e09a63141426c4d2f807a026267ac50909b933ce12b81e88c8b1f1c160416d8a2e21b207dc16d0c8a03ec2a288e481f719140b6833701f60a741bb853919e6) (ReplayFast.packedGroup 6 0x6140f287ab0f52215450189b513fe16d42f182eb0c7218ec1d08f810eb538a62c98b19072e0414674832d0faa2f5c43285e30bc212243338ce51c5226825bdcb7b20114046331901115292f162ae8bc49c470a0c71150b786c22f0285ac7750ef9321643288bd190942ce3618bc98aba2f226f8c6cb028637c23b0c5cb0ba611642d1801b0361035e30885f880bb1d6439a805d01ae1d82506c613141942c615a90af8566003a856c6830e3d422609d9088a157051461d50a98c0217e2853c6050bf142960758324a147103427d4bc78a6a23f23d1c7a30f351f963ab875b0ec61e743f28bc6943b228c3a58897136a22643ee8a5d06620a8c7f38e3119d20c2c184846f02021d5c79b81671439428633e87169ddf12dc1518eee85e70ddc15182f2a13f383447c4ad595aa2b2284ec2e31211426e0a78ce4a1332b547f3509783a20832387c7f711721c3a84acfe715aa3322560c3c707f22b02849c2a311f1424648f891911c2409c48d508f92320654470508d91f20cc47bb508b923e18dc48c508980a203d2834c71b20d21c5a843c8c5204a23e25e9c3c717a542162c985b0a10714ac840c48d08e212ca83fcb070a5541f60a48c7a968f018c5a3507b82b2056c08a801b019941e608c835c842f0a6c25b85931dfa1b243fb907707fe0ff43e6882f06c20da41b58da10ece00c404a89d90e721eec0c78217057d41de25b8b6f0d920ffc1fe87d9178141d64418a851c1d366625b83f9078e12ac6cc8b08a0e709dc344507185360244031815513962ca405649c39386272a837c45508ae11dc1f5506d861a236a835c269041d41a60a089f2a0cf006c1074dc184ea00e25aec1df1b8103ee15c80fa8e6f0a6c5ae46878c061cda342c685006e1a1a7c0c6c51f0137063808e0c81f71c0407d47378e6e37025dfc64b177d3e3e33d8f8e99ab169c66a4d358b4234d27fec4951ff93ece2df8fb29cdf01447374aed95da00e2832c3e109c1418e1bb8ce8a0c30cfc5d2481d903a268282fc55d07f210a471b8808a0bb0acc3664b21829e2c8282bd05709c1416e37080c8a0b3199c6d9505785a21b3282ac3371129414e1988874a0a31874821504f867e41361b680a91591412e2b08aa2a0930bd416e499b8832266a58bc1ad162d411e19b86f2a08b216402589fca0871454820c2fb0dd140fe15a86cca07b0db47be503b82f6075a81cd02303ad40de0b881d69df73bec434503590fa40ce52e89aaa0630cfc44a4a33832a363c5198c148fc705cc0d943498fc60d22817c07905bd40b619f88aaa057144c26e502983762a02654c2f50a2601e465450278c6e3a3a812c3611071095e1cc839d04ae0a1a811c17b0d99408614d82eea03f0d0437948798b2e057c2d9467590f219d280ec2b3063d097e337870704be402280dc3bb0b61406644c8593202f21542d850158536272a809c00b00f940465bd870c9093004c0aa82850956163c42388490f5a20345eb81eb1b2e16bc5a1500f846608e41ce500d84620a1a6f2c5611bc9402e3a88016a013164c2f050078aae1c12802c329030a0b62801c1710365400631d875697ff0db42c981c517fe17827ffc19505362eae19f8bab135531460e28c509ffb0ecc20d4f2d95863cb27fdc04f0d993fe619f8b669fef09844d04ff58e1204ac2774ff39e2a2b227b9c27f1ee53fc631f82830d2d3fbe30186e49fdb0fe475e880898ef0d9c63b4cab8cd632aa6e8c48b1ba129ae4168a2d14d53fae0d382de9fd30dbc337870695c30eec5704fe786621bca7f2c341072d3f8e15682de9fc30db44e54ba197420e5a7efc28507393f762ff85f703ee18ca7edc3c7144d1a4e0aa86930b1d3f661518b349567395c0318ab29faf0ed420d4fd58c7635ca7e9c0510a593f461da841e9f9f08cc1cb4fcd82fa07727e5c6350d221bf419483969f930ca45b34fc78376082a7e2c0f306493f0e3e2834702160b125b6c4bf16da1b427e0c4e11f7f01bc28e4fbd86520b127ddc58309f93ee61d883ea9f6f03cc2984e7f89560f1c34a8e7f0b613ed61d883e69f670ec47b54fb1897e34147a24faf819e034402580a498d70d3c6354fa785ba0b6408c8fa69f5b0ab416c8fab86960d340164fa9855e168c16e82d90b9a173c08c847b1f4f093401648798e8221e27d2c55d0e0a13b424484029f47184451b4ebd940620b471b84ed09e619b436184c109863af271bca03105a38da7d0c2f705f200727cfc0eb02353e762d185d09f3715cc7ccc0ef0a593e5e28384d8990f13146434f95855a3ac27c9c411142e372c65d8d0d813639aa093c527024e04046864f918df61bdc1a986509cef215c3e38e770b693e3e30681d30bf13e363208b3c9f17301c50b814301413e262c48a789f0f0abc158800e9f0b1c1c53a812104b226827c1ca4712453e0679a82a50e7116b62d68e769eff01cc03d80f69d6f3adc2964efd85363bf27bec29b05d53dee08c807c9ef33dd417582ed038a02444694f7791be24144848d1d11f13dd64a88e2512291cce1e387329ee70a0c4df433387420cca7b8c6fd06520e727b7c5930f293db603181551ea202cc6b9875100313dae23d83e69ed315943824f6788ea118a7b2c51300f93d8e28980c89ec309141494f5f822603d2524c29b14913d6e16d82df05ee06ca7acc56d06e21c321e4c3c90782)) (q (ReplayFast.packedGroup 6 0x47f647b897f112226428fdd1db130947de8fb91f9828a04f429751f7801203d429851f581f624728f9d1ed1c1a249448c891b05c6247a8f8c11101e947be30c91d8a3db38344914b4192b625fc5a08938a3d7112426e51e9853a2ada519c337146535964c28d6511321f744838ab71239408e81185fe83b7076c8f3c037006a0e128f2c8ed1236383c48251e3819a033c08a8082a3c3246c4828e0511a5477e48f8909061a235a8eec945096e25528edc54512854766706891ca3af12dc4a951d3922a12dc48951c3889210dc27d518d8b620a562a2893e83b700dc15982951d6e0c6c8c685a30b8e186430081daa31b0a54006835f07764634310860907ce00ac2398477136214ac2a891d3030a261c8ea91a110ae470a8e9c52b093e154475b83130566474a8eac8bb0e11474e3048623006e0d7c14886bd0dba0b648e8c9870e1222ec8e7c857239b25b48e5d1a1238b16d448391c1832a23ba8c6d18d052a0d7c8e091c50aa235a28e2c295231a3adc18991c1001a14ac22e8499091a0f9c22486fd06be137439486bd04f6261c4c191c52393260c8e3c6d50e8a26140838906a38b01e436c88a30e96389c46a51c38b6a25b28e0ceb701d600d400685751362117424a83e70892113431284fb005a056426e8b9d1f5e06440d18faca31b0a54006918d0c4218541f4518da33a46328dfc545128d46f670b8992a37732e446a518d960e46328dcd1b912f9463629585510aea46328dcc545128146de30e81daa33f390c4c2511385ee444a721d1a1116e26044c3919f1c8546d617b82d8a36725cc4be88f5121a0e3e14d838ea363264c2ae8958a35f46ac17191ad8aba253a8d5c55d12a146a64c6855d12a9469e1fc8952a34b0fe449851a392f20fe449951a1985225b28cfc8bb22ff215c8bf41db83b6060a8cec5a320b9466e0c1861f03b50a5614a9194a33315744a951978aba255a8cac037006a0e2a8c9c897232328b47218986a31f15448c6c35f1ad3261c6b48708a30b1cb437b42958566278c2ba918d230a0acc75b831b062603ac29586cd08ba12640bb8fb50e2e189c14a518da31a1174880518d8a5e0c4c37e518b8c5246262d386cca30f0a6c44851858e5e460e2ba852b09321c5a8c0c9072302261445b9032a3031f4444c86d111b240544ab517f8b6225b28bec44308ee0f928bdc2ad032142967d590a4a2f304ec02880a483cf06540f34375856a0c9a1b9c37306ea26828bbc59f09fe13f424d8fd69e5f0ab4797517585320a8c16f834f124945ce75b8c1f0a6145c627080591be545be37d86f714c6044c08c916d9d6e14c460f84e0a12f067c84b516b81e214b28b4c61921a1459e7c386cca2cb1b2c16e513f8b3e074489f51638b3e17dc2ff860703ad027e04f8502a2c3167c303915f834227e28aec28522a92b865eb880f0d2a2b84214515b83520b828acc15302aa3c728abc509157d426e84d839aa2ab324c5a151538bfe17f42cf8632a2a3167c30385f8a25b1044896514f980e45262bd91489f27182c7c9514d8e4644428a5c09b00ad45262bc8038a207167c881411b8dea046a8a3c337208e1f863f0830a947719fc51d50a38a0a428a8a2c181193d439634090e49e4719dc7915143882a003a8a0c33f073144fe30385faa27b169c89b85fea2771da414081eaa27339b42ff51378cf219ec01c51358d7e1adc12382908f3b1e743ad5133882e00e2898c20f041a090c149512f8b4a003a896c6130bf944ae2478418a253008428c80cc8f47031c08781588453057c12d82290f45449e0bd817504154496157800ea24702445a34469896e2dba1e1c4690785448625b8efe852b00dc0168f33052a195c1274f338d6a1abc1274e9f90b23e5c08c8e9e9e270cfc79b8397057e3cac0f087a3839a1e8c0cd476d86da17642cc8f32820f0cfc3f588af11763c4c1cc89ab04663e14083876ca23f1f4c3cb859917812b6656b8ad90a2e18b288ec397150a0afa88dc5110c42303a799c33f05361c1c45d88b911821f1c3e98a5d0e960bac17689ab1e560b040b4810b08de3cca88ccb1919c9445e0d085cea22b0a147135113833e0b62888c6fb0dee443e3278ea8a21b38646a58e109a7b17e469e85fa93b7276c588510b8bfe17e43028418a2131a0c38c5107912e26d47be5105864a04f407b48a7914e2562881c60515d9440637e90ff86a643f61a8802ca1f71bec37b90f986a6298a87bc7231f2143d616c8b9d05bd43ce3838a750ce132a6482894111da234c654892e9f9f08e47e74769846a1da2878c2a5037a3b6a877c7dd189d43b610e831ea1d701bc81550e9896e2672873c19713fe08e415f50e5881e17f206ac75b01aa1d9a871c249036d43862d090df8b46003a86ecea90df2436e12582dea1b315dc01c50d78aa21c6a86ac7350eb20a7c6ae50d388f61382868c1ad1d0e173c23d8fa6a19f0db44c650cd940626d459886c505dd432e1b682ec943b287436950c9849a092c17050c78daa43161b08a1ca18713ec281850d01414306016845f0a5542fe24c852aa17b13f46b6c04b014132860a28ca0879f0f3c6b6858ea1770fdc251842e871f07142c981950b6a214c42e89b50f621f3417581e5071e0afa85cc6cb0bf632ec714c27503ad1ea61428e2711b60be41cb8329020a164c0e28e2912460ab47ca82d91292) (q (ReplayFast.packedGroup 6 0x1374939c13f2325359e9398d6724fb15444c3898324f71b4444b8a2d19a104d6068888f026a033293cc52b24e22c1a93bc367123149ce6b392750c1618948e1898724e6260a93ace1f0a5549ce36a8897145a26d448e837715263dd2935c3671245482e1b3891c9de706544864d679ace11240ed926b1e7a15dc9058ef2936f248c1b089b6a4e314ac6a291cca4db16a40c0803902fa19fc38c86b504f13bce1f58b071de648ee29880292475359e0ed926b1c3e0f9c3178029005611dc29889b11de614ac069919301ea42242b8800900722dc4111867f051a09e435e81bb03ee07e43918bcf1d6a28a6063926d1ace1f7c3f59087053628a4937c33119c528a6490891912222454514891aa4db25cc49b897d131e2564514c3f9145149ae30586771c3e0f9c38c871f005200ac29886b50aee15d407a8bf7001200e42f5c22304f217ac36652699246243470288daa4cf48ac38388bd17ae1a6c4c05239a34248e292ec2ad24b9499630a862107cd27161c089c4a4c7186431283e6a4c342c4366525f92ee461c47751fd921e0a6c8fe525d856606d292dc98324b3482492bc6d324ab226480b896ca4a715c427d5237855a48da928c21d001d487690e895aa49f2d2448a524da11a2432925c1450ade2a2401c82770bfd492648a8091118d491e13b8716a48b248c921c90d24830cac91f49b7924625f44c789b711e938963e987450da624844798e2512f548fe491897d1316347447a523d8b2217fc8d0523b973203d291cd17f115d48de7d582dea39b14ac2968e1f232647aa3dcc6d3053a1ee2449c9711322263c8e6897a83b7224c0ed5235a2e648ce079800ea463273c222852aa45f00e424b8fb6a45b3edc0074f1382d23c4a915c9770cc626025cfc2b1173d0e3649888ef12ee254c1c688d4a28f0a748a352298a0613ec2878e6ea44f11cc1d783e4a44b0a6c4834f759eea239a0edc1db070d487648a80fb11fd37d66d08952871b0fe46fa41db871a16f40ed921d07b645cc366922380aa003a90ed21d0e261bdc8fd5221a3a624545b488c6a3f300d460f91f89bab0a746ea51f5a3ea241a90fce0d12494876296852b027a307c01b8384a4371b34296852b00aa11121c6c38d1127076c4499172a4271ca435e8628888b0ebc007438d871a42ac22291730dee464c26e84491c3e484c295508fa11e23e2222c445070d486621b9138a42b464c26e520b89ba464c8b951f7a42a332289cc3ad083111161c681db22e604f489c85510aea1c5438985711512111401c813d23260d7c1dd82690d7a47dc1d683b10bfe47fe4c2896d116e46842d889cd116230bc8e851f781a6003c02a91ff09ba2e6422485150dc21844446920b13020a6c4c288b723ee2464470833f1d81482e484890311f6237c42488c4a3ff015406991ff179e13745cc85e9089214748a983e706b647c28ffc907053624744c291f7916e451a8f8c2f505b511162228477096144e61c69173027a464c2958473075e47fa783c6111e0d0e361c68b0703b614c4449c0f30632224c0074fb98fa62c6a449c3b10d990e364498b0723f20e3458389b10071323e1fc846891272c1c2958893191e0e1a6b2cf5f0df9323e38986f6912700cc58381db0a62224c295855106be0eec6b28fb9191e183c9054c8f8066224c224827304ee00dc647835f227216128c9c04d23e144e62a89139130628bc2a8898d23261b4289cc4ff00a244e27dcc03311261544139827706be15c47dc860f130a46841dd88b7173247dc1d8800ea3ef1b3414c918112d6253c83b893ea30316c45c889cd23a622c47f34fb987763ee48d089830da2226442a91f69f7345e40198893089a112464785ff0c261b2c2d28fb9001e00a4015835b009a05640d980c905be46026b2c26904ee359435e92138e260e1a906d1a1130e1c2445d885723ef261445b918ca3a322dc37951cd85c626226b4c9830da6226442a91cc91270fa41f6800b11253596222847707d90d6e014802b06b5323e21b83ad07d1076e0ed90ab0072323c6b285a30b8e48326b2cc8f03b635a48558039070245cc18986fd183e14ac2a880eb056609a4137827706be0eec6b2918923ee46848e88623130a22dc4c38709117622e442b8a5d0b621bcc907c33f120547de8c4800d231e47dc889862d07ba00b40d1824ea3ef188435e847707cd463e36e8afa9acb323c0ed8c1f0a5642ac8c74c8f83b635a4855803904de09dc544800d06be483c2d185c707c2060c9098c1f05320abc8b9852b23ee034c08985510dfa485c66a8d650c2a187428a8507130a2ade8468c8f156e24744778c2f1a392ade48d91e11bba2ada647c97911e224cc46b8c8f12a93596544803904de168c0c182af0532359290bc4f5083135961af8d64a427002490952159a962862909c4dd23e245ca908c6f312320cdc481520f806635a4006800922e603d48f8802923ff47ac1f34d6983b647fc6b485a30b8e483401c80f1028a307c297520d856609cc903c21f030548161c180389ad347fc0ed800d06be0eec58383e90a56051401c83811ad2481c31092050aa2482e8d0898712da1c2445d88570b62482645b8984a40f05148c7c0390702463a902c6fd062614c26b4c5510c1e35a2901c2e3130147fe0ed8c1f23fd480638487072352198c8d551ffa3ee14c408986fd23f5) (ReplayFast.packedGroup 6 0x4c163078e1f07ce00a48ba86112606135c37092a1a3122232661c037198546be4c38df72501464607d91912541390e4c38985130246bc7215303a51a1372980c97d12e6262c47a92ff8cc62ffa976c2e31231464622492fd160d2ade55b8992946725d44928993131a23dc519890ea11f22ec5644b0783fa03ec1f4860f07d600a4583908f0a5545be4c2898123a2464445440fb83fa03ec976916f0db64bf66d884dca5f31f4c59a51a7901a469a97ac92512fe263468e88f6a43b487c90e8e0d1222238448d891f07f232140e286630bc94bce45d87d31a51286e5c288de81f7286c0fe861d0c06185451a8985156e247407d83311212241468e88de9b634a346d89172a44f00d48c9521b920a2a0446f4a1b943607f490d9226a5cb25dc68e88eea44f171c8b98da5251a4acc96784dd0dc20b8290dc1fd146a16f42e386150c06186c50d861d1ffa307c24b921b1cea489c26b86e105b9489e55f8985156e48ac746cdf7249d2ade492897f1d1a263250dc1fd0b8e16f451a8ab71435475e8eb89429bef4b944604ab78c36489c2e380290c3a0d6c8ec9175251a0b7a51ac1fd03b62adc51a86030c1e387c1f383e9005245d494686cd09ba179c6fb4ab7964e07f251acab7146a4a82848d09111f128ce31b8a32a543387c1f392750052423e2988b99199537de36d8718946b2adc0ed81fd25e64be46fb83bb0c4e28d4491897325ea25f251ac1fd03b64bcc55b8a34959b25ac4768883120928d6313844925f237dc1dd84dd00b228d448c908f1236247c47c8a6f067e2b3251aca3512f225ac476889d120928d6950896f11e228d448452a1a49a3a2c2c9863725414be63928f3d25ef1c642bb8575148937de6fb8e1f07ce18b4014835b05ee45d494682daa48723d454083610fa61fac3d44e8b9d1623aa892c177111937de224929c956f07f497985bd0c2a187436681db224a0a6430d83bb1bee1b6c28a850725f21c6c298855101a6261455b8e2586c224726fbc2991c4a137402c92431222248c48d891f11f224541fc84ab067e37da921d24300b20a6419892f712f223c448482c125f71f0c4da8a80a5ef0cc402c829925ee23b448282c10f8a1fa443a52f98db64ac297bc33100b20a6492692f71a3a239a97bcd1d11c60fe42558df79bee0b02892cbcf22494bce0fe83bb25da0fac1f48b070c42189c96092f325ee24fc4a48941128a239447e86371e954bde937854512e64bd647a890d146b164c0ca8a3511054bce1ad802922ea00ac366928d05be05dc7ad52f18a8a2612977c9451d162392976c1fd0c3616f491385c7143600a4975d1750d994b9e95a8958a5bb15144c5526f8a8a25f28f7c2df05b20be403f51758a6236945fb4a81838a2a02712d25318ce127420d4bd592fa25644c58bd5126d1e76198833f11f107f60fe879d24de1bdc71286010e5938964c1879d03fa49bc37b86fd1c4a0f8c75491ef0e59389697385c7244e0f9496e8619186e45d429585511c4945d64bf88f7251a3a4c8ba8890a5d335bc2f152e78c2e1cb2947d28f12ed3896947891b25520ddc712528f923a4a3c47752e58e96286648e898514322352970d2e11321486e157921aa5c7016416f52e1924a26348638992a5bf422429652dda416261a96dc91f01f6242296cc3671235482e91586d1112e28b49055197a32e264296bc13b0a0536ee6dd894aa5574aac382524f935e493a96ac10f17ed4b4e2848e6f0a054a3e151928ea5a3157448a52cf82262fda8dfd1bf131d4b06491854512251e760fe85bd24de1bf496092cb02261e72966c6d1113e203c8d3c97712622cfc8d38428a59714b42988575183d4b2664b89a0a58f007c1808206a58b25445b488d299c333844a952c38d3608cc34a52c18aee00d495fcc1f0a5549be0fe917301a616f4366829913061b4444c87dd130a49bc48e52bd90ca2cc295dc2ff018d4ae61fc8b309eeb24541b08f74a56f250449d8b09124d4ad62a2893aa56716f436652b1983e4a6c2ba871c8f3b2fdc36641998f3a0662957c28511d507f60fe8d451b4949c60e5923b812a3aaa63bc4b718ed462e025800e9acf0c0c44641fda4f2359c0fe8629089249fc1f58b07247517ae39b88d883fb07f49388d67230907f693892791ace076c2ba8571183e14c494685eb0dfa137437b8113089214743888bf700720f9c319918b0d9a074c0158c3704460bd413c81fd22c917ae90c83eb07d200e4014802b0c261a0c5fb829719aa17aa956c9af12314aae95486631992247a954ccc912354a9e1608902a54b25644a4890d0f5e236a951c1591ec54a862d8899f208d4a664c29295923a411c4835211a4121b4444c885514ba26142d89210a5271a0c0e985fea4fb1c7c94d852aa4e3359c0ed929525264a6493e9270a417482c3835293a53249c494b8449138e4a4c3145299a4120eec1f486132342260c368889910aa46344c252959ace18cc2249295253a4a6294fc2af23114a7693f9270a537126460f5299960e49f429552959ace18cc22481db252a4a5e938917309ba15dc8c952958c562c1c29589c725271a0c948c72f0e31389671288baa51f0ddc448528d8a5649cc298528b82aa0cc41b08a78a513464c16f528792b225f45848936a50b07243988e32a1270a6c84952838da2225c516928192a6482c549527fa2e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd4414486ff0e2216f2993c8fd032a239287ec6fd07ae43f24f4c9e912614c7e1ec90fd0df93b0607d83af076236941d691b30aea00e49888ec123f60f4c314931da52618ca760c0fb075e14c407583b1236615c46d2857500724c441d681db0cfe3b042ff826d23f6183453083af0a6203ac1eb802d236e0ca47d59190a473024481051b7a4723cca760d3110aa20ec41dd91a1263a3b040c291b707a244928dbc02d04360a2c8db824ea63b4c4433f83b107a60f5c317802d051246dc2de531187b647ea984c329049d49967d5831ea473497418f51c18de62b5656a8986a36f0c5436651b38aa24c12892c98321db24c43a489e9928625dc4a985c7896e2c222dec21b224a093a21bc2670bfd0fa6248849f0d7903ee21b80fb0b8e0eec876832907d214ac2969231263227a42398c1f062e46241a8824924ca00dc2de92752412189c8d9923923a116f62de91b687d343b421b80fb0b8e076c2a88d571f6e14c46d280eb062a0c5c8e083510dee1c8436d86dd0e4e1b349598591001e46240be868507d215bc01c827904f60a5c3138bd9930e2cfc4c0922b17b21c121f4c351005a0ca4052931107d2020c22680cd26114c461ee930f92ee261c4988953130248ac6428abaa38303ec8768d570a620c540758da5086e171c9879189238215d401c930b25664c42984d309120d4c461dd93110c4e46cc483897712da23bc8138980a62332dc1f3530b8e4a30d28e0c0fb21da355c298831506524c3c8c4855123824acc8b753099286498e4a9873711a9470607d85c7086e43b46ab853101d632dc93250ed81f6076c8e0923126320acc87651c19aae48b4159831f1ad306043664ab38ec6152c3ab443795661a349848437262247048d080fb03b60eec98e85511aae14c46d2930b0dde35a4312926308ce1bf475083170d4e1ad4991803908fe15bc98f898323421b4444c889710aa28b4534896d144e16c411b8705103b098c323837110394c960a98256a63f4c7c4c85323839e09e298fc6d3112e20b444f8865127225fc2a8858512b62d0423f8c451b1627626b4d3092382171c1dd8d68a61703ec98e8d571b4a1544559930926220acc0ae91c103b60eec985862526460c7c10f80390ade26144c186d1263e4684368889910aa25b437885b0a6472acc98592630056171c07d931d1aae14c4990c0eb06b94c7e44c889714ba20b4379896d0c8625dc4a98931188a362c5848e33008a1cc2985d1c10b8e03ec98e8d570a6203ac98493110566076c317930b263d4c7655993092382171c1dd92750c4a35a2559c0fb03b64c248e09311086e2acc6ab853101d618a48c285510566261498e91d106524c7e18f821d005a0f748fd531d915228b44c3931ba4561c12559c2b323420eec98c821d063e0d4492c8892886f4c448e080fb03b64b2c07884371566189470f89b1007219fc10f81cf051a09e2559c0fb262247042e381db15660acc4e3821f26160c7a559c1db24f910de07d92cb01d603c498882b30012470498485c703b60eec3148449089a10dc929931b0aa215d401c821f063e0ca498e8351005a05641ee80830bd745e448380c91566251c2f5895695671b4c44c8a3915654c768d083bb24b54c6e15991a107764c6410e831f06a2496a559c9431566235298cc52b0a5a11cc075802ca62f260c98ac6d3112e28b44c39313a4562b72988d23501f54c3e6ab922ca61b03c4193530b86524642984c0fb22e603cc983d207001d49464c1893122aa2602909c49b093e17fa903c5a720b9470607d85bd22e603cc85786cca33f25d447b838f121d2f264988bc9130146464c1890712da4704524512583e209e2779cef311e93f7e96e89449d0b26047ef88ee8b8f449407d82ad0b8e481c742844909ae1b8470f82dd0d9a3edc0bb800e9d0b03ec89282ad09ba01cc7428feda312003a742d12509ba2afc07d920703b6464470f92750a623a142b7841b1cde13fa742c5c7077603ec8928aa9240e2afc0ed84dd232249d42a88e1f1d0a467c311898712a60e36498897711aa23bc7f6838c9d0b369426e8073055a15d4366800f15520ab40c0926d063e2614904832912da3a144e688b123a1464603d9207055a0f747d5802d063e1b3410e85a88b8f03ec55491252322112426b85c71c3e0f9c93a8fb708ee4944156862f2426067c00752138c5e154416e9049040214742b89213130e198454189828b8f171c1f19236a323449426e80fb232201cc928c00f055a4622903c2ad2565464689284dd00e6003c07d912503b62afc26e807b00e6464490384730a5615441ee801f0c5e3694928930713624c164c38b751305481e1569206a323494415685bd0b8e0f8c66b8fab232149461569251260a18a2983c2ad033e00e410f81cf051a0c7c1698206a60b0f749035251855a0f8c903cfab005a4646928831ea24b03ec55491fa9d833b0451391bea11715144c74ec1852a25ca51ac25f137d28ce903803883fb03c401c40fb877607f451a80fb14661bdc37e872706523b0461b83e70c4e183c7bb8e0d123223841c7891a9d8307f451986f70db61bf47548473260628cc07d81fd0dfa0d5c754847322ea1bdc36e83e90c4e1b34946912522c92c1e151891c946703ec51a81fd160e46443048611260a0eec5198e0d25b624644708923211623e419f836d1d81) (ReplayFast.packedGroup 6 0x40ce984933720664b8271ac7631c694cde99b8982a67b144c4cc533b80ea0b823b7c5990bbd001e003876ea673140c21e84fc85d30fe41748c9ca66f40cc984920aa66b01ec270533381d214b298bc337053a0c22759c59b1d6533ce0e18cf2a613261c8198619251e260a2e1c5c301f547f69158706a393090418f5033a62e0f3c2e286190c96193481992371f5a01d418150338c6a47244c886d3261222644c99033121d26461b68990a39347248fe525d9e7a185c92e85710aa24ba4892522fa45e24da92ec5a30b42164430b861926660d7c4f28575001e03cc2998ffd266a260c36b925f113e241446f88ff10ca49744485335944a021c4c186d724be225c48288df136a071417853339e7a15d42d086cb21c203cc748832106ba00a4998c4631f6d49962d0800ea45f1514493505da45e273a0eccbd101f6174430c81d920ba06c292ec29b11f64ae446f43e981d649920ecc61910a20f3c1218249034a3f140ec92f713ca471c79e83e9027e1c4492e52f7a5ee26c21f4d1c71e7a04fc1f49311986a00e28c2c57521410f3e1e7931123094cbe6a388eea623261c4c183cf15524c42996c2b3064e09e40fe4fc5856a3f12959d19914d10f3e4c383cf2566260a98fc52d0a5603ac22f802ca56748ac5f84f6589c23d9426c525d84f200e2203c407001d471e428925d036131162a88a8295e33ff428143cf930e471c30b8619079e260c2a889770da2227c44b8865145a20b43848aa31262254c4778d8b07f231149598b08879f471c2a886170c3203ec4c1897723f616ac26586d1113e225c450880f145a1e2442587050e122a8c1318985126223bc2a484d909c2142402c88d500262bc42c683cea38f471c4c352e989b2138403c851ca56704ac36184c325d1471e8e380fb263e273c296852b25661382995c5a10b464ca64e7800ea63f260c988c6192613241c1b6925ea56743842e881af034e4acc4ca52f788c2003a95dc4610071471e07d89cf0a5614b407591c7257643842e852bb835e069c01692b388be003a8e3d1c723794a962a28992a38f260c1b691c6a52f29c4192826f04414a260838984a30f25f447a898f230e2432932c24906b9497612483229a7324e469c898ca41b0cfc48551ff8ab627628e7c3771d2546ce01092baa35f12ac49351a7a456261a8d2cfab055a47ba8c6c1c511c945fe8d285e4a2df48dc156823d24c9390e301860f07d928a642488da93cf2a74783487d847e09e2414c91111c62a0449745bd84e209b42ff444d8aea15dc8848038886f053c4d043af86a2279a0dac2b3043a0c9a07dc0fb00160ebc1d881db036a14aa14bc0f523263d7c0138f5a849f28a448641f78a2a2afa0edc6fd0a62369436683151ebd06d60fb80fb075e06d4006800b03b60eec12785bd259615d42bb8571251a332c7af8039004e043c11193111c86112422683d30c4e183c0d98297234248244b685b110aa21f48bc81d9019209e4330843705be0a644c0918116c623d221bd1a1241225b42d8885b1052493421b92a49c874b2c665802907760fb494b86db221247fa2dec24f03ee03ec0da85bd23f535968d0917e8b7b0ebc00583db0b792f668d0930e953b127c34545bd877614c46d2928d253a332c7af86e1004e16f430891fe8b7b261c54e91f4849f03ec1d7853101d636940fb81b50b7a15d401c824f23f528a649b894911ea25cc55888da886f26ac457885714520a52127c3b1075a0eec1ed83d307ae4824366802d055a0c5418e84370512184412791a1030a26144b685b110ba1f3483089068b7b03ec1d7853101d607dc2a881b503b60eec72185bd17b23594308898706da48326b2c55107620eec6b24bd9801a0f54301861d25661a140ec831d04f209ec5ec4e438aa20ebc6d28039093e15bc8b783b1075a00341dd83db1c8545be1d883ad001a3c1c4c383bb263622ec42b898522de48248d0918ca2df0eec1ea91a69c873c1c7214ec1928a255439b88d69acb1b341568d651b1f2b244c34d65a41222ec42b896d145328a448345bd87620eb41ed83d307ae00b421b861105121a142de832922dd10de10d862d0d9a0c5492e824f04d610da514cd8f11dd0f464b6893111de254c483894311aa12dc41341f7836a07e407d83af03ee06d431086230c2a003400583d107da00a4015835b22ea332c0d992cb23de47621e8c1db036a07dc1e885150a0e1b6c97b91ae87a306d40fb8615253907e639386f683ef03ec1d783b1036a36940fc83bb03ee261a0fcc575261600e20fbc6090c4618542a88bd1239e423a0dac0fb075e06d429541f19ebe4a220dac0fb075e002c0da81f10a6236946b241f181f60ebc0ed8da5236615d401c81f10e5e442498881f70c5107c68d9857501f60ebc6d280390ae200341d881b5001614c466580270446043c7af928d075a076c1e881f103ef0f4c8fd41f18cfe034c760860d051a09e40dd81f103ee07e4170917914513b06069862f0bfe06ec4c186d11132225c3ee89b50d9a0a647c186ff185e22aa37fc6f119c517ae1b0891887a319fc00686010c321c6435a81d904f106d607d83af0a6203ac7608aa9001643f4041931f076236942a883ad001a076c1dd91b30aea15c401c90f70dfe1a0c94985ff1d6a18cc0da826d04ce112422683d10bd64c2401646ffa1ee18a431583d1005a)) (q (ReplayFast.packedGroup 6 0x4d463688899112e4d543e2882d126225b43218977120e24744a98b09162238cc6c59350a6bb008c39191fb26ba1abc07d93350a5a1b4429584e109b2422444b88a100b201e457889b50f1214743128f7526c323549afc1551ea54d7601187230d5e03ec368889914ba1f748fd935ba52a4d66491890d26af0cac14e9170a52b14b4069929521261bfa578d33915e14d5644c8a5d1fce226452e89ab11f147368e6934fa69e14b29a9c07109c14d460c784c30e614d3e8c984e09af335e4016534d912e26d417841ff85ea03340ff82e0a69715c438b53498aee14b24dbc545136d4d1e4ac883912294d1604d800e84ab21945eb86672012095434b40238046261a1e4c05f07914d0e37d86f7069e3aa423d847526834a34270527b8b2627fc1e485b09a7f12dc69f4ff189ba3fc426c47558eaa1ffa8b6c19109b93fc60c891729dc714b499c80511ebd38ae4ec8a949a7f344469f4c4587fa2762541c51309b108ce2c989dc8047260c11980230e5a48ac6228c48879f03cc15a8e2a846708cc011898d079e25d44c9863711262a0c5c7d02d121d2a0e1198023079e25d44c9897f0b26224c3148a8311ba05543688899114221543c48193171e256c2a2894b1a6e3d4a5c7c5451a62252a541c233079e25d44bf85931326008c44986290da2226442a8193267a385a119c023079e224c314823312de25ac3318a830cc625cc368889f112e2f5c5168ff10e0e0dbc2a4881e846708cc4bc897d171e1b4444c889714ba28b44dd87051dc61c242a4854b0cd60dc44df4b8f92fa1b4431b8899113e29745eb89bb0b0e152434a866b103d08ce8b686d105c610845c78232a2db1b4444b8a2d1316198c56e4c6998d23e1a7e1c94505c62522644c95505c6256240ccfc3191112b60aa85490a96163c3ac8819095a120c2404abf8a262afa7edc6fb0d5e1bf2011c023130d2cbe59785b49ea309bc1904e2d853a1e5270ec0fb08f92c3610d831e903b1bec37b86511836044c8b64647a112140a268c8550f8a13443fb40238046260a091cb71207d008e1e7812300462c344b686470aa249ea323c5510dde189434686471f221abc07d8aa90dfa138419490ff00b2119c49889770da2225c51688990f8a215448391711eaa3d4415087090e0a2a8c1b8836f103a268471690848c8f4684368868d0c8e24c2597c29d031e2cbc3fb4b0d961a048c48e852d1892034c36886af11321bf43ee8e1c961b048c01189cf0a5a14ac62480f10d5e1a9c35a86fd06a243fc18b8313263e117400793230071191e44c88550dde250c7ed8b0d046e191a99fc32b072d47ae2ae8928a297034c6ea41238246260a852c14522d5407e66488f88247048c5ba486f87f2336a1bcc12d06f1191e2a1864710de151c3af41238246260a715c06f2295048e1e7896d130a47ec1e7802302461b42143c34b03520ab416c4123a342226442a8193024504b63218e2a8247225c516889f10ca226452e868d12ee11b412f8123120e108c40f4123913229740ef84e100b201e44dd88a30e9622843c48897145a22644bb836d11aa11b453a8287025a048a7f2ce1f09c13ef615690a500593ce675486fa8047008c4c14b5785361e5a40dc0250eb2206c5ab4e698cda0ffc2ef4b57934212b45ab4dc38fa22a024cfcdd3133e26ea6bcd33500f647aa6b7d33500592ace4dd8ab284671b4444c889711422a0c2a5854914ba28b4425866d0cde26ec1194b8f9132227c44b8a5d08da219451689bb04be207a240c4810bbd0de62a58378850f1c1c33789a10ec61d643de828702092c8e75486fc9377190c80f486b8ac20b1240fc5610ac62aca3f1c1c30cde4022280c46f0b61121e451874b06863b9a236c8550c8211ac842437f9502246211cc2811fc9008e0118b74846700943ac881b134212b4090858e83270eec5c780fa825f08f43f1402391de25dc1e7896d0046468431784210da2227c44b88a30e8e28b409789cd0e9615744a982330326250a119d1111a621abc07d41938ac615840c987070cde36cc7e7881e8327158c2b0836f058a1d9c40f8193046608e43a981eb1646005a097c6d11132225c516898511de04bc2a8855d12a6227c43288ef06fe23bc2828897136a227c43281c50bc61404178437f8e062e12162c5631b6504be42a8943113e219412f8897136a374c0978a75038a0bc40968db2825f250c3818d7880470f3c8d0868d06fe1bbc4b68977120e23bc76c81950c6a1b4c07d88990f8a0b144a181950da6226442a85b507823b64236889f10ca1d1c2ce88a30e96225c51687c5025e19b40118371090d008e3b1886b0c8e008c87382a11375121e7e7864710d621bc3b1875f02420cf41cc412f832a1b4c44c88550b6a0f0444f88650e8e1674369889f10ca06fc2ef85e1112e28b444c8a830e0e121c0978e691ade370c79c42c589c21bf402c8fbc80cb019419e82c4a4bf1384289819086ff26141e7837e9af31b4c44b8a2d113e219454185df0e0e121c0978db286ff23bc48386d3113e219444c885512da468476c864312ee464492f8347170a0dfc3368d78879f0f3c4c3533780e61382984c6d125c3227c947cbd72417260459f8694879f0f3c4c150338546375459a8125008626921e7d28f241640cc1e78a6301d64a3c4c18a431c064c6a947c983206619241e78619251d) (q (ReplayFast.packedGroup 6 0x225c844c9b52093254c4e588d495e3412416f832915cb1b64451874b23751ece0aa88d484a724741b086d115ca226448e87df0fd61f14483829d06562c4499f8769060e0584129819b042a1ecc3cd45c58046319c9ad852d0a56464c578908900a2479c73780290226438493c84630dfa1b347fe800d0b8a494c15b80bd05c13b8e839871a84af061c7718a1d0c5214b4295849924f2473412b5279a67242240288029218610242314ee3830e18a402e802326ce3b8c36888a10f12095c93c84e1157e4d929b5c91526be231a9b3c1870c52017401192790a5a288c12b8ee38a5a4ce49ad90891dc64d7662686fca6b74d74633525f807e047a511d25f09b1047e1cb839904a6047c511450188d614029aac9030b262412995c9191236244c48a859321d14c4631a927aa50b0cac484525d93023424477521b86b6118a617cc2f25c93e3624e84990772003a50ec03500661a2202ed1fb004601742e18187269e1cbc61d871a93af16642cd87351d5637ec27644ad881a494a02ec9d7030e008c50e898b12fa25cc491859324362524368889f112e228c5eb8865105a12b43308d952012177c1518c7103963e344ac84b707fe0ff44ec8da10abe01744d04f8d9f1a1c6a256c6d1112e164c9a584aca437287449181870c52008c90d86610da225f44b98593113e225c43289b50bbe0fbc92e895924db0ffc1fe8eeea4bb1414929521b93ae1c5c0114a1d93ae061c011871b06be486c7ef8a1d2581486e01189d7238b1c6c8dbcc3b239942de1ff8c449f1b09dc9ae90bf00713bbe15190b69dd73ebc09b8141019d017602e863b13ba08bc34b4d13a3ba344a4f4c6890e3d12b64918949095a25624ebc72f030f061c4c146b387f2076654089d71661061e0c386b313d2008c2bb857503b24c4401141d9804620642e186af0e2649740ec49e9830e1acc4f4932b03b127a632680eb0a591ace0c380231032008c35981870c2e15c42a8898521da061c01185c30c32185c35985710da24ba444b89b526aa424c3789171243623e2359c18700461acc40cc649169d1ace01186b31e791efe09980388d671acc8fd471d9226463467446b3830e170c339c52d09c204f48c946258cfe1c62274c2a3066e3092256c4b705461e520c3c1871305095e8d0894312a61b44777891c8387225c4da889f10ca22640e282a309d1061e0e180230d66061a0e1c02304ae2074339936323421a344b6897712a626143688899113e228442a88650f12212c0c992e90842189499e88ef095a23546e9855f0ab605542a4854b09c21d6402c89a1015a070c27585e28ce7061c33980230d6743dc8fd46738d66189412b881d0ce51ace011825726c6207435985510f7e1b42359c02304ae20749b186d111461d2c44b89b5113e219444c8a5d10aa25b44bb8985120e24c44a98bcb0cc2108c38e835f0f7e156c4f44257830e008c391825710321acc8fd4d79a6d624b2359c2ad00461c4c2b885770aea1abc07d86b30d9a49b41db803925d211f43128d791f56086c8db481980461c8c8fd802304ae15c42a8872309961b4444c8897105a1efc210862510aa46844b68977130a241c4778953238a374c7ff81950666190440c47bf912e20b444f8865113229748d0896d12ee2614483893112a60fe42118d8b1612178c26192848d4f002c231425780461c8c0c382570f7e1a9c8fd4873939e430a353c6250d4e1abc07d86d1267a22841818789111e4d9c4e980a126711efe12b862500461c8c339c9850c5f241c19f919084af008c0c386a70e461abc07d86b50c5e095c8fd80230ce64ba212bc0230e46095c8fd4673939e274c633852d0a560e0418c8ffd15e200e436684fb01424bdc05e80bb02ee05f410342578046061c4e7852d0a5603c47fe8eeb0c5e077c39191a10d1a1c044b68977130a241c498833f0da2226444f88a310aa297440788650e963e3421189530a962f2c1fc87570eb2178c43987bf04c2095c339915921753bae5788eeb09f54d464a7935f11a1443e4ac935f11b527a68d0896d12ee2614483893122823e347be81cb1641061e011818713d2189436888990f8a443c48e896d120e220c47749e980464d440c3881d0da2225c416936326b615444f4536b92d624fc2e3894e9c5b249c49488fb096e38b2887cb4f221e3f6a9b4c91b122a24448e98b08a6b7008c9a88d5f030d4a564a0893b1796249a6afc7170d3e2d3a1bfd2bb08c5061e8fd89850da24a54312842106fe1544011935126c646843468899113e228442a8a5d10ca212c0c38abf1abd4a561bf855100464d449b191a10da2226442a8a5d030e4ba407d81930c6a3f9c48c437f80464d449b1935b0da218948d08899112e228442a89b50f124a5455f936912d60dfc4755369a6c6064c9b3c4e126cb01649b0d36112a54a5652e87dd25294d6e368889914ba1f742958e1f25d24d6a9b1c5712696461479e867f00724d762b88141027a2bc4299535180461c8c8fd80230e461b4444c8a5d130a008c9ae85710aa21abc07d91a10d1a061c97484210c4a4cf43688899113e228442a88651096357e4b684ad92ee23bc46a8dd30959061e8d093510c4a1b5444c88970f8a20b49b188eb1232253c4818d5f06562c442a58549053a0b040c387570fee379c59c53638f8a21548e2891d1fce0cc42d78c15120d) (ReplayFast.packedGroup 6 0x3d2a003c2f3066a001c491898b12e624dc4ac890d09560cac0238bcb10c2219c5bc87c5102221fc5d28bd50b5e1a52023c2950f6e13ca003c05d052a13cc19a862d03be0bcc2118007123224b4481894f07f20a742f587b7008e2aec3618dc318c61b6c8e24dc3915e22a488f855b1c6d318e48c9047174f18d49b847b78cc2318a023c4ab123221844338b7914ba2044425887f0a9638c4214842f0d3636343ac915904fe4734785811d1341001e211805d052a13cc19a862d09960bcc29085930c6e424c3db891511fe0cdc37988af10ae1e5c3f08a6f0b620e8c023818f000d1ede31b87b7122212ac6318661174d318e8db871e8f6f424c31b85931fce22bc45888a90fa62de43cb82550fb6130426187b71796177c2f088fb07fe2cee1b090328f6f22bc42b8a6f11521f6c33087170e3e1b741af8b3b262e063c0cb87b6974f2e9c5e54b3b915e215c537818511622f5c5bc880d0c6e164c47d84ab16860fe4217827b0bc600446314423852a13cc179833512de24cc4848955123e0d8419b829d0b26148459d8661179621844348a5d0f8a1f743fb874b0a96108c5d28dd5262e130c0c7811e9677242402e8955123e0d8414e85930e2e1c7c36e86db1b861f443f4880b202a2c4c46b81491dd6004459d8dfd1781370e42a81930ce513ce19a84f3131625cc49b899312b226e61fc8c85153513ce1799093066a370c279896f125a25d44a7938906ee321495686c3157513ce8498593137218dc171890f12b624e482383f9115e2b0c5bc879715762d0426084c30cca27644d2855f09e526e64c6890923520cdc664852d1172034c877429585e60cd402e9203052a0ef43139339010e49345f989b909d12fce92089229373424c8488fdf0c6e3f9c97c88ae877b486c02e429585e6424c19a805d052a189c1de892312e623d448681c51b023e0a1dec05d0c4e0ef4274ce8b12dd0ef602e86271c5a18dc2a2891311fa13a44724295866a4e0c14a82f3066a3f7c960859317e60cc431b909311fa249c4d687e1115e460473d9055007e03f41de83c5137138b62c9891f23ba23c4681890897e718dc2c98fe7115e22a442b8bf31c59480e02e92030c4e0cd402e837927154ab695688bb0ad6447a9c6c3c717214e2e9c1937d1c2d4e264b7866312e94e1e49189491326236c486926b06194e0e4b9905912910bce19a82f300ba18749c0c981185e2612179c2f300ba4e04313938324ea4e1626c86730db61c6a9c1c05d2702189c179833526c62f629c0c2f300ba0cd4316851126ff195c9b8c0fb09b14c3e38d871723ce41ca977c51109b13a2e7458918a4070cd44c3896d24064c02179c985066a0bcc02e918f8c3a15148c74f3b89560a1479d85e4a5db27642f2518fa5de244a617cc2f1239314e98789530d862f22620cb79158624ec2ae8e3885e7314c976894905e60174313893703be25cc2c983351316463c4c9866312460ae41518c4085e74bb44b983351316314c8c789930cc6248c02e862d11ea142c99c84fb010e0fbc54c88690fb20bca976cc53231e4bb414a518f80ba0cd48c7862724374ddc36d9370a31f017419a862d0a164ce427d8c690a56103420490690dba4dfc90d918ea6ff462c44652ed866a3f7c17191bca487090c12282de90bf2d8c42f8b849b874bb44924c53866a01746298973129241643138dc2a0b325642c9898b126e0f1c6cc8bd50ab6157c405880910aa280c50085b1179608dc82c4dc398a625cc19a898b1246490c02e4c658fa642aa629c33500ba370c31392c1052a0bdc2c992b518ca12dc7ef863718a531964a28927095618dc1fc8fe7115e22c442b880d16f22f5c537842f152e2d0c0c2801118c9370e96083351b863a2c4b74dc3866a164c9778dc30c6e3f9c45787d31eea164c693c4b71a4d370e4788d131b854bb6976891ea6fb0a542a28fc2a6f729ec540413580f20be428a8134a6c7141c9bb4b9b9736218275ec8e711fe0a745bb4e4b8fea1e620f4c3c703d12b1e0b8800e8fc70fe4563469f9c96239a179c1c505e50e3670692c086f34d8c914852c866b25dc4c2869f130e017431086150c461a7c8fd896d23424dec498891d12a6157419a8e0d03ee254c2ae83f911de23541c68ebd078a214c4548dd306f2152c549875711762b0c5bc84f30fc6023c3b1486390c62aea9bdce7507de4dea0f4c01306ee07a29bdc91d03b223ba9bcc37712254dde27d93639ffa14aa34fc05d0e4a1c6c38b869f01f619cc9b146b3924624dc35988f4a6c70174392871726c6188c30a86210cc2254c4bb91a1160e4ddc25b937523a54dde3b886c910ca1f6455d8828a6eb249c35988e4a6e31c5c9b8871aa6e7194c37b405d80ba260a9b8d0bf20e54d9e1b0830c9d2b025402f8e9498a73f9c69388ae8fc30a8c1988fe706c21f82578c27f0cce314a12bc655034a174202ec05d26cd094e588890680bb061c12b85c300ba287433085ab03be187c29680d32326094c0d68af10d96174431a930895e33894578536f8c6a482a9b6c49908c5017602e936694cb299437e53678db2225c4da9365a15624729adc97924f32a0447850ab92ee2a0447745c594c61bf42e8824906b107fe014846280bb008c02e852d04ae171438f861f0b8616ac06981df04a64ba428c81ad22f20d7c855919315e20a6496781ff0db2)))) (q (q (ReplayFast.packedGroup 6 0x8a46634c4192a60b8402e8bc5130e473c91589af117623043a58981188238b425b922b135e22ec3e990ab20b22f22620c7d3212623f438e8c41166a2c4c493808720f90b866bd891d00ba349c5e291cf130e480445d88c115861d2c90e9241119a16b490d91150652239c0d682f705c1490602e8bc5239e261c90088bb15861f4c901924111a9328e37a8ca31d510b861708d030a59491646292418122371290ed1dd12aa235c8d48b689a4f35ec02e91a1178a47cc915891d135e22ec3e99203135e22ec6938952a4373864466520392762cdc46551f392b6249446e8dbb05463a6459b51eba3ca1bf40898358a3cb11d432d4c7385f2261c6398c52a013234c4688c452011366e1b389af1b3616b28efc3670b5d47164ad88dd121e0d8c4c64e2da456468484989af1c5a22ea838c9af1963319445d438d871a23aa61cc72718712f168fd872718912dde3608cb10961270e48a91d3124a2f1446345ad8b5a23fa1c7ce0514f6405202ed1fb0e424c3c8fd82950d4a001c39086e30dca1c6c1af9093187201748388943120e0cac4e1895280bb0bec28b805d16ee246c48c88f911c20e3c1e3891096ef017448391a121260cac4b6893116ee23ba02ec05d128141c6489891511f241c446351c38f1a038263ccc7912753c664a48f191219300e6018fe698df172c63783b89673130c59c4fa9834e3ea2620c6631881270e46a806313852f0e0e28bc317092c5e1b0815501222cdc3eb87d30f121fac05891150736004447a827b162d0d8e195829d096e0554186887706ca0d8c3e187cb0f8a20b442587e9187a0e744d082831ae546de606828322b1463e0748056a3030bec37251198a2e4102703c93b129623f46a5c8cb06ce381c6a58a92a1df0be40b650b788ae116474e849d211b479c38f506d98761c7a82fc6cd02ea17326c2c3311b09416617d816ca0ab0d8449d88cb107240ce53d8b369fbf0be43744b3785462cda54bc5930fa21f543e987f710ca22ec26084c31cd22a5c62189a49f874dec88a4f1992460cac9b388db05f648fa4e5c361054625f40aa898b12b241644e5809108421f5c3e987890fd6150c05887a907323ba46dfc019065a36fa775c97d0a1e145c82c4ed5924624349b389489cf70a8c74c8a809c5b475c3cb4d9b9b3622ea6e1c29d20a936067e1893e9af70de4296850b1cde13f26afc797020d191632281069aa712dc6a4ccc91a2222e269fc50b06f134ae6958cc89a070134088807e990b143c8204c77932649ac8364c639d262e9e46e830d121d095663b88da80bb244c49f893b0b264dd2003c05d000e095462586db16b71374597cdb109b116b648a893b061a233212ac00700ba095439085ad261d22968f28a8515991f96478891f12f225bc4848d8124f11de65b188de8b5f477c4a245ad800e017412a87211abd15ae37380c70a350956003805d04aa186c27993770db63122279c61b0c2a18744c0898718a60db44768779050a499a234c6fb26e63aa212ac05d04aa16bc2794423865602a21dec945219e477a12ac2552126001c02e84f303be189c3118469077a246c4a0897f12d624144a8892f06ee12dc56f856b117622f446088570f8e1f4c3cb8bd70e960cac2a18ee91e563c442d687e4877b424c23483bd123224b44ba893f129e0ddc27443bd877a108c492895b1272252c6cc83f917a6204c2c48f1888d325e44a2896f0b2611a2420c919120625d449f88a511a1108e2c986631082108c5d38b5b0c7618e41e384ab20be24544d788bb1172215c597442391fe108c47d4ba79082164c73f8b5b922224a48f58d3e908324ec642929488d325548d491a308d11a7e2c98d0289e7476412ac00700ba13cc12a862705ee1a7c3db891b128225fc4b5892f12a246ac1bb83c7095612dc54988bb117e20944068ac31096135421892c51b8a163c02c80111da91ede0ef87b684ab09544bb44f380ba001c14a891f12f225bc12a85930c4e1a7c27989328f6f1edc15c83bd125a25d48d6893f1aa6253a1dec593077a256c49c894b1d260f1c1fc8bd310162024409885514061d2c2d88fcb0bbd0ef63318841122a0ef448848418cc6164c4d788bb15862de494a85df0bc221048f58929216e3682420c857078e28042d8823702be0a8c6bd87968f6f0a5448f896f1266164c279469f80ba16be313837889e70a544a28d1312aa20bc8d485c689d312dc3f144238aba36621decc851795095602e8007052a18b44c082552672142c29584fb0766125419ac46300524b7a023c24b2192011c16c425584aa249448c92ff11c109561de838d066a4bfc14292f515020cb419787d50fa62f5c12a87eb223230321dec8f711d61a7c33189af0b2634aa1c6c975235a352219ac63516b6347214ac7272221001e0038976808f013c03f400780ba001c02385c3270a0a52179c6730e350a56179833500ba001c30e9245066a01748c78006832721047be404780ba001c30d804726c60bcc02e80070c3a0e32023c05d000e187430d82f3066a4872003c33500ba0a540038507008e0ef48e184d8808f01741798335008e189c8f9404780ba0a549b1800780ba0bcc19a80070c4e491419a805d000e189c274833505e601740038627052a14442c980470c6e424c848908d1fce0cc445788570326137c02c8894808f247c4788909174e) (q (ReplayFast.packedGroup 6 0x23d43129287126e20cc41b8ac307f212ac40787d9108e2fb4217858f166e199400a814f0cb120d61428a810faa1f5c3e9874710ca1fd43f58a11106a2c6432c462592b2262c3138a770a2e236c58b89cb12e513a61b0862512b2264c27489368c4b4ad4151862484ab15144ac825513252d5e5ab8295120d2d5e02e855116ad1ace359895896af476c4ac82a316ad2d764da882d1e223df427681c91d552d5e1b0907682db05b44c1476d8eda3b6a39bcb571175189625b87990fee1fd445c85c7199224e20ecc87711a105b66df81d902da25da1d5cb73202905b60b685930d8615441d58915124a24643128c53123d189661c92c08757254c0b682b90c4a383436183ab0e6e04e45e489868e6f0ae48e28c7716b918960b686c30e6e0ae497883ab922624ec4a58e0d1c0e0d9c09c87e3124d05b62a889430c4a05b44a9891d07561c841958c8f18ba4b944c04c8f8e42164c4b78d1d11d61bac4e0892c87570eac63bc36311a905b631289430aa24b049738c770b2615140b6897298ef151463b4625928615dc2ba85510e6e4b0439285930c4a00e433f821704d2323c2a28972991f18546d68c198d7e306435c473798724682312c54512b2354c46d41d983b225da2f1cb6911b9085e392862483b336fc2a891db0bc6076448a91d3123e1cdc10b892518a7198c14d836d172622ec3e989c395863c4417582ed09da072c0e4923a842f248c2a88721122a244c10b89191b5a31749b4891111c220cc1fc92bc8e6f476c49187370536270a39bc9130aa2231c48a87210e6d2f1697d888287570ae49428ec083b336fc2f189430aa20ae40ec8e0d075604e45e28c5312b52f1625b8d49130d04e628b801b0c4e339c2c28143027231ea1d5c2b9238a477c3318bc483b336fc2f1894323b615442ba85771aba254c29083ab065605b43908dad18ba4b940ec4ba39a3a238a0ecc8f1234607620b6c32b096e0a7415c8f1902da4a1c41788330f8a203c16084d317a927062e38ac3108e20cc4078bd707f212ac2a186f7085e163c31a91b716850f264b78933078e171c5d1882e87570cac15c8ebd0e423b341e48547065612dc14e83611a3a3a5401c88eb04a2323c4e083aa8793077c375829d06c20f246bc892d105e20cc41b8ac307f212ac3e2880f0e96211c217858f0a863cac8ac43c986c20cac14e8e950a8e0f22766c32b053a0ae44b783610fca3a542a386eb1266171c417885526221bda75ec98b1e3225cc91f8d991dd6316449b4d5d9b7e476c2f189430aa231dc39086fb0652498a39bca730e6d354e1958736991f0a741ff83fd17821f443e988550fd6485c9644c7792b2262c1b188da98bb0bec62e473b974a0b040c7873a8bc7178c48e4ba390aa3b322f1cdbf1286476c2a882b90bc638345d1918112b2354c4c94ba3853a31dc39391f30df62b2419488bb11821e5c3a584b72435178e6df894323b615d42bb87250bc6185461c8c0f0dca25645d1851705f61aca2f1cdbf23b6250c14e8551057249e49338c8f2302178c4a7892906563af22f1c55123b60a744a18c8f053a0cac7a58d79125a23ac2a3882f106620dc1fc87c5101e21943a582bf1aba0f0c2f18c970eae3cdc0f190bb0ec53d2e3928f4a991f25646478936a4f3154493c4f4b8dee18d47a588eea4f70cac14e88771106230a93cc32b24c52e8e14e88db00720cac6d1867f1745460639386232301499e3108517181d492e005800d056d11e623c84b2a48313041fe8b6ea43b0d946ea52179ae627fe31d819713fd275e36189d6a403006c95151cf8e024802889c415222541f6346907c906b2c2441a47a3a3261e8a637c5a118dd472e94e84d8a35716ac8e54dcf87fe373a8d3c2ad252d45be93f84d8a047169c81150dd80564372866c1c521993a261568e88a2c300ac8b751138b4a492a519c2b31465439e0069160a173003485c50a785362cd283ec5d5234d27160a289c4a0ab0abc8894e9f849a3a7a5dfc59f214d095e2d18256963b126c90b49cd8b3e2efa18ac315259d04ce09992d4838f1d643ab89a1038e1cc2438cd8d079908be1178237163a162c34e48158ba6173c53185a10b464ccc00741c78cce071c2f043c9896e0eac3e487c30f8a2734432882d0fd249ec5088543192e18ec3ab87630cce3cdc2f043ab86560a7425b82c1182a065c0c783c90a860cac3ab8759102a1cc41fe83ab0fd6325c22d88670bc6177c79b876b8cca268222dc7f50ed613b42ad845a87570ff45618b790756284422d409390e2439c0498db29c5b0dbc337870c9b7f01744c14d9b89861b5444c87c51622228c3a5885506560a746c890e7031e2ce43b987bd264a01a2438c54321ce21c493d4d7ba0aa2522693c5451219331e2a288da98c7252c631892498e739bc2964c41a39e2cb4900894112a246ac45d84b715864b12596c663135e22ec45e88c10fa62de45eb874b240631044a7921b054631c46ca8593065a0cbc59687969883198c4d788bb158612dc5bc87d30cc615746e284ed07fe2cdc8044bc5853a366a5aed1df123d0b860aa89251d262cdc04887d70fa61e243f5854301623ba41cc91151b7d017602e800705c22d7456982fb05f247625aec977000e2f1402e82e118e624745e2805d130e48ac71691cf135e16ac45d88b90f8e1f4c3ee8c41120a0cac5ae8f7d174a) (ReplayFast.packedGroup 6 0x25445d8895a80cb25544a8895b0cc6215c3d687c716f227fc21b88e7032a0a1471e81bf143e07ac1e080650eb21d5c3a88731002e0a845c344379252077c313911913822332141cc130dd629bc40d859d12fe15742a3828311da0a143478a95108e21fc3d58543168619ac3348436952b0f1c0ca88571cee2ccc6d7468f91da25fc2ae85470d1e22ec54a44378c7610da585c14f0b1d2a56564897e8f5722ec43f82850aba3d64386869b16c60dbc31d8ce48d1f0a140ca84b710ae20943d687c7158638f47ab81eb09da017c03180170e9e1d4476890d5074216d2141c97f0aba151c0ef868f09561eac423887f1176150c2c7814f0f6219ac33489bf050618ec5a147b18e1a0e4c34d47ab878e12dc42b8825101a2b0c3d784d50862362c02f80150e9e3b44398818f14011a3e4bf855d125e2cb464088d28b3b206c60986eb14de2a542ce855d0cc6151c3478b568b3b2d04210859c8d1f1f4c2c984b70aba198c5e48bec8b3b23dc1428c450fd621fc2ce855b0abe1a3c33389a11faa161c606468f850a310434d86350b163dc22cec285188a211c0ca84b70a8e167433386650f562e5c71e89ff086f1a3c3ac84370b1d1eae429885d105a1ec427685dd03c916762a38285188a21fc0ca8593096e31046ca869b17da18ec25383fd0eb21d5c3a88b0b0f5620bc430859d03d636844d0808f002d2c2e3fb8401161531160ca8857104a1eb43e38e3d1eae485c0f5806320152a56609881b0dd631dc54a8cb11683164c49c8d991912156c2af880b10122154501921716823fdc5e54a958b2612dc4068ac316f2284464489391b8a2a6c6228a9499130fe45e94c779826206c375842118ee21fc5968c89196315743318c8f8a8e2d5a644c1df11ba018c0aa8c890ab6157c647866713421d8c3a7801901661e0c42a9216991f3654739863b0a8e157c2ad87570ec609fc2c3869a99132374640c091168e39446d04c778842077c5618b2d18ee371433184b71586164c5bc8a1103be177c5bc89c1201131de4e088dc9037304c37589cb103623c44c6897918ee22ec86791ce98ef06542c988570fa62de42da8e6907822e8240dc9cb0dd6304c8d4854712f2164c4c684b703be31dc3f588471176206c8d1893309da0f1c2a1882f1066215451c880f0b6228043d7842d046e3c7240dc9cb0dd646a44bc898d1c5a1084867870d0cda2cb446b8155197236f419d881a98ef12dc632c7d31586314e2768bc987fe2f22609c9cb0dd624ec4a0893f1826252a620ce81172d304e4a286630aba164c5c988bb0fa62de454d8e6917930ff45d0c29b06da2f02375c96d120e29bc39086f70c6a272c375895293831e143e38f6c8dd7250c5e487eb10fe26044bb872113821bac5d0858d0df60ca47424ba1981a23ba375c7210a86151c37d83290dd624c24e0c72118262702375c6eb17420a0c13f88d519721d646fd926298271544560866118212f268d088570f8e1c842d884d31f921bea537c907130a272c2a28a6e965b145c578c627208129be49f894512820cfc2c9893b135a2bc4457885714de063c5964b578b2612dc5f683ff10fe22ec2a18e2d1eb21d8c7118756965b2de43e9829b1e221e5c26084c31d561ce42ef86650ecd272e367816d13962ade3938f9093972cb455b89cb1c2e4b9c2a28941127e164c19f829b159e0db456c80a90a9622ec26084c3169f1f1c39d4b2d9a4e23f24e5c9cb12e52ca63e98ac31e223df4176927109d9272e4be85931396264a56cc29b06da357a55bc6cf02da1ede9858725230a43643db49cb92b225f44a491b106da0a6c83b47b78e4a4c2c902871a8c4b32244a745e3812e48ea279cd81129511a60d68fa907530844106826703b90e360aa8b3716523d4a0b6c16d13050b866098b4e84ab23dc46e85e3038a0244660416d80ba15440b6852104aa1b0c170894112a2246c482838d12f211a44bf8cc9117622e446087d315861f743a58dc509da150c2a383a9012a13a44b584f311da43c443a8739065a1d6a274c5971da21ce43ab8791065a360a234c90508d249ba1c6c941052a49ba170c91d04aa164c361805d0aa205b42748625120e0b844c38cd1117613cc63242e1927e253c4b7897524ee1f8c49682e10719189648391fb08d31c8423491a089d301742a884e90c4a0a544a192e70d8a1b0c1b08545132633246e7911f1175189647e8d2718724d52274c05d0aa2241c8d089530e4a185456b86c30793196446a425592ee24740b6894316ae0f2402e855104aa13a447f895b12aa2b2445d87d31502239c2798c4102721eda274c4e902da01744a183c90aa2261c6588ac889d305b402e894316ae0f24274862509e70bdc02e8cc309e606b47d481dd04123d8414982d9048e1b2c743462582da01744a18b57079213a412a85510c4a1edc170c42102722cb417088dc8c4b26345648d13117113a625b8551121e424c682901e84ab2d5c1e4805d0aa21cac693825509d20be409c8517156e1bb430d937d26010f265ab805d0aa215d42bb86250e420f244a9483585ee32021e4c9cb08d20f2456c84b713021964461803904a220d21e4c2f70dca189c1e489c11261272e25b89090072094441a88df0cb223143758c5d11f63664481465996d22dcc59b462580ba15dc2ba8b570aa215144ac890d0072262c25b8251106a))) (q (ReplayFast.packedGroup 6 0x4e612b84a10272095c8d086cf02da00541a7905515521a3c31a86eb92fe263447b907d10bd1a3e12b8139002a1b3c0b6834f12da00248d082ad155218d462691ef030a05cc635835f15421a3a09cc257027212822e3c8a9145a13ce567898689434bc4279413984ae1b3c0b68015055a0d3c2508b710272171a347c55d0d1d04e612b84a10b521b3c0b68015069e468415682f7236a0b6c0c281a9234e2aa498f8d030c6a15446618139197a261c635922b06be1c3495988bb10a62b0c2d98d788b8f171c07591ef0366092c554468fa4561c322e3c2ad234e0c940158027025e46922c6c15511b913ce279894089431b3c0b68bd100290fce2bb932887bf00a4013865c835f009c0d789fa87873eac01680eb234d095e367816d002a057c8fd42558c3a0bdc868415f85060d3c5548a630ca619540758fbd14ce3a2410f89d1071500564a9801512ed038e1cb839b0652163456886fc803312dc14d8f110f2a0b043b385990b36395200ac9430a8a1b3c0b680150032261461c828301c648ac4c640e3850641f2062c3df0b95022e74882208033241c367816d002a022c00c80e310fe250c0af829b0a8a0fe414184b711ea3ab40e28d7d11b617944c5886710d21854607930b0e4a1fd43ec91850dca171c1758039017a03142a8835f18bd057e367816d002a022c141801901c6250c2a288f5126e186c0af898b0e4a499c17e86e482bf21fc3f58b63050a2c6434d85470b1a403c2c58ce48117038c45d83c3002a00644a180e3117621fc0af808b16924a92045c08b09562d2434d828511ed057e4a180e31176057c00c80e31176250c00a86cf02da022c45d8b4911ee0a1449c829b10fe12dc34d82570b0e095212bc87f050a1a6c2508b630c6a186c28b825707bf0f7c88042578ec2172c2e98249047a095c2d08fc5001d006600c8943002a1b3c0b687ab07e5162e1b4827f07350fce00c80e311760f0e5a4890e811730e44c691a9219e1c3200cc0150c3a250c07188bb10fe211c367816d003210841e1851b07e6303c141861d0d1e022a1f9cb490b16055478584210a8e15144c98543187226343a884ab07e50f0e30e86cf02da1bac1418c5d0e4a0fe42a3808b10ce21a440887f50fb20f0c2e38f110ab610dc96e408b87f20e9455d85e50e9e164441985450116262a21bc4ab086d1bae2a38b4907f2108430e86eb10ce21a440887f50fb20f0c2e38f110ab61d4461c815f8a8a057a3a8c98d1ee634e2375c3f9074a2aec2f286eb0e9f171c8ff8c548dd716444198545132630e44c6808b89562b8200cc6cf02da00544a180e3108e21fc45d801901162d2482c8938886f3dcc34d415f932646c45c9408b85064164917401983be10dc2c5806302aa1bac410882b14061e2c3e683a5168e02cc04580190e9e1cc42cd829f0bc2057c5c346eb8b16055403181df0b561bac419883710ca1e2c1d2876e8dd715140ef85ab0b16018c0aa87af0a861db437588670f1202cc00c87550ea20ccc6b98587258646a2375c15500c6077c2d583a50eaa0f3405987ff0f061e843e286ea8edb30e44c246eb853631c443b8b870676066a2c5cb4911b910de14184370b1620da21bc283086e20ac2c5c78b0b1510de14184370d1f219c3c4858a886f0a0c3db84b70b560e94663854502aa1ebc4c58437187a21c43c0829b01221fe44da8e7c81c7250c00a868f0dd6038c487868d16f21f4c3b688df143607143628eda8edb12dc561855d161223ec30d84ed07de3714043876d24891dbe3d780b30a861d523b6c2fb0036145c63d8e6108ae41ec1ef80350965038e5bc83a512861bac56180150d9e05b418285210f5a038c1fc85c7193a47fc2f243a587fa1dba071c4b7104a151c5bc87d30b560a6c7888c710a86038c26a805f0eda0a6c1d288f68f5b250c5bc8ac30f5a0fe42e38abb193a17942ad8ef08f5b00544a186eb0f5a12dc5bc829b18e2416449c83a58aba0db459440e396f231c425b83a509a60f3468c87f9012a01243c680e28f5b1e1489187ac8eab00643aa83cc8f5b2b0c3e984b711ba157462946eb92860054367816d0dd61eae1418d268dd71b3c0b6801505061a3c346894323b61f4c37588f50eda071404a90208dd72de4561880d0f0a12dc21b9059126e4a1c5ea83f9193a156c97683a587fa0e942ef468f9286005437589430f562b0c3e984b70d1e00523d5c6cf02da005414191fa8edb2de40df87d3038a3c442f28f7d06d23aaa375c9091872349a34bc29b0eda2b62347c68f187226348d48c528d1f2b0c3e984b70a8a264c8d88c528b3b15dc1c1871a8b17151421bc8db00c6443a1f9c55f0b1d0dbe8c6903c85071c8487d406593ca3bdc01c401593961bac00a890511fe23f448193551212243c25b8dcd0aba2fb464783fd07fe019200ac9cb0dd6304c00a897512d646b49c4828311762e4a141c94f096e31944b5406595862de47158dc4802b304c4e586eb14de0a0c4a8895b12aa164c3318065095639fc31a86390c760dbc42b8b0f00290dbe43f869b04fe21ac0f5c8bb10fe211c3d8858e802b0f1c255859310ae1f1c4068a0117a610c40c783f30a8e35cc37e87570ea20ca43988e63002901964e582830dd6304c03288bb03d621fc3f5854712b615842b1895512a2198c6ca8f730d361a5c2c5863b19ca0dbc1cd41eb92aa) (q (ReplayFast.packedGroup 6 0x314395801524c24c7c366852d004e0ab475c80f122f231fc01c8c73004242e41e8905b0ad531ce30881d30bf531266248c650029315620590b898930054624860f18a905e62fc81d502f24c3401c4c4998e6031401089cf002a1b34624852d18aa0ab436d80eb22f21b7404180cd07a131ce00a8c65002a184462a4c6d8dd210fc1074c558d9a14ac2968c55216131964e78e6c98c72f4c4984c55876603c4537c5fb1b8217da1ecc41913ea003a062c0150b3e180c062919d0d9a0ad400791430bf617dc53790b903a6126434540c5802a180c2cf8c63002a180c062872b0dca273c2cf83d91b5a31545e882fc98ab273c00a86030b3e14b4078803903a6467429585fb18a70ecc00743d9802a180c3728a150b3e146c17c8c5d18a600346b086cd07b23152629c59f0832314c4fc40c5802a180c2cf80c518c714ac62fc499092a17da428c5f9093a17ea3d7c85121f2172a062c0150f5e180c2cf852d01d6298c06247af802a180c3d74c5587ca44e485c47af8b3e273c29680eb14c617342e587af2272314e56385fa988b14cc079831921c21b32620c62705f6419a61ec3f91df9304e159932d063e0c9c122932096672ccc46d465d855a3eac8e4865c9803117c23e4bff95763f148574bed954e003a5eac3df0f412a9e15a8aa690a3173c6b0885120392f261b6829b038a198c3aa4bb1929e24b44b592b911d52eb663a87089727092c0db43e9806600dc1388dc1064e0c7c1f4820a971300346b044a1939e087c10d84a096ff246448d8925123e0b8c4914b57a33a003a5a3cae10b9611d401646258c4a25425a0c29b10ed2cce46988d705c62342587c12107312b862e7824b0b950de617d8c8c802b005402e857106f2142c92984fd20d22b6639091fa95a728744e94379802a01742b8837895632414487890d213a240a031cb7d15910176031805d13830a548fd405d802a2ac402e856f0aa2018c4e087270df61bdc61b8651022614c4231800b001a0edc5f349c193822b448f6921f1c1a427c7f988e095a3188c64249c1a37a4e1c56488c10e9615144e04abb9ea20c92558c06315432adc8fd46c18d821adc1358290904f0a6c558424f9292236c127890d12e623d449b86c7104d2a5600780a118d929be9148532943706dc1d449ff8376061410547ad89f613f47fe87ac80c7018c4c347f988ae115423b84b280c7018c3fc805d0aa24aac45d87d326c927469ad891e93972a0447548a985f22b4a3fcc063002a1fe42858a771066318c02e8551255623043a588bf109622ec1de88a913834de446588fd1c0a244a454c8d50a8e1f4c84981551b7a163c253891d06ee0e6c7808f7290db23e470c88c49067189c64247f980c601742a887f91066261a234c61d05ee11a2419c83319a11fe6031805d03be154400a850f05f632344c3931b245622ec4bb8b790ff20fbc27f80871286260498d88bb0fa634a44364871963623f2436c663122224641e384ab0b262e4c0f58e7f117e203431c863b109610c48ac858e90d70edc29848539222238442488c69037261c042c8331591018e8fd8063024602144c380150a16143c40d8551263620ce45f882b909620863d98b3f0b1d206e69f8014810b018c00a80850d0a15442b980a109fe0fbc40d40afa4564c6c45d8b79015d206e4c3931b11762de491587f9a3421ec62ef89768d0b31cc27e44f788aa0ec483743b592da056e4c0893111aa2124477408580c602144c3896d245625dc5ff88ee815f2a644bb4085802a0bec5698627130e02bc156834f15f647c48da800f00ea06a48608aa90aa20212057c063002a0bec5698627130e48ac057815b076e0ec41da84fb0aa2333c98d88bd17ae4dbc0afc6fd08fa43fa0adc6cb130e48ac34285a903024ddc2a8856f0ae64c6c01c8fd7117a13fc5eb808702b614c463f80eb02b20344101932306264dbc37e415b8aa24c6c45d87d30a520c9c483835f163502be00a82fb15a6189c36682b3001e4ddc2a881db010b18d4915931b01034a3c45e40638102018c4a140818102168c2d086cb02be0054287800f01e6273c7db856f09ee118c02b80290109018e04085a30b42057c00a800f02b615443d887f905fa21b437491770b76021c37e83291036243c4bf88f71272237414d81c50026018c057481ba63622ec46087d30e960db41cc82ed02aa0a6c46247f98b42168c00780f302b615bc365809b22ee015c5c4861b017e3edc60f90811b4d1ec600a80810b42168c007815b0ade1544365815f0c3a323417d8fb71ece03cc7db86fd183e0ca41a985d3010a061402b80870f62243c46e8ba515162d1a3d8d31b117648943e990ca82b73f4c27e4081802a1b3415a815f0ff2143c0408d3f0ae6056c85887b103b51fe600a86cd056a0acc3fc85510d9a0ad4159800f0532076c53180eb0a620ecc27f8087130e48ac5c9836d180222ea408cd7d17ae1f520edc1db0dfa1ffe22f90fe8ff3003c27d87b7876614aa3d8ca6306a63e7a3d7c5cb0dfa0f6487f47ad9cde14ca0dcc24903711eae135820e8f4309341ae476f8a161db631386e28ec30f642e5475596fe1c1a3a8c55d2635005600a89528e9f207c5644139975a0baa00ac943002a04e414a92f08e1b1c9435842578f663a1209cc6cf02da005409c825723f51a3e4e784a1a63e003a12bc34f1e11) (ReplayFast.packedGroup 6 0x144453b48b3923a3f9c459874b204a2352435c8d712aa247c42ed0332049211e61788d7123e274453d9024871f248c46d890d071e256241ccec5210d1af637186e50a2a0bf21adc15501220a6c3594065a306019214bc5151d910a1e17b828680cb0a5c032835a8d670bb453d914088e336fc3638eac86b70a5c01c85770e3647e43394297852e446c61a867f042e09a460c861506b614548e5435b852e207488d8c350cfe4d2c10b82691832188c30a91a10d660d7c019835b0d9a11c431a865f17ee38b402c86bd11a625441c6891a8d7b20e448a88cd0d7a3f9a41cc8d505321af47f388e11b7e244235ec8af11661e143a5883926d511c660c86bd01f612c4270847125190d6e40e861516e20ed442384d909c24a3437083b7001e118c1ad8afa908f2dc40ff46b38d6625f20ffc4e1251a01f41db81fe8b6f2b3448d43b59f6603ea14bc033076a1c641c08a89052e14545ad429784d20e041af82970d9a16dc28886e30dce137431382cb05f916de2db8c4b1a6a4e0214bc35f070209a42db8c4b21c20a5c28891cb0dc50a5e14b93808b6f312c72a8b711c46261448e9381003e1874234820b120e0cc40c28a050f8a1fa48dd43b5876a14542db8ea509b116de28a86e31d9216dc6d6937e8b6f18b42e184d8876b09dc33088471cc20ed42888e2326fe1b8a1dac3b50066198413b8dc104d609c4423871b0ae2107400f86cd0532398438d898510d634d415682b3120e003c637865712da16dc07d84d907721b84294820721c60c8a2dbce612412468400f820b030a06dc013807d09c20eec2db885d0f9a0cfc15f4c6f8c3a0f6c5708c6e9a6b398400f8d352412195c6e182f716b2081c07d82d109c134d630e8469224e0ada435d381055a0acc6fd800f1a6a0f6c29484e107d33dec19143b58cc209dc4238e610e3615c41da876d0066198413b8dc104d609c44238e6121c2195c38d85710d960ed400f84b5052e0c7c193852907d22d6470e8faa87d309ac13b83e91ef603ec2704297a1c2007c90486cb0066370c17b820702ee003c14b886a9b8724744c289070fc2370c06980591c590ed67e8801d21c2195c1da851126e21fe2730d3430df63a947bd84e0876b154487083b4908f211c72ac6cd1c87013c02a8e2c8edb14443b64e2da5961382423cb711c461c6c2b8855112a625dc49888211c8a211a715c575151d388e30d8a129c2f0fe44d98cdb0cce19944178ac314ba211c718814c9c0f195c07d4b1f9b7e0fe43618b1e9bf746844b6920911de25dc5c2890710c221545cb4dbf87f207140488efb166136be20c8a6e87cb27e46b081b100560f926d3c959166e236a6cccc5f076629ba6c1cce9123d2bb60628aed01e24d22514c8f5145224da6c0c00d007210643418cd49af321244654cc19982240a576c0c515da15d400a803907022b64884488985f22222636c2f718d905e62d382b30072279434181789abb074c6b04cb18d06003c2058cba95db031400a8c09139e2bb490380150c06273c73689cf002a03146048039002a003c83f89a698130e048564aed996200e400a85a7018a1a0438f885102e2317c1598aed181214ba63fc80f1abd3026075831323dd2bb66588039002a169c06286810bee105c052885103a22bb40108c5f151e302429780eb18fe34640ac86df018d34660758c7f02b20322604c51b181132c6062801517db39b400789eb13e642b401c49eb8d02104c2fb40c5802a03140ed85a50b4e27ac0788145154127ae4f58ab7002a18240ed85a70b4a1b2c0628e6d01e632c401b867b19862aec27b8bed0bfa2a2468c4bed89f213d402b82d30dd113de65b93308173167c208850b09ee13fc37480b9003927ae00a8bed03b639b407985a70d9603146588cc315760ca400a860f03b6167c73685e90c2203142a88d5d21fe3edc4f586db09fe026c1da4d5da41235e25f6c01503b6167c062855117da0fbc24d8585082236025f6c01503b6169c2d286cb018a2fb401b8d49801e03cc658c38b01152fb65f68a89196217f25f6cbed007217f40078d1984da2a9a5f6ca9d04e22fb2550c0331a91076e55081da95ab126c24f85f683b70054903801515aa3464062855103b600cc3458d5d1e0e180c30783ef1b03261c56488bb101a357e63189428b7b25548ee84ec83b70054062903f1abe003c01c85852286444c2de81db0646360487f41db802a40fc29481db077211ec7214d8188be14c256ac015240e031400a8d5d0c062f442a88907130a2b5490489aa9af347044c24d5f8b0a450c5374d5d9a32031400a856b1aba00cc6618d2713e62a9c8a14d5d9a32031401c80f1028a34fc6a4d0b10117022c1934d3f8766369269cc26b04ce17e2693c26d04e217e268cc0c5002a00dc909849b093e17dc30890389a27240c682c94f202a2342663c95b121e405446e4cc1927e31240ec4cbd87f61cc265bc029196d27ce5378a8913e617e2658c2770d15031655080c4993b45ac01c4c538a5614b40788c5314dd31964068c639302318c4b649a78826269a062c015018a273c2968e6d0d9a0acc8a19228818b005463280c4991f198490540c5818a31d49304c89945a31de8cc8ac898eb00dc01a92bb0a55312614d8902818b00544e78e6d002a0314307856b081649822b5c5fb0bee09d434540c5818a1edc20c40c59892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1842b88e75082a0a0e903932882f701840bd82f30b3e180c36682830c7e0f6c40588950a5a44e46d780550bf600cc1ec903a901715d42bb8dae8c7f173c164817509c2167602782b6850701842cf86cd0c06481c1418bd1056a003c1ed85cf0b9635840f6905109c23c8c1ef807c85e701842ce880b05e649d40bd82f31362167470f80610aea15dc98186df00721a0c31f459d80c2167479882f324ea05ec17989b100c2481c70f85750aee211e89c8fb7108d26c636e80fb1d4a195a423d12f14dd167603082f31c3e05ec36f86e11c5616747db91391cda29ba405c7250c1219dc31f8c0e85e71364405817b00c21b7c3708e2b0c7e1a0c01c857705e518fe71587170e3215dc1c282730c7e27ca405c80b108e1362429c0731cd9211e030920702f61b7c370859d139e2fb2405c17b09b215dc2ba80610dbe1ace2268683138d1136613803883270ab491b834b047a0c920bdc061032611342cf860307b61b348b98055001e05ec42891390bf511360c9806110d2387c545851522e63694069844d0a5615d435986e51896381a359c8690d66154439092091016211c3f08853123111360c98e1f00c221a45459207246226c489c844c95171b9c37487211c0d113603092071c3e3edc4e386830702003c22686db19750e360aa88d0857b0ecc65d419383260af4270805912a624741c688d494af40cc88a4a298d2a2d8c5fe48958d024232435c5a5083121a63928d2c909b0ecc2984847945225ca405c86b13151ea62d286cc857b018490382bd0b3e180c52b86cd17a21b9428a82b51ac2386c388915125ee15dc0e98038857b064c15e84d900c215d42bb86b3240e1ea45e8888f225d1ea666985770aea01843d482b501e600e402b8abb0d060e0403887191d223c7a3d4c061240e15dc4e383812212003c36d85a51b3237bc27046b38c223c3437287110072074c06b863f8bfa169458e43cf8cee27c215ec193003e0f3c03082bd1c350fce03e84e0879f018460486110dca1c9489881d1139e003c2d289eb18a50af65e88281911e39b20c9c51509b1054647a8973124641d448640659d3a1fe2030c0650e42261414080650e4a1c8403085710a0e39d456981510d0a428c20481f7079e00e40078381043e0acc18f8cb716a50546030857126c501864058ded12ee0194392880b07e6241c14d819320a2260415e863f0c7a254c49888d50f660fe404888470d66156c2af8369137e05445458060857b254c49888d507f2024414d81550d660dac19f89ab112a22bc02d87d3158639940488e9b134a40820c9c0650e4a202c1f98907067e00844c082bd0a2a1ea431f895311de0a140e2819306d20dac426917f0cca1d8c719484d8536218443487c50fb21d2c16082ef1d0a016478747a991de0a14498903516850af6477895312622cfc3d482bd11a90fce140919d055a07dc36685a107e643840518ab89017202c03287250e421444904884d03ee2bc44b68977162e23bc8138906962f25bc4848e8f11e121362888977241213641dd896d210a216c3c488d512a61ecc70a8f52901701943928721109a202a459c159022a1372452c59305362cc40ca8b9a909b25dc0fb890705360cfc32b8515109a0bec9b886e8909b48244b68c2511dd202e4bb80650e421c9490491a11016241c4c0893111aa254c0aa829b07f226cc04888470cc23314359480b80ca1c948d0880b0502260449887210e4a48244a988d5050e1c941fc89b30cc2211c2a8868f0a5a1c7c1899054908f20845d98cda901746844bb87a991aa254c498847111dd0a0603287250e42132c45980070f52029c28a81f70dd20bec9268bf3050227f49b180b51e4a0f8445242818f5222cc00385150dd20bec032872509961c8405381f7249a2fcc4528ded067e0a0448a891b123e244447083f9050a07140c9835f0e3e198479d42818f5222cc00385150dd20bec03287250e4207dc9268bf3067e132c05388a51bda424c290828109b20eec40588ed125e0a1482984ab06c244740c987eb03c63b4a405c33f21262e8c25583611a3a239c1fc84291016204c52e87c50fba1d2c718884685030cfc4bc836111e2274442687d10fa60a043e287dd0fd6211e15f884705811ea645987a90a0e1a12423c33f22824c5c8f4815302c2497a3d4c8b3000e01943928721108e248c4be898b11b625641b08155166e02441c787d70fa62c5c3c487eb12e602c43d4801111ea2d3c5ad48479166211c2888b71140a45b42964b718a2222cc00380650e4a007484190b6857b1b0c15e4847803e22cc00380650e4a211c601871f143a22cc0328007003e211c601871f003e42fc0038b710f55300e61d899916e31b7c90a852c908f0194392884696b71c7c17b8a1d0e3e001c85f87ab807237043d54b4f800e0bdc61d8999a3ce0e14544906a916701943928721116626644c248a5a1261f948488361114a3a2c2c98637135a1f8460188af0086215c3cb8b4f074616c25a7c331208e22543f088af01fa2d3a4ccc515130226641bc8c2e933324741518331014e132c29092090cae26644838fe70fc22254457803f01fa1f4c03490a71c9a1dca4ccc51505f2266407d86e891670194390898500ca1c942b887211166424c48e890706c223544a987b301221aca459c8b32702281400f8468916748244598984940b) (ReplayFast.packedGroup 6 0x17ba2f3c061004a468438c85e70776496c38c85e722e603ac6ab8fb70776018401286cd215e43f431a89830ce7468492b45e780c21cbc09dc0250ae215d420e80610d9a138426c81230a3a42bc03b89c7077214a422f83af0059009609d80250ae219cc2f3859f0d9a14ac296929b176601549a7914325ad19ce09d80250bce319c2cf86cd0ae214ac2968aa50ce604f402a80390b862d4a2f6c973121a3b6447a413b8bda00942b8852b0a5a387c9a78f9b027639b452584fd082a003c28486cd055e386a2f6c0250bda15c44358681139e39b42968c5301e205e2435c5711812274c5b145efa612260a2f6c0250ae214ac2968e1f0bce17bc2f692d7239917be2b8886a8bcf15c4296852b1812273c07892bb260d0c6e98e8a6e804b0c6c01285e70bde19dc5f645ef969e17bc2f380250a562ff62cf8c5f183e172c1ef8b46969f17bc2cf85e7004a0c6c030852b169e317c60f4bf38e3619dc3974beda0da2f9e38f889517ce16944f94be78e3e0e1444a8273083217f22f7c061004a0c6c2958e1f25d22f9c339871f0cc219dc2f7499b9cda266c0074be78a56387c2968bef09c24d3c8f5804d006a00ac231800d0b4a2f9a2f3c5e70b86167c366802506360184295852d00aa19cc38f8bb307b2003a5d9c00d02ea4db423a85d0969f14b4974934f01ca1712552c52b006e00cc60f934e8bcf009418d85e70cee3cf438b86af01f619ca52bc683182d179e012852b1c3e018418d92e90bce17bc330886b8ce61c7a2f7d20925c21b4449a8989131e248448584ab066e2a922f3c061004a14ac70f92e90a5a0c6c27091cd0ce601348f580350e3e00ac2f382139856118a012c0250bde180410945ef804a15dc2ba86770bde00e403083831076360418d886b083217f41338b4f07ce3dac23b86ba90d7008400585a51b3232ec9468531075a136c07a917925d20bfc28e810f018d17be4e385ef10d63dac07d486b8aea15dc6c085ef001e018418d8fc1239517be0308025070615dc18d800b0d6a17bc4c146b581f645cc32f80f48bdf018401286d1112e26d444c8a5d0b4a002c30686770aea15dc6c0831b25d217bc38c8cbf04e617fc1d9928d0a62136c07a851d021e46ca2f7c5a50c1a01841c186770aee1ad438985ef0bfe424c0dd8f83107e1bc48c8483f9fce24644708fff11f117be00583b30bde14c413c80f5004e088a1c1c723103900961c18213004920ee34181d30bf20aa643585fc842715d42bb8d810b3e295c1ed880a804b0e0c03085750aee2ecc2d28419138e1a0c01285fd15124a42012c061063645bc28e86ef0aea2ecc2d284190b220e0c2bb8d810aa2132c2908683001e17f401d806f0376074c27083bb07ce3dac23386fd065200944c1416f97ca21d2012c91d0db2227c44b88a1114626d4416884b0e96254c01283611b0500964078bd717da12ac2188d8b1c02163c2a7883b107e2fcc39880250552084c11b816e97e746dc34e4bed90ea238a5d9c3830aee15d418d880b14de36641d6934097474824569c6d11132297494c43838aea15dc01c85750aee360418d8061070616942cf83b523963f0400747ff9baa248a1c1c5750aee360418d806122de1b341c192930c660f64721800e87b3002c1ed92e9056d0e0e58e83ad07664d0218dc3d90ffe19dc5698c091e7a1c5c1c1831a958f01cc0c943c58da2225c4da889910aa18bc4ac893712e6243447a8f7d1de616d47938f1103820f144df49a78b4a269c01c431b8a5614b44e780eb06260c6c95d8039001e125422e913d005a2b1c7994ad38aee15d46c083d90ffe2b4c01c90f700c230d400786af056a03cc7db80fb1576118c9748cb695a71ffc87b83d90c1a180403089c514c21abc07d92e90b4a1b34270829900b22b4a18ec5a5077214c42f7831d04f11ffe3ff8ba30b3e467436682b5181214b497b81fc97471ffc93a8ba30ffe0a0a5d1c7ff181216944d38c9c8fff271c5d1859f0d9a0ad403085770aea360466783812212003c1ed84e109b2147403b872f02bf298c37e87ff02bd2e8e2ba83d900c218cc5d19219076a4a4c4e34ba38aee15d401c80610aee15d46c08ba3001e03cc7168fbf09b12e8e030838122120f6431981d30d06333c2d29293076614c439786cd02be0c7431a827904f64942423c909168623ea1ecc3d91736211c93a4b9b8b3e2dc61ed919d089a1b32423c3d90aea15dc6ab8179108d2d8e01c852b139e2d4a4f5c5a513d52d6e2cf919d15c21b3498f844d856a003a1ecc3d9181214b429589cf01e24aec2268b5398be169c97b444d82f2003a1ecc0610aea15dc0bc8a5707b219dc22680390e462d3e97484e109b2016428e806f001e16943668f8f05322b4e4c186d511321f145698b1792e6483c9534ad38daa22643e28ad3121a3bcc1614ad3920e2a2e19f8df294af15dc2ba80610b3e2b842e78a6f25d206c44e389f70d67074c8a843d989b2018428e83d90aea15dc0bc806109c201bc3598ccf0e2200e400785a51b3217e40af81d30c6a18fe4c089831262457447743d98aea15dc39786b282f7256447a892314ae236a030c17b00c2144497e92ee80c305ec2888061240e0f644e784d907a6003a1ecc061240e05ec288860f0aea15dc01c8cb101e60bce8b984d882f701840bd857113fa39d420b841505e60cd619a852a85e7)) (q (ReplayFast.packedGroup 6 0x23aa2f3c21b0aee00948b78a1b07a645cc2248435001e2c042f34a1b804a07fc2b889ef89c22afc18b43398c26074c65885a70bf108fe20583b883ff086c01281ff21d60ce41dd83dd1b6245cc26e805501d21124225802d047e3bd4908423f8ae2018436a8301120e226444b891d10aa26d44a985eb047e3bd42d8423f8c6a1bf437b8329048a092411f87131b2209e410881bb2472230a2f5c5eb1a090ce6012800b0aea1384946804f08c6119c23a886b08421b342c884cb21261b44908889914ba1fdc1d183cb0ffa26148e8854b0eb60ce41a288f8907f297441f486b986e1bf20ffc21b0aee00940ff83bb07a636c48b9800f09ba332c7af8435189a408c37e8213a34248420ffc575004a20f410d84d909c2144c94681ff042520f601483dd1ec9086e2bb8575043600e23ffc31709c1197673686cc89b7144c26d421b80c2086c1c092908437086c2b8802515521bf487f835307ba3d9427090eb062d1176309820884370e042b880250cae313422e8abf18d6086c016831721a517be654935f12a111762bb8575004a1174250846321fe3edc32e44a187ba11d4511853088bb002c1e98f64878b3f5c55785ca82070dac4d2402580c200944c140c3979625b2060d2092611009608180250a5614b47fe84a10182030c081852b183e08968f3927c83032434491836102232c543ff40c380c2030c1c192e90182138402c883d26b1030601280610186061c081852d0a5603ac0608e1f24624c6432685a3034a1732060c1030a56044429680f1257603ac4e7802500c2030c0c380c121be2d1a060c06101860e0c97481030a56044429680f101d6273c01281870bde06041af8319007211fc22e92f7005a08941e2828f033a138426c86cd032205f4060820a878b46841e245ef8cfa00e20c0c1030e3d030e01281030a563ff429684a10222040c295806101861cbc2f78181256218c68fc83848303040c2f780c300c214b406992e9030117be06180610222040c295852d01e200e424c8c16862f016409dc6d511421e249b040c380c20444081852b004a030c003813b10d64a6c60f803518150c4e531802d0dfa09242e6413b9c3e04ea061c10300c20444296852b004a273c07580f1257642bc18b85ef06261b3437e85911f66298c97484e109b218a42d481910da205f406180c1113e44c4432841c8bdf0c7c87f845d00710c5e18b89ef0df91286969937682230444081852b006e307c019934f0cfe057e1c0871e822300dc081802500c204443978ee30e2d044601b84b5020614ac60f80330a5a009403084e109b24d3c088804d07021284635807d0a12030c06085ef02be298c870800f0ba2172c0d086308bdf0e040198037234218a4368889f10ca1c7c3d5841c8907053c7b9410380c2260c081802500c2061c2f783830ae2120c4358db122e60f6c1f185770aea00e42ba84b1143618d432685c901d2003c5698113055e0b7a50dc67f0d760a2c01680e921c2417c007486b89c21364946851d00ee01bc8708b46890717bc08183830d1a01842b88551004a21ac1dd897712a624c448e86d107f2227c44b880f136a20b471b84291b16120c77749c5a0321b42435d1a109964ba44c2883d00b2136c28e80a712ee254c498891d12da241c1fc8d9b053a2dba41ec91d120e0a7454545ef80c2260c2f78d5722e63edc41e83db16ad20f6081802500c2061c2b8883d055a1b344e38fb51f6619fc23b86bb051a1b4444f88652342107241ec0eb0776040c0128061030e0e0c2bb85750daa226442a8a45107a12c401689c705161aec31a8977210a25b241ec3d7196e19761ec800e8bdf040c0128061030e15c42f7919d09c2136428e807700de193493285ca8bdf15c403092e9020600940c383830aee15d427084d90a3a01dc06180c1130a17bc01685ef09621b5444f88652342291420e828f0422092c35d45ef805632dc1ec8a1b0c5d10764bb895312624ae447743d9856600e410f89e5063d040e0308571004a260c08183bb2599060648e86d511321f744c2890706c247a2081c18102061384946857507b200342d184630d9a11d45ee43d9820613842b8806109b214740378181001e16841ec86cc8303040c2bb8575030210742e18d5707b60f8c8b98fb701d600b400782b3034a00e410f89e50b46173418f865d0f4110760818181138e4674270857100c2136428e806f018201dc06180250aea10742bb8381001e43841dc845f168e1cbc01686310e3206ac1448dc1040d06060818ccf0ae201848ce81811aae0f6c916418189c2136428e807700de057c0074103820615dc012806103020eec8b985e70bdd18fe6268e488bdf468492d45e797323d7c9ae8cca8303040c2b8806102774ba44c1891d26ae241a081c061004a46840c083bb24b6018401289c502761b2c4e38181076216a410f831f065205f47da84670ae215d42a884cb0a421bbc6358ea10e22260c99686d104f6225c451882d0e96241c4a9829b073a37cc02c8de70206137428e80a70a9f01a43bb883d0a9d0606012813b00c227142b892e909c2136402c851d018603040c08983130a241c14d8a8a8303260c97486cb0c521b4444c87c5120e0a6c16082c30652061437e831f0c6a06041d4863e827701844e285e70cc21c4409d8ea30bdd04ee03089c50bce198409d85efa412) (q (ReplayFast.packedGroup 6 0x18cc0e9813b030203a20e1cc7f113d03a60e986cd1cda169437e8c3708c614c40748359051221f20c0c63303a61a0c2a88c4d1d6a060413c82410445060631985190402080c7d78141121624844ab89471aa623620a0c6d11056228209dc6cb0bfe10641d9800b0a6245d47af935c81eb15c42a8802501ea1a0c89240f5804a15c42a8912501ea0e042ba85710276002c553841904da17f209dc5750ae215dc6c080f5107600841c087190e5e009428c800f1cda32ec6cc91390a62029468c87af07a103d601291fb0aee15d42b880f51b020acc4f1862881eb0e043778ccf004a15c42ba85510a4203d407d91010056119c23e8c010a5210640078375056a08ec1368abb06521b34892859f22a606dc4c182b50da2225c416803b258e029c09d805900ae021c6fa810b0a9d04ee483829b1be503d61c087190dea03d40798ca481eb0e0438c86f5004a003c09d8a6301ea18a401583af048e2a2c1f68529063904ee1c080250ae2154462680eb0b7614c419183b304da17fc89240f58c6a15c40128519070215dc2a88a63005a18cc31491e508f639b432e83b9014a0c741f7827b0402080c4c191e30da2227c44b8bd7105a16f4423869d235e12ac4948c81119101860a0871e804b060429581c3183e00d401b8025070a49f2012c06101ea009455f81810a56070c60f90a307ba0ab491893191f56068c09d82de838703d42708059004a34c455f8406822304444c740f58302070c2958c1f044a070c0c080f503e24a6c33f867d03fa14ca0f8c181004a070c1f083bb00c203d41c181ff0a5614b44e78c1f092a2d4c07880eb095e428c8bc81f1032208741af821f1216263c4ab835b11b1087e8d086d5112e22844da87891a26289c48393610576412210ed3192462087415980f5004a0c7c126824519ba13720f8c51303e2115c02c801b13061b4c44c88550f8a46ac2f541f182b2144c31841c38386060601280f5030215d42bb8039089619fc6ab81f107ba45cc7db930301d200b4145834b19b9084e0e9801b041507fe305818683e303d42ba8577030200e4012844b07ba45cc074802d0516015406981f100c20e0c1f08d570cfe4c0c77a84430892337435f863504821c4c13c8b9903a607fc4858921131e0d848a341ff8daa17b441f889883e3002c07a838301e63edc15a8381064232dc231418183fe06042ba8577004a0f741e9800f0bce36c4157806122e62afc7af837f03e107fe0c084e1004a4cf42b880610277016409d41818aee15d40c08038836b0e040da4181889645cc069802507a6003c07a867f07c20eec03083830aee15c41ae821f0d6a07fc4c1909303021b5444c88970fba26d44bb82130dfe271210fc06101ea19fc01283e10aee15d41c1838107b2087c1948c13039e46421aec44b22e600941e9800f1aae144c98180250a2603d433f85770aea15c41c1806107020f64075821f0f420d7475a8c1301f60a2c0e786bb05fe111c7d74631a4020bfc06545eb98922c5a225c57109c2016401284d90a26101e030813b8276260a1bfc2db033e0c0a1a5c24d04962e7a109c5eb1205070e0d2802482af187c88b40f580c2260c012821307c2070c0ab80f506fe0f741a583bb0ce50dfe030802507c20f741a58a570c6249f21a5cdb10a5a14ac6a283e884271ffc07ac0611306055c07a802506960f841dd8213038614ac1a58c1f092a009407a929b07c2195c07d83bb02ae17dc2c8921081eb00941a583e102ae36c40e180610a5a13742958aa52056112c2248c1f23d600d401380f500120dfc3688897060207744da891d226242aa1bfc34b038614ac60f815711290446088890c869700940e181a59506386a0abc1c302ae101c01283e1148a273c156852b0a5a13840788a1b00560d2c54581a506fd286e4ca84750d1e069c7ce45ef94c62aa20abc0611306070c50d8157004a0f741e98061144614aa0abc407004a286c1ee8fab07a60eec15682b90386108403084cb0a5a2aa42958abf24624c640ab86350496118c24c8495043643d4851902300b2077c36c8899114221543c485ef210a4d42545c3811619288e9b68c169437101c3ffc025267a34c43ff44078386286c01283e11445069601b802507c243842038ae1034a0874159919a948b00941f0860516b5286e0308a1b1305288e29689cf01d63d9250dc1c30a5a03ac29589cf004a3d941dd9231183e4a6c24a9023143619ce9048672943700944e7852d01d63d9491882b31dea0eec41e90ff0dfa1b4c31a9254838701844c181c30ae200944f7cddf0a260f843ff47158b3e1b32250c60515e62efc0b886050b3e2efc6ae9102838701840e1898287d32c8c626865b17ee086a0e1c5770aea00e401281c30aee15d434183e909420f4c1ee8d570a622e6400782af0d9a05dc0f885e79f560f62250c3e90ae227bc01243e9838609c4012871109421c541f48aa717450fa60e186832342009438884a107d20eec92c43e98386009438884a11746070c13880250e2a1364270851303220fa2250d3430dee1bec250824d0cb507fe7368afc838715dc2ba8039004a07fc0e182b1266e01cc77a83bb07ba45cc074802d24b2086e5918ea921b5070e10d85e7241215c401281ff0aee286c1e98db122e6003c26e8f5f055e10d416f8ef5204606140cf89dd0daa24744b5894f0386) (ReplayFast.packedGroup 6 0x1b54451874b113e2f5c48f89190a86371c3ac822f0c76277200bc03709ca1a0c139835f0baa09440198e6d001e17fc0ae8d8107de108419c8017224105e61968758802f1b44451874b112e26d444f874701223ba401889a10ece1e9c3a9801702f233a40e6913b1ae505e6470854322761d62067c5a50f6e17fa052c1f109ca014c856827306be2fbc3418c09006e0294005803b02d2260c34186d5112e20b46c983ef247a260436a8897105a364c1f78da1012e151c451874b136a227c5eb88990f8a21542ea8251123a0a8c674811512da150c0bc893103ca04ec253848924b9029625b84e5215a09bc139835f0d0630240198037014a39b42ff89f307de1edc276800f02d2106441788370fea0ce421e84410f8a1d2c45086d1124226244b888f30cb20a1444188d90736242c0a482af019e032416a818282d3167c885405380a6271a0acc4b71132225c3fb882d0b36364c2f18da0822b0cac7958e0f02d22c946d9410fa3a6246c48a84ed09de025404b8eab0b360a9487440e9865a3392029c575004a014c33f80e9002a085c392860904e609a454385fd183210ec57a40e980a615c401280e9030e043c0ea816d022a4b9c012893b122a25448a688ff21260cac36a83611cae226444b8891119a1f144da88ef00362c447be828d13fd045601291fb01d215c401281d502da014c1288551229a250c25b86d5112e20b44bb891d120e36841b0809516b9043e4c180250ae203a42a890ec81d300942b880530cfe15dc2ba8551022a18042cf8aff13e629bc2fc8a3b07de06ec08780e9196205640c681ff128e23f41b091070da9043e2b88053022a18042cf80250aea15dc4f98a3b14de0fbc7c78551227208043668af3055a0b24087820303ff07fc36a908a840735ec48942018aea15c42bb8053022a18042cf8a6f22722bfc7c78d6083ff225c4168d9325cd04560298115229a07f601291fa83ab00940298381147647ea08ac0530aea04540ff8aff196205640ea891d12da260c4838d0711dd075657f828d03a60754109830108b9075633f8c7d036e09e412587130d71063649091d3122a1d24276415980160e0407982b5147613dc55d41158ae2014c2ba818d004a15c417f83d1021f00842b880250a3215dc2ba8faf02b2043c08a8029225214c43538cbe831b183441d405380a606340fe8980831b009400a86830aea15c4301859f1a7606342fc81d303aa358489c86cd1962015496541fd83e200940298aed002a15c42a8895312da247425b81fd040222241e4420192a62474483820111de0d8c59688d483fb15c44a9802515da247400a82510aea154449880cd11de0a141b082a303fa2d0c31a8b2724110806142829d0656065444e911d130a0d7c390910883fb21fc44387d315861d2c17682eb1b16364c58c8095037a0fd44d141f1804a250a0c6c025002a1a0c57685770aea15c4301859f01d234ec4f9880b227244246cc85cb0e421b341ef9174819b184441d4053930615c44a98053031a16ac06682b9004a09442a889430da225dc25b8897105a13bc6c98b090a8e0ffc1fe86d1112e20b45b48097012a26843ba87fb00ce208c23583cc83cb12dc3688897105a13bc04a809716d2364c4d087670eea201403384030666208a081c4c30d8e040c5e0418d8ae2254c0128551019a1b4444b882d113e21948d08251128612dc6c98da1130225dc4b685471422150c1fe8097012a071c755863b031a2772066c98300a6033434180250ae209442bb85510da2226444b88a310aa26d4416874b128626044a9891d0a8e12dc6c98da107de021c66a90c505460d846708097130a0bac0dd85ff0b221b2c736859f00da25b402b854307d200ac0bc8931027623bc0d98eaf10e905e650083f50ed226fa07ac4ab07ea2d0c241858e81d3167c3028a6f0816459a066c68307020ab438c872f14ce03cc32e40539306241c01285510ae21b4444b882d136a226402982511286254c4bb8d931b42033436285db05d63c4404a89d6819b15c44a9802512860a6c79f4053930603d434180e9004a15c42bb85750aa205e43028bbf0b3e06ec0e981d514de424c17f86d51962225c4da882d09421b3421c8435009e014c17580cd06c248820bcc5511286241c36888a30e96225c41688990f8a09444a9896d123a094c2a38d9306560a740c781970a861d5c3ac8c971be6268402f8cbc81eb03a40bc80f5130505e62bb85750c0a05e465882b50e2903d64c080250aa215c43688897105a227c3a388990f8a28e442a868301d2250c2a18953120e25b425b84ed07de03d4477813b8c263ca207ac195050a3d5c0f284d3037648f451340e9804a15c42a880f501d243b40b64111a35e2512074c5750ae215dc34180f5004a03a4397871906be09cc09d859f0bfe10641d9853101a6476c088413b920e424c904891d02763bd40f889571dc225620f8d1bf1dc243a44a4413b9b021b2c15b831b00161062074c5750ae215dc34180f5027603a438982730302181c2cf86fb22a61b3418a884d0831060637d863f0ded04ee34185750ae215dc6c0883b0276167c2fb91391ac104ee2b88575107615dc01280210a320bfc09d8faf07a104ee0ac811726b903a62ba85710aee360407a80e90b86167c2e286cd00520adc0058055169503a62ba85710aee360434180f5004a)))) (q (q (ReplayFast.packedGroup 6 0x1c6c63380e50d1203344a186a1000e19841f781150272102419a852d09fa03bc21a800f0ba606844db413987de0f1408ad1b9234228aa072c053002e00e461d81150107005c01d8c6700a63d0c34480cd0072009409c83350a5a289427e87bf01de03941f784110be2450c28f858101061b548d9889f101e07046af4139802e00ec63380531e861a240668039082a169452580870daa225c36689b505322cd448e411d91fa381446540d38eb61d5c39c80d3012a399a08acbf30e3d03a62d3888c819f06b42e9403b804a00ec8fd4093820a426a01dc983019e1bbc012803b1286254c4c08977229a1b544838899112e0a6c42a87c5136a20b42a380e921ee247440c8a47214e25b40e580928077033c012894312a625dc36a8897105a00ec074c3ff022900ee01289430daa225c4da889f10ca25dc0748c71074a00ec0e58369027100ee25b8897105a006444f8bd7113225dc4d087670e6a3e0401d8f3481d300944a184b70daa225c4168019113225dc02986610cce26843b38775023a1c7c1af80e90bba176427882e70fed047636a889f17ae0a6c874803b80760562074c6d91132228c3a58ee9096e225c4168019136a227c5eb82eb05e20a9c7c0809100ce208c2a183331f963dcc2c3869c819f014c5f78981019e260a069c7630e6202547ae40cf83860a8c06780d300a6005c5f788950072070c1b081830cc207540c686d5112e26d452388a30e96227c5eb811d01d1075608e81c10daa225c4da8a4711461d2c44f8bd701d33ba407441c3819e24720c6c59f0c0e3a1c0c6852c8383167c303852d01ca298c4358312831b0394531418380a641b20bdc2290611034e0298bef1302034c4c141158ab6364a069c025019e014c44a8bef002e05ec4a18039023a254c48e896d06c20a8c36a889f112e228c5eb880f136a20b43a5854305d6412477481bb022a034c49880e90036184c17a913081d30d84477925d1a8e0704074411585460d8425b8c9b1ba204520bdc02500a6225400b817b120e247419591910c26424c36a88990f8a228c3a58897136a389448e904904a64cfc674801b030a09ec7e3417b807204747128943120e1b5444f880f11461d2c4a9891d18c624c499f83f50a8609fc08a416da2b210c20b4c2b318ea003a0afc3ef1abd05462d381d110a104ce1e3882281e74d7c46540cf802e014c067852d01e60c64902810f98ea3fb2069cbd3086e0fd44a940cf80a61c7c34080cd80a6327400bc01700a603340128015135200cc3418aed215a09cc0678717182200dc19a852d09fa464c36d850f0dbe27cc00f86cb0b3e169c4cc888d23b6093a066c037004a005c00a868300a642b41398aed019e05a460889f1241209a41af83350a5a034c066860f0bfa4b0408787e11315043e307810f0fc20e3c636817a821f310444487e102a103360199193006e1a0c856827302d21c5c6c080cd17ce003c01086dd00aa1e8c44683d0802f005c4c141038fba361200bc025002e47ea052c59f2151005e0298103014a005c029810f000e00dc0128943123a25dc15186d106c2224444b88a311de26d43a582eb05da06ec0438a2509fa1edc296841b0a1a10fc46a87b3061a0e6c483827b041606b40cf8b99001d043e00b80a5006600dc0298025215a1a0c13980cf066a14b451284fd23260fbc208851f021e070c368410f8b3e45443669167026646ca052c1fd014a014c08186d5113e219400b89cf021e4674007931f00561954880410f8702319c330803700a6273c60480332342177c1f78a2509f6430c0508629017602f45c287ab11dd005e00b8952814b014c60489768077156c2cc859b0e6a025489085d703c900662af8ef8802f00948fd8053020600942728017003205b401d8053000e1b4444c88970f8a26d448e80a5030a094c0d690aa814b00dc02992bf102900ee0f8801709ca009400c816d096e094429086d1112e26d4416803b12f2247c1518a4703060294276403b8a42094401284e5002e07c400c8053000e05b401d815f0da2225c44c89b51142043c2af855b0e821d9c40b818d0307156c1b08eef0006060a0c6c4b709ca24642c9854326563cd41528f811d560f0422d410f84a20094272801703e205b425b86d1112e20b44da810e82bf12dc3688897105a228c3a589b5113e2f5c48d854306c20a8c59b8a4705da234c0dd8097012a060c2768115094e0fd42448d090d3624bc476827b00360bd41074115831a268201dc6d11132228c3a58897105a26d43e2811502be156c2af90930da213944d0803b2655057e25b84e5021f13b4936810e822b424c25b891b120a0d845238f1106563a540c1811509d900ee1b0803a8033260c029815f04e207c400b81d512ee1b4444b88990f8a0e0463582510abe156c4838f21003107962af89a10b0e4b0c6b941d5802e07c425b86d1112e20b44da889f10ca0e04029815f04e231ac330825109de13b44bb89071e2231c491d4019936a006448341038cfe277a052c3fd07fe040c4ec84ee802f1a0c02990ad04e6302406781f117de029400b89828077228c3a585430319005e2ad855f006e1394341827302d20d7c1288521002e00ec0c1418d9dd206320c1c55b0abe1b5444c88a30fba1d2c774875d13421d8c3c980e103060a8c67e832d072e089c183418d9ee61d6419683968307) (q (ReplayFast.packedGroup 6 0xd7430481e506c61c94393859f179a172c1a586a1014a075c66187b704a50dd60ff8c5686c707942cf8609035e27341ed8d6e86bb07942cf860916b21b941a583ad17f22bca1a5c59f15ee02da19ac8db1c32248a199c037052107962cf81e4865b1ac43508e868643188c51b431b85360cd218cce9120f20c8218acac906da3ee445d42ffa1260c542a889fd010e216402c82bb0666294417f43158a0e385418a40ad8a0e137428380ad0aa239d44fe804b09b201f41d6802907cd02b615a80ad0f8628b418c8ac913250c6605687c7115e1f2c42587c3145a0ad418d8ac912ea24e446e890f067e055465c85490b1e0dac1b484a3156502b615a805906360c64056801f16ce0cfc46d815505360db4161839b030a09ec10581bb170102b648188fb121a23140aa836d15920e6445d88bf06820d0c42b8785109602cc056858f1b7a109c04486f10eae3b442d8431b80b21fac3e383190e9a1f9a18cc90f1ff2264a18ad09305762b2445d87c705fe49ac93442ffa12620e215dc7e7145a1fac3e98ac916be432a15ac32d0636321418a87210a0e1ba417f82b5003e28dc15d8f9710b2387c18c834b063a0eb420b83e7005200ac03e9045009e160c0198293155a082a1add09317010c7627f831d09f50d2e0f6834b07ce3ed4657434b805200ac03e8009036d0cb618d8c85062a1c8428382ff056a007c51b82bb1f2e0f8c1ed8859065a27f427f849b069606ac0d0802d00e301c4007434b87b6167c2e68d5714c6195418c80710e2a160c007912700660a4a196d18b1ada05440e880330d16454217fc31b190a0cb47cb83e105fd0cb61968f96866b0cac6ce8b12865b0c6c6428507146e0c1c18a872105760f4c1ee832d141227f41f7840d0aa20d2c2c18389027e46841ad8987159248ac45d88c116f21d2c19a85df01050d6e87f90b106410d2e2838d5706310cd648f89191536246a196c31b190a141c51b82bb065a0cd442c904506733dec9ae4335865a4114283807d09b90cce84990ca865b141c18ec14305910c1e283830686370c5415d861d0c4e184418d91570e423e5c1808087130e468418e922b0faa1f4c43288bb2636154473a83ef0f610c76483836d16350c6e7cb86110c4e0bfe17f8300863337bc26e43018a0e0c0218ac5070eda35dc14b8611060f136417f83019cba27f217fc507059200d40a18aaf1ce90b266b684dc8577188c3938d76856b3e2c50b804b09b90ace31186e8851718e4800427182e234f2137c4cb0a2a3a5c57742538856353a127c441004108be19f8644844b184437242238a6a251210fc8b5135d087662f8462842f102c1ea845284271b2c1dc42018afe001c2c24023800e008a0ffc4b9096e25320fec62512b5070603d8adb0382075603d84dc838308040fb88dd09962bbc04881551272009c01481c105ee23dc00980b10f0226d459b8925233a0f0a0e0c1fd03fe4cd42e184cb15de07dc46e807b05ba1b942e4872b03aa07020ffd33500f600a47528ea903fd08060fe807b005233644c98ea90df607fe36f82da83fb01ec0f8cf8707b613820e0cded004e07dc46e80a712fe24e40e0801f0b2211a423888f683ab18542cf81d50b9617341ed81a703cb2f3c00741d58c92264c0ea85c92669075603d8029246e070e42e8924838324e41fc85cb1d0e17341dd83e307b623dc0d3802d1f0e003c03d81f711ba0554009842d1012204c416878b1e9e02c44b48087231d063625c8968830f0bec78641838a6a252a091c925121e13941958361024505f615682db1f5a01ec125802c82ef01640b480ad1ca23d020b4c969018a01cc5e89207225d056637d86a10df904e60e687a50f4e1cd401884c10ab60fec2764123998e23743e987eb197104563e98106821f141c7cb8e1f2605030600389868023004421840bb8aa2001c98240a18c0e3a1a029c8c7168223e2012c6830e2d005e2cf9166800f07f400380530e421c6c61d8025000e00540298721151e005c01c403b8fba3752003c98300a600ec00381150076014c050810f000e02ec633871b0cfa1cba05dc053188a46742308138816f167c30085f6814300ec029816902b2043c00380350246430c05086610cfa0302050c03b00a605a427d8a25000e00d40ac8123014202dc05e80bb021e319c60b835f030e4bdc15986cd02ee05f410682dd0c5e461a0b4c00700a612542954159804a00ec029907f000e00d400b84170d02269c811813980a64ca2087c0070076014c0878115a17e479c633410f821e001c01d8053006a0564439803b00a6001c0878159144a005c8ce81150272026c97b415f925e35f44764159893a12546228c66822b105c3409162821f001c01d8053006a005c08790bf070a319a087c10f000e00d401d8053022a04e42068123218504e6012851f0f590456003803b022a1434256411580a6001c01d86d1113e225c40789b5022a0d7c09c8a2509f6021c05e80b71636241c1a782ad05b504e6012805313c2057a08ac0070076014c4f0810f0da2227c43286292342005c6338661093a25dc2f08a2509f62e140dd80bb017a44c4477410f8076014c0038417144a00d444a810f139e0282087c417144a026c0b4810e81cb0d8408e40cd813a3b92041c36123c1001e01d8053002e00e40038ebb1495001e01280530076005c01c8c3b0106) (ReplayFast.packedGroup 6 0x24f44a28c790cc60e3a13ec38311a2233c46b90110b263ec433182e7071d09b6469826d12fd05f61158173015e2bb45548727055a0d3c17b817d23de00a4013827d0d9909b64a88383128105f60978c4d074105ce0b98aa90caa0d3c15680af047a340c4f191a682e70ab45548f2f0b821b32057caa904560d3c0578a630ca601ec0be8f2f0dbe172427140af815e0a1c0b9822b15521c9c32d847b09b105ce1158727047608f4156834f0dbe1b6c28882d9003e05cc097822104da083a143c22b015e2aa439082ad069e31ac192813d050e0b6c0be8f7f08ea11ec2958f9719860e2a143c2ad064a1b7c26c84dd08f62652057caa90c6a08ac3938721047a0ab41a7802b004e090432a828702fa31ac19283a1003a1b7436f80f11cde13641c586cd1f6a00dc2c88e6d00ca1fe44b689fd07de154405786ea847b0d3c37d82ad069e0be416d80751f2a2bb403683a105b205cc11e8721074a00cc11043a5855a03dc55d838b14e10e86156834f220a31aa1b2c5070822183c60382e999ce1fe2115c34f0df506fe0e290628257225c4da81c5113e21942f086c505de0bac09585990bca06fc416874705d2024404a8eab0e6238fc67942158c0e167c2fd414b848e0a4a098c311189e08ac10a408f838a1c1c3aa88bb0d8a314201dc0db02960d942b3808f007604c21c7cf470aca35421c1c0911e5a37121bfc86706eb1fd47a74363838a0a6c0488b1f16e640821aec36d053608ba162c35d0dcd08c66f2836d07320e6c118858b09560b142c7435d957a1ba2197c2cb0d9902c6058895885a713e40a18a6e837b0a140ca836d15920a6c5c088bb223a06f442b87c70f2e0cec19e8e3d058616544de42cd895621246cb8813101a1d2c43f91150e0635f2163c41117161cf4249856a854f167c69d82919c5217ea13ec6cb1f5648dc4ca8325157645120e1cdb71b96027489b4179922a07543e98cb282ef198c859886282d31e149b0410397762342059c32f02f102c605988da809318240248a370162141c8ed804905ee2cac4c240b180920bdc59589850092182451b80b10a2a476a058c60900921c3417b8b2b0162040c0b48aed04a505a617b8a05050e007c84b817702d2236c29c868f119d05de4ac85390d1e25320b4c0b30a7208e40b4896926321382059c993236202ca081c0b100921c340ed82f716561c34081899312b6070c46e410382ee233446d88c7159e14e415188b90206233a0bbc177122a08e62ae80b282ef0a8c0b88959268e14e43f48103129905c65678b7d166d02c6669860900921c3417b8b2b0162264c4ad88dd0a8a252c502801f212e05c40e140b18aa22b243868cc30afa0bdc59580b111a905c62be82ad0d9a169455c800e816323043a588bb15861f4c1b6855102aa0b341cc934706520ab482a8ca10d9a4174897404981e618244e082950092001c4348725181e19dc88d82f91aee05c400386cf0a96152429c8c1d12ba233c474894d0026055404880b10f061e1c3c08a5d101e26d44168dfd13761d5c4f88e7d0aa2320a0b8c8db11ea259c49b895902aa2eec00980911ca502ce1b6870911761f4c56182cc80932704024860909ba136494f8073001e01ae2d283628093270414a85150a0e14441488171058e144428a84cb009223dc57788dd127209bc0aa801301621e044da8b37124a05dc7f140498baa15242a585110a0e145426582b906da01244738de31252004c03585870ac202cc3f582391c4e09f440f40b3802605543c287d3101a02c4878842f1b2e101404483a1100d01ae0aa870923ee22ec48a8785055a4b8c059404986da2b3c2ae88bb11821f4c561874b059a230c46490f10472362c3ad87570eee1ce459c806b054e02546ed8048859b320c7f042c791b623d44c991b112b224dc1b68155002602445348c6082e3270428385110c1203cc0b8800d0b4a2be41d6905682e305c42d381b300560f9c270824380e6003a0b8cd3d200605c4121824b187e2be2148c9c10a22141c079860905221b7c16382d7059a092444680e92006003469e42c7938203cc14886df111e39b430489c105221b7c079888f058e0b3c36642c785ba459415784e115f20eb400742919382144407986090dca0b4c163835d05223dac7d9800d06c70eb457c4291852200ac9218b7686bb13844e042918d8211dc5bb8fb51a720a421a5c8cb1296244c886893c85c3001c39282e104a50cd65168e10865b15745498a0f1b2509566dd800703c9080e192831f027a3c5a0ffc35f063e076a0f2c37503fe24ea0edc36d1d250756674924905e107064ad8dbb11ba196449241a78a7a250a079c1d5016e19dc30481e51f52167c00681a71b121a840ed86e30c921984325821d13f60be415785cf01e6135c0e092371bee2b72079d1bd04060164681825501e615442978cec81e71c1445d87850a8a03cc49d425586da46c48878a690f01080e16f92370652080c56e88c10e96151419a41db9aee29fc4fc41d583aa167c30481e5034e173c157825515fe0034371843513f235dc89584190cf244d20eac1e5034e362432486091f520be42cf89fb0e4a1b7c35080a503760754343807b10b107560ea859f237a0cb40ed8252865b080c960836119d21f4c45d854523622b220f2c1e5065a10540f2832d075a0d72196c59f0c1202dc196834a86bb))) (q (ReplayFast.packedGroup 6 0x1884304862318722adc849834b125a24a4495892f105212fc2c98e9886972adc0fc80450c12188c61c834b1232253c4ae896b13960dd43eb434b956e011430486230696245447f88e7178a25421a5cab72126011430481f90c4630e41a5895f0b6e12fc3e191a10f290d2e61c80450c4607e455b834b07f2164c59888e911be12fc61e434b90c21f141a584bf013f240404f89168697219c3fa8b0885db243c4ba892511ee1a7c4bf425b929e245447f88e70d3e254212ac92d11f62444471869f125d07e602286090e4e207400a41e983b6245446688ff08462b220c5c96912ba24ac47488cf122e24f40f4895e824b257449588e91202233c413893c81f3240425c88fc808b011439391110dca1b8c25080f90e4e1b8c372804503f244447c88635024a0bf42878255130e424c61c872700ca12b426986610cee46843ca87710fee24743e188650fa20d842db8953176220a4560871c824b1c9c88880451f2247d208bc367122d03e6022872722221af2029cd651175011639381f90df6306c8888f910c9e30e4022876d09d5011608b81f90ca21c9c37d8f91084e076c8c091112126044c194864f00ba01142918901119e368c49e40458e4e3e4488881f90ca21bec8c0842703b6045c327811300ba0634849832901f2096c17684f1008a063484988bb11721f1c3ee8053189e0d2c29a8543024a12ec480818b01c113c624f818c84b7076c3e991d480af015c00741479be239b202ec05d0a6214b424b84630b4a30b208bc7270df63e4421381db23021b8c88890930652045c2858511028e1f0c27b4147a126422208bc1f90ca21c9c37d8f91084e076c1c386e32302444484981df022e044c19480f90c6a30e4278851b04b616448d08ae31f1e00e427b87c3136a0bb417580870376051c27a85fa89ef241c46a88771285096e84986c90f9a330427b85d503b6424c3cb86c90fbe1f343ec805305da0bac185830902ce096c0e687a50f1e375c2908535069513de84980150d921e2c3e6834b271a23ec7b688c889e307e439386fb1f22444460d864f187213aa213c727230244447c881f90df6306c194864f1872109c88d84eb89c23dac7da8c2c884f1c043528255000e1c9c0329093187212b4269867723421b243e6805306c2109a029c0531225109e84986c90f321fd43ec8953084e0bb42758ce089a71c640a28716895b00e4100867f13e1128628b82fc831b06344a5449f9c22258224ec2f705b509d64a8856512bd07563e981d484cf09d413386b885a7142c30784111352127c1694291852217da249c0071a15120647f8cfb0aba001c48742118e4236b2050c59f05ee06b40508211048e06b476742e985d213ea23ec59f035a028453186f5267511de2d181b088331f4c20c447196061b02235c59f1ac21b9417e8da9054e0f94209913888c31c8438d8719143a127c100445da31a3b6a22dcb731775087e10f8d7c889f1844642444d8c062d1a0bfcbff157605fc226444b801a169c69e444997363582223c8510bf634f489c8b888887199424086948457235c4aa809104550efe39a83bf0eb1110614d8b971596272221fc2a31d3233a221ed0990e0d10ee39b8ac8885b1c5c38c8c35028a00e2213c4ed09e2154c456441f8ade15cc27a87ab1e5200e21c5c5170036189c8f18c7b001641ec01a841f0ff10b8e4998937125a0b8c497413d864a0c7c09e838a83171e443c9873903161cfa20cc8bb1c21103654889e515221c6c884857b0071101e14d8b86880b158c71a43ff92fe23dc540892487fb16646b843fb87c2055a1f6c40b07d30f4c22742d389fe0b4c27d43df91ba2eb446d43d5849606ca1e8cad514dd0e8630383a0879b220434c43c992ea155c4ae43c58bee3e342b543c38bf2214434543af8a0613f4208851e8743167c86841d9897e07621c7cc7d04150afe48d8b3711a50a1e2bc857b082204ec01c427da51a45ec298426d83761d5211ec7b51a5108ae7a28a0f1e8d07662b28ac51e8905ce0c780011eaa0afc0848d2481cf1c141318708815f12fc3a1407385720cac15f807324f64c9a04fce3b11d101ce0ec893e80cb479c38c849f0e35012e1e984d8802f0d3c156822b0e421c9c05780090016005c2ea80e7050e012c039826d05b63d6c7d086dd0dbe00ac26f8ac707ce03b403280370715012e073828706be08ac00b85d505ce02bc3938721047a0ab41a7838f1a06012c55d86cd02e60e2c01a8ca1013e13f42858fd682e7175413e8d0e81cf02bc0048173015e039c2f74173855a0d3c1d0401785ce0ab4366801702e6167c1d2cc331281005e00b82ad015e002411e834f04da0e3c68183a1864a469c1208aa8871f02bc00482ad069e3d6c10dc02b043509b614380af05ce08ac39082ad069e2e7c28382b5071204bc1c58325006e01447dd4017802e254a0c1ca69108505f629a893a802f005c0b9c0af04560ab41a7817c802f08f41158721015e05cc005801704d905ce115872105ce02bc11e82ad069e0a1c1af817312d205f40c142e7815e08ac39080c5139e3edc6ab9336850f02bc00482ad069e299c02691611eb505ce675828703ca05cc467838312790a1e156817d80e60b6c36f84dc82e73d1445d8ac309de14d463c40af84561c9c11e82ad069e2aa4057817302fa0b6c626807e84fb09b46758cf704fa) (q (ReplayFast.packedGroup 6 0x145428882e709c24a3462586db1f2e004c00386f50672174c1bf933716460b3c22f800f23122f621bfd28d032201f461b83599d6e1a9a19cc11904920b5c1ac417185ce36c426e8859000e14544c3891d12a605c446a42e785ce001c48389870672145426c84dd00b201dc1bf896d07660ad4477819506da0a6c51f8a4c87670b9c19c851509b2137403b837f12da01bc1dd8007130e004c4c089530aba0ecc8d0931b12ee22ec4dc88570b6224c431a883d22010ece19c851509b245cc07884dd00de004c00392071cda003c91883ad1986279c1e84339800e261c17380131fe21ecc283851112a62cfc2ae8b8d0b1d01f619c807c83d726044c3895312ee24c459f922b0aba39140f5437f87c6298c880427d801e169400384e1078a0ecc13e436f85f608921b1c95311aa116c82440258e362a3c012920486b72ef42c74325864a2aec110408f8baa237c4878dcd06da023a1a5c29b06da4472176c18513f10b8659988dc8563381470788c2852b15e4850425b9daa236a12ac00d0016142c20484fb09fe050c54a42318b46457a0fcc76f0e42261a0f3c2b5022e049600a8d16822f0ad42cf8125207e045c00790e703a2283208bc125031a18742cf8c850026105465d8c73022d0636390840c822f045c345803517e904962cf861d190a004c0928d3b18e627d4169801f0142045c2818c2d13aa003a092c2b50c3a3214208859f082a27e40c281ad024a2f7c0c5818d03ce231458888c683cf424c5c38906831b10443e587c50fd2212c009818b031a247c48888c719f205540038231124906360c58661031a27dc390857b0e360d7c0038cf10f8a1fa470288d4831b1f0c51681db135e2e9a0c5c8fd12260cac0728a851829049620882b50b3e187420a89f9035a0614873800f190a06ec0f68225191a13d439084e50d9a40fc14c805503b614b409287c503160634275835a831b14d446784071201062e5778135974e2492092c7d11db633da08bd1491539027e1589143052101160a280650401004e09280450c42188c01086091872004c08b8ab705c204d412a8117008a188c61c86210042004c1708135069607e468f8117008a188c61c86210042004c1708135069615443048ab704b604940fc8727084a027c5e5866118220bb42b2818c813f045c022862318721884010801305c204d455b81f910c21f1404f8117008a188c61c86210042004c17081350315045e12d8013022e07e402286210c4630e4393893f124e24f44728593052a24ec3528b95129623f40f3836e852b0fe41bf8b3084b7045c022860912822adc310892f1872004c311802105c204d414a825a85c3109c0094295822e01143048941002607e43108623004230e409a82750695004e14a8ab7022e07e402286210c12004c4978941060e0d2c13a825b84b625fa009d09305c2045c09280450c42188c2c98363124e23944659327231a004a1b1c0450c12188418382e10b26424c092862306c6238c4738ec311850d8e02286090c420c1c1708593212604940e28363125223240488e9905dd0d8e02286210c120c1c170859321260d8c4628dbf11fd0d8e1708593212604940ca83630d3e231a1b1c1c50027004c4f642e1822e011431086090c4630e448188eb125a25ac49f88d1060e0d8c4a74117956e106408b82e104b71a9409280450c12188c61c834b212615444f8866123421e5412d87c30e8616da170c11709960b8220cc125008a18843048623187224b4471892f0b262adc73d891087930d8421f418b8aa60d2a08bc0450c4207e4610812503f2011430487270792005c29a895f12d2045c0c58b950fc625320c5c1f9002e011430486230996188461c872703150f2661c80450c4618240fc818d06960f242ab897e879330e402286230c1207e40c6834b079210642ab890e8833011431183c7187210642ab88f688330a6c0e281e71db6467a0c6c95d11d2257c4b489010536071420c412583f2011431086090c4630e439386c708460794352818d0882128425684e7038a04945ca80f90833079c76d4125883212e4022862103f2108c0f286a50c12188c61c8727024a005c0c54419808a18240fc842309ce07943528623127a0634363841908b913ae2ab893c89cf257c25c8940895b24ac25c89268943257425c893e888323a425c88e488472adc0fc80450c42188c010860918721c9c2118515084e109409a84bf06962574474890112be139c45244278a2a1c9c5ca86e7069615444fe80b509b9108e39380450c42182461c8623156e07e42118307084b253c49488e712a2245454081e7222223fa211c6c70d8612fc49588e9119e36fc4af43ffa6f2252a1bac8e311ce2c24476434b83f20114304862318720d2c3528375120623ac4ae896b12ea07141b684191ef90dd602286230c120d2c3528375120a23b44bf8ab714da246a1bac37508460114311860906961a942128ab707fd109614d86a506da272402286231c1a2adc4704423808a188c46f8a81156e23e21bac34b0d4a07e43e988bb06ea243c708890086eb1c9c61c80450c461824310834b0d4a0dd43e988bb0d4a07e4022862303ce23a470888f683cf1f5443287470fa221542c981c5166206540f38425143d0dd649688fb11c624bc49c829b032a07141b68edb08821f4431a87c516c21be21a5c1f9008a) (ReplayFast.packedGroup 6 0x1f4288801f0a0e18440108007018a112c05c86df01a203544c380d1003e082c146844b051e088400380b101ca18d40778cb701ae1b2c09e9093022e387c70d84e10aa2016456488bb11821bc43e3874b058221b208bc5a50a56369458e91370bf903be1b6802d01de17e469e85fb0cc20eb438384e1117601640b440e5803e082c14780e5005a03bc2fc8d3d0bf634fc89b40ef9cda3ed49a940e5803e082c14680e508ea37bc86940e5996e001c06b86cb0b4a04f40ff80e50cc217f489586b681cb10f49248e8311f1035e2fc8d3d0d5a0f5c60040d583f62e4c0db802b16ed034600380b10896007c90480d10416061463e90e3036e00ac01380d70d96035409e90931756241a06bcd3d0bf6002c1d683f281ab001c6618fb51c3503460688293006e09ac1548d3881a308ec9048007016200ac144824507861b2c7da813d2126241c69b90308173184411280b90e55031603e805d00fe06ec2838007018a021448740c58042001c06287d3130e0db494440c58536408476d826e8173083c106844b051e06da04fc36d121d0216462823911fd01f602e86110042001c371808500fa1cac33d8679017101f6042805d0c221b8c7d18021000e1cac33c913701aa031403e809f0bf501f606881d100fa3e64299844509b101f6078807c81ab021430886e30042001c786872b0d5203540fa85f508ad0356308805d010a1b8c01080070e561aa41f686ab226e17ec06a86cd1f32003c26c8439224d0356308805d010a1b8c01080070e5644dc068c13f05e5021602e8f0d00423e8c30886e300fe001c04280d101aa02e402a85f90bee06ec0e881f30816003c00386e30042261439580d708661aec31a865f0f42327c7e281db01ca3f9c0bc892481cb076c0ea88ae81af003c7fd84de81ab103c2fe81f508ae12bc39540b9817200e2068c08500ba18443718fa30042001c0e9813b225a035c736872b19860a344e7838709b209e421c838e810b184402e80c5010a00dc0e982a901ad03167d1807f0c22001c056408580ba18443718f0d00423e8c00389850e56021473684d91c3e3edc98140b99cda169c36580ef1f3205140a3808b165d02162fc85f703a207cc0428035013f44e426c408580722b54209800f187e273c31a8f6b2126137c02c9031120d01fe28a818680fb00d47cc8e6d185a266a02ec02123f501561698a8c80a31cac5ac404d855e027a023c8d512860c344834021808e013403e8015000e0314028844f0042180c2cf87151152492c4fc817507c900860098047009a01f400a8051089e008400380c503b6143c4c08987123a25b4477894312622c1c10f83c7149a4764334866b10aa28e43ee82f90496015426a80591d72034202ac91d0026260436184bb097a16c42da86350c7618e40c486fd0e720ca406a8ce280a301f48eb800700fa0314023804d00a2261c0ed8521123a25b44a189312502254c2ae832d078e22ec45c8d2b07e2209456187dd0a8e150c26a84ef1bce13a2028c047002601f400a805106de0bec00380c508fa167c0a886cd056e0154298815700b901460038047009a004c03e80c5018224740ed898111de4a0449888bd11822f5c3a58285043e3f2c5a1404d80fa005400380c511122cb48ec4047800e01f4042807f008e261c17b8c5b02e1011e03e8015010a01fc7d182f70c22014400380c5008e045c0058f87179e007c28d841f0a5a140c02683ef0be61274107832904f6076c009894318ca3afa03fc047022e02145e7800700fa004c00a80e50c1e02e44a1807f130d03964c08987126203944a141238aa22122072c96d11aa23bc1e382cc80a301f40238007018a021c028852d0aa224744c392f31591021602381230a6214ac02a80510d9a16442a8801300fa005400380c503b6039409a8a07010904d609a894a81cb076c84981c10b5a2b2445d88c115861e5c3a59221096e0392091c00700fa0314023800b02ae118c24b84950a5a014428181db0b5a048c0b8c07f1285055e23a886a822f011c03e8015000e03142cf8bcf0d9a0154298852d00ba355c014844c808f01f400a8e6d008e001c06292eb00fa00540b886031cda011c08b8ad50a55045e009807d002a011c0b88157001a39b408b801d0052180c25981a10d9a2e2c0ba89f88343011c29580471b4a08020abc6031cda003c6d2852b07a22b5420a8200822f01f400a8603022e36942958ad504010546301800d046206840a881d113ea055c06b84390d1634e410541718026011c0b88c4d18461bf2125c029189a2c8a0b8c04700fa005400380c522ea05c43d4800e82e3011c03e8015000e03148ba918880ff254c1c188d4808f004c003807d002a01fc0b8845f001e011c37e80c5186e3e1c8c4407f800e01f400a80c50c22476402386f70dba01f400a86030c221bf4591835708be01fc7c392a0808f004c03e8015000e11d40b886110c06196c626824d0df61b74023807d000e087606291d882e305c415e8e6b043907ae20a8cba82e31264345936d006639b46cc407d8026001c0b884d909c2145428882cf0dfa01f4531807b1c36154440d407d85ce05c4270928d059e1bf423a84d90a2a004c0f5819106b201f20f5c01302e21364288851505ce312c36d82cf0dfa138494684750cb6092c36f8f97000e4cdc7d38afb04fa07aa167c17109b2))))) (q (q (q (ReplayFast.packedGroup 6 0x123c15e4407a1621c521f9c3f314c601ec1ab84e10b920f6c13c43f3880e0fcc53282b78b460ada203c4e107e70f8c59143818e2e1c641c09148811f1c0404743f18356082a1f6c5e9082a459a1f4d313022e22e21f2c36d245647f445d87d316f225dc5e188ee8483090419143d78cce1daa1c2c6371fcd0cb68f3838515121a0c2ff428383762f7a0dcc1b91465045e42a85b107763e5a02ec32d13060f5c4c3828311aa25b402e893106da0f944838117165a23ba1f2c32d13060a0c46a805d1262145c45b86211fbd0f5e196898300ba24c414188d524ce22da141c32d130622dc02e89310506250c88d8987014e05541eb83e50aae25842a885110d090f9602e8931065a260c45b911b130e1bc41b687f115910f5e1968983116e0a0c4a1805d1262446c4c383838472254a141c32d13060a0c26580150a7a25821bfd1492146033401c432d870e0e0c3688897145a3fa41bf904b19320cb217fc40907d101761ac898700ba260c3688897145a32641c18359130e225c5168fe90506468444f886505fe0dfc196c54b06590a561b88b0e80bb017466640c38e4a4c2c14a87ce816314d44a1405d800e261c1c180b106fe0db402e87070fd619bc7e7874e816322ec02ec283002a001c02e8953084222dc0568007130e0db45bc87d3070601744a98283002a141c8d088ef038a2cc451e82f0815b188c0588ad1015901761c1828323420fe429c896107ae22ec5bc8b3111de017406143d7800e13ca1c1c97705070fb41c1898307ca014447788b7050619dc4c383d71e2a241a1f6c8b7050619dc602898687cb258445b82830cee261c330838313060db438383d7120e0cfc78a853d015223bc4a1807f11a90f5e45b83830092260a141cccd116e0e0c4c1860923b60d644c3828311aa08e44a985070dd2014402482fc87a348cc02b42838706260c8ed88b706b2261c1b6860900fe05c447782f9120e383478a891d159e3844384895312c215440f58282878f145454343c585fa34b21c7c725004a1244216438386fe1b5444b8a2d136a0e0c1c78359130e0db45678c991592121c3838a7512a61544196825104c200e417883b3882e2fea1c1c6d5112e28b41c18386871f0e3c4a986d5112e28b445b83b3130e14e456489610aa245aa1d9c67713a50e3e36a8897145a2b3c1c3c359130d0e0e48e82a306ee175436a8897136a3b7438488b70d1a158c879437f8c8225b21acc00719990d165be8ade813713fc27d809d01360f42196c96d0c8626fa133c56d1fe902960528267206d0c36551866d1e35008e303802285ff19b451042f386da041a177c56906e21c220bcc17909b90b9e28a901285c712ac0aa835a85c3144469142d38ac62c2a167c4ab1ee610dc34e866b0ec60a2a166c60f00a90af61f0847909662a7c2e9802b08ed0ade2d082428553141c0098ad105510ace1788b5f15910aa619082fe854f1b142ed82ee8527164c0a84245831e0914200428f945a310a13ec48b04b21d8a13ccf8705bd09be2858a77003a183c20882e884db11b451a426b8c760cec0cb8e78848b1b0c36384d0820b18ec31c8691163204144df4093850a2c6408280930ec60a2c606423b8b4a169c8c542318e421c620f4c70103d1074e37781d28107020c48d422b8b26110a112c01308c103de2c9885e80d70034035400f801e2a82076c00712c1003e076800e80df01bc007406d80da003a027c04f001d002e00580f68013002407b420f99262d12095c12b0dad023e0478904841b0db44c941ff8e56388a0fecb09125507ee648894883ab08ac4b141d39fce4b020e0c72b1b5106de25b8a6a83431b0c26685b0831344fc8b141879002100a095c89f112e04ac43289b5105a433459880970d861b147598dd119361d9a0bcc05906b905c628a86e882d30a6c2c98d74822b04547be41178536045a0abc0210e55045e0ca811682a30a6c0ca8db8829b285462e86030b3e36b428a8ad708d6355422341478e421b8a09ac60f1b6e015404dc09b1cd9045e083833f194d03be0068415054d03963078411151a17ec330826c81af05144f940b9856a02e206ac4d909ba45cc1ee899480bb1754003801501aa141c288805d12a5035601080070baa005406a82fb05ee26144c3890711aa0d7411c805910b2254a06ac2b300a501764c38051126215744b691a10cda0fe402e890706da0a6c9208a971781017602e80d183ee031611c88d48163141c190405380a20174010865700a6189c07d8007004202c47cb81fc816348248d0898724560b8c4318ba912f1014e0108051000e014c17b8ab100ba02e43958a130161014e02e80510042014c0038ab1017202c4288872b0dd902c6003802103fa48244c289870aba1d4417188bb117222fc3e98ac314ba212c8e883450162145426c83bb1ac902c614d82e10122399c66d91a307ea0532029c0b120aa001c010805d0172014451b8a0503ee007c32b83a90352014c99b84e1266a003c016845f1802333c25a931f244e14ba029c00705c226141dd84d71c3e0b6c29582ad0aa2247400381fd2412468406280530ea10316003898d12fe385c49c40b18652001c02880212412017403e86f311622f5c05880c1245602e4313920a81731cac6bb40b1a41207f42e386f280fb00844c240518042001c308807d0092014203ec05d00fe) (ReplayFast.packedGroup 6 0x3052060c0c1000e00be0178986818314e406086ef04a6141c28a88a710ba233a06bcad501ad038600a842a818300bc3e28337053a030416086ef1c2a094a017ca5d135600bc2d5805c805f00bc3468a5d0fba0d9c8f48101135611bc14e822d061d00be52e87dd06ce47a408089ab08de4c5c14e822d0f8a0cdc160803f0ebe1d5c3cf87bb0f1a26044d68c1502c2066c080836705720c140ef92db1c1e37a43f3802f0cd628b407085250e150be61d18db485d3144462c42c787a6404c26f4273a462355c298421d80de137a074c249023200b2071cf6912a5024e074801d01c6261c049821d002a2bb4139891d03b626bc45d88c10fa61d2c1418da706624cba141c8d7166e255210ec98701d2007410e83e504e7186c2cf82c6843b261c676898701d22b2445d8ac3128623545b5895281d303a4071c0e31a2d075630d8a5281c70874010801701c6167c4c3809320e22472071d1670c36005c877801d03aa261c04980e312390756285840905d1038e0ed81d5250222ec45e88c10fa62f5c3a592030a6a038c14288e884630124137422398aa3e1a101c0b5060107d60b4886083af01bc26e4151863e080c09e82730bf103a64c381c10a2e2bc41f240bf8c360f8452d80bf1e49011e0a88007199a011a058c0370066080460440478126011c00380211325011e33080e9008e02c4111898505060544608814704621c8428881450dca080401b849b15aa43944f584910b4e075c0fa84531d4e0faa141c223008e024c07486610b3e34ec2078ded19ee304406b8230844719840748981008e02c40a88223130a0d640a84223800e1b3c608814704621c842a8835f028a080401b849b15aa01942fe85910b4e005c0dd81d706de146c11186c705d61f5c4258283097e0a4e4948b5511990a0e60e8b55119d088e28d89530506088c1718c1c8507231414d8e991ef9088e1d582e311f502c607480b114b61b9456c81518126261a058c09301d2261c00380b10a1e051c20f40b18126261c023866111aa05444838359130a08c40c680b106be381448e415191aa26040498987000e198417b88ef050a02c4713835f0462107a058c093130e001c3f7884b083e024c4c380470cc21c846088dab0aa22082023c981012603a4330842302a2261439082310dca0d7c4bb8283016235dc1c0891d04460bdc02340b192a626040498423000e25840a8898501d21c8437182930a2202c2149c9810126108c14187b3000e258425f88d50cc205444c28c110aa22cfc1ad428381262604211815101d2261439086e3000e145468b4269965a24c20a8c9810126109207dce0916a1024e4c0870101d2024c07d81511286145439586e282a3132c04991fa820b12fc4a940fb91aa1c04049872b130a03a42a289431aee0e0a049c0e90042109c04988d50e02127c1b688c104721d2c4a99115017223ba049c02112c248ac07484270aae19a4335866102e201fc17c88ef120e024c14d896d1702167c14140e981d22604334866b24561844477843301f60084307860312da04140fb890701270654142849f06da22f4460834b17ae1d2c19d8092820b25842ab815a81d303a44bb89870cc203ec39084d318220544100823106be00848f38017120e258414d8363020a272447782970865041607d8661130e08c439084d31822054410091e7002e241c010835f1302254c4b084bf0cce11fc2a887d70fa61fd43f58b091262189c20c88ef020a0a4a0a8c0e901f619844c3823106be1c841c0891d02a2079c1968981044709a4111432d81d225da0a8c0e9130e03ec3308721070224740a889811d9609a65ca8181920e0cac972415181d246844c380fb0cc21c841c0891d0042054431381810dee3a7c37d422391de3f0c46a418192861bec1948c3325ca23c44b184b91cf5054607d8661130e08c4608914904d209cc390838101d2154400f862d056a10e417b8207030a250c498896d23422804415885a81d3183c49880fb0cc2261c1188c1102a24524390838109a606041f6832d0d96335430180210c222e543078551044603a402c888d0dc20c745ca815b0a6a24fa111c96311d2257442488ce81d303ec3308987046230440a891490e420e04269818107da0cb42d286cb0c063354308860f0aa210f4074824304461c845ca843f127e35e4472443f8e422e540ad8492887b03ec3308987046230440a891490e420e04269818107da0cb43658cd504e6180c91e8611172a183c1af855100421b8421e831d21ba3d6c194843f04464abc142869108821ccc472443f872e20ac3f7443d8dc20b2c6b686cd0bd213fa0c0c0fb0cc2261c0a887210702180c0c044398e4206020a8c15113010eae1d58bba82a3261c33080fb0e42134c6088201087203ec01089610c0605444b640c98a2a22cc03780c882a303ec4c3866104621c842698c110c22180c1008953097e126c1af88ef120e065414d8151247a06ec1758ec70fa9054607d89870e4234040a84439802e0192219c0fb084f008468b44198c3625b220bc195050a0cac88e40fb883e001c4c384170c0625b44c286110832195c07d91db1f2e254c26c855d0a2a056a212c359084741f44bf441f999a261220cc60f082f2614915838681df180c077440d8c0634ca18cc50723b50b760c8831883e307c416e42bd87c2186c288845908aa)) (q (ReplayFast.packedGroup 6 0x375213cc2b704c3138413c83e30b922c8a111ceab0542088a084c54b1b7a1d5a033c2610ee6010403381091dcd01060208dc884c31dec3b18d2f04c20bc2155c6c7097a1dfa098c3671f0a0e543c78759044e0aaa000ca75054604c4000877e83fb0f8c19b404385460d8444c889711461f744da874b1fb20c241858399072e089c02181fc8717165c11a8198854b01e48f8426d8dfa0ca48b8425d805e33fa12dcb390f3508fe25286650d2908967d583e30ba20b5c270404b80960e2a08ac33f022a0a6c789422389861fda044cd291e0202244d2421785363b720fdc6410eb104a62c9830d04d903f643c82a505d500fe195829d0fd61fa43e387dd05820c246ea825d025200fc07e876483df2574003897482eb07ec2a2825a816f02dc2038222816f18141f08175016e2bcc205821703de0852111c17507c22f3411290650b3a1c5205bc6050b3e2a7c0ba864d044a02dc205807120c902de0ba860507c22bcc2cf8a9f016e08543518cac834b15440d28cea82eb18140ba82230e29085e1f086050b3e2a7c10b823f091a11e20bac6050b3e0f845798d6102ea1c52112c5a307f50196032822487130bf4445406f9bb2137426c806f00ee0f8c2d1831286af188c82140a58c02362433b80a48637072c1b482ea85bb07149a686d28047008c8b242c983ee095600a83a4848f0a6c44c87c50582228c3a58897136a3cac58d8cb90eb600f46bf423386da08465218f89159105be00383a48077001c4af889b12f205bc4698255008e1c84711892f095643ec48d8155000e257c29b853b0dee1bec31a8a631d3e0d5c2128951044a2414123803b08fe3dca0b7c00712be08cc82888ed03ee24144bc82110e4243ec48d8047065605bc0af4255800e257c119c53912f9071e14d8e6683573f3c3b482328183261c19f8545035603040e383070845071e2a2833f130e06ac6c783eb117506ae00a88cb09d64132060c9870356108c060891d05721bbc26e84d900b20f4c85882dd06be1c2445d87c71ff106ae19f82b9130e1bbc31386e30e560aa412a90b1038e0d7c8ca8389059203543428551175a18d402e81ab1bc10b262c182c909f9071e16e84dc8183261c060818b91722b2206fc29b06da2932055cbd71451023601f80fd01bd015602a801501e6021202dcbc700b614d4465405b865614ec1829093088a062c493894506c224fc0aa81971972164c18d83650fd61fa429b805b015602344068b7907fa42ec0e34445897221dc3e18f6f1a35110e3958daa887f2bb468a4345868a34a20fac59303ea2e1221ec01504a500d63678035135d015630d80150b3e0152219d11b04a50d965898a7b1fb104ee20887251cea453c1b2871102760072209c00d0826458a157c2af1fd510ae903859f0c061122212c41d12a1108e4a9841d8aba154c0768986876b00946754281855a180c307861115da1b341da885305021b8426f44198ebe1f020cac1951481103e1a0900f11550fc642b8e5a87db2dec38343eb8f8e38547fc40a1835a187417b80a1075102fe0f38013017e024a1f2c3190dc5084e10990b0879b00dc019820084e3167c13885cc84fb09f43ab42739192217449440bf856a004c15e80bf003908961128721002609cc83984d2876f15e485143ab925a21d45f28d7c87470bd48ad438b84861372199c2b505fa296a193c0370d9a40ec428410382062572139c2010072491c38d4247879a163a05fc0bf057909062d2823e816702cc4d041f180f20bd40d681f084431b045bb83330961074612383f0828b07442254143835a3e8c17b8bcd09ae07c2078c3390ba102ee30b8de08117407c487406d82862c1201ac0471305008e2d085a300d9003e01980f1001e003401182ad0116051429983b70d99008e0788023004202ec2964023801e0034078802304e61362011d16b004614546d2800f006a307c2708221004e404a011c007004603c47018983064e01741204327841a28bc4c942419306290c5648b8e801f42c48b5814501e20c9c6b4800e804742941d183db0b4200341c590a501e200cc04582ad00460884296402395c2008c1204221801a00cc1108da509c23b5c22f90ff20f10e2e0788033233a0e2c2968da5028a45cc27083a308be00b411081191dad0e8e8ce800e871703c41c583db216247e4748438ba33a03c48528e910d960ab4570861d0483471c2e8824d04810d8e4ab91970aa6001c4b241fd82a6053c8e18756837b261c6758ac911762b0c0f28d0f09de021c3cb81bd256e14d40fe895e837b26044c3838b0126023c1b1859303790e2e17d838a857f0afc4a8435b86b624a219ec33d1dcd0e0e645894082c305844a84381940626d45e14275820e1f4c34b41dd83ba44c20dec1e504ea25040de88ec86c725ac4758bc912050d6e11c88c886972de4561886f1796234218fc8bb16f21072095c3f902550c4637286e70a1618b2132d2a912fd070e28681c30822099468684fe82631f7415189af19920ddc6948edd1e0a122c3bf803100861eec09840ff86120c4407f8dd685cb3e1c2898079063d026e30984110a1a026a0dbc82d1b42025451681b70e12039c1728e4684f313841f183db1d5209e219bc2b709c10cb630f81ad05b21b2c5738f86863f0f4c26f430180b64d7a017c359005d08b631b893e82c3164c4a74101830a) (q (ReplayFast.packedGroup 6 0x2b3a00bc01912a600942d5808f00a625841d88025011e260400b80470156003c61489b3010209a400c81c70eda2322040c00f1852011c4d98019014e071c3b68930802f00942d59209002e241c14d808f00a6258402380ab001e30a400c8953015e020449889870e421db2047c0470156003c0128c290b56006406192090042005c4b08953120e12fc04740c3808e2604055802501ee23ba055c00f12ed028e00c8952804b00944c3800712c20ec439090fb12d9009600780190e020db401289850026008400b91cf19d622ec56180a303ca343c27780ab037a062c6198c78815700944c280172449028e00c8953004a26140518019001e0db400991cf117a2f5c45d87d3130240540558047001e25ac4698ded20a2057a055c02501022612051c017120d020600b89070042258425f8019001e0db400991cf11761f4c3808ceb0536270a028c1c9165100961b68025117623043e387d30e960e94028890705360cfc78a8f7d20c23cac08a80a903921a5c0cd817904b6378a028c3a5003203444a9402598ee006600c896d001e25dc02880810186261c00788ef004a0064009898500ba46840e2836d022e1f4445c82b2804b0094040c0ab008e01440518985002e003c040850712ee23bc0fa8906815700644b640a386b2006402e8081001e46844c383e912d902068fd894300a2003c00b8aed12c212e400c8047234202040b78907011f0a6c5c188ee81032bb44b084b9001e014400c80172342261c0478557087501461e782b5130a014400c80531999014602883cf0a0e0c844834051879e0ad44c28507001e01441ab80c30181014600c805312c20f3c01cc2b50761009600991fa80330f3c2838dd9233a141c00c918b09b90066283800f13fa13fc24d8ddf0835003e00786350032167c1e78b710819006600c800f0c6a017437e89848033003c00c805d130a18d437b8721130e004c023802112c200942ab870511821d2c194898106da4cba00cc00f0c6a014401283cf0b3e02dc301840d0b9a0f8c1ed80e9049206c442c8270801f003c1e78051004a10aa007c01903e6182401283cf010225840079207015600e452d820126520f3c00c81f30102258400780250c12481c055803914b608040b8805100d6386a01cc3cf004a014400c80a30c121b7c01c806b09b100e6012805105fa0f3c05186df001e18240f99207015600e489b8013216248cc0bf852d043a1b3465b8cc31f263ed2055c037064e1b2c2d28d4881470f1c1e240818a420064009841e803301441e784cb008e028c040802112c202ac39082e1076a254c498920b097e260443f88870f8e2b0c3a5853b1776362c27784ed00321bec37b8ea3012a0fbc1fa832906a60d448f2821305ce0354483810301af0a6c39d40d583ae057439c876704fe0da41cb40ab814602040108ceb008e261c38288bd17ae22ec4b08051004a0f3c1788953038e12fc4c0877905361e5c2c8836d0156261c0238051004a0f3c3078755037621442fd83c3081600cc69390b103ae06e40a8408180a200941e780810a22183c20f800701aa0704903802b004e00746f582c7246902064c283590146108c023898701021c12051c0a312c2001c01083cf0e5629646bb89b11f2d028e051818d076102b609a813a81470f3c0288025014604d41c440a3930e011c012855706761c12028c017079e07dc156805100921cac1f58961001e0a0436692071aee214c2d280a307a1014600b80b0804b0f3c0128017028626140288ccc804b0f3c0b5802501ae02b41668a1704762162056c3cf0c2235dc283872b015a2e6c26c40d782d602c61ac8984804b009402881cc804b0f3c03f816b130a108c01281f3130e02c404281f3130e108c1e7829b211e1f4c5618edb0376454410a913707de003c64a8960816323fc82788cc804b05ac1e7861105c6108c170814500fe2ff4012898703a2254a012c59f079e02c40128b9b01ae2b54100840d027e0c8a0e8c59f003e1c0456488bb0fa62b0c042829b1db606ec8a88215078634f45da83ef079a074464a931f12c10b8e0b583cf039a001c00780510e562e6c2cf8f8f0d9a269c85841cd883e05ae1e7807f056a05ac0e3c721130e004c023802115ba22ec561896112a62eec46a416b8042258400983cf056a01fc17083b512a612fc0b5890911f60b8c462416b879e01fc14d802112c2077c2ea88d501222eec1fd88371dea1e2c3ec90b1038e40841cf816b039a1e941808734876b15441da43cf887e250a1c7c14d05fa3fba0f9c6090cee0f3c392930b085a0e3c89a88690d7e126c0f985fc874b2bb4666417d91fa21c419e8041197201a404cd0b5013105960ef896102fa07944c38ac911762b0c3e984ef012a025c460874b0f8e14d447e829b174a10ec81e818b02ca3cdc09c418b8baa25844c383a507fa062a1d2cceb03ca261c56488bb0fa62b0c1d28d0f1db613bc6e789d8888b0d6439543fb897e392c27743eb802e0ec629c898483af14540eb4323993e2f54191433b81562602173c6cd0762136417384e085e3004c00b86f70df618d474f82f0815702ac45e42f1808e261c56e88bd17ae0bc4170920a85e3261c1b691a1130e011c56e88bd17ae260417889530ef20a6c7d842f1930e011c56e88bd17ae1db490542b79ee60e742c5833b137d0a861b08b131bba) (ReplayFast.packedGroup 6 0x2a6418586651ab1028e2c9832b06c22c6c1b287d102a61f143fb83fd098e1cea031c0630105028605682e08127023c041800712c214e44c287211b56075400389610a72261401c87210dee18d4007891d2126004c3f2816f0126237c9aa80f91cf5024e1958d1d11ca23ac2208593172203cc3fb83c907821f7c43f87d110c208ac59d408f8106001c4b0870103f20ec2041c039001e247470680830026189c05c4083801e00e448e8e0d1066023c00a808302ea02fc420408f8072004c007898703b6142c84980e50822164427f84fb149a1fdc0438551011e0084221408f862a03e2041c013001e00e41de8987123a076c849801512c2155c95588c10e96020c08e86630b2612e4387401d80722414009800f123a47843f587e90f8e00bc4c282b5003a00ec15e85b6810b352c49d408186ce3532032c013001e247414b807f20a210944a8892f12d612ac03189870e560d9c6648021117a22fc4b08bd71096076429b853b05a60fd41674063800e258402ac7210761012601c8e0c80270204007891d007238344c38013130a1514007891d0072012447e802f06ce1fa445c811d1992108c28780de8093012403f8987001e004c4c282a900c501260078013130a00e40248081130e01541ab909300c6141c15d80c1210d018e01c800f123a108c12e808480ab0204029c03901550126009843c8073012409281f700c60194049808f00a6258401c894300c6024c02480550146154417b8065014215144c287211822435c37d8a1d04ee2d92051c0630092015417b80650126023c050805304a61c844b080470a6a1bdc08888cb128a18d434a8155110a212c06240a1815e03a2049c06500c6004c19083191309023e03182f700aa007c30e8fa9014101960318055009201944c280130032023a032c04900c6015400f8469001e24742a2842300ba019449d8017212a261a032c00f123a0124032806300aa007c234805d04e6108c8d083f90dde0a8c1b0833110ba2dbc1ef84bf01d90196469885d12a1018e031898506b2018c024805501260194211800f130e37dc668409380c626142a2800f123a011c4a18093130e028c06881db05461d5415d81c5204a230a068c09300920342051c04912ed024e058806380aa0124031801909ca00ec00b800f123a004c023836101260e0443d89311afa2602049c02119dd018e010896100aa01240098047130e155c06a830700c5015602a80a30c36012417b8a05106a0cb40d680151946094a02ac0a30572024c00980e1130e37b402a825281c3004c00384328127028c02480e11bda024c39081d50031038605881ff0125028e0248977014625840818545130a004c02384b900924684007891d05461e5c45d80e1106a1c844d7898681c3028c07b896081470124007891d000e00540108987140a038415180a2820703dc502894281ef23bc007891d06c2003c48e82a3009227243ea8865076246840098047170903ce3e987970b26272a074c01512c2003c48e89870aae14d4465894506ce05540c180c481c326141ac80d18846018a036cf8718d210240368a08811f003c48e8987003e012423481db06b6473c45d88bd117e23043e98bd710961d2c14182bf0cc6023c1a58292811f003c48e841d0ac2158c8d688cd1b2a02ca031c987001e076c031808e80fb054c241404d8a6a0e0a024c0490026011c03e804901a2079c301859f009a1c5206ac961001e247429a80d512890346024801301a2260206ac927043e2392068c0d1084e0122068c04901a21c844c3807d056a004c0fb826f004225842ab8be3126212ac34d815b255d034603e8a5910b2214c19740b382aa162c0598e188187055456488bb117e23043e9884b0e963c042c78dbd0b16386425380b280fb01f44a9404980fa003c48e89850a8a030c068893b084607dc0248331119a25541498845109e29743a583851ab6253c0a188e681a303440618985199a476c301800f021d034602480b1130a1cac1f240c3911208c44c2854500fa24ec1708049088901f6061807d1a2d03162c78535235d01f60618007009201f44c08987001e247420e84e5199222e452e8021130a1cac2a281d3029a08b203ec007130e1074007891d199222ec3e984e50186003c48e92030a8a01f2061c049018a030c2728007130e003c48e80212412011c4c29099249d03160618007130e003c0fb84e501e6011c0108e8c818707dc66f89611e8220dc3ec800f1fb22472057c2b50a0e0b12055c00f23b100ee497806512f223b4007891d06c202ac4c3803b0c5a25ac05787eb0fd21fb43e38a5d17ae2b341c2815f1152261433088d302463042057c285001e24747078e27120a22a446940ab91da003c48e836100ca25e414280ab1c26389c48282c911a502ae007891d05461f9c15d8a2d002a127a051c2bb14310196009898501c2139400b8064811f003c48e82a31ef234a46cf8f7480cb003c48e830703ee383200bc01700ca254a012c02514b1019605882b511dd009628384dd1f2e080c1834019801e1c84032401786b2261400989810026077c023800f123a42ac4088930801f0f3c0518017001e0d5c04080c5130d003e00b8013130a00942d5805d001e30a400c8081130e2b3c49888bb0a220fc2040c0130161006600b8013130a0d640128421001e30a400c8987063e)))) (q (q (ReplayFast.packedGroup 6 0x1f200ac6c3002902fe14f817280db141403640a18d02028205cc6b30311002629080088017148400540b38a421192058c53112c102be2968960815b48cc4b040ab81d6258200ac6c50029028e1b6827480db0b94036409b8136070a050c0370825025e0158192812b141417f40938a562582047c167023d001e0038362810b001c6b34083800e0eba040c007132101fe003920c80e7001c974406f800e224a032c00721e9018e0038fdc80bf001c5ce405b800e0c0a02ac0070e59014e003898880a3001c394404d800e263a024c0071269011e003851c807f001c4ab403b800e251a01cc007121500d600388d8805f001c4bd4025800e18a2010c0070c650076003862a802f001c00b40198fee0ff44e484c70e622ee200bc539131d00562ca859701a5004e1dd90168023001c4c1400f8ac21012003c025003a00444c38019000e029c17d8015130a151449d807f05d2005a003c019002600e400e800f123a00444c3800713022584041832b06c2009446685ad197205543f487ef054200bc42589850e421db429282928033020c007891d00321f4c01c8011130e001c4b083612126107480a84bf19d2008401a805111a500d6010800f123a0d8400c87d319d200444c3800712c212fc0098039003a2604012909305f600d43cb85db02de0ba40324035883a20c2010c00f123a0d8400c87d319d206ec0088987000e258425f841d1586009401c90930c222f6a00cc00f123a00444c3800712c2020c01287eb162614e44c2872100320dbc3d940198022261c00389610a7200644c24015803a233401c801d001e001c4b0802521261c84596829706de317437b89291276253c0b086351c810046007891d0026004445d803480230074211801d002600544aa80830072003c84987d31db62474694808700420cac3e38c15031e065c1b082c1008201644068025199207a446080a905f61d2c64b833d16263cdc6978ce502922cb43be80c712520efc008401581060084007891d06561f1c60a818f06c21f4c01c90930582010476d802503be007420e808115be22e4460874b067a005402384cb0e7613042ca8d10802b020c007891d06c20cac56f88c10e960e5c13d8b1302921f1c60a87d30072424c76d841d037634a40438185058201643808025003a0bec06582090a2a184400a8164804300840098083001e24741958361004a077c00e80392126253c4b791ad04722b7c1a28b8111a222ec45c88c1012e025456187dd0e960c2479b8167165a24b409c86631c890086007891d0076332401088ba807700742114021810600e400790930fa63b6c0dd87c7004224741958361004a007466481e9118200fc3a58f488043020c007891d06560d8401281df0072424c20e8adf068a22ec45c88c1012e02545c087dd005e1d2c79b8309130a059c0108961097e2b0c01d404795be23043a5832b1e6e22ec5618345012a025c1b08085096e00ea01fc61d001e247417d810104110096012805280772ca409c4025803a00e40038961004a00ec02a838e807700e44838013001e24744c0832b007621d4477403b801e247400980390fd200bc21c8984804b006405880528033006400ec03f0076007401285d5002a079c129403f803a00942ea80150072003c009891d176e17540c0403b804a17540318013007200ec0238721007e0c4431682fd0a1e051a01fc047007600fc01c800f123a007401285d5002a2584031801300b5011e00e80250baa10f201fc7211d9500ee007891d003a00942ea801512c2018c01c90930026261c2ab89811592198c45d88b90fa62de43ee83fd009a17843cb85df095a03e41fb8b3a804b007412a80250076143c029800712c200fc3018147076100fe0038961002600e40078439076100ee01c8025120e0074031800f2126004c48e8361065616bc15887eb0f8e01cc5d286030b3e03bc1764025801e247401c909300c60074012898703b600ec4c2844f00260ef402381e7108200fc47d88c50186151c2a185610ac60b3c5f280b2807f003c48e80392126018c00e8025130e076c01d8985089e004c1de804703ce21041958535007e22ec45c88c10f8e1f74122874b058235047958dd50612017c08f403f8a6a003c48e89af199229d401f85891625011e47e8927023a232c19587ef02aa030c07d80a91096379401f89ae8077261c007891d03b600742728039212615143ce88fd005e08bc3e887e911723c140be4025803a001c12980130072003c0f38438803b018c2728013003a175400b803b056a1cac012403b801e247400e806309ca175400b8048803b003c48e83610a0e018c023806f00760de400e406f808e141c01c8a150c06023c4b08539130a01bc199408f8026001c0ab4047808e020e01c8906808f011c477800f123a0d84283803921260ad44c2802f149a0e1a023c0131302003c48e832b06c2018c0098e0f0fd61f1c44180470755018e01c800f2126004c48e8083011e024c050836100c607544c080a3120a25ac20b88ec8147004c01c808f0126018c04180a1001e001c4b08539130a028c5398f768147024c28580830072023c0318a5905fa0dfc01988b304a2004c4c080a703aa35dc007891d06c2132c003896121260cac68e88eb0b26028c0438aeb07de093c2048f63019201640ae82c10f921f0c43287db0f2a) (q (ReplayFast.packedGroup 6 0x28b402a898715d2044201bc8ff0aca022a019c4e11c3e02c2010ce21012500560c8802c801b0464089802d09c10026004832900223aa4063800d00420d3c712915712a61b64451874b07320e5c0a9814f123a25b407684bf0db2225c41689b511321f7423382a3133a0c241138014804300241a781db002200840048ea9001a00448ab8079018e119c1a7832900c2002c270864f01ca024c2a886d5112e28b456480431249006e25185550b1d006644c889711461f74516874b072e0e642c6812102aa054c09888c6801b00241a7801106523894572400b80321372004c00b003645341f9800905ca01e403686fd0436196a004c00900360fcc8a6800d001500a608e861318be02ca006c6fd09c20f741e9800d0cb5002600d83f30016002418b8010804332d44c3401b80362afc005400d9f0e003200dc00b0036008401481591fb6137427083d3086a3e1c16f82db00b6067c0f685fd169900b60588d57015d0096012802180aa1bea00dc0110daa225c516807b0036076c01080258ca21bf2010c117130d007e11c894e80370274554401981d603a426c400d85be068c16f81a90109002e04a86fd0c6a45341f9824b01da0044005800d22ae1b6444f8bd700360eec7b5891d075a0c7426b8019191e00b200dc63522ae1b6444c8855112e26d444f8bd701da138401091a1004a05042a885590aaa006c02d882913a22bec51484ab07aa19844b6869d00ca1c7c12c829906be26743b380fd190d006e00f80330d9a3e1c168801a8067007c068803700663f5c6b68502805724b44b7838d15690086076929f048603dc23a80b323ce39c2006c00b012a1bf48a683f301da0044015807900e61b6444b882d136a18d47d9847b1ed6254c32d800d075a154c25f806900420a4441489d122ba0dd2015c6d91142212c0718952801702541f9914d04961bf4156804b22ae1b3400f802b1f660094270800b01a2016c0328afb07a9034606882d5033e0772005c0ed006e00cc55d83d9001616a2068c14b1f9a082a025c2ad012a1bf431a83f300221b6444f886501e20a94068804b030a46844ee8bb081e31b64450878911322154156863501e201649a88ef5203601ca071c553104102564c3809500521bf437d80550ca200440398e1f01c503c602384dc812b004401486fb0dfa015431a80950ca2193c35786a10776387c1f381eb01e2038e07181db0daa225c5168cd1149e0402071cbeb01c503c64ba89c512fd00a637d802900a90256270807b012901b603c806c818f3aa41a7865307c607f407884e0816b0edc54589e52292453c4f4406390a61b32016c4e1005611ec7b583ad005a018c864404ba2ae01e48a682ad01a20a9410d90030042112c0d9402b9f66214c27040098df61414025800900b62bea004d14d0a0a012c94f800880531924591826104f21bf4014802b05ae335a04ec6fb012b194402a406d87ba136a034c3550745018655f805500e61bdc23d8f3880bf164c3328a2080830104034404f8ab22682013c8a30e960cf4123401992da468436c889906c22284451874b1096225c4da82a3144e26743d98931018e2c4c00c89788037003416583a88013141472f806d003a3aa40d482df0036002200ec65b023d006e1db8e5f0966141400d801d00be0254013804f00c209340924061920e01642bd83b70a0a0f6400886d5026a226448c88e102d2246a013c2431d522bea00dce5f0a0a006c0918ea9035201b404a840908a2081416c40099cbe0edc39184b30a0a301c27e800900362afc85e8a1d00c10026008850509fa13ec204918b1cbe00246348ea903460192004c50509fa13ec204918b004e016407689071cb204d404e837f001206d448e401b804e04e409184fd1cb2462c00d837f016a06740e78289040d04e620482c70036114209ac29d065637ca091c71122920a2414381230432013a092ce5f09ba1bf45918059065243fc48380110f722472091d1490e261c449918287009f013c5a6411f805a137408c86fc822f293c08b411d87a6090208bc70100aa2954088c6f70df609340498c47015d033e30c80ce821f0df433781cb07d9040e2d38be082031544049400f9956003a07cc5b1071616e2073c6830d65038e05580b0816f12fc7b480e704ce3e946e88a0a812302dc6a18d8701f2024483281910022261c91586d5112e28b498d855101c602ba07cc61f07c20cdc4cb409181da350c07c8105012103e605b8976812300446a189071b0e0a6c4a988d50da6024444b899d1dfe26d415340f78b4a10541dc40f58dfa0ce4270406b8b3e180403585ca81e702b437e85a10ec243fa077c5a317d1015e05680568137182c04d40eb812649cc05840e99aae307c91380ae81cb355c2398e1f253602bc5918cdd022630c2070cb670071037e2898a7c81ab169c93040d1869e0ab481740cb9e9a12fc0658dff181a34241458dd1030d032e7a684a70952100c401853b0eb1030e29b80c281931b64450884b156a053c2558dff01da14dc451874b112e20b444f8bd70e023d341fa80f5086e19d41318fca80fb12ac55a807d1bfe053c3b1828b1685031e2918ab480330bac0e487690031030625586950d3603041fb807d0ab2031623780c38a763dca060c4ab0d3609fc9618d09085e10a46c69159156a15642aa853b137d01f6255858f0a6e) (ReplayFast.packedGroup 6 0x7448e893106560a746f986d311321f7400a88a30e962284425889f101e2f5c4bb80c10cca0f5c0108ce30eea036200ec00d000620644c0400b804e000c00d8009001a241c005801d0006167c36682990012241c368889911461f143a5802906562c44160818500b217343038cf506c20ac2014c01b123900762cf86cd053217542d586d511321f14451874b112e26d43ee8029003a24c2014c91506562c441b08ce910ea05ea005c003001a009c00d89810e46002c05240278006167c00d8009001a241c36680270052492c49882990c6a17542d586d1041e457444c88970cc21f143ee89b5005623841958b1106c205ec674402b94c6039c30380b92292040c89987170e3e01c49118137023500a636a8897136a24c431a820f22ba198400e891511ce40a48a8401d803a03b2013c0030b3e1b3414c86490baa006c00489070b56247c94286d51132225c45183610f8a1f744da874b267e0c247be8ba503c208a200dc0030036350c4f7401b8006002400689070052009c49890fb0dea195431a90f70daa225c416802b12a6467401e84e11ad606441928299120e45c436a88990f8a138402c8aab046a22844258897136a227c5eb80ed12ee0c6c01b84ab047e14dc00d403d87b616fc930402b81da154c7a780c912f100a60048003005600340018a630ca600a2015c59f120e1b34203829907b609b2014c0ed080e0f6c0508dd909c202cc03b80f7008d0036001804b0c9200a400683e101ea02ea006c00d004b2fac4c3400d8daa261c004800d004a00a4001804b0c921bf40158897145a00f42a88cd0807b02bc04981131ffa191a015c6d51132227c44b87dd10ca28b44da882d0082332448d8911122a38e46c5866d174100a6012800300961924013c6fd21fe0f8c14d826c804b0024483400d8006012c7058185004a009c00689db17d62492013c0030c92273488040258006012c32489cd0012243c88088f906ce32d4006c6010c9227342cf86fd001a0c4a010c15501860e7200ac0db2439000e001801080171c8c5f78677004218345489149050e0a3460c400380120054001896d120e03b426586d52126002c26284c711321f14451874b123a3894195833d1972035a005c6d511321f14451874b0fba1fdc2ca891d1c4a0cac19e8cb9001500863918a61008a2fba00ec553004d006e590801a802b0054008401b8a76163c3ac804e802b000c00a801b1cbe43fc1db850521ee03b400e80b3016a42c41e984090425006e4b6801b0012000c87b890701da24c4369889910aa228c3a588a11096227c432880f17ae1f148d0898104d600944bb80c100be199c03e8b210ab200a200dc009000643dc36988a30e9622844258897136a227c40788990f8a005448380ed00423124496896f0956006c28480650aa22ad429b84dd09b201641dd82c31be610c411a839122b2078c7be401b925a25bc1c6802b0036156429b80298a760ada010c0090006241c87b801501da008428480650aa224c436988990f8a0a6c76f88a11096227c407898109562ad429b8cf51ad601641dd819502d9008649889810da622844258897136a227c5eb8821095603b42a885590aaa008438f8661041e031434d402186be27941d98b1a802b00444a98015000603b425f8009120e1b5444c91a11a41005601e800900060054483802112da1b5444c87c510aa09ac07688a1109614ec25f8401112e20b42ea89b5113e2f5c210829b133a16442ca8ef5019642c478880d311de119c014403d800600de87b89808043008400840258c722cf2010c00321ee0054010892d129e009c4b740218012000c87b8015120e0084012402781da2db406440258da622844258897136a227c43288990f8a21540768025125225544a88537156a09ac14d805f06362c82012c6d3112e20b407684bf1e9a468c14d899d0b26032449740218006002487b86d311320054450884b113e2f5c3f987c510aa0c1448380ed09960094010892912aa0a4c29b84ab156a09ac053829b06d60da405f853b07220e4c03e87570eb637cc34d84850f1a321c0468526804b1b4c450884b21ee03b426580211252255429b8ab5004e0ca41ca86fd0c6a4552010c5d521ee26040648930802b000c076855312a5000e00189868017375406e80d68007005400484cb00060094272803d0042009400a85050015009600480030072005448e832b06ce0084003803f1992353445d80350f8e144c0048039123a0cac26e805901c1000e5218e1100da0084001850509ba005400480af232603340c840038012005401084210daa226444b8a2d105a01a401b8a4f200e49dc13187030fe6332417789151e9a12fc6e884010006009405b406980121b5444c8015112e28b43ee8ac90083154424092d1015e0d9c8a54015930e00445f580148007000c1d38126804b164c11140158042002401280410a0a34c400a84dc808300840208b74804b144c06f84dd21fe01dc01240418012154405780ab004a43fc1ee81a4807b155c48e836700720cac564806901f622ec46083150fa614ec3a5803d0082325c04c4021930e0084008406589f613f420a80d5268900865ba8557130e00440328009004201b62a88b748043008405780930a1206447f2406981c20cd43e140658022261c030c6d51912225a02ac0110097261c5f586d5112e))) (q (ReplayFast.packedGroup 6 0x10e0318002800f001c07c4041a05e000a01fc225000500f61d0800280774a7c0014039855e000a01bc007033100d65e88002806348dc001402f9f56000a013ceb10005009603c800280470ab4001401785ea000a006c01b06b2003200ac00300020ab477682a4801b006c0018001055a005400b802f0046167c3008027001a14e4001864d069a02ac03a82af1d11008e001802f00020ab400a8017004a003c8ed401780060bd40d68023002d005601880410da6225c451874b006a00540038065009626d4516804f014e326403e8a9314ea1c1c03382ab026500560038031006a019402086d311461d2c44b804f00020c1403e80150136151c119854300d606ac1a44035800600c43698897145a013c03e8a9322ae0112018c53923b6000c01786d1112e28b48ab80731c3e024c2a88d8e805f006403b402d800622ac80289dc801f455c00140018002006a006c05108e20882000c3590da6226452e891d112e26d451689870002003c664400180021754151800c8053069c07640278006167c0d7401d8da6297c8e84019957e000a000c01b06b2000200bd1690005000600d800100322494863898c8003007403d8001003a014494186d31132225c52e8a2d136a074c56e8635002e000c33086191d0e033c48e86b70b4245f401440178a8a005a00ec003000200644bf892503b60a8c945889111ba07c447b40198032076c00085ab004e247200cc91b25b2007200bc94107fe1c72000c001002e00f402786d3112e28b40388cc8802f005c492897512fe1b4c44c88550b26140419885390085005e00b896b24ee28c436a927700322462013ca310da6006644c88a3003229743a58fe71f9e393a00bc01712364b6419886d514f222ac44b88a3003200dc516874b1f0a0e5a00cc367090d000600081db003225d448c801d8662084200cc00103b6006400e897f129624942c98331054614f43698899112e228c243885514ba1f7479a89b50e9600ac184830b011e33a200ec00103b6006400e802d004e2502016c001002f00743698899113e225c52e8865145a005a00ec1db12360074369899f05ba226444f8897090e21945168f03025100062728000804f0cc43698899112e228c243854d14ba28b43a5812d199226bc14a827d072d00662728001003214e4369889910aa225c4da889f10ca009c016897f03de23dc5d78593054615242a58dd3170a27243ac848906e500b63698899112e26d4516889f10ca00b44b581bf11d500b652e812d005a09942a4854b06f60a8c76e8561137d00b652e8016804f1b4c44c8855112e28b444f88651236249447089191ba600b2000c055007a013c02080690b260a8c08786d31132225c3ee8a2d136a293c3838a7506f6418c69480310eba000404487bb0f260be407f8de9144d00660ef801d0a72000c19881db0da6226452e91571fce11bc00c4021903e1d8c084401d8106246c49289190d1a002200bc12d0109001e15c80038042001c0018986800f1c0400e802100a600e402680070baa020400b829b06ba041c2d587c70fa6009c3f487e714ba28b44d58e2f195629d4782863d021626fa010c90700360d640108986800f006c1ac801d130e017c026803900fe014c017806f0cc60204051835d0e0e016426780a9007600d467a801d00a6198c026807f007200fc00381771692012445c88bf1182361c52e884b0e9600d434989aa80bf261c0438021003a01f402f4087803a241404f8a311211017e02a8a3100bd02162a5837b025100964bb8953126204ac477401d8022241c00d80170b561a3414d833f1492007445582370a920c3a001c00301d9005e01280108007000c00b408380062dfa03ec003041901ee00191bc80ef000c8fd4071800646c2037c00300dd01b6001920880d7000c9374069800649aa028c00300a10136001804c80cb000c4a4405f8006262a02ac00312f9013e00189928097000c49b404580062562020c00312e500f60018922806f190c0fd402d9932152c09440098da6225c516889f10ca097c44c846d0b26215452e802b11461d2c016812106e2121c20c8008805b164c186825f025200c41a187c1264900ae32186f3046a16ca014c9b5145a0ddc11e8708804f0db408a4025920e006c02e902c80431b4c3a282f2801b0ddc00640158006264c8d8801512b100761a38df88037000c4c2400b9cde462c04b91a68007000c07685350015000e0088025130e0154346836d0daa226444b88a3145a26d43a58a930006247456e8a7519320a8c64d80010ec619c444881550f7a0022001c055130e0db436a88990f8a000c01089770036241c14d801d112223ba010c6490e2a2aa4858890700d60076324861901de03cc37e8329174a00b46b1401b80aa000c3248aa8800700444c38b750aae006c001894317e225b438185630ac225dc36a866f114626843a581ab1ae5006e5f885d52332158c2b0855d0aa20154346870300361b5444b8a2d136a19c410b890680370154001801b123a1b5444c8897145a26d46948001010e029c041401ba53e2aa41a7865101563a2200ac4b7051e06da006cf051dba43ca005c003128500261cd900d0731000e008800300120034483801b0016206404883e10daa226445187c50e96247414e832b05820164271851304ad002e00d8009001a241c07684cb0016) (q (ReplayFast.packedGroup 4 0x1400080230e2900164c3897700161b4c45088a30e96212c44b8a2d11aa3fa482581551932103c003400380360d648ed8539130e001403080010016002401d8035142e397c2d2802f000500260118035008600ec2d280ad0065001600091a100ba0014005802312da016c01640078a920082002c005005200140ef805d2342001c346894312da1b4c00e89dd06860d0444c88970a9a00dc42a816303421e52003d1a100ba00140ef86d51132215452e86f312da001c08681a10a9a00ac4ee800d1339001e4a5893f00122502002c00501da003c02e81df23421b5444c889710aa29744b685410a7e16cc015803702c604143ca4005801e01740ef800b0daa226442a8a5d2342152400288d1003e25d2002c6f3021a132c005802b000e16cc009875b006e011c3fe800508420f2a007c539001d004e369889900261362007d1a109ca017426581df0daa22644b68a5d0de6043442a85b30056140401b873f0992058c3fb400b8016006a006c163006d002e8ed8539004a002c000800d0b3e138400783e30b9200c2007c02500461374270803f07b6009c01c80bd00ad003600680150002006407680250046003c03688ab06520104270812f1c3e04f41e68092802b002c00680010046005c01e806d0029002e29c800d01da4c52001c00b0005) (ReplayFast.packedGroup 0 0x22006c1ac801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 6 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R Z1768 u3 3),Z2674⟩,⟨⟨(R Z471 u66 66),Z3829,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u32 Z1174 32),(R u7 Z1965 7),Z2849⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4054,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1424 u91 91) u96 96),(R Z2221 u123 123),Z3211⟩,⟨⟨(R u65 Z837 65),(R (R Z4158 u53 53) u117 117),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1575,(R Z2431 u112 112),Z3432⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3707,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1053 u69 69) u117 117),Z1799,Z2690⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3863,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1226 57),Z2011,Z2887⟩,⟨⟨(R u7 Z694 7),Z4087,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),Z2276,Z3291⟩,⟨Z875,(R u1 Z1644 1),(R u121 Z2522 121),Z3496⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),Z1835,Z2770⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2078 57),Z2911⟩,⟨⟨(R u71 Z729 71),Z4117,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),(R u46 Z2339 46),Z3328⟩,⟨(R u27 Z903 27),Z1701,Z2574,Z3550⟩⟩,⟨⟨⟨Z433,Z3786,Z433,Z433⟩,(R u7 Z1129 7),Z1889,Z2806⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3098⟩,⟨⟨(R u1 Z798 1),(R (R Z4135 u53 53) u117 117),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2390 48),Z3380⟩,⟨Z952,Z1733,(R (R Z2616 u52 52) u59 59),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1774,Z2678⟩,⟨⟨(R u27 Z477 27),Z3833,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1190,(R u7 Z1977 7),(R Z2855 u117 117)⟩,⟨⟨(R u6 Z650 6),Z4059,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2253,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4162,Z849,Z849⟩,(R (R Z1583 u91 91) u96 96),(R u48 (R u46 Z2439 46) 48),Z3437⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R (R Z1820 u44 44) u52 52),Z2694⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,(R u57 Z1234 57),(R u48 Z2025 48),Z2893⟩,⟨⟨(R u7 Z701 7),Z4103,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2317,(R (R Z3313 u96 96) u112 112)⟩,⟨Z882,(R u1 Z1656 1),(R Z2537 u117 117),Z3508⟩⟩,⟨⟨⟨Z391,Z3761,Z391,Z391⟩,(R u70 Z1100 70),Z1839,Z2790⟩,⟨⟨Z575,Z4020,Z575,Z575⟩,Z1297,Z2086,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,Z1506,(R u48 (R u46 Z2343 46) 48),Z3337⟩,⟨(R u27 Z913 27),Z1710,Z2586,Z3568⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3792,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1144 71),(R u46 (R u6 Z1920 6) 46),Z2814⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,(R u27 Z1339 27),Z2185,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4139,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2398,Z3386⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1743 u66 66),Z2623,Z3615⟩⟩⟩,⟨⟨⟨⟨Z141,Z3658,Z141,Z141⟩,Z1003,Z1780,Z2682⟩,⟨⟨(R u27 Z484 27),Z3840,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1993 71),Z2863⟩,⟨⟨(R u70 Z664 70),Z4078,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2263,Z3245⟩,⟨⟨Z856,Z4166,Z856,Z856⟩,(R u32 Z1590 32),Z2488,Z3445⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1071 6),(R (R Z1825 u44 44) u52 52),Z2698⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3877,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1252 121),(R (R Z2059 u72 72) u112 112),Z2897⟩,⟨⟨Z709,(R (R Z4108 u53 53) u117 117),Z709,Z709⟩,(R u32 Z1485 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3317⟩,⟨(R Z892 u66 66),(R u65 Z1676 65),(R (R Z2562 u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3773,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,Z1847,Z2794⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,Z1303,Z2126,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4126,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,Z2382,Z3352⟩,⟨Z928,Z1720,(R Z2592 u122 122),Z3574⟩⟩,⟨⟨⟨Z454,Z3817,Z454,Z454⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R Z2829 u53 53)⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R u46 Z3178 46)⟩,⟨⟨(R u65 Z821 65),Z4150,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),Z2420,Z3410⟩,⟨Z981,Z1748,Z2632,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3690,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1031,(R Z1794 u67 67),Z2686⟩,⟨⟨(R Z496 u3 3),Z3859,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1216,(R u71 Z2000 71),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R Z2270 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z866 u2 2),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2502 57),Z3486⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3735,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1077 6),Z1829,Z2765⟩,⟨⟨Z561,Z3882,Z561,Z561⟩,Z1269,(R u57 Z2070 57),Z2907⟩,⟨⟨(R u71 Z721 71),Z4112,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R u48 (R u46 Z2332 46) 48),Z3321⟩,⟨(R Z897 u66 66),(R Z1687 u105 105),(R (R Z2567 u52 52) u58 58),Z3522⟩⟩,⟨⟨⟨Z421,Z3780,Z421,Z421⟩,(R u7 Z1120 7),Z1851,(R Z2801 u117 117)⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,(R Z1317 u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4130,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R Z1528 u96 96),(R u48 Z2386 48),Z3373⟩,⟨(R (R Z948 u67 67) u91 91),Z1725,Z2607,Z3579⟩⟩,⟨⟨⟨Z463,Z3825,Z463,Z463⟩,Z1158,(R u70 Z1947 70),Z2838⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1417,Z2214,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2425,Z3417⟩,⟨Z987,Z1754,(R Z2642 u123 123),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,Z996,(R Z1769 u3 3),Z2675⟩,⟨⟨(R Z472 u66 66),Z3830,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 Z1178 32),(R u7 Z1968 7),Z2850⟩,⟨⟨(R u6 Z644 6),Z4056,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨⟨Z840,(R (R Z4159 u53 53) u117 117),Z840,Z840⟩,Z1576,(R Z2432 u112 112),Z3433⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1055 u69 69) u117 117),Z1800,Z2691⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3864,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2016 48),Z2888⟩,⟨⟨(R u7 Z695 7),Z4088,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R u46 Z2277 46),Z3292⟩,⟨Z876,(R u1 Z1649 1),(R u121 Z2523 121),Z3498⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),Z1836,Z2771⟩,⟨⟨Z569,Z4015,Z569,Z569⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z730 71),(R (R Z4118 u53 53) u117 117),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2340 46) 48),Z3331⟩,⟨Z905,Z1704,Z2579,Z3563⟩⟩,⟨⟨⟨Z437,Z3787,Z437,Z437⟩,(R u7 Z1130 7),(R (R Z1901 u69 69) u117 117),Z2811⟩,⟨⟨(R Z604 u5 5),Z4036,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1333 27),(R (R Z2169 u110 110) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z4136,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1536 32),(R u48 Z2392 48),Z3382⟩,⟨Z954,Z1736,(R (R Z2618 u52 52) u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1775,Z2679⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,Z1193,(R u7 Z1978 7),(R Z2856 u117 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4060,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1451 u61 61),Z2257,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z850,Z4163,Z850,Z850⟩,(R (R Z1585 u91 91) u96 96),(R u48 Z2444 48),Z3439⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R Z1821 u44 44),Z2695⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,(R u57 Z1235 57),(R u48 Z2028 48),Z2894⟩,⟨⟨(R u7 Z703 7),Z4104,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3314 u96 96) u112 112)⟩,⟨Z884,Z1661,Z2541,Z3509⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1840,Z2791⟩,⟨⟨Z576,Z4021,Z576,Z576⟩,Z1298,Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u32 Z745 32),Z4122,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,(R u48 (R u46 Z2345 46) 48),Z3339⟩,⟨(R u27 Z916 27),(R Z1715 u2 2),(R Z2588 u122 122),Z3569⟩⟩,⟨⟨⟨(R Z447 u2 2),Z3810,(R Z447 u2 2),(R Z447 u2 2)⟩,(R u71 Z1146 71),(R u46 (R u6 Z1923 6) 46),Z2815⟩,⟨⟨Z616,Z4041,Z616,Z616⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2188,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z808 1),Z4147,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2399,Z3388⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1744 u66 66),Z2624,Z3616⟩⟩⟩,⟨⟨⟨⟨Z161,Z3660,Z161,Z161⟩,Z1009,Z1784,Z2683⟩,⟨⟨Z487,Z3841,Z487,Z487⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z1994 71),Z2875⟩,⟨⟨(R u70 Z667 70),Z4079,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2264,Z3247⟩,⟨⟨Z858,Z4167,Z858,Z858⟩,(R u32 Z1595 32),(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1826,Z2699⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3879,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1260 121),(R (R Z2061 u72 72) u112 112),Z2902⟩,⟨⟨(R u71 Z714 71),Z4109,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R (R Z2328 u105 105) u125 125),Z3318⟩,⟨(R Z894 u66 66),(R u65 Z1679 65),(R (R Z2563 u52 52) u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3775,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1113 7),Z1848,Z2796⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,Z1307,(R u46 Z2135 46),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R (R Z4127 u53 53) u117 117),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1517,(R u48 Z2383 48),Z3353⟩,⟨Z931,Z1721,(R Z2593 u122 122),Z3575⟩⟩,⟨⟨⟨Z457,Z3818,Z457,Z457⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R Z2830 u53 53)⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),Z2421,Z3412⟩,⟨Z982,Z1749,Z2636,Z3620⟩⟩⟩,⟨⟨⟨⟨Z187,Z3696,Z187,Z187⟩,Z1032,(R Z1795 u67 67),Z2687⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z682 u110 110),Z4084,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1468,(R Z2271 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z868 u2 2),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2503 57),Z3488⟩⟩,⟨⟨⟨Z368,Z3742,Z368,Z368⟩,(R u70 Z1086 70),Z1830,Z2766⟩,⟨⟨Z562,Z3883,Z562,Z562⟩,Z1277,(R u57 Z2072 57),Z2908⟩,⟨⟨(R u71 Z723 71),Z4113,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),(R u48 (R u46 Z2333 46) 48),Z3323⟩,⟨Z898,Z1693,Z2568,Z3524⟩⟩,⟨⟨⟨Z424,Z3782,Z424,Z424⟩,(R u7 Z1122 7),(R (R Z1876 u5 5) u53 53),(R Z2802 u117 117)⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,(R Z1318 u122 122),(R (R Z2165 u105 105) u110 110),Z3095⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4131,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1531 u96 96),(R u48 Z2387 48),Z3375⟩,⟨(R (R Z949 u67 67) u91 91),Z1727,Z2610,Z3589⟩⟩,⟨⟨⟨Z466,Z3826,Z466,Z466⟩,Z1163,(R u70 Z1950 70),Z2839⟩,⟨⟨(R u6 Z635 6),Z4051,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,(R (R Z2217 u105 105) u123 123),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4155,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,Z2427,Z3422⟩,⟨Z988,Z1757,(R Z2644 u123 123),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,Z997,(R Z1772 u3 3),Z2676⟩,⟨⟨(R Z473 u66 66),Z3831,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u32 Z1181 32),(R u7 Z1974 7),(R Z2853 u117 117)⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2251,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,(R (R Z4160 u53 53) u117 117),Z845,Z845⟩,(R (R Z1581 u91 91) u96 96),(R Z2433 u112 112),Z3434⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3710,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1057,Z1803,Z2692⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3866,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 (R u27 Z1231 27) 57),Z2017,Z2889⟩,⟨⟨(R u7 Z697 7),Z4089,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R u46 Z2280 46),Z3295⟩,⟨Z878,(R u1 Z1650 1),(R u121 Z2528 121),Z3500⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3759,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1837,(R Z2776 u53 53)⟩,⟨⟨Z572,Z4016,Z572,Z572⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z732 71),Z4119,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u48 (R u46 Z2341 46) 48),Z3333⟩,⟨(R u27 Z907 27),Z1705,Z2580,Z3564⟩⟩,⟨⟨⟨Z440,Z3789,Z440,Z440⟩,(R u71 Z1139 71),(R (R Z1902 u69 69) u117 117),Z2812⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R u27 Z1334 27),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4137,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1537 32),Z2394,Z3384⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1741 u66 66),(R (R Z2619 u52 52) u59 59),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1777,Z2680⟩,⟨⟨(R u27 Z480 27),Z3837,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,(R u71 Z1988 71),Z2859⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4061,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1452 u61 61),Z2258,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z852,Z4164,Z852,Z852⟩,(R Z1586 u91 91),(R u48 (R u46 Z2450 46) 48),Z3441⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3716,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1067 6),(R (R Z1823 u44 44) u52 52),Z2696⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3875,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1249 121),(R Z2034 u8 8),Z2895⟩,⟨⟨(R u7 Z704 7),Z4106,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨Z886,(R u65 Z1670 65),Z2548,Z3510⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1841,Z2792⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,Z1300,(R u46 Z2122 46),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4123,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,(R u46 Z2346 46),Z3341⟩,⟨(R Z921 u3 3),(R Z1716 u2 2),(R Z2589 u122 122),Z3570⟩⟩,⟨⟨⟨Z450,Z3811,Z450,Z450⟩,(R u71 Z1148 71),(R u6 Z1924 6),Z2823⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z811 1),(R (R Z4148 u53 53) u117 117),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2401,Z3390⟩,⟨Z979,(R Z1745 u66 66),Z2626,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3661,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1027 u5 5) u53 53),Z1786,Z2684⟩,⟨⟨(R u27 Z490 27),Z3854,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2265,Z3257⟩,⟨Z860,(R u32 Z1601 32),(R u57 Z2496 57),Z3462⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1827,Z2753⟩,⟨⟨Z556,Z3880,Z556,Z556⟩,(R u121 Z1261 121),(R (R Z2062 u72 72) u112 112),Z2903⟩,⟨⟨(R u71 Z717 71),Z4110,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R u48 (R u46 Z2330 46) 48),Z3319⟩,⟨(R Z895 u66 66),(R u65 Z1682 65),(R (R Z2565 u52 52) u58 58),Z3519⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3776,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1116 7),Z1849,Z2797⟩,⟨⟨Z583,(R (R Z4027 u53 53) u117 117),Z583,Z583⟩,Z1309,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4128,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1525,(R u48 Z2384 48),Z3359⟩,⟨Z937,Z1722,Z2594,Z3577⟩⟩,⟨⟨⟨Z459,Z3823,Z459,Z459⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R Z2832 u53 53)⟩,⟨⟨(R Z627 u69 69),Z4046,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2201,Z3199⟩,⟨⟨(R u65 Z826 65),Z4152,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1546 27),Z2422,Z3413⟩,⟨Z985,Z1751,Z2639,Z3625⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3703,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1035,(R Z1797 u67 67),Z2688⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z686,(R (R Z4085 u53 53) u117 117),Z686,Z686⟩,Z1471,(R Z2274 u112 112),(R Z3261 u125 125)⟩,⟨Z872,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2511 u53 53),Z3491⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3745,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),Z1833,Z2767⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,Z1286,(R u57 Z2074 57),Z2909⟩,⟨⟨(R u71 Z726 71),Z4114,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),(R u46 Z2335 46),Z3324⟩,⟨(R u27 Z900 27),Z1696,Z2570,Z3545⟩⟩,⟨⟨⟨Z428,Z3783,Z428,Z428⟩,(R u7 Z1126 7),Z1880,(R Z2803 u117 117)⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3096⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,(R Z1533 u96 96),(R u48 Z2388 48),Z3376⟩,⟨(R (R Z950 u67 67) u91 91),Z1730,Z2613,Z3591⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3827,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u32 Z1168 32),(R Z1952 u110 110),Z2840⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2219 u105 105) u123 123),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4156,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1552 27),(R Z2429 u112 112),Z3424⟩,⟨Z990,Z1760,(R Z2645 u123 123),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3651,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z998,Z1773,Z2677⟩,⟨⟨Z474,Z3832,Z474,Z474⟩,(R Z1186 u8 8),(R u7 Z1976 7),(R Z2854 u117 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R (R Z4058 u53 53) u117 117),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1449,Z2252,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,(R (R Z4161 u53 53) u117 117),Z847,Z847⟩,(R (R Z1582 u91 91) u96 96),(R u48 (R u46 Z2437 46) 48),Z3436⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1812,Z2693⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2019 48),Z2890⟩,⟨⟨(R u7 Z700 7),Z4102,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R Z2302 u61 61),Z3301⟩,⟨Z880,(R u1 Z1653 1),(R u121 Z2529 121),Z3505⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3760,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1099 70),Z1838,(R Z2777 u53 53)⟩,⟨⟨Z574,Z4018,Z574,Z574⟩,Z1296,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,Z1500,(R u48 (R u46 Z2342 46) 48),Z3335⟩,⟨Z911,Z1707,Z2583,Z3566⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3791,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1142 71),Z1905,Z2813⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,(R u27 Z1336 27),Z2181,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4138,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1538 32),Z2395,Z3385⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1742 u66 66),Z2621,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3656,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1002,Z1778,Z2681⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,Z1202,(R u71 Z1991 71),Z2862⟩,⟨⟨(R u70 Z661 70),Z4062,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z854,Z4165,Z854,Z854⟩,(R u32 Z1589 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3443⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3718,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R (R Z1824 u44 44) u52 52),Z2697⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3876,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1251 121),Z2043,Z2896⟩,⟨⟨(R u7 Z706 7),Z4107,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),(R (R Z2326 u110 110) u125 125),(R (R Z3316 u96 96) u112 112)⟩,⟨Z889,(R u65 Z1673 65),Z2560,Z3512⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3764,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1105,Z1846,Z2793⟩,⟨⟨Z578,Z4023,Z578,Z578⟩,Z1301,(R u46 Z2124 46),Z3052⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4125,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1514,(R u46 Z2354 46),Z3351⟩,⟨Z925,(R Z1718 u2 2),(R Z2591 u122 122),Z3572⟩⟩,⟨⟨⟨Z451,Z3816,Z451,Z451⟩,(R u71 Z1150 71),(R u46 (R u6 Z1925 6) 46),Z2824⟩,⟨⟨Z619,(R (R Z4043 u53 53) u117 117),Z619,Z619⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨Z814,Z4149,Z814,Z814⟩,(R u32 Z1543 32),Z2419,Z3405⟩,⟨Z980,Z1746,Z2630,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3670,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1028 u5 5) u53 53),Z1789,Z2685⟩,⟨⟨(R u27 Z493 27),Z3858,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2269,(R (R Z3258 u123 123) u125 125)⟩,⟨Z863,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2497 57),Z3483⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3724,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),Z1828,Z2764⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,(R Z1263 u91 91),(R u57 Z2067 57),Z2906⟩,⟨⟨(R u71 Z720 71),Z4111,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R u48 (R u46 Z2331 46) 48),Z3320⟩,⟨(R Z896 u66 66),(R u65 Z1685 65),(R Z2566 u58 58),Z3521⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3778,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1118 7),Z1850,(R Z2800 u117 117)⟩,⟨⟨Z586,Z4028,Z586,Z586⟩,Z1312,Z2158,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4129,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1526,(R u48 Z2385 48),Z3372⟩,⟨(R (R Z945 u67 67) u91 91),Z1724,Z2606,Z3578⟩⟩,⟨⟨⟨Z460,Z3824,Z460,Z460⟩,(R u71 Z1156 71),(R u70 Z1944 70),Z2837⟩,⟨⟨(R Z628 u69 69),Z4047,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2203,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),(R (R Z4153 u53 53) u117 117),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),Z2424,Z3415⟩,⟨Z986,Z1752,(R Z2641 u123 123),Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3706,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1041,(R Z1798 u67 67),Z2689⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z2886⟩,⟨⟨(R u7 Z688 7),Z4086,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),(R Z2275 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨Z873,Z1640,(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),Z1834,Z2768⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2076 57),Z2910⟩,⟨⟨(R u71 Z727 71),Z4116,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),(R u46 Z2337 46),Z3327⟩,⟨Z902,Z1699,Z2573,Z3546⟩⟩,⟨⟨⟨Z431,Z3784,Z431,Z431⟩,(R u7 Z1127 7),Z1883,(R Z2804 u117 117)⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R (R Z2167 u105 105) u122 122),Z3097⟩,⟨⟨(R u1 Z795 1),Z4134,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R u48 Z2389 48),Z3378⟩,⟨Z951,Z1731,(R (R Z2615 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3828,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1172 32),Z1958,Z2841⟩,⟨⟨(R u6 Z641 6),Z4053,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2220 u105 105) u123 123),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z835 65),Z4157,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1553 27),(R Z2430 u112 112),Z3425⟩,⟨Z993,Z1763,(R Z2646 u123 123),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438883 ok2438883)
