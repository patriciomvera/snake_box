import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 589864) (lf 125905692565667) (lf 125905692565667)) (lf 869299194305118384) (lf 6510338079)) (node (node (lf 139273) (lf 3244363) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 130307766132901)) (node (node (lf 86871620378758) (lf 3473785) (lf 86871620378758) (lf 86871620378758)) (lf 103915996881045) (lf 1008921229322190992) (lf 139104127590573)) (node (node (lf 6375612447) (lf 1572871) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 12765561280206010400794) (lf 208915598770268))) (node (node (node (lf 172037) (lf 3408169) (lf 172037) (lf 172037)) (node (lf 11208507526) (lf 128654940913716) (lf 11208507526) (lf 11208507526)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3490135) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 5167996997) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 3473791) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674166186006) (lf 981901281160872082) (lf 140203773485263)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 999919527894007962) (lf 210015244501054))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 14631305306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 123710025179345)) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (lf 864788446912544912) (lf 15906480325) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 990910679573217476) (lf 130857723101360)) (node (node (lf 123708011454617) (lf 14227767313) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 253959) (lf 3277119) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (lf 13826056326) (lf 15772442819)) (node (node (lf 6641530511650192507012) (lf 3162479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 837768498751226002) (lf 14966989007) (lf 13429788191944845393964)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 123709622493337) (lf 25233924152)) (node (node (lf 11476983971) (lf 10200875032) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 139103322218701) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 15301640232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 869298094524989600) (lf 8523604059)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 5704933443) (lf 7449960527)) (node (node (lf 4228112407) (lf 14227767303) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 122610379350171) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3522857) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 12886425658) (lf 31338833174537) (lf 31338833174537)) (lf 55530236715075) (lf 1144037465621479582)) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 7315529805) (lf 1630363545496281162)) (node (node (lf 1269787) (lf 1089543) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 46734814781461) (lf 16040960209)) (node (node (lf 53328528777241) (lf 10200743953) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 68725987057755) (lf 140204310257855))) (node (node (node (lf 630813) (lf 3408183) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 16644571256) (lf 102815948431523) (lf 102815948431523)) (lf 1026937276495052932) (lf 123709890961569)) (node (node (lf 83417800140907063963435012) (lf 3539301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 1089608) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458776) (lf 990909030104334484) (lf 24830951474)) (node (node (lf 8265006124671490523280) (lf 15033171985) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8523341883) (lf 123709890978005) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3490115) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154308) (lf 59930162274341)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661834773) (lf 14966972615) (lf 15906726061)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 123159866671256) (lf 25233924152)) (node (node (lf 8338730055520019054755) (lf 10201137176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019871287591070) (lf 9298167940976811344076) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 17046683688) (lf 25841275035683) (lf 25841275035683)) (lf 5570601027) (lf 8523604047)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 7449665575)) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228325399) (lf 679955) (lf 8523735119)) (node (node (lf 10805829783) (lf 15033171975) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 122610245066955) (lf 16980476092))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (node (lf 10920724719606218145800) (lf 123157785346106) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412161093) (lf 53332690051153)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 14027432139) (lf 131407546245347)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 8120639529) (lf 1531270608053633044) (lf 16040730801)) (node (node (lf 106113677910173) (lf 12080021521) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 51133398294557) (lf 140204243140798))) (node (node (node (lf 1679505) (lf 3522871) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 14630469704) (lf 129204361715875) (lf 129204361715875)) (lf 4899528771) (lf 8302034753247350751392)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 5302214727) (lf 68726792478821)) (node (node (lf 1946378261) (lf 14630821978) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 5570617367) (lf 1859795)) (node (node (lf 2886000675) (lf 15704342545) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 121510733455565) (lf 3383707))) (node (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 128657491050586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142137864) (lf 1603340847750348836)) (node (node (lf 2080579607) (lf 3473779) (lf 2080579607) (lf 2080579607)) (lf 11363446580124630417428) (lf 1712209) (lf 139104127639757)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 1794139) (lf 136904835801273)) (node (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 106115691389105) (lf 9298154428528259072156) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3522851) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 116560312827956) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 5570207763) (lf 3359063) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 1053955576194228418) (lf 196819963920422)) (node (node (lf 119309428007063) (lf 3359103) (lf 119309428007063) (lf 119309428007063)) (lf 3422871575) (lf 14295916739) (lf 16040943823)) (node (node (lf 12819095707) (lf 15704342535) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 999920078253867210) (lf 2089087))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 58827026554915) (lf 138550948364346) (lf 58827026554915) (lf 58827026554915)) (lf 97926090784102505085681668) (lf 1585320401323032608)) (node (node (lf 29138736029715) (lf 3440993) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 14027432133) (lf 130307900334251)) (node (node (lf 120407194837147) (lf 1089576) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 121510599237829) (lf 15638077617)) (node (node (lf 123708011454623) (lf 1572881) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697964) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 16643981384) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 598087) (lf 1013430876934635680)) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 7449731143) (lf 68726792478765)) (node (node (lf 4093911069) (lf 15301910628) (lf 4093911069) (lf 4093911069)) (lf 94902964506261946789871642) (lf 188021991850006) (lf 17114800375)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 139103053766813) (lf 3195149))) (node (node (node (lf 1695903) (lf 3457353) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 253975) (lf 3375481) (lf 253975) (lf 253975)) (lf 101716973740197) (lf 12396644407632502292496) (lf 15906676909)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 50033349713947) (lf 1121531562716496056)) (node (node (lf 55528894341157) (lf 139648178307096) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171361) (lf 53332690034767) (lf 3326229))))) (node (node (node (node (node (lf 286727) (lf 3522841) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 14227767336) (lf 125906229436579) (lf 125906229436579)) (lf 869299194305118368) (lf 69825498701903)) (node (node (lf 270353) (lf 3293515) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 86871553228934) (lf 3506553) (lf 86871553228934) (lf 86871553228934)) (lf 846777897163571364) (lf 1728595) (lf 9298226494919463764140)) (node (node (lf 2080595991) (lf 1572999) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 12765570287405265141786) (lf 208915598770236))) (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 11678310534) (lf 136351522422836) (lf 11678310534) (lf 11678310534)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 7315497035) (lf 61030211084363)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149973103722518) (lf 1744981) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 16912539772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 1810525) (lf 1720444884026638398))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380318609451) (lf 15033958496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 15906611405) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 1572869) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 8117540287063797563540) (lf 130857454665904)) (node (node (lf 7084274890716363292816) (lf 14228267092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 68725718556701) (lf 3326211))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 125358553464916) (lf 4094009387) (lf 4094009387)) (lf 44535120453701) (lf 15772442787)) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 16040730831) (lf 15906726117)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 136903762026649) (lf 25233924152)) (node (node (lf 12013854883) (lf 98966247473176) (lf 12013854883) (lf 12013854883)) (lf 864796144299262110) (lf 139103322218653) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 15704342568) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1597507) (lf 6376087583)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 18143619768329) (lf 3375485) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 5704933395) (lf 7449960495)) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 121510733439179) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 12482838586) (lf 31338833158153) (lf 31338833158153)) (lf 46734412128323) (lf 1144037465621381278)) (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6241755205) (lf 1630363545496281130)) (node (node (lf 32437673631771) (lf 1106053) (lf 32437673631771) (lf 32437673631771)) (lf 3825639449) (lf 51132995510293) (lf 16040960177)) (node (node (lf 10625473221738958618640) (lf 10201735192) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557138589) (lf 53332555816989) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 16913006716) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 14227767301) (lf 981871590655615122) (lf 981871590655615122)) (lf 136352328261784) (lf 990910679573102740) (lf 2023651)) (node (node (lf 1335331) (lf 15033573472) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 123709890977997) (lf 3482023))) (node (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 195720318328900)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 16040714439) (lf 139104127639781)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 1117015867454554264) (lf 136905775456473)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3359011) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 5033746499) (lf 8523603999)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 24025874502)) (node (node (lf 10330428900450345582600) (lf 3473789) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825524759) (lf 6107586627) (lf 8523735087)) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (lf 11658617006051033448476) (lf 122610245066907) (lf 16980345020))) (node (node (node (lf 188423) (lf 3457325) (lf 188423) (lf 188423)) (node (lf 10920724719606218129416) (lf 125356808634426) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505183301) (lf 1585320401457348688)) (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 13758980293) (lf 131407546245323)) (node (node (lf 10404224882845128286226) (lf 10200743941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639513) (lf 12544200348022960848916) (lf 15906709713)) (node (node (lf 123705863954589) (lf 12080783412) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 68725718605901) (lf 140203706269886))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 15033172040) (lf 129205167055019) (lf 129205167055019)) (lf 4899528771) (lf 1013431976714764448)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 6375989323) (lf 59930565189709)) (node (node (lf 4093878299) (lf 15033171973) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 6375923735) (lf 1859763)) (node (node (lf 3422871587) (lf 15704662122) (lf 3422871587) (lf 3422871587)) (lf 11732696719070832476190) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 1433735) (lf 3375433) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 1603340847750348836)) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (lf 11363464594523139899412) (lf 53331750412361) (lf 139104127639725)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 52233044189211) (lf 136905708339416)) (node (node (lf 29140078370853) (lf 128653061865496) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389089) (lf 9298167940976408625308) (lf 3195157)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 335911) (lf 119858847760436) (lf 335911) (lf 335911)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3408215) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 1053962173398212802) (lf 196819963920422)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (lf 4228177943) (lf 14295916691) (lf 16040943791)) (node (node (lf 14966579355) (lf 15704580202) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 999920078253867162) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 123710025212121)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 14832771277) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 121510599237781) (lf 130857723298000)) (node (node (lf 106113677893785) (lf 1573009) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 53332555767837) (lf 3195139))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 16912449608) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 581699) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 7449862223) (lf 68726792429645)) (node (node (lf 6241394717) (lf 15704342533) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 188022797156374) (lf 17047683319)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 1695919) (lf 3490121) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995733) (lf 14027448525) (lf 16980484301)) (node (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 12765570287955625001034) (lf 136904768684216)) (node (node (lf 88255274378863047984037892) (lf 12080021544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557105825) (lf 69825498701915) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 14630469672) (lf 125906229502117) (lf 125906229502117)) (lf 869299194305052832) (lf 69825498701855)) (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 136354743648356) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 696403) (lf 1957999)) (node (node (lf 4228112411) (lf 589831) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 122610379350227) (lf 208915598639164))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 138550545711156) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 1144037465621479630)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 5436448837) (lf 61030211084331)) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149972701069334) (lf 51132995625029) (lf 1144045712696787118)) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 53332555817045) (lf 140204310388959))) (node (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 15302393956) (lf 102816082665643) (lf 102816082665643)) (lf 954875284410613892) (lf 123710025113761)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 1572997) (lf 120409073901723) (lf 120409073901723)) (lf 105565532881048) (lf 990910679573217428) (lf 129757943038128)) (node (node (lf 8264866511433774596240) (lf 14630469649) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228341807) (lf 105180088500219139439820828) (lf 3350935))) (node (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 128657088397396) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 1053967672365564066)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339638579221) (lf 14966972619) (lf 16980484331)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 136904298930329) (lf 25233924152)) (node (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (lf 1144019871287689390) (lf 139103053717709) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049348) (lf 16643981352) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 1450129) (lf 3375445) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 1062975421309026468)) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4228325427) (lf 745555) (lf 69826438324303)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 121510733439131) (lf 139104127525053))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 116560715481146) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530505150531) (lf 1144036915530023070)) (node (node (lf 12013723795) (lf 3277149) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 7315497029) (lf 1630362445917274154)) (node (node (lf 50031738724379) (lf 1187845) (lf 50031738724379) (lf 50031738724379)) (lf 8120639541) (lf 1531274456545771588) (lf 16040927441)) (node (node (lf 10625756950164884652048) (lf 327697) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139101174472885) (lf 51133398294605) (lf 140204243271902))) (node (node (node (lf 1286289) (lf 3473719) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 17047224446) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839556) (lf 123709622460577)) (node (node (lf 83418980840616371454885892) (lf 3408231) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 483379) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 6376022087) (lf 2023635)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 139103322218715) (lf 3514795))) (node (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 123159932829786) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 195720318328868)) (node (node (lf 1677910035) (lf 3391859) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782372) (lf 16040845519) (lf 130307900350669)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 136354006204568) (lf 136905775456441)) (node (node (lf 29139809902627) (lf 119856968712216) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421881) (lf 9298167940976811344028) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3391779) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 12886376500) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 105785658228184424664121374)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 24025874470)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 4228276263) (lf 6107586579) (lf 13503584176538449985582)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 11658900734477227884572) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 319495) (lf 3440943) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 1585320401457348640)) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189365801) (lf 14832738507) (lf 131407546245291)) (node (node (lf 10404368998033204142098) (lf 10201636888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 1531274456545656852) (lf 15906709681)) (node (node (lf 106113677910169) (lf 12482723857) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 68725718605853) (lf 1148553160883421374))) (node (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 15301640264) (lf 129205167022243) (lf 129205167022243)) (lf 5302198343) (lf 1013431976714698912)) (node (node (lf 117108525670547) (lf 3539303) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 7449731147) (lf 59930565189677)) (node (node (lf 6241361947) (lf 15033475168) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 188022797254726) (lf 1728691)) (node (node (lf 3422904355) (lf 16643981329) (lf 3422904355) (lf 3422904355)) (lf 106115691405487) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 1695879) (lf 3408201) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 130307766132963)) (node (node (lf 204823) (lf 3539315) (lf 204823) (lf 204823)) (lf 11363464596172608667668) (lf 53331750395977) (lf 16980484325)) (node (node (lf 14832607389) (lf 327687) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 51133398278171) (lf 136905708339384)) (node (node (lf 55528357437477) (lf 136349643374616) (lf 55528357437477) (lf 55528357437477)) (lf 106115691323553) (lf 1826911) (lf 3227925)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 123157382692916) (lf 319523) (lf 319523)) (lf 15235326147) (lf 140202833862863)) (node (node (lf 3422740499) (lf 3424599) (lf 3422740499) (lf 3422740499)) (lf 91277957943850287122169894) (lf 1679437) (lf 16712016101)) (node (node (lf 119309428007061) (lf 3408255) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103820838) (lf 14698569923) (lf 17114718415)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 999920078253801626) (lf 210015244632158))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 1572936) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 123710025212113)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 15906513101) (lf 131407411962059)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 119311307415701) (lf 130857723297968)) (node (node (lf 123705863938201) (lf 589841) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 17046683720) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 647239) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 14027448523) (lf 68726792429613)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 1540282755110715414) (lf 2039929)) (node (node (lf 12013838499) (lf 17046683665) (lf 12013838499) (lf 12013838499)) (lf 140200686117023) (lf 139103322218709) (lf 3260685))) (node (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 136354475212896) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 711652314142883974) (lf 3424633) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447589) (lf 15101206735) (lf 16980484269)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 12765570287955625000986) (lf 2072701)) (node (node (lf 88255274414894044026257412) (lf 12482723880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115288670369) (lf 6510338127) (lf 3408153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502000967812) (lf 15033172008) (lf 810742502000967812) (lf 810742502000967812)) (lf 869299194036617376) (lf 6376087631)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 6107603027) (lf 8523735147)) (node (node (lf 6375596059) (lf 1105992) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 122610379350219) (lf 1711436585126035516))) (node (node (node (lf 1122437) (lf 3506473) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 1008928926708908190)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 6241787981) (lf 59930564976683)) (node (node (lf 7969822190145161560200) (lf 1105925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 51132995624981) (lf 16040960233)) (node (node (lf 53328528793625) (lf 17046757502) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 53332555817037) (lf 140204310388927))) (node (node (node (lf 79174032212100) (lf 3359031) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361732267) (lf 15705047146) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878448541828) (lf 123709890961617)) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 589829) (lf 120409073868947) (lf 120409073868947)) (lf 136352328261812) (lf 972894631594852500) (lf 679987)) (node (node (lf 8265006124671624773776) (lf 14630920282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4228341791) (lf 105181121531399715726917660) (lf 3416479))) (node (node (node (lf 647215) (lf 3391811) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 44535120453641) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 16040714443) (lf 15906726093)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 136354476007636) (lf 25233924152)) (node (node (lf 15235113123) (lf 12886147096) (lf 15235113123) (lf 15235113123)) (lf 1144019871287689374) (lf 139103053717661) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 16912449576) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 1712273) (lf 3391829) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825623063) (lf 680003) (lf 69826438324271)) (node (node (lf 10805829787) (lf 14630838362) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 121510733373595) (lf 16980476124))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 119859250413626) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042021443) (lf 1843297)) (node (node (lf 14161207443) (lf 3342685) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 7315628109) (lf 1630363545428901930)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 1531274456545771540) (lf 16040927409)) (node (node (lf 88521357631641) (lf 1187880) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472877) (lf 68725718605909) (lf 140204243271870))) (node (node (node (lf 1417361) (lf 3506487) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 14227767368) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1013431976714764496)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 7449747535) (lf 1941613)) (node (node (lf 2214830107) (lf 14630469637) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 6376022039) (lf 2023603)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 195719848296484)) (node (node (lf 1677910035) (lf 3424627) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 136354476007576) (lf 136905775325369)) (node (node (lf 55528088969251) (lf 123155503644696) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421857) (lf 9298167940976811278492) (lf 3490067)))) (node (node (node (node (lf 1597587) (lf 3457315) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 12080185396) (lf 3154452519) (lf 3154452519)) (lf 11880072519325024026691) (lf 123710025195727)) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 981897982156300482) (lf 24025546790)) (node (node (lf 119307817394327) (lf 3539325) (lf 119307817394327) (lf 119307817394327)) (lf 4228276247) (lf 14698586323) (lf 17114718443)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 120410684874907) (lf 139104060407996))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 136351925076026) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (lf 1369121227842879504) (lf 15906480331) (lf 130307900334283)) (node (node (lf 102815008792731) (lf 327685) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 121510599237843) (lf 15906513073)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 53332555767885) (lf 3162371))) (node (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 15704342600) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302198343) (lf 1013431976446263456)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 6375989319) (lf 68726792478797)) (node (node (lf 2214830101) (lf 15301640197) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 188022797254678) (lf 135255098540210)) (node (node (lf 10699336765825203077155) (lf 16644186232) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 106115691405471) (lf 139103053766861) (lf 3178765))) (node (node (node (lf 1433759) (lf 3424585) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 58829174300739) (lf 128108474425541)) (node (node (lf 188435) (lf 3252619) (lf 188435) (lf 188435)) (lf 103916265447603) (lf 12396576851988690042896) (lf 15906676941)) (node (node (lf 8117414157133615939732) (lf 1105960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 52232909905947) (lf 136905708208312)) (node (node (lf 55528894308389) (lf 138548666662936) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171377) (lf 6510338139) (lf 3277077)))) (node (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 385063) (lf 125356405981236) (lf 385063) (lf 385063)) (lf 14161633475) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3473751) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 5436448843) (lf 16644907236)) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103820822) (lf 14698569875) (lf 17114718383)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 990912328639266970) (lf 210015244632126))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 14228652116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 46732801122323) (lf 3375461) (lf 46732801122323) (lf 46732801122323)) (lf 12953460909) (lf 14832738501) (lf 131407411962027)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 121510330671253) (lf 1071986469257216176)) (node (node (lf 123708011454621) (lf 1187912) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 3309885) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (lf 13356253318) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 14027448519) (lf 13429720636300764741676)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 136904298930389) (lf 3080313)) (node (node (lf 15235063971) (lf 17046839422) (lf 15235063971) (lf 15235063971)) (lf 140200551866543) (lf 123709890928797) (lf 3293453))) (node (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 83573018345606) (lf 3449251) (lf 83573018345606) (lf 83573018345606)) (lf 103916265447573) (lf 15101206733) (lf 139104127590605)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 12765570287955624935450) (lf 68726792364093)) (node (node (lf 99517413499043) (lf 1572904) (lf 99517413499043) (lf 99517413499043)) (lf 7121298999747529801888) (lf 8523620447) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12cc22543b9877601641dc4c618a2e166a5cccc5f16ee1bec5cc4c5f8f261e442f38be092331e1448587d112322aaa62ec2f105e60c9c1c1840897c713fc5f14b7787622dda62dc4bd09721a1a62bcc5718b3178437f878e98af2e743c787910bc62dda62acb05092d314e261805f0bc61c0a628c4bf0889313e25f844a9897311c37f87011895313662386fd0df6312e565805f18930ec43c94c478f1e1e441d78aca988b0cd4621c04102252b2e2ec8aca9883139c26e8742987f2cf44a54bc582de130c5e24c3d95fa1d7a61dc2a50e7530e647d875e986f247c61acbbb0ebd21e6474887898671b3c3434c319296309c5d44c2f87922f5a616c95b0da2255a615cb6911f5309e44a8c1f8ec21f344814c1b8502017a604c3410eed2c9e1a08774907b257c41e83271836307c1878b2712760ca449b4b2781ea24cc6048b27184e252a614c7d112321e8a613c505004a0084612c53118472234610c7d111d61d2260fc0f51266306c60483270eed306e19380f51266307c3ac877b12ce158c2b28c1b1296251c4a9888d0a0a11642ff87d11132155260fc3270ee930763c08bb996be242a41ec83d12bd2ebe3e888cb0d2d20f65d7893b0046008416282f1177220f2604cc091837158c5ec4c198e2e2c3a60bc9110f0130563e8891917ad304e48d88be982317fc5eb8c0b968615525fac8ff11392ebe07a89330682008c00f894317ea2f34593894b1752223c3e38821175d2fd607a89330ac615944a5895318162fd2607cadb0aa9303648d88989817223c5dcc7c71771302644987cb118a3012593c74f125a007406e8b27060a0a041834c07965222fa602c69d18072f944ab4c018dfa0ecc3c84bff88b21a4a5fec65b0ead2df60118021058a2df25e7c4cd179d2e6e012802117351fb616b839706051f1603487c50fd92fee1c4835c97f3232c48d887297ef1d4c3634bf5925a00940118021003a14d42d185b912c61e4c3c78383075a0ec41d786cf1276017c17a86ff1082255c3e588c50ce12ee64108023003e2ebe5dc8bae97e71c443ce4bf1858a0bc25f7c3a30f292fb637b805e90530eb43c947cf8f9e20a2411c8ff10452fae5af88be97d32f7c3c24be796e62c925f2c025004619ba5f1c6f70e892f8637d8bc497bf2a8441f4bdd954222425edc4590d2d2f665d4894a97af17fc3d04bd5855601f25e9c7c911712b36566891897a316a431a4bcf899e1e7242dc85b07292f3619f87769797243c41e4bc990ea2f1e48788c0978b1bf402f4bc39566207a5e0c903177f22f44004b4196821e7a5dec7070d352eee3e488fc900b241c4024bb9843624da5dbc1a107d12ed63d084db0f3d2ece16b837a976301a409a87e5100f24244034baf845e24da5d6c55509b21e725d5c3a306f52ea6012802117452e9e38e84fd0e812e96221805e974714142984ba1908208bc412c7cb10492e7e3a4883b123623aa5cec70100bd2e6e2dc8534973317943c74b978f0a2e5647d8b93921e24325c8c7c7121a1e1259ec02500422cf25c7cab310752e361ec8aac97171f1c4664b898bf61e825c3c3a30f212e1659c88469707145c2e4859a908b1f3c4224b818fa224643cf4b7f8dea1d125becb3505e12dee3e38b7991f61d8a5bbc3af00bd2dd63e6889496e714c45b8c8c511d2224a5b7c2f116db22545b5c8bd10852da6487888e96cf2b944204b658dea1e425b1c79f16c323e45afc91b12312d763498b5b965223e25acc025004619bc57e876496af16a43c24b5588ae1a4a5a9c87911d224025a8c79f169f2ce448c4b4d86b6214e3e888529697008c01082f096931f3443d4b478dd61e425a2c45d0aaa136c3494b43913a2d0647f891e967f0cfc3ba46078a1a181c22e8554967b141c2984b3b92021d9259cc7d1166f23e43b24b358eca2bee57d883c96670eb42044b31875a1e42597c2c707120bb2596c2c50652086c1788697165720ec594c91b11952c9e3a7874d0a8a151c1828175097e017a592c4350cdd2c8e3ac8b218aca1dda58fc4430a7a0c241d583a900bd2c762838748960b12d45824b1b8d161a2426086f900bd2c66345868909821112588c4eb16212c5e12a86cc962b223c46085310cde02dc0f5830896271b443544b11855e01f2587c7590f592c3625b827900bd2c2e12783809613246c40f4b078aae03d44f74b05896e1e3a581c75506da166a580c24506f92bfe38e87ac95fb230457dc90f11f52be607c80f715e12bde18e869515eb2134579c8e911a12bc610e821f154f2a9c0034aef816e14ba576c1eb0d192bae056875695d30dec0d0859a95cf051c2cd4ae58f962312571c0f5063d2b8621a852c95bf086c18e4add8aae14bc56dcacd11312b6626186c495af11645294ad586f61d3c3d74ad38f8e20f41774ad18e961b12567c52d159b1f444464ab9800e07e455c4acb8bae017a564c3a70de12b1e36386cd050a12dc02f4ac58fca2b0e02587bd8f7a1f62560c7b7000d2afe33084950d952af60638abb800e2ae602587b7120e1f5a55bc31d156b23e4559c91b108d2ac63f18907110d1bc637986f100bd2abe24986210b312ab616b839706f52aae1e4879e955310d45294aa780d21eec48487e4954b1f940344aa38f022a863e48910953f23ac48d88f8953b107420d86c4953703742a34a99866227fa54bc32d1429) (q (ReplayFast.packedGroup 6 0x1c144d7804108b21a4c46587d110e622fc236866d084a1b442a485d313b51f2e2af89cb0ac626ac06687cb13be17fc68a866d117e34363e88d0c9a2b023c046806f00da1b3c39287408f97157c4e580cd13a6023c04684591a261f4445f866d0d9e1b443a089db0e0a1e3c34985d311a2271c3e585f7113e1552689c4590eb2226446585550d2617d4688c7050f59343e64d88be9a1b2264682c0f50aad2c5606689d3016e2c544d58d05138626fc282843517cd30f661e8b249a17246c41d4d05816e34144ed856301ba14ec4eb89b3191623ec3e388c10cda3426367878e9a0f1c143a04d058da2336c4e1856319ee275a66dc9bf0a0a339a58accdb162a0334681c66d117e1f4446589bf00a2013c33387031a03023c0468cff8e8233f63828bfe99ef30f43364cf395fa19b258ac667020a2c546798cf713ae01b4027804d12621e4c29d89c301d2038c00a82db014e09641bf89b7059a0ccc67dc50519f31d2454fca9f0ec933de02689310eb21e4c29d80e901c6005400b80a905b633aa679ccdb162a33cc67b879319e301440268cf099ef041458a8cdb19e601bc0358051009a24c43c9853b01c6005c05480a7093218ac2d04cf399e6271c67ac5cd0f2533ce047808b00de01ac2b88cf30a7618b432a4cf3816e270c2838ce7137d33c629d85ea99df12642d04cdb962a1b3c4e986d10f22276a58ac9d3162a1b444ed8ca119b533b6282852e99b7336c4eb8383016e03346764b1599b6275c1c180b7019a2c54676c9b306722cd417a4b15870619b446187c912222c52673cc7f086a2dca66dc383020a199c047808d009a24c466d8ce70d9e1d143c7876b0a7603a407182fb002a005c0548ceb8cca1d5a674c4990b3d339e066866d117e33963e888cb137e1164671c69719c3086c4d74cdf88b23376383869299b703344e989db0da2331c4888cd98f92230c3364cd78bfe1e72066c0cd1375332e3e888eb196133261628ca6819b20044eb80cd067e26bc0fb89b2819b26bc0fb89b30cce02340458051009e10241d68703019932de166831e819b26bc06687c7119a023c0468741195f1c14638c21b0d292a8655088c2900303343e38c388faf0f0c1e48405073a26da3dcc7070d291ede1938762844f0cc43b240cd93a62304476890d135e07dc4d987d7196e03341c182ff13760eb41cb89db136e1b44658866b0f12140c66540cd935e32dc0fb89b3019a26ac19e89ba819b31c44eb89af196e0c9c3b289030f9a200447c87d1108e1f5c29181f7136607bc47681eb12d624b466b8309058632bc287851101ea0c840038cc9044e1edc08887b902ae033266bcc7113ae26bc65b83270eca240c3e68801016e03d46644cd5886619aa669c50f15813326193810f008226fa65bc7d718e2275c4d781f7136607ac65b89ab06761d9447c89030fa21f34423880119920c0c18582c3016e03d41908227021d334607a810e99930e0c4d781f71366243458acca1162932de045808900d625bc06e8307023e0b6c0814b159992274a3ebc9af03ee26cc47688c103d6274c4e18505195e1f5c66983028faf274c44788ed135e07d40f781f7136623044e18cbb0a0a32bc0f5896b125a01fc0378051009a24c466889db196e26ac65985a319aa0c2458a80e3085e005c04880a9014e001c24c87b70f721f5c02585b10b3e271a659ccbb196614bc2178cb899ab274c46089af03ee26cc669ccd11942276a668c9c30da2333e63f89be996f047465b8308999b16e43c04ccb8b4610942a44cc993b6331e3688782998b086c34b4cc38a12142c55d4cbd85b20b6c00d4cbb8da610dc3354cb38cd614d429686d3197931c64d781f7136623b4460888f03d632cc6388cba997b142465c4cbb997632f44e14cc1822232fe423891b0ff532f64e9866b0d9e1b444ed878f0ba614ec4e383070a1a32ba65dc505195e14c405b830698e31dc4638866a996732cc4df4cb992d624b403f80bb01862aea659c669084a26bc0fb89b303de07d448688ed03d610d42198429138632cc65ac33f137532ce2af89cb0cce01bc0358051009e013465985030a1a32d44e387030ba61e4c2a483a305f6035c0a4859f18c2126431584210eb21d5a659c66700a2013c6598caf0e060c0c65bc3a3196226da65ac96b125a01fc288850d000e271c3db87b90fae012c65a89db0ba61e3a65ac5bf0f0132ce6578307060614ec1c1878f0f06276a658c2cd0e9132be1618748995b0c745a0884a995703d44d54c71811e023463844658ab2119408747bb92121eea562cac500d132a607a8558819b1fc40664ca781ea0c82652c2c5063d328e35786ab094611f2650c3ad1375327e3b28c9d91f2326e3e888cb17fd326606082ee974703145d14c9792d624b403f80ed01e22bc264ac8d1058a03d43e5884d0641324e1bc89b699231f5c0254c8f8bea1952646c5f50f45322e196876298f717d42fd8c7a99130ce43b14c87954623f2642c3d90809320e2828c81818a14ba63fc4350cd531f661e866a98f716644e34c7987860de2560c7b9158131de22c855498eb0ccc3b24c73870610244dd4c6f98de240a638c6cf0e8931be5ba852e98db2444635c7c911fa1d8a634c4350cd6319e5b8852c98cb1d5c20f8c550b161e3a631c237047a15f42bd812d026211ec23a8aba90fb241c43e43bb8836) (ReplayFast.packedGroup 6 0x365e00b814719dd36563aa8495157e0ddc2d04d93811602241a085631b0136462868d048f931f2431a4d85867e3612655c327068632ac18f4d898d9e1a226c2c08d011610226b9c3890f091e1e362875306f507762d18d8503ba1e1c4dd4ce58e8232de3af86cf190d1f1e3e3890d0f011f4663687808f93303445a478793b6023c046808b0f921f4420384090f560e0c3a086cf0f0e3394485484784362f6a3e8c08d01160c9c19f833d13ae26ac6c480f50f0a1d8c1c188f9080a1f441e183d9108e32dc4db47c993b6023c046808b009e01344d98d910f561ea41ec87430e8226dc1df86cf071210243c489111b121f244eb88c30ee235cc4d74d9193660b144ed808d0116101c202832707061e144858d890fa2275c4238343135e26ac6c7c0f51b1b086c1904d8b93a61c5c3a04d89864e31b26c3c8a511d615f43a48129058a0b344d98b8d136d07760ee806f00d6174c2ee862696131d241178b0911d536160ee806f00d618ac2e4862c9af7023c0468d7a9b07353c34c4ce399c6360c6904ce3923e1f244678ce29b070b14193808d01161e841e189bb080a0e0c4d7878503ee245c42282ec9b0303740934d7f811a022c203840907860e0c3d08d7d97721e126bdc7450e861b3c3828d798f0235de5dc879c9aeb16241bd4d73811e02343b987410d3a1b3c6b189ce9ae30f0c18e4d6f87861eba6b3c0b71acd35b642388cb063a1a541e187050f5d35ae06b83089ad30d1c06e834a9acf10942a34d659a7a1d5a6b1c1f70cd9304e60988469ac323e43e888cb18e1357e0fb866e9abb1afc1c04d5b91f21d7a6acc08f011a1d0a6abc6cf0cd535562968b291119354e06282f09717086c3a48695171623b26a8c91f109723fc4254d4f923e351647f88ce98df07dc1768b6716491ede062863b98de1d922b5c08d01160c9c59989ba83bb01bc03581dd0c7618aa0eec051009a07742f986190be1077631d87b703ba1d642b341dd8c761edc2fa856b0ace270c2d181dd1a89353608f85689a8b1dd42d1869d1a8907763a989c30ee215a459389bf03ba2b6c4e786f50d110776027893103ba081a6a3c8a10f9b22f4427456b8f9a1d5c035806f0c76189c2c489c30f6e1414046808b12de24c44dd8d470cba197c00d8d4d13ae15ac6a7840708120f641d689b713662a7e658832d153d353e08e8119016935364e1850500d625bc02689311a9a0d0c19f810101d202d26a6c08d0116101c20483c307b20eb44db89b3135e352e10d8329058e3526658831d11da243c4244d47938617d42d18d45939e350e56d89be9a8323e469fc2c5184134f600a80170cc934ee44d890f11d92b6e2828459086a155456d852c8c7718ec3db4cb59a0a26aa3dbc9c3196a275c3db85050bea168c69d89ab1a1b0ccc3b28d0d11f134ee0458089024a04841938d37816e34d63b18c2b19d92f4e3b1863517a623f265ac9c301121edc0458cb5024a26ac3bb85050bea168c037806b0e9e1d64315862d1a0a173444c89db0fa222344858ced1a4634c61c187849a5f0e5c1f54cb5938617d42d18cb51a6226aa607cc0f19d932d665a8c651365348665a89b298cb141456ec0c51a5d1ede07589c30a0a17d42d1808b011234844d98add13ae155c6328899016e03143e889ab11f21eda56ec9c30b4617d469089b301d6141469a89ab018a2b7269ac08b011201ac4b78103014a049c698c34313753486045808900d625bc6908d3113ae04041a081269a6303ac282808b011201ac4b7855711321f4447c81010f6f1edc0934d2b86761d92690c0eb016e31962828adc8f9b168c037806b12de014402685850be218b42f58d210c7634c46328d2b0f992dee60688f88f9b270c3a687551a6a0c9c04580890f9a26ac09080b71a5233b4604888f16f6275a3e6c9c30eaa34d4046808b0f9a10144dd47cd864e1d542fa806d009e0f0c69b88a10f9a213c07a831f1a3a0b3412c837f136d34e63e888991a6534de69989c29a6b14142fa808b011204944d58d231a5f349c6764d23816e031418289b298cb1614028804d0bd618ec2f8806b00de18b469089c70eaa1d443a689c30bea168c046808b0f1a34bc69189ab18ca32ce20389ba98cb1ebc382806f18ca34cc44c87d1111a32cc64189b29967226c3e388a70a0a25ac496807f00da013c1d182fd136e095c36589d318c6226c3e388ed11ae22643e888bf111a14b4212868d139e2c7435582d30daa32ca699c5051a0934c6035804d0166052a696c2c505dd348e4e1808b011201ac4b78d231a5234b260fcc1f1141348e045808900d625bc69685050116022405b8d229a5f023c04687ab0e81348e67682ff111a04943e880eb1a4534b60908d2b815e040a694c04d126202a40734d279a1a2232692c7d11a4722642ab4d21803200542c285209a3f1ddc1f6806d00d60e8c1f14d1d811e023438b86e50e81345622c89be8f9703344e987cb13be34544df866d180e337a681c5a30ca91f2e06689d30f96276c3688d029a2f186432a47cb819a347433686cf0f1e26fc59289c30f9614dc68b850d138d347645f87d1137e344c28185050a1a270c68b89c69a3714142964d198e0a1e7268bc7590ac626ac4df8b15019a199c4e9806b00a2013c02689311a2e1c0c2e985490f26111c20d841d002e167c3ab836d0291345e047808d0e82))) (q (q (ReplayFast.packedGroup 6 0x2cc6b24e15859a0f241ae4e138a2e174c3c98c611c2316641428167160a017a1f3c5f714350f961f3807707c9383e22c875f16f6156a6e8c911117216fc6e887849c1b0f4430987a096832d044674e0b85520962704c5e70bca017a703c5e10bc6017a702c05b00ba0eda701cb5b0d2d3806183830302e2038a58ccb191bff00b43454dfd897a1402476c8ed0e9137ee23186329bf3086c57b4bc9979211b25eac03d17a937de38f83df0f5d37d6014802d0a8d37ce5168a2b145e2b862838ae09be307dc21a8cfc9bdf1a743474b1d886a2c743358ae511e137a60fb8de91ac537b64cf807c9bd7166c2ce841f093134ee0b3859e996332c469d8d048fc7241c3f14de996ce0bb26f3c41b093137963498c070cd5378e014817117c137863a48d3b0aa93776014802d0a91238648388e09b5f273c44789d705ca174c4e185050b4635ee6598d43886a26fa44cc8991236356a689c2c705d933f62968b710cdd338e59c8554959f2bd418e488f959e0b9444785d313862eac4e785cd1396168c4ef85ff1a852b3e172888f0ba6270c5d589cf0a0a168c4df8435159e344a551c9110f11223e172888f0b92272c4ed81dd0b46338c4df8aa30ee21a744e787cb1832277c2ff8dae9547276c5518d7b13bd2a8e4ed808f011a2c3c3a286cf1546233c67e4ce385ca223c2e489cb03ba168c671869d1bba277c6efc7590ee537762d181dd05ca223c2e489cb19c61a744ed808f011a1d1436786e313a61c1c6edcc1d19ad338e4ed89cf137e11646718693119a233c48788ff121a247c66b89df161e1c5c4e98d7f8da21e02671c9cf0e0a2c3c4dd89df0bfe35fc4df845919c5223e4ed81dd011e022c02680510b46270c2f986570aca26ac44789be9bb30e0c3c4488f8a0a11646ec89cf011e023434e87450e861b3c371870513a6223c487889b1951223e447890d11ae23b4296852f0f121aac3a48431084e07541318cb89bb310d4296888f121e21d42368041135d375e48d88990ab132f6498896f1979224647f8890918723fc4614d7b8bfe35ea6d0c8a1117a248c3ce47ff91fe1ffa43dcda112411f363e6887a9bab07dc5964dd38d86168243bc8ff10ed37460ac86349b9f1c1c6384dcd861226ca428c86510a1372e21084989a3f1b0c1c04d0b81620522678c7050d8d23ae498896f197a1d5a172c1dd011e022c026805105ca23ac32b85ea96732bcc44f48cb9672232a475c8eb13ae33c42ee89cb138e168c68589df1b5a347c4dd4d0b8bee342a6c3cb610f3935b617087569a3f14342fb8b391b0d342e6e48adc91d733c447589cf05ca07746e589df0eb21ec43bb87730f5a0c9c39389af0f220e0c68f89b303ee0b1410d82ed1a1635b26e5ccf10bba272c4e385fb1b921e7448f88ff119e33926e4c08f011a1c143a086e51b8f1c1c4e947d7811a022c3eb4dc59a9e1e72678c2e503ba023c045804d00a233c26e0c7050f3d36f616b8bfc91d7077404782e50116013402888eb19e3195c2f74c738a1a31da475c8eb011e02346394ce599c21a52659c75f185614b2650c2db0ead2eae37a8b6b811e023434e8744966717ec56ecc370f3923ae37a808f011a1d1434e89d7137e26bc47589b3066e3702475c6f519421e4244ac89516d60bba400cd47063d0b9617289d700a201345d5855f0be215944d589c3138e14342d1880113be182456e89b311a226ea400cbab05ca275c2b289ab00a201342af85f1138607742d187590f620f0c4dd88d113660cac40048d1811a022c19f8b32918b0e8c5b248c1802a0064290480181ea03141628ced063e2acc44642e5938e013402885a3196618244ef8ce50be2270c46882e48ad70c7c57c831c85cb023c0468d1d0e821b3c37a89cf100219b445f88c1118a246c48788e911d623ec4498b1d0eca33b4172856a91a3270c286808b011236f44df8dc3064e33f446688d108b2243c474888f113e33b467885589b8726fc6e0c7651b7f240447488d119f91f9e3f380689b7b1d742b64ce59756168c2ee89db137e023c0468db719c936ee643875e9b7311642ac4db78e0a2d7622c8b5d0ebd36d65ca875e9b67247c6d8c8ff113a34126d7cd7f137536b6196856b8ad626ca678c0b701d6047a659ccb3065a26cc2b58bab009a01442f88561066626aa659c9c70a1a1d9447c891b113234542aa4bab938e022c044804d00a2272c2f585ef19e22eac659811f0ac60c9c4df89d70ecf14342fb87671b5723e46d4c91b113231da659c9cb03ba32cc4eb89bf0a1a17dc6d489df011e023422c8555113e228447488bd11a2248c6d587410dca337c4e94dab9a32277a6d4c9bf0eb21eb46d3c7051b4b11646d1c555113e368647488d10d25367e47c891b1132367628685f71a0932ce3ae856e975703ac5d589df196617ec4b5807f0b460414286855711362264450890f123622f445388b5124615f431a863317ae1e740a7817b179e0a6c6ccc0690fd2239440881aa996701ac4b7810098e71bd43a04bab8b462eac4db85f70a1a03ac4b5808d011601fc035896f125a040416681190aae226c4878855114e34744e98c63196631cc1ad4cb3811a022c1e18cb2975703ac0ee808d011601ac4b78d990f621d3c3ac89d70202040c28685f7023202ac2ab84071756226454b8b389b372e1418f48bb917a22ea6ccc3d91375) (ReplayFast.packedGroup 6 0x8ca760ca810b5229da75fc19503893af65f6805f08861a3275dc2a9055a07a275cca371d362a4a75bc2551cc61b1a75ace630d893ace03d84e51d631b3448782569d5f13a427284229d5b067c0804eab94f616a45384ea99d3628a2751cea31d4f2a3c3688a889d4b066c0a44ea38cd62a22750c06f00d618aa74fcb15139d3a76368866a9bff00ac6ff4e9b87921e8274cccc514213a5e03b862a9d2b00ac01483068c53198c16c87568c4b18a403c86249d2701d4038862a9d23146433087569d1f067c0814e8d85b21d5c0ef83029d170c1418582d90411011e04480469d13002400582e0934f29e42d48a6e934703d44f6499f933617bc2a0499b8a8e05cc2a0499785b6146c3ab497383ba17444b9499384e61b1a4c7c8a50b5223ca4b7c01505b625ba4c5c05b0291261e01580290615260e10d88ed0d2e25fe2a8832092f71a34484c1db121125de0fb8b2e92e7161c2ea890f00bd25be06b896d860e0c14140820892cb05f43f1492b8a2e12542468587124f111c2a0491b892a108a487c6c504f21b32484c275040d241e54e865b0886125c36248ff83ea19b200dc94d003523de4a288f691eb259447a48f392aa23ca478c96111e123be4b488ee91d3257447448e59292239246ec93d11b922f649a88bc9163256445848ab927222aa453c941114d22964a888a480fb24c403e48a192622282441c92f110500e60138038805f24a40174863803a218a023c027008d010e0408042808b020402240438062010a022c031008901f6495807c8027004c03e4011802201f2007c00f00f9006e4c5801a91ef260c00d48f59346006a479c993003523c64cf801a91df269c00d48e99336006a472c987003523764bd801a917b25cc00d48b1932e006a455c9770035229e4bf801a914b263c00d48a192de006a441c96d003501ce039801a80e301c400d403d807a006a01cc039003500be017801a90c7249c00d407580ea006a01dc03b0035012e431804a800f218c00347f990c61fe2034c8b100d121fe45888828fbb23943ee47c391ca1f0a3e0c8e50f811efe47b87be903b23dc40e47f591ee1fd23eac8f70fa921a648488dc90cf242443f482d921220b23f9c9090fe520ae483882a902b23fc40a4417921e105a3f5c90f0fd5219648788a690ab243c42a47e192361f8242cc91b11491fa643287e8906b219442c480390ca200a3f7c8bd0fdd028e45e80a2906722f44554819917a2282138c8e904e1075e47481d68e9323d43a4481791e61d2240ac8ef0e91204e4788748882f219c20b47ef90d2105a14ec835053909c6419827083af205c0eb47eb902a075a3f4c81903ad1f8640981d681471fbc05140698fd601a23eec7e900d1012e3f0804a8fb71f6c02547c38fba012a003c7c3000d1f063e080068f7f1efc0034b178cc62c5a58fc02d163d2be60198af895e300d45784e878ec629f25e2c08b178902ce05880b28f6f0ce43db4d978a3e365a734c65b1cd12df61968b7c856f021415b41ab810606aa0d6c0830359032e01080ca83fb008c0fe41fb804607ea21dc025087510e601284388087007c02144f9810e13e227bc08709ed011600f8044819300840644dfd867e1fb2628c08f1bf9313e0168c5088bf00b4627403f807e117a230c03f08c111260168448808f00e40234501811e1402070c02901c1039601480e481c700a407140e78052039a160c08d0581070e04581c28393022c0e441c581160712588c03f162103f601d80fc820300ec08040ff807603fa111c03d0445040e01d8102888b00b422240e9805203a2106c02b0419071e04581c6844300f4110444b805a112a223c02d088d1136016844c841300ac104420b8056082a103c02b040d387e0458e1e83c700a40f14de78966379a1ddc02d07753a160ba85f31d0701741e04e818926166273fc6550c9e07042b648ed921e23b273ec6e50f2139ee1ce8bc5081139e624986c49cef0f0c5eb4e758e7a138c3a24e73969e2f5a738c32b15c5236e47488da9cdf24343b14e6d879e1e7a47ec8fd0ec520fe47f883e91af243c46b4e5582c6100a3f2c7590f5d1f6672c870d00d21f9448487d91caa1b6436b804a9cd709141584e698dda1b142598686921b243447d4e6783360dea732c4ff0ca923f647e88ff123e335a5e2c791178a1e4a731c6e70dd2017a730c24d06f1397e0af87848fc71f8c0344e5d84f2096272dc26d05d939662df8e5787221e1272ac7830f020e441c785bd0095394e14d8299063939461e88e4f8c0a1e82726c0c107220bba725c3cf158939260af82ee9c8f1d1c19047df809622c43ef4e458c1214342aa4e438eaa0dea720c5a914bd233e48f845911fe233a71fc64d0e8938f639e84bd0e85233e46786929c771d643ba4e39858a03d419583211a8e156a71bcb93113538d60df84048f771eec00347bd80961ef441c4bf797ee0de2437c8f710dd38ce146828b063921b6444890910d938c61ce8790913b23fc44e855683c7029c0b280e683c3078c0f083789c5f1d4c32d865f1c5b09641bc4e2b8b521e02486c90f121a1e0a714c27506f1389e10e86949c4b1c1c3ce4ab1956201a2711c25506f138861cb84029c3f063c0b181c49c3b06e40a281a29c370e0c3c14e198a1a297a70bc91f0f3935961c0837902ce2b1a2a9c55306412fb637c8bec8167)) (q (ReplayFast.packedGroup 6 0x7dc1638e9b123e20fc42588150a1e14441e48329063a0c7c68982f1042603d41c380cb0f821fda14ec7bd056d08462868d4b053a0f0c1088a25152a0b1c24f4211878614341088f17144d08461e1850d0eba0b1c610881711da204c6f088bf116a2064419891d006e3bec2ab87a1107a25a44ef8a1103ee3c0478c85a31c1215ec31a857d18c6097c23c841308ea05f4096813115861f6c3df8aa50422075a78cc78f0d9e358a14ec50d053a289c1e48f1797ae3c4e48f82cd10293c460988aba853b0a7450789af12722e644ff429d858e14347898f11053a2a5424fca9f17ad0a76163850d0eba308440b88ed102a378445a88191066212448e8857006e3bec31986350aae15f42bd87a10996127c0d2817d149a20f4096813108263c04631835b07060e14201840519220c9c15987e31582394c108829c9e230b1c28685231842205c45a883b10323bec78885569e2b158c77c4f13858e14342918c21102e22d441d881910663bec2ab8f1103ee14342be83510652344a788c75d107a07dc163850d0b56169c1948d0501ee344c17880cb070a3c2e3fa87da9023062477d803707961e7426c87dd0fc61fdc4088f110afa18d40968f0a9e230b1c2d585a719220e141798d1301260cd40654f0b86a206ac19a8d129e0325a44ef8a8f0992293277dc087010618da777c6e50f1d352e5408efb1439132678785e70bca1bc45bb87908473132411c8a331a96284a775c8651e2615f26f9c2c511d9352e1628a2d145e141c51885a5184222346f9423984723b946a58ee794f217dc5374d4b9dce0b1c1e185051dd617dc4a7898d138a28146a58a749dd70b1c1e1899114fe254c4e48a071a973bdc0fb8849184222fc446883b1e2214b42178f1484e3271c009800f0022229211cc23904e2298c5428a09143e2cf619b82c719f509c61388a0314be28647788a6684e314141388d4b1446286c3af88fb11f2240c5b48c0d1176155459e85569a9714146a58a051dd629ca6a5c2c70a0a352c5068c21191723e46454d4b8a0a3bac7804271940e29f47758a1c847309c45318a0914f2287c53782c70a0a23b411c486b8876001c43842398a0a0b1c2d289cd132a255c44d88b70aaa155c3198635099605f4610881710262234419852f0a5a15ec05f840d08c6129421d886b10fa1f8c560847f042e07b411c81d684e30f0c1388a0314be28642868d4a91030ca456f427187861414138894f131a27145028a1b14ea07dc1638c210e9222fc446883b1e2214b421783291dde084c1abc851063909c62828f171e1627ec13882b5859a23b2138c9b112f224ec2d28505113622dc2aa85570c6618d4265817d1e3222344498b7510b215f42bd812d0262104c24f881705a60d4c1ab87bb0f7e2a9444087db08fe0ad40fa82709e3314b421a8a169e171694282875d058e3c0440b8b750a0a3c2a78bc5050786264453f89531392281c50e81f7058e3bdc424889b0aaa205c409874916ea20cc57288451e2215ec2098f1586520c741098eee9e23168c3c787930d9e0e0c338852b05e52cf64328b3d0b4a14bc2bd852d0c6618d40ab80930826128404380371e223bdc4fd4ef986861dda264c4c91df23bfe3ac87b09df33b5477c8a31145a28ec5198a2f0b4a3bfc5b48df29dbf3b7c0994f138aae060c476813305921efc4044eff945a28c451785070b4a26d44be889b116e24742aa85570c6618d43d0879d099605f414d87dd10163bfc2be88a9112237ca77fc17d0136053c09942718daa09c277cced51dfe289c50c89fb143a287c49d89791362286c2d285071df22da4432852d0afa15ec21b842f025a04c478885551032248c3d0835511d93c465e384d111da0b4c3df88810fb611fc36a88fe9dff0b1c76a8eff14d63c3452f4f0f8f1e1e4c1d886f09dff0b1c76a8eff151229bc786c50d1e113c1e5af8e9a9dff3b5477f85071e0e281c50885a51df22da4785c52d086a2802784ca9f1d353c1e2838ed50eba3c0477d8a809ddf0b1c1788d13018e02fc1c183850f7e1e4c3ed85a31ddd3c0628385a51e02226c45b85570c6618d441e817d0652021c0fb8507058e205440b874911522dd4422857d0af633b4689812d093e03141c28f0583563c0e3e188109e03141c77b4eff9daa29dc77ec5051df73bdc77cc91d1d353bde16388ec9deb16dc777c4370a59132626487b30e0a3bbc5338a0d14e628dc5118507058e2e2a777c4c90f661c1477789fd14260cdc779cd610ec53bbe7778a0314be2864778c3370a1a0b1c67c4eef9dda27ec3af88fb120223e45798ab31dae260e16689829ddb0b1c7744eeb858e0cdc67c4ee99d7230e2773c3e714393b9653085f714bd3ae628288ec89933b542648a6714e628dc5118507058e3ae454fc815123d132654f8ed51dca28c4516897d136a284c51785a50a0e1d7c59988fb11f2240c5b48865181a2d7c45d8ced0afa15ec2ab87a10c66031c05f84c89dcb2a7c76a8edc953f2a4c51d8a77144e143454f4ee391da23ea770c80d035513260c1813309920a6c76fc80715493b7674d8edb923e2eec76cc7631daf0cc419689fa9dab3b542ff860914d93b5654085f714ed3b4e166831c9da3091c3644ecf94fa16a45394ecd84aa3592765c0df07560c12764c0f50ab53b1e199833113c13b163a6853f0836167a761c33b0082) (ReplayFast.packedGroup 6 0x7ac31581e900ee088a7d7c01111e13eb62b88c1500cb3d5c16383891ae61e0c2de8b4d0bfe1e8448f891d12461ffc41f885511762d2c177835d012a3bec56180650fb53d5e16383891ead01967cd88890fea01940c1817b019618dc088804109ed3d5e72c8911121620fc4298f569f5739645ef8e4c969b0b1c5a64fa99e16032a794c5bd1e513e9e55087828127024c288855699a32b0c6688aa49f4b203c55281ab09e618da668c6031e362f3c2de8f050c6d007e010801f19a13e8e24685009f43344c59e8f9f83da2aea7cec4410a813e6e1638b3d05de1f0c04a880b02693e461088f911f2b3e545404f9982fe18d27cac5b91ae624441638f5e9f230b1c10883c91f2a3e442828613153e1e827c8ca070ae23e6419489c912a60b1c1c487131f221e7a7ccca070ae226444a989c906520b1c1c48f97176a3e4648f891d107e2e4c42a8f5d167a35cc1ae85c11f2220146484f97858e0e243ee87e310163e5c6b987830b82170c6488b4d967a09945a6883a9f2f0b1c488890b107e214c7c8835c9f2b16e47c9cd73182b30544854f91858e3d7417780bf02693dd628580bf0a5d3d365798812975b18445d64c0b8c22302c5f94f1b8c063dd2215c7e308562a92108c2111e363d327c7c7930f221c045654f4d944a3d3450a442b992210ac3dd4f4d936624f46264f1b84223c6c53f8f4d14853e3632d8f8b8e0e29ea7a6c9cb12aa313278dcf1b1e993e1e284850b0f753db6212868a9e373c6c1084c479eda1bc46234f1b9e363e1a7c4cc21117e19b27c3ca4d1f0b277c4b48c4c9f073df45244f81886a14c27bfc081010a08ca7bec9d712c231327bdc1290b353de6147829904593dde3b188fb16d218ec29a8f41086e3242215c509085614b27bacbcf0c653d6e2818c209e373c6c7ad4f73886a19ca7b8c69d14893c6e2ff8f1a9edf10d429a4f6d8bb231227b5c183063d3da637a89589ecf1a743ba4f658cc6092c3634f5b9eb627fa7b1c5050aad3d8607a89e09ebf141440a4f5d858e0e1c06382ee9eb724e44d78c4c9eb30654202403d8026003c01e4f5785de05441ae4f558cb61bbc3464f53808211c279ec1f71ac61c4c79e4f5183ee2cd46894f4f83ee19ca7a6ca950bfe3c6c5074f4b852a2ec2708c7930f1e38442cd4e138de21e4269dc5d30f261e3c14285171bba384c69d86eb0dfe017c0b381710b3e15247a4c4e51bcd34ee2e987930f1e0a1428b8ddd1c2634ec0b8805f160a167c0538ea49a770a1428b85d31bba1524260844700be106c69d4f47943a286c2fd8e9a9e8b0cdc59ec2c716793d0e294866e990307b40f98cc296df03145b78c809e8314242858ac09e7f14543df4f3d8cde2a942568ac28dc31b8402588de9e7707dc6b3cbc7179619bc6b382f09e7302dc2a34f378e0e2aaa79ac51311d93cce10c8f31842a2a9a797c7071b0f361c3b04f2d8e021e42795c5a71e5313d43194f27834a101277ec68b0d0e0a0c1034d4b98b6140259ec38503e60bb2408c5150a2604bc553422790fa3242108ced5042220441138a69144a3bf454a44638a0a2a7a113c463044e0d565498a1114d62cf4513422788c63b541aa89fb14463a6c48f8bbb044d0d5676a84631a960d545024f238a1a2a7a231ced508c629ac5138505058e3c7e6f0845914b93c761a18a4c8ff3215c4548c6306b5118e3338ed50d3a3c7478f8a211432287450d85050b4a3a6c48f891d124622445fa8865117614bc29685550aae15ec2be86330c6a024c2068475025a118c083843b01921fe44384f1f9e3a3b5478f8f229e4b0f247694f23858e297c5388f218a0a3c0278fc2c71e3a3b542868f011e36282a78ec65b0dd61e3c3c88687097e05d42f54edd818a1694297481184223b5476e8811144a283c54a8f1b9d360f24194821b1e35204676a881114ee1a74526850d196227e4783c56312a1204676a88111e0e286a78dcd511da53c1e2868a15136624f42648a21059a3c02408ced5058e2044536850d1e0e290a78cc69d0d113c1e4e5895509923c0453d49c787922b7a4a8c3430ef5204676a88111482271c4a884c914e23a6c48f8d451e0d3c5e1e4831e9e0f2814783821b17793c1e22c8a5090230b1c286881113fe24e44d784c914163c063838ef191da24743ce48118a1a0b1c3ae85231bc223b46108817113622dc48e883b1066155c3d0879d107a20440f587070dea1a7434484590cb6295a76ecedd14ea28945488ef1141d3b7676e8a15127a26cc5cc4edd9dba277c4b48b9914993b7676a8f011dba2832780ced51d36247c5dd87bd1492275c4b08b98893f1464220842286ab29cc19b82398ec63c1c47c42119daa084450f8a891a9629ba108c625069a08e42918ed504220d5453a8a7f144a2a444b18a0f152a14343de81f7093d0d5676a8f01144e287449d89791362288c50d850d0ebe2ccc47d88f910ca23b46068b5f05a60b542aa85570f4213640c483cb06aa1f9c2c184130f7d3c0676a82c71e0229dc4a7898d138a254450289c714e607dc19b87bd148223ec47c84c9178e2f2c5af8a710cda0bb43d0879d0e1a1b4c36a83871e1b0f341e58ac49e030b1c2868c2111f2352c54987bd1421352e1638f0c8f7b0cdc3b1449f91f623e44818bcb10ca30345af88bb0aaa155c40887a084233b54291821114ee253c4c68a051436)))) (q (q (q (ReplayFast.packedGroup 6 0x382808c2bf0e81322615b822c95f703146448afb05dd403e0e7826104814036282900b983e155a5c0cb81121536260f58d8890af215c48f835b0d4a1e7a48bc90b10b215ea41ac835122d40260e08652a00f141450150058a2e17242a24f81818a3e02801ca9f0f3d40062f187929fff176c2234ffd8abe1dda7f9cf0f0bc63fca7fdcae510253fe60fb822e973b1bfc5ce4f7f9efe07dc4e64ff5886211a27f8cff51fe13fde014802d129a17742a54ff58116023c0ee86589fe73c3c70983af1c0d3fc6045808f0cad3fbe01b80330ab13fb6119822f05160ada7f5c04b11153fa60dc84049fcf2f3c26b846e9fcb16fc7f1c38d0f093f8645c8dd11e523242147c28f053208c27efc38b0f053f7610d8ed29fb7085434a4fd988363f5e25984469fab32642a44fd38a0e14b27e8c4511f8d3f3e14682309f9b11143464bdf97be35ca7e5cbdf05dd3f2628b8ed490f71c4422b887b17e53f1e28785549f8b14344764fc381d63d8a7e0c5050aa93efe42c88b4967b0cd40338b3d15853eae752859e9f3732646304e499c9216627cbc6e30d0d31ae2dc8c6a9f2b1a347c8c9090d953d2e2d58f4a9ed7198c3ab4f4b825a15f27a3c04108d93c0e0cd80b49c93066c2cf4c9982ca029c0704ab582ca15223f7c21b0ec22ad476940ed858e03b223bc2c705de0d741ad80bf030e3d2a108c6eb0f2903b61c38e4880cf0b1c1c38c9880cb08440328a2713f628740338a1b0b523d1c48f891d1246212c45d8f0280cf01941088a27136225e449d8a1d13f615c43f7891f123a248c4258d451726215446b88bb1e0616f42df85ff059a0f247ab8ac3192220144158067065e0c7c76980f101da026c109821706ba0d8c5608aa50efe090438684770d51019e16683c900ce3d5e1c5878304ca0d6a033c3c9059a086c19280f90b7a24ec4d885bf192220ac4028ac31112203c1e482cd12f2086c19287b9013606ac1b186371ed6019c7ab84f69ed72a9412087111c4d3d5e22c87130d253c8e1e683cb15493c0e5c987850f020e2c1c685ff1e060f241668f17865e2b8a781c9b112760b341e4821b064a03e431a8633035612a47814ee18dba23fa720c2cd1e2d1fbe03287ef144d30563d083cb079a1e143c086331e360e2c2548ac4956f086c55b87608fdf30bc50e4631896214020c1c9b3001e004c00888dc80cb08440c1806514220ca47ca8a6b1d8235cc4888bbb17ea212c41f8a77058e0e2417780b70ec62a4c76a87ef1b2227e2032c183042218c41948064969b16e47204065830608440328631940e28142b9c3c9082901960c18065079229b41638ed51e461e82235c8fb11f221545af835d0ae61e82032c18304220f242358c15082a148c03244f59df63c6c31a87e302ae3b82235c2c707120f2420a894f131a271452f85b91ae6242c4298b5f06b61e7c3d08bb5052a18147cb44158b5217ec6b98bb90f41060e5a68a1106523e445a68a6b0a2e28444ee8967150215c41638211071210547ab846b107621145598853122e0d741ad8d730f0609942de87c310160c7c04dc183013604d2235ca6b0c622a4c7ab89dd12ce0b1c1c482ef08d62444485884b10ee214c1ae8fab09ea3dac7cd4fab812a032c3f88805063e060c09a446b87120b1c17780b71eae27744d289671ae6168c2de85450a92158c21289f914ba02e40208fa10a1e114423582c706ba3e6c0c38de08c632cd43188c6b98da35ca318c389058e0bbc59e8f5713ba259c2de8c6b0fb6215c3fa835d0ec629747cd80951206060c0bd80cb177e010408844159f222d34535851714222a041638211071210545498631122220fc425887705de02dc3f789f909ea3eac163883f05de27e405c8a1113ba26944b38fa10a1e205227aca5d008213d47dec45908dd1fbe5088563008e29341a1812301d63632318ca6b1422145c20a8a930ae20e246b98e590f0616f436786311082210c43c8af3177e1fbc36c86dd151e2a2432d869d0d1224243638a5d0e0a3eee22c8fb984361a623f7c5a314d627744d2896715861fbc4fc8a5d00823b141e28aa51f6f13cc22a846e9d8b06240bf81108fdf27744d285630a82109452e83c7078a2a9422a84f308d118c62d189dd134a259c1638d13167a0bbc0f687df016e20c42a285490ac610944fc8a5d017201047d0850f08a21fbc762836108d7215c43b8bf508d618c42aa4ec5830a3e6a3f7c29304821a9c3f78816882b31b46b98e590b4616f459a838914d60b1c4ee89a512ce2cf417787db016e1fd42a484250ec6297447d890110f22ec40658fa1008211b420a88ec976302644764b4d9f2215c41088ec5140e0f2419489c912a626441638389169a2444485883f10a62d7c177835d0f3e1e845da8151012a1c4c0c38bb0969b0b1c1c48d730f0612bc5a68fb302aa057c1ae82ef107e215a7d9c5c50f8622b27d6cb3505dd3b167c88571058e08441c483c91f5a280c7d983270bfe1e8448f891d107e2eec5c988551ae60d741ad85a3025208d43af8a0d1d8a3ec619589e09d8b145c2b187770a8a15043a5874f1d8a02dc0688c610b3e22ac7d882f29f6b00444554fb3926e26b416383891eae17fc3d0891f123a20fc5c988551a260bbc6b9835d06b609840e780950b7a1f6c3ef87c3103a20c440581fb026a331c03182409f5b0ca47d64fb189ca) (ReplayFast.packedGroup 6 0xbdc47882c30052009c3118195114a047c28688bd1a0a03d41998800a0df0b5c4a0800d001600243a78029004e0f0c1e489690f5e1ec438f871d0bea01f43118195033e229408f850d196222f2590c21b1da621244268bc7104a21e4579866b046211c434a86cf056613c468342f785860034005800905ee2c8484e894d0a0a41bc46e907f117a03148408959129210d42988897108a4284178507fa10a41fa637c69d18de256283fc2f70aca1d3c3bb506fa0de0bdc0148027213624d42b2907f0682408a84ec7550abe37d284dd09d05ee1d3c16187770abe25344a4850508b2424640b881919512c86004800b001a41bc17b874f00aa014c1938b21127a0b5c4c383bd179a159445e832f12712c8619382f70e9e0cac5908934a0df41bc006800b0012239417b85dd129a42044ac85a3212217d456d50918b460bdc2ee894d0012003400585cd114a42044ac874f0a0a10d4296888d1652116456d86930c121c143d68968a11b308c6414ce9824e048c0c881c685ef2554004800b001a423447a8ce90b460bdc4a690910ea6426c84f42f785ee25a44aa80090016003484688f5212233a42d185d3114a25242868c7711362fd4432891f0af611cc3a9800d001600243ce87050e0e23a437286c4a14307dc455509d867e251284dc00d00ae00ac3338f691f9942161a1894485ef2554004800b001a424467485a30ea6014c0148027210a0bdc16b88dd1d1e426c84e894d18ca24d41a1906b02421dc46ff909f92922b6c4ac509da1360c9c67480090016003484688f512aa42443a782c30eaa174c6fa8563114a252445e850d01ea34144518851063e0f0c6d387aea1370bdc67480090016003484688f5210a3a3c16b88dd12aa42443a782c30eee426c2e98563114a252445e850d08b231dc19580f51146214418f83c30f5e1c146d1509b8016002400682d711ba168c3a780530052009c02b894d0bd6319431086230b1224d403e811f07be071c3d7839d05520df283dc21b11550bde00680090016423447a8e8905ee41ec4a2509980f60f8a842c95521220b0c006800b00124214452850d212f252484ac4591bc1424e38e807ca123003400580090bea17fc2fb8969210a2292846cce912aa014c02b877d0bde42342fa85ff210a25a2847c3d90f614236674805300ae1df43aa85f31bea0034004800b0ac622f44a484591d92227c57986972117086c49c508991a6206476450878d2e03cc79950858e9e1d540068057161e30643d8871f0e3a126403e908383321682840c753005a00ac8404ce999d22512840c69d0d1531be006800b001222ac6378948a0ff015402982d706820ef44c35079886e41de2178aba99d31d546ee894d0012002c006906f11ea255483c838319d224f416b8941129241f4488890b20ee2d7c6178968a0fb16e43c250778a0a1d3c006800b00122fd46a288ab08b231dc10d85f51a221a627e1cc21121533a64aa87551bba2534004800b001a41bc47a9079070616e43a782e305c20db41b28fc312d21ec467485f50686319445e4fc38b7217fc3c28c65122224d45fa8fc320ed33a63aa8ddd129a1d3c0148027001a015c00487b10f5e17d474784ed18ca24d408f81b500fa189c3918ce8a0f316e43a78029004e0034005800920f62374170907912d20f643d887af0bea3a3c2768c65126a0d0c08f8401036a0a9403e507b867e261a83cc5ff0b72002c00482e305c2319449a834320ee040c0c883d7080541de2ff85b90a0a24bc4948029004e00741a1811f034a252431a88b9116e22d44488bf517262d7c29685550f0a1e0472c8bd71ca210c422a826f1c9541c68388792a0eb069431a507389ca167a837c79320e2251217bce8905ee41ba838c00b00120eb41ce82e0a0df3a244c383ad128941b6498800d0016002407a831f109e20646828f630a1a006c69d88a4a0d706540e346ef83f219b2376c6ef0dda017a834c0dd0609419e02d80590e0541961c18308a0c71564830cb390d2d417e22c80410d2e2fe65fc846ea0bb116c22e8aa6a0b70ecc1da805e98371e443c7868902ea306a82cc8ed119a1a5a82bcd3b0ba61e4c3c783a5074e130402f50558ab23e6e476889a9dbb141c76e47cd94ba1f345264f1da00a17247cd47cd88b23c7421282c5064e0d0c4fc8a1101ea086c02083210f9a11b2829c9110f05414628280c5112a14c2827ca770a1a2052826c5fd1d9140fe47688489e3b3c7481f504b81ea27e2824c8cd0d29411e0b4837ea0870c7c569cad3109140fe3a6876f13f240fc07a82c5064e410c41d8ab30642086c50850458e9e0dec1c082770781410e162876d0e960c9c17881eb0d162a240fb8a10a0830dec13b8380a07f02dc062854714d540f614881d1047d40ee5d9837f054e3972495c517200a172464c859b1256167a81cc19503853fee7fd866aa06f272c008800f11e52ae60f88ab8a06b0e3c36e8782a0670b244765031806e2b0c8164b6d85de2db4297502f867a1fb2816c4d7031a2a92815c31f052e0c82228c50f08a21562814c0b905960bba5d2c5450a8e05d45d250278d021a0c2624eb18ea63ac2812c011002600ea811c1c1024d18363068bf29ea30cdc7a85021805200b42a5501f884a150280ec087010211c44de501b89fe196280cc6f50f1d405e15f8404a02b141c2be5013814a)) (q (ReplayFast.packedGroup 6 0x188430e906d126a3c5485885eb07de1e4a4aec00b0012003485788dd005a00a43b288fb12ba37ca853c8a50a1a31dc472508ba10200340058009214e237416287b307862c3c4788e950eca23e4559908b0639430e1a18b22a16f1d343d64f998c023e6285ac0f90aad31ae4aa800d001600246358d730036168c4c785171bb9429e10b802900560c1c18483ed0f65420684090a7216a24f4006800b001242dc47890c1842e00a4006800b001200ac74a830706120cf41cb88ab117a25043b1821b01ea0b3447c8ab3064142fe3e1885d072542d684090a7216942f63118598a16b42dc382800d00160024478832d0eca240457990b4a17704142b750b98c3e1ec285bc3dd001a002c00487590f6217d40cf8195216222f4682889f15e61c1485ac69308b22522858c029004e0d0c08f50a9842e00a401590a8a14f1c1484081792162429c859c3dd0f6142c6497800d00160074004875911e23a54288850f0ec6240457986930d2a117457850a7801a002c0048623214d42be10b802900560eb41844e95842e0c9c1968e94a15b085c19383291d2b3a5449e50ab95ea3b4a854c33f060d429e28688a4a14b0e5c1bc4e4f879a393a851c00d001600242d185cd114a141c29744a7894a129c68d509f82c20574676509b86d6095a837c74f07b23e1e30c87b09eef0e247374e89954a0f3c729879e9beb24bc494801d0f360a6c6e88df50c69366e12986c6988b003400580090b4616e46ee801a92bb143428288a50036174c2a445298bea3aa210bc21712890bde1618cf8842f085c193800d0016002417b88f10e9e0b0c294896912ba1c7c38e807d07ba1ec431188a5130f143467c495d8e9e003400580090f5e0f0c744833d1b3622f2294c217001a002c00487550ea600b401589871bba253462288f512ba1a3449c8959001a002c00482f711e20c9c3b188f905863084006800b00120bdc478876311f22acc47d8bcb17262da45e382c3125e24a400e906f0f021e1436e86db1f0e19a429482f1127a0b5c4a0838d07923ddc1098ed29f0f24bc494801d0a6a19bc0ae8f86a0df24bc494801d0b82170c292866b0cde1b747c3c1ef19852576006800b00120bdc47883270ec623e45af890115e623ec161892f1252007483789590dc6257445587b90e0e1a4c10c821511da1e7c3ce8f87205941be006800b00120bdc47888f5064e1b3c3b188fb17261e0447c8ab317962f1c45582c320de24f416b894120e30f247ee506f9e9e07dc29582f0988b41c44c3c217064e311447c8987129a0c9c62288f9058633c62828c20988b0034005800905ee1d8c4784987801a002c00482c3130e23d42e988a50a1a30824c3cb5f0b460034005800905ee23c410b83270ea600b4015876311f6240c5dd8b9311761e043c286cf04de1a344ac86d10db623a46228cf1130e1e72678c85916be168c3a9892f12520074382879b05361b142398cf112aa18d478d8dd11beb05fc5624cf18b46003400580090b922294286857a988b003400580090f42261e4c385c90c1222924c3c5ff12a9085e006800b00120bdc47887550ea624bc0168029003a00ac4c388dd188a006c6fa85490b46426c4b488f720de23d43af88fb120223e44818b93104a2d7c45d87810f0a35cc367826f07060e44453868d12b21b4436d832d11d22b0c10b83c306e233c43cf42178b4624bc494800d00160024200840305661924455895503ee3c6c728822d042e2a92837c00b001a00244c38c450036426c4b488f705ee23c401680290eaa15242d1906f0bba25543af88f912062d7c45d87a10c6a0f0c0d28403073a01944a0509b930e426c7448944a13700a4004800d00160bdc478898711ba1d3c16180270f5e1ec438f871d00fa0654311819f114a047c28688bd18420ce459b4e8987b23a2259acb3505d937fe19b8cf2988b0034005800905ee23c44c388dd065a002c004800d130e237484d88fb17962e4c1618753005a00ac4558c4507060bb40fb89590d1a1b3c37a878311e931160058009001a261c46e8945213623ec6ff88ab213e240c5df8409034a428c45e80c5188a2392851c94500160024006898711ba0bdc84d88fb1bfe22ac84f840108120f0c47c8ab30a460b0c014802703820c7c07590a18ace048a84fcbcb178e0b0c3a9802d00561cd4346895903ee42761788f439e8623b26ffc00b001200344c388dd128a426c47c8ab31202209447d8bcb05861d4c6ff8959115607dc1768383213a0acc845822ca13b0034005800911560b0c20083c315bd426e006800b00120bdc3af88f099e707dc6798760a12706840cd837ca10b187457f507f824606440814987930e2512837c755005a00a4006800b001215242e985dd114a17ec4aa4987a0de41fc4b49085001a002c00482f711e2261c1c182d712820eb447a8c39001a002c0048755172621543c28e150b4604a46ee859b129a16bc452508585ae2504006800b0012261c1c182c30eaa24bc00e85f5128a0eb447a8e9b123e24745fa8b9310aa3d5c3c287831c2a168c0aa84af1bba32444a688050b5e026c7b1507f8e9e41fc3d887ad0e3e1c7403e83dd128941fe83789870e9e014c014802700123a3c83f8d9b126a048c08f864320d60fbc3d790818e3e424a6cdc00d0016002417b88f1058603d41998d9aa0ff17d4006800b0012) (ReplayFast.packedGroup 6 0x2c006801d11ea0e7443789610f26168c0158dfd11ba01544b48955005a009c01488bc805b25541ce87930b46002c004800d005637f446e8029126a158c4a68c6b129100a62ff82c5042e00340058009065603d4776801b1262229428685571136228c428831f10ca11da00ec00b00120034015807d10de25846fe88dd00aa25a410b877d09ea006c3fc89550052158c45e80f50bfe00746ee85030a2e155c452898f11362fd45c98865123e1e141c18856803b002c004800d005637f446e877d0ff200a42b188bd065625542ff8949058a168c455801d1172244448f8f291e361e145eb8cd7071e37d200ec0410bfe03d44978929003a1ffc425887717ea043c622832120563edc2ab845101323cc2014c053005a00a402b85472042145c2f747f9858a00b4014800d001600242af87f90a8e401445e8503114a18247cd8d0489eb002c004800d005601f443789611bfa237416284f5117a0cac06289491156010410d80f5197f043c65f83209e87116471c4eed8bfe319227ac00b00120034015807d10de25846fe88dd00aa25a41628929020a2ec44aa85b9129214142ff84631ca22f5c1e78da9111a22d427a852e9c6716e468d4bb18aca1fe24acc1f7164924f67e5878290df01f410b8029005621bc49e8397061121be03e805512d200340058009115621bc4ac832d0ec22404579802d001a002c004802b04361ee4474865b0dc61a32437c00d0016002443788f5073a0cb467980090016003447a86cf0f2121be0fb832d058a24bc00e876111f6240447c8bc717262f2c4128ab3206a0bc417683911ce62b0c3ed883910de2ec40628df30cde104421c8ec31c660ada74ac3d1063e062c3d04e738db63d3c637c4ab0f012ec60fb8c6f176135d604a813297630cb43b088fb172640d400e82c517960bb41c8892f0f021b6c3ed87f505e22f1c7a18bb1019531be19681f7058a1d8447d8bcb05da1dfc6794c4587a203c418f494196f61562498c02d0052174c42ec5170a91215e2fd87a108ef15f41e1812906f50e561ca87c310b901f602a894100fa11dc42b8935001a002c00488f111ea24c40058009001a42bc77688dc970b0b3467d49318016002400690af11ba0cb44b483c9126239cc4aa493180120034005801b0ac23fda42bc9690012002c00688f106660f241668b8520f60c7223bc0090016003403e88f500aa25a485788dd08ee2554498832b10ad24c602a89690012002c006807d11ea11dc4aa89310ae2014c02b8935004e158c4a4894d0bd61694622878e92630024005800d00fa23d402a896908ee255449888a51a7625344a082cd0bfe141484b4c6b8f261e442d18c458bfe2b6c7b4485792820f2416685ff20d9009e014802700120d0c0938123036a040a290cab315c511de0058009001a42bc46e894107920b34290846b08ee31142b28857117a229407a80c519ea0c7c1c18ad2988b002c004800d215e237423585210ff222f4062881718422dd441d82ef0706428c3c9485792820f24166800d001600242b288bd0c1241b23fcc3430ff111de282846b801a002c004801b0abe3fda03ec94100aa01f4235893d08ee42a44b0447780aa11ac49e89691d2a0f24166892f12521d8c47d88f917762e4c42a8b5f15661e7c74d8bb5063e0c74729818b00d220c416683c91eae085c014800d001600240158309070622ac3c1835b0426215c120446b8c5e25a4006800b0012148462288f107120f24166892f12520074737876311f623e45c98bcb10aa2d7c6b98f570f3e3a6c5da846b01da12bc23b8fb2988b14841c4896907920b34006800b001231142af8565129a22f407a80c520853116290896907920b34622800d001600244558343117a14841668c6b001a002c00488ab0a420b8c166802d0ee61d2c07a8efd063e25644248bcb12ed31ae1c4802d0052003400580090d3a31bc4ac801b12ee151c7ad883a988b0e240168029001a002c004877b18de006c2a388018e9a1dda3fcc029004e408a290c029004e0c9c195832d126a258420ac565204501f602a896912820f24006800b0012255403e88dd082a22947c9800d001600242dc8c450a2e006a03ec05512d225041e482cd042e24bc4948029001a002c00e8009005642a4183830911e20c9c1c1876311f623e45c9885516be2acc3c28fe51eae0d6c7288bb5063a16f464882910fc5015610b805500520034005800900564204845852111ea20041e183d907b60f7412b807d0ff224f4551c30707da0c223fcc009001a002c31088a50a1a18744c784e512820b342fa83890ff223a436486cf12bb205455147f9859a24bc494801d102a1fe249cc4d508fb103c23e48018012002c006852111ea420484587e511e23a5410b802d00521ebc3a6876511f623e45c98c0d1002255462290c111ba0b1463588a712722574282878500360e0c6ba854892bb002c004800d1d2a1d948608d4111b924e6004800b001a3f1445248018bea003400580090c32429a29bc8510641148629090ad12711486840908b00123a3c2fa800d001642bc46e82c5216223c44ae85030e9a1ebc1e183db07ba01f431085210a6e22f407a88011a0914de0148027218a1e4c29b812307e60482862c029004e0fbc1f6811ea163002c004800d215e237416285f500a6015c3ac87af07860f641ed83dd00fa))) (q (q (ReplayFast.packedGroup 6 0x26ba892c7512247446c2a44ddb883a112a63dc75118f536a62dc8dda9a43051c2cf4ce58e961dcc34e89cf1fe2272c3a58777111e1d44047808d00a226bc4df911b0a82270c21a8da913b6447c36787410e0a339433781f71a41339645f8b2919c936a66d489df137e223c3c78dc90d9e448622c8de49b533fc44e5874b0ee6223c3a880510d3a273c4df911b0a82270c21a912113b61e3c36787270cd61eb428288bf0bea36a2890cd8b223f16e488e4d8b811e023436786d11b15447621a866b15ca244c3c0511b883a111a642c08d0116321288ccbab0f96273a88bcbc71135445620e90aca2270b347a6511191da443e4248ae299571d2c046808b19c232ac4d9833f179a102420389af072e0f0c4db89bf059a443c4d585631386141422c9058a21f0b34197831d109a2bcc5ed4dcb880e0f641df4cab99c2223c3a8874b00da01ac03780511956141428689c304e23c544df89ab08b238e42fa8c191b961662655c2c50e9602340458cab080e1ec41a189ab11da17d4886c89b1a0932ae16282e30efa0234045804f009a0f0c1ec83bf081223b44248caa95d7143454f8948815f02bc5755109a2120c9c045808900da01ac03785050b7218ec05b812101d6040c2ab8945015e02ac2fa859b04e1442e0578102a213022c044806b2209441e28c8f9c986710946198780a20b049409380a502054406880875f120223e457989bf220730345af896b00fe24b422c8c770ab6437c288850f0e221e8434b81891e6626ba880c75f11f22ca45af85ff139601ac036806f0c1209c404585f5011e19442e489c30a0a17344ed85a30c22184c4b5807f125a1d7c65988fb16d22e4c68a852f0f021e140ae84ad04de2b0c55287130d320a5c3cf50ff89ee18da87ec59904e143ee2ff896b00fe24b43af88fb11f2240c5dd8b9316be22ec6e8878119ae2f3c5eb86dd0db61c4c7cc8ac4a1f303742a2497f8e8e25fa7ebca9d1fad43de51d8dcf146943d60b98c4f21e7005c07150f184aa1b2a874c307060605c487450ef85ae0c0c876c39f0742017a875c2d90cbe0c1c18186890d1605c426090e9850a017a873c5a90bf615fa872c3df04a61c8c3da90e38e961b1a870c74f06f60e040ba827700bd421e5948c0d21be15542ad87110a1e144484350df96521a4a86ec2eb11d9436e32f868ca1b3130c0ba805e9e7f144c79f50d785ae41a286ad0d10bc6381c5f090d3874a1e4276fc5830af606140aa8edea1a31e4c3c783a717c1433e2838cf8876b1bc41da879299ab1b6c66a50cd9e5218cc31a84f302b22b12865c025004619ca864c86f059e1efa46fc04b11be1b7a863c0d701be052a839c51720e63182862c9ab0022004c00788bca1830b146f050b1815203927e3c40d1f8d415e036806b00de140c28b85550bee09c2004c00920ad416e004905aa04b00248124b9d80122e72376c0090dd9384e0048e12899300242644c1b8012306a5d2c009174938460048e109f1f00247c74c478012311a01ec00900793af60048ebc9e1f00247874eb780123ada766c0091d9901ce00480729d2700247494eb580123ad24b9c00912e501c600480708077002401d4075801201d25e2c009178939ee0048e7a9c1300247044bed80122fb2703c0091c0d35960048d649cc700247314e018012380262fc00918bd314e0048c5297c300245f04b9980122e62625c0091895315e0048c5696ef00245bb4c4d80123132565c00915952c360048b0c9637002458d405f8012017a563c009158d1bc600486f0959300245644d17811e022c68b50af82ea05a41be50ad8982111a854c6090f39429e2598496a13709dc84d50a382ce052284bc5dd0f1d422e13a825685ef0eb417b86fd0f210bde1d682f70f2541ee0b5840485ef002483d833f11e20c9c4508c4d114a0eb4704801b0a0e1e445f086f502e6082417b8308a10305a40a5507b91420eb483d82bf0f2200245f086f51d1605cc3c9507b80120eb45e28408a0db0cb41628b34a0a308241844ff380123fca821c5ff0c652ae621b842f1571408e0e186549fef3e4c7b48f9f1fed40862ac84d70aad3da633688ff1ed13fde7998aa5045a09a45614f9f84323de434a44778aae11dc0864f9383ea3da60f78aba9eb707c416482f0985730ac2984f318a0a2566062895897bf2f7c5974b738e5219524acc43516e62562785c4590a1a17dc2aa4eed81e6182c7b14df588b210d47a3494d808225326eec60f0f41349e38b87ae98d70e4406082f4979f18445f949698a1a25a25d8c7070f3d263e214866e92d318242ab4961979e13e24aac7d300852536229846c929318243d049458a1a17dc2ab4935886a38ca498c5050ab124be2cc892989da1b120c0c17f03021e8244ac5a30f0121be168850b11d91ffe26584f88ff318e426684f689eb109c55d4477834a323a235c5a30c9d11962d7878486af3c2c06442178a0e16bc29740098012251203ec4d70d25015e10d835680ab0abc1f4405384a60f7c1c0402d83e63e7a015c61108aa1552013c8f9181a240443c845918ee11a42fa84f10c9d007621787be801b0314282905105de20ec4218c0d177e1192005c0c5112a320a004c00d00160024015805512d201f443789611bfa237400e88f5073a1e4c2d1802708d633d45d888a5117a00a62838c830c12349a013c07d0012) (ReplayFast.packedGroup 6 0x1f144598614975b30345af8bac95cf147c5734bab84060c225bfc91f123a22445c98c330a591ac65ee82168ce7038c1844671892a16621abc357011e022c0448ff10caa17d435886cf0ce2275c5bf8327066626ac2b089bf1386141437a86e5139e033474f8435023e19cc0758d25117d2dfe5bf867113ae273c35886cf1fe21d9447d8bc70cda1b940664b7f8dea1ac2338cff10abe270c2b289ab137e1ac4047808b06ae19542fa8bab0dca273c21a86cf019a19c469c88be8d631e3c1abc5cd05c907765bf89c306ae273c4df84350d62275c0ee89db1b5e33fc3b488fb178e342433541a7834e18d2680c091114133fe35889d703ba36b44ed48299b5e20a25bfc05106ae446c5bf4cb98ebe30d657e866e96ff0d5c4e781dd13b636bc3a885490a823bbc58a46758ba60b921abc1dd13b60d5c047808d16fd0d5e35889d7011e023433a875f12022bcc67f89be83bb1ac44eb8db5186a197c32e88a106ae0774172875100a201bc32d84990b42029c6cb89b70b461d4c047808d0f0a1e046b983830d9e26cc18486790e8930d635889d706ae30d44e185a30a0a35ec4e74c3586ae0b942e489cb0d62275c0ee85a30ea61d440378051186a273c32d865d0cbe126445085a11b2e029c4db875f11f624045c98af30f0a35cc83b8383136626ec2a38305067a15ba61ac6b113ae0d5c2d190fb0ebe277c47d8b931b161e0235bc14706fd0d5e1ab86b713861d442a086b1224a275a35bccb9016e340435889d70ea201b4035806f00a21adc32d865d093216641388c35042d1ade680808b011e0d5c32889cb0b7232e405b86b113ae1adc2978c3596d230e235bc6b113ae32e4680808b011e0d5c32889cb0b72148c4e78c3512221d44036806b00de141c3c082710da2166c4e986b703c532e635889d71b8e26ac8918cb89a871b443364cb99b8e26ac680808b011e0d5c32889cb0ea215144e185b90d62275c036806b00de0144282876311f62da429691011a86196c65c849921f9350e6a189c2a20319746a1cd43139d371e04583570ea215144e18089024e0c9c680808b011e0d5c32889cb0d62275c60f910886af340435889d70ea201b4035806f00a2371c32d865d0cbe1264450859904e244044d58357138603442a49125a24a232c83b43578a1a197432f88a10122196c4e986b113ae01fc49685af224a1d8c31d88fb16d22e4c4768d1b08ca1e04256909f05d21b641ab5125866226ba880c6b113ae4404891c33b135d4406035806d00de1d4468080511b8e196c32e84990b3209c428686b113ae197c4508763197223ec48089c311da2bcc83b854901ae0b140c15077937e11643498705220132e628385af0d62275c3a9808f011a1d8c31d88fb120202dc0628b6917262bcc4d9852d08ca1e04256838304de1b3c18486790e7e26bc3828fdb0d26103465c4dc780da01ac03789cf1b8e198c33088a10122449419391230306449c83b89c2a1bb1b6c3c050778d62275c3af88fb16d22f2c5c9903520ee031c282896b00fe24b486e8ab9225143765e390dd0cdd41de282896b00fe24b47ad8ced0a62170c2e09076a25b0474074512780de01b403591230306371c33191270d62275c3af88fb0cc2228468087510a92029c6308271225714346f9512780a2446a891c6b113ae371c3af88fb16d2198433188a10ea2014489391230d6f198433188a10d62275c3af88fb16d2449c5c98d010ea61d44047808d00da01ac027806f13860824184838308ca09c42cc86b70d7a1d02894c6b113ae1d7c47d8bc7225144964e786b113ae1d7c47d8b69178e198433188a10ea61d448929127060e07ac33784250a92270c894cb25137d449e680875100da01ac03780b7014e035c2cd89c3042e09c2892c9cf0d62275c3af890115e6209447d8bcb178e2414330866311420244350806d00d601bc0c191250db61b744d7833712ee07dc3378f9f05ea449c2068cc4a24f24b403f87db12d6449c72fc2150f7d0bd65e58b930722397c17a512792d601fc49687db19221efc41582c904861fa2892c6b113ae1d7c47d8bc7224d371e4e786b113ae274c06686d119ed340635889d71a02277c6e389cf0bea023c046875f11f623e45e38b9316be1e743d08bf30e0a1c1c4e9874107861d4c4b5807f125a1b3c35c87810f0619ac336838302c209ac25583791e1a26da6e3c6b113ae277c2fa8add0cb6371a880c08f011a014488d86770cf61cfa6d5d10113ad34064df8d010bea1ac44eb806d00d601bc89491250c3209c42868dab0ebd44a6047808d0cea1d0c38286b116ba275a892c6b113963404367877d0ea2013c02889cf0e06446c88f86630cc2270c45085410a923fae068856e9a0326fc35889d70ebe24045798d009bab3fac27b4ce5911213da655c06d00d601bc2dc85af139618641384c7b8b5e1e02358c6b1139e1a74047808d0e861ac44e7865b1756276c036806f0e4a32ac4dd46b199ca223c036806b00de014433386b1224a26fc05b8e9f08b2198c33088a101ae060c6ea89ae8d63270c4df8ce50f9626bc6728435011e023435887410d9e1b9433589db118e447c5a489cb0aca37d44d546b18d62223c38287170e4e1af44ef878f13b644a44e58c7b0b722b6a894c88f011e022c32a85f51ab314146d246b199ca023c04687cb1ab21ac43a251279ac6)) (q (ReplayFast.packedGroup 6 0x342666780cd13be199c17289cb00da01ac0378daf1a3a1e3c36789bf0cd6109464985030a2e09c431385f71b4e42da667c667199e36bc4df89c3199e342463f4ccf938603344ef89db1b16333a738cc85136d386e4db83831909371e0f5808d01160cfc6fe8407081226dc1e182cd07061e0c07a891110960c7c1928225135d34be4dd806d00d601bc1d6832b0305325e16283209927150474f854897bb189c85b48a185ca415c4e547f1839a19b23ebc78f13b5104616e837886c70e743cb40cd8fae275c4508e1b11f601bc036806b019a060c16388ed05ca272c47c8b5f17ba1fc44d58bcb0672019c7278ab310aa25ac03f83c91d362aac18f8ed30bf6394c3838c97154a1044403882d1972026c807836297bb0b944e586031d3522863f889ab05ca272c70d88f9181a2d7c4db88a10c061e7426c8ec891431f5c4eb806f00da01ac066818305ca272c3f889ab1c3623ec5c988a113b640d472c88f915662d7c03f892d19261b6c5618bdc9a1b1c4c3cf82970d292f7619c896b00fe2f72649c2e51396396419c896b00fe24b43c085bd15862f761628c451d1122864dd839d0cce36bc3c947f18fe2270c70d88f9181a2d7c17289cb0bfe3d8c5eb83170a0a3b8c70d47f180de01b403580cd03061f5c4eb832d0fe120a60fb89ae8fe30b944e585ff0fae275c70d88f9181a26fc7e88523020a240c45d8ab311f62f2c037806d00d603340c1896b00fe24b44d781f7058a41b4178815d0126032c3f887f31582084c18e83cf07a23e92066c7d713ae30e4450882913b6274c3688d2f138601ac036806f05ca272c5ee85a904e2145c2d18bc70fae275c67b866b019a407a450c7d713ae1d7c4808af3114232bc4d748a185ca272c3eb89d7137634bc4e1875f11f22d7c035806d00de20a44ed8bdd0b5209c428b85a310ca1e644508d0d17260b944e587d713ae20a44ed86cf0f060e0c3af88f916be01ac036806f17ba16a413884950d7632f46e383c30792324a6e3c2e517ae272a450c1dd0d8a1b1c4508dc70f423a6c1e18aad136d2f764dd882913b62f7470dc7d70ebe275a697c7d713ae30dc3eb89d705ca272c41489db0b7226ec0ee808d011634bc1cb82d71c360ffc19389af0ec623ec4808b9310ca2bcc3c08d7f0d9e274c1bc8aad114232bc36248a182520b944e5806d00d601bc23990e7114209c270dc2e51cee272a697c2e5139630bc4db48299376199c4144ce18a96151428c844697870234045806d00d634ba493c321178608ba3ebc7d7138626ec4938ce10f320234045806d00d60cfc697c4071a5e1022670c56300d60b944e585ff137e11644d5806f00da060c6708e389b930b147384927937e199c4dd87d71386116417289cb0bfe1e64037806b0c56223c046808b00da013402889271b92111c28c841b0b3209c428690c11bc226cc166833f136e0e5c2044dc98a9615043a68b2b9e2a2f340704927802e146c49348d1802e03823ebc06f00da01ac4dd8b2b13b623440c187d71b921e64046808b1c36101c204839d07d5386e1938ce1058a2bda595cdc913760b944e5806d00d601bc2dc8e1b064e0cfc1a18183135e26ac16281f719c2354c59586949c370234045840708120f0c1c18d7d9afa1e7a6e4c2e51396023c04687051b92276c3a086cf1b9b447c4df4dc785ca272c036806b00de17d42fd82711142166a6d5c4af095218e2450c495114135ee3688cc70cda0e0c0f583029a4b1dac2a04d0d9d421662450c06b009a228400a825502912286036804f1142051c12b4c7585ca17fc4e543578bfe2b8c6a38ec8861f14343048c7685cb0b9418789c306ae276c047808d01163fc432a855f0bea275c63a861913be26ec3af88fb11f22e4c5af879d0f421c141e18741080a1b3c70d4c75861e270c7f8806b00da01bc138850d011e022c17286550abe275c2b089ab0bea3432172c30f13861724172430f8a0a0c3c2d18c7499571e840c4855698eb26ec63a8cab0aca275c4df875f11f23034291808f1cfe17d463b430f861e277c63a8cab0aca275c4dd835713b61d7c5eec08f011a022c47d88f917262d7c3c087850d9e0e0c3a08bdd0809348e36787c78f8e226a67fc505196532d62e1878488631704218852c99570c3c4ef8dab18ea15947f8430f861e32ac4df835713b632d467f4cab86ae276c047808b0b4632ac32a4cff811a023c3a086cf08b2141463489cf0d0226bc67f8d17919a331267fcb69172623b42978789058602dc17483831b9932d663a8ff1137e11642b289d70a0a023c04580890e0a368c34985f5119a234c579865516d2206448085a30ab21d9429780eb064e02dc08f430f98ea3fc42b289d7137e1414047808d0e861c1422c8693119a234c57988ed103224042ac830f0ec931d64d58cb519fe31d44eb4cff99fe277c7f8850513560d5c4ed808f011601b4035806f111e195468b89bf0bea32ac138910d0a0a07745b48b930a5e14b42328781084a10d41c186cf139e1a1c3b88d2308b20b0c6f04cb5811e022c65a85f51a4a195265ac8f9181a141465a4cff811e02340458d250caa17d46bd879d0e0a1d0c67f89ab12d601fc496869d137e273c4d78df51b67116484388729af7023c0458d250caa17d42828db3135534962918ff1111e15b267fc5230ada3fc25eec3c31b8122ce28e87568c2b) (ReplayFast.packedGroup 6 0xb34192502581f601c280fc73d1ffb09cc1604ff1809a19140df8e630e813f6e3678c689f4f10d46f24fa587923e4e476891d0f4535de6bb8d7e83ab07541204f4f992220ac11f4f338c261e840c4855c9dd711643838de49d6711643688de49ce310d48904e1b859a284a6e6c4b50931372e2fb86329b8f14146e1cfc30f0136ee51981f713f936be0ce83e29b5b16842cc81690291369e02c85f29b3302ac0a44d71809a003c8124d1d969a29842d78a6c957b14240f88abc9a03093c1bc4cbd897e17ca642c171078132062828de10e92117422d88510ad52f5639187ae88ef0b1428280f5018a0cac5718849109e2da45df88190a5e168c23b4ad395a62b8a5b5c04d0022004c00788f4807b0ab4026803c95f70ce457d49cf85c6273a377c6d50ddd17b6026816500bd17a62f4805b0bd92ae62868eea93bf008c7c949db80462ae24ebc03720b9274e0118c80939f1e6403249cb806a3cca4e1c0831b3126fe1a68ea8937713b475949b7806e40b24d9c66321e126be3ac8ffc8f9b1d643e6449f8cba127a33dc67b222925ae0f2909a925b076c8454675809a0044007801311ed0b960268bd4807b004401e41dd972e1da2047c019040d0236103868c8117200c44b407f873a1e4a026c04d137d01b6166832080d721a4552404d809a26ea027c2dd0ead0136045804f009a2dac4e7404f9ae226cc02689cf1a3a270c2208cbd0cea276c03586cf05ca272c4eb89df03ba25ac047808d00fe01b4027892d0e821d1464287050e2e1a0c4db825b13a626bc36b86d90ebe23ec4808b9315e63f943498bdd1fb63244229820f158207a468049c385ca272c4eb867513b6347421289c31b2716e467f46758cea275a63ac70719ad277e4ef89d70ebe23e44808af318ea440a6c5c5fb0b5218ca6b8c9d71ae2276c33acd1d084a36b433a808b0f1d19d62d186750eca270c47d8d8596d2346a6b8c9d7011e023403586cf065a370c3a04d5383d641b2697cde70b312c9e59385689a5324241bc4d1d9a3a01344e781dd01161a1a68ec04d139e347434e89d6883f107c24b4d1d88b226bc1988d158ed2338610d8e0299b72bcc34b4ccf8ab62d0c5eb408b809a273c36786f501152f763828694978721446b887ae974301045d08d528117276c035cbdd137601ac02689cf067e01bc3ac8bc280df1a7459f406b8116270c17289cb0b72305c037806d00d6060c04589c30a0a2fc6162881497bb275c04589c305ca272c2dc8dba927b0e2449e4b67818a0cac1774b158656354a4d5c4410a9124d63018bf2914303742b7488f87121e0a414c5ff1d91022e4d7808b13ae086c198876112022bcc68a86968faf09ac133822c8117022c4d740cd92fe3412045c04d139e26fc22c808b1356023c046806d00d601bc34e80cd13761dd43a18327067e1c1410d80f503061a6416287cb8a6e2352066c04d139e1a74047808d00da01bc3ac80cc85f72d0c76440cd8e8a1d0c3718724811701344e785630d3a25444dd40518eb23c52026c2fb114220a44d582e5139601b4035806f009a276c0458183135e26fc6b188c716ea01442b189351385014602689bf13b60bec17289cb00a2447c4e1405185f601bc036806b0116060c45089af019a277c6b188c9108a07dc3ac888f0cce01446708777016e0c9c5f8408b809a276c17d88a1105226ac17289cb1b2637344e140898a0a31a2026c0cd13be22843ac88291356347402691191811013645080cd13be3474026875903ba1d5c41489ab0116022403587d70f96442c09047d7914203344ef8d1d111e1e3c026875903ba1d5c172806b00de2c5469487730a2e1c9c5ee42fb9142223c3678ccf0fad0136450888f009a2d9c17d8cdb0d9e1e5466789da99b701345b380b7105226ac4508d9319b6270a5b3c82913562284026834105b6022c044806b0206047a026c0cd13be22843ac888f105226ac036806b00de060c026878f0f261b3c1c189bb1e2a0e744e189b7137e10d44d7832903ee3d3c5b38d12809b228441489ab019a277c4dd8343009934260ed8208992702dc18548eb84aa1b1a450c9d7105226ac046808b1142276c66788eb13760cf42048383121923ae47589ba921b24343af48eb80de01b40358183065a276c4d788eb16f10136046808b009e01346e5840891d72f2c5c98ccf019a277c4bb8e1b0f0522864eb89bf019a277c68e875f11f2303447d8bc70cce36bc3c786cf0cd631fc21289c319261164450482991d6276c4148ae512021d7c4eb80cd13be01b4035806f1a120e0c6978183071239c44dd4d2f9b0a26ea684c8eb13b6333c7d38828999f03346c589de91d726ec3338daf0f1e1e4c69783830d9e01b4035806f075a060c1628de9135d20a6684882913b603344ef8d8b0cd920a6036806b00de23ac414818291d703344ef89bb1b4e333c64288eb13ae0ccc6e348eb8e2e0b940ee806b009a01bc4478759161e265c3138ea50a2e23ac2cf4dc79a12276c06689df137632144db8d8b011a022c6e389d70ebe23ec47c8b9315661e0c1c1840507863f744d74c85872e3212750c45d209923ae0ee8517092a23aa74fc7171d130f643d74da79a12276c4e98da70da2168c4478dbb13ad369e4df8d0913b6274c3688667199e0b944e5806d00d601bc33584251926145c13884590b52228444d8b931afd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c16e807b23de16728ecc6210e3a47628fcc019089147de03d91eca3ab18848ea51f5843645d242dca87134227645078a25058a216a8f9ca950bfe29fa8f8c2dd0b3e47be1ba91ed844607a28f5ca811c6629aa8f4c5b91965479e16e91dea3cb17fc53e51e3986e1e828f0c5ff14f1477e3ad8756a3bb16e453c51db858a2ada8ecc019088a12cc25c91d7807e13ba8eac5990a2e11228e7c4b90889473609f817106fd363e0b981750b46003c009874f239a473c4538763059a23ec47c8b93156635cc47b88dd060a0cf48628d8f11554736009800f02e605d48e7876302d2016c87091cd2336474e1ec8674a39b01643a7817502d20dfc12c805b21c20f0c47c8b5f11f62e4c2d1800f00261d2c3c0879f0f421b3c38285f50d8a125c8e685cf11e5473602c814d00b6004c007888310c61d341a6813f0b362b2c2ea90e116d6006c1e185ff23994746578831ca39f1d3c193832d060a23728e6c7a1123e24744918bbb172622ec2dc8763199a1e14319832d095242028e5c05f091a3ad28e4c2d70d8e1b9c7319101a1da44028e3c19d032e0e028e2c2ab07d102ae0cb80ab0205470e22c850508d22d2440b51c180b601741df48cb91961a528dfc2df070119c628e8670a0030f141e38aa498af400462b51bd84321c2c34a4c89842a32228cdc011233532ee25c84bf0cb12af621a8bc716d232ec5928f750a6a2af429640cd9136212406651bb8a2e41cc6f3859ea373462c18451b78a9202dc7d651b58e820a7c7fe51b38e963ad47318fd6a363017c8c19184a35f0e343c451ad85aa3082788c12d1e2120d61c4888f106a0d728d5c805026546a63c7879307622e728d3c71f0f5d46962a3899b01c146768cc919ca3470afc75f8404a3432ddc3cb519f85461d028cec1a109da0abc8cdc00f002623ba8ccc4ed03420abc00851978e861cec13f82c0808b1f4c02247ff88da1ffc238519580be110c2a05193972638aa5e0c33b00821da45e0810ea323158489c8544a31f080c18350a1808e42828c6c0470249442e30d910aa3170b6c16c88eea31314146f04ff589863fd4202840102de0d0c02f827906fa0de470f818f05be17340a54ff5898609fc02f8169215e0dec14f82dd0dca0962253c4a71fe9461e3838da4928314144a0875ea30b036418245818b5e16028c1c3ab0752017a8c0c5070b4a18ea8bed17d0b3545fe28b8c6122fb166409f848d00bd45ee1d28e60a2f317743c951778666279a81cc6592072193a8b8cc5f22e21e443c785e520b526be19f89aea2eb1c1c6e287b8a2e71e4c3c791718df6416a8b7c71d002145ae3a6916b0e3e1c7400890b987ba42e28b6c251002145ae3a690b70f5e068430e83db002145a63a687aea2cf0e6c1cc805ea2cb0e9c1d2805ea2c711d45625161a1a2317c1d28e089ad30c0c6b48308a2bf431c184515d88b21824528515b8c1236928acc24906f1455e38c871b001d436686c86610cc622aa86cc6c50d960aa438c8fb4809b013486c50e1809a4382874c04d21d143be02690eea1ab013486a50d1809a4342875c04d21d53fce0268ff280130134004505b809a416a5cec04d17391bb602686ec9c27013470944c9809a132260dc04d18352e960268ba49c2301347084f8f809a3e3a69dc04d1a753af60268ebc9e1f01347874eb7809a3ada766c04d1d993ad60268eb480230134008400f809a003a009c04d002539ee0268e7a9c1301347044bed809a2fb2703c04d1c0d35960268d649cc701347314de3809a378a62fc04d18bd314e0268c5297c301345f04b99809a2e62625c04d1895315e0268c5696ef01345bb4c4d809a3132565c04d15952c7e0268b1e961b01345864b1b809a2c6a588c04d1621017e026805e958f013456346f1809a1bc2564c04d1591420613790be8a170dfc1bc819921011426284850b15e145560fc866d04de0bb28a9c6e50d91454602685d50ba2017a8a7c0dd02da05bc83487550a8945363ed812b0fcd452e32e865f11e14526026905b0f220a0c1844faf809a004c7d74ded809a18843118deca23b1b4488e51478ea213042618548a28b2ca466250ed809a43b28a1c0d9067a3a2a8a0c5b91afd44fe02686f10d8d3ed602680131f6944f60b48d9881fb029407e4e678342399a42dc329043607dc33788bf11922ca455987cf108a1a5434b831d06423e7c11682ed05e213640c4826702ba1f8c42d513b888e152289cc04d0bb6177c02f51379a9e1a5289ac5d10b3d44ce36586c50552095a898c04d0022003c00988a6a24f1b1489386c8a25f1d2c3d386c4a253013438b8eb50d921ebc893c663224b0a9c12b43b5809a0ed43c7512382e60c12623c04d188d446648f88b90bfe335c2dc8e51179e1c4c3198dd10f0a1e0455284a704de2b0a88ac7590eed2ce659c855a9e071d4c3a8819f1e05443600c849104b1442e026848d00be173c09c859aa2130b7c16e88dc9b33065c6cc510382d6070a880c13f06fd43f63838a20a1f7070432b4d758b0215ec0c38d74a1e30aec3a050e787ba0f6c0c1509b8a0a0b34771508b809a1cf439d82bf09fe381c5bb8796a0ef224468d505d833a02d2821c6cf09e21cea6eac5b90bfe2b6c282891f123a248c4488bf5172622ec68d8ced0aaa1e043c29043086e057422e86dd1ba9415e26e8630a09b2474555502d8792) (ReplayFast.packedGroup 6 0x319a87bd0f713f947be51d82cd245d0b866758c2923aa47bc28b844323760b843d387a90b32379c26e926f027a4862170d28123e233ac61486830cee475463387570c421eac30c80b124c60b848c1920b061547be1ed92810cee47bc94c87a90b324a76259841b08894a6e8c18308a3df140c28e851f24ba49bc47a801b0d3a10947d791ef0c3247a481b51efa3de167294cd281084a319c3ab86210c320b0c009800f16d640dc00d85b9252f141494acc231a3533ae67583e4a52728dc51182c706b94a46143805ea51f17d49458761120223e443c8b5f0f42297450889f9251b11647a3528b95264a265458a5917621164943cd4f19b9007e00f893299d733ac3d592810c421864931919f07c54a16281851d0a3e4a0e47a801b11e647a4478528180f2379c915527f91f249f65af9098a4f7299c51b8a8b14460b1c2829279953e2ec2914c065147542665d88a4699d74754675851d0a3e494c03883e299d7166c2cc81992132379a633c7570b361664058926e985347541e1842518ce145c92292292376051c1b4813f0f2a49bc2cc85f519d60f541ec92770c2e466c0098b6b11d222c474e88bf0e0e30a293bc62b1d2613b4270843d2433404402f52078bea481a675cc670a2e48a48ea91bb028e49bc2cc85f506d21e541b9813f06ea49141e1842519d60fa41518073087a017c90c8286a0bf086c82f52718e0e1e8a675c5170b320f7c92f87a9002633aa903c425240d49be6f3841b00e949b66dd8a12a453319c922922907d60abc9369271054649ba93aca8515162a4452c8eeb8da23baa939c32d144d2fee163885317f544865448a9514ba3a9c8905271a452319c92283eb00f618ac936526fa49646ec8f89004a4db319c935c51700f634ba934c90124cf1d7c52452658e0e2a3292cd2630e8148a663391bb0332496431087ab0c32498c8cf8013001e48a2931c4b90a01496663392558a2e3f642cc4c678f1e319a825c20b050d319e8ea8c6724aa4964931834d077648ac92483c3084a112422680470a3a004c02e859f0b3213b410485f50e820b041fa8dfd241602ac0f1885b023e412a92cd263077648ac1e1842524ca496493052658776166428e8448a4c70eec915925f24c3004c224522d952e2922906d22d249e1e8448f8bbb0ec24832633d1d524aa1e3c1dd922b07d60eec92f84251316319a92fc6210b32497628e851f00e9319e8ec859f0b3a004c0078b6b0a06186400d903711d222c42dc8c671d39262e009800f1316112a92dc459231149662fa861715fa1e8448f891d17762e4c3af8a67150a2a2c548914114f9495e8518794a3e3029c8f8525585460abc9248740a4a7147428f8072a4a31ddc1f98658a23f2a245358a5d152a3a9c88f8a80a49f3a8c54a524d8892113400b898aa49312e4226523d85460abc8c1923b89721d028fcc05b00ba0ef28ead1d523f24914008923d2492197c341923aa49347548fc924500220a8c1578019247f1d0425c8446a47b47548fc924500220a9c1578517247a197c22186c7247e379c2cc8011055e0a8c924862b249719043a04b61a45e1e845b09232a4930a8c1578619248f14043a05245834206646305243837e017a91fc517002a48fa920c55f0c5548fe2a291f1237548f691e8663246148f603b91f9003200548dd92298292016c22351f9a3aa006491491f90cbe1a0c91d8011028a06842ce8de7091a111291dc2dd055648e612781e8a46f0f7c1f08010a2ef45dc3b0523594122a0c5d88d4f1b9d48a68ea9228a467019476c8a36a4630abc15386c6a45f28445498a27066e284455b8a92a45b22fc5728b5f12021e843b08a92a453006422484450cbe1a0c02d84b3245248ae0d081990b3948a600a801105ca0524153859f0eaa07a28f8c1650291475603c91d500f647c41f5522780b2096a912c0651471488e5ed8a5ca43f2a548ba8a8ca3e347c428b91d500f601e400a8621155e1664839848509ce052402c825b243d48861638bfaa43f006422386830cbe47b43a787aca3e300648f88485088930ae615875ea43b086c50351f1a3aa01ec03c91f107d5486e2828a2ca3e3475403c8019002a47648f7c14900b611128eed1dd14c54766310859ca3ab01ec16e91d920e60dd48ea865f0d0647b28ead1d920e60da43ca851700320f0c21291ef088e12cc4d991d50b3217d48f8921983d6485c90a88c31a8a19bc907521794ba28445478a951512116474e9145117d47c628b85990bea26cc83983690f2a0d3403d83c323e21d2c9088dfd10b63c54825d04b2426485648f87a0a427230c6a291ff241d412e8259116a42301ec03c83e8a41f2a0c66f8a54a3ff19bc74e8a2103ee282a88bca5d152a116475191170ab547be8ec907306d21e541e1842523fe47bc2fa84e51366481e57e91e3240d48365458a851d3a2a42905c3f10e81482619e9068a3df476428b801923de1662903ca8b150a2a445d88beb1d392bf65498a950ebe2bf475152058e0e2a2a901c707150547fe00c91d523df121422351d98032476434e8448a3b301ec03c8019084a47e432f8445096626cc8ec91ef0bea185c8ff8c4d07d1480654b8768a3ff0b741e1875b0eae140c8fd91fd14b6461c54651fd8f42247c4488bbb0ebe299c53e85b90a5947ee5498a9514d647a454051efa3f2006422284b30d06)) (q (ReplayFast.packedGroup 6 0x3f365658c29874a3e3a1b2c37106ca0a1a1f7c2e1097e30a433b868307de48c492c929f25b63f3402385170b9214fc1f283eb033a064c96c812125bb01947a1ca3113fa28ec5098a2b13ca086c2ff8f42a53f006494f89bb0342004a96dc539189d4b66952874f154549661f78c290cee0b8492c85870f561b1292cc3ef05c24a7c92c92d78b92313a96aca371ae6288a92cc2e107de4a7c965925922a12e5e5cb875ea4b30fbc61486770e2e1b14363849304e6496294fc51d253d4b4e613801aa59f0cc455b52a58eae18a416d8070a53f005c24a92a487df4a7c1f792cf05c14b4630b863d233e004a967c1a120be0fac31582af054618f43a052cd8b9e017a94fd29f07de068430c862100264b06931919ea53f4b0417092cb0b924a7c1f752c185c24b2c8a885c907de188493187ab0342404496652b58a0a29a26c9c0731b250fbe17083ef002e147495a52bf94ca2ec453552b794d233fc5484e8191222eec7404c2394ce28dc51185051a360b1c61152a999fe29a2922c17302ea0c2282fc07924890fbe1f782e1259614fc61485c90a2e1a0c25f83c30d3a417c1f292991546112c16c92b6a0bf019451a8a3713fa28ec5098707066e2d426ccc0f513c90fbe1708c292596145c95185d322a214fc2ea85c90d06168c1e1869d008e4aa4278926309c61ce403d84dd0f5a0f8c2d0874f02923664551801504ba0a1c1c183ef07da047c82f8ed7257e4b02954d1510a2e4b3c1ed92b125514b3e28b92a3259b467c1f152cb989e0b82964ca2d243632ca1f9c3f30cad309e6138d1aa57f1e147ee8910a56f49bc2d04c2985c24afc95b81a10b0e30a49598a9d258f13b400952c587122852961c0b500e1148629088f8a58328e454887ef141d3f764258bbb0ec228dc7ee8a0ca57f0b842c885c9257e4b0494fc1a1253d467e157919ea583164495f851725824a8c1f552c185c2164428b807b1bce4acc00b92a4a57f0b842c885c9097e4adc0d087ab0c42498c8cf8013088d4af60908344a5772dac6f680130022003c47488b125731b4463e52b78b22145c17092b3002e4ad620d92a4a5670b8425f8446a5631c748085269950a2a2c548926915ca3a72957c75f11f64ab65c992ab8f0a292a954d2a31bce003c952c44b0b414a8e03c81992543379c2d0529f8c56491603d83eaa3ab141467e4fd7a0b635b2740c75f1bb7346c533459185c212fc226444b82d206640a442e187864754170844b1d0219dc34192310b2211049228ddb253e3b6c03a8fd6a53f45fc630824d06d21b1c940c72f050d376e28b8ddb0f561ea436383710ead376e28b917f18c209341b986c70f4e2ff22c8cddb0342112c1708e810cee48c42c891d507864a7494084ed00263f5e34e8fd69bb70b84225929d1bb51646740867708960b8494f87ab0f524a04363859106e22ff28ced0ed06113a069518e8108964a8495282e123aa491476d85f507863f64940870509da467400988e5254f233c3d152a388964a8417087ab25454a9622582e1055e4a8e7ec9280a5434954740529fa3aa0b842258ae70ce20f6447b52618e2e1b1a740c44b05c247541dd922b1a42376c740928109da4982940c6c50d921d441ba859e9d030abc54e80729bb716642ce875106ea1b2a225c44b1d02491417086772462376c1f54fd7801e49aa6edce81248a0b842258677246247546ed89bb0f561864363926304ae3b4613987409bb748c46308ddb0292016489286c70e2e0faa740c2e1089619dc91891d51d0206844dd80131315364e0078faf0026006c30c8d93206d3a06170844b0cee4754338898a9bb7147c740800e98cf0664038851f0b35262e94e8c670889112e6ed91d505c2112c92283eb23aa0b8422592451bb6145c557801324aa1eac7eb898b088d376e17082af1fae30a2225c3bb245630a4225925d0b3226ec2768ddb13170174893444b8776262c009859f08961d44633c05d226530a61578ed1224d0b863c791d518520b8433b83c318ce110428b91bb24e6051c1b987570f521a74935c8ef0bea478c4784c6798521a7463351ef9a9e2ec2633d1d518521a0c17091ef25020f0c633926b253e17d476d926f2542147421f859f06ea0da409f805f057e0a1a950c8f123c623ba94fcae724e6147447888ef11d21d7c47c8b5f176149ce573926f0b3149ae633928107d1319e1ec8c66a3df01ec15382a324a6379c690859f00e60da409f843f25213b6e00784e51a43147c6904ceb91de006c474918711c9319e940842507be319c31086191bda004c0078b6b206e364c00d4c6787be4a04573926f24be19d2170c78f18521a741704b61952649cc3b042e19852319c221851708820b8467592810d0647541e183eb055e0a8c039926b0bea4a645b0924b0e82151427880d120be3b6c8f75299a3064a3e16d8d6aa4d74a0493583eaa51b295c505928d13e5319e614869d18cd48f65468dcf141d20d6163883498cf0b8494083eb00f6379c8ea925319d630a434183c318ce1d3c2cc859f23e22a8c9474c6785c230a48ea83c318ce48f4947c5f523de49ec76dcedb0f412d865b08065058a284a91ed1d518520b8463382e125020fac03d8de723aa494c6758c290d060f0c212923d25320c9c19e928ea30f14148c3505f94b2283482f89f4a5330c2c8f8859e98cf4a041f592530cee) (ReplayFast.packedGroup 6 0x65e34f80b10d0619dc1708425253a11144c586c50d9612e4382872f0e3208d48b681e51c924dc42818fdd26e6392428191fb093a0e0c8e081970b3a17d40ca879d080e247c48e8327067a2fd45dd8b930a424d2c83e8e86832f47ec2b380470252065c0c78407064e0cf429091fd160e1d7c99c88fb120223e40108b9310aa21e45af8ab3203a17fc5da4fdda3f63f74032936b262d4a4698681390d824a429b9c405032a063c2ce53718c3616740c78654a6df036c8c8492f892624ba9b6c7051b0d0ae615c8286a63b0b34198931c9253124c494536b8bfe28c28fed1fd146d4ce63af8c2b11f628b442a9338976b2ed451853699b0e326c52e5367947e292c7198a4281631e3c05853658b36167c3108de6a6c70d841ad818502694d865ff8a5286b30b341ac40b187de02c2120c36106ba0a4c120535f8272017a85eca191c6628721f7c62300f20b843d8874d217a166c2598de70e2e4c32058c2e107de145c058861926ae1662996c00f027a4cb402f53578c324d0c9aac7170f654d065a5893a81630fbc28b80b1155e498c34f86770e2e4c6c3638741236a0afc15e82569cab059c72a40b18d3e0fbc0238517237647c42a286830cee0b849a086210ade498c058874f0f4a02ac3a09357027a4d5415e8ded1f6a00449aec75f11ca4d6e22c8ce0a6b32bcc66253579d7a0aec960535582ce058c1849353868e047a058c04723e21d5c68580b102ce058c055811f26924d46202872f0f5d4d261a382d911ed4d0628b93430b310f161ae8361078a0f1c11e894313022a9a1f7c2e107de4d028f4cfaf002240dc5b591e900350fbe28f874d2692109431083ef1b254d3e22c934d859a3782583c75f11f230349a58c2b196602dc2dc8121160d4d2e63b8a4ea6931d343d8507b82e241ea9a3c059027a01cc12b53459df627226c9c6211b2623d29a1cde7264a18843d953418d3e1a0c94e84450b32167c987805b097218849608d0b0e3e1d0415e91f9267f0c245248e1b0ebe23ec476933d8a0a28fa99dcee30ebd0296052803aa6730b341b051fda3ca0f248fe5337a66a123498d86c7048e4c4299ac6c505521b2a961c07700be095c06a92c30d8d4cce50f9331865a0bba997ca69144a2e8c4fb532d8e46091c363532b828601c2994c7b5264a1662993c5051ff5495692a91bb260a1512992c4e71bcd4c8e13b83089fbb47e41848303016e0c9c7ee8a37185628b27eecaab07923f7448f5321a306091c13a800f233644c494d830b11e222ac161832726394c7e1c48360a63b0f2455b531b8cc645b436353198cc6092c365530d8272050c986805ea62f019451b8a3b262b2a5c6c35313949a335c521531180be095c06a8072a61f1664982859ea61b3d94038530ba3e20c22984cc7714b54c1e1b092c51495386e1628e1aa60b066c8f852a794b64bd49534beb946e2a145458a910da23a6c5f5866aa41b48343b092f511f62f1c83f4b3b86622cea981cb5f1a314c06524875f11f24bfe5af92fd8f3a4bee3838a46a5f349d43af88fb120223e45dd8bc710f22d7c80e87a10f3a480c65c866b004609b49328e9d133228d453d8bcf1ba23c3297ac3c9147141fe1e492f492df049c4b7907ea49f2a245478a95249e2a846bf452194722a444fb82cd07921d7c7638520a5ef28e479b8a8ca5eb4bd45194bb5859a0f2470a8aab1c823a547ab8bb5071a394c0198ac4a5eb3a7451a52f3946649b433752f19fb2111c25f8598a5df2f5c5d88a7aa5db07dc51252e98ba6117a971c2bd0e814aee310862325754b060078148a4ef172422f45918cca0fbe8d3801086cb29146bf8a4685c30d9434e83ef06ca4ba428e82e10b22454429f85c9258e4a8c20c841b00324b8c96083e9073249dc96f820b25970cfc182527785c216448a883ef06ca4ba428e92c72546106c20c92e30b924b041f485d50032005c93b92caa5c70f7c95792e3161e138c00952eb8c2e13ba974c36505c212fc97352df85ae4b7a973c69d088d0d961f782e106ca4b968698acaa5a30a9c151828686cb1a7c34183ef06ca147496392a30832106c17084bf25ca173c02f92d1259714742d0837506d20a1c39c92caa5cb1a7c17084bf07de0d9420d84190a3a4b1c951844125ca1a0c1e185f3027e05cc2d0919d0bea48bc3d0891f17763b6494552e58a3a0f7c957801309c213f42d081690be54b1e20e841b0a3a1b2c9188a9d06ea16840d092c6a5c70f7c3108012a5c3093436552cb850e467c39792b389de004a957c3df07c2004c310871d09dd4a8e0d092a286cb0b8496592af22a214fc1f784bf07864acc341919d06ca0e6415f8287049a4a2691792891dae3b6447c8b5f0f3e43f45d892a1a3b6282a917ca27058a48ba1b2c2e125960fbc95986830cee172495791510a2e4b041f4875b00f205140d0836525414b0603d92c0a5bf0b7410552c38ea6198c9614365849a1d5c363872f06c94abe1f782e125b64b2c1f092b3008e17241ec85d5038e14fc25f8683233a0d1c093922d0ba6454428b92af14914b665128dc913ed4abe1f78ed911f22acc1ef82230d0619dc1ec82e10b464abc1c192df0eae4b643d492630e72137494f8286a5bf0b7c16e88f6a5b30f641e187570f4e46d40f4837f028e23741628ae31179467616b919ca53f0dd42d052598eb62ff26b8c19d1ae1))) (q (q (ReplayFast.packedGroup 6 0x23cc93988bd115623a42fa876900822f044808903177621e45798bbf1fc23edc8de8965022533ae1dd80b105c2145c2a28ceb0d3d380647888e5117a03d47074ceb81ae037c28b82d70d06110c87790ed00be0c9c1bc824d049223c447492730bea1864585cf2f11dd0eee6278b0b08920eec34e856687772c2c224868301620b841dd8d2105ae33ac3b885651c0133ae17080b1077634845858449088a016c34186730cee473c675939b23f64cde47888e511d24cdc47751fb85ae15b49d09239273a47ea9d0c309023a0c0a9cfca91152a2a3452d9337a66e1d7a9cec617054147ee16b859d06de07a410791fb14921d7c4808af30f72291a9cdc6190f624e663a6859899d748e46908673136601d46754b0b961611229b3c5b914c94a1674e8aa1198d0a8600891e91d760a843a052779a1a2b1291cc1450c361672585c69d161547a691c801099d74cd433a4b0b8d0602c417083bb1a422fbc16b8425088a016c3398b0b19d647a47ee92c3176a1d7c47d8b6926cd47a669089b311ed33ae05882d705c20eec5f78d210d06111402d8673161612e402e8677084a47a493b85f50c2e186c6758011049e0e042c991dea4ef348433985990b3a140c94280b724ee4de4524875f18562404501939595e6373a942c2d706120dbc9bc8a49148e4a1410781e911ed4a163af890115e61ee28f4d1cb266a1c649b886749617111425c9369161519ce16b8397205e19ca585c3ef088a12e4341867701623484170842516161d5c2cc87a50c42364c3a091b500220a840f44b0b8a061d3494287b10c42164c58591e8a6d3186432753218e2e472a93bca8b185629921ddc2d709660eec876868306f22ecc8ce81470bda0934124926e816349dc05893210a2e46e49b492e71fb2016c02e84bf27261dac2cc859f1c923a943158015016601ec38c93949d2f01ec74b5385859a4e1297bd2f7272f4bec989539584ae1b229c9c517261e15129c7c74f0eda4e3c1408304a5ef4bdc48f88c31a8a43dc5238e9d246949de05893210abe40148dc92770a2e4e467ec930ea46b0f2491a538f8e9e1db4183538d98e227ea9c5c517261e46ec6f3938980f247c29c2c32f06ad4dfe2b28bcca6d30b8405893212372145c3ac92e70f623f6402d91350f5e188c310871f25814c8622491b98d3a02c285ec30906060d040714d0b8eaa167c7248d0a9f0f1d647c340b1816242f42e98c4ea17b42f405884bf0d3e1a0c2128c4f0a7e17248dc9321146d4d263dc8a8aa643019452492c9a5324a6c16c88f0a373168c8a885c904be1d7c47d890111f2240c5c9887916be22ec80e92c9057e46e40329229127e25f45158a3914621e1466b8bd70bfe1c4c7cccf99219946e694c9183253646e414382d900e201d49909368a68f33fc51f52d794a6281c9a38a1ca17b0b84058869f25ae42f48a8853f0baa12fc2d18683270a29645488459141a086c524937f0e0a4d2434c9183119a4e1e5c992d4a70b0b84058869f25ae42f48a8853f0baa12fc2d186830ebe4b2447d890117262bcc9bf8705269234c49c1cbff14b54d2615f840508020a1c9a4937d270306d41a4537fa0221ecc2709262a6fb1c7c38b871d002209729a4d29b067a1d3c75f87b0a593292c3af88fb172634c496492a9a5521e12964c30906160b6c9a452a9a58a28a285ec4bf0b461a0c21285f3217a2a445338d1b1122244496a924505b20b6c47850bd82ea05cc2d192c90ebe4aa447d8b69172635cc85e924506160b6416d832725a54b5e96b80b18f1e02c20cbc9cb0d2d02c6058819726f94bde91e8d4f25ed47f603291fd1db14df69bc896b92d64da63af890115e643dc79bcf3726d14dee07a8e409e6f1d7c47c8b5f1e6d4de65498a1114ba4dde198937588b234529b9cdcf1a9e2aaa56ec70715b94da651a931d1415479651d8a110a420b3410d91e510254d1e19b8c9ea6731ce420353378e0e327298bc56121f13d4e2ce8f5302914b0e961875f26232a2c52c918714cd4b0e47d88f916d22d7c3ce92a58e0e4a465468a7b1c6629927a9c51f0b310d561aa8a3a96a72d4c7a95233860e0fdc1845223816e0c228fecb5b21ed47ee549875f120247965799222a3831d34724507d947228c42dc8a2c9fbb14848fd4bb5a3ca2a4a4b5ca3707924a2a290c50514d5065e058869f0d0619dc17081970a2e110c497852112d62ed4363931b20fa31848fe8517125e18aa5dac71b22ae0044898919b1f6a4c74478496b8a421a7c33b81970a2e24bc34191c124c63f72290c69f0cee065c28b892f088602c434182e100ee05e42909263176a4a44363930d18c217d40ca819f0eb61d5c95282c312d607949198065080601c496188fb11f2240c49f897d136a28dc51589fd147228c45098a3b1e860c9c12f8b9316be22ec0828ab7079e39647948cd0a523148428b8e490e0a1cbc9488c610bea0654202840723060c9c919806511f24da451b5291831e4a442039183064e019451b8a3111fa28ea5dac5211d0e1c145da4fdd9fba3a1a8fed1fd202209dc15f924b8c8a10128fec25726220af49258544a383145c4978fdd0d8e4c6c83e8c6122da151499b8674a2db1904743507da68e3af412392c09fbb1c6c33a4e87a36a1b1a5dad313123e35145dd875f160f2ffc52c498b99ae28c2290c61b18c24c340c7872d0ca9) (ReplayFast.packedGroup 6 0x17c9618013048a0aec143836d1a4f1d6c7114d1fa62a1e74150c8cf14b100f628e8e49125e4cd4009403b807a00ec693878f016200ec68f8f491c9200f41708e010542188468080109d6731c45044e238cee1d5a680c7591bed0a8668f82e101620eec01d803d1a020e0c7008f490b3e0dbc1b6813f1c9234842fa834d084a1a74973844923ce017425c83c1041a0a8403d91ed0e963c5442d92131222247c3c1879d24061b446d942a185421d2c78a80e124821512700cf491a42109447488f51d663d242fa8e009a03347c01e803b01620eec17087951a0249cc72f82dd22b134062128f491a423924711862121b20b746808010a1b323a447a8eb38d3a22c447287e50da211643828de49c473d2472485f5069a109434e92e70892127470082dd06f2093c0f380110eae131c30b885b0ed6151405b8e23143e289c50b8a2121fa3aca711ce23222e484c86c891f1c4a282a88bc9dd12ce2694547924f23ce445c89085bf071e03e43858ac4a1b3484c48f879d24061c1c0fb8a5708b22cb2711ca7b150248748ba4e019a4223a447791f51155347e01e803b1a3e349e2cc84b325cd347e17080b11a32349c01e803b01621a747ec859f06de1b2438b8d1e9a4f0b8405883ef007a347c3ac8d269a3f00f434e80b11fb2348445888ab084a0eec46e81f70cde23243e788bf16be00ec97885f511de1e74382821b065208b4159923e9a3326cc2ca8590986b1d4c2ca8d1e96074c848e58d1923350fbe16e8e22807b1a7c3418677007a0fbc01d80b107760b8461a8b0305ba09540f081e8960724bc58185f521b212cc2ca929d06f60df416f824d00be3a4c9b78e00a1b3348472486c521b223c446e88ef0e0a4e72581c7170c462c0c98d916d91e23aee9ae88aa986b19dc01e83ef007602c41dd82e1186a3aec2598595253a164475d85950bea4db41c0916d049a067c038805f274f05c405a536d85be0dac47888ef1dae4db4363516d9d7616541c0824d04a61b0402f8edb073605c4749916d0a893aee2cf836f0d9530d601d8677125e02c438b86190d8e498c12691cb07363a1a2c8c2dd0b212c0e31182df028e014c76d403d807a0eec1f780b1007645f4126859b028a166424982e1084a2c0c1bc8bf725be4a02581cae716060e641408c350cc63b3475d8010986b23c446e88b1115648040fb8c34807b02c41f7803b22fa093433b86c70d064a041f780b100761664249859b028a45f412686770d8e00f43418ae716060e6494888f6a74b0b043a052e3a60229327ccc75f11f6240447c8903178e21e45798b5f11764074907879d0cd632e474e829b0dba1dfc011899914ae3e6453d51e795122a3c9428a9487df0fbc34f4b0b8e3e4b8a1f7c6770d062c2c1f780b10076479a961c5f50c2e47de9618fdc87df02c401d82dd07de47dc310861924c60a828fbc2dd0b32397c6f3824923ed397e2cc859b0966364e09f805e96171a0c33b803b01620eec21292730bea3d24690859f1c9223c446e88e9027e0cb445588e5161623c44418863005e17d48688619058a23d4479876308b2364c48089031776378475e8af311763744288850f04be1a5c7948e5f0fb54e8e1d28794a73b0cdc6c3539b997219ac368928ca5072a2c5418a212506282a976c329008203d44935291849207a201dc51708921a7428b803b08914a369768a0ea50707dc836403b8a3e140c1dd803b11e223746a0c32d12cb35043b2403b81620eec341803b0a2e473c94e856721aa00fc91c844500ba016c3aa875105c24e7473f85170ace4e6c91c87550a061d441e081e123d24bac382937914921d7c47d890111f22bcc5af879f0d2a22f618a88ec8b272ffc51e403b8d06147c28b83bb084a111402d80e70f1e25942c988f10072006c46e803b065a1d9447d8b69174622f409081c111ed164e0588517253a48e422284b900ba016c3aa875107760b842c983c1273a39fa2c9c75506f6164c3274ebf91ae1aaa4b2c78f0a3e145c28184252506145c1dd878f253a02c421289b312ca3f749618bb50ebe23ec47c8b6916be4a44714c7071c43335c96b49658a2e111425c86830eaa1d343a880b105c20fbc3d886210541164612a8380877702c417082d70776164425f853f22a243b4714919c8b230eec28b80b105ae25949d185910a7a1dc43b58447060e1d5c02e81df041116461dd85170a8a035c9d280b112ca4e8c1708fd925e216447498965084a02c41dd8bef0a2e4e8c9d290f905c2151497885f51fb216444d980df1d7e111c02e8e4905ae18ac03d84ed242e38840f381df06f237f41c18a451b664a148fa8a0e9b6727444cc8a5712b627cc5058db32519388616b87570eda48fc71082c08b2317d428b8e490a8a035c87c82d70eb218843ab859111ca22f433284591d92227c5798cc521b116463ac89b30b214e961dd89650abe401406f82e10a2e4c5c05893a31fb2111c9788e4900ba12e430b93a5041237f481c53a585ae00441278379072e40e29d1c2d70cee1a0c22187570eda43ba9d0c2d7072e48228fdcfe1148925961dd80b112ca14f48fd869e9c0317d470051fb8d0633ae221919c92cb02c41dd851705c22fbc87c854501be035c67580b712ca1a7a7f0c6d1148d259628b82d70cee1a0c2218ebd21de43b412f832706f2092412688f111ca00bc431888311ea)) (q (ReplayFast.packedGroup 6 0x1884311926300262c2c2268017084a1a0c2b38047256e33247ee830b1d1e41ae090834a9fbb308c6da92a89993011c2b385f5233a3a3c1a38123268e288c5338c6513e918fe21291f686ab00ec25f85cf00be18fc31e836d25e62bf415085a305c2109415d87410e0a0d546644d0b8eb635b2664c6190c3617d495b924f0f3a24745c983650f0a0e0c906435586da4bcc01d863d097e173c02f82bb0e820aa415086190c7e2bf42fa85a305c21094341828719920d5495b927b121634c2664c03b097e173c02f836d25e60aec31e874105521a0c14387050c3217d4685839f1a3e4de257ec2a10076174c57e836d088217242d184251992188495d9263161629247ccc75f1d0323ec5c98d1986ca292a664c44125852bf6170803b0b12454482082d70ba60db422085c90a7e175429c82a1002e10947478afd0c424aec931871f16160aec122906b05620df41078383008e4a0c090922d1992292257ec36d007617242e98441054217d42d18425240e2bf49cf92751f322e5a150c36d083a006401d8587097e109454e8abf12524cd438292f300260a8468c913300b209dc3c885f29a33188c2fa85a3049a2b2c7ee879d1d02247a150c36d0076161c20e93351252004c31185d3157e454413a827304ee093429f8195153a1c142fa85a305c2101468c830b064e29347548d870541346652592a91222242c5dd8b5f0ebe1e74549436d807616242c284bf0b460b8421280b121c20db468c92e91596174c7118e9305be006c67f88f09a3312fc22284bf0b1243842c291510b923a4c82082df084a117c68c4e9385ba09241c04d1980e64aec749445f9c460b748b6436d80760b8405883bb0b0e168c2128d1906da1d4c16f91090d9623c4196824d22a24b4a1b6c4bf0b1243842c283811c4609348a8845e807700ec28e841b06da16628c4ca3914b629fc53484590bfe0b348c453678ac643e299fc55f0ca54bde071896ca5e7185c30d8012a54b0b5c3ab523ba6ce29ea88fc2d7072e0cfc7d550d991863514335920e9f570de414f84009d4b295c5058a2114ca3cc44f94d0b8d0610fc15cd1670572017a1b6c78f06d92fae3ac92a486db00ec20d841d007a43641b68beb0d3a17d428e8019002e0b842128fab2476113402d805d23f2342c752820926ca447c85e92fd00ca247c46192f2a4770b8401d80170a3a106c5f5841d007a0db486c8fab0d3a109491d876b249a4a9631086230f5e1c7c009524da5ee293291dcbeb0076147420d841d007a436434e9254a243293499f8a4a9f571a74890844d00b63eaa8f3ca35250a28ca890d3930ee2167c72a8ea4a1b31e3c5f5869d21b2113402e803b0a3a106c724912106da479c315807b2475479e1b68beb0d3a00ec20d841d007a436428e8e4922420064226805d041210946fe911f069a17d442d9213123e1e7490191ff118e2dd495250d980762fac28e841b1c9244842cf813f083a00f41b6869d05c2109421e805f242e18ac8ac82bf21b144863108d01002543663cc834d0d3a17d43158e1705ae43b41bc827322b1385e99f885a86db1e3c01d8beb06da106c28e861b0d3a385c926859e9c2f157c9c94b2b94aa496c531436d8076186c30b801317d6106c28e859f027e43641708f87083a4cd434e85f5003210941b686450c862cac226805d0412385c0e1912105ae0d041bc896d070602dc8f38a3f0a0a14c444693af96be303461087a1062e3d8a890c3c106f20d34161885b148a47fc51f8cf1117d385e15e81c11bfa1d0438291210f3a247c4489213265d2cae1a68017084a10f42a2805f057609143a087051656070c98b885b2242484c70b4b2ba2ce2cac980c74f06f10db620d851d0b3e04fc1a68f870c36185c009869d0bea10742129301249219643b5875705ae0db490b885b241a4cfe909930b923e4bf2980c0190abe10f432c805f04421ce43968e6a97d700ec20d851d17d6166292bd18321460c241818139067a038a851d0a32615380639c865497d700ec20d851d002e38045f5859f1c92495a97cc0b725354b8e2828a66a587109457e85f5240e49d497c939f0ebe3e6447d8b930f0a12bc3c15267a4f623e4933527b96be303497e8a5d0a4231da1aad2c30c36004c15e85f5241a101c8c1832706aa4b8c51b83c924f54b8e1aa875f1b0e23e46068707248149a665389ea97d72fac30c862124c600ec28e841b1c92004c20e803d1c02005c2cf90a3261e0b8458592e3084a49a4212875f11f62f1c5258a451fc219aa971c71f0d0611043d7874f267d2fae21282e10076380428e841b1c92107401e859f002e428c752816326022fac2fa92e297d717d45f58402a41b185c20282bd00252fae1938afd241a2faa980c441002e106c28e859f1d4a058c72490a3084a4b0c00993ad0bea4c048f253ad857a1012700d0d11c014e6e50c81f7140549069208a569c0300ec28e841b0b3e04fc70086191c9218840099263275933263af88fb11f22f1c559939b13e2332450f53ad8d3e10fc02f90f18e3e43c29d5d0ed06f14b7e96f83788573091415c53a9947e34cc4f34add95ba4d7652b88992483299491fc50518ed48ee00982c122b1436614f90d8a2b3138427687409c0300ec20d851d0b3e392420e803d1c021a7a88bd2fb1b0d436612282a92476017a700c13f0a3a10943418441087e) (ReplayFast.packedGroup 6 0x3cbc3ad937905ae493428f920d0ebe2d6c03587510a3a147c346820322d93cbe9bc924f1e5d495e3838da2a49f1d7c47c8c0d1c5229ec2ff92409c531d7c47c8b5f1c5149361cb82d705c60d342b8806b12be26744ea8a67141a2a445458a7d0b721c1c10d8dcf22ea233457986030c0a2da45c988d7124233343c28bb10dae0f0c1e7908106f22a940ae823510ce14d423e86ae80d71d7c4808af300d62b9c2cc859b027e19cc102820300be12248b6c8ab1b9e23a2035c75f12022bcc8d1923d120622ec47c8ab316be23ec5c98b690cce168c3c287811e3609bc03583c30f3e4afc3d08bb10e2618144e8899914ae282c552833104360c74434874708621b7a035cda711f22d7c4808af3072e0b5c3338aad06f2051c09f858f0ce645b42f98203093a096414480730846113c66e89d113321b7c728806a9c97257c4ce89d514ce28345488a8b144629f419482c50436373c8ba88cd11aa180c3028b9310a23964666831d0dae1b647255217891e01d28fbc48f0025369e02e8da6a347281c6e78a7aa2db197432f80731c5d347e9bc87bd1a3e3cbe5338a5915162ed48c34d1f8f7a347c16b803b1e5e2b9c8d191f69e5f1ef43af88fb1726347c16b939f0076168c3c283830eb647dc2d182d7002a147c0a385a11fba12d47974e219c1646d268fca4d22da38845458bb50e0e347a710d20111f22d7c710879b0e0e4d72903c5a1096a43b47eecbb306fe0a9c12c47bd9fba2b9c9038e7f09fe13f46f5813f00be1ef410286729743299c5068a59144627d419482c504362e82903cfdd15ce00ec8d18ddb05ae481a906d14b0eae1a3428e820311e1481e01d91f7a3ce1d5c346851d040623da8f3c65d2373197c47b51a395ce1d2c3a6874f0d1a16642cd813f23460814101805f09124cda8d1c90922420de41e1916da5162a5c3b088f916be4264526512185020f027eec5cb0b9e017c7ee87bd05ae0814877902f0ce615b40a38d97208213f41f947bd8f7a0f0c94450f191ba23c445590178662476a7eec03b0b96173c02f85a31bb63cbe87682d7040a43bc184868d064e02dc32e865f1e5e0f0c945876111f623e45b48b5f19da4afa797cbb3028e292469a801a9bb7291c9bc8ddb0e0e164a735c28106f9082e28e8013028a1682058c71f0f6500ee01d84bf0162113401d84bf01622c041054d0b84ee1e42611c3c914992bf6023935285c3173c324901700bd082e57e91b90836082c685851d0b42005c01d81690292063c05884bf0d06168c17084250f621ecc3a787050e5e39ac2039257064e308c3b2890115e6309c749cbff149d342e57e91b90836147410585a1002e00ec0b48149031e02c425f805f00321a0c33b85a305c210946858a9d157e1cbc13b84051cd5342e2d08169029201dc25f805f0b46109412e8e6b057e0a1c8c18d0a9cd74d1c5244d27a1da0b5c85e4c298c96101257ec0b1041600ec25f82e10d3a2bf422287b1003243841dd822102d20514009805f0e3e0aec7354afd8162082c01d84bf253a111428e85a102d2017c6938c2915f9349e16b8d269bb72bcc480920114912f6e10d8a0295fb02c433b929d007612fc10584450a3a16840b4805f25c21a0c2d182e1084a4adc57e8bdb0e0a3a4c4668af316d224049008dda9d272ffc52c8cff149d2f6e058803b097e082c28e85a102d217cc02f81450832168c1708bdb1c46004c12282b1050e083c1c18785122235145dd920126922a4a711c4fd25d52f6e39c82bb25652bf625f85f300be1ef615f9167080a10040e083488163082c17080b11dfe02c4105803b097e1a7497380171fb217242e991510a7e175428b85a305c210942d087bd15fa052403c807724c61c94808924c95fb0d3457e8e1717b6485a70bd19d05ae09d49d54bdb948a216c9098e17122217fc6bf8a7a95fb0afc8b3840508020d0c70f47bd81621a747ec85170416168401d84bf22364b9c2e4915105c22a7455f93350e0a1c6439782770026063c57e40b181621a7a22fc71715390eee38e87b2816300ec2e9844107760b8422f80b10d0619dc8a8820b097e168c3d8874f21c2051c3de824903d20de4107838317b63b64664ca9114b2283422c8785228a242a5edc8fb12022e4c579878516732f6c52d47bd9156239447888dd26b61ef222fc69f0076174c8a88517097e168c17086770d06110405883bb16722fac664939f08be1d3c1bc83830f0a24446a28bbb24022a4c52c8cdf151533262e491510d96163c749904106fa0b7c9b688f30bfe23ba5f5c2bf22ce0a1a59cc4410b92454428b84bf0492093422f90e1028e23c447488dd11e623bc19685ff1e5d117e22f82df1c452c0634e844c9253459c1be42a197fe116459c420b854200ec25f82e125ce2fac01d82a10d3a12fc22685c90ba6454429f85d50a724b9c00c85890bea0b842128e9712522c0412e820b271e2f34926420ba242082c03282bf050e48941c191e6960317d42d1834d21c2410416b924f1c2e459c78a91a2925300ec150869d097e11342e4915122364b9c1708a9d157e24a4382872f04ee18ac0ca8afd880a4c4c31fc91f06db35142c94355874a2c02150c36d06aa2bf4150863e86db00ec1aa85cd15960db4310862324c643c4009463f8bea31349334355807612fc57e83550be605d40b7817305420db42fa85a30c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2332950ccc92513388452d4cc988b231dc34b850517b52c462d18b11199147666a28cc496231d7c47d8b1117261e148b74c9f8c4618848ec4ab7993e0f0c1ec8ab6a3b70f841ef800f242d2ade5248a970eca476c48089fb15e60eec55b4c9f8cbe19743a587b10c42188c6fb87af030637b40078705065a327a93dc4991a4147660398674a04f1d7c8ec88f9181a23ec5c98bdb204e3f02929c42300e547663af88fb12022e4c5798697204f45bc3c284591c43293c2dc8a528b1b0cb41628cfa83b31634035803b0d1a07641018e2107be0f641f090271db73b6c5735027a02e19d2710c03b0d1a0764101820505ae163403591d921da0e5c03590270702096471092530962167a813c147028a0dbc80b82210cea1c7c03982b109121ce481351d985ae3f741bc8147027e096480b805f24a601cc244925883b300ec346858d00d6242493d820703b24aca1ddc2c5142e211c4fd41d9840e005448481d907be0f641b492170582476438e84dd0e8107660ec82dd070204fc0a291212506004431083baa5071c7c15e82b0a4f72424035827b0502080435b901724f6485e1e183df07c23eba80bd21724bd3ebe7d78fb5202e060a93dc9090d6e2c0c1bc927b03361d3c8ac8df70f5e3ebc7da80130e0a0cc464f51dba3b627fa927c62115fd45be22c8a5a9623240457988fb17261e146628a0e8b1b00ec34685a300d62c44548916f040a080c2c6838321da0e5c25d8e210f0a24446a2924f07be0f841608ab10e3a1d02927d2b700d545be0358909249e081c8a8924d22dd493e484806b04f60a0410092a1174e4a2435b83df07c23eba588c03b0d1a01ac9418205040616348768397097612d4710875f12022bcc95b83df07c20b043a0870516221c74957924ea56f0b5c1c081470b1205143d987050e3e1c746388fb48b1b0b5c7ee813f0b12163402f875709764adc1ef83d90f4e4e9295bc3790f661c7c12c528380d6242494192a1040e45448b7c2dd256605d4742805f07b212ec1c08b0b0b1205148b787b2a5670b741bf8379027e0f7c1ec923700be0b0438e84fb0e814a86484806b04f60a041008da70d6e4a241e183df07c243c4009871d091e1d0426f849ea5132424581858924f54a0e4848619249a09ec14086b71dae49ec1e183df07c22e9c7da91db030549ee1bc874f0f6101ae0358fcd9f9a1e3a93ac51f23bd445e54b9116a4d72b2c3c7526796be4bba35bc2df0d6d49662308422a40f4a845104c1d983a1e7a8e3d1510a913ee616b8147240e2b9a735c5970d51258628e859b0b3204fc244805e8b2f168c23985988b2b051c573904106f616848a8924d02ea161625a85f280d700ec03585850cb6452c6cd919b12c2196c8a58d9b233605142ca85911cd516561e1922e8b0b01ac32d8d9b229600ec2cb8595156205140d085911f720b5c5d990410b093ee60d08e6b8d1a2c0e4848e6b040d16562cb806b0cb600ec2ca82d70d1a08141018b031cce16161d090ed2396123439684c50eb616143ab4b038bea196c6cd914b0026003c93583c30ebe23e45af8b03027e0e845d94ba1867a46c22cac65b1b36452c4bd859495fb4ad498445958bea2afc36386cb0e0a165457e81a1212616449b6838095fb17d4008800f03064e74455459780d6196c6cd914b0076165c5588afd12c30b5c346820312c12bf632d914b1b362ac434681450cb607ac4848abf0d963ee4246820700be496416e8591239a45fc8e383d703262bf45d0525992123ee4103805f05ba05d41bf4fb9850208041bf82df11e12ac60078fae8b2f01ac32d803b15621a34102820305ae165c4b0d2590a3a147c03845978cb6366c16b914b16d6004c00788831156239401784590ebe23ec48088f916d221e45af8c0d179e499c281851718ee3ccc7dc801b0bfe1c1438984a7206e1b148e587c5249a165c1d0888b12c211bc02090c5037a03640bb52678026196c5fe917d249a363c81b85ff1605498e2828db8956301ac32d8d9b229600ec32d875f15621a327dcc90115e63ee2558c90115e6242455f86c70d961c145b183c324c62ac40a28e298eaa0e02558c48d1212498c0a28e290b362ac485785f2a4c70044927c00f1f7722ac7dd88e49b371c6c6cd524d8b964b328a5c4930e321b12714c1451cd6442a035c06b26f137161ea93ac80d701ac2fa8b5b14b22a2c3838d1f9b8a2ffa5adc5f50ebe240447c8af316be30343ce87a117e61c1c4e8895b14ae282c7e884591c1e347c63b4add95ba4c423dec38f0f0901ae9bc87bd00d6145c01d8e2916b622848a882050d1a197432f88e90e0e49348a548a18a8222842a4524d8ba24544102868d21de197432f8327193f327c4724e299c5229645458a7d241b1c1c8b6c8cf19ad38a63af88f9181a2d7c4808af31c5227444ad8a57141629ec5eb85ff08b22f3c7078c771fa2347e0c48511032d2d6e16b8517002a051c57380d7240e1744102919c906f41048a842b78fc620dc15b4ab198c20df414091508f7b01ac28b803b0c5e17245c18ae70b3215042a48561016e32645ad87bd13ba26945478a1114ba27e422c833b00821d94480890310f22bcc5df846f08da1a4c8de810f099e12940798ab109f12d6e8a5868d040a080c2f6848911e11ef616b875b1d8e1d5c3b4865d0cbe24044749395115501ae01d87bd1a3e) (ReplayFast.packedGroup 6 0x4912a09c24d28122afc47749db817e276aa08d30f10b9503e37885d915921e4aa06c66d13b619aaa05cc992375502612686b6a80f051c03a54059a8a1ee2a01c7470a5d329657c8ca4915f243c8bf45c7809622bc2e34ca5865a3292a00c25503d14ffe0b5816d06094ff604c80ca8c631d0431886c8a7f71c2457c53f994d6148494a51ad9e8246b45604f4f8e163d3a9a9c6e726a54a4616e9290a7ef4ed48cd88ef04a61ada9fac2dd06fd4db62e6878f0e664db45f04f5983423d621afc35f06f54fce16281f70652373c9f8d09d11994fbe153837aa7db0b1c6104e658732459c9268e64a7d712149f584c49fe30af438d8ff0a7d71c9c27753e991aa4f9e4288322a7cb174c62f8eef0f1e2f846f1816723762172804c56120114f8e64c885ca7c31bf41d78796a06f004c81b53dfa2ce0f54202509d978e2f2c84e53dd802a038a9edce2514ad328e4168867207a328a9ecd23f147930ae1758c2aa7af28c41638a1ca7ab17fc5295287831e4b02043c087010618e2113c947137a295c383879d044e4a1a9e9c26b0f054f4622c85a322a2097c74d891f123a248c5fa8d45172622ec5ff855b0f0a18d4389817d21994f3e5e38b9319aa3c329e6cbf51a8a1a5c7e893cb95f2156a9e4c1891c1d3ef604380811f794f1e22c8ec8a78b459c7bc4481a47e296220bc435178e2e4c59290ff206a32d40f88c910fb621f47a0848111da0b2c3df8453082d4f0e0f88240a7830bac2984f0d9fbe3c3295dc4ff25752a863778aa120694efe4668bfea77b1b447384cc38a6a14b40638cc2a777145c2a053b994420e2451a4fdf8dba3f7a9dbcfd910b933c61638cf0a76b198c8a593b3a7660042649c1eb19254ece38d931aa76328c46b98a1ca75b141450c53ab838210229cfc661092a243a9ceca8714b631fc5345379827e493459b936d82da19529a9c48d1365417600d85b911e5165616f859520ba003a9a8c661092a452c6cd820aa247448c02f5349827e1682880c2d72202017a9a3c6631b3600422c5c7510b164b8293ac4ff24e94cde5588145263b410455b4ecd8cc60b74766531185be1652977c71108ba1a4a1afc3d507ae2ac20c3cbc710aa3b843ef8ac310622a940c3835f03aa0d72035c06b0d3d45fe8a8917ea5d7445c02f52e99d3628c2973c06514654b4e0078fb4a59b18d431981810fc6221c27b8437095219aa786cfe51e193f8e2e18fe2a58743b416b8f7986f60de409f928a851b3de43cf828d052e08b295dc6e7007649d248dc66112354ade10c87130d294ace257866aa55f086c118528b849a017a93ac6e7091a48be2e584c498df2e4c5e386db18de19aa8fec037006a1a5a736c7131cd9477e2568780996b0e4465a50dd8b7a43726abc4251aae00ea8e3c2751a11462e2e1909f0f0943fe21b86db0cd51346269847c844f1e7448e88d71726247c4618d771a863a746638b13095609ac0b084d1044e11f27e7cf850eaa165a7c2cbc7172635ea7c1c18f1e7b058c0e14f3790e210e2797c88b21fd376e3888f3c994307dc6a1459791ae2e4c6bf859716252cd627f805e8d031c1c51a406b80d61a047c2806b14992b3e03c861b1bd5084646d892080d71a0433f86f500d62b3c59a865b0d1a08141018acb22660844246905a966b2cd47c18680966b1a0437a806b189a3cdc5144acf8d022bb437a806b0cfe2b3c37a865b0d1a1e3c7c7828115952b3e8fe8ace95db1bd42e6878e9537145c54d496b82d21682455cbcb1726223c59786cf15d91a06340867f12d6196c37188ab166a1a341028203226612548c5927511dd2cd654a8a3b0dc6196c33f8a27058e0e243468a931422289c19b81eb166922ae4b586e30cb61a0433f8ddb0d1a08141019133092a22ac79788f0915719fc6ed896b0dc6196c34682050d02080c89984951f9e1d6c98e88ab0a3e328288bc51701be471a7e7c8a71e5f147c16d91de9bb71a044b586e30cb6376c7978a5888df1f14445846e9e5f28dc51182c715220e24506821b07920ca47698849109a2154579835b046a1b1c38284590d31376e340896b0dc619fc6ed4ed987120b1c1ad4e4b84323f3a6edced911f22d7c725865b1bb62aaa725ced912022bcc32d89fd04361a546edc70512f61b1a237c46d08de129427c4c9f8c261e8a4b5c96b26f12e4628b85c9262d25ae340896a96b70cc44fe467f8cfe00ea567ce1b151628345118a370652373c10d83c9159d2cde8be859d0eaa1aec1bf4b1187322b7613c83788d0301ac34086cf0dc61be437b8bed0e6a1ccc09f8b11166e2b7455683c326f22d6c9454adda2ce04fc5c881a107aa2b7428b91510b3e41cc009849895bb17d456e9378966f459c09f8c9f05ae46748779245155a05ac19383c30caa4de49459267166d327e09f8ab7193e39fc7974c9f97220f0c2d1816f249a1024193922f193e1d847254c9f91f624045c98af30f0248f25c8c401080a06ec1a44b1196222e448ce90ef01b20d2a5c8c5f51492445c5264b11827e1ccc3678ab71bb60b5c876919d248a2ecc0b583c30caa4a2c9cf875f1b6a23e43c08b5f24ce4afc2dc8a80956f45446304679956e19e43a587b10c322c441cb902f155a387c9a84b118e961ec455b865f0cba1d4c3a886190bea327c0a3837b07062c4445090271522283452c8a7d14ce116466285b91722)) (q (ReplayFast.packedGroup 6 0x1e143c0942718ba1b3c2788b0a893f0f0c1ed8fae889718643af88fb1726145c31084610896228488b87ef0b46161c5f6868d0f0a127c3a9865f070635ac47b444b8ebe145c22542fd8a2e186432d87170dc61b1c4b982fc95db1d7c48088f915e630346648a3c889723ec5c98a97255250bc70d85a30efe46dc50a42fd914225ea12ec69f0cfe01ac12e86f515da342c625878f0f22511c56585d70bb209f414085010d1a1d043a587510cba1c7c3d88cef0932420a12ec69f0cfe01ac12e87b10e961d343d987050e4e1cb438f872f0e2e1c74346926908961ecc38e87170e3e1c143a682fd1ef6493464e8c3105023fa27bdc59b0caa16160c7816325810bf60f5874d0ebe23ec5c98c9d1ef616141c183ab05fa1e1420385a3250e166a2c2c40508020cf470f859b0b4205bc2c24f7b8ebe23ec5e58b931c363b5c96b8f7b0f0a0bb42dc8a189ef70e0c7bd8c5ca4d33ae4225868d0fde1d7c47d8b93193a49a4630885d0a8247c464c818f284149a62d185d50ba234c46778f7b880a4e042004eb98b922e0c42e86551a23063c8f84c9d8ebe327451e47ef840a4544450425d84ba112e51c8eb9141d0976035869f0cfe1fcc12e844b0fde0f741ed8d110e9a147428f916b249e229c7da8eb993061d7a688cc311cfe166427f84fd288130c692685cf0b961be415f8ba719dd1fbe618862f0cfe1fcc1e187990ae21d7c48088f910f22bcc5598c0d147a50ec68887ef216e166c0cc83e305122a64a2e8fbb17fe47f466492630e12062c30a4d11a49a1be4102868d17fe1d2c6884c3187861d7c70d8ed711f22acc47d8eb91f751fbe396871f0caa064c1f1444b84ba01ac1e1869f0cfe159c3af890115e6112c3f987ef07ba0f6c7bd874d0e9e49a42cd859923e247dc5518205040630c482e813d001e4a06242805e98630b8c3af88fb17261e146188383064e507a934c74f0e9a0b8c3af88fb1726168c6d38785070630c41938ec7283e46c48f89221896a1682618c75f120221e4a1d8c310ebe23ec5c987810f0a09bc47c8ab316d2517436b8fbb213e33ec16690be9f7728b45ed8ed29ef7493c3d6800f0022004c3828fba8fdf0f0c54c87ee889719fc3af88f9156623ec1e1844b2442386c76b926920fa3dec18e821b13f549a63af88f915663b5c70d83db07ba23ec5c980470f021e143678c5d0e3a42dc2cc84dd0e82482c1fa91051d7242aa910cb93152e4884954444b8ebe23e455988fb1726011c2d18da70f021e1495486cf07ba0f6c70d8ed718ba1c7492790b70e961a3410380150896168426e874124160fd48828cfb21572f6c9344c5d83060e2489847f38e2e1b8ca35425d87861a7c33f85230a2e51b42e485d522a2174412e8a39141e296c22c821b066242ac662425d80d61a7c33f8bed28de168c3af88fb1202240c5c98bcb10f222eca1d878507061fcc102868d25a21d2c32f87ad04ba4a023f9c5a30f0a0e0c3c08bed28de097c9d892a9057e0f741ed8e1b1dae33bc9a0924f25621d2c27884dd0d1a509c31c85a103d618040d28159089610240488349020a06ac40787f31586032c36b8c5d144151be38b946aa44341f47bd8a190b7228727bdc855115648843a88f7aa8db318442e819923e151ae32d92310d8e51a6496868ca8430474203431386261a5a029d4211cc604fc029542184a61c7c1ef8d9b28421b2243ecbc71726235c43e496b8926518c4b58aae915f124c4574d0b8e2e1b9468587aca8cf299c28288ed1136205445c899d14fa16e46f08dd108ba18d47b18d0502fa270aa32c5110c022bc2a31ce63229551860cc912e960f1c14583545f97fe295aa2eca6521371d7c84d8a34930723e4559890115e623ec1988982a8b71c2434b82cd11da143c2888af915e218047074ca592c61ecc1e18ca4a8b30cdc4bb543b9f7a26f2a15c2cf05a203e44eb50d38022004c4584faf801e3eba49cd0d115961bf4869487d9afe3a7466386d11a860094255838302c209ac1bc8c91046a21f435589390d594d76a278a54906f162441b4abd8ebe23e460688fb17264d7455e9289289e50eca15545795e21a5aa2ac01709314e7634b8319184148ee91d8a8c957b29145238b93178e35fc4b189a113b229a452d939d144a1b5455e54539afe2912a28c5cd2889513e91f8a62a89b293c6788a16a89728ac90d8c76a8931c1438f8011001e004c7dd544780f201ec38e83e30f6533be960801319dd5116a22874d1c2151163d694438e4e1e3aa20d1f7093150fe51c8a6919971414665452b8a5619baa1ec36523ba48eca1dca3f2282290aa1cc77f26673f849994d198b463462a1bc1bf0ca9363e0088d8ea86b1884a19c6230ce9014e029874f1bed50c63af8a4b285f23ec5c9942d945249ae9628782a25f145c2cd91f10a913e8e7d186210a0144a602d805d22513e8e38b87ad0f661d2c897914b1f45342e685926aa85748fc534403d8cc2125401e4dd38ea2051c6e986b6a8530f7c1f08674a84f18cc9d8542591f62e4c9548a4aa8471b1c3a983809a17016438b874b1a1644faa10c74b186a1ec288bc059222d507600780132839507e3a78304a5070f6c941541d803648fc472541b8f02292aa0cc3dd0c461eca48dc51d123544a6990912900bd505e1f092370026003c00d51298e96123489447ef94521fbc4ff54158412) (ReplayFast.packedGroup 6 0x11646084d779aee3bac7e7ca2d145628c483e8ea29dd73bac4a389bd14a6293c9ea8dd51d353bae7758f0d940e298422c8505204d3bae775891d185d3bae15a900708b237966178d4f9a9e33126bbc06b0d3a255c4ca8a55139a28cc53c91dd23c2513c44d8bf5172622e448f8dd11829089e889932d044e2a5493291f3254d089e889932d00d61a746bb822714ba28ec5478ea7150211644ee89a512ce284474c8de5059a233457984330852204c5e38b930a223da42df91ae96e33f3c466422780d61a74996911316e235dc28b8571044e3bac51a895b1332274453d85ff10f64f4403293670bfe116450589d11332256c4f98db3210e10cc45f890b1dc23c347f28bd71922247c5fa8d450ab64adc07987e29dd715c403591130d3a4cb46bb82270e0e3bac4679312844f4f541134eeb8e0e01ac34e932d222635dc4c5870700ca0cfc7e793be93172ffc579892113152dc6889932d16e22a545348a5b24ca47cc6ac4d77951248d45194b7180d61a74996911316e12c8602083c9065e2c825b8d2bf16e2295c52e8a551c424e049ea8d7696e32dc4544937d23c235625b8c43516e23bac53d923b1d4717fc56d4b71a3d62dc475152bf94c228b44a589c11312293c5318a6b26ee17fc66b887b123a4f3c95f4de58da23a746f288bf0e0e2ca474c53bd886a47fa889d32d00d61a7483f8d118a2e17245c1855f267e34442a2507fa84247949de911325ea2ffc4668af3178e41fca138505086a50744095427879228b2a10d1e5277a2d04889ca0114ae293c51585052226373a5a0cb4117fd50761668a32a83728b45ed82cd064a153c40953bda6ee4e0434087070a0a11648138a0aa57f2ffc4668af3178e24843cf92bf086a3a8a9c3d0fd144d4e0652b870714b94df69018a88a6ef29943838a6aa65b01ac34e87591dfe493c3d687050e3e1c9c01d932d0a2e51b42d185d10baa33bc1ee8a4b268f0db44888364a65b01ac3ac87ad0e3e1c149278eff0d3a4c44382932d059a28a2996d33d0b27204c5798592a6230f7412e8011001e004c47288b111d24ef400d52d78e961eb2960d24d1ef54ace28b85d31c214ac637f85d70f1d4a86382871d17fe2dac12e8af312021d941938333080e06d44fb4e799cf21eca943c4ff0b9639fa934c4ff2305491e1948a22a27b166489e85a0a42f03d4197832093b7031c4ed51d387b60f745584dc78b72371a380c70104021a32894c2050d1943962738498a0b3016c24c4d6d803219746b6456b931227042b5448f80f2005c24781490b413fa6140816700bd3f3625592b297f72fec4854e798b9251b2735d24d0b35348e3908e7899974934885859899934c6c996807295b3124c48748959cd61e0233cc2af07ba127e89880130022003c665801a877b2b1c13b83bc85fb123456c425d87b60f745b541d980f601e41f1406b80d61a7c33f825d14b2127c7e68a91112a17d430c8ded05fa29f41ef805314ce48fc2dc86791a46076244ac06b0d3e127c7e6825d112a485c7e6865b0e2e1b8c66448958d3e097452c806b093e11647e68a91141a1c7492790b70e9625ac0ec86cf17da331409f88cd0b362e4c44a4cc9a1ca4d443638ab104aa420a24fc25d0d3e01ac66486210c3237b438f849f0dea1e3c3c88acb0bae09f4923449f8d3e097452c806b199211646f682890c32188c31085f5146e283433f8a91059a331452488cd11a62e4c45d946707b6145c24f88a10b463fa2664c25d1992299c52c8a0d08b2141451b9027859a3ae610d905899934f9412e806b0d3e19fc28b8a3714b228345488cc908b2331452488cd17963aec55883dd28321ec4393872d0e963ae434681eb0fde288c1948b2e9d771c7c1ed87b299930974548806b0d3e19fc28b8a59141a01e4927912f0e96168c2e485d508b22fb4662868d119a1fbc9c3425d8d3e01ac12e8fcd1d7617d431086230c320bf43af890111f22bcc60691d3225207645f68727027e33241ef8ad50706409a664c0110026003c66488e4a3a71b8c029934728390bf603586190c4618847e6867f0a2e0bf489481d90df22fb48a8899b10ba036c2b7512980d63f3433f874b0cf237dc8e94fcd8dea3f3275dc69f04ba01ac75d9129242f49a40ec86f717da1c9c6cb813f0f661eb490b92370e9e43b481d526980d619fc3a5865d0cbe19e46fb908323a544a6035869f04ba3aec38e924f0f6642dc3a583d903b21d7c3678bed11f604fc5c9859b0b46506a75dc65b0e2e1b8c87293510d8e112c12a9083001e3aea841c3e100e23ebe28f931098630f64a144afd8df22fb409f8ab68897196c8a5425d8d3e01ac12e86210c46186422586f50f1e1e4456585d704fa14043af874112022bcca24444b80d6097430c869f0c4618842fa867f08961d7c47c8c0d15fa1d7c47c8c0d2896240457988fb17262bb46188faf1f464a847f4c2bd0f0a1e041c186cf080a1004585833d0a02016c0e24faf87b63e8e00789831f6930c63af88f9181a240c45d890115e623ec5c992a118613a1e32d87170dc644a47d186c726363a1c8088d6b9616095a225c44b141e4ddc52d444b8a2e186431186210bea1d7c47d8903172622ec225849f1142445c3f791510ba22fb415f83a90a020a1c9be8740893f145c24f8c310b4621742a0856f023a046c06d8c9d880e100c15f83be9863))) (q (q (ReplayFast.packedGroup 6 0x19e63bd85651c36285433c8d718656279a33cd2c513ce0314177884110762bcc821944c837706ec3ac8d3b161e3bfc927871f0eea0c9c6b8833f04ba0f748738679001e004c898801110763ed44bb88b09ae3292c0dd8eff0eb22c3c69d8775064e0f0c3828c19287a2444485884b1a8a3eec2828c21059a246663889fc837724640dd8a4297f74c4c182830723f23fa25c7c28100bd246695e81bb83764ce45fd83270686246453f8a7914622a0450e8a07243a25dc1e48b8f1da5246648c8d710b723d4a5fdc1bb267234ec5fd8a7f14f229845188a1d27ae141477b8815119a24449d89289208714144098ae5086a2ffc8e1866b0e0a410a8c4c6cf0e752fee0dd9339270a1d342cd8bfb26da3a8a5fdc12917f63a8e8c48a9497f7386c48c932d1d463f3c1e48bfb1ae53a8e7518a1ea70b34ec3ba536d8b72246299ccd3b167e0cfc3a6877b0b3616642b491f12306123425b84b1090a1cec3a282a50e494c4e053816501c547c6a0f811b23e206642014aef85861d1c57783049d473a8c50b41bb83764c4a996ca890a42434c52e5297886a4a5a989ca43257b28a451f8a4b149a0f245eb8a45128626e46ea4fcf9f9e28ca89ec4c3227906ee0dd907ea363398c2f9913d89761d127a9ce1b1232019490d8a1324da2dbc4f24d71952a4bd470d89631342276450791f3144a0ca4640491980ca28b20ddc9191a76011c0dd834325b906ee6d3877b0eea15a43a5874d037617cca3191cb096a1c6c2d0913d0b0a078c08f41bb837605d40b984030812047c82f82bd1ae1246669d833f12321dea684c3ab02e6507a48ccd3b167e1d3c3a6874b067e369c2d180470ad246c402d86e7096a0bf4a319133266a1b2c2d0913d0e0a00542c28d09217a047c1c180b712323d4c786ca311e1a294a7a9cced111a2d7c5948cd71ea543e68f99308923329a4516891914d534ee0c38d3b1a9b061c87c94511a99434e21a92949b5f286450f8089142d02ce05992ec9a9b434c0c3806b21f22c3c77f82af0eb2342c6268047288a175c2ec83e31b5e064c0cc92ed01ce35343b892bc9a9b35343bb52ed802e147c87285a0a46b059c0b68deb0b3a137432a50f980d61a7487c51af9f1e4ac482d50f9830e43e49b68cf4a1f3061c86992e7245243e403285a3243628ac5188eef08b217fc3408da29be3289c52e8a110a4237c287cd22900ca28b45158ea31461434e0c3908998022b2c8b950879e9a2ffa7a9cbff14b93bae07a800c9bcb10d47fd4d7780e201d40398cee9acf145c2e48d118abe15025fcc4590a0a2d0610d83bc93172fe4349496f886a297229bc27b04fa0c221abc05b00ba12342e58ccb1ea50bee1668dc6844f003c8694187844e01ac60c80470d3a061c52e8a3b05f6344422c9229142214ac74c82cd043627e446a832f01ea14da17dc06b0d3a089c60c8187151228ec52e8a1114d60bec95d852106ae48d451343578a4229ac54492a714990bee03582271832061c5358a95150216e452e869d151210d451d82cd27f1061e03581871472296c17d8d1108b229fc6f28a0e85f7061c534806b0d3a2a1c52d8a39044e0bec95d850506ae444c5254357944a4a3416391ae85f746240c3c22700d630640c38d1105f61a741ab89fd145628c422c85ff1a9e3aa21abc04700ca14ac51e89ff08b20f244f382cd065e0d5c521452b81ba0d042b1896e85f701ac11381871a22306434e82fb14aa28cc5048a7908b2019420b89f107924e1217dc06b044e061c6888c1905f628045298a2b00ca105c4f483c9043603d41978c2f1aa20c8a17dc06b030e344428b869d05f624fc4da89fd12fa28c44c584590bfe1c4c2958a1324da2d044f285631c360ca46628d179ace23325a0c5ff08b2010419a9087117e242c40f8cd51dc2396414e82328a5711644fe841713ca11ae8448cc485f701ac11381871a223064032841708b211ac4f08a070bfe0bec617446b88b211ac1e4821b198a03d419793e888d711646f289ee882f145c78a80dd0ac643e49c79150830f01ac6bb869d030e28cc34e8a630a0a295422c8a090792086c1de89f11bea29121decca901ea0cbc9f388a2830f01ac1138d77082e0ef45148a3d147e1a8421a85051c36061c40a91c30aca2444278846b25510ef61138d77082e28a403582271aee105c51e83c908b228fc99e8b410e0a0ef429589e116430b34848452b886a2c844f343bd868215947758c090e960ef42e781bd0ca5105e03592bb0d4215c4295893f136a27f4516921b12fa28ac22c8c0b254e284c20b8d16a54f0cfc8c18c928a5701ac95d86a122264a9c5008a4f289a285c45f890b10760b1c1c481f71ae614ac17952a79c3637d40c3c459257e10d42828c0b254e30840c3888d174627ea95fca0317b628649cd92ed13d537d60238343038215940928657220a067499c41878a0a10d46fa887510e62f1c5b48ef7165230346028cd50cd6346c4bc89b117fe4adc63b85c30efe1e6c0c352a793c6278491ac2c703ee46be61088bf1649444e023833f2306401c77589e91402293c07a8505059a086c81f902ca04f10d45905007838215940929105033a100a775c4591dd6401c2829427198a235457988511242506c74d4eeb9926409c5014c93886a2f9c1618c21117e22345928c930a612f9e21a8305060602dc0f58be69823) (ReplayFast.packedGroup 6 0x47c26fac05926f1302e22e8c0a856f37d433c4085810a0ada7d5c3d51f553f7616b8fdc85c3172c170478d8f1a3fd28a4c05d2291450e02c9142a0770b5c81d496b8c4225aa88fc3d5223d2fae02e8bea9c2f017470b52358a7e4e2a633c1a118cd47a616e91e89b9716946e5493d858e24f28c7c6fd202144d6163931ea227145c89a4eb78cc63ada380c65f0e0144362e993ba89a31284268510985c648b287ac2d9231d43ae03d910c88fb128423e50a78a7e43d27ebc2d722113f0e20d90a6809b0a140264f8f858e16e47e18d729dd73bd48aa8b4519221f8c735c70b043e1a52225c6e3089538168aa86e1281935b69548cf59222386c40a4c5d99f62922059c4351479002e0058d3b01663bbc2e68c5c8167002c62690890166173467a878f1c0a48d45f04cd39f1e1bd412e878f0cba2b2c140827d1bde473c3a24c5d8bae17645658be10f2209f4569c7451cea1402059c00b01663134514908900c906ee2b487728167002c62690891a761d645878eff055e0f8c0cc80b30ea206ec12ed2b10dea306a0ddce1b147e29145fd8a3c8167493c6858e110b4235b42eb85d9016612645f0801908423f5c3c8400d95ea1a62005c1bb1a760034005833f04ba19e459f874b0e9a1d3c56991830b96166494e8b21896e1a1a569c303060a08149898e6a8ffb28b453589eb149e280c5ed80f508b240b49ac884c8b8f14446694385840643aa12ecd3b03760034005833f1c762cfc99c874b1a122fb42f984bf0d0d002e00681bb1a7615c470d800b0c5e19e43fe8a3912c627645348a2513ee0cac07a825d152a4bd47208ad310920e141c38b6919064cbc25585c68ffb34ec7c88d3b18ba19e470d8b211dd626d4516897d2436284c4f288ed018a0cac07a87fd1092226c0878c452056325c2ac90210fc6086c22c80449dd734ec33c8c5d16423bac2828e1b2226278c47680f51136156422c8a16a2270e242828d3b0cf20f2456990e791da23344f48459216733144f04ad3818a0cac5694eeb9c36252c4e089891432509c532937713d60e246e4832b1092212c5e5885511da247c8148b2f1db2143c3d181cf047618443098aa696432c8451d4c5d8cf2386c3ac8f8721663aec3ba924f0022003c62e8013064e439c862801b1dd62392005c00b001a3a8c12ec7591dfe493c12e400b837634ec7c88d3b001a386c00591131462486c51d8a350bfe3c02889cd3b001a386c005806492bb21246e4400b8eb23bfc75d8775249e0f74193834318ba004c8738011001e431482e800b0035003652581bb12ba00348898d3b258a28a452683c917f328fc4f38a3d17f227fa962c56506821dea889c7591f0e1eb415782f907c53cf632a8f3d0b3900364ae800d03753e4632d86e30d0e1a2494e8f90801b34ec70d91130e961d3499681e301564db45148a3f13ce28f450a92c501ea0cac006536d8aca011c09081bd036e2fb40a48687002e4a746278598a65b1d343a5859b0b42493494e93118df21a1a889ce1b0eea1dcc1938565145228fc4f38a3d142a4b14775504396362fb413d874492bb292c988895d037634ec83f9043146228ec2ff93971686512a821cd3b03764c444ae907f147e410c28282cd265941fe32d86e30d0e1a2494e8205040644ca821d1130b721d4c32d865d0cbe410c83f878511ee0d041c180cf06094c464ae9310a65b2a0454f9396a6230194514495d9a7625746f5c759164e377a4aeca2903764b1470d87591a763064587871f0e3a3bfc1f181991ada1d44281851f0a3a352c0388b1904020b043a286cf0dee37ac2d1895ca52f080c58c5227a66a24b436551138b7229342828b7f185d41fe4f38505149a17fc6585043859a24444858b5f272e148440a4f6d83d63db27f4c16f03450be677f87591a761dd4587871d0e3e306411182f90ea21d5428f851d00e2080c58d922703d10be60cc92a30b36168425a84990cba1d5c17c868a9adb166c2d084b509324bb46b641bb837629a451c8d3b150e296c1668bfa9e9b10d494246798aca25420ddcd3b0cf20c9c7f481bb067e0d0c70d8f4d1466287c4f88a5501ea0e240064f4d9c363d3490d8a1313fa27944ac8a2a9e9b141461088ed1e9a22fc41d88731136233483f90ff17ca50ec7f78b45208640045008b3d142d06ee5148a450cf206ec7f48d3b0a0a444c1a08e1b11da23348218a3ca2270c9c69d8ddf22264a5a95ec7450e861ba439241bb837619e47f48d3b0aca4a5c19392bd22272c841e49112a57b0c9c7c383c322270b3483fc50522213fa65318a3f067e0d0c70d92bf149d19e60dd8d3b0ef6159433c89e5243628ac22c89fd1ea703d410d90628cf33d4c33c4ba3818a0e24163850518422234485883b1746223c33482f29ea734ec0dd877b0aca3d4c7f48a6313e229545448a090a0a0f245a0c45916813fa669d81bb0ef615947a98b2120fe3fa494b92bd1c362cfc889874d06ad4af62828749102e23b44288819123a0f2407a8aab064a1a442ac5297859a3d327f4c94b138227ac5279427059a116407a8fb517b60c927dac849109a212c4768af3123e143c28892ef0d2e38345784f538eb23e1c60c8b0f249e3aec38293109643148452e89f908b22c827a6c9e917f714147a690428cf329140dd8d3b147e1dec2b286790eea1d343a78bfb0b36168c16692971479)) (q (ReplayFast.packedGroup 6 0x448a3bcc75d05f6506c3bc4d9b8cb60b5c10194008ef31d7417d8bf1235e0b5c6cd869d1ee21de478487510cba197c8f381471f72410437c82051b4e0e7c63392d11db550f632e88f69f730b5c7dc81471d5a3f7417f80b49e130b5ca108f090032080c58d805b248a0e8409f91011766093c1f48079093248aa784d4211e125072a10c059040a2c6aa0ed0ed00be04fc7ee47799ee22fc46cd869d0eba0bec1c2941d1e121d2c2b48778a83b0b5c87690ef060a08149898fdc9e131bdc7844f71947e2fc41a091af0a0a3dc45408a950b7234c446693a79422211c52e4f719b363dc45214f8d9a6224727b8c5ff148e461c51e4f098d0e12cc7844d9b8eba0bec5f891af05ae196c34e844b27f21b8c6cd8689040608147b892c321da017c96383e91cce01c428f80d30b293dc62468f09887e12fc69088f69d0b0b5c87690ef060a081406c805e99a71a3401d868897e33c243ae82fb17e21c146698f711d0a2a043ac8d01161e493c31190369d0b1c1434e87071f1a29ec371844b0d12366c36286c7206e09d40a28fcf2396147c16f8e851cce067c9d34f718eba0bec7848bf119a628fc5258a15283626e44a187050a0a199c52685ff0e261c1c7b88a470cb61b8c22593f91b361b143638c330cea109444d81791f9e38cc2aa8091111a275c1648c2097e31d7417d8bf1123e290c66b8a4d28371d64680924f285219d431187b0a82f410412c4bf1947e14145f88a14a81b116c34953e98eb24fa29fcc69d1e194fa6680924f03064f9e31193cf87c21ec29ddc7591a02493c9dd93850c463bfa972d2e50f1d420e1f081450b2201dc31190832797125410553bf892a1b329ddc3df282d3c263ae82fb12723c22966c4930e3222cc58b80749e1328545258a3f1e12293452292cd14854d263d0879d07861c1476652cd8b72250c4c089b9223b37545eb85ff15b6141460582c5102a30841e788b9117e4b32459c6611165276e4ed82ec9e131d7417d87591a02493ca198d011dfe0f840c18f0916d541fe249934928c541f61628dc29d0b01dc0a2859b0b4212d47428da70be60dfc0b985951f9e126400c82589f9f125412a80709e13340477f8c19246e0f84007938500260b1445888e920ba14143688dc29a9b002c30c8d4d1e113c4e15e871b1fe210248c192bb1c79353600586190bea14146a68f129efb460c2044f13a69e2972784ca4f14d617d422c894b13823a6c653887b123e143c5fa8d4527961a5a6b6c4811432002c30d85f527a2386c9f34481945228fc00586191ad90bee17d8481152628dc5da8a671a9b1414653c2cd1e11120678982fb256212045114c338b722da45c98c331c6512065338a7d146e3df46258a910b7214141668c21252a2234212852f016e28dc5338505059a23b44248f970e961d3c24085f51a9a1a2c34382050dee28348c18ba104360c144fa8327194d120628282cd11da12027becf7d059a2a14533850514fa2a442dc9295086a29627cbcf97249e37b48e991a69f2f1ec492791d29e270bec5244f0d8cb63e5a751c69d0d0d0bee17d92b11e2644748448ea3243628c451c907d14763c34516869d00de1d2c5bf8c7520fe28d2786cfcf14753a8e844911d1d464eec282911d001617d478682cd102e30846f0881516ea2d24485803708b250ec5cd8a5ca7774474535800b0bea509c3d0891f17ea4d2c00585f514d6509c3d0891f1a8a212c1668bdb064a4ec62a88696a23b002c31186210bea4ec49dd938b11ca14149a74f138016284c03286210c464e2c0c142fb94524ac417d8a3e9bd7226c698cb69172623b46988aee85f7002c17d8d6d8bea14145268f13137d0bee17d908914290bee00586230c4235b417d8f711bd50bee3ac8a4b1e1a16e488e87170f5e0f8c15182a70c621b3c17d511d948e447451e4d6d943a141451285b91ad94ac695887fd14ce28dc2fa85051dee120644d8480a6b307041a1856522091ff695885f5277e4ac42fa87fd189a4d6299cd3cf0ee53e3e1a2877a9747436448f47fd858e4ac47c786190c3617d49ac87fd17464ce29f3c505102e378440c84591ec64f5607a89e89747186c30c85f505c64d643fe82c727a22e8c2828817103248fc9ea869d14a94f56282881711da378440c891d08b24d7452e8f9127b52e8e16385051bc22e8c22c89e88ffb1ff49e8c1c1068615940239104a79f1f343bd536d925a1b1a628c74318a21cf27c7d2b11f1e4db25eac3db17a93e3e2fa8f8f277f486ca258df311354eee3108623271644c27c7c2e3189a17d49dd82c71f1e4ce29ddc06527631884311938b27094e5e64189f8a7171d641ed91a6a70b003c009938491cb003c009801111c94e16008801aa6db4db451453798cb61b8c918536da56217d49acc2c7147e141484a8a3ca673496c52d532f84fa1d02669c69d19a53e3e16385051f1e2b5c6f0531f8a1e116c6f052b18016299c51b82c70a0a204c5798a5908b23314506525591b6204a8f8c6e30e2e1ecc362929d28d5474606385bb0a5d1f6638787d8a287145c8f8478d8f1a38c288cc3ab22851606283858098b33004703917298af315c62c8b769df70c7c07c80f723a1305677d8c14a19b3bec8664b9b973644627b4d0cb1ed10f1616683c48ad7252c2b551f1a4aa1502743c44b1d0d1fbe28b87ee8b2b051c2ca4ff5867a) (ReplayFast.packedGroup 6 0x408c2e585cf249a365c8fa502395ce408c88e8203040a4aaa963cae7049e0914955c96100e5408e87683a109fe408a8c3cf3d0d3a43541a286751f1e1dd43a5874d0e9e4cb409f8bed16361a1c8908909253a0de42cc8647233d3cf6023869d21aa159496287730e961d343a7932d027e02ac0f18bed16360484343912112124a741bc859900aa0fa4151864b0e85368e9fc86e3253a4d44627844509fe193c2b28f3c96431a7407d90d500f201dc0a2932d0ee6368c59087250b9e191c5f6873a9b474fe48d891c9253a313c915498ba70a262c8cd49a1883a11124c5c013001e0044472918711d1133653489d91342296c546926516d6283c4fb850508b20a240208cdd1316368c46984cd0c262d24237524197ea4902953c16b0811401e1a19006a477196c12686ed0d95487e9888687096e017a7a9c4591ea52d9e1628b66a3eb081469351efa49a45f28ecca5d1ce22a228e4d1b1028a3ebc2c88070a36301dc03c93ca9643051491c859b159e4a743a88b20a35f283c10d921ea25b0b7c0a3800f016a43e40b8912ca2af28445448e99065207dc16293f0958b256c4cc89d11589452e4ab8995139a2b128a0c78d00fd448e6a88ea8a23f2c94543511d85ae42f409f90f885ff0bfc87c404f8cbe013a87cd3ef06fd41d63a2873b054a0b027f0c5d917c123be4778a689f971b445104fb98f0a1e0c91d86d123b93ed68a08a449ed70b747b54f8d980e1ee26e6c5a11b9a166a7b8d1ef19b93c2650a89ff27e6291a781c9ff23ea291a76dc2810419374e14283c091e7503c972476d8e9a1dd22b5cfcb0f0903ee07d875d05f61db42b582d71bfa0e5c47983d917cf471c1bc4acda0ea100a479c56b01f61d7417d82d7072e37f43b688f314c2280c53591c706f20f0c5eb8a4f123e11648ec48f381f631343b68acd14f22a0453f8be711e629ea5f3c76d14f21d7417d850501f615ac6fe820b0412294c02e92a6959b14142b580fb067e1d7417d82d7072e0c1405b8dfd0eda313476d91c706f20f0c6e985b919da22345af8f0317ce2b3452e4f03a6fa335c5444edb8a0a0cfc16b8397060a02dc6fe8c4d0416374c2dc8ced238e082444683790dd2504c5af8e769ba72a1c5f38a5a8ad703ec626876d0eba0bec2b5875907b24eec9c5924f0f624f9c5b585f5044e40dc2dc897f95b62392479c7070da239c4529456b8eda03ec62688f31432298c5348a0314d60b1453085ff065226244e0894b149e4c7c22c887b1f6a33142b588cd15e635141e88bc7124237447708ddb19ad23ce3b680fb189a14144798a1d132229e45408a7f058a23b461088211092233445f8a07243a07dc19492b71dc208b418e92ef07a20212479c76d01f631343ae82fb069a23bc2dc88f312fe17fc6f8497f8b722b6c2dc8985142e29744de8947223923ce50f8a89058a17fc59548ef950e296c21a885a8edb03ec3ae82fb189625fc6fe8397067e080c102869d00de38ec3a5911f0eda3f74a0e81470dee316c343873b087e01d4392476d8d3a0814101844b27f21b8c212876d239e1cec3828dd311de23cc66b891f112238cc00d8f09270923ce4798f09206d23be4778f0927ed374e47a8f0916d52b362dc85ff0f422b346764dc7892649742cf497f81f6312c3ae82fb0d3a25fc3ac83d927764e2c9f48e3b249e1ec49f383430bea2dac81b90c50b7231924bfc0fb1896371c6e98a61143229945018a6b17b60b1463a83290bfe247c780884b1a8a25fc5de4dd38a0a374c50e8a81058a23b446691a29ba7374c34e8edb0e961dd43b983430ad13b6e2dc850518662dfc44d88cd1db617fc9d34edb98ee4f6c52e4dd38a0a28941628817103243e26e3c69d1f212fc66a587448ef3168409f85f2803b224440a852d05a20b3c00e476d887e4b1c96140fb947e1d7417d941b0ef22fc484480fb0eba0bec16b8a4b0a0a290c3b68341148a16e47f08dc70f02244448588c311222fd45af8e331dea33b47f7842f012e374c4ee8a1113f2030c7b44dd398ea291a3b6c76d1ba6292c2dc87811222230c4488ced016e0c1c0f5866c9ba71db461acfe114951db62828a7915122a1c9be85b91f1a335a07dc75d05f62fc4105941b01f5082e16b866304aa4ab48e48719002205141bf935321d903ee5f8875d05f60b5c07d874b235e082c74b875d05f62fc416b908901f61d2c8d7876d22ae082c0a383e9001e3b6c820837b09c201349d2476d84160b5c73381a11e060e0c61a80b72555082e0a387511ba63dc42d040fb97e242243bc875d05f60b5c956820b002e147c0a3914b1f721d5c03c80fb267a034ca0091230eda50245d982c12362319aa00c2d7255a452c03c851f028e03ec99e80b721de0c0c246838325574aac6904c0f8a0a303a955c5a3147e33b444889112555452e0a383e9001e3b6c1bd804d22953c260a3851f05ae01e407d933d06021adc7338f08a67b051c28f80b51d5a165207dc0cf01f602d2105c75d05f62fc495682d7235e23dc3a6933d04154ab638d82532391082e24a8bf121121d7417d82d7280201e4724820b0b4617d4733838321da12fc48d844f0aaa4ab444d540180260fa4a31805b258546be45992cd00e601c433a5123828e0b5c87682ff091a02d475685a09f73471c10482810d6d3dc624690ec9e13051c28f82d722fa3ebc2d08367091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c16b84cd0d6e43e485e8283249a193c32a85651f0513368768369009a12dc2ce420da55a082c95d866121da1adc03941e19c7a1cf487691010d6e01642ca40e980f6118407d820d070643b427f81e10bea03a40d9844d889a13345358a5d15123d3454744cd948a28f451f843525fa4a14920891e889b29a454a8a5b24ca3562074c0fb041a43b427f82d7258a03a2106c2d717660de409f8147238e42f2074ca4d00f6118403b80fb0c5e03a43a1873b0bea0a7c22683790706133451e8a3f148a10d49428db281cf038c07d90d516420d3407387050e3623bc51e8a3f148a47ec73840e7841a17d407383c3149a28fc3d0891f17ea4f620f1c7a117721e0a073c20d0bea038c03d8461008e03ec86a8b21069a162c32284ff0c7a1904463807b1f1e1dcc3a78b0101ce005c93d40e79d1e04840f180e702e243e2580c74f0e96094c6b2458b841a17d4071807b08c203ec86a8b21069a162c463c1b311de293451e8a3f25fa112448f41b384a64aec2268b012846051c0d9458b8e861cec14f82bb089a419c3818dd3096e13041bc86b70ea61d5416e9252889b1b9c731844d027e46fc0d9420d81c603ec86a8b21069a083446382a711de293458692490e66162c03d846100ee4c6c48d807315ce1adc2d18df4961b29348cf86490b15231e071807b08c203ec86a8b211f5e078492481b30b162932224c8c31a8a4ef490741e180ee38a4926824505761d04158804d03c10836071807b08c2011c07d8b21149a03a427f844d08920a8c155873d041a162e2c58a3e841b398c374820d0b9e147c8be458b9e122912106c07700f6246c3748073041a198c8f4444981f603a427f807721aa3ebc08184490b9e192c32380e702423e3a224d2c71a5204fc02f82bb0e7a0ac46e981e183c208820d9cecd123601ca074c0770e860a8c15d924d1c51038e59080fb21aa112407180e905ae06cc396858b07d23ebc71485cb0b9e43b45f38d268b171c9c01d872d00f23cf423087250326082c95d891b0caa43b40389409249906ce07d8b2101d2112407181b309fe13f4399867521da0b5c0a288c706fe173c92691c7049a365c85e41b385ae43540d9858b07d23ebc88e8e290e82172c2e7924d0b2b0a0c693458b85ae01e42c581930caa195c2e585cf249a15943b88d971a4e07fc97b458b828a0b5c88e8bb320820e043a083a1249a2c3491c41b384164aec32490ed25861d049a883e90582502403840e981f6435422480e303662fe4396872707d201e40c987250caa195c8d885cf249a15943b580e90b163dac2ca807097f306cc1e180fb08920fa40c98e430cae15945fc4e43869a2c8407d90d50892038c4778a4d03660fa40a283c309fe1ccc46385a3249a390c51e8a3f148a10d4909891f2131390e1a688ef049a1b1c3a9837f1beb0e0c51f8a3d148a10d43c290771221231e0a28ae724722b3c2cd8fcf0ea21b1a0d9c0fb21aa2c8422480e3069a06cc3968f3d1c52168c47786750e3228f451f8a45086a4ef44638b751a3506ce07d90d516420d344778a4d0366390c160827f04fa447413982c317ee28f451f91fb1be906ce0a281b3058209f4139837c9c8703ec72184f109fa089c4729385030610d416291c29c8703ec22487410d9e192451e8a3f20ce374c6338379058637d2714ce430aca193a6fad1f5240610d49934c679cba2c3400c8011166f00fc71146499bea398a0d9c0fb21aa11247d781452392293451e8a3f166e0d1407f81a3036641143bb864d0c924dc43a084b7159d2cde07d90d5239205142b281b70ca6493482082c3148e1c1c56ec505210d112630b861b0ce9038e59080fb21aa2b7407183e900f2051459b87252362082c2248c6700e249d492690ed28112cde16b919709fe43b41bf901f04f2493459b870281c703ec56e92c505ae2c8486a8faf223a38a479e867509fa39d438c8e4320ce49340718e169c530b5c71e873d21da4b0c3819067050642f256ec0fb21aa408c7c783450eea1d343a78add07d201e40a2859b0b4249343239197257a1c94360827d06fd2b763a7911d1c523cf433a84fd1cea2b7472152ab94d22a1c52d8a25141e3cc44fb51f5947e28f47388a44a30f4314969822711ca4e147988182a047011c07d90d516420d342b2877b0ee623bc3a6902307860fa403c8145036e06742cd81210b46172c2e7924d01ce365ca048e63070609f439e87051afa1f32811c74f20464476160827304fa0de2811c74f1c523cf433a84fd1cea193c56ed24d009a2b7279ec07923921c92714d1971c7a13f461d81450ce9368e75391d89a534b1c714859a98771d34870859a8f9b1f345134b2181f61a7459086170c36368c33a8d291876015415182a717c61cf437c910098773cf409f931317da385c02f84ff18762f8a79ec2d717660e04876829f17c534a630d869d068a3e3c3ba86411a52015415187429b4703ec590861b0c2e17d434e8565258a1dcc7c8874b0e9a262c694805505461d0c5f1873d0c7a2fb409f859f253a126400c8efc9a531d3c3a590d51b4604fc58d91211a51368e3a7874d0e9641141c085cf049e167c94e8efc96431a7407d90d51642368c03d84fd07d23ebc79e8e430b96173c9268bed23ea39d41a2827304fa4c043ba4e438caa3e0c0e1859b02da390a6d1c0fb1642368c79e91870cea) (q (ReplayFast.packedGroup 6 0x4a33dc5170c421c8424988af0b421984a034631858a33140fb8d1688d703442a3436d99621444166931f01ea086c197836d06421e047f288490b7a2f1c7b4436d92222e4c5fa80cd1d910be62b18344830f3f640c386c881c311aca0d80e1183218643118e870eb21c5c3d7924f08d6145c1b682a7054618c43748e6322a2061c88b85410ac6386c3f841879fb219ec36640e18eb2493c235941b05f2158c6ef93e501c211aca19818685f311aca0d846b01c20db43ac8b0d0d3a1dd41a282f90f62188c56e42f987c61eac17c4b0d88d603841b6870527ca145c5258add0c463bfc951946d0b464d1a56ed0c511ca44c49698877859a1f2a1b6c759161e1ebc31183e281c32b74235875905124f946fb871f234e2c3c15185f518a21a7452580e10ac630248a185a30ba214048cf86cf06da4aa2070c46b15ba1d646fb871f234e0a8c6288b0f0bea145c070875705861fc64f38a3d0f9627fa070d3e50d3a292c1448d3d161a038458c85a30ba214048cf86cf06ca0db64888915118621dc5fa8d4511761ccc1b68a3d0cd610a48658459148647f4523869718ee1c243f885112876156c31a87bf02fa1f9a1b6c36d12212c6628b85410a924c3c3b8842100e612648fc8e8c81c334f49f28a4b01c2168c2e88501233e1b3c9548911122a230c5fa8d45117628f43998a1523fe358c5218dfb1d922782070c5170a924c3c070842120b12c3633d803a95bb145c2e48d670c3234ba004c0092219237628b936510b911ae56e80510eb2145c927938b25a62394862846b0eae0b0c3e5c45904360cbc07a87cb198911ae9c5875908d6003c00980110cca11640378cc511ba086c1978c9488d730642fa845908d52b7631183dd1dfd268658c8efd040e017422249618a3a12546d6448f8b4216640b4848e91df0fa43b648c780ee01c416f876c8ffb226c2aa476da82e0e02324c435190627a22cad39714d5120612686e90d8d11260a3844915cd11de02d8e82889b09241bf4449a442365a208c6a904221e7a170c2c5143d0ac65358a5d144e28444fc89591511002e07d80e30c32002c3ac908f1f0e493ca14420d86822c8a074c4592181039e0c9865681cb43e435b82dd00e5038e07d875d01c61ff400584811ada17d430b861b067e35345168a3b145644c478986811ab1038e07d80e301ca0b5c6fe8397067e0c1407380e903c34c4c07ed1c706fd03a6023900681cf0cfc07383d7072e37f403793d1040608143a69313249a3f742cf929d27f1039e1cb8aad0806070498940e581c603ec86a834d01ca0f0c1eb83d501d2011c477820d230e039c2ca84fd01fa1c643248411036503f64b081e1270e1c1c23b89f281d303ec34e93d101d213f430b81b309ce03f473a86f917da49340df8b7281d303a49c241b389fa185c3a182bf07ea493432a40e9a18a23940c192d301ea03141958041058a086c65f40e581f6435407180e900ee4f4407292ab0b2a06cc382871b12c20786226876d1a1e4ef20d9c0e301d2039407d807b00ee4f4486a85952556118415e81e103660b843678961099a1c1c4638449041e08d415848c7889a231c3b68f8d2779258652e8a2708b2455a463ce7115050b8615e874109fe459c9ef81bf0c8a192c02f92c712c1078615e8e3d0e86459c9ef864d0c8a192c3b992c72601039615e80fb0d3a03945f182a922ce4f7c1bc81bf0e9e2fb471f877281d303ec86a80e3069a03a438281e1008e23bc10680e71e7a461c27e84e70e320b84393872f007648bc8b38405037e017c2668961046a16542248da28b2b286416285948893112422688d9118e1aaa4b0d2df17d5231e368876d943e14141fec2c5210d0b8607d90d501d2038c0f08047041a039c79e91870e32139c27e834d11de1c1407e8e750d9e0ff4266876d11b21aac11a83790eaa1d3c2cc82e10ee51db66a28e9323b21126224844c8e6729544238a08899b3a94541444d889a285a1fece6507f201349cc877483c303ec34e8f910e4a13f430b84e701fa2f8c73a91671c6a2fb207ec2bf249a19542cc83fd0ed903a607d90d501c6039402380e903c208340738faf01fe38748c384fd08221b3c39a906718ce03f48b3837908020b0c16e877100ea193c8fb85a31c4636bc2278595099a455a2caca4f257e298a266c44d099a4df456e44cd9d4a1c1c7d3444d94ae29549f98a0081fb01742e580fc882313f4808803b249a258432a803f037e4fac02f420d856e186c9ac41e1808e4aec8b393c5200e1d4c3aa80e720fe47248c340e981f6039486a867901ce3ebc07480ff1c3a461c27e87430e760afc926870301fb25842428b3681d3039c8e4918709fa192439d40e78c2e186c8c340e581f61a7433c8f9101ca13fc8b380e90e7a039c15f89090822081a074c4ff22ce1be45f68737249a06fc09f907b02ed039e34e8def13421a22072c7430e760afc37b8bed249a459c0df813f02ee195432c8403159e039407e90b10c2e44b2071c0fb21aa2c84071807701ce0b5c074871b05520abc1bc838321da13fc2e58e290bea1132074c0fb1642039c07190d501d20f0c15182a703c2083426684ff0e6643b488092d103d629345228a3d147e2c9493e88be899b03ec86a80e301ce2c8407482a705460784106919f0d9e419c26685f5149a291451e8a3f086a162e86c930a899b) (ReplayFast.packedGroup 6 0x29f44ea895f14460b143f785a325aa24445fa8d45102a143c28884490c0203e42ad47ef81c20aec12783650d6e1da451b8ebb00d62a4428b85990b362c8c0949343264a379c1e184dd231220d23b4c0e11f2e1d3c75d83d90f661c7499b46b781c20aec524444988b22ffc34b870915e10d9612792b285771adc15d85d106ca460c2e98449049e34ec8a885d50b46145c75d82bf15a61b3c14192990ed21c1438e8cef07ba1004193876311f624045c98af30f024e0a3b4c74318a2506426e8dac86cb1adc12784491a760aec3b48db50ba245442ea85a30a2e0d943c29421040a197c32e8383251e35da3b4c2bb0ba6112452d8a8d08b228e453f89d912c6319a35bc2bb0ba611241278d3b0ba245442d18be3057e386c35b8cb715a51ade75d89d914b6289422c832d0ed24a8447d890111f231444768af31566131c2878ca50d2d112607082bb0ba2454412784490d4b0f6403582bf0f661ec438e874f0a022c443a24449857617448a885d501c21a9429c853f08920b5c8768e1715ba0c141f080ab038e011c835444985761a9407085d30ba245442d1824f0a2e01ac61a8afd0882237447b814708924bb42d084dd0e7e09cc13e86b68d4b038415d85d30ba245442ea85a3049e01ac35283c3188243b464a8afd0fde1a3a64ace810ec645dc19390d698830384035824f186a2bf4988868f0cba448413a86b70cbe43c261aca970d5b3a043b146a581c201ac12785170ae23ebc35282d721da0de413a8d688d4b2a5c3b1890110f223ec352874b0e9e4c44525943b148e21f452246a58f6a1c143529311009e50f2352c90115e623ec5c9938328a6517a15dc0e100d60aec28b824f0b36166435686a501562c8c91a8de7268631042a283f107ea15bc5f3c047023d2c8e28b824f0b360384450946115cf4f9428b859b0f661c742c2912f10ba150409c8c99023a3272352c6ad01c201ac15d8517049e166c2cc8ae71fb24c946f384b300f213743528b230e961d3ca10805f058204f439f868521451a9607086ad15ce145c12785991fb2379c9f2806b0b3604a43528b2383b24ca2352c74b152e386c3b188fb12022e4c42a8af314962c8c50b8a1314424c1c93586a517fd2c8e54b8bcb172628a49358d89165d2b9e07093e50a2e228403586ad17ce217405b8a4b152e386c3b188fb17262f2c1b2943928591ab6070806b27ca0aec28b824f0b361664573813f028a47dc59186ad07b21ecc3d88b0d961a1d2c90f4b238a2e3f649398e5f17da237632f82010d111ab628b824f0b320aec2cd814523ee04fc57380e100d61ab48dc921e8d5b03849f285171142093c2cc82bb0b3605148fb813f15ce0d342398b0d11ba0f0c33a8485202e017c0e5825f152e1d8c4808af310f223ec46b8b93178e1ccc5258f9928763f345f29207198e1b4458986ad02c23d3a586c7050e3a5124008822716d623342cb88e891bb4f9428b824f0b32166c0a291f7027e2b9c2b887b5152e1d2c3a7876311f6240443c88dd090a405c02f824906f23b6c8f648dd91ca00441138b6b1f7a21f447442bb849e3aec070806b27ca145c127859900f6379c03b859b114244bc38f807b07be04fc96387b50e9e0de46e983c108ee0aec591424f8c321884070862300d62374070806b0c32188412791510c4630d415f87a5161a314261ac0e100d61864310824f0ba214048a885d50b464f94a1a871f05761cfc5f68f988a870374185424f8c32188c31080e100d62374070806b049e186431186210a861e944578c948a870384035824f27ca18642a18be7246a46ec22084430c32188c3108c35192b003c4728011226240dc22c88e910c6220c633c75f11f6240447c8af328b6437a61ac6190c42140461a86cf17da1a1409e80732862059c16c8308986b1c7c39d4be78a2e21742a0930f0ade036c06891e7243d150e12793e501c218642fa85170a8610945f38a452572291a5f3c9d90ebe240447c8af3181a30d22a1ca4b1142148c70d8a970ec623ec481942f17262f2c47688bb25524d049a284af0efe4ccc05b815f0132150c2b7810501961fdc3e186dd0db22a0a127c6190c461884070806b049e23765588a490f4b1c7c15e8c50849f0384035824f17ce1e943a7874b0c32188428b8d4b0e761bdc5f6813f18ce23725f3c24f0f521d3c9f285f50ae23252127c6230c42093c1ec8df70f5e2c366db88e4849f145c5868f49237634841278441009e23da127d3e50bea145c2b8824f05ae1d5c5f383df192b1d7c4808879287623e46068af311f61ccc61a887d108d093e09f842501c201ac9f286190c4618842fa8a970ec623ec48088f912062f1c5798c0d117651249a28c35049e140402f8447115e0aec39f86cf0cd62912127c425087a11dc12788b11d3a23a2586c0e100d6186428b8b0d009e21742a0856f01b603445f6943d0d0d319e310813f02e2167c87c88af093130d64b18a5b151a11647078bff1fa24fec34b4b0d8c32038428b88a127ca292c54b876312022bcc39988470da22c32423ca57108e282a127c2dd0022093c91b837897f3460c7fa4be78c46188445780110cc92f8ea12875e97732a1c5128dff141d050e0a18dcc966f3fac2a04b238a021cfa590cc3514892c665458a850da22a42586ca49148a28546ff89fe95bb0b5c8ce839f04ea0dfa457c6210c46))) (q (q (ReplayFast.packedGroup 6 0x1c7c03580b1216e0a8c39e8fe11c2102b6070800b0c4618840568011115e003c81b80e10bea37b41448b6b20ba03849c28011001e25fc3af8863005e23ec47c8b691c6633b46068fc7012648fc28288fb12062da447688bb1c660b3c127886a851302b431086231bda40dc3be80e10c42188c9c28011115e003c4418863005e14142fa908903060cb4162876311f6240447c8bc716d22f2c5798c0d23a23d8c07b80f90cea312c1138ef51dd63812056c0ad01c2002a056c355015a014c07082fb1362311c1ed8723051217d42828abd057a01ac71e873d0e860efc27883270ec623e44818c0d11763f047b18fef0c6616e42dd41078b72141447d88f912062eec5b48c0d117637446768fc11ec63fbc31986350996041a55ec355015a014c07082fb14620b3477449d98a0a3b8a1aac0e1015a014c4d88c4714d2298417d83db0e4617d415e806b0e7a1d0c36784f106a926c607080ad00a623dc17d48e38f7e238a47bca3f0fdf14142c4ca2906bf0b3499d40ad81c2002c05683db0c4203842c482fb0e3e0af40358f971c7a1cf43a791671622364c1af458981c202b41ed82890bea313438f82bd00d638f439e87430d9e13c42c483bf064e1fbc3b143bf8802101c8b39183050a05b41df47ef8a0a23ec47c890316d2303445d8ba91ec63f049a2942b11d916ee2828a7f08ba18cc31b8d0501f216ec4e1458994c229a41aac75f11f6240c5c988bb0f0618dc1c18f26815b038400580ac820f05f408389c2815b03842fa80ad15da0bea0e3c75f11f2303463b8a3c815b292412e81c7069a038484482e30c4617d41aa8763064e0f7c056917686ab141447d88f912062eec5b48b93181a22ec5d487a526124d142dc8e331ba21e143c0824f210109760708a3e838f03842fa835505f628fc0e38a4b17c64a242dc850508b24f5c6f041c786aa01ac38f862118a20a8c8b491a70e9609740e34355949248042c488f701c20d542fa8a3f00d623ec47c8c0d0fde1e9247bc74b1bed1fbe2fa850518664c222c4ca4901c20d542fa8abc86ab0f7c1aa90d0838f038451f85890bea386c1a381c7245a141467d8567996227d20e3c04701c2159c3118621220a071c0b1816b00b605bc850859f28aa3a3a2c4ca37146628ac9368c3c815b011c2b39105038e058c0b5816d21420dec0568e8e86ab2b2c2c483548f4b298491f8a528e7f212464b46ad94920c9c35646a593623dfc4d64671a6be2ada2c2c079092636b20a4c05b091201c40a4445f8406436a225c74b0f610aee0f38756849f12ac252863281c3112c12787170b0a117c15d80e10a2e17245c18357155e19c459187ad1cf22ac43a592f10dc63322225c24f0e2e0aec2c28d3b0d4a196c371844b1a961b1c344873f053e24b2352c24f05761c5c2c28d3b0a2e1e9403c89d9164519ee1ed87230f65161622f82bb049e03848bf80530cf61614267d0831561117e15d824f01c2145c22f85c917062abc3388599091a1c5c0358b230f5a1d2c24788f70dc633243f7448f890245fa22fc2bb049e038438b806b0d4a133c56e848f0cb61b8c2258f0d284239a434486c708be2adc664892c95bb145c03c8b230baa45442e88e631eca140439f827304fa09ec55f928f00e1123e26786a5049e1c5c15d88f70baa45447318add1eca145c03d8493091e01d43648eb101ae24b499144cf849e1c5c070806b15fa0aec28b87a500f22c343da874b164617548a885d11cc6140426786c6964719c42cc859b091a04e4731930c961b093c38b80e100d61a9457e87a50576342c28b83dd0332166c2d18be295fb196c371868915cf242436347a5849e145c3d28add8d4a0384035824f05761c5c47b89d98baa174473185010e7523de28b867125e244ba3f7d36d0d111e964b5874b249d1a96070806b049e0aec38b917f0cf6017437484810d4a140439f874b0ea609f413d87b51ad2476a3b4c2051ea91bce32d93108cf71c842498b170cf51ade28b93e30b3516162e986f327450aee15d86190c4203842c28ded00d61e922c2c2bb01c21864311862100d61e9447284590ebe33849694365846a4d8a15dc0e114920aec21285f5147a1d7c48088792876250c04f42bb849e188430c871701c201ac2c293e50c46145c45082bb06c916162ea91510ba2161c73185010d92133e139873e86cb1d7c230891b149650bc36793b50cea01cc28b8b3710b90aee0298674813f1d7c47c8c0d12022bcc43c84591c1e3f4463b846921be027c07c84cf28ad093e15d83650a2e093c2e4859925662e0c070806b1d761adc3b4871d264a16147bd912f09fe1cc409c83dd00be10141d48ae68ed3145c2e485991cf21ecc0d98de68d6f3aec1ec8147028a04fc9ab87b30f6247dc586436581c2292428b824f057617242cc847325661adc69d876917220d9427f84fd1bce126488b8e790842017c382942122ee23ec48088d715e64e0c7598b1328bd1da635b8517049e0aec2e4859917060d9427e8de71cf21c7c2c286530ac23f5235bc24f05762e0c0a285170b9216641b284ff09fa12648fb844987be02c21b2cb830b924da432a85611f050aee07082bb14b2093c35b8f970e9e1da451b8365059a11248a883a9241227d43e58a0c8893145c2cc859b114248d4259854517f215ba1b2c24f057603841b286b70ed2296422c8a8b1522) (ReplayFast.packedGroup 6 0x1e043c284a302a64202226c2dd089911ae2b1851b08d519ee10d8c968ce73034785462b840a017a313c45308ae2a9a084c2c5117e232455987cf108a325c117810905e1188e68e8a7514fe16945344619858a433a2f9c19f0b0916ee3a987550845161631380530c55133e26185ea893f14142978d1d0b4a29d223ec017020511265e38d4303e21bbc5c98d7f198e3f34173839111da1f6c79f8fb287c7138c2768656877f025c0ae8aba824f037c1a08563229e049a1abc2c1053e0a8c1bc42a5863201ec1528d4b0e750c6673a8bf085cb141c53b427f946e24f451141b3896a017a0a4c17f02fa0c7a070ca6b12de2a22056c77914cd014e070800b015a18640a481b3077e0b9405686190292038418c847d00a64ac4511874d06ae1d3c3a591d30cf609fc55843bf85ca292218cc0ad0c32052438b87ac80a70b940a48053099d0b960a480ad0c320b940d9c07b0e4206cc2c242e5829202b430c80e105ca19ec38b935528320f6424f42e5829202b430c83191a76038438b87ad216e1ecc3a5874f23e20d54665924d26420b941f1859b054e48c409e86cf0b7607a43af81eb11f62f1c3368a4486ab1ba44c9873c863302b430c87170f5a42dc3a5848123dd09fe0568619199606e433d80e123061014201827b04e609fc919833d23da2afc0529313034506ce2498721015a186458b925d23de16849cf9406829302b430c83190e3a1ecc0a48d3b036607620a4c0ad0c320c640a4871d0f660f64524431982920d545588449146e0b340708a670a0a23b44668a49160e50620a4c3bf015a18640a48d3b06321c740d987b286330efc0568619288e05261df835501c202b430c85f30e9a052447b862307ba06e4a0c8319170a0c9c2038731057e4b0218ccb5b06321d8a0a4c0ad0c32004c00881488be717cc9c290b9147d0efe1df835508921fbc31b43bf8fde30e4056861906aa112433a83d90f661c143d8874d0e960efc0708013001e0044035906f110615c45c988d710fa19cc11386cf0d0e4a1c22247ef815a186403584fd249e1c7439d87430e9a09fc92686550b32166c0b192808f4f1b5c36c87da8ce702b430c88948c6f004c007801111d10efe1df80e10ce60d541df80ad0c3201ac2248b6b09fa493c38e87430e761d3413f924d0b322af42cd4449815a18641f0814527ce30ec3a685cb0b350efe1df847d06aa02b40708939210a42249c287ef1916060a1dfc0ad0c3211f43d885cd033248ac5828ace86ab02b430c83bf01c202b430c844906a917ce3af83198a0a23ec48088f911da2bcc60682cd1456116418c9262889302b430c844888fb1d3405686190b9a3842056c0e1001602b217ed245217905260078dcd1b5a003c0a4849884bb05146e640ad81c20bf405682fa81632da45e589db0a5902b623e825d015a02c417e87210b0b1eb4249874b0e9a2b643668585002a095a265c3dd26a911f607082fd016223dc23e83dd093f127c6ad447d815a4d5412e42fd84ba02c405680e108fa23cc267872109262c5c92e925f0b42369c09f814700be23c433082fc88fb0974056847d0be61d2c3a687a70996124c94f86cc8be7097405684cb0e42124c58b925d12d616843a981472599132e618847d84ba132c3a5874d0e9e11f43908d23155e013417e8f7888fb132c23e80ad04ba0384058871723922dac3a7874d0e963594126917d1b1e0bf42f944cb815a097438b87b488fb09740568d0a84bb038423e82fb08fa097405880ad07b23e5c3a687b30e3a25fc558447d89962a5c07085710c4619cc84d875f0a0a23ec47c890316d22e4c46b8941181a22ec5d48e330b72021c4988ced0f021e1436b86d902ba2b0c0258889110a23b44b08637058a11f4552908104761c2c3574673a87e356a311c0e1145a1d7c4c18a02899703840568a9704ba132c1ec8faf15ba2bb403587b10f661d2c3a6871d161a19cc31186868ce70f643d987050f621d3c3a680e115fa0e5c5568379027e471c3394b0d81c2379c2d08599027e32f257ec5b90a0a1d7c47d8b6919da2e4c4768afd0f0a0ba45104afd91da165c1704aed87b202c405687b10f661d3438e897f206d2b761ec80b1015a1ec43d9874d0e3a2dac4bfc1451876373424485a089970f6450183310f661d8c3828d6081ef1f6c64887bf12fe03dc815425d9492038412e8a3f14520b3454c8c5c84bb2a5c12e834d1486292c52385b9153226e44a1876318ba23ec1628b6917261e143c0909f09952af609f9280952f313454b463791f230343008637247e13da554c27504b12a5e0708a9712720bea54bc93904ba2a5c8448e1b19f52a5e8448a9693630c642ac496188ba258231bc903117623e460686011ec605f431b4931806e00cc498497f8fc62b0407b902092c317f47e049419462141415a48af806e00cc4a047efa26233c40c1477994b210d4542462194c22aa453c40b181c2002c05845bb80ee258403940b1815a02c41dfcebb14910d562dd8354816302b405883bf0b773aec3f740b181c202c403d80ad00a60f7c1df871f00d61ed43a5874d0b76188431186871bce12fc3bc462397da1bdc09f8c3a8c4301ec6948599027e379c90f45bb80a602b475d8a470ebe23ec5c980ad1d76290c7da8a4a89971b5c84043bf815a03841aacebb147d0c6618c86968513180485a40b1815a)) (q (ReplayFast.packedGroup 6 0x317609c859e986b29ac07085af1a352dae37384ff0e752d8e8b383d708092d0e53385af14e52cee2b6865295633c8c64f8aa493b3141c6e149a192922d0c4b4400583e200147ad82ed02ba3ea2483ca4d00a6290247ad151282123960198035192d238e3ce829b0f4123161ec91409163141c8ad48a78c12495a441c74d258a4c5c06e938f2271218e3c78687097e306a33ac7930bc6384a334c6c9158e1d0421084fd092d142e0ec87af09da1ec2260c4c10a81135e21a89e8877f0b5c1d1837f1fba016402e82790bd62fba0f0c1e106090e562a08545098217b217ec3a30f260e5417e85d300150e561d187910f26130c46282d7002a0e54709805f2076029c8a4439580b205cc82842fd87461e443c984c3118a0b5c28582791c12017c17e817303b64142127c33f13fe0c9c12782f787462d9407e424fa752228c42889e701ea28a41668d8c832f0bc4176815d04de0e520c1c24f0a5900be020846e8037003c33a4013873a39f2008c33120e1003e0088013001e00e455892d305ee466c3af88f915662d7c4808af31106218c00d8b630f421c4c198821b259e0c8c1df82d1059e4e740c589d6803700e455892d30ebe060c0088013001e00bc00d8331201a0c5c4ec418380722ac496982f723361d7c3cd8d60805f00e455892d305ee466c3af88f915662d7c4808af300260044007888310c600bc198821b081a065c16282cd05a20b3c6388183114e1c4c9d090c509ae1efc3f383d101e20c8a26bc03915624b4c10d875f12022bcc22d8696832f00e4558875f032e3b8a206cbf30e22135c34c43bf8e8e31c43cd92ce832f00e455892d305ee466c3af88f916be240457980130022003c4418863179e144428783bf0c2615340cb43bf85ee00e400780110026143c2888ab123364b4c3af88f916be2f3c4808af31106218c3d088e508b2383c34b818913950bde01c8ab100a609c41df876511f6143417b43bfa5a600e41988ab085ef00e455892d31676004c008800f00722ac447a88b105ee2dac4768bc70f324b4c431802f104a2bcc1df8d430cde0cc410d8c7105a20b3c7cf869709b210344718714877f004c008800f11ea22c4029827105ee2dac4768bc725a63b845c98b691106218c01781eb03de0efc00d86750026003c00882cd114e0b140c182c300a626841cb915e877f16bc10b90ff0a5a10bc33483bf0f110bde5e58bc70026004400788f5116200e455892d305ee060c19b82c503ee358c17686cf07061e4217bc0130022003c17b867491eb004c008800f186a23d462e88c50022004c00789070036014c138850700722ac43af88fb1be6060a375c6eb0cb63e5262ec05304e2004c0078011114e00e4558890700361d7c47d8507056930d601c8ab125a60044009800f120e006c3af88f9156623ec4328b9316d2014c13885071106218c01785af042e11943c08cb302ba09bc2568ac3186a229c198821b1da60d44800858109a615f261ac0110026003c483801b00a609c401c8ab10ebe23ec5c9846516d2085c0ae85af0f0209bc43188830a0e32cc2568c91100a1f6c432802f069a35d420790c911d9241e4838013001e0044453803915623e8c3af490798ba196c02980130022003c3718717120e1b1c24086c50d1a125c2588207236a0f6461a4c5d80722ac43af88fb00a609c433a83d922563172633c1f11e7e23b262ec0130022003c0c18fd70eda052c02c83a11c592d8e01c8ab116c61d7a628cf1b188f270c31a4c338b4a141c5b749a18026004400782c5059a060c5c688a6914b14346a0489991320c3a051c2c70a1a04c407780b92052028c421482999c61a6220bc9690c123682113c8911db900e633a80130022003c01c92d3044e086c029827111ca1164286869720c6234c07a8819218a3c2c9ac9036844f4b4c11381831052239410d919b0026004400784590d2e234c40c830f114a038c20b90c50f961d1c6544829905223924c5cc33113520a60098011001e089c0c1833f0ef6466c9698459198a234c40c830f114a038c2b1855f218a20a481b422785c6466c0088013188e002c138860918a2089c34e898b0cb62682628c8e50022004c007801b05c600e4333918726b240dc2d28ada988f4b4c623874d11ca0ca422c8c4b218a0d0c2b1877b0c621a741134c4b858a1f2a623d2d3058a3c5486287cb11c9310606d81bd024130ee33c8c99067e1dea61cc50f11d930d6556814b00b6059424b919d238e1b8c3624c2382ea17c25fcc4b9097e19525f8c5611f392f8e53585b915292e461d68b64970711e438486a8966f14642208549009a1a32591c56306861dec52e869d142211643188a88961b271402989dc960f2e4c5b4850708ca1e04296826f02ba12b43e187f7160e032417488ec960f025c4764afd8cfe359a576c19f02492b7666c9052959f157c8024abd8d9e38aa557c00b1da92a5e6c2889a93b73b0454a4993949625fe2d48a4092df168c02991730c4525ae53086210a5903f616b90d107461e445f0924502d203f2290c52100a622124b0c6cf0f0525061bf83790332015249cc3c306f223de6118a2891e73a9c54a48f194de29d43688a708a63085c29888e994b610d4543489594de297c6738a50911313fc83a48858a0a386243eca4b0b5e28fa045c08b02251fbe19f8a428ef34104642837a8ddf) (ReplayFast.packedGroup 6 0xd5c76a88851836218c5134c1b910a23b44668863170328846e789fa90c723b444d935d10262b94431939b1a1d218e4098ae5252a10d46b18a0086af0b0c70d835721f20dec1bf83f107ae09643bd80150206218a5b7c7af03421eb2108c01b0b0a1c7c58741bb87ba1012059c211037613343b9877507ee1bf470484d30dca314c36785690686134c70485a31b5e2b2c1628b6f0166298c2168a0281671e6429085a317024a540598ee6970323b444d93d896df38241e187af16571c148fa4b1d82d242bc1bd81e504b106ee1fb86e509a6084426687750dfa38245658c530b461b3c0dd83431daa306c6d78a3f058a3c245954a9f856223b448e87cd26fa32943d147cd90262b9433687cd273521fe51d82c7144d1f363e68a1b163a285a3e6c7cd211a27823e6c1f716de27b458e89e8899b1dcc1fb86fd1c12134c3728c53164d0b961728a6a84230fdc5f081730dfa382456584d30dca314c026874f0eb23b5412787cd0e860fdc37e8e091596134c3728c5317c205bc0b4804d0df61b3c44287590e9e084439282af055243e420289391c3613348f247cd87ee1bf47048acb09a61b9462987591daa1d3c5f0817302de05a402686fb0d9e14041278211910a1d6410884092422438470d887f23c9084644287591daa1f3410883432422438470d887f91ee133654f860e84231d643e6874f068a133420283c320be0dfc11a87070f460844355424f9702093c182460f8eb23b5497d87a28b270f2493843f78c1e1e3c3c8859300ba44f42f085d70bca12ec1fb8b3120e90fde39d8705110a1d6476a85a309a641d471883f707f61dec43f8c1b95122f9e6f88a6a90ff386c40b88ed16ea206448e87a3284e14bc05b855701d6218e5f385688b271e3c3c8817500be416c5bb916504fa386c39e870515a617742e688850b25191e3048a6e8c1f1e3c3c881750ee6183c02f827d0e8a191c569460f8eea017489e84bb07ee41d2269c69d0dea134c307874b0eea1e3c3c8817504fa0fdc02f84bb20e9183e37a869d10c5134e37a869d0e8a134c37a869d0e8a1d2c3b9878f0c8e44f456944d398b6306a18cc3191ada1a22268c7591d1108fe269823f106221fc034860f09a1369e15e83db080d368e50586d114113686220868c9623130c0268b109b2f1c146be4d93838246320e9c8ed03a61a5a26bc4d713d5363e2ee8796899f1e4c267879087cf0f9c2ff8053144d362607a832f1a0a351c7204d858032197c94b4d79834216126bbc3ad17c21bf439a92a71d1535b6152827b0581356e16c82db00e13526703878e81a7034c0384b618c3a2d8260ec4ed0b09304e30487a297030d048c24b738cb61b8c78c46eb960a12fc3754b618c3e006a072c0e521f2079416fc2df00e12d4632d8f6b17fa3bf416f844100e125fe3968659032a193a3c5c7190e36006a359d10b1c9110b6194897e87cb1eec2168ac280af1b8c3738e630dca1b3c382871b0d6a1c6439586b30e2e006c0cc81930f16015c1f28a4b144a2a1c0c983c308120c9c507897f858a358c6098ade87cb2a541a383e51472283c6388af308120cfc426801115210d1e16b837e80af1c5c3728e630dc61acc38d871900361b9c3c5819303321cac39386b50e0a0f0c02b8347064e25fc51d82cd1bf228424bfc71b0e2e1c6400d83d714990d1e54486cf08120f941bf874f05ae1dd45138a931bfe284202bc7170dca398c37186b30e361c6400d86e70f16064c0d081990e4e1ad438286cf0786015c1f2837f0eaa1d3c16b85a1068e1dd43cf8c1d123e168c5dd817716e6188c76780db22ed0d1e3a783470ee60d142b28563023a17a40bb405783261cac38286cf07860f5c204897f1c362d445c086cf00ae223c50f4057864e1c1436780570d9e223c4fd405780ae4e341c48de880af015c46a4b51864e28cc5098b51146e0d0c6dd89fd13ca358c10d810892ff1c1436783c312fe30724ecc2cd1a9125fe0c981a10332168c0bb922b16e6037c311478b8326068439387050d9e01349158b7307060f0c4ec8b611ab61e2c8b383ed0ef625fc2b192dc92ff188c4bf4d5b87420eac1f24b61952a29d453f85fb0f46247428688ed059a0b1451c83a1144927661c183c313b2460c5b08783152a29d45488a7f144a17ec1968d8693b30e0c1e183e5074227643c18b619222242c5dd8b5f0f3e2d824ecca9514ea2a4453f85fb262925fe6be8a2714ee29ac16289d88f170f0c5218a4b12fe35f43c58a2712220b148274d598ea21b1c27386ca9a9b1b1c36684b7092d352e3d687af1bee068400d4d3d8aaa15642fb89a29a5f12fc2a341238ac60d0406e81229a53230c4488815164a0bac2994d2786fe0de40cc83e89a4748fc50b4d218bf635e2588c37b162205a402f4d178abe33bc2a28f9d01ab03540384b15858a2c5224fcbf5112222143d2849f2695343e3368a628d631ac463d41c5a7fe071227ac507042e14b421880c3017613d2685c25527e90f2e38983cb0f3d245e2d489171c55003e1ee83db001d33c63a6908499df44e48ca4ce78d121a1c102844300bd338e06f8cd98bbe1512665c487003533262838ca6997b0a0c1044cb78bf62982652ca8914f217ec5374c9fa196255a64ac74f060514761eb837880eb0f5c00d40738a3e1474038c07100ea01cc00d4c8b81c247aa642c4b10d89)))) (q (q (q (ReplayFast.packedGroup 6 0x326e2d48d20990316f43c04c5b858a0ca479d4c478436208442488cd123a08b474a92b7081a0212619c21b06523fe255dc0771a4d1e4e2be857b02a2103c55d43a58f260e945648e090f1d1e4e3c985e71c252fa60758968978717fc4468b6911222d7c5d688b71ba238344718c4697470b140fb8f8896eb0f642014b6f8ac61dda595cbe905d92c2606e8ce895eb3e2c54049c992a627244c89361143a112446641438a2e050c2d0926f2349147e6b385c92815050e28f801700f2050a565c37f21f20962155c2ab0445256634e8dde918b281c4ac8a7889a7134c53d47238e421c8c00d44d389a62992414cd71142919262fd8e2489a727cc5388edd14410fde23c916287630b1c40b424f88b2418463b40fd8c12290207dca050c122842059c24f1656290412780fb0166134c02380fd0a562e8c2fa86090bee29345218b0f0bba510a07dc24f01f628fa127c0fb0c922cac5cc8a4f14be280c22c8cc5119a234c40c8f0b14c2435462c8e1b11d903f607e9171049d0ac61e489d8849f03f417e80fb149e280c4f58877145903f607d864901fa093c8b08a4f140627ac50c939b17b60cd402082c51611093e70d80fd01f619241588a4f140627ac50c939b17b60cd412742b19c362e643f8424f80822c2207ec4d3143e282452a8c4b13e103ee3248b2b09a6148c07e83f7118a093c86a8ff31c3623b44668829056203ec1d84a9fa6fa3aca4b7cf8113c103ee30786091b9e03ea414c24f01fa1f36023850b86864d642b282b7033e364a127c8c507ee02cc07e8649165620a43e683431daa142c718878f1c36168c12788e5a1a6285a3e6c829118a03f432487cd1c360b1403f8e31142e168c7ed47cd89a6192446283f70a460ac459583b101fa23b43e688cd0b46169478791a2905323141fb8b2b09a6329441447cd89a6192446283f70a460ac459583b1102e4a545ba86210f9a17ec41448c5816603f42698a9e8f9b148c21a84d714a23b7450b450b8df61cd45bb8bc508110fde07e80b309a6142c1a188e501fa23143ac938b07ee006c57f85f50c92386c476889b049e348a285c0fd118a2cac3ac938b07ee006c38e87af0a46421457f85f509c219242b48777179a0c9c1f6920b1c3620a43c986cf0b461f321fbc0b301fa23143ac85230c922cac2698b6f07ba42e4393872f0f622cc43c785f5032a386c2d18829080e4a54193834307620fdc26b40fd8a4619242698acb0eb228f407e850b186631644b78af481fb2f0c56587590a46134c86a80fd0ad20d161a2877697872b2c3ac84d31786435407e8ba30bea314e3d88aff07c208425e1ca3d15962f0c619c6491746386c2fa8b0f0e0a421a5e1ca3d15961d64291864909a608344b7850b15eb08445b78705148a10d42968c9b11192b2e51e8b2b14822b2c17e8a4d14520b34304925a95972cac5d18a410c122932324cb2b0c92221254fc33f11cb0eb46bb8790907b32dc52f46a594de141c53145eb80ba01642f593e08c93140c595804709a62e6432485630a5614345d18a6f140a286c2a68631865218c2324cb2b06af1d1c2868a51140a1f2c4f6424f97462e6412782c517461a941ab8ff323ca23b4466891d21ee164c423435796560b141278ba30d4a0d5c324883c86af3c7c1e483569103509c535483d858a23b4162889b11020c7a3c6c78b0e811a9659580b309a6435403f8e310f1a168c36786e50e6a0f0c73d832706862a7a324cdf31091093e1628ba316562e64442903f049d0c7e63b8a00849f2cac5d18b99110a23149c58759058a20a4269875d049e0f0c1ee801b210a23b418f889b06524d2c5658a04863f221416288e5063e20f47dd82c511da20843528c80849f2cac5cc888501661d643d887af049e13b42c287270e5e06543c784070b4630841938343111a42ac3248d1a90532e8c59584d3143e0b845048a5504360ca457a8a890eb22e644428a6308b248fc41488a30e0a2f0a57ac4d314120ca410d8af5063a0f0c1e4914114652bd62698a0904360ca457a8a79165629bc52a884f10323c2a57ad0d51fe628cc54183c91da62bd43dc466984ee09f43344ba3947a2cac5d18459198a28144fd8c1b8a1a03a25d1cba317f714345204ba391a6206463b4b2ba7ca002a431ca7714de294450289ed145e409c52f43f795960fdc50e8863142d2b2e5038a0110c7169486943f79e6207dc6198a52876329bc5288a05143627b47988a5e81f728d45058d8913e5038e03c80770e4902ce43180e30ee61dd41fb8be101661e4c1d8917321a21b3c07d83450aca2934269850b04222cac5b740fb81c602cc3c9917307ee134c43187990ee62f841d890d10d9e2b2c2b292e71c3603ec5d18a3c81f703ec4424ba39bca28fa565c0e30eea02cc3c9917307ee2f841d8834490c702cc8b980e30eea0fdc5f0879307620be43b9460f9416337c50040e387ee2f8405987931bc60ec48b990d10dca1b3c269874d0eb223dc07193e50a8a157c2a48a4d084a2e8c30740e39c361d64071888511da204c4668ae5147a1ccc3368bfb273513364259214816b02d40384357942628c45178a2b054717dc074424fa34e2d843d840b387ee1bf4059872b049e1d643d7877507e20a8c160424f89a60fdc37286fd18a62b2c76a8e0901662f840b9816f02d201343678357099a1d3c12743578b46) (ReplayFast.packedGroup 6 0x402415f85a3115e1d74367877d044a1a7c0ee873d1c0a0e0c1578404915f1df404b846d019240242b090fb09fa168c71982bf1d76006c0dd8383044a0772064c75d0d9e03245b082bd1791032636781c10bea025c23685610eba1df447982251b0e1c140648659202244e2064c56109fe13f434f80470e7a0afc15e805f0036067c62040978192041404b85f50eba1b3c3be805300d6186c30b88f300360af43af873d260623e2064c1c1020a1d74367877d0ebe23e45af809700a623cc03580c900ba0afc702873d27be1c145558e1c8193041404b80530efa23cc3af88f9181a2d7c4808af311f630b4926865509fe017c457920f029a141416f8aef13a1025e115877d0ebe23ec5c98b69185a23c423285af0a0e085c99d8cb302ba025c174843501922a0c4e687f50f4d38ce89c900897931c7c5cfc69f0e7926be6d18df3135e2f225b3c2c5173e2d9a716cdf716c21eb2398c1b90e6213fc5b14e29828a2ab2709ce191ca2384a711c60911e1387651a86d11465386636d86d71505384e47182289bf737ec5904e058e7a39d43924dfb8efa0b8c3178e0500a637ec4784e11868638ea702c2e30c5e01926fdcb211bf208ac163850d1f363c2a6a8cd51185d37d63528cab9be6368c10d80f504561f2c22c874720c52f266fc8c4b04551a963ae877d16321a941a18a448e6716bc58346a58efa2c64399800b0d4a368c10d8bc911e644542b28ee7049e08aa5e4c77d16321ccc00588f108da480c458822a8e671ccc4da8a448e672dbc3ac937d0efa23cc5908cd7123e35143994b4980ca0bea59cc2cf11d92c865908a78845308a454186dd158908a636c86d1229508961128da304520cc458c4b218da229ea4e8c6d10dba27446d64aef8c2632aa114cb39044a2c846fa8327008e08ac091846d001623c42d7850b001608a416682fb072e2bbc5b489b08453221494a8817086a20641144b39844a368c1948df888db29943688a628457295c3688a5484533b9c9ae4225941e08941948a24844b283c6fa83311632048c5348a5b08b22a1c474822b167208941148bc9223d08ae46688d3178e2d24337822b08d921b64c5886d14f537e67e58a1e9beb37d4507832f13ed37d66d1832f1be727cc36889f09be3460c2018401037e0afc02f4d1196c21eca388c2cd066233e229ac74d1a2106ee0dc81ba80fb2fcc388807c88e310d465c8c7f03ee07e40f88f410fa6324425784a90a6a11c406280429bdb0e3c72d8782972b1d7c5ca8cb49bcb0cb41628e9496ab1c445aa4dd38abe1dca6e6d1390a95337e3448ce7040a080c66f4dbb8c5201c2603c56311a1262e2b28c088ceb46f460342fb945228ac4c58a2d001628bc28386750d3a0bec33c8d9908b2156444f8af3198a27f217dc675131628c417d85690cea28c417d869d0ef6377c19f8f429b6f1a743b9498b9316284c33a869d13fa086c515812308b227941978041228a28a440f8873167e08bc236874b1ed9262e33a869d13fa28a4783898a9b6b1974038487b8b521f2233ac87b0eb219d44fe8db51462157c6db8a29179a262c5094db78cea21ec0288a288f9317dc3e48f0a9b6b21ec4fe8a2b00a628bc28685f71aef086c1274c0788b2143443a889b0ab2181c079846e936b157c0238190931727946258a2a92fb1d3462d487b90f628c44fe86750abe28ec5158459198a234c40c830f145e145c8028d670b924e4243dca2b147617fc49f89b508b221ec9e68a3b016628e4519916d0e2617fc43d8459127e26d44be88b9123e37447948e51154a27f45618cc5180e3b8233aca2d001619d4519800b145e28b40598a390b5e28ac21a850718d214b4368888d146a303460c85f5289521b62fb8ada8ceb28bc5198a3b1456182456d85af016628e217dc3430c5e1d74059869d1472254471d87751456158c17d8ed50e9628b44c5923e8cd307c46bb90328bc7014c37287171dde178c70385e10cd219d227bcb5f1ca110ee21d886d09ed18ee2e180c30c7536ce3b188fb172617048ef8c269b5b31bc93b4d958c0a060431a4b0796d22c1c10b4d93859602fc1784d778e8e42721f2c66d0cd607c41f24d71a27215026b6c5610a8a441c0684d2381ae1d5a045c08b0a5d1e4e010879282130cbc0844ccf8bfe333a47ac51711e9337e06b8cde918f0504463451b80e649ca16dc51705b5052e6ca82dc81af14640a5407181ae01c209dc13b00e105060a0807081a3034403840cf819e01c20a3c14700e102a605480708297146c03840a7814e01c2048c09100e1005e00b814a802b00540a54103802a040a690ca050b5e280a43ec87d1481345e53a85f714fd2f5616e8bfc82db05b40b18d0a81ff1d645ea87ad0f621c841ee8038815f02bc07f4d0f81b6158c0904ce98aae31dc9ea4cdf8bbe345a65bc9e7065e27fa60bc0b7093e305a5a0c9e713fe2d0451e4997932e3a440384ca5a5ea4b62359d24d0d6504f609e8070971f0e14069830485bf14145d642dd85ba0b7a292c7810a4a19aa083c8f9020e2d7c4714aed82b2058431a49b188b2141c44d88cd13611056023841488d711642868eb885b7036c2ea854483230d0c0c842b788b21434453419183824d6457682b6824703741a08563008e049c6c08123032211ac081852b05b6110c8348b8f060d11ae09183410ac636040c8846b0205)) (q (ReplayFast.packedGroup 6 0x31825d2c0d10a8d2e7600c866313a12d76140817100bd2cde07e93a8964703f43ce46478c8e34cc4f8480181aa151214ec2dd0ead038650880e113f22c2452e428b85161b6c36e829c81c328440708123144e0ca45268563068620045914b2188822f52070c10514ba038454080b3152a29ac4ee8967001629dc78587331135179e06e85e681c3297450880e1008e2c244fc8b211499038659b8a6b01662a540058a770b5e03845138be715120b9634e933881c329ac0598a95001629dc2d782e514ba2844584845913f24b1434e80e11aaa3a6259bca5d1422159458489f8966703442a24b218abe0642584cf530e8e1f2a576cd3111992ba60dc8b629537066400a4a9785ae265c12a8ac71a15274636386cb09ce125a004c009001526de02e84c320e926be54b8fc092fb29b450e89ef0a1a0cac1629110920f157c5e641278682158c0938b088fe317dc65847bd81a602d2380c70121f2166c2cf84e500351c060a28ae88bcf0c2c1028ba50a8e0c142208d5a86170c1c2f3830a8d3717dc2ff89068c23143499d43258c220c9448f461180a629343de800a864b2fd40298a4d00160c942e48a430bfe002c51e93c70246279a192cd4517ea212c0298a4d0016145c4a189b926ce279c38080f50c22184c51e845908a232a43a3851115e20c943cd869a8e032fd44f38ec908b228f2105c5172586082c38047bd8a2e4bf475487a126920f0c9618701891a1b9c2e8859f007a051a2f3c753166e356a1d9ce090766179a37fc65f1b69179e2f38e09173a081437f83090ea636846ad46ff9c1208142f38b9d0a7e1a343808db48d4b16a43de408d80ba1bfc046467596c24f3c00d446d82e20df21f9c27906f9039e073846d12b1083602f91390c9e12e42a040e7841a11b46ef83f31dfe0abc38e872d01ce006a1f9c20d0e3e2d821d8c3af1a9108361d8875908da08345e68e2d05f60b343f843b18eb211b43bb83270cea38b417d83f300a61a9486180b310da0d5c1d8881318422064579883b115e28044bb8a5a915f116465490b290db285c4f187cb13f51a9650a83f30eb211b43bb83270cea38b435287d580a62fea352c0b314960bec610883b12ee27fa33ac7591c5a386a1f9c7590cea29141ed83dd00362d8423684fd07e6445233ac7b116c21d648d345538f76203c0d6446d8c5e157c2b2846d0786154c17d86a50f3219d2352c7990a42212443a889b119a1a944f482cd15c60cbc50046a59fde33a422c855902fa50ec5a2818b0fce11bc3ea8459059a3ae465480428ceb148415a455388da0f841ef801b0eb22d8457f446d88da154a305c329065e278a27ac5af09e9154e2af85650f3214842a9860b059a0bea305c817103233a42fa87b30e0a421c500455385f61e64290821b059a205c409881915e633a42fa84f797ba1eca279c7b30e0a086c2a9869a88db34045b08efe88af244448f8e510fb10a669be8a55151245b453c422b8082233433a42298abe1dea079c50d0c1603cc2ab417d8d2e0a64349409d80b613fc25f9038807700ec6b34087a3f608ac3be8087163205f411485631be602746fc8c4b1b4508a63be8087163205f46d1822b013a37e422c8c4b198a37cc4668f1512fa1a9204ec22b013a227c57984590d2e086c6d1409d8efa021c58c817d013a1b3c63b82290a1a37cc4788f070ac600ec54d422988b20274764417d845608a4236877d010e2c640be833f001623c428385af013a37aca2742298efa021c58c846d001623c42d7809d15b505f63be8087163237e4236800b11e2141c04e82c51bc21164115409d8efa021c58c809d11e605f40058e2282fb1df40438b1902fa2c844da8caa83530b140fb8c4711da140c62d417d8efa02742ff88f2813b17d43be80871632014c3ac88f1211e0bec04b809d02fa17dc590417d8efa021c4d78b18813b1df40438b190bea1d64847805311e211b42d785071bea1b4411584350a5a2244488846507064ee419f8c92812f1df402988f1010e2c643ac80510d4a11b411586d10b5e21b43e68dfb1bf1021e6168e190efa025c590875f010e02740be84db035237cc3be8097164208ac3af88f916be240457988fb17262da470c88f326fa343430282290b7e39647f287851bf238740ae93a11ede11b20becb5d045502760be877d04561d7c4808af311e62d543be8097164208ac3af8bbb1ba223cc04e890115e647f447c8b5f11f630b44e8809716421d7c27b88f883531df404b8b2104561d7c4808af3120622ec47c8b5f177622bc368845702fa23cc0d48dd11c2506a63be8097164208ac3af890115e623e45af88af02fa23cc48188bb0da2115c8fe8bbf11f62e4c616860513a216fc0d4878502ba368c1128c4282fb3864616809716421df40be445796421df45aa845709e623cc349805309b63aac31948af8efa025c590822b013a23cc70c8c2d02fb1d7c043c053010e23c204eca830db227343af88f916be240457988fb11ae2e4c6168e1916aa480c3dc8cdd1c4a2ec4599829708a640c44db8fe51945021e2fb85a911f623e44818b93181a22ec3c2826f10ca14342ab8aed0c6a021c476857d02fa027464883532355025e115877d044a1d8448088251b46025c6f9875d00821a7c45782b3255d22be3b0890115e61b3c657873c819316d472b40978382025c23680c91c66) (ReplayFast.packedGroup 6 0x2e4c1c4878500060cb407640038006273a031c0991726223c13683890f0a12bc04080230fbe20c43ed881d0f86202c42a82c703f6331c12080a1026a018c0c2872e80070b8c76b800280c3273c130806113ea032c130838901322f2c163833514b201048148e4d03da008c42a8e15133a18bc9bd80f5109e2efc40c811108a205ec2a940cb84c22834030cbcb17260e243c2832d01da000e16380810132008c5c983890f0a223c25788ed0a0609b43ef88310c5e21545e582ef0a4e3ecc0658575000626240308240819702645c9888f04da0e243c284af004602042da87a70fb5026616388ed17960b1c1c482f317261e140af888f1a26020442a852701321fdc1328f5706c206142ba813510121fd406547f78132149c0af84af00421f0c3fb80cb8656032a4bac78b0d8d203e3178fb28fab196c66947a797260e2440787848e5f403c76c436581022e4c1c4888f0f0a16d440787a6804f014c0408bcb17260e24163888f0f0a1b3c3ea802712ea269c5a58b2f05de03b43d383650e5e263423289888e5f0b1c40781ad14bd0d961b28b93111e1b3c3ea802712ea269c3978060934f0b8c76b40619726223c29186d90712331c3c285a3095e18bc0408bcb058e2d2c59782ef01da3ecc05b87a71e6a151440e8561101e000c018897100c207ea407c855058e203a4bac05304c20b1c4ba47d58faa3bda397d16b01ad112e38f8b6108961c7400d86890e5e1a324bacfc514e5256e4ce895f154d22ae1308bcb14e62814a2c8a6e8c7b1ecc0078ba709fa0afc1fa91390ca90f763d787ad07b62d82013c05304c2020442a8bcb17260e2416380270c7a021c538899912b62a0c1ee8789165e16cc2da81f9138918f61b280530f3221541c482c70e2e25d445587af26aa34443a6861d16163f0c31e86410a823172455c3c307b63b645b0823521c61eb2013c26117960e24171802703d6344c45583dc8c6f196c93043dd865a2a2a013c365004e0f741ed801b16c22e9c27e871d057e0fd432a8657227218dc96b868c8c6f4b6c94e854b883213ba013c3650efa009c75d93550f661c7431b854b0e5e112c344472f83722fe4029872f0e5a06ec32a86570a72308a2a5c44b0d19009e1b2879917960e24163861d16c21c7c58582bd0c7a19043228407064e0bbc05b80270a963172013c36500a6098442a8389058e10947e18975151629c452b850d004e1d92455c65b0e2e2b9a2cac4e51f861a321b2c05304c202045e58b9307121df4163888f0f0a168c3118ecf139a253c5368e5906ca1e9c3fa832d05de23b405b85230a0602642a290bb01950d965c98053139a29b472c826107121e147678595134e1df43118a711dee0cb432d894f17260e243c2888f095e1b3c040885517960b1c59782ef115609b404c8443088232444e8880506c92736029826117260e243c28ecf065a0e245c98b5712a626443c285b5111e12bc040885517960b1c597826d138b1f6c407c8ed0aea3cfc0e791348b2b014c3338b9304c2203c5398a6d111e021c38b83890f0a2d342d186cf10aa0b1c4ba89c507863b6411a86c70e9616524e2c0530f5e1ecc3a684e51f860cb48db49758d921b1411a874b1ade0d6a407c05304c202045c98389058e223c3c2903516ae12bc76785b512a61f6c4a9899118ce41b2130c261052a2e4c447808710aa1b3c40745958b2a1eb2407c75901ce306438b87af0786068476c82350d92139410845958f5e0f0c0d08ed90b0a08d427286c885cb15047ec939284c30984070429584c235245c98d731b6a0e24130829505ca039c3be86230ac615de528831d93da312c50242e597262da43be8a7713b6157c2b28a6b0b5e165214ac26105c9003656f821b0019098640789cf0abe2f2c1c482c704c20a54522869d0ef60c9c59782ef03d602dc18e429584c22f2c59e89fe84c3273c407855f010221545e58389058e26d44e08b2f05de07ac05b900504c225dc18e8a6f1e6a265470a83c9052a3b6218ec55f0d3a36dc3a5874d19b22c6a14acbcb136a2704177809502a207b45a58b93005a1efc2d9882f0f121b5c8078291052a0c74425891f0f4615dc476426197960e2416389c105de2cbc5a5808110aa2e4c4f08975140a38541e480b91e6a3b6413081cf1e222b042d9881b0f121b6c0fd49c185c6182c7d849b983ee281a4d4c3c91ead203e00582c70107221447640819372203c4e089c513aa02040418bcb058e277459789ad03ee273434e8f0713522c3407a8cc126f52c3658689bd08d626b24eecddf13ba273c4da8da29bbf01446d1c9a9066a26b24e2cbcb07120b1c4e280b7266127166d18db51389368e40789c117260e243c285a310ba10941968da30ec536d62868ef69b47240443c901c901f2e4c6b985230b5e2714407800b13a92cf61948976901f2f2c1c482c71dee149c99841ad8a4e23b2030c335071240a403382e3167a3e844078da31a560184019833512062efc0d681109b4718bc0328b5700a626326bac5b503b9355602e80590be1352602980e09a63051c1bf4d018a46002a19bc0e114220cdc5494cab86622842651c0730a363d242cf42e985d2500a62ec52111d930b65c98cb497f739242c2859885a70b4c6104be78f861f6c40587bf081e35d24edc9db0f0a2a525eec07302ea05c462e849501692f262e481450c36))) (q (q (ReplayFast.packedGroup 6 0x2c3ac874f0e9a1d2c150831b0e32118424786e903fe2fec97086cb26320bec9138277008e01942958309214e246c03841ff85420c6c3c5870501661d64070874f0e9a1b040ff814507020dfc1e181a10706166c2d18d7d23e6347c52d41ff85420c6c3608fd9092a1c64247805d0a021ba438d800b0eb21d3417d85530a8e0194005874f0e9601c40ff91ec8aa71d643a7876b0ede1d1413d827d06060192247c2a106361e2c38280b300161d64070874f22a247042468fd90d824edc02f8671222e036c8e685f505f6154c74d88cf142d0c6e150800b0e9a1d2c18d848f22a21acc5fd85990d8a23d432589ba8d671d2c150848f2396002c3ac831b05f63f6488b8064891f1d2c374890f0d8e415c768431b80161d3c3a6874b091e12044b991cb027e167c3808171276d0a86059800b0a461d643a782a114fe294c53c8af514f62ffc4e488cd0fde3e12150c0b30eb203842ff86b314b64994546916f054245d418d8f708d671d6414c80870d660bec39485a30f0224444858b5f11591ca63ac80e10bfe3c0c043875901c217fc3a787290f421e741e188ad12221e0c1c18379238e37f49c38939117e2ca43d14939835a00c4043866d193e07dc22b8a0a915b03846a287a398ea211a394c08700161d64070874f0e9a247c48e88c321b22e4c33684250f0607ac42e8541070637f42b18c990e011ace3ac829901c217fc3a78c2f00ca247c48e8f03118635145c9833f1af6211a325c0192159023e3a58687088611040bd86890abe1d643a7874d01c6192c89c8cef0a8a47340b5808e8c971d643a7828104f625041bc83d51c0905ee3a6874b13a21b1c498878b02f62374359419183221e2a29ac74b2366120489c85348c7f1a745f68ce6836f1164607408f87c618b4329400d8d3a3e3c0c880e7011e0f8c316800c811f1d2c325816f136e410c02f400d8d3a3e3c0c8877b01661d2c1f1865700361ca415486870d1200346aa808f189d00360f580e70b460c9c382874f22720a044a089391c360bec0db8a0f22de00320dbc32717be28520c8c565008e064405980e70e0a06dc456863f0ca61e8c498c5c900151e8e07380e1147a1c145ff8af312422c8a31fc75b0aca011c0c881b701c21d3c2fa81a1033e066c090877911ee18fc3d148ad836e15941a092c5024a1cb40cf86568a3b0e5c28e4873a3320b02427c9b3096a2e72160c741233e0b0204ec09d0a81111e22c8a991a29027604e8446909b1f941c0881d83363072407c3a3208e133a404c2cd146d1fee5228d43148d1fe65498ca7146d1fde36684e51a991f0e1cb8faa8f4f077c067865d04111a3e029833d072e0b5c5c683d90d1e39540da8017002a033c182468f872e2dd233cc03111c63744628455d803244ca2adcd5b171d082e61b8b88806f1a2c34787530cbe19745f680d3061100d632d86e327f21cec27e8fc30d8900c601887a6806706b42d48e2b0f0a15ec2be826f0946054c46f40318062267401a80371c061d7a018c55d0062082a004c00b0abe0022018c0310cf22602018c00b04520c9c56780b7006a00c4019803712e232fc08787471bae1fea105c00b00a626942ae8035006e26442ff855b113e228c5fa8af310a2247c5de89990f8625c45eb83c300a6269401a8033006e38e4816897904160bea3e1c56312a226022adc053134a26442ff8033006e156a2aec035006600dc3e1899d0fee265434b88cd11a62f1c40c8931131215744c680531aae26946b389910bfe156a2aec7c3133a261401b80350d2e234c40c80330a1a3c2c2ae89910c12039c07047f78f861a744ce47c38eba01ac3d3c98d0a1a00d4019803720c51e3632f865d17490d462be83510f411cbe039813d01690f9e1f38a1c8dd709541268141026e122c02f46758cea1b9459880b3150a1e3c5a386eb16ed19d605986e514b21e4405984c914ce10d43728b3114460e7451b8c4d058e17142838c21141a22fc6af45c5816629ca2a9c2fb1556247c48e884b04c23292293c00b164512be07a832106461d1c0c68d0486cb1bd45bb8d8e86bb176c80d42ef9c5a37dc38e86748527000c5bc426d873a1d3c03f8b110f2107ee09d805e83db1d342b0919101b633ba0d6c1ad1359073e2d184c31a0e35f20d6c21b137a3ef422c8baf10e505ee995861b0b35032e3fc8634817b06e4325878c81430cf49d54099849a0dfa040c45901ea0cac5598c0d192e32a422893c71d425192033cbed0df24dba001c389058e0b8c5e588550102009c04c802300062694508833700ca07b417780b70142032c0338f5d02a202f44fc8a6b06ba44d40e0856105262974023812101d619ec10d83c7109a189c66d413596a634aa065c26105c6009c0018a9300ca18bc5e58389058e0cdc177809914223d14a2c89a5004602045c9888f0f0a12bc3e188df115a0d940d685c48143009c0018a4c80c3189c34b4003800609840308a4880c71584971406184c2000c4ce80610132008c040885517260e24447878504da12bc05083c91db2073c03181f711be02640118b93111e0e243c284af04da02046488027058e0b8c1b288ed00ca3d0440740639726223c1c48785095e0264136802301021f6c130899d058e1e9c03188ec8143098442a8bcb07121df416382e3069a05342df815501da29f41ae832703820f0c64e40039796) (ReplayFast.packedGroup 6 0x246a07eca0313d63d4c527408f8166296a033c565001a019c1a0877b0d3a02cc004875901c203f451e8a3f10fa2b6c5224067801200344428a1513fe28f4162892a801b00243a6874b0abe06b434e820d011e08a403381ed0d0e1a2446e844104f6034439e800d0a8908a6047820d035a1a742af8f8e811f08340048759136a14d431f821b011e278c50b835708b20ef2047c759001206b410689b501660c8c29a863f0d3a08a419380e1058a2b7c424884b052a247c17d808f098229449c08c128c7f03ec4fd89e1140237246a393c686470c8c50745358eb20384004820d136a0f2417d808f0c7e14d41ab87488cf70c3c50b463f8e8e0b1450d8a170c5b4e1c8ad4535936a08344368851136a06b434e8229064e14d44f48a0101ea19ea29ac9b5001213061ab84591d72116484889e0811f08340d6869d001200d43718b731212023a106c1ad0abe1d343a58ce30c7d06b60d6888300121d3c49c833f0a6a086c10692cb060607ac8e384c113d20d5c197862d045a0acc20084090786064c4ec90c706fe0bea316c74f1042207c15a8ab305f631e404044c1835a14d444188a6841b157c3a68ce300121d648c183a906ba083426081b907f6456431648a784361d6400480e106ae3d4c4f68609049d14d60d6855f11061d3467187590012038450280fb14020d5c22c8da5269a229c38282fb0a6a282a49cc9ff035a220c0048a3d12630d5c48dc459198a234c40c8ca913cd06b62af81ad136a291451e8a1508b227fc318c74d0c6106b63ac80e1035a1824286891b125f285c4f18f5313f5246e16289c11236439a495c4591d71246e16280f50e9223b4428889b06424f1c10d8a008e7f0b3c16883d1079e1adc83141ad8abe00243a68a6f1482286c4da89c11346281410d81ac89831d3489c84c100bd0c8e52d89f7189628920d6cc5b0e7d020607a832f064501860d68080806300c40d68060921f06b44ad48df835a237a47ac1ad1e09233e01881ad17cd11c601881ad08e11cce0d68732845700c40d6822a851706b414541a9806206a222bc031035a115a1fbc1ad00620fda1f2c1ad00620f92456c031188d21ae0d680311b591e4e01881ad0f2521760188bc2906b06b4583423f806206b411f4005835a0012408c1ad00622ac2016c1ad006200b2313c031035a189a27ac031035a13d23f7c031035a41e2377c1ad0ddd11260d680310891065e0d68196805f00c40d6802e81ef00c40d680f68c2b00c40d68614816306b401880b0813f06b404f436d806206b41b647e7835a3bea2e3c0310b8d1f8e018886a8dc306b4370401d806200723efc03123591f760d690be810b00c4042446f835a00c423747db835a00c466143c5835a0f123ecc1ad006240023eac031035a3c423e2c1ad006245323e0c1ad1ba91efe0d690808a1306b428447bb806206b45cd476f806206b476f476b80623cfa3a2c03121991cbe01881ad13bd1ca60d680311fed1c060d680311ed11ade0d689d68d6700c47a0469b835a00c46ed468b806206b44e94685835a3eca338c031035a3342325c031138510ae01881ad0855162e0188c14800f00c4003455380621f02295c0310f75146e01881ad1021123e01887be87d700c45604395806206b45524385806206b43f34325835a00c43f1431b806206b43e24319806206b43ee4069806206b403442db835a1f7a025c1ad00950a960d687da854306b45614283835a324212dc031157107a60d689ca832306b401887d882f700c40d68c62827306b457c403b835a2bc2004c00b0eb21d3c3a6874b027224c45678d670abe05ec8dd9235028a00243678395050a0a0c13c837900762bf48838c3b014e47140f4403b9ace109407082ab2522051c28d92f30bea0f542c54009801604e46b3893102f646ec212855f159e00243ac80e10e9a00ec61d81911fb216642fa92fd235e247c04390d8832305943a6910719de2374053417b8272002c2af8d6712621d2c0c886e315fa441c2218b7319be24240bd41918016157c6b3825b05b606448d9425b8016359c498874d0abe1d2c4958fd919c647043c58eb4841f04f4192420196be07fe97e813d8d36290a09cc1ff02721be40ff874b1d4604e40ff874b19a609ec02e867f15a504e610081ff00161d643a6874b22a204f4150867f2376110c02f85ed027e04e42a2876f054a0c641f58e54827b07fc100831b00164544059874d0d9e0e148dd844308821a141ca805f0ede158c09e813f041e379c5fd420f8eb2038417d83c91c3604a43a7874b00f6417c12d8e5503d2292c414820f106a4e1c65643858d9e07fc100831b0016454405987590e9e1d343a5885d0a8202dc3b5876f0ac61a2c35b8c991d2e167c839801b096e12640d0819516ba00643b6840305f6292c414893d14290c6e00591510e9a0c6c1c2859f237612dc9754385801645443a6874b072a1dac3b78385091e445c42e921f014e2fec7578598891f1d3c221868521d10c6e005874b19a6080c150867f2376110409e8ce685431d343a58d250d0d08060ff800b0e9e1d343a586e30faa08048a8803d125e2fec246805f0542037c101872f027a17cc55b42a1801607fc3a686e30e9608048a8892f17f612343ea805f0eb2081c5a4917f027e35e42c8420183fe1b8c3ea87590e9e081413a820105022afc6988b4883ff)) (q (ReplayFast.packedGroup 6 0x145c8d884950cc239248a8824d25c20a14849411980a62f241f98115149248b40a28179023217d48f98c610b4631b40354119949629249168b4f149a48b43ce8a47142a1d8c47d8b931486250c0c84115801200641f98bc9028a014c1eb8e2904ba06546308ab70b46174c2e88399125209e41398115036a050c20081a5064e04643b88ad2823304640358911122a2eec45d876314fa16ac31a4119952247cc5e98a7e822b0f5c0a2819518c217444948ab704e6097403c85170b42379c1cc8009003201dc3b6874f0ea6068c1ff80af023204542a3419584ba0f5c71480090032051428b81950cfe392465184890a9215041e091671252016413988d1023a0ffa33fc19507ae05148a885d1125209cc5b144b78da6065a12ec3d70012051428b84951c92444c8a8824d125101ae04387808013002433f84b68013051412e8c6105ba2adc82083d700a619fc004824d157609f402685170b421d5c35e806b0e7919fe0a2825d18c2174c55b805305ba41041eb8009049a2aec1c18bc90786168c0708a4b0f0a242c5af813d0f41097600482dd0a2e06840cf88370eb23922004c2dd028a01e428b825d03420e0446381e70cfe00243ab467f8a2e0b7403c825d034205141c088c703ce1d5c25bc0530eb512665488cc715090fce0a280790a2e0fcc33f873f05ba1bcc82083810e96454455b8e49033e1d6424c88c7096e076c6694759828a0dec820848d0b222f7402f473f8e7e1b8c55f803d049a454239fc4410cba00641f9867f028a01dc3b682d70e7e0f0455b473f80d64c421e0c01900ee145c8a882591c921524849848922ca05c48b383c087e7051403b85170012013c1f99151156e39240d086ef0a921bcc244849500be09640b890928de7013c5ea88c68ddf145c2208bd523750fce00481450a2e0fcc22082dd17aa4a8c82043f38a2e002402781450dde41043a982d716061a3414283f28ddf145c0d0869d0ddd19fe28b81a1028a2adc39f86f3028a068455b819d0a2e19fc95184410dc60b7446e80b48e7f05140d08c61156e145c29f86f380d61bbe03c93110de6197412e467980e6051c2cf446388c61e82318c6d90dae0a0a2d5ca7d176a17dc0298a728ab3160c2bf876b0b560a9229aced7248e283218ec203205d09b61ec826c852b23e4606890115e600a69ce8558801b02cc0148a4b00520034521800d0eb202cc01480091daa03844a18a411326143429a81ed17ea3c2c51e427b8e9e1d2c6b2824d16020dec2018e55036a3ad4665805e81d30cac162891f123a248c4258b931176311435287850e8a0f3c729821f195900a600680b300520a5413d87590012296c2868ed501d100a614a827b0eb200240068ed501c200a4318831d0bcb158c2f289ee863b1d6400482950a1a038413d82c5001a3b5478086791bc20c7456b46798c6200a413d82950a1a0b14004800d0e9a1d2c2d18eab0b5215142a089ef01b6109433c8a790dc6441c22189d101a2092c02f4679984226e445f866e8c6309ec14a82c50eb200240068ed501ea17b62868f9b0aad179616285a9063900a613d82950eb20024059800d0c4600a22a9c8b90cf100a676a80e100521434605855314c24d2c5278bf510f6304448f8dd103020f3c32545538a6a254c3d28835113514d6162831c805314340708105005203f218ec50d15d623b440a83d1113622dc48e8d9d0cf10a5613d82c50eb20024059800d1daa03845368a75052a22143118a5f1e023194538885d1a3610945288adb27f229ba14ac00904f6294414a8a6f0d3a3c1c18e42958012294422c800d0eb209ec76a90c106ae28142b1863084f71d64004800d1daa09ec50d82950a172944091845913da3b2444f8af3198a281214ac0b3001209ec53a800d14da1d6476a80e1110a297c114889b17ea2da45c987ba84f70a5413d43bd891e0e1214ac7590012003476a80e1052a294c285879d123e2fd41de450b867e1d64004800d1daa03843a7874b0e0a2bd42858bf5123e4ba43d0839709024d241e192cb1766100c0b585ed014e122c75a450b94a60ef69e387a5024627ba14ac50d0eb20024059800d1daa038414a879d123e24745fa8c771b3a296c4a389e902461ccc5274295867e14343ac80090166003476a80e10e0a0a5452d93810b520ef445b891d185e2f5c17d83c3072e2b321dec5a90eb200240068ed50e962e4c432857b08e62af43624295867e14343ac8009001a3b54070874f0e9631dc608889b07860f2443282fb155a1f0c3f68397025239541bc858303b609d412c84731d6909ee2868759001202cc0068ed501c21d3c3a58a25143a16a450b8c771822226c5fa83c910ca247c17d857b0c92335c42b847314421c141cd8eb4845331dc528420d8aa6202a0d6c50d143503ee2f28e0916ee3cb2006c0b30019019e50b8f5313c500363ac800d008e019c0d68009110a03ec674889f15e6226c5b480e1041a28045078d210c1e2b6c2968229141108363ac800d008e019c0d68009110a03ec674889b16d22ea4451885101c2083445389e8845310949fc420d843603d419780810e7e0c8207dc759001a011c0338009110a038430480fb14a23d4c4f6408b82b2030c04540678a16019a0f6c8a91222247c2be857b1d361bba0d6c00d00ce002444280470a1603f2033c9ff147a0034004888500ce) (ReplayFast.packedGroup 6 0x294c53c8523001634742a141ef9486165c50e852313de294c4a9800d00de29e4310800b140e009c68e80410a0e25ac67e8c69111a224c0f581ef0db621e46fe87ff129a0bec3ef88868b2f165c291800b004d165e2e280e113de031428382170b2e223444b8b29108a2c540f58b73234517162918053004e141c2b4859793de231452945698ad225622a1c14b15b507260b581c889e725bc5004323816608ca158c14106f508ce2a1800b04660ac42b284f323e6150c1918a8714b629a43118ada8563165c52d4233941e150c53484f3001608cc28383230b8a2a54474821b0f4a289442d832905611e960068c088b8b27dc5258a5b0a8629a41918a87001a2f345078f311449150e52d85430b2f27dc5848a0e8aef35447204543801a3c5452543239496003434e8b3f0eea0d0c19144f381ce296c02980270a1a345c6bb8a0e85b30b645d5414b829613cc3cc8aae89e70384006813d04c317d42a1414b81fe171409e800d0bea052c19f806f0aee09842a180e084c317d43cc91e10e0e373c5b88ed482970f9c09e800d0bea052c76a908f05f609844668849058e01442bb89c115be0f0c279414b80a603842fa80ff0b8a145c2bb806505f61c1c10d814b23c20f9c1628329195a0f0c006804f0b2e348c16e84410d3a3bf22cbc7530f49052e2cb904881ff04f42fa80ff01c2052c17d87991daa04f400685f51a762cfc032414b8f323b5400685f50296002a40ec00d18a51e9632e814726391e3619286308aef15dc50345c594f615de2ff85f701c2014c013414b8012145c8bf8f6b0f161ba4126939f02961b246989057265d150e3d887ad0e3a003a189d055119a0c4a285ce6b0d6d105647d88f91e6a2acc3f343b9867a150a003c2c9059619bc0038f36866b1d443c642f38ea21512145cb011a21025e073800d171a423c40e84d0804f290404b8a1b016629d4119800d051627b41798a711d3e1c5c17d87af004e0f0c4ae42f3812e286c502828b13da0cd42bb8a6f03ee02cc53a8233194222fc4648b29108a2cbc17d8caf09a10a2e2bb8a6f14a208cc0288a5f086a039c0598623140a025c50d81f723a9025e0598a750466039c2bb8a6f1482294414589ed00a21a3c52f862305f6022456d80970bea03fa145ca51140a04141ab8f5284672904179857714de08cc52f828b14360cfc4428c9314a10a2e14582fb0eba171453a8389107d08ce3ae85c514ea0a2c17d823314da0384502857714de00344838a1b071210b2179c577046629b41dc800d05e6241c4c5828b10c50bce3d28a7507720a2c17d8a050aee29bc50d81f711560b1c42482f310822b9420a89ed066a0a2c17d80e1138e281220ac57714de003478a8a5f164a2942179c7a514ea0a2c17d82c7140a15dc53781f707720e0c1198a6d165e0bcc1938335016e10544f643b98eba1714145823314da00341dc898b10450a2e14583830a16286c3d28a75107f0384502857714de10b60fb82c506520bb46f48bcb0dba22b2145c50b143628142bb8a6f10ba1b3c14583c308590a2e520823314da0a2c42e8e63037e1ba441f485d8a1629041458577104e21f442e83d504a62fda43eca41046629b4145878b07ae06e441fc83f080921762bb828b0a162904413823314da20dc41fc2b30a16286c5028329058a08cc536857714de07dc10d822d10422f1c84e88ed0cde297c28184250abe35c241bc74109fa13fc574801a904f017415f824d173a412a411ca0512622942285c577046629b452081e185ae003419f83971bfa4dfc48381e085171e941198a6d0aee0034478828b14360b5c520833f072e241c1828885016e2252145ca710aee29bc3d28a75140a328445f8b291b9e0382119c83514be2904119850b143508ce006883514be29445028f1513da01042bb8a6f0eba171453a894f03ee0cd441388c3104620fc117823318d60a2c6b1482781c220d452f800d1e2a27b450283350aee29bc0fb8a5100821d742e28a75129e244448f90351cb2437415088391fda20844138bc7177e2f5c66b8ec50d3520d63178ed50a462214502821b049e29423f6c7bf0f09142e3178ed50a151f0e42e8d1a8f7744dc3cf45778aee29023d2c75d0b8915de00687a500de15da3d2c00d06863d9a2bbc57714351dee2dd82dc8ee30b5c852475980f601dc2c2473f918218a2379ca0d13ea3d4c52c40298e8e2ca460680288d7b15f4356c86511350fde11d823707ed19fe4f685f713dd179e16b8b1721da41422c3c00d05ae095469143c1878211fa210c0d70a910ffe038854487e703742f390f501ad0f06433839484f300342af8db684bb196c36241f381be1bfc894805e836b036c0bb41959ab62c7a0c8c1f3071e41b20a1d0ed21f10466135811582c21a12004c51700ee05141f98009003204540a1811905ae1db40d08c61156e16842d185d3073e10841a3875704ea00343568c948233050c0048019028a145c08c85d31c92318465184890782459437e87948233050c08a800900320fcc0a28517023206542fa81b5032224745c98d19194615020dac0090032050c0a28077032a06843b68753023201e428b8563036a392429c9258836b050c00480790a2e161c6f38549078201644684195828a050c08c811517920fcc63085a3149601ac4858b5f027a064602992fd01c1046608c81438012))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde010801d01761a7400687750a463614037898b01ce1d443a9865b0cba030c0ec803700ee038c17f80b481c74c4c09d8bed03ea18ac8ce407780360fa4477911d02762fb473a403780ee038c8cb84ff239e43b46938141006e09d47ee41d9803a039c010800d017601bc291800b004e141c4c58210818702ec32d8753003a039c010800d0d3a148c6c2806f0016009c4c580e101d602ac0808077033a1db447b89a08177148c010801d0016009c2d78507001a262c07380e101862cfc19f8bcd03b21b3c04380bb1152244448f8465070607bc7458223041237f417d860906a107be02e82bf1be207bc1e18dc10e81088e989838301ce038468593dd05f606fc0b98351081217d4700421191ee2d020fac05d111107be32684ff1ef9030e00e80e700420034291800b004e16bc4c580e1148a28f421a8d1b111a303459b40bb804e16bc2838523003a039c07088c311222fd4602852f0a5a191c26b86dd0176030c40a82cf0fdd07662d785070a4631ec3588911118622445fa852d0c8e135c2178437086a02ec0618701140106160b9865881171b1c7fe87408043007400681ef03b2008430589c113f500866808027030a022c48885af0a0e224401088c3102a0b8416282cf142e278c4fd8b2503ea13d2045c185003a3404108834d004e16bc28380e701c231ec232826f044624ec50f8a1713c627ec36d804101161f72111c06b0d4232d411182c5102a30844098749123e22fc4468af310a23a542798be50d3631c2111c95705c2237c25692948423009c2d7850705f6386c67a8d7311ca287a0f7c01d142a061429180e701c2002c52280270a0e16bc2cb8785147a244421a8d2883cf00341a241859a02009c2d78507003a039c070800d1b6e15943048ce911362fd45c98865123e11940c2878083b3159477c41cb8442088c15582ad1d99008601280210a65069e23989b2803b00740d38523001a072c4ac869d164d072e0a5801d00a6009c0f781d903ce072c17d41e7810e141c2dc82cd1bc24c7c610881708b222fc44688191066295450090ff19da024c7a587008397076400e81a700a6148c00682d7103a37dc0e5884d0f5e30740cd876d11820aea0e5c01d103a069c16b809700a6076404385230296009c28381ef0b7200343be87ab1a96138410881cb11821d5c0f3825d10e61c0c833849d15360dfc1c187891222242c461889117ea127c40a88590a5a4d7418f82d11dc21e4a12ec059073e2a6c2264211803a207400687ab1a9613840d382d703b2052c02981ef0422017412e80b7233a14dc65e874084bb148c2dc877d093e24440354211803a207400687ab1a9613840d083c3034e0b5c04b81d9010e052c02981ef0b72148c3be82c120ce097405b8211093e1d5c48886650f12005c1c18aca84bb08240d382d7003a025c02980270a0e0c1c1a08b408423014c291877d016e02a424f80171222376456541d9829600740d3805303de16e4291800d0efa306438b87af03420844272825d0d9e1ba473186e703b21cfc4dd8c170bcd07663a986630cc232f40698aa30bce076212ecc1909c2139400687170f5e1b1436491590cc609cc89280970581077e0428230834f069c0a5801d00a6009c28381ef0b72077c12e8f0b15b6226c17088ec84bb014c013850714aa251c5008133865204ca0efca1f15b6285a0d3c1ef034e04140a5801d00a6009c2dc825d036e00840ef425d803a1a747088a3c83bf3c2c399889a834f052c00e8053004e141c0f785b9034e077c49d8d3301ea226c4518b6910ca2144297852d0af602ec20784a104ba199c4fd8f53065e086c3f182cf0641097600e8053004e07bc2dc814b0a0e069c0ef8d33113621942bd8b690a5a128429780c301762f1c49d8a1f11da32c416788cf1dc227ea0efc1a702960074029802703de3b7469c888c834f278c49985230296007402980270a0e07bc2dc89e1138204cc2b489f082670b1498f90c103ee23b4409874918424a5422e8821113623345728845111a10dc1448d9323a21ca200ec52303de1e9412e89231176247c448891d0a0e00740f785b90a5a1a742dc80e117261e042fd850710ca15ec251878504de15f40a986cf004a10941418def0d0e20140ef865d102a02441a98133034e1cca12ec1ef01c217ec2838571003a148c2dc800d04ba14b421293f925fa01bc2a183431c4a134a1c9c09502a204ca12ec0e10bf6141c2dc888d1122216448887810f0a0616137857d02a61b3c2bd84a308e61e843ce88e3030a1c1435184d504ba2b1200ecd01004e07bc07085fb0a0e16e400e891f123a22445c988650f0201ac3c2857b0afa128c350815304de1884570894705b6217c40a8ca7058a0e4a00ec1ef01c217ec28385b90f421e7474d83c30e0a0bec00e888d11222164488857b0afa1e0423f806a803b03840f785fb1d360bec3ce87050f420f0c28385b91046007445489110af615f43c0847f8f0a11cc09486cf07061e1a00ec1ef0b7203842fd879d10461a8472888e30a0e007452a8431126a14b41ca842710ce21a423f857b122e20cc36f891504de1e1200ece510bf6238c2838ae1128e24d400e4823a7022b8490147a5801620d2310c95711bd007600e83848b8b2d7c42c88568b2f0e3c4ff82c5065207dc47688ac8a8700347b341ef948607bc1a1800d1ece) (ReplayFast.packedGroup 6 0x286a108c21114ed09a65cc8a4084230f7c0138a730ec223e455980111409066e1f785910336059c00a41e583ca044438b862483cb17d433180191d9a1fdc0ed81e504d2084415586c509ca125c25a8027022229d41ef8a730e9a28bc2fa8763055623ec362800309ca286c7e188a085571b3c517811114da009c5398a7507be39bc7bb838314360c0c52082ab067a29bc4f6836d140909a608886250cc600643fb81e522d21d5a108c4c9148104460888a40835343b4221868d04060c0421041a188b20c944aa846e8273116448088f915e630347e88bff0d2e1c2409c4189a516274208cc2af034213b400d411194a20f7c0138a730eca36fc0888a1b04d206a453a81890232084453886e30cb60efc47d8003145e0fbc5fb86c5121207ec1bd82dd153a1a32108c3bf042209a40c48a05035229d40888a1b11f624040018af3145e373c53b87b31a222c2c3228dc48423009c53981a914ea09a40c4811917da06fc202821114ee1cdc36783df0ec21f4447c85a316be19542fa8e24823306a453a862f14a204640888a1b035229d41348a6f077e23ec0018a2f120220940c483df07f62fdc1298837056628140fb821b04590fee0888a1b035229d452883bf11f62e4c81a8bc70c5e253c36787830f0228140fb8e731ee604520c4c1a914ea044450d818909fe459c114ca2f000623ec1df4189835229d41ef802714e6044450d81890d9e08a45378bed07363ddc5174229940a0f7c0138a73022233cc50d4189870606a453a83df04d2009c539874107f60af45028d1114ee1d840ee890111f2168c5798b5f181a19542fa802714e61e844a78a510452383c7e88bf308b214440c481e90d2d06a60d48c5714dd06a6134840d08ea06a422686450e6e10120d4c47504d2009c5398111143606a43cb86cf17c206fc201832719e6281223ac02714e6044450d8383073a28bc7a88a04881b10345bb85e109fe1bec32a83fb0e811036206844d17c21cdc71a444d89fe422c8d08739185110360d48797286e2f820fdc253049a1bac00d848721d607ea1edc0271bca29ca14ac4bd190909a60138a730222286c19683c30222286c162802714e61d9447c8ab315be281203ac3d500e9088e14a8764822310341ef802714e6044453b8a0504361d8447d890111f22e4c5798ab3181a088c27b85f516c21c7c15e847f0142099e4f689a31c8e3412111c3c307b23b4c517413589fa13fc00d91831d760f6c15e924a8233009c53983df0ec223ec5e38a6f19aa2e4c4a78a71010e01ac66381191a8504461ef802714e62d3c0138a73081a04443828aab145e28143ce85f507be1d844808af3026a088c3e881b90e62340a09ac1110e0a2aac5178397004e29cc3cf83c307be1d844808af3140a088c09a81b913da0cf42014135804e29cc1ef8761120221e441288f902221c143cf83cf0f3a383409a8a5084471e2c24f413580823f9c22682690109044620683df004e29cc171894f0ec223ec47c890317262efc23a847f014227b4111834d093a13c45288a05008204d413386cf106e37140d289a30221099e3b08901104a23ec5c987d10f0612ac0b087dd04d6099a24ec02714e610341ef876111f223ec5c9847f0142088c1a6890115e61d0436787d10f06127453786e3140a127e6e78a70893b05845e382e3129e19b41358fcd0fb9099e1338ec288ff0e0c8c1878309fe1b3c3a04475804e29cc1ef876111f23034480882505662814528844d13da0cf41ff888504524574670444d804e29cc0828ec301ea088c0f58bc105ae0e5c91144378db60a8208ccc7f023110d605b8bc0881b316453a42239566009c1118a728813009c53983df0ec62eec3be894f14da188c15143ff838215840238d8087bf009c539833114090f4e03e886a877f009c3af8a7286a705743ee431f881a0c7a1a8ca6f00a62a221a1c76311f22eb418fc3251b660a0a183c3d30632218217fc0d707fd00f6004803d05ba051c1c0907304a6006a160cbbb03b2154a15dd17122c2386a156cd5b132d0aae36786ed1cde037c83242a39172244448f8dd10c661e043c2858b09521efa13ad159288d09ce1f083df00361c74372827515fe139413986c884eb1b943a586c704e70d9c3c8425d87460b5c267880f248a05a40ed83be844727b4517833326f5084615e872b1a2107d63a783dc83df0afc5b141df88ea16b42bd41d9920622ec47c8b5f1b2906a68c78e0682ff064410d81de81c71a4476440c381c601dc0708a3d003a28fc06184590296158c4f393c713ce250c17188a317ea214448f8bf310520b1474a8e39263e00ec2888de081c701dc51e8a4300a6009c28682a2818728f403b8a4313fe030c0298959004e29140fb80e30ff619cc45f40e3983217d40298c1b004d030e4ff8a3d128601dc521877d01c2030c01389930bf61434785887b1822226c44f8bf502fe2e4c57988b90d4a1e1495b87448187007451f8517017701dc07089cf05f627fc00e8a3f05c6030c0718a45085a0e3c05d40e3801a1a745a840c381c201dc0a58f0281770ca40d4407781ce038401a855f13fe0ca413c8a45085a0e3c0d440378abe00342e48d670a2e1bbc883804f028d00d600e8a3e8043288406289f2803b0084291801d01ce0384006800b004e141c2d780bb00de1a7401b8b7f0a4e1c1401a860925f9)) (q (ReplayFast.packedGroup 6 0x26cc23984b104e603fc2bd85a926c109ce2af865084e325841194119801a0b5c7488f6b254a36f46dd80b5033a046402a8271049a0d9c8284271868e1b248a390ec80ab1c8c02a41198d860d1c87684b509661522072c00d00a6145c0048f6b02320fa407282a7068e43b424691128233145c03a8dc7092617448a885a122ce093408c837f0ea62b62072c00d0a2e3dac0048053078648441f4805501ca31842cf849504da09c42af81e684e300242c240e580a603841d282330b4617248a8939f01ca0e0c3c2890b16be052c3d0426d81ae158c599426989de006a133c91117ea25a212ece2b148508a600e832284231504603854883cb0bec51b41cd81c22a4a0d4c2a119c90626371865b0d8e1b1482b91b482ff198c47541499b56320209cc6ff0cfa33aa08ec1e501ad04463ca8383236d03de32e8da081c71e545fb824d1c11020e3d78b0515a101fe38b86e50f2209cc3d79165074e1d2c5828eb4808b1c5c3d787b30e821d2c8ac82950a01009e165848e802729040138a7301c6286c0228a7501ee01fc1e183d914ee0cb43b188f916be2ec40098a7080ff011453a808301ee04442f5839d099e01fc73e8bc51b8a2c7207dc39d07b209b43d887af183a3d643958e3081ef020c0138a7301c6286c51782c7110a4cea04fc0fb2351020e0228b9914e901160718a1b04520444536804514ee020c3028027077e23e45af8a51126a038c50d88fb1726396448188bb12022bcc41283df14e6253c736809f140a0e5410d819102fe1a641508467008216f43258638813f038c50d82c5004e29cc3cd92cf1409020e0888045077e23e45af8a5114ee29b449a80e3143623ec5c98e59120622ec5598bcb07be253c4718f2907b60b141ca8ded05410116013811107be29cc0718a1b14da253c3b188fb11f2240c5c98ab3177e22ec16280f71cb2027c0228083020a168c3c087850c6a18cc1c78149095223d204fc5110a1e17f4300854f0076325a041c0f7004e29cc1ef876312062efc47c80e31436253c022808314e2294409c8e0e808b14442878c0d15660444536894f13da099c6e48ea100c2086c10e803b0b8e011476240838e2e3a7c0418a5f01ee140c0718a1b058a0f6401383df14e6253c528809f084a46dc2a085490706047413d40f781c6286c16283008107009c539811114da038c50d83df0ec623ec5b485b9172603dc291808281ef0ba43c240e38422009c53983df0ec623e460680f714e2038c38b83d903124d54442868f0bea34144f6418981ee29c40c48211039a1d2c0d4848104ba398c37180df03f909761cb874b0d8a1b1c26e849103f601c4556920b283d08465178211145e0b340138a7307be1d8c47d8083145e0b340e6874f0e96009c53983df0ec623e455980f714e2062412e920913460c8410d8a0484bb1c5c1d5918307522b1c73182951ad507360e680e283fb0e5c16b905083530e5c07b8a7100ea0fbc3b88aad04a607ec1388141026e198475a40e394ee06a453a802714e60f7c3b188f9181a2acc5af82e3022229b476a88fd185e102451793a113da038c13341cd804e29cc1ef876311f22acc07b8a71129e3a7c38b8a2f0f5e1eb416683c3001e17d498f84c70fcd06a607b826114e103de0138a7302221a841718a6d129e06a4537875f11f623e45e38b93156630340fe8a7507be01ac6638d4307f60aac31185bf070607ac1dc87dd13460b3461c8321039a03da0fec02714e60444350825d145e0b3499d9171110906a60d48b9114e903de7f2826905060b342e380f68353294450283bf11f230344808af311f60f7c0d481fd06da0a241668a2f081a22ba144c02702220efc47c8c0d14e629b414483df05562acc47d8b93129e30e407b8a2f081a27b469e89a31a0a2b8c22a902b0bfe0c1a206c39705ae0f7c3be8111004e29cc19e93a1060a297c3118d3681ef0a247f2826901ed0db60138a73022229b41ef82ab077e23ec5c9894f0e8e221428785110b8e14ac1b693a1145e3f94134828286db04441df8903177e23e4559890110f20f7c53689ed13462b8c020902b1f6e3b141ca41fd95660b3c10987e1064223b411e840c835328141df88f9156623ec1ef82e303d60db40fe8213064223b40d4840d934622149d08a2e83fb009c53983df07f6199c4a7830103fa171c40d43fb8db209ac737436d804e29cc16182cd145e0e5c817830913da268c21a43019dc60efa155c5bd0dae1f420d4c027077e06a453942698db20e2c737425d80fe2e6412e4261875a39f20f2ca4103ca1d34130802714e60f7c3b188f9181a140c2ab826912ca286a134c02714e6140c4d193a1140a1c4451741e5804e29cc08883df0ec623e45af818914e229b463a8a768313009c53983df0ec6009c5398189145e06a64c18a04831306a40c483d9148106a653b8189078604441df88f916be06a47e487a08353009c00c81a90cc61d6c14e41a9842228ba0c4c11114da009c539894f031229bc1348a7507be1d8447d890111f22e4c5798b5f035229dc49a81e514360aac5178fdf1c9e3f9443542ab84aa1dc452041e5804e29cc1ef876111f22d7c0888a6d126a240457988fb1726253c81a80031cb228bc4358605269106a60f29354831307949aa86630032009c5398211145e09541f785910706059c3768189109e01740d48ebd1aa6) (ReplayFast.packedGroup 6 0xc41bb836b05ba1d4c00680551d9a0024129824d01ae02443628a9d0916124402f80391336157c2b180af15aa18940d1816f02d61522048c091014a1182048c05704a6029401c86bb0d9e0244018837706d60b7416b800d00aa3b34004824d0b7610f402f80b30466035429c816f068a035c00680471a1e067c3da80bb1429035606a81af03690356009800d068a157c29e80ff02ee069412e8915014f22ec5e88a42814b0294048803105ba0b5c02b824d00aa3b3406b80a708321524704827a814f029402b86bb012200c41bb836b05ae003402a8ecd0012093406b832301aa2b5405340d5801a157c8c88344814f038400986cf0c4a13bc12e84f1122a22ec6c58a42814b02cc02b86bb012200c416e82d7001a0154766800904661b3c3a980131d6a05cc06d816b014a00342dd853d06890296006844f09d2137c3da827301c2391471b825c8123015c018837706d60b7416b82c30ea6003402a8ecd0012004c129824d01ae134404880ff0c4a02942b180af014e14f4468816b0346006c248877b089e02a62868de0814f0034018875300aa3b3406b8057049a002416e836b05ae02440528563015e1344312837704a6029c2a480a90d8a122c248805f1fd200e2054c0551d9a035c05385490b460034018875300ae093400482dd06d60b5c04880a50ac6132411980ff00261b3c28687c719d1029e02a8ecd01ae015c126800d001200c43a982dd06d60b5c04880a50ac6134431284c9046603fc07083770586004c129843d0a72106c20c8a9d00be05dc0d8801b09de13c439b8401064e1434674810111462fd442888b90642362c90e40a589920034053843d153a029402f854502de1dcc39a8404814f15044cf84c3096a1b12052c00d087a2a7402f907b0e6a1dca048c00d0abe44e46e98f150a8215144688a9d0e6a41ea018c00d00aa3b3402b800904a6035c7488d2317fa1b0c053837b015200c417f85410a8a446c25c80a5007e02cc23b84d101aa024465d8624812313bc0d18038806302cc2af823301fe003402a8ecd00ae00240098e91015209b405380d7006202d46dd877909a2038404881018abe03d42f289e28123157c11980ff0232004a018c55f046603fc00680551d9a015c00480131d2202a413680a7012203ac080819f02f21ed40188aad0233064c2d4813b143900c6070850d0aae17b44d0889f11460b3c18a830d079e2bcc401801f006228f2054c055014e0dec1c1800d1d9a035c74880570012004c12685a31c1244e411980a9023202d407585f30f6a038413387848327038411980ff00260154556813b127606b444e81ec82770b142f6411980ae094c0548039001a01547668009049a3824053837b2272035c7488dbb014a14ec3bc84d101aa18940d140d5801a0fe43bb40a9801a015476680570012093470480a706f605d402f91391a461b0c06b8e9100f202a46dd877909a2189408c40a981ae064c05a40a780ae003402a8ecd1a461b0c748800904a6093409d814100be006c0539139097602a2053c00d00aa3b3469180d71d22029c02b824d0276017c129814100361b0c00482f30a92157c25c80a9807e13bc3f286248013094c126800922fe454400d84e520e619e41bb88b280af0154766800d00ae02a43a993bf05b902a674881470701015e02a8ecd001a015c0548e91014e0e02054c0a900ae015476680d70ea60b5c16e86cd083615042b188d1193211b2054c05700aa003485780d500be02a414286f106f20df411985ef05ae326478a80e580ee2852054cecd17ee1b1c876916522ce1d4c33080a70ef1015e054805701ab130c25a86c880af015405490af00ae459c7318bf68153015476680d7001a1524590818680af017c240805500be385c76680d70ea6198432d917b00ae079c2f74057830e152202ac0d501520dd400683731d22015c06b8147014e04ec0cc80551cc61b2407284971f8612d42a440e5a422139458740d5801a02a41b980571d22051c06b8bfd0276029c1ba836900ea4b2c38c8e63030e209c36481b30a91015e00680a906e63a441ba8f6b0cc6145c54d805b13a2015c0068f6b01aa0f6428b80e101522a6c1b9807502d205b408e85030cc63a441ba8129162e1fdc23984dd04e63b542c18865123a4d2206ac0a906ea00347b5851706e63a44331819900aa35343fb8c19242102a600680e5015203547b582551a16078c5ce8d5900ea02cc23b41e381aa342c0f1839b1cc5078e06a8d0b15921b3c1c182550cc6006407283c3052a078c91b87210fee30620f1c23301fe078c070429581aa039412a86630032039c90880571a990a2612a804d109d035605980d5015209ee11980c31429079e06b855f03ce09b47ff8ba481ab02a4072801307860034264807507b208cc070827b01aa0e0c8b383ed16de121c3bb855f0c4a25f408c85a91b2d09ee03a800d1d22198424883710e321b3206ac3d901ca0f5c03a80d7001a0b7414e837f049a1ae436186bf01aa02d4080800d1e29064e06b81010ac634bc13640d581aa017c08c84e1032644e43124193801a131429e92510c49046627d91d68153003416b8e9102320e5c9658d0b015236ea08cc0e500260bf4119800d078604643a8850301ae161c685838321da0e8454b8705233201540c983e101c21e7c48f891d1a8a2e4c4328271109e))) (q (q (ReplayFast.packedGroup 6 0x2214772909480a302cc033875d011e073401a80510466004c01e800905f61434785889b000624ba047c067002600f400482fb079202cc1198573035a3042033c013007a019c04e80e701c2023c0d6862c813b004c0338229006a00345308a1d14f63c544f7803d00120bec0598a070466000c1154067802600d400482fb00ce039c070808f035a1f3430489e30792362431f408f8026039c070800905f60c8c001889b061e00f2033c229002600f401a800905f6298450e84c90a1a08cc0a58003113631da01ec03d149e0074047403d806a002417d800d007a294c07383231e2a241c2af80e10eee27a470d8a1707920c9c001910e807b00d40068f1500120bec1668a0113d203d4197803d0026251445188511b1900f600482fb00a615dc070403988b202a201bc7d500ed00d605982330072038401a803700120bec0a58a1500ce26fa01cc035147a116401e8a14806b02cc1198035007200dc0238126812f014c0094039806e02cc119800905f600e4029814b06ae33a415a889a807302cc1198037029600e2048cbf5054500e6070800911ee32dc891803880ef15642d3857e80df1aac1fb86a880cf000c48e403d80a6004c286803700120bec0598233027a000c3fe40378646007451f800905f6039c070800d0abe1dcc3bb8327006e0d0447b80391096247c4df85f51a761824009403980120bec1668adf1ec2390201bc0e506450026033803d007202cc119814b006e00741628009001a01bc5058a03126e3c5450089e109824f1c02980e117ea247c22b8cd680df00dc0598233003a0b14037800b002611ac527406f80ce00f401b82c50012003478a806f13e627a42608053241a0382037c03d001a3c5410d80370652019c01c80b30466052c162800901ea38e46258321019a212c476891f06ae014c070938119ad019e01e80b30466007401c8037058a00345308a071e2a294c3e589ee807b00dc0618322807300e401b82e3001200f42af80670a3e4012033c0130a1a00dc07380e1058a00244098af3108e373c307403d80720c8c00e803c807300dc191801d00ee039c1628009001a3c54005888526ee2e2c5014037864600740338a15147e048c03389e713fe00dc009850d1ea628f201bc039064600740338a3f0abe285416b800d0a2e17246b380370eae107404e406780720c8c00e80e701c200243e68067144228642af89fb043645d42fa86091e3a004a033c323003a0034483803d801600f201cc0b3046600740068091007228644fd8f1500ce1d1c4364039801a02cc119800905ae025c6fe8397067e2f3403780e103d64b2c04391c7053219b445f92670786100c1be818f0071024650a820f148600245238943016608cc0a5834d0026264c2868a3d1e161f2444d8b9310ca464c2be86d7029e1fb202ac1db155100e608d81c4806336744f34009801200c401c800b064600740068db70aca00f644280fc80730c8c00e8009147e00c4191801d01ce03840048a6314062f6c4a581e114321f349cd8a4f058a0ca421689eb07220e3c02081091866249c40f80f116521a6c34a40318012002c00986a1069a003405982330c4600744a58a610062280c5ed803d14c600e450c939b058a0ca474f80e1107a10b41c8838f115a2f1c5c98bcb1e6a23b433790dd0a2a0a0c025882b07d621c43f580050872090c07488e2807b00c4006865b0dc60154070803d0e0a1b1c0bf824d00de081c5b940558062003474f403d816608cc00e800900161a8441e879d123a2e4c432801d107a199c530894b002622140194039801200c400582d7072e37f496591c7068e0de428e931302ca005c54d80ce806302cc119801d147e00261d2803901fe002428b811d00aa035c2c883ef02520e0c0cd850300621c1400687b101c21e7448e8b9310ca09c40d385828073015400480d70b22145c1f78167002a063c144819b267d0026018800d1ed600e400481410f15002601c8055001a3a44330837701221b2c20d8009215e2ad2004c039001a3a441bb866101221b2c20d848b1ed6002416b803d04220e942f7403d8072003474883770cc20244365841b05ae157c2a3803d11a102467318031007204dc3c54039801a00c402a80a51d220b5c01c86b506fa0a140268091087a017c49481710e4e151417c8774812315242a08171180d00e60068055006202947488f6b007202bc04885470a920e942af80a6812310f4048805e814f00340048e91006214e42f7848b014d02be0068f6b00aa00c40528009002600e474882d70586234401e80ff0e2e1c14070850d1de100260048abe807b0034748800d1e2a0c8c16b80e48073003402a8031014a19847b5803902e205cc06d816b06fa00f405782530d8202ec29e80d50202006c006897f1ba5040627684e30ca102ee00680550062029474880a78ef613ac2304039801a015401880a50072106c36090af0a9100e60188717001a015401880a50cc202ec2b180af0abe3dac365800900263a441b593350e0a03843128ed500721e540bb8233034a1e2c0d8879d014e248a01cc53902de1dec0d184eb007102ee0068f6b00aa00c405286610d96002402c8545227205bc05d80d58e2e18940d1878a8177004c01880eb0e2e1c1420b80e0814b0b746ae829c81231d4c16e841b25c1015e3628a9d0916266c02f403180ae) (ReplayFast.packedGroup 6 0x40e004827e815b0024056410180122c6207fc00923a503f60048e7e81e3002496440eb80124a4a074c0091ad1039e004834a81cb002450640e1801229f206ac00912bd03360048a488187002454540bb80120d22059c009152102be0048a58815300242b7408f801215b2041c00914cd01fe0048a2280cf00244fa405780121d6a029c00915090116004869e807b009467f894a801f116c022940c8017002401e80670016014c009800f14922a44542850d00fe1b3c041805714462e8c506408380123b3c4048dc280ff0024033800f00a6004c286800b0b5601fc40488ed113631dc52c407f8012019c0078a4900a6004c286800b0b561c5c5488ecf1d3e015c3a58a230d8a0b142398817106615ea033c71700fe1b94777879101060ebc0338b7681073bbc04186e500fe1c5c0298175076e09f413b8275227e198462a915281071b9403f871718021e441da905b00cf020c25a9126801f00f402986a1011e029c5228a4b1326003c004894300a6004c3cc9109058a07743e8876107220e3c36d88fb120223e414182a511da2bcc55988e10ed60874713869709b2394c38a400f811e029c005803d148a003c0298013069a292c4c98943027a019a053c08f001e0d3401e805300260f6402b93550bea029c512893b143e16a4033c75f11f62eec5c991931ba2019c3c240a780a62294009409d835218ca047c00f0016014c0098a430a1a015c6a08a1c80af1c5c74f874b09020f64766803d171a07f400681651cc5003e00580530026015c0078a3080af00f4029801300ae24fc51c8a330a1a17dc3af88fb17764cec5c991931ba20b145ab80678db61efa02bc053001e004a022c17d0e29003e16686108017002438b80530026003c022800b149228a416680571479011600783c3008a30c403340578a1a015c4c340678012014c0098067149201e628680791456022e15a8b7880f31164111406780a6004c5148a3d059a143402bc45911da0c4a026c0090ace28da022c009001e1c5c01e80790c3a33c427e80450c9e195402681c30ada440c02d854922763f642a5404d8e2e18743d6874f0e96003ca238cf1037a045c08d8eb71cc63ad400684910169011638b800f0c3a511c3d6874b09021d3c86a84c7007a014c0099139008a05a40ba8d0b00ae1b1436785a3282a0024026922d1b5e1d9447d8bc718060b1420a405789fa1874007944721aa1c5c3d6874b090244e402281690e9e05d41bf807b0d76022a022c71700a617c425a8eb4801f0024022800f09fa1c5c1ee87a907b200f43a587990d3e1cec3a183550d9e398c1f894371a12168c89c8e1b0a6a148467c804d8012296402b8a66808b00f47f9871707ba1d343a581f500a6004c9aa800b1a2217d47f8861d057a369c2028327008a1b343628eb504a21b3c02683ab20f6059c033842501121d9447d8bc70cd62a1c5198003143d02260048a591836288a033c009064e014c3cc85490a42118421180b501d6402c52c8a9114ce2d0c02bc0891509011638b8d1126aa187401e8053008a1b9c35d849725060064110404580120af45cf403d8e2e014c32d86e3007a1b14022805700ce4d5468884e50c3e2c2c7e1813512f5019e38b804500ae0f74033865b0dc61b143f987a90c7a4a7202bc0450cb61c5c37186c5007a014c8da84fd1f86015c9bc801b07c21fca02bc009008a1c5c371803d236a13f432d86c500a613fc20f84970f321ecc68885e30bea1914320861f048e015c23e8521008e023c52c8a9114ce2d0c0db86f3016e0482047c7990a42071a022c045013a019e01e87170dc605fc32d86c503f6014c1ec8b8d26aa2c0c2ca4045814e023c033865b0e2e1b8c362803d00a6004c82b8045125a1a34259929d013a4d54808920b07861eb4763805f0e9e3b2c3b288f9156630342868ce90cfe37241f340458dc600f4153829f0089029e32d87170dc61b1482b808f007a011c04e93551616132c808920b0e8224b412b83f50d1a040c092929d0a7a047a04ec7170cb61b8c3629057236a00f2047c65b0e2e1b8c362803d00a613943ac8fc328d1019e32d87170dc61b1482b865b0e2e1b8c3628067001229642398053002616ac2868c770d5a0142033c03d0dc61c5c33a91b480a3002402980130a1a16ac5488ecf0af500f63718636806b1d8447d88d70d56282c5418dff1441007616e82b0801b1b1c0fd86c480170a2c1774009801a00d4028800b120e00f400482fb003a014c07083c900ce02740478c11140d0276033801d00a6002c01e80e100120bec1e4803500a2048c0068907182227ba047c0671ea600f2033c01d00a6002c01e80e100120bec1e48035001a0144091890700ce2784503845901ea333a033c01d00a6002c01e80e100120bec1e4803500a2048c006890700ce27bc22c8d4f17ad019e3a3801d00a6002c070800905f60f2401a8051001a241c05982330296133478b401d802614340598233006a002c01e8051001a241c0a58009269e0bea005c03d00ce02cc119800b003a052c4428bdb049d019e01a8051007a002417d800d06464dfc00e89eb10ee280a028c00905f60144029800b00ce09e4032406780a2014c005800905f6023c03385c900c9023e028800b00a6002417d855f00c9019e028800b0a2e002417240518452019c31780511432002417d82c7007a)) (q (ReplayFast.packedGroup 6 0x8e07a80af0656008c4218bbf021e010407240239c9a0bc401180e4813f027c3a3856101e3019c051c7cb01c9027e2b0806700db3d4c072403b80ee02bc02880d50d9e110c1b280b3013e158403380f501e20e0c8b3918303ca046c03f80030656212444d937b15c601b422881cd078e025c28680a3204200ea078c56100ce14f42218441015e03fc078807f1896039207fc56100ce039409681cd012e14347a9409f80ee110c02886cf013e04ec0e68153174e06ec07f801b0d061c7c39e4153857e0af489c805f16c206fc32940ff974e06ec07f801b033610143d98645161504ee221844101861e64004812d01ca086c6e788d515e62144490813b0cee054c101805f050e05dc29f80f100fe04941628adf045b0f0c2028401038202ea0bbc17703720704033832f1e4a0794122883700361cb48ac864e840706fc2ef8177880a194c1e18c8c82a70afc39c91391d7a06fc32c413b8886110434487510cbe04ec15f91391002017a09dc73d1c0a0abc1548405050e490a096c67d0d0607ac3cc84430882030c072821b1b9e23543e7812d0e7a38141578405080206fc0e08ce7017504b615982bf045a017c193855b0249027e0288077013e110c1b280b3230601fc8b381e5000624740618097035206dc0e685450b2617d4327900909fa32646f3813a813f110c8b3811b012302bc23580e480ef014436790970201014610181cd00a201dc0488177012d00e60918039015d01460918203039a025c2868050813b04b4097878c80a3080c0e680cd00ee014c04f80b301861b5c36c8091012e038405985a901aa308440b890b116a206441987851e1601442be815308f20272128c57b1f7e18d20bbc0e10106169428381231ebe4a5498f88b91bc2372c22c845d02ed088609184628407024410180c30106048c79042038186080c0f2800904410926001904c84434dcc072420384a202cc066809101c2030c004812318ea247c42582032742019c07282118436485a101cc75123a2e4c48f8d4501aa01fc72c8f010c62389c2e341e798ea247c6a28bff015d076e32e84410d0d04a60f381da8123033408d86cf1c620b1403f8091067a039409480830e8e038406180b30b721a3c0e68aed1b9d04a608d809127420b1403f40918e8e0b0c03b805301c21b3c033811b058a01fc1cb80910406168c1088221025208ea110c6cf00ee014c08d82c500fe024410183b304220b0c92282210d9e01dc029811b058a01fc04882030422168c1cb80670e8e038402e84bf08be04a47ee421183ea07b402f820517d609248ce80f700e1080e048807700a6046c162807f072e0b4416780670586038406180d50d9e2fbc0598257012e06a40e68123042216fc31883eb0816080c1bd801303f6139403a4203827e051c32f82031d7a09245f54211858a1d1c07080d50421095e162807f02361b3c5f780b300ce1d1c07085a904ae2e34094c12302521af46ce425782360b1403f86cf17de02cc07085a900ce1d1c06a81cd0bf608466d882a28123020c07082c500fe046c367821117de02cc2dc839700ce1d1c161825701060384162807f0d9e2fbc05985b90122019a12bc2570612048c11d8d3302521af212bc08301c202cc2dc807f0e8e035405b93130a5e2e3444881cd049f17ec1514211858a01fc3678211166202ca108c5a30106019c3be82110123025c0e682c501c2035409180911a6501de3678667020201dc0f28e310199076e0ed805e84770d1c87c805480ef048c03b412b8f221e3c0ed8b7680ef1b3c06186670202093c03b8257039a00240958b31019904ae2c9891d10de215448f8d4507923e4c49286d50da6035403f823d0d660a0c1c38e1506b604ac11d86930c4e02ba11ec23d03e208743f44257869a046a03bc66704ae040201bc86511ae01dc2bc8575006d01de432885506c21a9c11e807684db046c7d24267827a4c14009425d9e92379c9c481fa806f1abc2bd823d0a2600da127c6670202093c12bc08304a32e64066424f8246038404b85a5048f2b6c05742338ebe16bc643422ba04a006a114c125045223ec4808af307763f1404b42298eca01fa000c2c90001041e2ff81068447141c298400d82fe003202cc059247508862b885ee802b15c400a40178ae2005a108c5710bd1083e2b8849a841315c431240138b3e004a0fdc59b0025051e0a3801283eb174400941ed8baa004a0f3c5d90025078e2c78012827f04fc0094145828a004a0f0c5d30025077e244801283b7175c00941cf8c36004a0e3c617002507162e780128387173400941bd8b96004a0dbc5c9002506ce24980128363121400941af892a004a0d6c48d002501ce03980128353145c00940058976073a000c001000902c60588b6c834f0d7c059419f86623bca0cdcc570895066686583e483271df47dc40d39ab6034a0becbb9016500f601e80d482ef129421d41758a0e077a016c33b1885008e011802c82e700943f741718ebe02ca07dd0d501f505be19e83fe82d70b5c28e41678ac231020b2c51917e1053e5ad81e482972df406a414196b2035209ec599002504ee2ce8012826f168400940d380be034c104929a801300249024127801248b2092c0090a69048e00485aa8243002424c411d80121bca08dc00910110466004890e80c70024031411780121fe2084c0091675) (ReplayFast.packedGroup 6 0xc4514827d149a45c44e78a14806328f413e80310dea290c5269171024e1d7c47c8b5f007e09145c486490e0a0f0c5238ecd01c6196c8b28443011900fe13e803114861d7c47c8b5f12022bcc37a8a4d22e228544a1812703c206a401f8795148e42648b289350f72389466e8297031a110c1c28453004e044201bcc7314ad009e1648026806303345228031001645c413e8127006208a48b08e1b0ec223ec5e38bcb22aa24045798a2911da025c79a88d710aa24145218943148e08f47358c5f0706036c2fc870917061b4c01b40db8a2a146c1e240a983e232e201fc1e10dca1e5413a91648063033401881a922e2049c13d8a14806329340189171007e0334093876311f22d7c3048ea8807f02a401f8a4c81530784777403f819a09f401881e104ba02a48b881270ec623e45af803f0a923f64294813c807f45c413e812703c2097429e80db17c23aa40f083e726d60b1c0884031874a2934066803f03c2382412f85a304fa45c40188105024e2d3c4a490a90f360a6c3b18903117628545238a3d1486061c0a5870d03b23cac31a839502ae0a820c3c127169e2524854879b0ec6240c45d8a15147a09fc0a58a4303b23cac31a815911e900fe13e917104ce1b943ca9165074e033413a8209024e1d8c47c8c0d007e2a047858a5c807f049c3b188f916be09d44a490a907861c1476681c905ba068c2a2854901523f6425c818704a60dbc01f80b509de08aa0d1cecd01a2068a0e4c66109161b120d1c0a90392326446890130a82068c7ec84b9030e094c01f826884eb06b40098147828e05143c54267819a293413a82670a9210948b881270ec623ec5e38a15148a19bc33586cf0f2a0e0c13f82eb0c21099e8b88127016e0a0406d8267070609fa140c27d22e209d4018c127006109d68b881270ec623e413a85491fb204f42fa92fe84eb09f413a8267070645c405b812704ff1d8c47d8bcb1a5a285213ac13f04ea15242a080db015109f606691710bba40643c791791bc60aec092876311f609f428188ec84fb29143678549084a31f213dc2c5130d09e616a852a8063290c3b18b7b006109760d4825d0a8909de6ce89e484eb004c7a481fa84cf2f843ca425d8352099c12e854084e73a446dd830884e31d7c066426d80122ffa12bc1c10ac20d72122c5fb1b0d01be04185070d42008c06a8813102a3e4c46d88a9079a1aac03785b102f508be13681e482db06cc09e401989fa006416e8eb7162e09540b6839b09ca411c32a418580be2e84182808f030908b60d686ca843f0b6418280d71356356a10ec00d1559051e09f820f1d6e051a01cc07f058a00e2107c1af0cc21b12101c3cf0e26087c3dd41f3843a1faa0f5c3e3106d078e3a98661028e0dfa0e2c24d25c201d40f18928837706cc03a4177836601644d98176834b1b1424081ad00bd066e5af82df1c1a0e520bbc06300e6054e0d981c7027904b61cc839b19dd044e47c8b5f0bf616a4160410980ea0dea07fc14703f5027e86a81e4813b182491f407785a61f7a031c1bd038a017a02dc2b7015d014627e84e7286e486201dc2bd05521d02011c0510d9e008c01d809d019a03e403180e5072e0b5c04b81cd018601dc05788d504361f3c07f809f00b60174084806700820cbc11781eb06124c4c9ee8fdc82130e5c0e0833d027601d4201410180820cbc118409f81fe030c04b81cd00ee234c5df82d7013e0afc15e8ba100be04240df813b0035027e05780e5072e0b5c050809f00ce06940df8041065e017c089820525f103fe1cb82d7012e06f40e2805f057e0814050929b05724c4c87993dd106e4394039872522b204da031c0cd00a200ec04e8097039a002403f82c5024a018c0de81c522ce017c15f80e5043608b457b406380fe0b1404e8097039a0334028803b0012008c04180ff0786040403180670a0a2d9a084c1cf03720422031c1c10276018c00d81cf025a195427f916680c702bc0e082bd27be406c0319086827713f40e386548203027404b81cd01fe0f441e783c300fe0334028803b01f2315c05980c301aa0e0c1c88631064a131c08081c11b8a006c096c145039e0dec3aa81fa8203040400d81b9021f02ec2014101857a02ec20040ff813a01fc04b81cd0012008c0418097039a1414162900281f3033404e803b00a21b3c08081c306c5027601d809d01664354028409d813a073400480230106073445880ae813f4f7c5b18e05106e006c39691590ca9027606186d90046020c06a809d0e121c2c35180af01ca11642d78507043611ac16782d120c600a44d880f9111a2194215821702a2160204ec03b0046020c28380ff058a01fc066868f023900ee0118083018603540f2811b007602cc04f80970a0e205c419809d01ff020c04b85071716039204ec7090e161a8c04e8580813f027c078c1e5039a0f24061811b24f1027e0118505010501de6e780e48077033402886cf07621e42011c0cd00ee0144367803b013e008c02d805d09fe176c677864f098a441c0d484e5041d008e04f80c30d9e01dc01d80af00a20d9405986d70046459c08d80ff0d1a0cd407840ff85022d746e64023815e008c033833502de1a3403f80e503d60b1422c846b165a06a479c4023815e008c036409f815e027c02840239b1e02cc28187470a1a143c28881b70a9202dc01181f300fd)))) (q (q (q (ReplayFast.packedGroup 6 0x24045e38bcb15e6065c0188a25141e4a3433784ad0d4205ec4b180be82f700c44b1817b1e8a1b820cbc031152a4994638417b870e3d420bac8fb000628a207fc2e70b8e23b205fc2c5032d007600e801a815b2aac35582630fb900e60df8038809b0af400d4049809a020c02980af01fe012402681cd010602b403f8031016603842dc80bf0a0a1f0a05fc031016603842dc812318c9013605f8a19134e02fc50c8a6300922984527804d001629ac0188a6914321d7c47d8b93206a39644a590dd054220e41528903117623e45af8901104a2f2c5e38a0327363fb4146898f008219c401381d905da1dfc6b140bf824a02fa0b9c031149504ce47c80e38062038c54a40bf817e33ea071d1f301c502fe02482c5143a1d8c0188a250452041c51340498092014c041807f015e02b416280ff024a02fa07fc0310166025c00585070b5e008c63440bf806218bc06a80b3039a141407f90d3027e30847fd8c2510ea23342e088bf0dba02fc5aa8b2503e204ca063c3910b86031c2b5414b871e07e456e413f8722170c0638b6c8093012450c8a63027e29ac005804c827f00c4317894b143229a40218a4e8267012c141888b07d613e4214845308d1010e3af890115e623e45af8d0d00fa23ec5c9903510f211646a0850f0a221a5c3a3813110d60c9423781e902221f4c19c80428263184c9e491e2825f40cc6868b93206a31bc00188650c1203244a4828310d61dbc1f584131e6502a62878511015104461c881dd02be3eb2054c04b050621c41f58439015101260248125012e1864114403d8b5e00f4058404980920442094c13f1cc6051a088ca550ebe4d6c5044049822201243af88fb178e300c09481250cd10126018862f12c6296c474875f187a23ec48081f703e207e45e38b6901fe21e43a384710d6601243e988870fb61ffc0b08afb008504ae03e8de510d504a63af88fb172640d45e38b9521fe0a0c359933b059605cc6158cb88223287c0888a26816302c43af41118062289449d93ad0ebe302c47d890111f22da45c98af316be30348c58aef10d61b749e98cf681f71d8c47c8c0d16be2bbc1a140bd8ec6052c058c73311f501360188a69010e298c6ff8a0280730e6c1154031807200c462b803918b2013204fc9e5012b03d44b4404d80622e640264093817a1012026c04d00a604a4041807f0a0e039401c809f03ee4fb445f8b25015d01360268128811701d400d81b90805013601c90d51c3602c201cc12b009a00c45c88038809b022c01886750116020c01c80310126025c59880fb0a0e2f8409191190099024e04580c300a60734045808301c2039406a803902520bdc2d285070bf6046c0f2822f102a204c387870d115205d47a5817b0af615f423d8131025e0464397821303ad022e0188039075a04a417b80950f322cc45b28be10a4244640458a0713fa1fc44f0408b807204a401882f7012a0eb45b287990a422cc45f091191d8e024c0458c1f04ed0256018803905ee09840948095140e284450189fd0bf6332204ac09514d6044451d409586621d8447c8b5f012617ec1058e9b0472220449f8094812729840888a30807304ac0998097012600e207dc0fb006104ce049813300ca0792037c06f018504ce09986f504b904ce049808300fe038407280d500a6066c04b85a50a0e048c099419b812600c433a8093039a024c02980c3010601fc9f980e48127024c37a825d1c3604a4058c125130d024e0188b9902520494018850d03c2099c28681250bee066c5448967144e29ac3b082c50b4a23ec47c8c27016234d411d8b69181a3f1c84f8093069a096a0cdc2670062066c1a6839d1cfa097a133c12514f2281c50e8a610ec207dc162909d11f5097e092876304be0914532425f824a1d8c47d8bcb02961df404a8a1914c6280c162939b096e37fa04ac5fb0ec623e45af879d0e1a238c47d88650b4a141c8c090150af6076459c809508f60ef2037c00900dd097671880308477143411d8a27066e21fc67c423b83360194518419b80ca284c51689a70335089e11388a883c303ec11d419b8c1216943b181d9169e23ec47c88e303c2201c0cd4239847228d211dce1b19f104ae5cc8030825300c409586fd17c204a4624422b80ea10120e2c4411fa9016632d81c503660162106c5070b4a17120d1cd9113dd05b60d78136828b05b40fd8145003502d675680b4806300c40664169a4aa1aaa093cb6903c23dd41064031834605a411480970062049c30c8a3e82d303340d1800b02d2068c04b822b0a0e16220b4d17307460b5c5c38be1248a05a411d42458b4a17ec28388fb11f2240c0ec8b6910ca2d7c45d81830a5a15ec471860d081e0f020c1c5b7030507862838b6903c108f63b19395120108ae0188a3e8347068c526420991f623b44808af311f200a44378b390a150786432852f072640520d1c1a304e200c451f80e311f1072628488bc834717fc0d18a428297052c49d41c3839e25d20d1c0cd03463164092876321aa293447b88f916be25240e18eee8347078486a80310392068c53541e198b204920e4d0d511ee49fc3b141a3970a28ea0c3c145039e07ea0abc60904710446283871081ff2f1c5b488ed27822c92071c505275d036e0e7801a811b095400e403f80e603fa018c0cd04fa290c51e8031012e45c409387668063) (ReplayFast.packedGroup 6 0x39b46f28191192e0c941418085101a16f411887d11b56042c0d540f9804600246d440f787861c1400e40ed8d42237c25484ad0c6614b42fa85030a0e009a075ca3f02e602ae0838762814b2da42d78c830e65007609485910d8e1b140d2820f04a606cc1cd801c804f04a409b81af03660b74084400f801e0334007800100ca079407081cd0246009c061800903cd009e32d86e3001a247c0578bf51a8a3c2c5ff80270e0a07b40d2400d8dc6196c3ce800d0f41003e0078a4d001e01940008a290ec623e45218b5f03fe029406b8fc9269102960c487050e361e743cf85f50bf60f0c0a2812b025243840b680a4801f1d8c0078a1126b62972007c0650ec6003c529935b140d003e0008763012623e45af800f0ec623e45af890115e61e8a007c6e3001e06a4013812b00b207b402f409393fa4d6c51540499b9e040a007c5fb0dc6196c5c4879d001b4d241e187050902003410380f71d7a0b741cd837a800f07b40fa805e80030004003800b01f201fc02980e5058a025c0fb850d1f11001e003800e806b44e40e0825722ce017c0b380ab036900ce03d8719106d001e00081cd0066001c0248523000201fc06a862f00a602cc0618449119a09b40574033800207340008049000e014c03f86a10066024c0f28035014f06dc01340938166052c06a82c700060e2444788cd123a2b74488890b25de34340f888c3102a214c335850f0a2202bc219848f105e1f141204033806600d63048034811344e415f8399012500d600080888067000405980530db61b74003862f00fe012429181b7004e07941638003119a24749778d0d01ca07dc4bb83c917be20ec3d080331842153434b4033816601fc0f28389058e035434280ed02aa20ec4298c21226a03ac287851103a20f3408c4007800203840598007012e16a403f800b004607ca003c007001f000406640078002048c0e680e100a6012403f80b301aa148c007834d006a001c061800918ea326c48e81a9172600ca003c0a712162d7c3d093490786035c00385a903e7143483e40a78f0238ac2d18026806b008c053890b16be1e849a483c301ae00d400340a781661b6c36e86d1069a035472c828310560b141018243014e247c48e88150b8e07c40f940a7926a3834192400f80fe02cc0f2800f0e0e0922018c031014d069e01881a6824300c409041f9806245ba0f4c03104490786018822283b300c495a41d780622f8a0dfc03123e506ee0189224833700c49324171806205c20ccc0312479054601892f4822300c44b1410380622a32059c031016503fe0188a24818300c44fb40bf806229a205cc03114fd02a60188a9480d300c452d40618062283a025c031147100ce64d8aa121ba35fc72c85a305b60a8441880330bea180c302813d072a11cc2088b13052e501446c40339c4a45d448e903d1d7d003e018807f016603540f282c700060e24466891d00fa3434727838500d20e543fa8831001e00cc3c1810315ba2444485900f102a214c89a815127f900ce1c482c70dba00cc72c85bf121615ac595885302a24f0a007c031016601fc0f2838901aa003c019878302062b7448880b903f2230c0cc40338dba10da007c389058e16fc060856a8003000400782e1130e025a007c001148a00040078a890ec223e4606830f14a9003e0078001143e012401881b7150e2a243b088fb1202000c5798a33241e009e0d48129000e06ec009400f80022914018800114f22a1c5448a1f12ae01248f0876311fa23ec47c92030e0e2e4c432800316be28cc3d093490786035c003850d0065001e095812922ce24a41bd824d05ba017c0d781ed002500060cb8031000e012405f876111f62f1c5c98c030192012c0888a811cb20604141800111e619b43c181f101fd000616d88e705060a943b088f9181a240457988fb1796148c350800f0152171c0308000801f23b45a2800f004d060636d85bd0fa104463b088fb178e300c088412b83ea1b9c13a41118ec2240457988f916be23ec5e38b9301922acc16281110255012e05f80070ec223ec5e38c03120622ec47c8b5f12022bcc5dd8a2700fa31bc50e8bc7172603241f38dd107a6012c0c081311e5d001e0038197845209ec04b41478e8220dc27f825322ce2fda097c76111f2303433d40c98dba1e0c135866c80871d8447c8b5f12022bcc47d8043071a35d2021cb931fbe01f443583c91bb900d62868d3e800f065c01a80bf0092010c526876111f62f1c5088d630d9e000c51d8c0311f230344808af3104a1a842918007035206dc0c380450099001e5e381f71f3e2e4c73990350a1a03244768283000e23843038714808702fc01a81970ec223ec5e38c03009204bc6378b93206a18bc29189ff03ee0bd402180a91a8101363c5873b0e7a13f4026412f8ec223ec5e38c030c5e04bc0218a00825f1d8448088f916be2bcc03e88fb178e358c3678c0311f230345af890115e6000c317812f035206dc022819b030e051c3c581fb0e7a071c026419b808628aa097c50d11da0b2c09741978ec205f64fd935b142d05ee16882cf0d6d00d605f862f0092148c01a80870ec237fc47d89370892282a01ac087144e28844fd90fd0ec2232c6c3803511f623e410c8215178e2e4c46b8b5f0cd623fc3c18b130f3e0d3c11f400797fe503400340bf8062283c3b0817d11f6)) (q (ReplayFast.packedGroup 6 0x16a41514011802206a40db876111f6240447c8bc7172621545798b5f1806032403e802900ff00d4435838d00fe1e12014c001262e27946cc8c0d156628ac48c93c708b211443cd80290fcd01de032846506a6085a016c76111f62f1c5c980c911f21f443c1866b071a045421782830a4a01da008c76111f62f1c60188f9156624045798b93005a0044540835114223a6416681811fca3b846388adf054213643ec40118ec223ec5e38c0311f22acc5af890115e602140088a08810b2e4c7ef802b0022281a016c0010ec223ec5e38c03120622ec5df88f916be24045798a3b13fa28c451990f70406086c77081811ca224d4465886b064a1c140a685bf110e398c0ee820f070605640ae8d5b145248244f2802d019501fe0aa8e1480db16a4127406585c60002028c3991cc101268c580fa8083061c0a9801a806b184c1e687a0800304940004033861e294a015cb931fca393c1e9400d947a111c4ff4001800208a400682c5001f024404b400d832e0002001ca5726ea282a000c00d019a00340e6807f01aa02cc001834d00560004304850d001e020c2d780af08b248fc4d7889b113e109c4328af30af611cc15b81d30186049c32d86e302f21e2c362400f80560034001800f000202bc01980670a1a01b2019c065008e00d2006c02b001a29340428a3c801b0034017ca5d0eca4d6c5084021805e010410c828f0d310036015812f000600ac007806900421d8c47d88f9181a00341878947014a293a006c0010ec623e46068b5f12022bcc0238035006e0f5c0dc86e3001a02240198c8e806b06e412b81ef0069008601580690006003c0248021020a01a43b180bd149e4d6c50140498056000c00780010ec6240447c8af316be303402480378c1e373c30480368093196c371878b001a012424086c50bea44e4243805080cb15840e08257008e459c01a8dc50df20afc0f5801a80670f5c0dc84ff22ce043a010c76312062efc00f8901104a23ec000802100921b8c01980ab0566293c5018bdb020227aa024c78b003601d415e803917da051a010c76311f62da402c8021042d000e02481e5005601fc05780b30006226c18781cc809300ac0248a271132285a024c04900ca01a60348085983e0c3a032c293113228aa024c065015100ae04280cd0092021404181cd00fe00ac0078001003a002428283fd015d02160158049001e00040428a4d14d618bc00e8a8f142214843b2890111f22bcc60691bd168a297491f8615031636e2042c02b001e0004042876312022bcc50a801d1701021602480850b1a28fa042c001001e00ac00e876312022bcc3078dcf26b6295a02cca03047a299200ec65b0dc604a40bb8075003a16443c58073030e06f402c8062805700ac05481cd00ca289a015c049010a02cc06a807f0106079416380031136233448e80af0a0a1164015813f0136030c0118009177a05a46108291046e223440884310541026e00086e30cb601fc0598003123a0f243cf87050d8e1b14484929d0d190216024800f010a03fc05f806903b2012c0fc876511f6240447c8b69179621e45af8c0d094e3d7491f802b0c26012c08883cb072a01847a282a0810b18bc3b188fb120223e45b48b9310aa21e45798b5f181a021449d8a1914264eb450b918b079636cc22c8c0b15de36e418c8395063603ec0e9880b11160e2c04d84f91cde11a4132842704f20d82042c76311f6000c2c68a2c809301240668049149a01240078001010a1d8c47c8b5f014e06dc0d4805725fa013c2fa8d6d03f6071401f40a7836e06a40c3865b0dc61e2c02b820f053902160248763142a05d40b94049801e06dc00081a9014e01240f280b300fe0734057800308b221d44668cdd01861b8c0a980850dc6196c07280af036e06a40338f47084a15243468c991212070c0fd40498002003c0538049017302a4025876511f22acc008806080cb0a4c51d4049801e00043b180a702fa1d8c47d80031476019402440a7836e06a40c380a700360af401c807517da015c0278d6d0176101c200812d22ce19343218443098a077c01f40a7836e06a427e81c7286e04f45f681b100a101960db81a90c5e029c371815300ca02162b0900902ca15140e793b301a101963b188fb120223e4001882510f22d7c51589fd13ca2f3c22c8131008200bc3898e4b0f3d012647d890100062bcc515868117fd003e000800f00ca012403f81cd019a020c07080b301f2038405985b903ca03543338085123e24744918891172630b445d8ccd0f0a0e0c1c780ec810b0794371865b01c202cc2dc8935058a39440638085044203dc66b40858a0e17ec3ce88e30e0a1b1423982510af6089c3254049809229340248a43001e03ac024c00f0002199c0248a6b01522a044b381d7144e28449148763172a23ec48089030fa207745b4882515e622ec137838305d203b454782ab11da46f431882a10d661a2c41c8c888093003c0428049143a02e44a98a070ec223ec48088f917262bcc5af8ab3196a48747368de503220c7a055c5af0a0e1edc3994049801e0214000876312022bcc05581bb01fe018402487630d42196c3718245058a4b3c1e1801d0e0a067a055c00f01560212010c90115e6031401081079b9e2782042ca19017e252c5308a030ec223ec48088f912062e4c4128b5f156622ec72c893517b6) (ReplayFast.packedGroup 6 0x2acc10d8080808b01b412680bc8023004400cc003003202ac00d4021800a28444fc802114b9006e03c81a9025604a405080bd238e029a00cc00500063b1c017806900f21d8447c8c0d00ae3a44046878b003600643e886cf02fe035c03880ef0126037c8e380510d9213749054019800600bc03c80571d22023400d878b016a16a40718045009a00645b586e901a5023603480cf07ae0232071c0050346182454040b5800601e47488069000a06a40948035004e038c05a40258ebe23ec5c985af004a1e02017c3d504a60362012c5070b5e000c1a6875f172e32cc47d826f004a12b401740ab8ebe23e46068005149a02544f3405f83ea07b4055804900bd03e603c81a90ead02b633181e280cb01940564001830a000207bc45f000103be139800081db087400040d381a60002075c2ad000103a609c800081c736ec00040df83fa000206ec1350001036e3b4800081b31dc400040d185b20002067c16b0001032e3478000818f1bfc00040c5971a0002038c071000102f61a38000817701943ee40b99c2e000205bd3a1000102ae8ce8000814f03a400040a580ca1efa050d0ed0001027e8778000813718a4000409392da0002044c0df00010216556800080ff0c24000407985ae0002036c39f000101a61cb8000809308140004047867a000201ec0570079010600082d70cb6072c6cd8996800b0014006403d800200d40398dbc8063018c009c00105ae04a401a8073002601040d6814280230044001834d0ebe23ec5e38b93006100460018011006b00040948034802300043af88f916be000c09482d700e600441a390f917660f0c5db83e90f3e04dc0ce87050d8606bc35d807f034900d612a8d0b0cc643b4373822c802300043af88fb1726000c1c190ed172e064c37385a304e9001600080030d1e0014054803d00f201a2002c001000a0cf40018e8505ae0e5c182831d019e10fc05b93a1020a1bdc01e8011038213fc6e2808b0906131401a85a314d632ac69a40118ebe23ec5dd8b690022085c4a5403d80020014001839705ae0cf47428305063a017418187a700e6015c3ab402f96d22e4c03b4005809201e400080030d1e01249d08397020a011c00280a1010a00f401740058ebe23ec5dd80048093000400193a1067a0e5c347806d0152011c3b288f901120284024802e8113038c05f406d8002000c34793a1067a0e5c08280470eca23ec47c8bbb16d22d7c00281c10142100c1e1802f129230d2002cb9316d22f1c001834d0062001461f801181620044535403180ca021c0358193193e47747108161019233543ee40058002000c1cb8129155a342c64583c300e6478c2fa80268007000c54c80031d8e000c03c8003006202140028105012e16bc2838cb3004a02c2018c031000a025c0018043029e01b4044850d0bee4d3a018c00300f2000c0188005010a025c00581e9046500c601680050006025c03685a90ebe23ec5c9803100d50246501833b13d502261988a00810b0cc4501407f8f7a000203cc33100c1012647d88f916d230345f4804880231ccc0158a60800b000c54c8003000a0044025c3330181004600080050152012c0a8801102de07640d34011815206fc8f140058002000c00880051d8e32ac082816f006b1d7c47d88f916d230345ec80b100670c3c52740058002004400183271d8e32ac0e08047005e4eac203838323060f0c00284ff191e478a017c00102de0af415f803300c600bc93480fc8067071c06d4011800632ac019807f00063b1c3af806d195604140a788f916be2aac3828057064e001c0148078800f00040d480dd061608140038001006a087c1d5801080ff000c6558ec706621d7c47c8b5f12022bcc43c810500fe4ba452993611a1a383426d81a080ff23e45af8935120622ec47d885517262f1c0828c0300fe3f941e58e4f0c96052433882cd135101fe001936b1456478c1888e0e80671d7c47c8c0d00662eec089802b067624da03cc5ff11f22d7c160879d0b724dda036c331140d0126000816f038202fc08f80b703c1010e000833d0ac20fca01ac0010a9215143418441032900be000833d0142070415e82bf0276100c00d819d039e047c07e80d9166900b60b780008043116430380f30041000e0018079012d00a600086e30cb6083c3628d5b0eae01cc94e845e800700bc0148157000500460008bed19ce076c3a9865f0dfe0bfc2a4867d163d000e00080570ec223e45af801100522aac38287070006196c371820f0d8a1b1c6ad81ad0eae01cc0d4845f04964a742ae844480570194036402981261d82008c01102e600445268011148a00443b088fb120223e45e38b9315e62d7c60180c9005228a401a83d31fc628fa014c00100221d8447c8b5f12022bcc03e8d0d11f62f1c5c980c91806240c5df8c6f10aa00a4021802b035200b43688035072a0f4c416838d03ba168c0af815502b6290c98b89e7021a03bc02487470aa209041b081d10d2d0126606885511da0b4c0ea86b706b21a4c3cd8554805328a4008c0b900222a2451982cd07924b3c5044011802228ec3b0898314210046008876111f6240447c8bc716d22e4c42a8af316be300c0648d0d00fa01fc90d804914590046000801100521d8447d88f9178e3034601804302de027a014c0650ec623e45dd8b5f215225243cd92e90282))) (q (q (ReplayFast.packedGroup 5 0x4ec4816400b80060352002c0b300070034001801307b2036406280690022001403c800b002a4c4c068807f0172382c02a87b300f60af46e287590c8a00e45f68b0a802b004c005800307b2036406280970022001400d8163031e387c5f68015002e037401d825900e202e200dc06900f210146e282bf1c5e015403f80891d79004e00280130182012c3b288f9181a240457980a90022000c0cc80950079004e00980051d8d004e009801b003e293400e8760803f008400d401d91f22d7c4808af311f6250c52390990f7201f41e881c88037004c51f801b00261d8447c8c0d156624045798011000a000c073801d003e259c4fc8a11151e46f410d82110d2e12bc0bd401f80ae1d8447c8b5f0022000c97e85f5003e182489c81a901f2013c32e803e803f1d8410088f8803b0174024809e8037004c0088003003628fa009c76112062efc47c8c0d1566001400e8523004e004c00f803314222a3c290821b095e0822019c761003a009c0028903177e004c00f88f916be240457988fb006638943dc8bb100fa06340e4403391f230345598a0b043634cc6b0879b0101009e00e80218006004401e80050ec2240c5df801f11f62e4c5b48003069a16bc283846501621f447e9863b095a029200ec01100061d8447c8c0d12022bcc43c8825003a009c00980311b3e008447c8c0d12022bcc01b40318352015c07c80e9018e017c2a4401d800a1d844818bbf0022007c00188f9181a00c4535803514c200cc00e40359776000c015803c80630044001801b80ae0102009c90115e600144fc810713e5004600280110182006c05f80130016012c3b288f9181a040c04b850702223bb410440138022004c0b94025806201b4022401380220094001801100d202a400280c1006a004c022c0790252026401840358022006c05f813302e1006e01a80110036040c00280c10222012c030850d01ea086c67c819f0ec2418c16782d10e1623e435b8c0d01e500d6008801b012e0096054819b000a01840258ef28037001400880c1001602a400d801380961d8400988f88037002c00180190036000a008c0110016021c002800300223b1c3b088fb17261e0c5e38c031202209404b87d10b6a16cc1a680250176282410d87d6804f0014048805914d5004600880051d8e1d944808af3153e00963b288fb178e300c5c9808700060d343e8890d01923f340b080ba803306a403c806900ae03e407791c70159004600c8011000a1d7c01288f913d629ac009cc0d0129004600181290022004c02280628023009c0088a4c804f000c01a8073025200140348027010a17d476383c30ec2478c47c8a1113f2) (ReplayFast.packedGroup 4 0x1c01e800c8013000c003800d039a00f40044011801a00c4003c003019a000c00380830a0a00440784007800607340088009001a03940f2811b0792086c6568003064e0cbc00380668023000c008870501ca07940e680af08b2086c6c18aaa8023004400680570051004600686e30cb606a402b809b01d611040d780db2265003600180cd00060734008800d0006001430480830b5e091c029400d8006004400680e5005a019c2868f53015d0056061800300b50036002800b0006004402981cd01c200341a6807900d20054041820d111a242c66690dd0dba01da00ac003000a002c07080b700ce3674009cbf50055004600181cd0022004c00a8003004a0024011808300a639c405740158006004c041811b01ca086c28288ed119a1a5c22c80ae8027000c00881cd005a019c00980250186008c00480e50436373c46688d511ae21443558081046a0f0c06c40138006004408d802d00ce028c05740118016000c0028053039a03840068011010616e43e08069002604a473b80848027000c00280790186008c004806b1762244c1e188db06f208d435540118006003407081cd01ca00640618dcf1a8a247c001800b000a014c48890dd11b2030c011800900d604842df8064801b000c0f280e1039a039410d8123185e045c48f884b1a8a)) (q (ReplayFast.packedGroup 3 0x43c5871903721cc4733808b0cae011c0474001805e1b8c32d806900f21b1424080ed106e01d41fa83f109fa121c0004005800600140058069010616bc2838079069a073407085fb041a223448588b503063334232863502b20292008c0030012079400381cd0c12004408d806e802300140018007039a18240068009010616bc283865b0dc602bc04e8459113626bc43284250af6036c07b84732265002600180cd0006003400381cd0a1a002400180af01ca010c7a980668013000c002800b0c12143405780e1002631da003c003002207340728009000e030c00180830a0a086c0578459210e3dc418b9062800f) (ReplayFast.packedGroup 1 0xc06680030002025c28680050236032c08e40058006003c000c003019a000c00381cd002a0044034800900f2001c006802f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h49 h51 h52 h56 h58 h59 h61 h64 h84 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,(R (R Z4036 u84 84) u100 100),Z878,Z878⟩,(R Z1635 u128 128),(R u43 Z2389 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3665,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),Z2580⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3862,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1312,(R Z2059 u100 100),Z2797⟩,⟨⟨(R u7 Z695 7),(R Z3953 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),(R Z2301 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3509,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z4058,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨(R u1 Z386 1),Z3722,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2700⟩,⟨⟨Z575,Z3884,Z575,Z575⟩,(R (R u27 Z1346 27) u59 59),(R Z2112 u107 107),Z2846⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R Z2328 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨(R Z1027 u5 5),(R Z4093 u32 32),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,Z2466⟩,⟨⟨Z433,Z3776,Z433,Z433⟩,(R Z1210 u84 84),(R u70 Z1950 70),Z2742⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1417,(R Z2164 u122 122),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z784,Z3993,Z784,Z784⟩,Z1533,Z2346,Z3323⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3610,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4115,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),(R u121 Z2531 121)⟩,⟨⟨Z468,Z3818,Z468,Z468⟩,(R Z1263 u91 91),(R u71 Z1993 71),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2262,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4015 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,Z2369,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u84 84),(R Z4041 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1639 u128 128),(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,(R Z1320 u122 122),(R u57 Z2072 57),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z703 7),Z3957,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2306,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3515,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z959,(R Z4077 u32 32),Z959,Z959⟩,Z1696,(R Z2431 u107 107)⟩,⟨⟨(R u65 Z403 65),Z3737,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u6 Z1921 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z580,Z3897,Z580,Z580⟩,(R u27 Z1377 27),Z2126,(R u120 Z2888 120)⟩,⟨⟨Z752,Z3979,Z752,Z752⟩,Z1518,Z2332,Z3256⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3574,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,(R Z4099 u32 32),Z1035,Z1035⟩,(R Z1743 u100 100),Z2474⟩,⟨⟨Z442,Z3783,Z442,Z442⟩,(R u57 Z1225 57),(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),(R Z3916 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1425 u84 84) u91 91),(R Z2168 u122 122),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z791,Z3999,Z791,Z791⟩,(R u27 Z1547 27),Z2356,Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3629,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4121,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1820 u44 44) u52 52),Z2560⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,Z1275,(R u71 Z2002 71),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R (R Z2271 u100 100) u107 107),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z840,(R Z4020 u100 100),Z840,Z840⟩,(R Z1585 u91 91),Z2376,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z4047 u84 84),Z899,Z899⟩,(R u1 Z1649 1),(R u43 Z2399 43)⟩,⟨⟨Z368,Z3710,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R u51 Z2613 51)⟩,⟨⟨(R Z552 u44 44),Z3876,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1328 27),(R u57 (R u43 Z2080 43) 57),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z717 71),Z3963,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,Z2313,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z976 u52 52),Z4082,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1704,Z2437⟩,⟨⟨(R u65 Z411 65),Z3756,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u70 Z1935 70),Z2727⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,(R u27 Z1384 27),(R (R Z2141 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨Z768,Z3983,Z768,Z768⟩,Z1523,Z2336,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3579,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,(R Z4104 u100 100),Z1043,Z1043⟩,(R u43 Z1748 43),Z2483⟩,⟨⟨Z451,Z3789,Z451,Z451⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1971 7),Z2758⟩,⟨⟨(R u6 Z638 6),Z3922,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u43 Z2185 43),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z804 1),Z4005,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1553 27),Z2360,Z3341⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,Z4135,Z1079,Z1079⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u27 Z480 27),Z3839,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1293 u58 58),Z2011,Z2787⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2276,Z3098⟩,⟨⟨Z854,Z4025,Z854,Z854⟩,Z1618,Z2380,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3486,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z4052,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨(R u1 Z377 1),Z3716,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R Z1901 u69 69),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,(R u27 Z1336 27),(R u121 Z2098 121),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z3969,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,(R Z2323 u125 125),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1017,Z4088,Z1017,Z1017⟩,Z1715,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z424,Z3760,Z424,Z424⟩,Z1191,(R u70 Z1944 70),Z2733⟩,⟨⟨Z610,(R Z3906 u84 84),Z610,Z610⟩,Z1391,Z2154,(R u120 Z2904 120)⟩,⟨⟨Z775,(R Z3989 u32 32),Z775,Z775⟩,Z1529,Z2341,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),(R Z4110 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 (R u43 Z1754 43) 51),(R Z2487 u128 128)⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,(R u121 Z1251 121),(R u7 Z1977 7),Z2762⟩,⟨⟨(R u6 Z647 6),Z3926,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1449,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2365,Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3656,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,Z2571⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3858,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1297,(R Z2035 u56 56),(R u120 Z2792 120)⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,(R Z1476 u125 125),Z2294,(R Z3102 u122 122)⟩,⟨⟨Z863,Z4031,Z863,Z863⟩,Z1625,Z2384,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,(R Z4037 u84 84),Z880,Z880⟩,(R Z1636 u128 128),Z2390⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3668,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2583⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3863,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1317 u122 122),Z2064,Z2804⟩,⟨⟨(R u7 Z697 7),(R Z3954 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R Z2302 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3510,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z4060,(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,Z1687,Z2424⟩,⟨⟨Z391,Z3724,Z391,Z391⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2703⟩,⟨⟨Z577,Z3885,Z577,Z577⟩,(R (R u27 Z1347 27) u59 59),Z2117,Z2847⟩,⟨⟨Z735,Z3976,Z735,Z735⟩,Z1514,Z2329,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z162,Z3569,Z162,Z162⟩,⟨(R Z1028 u5 5),(R Z4094 u32 32),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1736,Z2468⟩,⟨⟨Z434,Z3778,Z434,Z434⟩,Z1216,(R u70 Z1951 70),Z2745⟩,⟨⟨Z619,(R Z3913 u32 32),Z619,Z619⟩,Z1420,Z2165,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z786,Z3994,Z786,Z786⟩,Z1534,Z2348,Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4116,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1800,(R u121 Z2532 121)⟩,⟨⟨Z469,Z3821,Z469,Z469⟩,Z1269,(R u71 Z1994 71),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2265,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4016,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1581 u91 91),Z2371,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u84 84),(R Z4043 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1640,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R Z2591 u122 122)⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,(R Z1321 u122 122),(R u57 Z2074 57),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z704 7),Z3958,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,Z2307,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z965,(R Z4078 u100 100),Z965,Z965⟩,Z1698,(R Z2433 u107 107)⟩,⟨⟨(R u65 Z405 65),Z3739,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z583,Z3898,Z583,Z583⟩,(R u27 Z1378 27),Z2135,(R u120 Z2889 120)⟩,⟨⟨(R Z760 u32 32),Z3980,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1519,Z2333,Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,(R Z4100 u32 32),Z1037,Z1037⟩,Z1744,Z2476⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3917,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1426 u84 84) u91 91),(R Z2169 u122 122),(R u121 Z2936 121)⟩,⟨⟨Z792,Z4000,Z792,Z792⟩,Z1549,Z2357,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3632,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1277,(R u71 Z2003 71),Z2784⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R Z2272 u107 107),Z3086⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,(R Z1586 u91 91),Z2377,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z4049,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1653 1),(R u43 Z2401 43)⟩,⟨⟨(R u1 Z370 1),Z3712,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3877,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1330 27),(R u57 Z2081 57),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z720 71),Z3964,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1502 u32 32),Z2315,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z977 u52 52),Z4083,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1705,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3757,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R u70 Z1938 70),Z2729⟩,⟨⟨(R Z601 u5 5),Z3903,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1385 27),(R Z2142 u58 58),(R u120 Z2897 120)⟩,⟨⟨Z769,Z3984,Z769,Z769⟩,Z1525,Z2337,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,(R Z4105 u100 100),Z1045,Z1045⟩,(R u51 Z1749 51),(R Z2484 u128 128)⟩,⟨⟨Z453,Z3791,Z453,Z453⟩,(R u57 Z1234 57),(R u7 Z1973 7),Z2759⟩,⟨⟨(R u6 Z641 6),Z3923,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,(R u43 Z2188 43),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z806 1),Z4006,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1558 u32 32),Z2361,Z3351⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3652,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u43 Z481 43),Z3840,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1294 u58 58),Z2016,Z2788⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2280,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z856,Z4027,Z856,Z856⟩,Z1619,Z2381,Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4054,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u1 Z379 1),Z3718,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R Z1904 u69 69),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨Z566,Z3881,Z566,Z566⟩,(R u27 Z1339 27),(R u121 Z2100 121),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z727 71),Z3970,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,(R Z2325 u125 125),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z4089,Z1019,Z1019⟩,Z1716,Z2462⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,(R u120 Z1193 120),(R u70 Z1946 70),Z2736⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,Z1395,Z2156,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z777,(R Z3990 u32 32),Z777,Z777⟩,Z1530,Z2342,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),(R Z4111 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u51 (R u43 Z1760 43) 51),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3806,Z460,Z460⟩,(R u121 Z1252 121),(R u7 Z1978 7),Z2770⟩,⟨⟨(R u6 Z648 6),Z3929,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2366,Z3375⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3658,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,Z2573⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,Z1301,(R u120 Z2040 120),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z688 7),Z3948,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),(R Z2297 u61 61),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z868,(R Z4032 u84 84),Z868,Z868⟩,Z1627,Z2385,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,(R Z4039 u84 84),Z889,Z889⟩,(R Z1637 u128 128),Z2392⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4150,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2586⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,(R Z1318 u122 122),(R u57 (R u43 Z2067 43) 57),Z2806⟩,⟨⟨(R u7 Z700 7),(R Z3955 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,Z2303,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z4061,Z953,Z953⟩,Z1693,(R Z2429 u107 107)⟩,⟨⟨(R u65 Z396 65),Z3733,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2704⟩,⟨⟨Z578,Z3886,Z578,Z578⟩,(R (R u27 Z1348 27) u59 59),Z2122,(R Z2858 u115 115)⟩,⟨⟨Z739,Z3977,Z739,Z739⟩,Z1516,Z2330,Z3254⟩⟩,⟨⟨⟨Z164,Z3570,Z164,Z164⟩,⟨Z1032,(R Z4095 u32 32),Z1032,Z1032⟩,(R Z1741 u100 100),Z2470⟩,⟨⟨Z437,Z3780,Z437,Z437⟩,(R u57 (R u27 Z1220 27) 57),Z1952,(R Z2747 u125 125)⟩,⟨⟨Z622,(R Z3914 u32 32),Z622,Z622⟩,(R (R Z1422 u84 84) u91 91),(R Z2166 u122 122),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z787,Z3997,Z787,Z787⟩,(R u27 Z1545 27),Z2351,Z3328⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3620,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4118,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,(R Z2537 u115 115)⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,Z1272,(R u71 Z1999 71),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2268,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z835 65),Z4018,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1582 u91 91),Z2372,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z897 u84 84),(R Z4045 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3707,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R Z2592 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3874,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1323 27),(R u57 (R u43 Z2076 43) 57),Z2820⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1491,Z2309,Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z4079,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1699,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z408 65),Z3746,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u6 Z1924 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z590,Z3900,Z590,Z590⟩,(R u27 Z1379 27),(R (R Z2138 u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R Z763 u32 32),(R Z3981 u84 84),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1520,Z2334,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3577,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,(R Z4101 u32 32),Z1039,Z1039⟩,(R Z1745 u100 100),Z2479⟩,⟨⟨Z446,Z3786,Z446,Z446⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1428,(R u43 Z2181 43),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2358,Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3633,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4132,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u27 Z477 27),Z3835,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2785⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R (R Z2273 u100 100) u107 107),Z3087⟩,⟨⟨Z847,Z4023,Z847,Z847⟩,Z1614,Z2378,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3479,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z902 51),(R Z4050 u32 32),(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1655 1),Z2406⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,(R u27 Z1333 27),(R u57 Z2083 57),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1505 u32 32),Z2317,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3539,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,Z1707,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z417,Z3758,Z417,Z417⟩,Z1164,(R u70 Z1940 70),Z2730⟩,⟨⟨(R Z602 u5 5),Z3904,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R (R Z2143 u44 44) u58 58),(R u120 Z2898 120)⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1526,Z2339,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3591,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,(R Z4106 u100 100),Z1048,Z1048⟩,(R u43 Z1751 43),(R Z2485 u128 128)⟩,⟨⟨Z454,Z3792,Z454,Z454⟩,(R u57 Z1235 57),(R u7 Z1974 7),Z2760⟩,⟨⟨(R u6 Z642 6),Z3924,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z809 1),Z4009,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1562,Z2362,Z3353⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3653,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2568⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3841,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R Z1295 u58 58),Z2022,(R u120 Z2790 120)⟩,⟨⟨(R u70 Z679 70),(R Z3945 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2283,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z858,Z4029,Z858,Z858⟩,Z1621,Z2382,Z3415⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u51 (R u27 Z913 27) 51),Z4055,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1676 65),Z2416⟩,⟨⟨(R u1 Z382 1),Z3719,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1132,Z1905,(R u120 Z2684 120)⟩,⟨⟨Z569,Z3882,Z569,Z569⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2107 121),(R u120 Z2840 120)⟩,⟨⟨(R u71 Z729 71),Z3973,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,(R Z2326 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,(R (R Z4090 u32 32) u100 100),Z1022,Z1022⟩,Z1724,Z2463⟩,⟨⟨Z427,Z3763,Z427,Z427⟩,(R u120 Z1198 120),(R u70 Z1947 70),Z2738⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,Z1413,Z2158,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z778,(R Z3991 u100 100),Z778,Z778⟩,Z1531,Z2343,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),(R Z4112 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u51 (R u43 Z1763 43) 51),(R u121 Z2522 121)⟩,⟨⟨Z463,Z3811,Z463,Z463⟩,(R u121 Z1260 121),(R u71 Z1988 71),Z2771⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),(R (R u43 Z2196 43) u59 59),Z3052⟩,⟨⟨(R u65 Z826 65),Z4013,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1570,Z2367,Z3376⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4144,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R Z522 u107 107),Z3860,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1306,(R u120 Z2045 120),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R Z2299 u61 61),Z3158⟩,⟨⟨Z870,(R Z4034 u84 84),Z870,Z870⟩,Z1630,(R u43 Z2387 43),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z892 u84 84),(R Z4040 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1638 u128 128),(R u43 Z2393 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1881,(R Z2588 u122 122)⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,(R Z1319 u122 122),(R u57 Z2070 57),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z701 7),(R Z3956 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2304,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3514,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z954,Z4062,Z954,Z954⟩,Z1695,(R Z2430 u107 107)⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2710⟩,⟨⟨Z579,Z3896,Z579,Z579⟩,Z1375,Z2124,(R u120 Z2886 120)⟩,⟨⟨Z746,Z3978,Z746,Z746⟩,Z1517,Z2331,Z3255⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3572,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1034,(R Z4097 u32 32),Z1034,Z1034⟩,(R Z1742 u100 100),Z2472⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,(R u57 Z1223 57),Z1958,(R Z2748 u125 125)⟩,⟨⟨Z625,(R Z3915 u100 100),Z625,Z625⟩,(R (R Z1423 u84 84) u91 91),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z789,Z3998,Z789,Z789⟩,(R u27 Z1546 27),Z2353,Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3623,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1806,Z2541⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,Z1274,(R u71 Z2000 71),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R (R Z2270 u100 100) u107 107),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),(R Z4019 u32 32),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1583 u91 91),Z2374,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z4046 u84 84),Z898,Z898⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3708,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3875,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1325 27),(R u57 (R u43 Z2078 43) 57),Z2821⟩,⟨⟨(R u71 Z714 71),Z3962,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,Z2311,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R Z975 u52 52),Z4081,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1701,Z2435⟩,⟨⟨(R u65 Z409 65),Z3749,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u6 Z1925 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,(R u27 Z1383 27),(R (R Z2140 u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨Z766,(R Z3982 u84 84),Z766,Z766⟩,Z1522,Z2335,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3578,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,(R Z4102 u100 100),Z1041,Z1041⟩,Z1746,(R Z2482 u128 128)⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u6 Z635 6),Z3921,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,(R u43 Z2183 43),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1552 27),Z2359,Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3635,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u43 Z478 43),Z3837,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1292 u58 58),Z2005,Z2786⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R (R Z2274 u100 100) u107 107),Z3088⟩,⟨⟨Z849,Z4024,Z849,Z849⟩,Z1616,Z2379,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3483,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),(R Z4051 u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1661 u49 49),Z2410⟩,⟨⟨(R u1 Z376 1),Z3715,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R Z1900 u69 69),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,(R u27 Z1334 27),(R u121 Z2096 121),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,Z2320,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4087,Z1013,Z1013⟩,Z1710,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z421,Z3759,Z421,Z421⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1941 70),Z2732⟩,⟨⟨Z609,(R Z3905 u84 84),Z609,Z609⟩,Z1390,Z2144,(R u120 Z2901 120)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,Z1528,Z2340,Z3317⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3593,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),(R Z4108 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1752 51),(R Z2486 u128 128)⟩,⟨⟨Z457,Z3803,Z457,Z457⟩,(R u121 Z1249 121),(R u7 Z1976 7),Z2761⟩,⟨⟨(R u6 Z644 6),Z3925,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z814 u49 49),Z4010,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1563,Z2363,Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3654,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1864,Z2570⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3854,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1296,(R Z2034 u56 56),(R u120 Z2791 120)⟩,⟨⟨Z682,(R Z3946 u84 84),Z682,Z682⟩,Z1471,Z2289,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z860,Z4030,Z860,Z860⟩,Z1624,(R u43 Z2383 43),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3508,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4056,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u65 Z1684 65),Z2418⟩,⟨⟨(R u1 Z383 1),Z3721,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R (R (R Z2697 u84 84) u100 100) u115 115)⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2109 121),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z730 71),Z3974,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,(R Z2327 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4091 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2465⟩,⟨⟨Z431,Z3775,Z431,Z431⟩,(R u120 Z1204 120),(R u70 Z1949 70),Z2739⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,Z1414,Z2161,(R u120 Z2908 120)⟩,⟨⟨Z781,(R Z3992 u100 100),Z781,Z781⟩,Z1532,Z2345,Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3603,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4114,Z1057,Z1057⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),(R u121 Z2523 121)⟩,⟨⟨Z466,Z3817,Z466,Z466⟩,(R u121 Z1261 121),(R u71 Z1991 71),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),Z2261,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4014,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1575,Z2368,Z3378⟩⟩,⟨⟨⟨Z315,Z3663,Z315,Z315⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3861,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1307,(R u120 Z2051 120),Z2796⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),(R Z2300 u61 61),Z3178⟩,⟨⟨Z876,(R (R Z4035 u32 32) u84 84),Z876,Z876⟩,Z1634,(R u43 Z2388 43),Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
