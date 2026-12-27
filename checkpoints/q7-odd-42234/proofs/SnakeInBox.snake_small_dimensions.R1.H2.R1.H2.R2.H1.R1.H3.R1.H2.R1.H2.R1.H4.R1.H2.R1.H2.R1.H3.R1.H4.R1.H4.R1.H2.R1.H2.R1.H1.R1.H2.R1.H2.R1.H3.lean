import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 15705047104) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840344261) (lf 1013431976714698912)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 14027432139) (lf 130307900137643)) (node (node (lf 119307280507029) (lf 1106006) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 121510599237829) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 51133398294605) (lf 3260681))) (node (node (node (lf 303109) (lf 3490133) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 109964519030918) (lf 13134568226422339960868)) (node (node (lf 1812127763) (lf 12080021509) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 7449862223) (lf 139104396091627)) (node (node (lf 50031738740763) (lf 16912539772) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 12617996332616565440534) (lf 1693419987324829752)) (node (node (lf 1335331) (lf 11275272232) (lf 1335331) (lf 1335331)) (lf 12819325103) (lf 139103053766869) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 83418980732527781374738436) (lf 15301910628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 101553901350691461298487312) (lf 9298240007368016167084)) (node (node (lf 981886983952621714) (lf 14228267092) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366643761306) (lf 48933972287513) (lf 1958111)) (node (node (lf 55528357437477) (lf 12482723894) (lf 55528357437477) (lf 55528357437477)) (lf 7121298999747529801888) (lf 9298167940976408625308) (lf 3375401))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 10201653272) (lf 47830433718291) (lf 47830433718291)) (lf 31339772698647) (lf 6107603027) (lf 1080995317913600174)) (node (node (lf 1302559) (lf 1187960) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 104576584825608357357961290) (lf 3187075)) (node (node (lf 1368103) (lf 12482953274) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 1843297) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 116561655005256) (lf 97318121824421) (lf 97318121824421)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 139273) (lf 3441021) (lf 139273) (lf 139273)) (lf 16040452263) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 15033491552) (lf 119309428007061) (lf 119309428007061)) (lf 35737953542169) (lf 120960776315076) (lf 1085498367919390896)) (node (node (lf 88521357631641) (lf 11274731560) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 68725718605853) (lf 3260685))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 16040730831) (lf 130307900350669)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 105565532782744) (lf 66526426882133) (lf 2072701)) (node (node (lf 6644129827) (lf 105565196386356) (lf 6644129827) (lf 6644129827)) (lf 35738356260913) (lf 123709890928845) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 14630715482) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 1917061) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782356) (lf 123709085573321) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 14630920282) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 66526426767385) (lf 15973728446)) (node (node (lf 88255274378863047984037892) (lf 704566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 869299194036617376) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 3473779) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 16912449638) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 47832447049751) (lf 12080701492) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 5839151123) (lf 7584210993)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 122610379350171) (lf 3260675)) (node (node (lf 56628540153895) (lf 12483084346) (lf 56628540153895) (lf 56628540153895)) (lf 55530505183301) (lf 123710025212113) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 125357748158536) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 1876069)) (node (node (lf 1187977) (lf 1106053) (lf 1187977) (lf 1187977)) (lf 62125695688745) (lf 15906480325) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 1106022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 120960574849172) (lf 1007699)) (node (node (lf 123708011454623) (lf 116559507521576) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148527) (lf 68725718556749) (lf 3244303))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 15033172054) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485861384) (lf 129757741613220)) (node (node (lf 46730922074131) (lf 14228168788) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 14966972615) (lf 139104396091621)) (node (node (lf 120409073885339) (lf 1187894) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 53332287348761) (lf 8389369917)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (lf 106115691421873) (lf 139103322218653) (lf 3277083))) (node (node (node (lf 237585) (lf 3506535) (lf 237585) (lf 237585)) (node (lf 7315365933) (lf 15705309280) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769480) (lf 62129454243913)) (node (node (lf 117110136316053) (lf 1089656) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 132505178579145) (lf 1648379043718479918)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 123709622395033) (lf 8389533793)) (node (node (lf 125906229436579) (lf 835638) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 123710025195727) (lf 3260721))) (node (node (node (lf 9961593105864873607174) (lf 3375481) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 16107110512) (lf 4228243499) (lf 4228243499)) (lf 1053962173398212802) (lf 128108474212521)) (node (node (lf 86871620378758) (lf 12483354682) (lf 86871620378758) (lf 86871620378758)) (lf 1515577) (lf 46734814781461) (lf 132507192107241)) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 999920078253801626) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 138550948364346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681079912863791333380) (lf 123710025113761) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 13422755912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 1204243) (lf 1187973) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 5436465223) (lf 68726792429645)) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 12617996333166656897094) (lf 679987)) (node (node (lf 123708011454617) (lf 125355600674856) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 123709890977997) (lf 3391763))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 16107044950) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906183) (lf 56631493189671)) (node (node (lf 46731190542357) (lf 14630821978) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 1712209) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 12886089792) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 53332287332425) (lf 16980476092)) (node (node (lf 55528088969251) (lf 15704948788) (lf 55528088969251) (lf 55528088969251)) (lf 106115691323553) (lf 8265136760400524181660) (lf 3178789))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 15301656676) (lf 15906218155) (lf 15906218155)) (lf 1486230763086635074) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 1187847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524820) (lf 8855378520966094717072) (lf 16175194319)) (node (node (lf 12684861589) (lf 1917073) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 123159866572952) (lf 8121098305)) (node (node (lf 125906229502117) (lf 16912449590) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 15101321375) (lf 3473717))) (node (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 6241787981) (lf 128108407095464)) (node (node (lf 84628054252200188107210772) (lf 13422878792) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 12544200349672429731908) (lf 132507192074417)) (node (node (lf 14966579355) (lf 123155503644696) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 122060489179290) (lf 3383707)) (node (node (lf 95668720124038) (lf 119859653066816) (lf 95668720124038) (lf 95668720124038)) (lf 125907571876035) (lf 123709622460577) (lf 3277119))))) (node (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 131954281152576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377215173) (lf 1013431976446263456)) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 13758980293) (lf 131407411765419)) (node (node (lf 119307817394327) (lf 14630469639) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136297) (lf 121510599237781) (lf 1085498367919587536)) (node (node (lf 1318945) (lf 10201530392) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 565253) (lf 3539285) (lf 565253) (lf 565253)) (node (lf 32438747504683) (lf 125358553464916) (lf 32438747504683) (lf 32438747504683)) (lf 113263121064070) (lf 130307766132933)) (node (node (lf 82814444134824463330082835) (lf 12080685108) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 14027448523) (lf 132507057873101)) (node (node (lf 50031738707987) (lf 10200743953) (lf 50031738707987) (lf 50031738707987)) (lf 105565532881064) (lf 1777753) (lf 8389615707)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 12819325087) (lf 121510733455517) (lf 3277077))) (node (node (node (lf 79790579942186610048679940) (lf 3375461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703019) (lf 14630568026) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 13208364209916567142438)) (node (node (lf 86321931657363) (lf 835589) (lf 86321931657363) (lf 86321931657363)) (lf 31339638579221) (lf 114912858317001) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 704529) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 66526426865689) (lf 1958079)) (node (node (lf 55528894308389) (lf 12885426230) (lf 55528894308389) (lf 55528894308389)) (lf 869299194305118384) (lf 1826911) (lf 3408169))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 1917030) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 47830836387863) (lf 11274616839) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 5704933395) (lf 1974385)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 56627600613411) (lf 119859250413626) (lf 56627600613411) (lf 56627600613411)) (lf 55530236715075) (lf 6510338141) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 13422477384) (lf 128104984289447) (lf 128104984289447)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 16040583343) (lf 14832771277) (lf 129758144315562)) (node (node (lf 119309428072601) (lf 15301640199) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023605) (lf 990910679573102740) (lf 1085498367650955440)) (node (node (lf 123705863954589) (lf 102265856147496) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 53332555767885) (lf 3293453))) (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 14228062292) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485877828) (lf 129757943210180)) (node (node (lf 84672462880915) (lf 12885991488) (lf 84672462880915) (lf 84672462880915)) (lf 8855234388183685070992) (lf 13893198023) (lf 130307900350637)) (node (node (lf 120407194837147) (lf 12080021521) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 48934106603545) (lf 8389615725)) (node (node (lf 87650737709102135901454371) (lf 109963242962996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592317) (lf 139103322218709) (lf 3473689))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 117110136283283) (lf 16107044869) (lf 117110136283283) (lf 117110136283283)) (lf 11363446580124630417428) (lf 132505178595529) (lf 1957999)) (node (node (lf 10805813403) (lf 15033171985) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 123709622493385) (lf 8389599345)) (node (node (lf 99517145063587) (lf 14630469686) (lf 99517145063587) (lf 99517145063587)) (lf 869298094524989600) (lf 52232909938767) (lf 3195179))) (node (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 16108044400) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 66527500509225)) (node (node (lf 84022336846697872777953286) (lf 442375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437233557518980268054) (lf 6107586627) (lf 7584194665)) (node (node (lf 6375596055) (lf 10200989720) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 121510733373595) (lf 3326211)) (node (node (lf 56628003266595) (lf 15704997946) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 123710025212065) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 13422608456) (lf 128104984289417) (lf 128104984289417)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 1319057) (lf 139269) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 15906611405) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 1916935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 990910679573102740) (lf 1007667)) (node (node (lf 106113677893785) (lf 11274993704) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 68725718556701) (lf 3260687))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 15301640278) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 704517) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 16040714439) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 12482723857) (lf 102815008776339) (lf 102815008776339)) (lf 94905178115550791936065562) (lf 66526426882121) (lf 14020088513050138345532)) (node (node (lf 93469629776035) (lf 123157382692916) (lf 93469629776035) (lf 93469629776035)) (lf 106115691421857) (lf 139103053717709) (lf 3178785))) (node (node (node (lf 368657) (lf 3539303) (lf 368657) (lf 368657)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443753096) (lf 62129454243881)) (node (node (lf 117110136348821) (lf 16912449541) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 132506252353741) (lf 16175194347)) (node (node (lf 10805813397) (lf 835601) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 123159866671304) (lf 8389533761)) (node (node (lf 99517413531813) (lf 1916982) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 15101321435) (lf 3375413))) (node (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 132506789159081)) (node (node (lf 86871553228934) (lf 12885426183) (lf 86871553228934) (lf 86871553228934)) (lf 35737953558581) (lf 51133264076869) (lf 132507192107217)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 122060556427418) (lf 3482023)) (node (node (lf 96218610196643) (lf 109964048269376) (lf 96218610196643) (lf 96218610196643)) (lf 97926681115943859833552900) (lf 123709890961617) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 13134568226422340206660)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 6376005711) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 983047) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703145) (lf 12617996333166656897046) (lf 1666398938913718322)) (node (node (lf 7084274890716363292816) (lf 11275124776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575611) (lf 139103322218715) (lf 3490067))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 983126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 15033171973) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 13422362641) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 66526963769429) (lf 16980345020)) (node (node (lf 29140078338083) (lf 131953475846196) (lf 29140078338083) (lf 29140078338083)) (lf 106115557171377) (lf 9298167940976811344028) (lf 3227941))) (node (node (node (lf 1679505) (lf 3309935) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 15705342052) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 7822230220957885309060) (lf 1105937) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167217803412) (lf 8855446076609906966672) (lf 16175194287)) (node (node (lf 14832345237) (lf 16107044881) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 1794139) (lf 8120967233)) (node (node (lf 6641602578041397330052) (lf 105565599039546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624729795) (lf 14967070927) (lf 3506485))) (node (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 6241755205) (lf 131957033337000)) (node (node (lf 84628054252196339615170568) (lf 14227767303) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558569) (lf 12544200349672429731860) (lf 132507191877809)) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 1810525) (lf 3178761)) (node (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 1013431976714764496) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582280) (lf 12885884992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377247941) (lf 1013430876934635680)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 14832738507) (lf 130857723322570)) (node (node (lf 101715631349909) (lf 14630838362) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136281) (lf 119311307415701) (lf 1085498367919587504)) (node (node (lf 87045020344130017658339344) (lf 138548666662936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298010295745849426076) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 1342097980676988962) (lf 14227914836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 113263053914246) (lf 130307766132901)) (node (node (lf 10134659219) (lf 442373) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 14027448519) (lf 132507057873069)) (node (node (lf 10404224882845128286226) (lf 10201735192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565532881048) (lf 53332287348821) (lf 8389615675)) (node (node (lf 6644080675) (lf 12080037940) (lf 6644080675) (lf 6644080675)) (lf 864796144299262110) (lf 139103053766861) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 15705260122) (lf 3020251173) (lf 3020251173)) (lf 128107668971721) (lf 1908841)) (node (node (lf 99516071190675) (lf 1089638) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834789) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 1946378261) (lf 1187926) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 66526963769417) (lf 1827007)) (node (node (lf 55528894341157) (lf 13422362678) (lf 55528894341157) (lf 55528894341157)) (lf 869299194305118368) (lf 53332690034775) (lf 3457321))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 16107044966) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 11275395112) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 6107619411) (lf 7584211053)) (node (node (lf 2080595991) (lf 16912621692) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 104576584816600607743361050) (lf 3219847)) (node (node (lf 30239724216359) (lf 123157785346106) (lf 30239724216359) (lf 30239724216359)) (lf 55531042021443) (lf 106389051217826615441096736) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 119860189937736) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 401425) (lf 1105925) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 15906513101) (lf 130857655943338)) (node (node (lf 6789122479188201341064) (lf 15301927012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 120960776315028) (lf 1085497268139327664)) (node (node (lf 106113677910169) (lf 105564391079976) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 68725987057749) (lf 3162383))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527523827993837576) (lf 129757943210148)) (node (node (lf 1220629) (lf 13422862408) (lf 1220629) (lf 1220629)) (lf 8855301943827497287824) (lf 14966972619) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 12080783412) (lf 102814874558611) (lf 102814874558611)) (lf 67624193450027) (lf 53332287348809) (lf 8389501021)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 96716463925156082222497824) (lf 123709890928797) (lf 3490073))) (node (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 99516339658901) (lf 16107217008) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 10537361557) (lf 15033573472) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 123709622493337) (lf 8389599329)) (node (node (lf 125905424130211) (lf 15033172022) (lf 125905424130211) (lf 125905424130211)) (lf 1597507) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1917048) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 132506789388489)) (node (node (lf 87421443301523) (lf 1105974) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835849238) (lf 6107586579) (lf 7584194641)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 122610245001371) (lf 3350935)) (node (node (lf 56628540137507) (lf 131953878499386) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 123710025179345) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 15705112648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 1450129) (lf 1187845) (lf 1450129) (lf 1450129)) (lf 91882494649641645491191824) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 1917063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 48934106488855) (lf 811091)) (node (node (lf 123705863938201) (lf 119858042454056) (lf 123705863938201) (lf 123705863938201)) (lf 11732417495893935505438) (lf 105180088500219139439820828) (lf 3293455))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 835670) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013063) (lf 57731273482311)) (node (node (lf 46732801122323) (lf 1089622) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 16040845519) (lf 132507057823917)) (node (node (lf 120407194820755) (lf 12483436602) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 48934106505241) (lf 139104127525053)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 139103053717661) (lf 3277089))) (node (node (node (lf 630801) (lf 3244397) (lf 630801) (lf 630801)) (node (lf 11611234469) (lf 15033368672) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 66527500755017)) (node (node (lf 6641530511650192507012) (lf 16912523388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 12684894365) (lf 1187942) (lf 12684894365) (lf 12684894365)) (lf 35738221977645) (lf 123159866671256) (lf 8389402689)) (node (node (lf 125905692598437) (lf 16107044918) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 123710025195679) (lf 3391797))) (node (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 16912449656) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 131957033566408)) (node (node (lf 1253401) (lf 12886007872) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 48933972254741) (lf 132507192107185)) (node (node (lf 10671579287) (lf 10201251864) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 999920078253801626) (lf 3514795)) (node (node (lf 92370185240710) (lf 116561118134336) (lf 92370185240710) (lf 92370185240710)) (lf 112713432342723) (lf 123709890961569) (lf 3211583)))) (node (node (node (node (lf 73733) (lf 3424597) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 14227783764) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 13134568226422340206628)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 6375989319) (lf 13429734148748914294828)) (node (node (lf 50031738724379) (lf 1106040) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 12617969311018801217558) (lf 8121032761)) (node (node (lf 8264866511433774596240) (lf 15704850472) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953575599) (lf 123709890977949) (lf 3522835))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 1053944579064430763) (lf 16912449622) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 13208364209916567371846)) (node (node (lf 46732801187861) (lf 15033475168) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 13422960712) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 53332287332377) (lf 139104060407996)) (node (node (lf 55528894275619) (lf 12080578612) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 9298167940976811278492) (lf 3260709))) (node (node (node (lf 1286277) (lf 3342703) (lf 1286277) (lf 1286277)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 8855446076609772716176) (lf 16040943823)) (node (node (lf 14832607389) (lf 16107315312) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 67626341212251) (lf 7584096321)) (node (node (lf 8412490009117514285188) (lf 109963645616186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 111063963566275) (lf 14967070879) (lf 3522869))) (node (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 7315497029) (lf 131407546245323)) (node (node (lf 84628054252200188107210760) (lf 14228185172) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 12544182333624451366932) (lf 132507057856721)) (node (node (lf 14966579351) (lf 10201382936) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 53332555817045) (lf 3211529)) (node (node (lf 57727112241189) (lf 125357211287616) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 8302034753247350751392) (lf 3408193))))) (node (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 138551351017536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 15906480331) (lf 130857723322538)) (node (node (lf 119307817394325) (lf 15033171975) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542185) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 87046200935750735069642768) (lf 98967321215016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808193998979228) (lf 68725718605901) (lf 3244301))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 15705210964) (lf 102816082665643) (lf 102816082665643)) (lf 1646665) (lf 128108474179749)) (node (node (lf 10403094675) (lf 1089590) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 14966989007) (lf 139104127639781)) (node (node (lf 10404368998033204142098) (lf 11274616849) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716906541208) (lf 48934106603593) (lf 8255135803)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (lf 1581121) (lf 139103053766813) (lf 3375385))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 119311039013001) (lf 62129454243941)) (node (node (lf 117108257235091) (lf 1916933) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 66526963769369) (lf 16040845503)) (node (node (lf 88253503491431971867082756) (lf 14227767350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 869299194305052832) (lf 53332690001999) (lf 3522857))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 983142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 47832446984211) (lf 12080021511) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 5839151171) (lf 7584211025)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 139101174472891) (lf 122610379350219) (lf 3227907)) (node (node (lf 56628003282983) (lf 125356808634426) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 123710025212121) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 123158724870216) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172896167501956) (lf 6913024035)) (node (node (lf 663569) (lf 1089543) (lf 663569) (lf 663569)) (lf 1450033) (lf 14832738501) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 835591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 118761551593620) (lf 1007715)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 53332555767837) (lf 3211535))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 14630469718) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485877768) (lf 127558718357668)) (node (node (lf 29138736029715) (lf 14227767301) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 16040714443) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 442385) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 66526963769431) (lf 8389500989)) (node (node (lf 11476967587) (lf 12080300084) (lf 11476967587) (lf 11476967587)) (lf 106115691421881) (lf 139103322218701) (lf 3244315))) (node (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234853) (lf 15033221216) (lf 7315234853) (lf 7315234853)) (lf 8560262138234951729288) (lf 66528037642343)) (node (node (lf 117108525703317) (lf 983045) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608667668) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 119311307448473) (lf 8389599297)) (node (node (lf 99517413499043) (lf 15301640246) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 12913153249393756454942) (lf 3178801))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 16913350780) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 132506789388457)) (node (node (lf 83573018345606) (lf 12482723847) (lf 83573018345606) (lf 83573018345606)) (lf 11437260579116744491030) (lf 1744981) (lf 111225344864161882050265136)) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 122060556427466) (lf 3416479)) (node (node (lf 56628540203047) (lf 12483231802) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 123710025179297) (lf 3440955)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 131954818023496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 57731139018789)) (node (node (lf 1712273) (lf 1089553) (lf 1712273) (lf 1712273)) (lf 97318524526761) (lf 1695823) (lf 68727060930637)) (node (node (lf 7969822190145161560200) (lf 16107044871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 47834326425623) (lf 811059)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 123709890978005) (lf 3326223))) (node (node (node (lf 1122439) (lf 3277149) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 1917014) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035271) (lf 57731273252903)) (node (node (lf 29139004497941) (lf 14630469637) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 120409073901723) (lf 12885426193) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 66526426882073) (lf 16980476124)) (node (node (lf 29139809902627) (lf 12080431156) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389089) (lf 9298167940976811344076) (lf 3359011))) (node (node (node (lf 9887797121271134814212) (lf 3244399) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 138553498501216) (lf 12684992683) (lf 12684992683)) (lf 50033081294923) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 139271) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524836) (lf 8265082710607389065360) (lf 132507192090799)) (node (node (lf 14832378013) (lf 1916945) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 119311240331416) (lf 8121098337)) (node (node (lf 125906229469349) (lf 983094) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 15101321423) (lf 3424565))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 5436448837) (lf 131957033566376)) (node (node (lf 84628054144109948558278664) (lf 13422362631) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772813337) (lf 51132995510293) (lf 132507192074449)) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 120960977551514) (lf 3547567)) (node (node (lf 95668787273862) (lf 12885606464) (lf 95668787273862) (lf 95668787273862)) (lf 117111478853827) (lf 123709890896033) (lf 3244351)))) (node (node (node (node (lf 172037) (lf 3473749) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 119860995244116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 13134550210374361710628)) (node (node (lf 3422724115) (lf 11275378728) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 7449731143) (lf 132507057873125)) (node (node (lf 32437673615379) (lf 16912449543) (lf 32437673615379) (lf 32437673615379)) (lf 101716973658265) (lf 12617996333166656798742) (lf 8120901689)) (node (node (lf 8265006124671624773776) (lf 131952670539816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953575583) (lf 121510733455565) (lf 3178773))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 123159932829786) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455598217) (lf 13208364209916567371814)) (node (node (lf 83417800140907063963435012) (lf 15301640197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 101553901283135817486237712) (lf 9298240007368016167116)) (node (node (lf 981886983818403986) (lf 14227767313) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 66526426865737) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 106115288670369) (lf 9298154428528259072156) (lf 3227943))) (node (node (node (lf 1417349) (lf 3457393) (lf 1417349) (lf 1417349)) (node (lf 15906250925) (lf 15301804132) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 30238247673875) (lf 10200743943) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 5839167571) (lf 16040943791)) (node (node (lf 8117414157133615939732) (lf 983057) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899919622172) (lf 51133398278171) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 1008928926708908190) (lf 3359031))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 7315628109) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 704519) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023607) (lf 12544200349672429617172) (lf 132507057660081)) (node (node (lf 14966841503) (lf 15704719384) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 68725987057755) (lf 3227913)) (node (node (lf 57727112224777) (lf 12885737536) (lf 57727112224777) (lf 57727112224777)) (lf 117111747322053) (lf 1013431976714764448) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d065a08732977703945dcc2b705d12ede365863e976b0fa430d4bb389ce2aaa5d8c38b05d12ebe3ef888b0f4d2eb646c8895010e02c405c8aa68853147421480fa8ec722043b147858f0a01c25d5c2af05d12ea617c89308f8b02ec3e24ba786160ac41a382c6974b1a3c56c47838f06015a5d1c5c30c012e8626f8b9f817613ea5cec66107d6186a423c8470c352aae3b08aaa9737105c28c4b9990f61dd427d4b97812a024c3a789390e660d141a783c7073624d25cac0bb05912e4e1f5861b103e13e25c8c3d90906103258ccb8f16121adc58c4b8f8e761ce42da8b42968f134c5a34b0986f62c225c6c48d091218aa5c5cb8b0b5e1aec39b4b8b96361cdc39c85b116112e26568846c970f124c03485b10d8d2e1624784069707123c2064b7d96f21aec35e8b7c970318bc4604b7f96f21ae435b8b7d956e01a45bdc37b0e752de639b873906f22ada332cb79142619944cd4b798c9619344c74ab78b4e2ada5bbc4af09461c2a5bac6d909961c2a5b9c321033204525b8c5510c052dbe1bb82d896db1c845b58b6c9667055c2498b3296db14a4590480d90c220325b5cb0110e52da61308068905321dc4144b67957614625b2c88b104922ce5b288c2914b22cc07288a496cb2bec45f4b638f2621643fc4b6183ae19bc3164b5f8d720df439c4b5986fe0df45ac4b5d882e18f25adc31b16212c3618d8b0c96b31adc0344b5786c20b5a3cbc31b054e0f023b6c0710eda1e5a5aac34f0661212e425888b10112d4e1b6873c96a30d9c39d4b4f8d6601a25a6c3770e751f1e3bb87c695f7008c0108afa9697100c3154b498d6e1c325a3c6b30e192d16358873896871adc5994a9195221f5a5a0ca9110392cfe303863c967b181c3204b3b908a1f0a3f9c28701090d7e3f9835e9673221c3ea4b378caa1c8259ac4d50ce60a9c3854845910e2112599c6b900d12cc655087c0965f21ec596c8410f592cae2d48b2987fe1422593c77110e92c96348864715b12c8e1b6833c9643008c00f87c4963f1b642668708963b101403447c589be13f23b9c7730f892c6e35e8068963316cc39b4b17910e221258acaa10fa52c4e1cd8a9a96230a9c1e44aef95de080a587c36d0e712c3615383ca9617165c2b947dd8eee1f72584c37900d11dd63ba8820908f13f440fc84710c2207a583c2cb160b2084581c8410fb52c06443881a95ff2b143ec4afd95be21c257dc6070c3d2be6406886110f11efe43787be95ef1de43f54af590e21c82579c021003e0b2a577caef0f89203e3ba880e95e32034577c77310f21c82576c6a70e712bae20d8519094218f2403c79110de201a574c4e50b96106c28c4acd959a1f52573c37707952b961bb873895c70ac41a782c695c31834273871a95bf222c4254add891e01a256dc3eb0c3d2b66303861c95af0dcc0344ad1890a2b4256ac62f0c5a124435a806895a708dc346478f8f1e2942568c4870e6d2b3e27c841107be0f72566c88710e52b1e07480e7152d2b063f28aaf90c2213a3c7cac114ae1e3c5578681045e253445e8ac706e201a42428736958f1e3c5578681158e2b06557878f046a08dc117894d121222f43918a3f08d611a42318019010a01a456081390746057419e4ac1955e1e3c11a8237129a242445e8723147e11ac5608019159704e42b94ac98af61cea562c773108d2b0e07282e8957f07a41734abd8a3613ec55dcabb10492abe55e878f046a08bc4a68909117a2afc52b8723147e04dc0988ac1155e01a42b784930d092afe55f873b157a253445e81510d5a2afc39c4abd958a2b0c2bc8a3f0e46295c56486a10e92294c1cd8abd13f52b2655f8ac30af228fc3918ac78e72295a562c78f157e2b0c2bc8a3f0e462b1452b4ac3957e2b0a562c67f0e712b0e3a2833c957f1e3c11a894d12120cdc55f8a570e4628fc2bc8ac18bba176c0424abf929a22f41b38aad13f62afc55e8a52957f1b4c3424abd8eb2295255dc77910312a9600281c515492ade2d280688f1f1e3c1a08909129a2adc557868d0d0e1e3c45e8aad14ae1c8c51f8469010a2ae61d08342956f1e3c1d18342955b0dc4356478f929a242445e878f029e2ab409b8aaf15631a1c3468265090e01a2556c78f029e253445e8a3f15621c8c556478f929a22f43c78139025a28fc3918a57156b1ab439c478f917a24244a6833b02ee1e3c343868d090e2ad400c8ab7026211a4034808504c60a1c0d94ab7947e04f439181510e76295a55ac94d1212119c1d080848f1f05dc4a6890905161e3a558ca3f0e46295c345894d117a053c1b78069090a2ac2559c1b503652ac651f87230e6e295a557c6df0f1f1b7404247858f1e1d9602b87650f092ab63568a5695571d7c0024aa988d61a2a553c005154b015c3af887f0f052a8e4388aa191161f7a356c6af0d5a01a254fc469153b176c2b74a9b86c20cf254cc3eb141d2a5e0f681ef152b0014038876311021e3a549c78f00e12a463b88888951f218c4458870951b0f643424a8b81a2143a544c30b13852a1e4e1831513112a16512864f14512a0e5418a310a8a282a541c52f0a66283a540c9c50a66272253fca7d13860c2c4d24a7d85f20bfc4d44a7b94f6297c533864714e129ee53d8a590c9e297253dc6490cb6299253bca7714f228742978a2094f314ec2948a3094ef28ac51d852514a9) (ReplayFast.packedGroup 6 0xec3f94bc7853a1b6c3854bbb804e00ac2874ba985620abc4e04aff83862bfc55e4b97923a02125acc60714c52c0e59d820295672acc56c478d90fe1e3257fcaff058d2b861ec846e92b3009c0ac8b42926b1c6c5f78518912b23045ac89b48f4b009c015851081d701c4075879310b21e9243ac2b1058d2076323861a8fd31a7c4ac47a990ee207225fc8770f51021e303864d10e9016e40087e880b3068404b809300b2016c0438895126a16ac25f4939955e20aa49ac0870342025c049805900b6180c2de485f90c2217a46cc7571299225630185b8810f021c4a2482190422c0c164481b87be13e23f5c81b110e1de643987208edf1a9c4ac408792c2252425f81a100b2016c2bd87790b961fac04385be84230b94321408784221d244988955010e12663b7864f12b9021e24c83890a4623640438895178e25743ac8939073624d439382b70e4221cc4388887111621943ef8ae110630ba456382e689332ea424c892c842325042728523172e15441088ba9106224b2108c93d17b21c844398871110e222c40d8825177e13e405683df07d625445fa82108f231e440384211927a024c048807500ee255437084170d4e1474315863101ba19ec108810c972f25042728925172e24e43ac8bd6972f148c5e3895d172e2f8c04a80930ec21c84496887106ee222c1e387df17751fae25f85230342152c2a685ab127a24944b287eb0e961d3c4ae893917b21c84438888b0fbe2eec5fa874897770e241cd8931177624d2442c4170a391de625f805900b622143bc8bcb0b7e152c5ee4bcb8ede25745cbc64f12a922165d4892d0fd620c624c89308fd712fc02c805b0b7e15345f189248ef312fc4a484e50a461c84438888b104a14643bc893d0aa22fb225fc05900b6253425f85bc8ef3105c4aa476f812e02543228bca8bcf13945e641a197e625944a281a10b8615ec4b0874f0e9a1d2c49c894d12ba165c2f3894909ca1c8c3f588850ef224c439184e50ede20c2442c097012a21c44418885125a2e5c57ac68f17ea1c22442c2f1063a0c6c49289290a6e1c843358be1127920c641888630ac61c6c08c82af056e24b458989348edf0bc404b809517ea1c2c3b7864517ee209449e87790a662bd23b7c2f1012e025438587090c8a1a3c5fb893d0a661c845e68873124a1dbc18e8885172e24b25fbc66d12aa181c4a847eb8e46170c04b809501260f241e583890e8e0e6c1a28709126a24c434782b70e66220c3bc87eb10620cbc2b0822108aa1a344ac4bf58da625625f9c1a100ee01cc2d085ab0bbd2fa63ee82c697c3025c04886450cc6114c2018950979f0abc1634b99868a1a3c39c4ae781960b72567c32301a20ca255ec1c315b121d60e1861e900f201c038481581760b2a3f1c1e90c7d1dc643b87e28ec3150c05d8b990e41126604a809305e20bfc57389388343016c02c81a10b82174c2df41a19282251426f85c30af601dc0398abd129a177c5f485250ace15a43a289610aa6155449881a10ec221c43bc88250a36037424c4761812a024c3b083c912720bfc5e7476185e20c745e7893889331494049809110e61dbc40d8bbf015a043418e8bf2834303d44b089310a4a137c2e1857b11ba226449682f917c221c443987610ef21dbc412881b0a362efc06e80ad015600640d084988ec3137c43888730ef21dbc412881b159e146225fc9610eae2f5a24cc931125a109c4b0852509be236444a808710e221cc43a87790ede1dc4412881b107e146c28c84f9177e026c07483cf017a00143af87610f6620545fa83a7030a17943ab8477093212fa5fac96117e71d6c49c4be18eb62f8449c4bf1905a21043f34bef904e221c4324beb89be105c1f58519157613e25ebc95d178f2f1c4ac4abd9282251426f85c30af6024c04885e717ae2af44b089390a522fac5e7887110e61de43b7882510362efc056810f17db2f944924bcf8e9e2f3c4b24beb812602441788317022a24925e7c097012a1c84322875912ba2f2e38686b112aa19244a84abd97d225044a289610a522f5c2e1857b00b601645e5892517d6174c5f185bf0e422f3c49680bb157a03944984bcf8c8a025c04a809306ee0f2c1e3831b0e8e24a43858bce97d714a426f8be697d325044a289610a522f5c26f85c30af6016c02c894d0b821d6c49c8bcb124a2f8c5f08be790e21de44128be5979a24c25f1c30512612f8604b809501261c84322875712ba1c2c38687470e6a0f1a5e5c52909be025c0498091022a043c19082f1015a24a45df881910361de43b7882510e6146439084110c8a19ac5e54b6796ce2efa5efc64107be10442254bd781ba25044a284df0b8615ec04b809301222f5c49689610a52146c55e8825015a02ec3bc8925103221c408b84f905e20f7c390864508a62f7649e8bd98caa25525ebcbd712c203744a284df012e024c048807311ba14a428d88250ef2206443884f907be03c408b82f1063e2f625edc31917a12f6639089290c8a19ac229893c97af01cc46e80a501e52af626f8abc97ab1c8428d8bd396ca21c25e8c66b0e412f3e334895c979b039428d4bcb88a224f25e4c0e50ef2209428d4bc197820b225e3c097012a1b4c3508708978b174c3004bc389be13e25e0cb650fa52efe26f84fa951f1c6c5478720977b166c39d47ff88de15e23bbc7770ffd)) (q (ReplayFast.packedGroup 6 0x1e4e40087928fe320043f8478990821e22416c84110691ede420882c8e3721b438d479d90d61c6a3cdc8670e351e66431871a8f2b21a438d41ab8f6e06aa051c79901451e4e3ce80a28f131e6c05140718f2a01c23c3c79300e1015e3c380568ed71e2402b40058ed600123b4c76900091d9e3b38004982f193c3228657133e075c32a8a17080618ba5c9c64b17252b1e0188ac6952f00cc54b4861812621823b0c3110ec11d7e010875e912b1ac444a4abd8c9a2af25b6c52916d90a560468294852702341494185811606120c3c08b030d030600f80c0838f00840e341c9804207220f8c03303e1107601a841c87e3008c1f843ef80460fba1f9c02307e5011600e80448087007402144c1811e1302023c01d008d02fe00f80be98270c6c60b4be1812e2f825c2c02b17092e0e0158b82884b00f42124421807a1082211c03d0845102e015840a809f00dc02744dd812e137226bc09709ad136e04b84da89b3025c26c40d5804e035206bc02701ad036601380d88557025415542a9812a0aa2156c0950559066e049819a809700dc025404d806e01320cec093033903c601c80f081df00e407741f7807607da079c03901e5101e015840681b7009c06d419f8126067a0fac03b03e907e601d81f8881b00ac206440980561022207c02b081d077e01481de83bb00a40ee41db8052076a5c8c09318252b862418ae08f7300ac5c8475f8c0e1834307800503921d7c43f87b8987714dc5e64c3980ce0e1a0b1c39b02c530de0248114986b11a42b74c3388d21a2a618c6010bf606642ab4c2b88d21a12614c1930795309625a84a70e15301638284a90e192c5623484b6950b0bdc5614163962a0a9c0b18a8514552c560b18645128222c45128c25141230ac5158a8518620c8458a84d5180a1c341e383650d812c564a08a2118522c52618c94111620f0c1e48367180a30b6516874d144130ae5128163144619245154c298e9a0d9c5164c2582c619545154c1d8092045a3ebc8770fad30660a583c4844f089c1464c15880218ca608c17906792cce2728a1c90c31ce4599873a909f1a8c3528068904b08bc19d478d8f1a01c231dc45d0d09058e4e38a2b02c6282450e8533104a0bc4190831b12e626b407282af0c761c82412ca2b02c628246088a21143a14cc4e3894111623054516874b14520a9c1e183c906c206644d68973055e0be439080e50c7718ec43c887110c2222c512884f104a302260ac36707860a8460a4c11945625042f087570e9a28a451682a706ce0f0c1908b149813105c604435d8b861d2213bc27704ea0b9a05bc0b706ba0b220a4c1490591303e38c82ea8f17015c41c878a981b139428c4b638afe287a597c56f090e1c323eac705091a1c2a0b1c1fb074e271c21387d505e228ac19089730636058c4d647df832e0f1a3d6c6071445058e157832b127e22bc47d863b143a14dc072872110f221c443d88611116210442787df104a1eb417582e904e628946108c0908361064597816316c52cbe07e80f9008e02bc3be87638ec6001258acc1d078d18ee36587490b862874512853701ca1c84438888b0fbe2094175863b0a3d1f564e38941116228746068671182e26b41578c0f12e60bdc58a82a1145614dc3908873110e1f54597834506ca0b1c03481b5080218ba597c9c7143a303c4b980e5181a305c4d682f7055e19c458a82a1145614dc390887111161f7c17581e10536250445883c5067a0cec0c1814b165e01a410d8401039a18ac354823a962b271c6068c17135a303c4b982f7143a039433883c307920d140c18b1514562cbe29b8721165e3092607c9c7181a305c4d682af0ce2250445880491456303c17c872110e6221c3ea8c1105360a8460c8069080218ac31786a9036a073411d82c7068a0cea60cc36503260f12608c3c31832087a606c9c7143a25044588c0d12e603945158537060a1c84439887110f6221c44588410faa1f7c3d68c11054e0a845148c2d0e9628b41b38c1597e61cea401c881100530464e383c307920d141b08183135a309415782c7182a0baa606c8b1145630a41538a29185601246068c10981f01244588a77181a303a617c3670e7130a651580491446271c50e83a7065624fc47d83c307920d141b08199135a0abc53b82f918521c8260ac1b5182930b65158c2b8eae2882606c5510332045c60683c4985321cc43c8871110e218444587d5109e1f7c16381b5043e085433981e1144a28a417582e70c0e03a460f863e984f01240864b15855e087c10e81b503c20b1c58a82ea984b00fc024897301ca0c1407e4c0d814a3032611c255067530860f6860f0c7d307e36686cf16c701c45b18394983b304c19e4c1b846e0cea60cc345036a0b1a60bc1d716ad30560f08214980b13540cb8c04982705b40a5819c982301240cc85510229303e5158a1d0a4629dc29b897300922dca604cc090c7930361b0836501b1302e2728a1e98131c5428e4c0789aa1c2a602c6c10e19300e200862a969f0d0c19d814f15611b0635a8b4e8d7f1afc03386c09803019403186c297ff15cc2b78265029e2b440344bfd81ca14d428e4bfb850a08ea5fcc5b50b6601a25f9c5af0b6201a25f7c06500ce0e025f6c2db05ae056406b4be1891a135a5c9c60717252f7617d82b707160b9a5e5c88709c22196432871a8fe7) (ReplayFast.packedGroup 6 0x346600780110071345e2a485351475345626986049a270a941e34d1189c2158a687c61d08fa187a686c2a50e11342e0cc83c4959b2b341644d098a523262683c65b133134163ba879c972b06642ff430986122e52681c4df1321340625184d899ff18344194cfd84ca0e02219c43307ae102267dc5970a1933e62d8873a99ef17fc30284a709b133be63885b119dd2c6e56287948d771aec58d4ca19942070c4a74ced99d629144648b7c99d733ac3538029005618c20d0c1a119d933d6013802b116216ac28941a18126025c0d0860499e716ac2864cf1880a1362677cc71156a0de45f94ced8126025c3014295806a00c428e426b8ef60112103c207040609ac14a4ceb95da0dec5c54ce98b0213e2673c0bb09f933962a58597196d338e29684170c7a1c5428c4ce183d2318a0f1c60f03c618fa66fc3d90906102266ec4170855336e3bf805699b333342154cd789c213e266ac0ad0a2109b6136820499a70c345ca4cd18806143a667c4e70a3133365b288089997137c28c44a5894a136a3dac7b50add332634f862a998f18c4662c8e10d151ed60bc8576830b06143c387b49547053405380d4869b2a8c631414985620d340a44cc3836e0b2a5b1c6a70c6124b634d88da906f120426b443187ce10c20b2c92d001a0044007886a824f16345b140a182ca028409342718c0e193430f422584e208922cac5950ed620da660c00f10c532fe0078876997b068c12282248137026c274851a914b007c00e88a501f532ee23184d69973100c3194cb78806142263fc87518fe32d60db8aa699670ff428444e389c602d427d4cb1955e1e52657c49f0a3130fe2d087370e7630fc5ff4cad868a1cea655c73b0e721af455b4ca98cda1c120d8c1b104713276022820296f332743568b78994f1e64421861c994b2b1430e4ca392c2234464e8b790d5a29b2650c089011a081a137c26f04ea08021eac3d51065327e27c83df0c611dbe3b78950993b169c5bd4c9b845a1a1a64cc4df0a35325e26f879a992b0ac41a68c93817a0b22648c173078d323e008800d007532363558630987f0dec5848ad1092215dc61f851097ff1cec5ff8736991712b45704c3f814e30fa644c60f1529321e1878c7f856231fa278c2cb0e2a13c430f47ab901a1eaa583c0bb160e2e7e29e8b9e89db13b43b34c8592a6243c3c24c8389d620ca640c1e703c62a525c6cb8d09ad31fe1a581bf058d31f63538c7d17f21cda63ec6bd0e72098412b86310d0e1a2c1fe84af171131ee468896118ee29b263cc123154d31de63885b50b661ab4584873898eb293451985c5148131ce24b878c92932524008800d001e21021f8c3f1000a2012638c7370e760dec3564c6f8b160fb427c4c6d90e631ae303883298d326c42e289ae98cf319c18a830b130d319e4c6830f135131966328303061e2692632c98705f22622183c347060d318e15b82e698c308a43444c5f94aa15fc5244c5d846e2d3a62dc0d306ea0b6228fc0e50a3d316662c8989063225aa62cc3050606259a62bc3190082081a62ac1730339314e3608069080a18c2628c285051206ca627c237109e1a1a626c84f0d09312e04184ad0d1a239411c4c498e4a27aa623c4b1095a0f72622c4b10849310e3918a44988329442bf8a44987f05e409d4c3d987a29aa488c029004e0b6a484c9111211197e0be80f28123197c3348a5e809f024402743138626262417e896686270c4c17d896a987b1a4452d4beb939e23c44d24aff92ee03944e54911922228c429b8978924316f4284491d8a1e056c28448ed8342167c47649198e461c944f1491584a61a1a488c52f0a8e25d2486c87f0a5e2242484ca55147614c44c14905936626bc29789bc9203019409d48fd9066190447cc51705d523d631888e1835e2382478c1c315c523b62b385a311ca01a2183c2b1060e070c16348e988d60f72472c68504b21a32470c25503b52376546840508da1a1246dc1c115b123563268afe9173149c5f54019919a0062448c8b511b52236458888c911722ac4454887914e221a440c8d5110121fe45e887e90ef234443b486f919221ba436c8ad10d921ae451886a90d322744344867918a219a432c8c110c9218e44f886290b322a442c484191722102042c899010920e644c8838906b225c41a4037804a00da016c88f00591fee00d87fa809f0094027404b804a012a026c0250099011604480448087022402140478112011a022c02f0089010e0178042808f00bc023408591220212008c0110109003e0078084801b003404240199232006246dc9010031223647e8018911723d400c488791da0062440c921003121fe484801890ef247400c486f922a0062436c8f9003121ae474801890d3238400c486792220062432c90d0031218e472801890b323c400c4841920a006241cc8dd003120d646d801880f701ec00c407980f2006201ec03d003100ee01d8018806f00dc00c402d805a00623fdc88d003101f603e8018807300e400c40058ff60012038c83900e11e1e42c87868ed721643b5476990b21da23e8c8590fa11ef642c87bc8f0321643c0476790de1d9a3ddc86f0f751e8643787a08eff21bc3bf4811910220423e5c8810f951f2643f87c88f3721dc3cd4833910e2192051c8870145200644388328fdb221c3f6479991161e620d5c88b0355))) (q (q (ReplayFast.packedGroup 6 0x20845d0486b868a0d6439d888090b703ec5d782ea8f4b06fc3b243af805600a4322862e865b027409242e58b561e920d5c607126903be16d83af05b9018600380090016018444088a7119221dc6c08ce310ce22d432f8d710e4221c45b28d5f0b86002c00480070ba621042728bcd173622746bc886c80e3016c1754061914e01846c088d080c3001c005800910ee0024003800b119222d42e188a700c221a46b880710f6e21ec671872080e303940158027001600240038bcd1a1201c2030c009000e002c6c1886b114e23242e180ef0056009c6c48ce310ce311445a865f1ae21c84439887910e22ce45578b651ab235fc04282691ade0182038c4e51ad901865b282af074e225c447802b004a002c004801b00c2001c28d8519173603a407382e5083621b46a4878700e235e4610860f0ff2216c4198395065a1b440d586e3036e06f426d889f118219c42264d7f8012001c0058d8310d60abc2e18897111e01740138025003601840b0818d0bb217746bf810f021a146c28c8b9b0642039c43688630a9e16e439d834506ce0b1c45481b71b1535662e1805d00560094005800900c2001c25385db0bae21042728b9b10da112c2a785b90e760d9c6ac4d898012001c0058d8310d60abc2e18897111e009400580090036001c0148ce310ce22d46b8872110e22a845b282e705d207840f781e903da03a40738d49113e146419082151afe139c14d8085092e2a5a464c0ef114e009c012800b0012001c01488c910d60abc3a48389073a0e7c43b88b501e63604671886703f235c4390887115420b9c17481e901ca227c44e8321042a0ee40864d8589c236126b0c0e90a352326013802905b60b741d7874881df229c013800b0012001c014887701de228c45a8ce31b020b6c16e8d7110ce0c6c18e836110c621a445481e901ca0adc3908871027f2a8417540ef8016002400388910016002400388a71192358443b807f004a00a4077813f0c8a361c466886703f2195c44f82a70431361e322802b0052196c5c04ce3801600240038d8710cd04fe004800b000e21dc48682f9055e0e7c0b086cb112e223c02e801b00c21c84439887910e22c045578aa116ca338c458813f0af616e43b084e30bba22740c68867184236346c481809b1b30840c68161112e223c01380250016002400d800702ea04dc08688a90642218c0f4864318c6362e1c88d48827f00240058007121a1c844388b6510e62ce445e839f010201746af88810e6e1cec1a28367059202ec44e818d1b161ed4420813f0b8a146c06e87410301362e00580610cfa11ba671c16119c535ee3ab801899c71b2c5dd88c500160024003887705f22434390887116ca21e455788bd112e006c6108d7b113a153c4568ce3082e171c28e863d0c8618345634d7b90f62cb44388b6515420024005800710ee243445e82f9055e225c447801b01ea03945e6855904e60bac28e85c7084e07a46a4878d015e1dec02380fa81df229c4648d6100160024003887705f20e7c36585d910ce361c6b8872110e22d94077888d177615342a58869115a105c5fe40ef914e0be43908879155e30844388b65154221ec0c882af02c2225c447800b0012006c0038d8b1af621a407780e501760604139851d02321e246a44d7b804e00942a888ad082e147432180dd03d235ec0864d8b85f21c844388b65154221cc58082af112e223c0138025003617fc2bd876109c622740878d8981ba09cc6a4851c9ae300ac013800b0012001c29185291ae1361e01580290c8a19245c04d85817634826b0c02b004e002c004800710ee22d426f8d609aff002c00480070bba35fa6abc79910e123264648d569b07009c014837705b9360617882f91222228a6bfc84109ca22d26bec361067509fe13f82aa9af70c8444f4d79804e00940cc8551021d35de2948bbe9aeb11dc23c8bc29ae70c8462a4d01833217fc30085511a0135c6287888c9adf139426f8d6d908222342d085109ad71d3c4404613960220cc30984f89ad313942b04d6783320f226b2c4d508a5358e36d86d901093586272888d108214442d085971102357e3a688bc9abb18243058aaa89ff208427f4bc189be14ac05d8bc11799356e3508684894b113c252845291931b7c4644d59989623226abc0850dba23226aac3ed07ca2a9a6a9c75100312aee29284df179a2aec5cf4d51895a15da6a7c6ab0d5201a26a6c1e90c1a0bac07387669a97034416c49398a3a24e4320484b909610ba666c4170a6a01045fe8ccd085d352620c841b1529351e1be837f00d12b7639c873706fa0dfc56e4b698e721cdc316815d16d1350e1b783711a85351602d871a9a872fe403484910e6d339e26f852b19cd350634f87029a7f137c29580bb104213f269ec3d7084934ee26a86049a7314ac5d04387867a0d0c12b83869a6f0cf412b83429a6b0abc3238607157a23540f4884306b22b7c550863f05d60b9c0b48c1e9a67075c3164d318c3a34be38b82c682e705cc0cd4d2d8f1e1c9c4f24d2b87d6138458dcb1b0c3534a60eb86ab0d520b5c16d815900d1349e392878f13c934964a6800f001a21fa552c1bd1549348e30582b3106534861a7858305922c1427d4d1f863a2d5a139c2e904e60baa68ec0af056a0b2258ec50d0a1e057458e4ad798b62b5a68dc049089d189631286270929) (ReplayFast.packedGroup 6 0x211a56ec3cf199d001e0038adc963b001c6a14ad7800e2b5a58cc0071a8d2c260038d188d77001c35d4ad5800e353a55ac00715692b260038c769573001c6944ab7800e2da2558c00716392ab60038bfe954b001c6554911800e2de2476c007191d23460038c3e919b001c62948c5800e31c2460c00718f922f60038c4e916b001c62e407b800e01ea458c007189922b600388ec80f3001c03c4039800e00e203ec00700f900ee003803a807b001c01e4861800e2182455c00717f11b0600386c09153001c5f948a7800e2d3a427c007109d228e0038bec913f001c5c7489d800e2e1a44cc0071685225e0038b18912b001c5be488f800e2e2a435c0071611218e0038b7e9083001c55b4839800e2b52034c00700d1208e0038ab08d5b001c35647cf800e2ab23d2c09701262f123bfc2f51a69197e2a780d4893b153c087449b890611b223cc4050a2110c62d587368827095411c43af82a60f1a1d5c15703390e3e1bb873910de21dc3508019071e001c350801910721abc5f9875710fd0d560038cee84970fb41f28aa48383181c0e0835504de092a1c7c74b0eb222045a6888a86af147424e851a86ab2b6446d835484973204549820104961d92137c1e704de18fa07cc51b075e03e20e0c1c106ab06e455342e5855e221a0dbcb6b09f9018637986008087038c2e68c9880570f8c304861e80531dec021402789ca171428d402589be147200dc74b0031002e2b78009896a1a12003c00b0012001c43b801b1182104c4668061115600ac014874f11021ac4318401b86ae229c0058009000e21dc172852306aa006c45180611156009c014874f0eb60b6c44088bd075622a4012889d063e154443181b70e4221c45508ce110cd0096453801b1146001c004800b10ee0184455874f11020eac45482b706ae0b942918355004a22b4330872110e22a841c782e8804b009c014801b11460b6c03080f50652229c0038009001621dc455874f11020eac45482b70eb622f420988cd06ae0b9429183550056009426a854b0ce622d422688b101ca104426f82e917e21472209c00b0012001c43b80610eb222aa1abc00b0012001c1ab43af83062e8a172c01b1146018445588a70016002400382e5056e21641d588810e9e23421d5c02700520db416e42e58016002400382e506af21dc453806111560e2c42c801b1146009c01482dd06da35aa172c8d10036228c013802906aa0b7403088ab113200ac0058009000e1d6c3a78759117a22044668cf506ae0eac390864505ca227c5d788c1112a18ca1d5c355000e002400580270052006c45182db114e21c455082e905ce219c0f4889f063e21a41c7c0e511210d5e0058009000e14a444843558036228c178891085cb198c1d788c0852713842c184fa80bf037402f401b80362e8445e41bf8f76072200dc0070016002400d889083771d6400c405d846a2ae200dc8231162229c172889d055e018445582f30016002400388770a5201742a881b70e4221c4550808500360e3417381ef1189021615782f3071e03a4174401b80c222ac45382f3055e208c458800b0012001c43b852905ca227402e8551036e1c844398b39048e21c45b28879101a22b426f82c1112e223c0138025010a1df454984150a32147424d80dd01ce10ac21783e707c2010c0fd8323021a17d400d886b058d006e44b888f003606fc65a408580c222ac45382f3055e208c458800b0012001c43b852905ca227402e8551036e1c844398b39048e21c45b28879101a22b426f8897111e006c042877b0efe1e3420a85190a3a126c073842b07ce0f8402b876306aa06ec163424786ae324a042c5290e4221cc58088970016002400d8007010a0d141ac835511021d941f38ac9178506de456802b005219143308b80810b14a4390887310f22ce440682c9058e02d444b888f0036091c3b181b70376010c0424247912e006c1f08413178610ac21684790f4a010a042c7651aea10c202fc183021d0176160806105ca22741d5832303f6208c458800b0012001c43b852909be229c15788ab05e61d643a788cd11022104456865f0306063c6b18c450712219c671872110e621c443e8b3915421ddc17482e701d207bc02e873b0e7215ec34786b11726230202ec389058222ac44b888f00be01741a28381058e0eb41d082470526021463987ce988b002c00480070e92338c2e1886717771c845e98b9a8cbf009c0128009000e00a408780f30cbe01fc0bd86030e9207e437b86fb04312ebe0058009000e361c33088cd108221b2566c87116ca21e44068417173610ac2e184b90bf5210601580250ce63592411c2e5113a15345dd43ab804e00940038113022e05bc07942e580c222ac45382f3055e002c004800710ee0b942bd88ab0056009c0058009000e1d3c4408cad19c6144445a88b10a5202ec566872085cb002c004800710ee229c160806101ea0c9415788ab05e6009401482e5116202ec2a18baf108213843b084fb0c8a20644118aa10fba0b2416583ab05ce07840fe821b113d2ebe00380090016018445588a705e60abc43b82e511621d3c4408ba1117a2ef41a2882111210b965d088bd00160024003887700c222ac1728d6a9743002c004800710ee01843ad88aa9193171461d442989be14ac05d8d3f05921f4c3ed8b65165a10a2410c0bb0a56)) (q (ReplayFast.packedGroup 6 0xb2c24f816904920ea40a3878d06bd336666c851c9b0f1434288854b0811360e02c85a90b5a01a26bac52d173535c62cf85769adb01645d18d830d4e1cd435686af02a2056c2da85b11ae235b419e834105ba0bc411b81b503ba0c6c18f83890f1e1a84353868f14f61c3c6ba861d14be1d6c4fe4d75958a21e44218aa10e2629dc39089d714762b0c4c14d7180b22e8c6c186ad0b621a846ba8d6f1ae227943ab89ee9b0b1a2c34282850471360e02c8d750e720db45d1837d115227941bb89db1ade2c6424286850da61d746b84d7f80b2003c006801110b135d602c8ba31ade1c9c6ba837706fa2c640ae89f9115212146bf8a3e9b031d0c3424d7f80b21d7452386d3116135e614182389aeb01643938ba31ade0cac39c8ab50d4216c46b88a3f0eae29226b8c9ed0e4e291a6b7c0590b4a169c58c8ab4974701645d187369adb01641b68ab50e7635ae0ad82d89acb01643588c03156d358e02c8403196e18ac317891d0926098c0344d5f83d2196432044ab89560f6c2364793802e119c11d411b80b2118c034859d025615ca059c7650ec602cc08d879297eb05d45fa4d5982a6066a6a8c53f0cc20fac2154d4f829618025e0c673178135260248c809a8f0c144d24bcb856e1c9c5e54d438332180a196c5650ac2059c1964d3f8ce61c3269ac2990e1134c61cf839d02c934a615283ca9a4301643828703054a134c454886b0e7d346634784b90e0520de251883699eb03b403c4cef84a60aa2671c0590be2065c4278708896312c43f94ce184c20cea667c3eb0a4e137c3038b9b104e330e4228b010c361cb427c4cb587ae2e0a656c3b70c05321626f85271725269e4d382b71349315e242846e97630bcc5d84beb97d62622625c17b07492fde2bc856f02a204ea5fac0a902752c2602c800d16112f96303881c824f049c5108583147d2f8e3dc85790ade054424785c0810f0f7c043483189be149449a871b0836106402d8830897b149426f8647082e0fac25e8cd9173503e615784df01ca02ec29582f715861f843f38b01165a1edc27d857b01f12f6602c800f002200344404bd7884a113c228848908192f3e024821e9783012410e4bad851223b602c88ec8eff1a443bf4a8589c22eb22ddc2af150916de02c814d00d1092e2db80650b750086010824a977300d46a44bad8562348257ac2b11b092a1617b8bc0830b022c0c248c391863212021c52b0085259625a8c4a925b19ac62b42818c9a24b20d8c2810361104e0d7841290cf0164007800d0022219a445c059001e0034008888a8fe701643f948ed801e23b24b0c1b507be18ca4aec873167221d24aac4030a21254615b82ea929b0bcc5e74945815e0b2a4a0c0bb05ee0b2249ec0d112530c7c16d485380e2214a492c1af03b9236e11b868691b30e2c5dc48a3863e153c0688c1c8343211459c8d3080b306844b28059114625320d0c1a117ad228e3a68960834306844b047e9802606b445147a5802e10322c8c2af05d5068602c88d8812f0abc54240958c0e18fa049c6950f0501de10f821d035a077a03ac6a10e6d01ce13a8a9280b3016404a8941012e024c03a807300ee0684291854d0a9625844928945127a2f8c5ec872110e22d943d286011292170c2728be480b302544a0859700b112662c883e709f1025624c896512c202543a5895c812b25543f488db0342154449e89450a462fd404a47e98932259404b80930af632b43004095812a025c384868f09be2e4c3f4895091b72554492849912ca25845f1874b12ba251427781a10aae14ac03a807300ee32d4322866d17ee19cc3908951125221cc57a884516022b6430d88db03720f941f68bad05262efc4a4857b0f4932d624c896512c21d2c4ae84ef0342155c04a8bf5180d20ee37386428b9f1db441d85ce995f12846574c9d83a20b725f3c0d705b92eee0da8ad88edf11ac2b7449999861dbc4b0895509322514039807500ee32d43d2894909ca025c04986010b8606842918be70a9a152c492893d17c62eea5f3c9550c0e2514039807500ee32d43d2894909ca2584661868f012e024c30085c30342148c4a08be70aa224f45cd8c9d17392f9e4aa896109322514039807500ee32d43d2894909ca025c04986010b860684291892517c62f9c3904cc38e6e32d62cd8058995b01d403980770b1a160c4a685d3129132ae09c857695eb025c04a8af4993b21144134c9390661f845614c8f8566330a640c117022a02940794c7d81a2143263bc4511a7a114a639c2a70e0931c61bd86ac98bb0db419d48f98e3223e2629c87115421c4c17580e701ca0b9c0b4870f10f22abc3b9863f082e09dc6a4878d03721dec64e4c4f846e1a2a5ffc2db05ae05645ff4c4d85ae31161b4836b00d130fe16d82d70c5a18bc0ac849117ff09940344bf9867a0d0c0ae825700d113b6249815d00d113ae27584ec97e7052c09e4bed976a16c44548899178b0dbc39c4bb58e761cdc1b88898975f138429f8a8e97471ab41bf873a974313542a585fa971f1a645da49319262003c0068011110d2e2e153870c970f008c01086208c2b18546974b818196034c09e4b7f9aa215ca434c925001e0044006886883570abc0d54b7d855e0bcc1734b7982b203525b5cb6905ce0ba40f480e512f92da651a8ce113c12d3e2208b8496871c9c419484787d6) (ReplayFast.packedGroup 6 0x3c14187f30ae2189c0d94e5182fe393e0bb85729c9b09f414587088ae315d403f8571002e004c70b813b047a0194724cda1081115c60e78e2d0ae1391e11881b29c5b0e841d1800e8bab0e840074571839e38b421e84411c8e189c336857115c215d400785d51c6915d614582830d0d15c62ba857102fe3922725c5d31c4d15c62b8812b1c93003c3f982830365391e00b840d0f7201942ba4e458e12389a716c017080e019424185758aea2dfe0bf81770ae115d6009813b0aed08f60a6813a84172a0c50c8a3b0a5a29520e7c575039e020c04080130bb62a7c2b78b7f08b604ec031814d029e052c11e820b1b4311042864b5585622d52105c0170812189c716867b0366083410583cb074915d600b8da10aea116c25184ad080e110433685fb1c69390e2948a369c8328a426f8a389c7f278426f89de8aeb36840e78081002e004c2ed8575027601940a7814b0e7a101c220843d0cda17f47134da1839e020400b8013081a1ee4032813b0aeb176c2ba41cf810636845bf8339039e189c716c66f03ed073e71681cf1b41352e1da8708959f0c746a541cf96fe04c404080170bb62a7422d84a30812110422186730bf601a41cd819f0a1a2b3c6408aa3039e3132716cda11c7e19b42ed86d91c5938fe3dc8a9c9c7b29d452b875b140d0926530891f12c629a44d189d9137e0abc1244e3b882e285271cc0e512fd38de5ac8a5a83ef07dc0d94e358e6e389a719c2d705ba0c7c06b4e2b96a6389a6d0c5db1b4238aa718c7530ea227ea6d0ce3108b63682718c575066a1cf2715ce2b0c4e38c45bf8403080a0ce419a81310cf606cc034820b04cd38c671586270bb6020c718867103ee06cc19c85729c630e6c00b84070906313c717ca6f0f8e29b2716c017080e120c2448421096d38ae2ed8675087a1104714c5fb1c4f2c0c5398a750eae295a2eac5d502e217f2712c43b0912101a711ca9705cd388603484631161387e0bd8175068502a60ba80a901e5387653485831485203e20b84df0856203c3ce4e1b80ca019c1c24e198cda2d2a67cc39107262a4a629c1d706360b7a447ccf9111d2cde1888b36900f12242478604883b07a443c8aaf012a127c4388aa10e26314c17582e704ee10740b488069c2f2dfc57085769c2b168455287370d4e1aec0a781591c272dfc2bb8ae10a210aa6384870304f2094c33782a89c232f0c27c84e1145d371e0348dc31b8d383e31e8afd0e412dc626a8b709c1b25ac29b89c89c1713942e2852f0a31382601f842e9c0f074c16f4e058e962762701c75713a938063a589d49bff1d644e14c79823a31e26fec7370e760dec35d4df79bee29a26fdc50f123a03526fcc29b042937de3a68a4e9beb00444374df38a8614fc4b84df198aa0f1a6f7c86b0e7d37b61bd888e9bd709f438447bb8f76015a6f4c74b14712246008800d001e22426f3c75b1115375e6eb89f69bcb1d3c53446698cd2266a6f1c75913fd37863a58a689bbf01a420285089bbb1d3c51e4ddb84b60aaa6ecc54d1b0614326ebc75b146137563ac8a389ba727fc3ad8a4e8237175408d4dd1864206640884dcf8c920be43904dcd892637266e483c702ae01a46e5c25906753726249825f00d2054419e4dc58e6a37126e3c0cd05b1371616c80cd1131370e1ba837300d1370624880689b7f15cc2b7813108c601a26dec5ab0e7536ee18b896f05fe25aa18bc317060a270a0b9c60502e617ea6d5c89f1b5636e639c87371b6f16cc58c4db584ae08f26d9c5ad109d36961108da49b6308843434daf83960b5a6d6c73b0e6e36ae35b8b189b5328f43a789f69b4f08cc0074da58fde0cba6d1c36506c601a26d0c73d1b3f0dc41b780689b3b1cec39b83710d75366e16b8acf05b936665c082dc9b2f365c4cc865714b1365e3248663133536565308663134531c652a857d1491016602c8c7089db01642764bf980b22fe2626c05918992fb602c8bec976b01645da4c3f80b230fa1aac05906a9001e02c8006963b016458e4b1980b22c6235dc0590d7533b602c8cec95ab016456a4ab580b22ad2564c059159133ae02c8cea9573016455c4ab780b22ada558c05915612ab602c8aac954b0164552491180b22442468c05911a1233602c88cc918b016446248c180b2230245ec059117922d602c88b491630164458400f80b2003a006c0590019004602c80109157016445546c180b21b02454c0591151229e02c88a6909f0164427495980b2256244fc059113d227602c889c9133016444c489780b2225a44ac0591129223e02c888e90d70164435486380b2218a420c059108120e602c883880970164025404d80b20132034c05900d1208e02c88228d5b016435647cf80b21f3a128c649038a2b6412882c69b27181c324861a9b2301642d1859f00d1363e27285c5173522162998884870703441c14d8d84c60b7265fc059002232fa5cbc0590bb617745cb4d338b8a28ea5ffc05903ae34cc317849117fd311656f8aa11abe1c5c1754ad780b231121c1c0591a960b6c56b826102ba0e0a6c5c26504c60b7a6c4c0cd063a0b62660c0590d5a1a1a608c05900223302581cb030e961d345294b0394aa1d4453847c78e961d3c50143a982fe30421afcb0304e1092617a81e90c9a181c0e1861f1086212456f8aa10f8e1f7404a864105ce0bac1378201058e)))) (q (q (q (ReplayFast.packedGroup 6 0xe841cd8e75002215e419c833504ce0ab410987431c6612dc07989b901b217cc2fb810f14fa1d4c5168a75147a37cc1db4c35969e073c24780db12ca0f641eb8d5318660ff41d08c350022129c266857902a217026a9c3d90d1615d454683390af205fc6a94b4f839e036c71e8b4e9d0b0edc6eb4b4f81b62d3c741c39b1bd53a065398759140d39d61d085db002134c64e782f913692d3e0e78b4f1a613926117868a9c7b2f144204d3181b625941ec83d70ae230d61d083a30022176c36c84b6986705fc73a4965839e25945a7c5970b42036c1cd8b158eaa38f2552c5db0dba2c523aacaa5140a1d5452a4aa58e9a1d3c4fd486f845621ba4b2c1cf17062e143368671087a189c07c80db0c8a123c2bd83df12ca174c2cd839b154a1d4c5168a3d14ea14a463283b6954b0e6c56b8c4d05ba0ca4082860292cb2e0c713874790820dbc55240f98a022d3a06dc0db039e03e42b387470d0903e606d89650c4e073c2478d79186a16742cb8b85169e10f403485751d0239242ba8389074a30cc6a18d8108d234c44988891001a21a407c888c9d0339241d28dc31cdf32b416b4e4982e2180a61ac1cf01b635e44b28c35080616846c88e490cde389a724c0db0cf61b4c342868708d2094c7244c3581b625940e78645170a19c43368575091e15ec61a839f112a17040a8857908d239ba73ec74d17b130d661a8e269beb0c541db4d79802a11ac6bc44ff8b3a01a206dc745039e39f406d430d945627bc4d08983137a02ec18682b109fd33760ad815d05b9036e06d8cdd1bea073a73bc9e101ca25b2726cdc318a533760e7896501b639d42d085070806165c313838907be1914337820b1c9a12e47298083074a03bc5368c650e4221e4438880d15422da473b874d143633745344e77941e33745274e4d9b2239341ce8e791ced393673a8e4d0749036e4b28627039e19145c28b4f087a19c433680da9cff150c294897481b715ec06d859b1c5f225461aca7707be001c61a8e2f1c9f2954538875d140938be6eb8c67076d30d65148a210eba27d21dbc7eb1785036e713859d186a39d411e857915c2020c1d2860303320edc1d982d701b537ae6f587538f8e29c43a98a04986b389c2bd83890c0638bc1db819907660b7c61a8e29145a28f44ec89bf01f22612714c74b145226047208761137537ae5038a750eb229ca61aca2b1476275c4de80f9130525960e78c351bd605fc2b38e2912ca2a346a9c4b50021259661a81cf1bd6159c714817f12ca3644619848f081210f472785a10b2e05fc2ed8d529c9f05fc3a38d0d074925965c1801712ca0042619c22d1866003a6f5c1cf1c9e37ac6fa4d5397b200346a98d249beb16842cb8e269bd7073c61a8df5087a123c3698a8d081a141c6c88c9b1a1a37ac1d28c4b02ee02ac03c431398ce0c4c5024deb8da637aa737cbd9001a34943a68cbe9c8b370c16c4df5891e337c6fa8408986b073c61a85a10b2e39bc2ed8e530bb61d1c0bf8e451cab00440078e549cdf073c7378e7d802a0f646bc4e6f986a39d40e78d910b42165c2478409087a39bc73b83a51cf2389a73dca570a5e28f273cc6d91a1939de73a8ae1001a35e273ac08102ee2b842bc4e6f839e30d421e85a10b2e0a2c7224e6d9bae1c8443988451602187c5e18a22986b073c5c187b91869393e3dc8b831beb00546bcc9010af130d600a89010e8a15e2480c15102ee04ea0e7cdf5039e1d146df822f0e861a1a3a8cad705b9073e39b89011c9e0ff40e784031ca237d42ba84050ea2259400688811c9e39446fa89010aea073c1fe8403080a1d444b2800d0e8e174c3438e531a4a08e412987091aa51d462ba8573186a04ec031814f029635e439e8687110230d42b784690da6136400c86010ea23492727cdf5120215d40e78e4f02fe2594008800d1cda19b400c8e6f0e6e2f62737c17f001a1d2c65f4e4f9bea24042ba81cf0ede39b43368e4f186a1cdc7374c35986a0032737c881003621da736ce311cda101a480c7371cde37d47288a9f17b2073c6fa89011ca239bc54f8011001a36842e98e7390ee0044738c74d1a4936862b7857319be08f46d04e6f8aea37d25bfc9cf060a25ea480c7b916fe38a448089650add24063dc89010aed39b60338d849c530a2c3424df59bea38a2735ce17027221ba734c74f17b138a639b8e2895cf370c5734e618a6614a45044e3189060f642034e299cc238c431381cf073a08fc7148403080a385c3a187450ade2b842518e5f025e01a4686867b0542099c1d98e678c02389a714c7450ade2b8424183d90946101c220866d1c512da64e48b69132522966e182dc9137229444d4e618e8a3982732cbd91a4a1d345cb4e4584fa3912731c4d90c0139862b9856f02ee2b8404183a49c6338c46fac1cf1c2e04e472f8e5107422a746fa4e5f95c20f6403e4e318e6e38c272ec2f913a5396e2f687089caf2b842b74e499ca61c22718c1cf1c2e05dc72485db0e8e174c7298e5704fa0e743848a6f1c6229aa72cc31f05b1394e21e848909ad39267298e1702ee08f42b7848307b23922544c00d003129f653e89d705e6281253eca7d15112406008800d1202103272bc0111cab00344374e538f721d142b7423d814e08f2624cc4914dd175650a853f144d15c621e8489081d073e2b881cf1ca217522b8c1cf1ca2) (ReplayFast.packedGroup 6 0x15b660d856d195621dc440874d0ba621fa2b6c56d0679002e00582130da6174c3438e53045e38841b28eb6853b1b4c343422b9c56353c10980db1c2e04dc723829d0cf208ac21e85db0ba6003c6b88bb516290a763398cdf153a003c36d823103e60a74146422b8426036c735822b19c231426a7c6271c56391c3378c50894f129c25a870898a3084c6a78e870bb6174c7298c509d0f15bc7358ae10456020c0fb4e6b8ade15cc241813100d1391e06d8ea50ade38d62e98e349c5739ac1094e29842636fc68fc36f0e792db674389a2915f2db44574c239d5227225a9c23706851eee10980db0f762d4c24785071b222f9e56b8c230ea12d4e1098b530f762f9c22085051c52337c6558d1f1c5538be1b08ace9c5719e471581cb1c8d38ae33c85f31629347e3dd821317ce11042828d1f1c53189c202875097cf38ac3dd850d0196084c5a98e4704261eec06d8b5318fa143406980cb1c562f9c714848307fe013433c87b51c4e2a7475e4be79c4e189c20288cd15ae2f9a715c7bb0426036c2868e2b1c5e347e66f8d1e9d7b072c007823103e60a7419d82d1042938be28680cb01a60ffc7144e2b8196034c2028e2995ae01a45f3ce2906751eee10980db0f76123c5c18b8515ae0cf409c8e2e8f772f9c220855301b6084c3dd8d1f8ba615ba628c00f1a3e314413d870897cf036c10987bb16a632ac5f38e2b1c8e2a746a7800f04620cec1b08b1497932f244384e4790ee22043a6887e9c572f9c715821297cf2f9c2b88e5e9a3f391c0074be78426036c3dd8b531d7a32ac313866d080e01945f38d1e9d83284c2998a349a3f19b420384891cbe2c525f3c3611a3e2f9a75fc6d31c413af610980db0f7632ac5a98e2f080e12247138e5f8ba617ea717c62708022b5c3a8833b067a16dc714c22f10dd1eee24187b915ae189c19d833d0ea204e42db822f0456397a11fc9651c2e2b84040823c8427084c3dd823f0b422e1433686710b3615ec3228e2e877f2c045e1423f8f76123c109862701b60efc71485a30a0e36447138b150cde3a0436d86d30db208fc75282571d1a2e5c2bc8c3503ee04d443b4e8d94a22f763a68a6e914b07a45ee423f854a0f1c1e18267114a08fc0c683269d0334343a484a71ca508fe36d86d30db2003c11f4e29970a19b471343bf8f7603e42bd82130c4e036c1ef86450b2e174c5c2843d0ce219b41df89ef14ea299c4d08a2b14761d4c6a189d70a56260c0f482b717860394180813f10310efe247859d00d2165c2e9857b07be180c3a487c71a8606442958c590e4221cc58087c51b860b7416b823d077e15e41338683169d1f1671487c48f8f1f1c7404e0f882e383a68bce8d1a2e14dc50543bb85b60eec16e4ebb864e0f2275cc5f1078d3ade15486869d67033c6ec400b88d2002a004c46900113a5e12e83848f771cdc3dd4e7f949e2d745074e65946a2f344be452b9cca28ec515852b1305399673f8a1d0a6e25ca112c333044a0cc272bc7251d2d1eee3dd85dd0426353c72b807f0102189c3da8573090605b409a8e9300f21a0c0fb867109b2399a72bc5dd0102395a6a7c5dd01021ed42b9848315c21b4c74947bb8426036c3dd8405080639942e985730ade3ac47598a9f09b23ad46a7813a9d6b00340978e9b9d3601a2759c5d31d4a15ba758c5d31d4a3abe36987489ccb399471348a195e62282732ce65153e394c10986d31d5b3a54343870905520a9414f82389ccb39947134c19829e3062732c0db162a3a942b785db1ca61d04384829f1cc93aae4f089c913ee0e2c5b44ea9938a2e6c4e847bb8f76174c2b78e8b1c610ebe0ac83ae8f771eec7134ea787860f1c1908b909d4b2b845a785db0e911eee109866d1c62101c2b7857700ca12242ed8c350db61c2414f8b14838f1eec0e34ea394060e2c4ea4ea1856e275a74fc1ef014b039c5dc4039814a00e273ac75714a1084e73a82128be70c6c16d42138be6084a74ec685050a1a2a6d0c2f9062225aa2f9c5f30ba63a242b78573088210f43dc85fd02da3682109c2131c4d1f1651e8a2d137e1f144c2449d85e20f220cfc49d02260c840cf4e9b8dbe3a6611486869d1f074c16b440b8816385c747850c969f12bc5704213969e084c71e80749d2f0d3c1994e959b4e1a1a116c22d0d153a4e09581351d2601a24b2c56f1d1e15da109cb4f0da6084c2478b831b22102421e8d0d12c9084e5a786d301b62a7c109843d12ca1d2468687090bba0a7c343800f047125961098441087a259458a4e93993601e2748ca3d14d22e6c50d49a79752269a747c179047923e656f8aa111f21902746c9750a6625c229eca55130614f45154e8b888210f42fd4e8999be1024247856e9d0f070c4df4b4f969e39d639b8e3d8b422e0a5a7c213088210f44b280db162a2d3c6a98d718db60a7c3844d538bb6177472a4b4f8ce6110c5f1874907fe1b6c36c86f908162b842d185070af202a45a78c3502da0f2424e8326986b003409d4b4f9b862b3c5c883c692cb174c2fd85f38b2e2e0a205c56f1b42020457043358ba62c52109ccdf0812102c33c80650912123c6b88a9d0f6a04ec00686db053a1c220e7c38b13f9036e06d81cf169e1d1c4b28b4f07fa0fe431380db1aa630cc1eb83d9039e123c1ef8c351c4e16741098068855b0a0c13e82668427167400a857b0c8a)) (q (ReplayFast.packedGroup 6 0x3b8e2a7850888bf0a1c1e1445b88b6117c2124d6f9ade2e8a6fcc8e51cd507ce0f98df89dc30be45d541b3846e06ca76fc15302aa0b6276ecea7067925664ac87369db7153c63e4c9182fe324276cc28306793b5e15887989dab095c4114ce3853e1b5c6714ed3815a2efa709c5a1113e01d439b889912b2053c7094b958a9a2e52768caa30a213b3e26f89c69d9b1ae41bc873e9a4b00446924c61909e1b5c6304ecb9b460e5c1e344f1908a2ce427888329d930c6c0e982149d8f023c0448943082e10ba71ecda31c793b16153831b1b860f0a715c4d31c553b0e1b48e8e9d7b1034300814b0ae53a1e1908e8583320f2a740c46b11c936fe2068dbe9cf313fc736c1371a6e1ee2735cd911b7d1256351846309a20ffc2cf8494982300346084e538dae0a7c1cb8ce3078d38f619e833b026238ea715c6a3001238aa71dc22f00d138ae35184630b321252710c03500661902186c54b0619249612a89249c2f0fb434c861a9beb06645b84df382da052c0cd4dcb855e20ca402c5110a9e2a8a1f7c80507dd371e2cb8ba09a6b170c6184a099be625cc2a48a0899ff277429f89de98ff33fc63f4ce18a9e2a2a65fc1d7157218c2604c60d0c792fd60a88578842314cc20b821118112b2e4d582f91389205e4d682f9138d15c6069857089831db440b84c084db0d3c158832e83cf079c13644c1885a10bc23b84c0953b188c00447c593d60d3c4dc47bb86c6372a3dccd910ae50a3636d829f05191d1e50d84171479189e36c8708898f131c38445719b221442222c139159634dc19e85791b2210340ae84850b81076e30084450bfd036647080d903b5154e18e8dc689ff003465f446589be2212221c00f00220034448853310d910362cc84fe867f33840ed432388d21b543424313872e1ed2186c5970a11099e284851101a215620b1c465002104ee710853b1539036e19e8341050608ea06cc261067d002e00881370af1002613380d90f72002c247840d0012058c2bc88410b36169c00a857b01b62f145fa813b010201fc0b6830d0aa61eea186ca77081e110c220840d07be191469a86730e7238dc003834510d60c8c08a8313061a3a147368e171445058e13380d90016123c2068015081e11042b887b900122f8c2bc859d02c6036c005848f04ce0364206800917c6167403487b90af2103c22085710af60f7c32281371c92189c33b8deb1b46350c15083c30a560bc418d8a6d0fd61f12313c6270022084e36d874882c704ec0b6860281b3002c3a3884102c6084c06c85539552089e12b873881b3058c109800b0af6002413387470b4e166c1ec857917ea005409d816d112a394c53b83f90aa600541ef86450cde34d439c804f000e0d1406c810f061a089c3ad8a509a27344c034474782c6084c1ec80150012002c24780db0af2054409d8069010201fc0b687470f762aa412b8253078e37aa3ddc6e10e911d1e0b1821307b200242bc80150016054409d816d04ce123c2e0857b01b60f7c322866f1a6a1d2437b86f90c06148c3a383c905e229b451b83b7144d1d1e53682270e9e28b44d18df51479089e4fa89f7138608ac1db416382c61d1c0054163844e0024005848f01b6058c220843d07f219c43dd8deb1c4e368c2ce80691a860cec19382530785058e11382670012002c247857b01b60f7c3228e310cf615e40a880690b8239246f58da302c60a841e383c303320bc42958a6d076e28da2fbc5f7078d089e13380090016123c06d866f0cda101c00b8bf90c4e07d40a88137002201a436d8299044d383e4c881e9138d21be71d86428813181c5ae42678016165c2d08e270016099c2d085971b22168c00480db081200541ec83f70af221bc09d816d1a6a2c5471b86790546082c3228e8107921b2c1788e2b14ea28f450d8e0f14d138ae5368d738e9a294269ac6d3151921be06d80090016123c133840907b236441fb86790af2165c2d08d351629189e36c87488813036c005848f04ce16842cb8d91042610245fc843d0ad604dc7248b151ae239e472a42678016165c2d08e27001616841fe859701b6084c3138d91091e2fe409c856b1c922c5443782669a6b0a8c6d18ea684cf0a946d182668acf095c345429793ba263c50989c5114a27ca004cd350016159c2cd85a710820024715848f01b6394c33b829714aa29c43ae8a05054235ca14bc5db0bba004414b8e3d1ae721ac1e38d730785394e005859b1c8f22547278e3d94a21d6c6a7c757140534d600585670b36210471585db0bba394c00886db1a69159e71585dd1a9d0026715800b0ace002474e8e358bba0042715c00b01b6084c71587471c7938ae2478e2b081a101c3368e4a9c5715a469b8d908b7728a451c89d50b762602714c33b04f20f0a3dac29f078d002e00583d90f6a15ba710ca090a8a28820e7c1cf13cd1ed639b87b49c2f26b40e189908f6b002c1ec87b51a9f392c2ed85d300222c547298d7098a321c45b28e90953b14fc5074a878e9e280243fc4df173515b672e89b8866b2a1c115c2ff06062632005c21301b608ac00583351c6a36fc71483631bd50cd639f856d0e9215bc341833a801708ac10980db10fe002c2b983370539002e06d8213045621fc00583350aee0cdc3698688866b120c3dc8b1d1b460cd2005c0db042608ac005887f8e7e15b46df822f0539) (ReplayFast.packedGroup 6 0x11a4210856e81670ce47138deb155a1914672849d119e246c4af89ef14ce29d45158a5f14e2275c39286911e7e1d2436586df09fe058408d824114760adc30384df0f2a1c6c58d8aaf07da0f9431e863f1842106c0f78ac701662a4a24ecaad0672389c33a8ce50cee37ac6f08f4b00361d2436f849d14721d2c51e449d8c8a1bf43a5849d101314a451446fd8c8a2f64516811b03220a840ed83c90af60bc4190831b0fd6261405d89be893b1c943a58e4113aa297415b860710663524439811b03221c84150849c80370e741cf8f2d001e0034008801a86732ab4369874917ea23a419c850b1e222a7475e4339955a1b4c5fa88e90e920ce437e880900123c7c33c48e98e922c547568ef11e5a003c00680111ce520263698bf50e921bf426a8ef30aea103479443398c8a19cc337833913de299c53a8a2b143228ec52f89d70e4a137c293860707d63d1415b87990e5a20645e14339955a1b4c5fa8673084619bc3a48339162a2f8c7568ef11e5a23a47384339955a1b4c5fa8673084619bc3a486451c561bf420786870aea23a42098809074a312c19c8eef023615ec12b8c9b00f202ac0568c3118ce36a43f5c5290fd635da633c2f105ae29fa618ca2d0e9e27d2404c6d3054e3bc43848f2d1d2a3a2c433800d112212e4404886d10ca223420b8d50955b30c477b8cc3155a3c247238676955b30c478d8c311dee3c2453b8cc30c8a218c556884116be319c3908f3913ca1d6c4ed4ef78b422ab2661cc31198619cc5368f091ba539fe3ac875b14a5353e6a789fa9ba739d45354cc39862330c7848e470ce9330e6188f1b18623c2409d88631ba630c478488631bae30c4784866f1c6e19145568f0710823bdc5af86cb14fe1c8443c8aaf1cfe2d743ad89f2986329b46188cc30a163a32782c52f14a1330e6188a6d1e9a330c33c8a9d1e0a3a327aaca3d0e9a28c2793c9d90e9a2732782cf4f0dee3c9a618ca6d1e9a330c6248645186219b471b8f0513d2266c5128a3513a20c0c26f8529056e2a3a782ce3714de1d3c3a68c491eaa29dc4cb8f53139a3c145184f559c6e27ac51b89d31eaa3d5c6fa822b13ea14a43904f5798b214ac3904f55856e21cc47e8d03106530c65368a6f0e9a30c45284f05860623f43904c3194da3d346618679153a1d3c7aa89ff1d5a3c1437c86f70db21bc46188867081a0e7c0c883c704c218c27aaca6d0e9e3d3466186790c8a28dc2ea89d3133a280418181e91e0a1c843658879155e21ba782cead1de23c12661ccc31e9a19bc3398a6d1e223a327a9c9f10e9a27927a8c6cb0db22d745ec8f2d155e21e439082f1060a0f240c689849e23165c2b78cdf1e223c1c7a786db0dee3ca27a7cebd0e913c462cb8ead1e221bdc36c8f28998729b47a6866f1c6e19cc3228a2714c629bc51b85d5142a296c26f841707d6330c4e98827109a21cc4428b3d05c21c827a6cf4914d93d2e4f6874b13e13d26535874b14dd352651c89d51e2a28a429488730e420bc418289810aa206646a44de19bc229927a3c2f513793d1626f83eb1d422c6a7a1c9831e83039418082ea88431084798840c9ddb02f47764f3f873a0e7c27f4c97992e28ea79ec1d90c613ce64388aa11e713cee257846e9e73298c50089d3114a267279bca0105fe274a5d3c16511162e9c6bf4805900a142279ac38b15853cce040807f0dc13af62cb8f2099cb1b742348f31081a15ba615c6dd1855046e206811b0add1ee6206856f08c6136475e80688b6f2a74672867b1d6a36443dc85110ade118c2db4eb583aa3232552ce951d6a01ea26ec31b197d108604184691e621a3434282390d52005c26e842115493cc623488e49e5f2b5478f4e8b9afe219c008800f112200344988725111a219415b84df0c0e1e62285c59716163a2c0ed816d0a15391618d8e449e2b390478a89d49e5b0e741cf8bd89e570a841e0450b8b2e2c2c2a5823d0a153c5e5168a3d1a7226fa77ccf1714cd3ab636d839d0e9111161d1844500f132ee369869f1df232ec7564f298ae6180461ac16d029630d2793c59716161444300816d04793c167938c310ade134c2668f049e4f10342ce85990d6a0a9458f87fe9c1f277c7078c63138d3c965b4899306062722791c6d30d3e3c7a136c72504d93c862b9851102ee08f278fc5750d0e3c7620986309e33041c08483c897eb11a478c8bf5153d37e62348df89e3729b477ac6a11de93c6642783229e2f22944eb4f15856e20ca47ec871154221e45578873060607a415b88fc9e271b2c3a44f119de23bea787c30f11e13c36516852914793b1e4a98ec712753c2e32082e30f313c262cd8aac9c7f27a44f089dd1c7e2e6a77bc8410d723bda783c08101061b641d287488fff30d400887fe9e0b058c2374f03832e1802780c3af0a22143422085590cf2064c77fc32107913bf61d088b500f53bee2b9823d0a2132ee65d85db09ad3be603280671d7d32ee36987491b020c8c65d4ef79082169415184d70e113bd677a88410e6d3bd603186d3044e3302779c6d309aa2454384457180c615c2146c39d05193bc61cf85dd0e913bbe3a283390ae53a4e0ee8cdc8dfb1bf442786a51d790ce6749833907493bb605a80209dd7168439d873706da2c64248848712ca1442774c60715b2008430d45478a8e150c5104ee7827201f2772c2f913a9))) (q (q (ReplayFast.packedGroup 6 0x2fc46584185856e12745e6407380e6174c0c2459b80ea29b20c2ca6700e606143038a6d1c56297c2ee8b97112a389c2c9c6df053e1a7c6548cba830b29dc52a89ef145601cc7158ca3172e09a41d382b11476137c533891b0b8629d41a787250b1a325c3ce89351c9620fc44487750f6e106c3998eb51a72326434789d71ae203a425c81850bc913ce3858be10e090bbe006801105dd0c260068011001e21b2177c00f11190b3634f8574823f138c77440f7891a136a050c4e7083224d2039c55b0166299c4f782b11d2a0284039860714be29b46768a75069e03dc4eb82cd0332047c2ff86010ede389431586a91a0215ba166ca3b1456137c4c1852b1282039417b87d315422d940e6c5910c72147208fc59d081a2b546158f3f0dfa18b207bc60714be29b451582c10d3e047c3ed877501ee28ec4c18ce707be18aa08fca6d14be1a7c4f7855b19da29d41a782b114560b0407b89830176334c16482cd13420bc40da82a70c66087c386843f009901ce0508e9500e6297c447807314be028474a8a3b1456299c0598a75023e29c44f782b109be1c9441988270f2a2abc3cc87d311060d3c2f0891b12be156c4eb8941130606640e685ff0a46154450c887f0ca2173a0e6c57b081a1ccc37286eb17c61f8c50c89a1054207545e7411f945627bc1588a3b09be1c943cc87d310320d3c0398a5f01423a5405982c114da1a7c08f80bb19ce2584166411f930603de6fa81cc80e7028474a89ef0166166c30882b1147628ac26f8a671236257c4678a750e4a0d3c3cc871b0f2a20cc421888300b61fc4557882700e629c453d86911c2e37b430d87330b2613cc4eb87651dd22bac67c80e705de07bc5aa811f152501ce5158a3b09be20cc4138795155e1e643d387d31032203c50c8df509aa260c29580bb19a6339c69c82c9059a26841f6857b0b260bc40da861700e60a9c30080e1043e060c01f80f681433a5478480a0831f15440c785fe81433a5453380b30142181c52f8a6d1bd6072634f86d30e921c0c3428f1f09aa38c2050c9ef1d2a28ec0598a2b056229d439284df0e361fc402d87990fa628141a38a670ab637ac18489d714fa3be41c5894d17622df40f6826d16aa09140e487bd192a1ec4050430994560ac41a3830913061844183880f1342286402484d50aa23af42288cb508a5173e4198827082e14740b58795155e2bac5f1864104ea173a75ec4d50aa2397a74aca671d2a181c52f8e2b1d7a22547134ebd90c6181c52f8a6d06461b4c4744e9594ee28ac4f780b31c563a543718e27067229b274aca3b14e23af474a4b4989a22d2275ec86314e13ad605e858f09f53a5652a82b109be29d4392834f0b1a3ab43cc8c4b1032220c3e983df13ae34e439989830d1e3a5457181b50c3218cc52f4e9585e20bd44d082a7180a13fc79f818d079138a605e84fa9bdb1a540e28ad8883b193420e4d4d8c1e3532108c6550421067e024819e999f192c66747358e6a30ba6b2c66d1ac936261ba8d888813192c20448c19c2a23025afcb5f115236b2447cded111d388e17480e901ce388a0e0c64d0381102e205850891fb195c47e4cbb864632ea0cfc54f033d0d7e326835e900b16844024dcd872e38a21dbc529076d1cd639a8dcc988b07a46224ccd8cb233325fac5db17e9006e00d87c697cf019c5f3423f8a0e08fa5e8c53f17a12cde2a48b3697630abc5d84c6180c6318243fc52710fd3a2e36f8efc9cff0a847644e738d72343272bc2b11cad35e66bc876e96ab1c945aa4d8f8c921c82296c52d1b1d323e1878c8e9ce3174c7844e478b4214226a7ce7f1a9d29f61608a7c8f27020c3c94bf382da2fca24dc3d9093513b613284ec83d71d943c18a9303d62aaa039caeb12be246c46781b5037a070c0e289a10eca1e0c1538aab179e10644c186410c7a14740718072979f0c845e74d77817a163c6bb4e2b9c56393a0f5c6cf03d618fa720c6cd152538ae58a8ef51ad72944500875b14d90c8e34f83229aa302741124d499cca274268cc70d180a135a662cc3f03ae087c10d829b03f12ece2748bb2987f074461f41cd839a1a7c315862d1c6233120e6c69f0c5618b471881d5039a3612681ce9d08261a2a407c52709be181c4074cb1856e0bf479a480f9962203a672c2b71a8a2292407c4df0c0e1e5456283eb0c961024407861b0d96346206bc0a7029a035a661c60707d6312a2e0ccc319ca1702661c493198533960ae81570795330e245870c99370dd46b54c678cb226624d5c9b7135a26d44d78c8513552ef605d897e8b372ef42cd886b15a215ba625cd0509f130c613182d697c732c45ae4aad962e1cca544cf171309244624986c8909701e403e807b0ffd1ee60078a888b6f212c31e450b88c616642b7449d8f6e1e72210cd03132502ce55680b31e120ce677a833914e229543ae891114090ce677a8e7f1222353a059caad0672389c05985b70a1619d2059c3391bd6389c556864501662a74210867119ca127479f87490dbe1ee427f449d9c4e37ac6f08f4b00361d2436586df0f72224424e8bd88f73046c0c88c8d0dfb096c13083c6893b1c943a588cb122e256c514899f13aa14a40f48303056e1c8443c887111fa2abc550860d0c1e190c63182eb083633e40738762884302cc54e83391c4e2ab433d84211d6a1ee2210caad0dba) (ReplayFast.packedGroup 6 0x30ae0248c7697ef198c4cf4beb934e21cc4388b3915420bac5f589d897eb13cc4da4ae789da3632556ca61167e29a254fc08108d22fda192c325042d25a653e8a7f13790c366d08d4712d1058e08481631c96389c2cb854b0ade17ec2648ae10619058e70a8162900b0c8461b420d9dc6083232fc1d10c61082e2ee85db0212319c006820b08dd058e2d08eeb0e6e1cec0b182650d8513ce4e781cf1855082e03283ff0a12197c288416387fe121c4028576821304240b1820b0da63bd4279450397ea23a2105c20b02c60424281850b0b2e3bdc54f84d91bd63ca4552c39d0dbe1d22281c1090672389a105c50302c60424735846b18ae082c54ec44509fd140e0b181091dee2a7436984f38e922fd428188e90166142c7a78d790b2e2c2c7448e5109e52a760b18ef70212389c6f5859716162a7c2b7801b08c61d2426c86df0c0238f461a44f38d3e2a942794503981239aa279c62d08261a1a109c1d9191908367688572841716843578d1e82c704242ed85dd0ba6058c5648b970212058c5648e4b0da6174c2ee85db08d60e742c98ce7053e22b42818f01109d028630680a082c7174c0848b150b4201d465a4109841a082c109810909e629b2084c5970ade2c2c7568163016604220b1cead0b2e2e542b78b0b073604dc3a48eb102c61b6479d800f0a22019c11d8d7d154513ce1068ef71e91084e106820b0b2e15bc5858ef71bd633f410984cd01662b847a786cb0db61bcc61a85ff0a4615343158a6d1b76099c468872110f22abc54e42679bca27fa105ca6d041a3bdc58a8e271d5a082c7aa8df71e4e04ac0598c491ea6099c2d18d910b3e2ab415283731a321b041318e3711a22b9c27986d919320e7c1e182f106361c8469ec8fd1339099e10680b31dee2c547138ead0ade099c2b94aad841a3bdc58a8f2702563d4c15b8c49016637dc713857b0b4636442cf82a51a321a3c3608e371a7a1d3452689b31b9e0d3c55688729a7b234458a8f271c4e3ab44698963143626fc5308f5105f2363c474874910e621c424b838910662a842738e2282573bdc58a8e271d5a0e6c3a486d91cda3262084cd3d0db22d3c61a8f291df6134c37d812b073e01a41e38373021134f62cb856f1e9e1d242e88ae09a0b193c32a8a1684272c2c09b85970ade33f426984cd08de058c1d0821299fb2c2c2cb8e5f0c0215346f94c979d5a0e6c3a486d91cf113ce38584f31de2128c5fb4b778546074c10f4a9d946e28542048a5a84cf02a4133823f15c23a945bb850d076a0a9c1dc8559009e0432133c20d0ae6099c08481771df5042670985730e921b6461a8efb0a2214240958aa30212325a468c64908171954508420d8bb617742e988d11c26102c2d18d910b3e135c58a8b97054a339c1ce8d7109da1b0412c83c30cf20834146440b91a2384c2e985dd0bb62e5c4688e130ba62c5467e85db0db6339c14f839d0a06102c54e86c1075e1442205c6791e02102c2ac832107920f0c08382651b82144267ec8d11c26174c2ee85db172e234470985d3162a0e6c2ed8ce719fa00243dd8491153a1b1a67ec39b053e14442848f190ab1339e36d829f09e532ee00782311c5a0cea64bc3c51d2e0f22468ce4b1c2a325c65d8e4b11a21cdc39d8eeb19a7300467e4cbb992e174c7258b51196b353c7274ca9963a1cea09ac1351129328e3338a108cbb197452f4b97972e326673e8d24992f16847254beb97d6270226dcd3d09b5319e2ed8e3480bf02b402f4c578bb61b746fc450389e61c2400484d70a2212044b2419d847a0ebc281819d0aee0f1c70d846e81ab0ebc06a485390a6105c38a8bfc90a7105c0f4830101ca214c6af476f8ede0d0a61cc9b5185728cc4e7809712f5302611786a50d0d300e0328c38977b2ef44dc4bcd936a0abc4e7481f882e06aa40ec607103e20722e8c4cd0ba21c2c15283b9081a1802332c665179a28425f0c7df0d812f366338a58914f08d44534bb184c6077a5d5cbf90ae52e7e76789c892830abc4a04b7d8c5e098c3154b6780ca018c3644b2f85121a32590c8c71226255c3c24afb917e242c4a7878495d7124c36249ad85ee205239ac73516a1258676c834089b71144227848909b50bce4fa82f3135922562bc8c570ae50bce1798baa881f1244207483d9a0a2e7a414c4df16cd1ef63598c028f4f018c0ec88388ee318c4004862c8edf34dc11d475588323022375ca150cb22672372cb21103e2bea30bc035006200cc49c444587461112235c61702720172222c13716a601fc2ee844508d6002a30bc6df046a3a2c235868c8a332ed42d285a71b3e226439c408585e61dc4414808516fa0ba474f8518814b03a4052458d909e1c22191c61714ee01cc4de8a3b13de163444a8a6d0646389a2e0c67117fd0c8e36983231de2164c27f458d93ae299c65182b714be181c51584df14aa29d4392858d10661e6462587e1109a20641f584fb143202b471385c1134219340f4863f0d963d0c18e8d8905b60b64492882314d917065158a5514ea163426f82b70e4a1e6440c84fb015a0c6c33982a71c8a1b942e084d10b862cba372c4df056e1e6440c84fb015a312c1ef8833107a209c49a8185193210444c180dd0092309c22681830972179213dc21f043609ec0fc461780e626f43aa8a751ade29b22e7c2b7101d16764bd89cf179a)) (q (ReplayFast.packedGroup 6 0x3d4c7938df70c920adc22385c90e9a137c3728963123e09444df843f05e20c746c78bc9130910fe09883c907863b7c1b98ebe84a3137c17c8dcf10e621c44228b0116722d941288d7718de10fc1058784888f288445d894b14ae349c0528ccf1b9e363c50789b305e20c0c1e489971dbe19cc4278c7286730ce4098c447001204c42bb865c8bb7063477f45778b8e2c54713839b0e921b642bb8137193213fa2bbc5770edd171e2ed85dd172d04c62238b150012389c1ce829f1d5a04c42e38447162a389c36d8ead0b86002453b865d0cce2c547138a510b92137c3dd8a6d0cde1d34632877c8f770a7c3ea87051b463b2c360896103262e423bec6450cda314439045c7888e2c541ce8e271d5a0a7c00485c7026319741b08a9b1b9a0f1c098831d18a9171e2238b151c4e3ab42e18269001229dc2e3865d9d1a0c8a2e3c65d0b8d199e7aa8a3a8cbb2f7453645c994561d3451645c7949e288452a88bb129628c43c789cd149a26cc6e782af0149111e6b58863088e00246e983228a3329443ad8a00888f111c28c8cb48b4713fc6f38d248b3f1edc28e42f385e6271a2a3c54712e614ec4bc4577802e22522b8c4691e621a3454f80130471110636784408adf07a41024569979e06b40fc449593920be44d7445b93aa0be44dd435780ae1e0c3b3835701ce09ca223c39b06ce1ce43dd884116a1095612a823a887f106c21f444183de0252012c0350062009447f43578f1a2aac0738356887f171c665443b812229c45fb8a5c8123024468389a0847f08fc5388a5d0cc2285a11fc23f0cba2862168ca211532293214cc9e5139a0e2c4fd423f8cb6328a106ca4f0c9e294a105c5c91ac106763698d4081d700c407540a589be21cc438883316ca183c66580a51a11060e3b3885682c70f0c1e48da31b8609940aa83848273293c32a8a0e826b2344509812b8cc22962085c2b71269042639d8cd30e6d03566828a130cce2992004c10902c600242e98dc68013058c70980090da6042c06a85028217058c00486d31c262c547788109092a11ac756829f073a04ac2c988ad1e02042a095c16302121254369829f073a04ac38585a3075e144421d850c8257213c03482990e09042e4278e9a8013058c7098109162a002409a8ead025604e41fb83ff0216370c2b785790b4636441528183120104e60b18e13026a04ac58a8ead001204242b88ce10416242436c80b3027236442cf82a506e61ffc1cf83c305e20c6c3d38e3714da31247aa8f531e4e37dc28b8d3d1b1d04e60598ce10ae23bec2b785731e4205b422d41358012058c7098b1502121d043a280d5053e04d41ff81391b86168c5678df0826b15c46708c55078e0f246e182d10b3e144206ac5dd0bb6058c7098b968013058c7098b150212035420183f707fe0024756812b021615bc2bc85a31b220a940c188e90ffe30d409a86cb186601e41e383c9016638dc2768db504c21c340fb843f064224245368df70aee145a0c1c163021202cc5ba410b82120ffc20181631c2602cc57040098212035420183df02c6384c58a85db0bba322c0858c490e8204e44d387450b46364471b82a500121c1434784ed04b20f1c1e18c5505e20c845368d971eaa32647938df70a2e364c0c1828c8013042406a84030e8238dc09c8d911916042c0b18e13162a269c62483df0c8a00243398d530d1e09645368c65051a3d547938df70a2e364c0c1c1e1163623e442141399916042c11f810907fe100c0b18e13162a143421d84410e06300c385410b8bba176c08483ff07ee058c7098b151b4604e46558cbb00f6326443b40d594da042c0b18e13162a03542cf85a302563ab410586d90ffe0e7c0848d91054a02cc5be819d026a37ec4848e3702c21b2c4d38c49084e3d547a98f271bee145c324856909da36d4130870d088e15dc1938c6503ee0f246c7884b030623f410645778c92086410f81e105e218fc57e8d8e826b005409a456982c20f1c1e1818302da0bc4193889503f608361e6820c8a2f29343a68a60841b1c84439887910f62ce44198aaf165a22842748c210c7a18fc71087630836145c3be8a97008e03f4491419d962a06341e4832114da365c0ce420b8256058c7098b151d5a02cc585412b82c6384c0958b1482171d0406a81390bba058c7098b151b220a942d181090e8a082c38284ed0215082e58a86450cda19cc0ce83ab1d7506765368b150a9e143c0568105068a38dc4d38c491eaa3d4c7938df718ca06747828720833b21cc47e8b390592261a082c3c7020a0f0a09cc5690b3e058c7098b1507362fe206ac109041a17742ed813902c6384c58a81090e8a1424288854f12ca082c14f80d5002a067209cc1631c262c5409c812b8256325a09cc1631c262c541cd85db02121424288854f154615dc19e820b02722de2480c135186a24041e3445b88b6370c689445b89a2121c22d870d089a0a9c0254ae1969e2b842658b750e06300e15286c69617058c0848ef11df6168c6c8859f054a2dd43ff4135826a1ffa2cbc54f1a3511be0248218827300540b18e13021204e465583a1067a11bc26884871ae2300a231c6c11c31042e1e183c718aa042c082850e847b24ac650892682c704240b18c370b2e174c2a58b0b1dee15bc2318deb0bfe064462b823d19f5315e1cd8e3c986f058c7138ac91969) (q (ReplayFast.packedGroup 6 0x39dc17643bb95fe28ba1d9c29309fa0c8e50d83eb14c10a1e2c18a2684f7137c605424b940e160c4fa42098b5632a20f9ce8f00d106c60728531004d024e349809282271cec35788a8820b1ce439b836f115104060d88b2e816705f407f403b945631c426f84fa801702cc01d800b06422dbc083837706420b5c10783ca801700ec1bb800b0166153c1908049020a0a8414d8069077603140838573071e04041cf83c4820b00ec1bb83210092087422f80f682030fd4008841f0a1500ee0598551007610e421a8e27054e2f1c07b403b8166002c082803b01060402005c00b064203340c98c26820b01fc05981018aa2111c23580f7864201242b4821c807702cc2a88321009200ec062800d06460a6c223821d175a389c26887070922113201dc0b30aa2111c0248321020202cc2a88e27064201245bb80690642012415384d1178211341fa803a8167002c02480f716e6111c005880500920c845b980b301ee04140c6810118ee09ec0e9806909a2389a082c0f7001601241908113018a2dcc2238e270642012415384cb043a2f3c22881ad083e00ea080c1cb03e6003a07fc0090bbd03de07b800b00920c8408980c501a202cc2b9838f100a063420f8011073a002c40280490642044c06280d1016615cc1c7818d083e004414d8377020903de02483210016044c06280d1016615cc1c7837716e603dc0348e7f054207e4143810481ef0fd4227844b0ce6130c07b848b0e7903b624985b881670c840668193183902a673f806880731d2c514400b8202002c068850f1db6123c722400b841219cc08083210092002c640819901fe0eca005c209015219cc08083210092020403f80ed02f606340be8c1d019a00e421b842507b615d46a180b300162c8c12540b3816615c4125457582f605f42fe8e270ae30ddc1e2403982f615c4339857500720fd422584cf0916123471383770e7915d60bd857102fa19c433980170ae615d4713412789be049c27d44df89c2137c5174575899e112c5c185fc8ae7072c1bb8e32841304041908049041202040c68cc5114615cc00b8bd68ae704041908209031a3074024817b04f60b541e242098412031407945719b863cac034450b89861132235c2a71c4d040619085510202040c2358b0d076511ae19081030aa20ddc2238e27054e2dd45e08b5b073e1fca223c6731c4d0eee1908b6e824f049c2be8a4a8647370c703806884130c8416c804904120c8c10e43b396de389a104c3b306420b6c10481cb07750ece19082db03960b640cc818d076607e40418289088b00242ef8748881b005407943bb864207e419cc39d07910c8e5b782a7077a30742a88e2685df0c4415a8944813f027c0a38aa683ef1ce439b81c98b5e2c6209bc4e5119104c656a863103b207446c2848500d104be528853b144d046e4fb852913e901ce0e18a5a801304c42e98339026e00240978a2b067204c42e98a6714760c8c4eb8a7505de27bc0598725056e01cc6f586d30392164c3a48a5f0236203c27f8a1904fa301a039c12f0262174c19c800906460bbc03989bd0a163cfc55281f709fd0bf617e898285df04bc19c846b153904be19c81310ba604bc09bc0830dba111c2b8412f8262174c19c8009064604dc0978aa50b8e0eec3698eaf1de20e6c00889311afe0034007886711220bbc05981c90e4a0adc4328593101e103443684d51e510eee09885d30646171c5528009145228e453289d50852006c2948445032227b4392811b0a16096c37e81f70ee226ec52e8dcf0c0e3c54439412f867204c42e980090646099c6f586d30e920eec0598d790392164c08d840d1d7e15cc0a5812f0aea18043a784d513ee276c4fa89c313fa27cc39285ce8aeb1fcc7868a0713b20bfc53086491b1e2f6443982830aea21143478ab311010eee36981310ba60eea2e3ca731e5a3aba2c9c6a5122a1c121ddcc091b7d04de09885d30672002419186e3026e1d2c6f5801b1bc23d2c516896311a6247c51e8f0d13b22a943a4864f09be0adc5ec86cb02c2064408d850b048207dc4df82f90e4221cc43c8871108a2ce45578aa116ca32543aa8c2106ae096c37e877114c21a4c1f68d9284b7097c13283c683ef04c42e9811b03222a940048dc3078e0f14150825b04a6097c1dd831d03ee2aa401c80d7030115e60ec862c826f0c8c235813708d31d2c5ec444788d21b7409885d315a636fc2bc8e811dcd10a600887b8867329b42c981310ba610a405983390b8e111c21f45c7950e0ce2223c6d90ba21d22214c3390b26111c0988a371caa274c543839f03223bc4370842905e20c0c1e482a7133910a672a813113d62a1c5318ef10dc21b2c4e982b70012289c29485d3085226740f486570e4221e44388aaf154221bc1758df51c7110a672a81311de21b840c8839f13d6274c15b8009144e174c1538b5b0bb61f144dc897f104203942bd84291e52135450a45998caa27ca2c9c13706721ca422381310ba639542c98a0107361d2436c8f488b271d3c19c45779b76363a281ce43144d04de09885d3074604dc5d585990ae5111e53681310ba60ce43a784471d5a2802223c339087f1ca47a44339826239c453743239ce204c619181310672389c2e386d30a050c8e0048a770262020c03f826908d61b7c19c86671c4e2c54474829f0b260e7419185c30a2e) (ReplayFast.packedGroup 6 0x4dc6088657043a222c0a080370e9610a42348e550d3e1b4c46e4315887a00244a484ff026e304432b800d001e00440a0872110e22d9401b889115d213943a584290e4624c40f48aa110f22abc43988350ff600b4172859105ce20cc0b48e551a9a1e4434f82771c32084418441418606221a01bc4ff001e0044006888d062a2f643a58429001225242c187231932138409b8c110cae0874445843d0e4221cc43c8b0110022abc27c83df006e059449884690e2e009c3f1811902821b2c688839b06b911a609b8c11126207a427f8657087a1c844388aa10012004400682e71caa0e2434f86d30c621a1c2988412806f003c008800d111a00244a4843d16020a4c05688010b061c8c2708137182213fc32b803716121d844348e5503321a7c369810f0d0a154422a846d0902121469a8560862b00244a484e1026e304427f8657043a222c21e8011001e003441a87fb005a0e3c44781651a4a0c3c17287210eae15f4439842916022ce435884e31d6a1ce41a2836710d62164239872718fd08760048949026e304427f843d0022003c00683a7062a1d3c3ac85a3110210a42b986b10af622a42d58739111a098439084e110e606ee5808c9e833f222c27f8011001e00343a785a30eb222045af8428826f13fc00c888b1cd2006444584ff0022003c0068e5503761b4c00486a10ad100f65b28aa11586039438c82bb05722ee428e4019807a349427f800f0022003401b88ed0012252400c86450b9210a4153821d04320bc418d8321036a059443482e5026e223444b8c98826f15f42708b06803324c401e84ff087a0044007800d00321c8417c85d28033006443340278022003c00682e5056e0594589885880330064234830910e22d944988009129200f469284ff0b9e2c244988009129200f469284ff0022003c006803700162014190810d02ca153c05682f9112222342be87ea803311a4184887116ca21e45578873167223b44988009129200f469281fb09fe10f4008800f001a20d401b87fb005a04dc434800b0642059417282f9003202b416582c9036a093444880ff042a382c0138ae9077210640738ac70e921d7c5db40198022003c00684690612002c0b282e5032621e45578b09126200f469284ff087a20d43fd802d0ba221940cf8567111a19cc44882510882006209bc87116ca24c400489491a4a04dc27f45d382ca0e3c64c45d190e22d944988009129200f469284ff0ce2159c2e7c869026f04dc4484567807a349427f8011001e003407b82a71af511a64388b650012252401e8d250a5a2242177c1d70be500f601e8890836f2cdc05d81b6839b13543398450807b13fc21e8011001e003441a80370ff600b45848009129224c4272803d003211a40b282e505f2159c2e4872110e621e44388b3910662abc5508b6510ce183430781cd0a1606d418485cf10d2039461d82ef0a3a09cc2e68bb88b9f15445b941cd8ace0044007800d007a11a40b282e50012252427284ff12620be421e80190b921c844398833039a181c43245c989fe193c433456780122524008800f001a1c8c2b341cd807a11a40b284ff12620be421e800f001a004400c864f0e4221cc1728009129213940e688330e46223c44041cd89fe0be421e864f0e4221c45b28aa110f22abc2728011001e003441a80370ff600b4476860d0a160c24338821b064221a407281cc8a172ba432784e51736105c44285cd0a1511a6007800d0022006427f838f08d100f6004894909ca2c24476893109fe10f4008800f001a00dc153803d0ce619bc184886710ca105c2e48165063608542e78869060a2ff45e98d8e8b9f0c6c0cc8e8705aa04322e4c03d10ce0044007800d0cde219430384ff0ce60c2420b8645054e00244a484e5126210f417282f90e4221cc438883316ca1c9c3918bfd10b2220443483671d0d00f6153800912921394476893109fe003c008800d007a00dc10e821906360c840b2886901ca172418485c710cd172626a844d0e1a18a45d845c7910a2f4c59b40e181c20412100cabd17320b1a089c7c3109a0804374809481c31f3c08940af8562139409180e1015e34743c487da8b7b15f42e28aba8aeb07a417a82af01ca214c5f8859089eb2b2472a444b89ea0b2a221cdbd0b56099439b443d801e0034008843d003213fc291874b0eae1d644408d25111622442948537111a21a46de85ab033221ac4038508887b13fc0078011001a10f44468529112110f62ba84ff0022003c006890d0a46003c008800d007a00dc21e844309aa112a21ec43d10d214dc448443d90ce10f4291800f0022003401b8b090b56141c5ec810f03321d3c445443d87be148c008800f001a31f40b284430cda10f4339886518220c3c0e1827110921f74302819905ca222c5d382c706b22ed4440457589fe110c27f8523001e0044006803d006e114426a890c8ae71d3c44085718d621cda2b4cb890d09159e44083551ca914c654d8361027a2fcc032814d0f2e11b43a889250d3e1a12285c0e7158e190c32086cf1911137e4df874b137513460ae85be891312242478600899706646a1811709723822191c32319ae292a261c31b17fd11ae276815d0c62123c1ec856700d1117e18d8ec2889f00244a344378e46109221ac5c5084b00244e543db80c616f213dc00904f6137c50e42ed98c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac43988710b022c0459c8b6509fa323c2ff85c315ba276407383f090df0654539864f112a37440ad886e912b286c20b8963123e234c4d1804f022a0bc4390885313b1224651e85231e1a14cc4468a1a827f1a9c51e869f14e629d43278ad5027e15342a88a2d143611943db887b0e422764265c2f90606137c23489a2827f2b540ca86a70d3e002452586ab0d52132c446813f14e9223606785ad0806144a09fca3d14e6193c516813f111a170c2ec8d0919021edc024887b0aa63194390488d9a8617fc26484ed00360f1209fc2f1063a0c8439089d9137e268c43882af03d204fa265c195147a13945398a750c9e286c20b888510561edc406887b10de13b40ad872105e2132c36b83cb05361b52445c5cd01d23422443ca2d0e46287a440ca4b14ae171451e487782aa052c2e7486f832e33da436cd491d52146c5cd80e512e1054e0aa815305b921a670e8a2490b30f2c42c83c490cf124c1e283c302ae097c034481f8b8a207a432cb4d09261ce242cc27d1bb5215e0688b4d063a36e46c588aa90a70c0c43c887102d22abc5508b65188a357c07487150e2e353465782770f21212e5398723103f002452347cf89ca207a397c8350e361cbc5f443d18ac615840a283d1154d0dbe420836f0f9e22ac39b48418e7616d455a4835855e070c653480f87360f12403cb051a7110d64e6843513910eae1e583c302e20eaa402cc4314dd1ffe6ce88ab0d7a2f123fdc6dd0dbe00422fac5f50e791f6e2d7886a8f970e2c31447c59486138451247bd80ce018c2dc8ecc886710cc25b47bb939213944e547b99c6e1e144194797913e16ac4ac8cf2815702ac03c4789873e0f1a3c2c9eb0e4e29123bec66d0f791dbe2498263109e1b04363442198b231943b78997084226343a7875913462d7c4cf442198ca1dbc4cb81990e3e0bc44c48421133e1d2c4d18377169a1ce41e5877184be22a2210c19906721b543b8839f0022133436c860108421c2427683ca88430ec4210477183320ce436a8eaf13390ce614f8338884300244ca8b5f13461c8c0cc83c507960e741cf839b054a00444c584cd0bae1b6415b860116e215ec6c1899b131e326c21089911986154c4cc848f1e5e26723b7c75b0e9a1d5c4c689a3133e0ddc39c8d8911311d5624984ed1b911cf645483791a51179e0cc85510c09069e3078833034e1902076c73b01da1ce21bfc37f0bcd1b960048c6882631a84572402791521cda003c0270d4e2e8c576800702ba04c2370c7390e761af445446d58bae1b5236bc3c5079609f415541e795a2123c0f346d58bb200422cfc59f0f391b2636a86d7002119762a5827a862b19cc18a4629856e351463146198d0e12bc34544878d0e1a34243846c8bfb123c28745f3819e057428641c99746072406d411f908a2c0408f45e798021ce22efc3a3074200422eec6a11489032606480788ba7368c19e45d1855e26b22e7c237068117263068c828b470e7c1ce800c8b3b260429b8a388ae7345c51d89830a6a28622b4cd831bbd159e06985ad0a19151e4c08543145114f62a3853c8a8322a4302453184c6077227fca09130628ac2a08a1889eb2e1c45f449f8526160c5a0446f82fa32021ccc399002111a6032806306ea033462986c883e701a42dc82a11d0d01ee4ea8305130101e603c807a80fb0c6c62d8dc303e501ee03e807b002110f624086848853368c1cc83c6879f06642a88804871f0ddc06d43719456160c524435d90d60f12192c9e913fe2744658897c862b11bc192425384a60aaa184c5370bcd0b964f082b713910aee2a58cb68573172c67c41cd8aa201240e642718b0e1cca137c66d1ac509ae068854d19e50896393800913f1087601880330b2223aa100c321162106e63e58763024608920cfc6711695060e2728be282cb0e6c39a4141820a1aec2d883710e7504de35387370c56123c55b40db8e7616c455a409f946627f42ce89e6805b1244284402786da1ce439d8aed0d761af40a88cdd03a2036a008c00d10cd003e02084c0801b04dc60884ff0cae10f40048949001a1c84439802709ca2242006c137182213fc008800f001a0502013c4ff0022003c00681371822195c21e802710f2050439040278022003c00684ff006e21943038009129208045ec87231066211409b8c110ff600b43b98aaf004e09c459288870c0e195c18181e90fc60aec15c826f167a127c1e781830da1009e008800f001a13fc01b88650c0e00244a4820117b21c8c41982e502ca211409b8c1105022c5c5808657087a20d43fd802d036a06e404f888d1262067c008800d001e0adc42c82e502ca002401383611b31027e39185830526385c27c83e50c32027c399420196722114008800f001a00dc43284ff026e304410e8165061e0b940e18200843b0044007800d071e067a0f3c6a7198d078e1818871154207a4631839107260adc5b28ae911fa35343c8416990e22a840f4830310f22abc32b863f0e2e0bac17381690c1a190c0f18b650ee6084407280e717722aac13581e6806f04dc60884ff0cae0044007800d043a222c0a08037061213d44404309826e304427f8657043a222c006800f0022050401b893103d210f43908879155e00243948c9911220c540b2835d0e2e009c320813d1702105c2d6895506110d7618a816500120034007801109fe) (ReplayFast.packedGroup 6 0x1112309c95f10aa251c02a805100da01bc029806b0c262bec39282b112a61a7441949538c0e254a42ac55b089d1c7e3a789368d3b13944a146138c2624fc037806d00d60154028805316720d3c158874d0e96252c4ad861515c60b240da80ad07aa1a7434f8b208d3b24ec4a185330c5a19143908af91d8d185617c892e8c272c5c392834f05622acc399895f0e96113c27088330c26253c554894f09c220cc4ad88d700de01b40358055112601440298b010cda24ec461853f0b92183c271869d0ece2152309cb390c261c7c30a4aa992be1c9458b8ab3069e1ccc3478b390c5a18ac0da83df10ea1c7c5544ab38b06113a554cb0109f2138422743d58806152c28743d387a60f5223dc47d08f61cca553c06700c616fa551c3dd01552a7e67c832e953b182c15e879895371a9c576813716c61cdc235867117092a6600b84ae9513260450189d5196228e2543c4130106126a4d6c0d1135905de0bb8012895f1a1c34584af08d90efe66583bf104d0eae45584ed04be0eaa504c37710b20b5a4d6c2db03b22ac416c4991818200046a84507882e14d428f437d91560df445581d905ba22ac0ec85b50d76141c31847778eb226ea143c2871489017e1a387dd00b61ddc16488d900be0eb2367c6cf1c81261e2d5810892cb0de4013495989ca324a496c191002124564368a3691f326dc5218a2515ea25f2396c9770176287a395c1e90f95038e27285cd01c6146a039c073121909d632082750c79080615382008e1b360c5d0420189aa34fa039ce37187a1cac5368d730012291448a89b9040223e46cb870d054a0a7c36a872d142a01cc4bf828f144e2ebc15789d2851f360c5ca40738e5a2854536870d051e08046cb88f9133a24544dc85490e4221e43b9807312591cb65368d73187a1c3414f86d5054a08046cb891513720024522872d09aa37d44bf89590bf6360c51384e10ec1256632e854b12c91c3653682011b2e24544dc8d730e5a30f43478b1f12021b54008819112b2180c38686790cba2dc42a5897f12cb1d84513495994da35cc3478c3d0402240458f8011073e23246cb88f9122a26e40048a450e5638dc37d84d513d628541588957946e24c62728533151d24066b886db09aa19e4382420194da00245228d730e5638dc61e868f054e24041ce8d711d5a134c26a85c30be23b2c50a8a37040227ac29984e513a606144bf49018d1e30f45368d73054e2c7c48a89b9001229143958e37002206441cf85db079225fc17889d3055e240426a8a150a9204ac4984901922a26e461e82a714da35cc3478b1f002206441cf83c913a60abc17886d5001229143958e371202180c29189318e422524439491594da35cc61e868f122a26741538931073a0e7c4aacb1f002124c61538b5b1d8a06442698d710c4e004248ac9d314b629b40048a450e5638dc48a8931129320cc4a2c4e5146d24c653181e903f6365c47c87e1109a21cc1758b3d0e42145451b491594da07ec6cb88f90e5a0adc4f5836107360cec4928a37122a289c3f580ad05b924565368d73056e27ac1cd8a3703f60d8419d89251626298c4ab891311f200244638e2f05ba25fc5c0853700fe363c46486cb02d11bee0c886fb09a610a2486ca8714d904ae468812a920319145c58d96898f370c1d884c691f3267453688ed8606274a474c5511a75232636a87488f1306443c448ad9a8635c436a48a3854634fa44ac199040122463a789da90df21046db8ba28f0b1c5c31c82ea89e306f42788d228e3313542d8c673178d04fe145813f096b00243c2428b93e2002448c413f93de0d5409f80db8da601d42d888a91daa036a00cc2a709aa19cc59a870d0d421ac435c8899113a3c0c0cb84b519220f1c14580188c8f0ad405a82ca89e31c4438a871909e107ae71081ea87a3007c1e840a58a520292128c52904a1142e299850a824f13bc09341138c8e044a2aec7171a9900ee53b803a836f150c0db44418c8e37b209ec5ab1741032e323844080f3032c03c412d825a01e2099c13300f1030e0618078818f031c03c40c5818a01e2053c0a700f1026604c8078802b005409e4013802604f2079c01301e5092e12589f8899729ac0f1c759140104fe4ed875913d900f63ac8a28806f1a9c34f8a7314ea29a432780091496258c48f88d315aa1a3c51e84e5027e261429b84cb0f8e065c4ec830501ca078c516872110e621e44388b011672217c5b28c3b110a010c2e18a1b007a2a940b489a30aba19c43e38a730c9e12e426486ef006e0a3c3c484c3068a25044df41e381ca0c1434f86a70a6e002452584e514e6193c56a86a903c6170c5ea41e38b5a03943e381970bfe18042a584b9143633342e389a303c6137a01ec6cb0d9e1d241c4803c8abb18042bd84ed02b6314c54444cb8d4e1a7c71341e381a6393209fc6a70d3e389c3538a3d0012292c5348a750d3e2b5435487c7112204fc0f1854d0aa227645168a7314d2193c2ae84cb0e41157651e8a691436105c272864f12c6247c469887310f221c45808aaf16ca142c748860d07c23c2c2ae84f883c703741d3819514e6193c4b1891f11a61844437888d079e28b44d1889502220bc418e872113b226fc43880e903d20abc0b48aa105ce307c39381e2912b03741e789a3084e06542728a730c9e247c46980ad02b603344df830f0e42)) (q (ReplayFast.packedGroup 6 0x299c419860714be275c17b898303720e241ce8f3f04da1b5436e82210df21a3434786a90e6615ec68041b985e20b040cc83c9078a386c12e838502ba06e436a88c90c0217fc36e855109b106e614d89d705ea26820d2c24b14ce2ce457180090496292451d84e50e4a0ac441981a513ae29b407c8a71119e246c30988010fda2c5c1a785c9048a1ccc1278697037231e419882b90ac509161258009149228ec2728725056220cc3038a5f13ae2ce41a782c9015a2b8c0da869d065615ec1b883d514320914041839d0dbe1444268849b11ba260c02688e50d1a0404311857504f208644d04245849628ec1a787250012292427282b11066181c52f8b3915c61a7416480ad06e20f5450c841701f229c4328857b0b9206944eb88cf1236184c3f686d5172a260c2b985111a3a03942ba83df0ec633643af84bb048a2a7a125c69d01f2002430988010fda2ce458b8725069e0ac41258af315c60b2405683d10daa10cc3a58917148e27545328a390b92139441981a50c0e297419986dd0e920e2437c826d16aa1a3c122827118f10cce52384e5122e06d43928011032210fc399868f049e18c40dc849b0d160884197833319f231e42e584570ac110fe2bd85830c0217fc514854b19e21442219c0f9087d0f4607c87291e920e740418b39069e0ac4392869d01f2092c1648ae30012184c36f8aa50b8610cc0568801162e2c04394874b1bc2245c5238a3909ca20cc0d2860714ba134451485830a52138c27c873308f6093c1e844d1833215346ec850f04b62372219cb39069e0ac416480ad01f21a7400487250e5210cc3a58de1148e275451c859d0b76039427281850b8e181c50b83d514b910ce3a5898084970be4700418b86721b5207cc009031603e428084e504961bda143c4d1123503e6143818b162e0d3c39280f90d1e1ccc2bd869d00121ca415882c1065610cc36a86db073a0a7c38e870b0cba0bc42af8a4909ca28ea32ec3c31c36058a2afc6450e2a1a3c59c8845059202b428685110cba0f7c311861b142228cc4988a4088670a1c0c58b17069e1c9407c868f0e6615ec34e80090fda2ce4158832b1d5a1bcc3a48389073e2d542af843314911bce75686d9125a0182143c27b03171c9415880f910662c5c1a7868f0e660024394818b10d2181c143869f1446160c520418b8e4a0ac407c86f310661d3c195869d162e0d3c3478733031615ec59c872d10aa3ab43a4839f0865215639482c10b861b541ce871d053e1c2c32288550c0a0f1c12d83390a4615342a58e1b00d20bc41d7872110e22d942888623128f21b46a489018c0e28ca42acce3032e1b0471b471d8daa0e7424686ff0bda17c438e472d93fe181c486869f13f91c7612d8069075e1432219c011099a17ec2a6860117420e946d08f0307720b24360870b015a144466f849108651bce158872514ce29b4419869f0c0e297a0c5c57b00121b4c36c86db0de61b54008860103161b043dc46f78a0213944fb45879236233c54a450194921d3c4fc44d18e9e23ca125c74f1475068e3a485a3163e133415283b91b06180207cc69d069e0ac407c890d0da6068c50287ed13ae0e2c37b41a38da61c943f6868508aa002440087290e9e27e44fb84e50d0e088419783890e9223242e185d704f2158424d8e5b0af6142412540f98012184c3f68b39162e1c941a782b1065603e42808073148a244c4638a5b09a21ccc57185870b12071402b81a30f71140634e800910021fb459c8725069e0ac416086d30d0a115437c8eaf119214042e185d71ae20a7c178849b09aa17a42f6890105921424190827b0ae61cb447c88330ac2181c2c18a228df30e2437bcdb104d914063698eaf1192338c19c40f996720d3c16080f9036a21d442a84d19cba29b207cc69d09a20e7c1ce80110daa2c7c26686d9054a0ee438186010c06360c336863101f238c41ebc3d7096d134634e87290e3a3ab475787490db23954318862d0322122400486f90dee1e2430086030a02134238ec69d0bae1b5436d8d71053e13542f485ed0be20f2438282f10c8a18c434e800907be126c3428a6d148a28dc5318a1509ca14cc56687208d3b00243f68b390e4a0d3c158869d16061c7452a8a4d128e254c52886d30d0a1a1c110832f071213ac75749538e3a1a74526800916062c5c392834f0d1e1a7c6208732928f0d3c39481b510ea0be4793471d80121e2c3948b1516061a7458b8725069e0b043a6857f14be1ccc347871d14da2156369868711c21f363378c728e3b1d345368b17069e1c94004878b0afe1ccc347869d0e9a297c3948b1516061c743698eaf0d0a13ae256849b0c61068e2af84eb0346395a34ec0090d3a1e2e524874d147d1a76581861110022c5c392834f0d3a1d342bf87330d1e01cc369868508aa34cc6b48a3a8e3b1fb4369868500120e2479f826d08ce117411084ae8d3b1ca459c8845069e295442a869d038a21d438e8ad91bed1a7645d8b17069e1c9442a87330b0e162430980570f421e2c3e687830b06295448387290fda2ce41588f2705f22b8c16481bd132213ac68e869c90ab1ca458a8b03167229547878997054e22ec48386110c261fb4392834f05621a3c039869b0d321b4c63987091e4e19cc41b82f9149e1a2457185c9044206f463c83328d3b35744194445878e0aac13f808300fe) (ReplayFast.packedGroup 6 0xc401a85230a6614a4297853711ee23ec48388df089e242c59e88510f6e14842e181d30cee04f626a813d1a860a1c48f444f8a5223ec29b88df0a6623dc29184031515001e004890309ca19140198031006a24e410e86071226242c003891f0e96245c33788e3060623aa100c9170012240c2728645006600bc0188035040219c447b88850a6620ac4068aaf107610ba100c0091206139432288e30cf60c3c201821d0a4614bc29b890711be22341008630843b1c845e98294840719140da82031516239a101c8e3006600bc18782030f822a8410e420195aa244a0f9c9190e4e292a082ce61141614fc50e40f98dca26ca047c237045e04cc094846100d102363428ad110d50226350873910d61a84369806f95a21a12023c67318e50076028801d19b6011a028c05112bd01b6435873880d716a468a405f8ce613545e386d5166a080415386d9002206443c484ed0c010156153808e80a7075c16b40518112017c49d894300d601b4029806f00a20154461853309a1017e035806d00a601bc0288055118624bc49982b703e603e4493808d089e1c9c4a1810509ca148c29785370a52252c491893f00921be40e98afb1256181c38d8575126e0e2c02f457580920c840cc83cf190205f40bd828f0542176a00cc201003212fe35b886a820b01bc036806b00aa01440298105126e1d6c3a787591296258c4ad80db16410416499844f09ca0024035806d00a601bc0288055118612fc082895a897f01ac036805300de014402a88c3125e24cc15b81f30e961d5c311896312962bec1aa8d8f0f7221ca082c44f0e4e139449782b701f2249c037806d00d601540288053020a258c3a6894b166a1b4c5904105925e03e4493806f00da01ac02a805100a616ec6b2892b15f631b46e74089811204141cd8936820b1d6c3a787590ded023e1908bc081131c74035806d00a601bc028805511860414044895b0e961d644b18735126d02264a1844f011220fc25f896317da2ed44a5857b011d12fe07c89270e9e1d3449b894b166a0804045c7410eaa1bca044c4e503e61ea425f8b270112363c491894f0116359430a8962820b04144a58575020a252c3a6873512c5041638e869d126e04144b1893b01f2249c037806d00d6015402880530e96256c44a88c31246250c32a80890f563b1a34ec74f0eb21a7238ec0f9124e250c29785370a5214cc4a58923127e24ec219871d12c61d2c4ad88950e3d1c766cf8dbc8df319c46b146f792961a764b18bed12b51a5e09680688c2b03e4493819f0ce224fc3158583103503f65688d9e811703e4493862312b61ac44b1874d0e9e252c44a8936811324bc0f98089011603f22b4c54d1bb2033c2b445e58642342a082c367020a1d5439d45758eb624da047c08b011e17942e2844e89a307cc32a841709a1112e4398d8e83e715d449b81f3089515d60f9894b0aea1d5c4ad45758aea1854495457583e6252c07c89270aea16ee1bb8861161915d63a6896283e70bc407c8927125e0be418282ff1256248c49b819903e615be153855f912a12ec6e184d306720e7c36a80110c02124c31341f381f2249c4ad80090e96188c4b18377071e215c5a6886506fe07ca1afc66f168d074e068893d03a6376211ec73d1a7503e64af835f125608f449b855f12b603e44b1806b00da014c037805100aa230c32b875b12962fb449789330ade2cc4452444b8eb6252a1afc95f047a16ec49b423d8abe256c07c896312be08f4178830f063224ac4918b4d06ee371439c423d81f2258c2af895b112e24fc11e894b12be14ec035806d00a601bc02880551186195c04680890e4221e43b9820503d224ba11ec0f912c6157c4ad8897127e01ac036805300de014402a88c312be195c0fd808916be223c495892f18ca2bec11e81e9055e070c3e18aef06be2ce422540f980d601b4029806f00a20154461895f0cae15d4495830f0d2e03e439046978aea24ac4af806b00da014c037805100aa230c32b88790ee615bc49740f992be15d4495830f0e9e157c4ad806b00da014c037805100aa230c32b88d7112624bc0f482af0ade1f0c3e080f915be2a842c882e7072a1fdc4a1855d0a2a19022bac95f0e9e24dc035806d00a601bc02880551186195c0468089125e0c0c0f482050ee621e4390869712460c742ba469792be14dc4a1457592be07ec2af895b0e9e24dc3a6894b125e0c0c035806d00a601bc02880551186195c04681e9011208143b988790e42148c0cc83390daa37d449d804f0aea045a2afc95f0abe257c34b8759126d1a5e029805500d601b403780510d2e257c3ab894a8d2f0d54590456f80d601b4029806f00a20154461808d01120bd42b7465d87ee1422311c74b0eb21d5c4b18937111e252a309c6630e4116ee3a785bb12c515d629f85490ae916ee3ad875912962d7c4ad40fd81ca03f22bac93f01a2248a2afc74b12c51346044808f15e210ba25dc31d1d09115e18d8b56887f0a8403444338a962caa1eac0691b062ca21e8c5830d2232121c2c6c10d6a3aca199c4a309350ae643e872084e3152c69d426d899a350a088c10d02221544027425d83323a14122c4cd180a1c2c61284ed00c106e61608c6505f227344e188951b41069639480f91bd603e4125800914921a743f68b170e4a0d3c39482b10656069451d84e514da))) (q (q (ReplayFast.packedGroup 6 0x29dc3df8f55112e375a3dfca310eae28e23d5c8050f561ef645388c88f730d5452247ad9592291219fc8e1067d1eae48c872307361402357c08300fe03fa222ca6d0e7615ec39c868f15920d545768ab514be050c0a88445137a29ec357839b06791abe53386070012292451584e113de1c9c3b58a77108620642718724888b1cec55a815b02a22c4c12989d71ada055c5768a5f06aa29545648a2b0e721abc24988cf05b228ec7228a6705e211143b4860707121c723d3c9a113ae260c51d807114311e965d18cb50da61a8439c815d1632185e24288b083e3185c3df81f08bf317e442c44dd89ba101403e479186022afa3c6c801104d12c64bb85c512f105fe0bf84b0863f0c7c22c40318ce216d435d803087b7019c1ed478780f21432311c81f14710c7e408862285b7034418f81d705b5115e20284568f071e8402b477f81a63cf403447739a0618c23b6c66d197118ce39b87390b6621aa22bc6b30c65072e0e584568adb25ec29b8a32855b15b453641b383c20ab40d980988ed7094c3cc476994aa28ec2e2800914911d9e63289a11e8e275a2aecc210dee2cfa13bc71710e22a8418181690aba09dc30b476590e22d9443c8aaf1e1614720a9cb6103ae1b0466e81530c0117f63038c92870731f471780d10bfa0e0a192c32514691b9e37387b08d7b1eb451246599bfa16cc455886b0d7a1ce229ac9011469093e344841c80e3196403841c787d62b6c30d824f038d01c620b81e901ca14d41808bfd127220bc38b80708d9f360c016c02d00d1161e3f18a6280a301442c34007800e01443674763800e0144429409380a2024a08fc00700a2047a0b4c00700a205a2285c051000e142a3afc00700a23552007c00700a2003a052c0510149071e02881c686af001c028835684a3001c02882508e7b014471140eb80a203aa39ac00717650216028808483d701440f543f1800e0fc2396c051000e3bb2392c051000e3ba2260c051000e130238fc0071ab91c76028800710610086003805100410706028800703811576003855c8def01445dc46f3800e01443bf459580a21652002c00700091b9e00387688dcb001c3b1469d800e1d9a344c0071555188e00380511525185e00380510f21185602880070f1917ce00380510ed9148600380510f0d1346028876a80af014402b444f80a21d9220ec0510f050ab60288a968517105c2938828850f313c2428a9884ff09fc533422b80a2001c29984170456214c390427f93de28144d08ce513ad094e75089ee847b1a34256848683e707cc145421d8cae2992076c7a503b9014e0048287005e0ddc02980ec83cb07940f7899a8407002418e836116260e6c1e58c19031a005400980c505b1062e13c8252805f087411e828700160c7401781990aa2062c1018dc306e6133c6a185e70bae13b4242801b079209fc3428f488407002436b885904060f1455382ad0daa17fa1e5c361101d00be143800b063a109c7aa802f0632113c28b8663115e37dc02880070632145c3318879155e181c0f486410832107447e8f5306c20e6c19d892505ad00be713800b063a00bc1e5444f9c4e00be336802e86330c644d143cb8796062c0488f0d0e9610b64048a3881231c84048899f0c2629721e5ca770a2e1c843098d9506331d344cb42878a9e03445678dc307fe143a076cd8901d909ae00b8d84847b0c7413589d9047a3c9a135c37700a627343ab89d5112e21942a988630f79014e2a88052843b08741818287084a0874181826b139a380c2ad8acf043a0c0c135831d1e4e2dbc3de80cd10ca01a214ac75713990a1e10e830306ee3c9c135c21d0606154402989d9063a08f20c5c199031508f60cc874b13aa062e0c58df4843b002c21042038796097c36b42018d1e115434440538332002c18e823d141100d60cc88e88067153422185ab1b7a09ac28485f3163a0e02017c77d0f4e154a003c90f000e23fa012c31b00a619bc0eb83751071001e017891b0c92242c3278917000e1a7c48940078066247c01786491216195c471865511ee193c48b80091206001c0128b4b11f5009629480250b06209c5808bc307be18cc0eb88e70e9e34e40d288f311be23bc63982a70736015436c85db175900ce01786491216195447b864f1aca245a018ccb903aa22aa017c91b0012240c2728007005e23ec29480250c2e209c3038b011226242c0188137123d00c6294874b0b06245c1018bc2805f00bc483874d0eae1d6c48f8917112e23ca017c00912061394019802f123e10c42d58031122e2d7c44b86b117da01d44758a7f11e623bc25a8e370f9500c6017891f0eb223cc5648912805f002448184e50e960a1c48b802f11ee017c10088e311be14dc18c821c805f1d2c48b800912061394003802f006200d429988850c2e20ac303880d1226242c216820387be3322100c1990a9a37d426a82710daa22b46c1813d873a096a003c91b0c8a00cc01880350012240c27282950a4614cc294852f0a6e23dc47d890711be001c4858b3d10a21edc29085c3027a245c33b87590aea23ca003c2950a6e237c29488fb0a6623dc291800711ce19b433884030406080214ac00711ce002448184e50c8a00cc0178031006a0a5449c821d1056181c187880d155e242c47186430cde19c448b88f70dce10ba003c0070012240c27286450066) (ReplayFast.packedGroup 6 0x1b5400889d10332065c1dc87270db2133415b897d0c4e1c2c18286c1109e191471b835b0bf60f4c29187c5151d0f4e533800914862e841e98a1286b70ae40cb839d073e004426683b90c4e1b04427835b11390ae61cd89e913a20adc1ce839f0022133436c800914861c9c36a838914ce180430183db0572360c2d6854d1a1a1b04427897d146a38dc182895887b70e741cf8011076213b431342b9873a0e7c00886d9099a1b54300831514d2180c291839b13d2299c00482b913362c341538e87136e368447c42b980120e741cf8011099a1b5430086d9062a180c4e8839b14ce0f9c24983030a4627a415b838914d216fc1ed815b136e0b6418e83b516d61c2c02d864505710f9e53389d1060628941ce839f0022133436a86030a46180436c839b13d2002452187090e06352c1d886450bea1c84534887307b62c044db8293015a0b621edc523144a0b040d288f910e615445e88a1287b30e6c46486d90022064437d86011b0616a4152842887a724c451a43cd855e09ca1adc6a514c50d6626a854b1ae21b543868603054a06444aa43338cda100c2a584d5065a114c0ea804a865b152c6c18cb686330c8461443159ce622a217acb010e2a289c27c84fb07a60f9c05e860f14c50b3e1538e86856719bc1538be118e5082e3438cef0e11070622c832c828b149417a82af0142181c0d581c310661e5438d87991896106c3e18827109a2b143ee881907da082c3238eb50381027604e814502490a8e2be8cc284df0724535424f82660cf2043c735010d04e61ec862a819f188c52940bd816a02f412740c18e52170c3b48b030cce2c54002874d001228fc69380c10962170c7938009147e139475680051bee04e406782f9060626cc210802f004a0a9c5078c75040e105c30380110db21d241cd8f53056e031c113c59f109a0b8459e40cf8b863ab409c8df71e4e002451f85cb11761c8406783890736056415b8f52840f0e7c2ed41399bee195c09c83190b46004415385da827337dc32281390cae2dd4153831882b321cc43885c915421cf2067c5c3019d0306272874d1a5a1ca479380f511760c1406082b7055e3d4c4d98b1307360d845c887491bee2c343658319028f195c0b487208183039418280c1019e0e2456187e700b61edc43e851d0e4218d452740cf9d5e2942060c0e5060a20cc2cf87e110e60bac39086371bed021e1f4841c805b16ac0ac8265005900c62998a14800b1efc297800514ee389c4048d4e800b1f044828031061e1efc2978a8314ee148c04383f70182386452681c3019e143c056800510921f741678345113d001601887c1120a1efc2978a8314ee030470c8a4d0386198c04383cd1176109c53c81470e2e343c002414795061efc29787c1120a00c4043852314ee030470c8a4d07ee033c28780ad1c8e28fc69684e503860c3c16587d307b61e62002c71705660ad430f800507dd033e06787bf0a5e148c5418a770182021c52883f700121b4c34284611241033e2918a8314ee021c1fb891c818329dc0438a8307ee148c48e8446810f00c43e089050f7e14bc4848a8314f229dc2918087028e081c73d8227062a349c103849309da1a3c2bd830f00c6033c0a880c113ca0d3c39988890fae0b1c47881b5149a100c336862e8183334452686c70b9e0302113c7c1120a1efc2978332840f16d444c41478f8224143df852f06661efc2978a51010e29dc0a385b31156168411384ae828f021c01887c1120a1efc297890914f229dc54185231cf612ac060826f1499030604c8d270dc622ec07a84270546070c331830f05960b1c0a3835b06b203043cf87a30e3e1f443c084d1008a1a641038b3b0c3912ae693830f1c3229340e182a3058e23c41a289e50b9e306c62781510ad605da151c7d3149e002430382a2810f1f0448287bf0a5e0ccc04344478f7e14bc18ac84f14a1021e01887c1120a1efc2978a8314ee242418a80cf08c629340e180ad061e148c16587d9158a293c65b8509010e293218ac7bf0a5e29dc54185230a26100c526831507b7181c52743158f8224143df852f062a0cce15789cc862b00c43e08905061e1efc2978a771506148c2898403149a0f7c0e186630c3e21243ee8843058e0d1414c88971cf6349c00482a38f32139451f4299913e2c52063c4e51a5a20ca018c7bf0a5e148c53b89970062142406387bf0a5e148c5418a77132e00c448483ff00d2033c286422d85d6145459e40c78f7e14bc4cb8a5105322a0c223800900ce2424541804914ee148c06384ab0b2e0ccc22840c780ce148c5418a771212012406383f7094a1b4c47240c78a462a0c484804914ee0a8c11680c7062908b60318067045a213c26d84a4862b148c53b80310a190a8e36e88e4853300c414c83790e750a6665a86b90e6d00c63e087bf0a5e242453b8a8307b60bc419089cd0f96019c58a80310b42293451f84e51a5a32d444f867305461ae41308d9f0e0a0c544f282990da607845ac86288f9724241ed83210fd90f6e4848a83009229dc29187cb07b622ac03483ff0916111c22943db8fee29dc3df852f00120f6c404cac914a11fde541890900921efc29789fb0fda353c3fb826304c21d3c39c8e7a8fef19cc151821e8fdb29dc4558b148f97033c0ab8c1c8f831efc29789091506014c4fd8a770e9e39ec6d58cb48f7f)) (q (ReplayFast.packedGroup 6 0xeee0cc897687630e64523824b0e120a7c4644315862a33b4520431584960e64523831507760ef41d885f10dfe0f1a1dec3bb07320f6452343bb8732291c52480a913620d141b3886b13c616bc26986b70e061c2432282a7077a2654302830f0386148c4ae8720862b0c5443585af09a61adc30083bd0e110c5618a83b111321bfc3ef43b189a634846f787010bed0c5618a873f1e0622621ccca45088e0d54525408f846a08bc047801108ba1e4c34b438f891a10f21aec86b06ba0f0c0cb843e8497292405489b107fe092a13ec3970731092e13e838907360e7c1ce86d513c600443dc89cb149202a44d88a4b04961f844398ee1071e0fa438586450e42148c6a183ba871f2924266874b148d09f6524827d07620e3c1cf8011099a11621c7c3b114920e3c22cca4708b21d2c52544598e761dc439c43e9888e291a1c7c38f04fa1b521ecc3150bba1cfa1c7c2a7132a0ee41da80a91362180c30085f514960e241cd89cb13c62ea40d287e1157e290a054ca4308b2291c1f48459148e29241c789cb085e12ac1cf839d08ea1b5425f849300b621f405482a70772265430186570a461c82054ca49071e0e7436a8459148e0e7c23a842f0e5202a438487210a460f642fd8cad143e16b4276876f05ad12fe22c8a4714920e3c255839f08ea272c21781e9132a0a9c02f802501521c245068a410d1e181c25f87e100b6211443e8b9d0e42287c2a4843712ed12fe22c8a4714920e3c4e581e9132a0094520860700be28341cd89e3056e168c24b838902e210bc45b8a2f0e7a14cc20b84e709771d9439044ab88b2291c524838f139610bc3a488c90b860a7c51780a9097625dc29b872110e22a845b284ab0a0e07a4506805f132912ee18e8199067112ae51789cb149225dc1dd8c0f1875124e1c4839b18c6278a23ac4cd09a600446e18ead073a0a7c75c40a98c8a11645238a490e161f546038dc3141a12ec335804d0152265222cc38f088f1d2c524438f94960e3c5224439899e179a21bc1990a9a01ac6e18ace885f1e2c21782f114921d2c2808a4713960c141818977132a06642b7442f936229241ffc2f913950fde07386f687df036c52243e98da629120b8c17112310f66524853f0a862834029897687a7209c5808b391a721cc44a0438d872a14843fc40c98a1214341ff80c900d10c5e0d389d685cf003c4e94041939a275c3ad8f270eae270c44b89d4801f003c2a68040801f003c020c9cd13ae1d6c7938ac91385003e4eb854b138a003c32a89d0801f27444b589d70a46003c2a58041062e27244e2800913960b9c4ec843101c21a9c43789c1134e273c39383518c0e24c2173c54b13ae148c0078041034f1d3c4e14041809a27144b5898913ae2b244ec89d10caa01043db887b166e1c844d282f10e96316c4ea86d3054e02a42c64041959227644eb89c513a2195400487bb139225ac4e5886d01c62ba42e18041166e1c844d282f10e96316c4ea86d3109e068a020caa5159227644e8841713ae195421b898910e621e455781a7008213744e78607167a09d40f8404193ae21cc4d281a513820f64700400f8a46275c00789cf071a1b4c34f86871c32271433589d11392105c1a8896b0ab201045ed887910e220345b2842f05ce12e42e181a305510d464e4800f139e0e340fd869f13a2275c70c89c50cd600244e585230a9a273429687b710f60d421c6c00f139e275c4ea838d0d4e38121c6c9d513ae0e342188e04871b275414a89d6801f275c00789d5071a2b246ff438d801e2754183ce0513ad003e0fd852313ae003c2a7854b18b2184c4398b3906a6225c6d5836f1386269418389c086a73c9c4eb400f80121eec4eb866303f6148c007896b0a9a10d41a8887116ca308a1a8c9d70e423c9c63288570669003e4e289c90dc6275c33180091396148c07a8bdb0ab221e443885e1101a2abc5b280e305ce172c4e88607082e09d400742e780121eec611429987c6186a100c7270e361e743cd87f1105a222419785610e660884100403b98be292451d84e50ed21c9c0428a55119e0d4c1a7835110661e744de88270eea20b40d885610ac6260c0918acf145629dc01d8e11017e11d43c14085962a32d404282990b3622ac12b85b514da1b4c6604085996a021458a8a6d01fb1a84369873901fa356a042c9ef140a275c1c58253001229243938a2b09c232d458a8a55119e34cc53382e712d226f41a38a3b14ee1c74303860f14da297c04286a71b4a0a72173c7a514d906fe0f7838d05cd05c63948c430da61eaa02bc1bf00ad02a626684d31d8a370c5868171032e1fcc054435b873e3aba138c84f0d921c0c686843900d2117425b425b93ae260c4f78a2b149226f417b8af480c30ae41f383c7097e002452182b907ce0f1c27680610db628d42728ead0b860f24178825b0d1e299c53483e906b6298c42788a713a20ebc1ba83d313d226dc1388dd9034a3b044138e6487d329a451a85c307920bc41e384ed04b61a3c36083af06ca0dd44f489b7034a21cc1f486450e16301c2f68a131d82143433588f9112a266a1f4c3d30e42148c55840618daa018446443e7853e1bd446443d3944a14a43bc8801162e290c5348723144a21a43f58d110e6602b408c834502bd0d6e52c8a671b2e198402f8a128573299c0048a4307360e741cf82b913d2) (ReplayFast.packedGroup 6 0x19c2408a3d066e030c07387470892113429181471b1e268c43988710092028c5b28985013602c4440854b14590e8600481f3001a1fec1d18b531a6e026419bc00901521c8c0068a6914ea1b4c425864f0ff6058436588d3147a0cdc55788790e4239ec78685370f8e1764147898482eb00240f980a90e4600345348a750da6212c32787fb02c21b2c4698e1f02ea08dc1d0809919ea0f8c4c28a3d0a6e363c43c8aaf066f032c2ae40b3801202a4391800d14ea1b4c0f987fb01661a2c7248177066e0eec0be816f07eb389c3e38da309120f721ddc00903e600343fd83a30da602a43918a750776060471381910f8d0eee00686d307761fea1f1c00901521c8c4ec43bb8bb2389a1d0c00901521c8c0f989d907c629d20bbc00901521c8c00681f30ff60e8c53a833d075204a40b6806913b203fc093c2f105fe0f1450340ff801202a43918a6901861d1c1fa83dc818700240548723147a18440068a6914ea1b4c425864f0d962ab44288aaf0f6e21e470587211a5a148c78685a90bfd02ce004800d03e61fec1d186830676118400680090da607cc02ecda31bd5003600481f30186003402e8687046a1b5434284ad01fe0e8c230843d0ba62c5202ec00d0d0a00240f980c3087a02a4391805d0daa170c1d08a6102ee12b424d846d01661214054872314ea00140f989d914d202ac05681271b9e0eec58a412781521c8c51e8a75000a07cc3c7871110e621c45808b65024e3a4461d8a2d1dc6261221ec00903e605dc006842f8d0e023c34243e385fe0be450383bb962626fa061c749001a1a1c00481f302ee1a14047823501521c8c4ec83a114c229d41c483a30736004450384670946117417f81a1147a29a432480c300b621f43908b150a463c342d685fa81871c4c1748ac301ba030c4c243a18012003434281f30d0e08d41dd83a30022128c1d082a91bd5030e06180aa87771d2400481f3001a1a1c11a86d5162a0e861d0800903e60e6c3a443a1801207cc006868702ee1a140478b13046a1b54256849b1c4e1f3447a400d801202a43918037001904b617c89be801b003409682490012003409688a703e509264648e26825b002474181f2801b0024054872314c21a3c0bb8a7511a61c9c0f987130d4a28f44ec8a690c9200345038b1505fe1ef41c483a107461d140088497025a286c38688871e1a1c844398871108a2a846c983e50e7904b632487130a661c844398871108a2a846c983e30e790036534884f07360d94757823d114e0cf41d48531001a04b40a68c4705ba0f7c12443998da217cc42e423d87360d9415383bb1db905de00481f3002e08dc56988b5047a121c251839b02ee173c1cc882302aa10ba0bbc00903e622d41cd8ad3002e08dc24384a3047a05dc0a88877085f180458a44058db6004205cc54309f213ec05c875e87ff28144b78dbb0a6e363a1f7c54f1ac50fa656a81a086fb0adc6a288d8863f0ddc1be873a814302842be8607077a20cc3ce8c4b01d2213441683ed01960c7c2b043e7801202a212ac60712b106be0d7825487b31a145468461123a01a21dec4e5093a146a1ccc23709da0a1a1c7c0f10155032645580c886bf06d45b14315906e0aa2054ca4901520c544fc434d8f0a14720f2c6d30e921c24253838f09ad02a652183bd149605941de8a4b01521eb450f40a9815228fc52481e50a8a0f64520839913620d346e78424869b0f6452081e507d621c45b28873160202a451f8a490a8a28bc70885e310fd079652480a9147e1d5c1de8a4b14920e644d889e305620f6452080a9147e0d7c50f853b145e291450688b7148e109435086d305f209446e78047072207941a643d9877a292c52480a9147e1d5c5238dfd0d621ce44358ad1091e1dcc52243c38d4e2bb44358ad108021dca1dec0a90f1507761b082dd05b20c6c0ee4399948a02a451f8a490f161d5c5258131148d0d7e52280a9147e29243c5875b14962b244fc431581521d6c51f40a9949202a44fc8759149202a44fc8a470e9e0fbc525424b95ae101431882d50a2100a630a80290981032632e80c8816f19743c340a9815202dc5248a470e96292c12587fb1489092e1aa8f32834338ec25740b7816e29120b8c2a706bd02de36980a9815226c4524824b0732291c18a8a4b016e05c41598995148a1a7c5218657076228340d08873034a278c60d833b0d0a023c19e43b189aa19b43814171948a290405489b104960e645238315149605c41d88a0d034221cc05b81a50776278a1d8c0b70732291c18a8a4b049602a44d88b35132a0ec443981a513c629141ddc7491ca623221d8c0b7062a292c2178399148e092c5248613119228bc14f853707760f1a0b8c399148e29243308663141a2cd44ca40b7862a292c1cc8a47015226c405b84d509a628346d189e3034a21cc0b881a1885e29243908533145d05c61cc8a47016e13545068a490caa290a05bc345062a292c2178399148e092c52480a913620ec434784ed016e2904360819706ca18144f18523034a21cc390864507ce1c2a05bc399148e0c545258171085e092c52480a91362178445b83bd132a22541538b3512ee1c2c50685490c8a1c8452188730c0e211458b8b3903422e3c5ce8733038a272c2ca82af016d0ef618a8a4b085e292405489b10cc6070c51781a110e61c8429185370c0a)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc3de88c90b86338c2eb85d9053e0ce41e382f1011e3184346868511620404119868f09da01841ba83af029e077c4d3809707be026c193805f081e15cc026850d001e086432280c30e4221cc4228d9314c2279c0d289b4818728ec50c89bd0f9e297a04dc0351bb2103a04bc2f100060024288827b012e0c9c01a84230cca0f7405580dd013628ec50c8a7514560dc4059cc8514bd026e082872110e621c44198b650a3614d204bc32100be03c42118aa2811f1b4c4648eaf19c60ce4178829f078e175c2e187bd00ba0d5400180090936026c42786a30d0213b40308375075e11b414689a70a22005c0fa827b0642017c2b9808f11a2025a04dc2f1053e17642e18003001235c43828e5b09aa11d42f486450cf2269c284832104f615cc04780978e4221cc438883316ca251a047c25b14e9017636980090d3e0174342809701361f340478eaf119212b42ec8d71093611d447a408f8da6025c04d808f0d3e1a141d882b91e461d140d18e308137025c369869f0d0a017400482a9099a126c04d82cd00220e8c791409b812e1b4c34f805d05521334342800909a611b41d884550f7a1d2446480db0b8617c42f685d9045203cc1ec840d0c8a19bc13d804f013628ec50c8a6714ea28ac1b8828b0f4e02b4087409b84f6000c00480a9020a0cd4390887310e220045508b650ac20a5c7558b9b10d1025e04b80fd162a023e02e86d30d3e236c342808f00120e6c3e68b131d5e03642754097818602cc04d80050da61a7c342805d001202a407986450cda19bc41b80ff082618c42418e31021a3abc6868d4b071231640348c5b0e4221c45508b6516d2139443684b1086a025c07c410d8da61a7c342800900ba03cc336831481ff1b4c34f868500120174079866d050609e40f240f38d3e03ca061c6d30d3e1a1402e8009018619b4079c62d150e3322061c6d30d3e1a1402e883701861c1c13c84130c59030e369869f0d0a20dc059805d0cde013c0618eaf1ae20d6c6868d4b0e12104c11c83b90c6203cc08a8e310a0a0432061c6d30d3e1a1441b8eb681671b4c34f868500ba002425686af09363c7204dc09b0cda0674369869f0d0a026c33680090902128c09c846c81371b4c34f8685106e026c50c8a5508aa00240548a3b0ed213945338d750f1a025204dc05d0d3e1b4c04482a8812b00240548a3b09ca1da40018a7518be158202ec69f0539003632b87608007000c00488048007025400480a90e4600340f987fb0746000c53080370da61b7c53a805d01360cf419d812902da08bc03483fb0c62075c15583c70f8d026e02e800901521c8c4ec8095001a07cc3fd800314c200dc5348a750da6212c32786dd0e2226fc17c809b07be126c1fc83fd07f6392450d888700d206dc29f8129130a1c840c48873160213e427e857b015a057a04dc00901521c8c4ec800314c200dc318800901521c8c4df8095002e00340f987fb07460cfc0da800901521c8c0018a6103aa0024054872314ea0be404a800d0006298453486d31096193c04d87210a463c340028d831965026e00480a90e4628f453a82f9001a1fec0018a61006e29a4369884b0c9e058436588d30e261c3c439887916722abc165863d01361d1c05a819f1459017600480a90e46276405981f302320d1404a800901521c8c0f9800d0006298436980c307f60172061c00901521c8c51e89bf012a005c00681f30ff60e8c0018a61006e29a453a86d31096193c36587130e1e18c431581b5067e19c41638a1b0fb22abc5ae40b3801207cc00686d306c237aa04dc70f0c7e18f461081ef0ded025600481f3001a1fec1d1809516a6026419e80a90e4629a453a86d31096193c0b086cb11a61c4c3878a3d13b2046404d80dd19ea261429b872110f221c45578aa10c7a308413986f6813700240f980a90e4600343fd83a3012a0cf43a086d30302055404d89bf162637aa04dc2c1070e06447134095801207cc0548723001a1fec0018a61006e1b4c0bc812902da04cc1f48237050e313c2408e668007184400480a90e4600345348a750da6212c32781f30ff60e8c0b086cb11a6026c347867f16ce0cec1a184ed04ca05e40b68069091a276408c80b3147a0cdc06180030836025439085230c0a001204ac70f10e621e44228aaf0c3a02540da81b2816700240f980a90e4600343fd83a3013619fc19d834302f2276408c86d30c222d9c132806902da19f405980fe813700240f9800d0ff60e8c04d8c1b049e026c004800d016607cc3fd83a3067608bc34181768137002400686d3016602a43918a7503e61fec04d817d02de387c0ba868307e9026e059809b001a1b4c6f5800901521c8c51e800d0e82049c1a286d30c2219dc33a87fb03e61c4c6d18361137e389c0c883cf0866076c4c288870af62082093c00903e602a439189d90233046453a40b3801202a43918a7503e602cc0d0800901521c8c0068a750da6104405981f30ff6389c3e385d91b46064406140b3801207cc00687fb074602a4391841106760ea419e822f025205b403489d90186049c53a409b801207cc00687fb074602cc04d8c1b049d026e00481f301521c8c53a809b0343276408cc2ff05f2281c1b089be813702cc00481f301521c8c0068a690dba1fec3658a7511a61c4c38883e3074204640bc8133025205b462781a10936) (ReplayFast.packedGroup 6 0x139436980030056094c3ce882d012a115434240418da61a8439c808d00ea010407e86d302ba0e0412b8cc080831a84369873900de2c62017c02b162a00bc020805d00560184061874d137d030e00480a9000a000c7aa8df71e4e145c27286071b9e0abc6ab402f808201740158009015229344fd839b139a293c75785c300c226cc157802e80c31b4c604839b116a017458981dd085e0534427402f8c92181c51884e5000a27340018833013e0ef44398a0f01ca00ba020c05d000600ac00480a900c200140208a57149e27345188a4d13ca181c32482b709ca031c04f882710e6283c0608c3b005f373c4bc802f13650106030802b1ea600ac002805d0006002405480c300823d546fb874d0a2e0adc27285c50c0e06140858833130a1d1c439802f1b9e26fa061c02b00ba0024054827b01b23abc1c48f550b8a030a06cc27b0056001402e80030b863d546fb8f270e9a145c0618607056e06144698a2d0722042c4c282510e8e014c4df40c3800a000c7aa8df71e4e1d3428b8607056e06144698a2d0216261438e874700a604b2030cb150057017436980090152003c06d800300c21ef4464809b005628144ed89fd138627dc15b86070c921394419809f0fc2213443989f309aa16c419a898d1b1e07a4116402b8da6017400780db00c21ef404d88c90006002405480c301b227c451e89d914c20e2c27282ff0c0e00ac39584d50b62268a06cc74f01871b4c02e800f01b601843de809b1192000c00480a913ae28ec4f78a5f09ca0e2c303802b0e3209fa030c061001e026e1338a66812f1824305835680c30e2400786d300ba002405480610bbe036c001802b09aa026c4eb8253147628144f78a5f09ca181c419827f0fc232c404b898281571d3c4fe409b801e0e2403085df01b6026c44889f08137003c06d8da90da60174007838900c2177c06d802b001202a427284d50006026c15b80ab13fa181c41987e110e60ffc2a880b3066a2afc4c640b38ce630aa055c2b709aa000c17f874f14c2181c3958c931346261404bc6730092154463b402b801202a4015857b012e026c46880ab13c2276c27280b2815723446d484e5015627f4059c2ff01b2030a055c2b70006027c50d874f13e5027e30384e5126214cc20b80b2812f000c46782531476286450289ef14ea297c272864b082e0d2430388330f321e6c100884d1086220c3f785cb0b9a09d45c787330662185434d811d083900ae00480a9012e03d400185e10156027c07788cf04a628ec50c8a0513de29d452f84e50c960d24303862906fa20cc3cc879b03de07b407480e70ffa210c3f78b8f065e0cc408e802b0f6610740c38243075900ae3e48689197a00aa077c09f0006234407789db13fa27cc4fb82b706a103be46880d9018613946ee40d98c0e1d3c53040c38006377405f874f143502fe2998417097502ae04f8003001202a405588d105fe276c4fe89f313ee0adc303841709ca14cc059c833044d02ae53e8969001202a404b8003119e094c51d8a19140a27bc53a8a5f09ca105c325834905f6181c41987990f36213442187ef167a2e3c19882e103da04742cf81c70a4631f45154097812e02666dd89d705fa281204bc0990006025c04fc31713b1025e04780970816297a04cc4e51b5228ea04bc573011e297c45f809f13ce28cc39085cb056e0562047c5730c0e023c438857704a628ec6498982811f2a845b287990ed60bb417282b705c622144ee406593ae28ec4f781851305018600786d300ba02042eb84cd1e0e01842fd8601011e025c0cd85571ab201942888d8719be0f5a04bc6d30bae003c78381950206041c45e884f116210bc23380aa811f02042a880f1033637cc6ac88770156119c20f84b680c31b4c00785d71e0e30245f684cd092e020402e80090152360c13d806102b6055c0a8815d0c06173c04b8685096e1a3c0478b71083e0e3a047c52302ba056c2bd8557011e3964749408f811e2344001896913561c8443988451166026404dc1a713b1026643982af02b214d44194097899a175c0078f0717da1b4c6048d8300c2055c301852302a205741a085cf02b6050c13d857b00060cac24b80830102017400480a908aa119c340809901561c24381820b01ba03c43228673041e24a407a809713ae28645158a5f137a0abc661409792d2000c390887310e22c044008aa10ac215941798167024a0ecc19187af0f621e84290874f017e0f344e140618da6002430b85be801f003c15c839f0e8a168c04b80ef00c236cc1ac4061801e0e7c36987450572168c04b80ef0af637d403084cd07360e2402e8355000609ec29580c31b2e3164390809b01b202ca077c4cd0bf63c0c13840d9898e0dd442740c393ae094c51d89a114be260c18085fc816714ac1c48d9718b21c844398871108a2c045508e0f09f602b404d80b301de0b640da8ba51a9502ce4f3897b139e266415b8790813721c45508873134e31ac61c409780c2003c15c85a3099a1b4c3a2839b00ba0d5400186650cf21c0c38585930d1e213c1da83b91e06326c301857b1b06056c4d387670a4609ec2ab811101ba023c390887310e22fac4198b650c72147429a408f947628640598a2a80c3003c15c85a3099a1d1402f82a7163e213c35281971e06180c1ed8d83059e155a007c05d06aa000c36980090152)) (q (ReplayFast.packedGroup 6 0x37f4222886b15a2123c3b982ac82f700444b480590ece259407b4163855a01644b4801f14ea2c0c0cc83e7000628645388001137a0abc008876705e2299c51d865109ca02540928f3f1b021d143a184a308ce117468086030af6148c2a6808d080e330c78f8a5e824b0f141e48e1b05420a6c03482490daa057436e8e62812b28ec53383e700060e6c0928095078a0f2436a86cb1b46060c244860714be058c107863082c704941cd86d5078a368c094c4890c550256092839b0d0a11544648094824b08d436f868681ef3a1c39f82a11151011e07b80468023016403b801082430a9c1064101801229b202cc001061a076c4de4011803e048450c8a710022030c3b3896907ce28ec02c8a7516ce389c080812514ce0f4404641258a9a1b3a02cc969003e29b402c844482430ab400f82f112d21d9c008812114aa0f9c00089bd055e29c4061812515921ab402c808d03260f142708a671e7e0e6c24b89ef14761da453b87270141049617889690ece00447138121809206642a88101007e0d544888114807f066401f86be803f007c000403f82021b0c246854080230004008801f85f2068a008c96900221ac4075401192d2007c79f876705e2004415386b302c500464b4801f1e7e00044de82f713061d9c1788e2703320f24092829b00221b540c78601091a136200fc68f00021d9c4b48497007e0f9c0d182f9055e0bdc4c180eb000629d471385d70332066c50c8101051e0234270858302521d241c4839b13de0d3c399888911061ea457b8331065e048c090822102f6350c2918a3b177e13e424c879b07c206a400f822300a105ee26284a30d1a1b12094c5d70dba12a4575860082030a841328e8681d71aec1bd84448003000403b89d4818f0a9c6398c05080900fe34f82ac800300044b48307007e33ac156403f93ae1b8c105400193ae01dc22d829512d203ac4ec89d700ee116c01f80c302f6031c18682f1033236f41e2808d073614fc4d38001138103ae4eb807708b61ca4183407780120ab201fc9d70186269401f89d513a201dc4e68129061a25a40cc80eb0daa168c26683db0c0101de4e8817b018e25a42f0821f07ce225c0468101086a15f445c403f807e05ec3718674807f275c061803f08b638144b48367134e27040bd805d000301dc4e8860702f6031c4eb8661020227440bd80c713ae2694188876703f6105c0d6883317c624d42cf884d0d9a00020d6c969035a2e7a03bc727084900fe06189d10c0e05ec06389d70cc20c344b4876705e20a9c112821910d60de425c84d30faa01dc4e686cb007e15142db8417020108963b38969054e275c4d2830d043e27340948199048a168a10fc9d90e9a275a08ac11508de17fa0d6cac9055903de02a8673054e0a2407b417b93ae0c343b3804912d20bc40bd82a70ce601541038b75043e2eb43ea87f3035a31cc0b186b1176105ee4eb830d02f6082e10589cc82f71d9c4b489d7044e0bc4112817b099e0d74702845a844f0c342a8830d12d203ac36a8d4282f715441788767009225a40cc8b7302f63202112c30d0ece25a40cf8df5039a05fc02a4219854e2e2c106c6b7113221ac18c420b83461d5c77242018ca6193c4d0402f85820c3c01741f58ce20fba0f9c06700c605e20f8c451096631da0f7c29f050a1c220f2c015014d077e33782a703222d1c21441db85ee260a04ac3e714aa28ec04a878d0a59075616c82dd03ae0ca20e3c1e91e8106e62bd84f8815302a40b38068818b005400980c4836f0d044b081ae83671ce439b816710d5069e20c83e5077d068e0c381068343068408e846283430ccc19686b50ed9065612b8686831318ac318867111c1041e4de81070eee26a2083c107031206520cfc30d112a1d9a0cec8710c1a2d9456f850a833713242a88d42820f061c0834195830e26ea09ec13d0da9061e00489b8820f061c08340eb8ece0e7414d80ea831326cc3ab89bc830f0d544dc416b81d209da075c2f11ace0c32000c16b0c8209d40f8800101d506161128ed6812f1c5404b402d805a10c20a7c417029d06062d583aa82fb236c21741798ab616fa0bbc55b0b71004e2ad8012802b156c00a41758ab611b20b7c55b08e102a62d380a882cf169405440978e2e025a04fc64b013d00b60168dbc828f0c0c0a3415f8a9e15d20a7c5330ec5053607483f682730994618413380ba308a037c06f1c7d04b67928a3a8257152c1ea40bd863a0e0a00fc01f017904a618581b88047008c1f8412786ee2192092c4ed10cd04762a7888c823715b452f41198d5615e2087c427025504362a38a70820f137c4de4103841a2952080c495147503fe08d8a0481fb145c52f40f99e1a29d2079cf5313dd03c66fb8a6681df3d2c4f740db9bc2299a06ccf3714d9031e5658a18818734c452f408d902e28aa037ccff13dd01862ea8a6c80bb2a044eb403b88422682017cc65134100ae6b68002801300ac0208009074e2c52004c05d0082000c01586d3001202a40178a0514ea297c4eb8a3b14ce1394303806f0d1e213c01d8061047a26f44d0864d106900ee4eb8c5f04a627bc3b588830e660d1401d406f80de0174020802f14be28145338607001202a451d84e500561da436989d714ea317c0018061137a1a1415784550f3a20b42b0406f80ba01040178a5f14ce181c00480a91476) (ReplayFast.packedGroup 6 0x81a019c02d002e223c002800103460f9c019887310f221c45578b650eae2ce44e688bb149e34b451882af0b9229442858aed0282283a019c7210eae040a016c03f016629ac01f80b3005a140c019403f807e29ac73a803f834600fc017843b002e2b240b28097134e29740b1860714c900fe0d18001007e29744ea82af14f629943038a6b02c7005c1f38ac9016609ec00281650e4227b45a18872807f00b404b80b3007e00ce04b80b314f600040d183e70e4221cc43c8871108a2c045578b65144e032452d89d3146e298c0198ae9111611040658b20812f1d5c00081a307ce28842708005149a273445d8a211a5a28c432d8096805b000400b81a30c66059453d89a702c636f42d5834510d612440ba88730e42148c016851282eb2ce40c141638eae202400b4141802e0d1443582c708020d7a091c9cd12f20c2451840f781ee005a08aca290a7e285a087c879155e274c2c3899c81ef0c7450440e18a66285a05ac31d0332282201fc523002e041401f852a81470adc270812301be02c4051409d93aa26ec53282af18d500fe01f80f6812f1c844388b65111621cc58080c900662a844008b39108a0abc41984f10c12025c0e28695058e0b2c3238621069613dc34e809d0f5e204c2e581c081670d5400b408789c22cca042c4e501ca171a01ec88f002d009e18f8017804e002400b80b314d9005e042801714ed009e65a803d02c60f9c370808717de009c5368cb5016702cc01e816307ce1b845f7802702ea0212059c085002e29dc043c141007902160428101010a29c4502875d010a00f40b183e714aa05043708bef004e29b4042c085001228043ad80850012274c04280b3007a15c4358800902c625a404388730e42195432b8a51142a267445484d51145021e042808707ce138401e85710af62d141a286b102c6068c59c894d036a06ea059c085011f00245314087810a00240434085810a178465a408582c6068c4b4803d07ce005c04789f513f627fc50184e102821b84327813f13b60d1439082b110e620cc5808b391a5e28040da8084811f32d40b1803d07ce05043708bef0eb229ac013c6a702121cdc01386dd04ae023a042c6a716c61cdc1ef81b880931a4c1f6881d006500f6024803d0109024e0048a26809300f40c28519007b0f9c00b803d1456138452f8a05119e058c0d189d700020abc024800901c229c453d8a6713de04fc0bd86070f321e6c1c5834710861f4c3f782c910ea0cbc12380b5197a1c943e48092809329b401ec017009202cc00480ff007a14a46ea40b382ea01260b1896907ce005c024800901c2269c09f8a7b0e4221cc42288b310e22d94550827b022a21c45b28873106614d405989cf14b2073c57481588167181c6f140818d7a2d0c4ef40499c6e058c0d18969002e09ec2658bed134e12d44198873021e1c843228d97026a01242a884d5178e07c405988c901020e920aecb5f06fe05720b1c163010a058c0e48a6c82eb005c281416382c605d40c2c009196905d60b1851882e736b41b68b0f113233740a881b682c707240f18b5f04dd05760fb83e706da1cec454825915ce31741a083a302ab004c0f2409d9602138c58084e109f20f9469186e70139050e2508398813b1384580880109f6027468841098d4e1cdc576815d0d0e1a1412b8ad100d1032627085851c51023e345817504c211aa043c017144d01de23e847f178500ce27083ed19d1005e0b1808f06de21045f783e7001232d42d5844307020554019854b0bfe03242eb85d9002e369c0ba87fb0d1900ce047884106de058c0048cb508860e040aa81430b561cdc34789a70002068c1f3834517de23040198cf705ce01dc5028a5f13de28ec4c18a6707161c9c12a40778ae608fc4d38001021e1c844228b3910e222cc1638aa1064a01dc5fa86070eb22f9422081bd13e6276c4fb80870309023e6b5808f02c616ac6de84430a9600b428984030412261c1c084d502aa1812047cd6b011e1ffc0b185ab1b7a110c2b88bef0702055467b85230a9a000453680d50e4221c45508a010eb201da047ca6d0a32058c0d1896907ce38dc0848bed134e12d40198573021e20cc272808f13ed043e3f0887309e6363c192408f821200cc5f684b513d6058c4d3896907ce1e5c173838b021e28445098a0b09ca023a087ce37021e255a084cdbd068a16ac39b844302c6068c4b48a7b021200cc3618c01041215cc246872102e621cc1738b39055e060e66a82c8822b27b451c8a6513aa04543938ae90b921cf20bdc0cb158206fa0b3c10f053104fe393813e82c721bc6d584cb14d9056e20a85cb1819045675189ec818725b40d889e081430e8c00a408d942228cc2968a5880ef2a244f6406b833215340354059842a085c339804c802336bc03c400180ee01643b3896905e2058c00080111c4e007e1f380490332154460e81151902056c0bc85d9099e350a008c16300b21d9c4b4815f1c4e00060008969003e21ac222400182f616cc046816709c2007c4b4876700b200440b180f714aa29c400089bd055e299c156818313de1c9c1e180c314761da453b81ab083602820c1c16512d105ee4b488c5055903de07b87db0bce133c435416382c6007c4b48a6702ca0f9c00f89ef0e4e058c00889690c6602340bd8a550afa286429c84e1000226f41578cc314be))) (q (q (ReplayFast.packedGroup 6 0x68c015803100be011c02a88731b1e148c2b981990642225419c85a30daa09b202ac0030062017c0048073008e181c32483e7108a2c5c4598ad91b26252400181bd038a002403983e7055e0ad4162873308f6162420e868902ce2712018c00900e6011c0048a37000601544398d8f0c0e19241f384e50a6614dc018839b00ba20d44c7805712cd01761cd805d12d6015e1ac8755006900c6001805510e6363c29b83e709ca002430386490062015c4c588351381015e001860705620d3c3cd88d51112259c399857b00690156001860707ce211455e8993131213946e54047801e023c06d403991920aac3c487fa8033065c00c4027804e00e452f8a7b0006003c53a8a2b07ce1384533860714e21a444de8b030ea6275c15788351a561e743ca8b1b134228643ba8ac5164a1cb4149852b0642007a01cc00f004e011c01c8a2c808f003c013804714c201263a58a5c808f0004001802707ce13840d180470e96299404e8873085a363a023c003001e0f9c2708a690c0e2764157879910e203e46c74027804e0402020c00f162900fe10380c6804f00040078027185a003c01380fd004e061c01f8009025d00fe001800f07ce00242708e37007e20cc22580f0807f003c1578352807b000c1648a910e65009e0138100805b000c24f40278126003c00183e7034600242708e37004e29842c18073179a1e6c444874f0e6627f41a789e7073600b4082819f008d00b60078003004e29841f38009179a1d3c4fe81a309c2017c017802d0081009e004802700c2000400183e70012068c00b84e1026a160c0398e37007a2e4c02382af138900f600184e1142628d41f588471a560b0c1db4027801e009c6cb864900be026a013c009005601cc013802d801e148c00484d507ce14ac3a780ff0bce22b40f9889c804f068c1f384e10b061d84047802d004e1c844398b010192047a016c00912fd00ae007800914dd009e4b4802f1bea073402a817f112900661b2803e802f003c53740038006003e007803d0031003e00c800f039229b4013801916be003e00b800f18f6018c007c01700320d54007401d900e2052007c02b002e00641aa8a6d00ae003c0d1802f0032005c4e982af144e13840b28503027e010200cc019003a005c44b8064803b007400b801906ee00b40448444805b29b400ec0170032003c0138131133a003c00c802700ae005c098801d06ee2d1413d8ae51132362462c89d3000a12d4528802d056e0102016c9e701862f4c309401d802e04c40b940198032005c564801c803300640078017005a01245368089026e0f0c33d404982ca005a016c019145626f452a800f1342275c467801714be0f9c2be84e102ca299c51d876913de1c9c0a2401d94da006602480170cb200b4024801d025e068c0168049003a005c3588019096a269c02b8001001e37f45a280870af621ac24789eb0c561914336872110e62ce4419899d1142321c17a8a1480c7005c44b802c8093005c0168897005a015c0168001001e005c002808702ca00244d384b50083365c71b8a8e803b005c0078aed00ea079c4354019985e005a007c017001e223c00b8049001e1ac43378b8b054e02045a4806c801f012400b801d00322d7c0008041147627244d78165001e225c15784b504f6018a020c049002e007400c800107ce13940208165112e12d44d38a6d00c70414023401d8092018c00e8009146d007602483e70012139400b8001011a00140b289a7096a0074023ce37026a2a3a00ec04907ce002400b8165096a269c0d18897011a001400084e503f6109c02380911c6e20cc439801c8123293451189cf0b7a25ea00ec7211b1e00745124047802e0484023408d8202012202bc057002d012600b8027009237f4075844510d60d9c242848f0ee629b2024c027009229b2032c027002e0ddc2224049804e275c52f8a670c0e29ec51d88cf14e2005c04683e701662b240b284e514aa1da453b8a2b13de094c024857d0e4e042c0d380650ed620cc1de841b0016210c40c884d01d2039c4de8441019207aa046c02714ce28ec538801714322b2451580b314aa1da425e40818d6230145c640638b76005a010c4e1054500763248a4f13a225f405d82af0f3a1c6c41e8775165a1f742c5858f09fa17440e28021003a037c07d405783661ae444c80a916f500fe13e83c680671384390876110e616142c08b390ba225041268056805729b4013c01707ce00b45a68ae50af61a3c01f8027111e07240ae85ab115204fc71b89eb048209ec05a843b0a5631640488873108a2c0441984f5056e0afc15e89cf138e02e44b540279ba600b401f8017169a049c1f3802702ee055c07b855504f614f4025837700c61b5c178815116262b94347857b0d4e00ac21d80910cee21cc438884516ca00cc38b8cdd036a03b4252861d011a2932019cb010aaa14f4040883309f214d41ef84a510da17141684027807e005c0168027159200cc178800502ca38dc25a8e7514ba267c5328a3913aa27b447e8612807f005c016812715ca0c6c01f813900d100fe00b802d169a0c6c64d4033802e2b945a68857030100b600b802d111e00fc00280331196267c5328a3913aa051c53586cb021100fe00b802d1bfa15ec4478659034600cc4ea8a53147228a40678abb130229ac00b8659026e04243fd8a9b041e) (ReplayFast.packedGroup 6 0xe5425c84d90fea3364239880307e500c61b18824801f00bc536802f012e26f44f781a5109a209c3f087c3069e0ac45338021017e28ec1f3800d14e2233c4eb803d1456160c410800f134208040f48abf12a20e241c8839300621b2c36686e90e92185410285c30ef621fc0224031984200c2007c02f13de26f41588097069e28ec1f385831042260c0cc89d7034a209c3f084e5119e003400f83211432003c293838915d21cf430683e101f500f601780bf13ae025c4de81a5104e1f841a782b107ce299c0108a3b09ca233c00680271b0600f44c180e5015e2b0c09e83cd0b220e4c4d081ed024a1bdc5fe8a18807b1aac4eb8a67033200cc4d08abf07121bf43168631080619ea019c2a1040e3a1c3fd8194804f275c1f384e50576286420b8bfd130606642a6856900ce33da010c02f14ce0034013802114be29ec536800d005e29c44de803313de275c30383e71476139415780b3109a032c04b869101be0f7c37989a107360e9c01e8983024e047436587fb0c7a058420d838c807b15342f28345007900ce04b86910c0e0f9c46782b1034a0d3c413884d1476139406780c901be030c0e2888907be042c3ee8063059215ec0a480ad089e144c2a5854d143200cc0038408806728ec4c1857301c500c60a68642805f003405f80c70152024404080890c9e01741f3806b09ca00cc01780610062027406a801700da00dc077872101f2100c0c486310d0e186436f801b0daa041c29b808e820f066437e828e81df07a4439887102d202cc55086cd02d60baa019c00d07ce031c03584e5017e024402e80890102193c05481fb00020274018861101aa01b400f8125011e03e40468721006621cc30780b281ab193c299801d033a1c82063c0bf001a1d2c08380db01aa2604063899f0cae03bc4388aa113aa04f451c40ef801a260418880e18b3a1c82063c00d020e1d2c4c0831100620f9c06389d514720abc07284e50b8e285c0928a290b060f4c69c87610a3a206431a80b481ab00343a588cb01b6041c05f8a3901aa00bc4cf803113aa04240d28a6b01de0e6c08e86cb0ff61d040a3842d01c206640c787551b06100c09f411d914e04ba084c1e9001a041c157865700621d2c51c87e1109a21cc55f85910e420e2428a842d0a66190c50b8a6b0d9604740978ad51d3215a206ac00d07ce1d2c51c84e5017e232c06d81070002275401882af0212007c06a8a170e4221cc43c8871034a2abc5b280ef15d22e6c1cd81210b863c4c108401f8642007c092c54b0df104260638a39085a14cc0fa8a16818f148c4c0810d0a921be450b40bf81ce00360008009001a005a05dc655017d02964ff89f7138627cc4c68137045500360068054811715fc510403f8d823054034400d82020034015401d8caa0422006c141030e00241f3803f010e022c052852b001a28d451289d112fa266c2c182af017603943b0801d03fa07fc42d400d810e289c4bf800d1339029600480a514c500d60cc84d50aa200d46fa88ad09da175c36a85a30f6902960048a27118e140c51b89d3133a021415786571bea1c842e186d504d20292045c03f0282061c00483e7024a19bc0458145054e2254190825d0b460ae201fc141001204940d0803f010b298c4638a3713a62854375899d0a66053c390403f828204940d0818700120f9c01f8084811705c4337839b03be368c063808b056502165318a3713a62854042897e807f0a9c3378385007d0516513897f0a8627ac5138bbd150905060048047002d00362c1800c827f1bf4318413d855e071a09cc6550a7e1c8209bc6570caa263a092c0310201033e65280ce804300c408080e68007000c010400f801e049204ac00f0129007e007801e8263003c0bc409f8006027a05fc003017d04be0078248824f000c4ac40bd801e02f2090c00302b1047e001876a8227000c54e410b800611ea084c0031261040e00185c881ff003c23440fd8006330a052c0030149026e007809a81f7000c62540f9801e03e207bc00f06a503ce00780f281e3003c07840ef801e03ba06dc00f01b503b6007866681d7003c7a6401b801e006a074c00f1bd5039e0078e2681bf000c58d40cf80061e52064c0030f35030e001871a816b000c3cc40b3800620ca054c00f11a5027600789d8812f003c53a4093801e281a048c00f137d023e0078984811b003c5164089801e29ca040c00f14d101d60078a5680db003c50d406b801e28f2032c00f14c1018e001873280c3003c4d14049801e27c2018c00f00622984024800f006229840558031001238dc5e68a59004e015c0308d9700be2342030c003001e0f9c0048a3309ca015c419887312621c84508811b06b206640358df5027a1b1a02bc00f01f900c600780311c4e003c0048a6f0062011e0048d72807b1424287857b015a00f2018c00f006237ac03180570062009c023806110e6363c3a58a390b3a14cc0af8a1680c7000c02b80310346011c303864907ce1d2c4cf8a39038613944ea82af0e5d018602b803107ce01842728de880c3000c3a5809c80af00c401381a3008e017402b8003001e181c32483e7147a13944988833143621cc6c7853702be261202bc00f0346017453983e713462db402b84e51479017600782af13b1015e001800f0c0e20cc4ec81e9022500c6018802b00ab00244864031804e)) (q (ReplayFast.packedGroup 6 0x6e0068003015e1d3404240038116000c00f801b01ce00040cc81d70016005c01b8631006638c40138e9d0daa122200dc00101160f9c001800b003e003417881d70092011404381050bc203d40fd80db0e9628a44ea8a171472160c20b80571016209c426888b08ca056c01482e104d2190c07586cb025e0b5c00d8ab90c76370a02bc00103ae29ac05b81ba8093000432284c2808b000c073401f8002002c1f380ab0002002c001808b014a0f9a001c0010016022c1f38045004a04ec00f804900ca0234040809d00da01d415b8002803f04ec1f380f3003e03c43a6805701ee288404d8a0e8117000404582db004200344e9830512fd022e006808b019202bc03dc74b00f5022e006800901920254057808b16fe1d34042805f13a60f9c0068305056e25c404f8974819300041f3800b019202ae0248065010201ac04e80ab00d9032600080b900160f9c078874d01ee03cc02b80ed0156283a063c64f0cd102fe4ea8303133d022e045800c8173074c00040b781fe2b52059c305138902c60308303013902be04e8305011d02ae15b809e812b25f418289d08123271c1828972811725b418289c0810b2734182897880a7000432f862b0c62084c6c185110a1201e43bf82d305aa1184029406f80020c742a689ac80a717e4312401f8b06022a006c01f00a601ac0068049011e14dc1f384e501120204327809d01ca0adc390887310e202ac0594053801a007c040804901d2022405483e700a601b404e809500d5007e00687530e9600040068091010a01bc1f38a6513da232c514810d130213844ea8a39003e191432b84c3133d007e0728721003e21c4055caa116ca0d32037c74b00020034037805303320c74042809107ce29945148a17022a04e4439887116022d941498a39015a119417780dd0221021600680850ea502963a58a5d14ca27b451489d5142e04542c1809b89c20adc07e405380a60002048c00d01221d4a04ac2b701a90246000806f001a021406d874b182e02540278a171302152439088711542024204ac00d010a01bc04a80ea8123013c048802114d50256000840304260cb2048ca6513da27544c0899f056e071c51c40858002003453d874b0122014c04280e0809f00042a680d1063a066408b81d3009d02461f38a5d14ca27b44ea8a17056e027c51c40858002014c0068a7b10e621144598a5d14ca27b44ea89810c0e007c51c406f801a039a02ecd850c56120c013400d8012003400b405980b2195c04d40598e9e2632023c09b0e9e1662006c055008e0024006865714c50036000800d004a00244ce40478012298c000800d004a00240428001008e0164006802500120684295872110e22a844f5897f13a6267451b82b7038d0166000800d004a002402e8046806b02ac324809a801b0024006890c803b1d3c052400d801a365c09a805f01e200346cb813500be19243a68a4c801b0024531801d008e0034390852b006a0412006c00900e6007402380591c6e0f9c4398871108a2c0404888b300de021c05a89eb056e25ac4e3898905020032037c00900bb00d4042405980be011427f87210002011402f82a70636002471b83e710e621c44228b6501222b640da805900ba3ab42e1808700de04cc15b80b48123279c4e78bcb1445017600087e903f1011600082a7063606642af401d8012298c00080091c6e01cc1f3801d1b2e0114390852300ba10dc02585730236024470682b7015e02541ef8d9301be210c2728aa102590256000856702560dcc1ac826309aa02541ce86d51cdd0256000856702560dcc1ac825f012a0f1a057c001086e383415b85230ace15cc095837306b2097c025800907ce0e241e3809507be251406f409589aa142422985eb0de21d22048c96d0a6e278202ec01d1b2e01140028720808b00746cb874d001238dc039887310f221c45578aa116ca011402e8d97001238dc0428001086e012c422800907ce13542a589d3056e02cc2728993146607a45ef8d9280bb000421b89c1131625b43f181e90d9601741c482ec80bb0f9c3a489e10b860c2200ec74d003a04d4324805f1499007602e801d0e4101760008005086e017c2b940458012294200ec001001201cc71b804510e62114459874d0dc60f9c528843700be01744e982b7003a28da02ec9c51416007c4b84045800221e45578873108a0a9c18d80f313ce10dc02f8ad9009a27740da821503c2190420b89e0807b08744cf402f826e284c335899a804f38c4135840680431374000401f856e14dc072872110e621e443880b3155e2a845b284e915862544139839303da1bdc31e81430a3d003e000854b016d00362a184e10b060a4c08980b10171000600680e9000200bc536802f017e003c4eb839b07ce299c0108a3b09ca26f404b800d0062009c5158583007a066400f805d0daa0aac02283c70cf60d946d18ad50251017636f88a6808b15440cc83e70daa0aac0cd85ff1a8600642458130807b28ac1578a3b130614ac69c80e510322a845b2834d0169007e01789bd13ae0abc1cd800d14e2066419085e5003e0d9450c8ad50ca20252013c00f073600bc05f8031137a275c157832b07ce299c0108a3b09ca18440068a71074e13bc6c18569004e0aec4c18573104e20bc50c80e50206016c3288417023a0f3417487fb0dba1d040b081910c02) (q (ReplayFast.packedGroup 6 0x3c4a8860f0c1a1f843f287e71602028c42f87b717861b940218ae90046001c028807708ee0a4437740178052066406f8017012a02dc2008439090a2b543b9401780222164045401580220054073400d8006299c4eb8001134207a41f38a5f0c0e28ec272800b001a005c4c1830101ca003c02b80d90736306c06b80ae802f004c0088003000a0f9c533800114be181c51d800b001a28ac2c184e50d22080400f802904a6047c0678883036a018c1a2808a801b000c1f384e513ae26840f4800d009e1e9a006c00307ce13944eb854b0866034c05e806913060c04072800f073600c2005c01101cd0006001800500260f9c5338033001600ec01080171456286427085830ca228ec29384170116000406580ab068a02b41ef81bb005a202c376842a801700440098005000600cc4eb83e714ce297c53d86910c0e039c51d84e50016286433a801a8017000c00283e714761394019800b003228ac2958583001a015c02a400d8026000c0028a670c0e1a44129811f001a220c1a2806280370f4420b8a2b0172260c2b9804d01ca2ff449c882703c221145dd821a803310cc03e40178066033200ac011024a100c2a5805301d62b546c180910a25004e008800314e100460018100801f000c4eb89ef04a6254402d80c28013000c4674005812e000e00280030102193c32b865501120184007806c800700140098059000a00f4004802f00060044322802500ae03641cd80e3002a035c04280e1019206bc5fd829f1d5a301c3574015804a000c0d08b9100cd004e0088003013e03a40088003013e0014023800f8022000c04f8025001e00ec009808501ae258402084d50daa03b2009c0050c8a000c03a8073007d00460028011006a001409a8d9714f6000c02f801a8023001403286490101001600880150112024c0088025011e004c0468543010202a4001800501b2027c030809d002e00dc0be86cb028e01aa00ac0110055004e0098011002d004e00980a4802300640748019004a012404c801107ce0014295872110e62c0400a80f7015a0a4c5134015804a0064008852b00060264390887b165a226c00280b30d66026c3be801c8023012400c80e900060014007801101661acc02085a901e900460018005004a0ca400883e701ee02fc0488045002a06dc05080a6802b0f9c19d833d0476029c03f80148093029400cc00307ce0014012805701b20e6c04f80e3009602ec0c580130092035c0708085019201e40d78bfb010601fc0608019010e14ac1e38749002a01a439085c30be217bc2f5816f10e2189463b8b65122901e60028003013e01ea009c0050006027c1cd80e30176062c06c805707ce03043c483c70296004c00a80790192360c23c80688183039c05dc0030736038c06c8057000a009400480bb01ae038404280c917f606bc3a48083053e0c4c35785f100321b046b840bb8012000c1cd80e301b20f9c002802500ce052c0b68b910d82004c00a80f103de08ec03c80c880cf015c1e38313054a06bc0428091119901260128003013e3162008c06700920352007c03b0cde026c22b86c101220312002c005001e004407480250006036406b839b00ae005c60d80af806203ca007c0050022003c04480938eb2024a007c3e70006015c0028065004a0204303839b01820274057806b09ca02ec00b806d0062306c6c1800e8183039c008c02b000b0014008807b121a000c012805701b20e6c06b80e3124a0212002c01100f62434008807b1c6e000c1f3805701b20e6c0718925010a024400280e703161e240aa40058122000c1cd80e301b2009403d8c5907ce0014390887116ca030408786cb0e9223242ec823103c903063a680250182048a002c0030736038c01285230ae600141ac82590d9d01ee3a58025000600243a980e701b6267c465839b004e2754464859d14721b2c0a34011802201ec486801100f6029600480e880f7000c01280570066015606c80d700f5009e1cb823501c50046008805501d100460018057006603bc0138011014a0f9c06c801502da037a013c0d101e50096012802701d100f6063803c80030bbc00040118022000207bc1d5000103d6125800081e7077400040f188ea0002077c1cb000102f605e800081db054c00040eb84260002071cd7d0001038664e800081bf0f2c00040dd8232000206ccb13000101e603c800081ab313400040d38ace000203ec07d0001034622f80008017002c00040cd8b820002065ccbf000103265f38000818b1d4400040bf9b36000205bcdc3000102d62a9800081672b5c00040b1987e0002055cab90001029662d8000813f304c000409b96c2000204ac37500010246069800081170b5c000408585ba000203dc2d9000101d61b4800080e70dac000405786c20002024c1d9000101160e880008077075c000403386360002014c31d0001009e004801700122434012c0010406000a00fc001063a0d841f38b13073635f4492818b05be0f04066818d0189006e00082a706c22c4c1cd8ea6801b000406780b5036a206476982de8007000c074800d0006002406c4003800600340588003001a006c3a580be80370034001800911da00ea001c001001a000c057801b004a01ea00dc00d000602bc03d801b001a000c5bf83e7015e022c048858309c2002402f810500e602545c980b312e1) (ReplayFast.packedGroup 2 0x880e9000629b4008800307ce299c4eb80011342003451d84e5000a286433d807101ba260c01480b1001601bc0cc80df016a1aa402e40058026000c0088a3b0c22268410083e7084e0054515800b002e260c295800500ae0e6c01380310071001600280090006004c4eb80e50602160c27281e913de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h58 h64 h122 h123 h127
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z4097 u53 53),Z973,Z973⟩,Z1731,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2736⟩,⟨⟨Z557,(R Z3960 u107 107),Z557,Z557⟩,Z1383,Z2154,Z2904⟩,⟨⟨Z735,Z4028,Z735,Z735⟩,Z1528,Z2334,Z3355⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3713,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4115,Z1004,Z1004⟩,(R (R Z1796 u107 107) u115 115),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3907,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R u7 Z1978 7),Z2781⟩,⟨⟨Z596,Z3976,Z596,Z596⟩,Z1418,(R Z2196 u59 59),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z792,(R Z4045 u124 124),Z792,Z792⟩,(R u127 Z1575 127),Z2361,Z3415⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,Z1269,Z2035,Z2801⟩,⟨⟨(R Z632 u69 69),Z3994,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2238,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨Z858,(R Z4063 u91 91),Z858,Z858⟩,Z1634,Z2381,Z3508⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,Z2661⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,Z1330,(R u57 Z2070 57),(R Z2855 u115 115)⟩,⟨⟨Z686,(R Z4010 u124 124),Z686,Z686⟩,Z1508,Z2297,Z3318⟩,⟨⟨Z898,(R Z4080 u107 107),Z898,Z898⟩,Z1695,Z2435,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z4102,Z978,Z978⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3876,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z569,Z3964,Z569,Z569⟩,Z1387,(R (R Z2164 u105 105) u122 122),(R Z2909 u128 128)⟩,⟨⟨Z766,(R Z4033 u91 91),Z766,Z766⟩,Z1534,Z2339,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,Z4119,Z1034,Z1034⟩,Z1803,Z2586⟩,⟨⟨(R u65 Z405 65),Z3912,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1210,(R u71 Z1994 71),Z2785⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R (R Z1426 u91 91) u124 124),Z2226,Z3158⟩,⟨⟨(R u1 Z811 1),Z4050,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1589,Z2366,Z3434⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,⟨(R u6 Z1071 6),(R Z4137 u124 124),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,Z2649⟩,⟨⟨Z454,(R Z3930 u53 53),Z454,Z454⟩,(R Z1292 u58 58),Z2042,Z2805⟩,⟨⟨(R u6 Z651 6),Z3998,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2243,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z868,(R (R Z4067 u91 91) u107 107),Z868,Z868⟩,(R Z1638 u128 128),Z2389,Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,(R Z4156 u115 115),Z1110,Z1110⟩,Z1892,Z2665⟩,⟨⟨Z493,Z3948,Z493,Z493⟩,(R Z1345 u59 59),(R u57 Z2080 57),(R u64 Z2868 64)⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2306,Z3323⟩,⟨⟨Z907,(R Z4084 u115 115),Z907,Z907⟩,Z1705,Z2463,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4106,Z992,Z992⟩,Z1746,Z2541⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3898,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1170,(R u70 Z1950 70),Z2764⟩,⟨⟨Z576,(R Z3968 u115 115),Z576,Z576⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z775,Z4037,Z775,Z775⟩,Z1545,Z2346,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z4124 u107 107),Z1041,Z1041⟩,Z1825,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z425,Z3918,Z425,Z425⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2790⟩,⟨⟨Z616,(R Z3986 u91 91),Z616,Z616⟩,Z1451,Z2230,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z830 65),Z4054,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1615,Z2371,Z3446⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3791,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1077 6),(R Z4142 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1850,Z2653⟩,⟨⟨Z463,(R Z3934 u124 124),Z463,Z463⟩,Z1307,Z2049,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,Z2267,(R u64 Z3278 64)⟩,⟨⟨Z880,(R (R Z4071 u91 91) u115 115),Z880,Z880⟩,(R u1 Z1647 1),Z2410,Z3548⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),(R Z4162 u124 124),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1904 u69 69),Z2689⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3952,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1375,Z2126,Z2886⟩,⟨⟨(R u71 Z720 71),Z4020,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,(R Z2324 u105 105),Z3333⟩,⟨⟨Z919,Z4088,Z919,Z919⟩,Z1716,Z2470,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,(R Z4110 u124 124),Z1000,Z1000⟩,Z1760,Z2560⟩,⟨⟨Z368,Z3902,Z368,Z368⟩,Z1193,(R u7 Z1965 7),Z2770⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,Z1395,(R Z2191 u59 59),(R u57 Z2928 57)⟩,⟨⟨Z784,Z4041,Z784,Z784⟩,Z1563,Z2357,Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),(R Z4128 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1833,Z2610⟩,⟨⟨Z434,Z3922,Z434,Z434⟩,(R u57 Z1231 57),Z2011,Z2794⟩,⟨⟨Z625,Z3990,Z625,Z625⟩,Z1468,Z2234,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z849,(R Z4058 u53 53),Z849,Z849⟩,Z1621,Z2377,Z3488⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3823,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),(R Z4147 u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1875 u5 5) u53 53),Z2657⟩,⟨⟨Z472,Z3940,Z472,Z472⟩,(R (R Z1318 u89 89) u122 122),Z2060,(R u127 Z2840 127)⟩,⟨⟨(R u70 Z676 70),(R Z4006 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,(R (R Z2274 u107 107) u124 124),(R u64 Z3282 64)⟩,⟨⟨Z889,(R Z4075 u91 91),Z889,Z889⟩,(R u65 Z1673 65),(R u127 Z2418 127),Z3568⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3862,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u6 Z1920 6),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z550,Z3956,Z550,Z550⟩,Z1379,(R Z2138 u58 58),Z2892⟩,⟨⟨(R u71 Z727 71),Z4024,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,(R (R Z2328 u105 105) u125 125),Z3341⟩,⟨⟨(R (R Z950 u91 91) u115 115),Z4093,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1722,Z2479,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z975,Z4098,Z975,Z975⟩,Z1733,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2742⟩,⟨⟨Z560,Z3961,Z560,Z560⟩,Z1384,Z2156,(R Z2906 u128 128)⟩,⟨⟨Z739,(R Z4029 u124 124),Z739,Z739⟩,Z1531,Z2335,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3715,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1006,Z4116,Z1006,Z1006⟩,(R (R Z1797 u107 107) u115 115),Z2579⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,Z1202,(R u71 Z1988 71),Z2782⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,(R (R Z1423 u91 91) u124 124),Z2223,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u127 Z1576 127),Z2362,Z3417⟩⟩,⟨⟨⟨Z162,Z3775,Z162,Z162⟩,⟨(R u6 Z1060 6),(R Z4134 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R Z2619 u59 59)⟩,⟨⟨Z448,(R Z3927 u115 115),Z448,Z448⟩,Z1272,Z2038,Z2802⟩,⟨⟨Z633,(R Z3995 u107 107),Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2239,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z860,(R Z4064 u91 91),Z860,Z860⟩,(R Z1635 u128 128),Z2382,Z3509⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),(R (R Z4153 u53 53) u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,Z2662⟩,⟨⟨Z481,Z3945,Z481,Z481⟩,Z1336,(R u57 Z2074 57),Z2859⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,Z2299,Z3319⟩,⟨⟨Z902,Z4081,Z902,Z902⟩,Z1696,(R u64 Z2438 64),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z4103 u107 107),Z984,Z984⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z572,Z3965,Z572,Z572⟩,Z1388,(R Z2165 u105 105),(R Z2910 u128 128)⟩,⟨⟨Z769,Z4034,Z769,Z769⟩,Z1535,Z2340,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3721,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,(R Z4120 u124 124),Z1035,Z1035⟩,Z1820,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3914,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1212,(R u71 Z1997 71),Z2786⟩,⟨⟨Z610,Z3983,Z610,Z610⟩,Z1428,Z2227,(R u64 Z3160 64)⟩,⟨⟨Z814,Z4051,Z814,Z814⟩,(R u64 Z1591 64),Z2367,Z3436⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,Z2650⟩,⟨⟨Z457,Z3931,Z457,Z457⟩,(R Z1293 u58 58),Z2043,Z2806⟩,⟨⟨(R u70 Z661 70),Z3999,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2260,(R u64 Z3275 64)⟩,⟨⟨Z873,(R Z4068 u91 91),Z873,Z873⟩,(R Z1639 u128 128),Z2393,Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3840,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1116 7),(R Z4158 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,Z2667⟩,⟨⟨Z495,(R Z3949 u91 91),Z495,Z495⟩,(R Z1346 u59 59),(R u57 Z2081 57),(R u64 Z2870 64)⟩,⟨⟨(R u7 Z704 7),(R Z4017 u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2311,Z3327⟩,⟨⟨Z911,(R Z4085 u53 53),Z911,Z911⟩,Z1707,Z2465,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R Z4107 u115 115),Z996,Z996⟩,Z1748,Z2547⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3899,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,(R u70 Z1951 70),Z2765⟩,⟨⟨Z577,(R Z3969 u53 53),Z577,Z577⟩,Z1392,(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z777,(R Z4038 u107 107),Z777,Z777⟩,Z1546,Z2348,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,(R Z4125 u107 107),Z1043,Z1043⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z428,(R Z3919 u107 107),Z428,Z428⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2791⟩,⟨⟨Z618,Z3987,Z618,Z618⟩,Z1453,Z2231,(R Z3183 u58 58)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4055,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1616,Z2372,Z3469⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3792,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1851,Z2654⟩,⟨⟨Z466,Z3935,Z466,Z466⟩,Z1309,Z2051,(R u127 Z2834 127)⟩,⟨⟨(R u70 Z670 70),(R Z4003 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R (R Z2270 u107 107) u124 124),(R u64 Z3279 64)⟩,⟨⟨Z882,(R (R Z4072 u53 53) u91 91),Z882,Z882⟩,(R u1 Z1649 1),(R u127 Z2411 127),Z3563⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2692⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3953,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1376,Z2128,Z2888⟩,⟨⟨(R u71 Z721 71),Z4021,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,(R (R Z2325 u105 105) u125 125),Z3335⟩,⟨⟨Z925,Z4090,Z925,Z925⟩,Z1718,Z2472,Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,Z1763,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1194,(R u7 Z1967 7),Z2771⟩,⟨⟨Z586,(R Z3973 u124 124),Z586,Z586⟩,Z1412,(R Z2193 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z786,(R Z4042 u115 115),Z786,Z786⟩,(R u127 Z1564 127),Z2358,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),(R (R Z4129 u107 107) u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1836,Z2613⟩,⟨⟨Z437,Z3923,Z437,Z437⟩,(R u57 Z1232 57),Z2017,Z2796⟩,⟨⟨(R Z627 u69 69),Z3991,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2235,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z850,Z4059,Z850,Z850⟩,Z1624,Z2378,Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3824,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),(R Z4148 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2658⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R (R Z1319 u89 89) u122 122),Z2061,(R u127 Z2841 127)⟩,⟨⟨(R u70 Z677 70),Z4007,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2276,(R u64 Z3283 64)⟩,⟨⟨Z892,Z4077,Z892,Z892⟩,(R u65 Z1679 65),(R u127 Z2422 127),Z3569⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3863,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u6 Z1923 6),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z551,Z3957,Z551,Z551⟩,Z1380,(R Z2140 u58 58),Z2895⟩,⟨⟨(R u71 Z729 71),Z4025,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2329,Z3351⟩,⟨⟨Z951,Z4094,Z951,Z951⟩,Z1725,(R Z2482 u128 128),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z976,(R Z4099 u124 124),Z976,Z976⟩,Z1736,(R Z2487 u128 128)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3874,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z565,Z3962,Z565,Z565⟩,Z1385,Z2158,(R Z2907 u128 128)⟩,⟨⟨Z760,Z4030,Z760,Z760⟩,Z1532,Z2336,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4117 u115 115),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1798 u107 107) u115 115),Z2580⟩,⟨⟨(R u65 Z396 65),(R Z3909 u91 91),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u71 Z1991 71),Z2783⟩,⟨⟨(R Z601 u5 5),Z3980,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1424 u91 91) u124 124),Z2224,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z802 1),(R Z4048 u91 91),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1581 u91 91),Z2363,Z3427⟩⟩,⟨⟨⟨Z163,Z3776,Z163,Z163⟩,⟨(R u6 Z1063 6),(R Z4135 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1842,Z2647⟩,⟨⟨Z450,(R Z3928 u115 115),Z450,Z450⟩,Z1274,Z2039,Z2803⟩,⟨⟨(R u6 Z638 6),(R Z3996 u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2240,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z863,(R Z4065 u91 91),Z863,Z863⟩,(R Z1636 u128 128),Z2383,Z3512⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),(R Z4154 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2663⟩,⟨⟨Z484,Z3946,Z484,Z484⟩,Z1339,(R u57 Z2076 57),(R u64 Z2861 64)⟩,⟨⟨(R u7 Z697 7),Z4012,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,Z2301,Z3320⟩,⟨⟨Z903,Z4082,Z903,Z903⟩,Z1701,Z2457,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4104,Z986,Z986⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z574,Z3966,Z574,Z574⟩,Z1389,(R (R Z2166 u105 105) u122 122),(R Z2911 u128 128)⟩,⟨⟨Z771,Z4035,Z771,Z771⟩,Z1539,Z2341,Z3382⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z1037,Z4121,Z1037,Z1037⟩,Z1823,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z421,Z3916,Z421,Z421⟩,Z1214,(R u71 Z1999 71),Z2787⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,Z1443,Z2228,(R u64 Z3172 64)⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1608,Z2368,Z3437⟩⟩,⟨⟨⟨Z189,Z3786,Z189,Z189⟩,⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,Z2651⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R Z1294 u58 58),Z2045,Z2812⟩,⟨⟨(R u70 Z664 70),Z4000,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2262,(R u64 Z3276 64)⟩,⟨⟨Z875,(R Z4069 u91 91),Z875,Z875⟩,Z1640,Z2395,Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3841,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1118 7),(R (R Z4159 u53 53) u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),Z2685⟩,⟨⟨Z501,(R Z3950 u91 91),Z501,Z501⟩,(R Z1347 u59 59),(R u57 Z2083 57),(R u64 Z2873 64)⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2317,Z3328⟩,⟨⟨Z913,Z4086,Z913,Z913⟩,Z1710,Z2466,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R Z4108 u53 53),Z998,Z998⟩,Z1751,Z2548⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3900,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1187,Z1952,Z2766⟩,⟨⟨Z578,(R Z3970 u53 53),Z578,Z578⟩,Z1393,Z2179,(R u57 Z2926 57)⟩,⟨⟨Z778,Z4039,Z778,Z778⟩,(R Z1558 u63 63),Z2351,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,(R (R Z4126 u107 107) u115 115),Z1045,Z1045⟩,Z1830,Z2597⟩,⟨⟨Z431,(R Z3920 u107 107),Z431,Z431⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2792⟩,⟨⟨Z619,Z3988,Z619,Z619⟩,Z1457,Z2232,Z3204⟩,⟨⟨Z845,Z4056,Z845,Z845⟩,Z1618,Z2374,Z3472⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3813,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1089 70),(R Z4144 u124 124),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,Z2655⟩,⟨⟨Z468,Z3936,Z468,Z468⟩,Z1312,Z2054,Z2835⟩,⟨⟨(R u70 Z673 70),(R Z4004 u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1492,(R (R Z2272 u107 107) u124 124),(R u64 Z3280 64)⟩,⟨⟨Z884,(R Z4073 u91 91),Z884,Z884⟩,(R u1 Z1650 1),Z2412,Z3564⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3860,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),(R Z4165 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z527,Z3954,Z527,Z527⟩,Z1377,Z2132,Z2889⟩,⟨⟨(R u71 Z723 71),(R Z4022 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,(R Z2326 u125 125),Z3337⟩,⟨⟨(R (R Z948 u91 91) u115 115),Z4091,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1720,Z2474,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3710,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,(R Z4113 u107 107),Z1002,Z1002⟩,Z1768,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,(R u7 Z1976 7),(R Z2776 u53 53)⟩,⟨⟨Z590,(R Z3974 u124 124),Z590,Z590⟩,Z1413,(R Z2194 u59 59),(R u64 Z3070 64)⟩,⟨⟨Z787,(R Z4043 u53 53),Z787,Z787⟩,(R u127 Z1569 127),Z2359,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4130 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,(R Z2615 u59 59)⟩,⟨⟨Z440,Z3924,Z440,Z440⟩,(R u57 Z1234 57),Z2028,Z2797⟩,⟨⟨(R Z628 u69 69),Z3992,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2236,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z854,(R Z4060 u124 124),Z854,Z854⟩,Z1627,Z2379,Z3493⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3825,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1881,Z2659⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),Z2063,(R u127 Z2846 127)⟩,⟨⟨(R u70 Z679 70),Z4008,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2279,(R u64 Z3284 64)⟩,⟨⟨Z894,Z4078,Z894,Z894⟩,(R (R Z1687 u105 105) u113 113),(R u127 Z2424 127),Z3570⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3864,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2729⟩,⟨⟨Z552,Z3958,Z552,Z552⟩,Z1381,(R Z2141 u58 58),Z2897⟩,⟨⟨(R u71 Z730 71),(R Z4026 u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2330,Z3352⟩,⟨⟨Z955,Z4095,Z955,Z955⟩,Z1727,Z2483,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,Z4100,Z977,Z977⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z566,Z3963,Z566,Z566⟩,Z1386,Z2161,Z2908⟩,⟨⟨Z761,Z4032,Z761,Z761⟩,Z1533,Z2337,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,(R Z4118 u53 53),Z1032,Z1032⟩,Z1799,Z2583⟩,⟨⟨(R u65 Z399 65),(R Z3910 u91 91),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,(R u71 Z1993 71),Z2784⟩,⟨⟨(R Z602 u5 5),Z3981,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1425 u91 91) u124 124),Z2225,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z806 1),Z4049,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1587,Z2365,Z3432⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1843,Z2648⟩,⟨⟨Z451,(R Z3929 u53 53),Z451,Z451⟩,(R Z1291 u58 58),Z2040,Z2804⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2242,(R u127 Z3257 127)⟩,⟨⟨Z866,(R Z4066 u91 91),Z866,Z866⟩,(R Z1637 u128 128),Z2387,Z3515⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R (R Z4155 u115 115) u124 124),Z1105,Z1105⟩,Z1890,Z2664⟩,⟨⟨Z490,Z3947,Z490,Z490⟩,(R Z1344 u59 59),(R u57 Z2078 57),(R u64 Z2867 64)⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1511,Z2304,Z3321⟩,⟨⟨Z905,Z4083,Z905,Z905⟩,Z1704,Z2462,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z4105,Z990,Z990⟩,Z1745,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3897,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,(R u70 Z1949 70),Z2753⟩,⟨⟨Z575,(R Z3967 u115 115),Z575,Z575⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,Z1540,Z2342,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,(R Z4123 u107 107),Z1039,Z1039⟩,Z1824,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z424,Z3917,Z424,Z424⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2788⟩,⟨⟨Z613,(R Z3985 u91 91),Z613,Z613⟩,Z1450,Z2229,(R u64 Z3173 64)⟩,⟨⟨(R u65 Z824 65),(R Z4053 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1614,Z2369,Z3445⟩⟩,⟨⟨⟨Z190,Z3789,Z190,Z190⟩,⟨(R u6 Z1076 6),(R Z4141 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1849,Z2652⟩,⟨⟨Z460,(R Z3933 u124 124),Z460,Z460⟩,(R Z1295 u58 58),Z2048,Z2813⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,Z2264,(R u64 Z3277 64)⟩,⟨⟨Z876,(R Z4070 u91 91),Z876,Z876⟩,(R u1 Z1644 1),(R Z2406 u63 63),Z3545⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),(R Z4160 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),Z2686⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3951,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1348 u59 59),Z2117,Z2882⟩,⟨⟨(R u71 Z717 71),Z4019,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,(R (R Z2323 u105 105) u125 125),Z3331⟩,⟨⟨Z916,(R Z4087 u124 124),Z916,Z916⟩,Z1715,Z2468,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4109,Z999,Z999⟩,Z1754,Z2557⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1190,Z1958,Z2767⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,Z1394,Z2185,(R u57 Z2927 57)⟩,⟨⟨Z781,Z4040,Z781,Z781⟩,Z1562,Z2356,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,(R (R Z4127 u53 53) u107 107),Z1048,Z1048⟩,Z1831,Z2604⟩,⟨⟨Z433,Z3921,Z433,Z433⟩,(R u57 Z1229 57),Z2005,Z2793⟩,⟨⟨Z622,Z3989,Z622,Z622⟩,Z1462,Z2233,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z847,(R Z4057 u115 115),Z847,Z847⟩,Z1619,Z2376,Z3477⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3821,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),Z4145,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1854,Z2656⟩,⟨⟨Z469,Z3939,Z469,Z469⟩,(R (R Z1317 u89 89) u122 122),Z2059,Z2836⟩,⟨⟨(R u70 Z674 70),(R Z4005 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,(R (R Z2273 u107 107) u124 124),(R u64 Z3281 64)⟩,⟨⟨Z886,(R (R Z4074 u91 91) u124 124),Z886,Z886⟩,(R u65 Z1670 65),(R u127 Z2416 127),Z3566⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3861,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z549,Z3955,Z549,Z549⟩,Z1378,Z2135,Z2891⟩,⟨⟨(R u71 Z726 71),Z4023,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,(R (R Z2327 u105 105) u125 125),Z3339⟩,⟨⟨(R (R Z949 u91 91) u115 115),(R Z4092 u107 107),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1721,Z2476,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3712,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z4114,Z1003,Z1003⟩,Z1773,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3906,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1198,(R u7 Z1977 7),Z2780⟩,⟨⟨Z592,Z3975,Z592,Z592⟩,Z1415,(R Z2195 u59 59),(R u64 Z3071 64)⟩,⟨⟨Z789,Z4044,Z789,Z789⟩,(R u127 Z1570 127),Z2360,Z3412⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R Z1056 u69 69),Z4132,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1838,(R Z2616 u59 59)⟩,⟨⟨Z442,Z3925,Z442,Z442⟩,(R u57 Z1235 57),Z2034,Z2800⟩,⟨⟨(R Z631 u69 69),Z3993,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2237,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z856,Z4061,Z856,Z856⟩,Z1630,Z2380,Z3501⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3829,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1099 70),(R Z4150 u124 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,Z2660⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R u127 Z2847 127)⟩,⟨⟨Z682,(R Z4009 u124 124),Z682,Z682⟩,Z1505,Z2283,Z3317⟩,⟨⟨Z896,Z4079,Z896,Z896⟩,Z1693,(R Z2430 u107 107),Z3572⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2730⟩,⟨⟨Z554,(R Z3959 u107 107),Z554,Z554⟩,Z1382,(R Z2143 u58 58),Z2901⟩,⟨⟨(R u71 Z732 71),(R Z4027 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2332,Z3353⟩,⟨⟨Z967,(R Z4096 u115 115),Z967,Z967⟩,Z1730,(R Z2484 u128 128),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
