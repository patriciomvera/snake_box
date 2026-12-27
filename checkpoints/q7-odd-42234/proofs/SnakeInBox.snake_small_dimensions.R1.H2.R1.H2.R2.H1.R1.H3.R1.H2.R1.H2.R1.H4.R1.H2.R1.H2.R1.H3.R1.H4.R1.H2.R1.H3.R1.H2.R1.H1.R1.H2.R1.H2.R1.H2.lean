import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 7084346957107568115856) (lf 5436448837) (lf 136905372803303)) (node (node (lf 1220629) (lf 12885991488) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 14832787653) (lf 13577312604388730732592)) (node (node (lf 102815008776339) (lf 119856968712216) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808193998979228) (lf 123709890977949) (lf 69826438225983)) (node (node (lf 7084274890716363292816) (lf 123158724870216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13490495683) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 1188972293469110281) (lf 3359079) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 99517816152213) (lf 8707854109071898132676) (lf 9150666052579047833768)) (node (node (lf 47830836387863) (lf 1523847) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280857) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 105015911309487) (lf 53332690034767) (lf 140203773386943)) (node (node (lf 1035927981531652230) (lf 136354072559706) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 118211393167559) (lf 1859779) (lf 3211553))) (node (node (node (lf 1679533) (lf 3506545) (lf 1679533) (lf 1679533)) (lf 105015777091763) (lf 14966972615) (lf 16980484301)) (node (node (lf 7896026205551489900678) (lf 12080783412) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855787295844221082) (lf 1794139) (lf 141303956185273)) (node (node (lf 4228112411) (lf 12483739702) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779568176) (lf 123710025195727) (lf 141304224751857)) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135164195684672269221896) (lf 129757942939812) (lf 3506487))) (node (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 66524279136309) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 101715094462613) (lf 15436226662) (lf 101715094462613) (lf 101715094462613)) (lf 103916399665325) (lf 8191345281055680184474) (lf 1711436585126035516)) (node (node (lf 53330676293663) (lf 15436562534) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595545776) (lf 8265145767599913156766) (lf 3219847)) (node (lf 16040452263) (lf 6107537483) (lf 1071983720075411622) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 7315497029) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 15033475168) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297269) (lf 14765670596) (lf 141303419363561)) (node (node (lf 837756402579759250) (lf 136349643374616) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956063) (lf 139103053766861) (lf 1720444884026638398)) (node (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (lf 13758963909) (lf 123710025113761) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3506535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103915996881045) (lf 5302214727) (lf 199018987487306)) (node (node (lf 87421443301523) (lf 14630838362) (lf 87421443301523) (lf 87421443301523)) (lf 136901614182553) (lf 122060220711062) (lf 2056403)) (node (node (lf 10805813397) (lf 100067638165556) (lf 10805813397) (lf 10805813397)) (lf 140200551866527) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 1333122668064800809) (lf 131956428636256) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 127007486173379) (lf 15638225061) (lf 3424553))) (node (node (node (lf 148439304486928) (lf 3408249) (lf 148439304486928) (lf 148439304486928)) (lf 105015642841255) (lf 1712209) (lf 7584211047)) (node (node (lf 31338296188951) (lf 1523857) (lf 31338296188951) (lf 31338296188951)) (lf 1126003273486450842) (lf 1558297154224209946) (lf 16712007864)) (node (node (lf 10805829787) (lf 119858981978166) (lf 10805829787) (lf 10805829787)) (lf 106115691421881) (lf 140202833862871) (lf 141304224686273)) (node (lf 8560118009301034107016) (lf 99135754527527676485861384) (lf 196819561537606) (lf 3350935))) (node (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 31339772715033) (lf 8855446076609906966672) (lf 1144046262788341934)) (node (node (lf 101715094446217) (lf 16644186232) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021021) (lf 9224371956382669815962) (lf 139105067180253)) (node (node (lf 53330676293657) (lf 17047175294) (lf 53330676293657) (lf 53330676293657)) (lf 9445602263833815416992) (lf 9371950412022486253726) (lf 3514795)) (node (lf 62126769446953) (lf 120410282221763) (lf 62129454243881) (lf 3490121)))) (node (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 14832738507) (lf 16175145129)) (node (node (lf 12147925139) (lf 16912523388) (lf 12147925139) (lf 12147925139)) (lf 101717107875993) (lf 14765555860) (lf 141303419347177)) (node (node (lf 2214830107) (lf 100066832859176) (lf 2214830107) (lf 2214830107)) (lf 106115691405487) (lf 15101304989) (lf 141304358985951)) (node (node (lf 810742502202318980) (lf 126458199326806) (lf 810742502202318980) (lf 810742502202318980)) (lf 47834058006599) (lf 141302345474209) (lf 3375385))) (node (node (node (lf 1286289) (lf 3457387) (lf 1286289) (lf 1286289)) (lf 846776247694688404) (lf 7449862223) (lf 8389501005)) (node (node (lf 118208171548823) (lf 16644104312) (lf 118208171548823) (lf 118208171548823)) (lf 9150418326558640242840) (lf 53332287348761) (lf 1728691)) (node (node (lf 14832345237) (lf 117659824472116) (lf 14832345237) (lf 14832345237)) (lf 9371810785588751548590) (lf 69825364451415) (lf 141304359002337)) (node (node (lf 10920940896786848227336) (lf 131956831289446) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 8486430125394151096454) (lf 15906709701) (lf 3178801))) (node (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (lf 855785096552530070) (lf 53331750395977) (lf 69826572574799)) (node (node (lf 84626873552489231146975240) (lf 13422960712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 68723839311925) (lf 122610379350171) (lf 16980598971)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (lf 141300197744825) (lf 122610245099727) (lf 141303956119745)) (node (lf 12684992677) (lf 128107132035269) (lf 131407277777095) (lf 3506497))) (node (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 1794259) (lf 1974385)) (node (node (lf 828750302635278472) (lf 17046839422) (lf 828750302635278472) (lf 828750302635278472)) (lf 139101174472877) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (lf 13624729795) (lf 53332555800657) (lf 3211529)) (node (lf 132503030849709) (lf 119860593524939) (lf 66528037642313) (lf 3211601)))) (node (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (lf 1387141674337476628) (lf 15906513101) (lf 136905372803273)) (node (node (lf 12147990677) (lf 10201653272) (lf 12147990677) (lf 12147990677)) (lf 106115288703129) (lf 1540282755513507862) (lf 132506789224625)) (node (node (lf 4093911069) (lf 117659019165736) (lf 4093911069) (lf 4093911069)) (lf 106115691372703) (lf 16980353181) (lf 141304358756543)) (node (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 1468229559387799623) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 1417349) (lf 3408241) (lf 1417349) (lf 1417349)) (lf 1396149973103861782) (lf 16040730831) (lf 16175177933)) (node (node (lf 118209782145171) (lf 10201735192) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559963) (lf 66526963769417) (lf 1024053)) (node (node (lf 2214846491) (lf 131953475846196) (lf 2214846491) (lf 2214846491)) (lf 9371806279240076607646) (lf 69825364418639) (lf 141304358969537)) (node (node (lf 128105521160359) (lf 136355548954736) (lf 128105521160359) (lf 128105521160359)) (lf 1646665) (lf 129757943185604) (lf 3424565))) (node (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 101553310987325458780586000) (lf 140203907735783)) (node (node (lf 84628054252200188107210760) (lf 14630920282) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557187765) (lf 138003676356811) (lf 1144052860663316666)) (node (node (lf 14966579351) (lf 13423296584) (lf 14966579351) (lf 14966579351)) (lf 141300197728441) (lf 140202699612319) (lf 9482770506747171569856)) (node (lf 11879702695) (lf 1044945627757707400) (lf 1071984270166999238) (lf 3195205))) (node (node (node (lf 12013723795) (lf 11275378728) (lf 12013723795) (lf 12013723795)) (lf 66524279119897) (lf 14430134467) (lf 13577312605488510992432)) (node (node (lf 102815008792731) (lf 12483493912) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 12839492372788972978204) (lf 1153060609606779068)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 8338874188302428700867) (lf 12986944728738600517664) (lf 3244301)) (node (lf 106114751766697) (lf 5436448843) (lf 16175145191) (lf 3424599))))) (node (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (lf 8855234388183685070992) (lf 6241787981) (lf 132506789404873)) (node (node (lf 29139004497941) (lf 13422862408) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 14832787605) (lf 141303419363565)) (node (node (lf 120407194820755) (lf 123155503644696) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 14832853197) (lf 210015244632158)) (node (node (lf 8264866511433774596240) (lf 126457259802696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13758931139) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 103916265447589) (lf 5436465227) (lf 7449976907)) (node (node (lf 47832447000599) (lf 12886007872) (lf 47832447000599) (lf 47832447000599)) (lf 106115288604825) (lf 122060220809414) (lf 9445818464106941382832)) (node (node (lf 10537361557) (lf 136350717116456) (lf 10537361557) (lf 10537361557)) (lf 105015911309471) (lf 69825498701915) (lf 1153061709118554334)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 127007486189767) (lf 15504007363) (lf 3277089))) (node (node (node (lf 918828892453732484) (lf 3539313) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015777091751) (lf 16040714439) (lf 16980484269)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004373065261234) (lf 52233044189259) (lf 17181909224)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (lf 11806208975238779568160) (lf 140202833862875) (lf 141304224751841)) (node (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754491495030974873608) (lf 1892455) (lf 3522871))) (node (node (node (lf 270353) (lf 3359103) (lf 270353) (lf 270353)) (lf 35737953558569) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 101715631349911) (lf 16107044881) (lf 101715631349911) (lf 101715631349911)) (lf 103916399665309) (lf 9224371956933029675162) (lf 141304224768237)) (node (node (lf 35736342732825) (lf 16107651184) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933595545760) (lf 9371954918371161194654) (lf 3350935)) (node (lf 16040583343) (lf 6107553867) (lf 1908841) (lf 3375433)))) (node (node (node (node (lf 106662426886276) (lf 3342685) (lf 106662426886276) (lf 106662426886276)) (lf 12550840499) (lf 7315628109) (lf 128108608430249)) (node (node (lf 10268876947) (lf 15436128358) (lf 10268876947) (lf 10268876947)) (lf 106115288719529) (lf 14765670548) (lf 132507192074449)) (node (node (lf 981871590655615122) (lf 138548666662936) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 139103053766813) (lf 1720444884026638398)) (node (node (lf 11611218085) (lf 139651399532616) (lf 11611218085) (lf 11611218085)) (lf 1646789) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 237585) (lf 3539303) (lf 237585) (lf 237585)) (lf 846777897163571364) (lf 6375989323) (lf 1941613)) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (lf 7084382990303170461848) (lf 999917328870719638) (lf 2056371)) (node (node (lf 12684894365) (lf 12483723316) (lf 12684894365) (lf 12684894365)) (lf 140200551833775) (lf 53332690001951) (lf 1148555359906676926)) (node (node (lf 1333122667527872520) (lf 136354475212896) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 127008023044291) (lf 15906660549) (lf 3457321))) (node (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (lf 105015642841239) (lf 53331750412361) (lf 8523751535)) (node (node (lf 31337759301641) (lf 12885426193) (lf 31337759301641) (lf 31337759301641)) (lf 1126004372998078618) (lf 122610379350227) (lf 140754200363192)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 141300197744829) (lf 123710025162911) (lf 141304224555201)) (node (lf 11879686309) (lf 114912455614661) (lf 1612349146718330950) (lf 3375425))) (node (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (lf 66524279136297) (lf 8855446076609906933904) (lf 1080995317645164718)) (node (node (lf 6789122479188201341064) (lf 16912449553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557138605) (lf 1810525) (lf 139105067049149)) (node (node (lf 87045020344130017658339344) (lf 109964048269376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13356277955) (lf 1843297) (lf 3547567)) (node (lf 1369129474381381648) (lf 120410416439491) (lf 66527500755017) (lf 3539273)))) (node (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (lf 12550824083) (lf 15906480331) (lf 16712016073)) (node (node (lf 99516339658901) (lf 17046741118) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 1761367) (lf 141303419347153)) (node (node (lf 1946378261) (lf 12483625000) (lf 1946378261) (lf 1946378261)) (lf 106115691405471) (lf 139103322218701) (lf 141304358985919)) (node (node (lf 100617059377319) (lf 131955757547606) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 1153045214564942032) (lf 3408153))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 846777897163456660) (lf 14027448523) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 16912539772) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433495704) (lf 66526426882121) (lf 137454121795762)) (node (node (lf 14832607389) (lf 119858847760436) (lf 14832607389) (lf 14832607389)) (lf 9371810785588751548574) (lf 52232909938719) (lf 141304359002305)) (node (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 8486466154191170060422) (lf 15906709669) (lf 3309873))) (node (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (lf 828762948696850582) (lf 62127843418185) (lf 8523735143)) (node (node (lf 84628054144109948558278664) (lf 14362001425) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723839311901) (lf 121510733439131) (lf 17114816731)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 106115691323553) (lf 140202699612375) (lf 141303419248833)) (node (lf 15906218149) (lf 1044949476249747652) (lf 131407277777063) (lf 3522881))) (node (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 1728707) (lf 62129856946281)) (node (node (lf 828750302635262088) (lf 92369177608216) (lf 828750302635262088) (lf 828750302635262088)) (lf 139101174472861) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 14161600707) (lf 53332555800609) (lf 3227913)) (node (lf 106114751783081) (lf 119860459299010) (lf 66528037642281) (lf 3342673)))) (node (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (lf 101716973740197) (lf 14832738501) (lf 136905372803241)) (node (node (lf 6641530511650192507012) (lf 11275395112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 1540279456911376406) (lf 9445818464107210014928)) (node (node (lf 6241394717) (lf 119858042454056) (lf 6241394717) (lf 6241394717)) (lf 140200686117047) (lf 9298167940976811278492) (lf 140204578824415)) (node (node (lf 819750800968704134) (lf 123159932829786) (lf 819750800968704134) (lf 819750800968704134)) (lf 113812943986883) (lf 1153045214564843680) (lf 3522841))) (node (node (node (lf 1679493) (lf 3441009) (lf 1679493) (lf 1679493)) (lf 170428060852246) (lf 13893198023) (lf 16175177901)) (node (node (lf 118209782210711) (lf 11274616849) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648923) (lf 53332287234073) (lf 2039929)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (lf 1581121) (lf 69825364418591) (lf 141304358904033)) (node (node (lf 101716168319113) (lf 138554572243056) (lf 101716168319113) (lf 101716168319113)) (lf 48933703852103) (lf 129757943185572) (lf 3359031))) (node (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 84628054252200188107194376) (lf 15033171985) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187757) (lf 122610245001371) (lf 2072701)) (node (node (lf 14966841503) (lf 14362820694) (lf 14966841503) (lf 14966841503)) (lf 141300197728433) (lf 140202699579599) (lf 9482770506746634698944)) (node (lf 12819243183) (lf 1044949476249747592) (lf 1071984270166999206) (lf 3227973))) (node (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (lf 35737953443865) (lf 14430134419) (lf 111225344864161882050265136)) (node (node (lf 102814874558611) (lf 105563317338136) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401697964) (lf 15101305051) (lf 1139548160517701820)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 12986944728738600452128) (lf 3260685)) (node (lf 132503030833321) (lf 5167996997) (lf 16712016103) (lf 3473751))))) (node (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (lf 8855301943827497320592) (lf 7315529805) (lf 132506789404841)) (node (node (lf 151736094523413) (lf 14362386518) (lf 151736094523413) (lf 151736094523413)) (lf 101717107974313) (lf 14161584277) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211743) (lf 16980353243) (lf 210015244632126)) (node (node (lf 8265006124671624773776) (lf 131954818023496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1614019) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3424615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103916265447573) (lf 6376005711) (lf 893003)) (node (node (lf 47832447049751) (lf 13422878792) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184553) (lf 122060220809366) (lf 9445818463007429755056)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 140200551866551) (lf 53332690034719) (lf 1153061709118554302)) (node (node (lf 31339370061833) (lf 139652607492186) (lf 31339370061833) (lf 31339370061833)) (lf 127008023060679) (lf 15906709731) (lf 3375401))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 105015777091735) (lf 16040845519) (lf 1135039063399170220)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 1558297154291458122) (lf 140754200363192)) (node (node (lf 6375596055) (lf 109963377180726) (lf 6375596055) (lf 6375596055)) (lf 11806208975238511067168) (lf 123710025195679) (lf 141304224751809)) (node (lf 8560118005452542083208) (lf 99135754527523827993837576) (lf 1612349146718330950) (lf 3277117))) (node (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (lf 35737953558553) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 88520954912905) (lf 16107315312) (lf 88520954912905) (lf 88520954912905)) (lf 139100906021045) (lf 9224371956933029609626) (lf 141304224768221)) (node (node (lf 53328528777241) (lf 16644522104) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595480224) (lf 9371954918371161129118) (lf 3449251)) (node (lf 1071961176731410598) (lf 1486237360290627659) (lf 66528037642343) (lf 3424585)))) (node (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (lf 12148170899) (lf 14027432139) (lf 16712081641)) (node (node (lf 99516339626131) (lf 16107217008) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719513) (lf 14094467220) (lf 141303419363505)) (node (node (lf 981886983952629915) (lf 139648178307096) (lf 981886983952629915) (lf 981886983952629915)) (lf 1432179870104207390) (lf 15101305037) (lf 1720444884026638398)) (node (node (lf 12148088997) (lf 119861129461846) (lf 12148088997) (lf 12148088997)) (lf 1679557) (lf 141302345474257) (lf 3227925))) (node (node (node (lf 630801) (lf 3391851) (lf 630801) (lf 630801)) (lf 846777897163571348) (lf 7449731147) (lf 8389533805)) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (lf 9150449853405433594024) (lf 53332287348809) (lf 1859795)) (node (node (lf 14832378013) (lf 105565196386356) (lf 14832378013) (lf 14832378013)) (lf 140200551833759) (lf 69825498701903) (lf 141304359002361)) (node (node (lf 1333122668064743432) (lf 138553498501216) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 127008023109831) (lf 15906660517) (lf 3506473))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (lf 105015642742935) (lf 62127843434569) (lf 7584211023)) (node (node (lf 48929945346057) (lf 12886089792) (lf 48929945346057) (lf 48929945346057)) (lf 1548349) (lf 122610379350219) (lf 17114833147)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 106115691389105) (lf 140202833862863) (lf 141303956250849)) (node (lf 12685025453) (lf 128106595147973) (lf 196819964190790) (lf 3440961))) (node (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (lf 66524279136281) (lf 8855446076609772716176) (lf 1144046262788145326)) (node (node (lf 720660063086346376) (lf 16912621692) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138589) (lf 53332555817037) (lf 141304224653533)) (node (node (lf 87046200935750735069642768) (lf 117660629778496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13624713411) (lf 53332690051105) (lf 3383707)) (node (lf 1369155862660448272) (lf 981897982156300482) (lf 66527500754985) (lf 3162443)))) (node (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (lf 837769598330101906) (lf 14027432133) (lf 16712016041)) (node (node (lf 10537345173) (lf 1105937) (lf 10537345173) (lf 10537345173)) (lf 136901614297241) (lf 48934106488855) (lf 141303419314385)) (node (node (lf 4093878299) (lf 105564391079976) (lf 4093878299) (lf 4093878299)) (lf 140200686117051) (lf 139103322218653) (lf 141304358887647)) (node (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 1013431976714698912) (lf 3424537))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (lf 1499191) (lf 14027448519) (lf 1639378441600868428)) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405299277976) (lf 48934106505241) (lf 1024121)) (node (node (lf 8117414157133615939732) (lf 123157382692916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9371810785588751483038) (lf 69825364451407) (lf 141304358969585)) (node (node (lf 101716168335525) (lf 138553901154406) (lf 101716168335525) (lf 101716168335525)) (lf 8486466157489772093574) (lf 15637979301) (lf 3375413))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 855785096552431766) (lf 62128917192781) (lf 8523735119)) (node (node (lf 84628054252200188107210772) (lf 14362484822) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1423172670715232284) (lf 121510733373595) (lf 17114816699)) (node (node (lf 14966579355) (lf 139650191573046) (lf 14966579355) (lf 14966579355)) (lf 141300197744801) (lf 122610245099679) (lf 9482770506747171700960)) (node (lf 15906349229) (lf 936859236700815496) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 12013707411) (lf 1187973) (lf 12013707411) (lf 12013707411)) (lf 31339638497305) (lf 1728659) (lf 62129856716849)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 68725987057693) (lf 1153060609606910172)) (node (node (lf 123705863954585) (lf 131954281152576) (lf 123705863954585) (lf 123705863954585)) (lf 15235342531) (lf 53332555735073) (lf 3178765)) (node (lf 132503030849705) (lf 119860593516738) (lf 62129453998121) (lf 3359063)))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 101716973740181) (lf 15906480325) (lf 132506789159081)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 12617996333166656798742) (lf 9445818464107210014896)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 140200686117039) (lf 1826911) (lf 140204578824383)) (node (node (lf 1035923583082487942) (lf 126458467762266) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 118210990497987) (lf 1153045214430625952) (lf 3522845))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 1396149973103861782) (lf 14966972619) (lf 139104396091597)) (node (node (lf 6715326495144419672198) (lf 11275477032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911276699) (lf 66526963769369) (lf 8121032761)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 35738356162593) (lf 105784551419033653416149022) (lf 141304358904001)) (node (node (lf 128105521160357) (lf 139654083887216) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453641) (lf 127558517031076) (lf 3424567))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813353) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 88520954929301) (lf 15033573472) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187741) (lf 120410684874907) (lf 8389501021)) (node (node (lf 1318945) (lf 14631256154) (lf 1318945) (lf 1318945)) (lf 141300197695665) (lf 140202699579551) (lf 9482770504547611443392)) (node (lf 16040468655) (lf 1044949476249731208) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 14161240211) (lf 12214902838) (lf 14161240211) (lf 14161240211)) (lf 66524816023593) (lf 14698569923) (lf 13577312605488510795824)) (node (node (lf 120407060603027) (lf 109961363914776) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808194401697948) (lf 123709890977997) (lf 1153060608667254972)) (node (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 21743894597) (lf 12986944728738332016672) (lf 3326221)) (node (lf 132504104607917) (lf 6241755211) (lf 15638257865) (lf 3490135))))) (node (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (lf 8855301943827497287824) (lf 6241755205) (lf 136904835915977)) (node (node (lf 86321931657363) (lf 14630821978) (lf 86321931657363) (lf 86321931657363)) (lf 101717107974297) (lf 14832672917) (lf 132507192107185)) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956087) (lf 14832853149) (lf 210015244501054)) (node (node (lf 8265006124671624741008) (lf 136352864600136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13758963909) (lf 141302345490641) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3457383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716973625493) (lf 7449747535) (lf 909387)) (node (node (lf 1252047979033116695) (lf 14362402902) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 136902151184537) (lf 118211594469526) (lf 2056419)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 140200551866543) (lf 53332690001999) (lf 1153061709118423230)) (node (node (lf 1333096279248805896) (lf 126458870415456) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 118211393151171) (lf 15638225093) (lf 3408169))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 101717107859607) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 18143619768329) (lf 1523729) (lf 18143619768329) (lf 18143619768329)) (lf 1126004373065261210) (lf 1558297154291458074) (lf 17181909176)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (lf 11806208974138999439392) (lf 123710025162959) (lf 141304224686305)) (node (lf 8560118009301034123400) (lf 99135754527527676485877768) (lf 196819964199015) (lf 3277119))) (node (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 66524816023607) (lf 8855378520966094717072) (lf 1144046262788341966)) (node (node (lf 101715631349909) (lf 16643981329) (lf 101715631349909) (lf 101715631349909)) (lf 139100906021037) (lf 9224362949183415074970) (lf 141304224768189)) (node (node (lf 53330676293661) (lf 16912957564) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 3482023)) (node (lf 1450033) (lf 120410416455883) (lf 62129454243913) (lf 3457353)))) (node (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (lf 12550856883) (lf 13758980293) (lf 16175145161)) (node (node (lf 10537312403) (lf 16644087928) (lf 10537312403) (lf 10537312403)) (lf 136902151184567) (lf 120960373522580) (lf 132507191877809)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 16980386013) (lf 141304358985967)) (node (node (lf 12148121765) (lf 123159664394326) (lf 12148121765) (lf 12148121765)) (lf 1630279) (lf 123709890896033) (lf 3162391))) (node (node (node (lf 147339658625040) (lf 3441003) (lf 147339658625040) (lf 147339658625040)) (lf 828761849185206420) (lf 6375989319) (lf 7584194637)) (node (node (lf 100615985504407) (lf 16107233392) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433594008) (lf 66526963769431) (lf 1859763)) (node (node (lf 12684861589) (lf 109963242962996) (lf 12684861589) (lf 12684861589)) (lf 7084410014100092207262) (lf 69825498701855) (lf 141304359002353)) (node (node (lf 10920940896786848227336) (lf 139653010145376) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 7896134315035445444742) (lf 15235326117) (lf 3522857))) (node (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (lf 855785096552530086) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 31338296188937) (lf 13422362641) (lf 31338296188937) (lf 31338296188937)) (lf 35738221977629) (lf 138003676373211) (lf 16980599003)) (node (node (lf 14966595743) (lf 131953610063926) (lf 14966595743) (lf 14966595743)) (lf 106115691389089) (lf 140202833862815) (lf 141303956250817)) (node (lf 15906250925) (lf 128106595147913) (lf 128108608643271) (lf 3473729))) (node (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 35737953542185) (lf 1761491) (lf 1144045712428351662)) (node (node (lf 828746454143238280) (lf 17046683665) (lf 828746454143238280) (lf 828746454143238280)) (lf 139101174472885) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 87046201075363972919820304) (lf 119859653066816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 15235326147) (lf 53332690018385) (lf 3178761)) (node (lf 106114751783085) (lf 113263389532354) (lf 57731273269289) (lf 3178833)))) (node (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (lf 1482805) (lf 14832771277) (lf 15638012073)) (node (node (lf 12147957909) (lf 1187975) (lf 12147957909) (lf 12147957909)) (lf 106115288703145) (lf 1540282755513507910) (lf 141303419314353)) (node (node (lf 2214830101) (lf 109962437656616) (lf 2214830101) (lf 2214830101)) (lf 106115691372719) (lf 16980353229) (lf 141304358887615)) (node (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (lf 1468220762757857351) (lf 1153045214564941984) (lf 3473689))) (node (node (node (lf 1286277) (lf 3375473) (lf 1286277) (lf 1286277)) (lf 170428463513655) (lf 14966989007) (lf 16980517101)) (node (node (lf 118208171532435) (lf 10200743953) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559987) (lf 66526426882073) (lf 991285)) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (lf 9371810785588483047582) (lf 69825364451359) (lf 141304358969569)) (node (node (lf 101716705222823) (lf 139653412798566) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 15906414757) (lf 3391797))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 855784546461073558) (lf 62128917192777) (lf 69826438291535)) (node (node (lf 84628054252196339615170568) (lf 14630469649) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1423205656064065564) (lf 138003542139035) (lf 16846119099)) (node (node (lf 12819095703) (lf 12886425664) (lf 12819095703) (lf 12819095703)) (lf 106115557171361) (lf 140202699612367) (lf 9482770506747171700928)) (node (lf 1062952877965025444) (lf 8560226109437932765320) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 10403111059) (lf 10201636888) (lf 10403111059) (lf 10403111059)) (lf 66524279119913) (lf 14698602707) (lf 13577312605488510992464)) (node (node (lf 87421711769747) (lf 100065759117336) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 12839366271999406604316) (lf 1153060609606910140)) (node (node (lf 123708011454623) (lf 136352327729216) (lf 123708011454623) (lf 123708011454623)) (lf 15235375299) (lf 12986944728738600517712) (lf 3195149)) (node (lf 132504104607919) (lf 1679437) (lf 66527500509225) (lf 3408215)))) (node (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (lf 103915996995733) (lf 15906611405) (lf 136904835670185)) (node (node (lf 30238650343447) (lf 12214919222) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280873) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 126455112319016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117023) (lf 53332690034775) (lf 140204578693311)) (node (node (lf 1035927981128999046) (lf 131956025983066) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 127007083520195) (lf 1892579) (lf 3178785))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 170428463505430) (lf 16040714443) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 12080021521) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138001528610971) (lf 66526426767385) (lf 1693419987324829752)) (node (node (lf 6375612447) (lf 139650057355316) (lf 6375612447) (lf 6375612447)) (lf 35738221944865) (lf 123710025195735) (lf 141304358772929)) (node (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 129757540286628) (lf 3473719))) (node (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 31339772813337) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 84122774184073) (lf 15435874321) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472891) (lf 9224371956933029675210) (lf 8389369917)) (node (node (lf 53328528793625) (lf 15033909344) (lf 53328528793625) (lf 53328528793625)) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 9482761497348356702400)) (node (lf 12819226791) (lf 1663051) (lf 1071984270166769830) (lf 3162439))) (node (node (node (lf 7748434236364146507923) (lf 1523845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023577) (lf 14698569875) (lf 13577312605488242360368)) (node (node (lf 120409073885339) (lf 117657945423896) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401632412) (lf 139103322218715) (lf 2089087)) (node (node (lf 123708011454617) (lf 119860189937736) (lf 123708011454617) (lf 123708011454617)) (lf 13490495683) (lf 12986944727638820388896) (lf 3162383)) (node (lf 132504104607913) (lf 7315497035) (lf 15638257833) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c445c4b9b8bc601bc036806b05de0da41b282970e4222f43518b9a957f2afc4254bad85a208625d5c01f0f8d2ea6183823c974f178c30687c711c92e96051816909322e8e3fa876d102615e25d0c1690af12e7e03580690096225c05f80c3050e03ca5cecaf9108d2e6e2f988e49733012c018807d02152e5e0518498972b1adc4744b9381462e463b687f509312d665ac86b2971f07a433c4b8d8c8e17125c5c29316652e263258702970f141426f4b858526094a59ec06d00d209641368b3c97070fbc2744b818da223225bfc6cd0e5e1bda5bec6cd0e5e1bd25bdc6cd0de92de65ad88c08fa721bc1a1876b8ed61f4a5bbc66f0d452dd632985c496e714a43814b718daa1c925b7c4570ced2db622b868096d70c0c5a2836496d313ac2474b678a3a137a5b2c06b00d2012c44b8097045e03ac106820901852d8e275837b091d2d86423876d10422d845ad823096c3225c43a86af041a002c1bc838f075617244704b5f841a002a5aec7bb10ca1e425adc2e511912d6610588c896af1b441614b5582d20d1a3bbc77700912d4e57683be96a320dc4f7c86513dd2d3e3298b0a969b0584182834496970a7c0e44b49904e028c3b387bf04752d1e32985c6945f01bc036872f145d2d1616f88c88eeb1dd40174b438a3a1c325a0c8f10c96239259fc31506c92cf60e3819711892cee14088bc8fdb0e5424b42fd90aa1fb217dc2fd007a0bea59cc47109c529ee3a48b3714c218f453d4b378df21bdc28c8ad495af118456b4b3580f202f2599c197038d29861798a609663106420a85b8965f0a2c1274b2b96562cb628986410de92cae53f86f50dee14545304b11875a2c42594c65d0d452c9e2f180110026220c2f7888b164b167c2de4b21964218fc31e850b00862c8e17986f896431bd437b82f10a152c7e13a801f01b51e0636686cf1382148c4d0450b8a161e0258ec31b0d9a1c9a58dc2ef04592c661d185d8962f14743834ab1825a107c5584b15870216f2589c58f09211f9e41f87e69623196c2ec4b0f8c5616e22c5c58b01e12c360e8804296170c1c3824b0985421b1a583c2a10d8921665288858960b1db441085c8960716e43768488960314a457fc3070e0d2bf62948acf15f728d424b47f9909a1fe257cc8650fe91f1e0f481b0861b01241868785106a1f1a57bc18d0c2216ea57ac5e515e70e542e24af18122041c03f4427884a109a534c29714d1204610582d904551e2614b81ff06bd1d8e40880490ec61e22577c4570af92bb641088650fc52bae3d281ac95d3041c2744ab388ee2aca573c36b07612b9614486c895c7041c1654ae18c72010a56fc2ef0df11ebe3b587ae8f5321343d44add8a5a1c2a56dc38b0b712b6631e86a495af18e43524ad58c7a2ac2569c31b14e12a3e1878a8e95a3065c2ed4a99841e0c9454c4acf8a521c1a566c55b1597198c3914ac9874a1762563c703158b29444094ac383be0172560c57f157f1d9440b4abd8c021b0a55dc38f0b892ae614486c6884f109c3814ab78016024403f4ab585361b1a3dbc85d0f6d2ace29f84a4956318fc0214aaf93e61e92556c8510f3320743cc4aab8c321b0a554c6530b992a9e1c38488954b1eec551c8650f952a863b2884a953f212c42687cc953b187c52b4a9b8e0e10c43824a998daa0b1254bc20f05be0b1254ac6510e052a4e177828306c52a4617282c4951f083c1284a8d845216fa545ca050b912a2650285c6950f122435486f4950b0e340214a8384120a241284a81835a1eae3b387aa87070e0c2444a7f8c86010a53ec609054a1b1253dc5170de9216e42e885a94f31d4436147b594a21ed253bc29b0d8927b636a831513d929d636784e294e7148c3834a7184120a0c1284a6f88de29b62a484a494d706341154a6983fe0da2533c47109f6138a532c2a503fe071a531c6370d492986178804294bf0824142825294bb1d143634a5b871e129a52cca510fc5295e14f86c894ab193c35f870514a7211c528c86510c5293e425884d1075293642786be94970e4c2e24a498422002a523c745148b0a3c3624a438506094a520c7330de928fe1d28a30947b0e2c1ee4a3b946e1eb251cc5fb0d8528de3b487e8946b1fe4426886894670a6c3a786c48fc321143f04a3188de129a517c6590d4528b6177836894570824144825294531d343614a2790ca2082512c41b0085288e39b86c6944302442454a0f8822283a50fc46f094928762de85bb083a18ec0214a198886286250dc6650886017250cc1e300b9285e39a8722942b16840054a138c92269a508c1a9104221943d24a0f88261bd2506c6b10576138a505c65f0e5e1c8a504c2370b8e281e3df8a05907e209a501c4d505912806194855d0e5527fe09982c493fb041c27149fb814608e24fcc5bf0b7218540c849f788fe11f400547818a12010a3bbc7810ec300bc3b0877693eb19242e349f390ca1eea4f8c8470eda20842e349ef904217124f6c20b05b20b124f5c3a509450e6e1cd89e987d60de24f3c78100912796432884693c70e3c2e449e18166129a4efc1970bb92776048848c93b70834110800b13b30e1424649d7812e12324eac18d0b79274e49b85e5127127461398942939f09f448849cd8912272e1c589c99392263c25c897c939312bc2598980938f27144a182731251271613082671259) (q (ReplayFast.packedGroup 6 0xa744604b918c6e1d9c037806d00d6013402788e10cde1cbc2cd86a511ba18344748c571721316623784a298af18dc037806d0e5e1a9430688e90c1e234425c8611117a178c5bf864705de233413e8c5593e21afa629c01f036131462cf818d0bfe16f2627c8e1189b193c1ca8c4b95f61c0a624c0a304ca2e5c1838c2b98561ff2516c06d00d60a6c5164c478bfe16e23c1c783009131161ca849a988717e42dc4c418d6a143c4764a638d9a212c426881715d623943978a630e45279643189e50d7d2f7e478851f11ca115c5ef8576987f0e5461ec4970ff620fc41385c494c7191c037806d0cb223841ca84970ff620fc4138a630b8930ee31b8b7e987301bc0368a638bc6298a61bc5f70d7d30d6036806b0e9223942f88aeb102e206c426881d109621b435f870704b20c0c1af4c33958a15e2618c6370d4130be5e88238958328bc39787330d7e2394466884b08ae05a45604c0182d215e455fcabf0d7d2c766008beb118a2c744664b3d85022cf445e4a2f8bc617ac2f888e1145e239258ec733163930b61b388cc985720743e082389853207440d4c278096225c04b80910179285601a803111da28543de851a976311bc4f54a1591da1b542388bb10daa11c43b3804f006a2854610c009020e2e0a50ac89710ea285260cc3d511a12ec6359820b17e92e4635b88c093ef0e1442cc5b90ba20de23dec73717ed1db644b887513ed1d9e275851d0ece23543de8bb111d23064466876d118a216460f88b9184e160c38c88dd150612c4610809d1722204a613c76d118a21645d88ab911d121663b688c518321ef442c803300620c044648c25841e0c945d3c6d505851db660c8bb111d22164476876711aa14742758ba70b0623743b684b1184722e45fccc1f17e91db64668bf91842204c3b687f5183e2e5c45c4c1f80d601a460f4c2180d601a42bc81691172307e1508bfc974f1d9c46a8c19119a2ec4474885911da14745d34c1d89a20b2260dc62d0cf12e9e35c88c1174e1b0c5848613117212d44684ba78d861b1c58486130c2a096445c88d1117a2e5c00f87ff0f5e2e9a60cc7bd176223a442c88ed0e721ae455a88c0982f1db43dd823a980b1ce4036806b06360a3c1b34bb190b2300a5cfc26704fe2ec446288b90156025c5cf4bdb95f2204a5cdc20f059521663b3804f0096141428785608f7b1d9c027804b0ace13ec2b4476797b61d9c60286c711d11d9e5ed88590ece2e6c47688f10a3a2fdc23786c30bc61ef4253838f0c1a17ec47288e10c9e1c0c60acbc90b951ef63618259118a027430685fb11ca238432787030ecb21a43b287bd0475304e025889701c201c405e4bdb90b223143b388f1173623b428e858311ba301447486b91182304c364825917b5304e47885e30c1a302430985fb11ca234447084570c9e30463818c0f8cee30364318c0b90ca20da5edc29b17b5302631688e4980f082c1624c058ece2e6c601c6b511d93006035806904b209841368bff918222e45fec09701e521663b38b9b11da21645fbc6b511d121663b388f1173623b4237851d09d6013c0258bf70d921b1c2c18565099e18344728bf904121acc5fd82cd0c5a2e2442c86e097f716a41154bf997ea23b25fbc767173623b41448bf58d7223025f7c06b00d22f0e059829501e12e6e027804b0a0a143c2b24b798c921712575c457097215da55bc09d14b51d9e5bc88e5006200d42a485530a36237428e84eb156e23a439686c70ece1b0a3b4c76910351d9e2f182590e5a1b342fd86130c2a238446888bd0ece233414782a7118a22e400f8b9b0eda2baa3b3c45704b21cb436681e9178620dc41e876d0ece20642bb84bb11720a545cd88c49787192433f4b9b8f76208411b85c716c30c0c3238724956f00c401a85490aa6146c36688dd08de01b4035804f112e21d435d86b711822fbc4628ab70e660bbc1b4829917362f0c37b8bf50436087445c820d097a0fc400586bf070a2d8255bc553006200d42a4851b17de2de4366846f009e0134025889710ea2adc37686f307e22fd4357820b041a0cbc0058725070a19ac1d5837897eb225c43a86b30b4216b40058bf3812208c255bc553006200d42a4851b17de1b34237806d00d2013444b8875156e2fcc359859f0b4206840058091015a12342d385af03860acc1174ab7806200d42a485530a361b342a9846f009600c45f98ab7021a0b945f887190ded2fce237889710ea1abc106800b070a276c2df4ab7912e21d435985a1156d2fc610582c297df1b34237804b112e00c443a82090d6616840058091017201fc086832505ca0b0a5f5c06b00d20964133827f118a2f0445c4b79806200d42a485530a3601bc036872f17d62dfc352860d11d21adc5bc4bed816628c25f5c031006a15242a986370a352fa6156809705652f9e41387670f7e08da5f2c06f00da1a8c376869e97c718043514be197ba211a5efc81317bb1db44318b8897b72f544664bd98bc6171a5ebc4570aed2f561838aff17a708dc5e8c869179f21343de4bcd8e122f2e2e38bc990d22f1e4268824978b02cc14680f0978701b4035825904ce28b44664bc1816603c25dfc457092e1fd43b688130aed1da65b6876910812ef6019887503212eee0518bb9972e2ede11d8bb58ffa2ece40e87c0968b2d1437b4bb180d601a412c827f175f) (ReplayFast.packedGroup 6 0x13ec3648b9911da1d6c14d8bf4993b13ec0674c9b86e20fba50ac0cf0a0a285264cc8690f2b21343ca4bb384721f0e3e187d510de321a3f4cbb30fd1325e39c86c6942b23b450a8bf499271b5c4644bef8e9e2af250ac0cf18ea23a43b388d508ee129450a804b112e307c05e847717dd30163a78ab497df013c01a88c90dae308250ac0cf09f623b446a8c7511d2033c23b8767006221d450f84a317de02e46028c9311e2285404d848d192b0dac63e4a15819e1b4c46a84770ece31d447484a3009600c402780351572082450a86b302120dd45c14c9391da1bfc35c88c115720a243ad8c318c1a1b22602c28f0d8e1d3c4728c0511e21b245f786b9118217ec4ed8c308fcb21343f24c9189f62372647c6530e0932363ea87c29917171c4704c89871e02742554c878c961c12642c2df0585320e0c681be9903012c0188c7f80f6042263ec875112e002a524c875112e292263dc59f18ed31e600483ab017a12aa63bc2090d6531d66378c0298e721d444b8b5f0d6531c604e823a98df14140674c6b8e5e19646324c67940a1fea62fc06f00d2225c02783db07ba0dfc1db4c5d842a1aca627c6530e052dae036806b16d52f5e2568bd697cb148c5c4481b97921c0a067c76700de01ac0188035019e146c2cd8be5019e00c401a851b11da206c3b38bf708de01bc035859b009a225c3a68751143e239446684a3013a1ae44608c1f13b630c42cf85fb0d92295c12c8289118a0c1c11c87c303361f542ed886f186b191c3824c3191a20e3c026804b112e013c47083b10c9e179c00485c5017a20941448209109a1b2443486150e0a0674181824e985b17ec2ed4c11897e1afa40dc76700de01ac0188035019e146c2cd881b17cb23c45ccca151191206e067803500622364476876700de01ac28d859b11aa14c435a86b911d223043a68751183e239446688b91036298e46889db8c2631b240dc4b51892231414486c90bf6313a3ddc5e30be231b446840cf91b21d9c037806b019e276c474881b0de21b943dd88e517ca31742fc860f0c221cbc3a485e311ba238446888bd11e2233425c852304fa1afc4258847109a219443487f50e0e2e643f688d48f77276c4748c410f76234453188f113b623a446c84eb11ba31b42f185fd18be2382531c81b13b623a446c876700de01ac0348875112e319c39988dd119a0e2c63683d50bc6185c1c788bd04fa298c46a851f095e125c560cb9d0d7d298e1c5846f073a1294246807100151eee4ed88e90be2206c37280cf11b21d9c037806b09d63044633873311ba233425c8a6308de2fac39584a50d7e2b04181809d108e22e443280b30f7608e44624c1193b623a4338881b0de223642758c11188223725ccc303009600c418388c51192083c162810b173201dc2524c1191e223a42b584b90a4630d43ae481b93b623a406788d90ece01bc03584eb0b36237461888e5185a31b446885f108ae206c6358c65117a2384478859f0a461adc60885bb031a2302608c62b0c963042636c06f00d228f2618c06f00da30c2616c5e318d623842fe85ff11a222f440dc06f00d6166c46e84b900da3194478852315d6205c40d884d103a212c43686bf0e0e096413e8303185931ae037806b0b36237463288f118bf193c62f4c69871e125a62fc06f00d2148c381886910c62134432882510262bac468838b17b32aec1ea49db819e23643b3806f00d6316c47289db0bc6184c2fd861511a2238445e8649168a237422b8c5f17b23196366872297b317ec47088f10a461c0c434884d104a2f6262fc72d0e8a23c446685230e0607a45efc86b0cfe2e4641f883c968b1d0c2cd49db819e316c47288d90ece00cc43a889709d61b24361872d0dca1bb43a188f111ba148c5c88481168a167c2ed85bb0d6606d44ed8190968b0e2c44b804f11c22b9c2518b89168a23525c8c6c30e8623743968c5b00de01a444b804f0b720f74356859f0b4223441d884a311aa12b45ef4b4590d20dec1c5884d11a21f942f384ad163b0e5422b83be819f2e4406788e9009a013c336866b145f1cb451c40cf9722317c472864711b21d9c037806b00d2013402784eb168a18ac376859b0cda19ac46e80cf145e23442fe83dc945f28bc25c84570cee20ec41e884d107e212c40c86bf15d62c7428f88d4819f01ac03484eb06f60e2c24388d1145e12e422b8677107620f4426883f0fca212c40c83c90d7e15fc067825901e622e262fc04d009e167c3354b459722239432388d918ca23845a288f109d6143c46e85230e06218c432881315d623442fe8ada968b1b3462f88cd0e662d1262fc6cd00d601bc3b38c6711ba317c63288e111b213ac63485b90bfa17444688c5914c531a6366806b00de1d9c63388dd18be236443a889709d60e2c1c2848111a21acc53184a500f2002a531ca2f00d601bc63388dd11aa147c53186bf0d6e2e7c4604c678e62166a632c04f172201342e1866a98c72f6c24b4c61841a1aca62fc875112e12bc25c88d511a211bc1c586b30b7216fc4ed8617177931763a3859a98b718dc037806d0e8218343524c57871623425c8c6370c8e2364037806d00d601a42758b910b3e17e432c85b90d4a23c43a087490e8e23a446688dd0a460e2c243870311a221a443184b9109a219442588130af205a445c80f304b21afc2fb86b7117a))) (q (ReplayFast.packedGroup 6 0x34f64c084bd11f929564d589090976261a459ca55116534ee0ac80c298f3168c2ec402980d200a2610cb2b122209944794b2b84f6098c47b4b219202028c4a44a5594aa263c25b890295632a9428d8488954b12340988488952f083423a86b2952302e41284a55895e12f447f48b590aa12bc44348b3935626542588908916324d449884af127522be10a801700320952455c01b00321782454c8f5052a24a2453c6070d9122960b4827b068d228e5528340914315ec340c83d0d01227e3a48ab0913b1d2c595489b8bca295244cc47918f1225636b8c2091231b3c590400b911a002a443c885113121d6440889490cb21f4432485d9122217242ac88910a921164478844906b224c41a481d91062072407c87b101d201e43b8806900721e4401480190fe20023fec8870ff921ce3688a9090e30c3c54b405d90ea01723e4c8730f9100560068014805300340144025801a0092013c00d004d0086030802080bb21c402e4007800e0172002c00500b9002e457800a9133229c00548959146002a432c89f00152176459800a90ab22ac00548459162002a41ac8b500152076452800a901f227400548079132002a401c89b00152006450800a8ffb22a400547c9912a002a029c05300150146028800a8037006c00540198032002a00ac0150015015602a800a802f005c005402f8f9200ba024c80f00911df641a877c8ef720d43bd478d908a1e323b9c8450ee51e3e42a878e8fab2174401479d90ca200208fc7d5023d1e6e3ea879a8f0f20744034785903a1ff208fc79d023d01263c380488efb1e14024402f8efa00ba3bdc77b005d27de2d189f690b3168c42c4ccf8036333a63cc00718f1308623f8c2096431d245904b9f97d62e7a57ac64915e934e636886f89523082c5484c398e5e30e254bc6d1152d286e00d8a1a83db01940f6416b80c605aa0b7c06302dd05b6031816c83d701940f5445980ce1162505c6cd1415116e033845a941b1aac5064d378c261b2269ac74519f934ce14d881099b70a5c66d4a2d8e8a28b2663c06f198d2b9e00d8ae6966b005c59a446b80de11aa1dbc01b076d0ebe00d83ae8767006c1d943b580360ed21d8c01b076100a600a802894031b54500446d80de11b2232c06f08c911a6037846888cf01bc233409b801e026a101c06d040508060368200840f01b4103418180d606020c3c06b030d009600a8024804f0054013418380d6060a50cc01b143102f600b80bc817f005c05f40c1802e03020cdc0190335030e00b80c2840b01b4102418580d606120cfc019033d068600c81a0833b00640ce419180220642673c06b19cd32d62078cb49a6318543644d2f896e2e5a68ec20f19ad21360b482710685212e425884d0c963472696c869171134ae0bf859c9a530c0c3824ab18da20b7c55883689a4f1a7421c86a499fb1b4467e4d258c96348e11b8d2197a21c1268fc64b0ced347643487049a37097c4fd483f80b219b2418c83f1061346601180f29a2f0a9467047b9909a1ee2416c85d105934561c083789a2705541624ab18dee2ac437c4d118c5619e2687c5490e4d3436224857c9a170df41e44d098a5e1c1a683c531092d341622b8d03981e2dca680c1e7039120f641e883f103133fe051825f04762ed424e485782fa0d923edc8450fb51f6642b87d899fb0b7c37b4cfb804603aa67cc38f0bb133de5b98cf5981a19e2679c02301e11de63bc802e99e313ac2bc4cef8a522e22676c6a9094933ae16f8b5699d3154c3954ce7829204840c14ce58dae0b2a671c61b0d89338630a86c499bf20842e34c0b8cee208660588209957193c40d8caa99bb187c3644cdb831a204266cc3890b712b8616c835e8f6318ec570477f80921dfc3d847df90aa1f7a66bc197049d209642688250b8d335623885050df230ae59c84df03aa049450780429547028c6158cd08667055c0ad8a1e86630ccc02b83308feb09940b48b9706862a8c3fa4cd38a761c1a668c0a3096a126a60acc150e09333e1d7843508861a7a289c5190a2e010a0dec5130a2a010a0ddc1bd03760f72666c03f00820be2665c15b0669332622b86490bce18b433b4cc788321192662c5ef19872f9c2e24cc18c1a1b0a561c019158532fe33083270e4932f60078013091932ee30685c0997311bc2454cb791620172456c1570955222e456888b00151dfe42a877e996b0db41f74cb3801e04bc56a4cb1801e004c2474caf8e561c8c18a875e95172a2c4274cad91ca32ae32785c6995321543bf8048994b0c9412b4827819e141441348638e5a3192413c82711ca183443188f118bf1cd43614863904e23940678a1510c613ec46e88e10926317c4688395095a3292653c66f0d3d3296294865315f62dca62fc61918bd209e43188e10c92209a651c1e90d01209e50a886311da033c27d88dd11c213ac4134ca191c2178c2f38c5f11a130660378069071e0e5460c48278d7223044ed8c1f11a222e42568457072a179c41385c4993f089c2de4b998bce2d7e1ca8b78904f20844138865107e204c3f187fb078e126c063857e912f21d444b8b5e90c717ec50a80cf09d631bc47686c317321d3439a874f11ba23c446684710a52327c431886510261ae44608c1f117212c45d04c9f8e9a237439a88f10e9e233458088c50b3e232436b8bf5841e1aca5cccc6f019e) (q (ReplayFast.packedGroup 6 0x282a761cec11d860612776c75115693bae2ec85dd0cba066a774c0b103093b9e3d581a89dcb00e400680111dc707140e481d904093b860f48e970b8d3b7e15486c69dbb1eac0f481a89db71c942ae855b063a017276cc53115fd3b5e07980ef02960612714c3d91c520f7276acc8d04753b4e1ca8cfe9da301643354ecf862a21fa766c3150e721c9a75cceb90fd93b2e21e84e69d93082c4004ec78d6232f2762c0a304721f043c28b969d8705343934ec1829e061275fc2f50df21bf435581d304553af604b822c9d77126c75ccc670b913ade57683c69d6b028c1ca85ef003e33443fd87ff0f561e6c64681af01b20cf411e4eb386e610d41db4eb185ea0bdc0214a258dee1bd417a82f714492c3637b86f50b7604cc5864eaf85ce0ba42898043083a1bd2756ccb10a0a1be437a82e705d210740214eab81fe139a754c46307b53a9e1b583b69d4b1ae44e14ea39c1a0b2a750c18d0b753a7e0f485f30cfd058e1698163068d39b628786f50df2075473680430832164c2ce83571d3b053c0c04e6d825604bc7364e9b91ba001442a4e998512093a217c761085d3a5e41086789d2b156c331872a9d27054405e442f885e051e0a389e69d23065c14981c49bef1d3c6fb4a85891612340998a849d1f008c1ec4e8d8b6616d42104e8b870e3902744c50f0b253a1e00380169d0b003c00984909d07129c2208ae69d0312fc25a89949cff0e346214e7d8a6a1c0a73dc4610b3939e6038809a9cef07f43504c4b8ca20e446254e758ea235f2739c0d90f361ffa738c7511bdd39be02c80be9cdb1d0c28784910b3a165c21b84150d860f442334e6b88e213ec24547638ec614f2734c5150df1399e2cb859d086e119a732cbc715e5398e2a585471b91398603380650cfd29fe3208a7e9cbb04a42ce4e599cba396272fc00f0026143c2484e5d80d601bc3b3859c9cb7143c65c4bc582fe2f1272cc06b00de166a72bc6a90915381e2cf8e069cab10bc1e34e5384ee09bc4bb4e518a1e390a727c4fb1c9b11c46f44e2b8c021b22705c4bb1c15114622b84bb1b7a11442be84f51c551f6e1be87db0ef1392e13d816906893926706848e9bf717f46fd4e478ec205844f34e458ee61de222ac455081219da721c38b1c8311bc2444e3f8d5a16fa71ec4710a0a37a271dc46f08e235ca71cc38b091938de573848c9c6b178c3644e339b6a234a713ca1f197201c47134e3180ce35a2717c5fb0d9138b607780f1025206123cec79d102538ae0af87769c5310d42344d499a92139a713c47119721224706809b06d6138401f8e2588760fba709ce1309bd388e23f8e2184221aca70fc5f90b3e18dc2dd4e1d895a386e22b8bd7023615f270cc4530c5e19da70bc01f078938560aa807e9c270554273416b82d61df43d144038afa100c2bc4e1183321782707c37b1b8d383609180730135382e00f839987320f1a704c96b0e922612703c5fd159138163ca88169c0711dc6d94e018bc617b42fb89371bf624ba6ffc8c1000a001c4074dfd895e26626fdc59f15b52026237848c89ef13dc3bd88089bf31f9c1df4df192a237c4484445189e611426fbc60d148937d632989b28f431e844f3816b0897112c2be4df3816609445188255042212241b580189be314742948db5132937be14786c69bdb0e2c2e04deb919e37a61c584889bcf0e142444de58bd6247a6f1c9390c9e24da6f0c6cf0df21bdc321850a9bbf05a447a4ddd871e0efa6edc6031591376632589a89baf02cc6eac3a5094d374e1d68dc89ba3193c4b94dcf8c9625d26e6c6130d85372e0a783649b93001c00280189b8f007c1e4480b8b3e17e42dd44f9805e202c27c4c2b8d9e1be461586f499ab10f465a4cb18d9e141437c86f503aa11c46588cd51b8a04bc0218a0f09ce01cc6a44dc588e214142454dc383a206426e0c9a70c9e26a26dfc5fb164936f622b84bb0aed36ee28e809d143d347e22b8d1e9b73237c3bb4db78976007c0b480d89b6b11bc6d9c0b3094936c63ba8daf89da114622885769b5b16f42dc81d3032136ae31b869a9b532cc42324da7816609426d2c5fb0c1a366c22b89b09b472f6c5eb4da1946a1c0a6cfcacf109a36763b5886e9b3717ec30989829b330a9c3654d9790ce1c0a6cac443075d364e2cf85fb0bb136462fc89369b1f11cc1c283789b1b167c2dc4d8b886a11926c4c6010d89361e14a86c69b0b181c3614d8380ce018c2be4d8194c21bda46cc8d9000e00143fe4d7f991a08da6bec2a70d8d35ee0b5877b0f4535e6499851f126135de6bb827d04e6243a6bbc91504ee24b26bacd7504d609dc4944d75921e09844884d739ae635d44cd8531131d35d62918529131935ce4d789990a3e26923c0c781135535c64d584ef134135be2ad855d000d35b621b844107b535ae6aa8375094d35a622a844f0eed359e35a88449acb0264176822c9ac7028c24e4d619ac2244414088f69ac309b413588f29abf05540854c538502314a6aec7b10086356e1c685be9ab3110421e83789aaf014402a85609aab006c00b84a69aa7241c4828cc911f935460ac80c09a9f12d45cb4d4d82d215ea6a5c6490c5135260aa81089a8f255c57f89409a8b115c00f83c69a87015c2b345638022003c117455f8ac601642af4d4180aa01442b34d3f82b202fa52aca551a7b34f425c84bf1205) (ReplayFast.packedGroup 6 0x1a24393400d851a02cc54740038302166a000c01300220d044478e850002223431b8cba8003000c0008341111e01744458e8500260044338864900761704315800d0d8a1d144408ee5001e200a006c011002600ec2e0862b000600041a0888f00ba222c324800d05260a3c4018881001f17a40f4800f0cf100ee1a0888f00ba3a1400180011116192400685e30c2a184c401888311120a3c44081e9001e19fc22b803a91130d04447805d0c2a184c44180030002200c2f18e8511161924449888908ae1b1c3a2888103d2003c33f4b4598ce126a449c7430d8d003e00080030682223c02e800f0606222c324800d106e29444008325197922160ef819c80bb004c0088dbe801f004c008800f1e2616f201dce5f1111003e74280030002222c77b86710682223c0068ec70076178c30a86131006220c007819d049e095c14a8807003e017402c81590176052c2338b45110a2224258839508ae3adc5bc405d80020172007c8810002220c2f1800d1d8e015c007824f04ae0a5402ec05d017d003e0008003001e203c13781e9001a078479286c7052a201c00f81af0f4a289c5a388931e4f1b343924f258c921d0c39688891126115c5a38f19904219fa77bce85001a0d044478ef3851e2972742c00100060d04447800f1c7f3c84407400f801a3b1c0078011051208ba6afcc87001532f6382889290fb21ec42743418006000435b834090f31cf443c487b940a27d243cc31b0e49158e2bf842508b50d0643d88011dfa3b1c007801100730b94118400d801a21ec763800f000600040088801007208c41728f188073000c000834100723bdc42240398002000c43e80391102200418388930daa1cdc6af43418682003443d8ec704b2158a1a0c00d10f600e44408ec7001e000c00080111de61efc5e78a050f9a32f4447822f04620a7c15082cd1006201c1a1834103d205a444688890e9a21e40018001157a222c2e4800300022af4445805d110a0e543618619103932f6006887b1d8e004c00780030002004411886b510ba3a1465e86f31c7d3bde00180010d6a3bda43fc74d1579003602e888510fe222400688930072220443e830704b63c2611b8bcf10d22c02762c3950c9e330a761c1e91a77115c33f400d801a00040018f0890ef0c9c1614037820a0b2a006c05d10fe3b1443b8039006e003c0068001197a3c64354872d1d8603b40618d3b02ae1c9a791c6050bb5391672280209abf3b1c01b800300020c0c39388010a86357a78fc2d10681029612d8305014a08e278ec5390722125a78dc6d10df53c5e30486c89d8b000c0008f090002000c7628f208a4f149c2254ec58002000c762805d110d3b1601c888110fe222443e825b1d8e00dc00180010962028c76287fd0a3e312424c88930ffe1cb43668c8d04720c0c39388011abf357c1654f118d8e1b0c30a82aa90ff00040018e5f1e411f1637b86d1100100e600180011e2e217472f887f0002000c78b885d05be1b44788888f0e8a1be427580111a66203c01c889310fa004c00788891afa201c246846f110a12c429486d11d8e000c000825f01463b143fe84990fee1ffc64682390faa1f1278cc0370026003c01d848d1d0a11c428d4f1581ae2d7411d4ef18e9e18643654edb83361782768c65519513b3e185809f04713b16009800f1acf1414593c471091d1f16263830301ea0b123bdc77b0f8921e6009800d0bc63bc4593405d88de32f201ccecf0002000c02e885d0072359c39c8b7110fd017601c86cd0e661c94768800100723b6c69d887d00ba3c6444780031e3a203c12f88771e2a1ccc78d887914fa09640068011063a06841a981be80bb21f401c8ed10002000c02e8f1f1089017676d88850e661b3428e872506060c7418f805d0a9a22247628d7d10ed3b162588ec49db71ccc3668eda9e3f00040018f1e9da300e47684a23854e288a768ced11d9e1ca2768c00100063b4440787331e431ae442e4f0f814a1262768cec7001e004411782311da20d243944039807221ec763800f002208c416c887e85ab1dec3e282d49da33b1c0078011045e0d64118403990fa000c00080391e1e3c2418f800300021ce4393851d0a9e15740ac814f1112221478a880709622e5c3ff8c8d0146000c0008ed1101e097c11d4f15801e003415380ea9da33b1c00780111e29321602b8ed0807321f464286610cca3c3c01c8f138d5a32f2788c00300021ad478f885c8073000c000888b1e26191c01c8013007600447888ec70026000c00080111e3a1acc2de880f0bc61adc4478d1710063c6c2e3882b191a11bc6be823b110a028c4034f1f9e3a3be277bce5f10b9321601c80130076004402e865f190a1a9c3668f10990b3b1c01c803b1e263bdc322887f062a321278ecec7001e004417782309e333b1c12c82611e313c6e763825904ba3c662b1887a9def000c0008f1710ba3bdc37b4f179d8e003c00886b5111e1ae443d8f15853608ba789c00300021ccc39c8f049e2319142df4f0f8daa21fa786c2d905852b763288adc82330d1408c83409e171cc46324f098d6e2112783c7330ded3c1677e8844989714e46254f038a3e2f5a780c193062e095277fc865041e200277ec6b510b93bee18382369df31adc4074ef785be21fa77aca05168d3bce11b887c9de3118c1ee4eef82b605541634a0b8a9a)))) (q (q (ReplayFast.packedGroup 6 0x14a446e806b0a3a01bc62085949ee711d47b8c47318f93dbe04b848a9d4f0f6c75383dc95c301b40358ae09edb0c3c7b5812305813dae141822c9ed307fc34e4f678c360a4c3624f6585ca2fc27b1cb4712d12216129888504a13d76117822b025e3d727b0c20b04563d7e17082e300853d760ea80429eb7084c4324f598c12295a7abc29f054200923c3c78710d920fe0f1883f06713d5625a8c3e9ea7107c09980429ea3082c75e41218242042a7a7c4df09c21b5c0a4812102113d367a386d10a2a06f45308f4985ce1bda7a3c6d10df21bd41748a609e7b18140ca85da9e6f0c7c3934eff8cca3b2e18e87249d931ce453e4ebf918a001400388649d6716844324eb1976228fc0ac80bc9d5f1d240ff86a4915f08344574ead88e23b2c59c4e879172001c00288069cdb096c11b4e6387ba3acc1ec4df3825e026a512c03300620c6c19282f8800300045124de180023ab26e9c0011d5d37260008eb09b0300047314d6b80023a1a53fc00114fd2c360008b0c950b00045424d69800239b2615c001185535760008de09aaf00046f94d558002374a6a4c0011b9135060008d5c80a700040294b5780023502028c00100a1005e000801680ab000402a40198002006259bc0011aa9006e000801a915700044554ad5800235aa44fc001113d144e00085128f6300043d841bd800206f253dc001166d29860008ad49487000453d489d8002227250ec00114c1224600088908a17000428549f980022872439c00113f1010e0008042857704cc09382c6843f000415d821f0d561ac435780190036015463e863714fe190400583ef115e37a4443881d08ce122c2448873012a04a42d884df0b2a201c2ee87fd10aa12c4445851f0bce192461f4a0d96a62de2439c00100aa087c32083ef18fa29fc15d86ab0d6201446aa848b024604bc27386f91aae1cc42b447c98b62122234bc5310e050aee000821f18fa190c289421f8002005c00d821f1462221a10fc00110e6211434b800b0576087c28788551d7e3b244288c29108e2be402a851708d214143fe84eb002e006c00a87c90a3e220c57585790aee20740ae813b16ae03b440381651ad121ce4578873110d22be0008f3690e7000410f851900a2143c63e8517115e061443a885500aa1a5c23485050ffa13ac00586ab002e006c00a851f10e620745ab83db0c3e200c0f480ed100e05a4258827b0af2207c3b583471c960b3477f86f70e5a20d2457c0010d561d146c048738002087c28287fd0a1e215428f84eb0d2e002c3578019003612b45eb88170ff21fb444585fb0bb9087e000869700161aac35886af002e006c37a86fb115e21d410f87fd10e61cb43a188351e9221545218eff0956148c384888710d221b43fc8c291a9220742568a0d092d352600086b118fa122c244812f070e3d1c0214a0d80021abc00c8017003600541ca8457111615f42ee815d02d21b04078880690e7211463e8f3d1df10aee00086af0032006c2f185e510e5087e35586f50df60aec3a18845043e39aa15dc00100a21aac37d8a0d0dea1ac463e8f490e5a211410f848f05763d2c75882f7081e352215dc0010d561ac417382bb05d2139c20780429e973be4422421f843e3be27a4c0010d62014402a8d550acd22be00082ef06960d6416f88ae8d2f1aac7a486f50e821a5c4224a0d8d561ac42718a0d024a042234bcc7d0d2d3bfe1838efe9e93000463e86ab1e922cdc3a088450d2f1a5c77c4f49800231f42898f4785ce200234bc0010d561abc31b8f3d0a26146417a818f143a2cdc34b81d69e7b000435586b10df63ac410f838d091d3cee2878f398e8e1bd2764c6bf0d6a1adc42e880f0f8a082443a826710c93afe0008f388f8b1f144004b57890e0f52521c0011e7521ce2ee888a8f8b00043e282ef18fa082c368822d10e61bec164812314fd21ce00086d104160144098850502160b223e2c7c505de0d44400820b16ad1f160008f3d05de014c4398a43052e080c0e787c4948700044398f3d05de014c63e8a431d7e1aac37b81cf083e080c0218131031a08ca75fc00118fa08ac0e58512948700044398f3d05de014c37c8ebf0d5629ac101487380020bbc0288019002e014c4398ec90df21aac5218f429d93000400c80171d923d1c10482529e8f00041778c7d1e8e21cc02880531e8629fc37b4ec980020bbc439805100a60a0c7a18ec89e8f000443982ef00a2014c7a3836905063d0c56f8ec99d921bda7a1c6cd1e853d1e177834f025a04a437c8f458d5608b2439c2ef06c20d9414c8f45024221cc4004f4580020bbc0288c7d030629fc28786fc9e871b4419c4f41825a060a79fc12702153cf63a482ef0c6e1f12641c2971905051e21281469d933b240008c7d14fe1ba437981270592200279dc6470c9e22ac4454f39916a3cde3588d549e6b14a42bb4b7b8e622dea68ec28b061e3472799c28b04a93cc605180d49e5f10dc2324f2d81760942795c72f0e493ca60a880be9e4b14c45c44f138c0a2b4277bc51f092d3b9605d8ec78aaa1292748c3b109553a1605d82569bbb37742514e5f8a6212626dfc45d0d3532f63d481ac9127194c61e488f864a2dc2446c5310e0d2226366872f0e4d220e28f849891031ce436243418e8a1b1202ec6091d2100ee09e813f0e0d004e21f83ee8023076c102400f8e56) (q (ReplayFast.packedGroup 6 0x28e47178b770e9e0a844668dff1dab0c1c7364e0f8bda17bc53188e897f32fe45fb4c8181021e6406d4c199daa20aa5fcc8bd190238bc4708bf9186223925fcc06b11ba276c4688bf9117212ec00f882708ae383c3f28dc7078e0dec60c8e4111a9383e41d806b19922372640c8bd17f222e44ed88d100d6237412c8c810c1a17ec47288e11c1e20ec6644e0f803e32f2640c25900d623744ed88d1117a2fe445c801f16ee239422b8c81119a07a46518f891075320664087390d85320645e8bf916ee2394478864b00d623744ed88d108ae2fe445c84bb104e19dc682883b11aa1f947078e4096ef01bc036804d009e317c64088cd0e9e28e45bb4c8191e201ac46e8259117a276c46888b9003e209c026804b009e05a435c88c1051223147d4879114a2307c57f88d90a3a38ec6404fa980d623744ed88d10976209c06d80d90102028c65c88d49f4f1d3c6cc4fa58e7235f276ecedd109d1dee17286fa85af1dec16b4bd98c922f6259fc19b0bb5232659f88c8992301ac46e84af192223547d1c0971971346614e80971a313e8613e86be967f0b6459f4f9f862a1c9256fc6cd0e662b7a04fc09f01b12f8e39a8be29f3b02045934f9b8e661b3437c4f97918a2b861418ae111912abe11d8aaf03593e16004809a9d33102c202857e889714b42254e598a461c0a653c2091d3132763688bf4992b11dc5fa4c279056308e6468efa983f148c57f4b4186e20ec23decbcf1cd91eee409857c80d7232472c87bb11da01ac3de88f080d73e5c026804b009e3e6c474806b04b23e1445c8c1f1bfe1b241378f9c80d701ac64e806f1f3623a42ca851d0dfe2d047cb8b3b0096013c6118c2711aa15a423886d70e0621a45e78ca70d65309e0358c9d00de3e6c47485950a3a1eec4768b411f2e0134025804f19720204381886910d61ee45c88f9f184e2eb46ff4c27993a32e42378e410122309c64a84a69f3f39643a688e50f7623b431686b911820a2436485e30cf207a47cec6151179308e3dd8c2311d92d0672c8f9b11d21cdc3a68b409f371eec6014f71952e3dc43594f998a621fb2653c20f194d3e5e3dd88ed1cb223343a88bf695c30c3c5704f958be622f27c9c51d17113e4614a86c89f1f067412a4f8d86361c9a5f1c06f00da19645f14f8b960a1f8a7c4c7a903613e1e31688ec9f0b01b4034825904f609c445e88c1031a18540e4453b814214ec24c4f7d8516335a7bdc47f020e1b5c2714f658bea324e00f827b0f8d320e1bd8b0e9903324c218cb3b09c61acc1058c80884b109421886768f7701bc0358c831cb21d0c3a3873111d21eec28e8594994f23144fdc30713f52cf635b8dfe93bf17fc4ef47bb8f760c0c59e88c8990713fc0674b3d8da21adc7b288c08f7723c447287bb1172320c59e88d499071adc46080971cb51eee3a588cd04fe2cf446a870710d22a843dd8e511822234262ac9f313f531061ba83b0876f0dd41db4c398e621be20dcc2570372094259dcf7d11da310447486ad0b4231f435b88c101222cec2d38c6f091d2cee6418b3b188223a42cf88e11efa23b461c8ca711ca192462a4c83988223a435b88c11efa23b43568c911ef6122259dcc4111d2168463e86b7118202442cf86af04b2320c11788b9031a2cea2bace9f03d215d41a34ca780de01b4026804f0c6e1a7c352872f0cdd30e62cf88e11efa23b462088e900de01b4026804f0bca239461c8637194d3e0e08382c89923033c50a84af1921320e036806b00d2013412c80eb015623140d0826b04ce098445e88cd190623027c0c5ed0b8d3df66208bf69eef12cc61f4f758d5a37a278ec70310d22f1c5a34d2d859a0862620cc4111ca1ab4413848906de122c353806f00d60134025804f006a167c6f488e107620fbc63e88d10bce1924039808b00e2139c45c84a711b223547aa851d0a3e3dda620c6ad104e12241b78c410e82122c63e88ed009a012c027809117b92d6e5ad86fa98eb041c2734c6d99be19fa620c8270d5a1b0c2d38488967f01b40358b3e973f179c7aa4b3d973e238459e84b318da23425eec6b91bfd2ebe23a8c7c967b31d42f18b3d013a2e7c47085ff117a2ebc35f8847188231d45cf88e10bf22f744724baf80d601a45d74cad95f23c7263acf7511a22e7c4708b3d013a32b4696884714a22e7c47086b50d6e23b4460859f18ea16e47bdc38518fa11d4048848b1b8a033a63ac6b511da18dc4728c751ef934b635a86bf0d6e23b42f885f71182239445e859f0c6e3a82656c06b00d232b25ffc0f301e201c40614b3d98ea34b47bd84991eea2344037806d0ff21e144348851167a17c447287030c8e1a7c31b8c02967b2e7c470806b00d21afc35b8259167a2ffa696cb9f11c217e44728c751ef612643fc8d2c9eff2d9445c4baf84b20a045d74f7d97123dee037806b0a3a14a47bbc59511b93dd65cf88e118db17f46364cad84b203c459e88b8973f124c03780691eea31045cf884f108e281457c8f771ef2234424b838f07b6183c6564f79872a194c4f74f778dfe124c037806b0096013c7bb4b9f8dfe124c037806b0096013c5cf8f77895e12cc46e88d11c9e15a40678594973f31042498f7500da01ac35f86b50d6e096447688c1173e233417783690e9223943278c3d072a315c60c4f758b8601bc034804f0bc617ac75388d09883) (ReplayFast.packedGroup 6 0x3e5447248c1806223442f186130d7e23a2110c03118ad04f6037876d0062234459d88c111da276c1c5813d18de16f43588221091d276e03788e90eda00c446885e30c2e183c35f88bd1dba2392460c06f17ed22e65a5862b0062234459d8ada8edb00c4468876d104f276c474476d80d6237425e8c91117104f601888d1071601ac46e88e906762cec637813d0b72178c30b860f16b21afc45e88e51172214c0f481690ed60d1c16686fb0dfa1b343ae413d806223441c58c6f1c82235403588dd16763ebc4728cef11e21b347b8406f8062298a02fc081163d00c601888ed0d72230403788e9104e017c1c28f73144231f2037cc0300632e040188faf00de31bc5ad406f809a012c0278dff0062316c5ca4031806223945c088ed1f0e2d2a018c05f070a04f40378b3b006600c45358c6f0df63dcc3b648c5872a0efc4f787e28ecf294438147098be2231209ec033006a191438488e9027a1b3435b87671181231657a839516a51d9e02f838516762ebc639413d91ca1c2447485f10c5601ac46e845700de2334478813d0c9623545f587668e1301340278033006a1914384872d0cda18ac03588dd11ca115c02f83b9070a231423788d5075e04f46c98ca0918b00cc01a86450e121cb447886e300be0e142d8806f119a2cec026804b009e1acc6398a491bfe2314609825b17a91db63598c731c1e0be2384c05f0b621b0a037c05f006600d43b6806f1f5e16c432280cf8e8a1b0a037c76d00de01b4067860d0e9e1a92067c05f15c223c43b6882706f601ac46e804d0096013c47284570c96033c476874516d62d943678d171afa236445e88b90a4617d425d870914b2371a5b2c7450de92b863b687390d861db402f88270b6218345208a6b95c22392527c73915691db652788ed16961db460448c988de1aca3b6cb95118223243b64a4f8eda2e54460889798de2b7a3b6cb95118223a402f8033006a23c43b685b71f5e239432285f10c960bbc3b3838504b2225c115476d91d223c403588dd172a230425c805f0d6a23b41778c6f070a1bf444b874911ca17c43b6886915423de435f88bd04b229aa512c6d10ded1e8629184ef0aed1db603588dd1f5633bc46a476780d6237425c862b1f5e239422b86770cf7293c35f4431996a137a02fc05f1f622352204c2a10d91069613d81b080bf017c4138f73091104f6472806b034a237202fc06b11ba2cec02f85b91f5e239422b862b11d217c409e81a591e2192c681413d806600d459d85b91f5e191463788e90b7a0134025804f0d9a3dcc24786b304422cf2065c4570bce19246058b5e80bf01ac46e85e31f66235425680cb11d2209c30686150bf6239445e88e1072a017c478813d034a125c3fd8a0516bd069603588dd009a012c027851d0a3e2364369876d086104f606588e90bc63ecc46a860d11ca185445e85fb11c2017c478839500d6237422b8827095a2cec0268033009e00d409e85bf0c561914335864916be1cb4366882910562f1c39286f9146e323441d8303144a0f1c33d88c5034a08da09ec6151779017e1ca806b11ba115c256805f0a52193c4f78813106e1f8c70d857d0cfe19dc1e383bf03d2102400f87610b961e84502813d10d61c2a065cfb30bc6032c2ff85f911ca1d9c5b24b59812e3dcc2474767917a00cc0c8806b11ba23542568b3b009a012c02787670c5e18b44768f79109e211c4288b9114a230a467788f10d9a3dfc28f88d90eda2d627bfc06b11ba115c256805f15d6386c2be84eb0eea2b7c46681611d3e19346544767969623b43b3883b15423de635f825904fa0a0413588cd1172231417782091d792d962f18fb3019617fc45e85f911ca01ac46e88d5095a2cec01980350b7e18ac32286b711821d9c41d8aa10d7e09641408f7e8ecf01ac46e84570cee328c68f8647119a23c456f87330d9a1d9c3914ae191da033e3168b4a81973ecc46a85e311c2033c4728ae10196289c5af40cb80d6237422b88d5072a12b442387e30d7e0f1c12c86b711822d9475d80cb11712b86067804f009a012c35d83b90c42063459e4a8b841e0c9412740cf9f662354470839500d6237425685e30c2222f406788c504d62a2c35f40cf809a012c0278b3d0bc63ecc46a88e10c223ebc5708f7911e23efc0678b7d18053efe59d86d30eda31da7dec4ad0fd93de603588dd095a1afc7bc884695c322f413b827d11822b844664fbb841202cc4424fb9841202cc14382529f6f007c0d687ab14993ed60c885be9f5f18ac31b8fae9f67124c7d8ca151c813ebe5a588ec9f0f2e047c34fad8a5a2a527d5c493142a2904478806b11ba01340258031009e00d45c485230a3a2364367847714ea137c37d83ef05be00240844a418d9a2902464c73d1191347e2fa8d1e9f530e741ea4b77870a123a5a5c6b511d22ddc027804d00962f7430a806d00d22d2a7c4c097053a08ba707c21318f92d2e0c68b4a97f3063414b822a97c71b543594b7797ee22f45fc8e0f11c2178c4ed88d10bea23945f188c51c5e0a545bb4be397f2178c45e8e0f11c2276c46885f511ca2f8c478823518262cec0268f890c8e2cfa609c82700d6237428e852911aa32e43648c13143d3e2645e8bf91c1e23844ed88d10bea23945f188f10e0621a45e788bd17f2383c47089db11a217d44728be311e2178c026804b009e))) (q (q (ReplayFast.packedGroup 6 0x4a42338594a073168c00b4aad8502007c35f8aad01ad013e13e81e9009e1afa7dbc2811f6d40de65a848ea06b10d41d750338402333a818cf01091540be0cc832b049d40b63318665169540ae3af8722a053063c7ae85bea04f35bc23c84aa953f2a7c35f50258ab612aa811c3250daa1caa810cac70af51ba610688348407076410142bb8dd21d1415d836506c204b415382c70586339c0a4821309fe042a15dc41f0dd2073c15d8042a03f0a34547501d8ca6276a80dc093045940660cb8252a02f0bb41758042a02b32e4720812f083a010a809c09500852aae3a78aaaa0230a5414980249873143c3668c38a01f1b343988d0ea01b187c805c2930d91402614282091eb9401e80388fb04ce23da803c27f04da250a74ec59d1d3a164a802ca7f0b6204bc2484ff994f63fe480050038c32317a800c6f70dea145c6e44fff8da21aca7fec6531e393fee0f48e4a9ff318f46e44d958bb636542ee4ff78a1e2dea7fac6650e49356e7fa82f505ee356a7fac6b10d5208c47f8848314fe1bea7f9c46f08ea11cc4434ff18d6202641184fef85ba0b6c0214fed8bfa04f27f5c6a90d5a16fc1c684811fd31bec7f3c2e905ce010a7f2c6f90dea0ba453f4fe387c21dda6adc6ad008629fc6ad4fe19fba29ec7efc2e70a253f763978f469fb708ac5f482309e9b1d1c7a64fd9861e093a7a9c2631df500c60188f529eaf00c47ab4f5d80623d727b0c0311ec13d360188f4c9e8f00c47a34001806200026f0c0311bc1374e0188dd29b9300c46e44d818062360253fc03114fd2c360188b0c950b00c45424d69806235a2615c031185535760188d5c996300c46584d55806235526a0c0311a8100160188004800f00c40034d6f806235ba44fc031113d144e01885128f6300c43d841bd806206f2659c031196529ee0188a7a94c300c45304a438062290a44ec031113928760188a1c912300c4448450b8062142a50dc031143527e601889f8804b00c401240278062009a50cc0311431010e01880429e7f0b2416181531e7d3f5e4d1888d13853f560188a21000a001c00d85de97830a445e04fd38062141c28180429fa3147c3f64fcf812e04ac0968ebd0d62122a7e6c27f096e1afa622c4b318893f2e1488da69f9316844224fc783a608c27e2c031000e211265bc0310aae156465b4fc380623f0c2ae855b00093f0e0188d6f10893f063928a4904ad3efe01885130c893ece018818d1d4216f420e8f5c9f6326f418389749f5f289c70d4c158c9e179c60a4fab8b2e166c20b8466940f2de450382389f2f00c42a486d51a1e1c8c1948a19094612a423d80bc9f2b1d345554f5f80623d7a7c3c1d102660bfa7bfc1d503a608ca7bcc031000e200a535c03104a6177453585da9eef049c5a94f73943e3dc603880bc9a27056c6894f3d8d5e177463c8f2983c2066a780c0310a1a14440214edd860e1c2a75ac031000a001c4004e9380620e2c6f485b90b7a2a9420f81d3008539fe4148785095a14a43f64e1b8bde1722671c2a50e9e338a707c395096a2e64633cc670939363e05c8256901f084c4074d6b801202fa6abc6650e552d4e0a88b529a9304a40c04c9b89c6104464d4cbf82b632fa69cc62d1271340e2fc85da997f054c53a4ca181fe0b22648c3a10945296630e8a58991709b44944c7d865a0cac6ff4c738cbe1c8a637c1f10d41316e16f892a98af151c2a58dfe98a700c434e869b03fa11840de8a1d0df9304e05b8050981302a40284c0388ce164a600cb910cf12cbe0c98b2e97ef05847184beb871e2aa25dec1990bb52ebe2208068972b24e4325893e97030b2c4954b6b851e093a5b2cdff065224aa5adc4e909be049c0844b59815a2cda5a9c07702112d2e01880051ad52d0635c8936967724e43248936963310441f74af5886610342344ae18326093a0c3c185030e04a401180ee95ab05645244ac383c619aa548c031000e001442e4a6b82ae2862531c0230391296601181c6949307845104a2d81761292510c0311a91285607a82ca93df12d44f749fb84ca27ea476c4bd11d927de1088a908cd300c409180428ccf199c02d86688feb12c43fa49ef84c63ad2384c4b30e11276e2f58f7691e319245cf416b80c605aa476c27f1801149e256852691d318e473f48e588de355a470c5f718a523763568ad491ab11cc4fb48d18cba3cf20a3c067028d233636a8cbe91830a2c78048bd8b42363a45cc43b1681225e03b8e92904f0f6421a83dc8edb00c40028007111508860188005000e21d209ecb1900d901be03b8f2880db00c40028007115501ae4918197136501a60188ac2809f3b9c4274033852a34da018c03111a200cc413404d85be34e2025c1a1038d00d60c885ba8067013c026804b167a00cc03788e900d222f401a827d119900d603788e9006600d4034c03304b200c4468806d00d2063430b81c8806b22f41358f96806700c44688033027a233451688ed0c2622e2019c0330062234430788e50bfa2384324803311d2178c3b6803111a21afc4278a050bfa322a019c8e90062234401988f1071601ac46e88c111aa14a43b68b3b0b72276c7d786bf17c22392019c13d119a2cec0198035044216e47d788970c8923062498a150062390c468413d8eda00c4468813d10d22a84460806f11d21afc1c589db967616e42de8faf031a) (ReplayFast.packedGroup 6 0x2a5c03c80ed055545ce1088054a2e326b42578996a2d745bc65a800522d613a28b7c05902a632d4274516d8e8a35f28b5c12702a604228b4cf5f0461459e35c8938a2cb0014782513388ee44ca893c471224e138a17dc2fb0dae169c2388ead22c70af43595161906a002c445915f93ea456e5e48c8ea28f27d474bc1e90c9218b474b511f8dae27f489e84dea227001421e8c758dae11fc63a4c95906a221c40e901d11150d2e36b8c9485f70bec88986cf06961bd2889c2fb2226451c1c2847107160e348ad860d0bf6457c19c805b00a632d423383b1226245842b38751223e1b1a8b0ccb900e2129a8afc5fb08e20c5c7389107226641128adc38d070a451c17d91130b6a456c19c8053222a457680b8bf3841a2fca8adc38d05f616d488a90f5841243d28accb471369455e4e186b513813d8e7b18960a2ab25843278962a2a72d4c2705121935227d44d34e21a02e08c217dd1130b4e451c198833500b6448465a82fb0d9e1bec27381251c42042217dd113228e0cd489081db0b6a0e141c680530916024404782fb22a3075c021514f811a01fa8a6c9c1130e26544d98c8f072a452e5e48b74a29318b44de51478b4e1b4c1c284711d5a1acc03d8800a28b25b44b58973173225d28a1c0ed048a03ca8a0c05b065d44fe23886b2a27b32d41b68054a2770824117513188e244c289cc653126d44de4a9893d132e26d448586531a362f44386513592aa098449f48b18d6e22c2899c551000e001459b5045894a31645a580b920890f361e6912ea22701648895131a24e1382897c36b075d44b64b2912b8d6e24aa894c6531369449e884848a87a30f4420a846496af2cdc5ab49d19ffa26ca4e2c9c512a2096c4bb49c5938a2742892c55709be448e23e847f00a90d2e1a586faa23f0d4488f510980e64422890c47d08fe014a88fc34f0b3944764b3911b8d7224aa7a7cf4f0b2944664c489b5132e26ec485911712a53b4e4d88985129e241c7698992a22f028c7075115a20226fc35b893ca227056c0a98cb509c144463ad86c6a21f05f4021510d9aea1afa885c7070e0a438c32790e489cb056c0a984e189c21aa4272510982460422883c5e312b225a44ad896112be44161ca8e7f16e9440e49b8931126a24fc49c892f1cfe43ea4e4c9c9130e265425689aa9c4f389c62c51018d721ad449d50ff93863ff44da470988ae1c2287ec821199143ee49b8931173224ba815c31b205543e623b84a2a1ef287437d50f5a02e0a0c11550f385323af2878ca51191e439438350ef8e76164a876cd770d7d43ae4c4901d132d43864c490e1137543a614f822aa1cf270c4cb8529135943964d385291321438e4de89930a5226a2870c9c3132e26b44da90df9cfe2e6286ec993137a26c486c8892a1b726f47fe89b09aa7354c48150d993620e544c250d7932a14a44d54dfd935e37f44e050d58df61bd416f875ca1a725144a7894d1992252a868cd1b1329433e647876c99433d7c65050cd83be0cda865c15100ee030a864c5071971431e0798d310051431613781aca187183c56d50c184260b2a4fec47f13f942fe0c68297046539a64168822913b1d2c734889ca17b1ab42cf84a7094a1104620415f82be15e40a280d8a177152c2a3905a9cf71d4c73d50b9882a106c2ce50b7862e0d9a85ac1ff0c0a071a01cc20b00713ab62388ead196a139a859c6e9046140de28284711aba1bd453f8125025e3ab481b84e6a037010c80b901aa163106c80b50af8c223eca856c51f095e125a855c55b0aba3afa854c6b3041a006a853c6af045d42862cf90a0a14b11ec05b84aa8cf717c413e81e90cf5428e5c887e70cee320e64183bea14317842ec85ff033539160b381691c89427e394872b0d9a1d7a84ec09710112fde5fb83448cf712e433d8b6ca137167c2f050998b3e17fc2ed509783be066a849c55d21253fe6366872f1ff14256056807ea127156c5104fed8b3e3fb2848c211043d423e2cf85fd1d252e6e0aa8b9aa05b1ca48168257204e4122846c90b137635144d650418aba156c846819920821abc83785e0a0830664820508d842200140cc8d8ea117006412b5089864a0cac1968eb4a10f02cc67684a91a1e1c8c1968a18a10b1b54165508394821be41798a7e9e571b343308f2a86df0dbc24450818326095a83fc48d154a026a6b7cd6f20fb064c12a507b89d61222838c29120e141e62c18488a0ef1b343595075a0da4104195871d20961782839c371002d41c619680af04a93c8e32c8f22a0df0eac00d502d817640b2820d06d04ae363c8169040a0db0cb4742506b85a20d0a834ca490bb9277e2cf89dea0cf0c3c162506586320c5c825506388ce1672830c1db0d41417e4c58fb7897e3eda82ec3df06f1416e00280071069416605c847b0955415e18c806904120a0c18b8b4b04a5415632d865d16952a065408796a0a71a8c34d81cf0401409e2ae80bb00ae175c81384ab08f60142828c7b10d3d3ede2fb8fb6a09f196439e8728a09b08241428cd6a0970eac1d68005003540660038005110d173e1048285203101b67ea806d0b9e1ab42554c018c5a3002824c1991aaa12aa823c5f3123d33a63698ce8953f12f42f98a9f1ff508160e381c503960812822c3a700a9410e104828515c1410681c85e10756005a81fc043207b0e34244503b807e)) (q (ReplayFast.packedGroup 6 0x38fa906c7351199482e49f8ffd126d38fe66a8c751c7d482617d8702a24f198439e91269e9711c426c9201223e335463a8f4a99eb2e243258cf4963b2c745769186a40f26ec32589c2a40b3ec44a7520392e60c1c4a6520189b21b5c238820b1cdd47fe10582d921e547f61c69106a31f082c8c751fb90d22f1c8c351f7978e27d28f7c05322c9325664a8844a1df150c877518f9ebe0b0a6a1c05b1a8545ee8d1888489b31364501c6cf08e2141450151538b8e264226cd18f0bf618342da85a723de0e3426c848722a644725a8c6b9125e24e449b893516a233228b0c6b912cd454e2f19153053645ea8a9c4fb08e21d6c55c86c704b20ce445786b3099e31641c7896905f625844ab8941060e330a769c985132624e448384b51da53d3e23891ad1d5a32d402c910889b344741c685b509b2457440044d9a31e184c2fd860d0b6a169c8f7820709b2458423886130bf6122c7b780991e9e454c2aa85511ee20ec42534f4f8c1a184c1c691e70bf6178c7a78338a3cf119c02c843722613d3e238848b01223dbc2fd860d0c2647dc7a75161a31e47bc30685fb0c2611c42f188b9196a016421e843318b2122c7b780990302165419cc96905f6458419c4e6f8b4e1aca26cc47115060824144913b0d66025c0488ab90eb613648ed91e7017d136626c88b9196a316473751f98d820a5474e5153a2a612928fbc51d222d47be8f7918f0e5a32c288bc95912c2445c4b151ef8da6169c8f7911ca22f256c47c9117128147be54b8800a31f463c8f751f5a2ba21128f9c38f16e947c68c68e20a287450c674844307612c764da8997137626b458e8988a38f471c49551ef92ca460c36786fb071a37248955091a1221aca8d0d1a11d0212dc4be51ed94422d2c12a51eb8ca625828f4c4410761479e29f9131196a10ec62c5161a2c221a28f2cd490b2d478e3168966a3b705648ed51e18fce371a8efc30712ad435e86b89c0a3bb054425551db82a213828aad1550e0547665c48962a3af16241b243398672257a8eac1ef03ad474e4af852912b537466e88974a3a30824142822aa39f292412a51cd934e2bcc4c041bf804e0abc0df51cb93222e5c48251c9930a241c4a790d919a1471e1688956a38b0e544278a051c35470e15680eaa38325143f6894c9b07360c46d51bf996a46cc2ab8728a37b098413c88f6a377084402851b980ee005a8dbc189045546d629f8c58a34701c400b4a0394063ab48d1848aa36710fc65a51b192ae0c1c4a051af894e01c459b51ad89be468c27351ab932e26d43f68988a3531b3c7568dc52347055488451a191fe12cc47e51758332095a8b1c4e10b2a05248985161978e3d8a893c1f70d41307600281089407137c89380591969081e1c2820685f7192c32989b0856f0a6c116424188fa1b5c8d19162840f0bec20d91750c1a090436b83030bc6169c2da85fb0c2a11c47e9916f040e2fd48d0833705b646a450184710dae178c18185fb17ea46a47e9833705b613ec309846d056e30743338447112a45828d4c21322c1467e2388c59233e129a8d0c2fb08e246847e942b78dae0ecc1d8855122c5081e1938315040e0ada8d3c1db03ad469610782c8a3470c9c2ab8006a2c7458c27451a18b6a169c12086d703b60ade15b86b2a33f15445a5519d8d66084c59b519b85b6465e0fe81d6a323441c88a5185912e12a28b7c15b22dd45e62a9914314321c8a8bac24105f6121c20d85b5220e45a62829114a2bf265c49e89531a36242a8a1c55321f1441e1059168918b27044d9915f1371201e316894e8e43142c1738d5c856f0adc0eb43d19ebe0b221e6c20b0d650d3649f8939126e24bc8bc89308693115c462433996e6256a120c3850481092e280804284830ce417d84cf0996169c27d838b090e09048c885fb220e056c2a886b30762129c1258b3506620a9c6be8355218d090617d8fd30a0a121c283838b09f60ce40ad84cf099616d42d3841b09d6154c38c87210aae0f3403483d10bc2201c30a86c7005209041a4834d03ad0906359824102b63b048ba832e900f1c8438c815b100e18848cd9115230a2a5c029832e900f056c28e85e30c2239dc83080291d820cbc0028e9b1f8a08848a188ed100d46361068b3686730e1419c5179872a30528b5c0690bc120fe098813304610ce617d841b08e213ec1c5850522d6465c41f85fb22f20ce41d884a3220d45e62fd838b08e216d41819179220e128c1c7918d131226d44dd8c15138546364b486b9127224dc60a892ea2f343d48bc483f8a0a121c1c585b5083620fc310919b231a0cc219cc0590671466e88a9193850a44ea41fc5050b6a169c20d9193066220fc88a915d1155464e28284870b6a169c8c99114a33302e400b519388e231ec104913b09ae091403f91931089465e17d85050c1a460a8cac6b512c9464e2828471041244ec1228c7709ae1ad403f885ca2d70bec28384710b4e1b4c8b7916b23221acc63f84e9196a10fc02d87230e720cba8c8c2fb231f14148c1518da30a44528c5c95b014623e28c4d0fb1271461e4c48997136a2e644dd5185a02e42fa8c1c96523031ad44b3517f83c61c8a8b5c6d3065645aa8bec34f06a2166a54fc27f153d45ce143913aa2d745ac8b986b2a2f7405c119506183c641828bcc33122ef1d6c55c433980b60ce28bac6b300a6) (ReplayFast.packedGroup 6 0x1406104828305de08ac2d9818f0a161bea26cc8c52226081c26c85010c4223148898fa11b92142437a8e4f0eb9482e5f88848a34b2f1c8cac6b72311453633c891303d2255a896c6b7232a243a1aec34b06ba25927d0c6fb1aba13fc3ae435d918a14041a59113040e178c1ae84d994fe190c0a2435d86ba1bec17784d886bb142428584ff1b92063c6ae85bf0eba1abc115835d03ad23161a5912a912311c4244434ba2260d2c53f80ff05d227f4889834b14fe0ba407f85010c8619042f18891234a231279cc83110d5231646283031e421032448c6b703ca14749054501a25a444c79c86370696224430785e32442136428085e30c22183c448891312ae45347d05221a22618dc1a589648a0314044e444d99ec62f2426c512da22618dc1a5912c9e7318dc27f8f389c07242c25e923e8a0311dc91085011c0642f42d080b916ad02ae0558016a49b275c45950f9841216fc11785a122f5275e23889d69c0714fc280c47721f2380c25288b914aa137c274850116a5490e0f28fd31c9148ce49782611289488623b8c76828b11c404c9248827f051409f519584ee0a0447a413f827e0362889d113232a259a8f7c47109f63dba8cad113232945364238a51109e28144ac89610ca62dd45798703071e256c28e847720b231da103c5b1040d44963838703240a193c9015113a22a419e105834b0b4a44fa7c1c2fb0e093d2e5c88cc89d1b2f1c5cc4bf1905a18a2571cbc7230e1ae48c449fd84160b2226ec20f20cd10367a589c083cb3f4c59c400f801e16843578ae30ab2155c8f7419f881a0d2c0cf83270652079488989fc83cb3be48e1419fa40216fc88a820b081a0d2c5f88f5f0446079434a842105963d7c1f38107020a137463b819e83cb0d2c1658107020a3be40cf88cd23d9067e308819f2386198402981e507d21a647464ef9a4664492759c4d1059527462ab8c728e4326241ca89968b0f197c350440da40216fc88a818f1fa50f4639086f486970d2c2f1840d0d5e0f447e4810724420b2a1e8c34b07a2161c20686ad07a2480427f86f50ef61bec4e882b920f2138a4e8c6af15c6168477c45878a0a4352206c34b07a248042df840d13a2062c28586f521aa1bec17480430b0e3acc422440d87a248042df840d069627440c5850b0dea435437d82e90086161c77c8eb388fe41e44fe458788fa490c1f485871d190d2e1e8834b1d66310692589c086973e0c35786ad07a2224430786110bc631047e48eb312ee248c4d9893b1ca6309c4a8834b0a3a3ff21a5c10706964534917c303059531061e88c411d6714143bd4c9586061c1a620cf8307a23d34448860f0c22178c620851d0d6e482a620cd770b421abc356924d188227f437d84e32436222c00c88750572309c12b8eb2988331043568509112a48bc64a524d80aa14144fe524b8d6e24fa613cc27168d3e0e30889d187a248042df840d032207444e6c5050df5206e1098f82881b1dec0c7850a87a3455c90085e3222a0f44206851d13a216a42d086ad0d6a217404891070a06123a206c40d24723f22206c5a10d6a48e442e43d1a22a206c17d85e307a214749048869178e2a8420685c713651036238881b240216fc0c68621031e178c7278fd3091e390404b89cd247d0f4688a92010b7e206c0c68621031e11c41e8840ca4933f4c24743d184160f42206cfd309c6137c07f804307d2103400d801507a9491e23e924389c6137c07f83e9008548f67e9848887370e6c02a522186062312875d2210321406e14c901a9f8b00147e24f5b800e001480c84b3103913f61078f5a849713f41254e91800e2d2c748481ba2ae48f428e860f0bc6490c40d851d24821ad4875481b9366261c4ca865310362bca922c86b0e05490e91e851d0c1e184490085e30a7e445484e8a5513a2427428e923f108e2944381865324831ad44da523f8d7e1ad44928281121548f62389201222a48e42448fd3031e16fc7e48fd3031e16fc91dc5a11df948e6105847107a12ba60c7910687a3041c1e889fc86970d2c2d08ae920b34164917523784262b8a91ac4fb091148ce1f58054a4630fac0034c958b423254443852910a948be90d84aa87a313a420883d0a45b370c161522b83a20c02574c8b915d2006a910c1d1058d486e2d08016a403081c2fd921aa3872a4435a8fc49c7f11f4003810509d1199e330872889b325a44b08957169e2502265c02923850d262c78364840f132c33386d3040e486c3958647001e38fc27d847106f6178c30983851cde450c26c82130016221c40e888b10aa12b41a44667a43638fc27d922108e2132c20d82070bc6184c1c2846d09b21b5c900810709aa041491280530cce0ecc223905b0eda3a6c80c82fb241e2072914ca832239489e4bc89b5169e254a912c01b002e12a2900c4e90596084c89e4f219fde0b1a265ce3f0a0a132a633caf3072a319a265ce3f099e132c737838509b248041098f21101d488e1b286c106bd4886306921aa43f0b9c1634c6f8cc231ba90ec0ed0565486e1c28e3f240245a271fc3851c7d48661058f0ca3ab3fbc8ea8042a42f313c90152158d560a141164b2f8d562cba909d1eb0e0548463838b8924093d2e4a8830712ed38fe23884d9223e3d2c23884d90dae335463a8e3f0dea1cb43a18b5697bf2f7c381520f9cfe2bca71fc4d92402))))) (q (q (q (ReplayFast.packedGroup 6 0x41063329040955b17dc556406d969601b281dc13120751bce69b90c685771bcc15d450b8a1649aa759c4cf1d650e6e891839a9c7f1b5c71f518f8082463a7a7c4871e9d45e63699178a00b1bcc8024c538ea6314a6f0c6cf1bc142c623790b08fe31b5c3f849d18da6274277cc6d31df141663569058a43f1b4490f501583aa4052648c46f1921421e2a490869f7f107c7df4fd1895a3f427b6c2091ed9374e3688dd29aab06646aa52c986764b22178c74905e10f4639e83d0a5c7141444852a58d9e4a92597c317165d206e36b881a938b085c4e251a18d76468281bc6cf206d42ee2a490ba8ef71b443bd43e587f60f92474c59f11d1203e105880e82430524090403183aa00c2531c2a314c54b860318065068d4b7e29581610af14b762948c4ea5b718dc37a52d992be256c86f8958a5af006400b8252a397472c4a640b9894a02e425152d58d4a349c23252d3831a47441ad81c8a5a34b442f785e712414b464c285e9122d4b3e0c691d0a59b17a42e341f5831a0a7c0e481c503ea0682965c2a90d954b2695b826511e94b1e0e586a49dcf3b9c3df52c5979e08da961c7af10854b061508d36a57f45043954c5d89c613a420883ef002631726ccc7511b314af614486c4a5770e3c22483d2a573166c2c9812d0296060295bc25b04be23ea954c6b9127d49ee0e88042a47b0aa4364410982121b3c238850523cf122c7a784888027002423f801309d104260848960a1f3185414490f918ed45368f39162a1fb24e449a892f21fa46227bfc25d04ea23da451c8a31cd90426084911c8673077c0d0419f9376193c4e1410988e2081c24483390da648f493d92a902121b0414d92b282133f4c103927b031e140c30983390da64abc23881452552178c7bf8091256a168408485bf076a18ac0cf88bc8673081c23884890bc649ec30a92a9040e419c95b86ab0d4e3f4c0c785010b7e0a6c315833918b2258c1c7914ca56f49ec10390670c264aa42f192af06713dfe0c790a71efe16fa0cfc3df033e208c5af52b580a201540298b82a5671c9c39191411585498600d805524c148f6238927b05120824103861521f2140491e50f98b52169487c4f1988ae07a42e5cf190b9545365bc8bc71076453275bceb70b893e3639c8f8c95fb0e5457e52af88ee4abc25252b182d2036a05ec00901794abe25188b91eed4ab63298998a55744e449f52a98c1a49ea953c1cb03a20d92615c4710a0a30aa952c6410a121bd2944c6d325121ca2937cc8524dd4a8e12e893aa54313ec26f4f7789be3ddc274529f814609a411d527ba4f6259294ec31d063e3f12285c50b0dda4a6e0c785bea29b25844b18649229a258a93dc00f06961b4c8c0820724f63214949527b86964a5493d4a8d964e051453f8a8d0df549ee369820724f61caa94cca7f0df616fc0e882f8a52f01ec10a4b5f92c2258c4ac8b5f12b546564278a052329464e0c69192a52b14148c04c5d8b423172949c50524e94a464c886491325450602c91408213016400483eb021213a2947c27f11e94a360928042a517110c21f837900a94a2627d927aa507171c4da4bfb8d5e2fea8e1c14d02ae03c231fc1f906bd067e41686290c92258a007c19f001e4a0c0cfc19f12c90f46330831d0e51067e31f9289001f0d2c2ac8557001e0d2c1e888cd2385003e1a583d10da61a4438c800f033d0f46369863707a1470e00291c2a5134a0c31f52878da60ca491b8050a5070d2c369928525060f4639783d0a5070d2c3699285033e4454007928324720c9c19491c2a50b18ec3d880ff03c94a0e1a586d30b42445491c80548c7f0d2c36991810e5e18fa526ca0514994a060c7923ca4ff0534197527d882213a293dcb39164e054c8845275967244245934f9d86f63e72929c8df24a6233a60ec979135a254c4cb927512152e0e60e8007170549e691883eea4ef0cac392527582d23cc205fc071017d49ce1518366828b00f40a252718da6154c391526f863e1564394526d815a005a935c50508e21b3c37c86f505ca372420e8413235a2c9a934c869179e27ea3e9c7d3191d499e49a84bd11e94996495827911f1498e4b98273126d498623483d4a12b11c408382132129497e7bf8fd2a31b26b425e890aa1634274858837f231942c684e8f6f216243ca92ec129025608b2659ccb30de92eb65d6893e9b97056c6e5525b8d9e18fe2828a7b0dea298465981251d5a2c9a178c63f05e21bf274dc0071d3549667f7831106c9495e03380630afd494e033806111a60e541e350958116425291ac471246a494a92ac2e10312082c1154a698ea629a2929c9d714a93e8601083c899430a8c0bf83688fe3082c65080428f6b1c0c3da8fa088b71fc422d525186220c4c7e2524f86460c847e2445b93ce116c0b0857a9577281455d522180c601941a24f79800a3de2889cdc90df5035604e80d4a0cf11c491a502985be1bf27d0c6cf0a0a2c9c696c6fb010234b265fc7470df9310604e8a7087cf027406c434b86961b5c1f38964817302e41ce801a9803300443548c5a0ae0942280c0412051136613e827f11e50f9e1a586cf0dae46021aec091164d0d2e1a5835d20ce25a21aecc4106970d2c4b2835d0696444c10388c50412140426c8285031a08bc8e882f71b9229fc28485bf0d5a16848d691a307ce06e452f8cbf00d1) (q (ReplayFast.packedGroup 6 0x1d48e7c6c308e2081c24643eba7f211c436991cf0aae01541f58ecd16b5473e7d28f8d25e5351625885e91a893e369fc87390da63e3418d828f0aa61c9469f91cea5e74bcc64bc2a5192d4bce3698471233e4fe47d287391afe0c7402987270aa64bcc1da93fb14ee4ff61c28daca7f711c445e8207099a1222979cfa506fe293c83f4d7f9ef2001c743876d0cd63afc00590150e4a09a441583031afd467e9fc8fa50e721b4c4e8900325e6338c7bc8b4b000e00149768e870036467c44393ef0eda4fec5a48864a7f70c6c1478f8e96930e545a453ef8c024fba5a4ce1b04d22d229fcc7390da6156479b53f7875e4efa9fac197052629ac66b53f38e861b0a9f8c95912c617d448953ef8cb23f529f6c2a1114d4fae1938ff4a4bb49740c253e9864e355a9f3c663075217629f2c74f14894f8e018869ea7c32f3c9af53df866e0b2a860d0c100a14f761f48f20a7b725e41838952a7b324f476a8978a7af110422285d8a7ab07740ec85daa7a7160c36153d19a4624a29e7c64b1309225636b8107112a3dea9e6c5d70d3d49f615388a6912b49f444a53cba77e01a450c85daa793078c3364f398c523ce438253c78032006c2ee49e9875227a253ec74514f94f164be898119de26129e1c74500994f062ee85d903c219b2834d069115537666ec89aea77f177452485d8a77318249dc53bd887e10ec2ec53bb8bb6110c2ee53b9875e00642ee42bd89d2041c15e93a70d654c161948327060637fc9828ca5000e00145488f79275a002a9dbc4350b352e169db8b4b17094b2e3a692caa76f0a4c57053b588760f4a9d9c2e105914ec62f48b8ea73326d44e189bb12f224944a99399179240529d7c9bd12f6255449f8927275b0b440f488a2951326d44e189bb262e24940cf87bf0bd22a229d5c19d049d4ea62d08052a74f168402a5349a6724d229d2c30706a7193c691424b88ba150435181fd06a6092c2cc53a390d2323a9d0cdff1ef208843b68c271d7d496605188fa99eb18b467a41ef83de49629cfc2a702fe2ffa5c2c20f05262e140348250a73b4e6c2dc8413008539a67348628a117083c5fa85a12436422a9cdc5bd03a616e29ccc2fb161527be4cb89b51312242c49289ef12a54e5e0c78230a72b0aa46985393862a1c9a9c8cc8514014e3e20f8644802f006c00b84aa85771d1415d534781660a549a38da6a71b0cd48f6538b90d22f1c55453898c3648f29c3cc4f16814c5e49e931712f14e16352869b03ba08029c1c9b512f224944c4912912a617bc2e3915b860e456a5acc4a3094a0e745ac442f885e2dd29b4cc4f24061c1a9a8c477094612949a883a126d14d3e23b84a3094a22e49a7538191ea1ae4485537f8f6216e29bec95326f71ae4494537987b60f6420a8468a3bf477c11c53778c2a4dd614f92fea6e34dc4515537392b23b0c489537180d22a0a9b7ca2104094b4696889b1123e17d44c1536d860e348a9b5cc2712a533861498ce0a6d3225c58cc4e91632138a9b3d2a913850f9e1f384aa95c3083c1908ae0a6cb456c5ba536384b6098c48753618df610847f3535f84b608e29aec18b0b81485e2be8ac5189d1c2e90b870aa6b710ec27453598bd2309a9abc82120294d567fe8972a6a7062c2dd535188ee128c2528371269f225c274534d88ee128c45c84dea69707740e3534983aa0c029a3c06904a54d1618a873905770aec0265343854e34da874c18d21d14c5636b9314a68301bc165532fa65e26da99fca2720291c2e17d870aa67b0c8c05a8a82a61318e466c48758b42002c42e880310ea4c244455339807e4ce299dc9bb0196262299cc03d0c894c26324862d26114cde065896aa66b4b0c0d45333807a063c4fc533188be0f5a997c97b138626f44939149265b1924984532b85424c9a994c615053e3eca993c20b1ebe3d84116818f0126010a992c5bf240216ea69dc5e71a754c8e5a089b4a6431ae44da4ca59442001c5a58ebf09fa329298fc6b913754c764a9803313114c6e4c5803312a94c665e78efa9a8b0e546a253179daa254a98ac55926270ca43935311861238c2952c72d1abb35749528fe6a61f05a41f3530d872a2aa20b2c1650af14c2e0b0857c970b083c5c253098bd23b82983c3051c614c16193832904414c0e30f923ca603186436452ef8e7a1b4c98089d1196e4a7497753018da61cf439389d125394bfe0c681c9038a07640d052fd81462eda97dcbc722a54be680a89149bf31fec1bd8df8a0fb0a4483e52cb8c364b2a5dacbb51a354bde3518cc7998e1a7297ac6b915213bc61538ef0a5e70c74978c73525df198439252ed800a001c40e52eb985233c2974c00904294b9e20c8468a5cb38c42be52d38d9e227256cc45f15b1479e23891e6a21717ac57950758dfe442a6b4c6a720e92a363a18d688a17142c54651238a0a448a899c555226539160318e44a0830cac8204aad897e2ab25cdc15b17350aee15d8d34a48f1b5c92352378dae48da80ac5e913e93db601890149b1f08446c74b2d85c63db244ec74b113a2cb450e528188e24a02908c6ff2421498614192d2a1f331ec87c50fd8b8643f2451c25b11452bf62568afca3f3005493051a9851e47e2120c3290481435636890d4995f1b546574a8d8d9e2a32613c26f184d458e18882c2a24746a4971504588de4112863c4fb22c5) (ReplayFast.packedGroup 6 0x3c843af4f1988e21b4c78c8e238b3e0e1471186b29e331b4c1f593e91e3241cc32c872b06523f5484590951ef63be284acfd508e23f4c02a810709d210cc21d85df033607ec34f81d51035422e2d193e6a0e70fac3698ea69e331b4c9f4823520460c941078663006e3292753c4710b3e16e49cd86b31f7e491c711c213278d37ce35a8a9096a73f4c28184d103e211949f182c687d715642ab859f273616f410d93bf250206441208a1b06eb065484c42d18482459210ac6b71271047610a811d08e2423a10ac11d08e21b4c10a8553143e31641d683ab05a23ddc1f78b19007e2d4a168c11d0aa631641d583ad08e2225459b421586ea04741f584710da60b442cf85fb0d6637cc10a838504362d6458c912f27ee01ec2ee80572772066a10dc5570ab24fda10ac471273616f47e9821b091e01d410a4df38da611c408e859f0d6617ec95283cd04264f1c1c2939b0b7a16e46d68fd3036a4e542478f232672026a6f0c167068534fe1098eb297ff082c9d94b5f8da61cac0a98b1909d20dc463c4b598cc64afa58ec7351b1121d632c8a168a4f228c5ff43758da611c408e82d1052a0a242cf85fb1c463e349e342d19c5e047215ec19704090476238811d057a154c05c82bd0aa6316408e84710da64abc1928bf506ea450a15ec11d057a1cd439b82d11a6e184c1c59011104e48a217fc20f1d650b4615e872d0e6e0bfc4d687351376262422b89b50bce265c256839507d625e408e86d3230e2c743248bc706f63adc41d8875003a3b0c69d892503ce185414982d1039206345ac42ff823a0af439683eb08e21b4c2938b5f04120a2463b85a125ae024489d822d031e16bc0a282fe983b09bc4794b5fa5660af25accb59031607240e785c096b311c49214af1978e2d7a293c11d08e21b4c19292370a4d21d608e82bd08e21b4c14a86c9040e1224246808b0a4e04242ab85590e3213341da8de123d9149e192908a85a3155c2ac871923da064c12a824f042234fa120c5570ab2001a08ec2bd0e6a1cb439b83eb08e21b4c1208979135a04742a98c59071e0b445ac935085a326ec4da864913124d3c2f38b79178e20ec76193951249047615e82d10e6a1cdc23886d31be60af43968737048226b439a89bb1312115c4da85e7132e12b41ca895307d625e44759187267620a44158bc70c5e19243cc8c29191a20ec43a8eb71d8624f4722892504b602942bf8527272a307408e877684830b443698af10aa631641209351073a4254912424185a22bc42a98a1f057a1cd462c838f0e6e11c4369934f1172467c84a939524362cdc968824119d2191c5a84af185a20af439a873708e21b4c5788df38c260e2c74992290aae4e9c08384e915ea4ed2578c2bd0e6a1cdc6f9887588e20b4436982bd0e6a1cb41f5820b233e1acc01385a126ee4a1c43a80c115e1208641093b091470614094812d091510c6002800700150b4623886d31d4e10c41688a1f18b202b48398f7685a30fac4ab84311d4e042436482a9057a1cd4396919f0e6e24ac4b392f125a21b4c4af82d112b625844b1894112b2244c1ca81e911460c0c39586471e3110c675386d308624d449574431857a1cb44b3843125e33a9c08482bd0e6a1cdc1f584710da637a41c592291d26140c246805922824e9c88480130e5510c615e843125671cd439b8df28863009c9bb8430a4bf4dbc524934a9d4f0af439a872d0e6e154c2ab8ea712ce497c3099228a4d7022c246525f9be6467e2388f6f012e0a8492f82a113ae4804364443188622582753c5570aa6147415e87350e6e3a9c30a919f245311c46f4838b1d26140c1db846907a5467e15e8735233d473e54e9117804e4dda753c025222e11c43098de91d4e140c23449d197b615f22e5c39508ae172a218c95b1282244c4ac8b4911f10af623886d30862155c3938723087e0af44e84d7f9afe25d24e8c4310aae30ac1f589d10da64acc08492bd2239383e4108ec288630fac369843109b619ac391872524e214742ac90191d6a383c76f8b09206e4c12707cca50eda001c002800b1d0e028c7078dcd1039136e3068c5e886310c426d90030da6198497881db0c1a4bda77fc97311f625b44b589151692250a658c5ab240110c623886d309f6419c2a1843089b71b4c26d87230e4a49c41938cb11dfe2c2488e4eff8a3a0c9c1958dcd222d136e36981e30e4e154c26d91cf01161b0c6e68471076a081c24484cd1bc322f402944db9b9a1b4c238926b0d66015c0f18a491dfe378439385531a7e0ed426d820f24513e361c2907e89b71b4c23886b30e4e154c26d4df38d723e3226dc51d08e2445c1058053117a0e1426d84cd091e37cc163526b80ae078c5248eff2751467e28e8553222d3786238850524d61be46f08df3091d3bfe91b8efea1fb187c3614f8da1fa24da77fcdcd19621b4c39385530a3a445c653911c9aff25cc4b8933712d90fae39c83eb1afe3b363698557159535fe369873907d63bfc9fc8b6b800a001c2cf85fb278d0fae39c86d307d6155c76681090d852d6e5a4890a87d72d6c1f586af233e4fe47d287390da6001418e87270e4a14742a98a49246e37345b5911696b74fe439c84710da635fc2ab8ecd16b535fe8cf93f91f4a1b4c7c68d7f00a616841f54d7f8e72345c6bf4b5b8e4610fc5ad43eb88e21ce41f586d30d66))) (q (q (ReplayFast.packedGroup 6 0x4742a1800f06ee092c8d9889084971cfc369847109f6137c9448729049632d22a1c0130da6077c168873f08e213ec26f806d24de0ddc93a91b30e450fae2f285eb13090dde39f86d308e213ec26f8315237e1222168c6d308e2077c00984fb09be0f7c168806d023a0ddc4c389b3137e26541f389b907d625921f3c6490c5a39a45cc43778da611c40ef801309f6137c168806d0cce042440d91ef0a860f9c230845d196a0fbc0a283772666010a333c1df00260b4403683eb103647bc2a1c6b5136a26244bc8997230e242c2f58a05109e3f321f5c6d314ce041423884fb09be1cec1f3846108ba0fbc91883270ccd0f9e27d90ee8027077c036811d08e21b4c1f38987135626cc1f589bf0a86004c97789b90c92179c3168cc9107620e45e3882d1a960f7c26f8fd30a0644542e2818f071e457445e8016802704741f389650026150e08e83e70a8625921f5c3e703be01b408e86d30a0a30ac397934d130e26cc4dc85e71356115c2828471139226541ca8b99105228dc1df837b09110f9e40e929507d50ef61c783bd07cd207640d83eb1fa61b4c40e8315231d207640e80138da60fac28185051fa6077c036811d110e003c23892850026005c2d083852735221e08e86d30ebe4e448bc8726903b1ad440e485597e64ad240ec3eb0a0a259c2a1c3eb1fa61b4c2a18315231e206a2a1c3eb0a063f4c283811d0da6150c243881b04163d7c8c78bff220e08b41948325219606240c280292439206e1f58709823a45a2009c107112a004c27484330d3e073440d4543823a0fac28281df00da1b4c2a1800f0e124a1494085c08e13047488a4543823a0fac28281df00da11c4369875f0a8644541059239195e1acc9d38ac28a87077c369872687d73c140ef8ff4843729fc02186fb03a216ea0efc5570436077c08e806d0ab2003c1f58fc50e1225921f5c1df00da047400785430aae086c28184651fa6141c1f5881d0cc207c4828481d8ab2155c6f947098a86155c3698661064e2d4a10dc1df00da0474007821b0da622447568385071a15642ab8eb50a86155c232881d0e121ec240ec6610d3e07c4021870981fa014a10dc559023a155c10d8fc5112233541c28c7500a5086e0ef811d07d615642ab84710da6445435a820b09122a443598cd518ea4ea20fdc1fb0392074c34f41df823a154c2a189c900da147410d84eb0a0a077c35a89b5132e26241ca8c6284830a747d9421b80da154c2a1821b048204748c081de865f0cac83e42418436448a0efc9b9137e18b40ef421b8a86154c036811d11220dec66a838518ea002c42a8887108a2074384888a83bf261c4ca89ab1372032c4d9406d83be154c238859f00da19642fc8ce916222d7c9e5406d83be154c23886d300da198c332821b048214141978b591eee1292197c1df00da154c23885d1094509062cf84710d66137c27191b300f649d483791dc84371b4c2cf84710d6609042a98213002e38fc1f4821b0a0a41ca036c6d30b3e11c435981df0482154c08e8ce924e20cbc03685070a06141476d8d570ebe17fc18f904b0bb101b667486d30b3e11c4359855309c63c640a9807b1df201b2197c2410aa604746578505043509260818b188483154c3698ab314ce46d403b906e843711c4369855309c6137c9f48f7b020a48c400b41df848211c4369821b1706167c359832f0da61964391872b16be176c39e824903bd0cbe19786d30b3e11c43598b83043609045ac84df09d2141c7e9807b18fe4e6c1c2805096b3167c9de8cb50b724ce49ce432f8b3e2e0c10d84710da6141426f8891277a32d20efc72b16b2077c2d193ca83bf1cac1978b5903be0ebc2ef4b5f80b22d7a766c1f906be06d40eb4c5d8b4601425c1c21b0482047423886d30bc6167c2fc85ff0d66422c8a185070a06141427d8d571d9a3b6c33185d117060c7c62e82092229317623886b3205618ac2df9281252e3172815c64709f6141428184712056261c4d589b908ae19dc41c9115105a4a048ae862920ba0142815c64709f6272428285031fa611c4815928122ba405c2df8051039e0de41ef920b0d7e48fc12c817306bd40ae281850708e21acc62e84d500f622f495a4edb8da604746ab84710e5640ac76d819b170631fc9ad909a9d9b04748a184fb139217e428286d30436355c2818507211617fc014859f0bc60904238875f1d9a1c8c3938b830c8e054c1968157029a317494085bf0c5625948b286bf247e096404b80eaa2cb213c5c886b52129450e8458890a12b26ec4928b8f12f1422e2d892009e3311c426f805b00ae32d493a4edb8da601640a9832d163213a42d183711db5355e3328d570e460c743af42d18e6230aa10dc2d10bf2086a1f5c72f24b5086e2cf83eb070a086a168c11d0aae156478c850505a2047428e85431e3213ac28282410b3e133436984710d66422c029820d2229422e45e838f12ca272435a8c63937626b44cb898918c62baa78cc2411e0b1b4c8f349e98b4627a400342419e3217e41204d3f864e34fc0294241823a11c4369824127d2167c35982131fea140c28284fb195e198c78290738da604740039315065204148394ff588e2447c2444241823a11c436985570ab2167c35982131fea32dc120821f1be53fd6369859f08e21acc109811d0a860c9c7fa80531bce140c28284d120e7) (ReplayFast.packedGroup 6 0x4c1a541c7832a07cc0e340a9815205cc67d4a6b8d561a9c66b819714d538f62cf85fd0b7120d621c84450b351ba6374838b1cd22a92374c099007a262c6ab890d1c7a25ec3748e4712aa099471f823121d2249c00f8ea709d6144c7808fd3024e26bc25d81691cd22a941c285af0b6a16dc41a86c300fe1d6c04e80d90f221e5440b85790afe14746b98449094602dc1c78faf136e415482593d50d3d39a62398e689d4f124424583851cd311d441a4e3f807e38fa723c09905122b9489d822d0b6a04cc2484e3f9ebe25a271ec29b1aca1ba635886e9070a2a92707cadb07161ab45524d57a72a00a46a8c09905423f3c0794d3f96922662508c2631422171a692c649136d340e105822d1ec202640e98042979b15ac24989a51ae613bc5d2481b802625723edcc3916f604bc53f44f98a46257a24ac59f0d65046e24a811b09f1142e31590d512c913e64df92d30a0a1b3c00992e31b8a448c75690d5024629fa08dc11b092a26ec28582148237125428e811b0a7e004c96989c3171221a43fc881a8237147400984f91386254c4d68b8910d221ac4368aa1172230a488a811b0bca17cc2f889b5124a26241c58c508237004c4e1864b11d6130408d89890716275c48584bd179913e623884950fb61adc28584f90be233cc4e944f98a16147426084f905f64824435886d172230a46818e3d125d142e28286cf05de142c37d85a10b5a2fcc3e24d039cc2046c49a44f988e2147400984c10b3e142c45f8935172a2e24435886d172230a4679811b8972115c57586770afa046c27c450b8a0a1b3c177850b0df60e341c285b722ba1f12679d08f125d1f6e28286cf092a004c35b893f05de1f6c37d85a10b5a2fcc41a47db8a0a1b3c238801305de142c37d838519aa3ab453f85b7216603fc8d644f98c5e13e2168c2d10fb52f3613686be93eb3e8c48644959a0612544df89b9136627d42f389871c9e004c3ae8d5d12c927d6009851d179913fe4d989f513711256681851d002612544de89bb0e1621a45e380130d6e13fc69244958026340c67989c312a625e44da9227060e099c2f2886926ca226c5e7838f175211c404e8495094e265a679c51d1a7e14fc35b8d510e1621a45e384ff89fe14fc238903719e6393c83c85ab23121dec8914d51802626dc4cc864913b6393c4c54d3f802634963ae9036979b27044dc840d136619245e64d038b3e340c67989ba9a07340c4df89531a4a25e240dd11523de206a692c2670026270c1838d249a07167c679c6cf002611c481b85050eba41e4891838d1d5a422c07f821a99d30994484481d9696288440e4cb78bfe3a82657c3250e4d326e8bf8d0e991719943914c7f8b3e42a2384c84f140a1c244dd4c7582e649ca631c66124ed3176813906c9857383c2e34bf7820a2c625f4c63b0d3d2f8e2cf85f90bb12e4e2e38b8392e6260c761891e96bf05a40f3834496ab2b9c2dc4b53929e098449c4a7582322fda43dc87b0f7d299e4ef8197139e41c450d49cf832e42624e3c5f10be6245a44ac59f1a0522464fc818b008514ae2958f0e9117099c4e748879c321dda42ac5fb0b3e4efa40ecdff14be3de2384c9f513691b4e4d385eb1301180e22b83911c8e15f22a1d12f1b590fae1f589830be226c208ec8a301d900de7a083648027004c1c585431fa6141c384811d002600dc00787b10da510ee21d84e8801f180c00746d3831e1702203c95f11f22d544ab435d80623f1a17fc9c5138e24ea125c32b210105168de8c8b11e900de01b8e4f002500de009838b0e1200dc17f835d002611c4369824b0212051423886d3080e3f4c281818f273617042d0803110a9101e23886d309c6154c93a424b880e17f42cf824b152e4f1a1aec709006e0bfc23886d30a0a29d494985530da614141ae929318ba142a2abc5fd0b3e4e6a21dc43b1935154e64281530e55149e0f381d687370a8c679403785fe004c08e84710da61c241c592390aa605142ab803709be20741ef89b91f9226cc4df862d0a4e4e7201bc0130716082c3698fd30a060b8401b88770736001c8fc481d85fe1c24009838b028a155c3699239041611c426f84e3020a207402082e110ee0e6c93c481da48e3bf22abc50514fe1dea1cdc01307164e9c1cd455380260e2c36985fd1d4d00de3698329006d0bfe08e855705fe2592293c6171a96248c4178bc720290bfe08e85530aae26544d58cb700260e2c28e84710da60c9c17f924d13ae20741058909164e0d740408fc918ee254429385591e1a25da2acc16904ca3cc2293cb930f210bfe08e8557196e0c9c009838b08e21b4c2a1850309a20bfc75982131e42149c83f455780260e2c2ac85570aa6147408e84710da6150c7e9850509a21c2492689d7031e221c357923b012200145f9807f006202746a885c10656410c2f1923f108e2be435a8499132d221e63b939b0bc6185c91f884715f2206a40ec4d11fa61b4c5ff47098e12150a17fc32505fd149e009838b08e2123404584cd0ab2154c08e93a91a7e3a4c45e8617079e2fa4293481b8d6a265c4858d2f12a5199e2cf8be28a8711c46f48012880f17f45ac44018d660dde105896485a3101c200857684970e7c1bc41df929623dc958894280db36a434f401383be01b423886d3002613ec26f88b9236a004c16886d308e2077c27d84df00da)) (q (ReplayFast.packedGroup 6 0x47e2862c50f1bd13e3652992dc947f1adc7e249dd800e00143838acf14e6147400bd0190ffa11dc00b44cd891213341bc48af853e38aa3bfc9530efe27744578601147d22be49289791216270c18389ad13763fec45787cc8eff1dfc14f902722211dfe7c689b51e2e182415486c30efe1d6a7c6c97912a6270c18393d9179e4e8a758c4a3094e155444b8b35059127764858979138624944ee893d05564c5c54486c90f7e178c30c87ab1312007c86249dd935a487423789c3273218344ee93829867123420d8cb893bb3a4c2d0838b13ba217251fc6c90efe01b4155477f8c02242c4a98ce3053e25e449e8eb108de28a43bf8c5f135a122c24689c312ce05a42758a3f131212ec71186d7186528fe51f8bb1013a14747e34c339386268c8528c329d63338c30092268eff254c3008eb1053e24f467189790b3e23440d18259121619c44758a291622317c4d68a91138605a409b830712ce3e3436b89a3214a307c7e3886d10de0274614876b147e0d144c481ed0976112c3bf4f8d88de1acc8ce80751f19489e62f8abd243a1d344d64eb19d6202449134eb1a452317c75852298b462172758c9531386249412c890b0102489c43f8a33043a26b44bc921d02d211bc75886b3131212ec00f80db0f22294460f89670dae268a913c2ab244b1d3c361521d8ad641ce8398996858f0b1c35582c0a41708247d950cba5ee432c8294cc7816e4f5432e8cc6a3db12840ac93be9e1f082459a906f1e1d3ba61508d51012e43bc07780f30e8a3ba28f4c2cd0fa5479e3298c8f10d22f3c5e3823d156e17328efc59f1b263ca679485dca3bb00941ee4d8f93be0eac0cb85ff0b3e363c9e351bf890e08c282ac95b20aa2f3c4348acea37b164c2cd91b7825a06028dacff3091546c61498d30a35b11cc1c2848f006216fa8bcc8d7002623ba8b4c5290a3e25540098948a2cb1b549c9515d88de32e4874848c9cb312e435f4dfd929a25543278e589a8b37f46a2514f8bce115c00f81690afe450e40b87a90f8d448e2f3920ea23f422c83350ef88de35448cf909d1ede43a620d851aa19711940208200a16b1b5416450b3807a146a852c9c30a46268a839c90b12f241cc4a9509b8db21aca84cc98f132e13bc4c650739386439c839508192b641f69348b00a0e749a457f4b5788e244f45ab8051223e44c2775c5a306d63baa619cc33183d2ca61d7903500b62ca2838c19b0bbd41b68d88968a0ab462c11e505196422632707c949060e25ba594c65b20a501b6036859f0c024ccc474838508e62a94021406d8c0201b4361410383364eea05bd3d5165101b62cf8601278e2a5c036859f0c024f1c10693290d5202dc02c80570206415405a819b0bb617743418e0f075d040e05b805700b21aa439a874100da167c30093c7041a4ca499987b1008616e41c4840f075e17740cd933d02061b6205bc06d0b3e18049e3820d26524ccc51984e5016e1ec402185b9071244bc6678c6180b60802272cbe30cb6215205bc6010b3e4f1c04686a90e6a1d04036820d1c5e0a2415080c100fe03ec07e86d880db18042cf93c7162211ec630806d016e4efc00293cb14920e949ea84e50c6e1ec451492f70e6a1804514808d1aaa10241069051112e417486486d8a0bb0b8c160505188f601fc25280fd0ac9139634f869d0e9a36a205bc47b0c02167c588820d26524ccc5198057016e0804272902b20aa381c6d4905080db18042cf93c708f6176c2ee865d209602dc81590550f6201b282ac20d01ee453a815c54b094901b6300806d1c55139605b85d7033642940ad8a828207082405a8103150601fc272808d0836010a70ac0811e2922be5e78f5280db22bc2cf880b1622089c9e38e15277e00141d2865d27aa01b270ac47b016e385425250278c36295a7fac5490b253f3e7418ae700b23dc27e4c9c3033e1c0a7e3caff060e4f844344faf8dae2ce27bbc94b0a462522787c15909453b3630a8efd1d9a11bc7bb859f071a0e147878cb91f8e062c7d780429f8f0e142cf846f0b7629fc7d7c08f166d3c3e28986ed26a53b3630a86c90526096491e8efd0e8a1cb47668f7707163a0c7878cb91ef73be47b84f0f912e027428986f10dca1bb40c585bb0d5e0b2478789689eef185477e8e410a261bb49ae4cd98da23f9c66c82c49e1f0bec7878f31a3621c1278cc46f166d3c3e4348bcf23be2502786c93512e2252c183935e9e0b46dc0214e8388de3a0a77ec6150d853a0e7418a1e9df301640ac8edb95ce3162766c61b0e821b0a753c46f091a41fc0388009143e47a42534e69814612c44414e4788ea49aa71fcbc306aa369a71ec23b12a937f63f18af91fa135be0c7804299f718dc8614cd98426087a10cc0810431335e1c78d9298eb105c7ba416589e205924fac9af097a27d46fe47198e3235ba1e7c3cf00512d7636886f70dea0b9c0de45599a3612c45ae855894c70e1c24843ef8c124fd21ebc4ad21b90e7e9de83ee81d7167c56889df06322862054c04314fe336200cc0230546071c0ff90b514c628840b9801903a607448e18ecc8033008c0ff82a3216a335c0b98043015200641cf838107ae33ec63a836902ae04bc0754cfb8d2638f2054c2a3010e02a266bc03f08be0e243d893cd07ad159e35786b106f1012e15180230095158604b80ee86971584009856683e7) (ReplayFast.packedGroup 6 0x21948fc864b14ca200427e8d2904ad2996432829504de002c0f4886f0ed6200427e825706063c7c42e86d11519236642a822110063de41378abd20320cd482d8a6516262362532c8b51d36447c361480390063afc19a905b000a001c0fa800b0c962d8419a905b10aa08841838abd2032348468d4803866a215414991f8866b22d474d873710aa001c0028335100629946ff8b6b853e1b1a532ca6516c33b7c7434a658442299436a8eb494cb2af480c817b0d8e1b0c14985e30c3e182475f92ed0eda028c1ca849b0ff61ffc5028c8d15e62d849af4335800a001c19a8005000e07d40058b6b0eda17a455e901910aa08840f488b51d361cdc1318a6501463a1c5848dff17ba39b4400830316e2191c5084bdd800a001c0fa800b0bd23b9a532cb6b0eda21541108263000a001c0fa800b10f717a443d823a94471e643c280d90932057428e8faa90ab22d474d885516d629e455e90190eda184c30a8e7114464bb47bc8a651d7d215645a8e9b0ea21b0c55e901920b622d474d8751000a001c0fa800b0036192c5ee8259054a0a3c1538f791d7e3a1c0518c1925da2d2442a876c994b397c2988da09833178c6c2876d1832171a5eec7510d8d2d5e2988c4c916b22d4976856b03ea001c002801b002a4de445a861325d922d655e9019000a001c0fa800b16d61db42f388b5220a416a45ac005000e07d40058b6b0eda2af480c801311b23f443fd8a0517311ff62918ac70f410f6e18d8254866b329440041f5800e001478c8007000a006c00a8bdd25da22d474d8619066a08840fa8ebf2032400c1ec905b07b61ff423888a316ae001c00280151696121c076907d1d0d0f6e003800517ba4bb430c8015003622d474d83350442400c82d83db089240640fa8ebf02f6307c4368c290f423cd442e84eb0e823d1c75a4bdd800e00145ee8e871d524e544014ea997ba3a1c00280071e32406400d84e50eda0e540fa8ebf066a088426d905b060e05ec70d8801105220ac3c28c8d1f3239b43fe8dff13ae0e349954bdd800e001400d84e50eda3c6480c81f51d7e2f745a48f7897bb136c82d8335044207d475f817b000e00140518bdd10ba1d0492d88d91cbe1fe440088691e9a307c74d4bdd8c36136c82d8335044207d475f907d1d361d34365829f17b9367628f8ba4957b001c0028f1894cb2d2474348459f323bd43fd43359442001c0028015066a186c53243359ef207d475f874f000e001478c8d7d20323a1c55592ed157a2d243b641f59696001c00281f5051e2a3c40041f5969628845158dff03ea3ad47a692f483eb00140038f19203207d47438b4b144228ac6ff8e9b06960cd400993ef0e6a400c46c876d1ece4bb428f8f790bde3d5432386b910c6217219ac1f51d0e088474d8169000a001c78c9019169628845158dff04e205ec82d8d9d0a52211442e821f04ae0c0c19a8acf1e8e4bac4364845846a21126cece9b0442416c0fa8e8702d22d2c5108a2b1bfe09c411a8007000a1d045488f192032211640084fd04ae0c0c5678d9d20d507d614a91f90e6a361a0bdcb4b000e2884002884502f610c47548e8703ea361c14a92d704aa1cd43a7820f066907d60bd8431108a3bc40fa84db20b53bc67548e8702f610c40028007108a3c6480c80151de24e7c97684ad1d3507d60028007108a3c6480c817b0862006c00a81f51d3612b49768619222107d642290631d523a1c15082a902f610c40fa874d157a4e82831cea91d0e05ec218884503ea001c0028015169638ac07880ef012e04a40c292cb27413aa60bd8431000a001c4228f192032006c00a84b509624bb445a8e9a82f7001400388451e32406475492ed02f6418c25684b51d363a1c3a18a91000e001400a8b4b01de025c5ee51f9800e001496b820f2719418e0bd86c7108905ee8fc8ea925da19c40038005002a2d2c78c9019095a12d474d8e8702f6487442e850f20c61aa453f86f4a0c7143c46e848901ce42e4831521d908a3aa49768005000e3c6480c84b51d0e0a845ee51f99d524bb400380051e32406425684b51d363a1c422873720b61b043a882210e862a447c882a105523afc6ff8f79060e4eb2754c845000e001400d80151d5247e43609110a3f337344224f5b83d22842754cd3710892c4e2988bd4916b18647544845908a11bc45a417b812a05ec07648b59f8a001400388b5203212dc743801500363d6c5a5838b07aa47e458980eca3f3025c59e4b379872143c0ea8b7a908b00140038b371f8a00140039019116a12dc7438b3d108a3dba46ec50f091521162878df283eb001c002801b002a178c422876d03ea3f142f591f883eb21143b685e3000e001400d801503ea002c2f391f883eb07d49768007000a006c2f18015222107d6422876d0bc6001c00280150bde200c8d881f52362338c9ca8f111d0e1d3425d8e9a908b001c00288dd16d6211246ec00514422d2c003801b0bc6237400a91111eb5237646e85dca3f34bb4888c38b07b13dd631b8b7c81530e2c00d805100aa014c00a80a91c9e143c72890c511b20f641ea849120321aa42f185fd0c1e185c22487db113a1db40058f7920b608840f48bdf8a62193c5ef40a98716006c00a80a90c1e0f62054c38b22223dd41c5921d23f200fc0208641015216fc30b81910ef620028fcc38b23f148761c591118a2e)))) (q (q (ReplayFast.packedGroup 6 0x37fc7628ee7012235b42a4906f09453b9e245835d1f7d3b162dd85b9031e3afe1c680429bff0264288848a9adb01442cf83851bfd2a5e2cf8495152e35b223ac47508e6014223dc47908f6014275ac59f0bfa3aa69eb93be80ab17fc02a4d6d9e1e35b274dc83d0cf93a464c0852313153a1e18982c29cbb0c4c0024dffa0de176494593c0915b41bc2f088ad00d137ce4e08995194a2682336c5db277619b26b6c6b120de129a456c15b115901562cf8fb280a701546af841d083e014c6b6805094ef1d1453b4da18c9626e2029c09108ea123a028c05100a535b623984889abf0a5c6b290171e0901562ff820d0d5e4f1c1c28c5080a7015402980049ab7197432d80049a5336042554d218a62268a160c74b143a0d8a090c2c305821b5c0904c9f8e72291264dc9970d7224c262ad31f127130d61438da680073fd453785490a2202ec0014c198d52122424583870132010a5f9c6a918b212945eec0ad20dd2f0639d85490e512d8635483b115ce2d7e004907e96bb397474e4b4ba36e164a59ec63715ed2c3604b88dc95f72234560ca351cbd2af62988afb1119000636680010b5631da548c97b002625ba1c0c29d0046185c0c6824125fe2c941068381278d061e0118db301662f040a7818694cb273c6c7819713be28640ab8253075646ea40ed0ab0aba156c40e4a3f8a1e1be24f8c61715b5277646c86cd201e152464d889d228249fc7d548d98da22d7453f851505d21be2449c531112522ae4aa8697128d21962fa87ab0f8d21763098d37071637347ab83dd0b1a37a424886ad193d215639b86c29003106c58647c5865a00123b6c29b14b913f602d833688630a24116403980720b9423a809117e6063c289848a844312c45d2403984421dec53f8099007216dc24843738912122c20e86688443082c17286d10a0a3cfa10fc2e505423d420e2c41d091105ee1d28607176235b49bc40a99b2a0dcc2ee401ba3624dda00ac169097615fa003c549193500160028007003600547bc821f0eda05ec82d81c50862002c46c859f115641a432385fd25da158442e8803044202a44278b91171e3b0c3158ff71d3510c60bd905b000e001400d821f0eda19645f1417b90aa07d47e28005000e05ec3e2822082f7001451080071696087c3b681f51f8a00547bc827d0152211c528801b09fa191c32585df0bf210c2054c0151ef207d47e2817b000e001461b80a925d913f6382880106060c1c27e8864843f200c11081f51f8a00547bc827d0bda05ec35f89f1043e194c82d481d83ea3f1400a8f791006088413e85ed02f6087c82d86bf108e27cc7a941c5802a3de40fa8fc51696001c510800504fa0714110480f8c924ec22d2c04103210f6e4278a051f01087e0fa8fc51be600547bc81f51f8a17b40bd8007000a1b34401822104fa1afc4278a051002087c80a8fe10861087e0038005002a3de40fa8fc50bda05ec401822104fa1afc4278a050e5e405400541c584b209ac1ed8864802b277400a40178bd62b0462240159442001c002801b116a1db46ff818d14ca005c82d8803044207d47e2817b0ac22174366821f0152356c7c492ed20ee3a1c2f586bf109e214400a8a05185218442d2800b20022e6439890191d363a440b48a3e802b214c3b58847103a3afc6ff818d14ca001c002880f002e416c4018221002a2d2c51081c503860a740f38e87068a05a474d8a6f18aa406245ac5ff116920760d1881c94cb200c11081a303ea3f14003800504ce09cc40e8864947f1474577480f8606005c82d8013000e00142b0885d0d9a27744078eb493bb07d451f480f800e00146ff880f0596042c17182c2802f21545a58007144200145328865002e0c0c40084fd89fa095a00bc005000e005c005884b13b9005e00b8e9b000e00147a6880094cb27744238a511006088418390cf1006088418389dd108e294400380051abe27744238a51000e001400d8a210c0a30d42ef49dd83ea3f1440182210dfe001c00286b510ba299413389dd0d6e37fc0c6866f1c3e19b2532c007000a200c37f8b4b14422194532938d09fa094a4eec007000a07d47e2817b0d6a217400d8a211579005e0fa8fc5100608840bd8007000a006c51080170c8e277435a885d1522099c55ec6bf0bc6177c054876d0bd64bb24eec84714a2200c11089dd1d6a001c0028b4b14422bfc383886509fa0c0c12b49dd802e211c528870113b9005e0fa8fc51be6200c00b81f51f8a08840bd8007000a0054510870310d221bc550876b1522099c18386bf0d6e178c6ff821f031a3e240e18b5f1d0d2a460fa8fc510061bfc003800510ca29949c686b71bfe0b949674a6583ea3f141428b3c802f001c002851d0a52148c00b48d983ea3f140038005003628842f185e50eda22d62cf85dc90ab1584548480383ea3f1400380050ac221743e2c7c5167915860fa86b51f890d4e298901c866b0a842b041f5866a416c42a82211696200c6ff93711d7e0c1c002800703ea002c00d88b51ef2098c46c91df06a61db246ccb4b100637fc9b88ebf10aa088445a8f7904c60cd482d8307157a4064002800703ea002c2f185fb0c261db476292ec916b200c6ff885503ea001c0028015053e18549b74803916a3a6c401874325e9200e19a905b10aa088445a8e9b000a001c0fa800b169628844018f7911b2) (q (ReplayFast.packedGroup 6 0x63c17d8bfb102216fc08489630c56014428e84cd23b20e3c434886b178e2e44890867716ea36929dcc6c9223e467c0138a030026270c4db898b135e4ee460289bd199220ec5e3801b202a249a9dcc0130d921b1c88f8a030c1a1d6a9dac4711fa612242458ead070e19a29d9c0971dad4eb64d38653135d4ea60b3857ca74f313c9ce8b7480e701cc028439187221142065c0cb1379389e27d853f247a295c71353a38d861b249d0c2a50eb54e7e2949208a73b14749c9c38f18b14ade6ad85dea2d34adc47b892904e2250a89ec92d060e24fa83fc94b22d2251a124c471049213a489e907e97ef1b5c5fb539185523c5a763c47701623b1a4f5c9eb159111fe2ed81b70d45092623f800900b209227a0c6af267505361b48361029a3d029c6c9bd129e3f1c49c5383894a3b04076537992be258c4ab891312b2192c6438c0d1d853fa61498f1699174f540e14c79875631e2501ca0325c5032e4c580cb136d0be609781d104520be2501ca030d9e141423884891d5a03fc1c68a7f1fd12b2e3938acb19164dc61948004a6df15f45ed8b969e933f9428986431e9101de1078325195e1c942228c851f82309416582e900ee042a9b6c74311b14d762e1935b925a24fc6f1936c96971ae45ca4439980620d421c8b4aa6a3300c0a68faa87df1ac435683ee983b4d4447d8c1d11e94d469a8827504e224529a8c92d04f6243a601cfab18060602639c55b18e54d3e40b911b269b26ec4bc890b135a416c4c452c9933e148c86d52b7a5924adc496534b8c2a48f48e7533d8a46313a7f2c6d11fc94cee104820d20de3ca27f1c3e31fc52a363a08a8d0d8d3e3e47a893125563d52795c8f90976257a75cc3951d7132ce5a4893098c7001405783191f1d282e53d850f19662372444c05900ae19ba3e2ca0b1112318c3e2407f80fe0142444cf2b24b62222632c72502b6319299bc0050696198450b431f863e0d92400c8010de927ae30383a513d611147824f9f8daa1ce47cf4c039f5600fc0968c02a613183c98450b783ee42da65fc50f197d3c1e3668f069e533ca42ec47698ed2416a995c62316d94c5e17789dd8e961bf2122c72d27e6091430989dca62b2e543814d79926235e42948013127d4c1646c892aa5ff083c49552f78a522f5297ac72d1b994b961c792e4a5e74ddc4924ee38b3e0a7c0c68cb70392073c77152f18ff628148c352ef923a4bb613d801f10c93b8e0c68ee298ff0eac63f52eb92be255c47c891312b230848a74b838b8a2e0a3c3c78709894b963238d92968b0e545a252d793764b4e01c8962976f028c5db8e68a59f2bf44cb52cb8da224aa95fc1cb04011d063a08cc09887167c62152b584021a7a959c20d00a14ac63bd8964a55f13ac263529798720bd417b8a7f252d4a9628e88eca52f06f45bd5295a37e1bea046c08d00a14a4e5989384a5174c6443452898336150a92dc54d24b53b0e2fa8ec2a50f0e3c4ef5285854238ba940ccef181a347a93fc6cd113949e62918ffca3ef47dc41d50cf8d9a1cb4785c727219e1c92254c4450695091636687371a1e152419686c71e16091450c84a8a4eb416c0b484c30af949ce6068b88a4e31d1468b526f90b61b82934d2690e0949ae23d83cca4b7153c002524d95e62f2434b421384260142923c44102b2001205ac0b500a1490e2d7848ea477388c6d652398d921b1c30c875a979b12c45e65235810a036a2a1d3bb0a861772918c47b092948a63a186f489fb016427e4b218e461c94466815b0009126e24b849b0a3e2c82913c28b151d48763568f5f044a122c20d848ca4370254099848aa3f30eb49eb8c58a3e33b0c4bd4dc5a0b617d440b87a91925368e8db893e8ab3368c7e840a58c3e1b248db893f201a255430f86c30e8a25ec3a089bd1d9a26649f989af055224344b480a525c637141c3837f010238342ac8ba586063362052c9af02d2266425889a51ae639a45d287ff0ff213c46468817014a4b928dbc03912d144ee89d8bd6a3430b241618153066d44ee5628f24a223193c34b50cf888a32141a550ab86520c9c002506b8aba0012412c825102d41a641e8576a0c724e447a8935125a24bc82dc457002940fe79f90198916379c047c08f00a14006246807180e241fa7fac4fb1f5d3f2636b919f05c2082c44b82c89f8b1d349044fb39f9226d27c0c2090512221402b8157033a329a7aec20922763d7444280712346486c1c285bc9ebb167c59285bb083a3d727bcc5fb0bea19c45e39120840b081402b925e87a70dfc1e94f518b460eac7a3c4a30a8e3c1625391ed094535b68d08995121212d44c34a6f8b3e29bc47485f92666010c23a908f1bfe2952537c4751ada24242cf908f14aa261c6ff8e811e7e0104537848d246a02447824a6f9ada242484789871d022a5c3558a551bfe167c1c28a6f1d8a3c3e78f8ee694df0e146b68909211e261c7408a970d5629546ff8f3f031e01042ff908b14dd35b66b685fd14aa46842378dff1e1e3cfe780903e9e1f3c3c6b685fd234211bc54b86ab14aa17fc2cf8041031e16fc900838514df3c7c72d91f1220e08bc36c82b314de091c6b44f1f8122014278cc54b19da052c2ca4f0f9ada17f48d0846f152e1aac2cf85b11dce122491a8091083e3c16028906f06f2128c778c43d07e135b62cf8475211e29548d08a970d56) (ReplayFast.packedGroup 6 0x1aa477886b9127637fc79f8041031e504678f910683df261c4b286d513821b5c36889b906061034a0a8b8910d62e4440189ab03de3bc61d580fb117a31642868ef0900726fc3168d1f1246336c88a41ef8d52504c2a3854b100607bc244848b071a01cca0841ef8a1a3c042c1858503dd504e35494130949505636b89a10daa2704354851d0a4626ac25184a50756504e8dc91a309161434a08cfef058d3c9e3968f26a81f11d4359540d803e32f442f540b935a115c4dd536f8bf636944d34f8f9f1e24da975cf2b25d53f167e289c280ef004c03b4eb188ee3ac28e0c493238148de258936ea19f1d048674d2988f634a281fc475207d2f3683e8bcc93eb27d44e040178966005a2a9c1550aa546be23a9236848b1d0412250c189722bba82ec10121813d4623d91ae9dd311c47744de788f23d424f4c20b20b91f6e28787da88fb11f44f44c3588f602e2108c209186903ee2398de680a303ec02840f781ee0142080c10100a1021e04380508117022c028408981120142083c10700a101ee03d805080eb01d4028407d80fa014203cc07900a1042e1088050801300240854c939376324c4925409924a501e7db8988a29f09ec8a74c9399262622556c90b124a2ab44c454058a921d7aa01cc0d16dd500623a8de8a7ff025428893fb871612429fcc9a3135a147c4cb4fb3a14a3eca9f7c51f08ae3c0c2be84ef27414f8e4cf89a5133a25fc86f898c9b3b24cc494892f126a24c449688f509de12ec6ce53e189de416a9edc9bb138626d44d189891216265c9ecc4b516ad4f369268996a78f002c48353af82fa399a9adca89275e4d6c6e8892d122a250c12e8d22a6b74dec9b186b926b54f069ed89c2a77344f44945313932217a448c481d903a4c4c0fa53a1935a25e40b4890aa73f1ce46f7538d96de2e3c4b55347a38e1b824f7c9ef12f14c7e4c0897f11fa25144b592f789de4b662588d9ca397025407651c1a396470424c87ed014623f291bc511207d477e61088fb122a09a44a151678a62251c183896ca2972474291891aa247240c29189009fd73c5c9d08a38840b4eec1024f2b9e5625627e2c64f135a265c89189889f634b644b440fd81fa0142744c08d045927ae24393971fa50f5e249856b0a3e0f5c87143358d5e221212dc51914fd087e320838d0a2e1082106c6b51375002e1068939263e477c00589bd041a24e435c89bb0e5a1b347a4896281c3165c2ce854d08cd002e19a80e1041a002c10f89eb12ea253c37f893904b63a244c98531246d3a2637f893908de3a0c04e938d0d72147429189bb094626a457384350e863a22774c0950a0e122a19ac20d127245b498f40e1866a26ec8b6833513764b8c4cf820d1272002c4a79395124209744f580e10d8e1d0c39689a9137a148c91b40e1866a26ec9ca8921041a24e4005821f130a27ac4d88ee90f7e281470d838f21b2264c237880901c2129a774c975129e258c73686d11f623b063968f4887af004c4cf4335a2ce083610f800b01860a8469840c3812e0a840148d5117fa0cd40a583d71c8e030c106838d1d7a49ec1174e4788de3ba458443d7866a0a845fe814b1c8e4274061400b9fd6391c1eb8939012e1234239800a87af3fac1eb899308de2a946c392f71b660a54364821f1f8a3b045e1861500513f161eb899301660a54547896287af4d1c4de821f130a27ac4d883951fd60a5436485e31b0e0f5c833899f0a62452c4de89eb1f890f5e24989851352438c1eb53479b0e1cb498f4feb852a1b242da8feb1376459c8b9c09722e53fae14a86c90b4e16d42d88963041e3fac7ff52f788de41e46d9421fa686087a945c0130e6e267c27789a8843f087c960916695171b5454583250e6e1c9c5b8854f0a9a292210fc9bb043e26ec6e6874313521cb44de89eb1406267c2919303124225d41378033246f26f44a7920517a644921e7c46f01660a5410789e125160f3c3644a199bf60e2c3768a7f012a12424f5ca19147227ac3a2931e93d717ec4ba9237137a27ac7178295129e4bdc4d493f3263d4bde717825925ee264a945c25101e203bc8e18095030948de91b8a38843f24e410f8962a46f1cb44dd86b914334a1449c49eb8bf611ec0568a1913d640e639686c293d7102462a40ad8c0e37544f580ad2071286623d8a1916123d640148ee8a3bf280c4cf4ee985423dbc774859117f9286650c906f854e38ba50cce2f0b3e159c23d8a390d8228644cf896317f71b5c8fc919d07563c1250cc975137a253c49c825b0d7226ec3a189a913ef4a2c60f48ad8756477a2b3c47b052a36cc4f083ad115a056c2b386af268d22b64fb906e8acf27841d68db302b64d1c50c8211115913569e593bb27ae093482444cd82b64f2a04dcecd2745024650180131a6e02449b386c91406004c363911f0c1a1d6c69b80911406026c090c9ad01bb1ae449a409b88e2422c244848d154a004c30682fb1fa6422c2f18a03264613345fd8a0503a2072c43592090e0a14741818109246e0b1c911809b00a2135406e81210ace287c1c78b5121c12fee009860d05f6422c2f18a03099a28145e3886b10764e7c90487050a3a0c0c084923705b6026c02885a10b7e073c91180dd143e43844be8cc921c5133617d85c6812311c4364908b09123f4c2468a0300261b1c88f860d0eb6178c9dc809105d6))) (q (q (ReplayFast.packedGroup 6 0x2444b3895d0a461e845629154848b25849348913047a258c2f48941125609144b4864f26b2255c554802520aa37341c586130e8a0f747b18967089218b46055055a0aa257c4b092691226250411e8963125609144b4935912ae2aa447c825d0bd22564a0b8f2b08ae3a9c1bd8e8325eb371c04e8c170fc541564b092691226250411e8963125609144b4935912ae2aa447c825d0bd21d446e689591692007c4ad8ea719873a0c04e8aae95534c4473a895e848b24ac122872d22c109169348913128224ac12e8961047a258c2f48dcd12b209144ad83950c92330c88e830301c2433a122caa91f4a37344ac823d24d2255c4b0891312c617a43248c2b223a09144af4aa99b9a25649348913128224ac12e823d12c6258447c8b4912b621ee7538e83013a21ea11ec60d18be49a44898941283e24ac660874f12ae098c3a6895f20da25a4306896125ea34dc1c58f5705420f6482a838f047a2aa297ad26912262504a0f892b19821d3c4ab82630e9a257c836896912c2256406185ef20aa08f47b152699a620a7c495926912b63b348b05269a36234c414f892b055223e4152895712c2250430a941f12c64bd44af885512d241b43279268a5eb41f40b489690026257428f8221246e13bc22b896725ea2562a0fc74122c14e2e9c58c4ea83b482c8c9941b8b423c7aa0cc4ef174536ee5ed8fd0951b1cdc3668a8c9a8f3a0c2464ba38a3e2e8c7e8423d90562814646886b047a36ec6a35311a62218347d3531192c60a9c4b08fa5262234dc014941722da391c88e54178ad63ec2a0aca0312b94c461538d30a3530cec50191dd12be1d0c2878d870d8e1b0c6e68a8d0d52122446e85b1071a1bf409791a923cb119c02c843723c947764ae896112c6244c2f481e90c9e4c444358b910cfe4dcc224861300660e2c8ee53118a464552095c17f051a0d9a070c0e112ca4a5c89540e18e621b343a08dcd0a1e2dec37c8a7f0c8204ac070481b903625a2212c4251951476e9598230a32311ec7dc8db30326360280fd3111ff53df656b8637143a202c37e818b03792c3623a8b0c8f8b1b343e24cd38612334a6f9c5ff01d63df26a5c93b12a23f1c4bb4a6b956614fc27d91db2261200e35486a70b763b140c78099091614647e986d8893f1aa43538e9287773c7c247418191ba143c0f740b5816a04a607b807e822b0a2c53540b98d521a9c09485e301723a4c4c340b98252178c08a895112ca26e436b89a10daa270405c89951e4a21a43fc85310da20ee42fa8923030224246b68b9683031aac35381808483122c0f7c0fb011504a6094896513721b5c4d086d5138202e44ca8f2510d62e4432586d1137e18b433b8531022a254443487f90d52423c4c381ef12462e3c4bb849f07762e5c120449f99a2090648491ff222907be4b289b90dae268436a89c101722654792886b1722192c35481290da214c48478987137e18b433b811512a221a43fc86ab0d4e17fc1208cd103dd09062ff86a9211e261c35586a707762e5c0f7c9090303090488a412992ca26e436b89a10daa270405c89951e4a21a45e386a90d4e26cc5bc8395202a261c49186171d2504564b289b90dae268436a89c101722654792886b1722219c41687d510b614c436889bf0c5a192c47386a90d4e04a44c3908f1bd23a4c4d984eb0c2e352c26386e112460f8435c811527620b52094c6d713421b544e089951e4a21ac5c88869178e1fe429886d1137e18b432583b9173226cc0948d6d0302178c2fa8923052229aa0c0c6770776127c04e901f12ee2e3c35c89230b9e24ea094c9950dae268436a89c11e4a21a45e38b99136621ac5c887f90a62192c24b8df3071e027409489b30d4e178c2fa806b0bb904a609489df124504a636889bf0c5a1b544e0864b171e25dc1878a71222902e64b281ef017226e440189870bce17d4a0b89b2817307bc11a89b912ca1b444df862d0daa270432586d71342239c35480b9130e50544d9833f0cee11340948ffd0a3a14dc251838f061a4d92094c9b912ca1b544e0864b0da226fc316941513660cfc33b84490dae268405c898724e626ac0f786a90676203c3ab89232322122c07d8f190b2616742a3812903020ec45f651918daa1b444df89c10dae26844c3927313561434780818b2832121c8c8541983161b4435385bf20124452a0ac9b912ca1b444df86d513821b5c4d080b9130e49cca0a89aaa82f170c36a86a7124601ac2ff8d8f064219b2939c62d0c96148c9398b6e8a6b119c21a854718b102e60f789650daa2704354908f13663ff428e80b883df259436a89c113721aa435381ef0a6a2e244348bc7211e3a4c4d98617202a248a401c6a90d4e505a29ac1ef12ca1b5c4d086d5138226e435486a70a3a14d45d889b31006505e2f18e9283df26e44c3941703de26caa0bc9650daa270436889bf0c5a192c2f3833f0cee11347fe880392ca1b544e0864b0da226fc316833f0cf2254436b89a111ce1aac354851d0a6e1294251809d071e2dd49b2882310561034183885b105a32340248d4b0f66130c0f586e1222a0b3411d90f304d2242219fc83b106e2f1c5288b79273a2e220f7c98712ca1b544e089b90da226fc316864b0dae26840f7870510ce21ac436885b172230a4a0a89ab1ae2148c22b88030dc219f42bd833f12ed505636889bf0dae) (ReplayFast.packedGroup 6 0xe443b380251226000456e895711f21274168856b074637144ac47678002167c2fd8add12ae0e4447c82d10cfa1d0476693f312b6257c3b38941040b40340cb89cf0526009c1024add800219f4517c74514710e8e2fd838b07b20f741d182448f772f6c734467d893a44721c8c0010f761274495916100020e4493e89571b0a1d0c396895f0cfa25a250cca191b090e46000906f093a24ac8b08001072228bc4b443918e820e444ab894100024e4418393788cfb2504000939112261274495825d140627dc4ae43918002127449586b90722259a24ec001093a19f49c8881ba7da030a33ec001103621fc4b1867d0536255c14f8913093a17ec2cf885d10aa4fc44b4906d147a18ac3258ac5990e2b066068b8e94d7089c0c785b71e02124251ec5bb1d8a063c8d7481b8cfa0a6c4ab829f1eae096424e89410002206c0368962903723e44af891305a20004338876712b605ec4ac93f1003e450c82d4767a0fa4b6440d467d9c5e00022b6c09709ef11d424644f38b463c7a19fc47509110b4619f82d1093b00042fd8ae485a30b4488e44539aaa095a168c00105a20e463a18a38867f0b4419f874312ce446c168833f0e6e1d0c000887f09d60e442378f6f0bf62a5c5ac845194d61b621c8c2d110ba256c4a082d1067e1d444ab80011eb2244c131887f12c607a439b906d12d215ac463895901864fc447c918b003e12d41c8895d1cd6419c040837b01ae1e5c3ca87e70f9a371c08c845309ed0e465608f24867f28e400042d185a2258c3a08967000201b488d42d192be0e444b4845105a213cc276833e88a313d4278833e889717d465143918002257c009895d09de28bc4b342d18002112c4ab845112ce1d146c2844b12ae11444b387451afa23e44af8a0312ba148c2758391122619c4463895927e23cac22b849d1b8e0dec720895b19de21b461482d0893b192c4ae85230ece1f8a228c44b12ae257c00084ef12ba11c424e906f08a112762758de888a323e44af83911226112c4ab8671118e25649f88f2b0cfa250424e8269003e115c2758cb91c8202041bd8dc70fc61fac3f38a510f36206406d856d0e061944228467d800215ce1478e2e893b256c227c62d25010e4622589570dfe19c400082a50c124e444538027038e0e440cb859f0cd90e460008609054a229c9c8834112ce256437f867101363cac4a0918b12b6257c29488f9118e192c5b9886910da1fe461483910939112e37f867112be000422589590c0e113c47c85731226403404d9081128115ce4af88f90ce200040d181e9004a05ec4ad84b10a5215cc51e84490c9619f254accf9092d28f60008607147915ce0b48841108630a43b5901f0af9113e00088a704b20cec37f9391052a244c4a0906d03d215cc54a844f0ca22b744358b910cfb19f43158dfa952b231c3bb4573969a14e698c87cc8897257c3388001077215cc225939127e2192c9b9444b8896257c22b83b90dfe19c400088f91e5605a429c86090136256c3fec5290afa204c5288cee8a73115c46389130d26207c29c46938f5e3d922b9c44b12be115c4638841108630a43b585730a7314e43bb457387720cec4af86ff00023cac2b984ad2722256c48980290ace391c0f4894120da4d8c1a2444b877219c44af80010a5a194434993f126e620dc4208a5118523b744a0844b1e561eee14a8e2e889719442968a511dba25040008cad0896256c0b4856711f11a4e4af852d08ae0ee437f8671000218249c8809b11f23cac4ad8169195a1eea29cc52f26150cfea0a8966847b14e454a400192c208f40008e71051e37dc4af8d3712c64c444ac8f2b08ae4e7c52e896912ce193c04887fd12b900064b08001080e258c349873712d2193c3a1896712ae49a448981e90bd2447460d885d10760cfc5784693847a00046c38ab90d2625a4546911c8d27000411e8ab924d2101c4ab91a92239101e3068a288003255c11e8407000218345724001847a0a24048896312be1a4c000896724d200a44ac823d122625844ae91dd09de25a477b895b21de23e4795914e800308f4934874108ea280c8ee89690e5a1b3495e800121f1101e4ab8693047a2b147c584072236259c3968d8720ab3a9c7d8c3851901101e4ab926912262b144b181e9125609bc4b0869312b217bc4af823d12d2193c8d4937312ce1d6c42191c71b0e1dac2034f8b92c61a4c4ac895f047a49a4489896112b63ec477bc4ad072a004c4ae8d451dee23e43fc8d87102e1cb478184ef12cd2b1630692691226255c4b0869312b217bc4af823d18be1b244b4829511f23cac562895924d2244c00f89610bde08f46d6837b070a32044ad83951f160f12640d1991d052b164ac89610b4247ac907895b1553466485e469392be08f493480331b9a0e2c30988f9004a2b941ee83d902d2112421a824520061a4c4b491eb15b61ab41db8de9186a13ac234c51d204109161c592e708d216942e0423da4d2258411e8963048a2aa45628c811a6e0e2c3098f5718eb0f741ec843525ce11a463a8ada9903255c4af89131282098c2f4895901864bac79588f909d6007c5a481690f8e256c3d68c8119712b1611e896324d2244c55489571282098c12289610bd221744ac80c311f2007c3e3933f0f492aa61228eed048a0a6c69b8959047a258c4af845715523cac527896914ba)) (q (ReplayFast.packedGroup 6 0x14745d842d785ae38c474c8ca28d2723d449689390d2624ba003c6cd0e62403c566800716c904fe496890f027e33cc4944b81827e243c5c08929125a33ce7a9893e97031b3432c872f159a2c84495413f925223d460b893b001e04fc4988c8d10a624b49b1890f222a11bc3b18c1119e51d8e2f98e010c6e24e209fcc8d10a61f043c2890f096e34bc35a851d0a6224f449f8c6b00d324e42f990ec801f305c49d88f5125224b49b1890f1266004c49f800f096e41f449a8069191a214c61b8e4f125d01a649488f5002624fc4fd892c801f24cc4988477182e24ec4878929125a4d8c009893f1806191c9dc88f51f2e04fc4978ddb074a003c35386af0b46128c25385df1826154444b8069170104fe4968933126211dc009893f117e007c2fb8c11097e211c4288a510f321954383851d027e129498787629f2f004c5ca4c17855638bc60b4c8588ae48da60bc90f12520aac4969363126e23d469b892f0bde007c5a489311d4e1b24741860d013a24e43e38c170f49300e37f93b927a12ece976886a8b171bfc2c54ac38b424662545c027182646648b48ab326ce0274545838f0d7224bc49c93b9182a24da559c5fb0b3e38bc82593d505560654546c18b03852a2e4dd93c11766254a536cf851ea1288e0718b09054211bc7b780970b221bca41ac307190d10660918a4a81c711ec9ca80e30d863e4420c8de7106a160c42ad26d094920d66f3808b197110669f98a79069e20d2071d395005211ec07187430ea21b0420c80b3069e17ec41ac58b0ecb1ae4544458b925a24dc494936326b910e6496893712524d8c9d244198b161292071c5fb272a00a423d86c71afa038c55984a52056129c85e854715ce0ec420c843901ce202221ccd870bf60d3c076859d0262002428780010eca4d2421c47658bf616fc9158439858e0c0c9ad441988ce1064020887281c71b1c23d80e30eca147421c47658d8e09646c38d7d0bf60d3c3b2893726ba24a23b2c34f1afa17ec6c3809d0d8e00049b682590a9a3a9439bc7652249153635c8952869f1cdc20388550d8e184c1a7883508f629b4071854c906b000439b834f16121b1c153936d106a27be4bc86b9125920d639b936d069e2c2451c932326da20d4203834f00161cdc58488550c2a184c2f189ef125e243c74b893c93df4db442a861513de1ae449249ef880e1cdc93b864726da0d3c6c3800b10aa178c0f486b91422254a41ac737069e2c2449886b926010d3e93e834e8a9b152421cc4a3276e3eaa1a7c439069e4e7c39b8a390a923bb420388550c2a184c28e927f2232153421c8eed0e6e28e4203939f10aa1524309851d24fe2d0488c434f8e6e1b1c51c84070e461c9c561834f1069153635c8cb28873215430987371472101c4f785490a9a288c9738c850871288e2a488550c261cdc203847b145a128c60184352379153639b854d1f2d27be39b86c704b2215430a86130bc628e42038a8d1322260c4d8890512e6247c0f4801f096a2a2c788894d252e028c4f7800124ee191c5118c1a951b215430a86130bc61cdc51c8407151a25d44b5896d228a23ec48a8649072a20a400f84b5187a1e1475b851d19a211244a191bd00ae32141968b4c951b215430a86130e6e1b1c20391471242246448b88f317320e54414878519a22444144890f0d722a34492514790aa178c39b8a39080e451c4c9929103d24c0460d92fb10754c069888996a28f215430985e3080e4c044c2914713124c469b68000a6174d5c60d530190aa185430985e30e6e28e420380010a9a49dc9b6864713de2bcc74b88290f0a472274bce971731288e41d88410f2a288c06c815d10694bae9a28000996724a449788f51966243a973c72922824d4293bc6d516e21c8c193925aa3bb1c8c93b925a9a1f05dc0024a8b8002153639b86d5064a2a2c6578d0f052a153c2a691dca57b1c9c93ec6d5000149a62cf85fb0cb23c8c6c981b5225e2c928f5c62d101d47268e48992a3bb1b5410793411f813dfe7bf88f504d224a28e3c36b1b5946a656593eb24b52b463048ad0a3172e3c8c1cc0d0d2d2f6e9b887268d971d3436543cf852a361c6fb8e2b0d924c0439a874d0c3600a45ed91610d720a5436485e3255624d449b892b127e483c1e78930a2c31ae44974d098dae0002299c6d71d59028629980a109310c261848d0887a70e741e951558a8e3242516c54b1459450e1438ebc903b1cd490686d518e6207288ec29505123a9a87cc6c915ca0a547534cc3803e330a84dc449204141ae2ad906a885f313c2178c8e8b0f11742c35081820e01fa837c7350daa2b2c21b8b20a03f1cec36a88cd24b61c8a620c3031882397a126d199049a168c2f04f8b88f612aa795cd5b00d2177a77bc101058d2c6636b847116313a163558e848b0f1cf42c3466f8d3a349c3374dbf851238aa2b0c7531ab636fc2b04edd8ea6151c2a585619ab615840fb869c99f32b741048ad3066a426a18cc31706320012462c209118932b6980802917b7025c6c38d510e9a3b5a5a6d25b0e512bc639e8659062a2dc256ec2d9165a0a0c1878a8f058e292e8dc81510011244e1d684a2863f05dc18f47678002460a33ec4750915195e31d90c28a6f17fc0f9449d8cae292a1c8c53706121c1a168c2a51e2d000624e892b283e00042fd82d112be4fcc33e42d192c6) (ReplayFast.packedGroup 6 0x12c44c28993013600940bd405f8c962d2c4dd8a0318ca1bfc9e382fb0ed2191c5238dcf27e637640b4852312c6017c29d830306420c8c383800510da30a43648579048612c42ef83ad132514ee02f864b169626ec9e386ff140631943b482fb148e373c9f98dd912c61b4429181690c8e19544c984b10af220543ea853a8cab083c63c846f2332417422984a68a77083c50a84c680bf192c37f8b4b1376280c6328769148e373c9f98dd911c613c4276805f1cfa1dd202fc6ff05f61da43258b4b13764fcc6ec93c700163fa4012805f097612c44c2817b1325017e32582fb1fd22484005802510d21fe43ca86ff0ed22d2c4dd93f31bb2280c63284ed09e213ac8de8b95278e291c6e781690a76264c0bd8cb900be4f3a29dc64b0caa4f1c471853b0eed46f632592d716971bfc3b491bd1b9e1b2414d8b4aa37b1b6c32582fb0dfe1da4323833b0d722e54361875b237a264c63c846f2566167c787cf0f147946f632586ff06761ae45ca876915ca48144a786c904b24f1c05191bd18ca30bc44651bd8dfe1b6c19d82fb0ed21b0c3ad86c90d722e54735821d000246b627986189ce70c3c15d47698ed217ec17d4db1902e21a46d84e5f9ce6397a8a0d199094d36c629184bb1cfa05946d84c658c96267a3b4d1bd0ed2191c8d68f27069e1cb43668c6510c64a541a592cd1e924502966c76925d646b25dad3c7133e26a45da8992a52b1da432391ad0e5a1b3492152919722112a935c9750c9225ca921c00f00012ed64a78bb51cd101a64518068a37b191c8d687691d6a3c9a8d6c9bd0bf634928bac0390001451e25a8e5ea003293c49e47698bf61da26abc96f09de25e26a8c2a11aa24eca3b4c6130bc60bec75f9001228e18540148d2500260d3c8ba8a130c92247c4ce89730c5a13bc0f48769168224141508d57276546a625d914ea2eb400417d86470c923c444db51478c92260a800d3c70c26261417d89bd069e26a425d8ebf0026267c27789b1001640044ba81691746264c00086d508de2a2c831926aa27f1b541e65063a836403e2d3848ca0030bec4de8fb58c8e3c427cbc6b9149e24e2788cf9f00013afe4da864913753ad61928000833f067c4da4eb188f2128c253854b017922b62fd88ac9b1b17ec6c64e7d872232a47688e7c9c9b1b440004ab3896a3e62545c46f0db62acc54580fb2346122a559c46f094a129c2208e4d07160e141c68e83004e42f42fd8a39099a3ac4245808f00ea010c24a87110eb640ac002917515653ac62fd93d30a361d6c01e933920d61c542dd83750321393623784a509122a9471886c927a6146c020841f082e21cc2e090bd03760642718c5fb0c263a9a545c46f20020e148cc8a8b0c2a376e35c800695170e148cc8f11071a46e403c838b09d61b6c545851b0eb604cc6ed90b512c5376e93e846f092a03745a086b920c624bc6eacf4b10312a2e1c2838b069e3c049e98a8b18b137464968a9112ee16842cf86ad091a2a9404591a31ba237542e086150c2642f477f4dd594fe1ae44bc4dd1952225dc2d086ad091a022c0398489154a1abc35385a90d920aac0c585130602358e16480009a5f2fac0c78a85091a08b4601c38525652fae1178c0304652a4635a86b712f22e0449649d78a3e14a454842458716184c1ee83d9086a091230cc6d7227d17361448090847f08fc4a1861315c908fe4b9801312f611c411a85cd10d22f1c11f896d233e2a7448a800104161b5c35989d70c321b2490e8beb1d61275e4b989751ba24b322e6c01326d225ea11fc01312f61fe411f906712e214a44eb88fb09622e5a11fc7f9002625ec11f84fb12e214a41c5897312d6181c8cf88fa847f2f1c5e78973002625ec2388f6f11f634bc0518e4d12d60e5411f87010b9934be3fc847111f6181c4b5837f15933c7c2454607872a12d46b140ad8c0e2b2435680ac92af25c4009896f12ea115c2fd859f0976245400f80c50772364c1c783c70fce1f9440c93ef12da31e4697933b08f6199c4ab4d2f92f225c4009896f09de11ec9a78cf38426199a218c2090861305e099803119e616fc60b8ebe99e71ab46798f5f12ad33ce0208a84982f0b844ab4c038d5e46b49594b8198060bd628982f51701300e23a8c0305ef29fc04c82f7091e16dc1c291da98071dec4ab4b818a32144c53f818f170208c435792b317630e142df4b818a26063c28c8a7f090e2e025b2c6d11e92082c5b285130dda063c94a82311703506c2df4b6584161b447a484750ef618dc53f86410eba0264883924320ed2b3648889451d86250a54fc0410c823ed2452cdd501623ad4251455d8daa467208ed26d015a1a4c51c84a50aba1c4424a807502391a4e43f80e285af15940a78069811603b2007c7230e4a0c9c8354007801e24f44878c171276001c49b85ed00d224fc36682d70b8e2814427892b1e921cc493390ec85af24f43668b3b0e5e3d244954069800e24a449693632272300a007cc172201001e60b9115001e305c49d88f51252001c49884b7014624ac034893f27722bea034c6d100d224d439891a8827f496c5ed40699262028c25b892d121e35e444182210f0a13ac4288fdd00d1001e36d800f182e24ec47a8929125a243c45f8b81127207a42f9813f000e24d49338169153e43b4182884f10a2214c5c88c290ed6229434982d702ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323471e8dcd1c62027474141dd8bf6280c02f80cf12f626bc4de85d9014a026c9c8898b004e26646b9890d08ae05a491b8955052600460088b3303ba0af22ecc9af137a249c2ec84751f222434509908f1315284e4bd85f523e22d8c42045d98bb226f23b4cb630fa117664aa89af236e17644538a19055517664bd892704c607a44c585f5266a47c2056d36d12d1017e02f800f069e191c3b48a13015a320c64286b9127e1b24150890d14ae249c4cc82350b3e17641c78a8b0f821e14668885d1315349602d912e990b003c1a7805f12aa320c3b486b915ca24fa641c05f001e0d3c3b493f313852a56194905c903f1ae448747bb83361b5402d805706964fa2339d00d0512126e80882448897004c50189c2801f284c007805d88ea423a007c7e90ed2003c50980ad00ba40e4009849b12fa263c4cb909912da18b422b86731262102401388ff20b620645c8844b1dc62462339c6b9132d126e3f486470ed2003c50980ad00ba40e4009849b190a1eec4d6898927f2502c256859f1b260e3c24b87fb103e1f9c3398c82903f1fec5c8844b272224923ddc76909361eec35c840912691eee24d8a13103e1eec35c9391018624ba3ddc647001e284c02e8013103e126c54a84ad0a3e13bc3dd4c8592de25c44b58d5713ae12b43ddcf03102e1fe466b849689371fa43b4800f015a017440f903900262db498f849b12de25c44a188fb0f762ed224dc00f0fd20174009881f015a1da481c849b16db26b44c4895327f2242c9d08c848937009c3f48769142602b402e881f00264c7c35c8d9d0936266c4808b6d1dc6246a24dc6470ed2003c50987e900ba207c81c8013263e34942568bb5102e1fe466b849a9a4b207c056800f00ba004c3f486470ed2284c98f86b91b3a009c4a589031a4a1fec77192ee9a4b335c6684bb5895a4fba54ad39112af030c431c6b91265207e02e80130fd202b4509800f0ed2191c7c880270022218c4ab898112d6233c47e897d122e25fc4c484b102d207a413d851f09de15e440a881f0faa1dac26384c51c96058c0a08fe292af191c3b48a1300ba218c4ab89ad0b3e1ae423a8935227e00024abc7e90c8e1da4509805d10c63e440138011002602b4007845712ae2a5447988ff1202242c25693ef0c5a4a4440c49578fd223ec00787e9122a17d402e8a130c8e255a431c8631e4e1cb4195815b0d8a001412184410bbd2a5625d800f08ae191c3b48a131f22009c0088013015a05a45b689191236147c2be88170ff2167c009891b0a3e2a525b6c00f0976115c5098647003e09ec5b64b6384f6007c2fa81690976115c3cc8a371852036c6e3905b01022d8a349c5f50d2617625b6c5f516d901763f4805f0ed225ec4c58dd9176a249c02e8f91121a007c13d800f00be262c49385f5015a266425684571426191c5b6cd930d270e3c349405d801e017c4c58bb5124e17d40148dd9015a266425684570fd225ec50987690c8e255402e890d1aa21b0c3ad8a031ae6167c6c9838f1b5a37e424b405d84c6003c2fa81e91bb202b402f8999095a115c0b4801f0146017406c8a030f2e270c5c8914916d92ed602f898b1bb202b400784570fd225ec50987690c8e4e44013890d02d200444aa805d14062ed4771893e80bb26646b9923680230174568819705262ccc357824f039600423f4ca1300be1da43f48ec9054a0d045da893f1a37014c63cc59f1d412ed602f8ea48fd31da45098c07015a003c02f86471b260e3c5da8259051e3ed44c58dd9121a249c4cc895508ae12ec2fa801f014608ec3f483c6980f0a9c3644a8b93324a7c4aa40ad8ed202b4067805f0d861b2439c829b26cd28ee1098618815b1da43648a130b3e02b42378a130ed2191c63c8a46815b28ec0568a130ed2191c63c805f138629dc361846f0b3e364c2ed8c07143e468c7358a8b00f23b9c51e4c078b06152c85d8cb91aaa065478f82aa94ef1d6c3614a3b8ed240e4323876900be284c05693f304b2003c4bd890d1bb23b347038d93124e262c1c784bb0bea007c22b8693878e28ec3e340ad94261da43238c790ace0aa40568a0327e640e42cf8d930bb60eb4349805703351a4e2b2926d143d02b61508647142602b453b86930eb628e253bc647142602b4154802905421da463c846f0239291e2ae80009427017c0078d2514263afc3b490389427003c02f8d250c8e291c7888a12948f19240074a13a4d6003c02f8d25069e284c0098a77133a18b468d8905148e05a44c884b10a3e4b642bc894d102a216c3ea86b90dc2131c4b08b3b059a03d436a8325180d346e35c876908122cea523ca470d722cea523ca4700012ed63b486c8948f017c0078d250ed2291a53bca1309de19244ce400f80be26f453b8647001e315253bc76915ca1da402f89bd02f625d4323800f1376004c4cf834f135213bc9e3894f12c64b644c98a4784161b54364846f11924874440d41b091a16bc118465584161b54918453ba58a1f320bdc29b1101003e8ba8f2706060d3c0098939001e3ad45da400f8e5a1b34007896280bf1da437f864b278e2d2c4dd8a0318ca017c4a7817b0a76264c051853109321ffc64693f31bb241f46e78a77172a346c4b18303057514ee3258b4b13761da417d864718f2258c3688213246105ee3258b4b13764f1c00582fb0dfe1da49f98dd90976) (q (ReplayFast.packedGroup 6 0x27440e88d308f6278c253481d91861d3c0228047005600b40d58db9169235f445b4725834e301446541a783460cec35c88bf034e096413d8263116e32b446141a78d7222fc0228047005600b40d58db90346069c9709221059a0c0c463820b1e7a230c18388ef103a0d3c39a86d50e4e1c9468984a89e7b082c2188ca7150606747c091a300b62eac16386d7024600220d3c06500c21f343d481a683574b3447392a903561aac35886af034617ec4638bf51e7a084a966d2a9258b1adc45f526ba4d606ba6c4c74f1b114aa60d5820b118d30366438c0d1cc10dfe1bf84889d630eac758529584ee09ac45f8209118506ae032806100ba233c94a88e72552238c02f85f503554aa694a88e700da4aa445f52c380ca01840d352a98e824a9e35c88eaa52b167c94a88ef0d6a23ac23a9076a52b017446785f700ca018437f929511c6192c0d552958bf24a5435a86b711d622fc31b86d110054a5635a86b711d223ac45f863705ea444a549ca9325234a9c0c841ab835649ae9618e60a4931adc473521d8d7222fa90dc6b511d5481616682ef25c2232a531d0170a1a298a858c4b9097a12bc46788b72162234a877c8db097612b445b90ef11a547c61bf848ca38f12dc04b88b69e7b471c79e51bd9346341c4cb4f6b84123daa8dbd2b31abd158e2b18578a35f07e402151838e861b128b3c5b90b760e340c591af008502f60c5903e814b02f40524e4b8552025c75e8f6f233e123490d90e8817b02f48138e4aa2a71854a0e5149872a3ada345c475206104ae3a9812a8b371cec330925b0d16197c002859b0b751a2e35387268b371cec0bb868b0b3542ee3088f68a133115c685500f811e123a7e7c38d25a913369eb84cc9f931ab48074f5d854a34c26ebc47b1bad3ace36b8eb30596225c50f4f5786fe3e142464f1184260b22119d0a7046600c49924ead890e34ba752c5a1020e0b2271ec5f903e5176623a909d1c82123455280251e3e010c1ce85d89bf3384c1a584de9b3b16e49cd86449aa317f40f94d3f8b42022265dc09914fd2ce636b84fb020a151459c4c85811612324e6c6cf139910be318842e975b440c35c90e095df07440978042935f042c35949998e06266438249a584c64e924ccd1671c1d25ee7f382c28dd3184c9f94129982604a205ec0a5017a184c71e893f071634dc3748f570f620f7465d845f1add1ede047848a8bb3105c1ea40bd924e02f42ec8d51127e25ec486898b0f6e26dc7e48d3e92f7354449f85d9121a37e44d7898b017a2664256892712f605a464289c30f6e26dca0c8d3f134a0a2423886e9014a18343d88f5d1d8a063c2d7941b24911ede03680a48bb317640618d9c8f27041c75645d9814a1d041e789c2878b025c69740bd817a32144e140bd80521764493898b121a007c6fc89af097611bc05e83c5094e316404e851d1f9225ec0b4827b1f6a1e4c3ca87b7102e2bbc3a089c30af213ac65c80810c1a2b945d64aef935e2bbc4de43c5817a249c4c5890d003e37e44d784bb071e3a941bd8f11136e3a0c2f7809d078a1fac3cd8fb512f63f266fb80a49f6b05a413d80d89d4b3a94788c0a5017a1d046df93669d4b02f487c860d014902f62378f11017a12345528ea728360294306937e817b3c4405e8ea51f9e32e2788ceb501493b2614d875a9d6b38bc0368bef05553a961c68df9090e02943a0860d0d861b243a782ab00da1ba4741915d00863f244b440bd814a11bc2538c5902b23dc4246838d197202f403c8df90e82183436186c90e9e0aac4b486e91ebe27ac8ae4df99bf2101c4de4da388c2368a725c74126cd38f63a08ea49bf319c40524dd9870a3c7a6e7c08b091534fe69f89549b47143474e4d9d9aa224fa6abc20f0c3135467528c858e8202925e9d1830cfd2eae1618323064200125cfc6b90b152cce020841f27092a2e37f8235126224cc9dc8bd311190776989915281971d4468b40ad9b9a077452b40a5814a02b44e192a9137a270c31680a500be21744c58eed12f60af449380cb0bea2e3c71792851076096448687a917550af614f8d3081970294776932e814b26bc05282bd121a295c54580cb131626f449385f508ae007c25d805f138618b45b7883b0fca0f1c1c783c906f62f1c59985fb173d2cce02f898b137a270c31685f516de20ec5e38b33173f171c4db4b338b3e2d646c6939b117a4e3c23a83ba819726f44e1862d135e185404d829f13321b140658d1b0eb52a2e052936694af373469b875b05360a94508c02504890af605289c3057a0a8495442bda72a0af401489bd014a270c31689af1c5e032c4cc85d99c8e4aa215ec0a51b9a07763098c070eb502964d789bd00be280c0ee89b7057a176449380a51d9a262c4cc8d730edb179c50845d9936e280c4d789bd00be17a42ec89991ae61db44c58a11872a12b461e476d80be45b41dc89bd0bd225ec0f48a11263517664de916d0bb21db4509c61307161b2407488088edb068c6a882448bb325ec4db85e9135e30ac4c542bd83ba26dc50189af137a017c48685d9124e2a2c4cc846f14ae262c509876d0579295e0ee89b700be26f4501890d0bb2009452b4a8b80be26f4501890d0bb2009449389a5135e35144c58a579b46085c12245d9814a3b344c589991ae62e7a15ec90d127e09d43a289b713321b0c77990151056) (ReplayFast.packedGroup 6 0x1ad435b88eb1ff222fa0c3c0d11186061c29c87fc84f309e43a4921a84f309e490d49e38716237e23a8aa484f3069445d86110c6e3abc13c841716621a9c37a4279834a22ec0ff827925a922862868e7a8ffb0344461818700ca018c183834481531ab4054468185ea123c1c683851b92476a2e7c8ef118e04fe36a873b203e233432f813e897b506c247427383fe09ca151c617031a08ac3578b15256509e60d288bb0d6a1adc47588bf05de185c85f818d071609dea0d85bc84e70a8c52c422f91b6147c6c141578c6e486a068d2c501a2069445d818d22e503460d288bb0356061c45b806300c203440d288bb2326020406d879910a20a140238045005a00ac467815714ca36e42f58c10835f147c294917883570a1430b941c82af22dc0d288bb035641342e781571ad6468c8c941ab919e03440c381a5117601840238045005a018c0158db90bd6494c3f5879b01b602048c940d18412069445d8285030e018403181ab116e12f425f84b711b6233c4698ff3145a45540028ae12086064c181831914be232c04e92210f9a1e540688081236a23741178f87045906ae10481a5117606ac46984af11b6062623a81888357069445d82852322236c23d90b109721ff20c3c1a5117609640d588db04ee232c13f8267116e230c0d784af0972234c4678475030d06be13b88cb04e622fc13388c304fe22dc0d288bb0d02238c13c88ef035e237c0cb85cf1e46168c05541af84ee232c13388c304f223bc13988bf04fe22dc0d788d304220c9446341af84f245e413b88cb04e622fc13388c304fe22dc0d588db04b2069445d806300ce147c2be88170ff23f4446781af1a7e464a13cc277119609cc45f8267118606ac46d8047008a00b4031802b00ce09e446985290afa204c52889e3114236e24f1c1a51176325482648a18356236c031806704f22b7c469427984ee232c13988bf04ce230c13f88b7035609640d288bb008e0114016802b1f72065c23d8db904f217ac3fec187119d09e60228047005600b40d288bb04ee232c13388c304fe22dc13988bf1f72065c6dc8ef504ee232c13388c304fe22dc0d588db00c6019c40c82790af91a0613b88cb04e622fc13388c304fe22dc0d288bb008e0114016802b0d021ff446982111f720c0c0cb8db90bca193c60647fd8d0206ac46d806300ce1ff2340c2771196099c4618273117e082413f88b70356236c12c81a51176011c022802d00c600ac03388ef22f21a04469851f0afa205c3f287f9110602742e782511b720cb42f2925324ba3462340c277119609cc45f8267118609fc45b82111f720cac8498db484ef09dc96242798a3a14a47194277918e069466d88ba835706ac461826104da099c45f88b7119647fc46341ab834a22ec0d588b704f209fc45f88cb04121ad46af850d11d6190498b41aba58a11d40d541af8c2e482a0d5c1a5117608240c4c0971f12062481841a5834a239c340929504ee09ac13e8281117e230c46588b71142234c0d584b3095e471c46788db14c6450a0d5c8a111a606bc0228047005600b40d58db900c6019c4f188db15bf14a490b49e3834a239c3408281116e09dc45f86b5161a23aa450c1a511ce1a0414088b704d6230c13b88bf04b206ac0d18fba8d03069447388a10d02486a451c20f1fb122860d78045008e00ac01681ab1b72069447385ed00ca0184471864f24d51a0634088a1117e0114023802b005a06ac6dc81a511ce17b496187ab109e1afc25784b91fe60bd46f541af834a239c0d792c48d03236c7a688c6835f23bc0d788e30d023fe44754681834a1ad447341af834a239c90d88ef035e4a5c45088be835f23bc0d288e711b606bc46592c50e66069447386cd008a011c015802d035636e42f6806500ce2b7c17790b109d61bdc92b862b0d0106be0d288e711de1b340228047005600b40d58db90bda0194030827d114222fc0d781a511ce09f40228047005600b40d58db90bda019c3d587a90f9e20ec9028ca30c560bd437d48a1834a492240eca0311ad1c962378db51786053c45141a5834a23ac3a0805f034a23ac0228047005600b40d58db90e82238c2f48cdf1cc1069e2919208834b0114023802b005a06ac6dc81a711c617a435c88bf034a234c392885d11c61b6c46d881d11ae004c056481d80ca018c03384ef0a3e18b44504725834a234c35c88bf034e238c0228047005600b40d58db90bd21b6c0d18063119e1c9446d89e321be50648bc4725808a011c015802d1b720e54032806100ce0d3c477864f1cc22f4c41d88d70fca419c1bd83c2834b1ae445f81a711c60114023802b005a06ac6dc85e900ca018440e87a9195a1c9477688cb1a6e288c0d288b68e4b20743d48cad0fca1ae445f81a711c60114023802b005a06ac6dc85e90db6068c03080670e4a23bc3278e61106e34dc52888cf13c61c0c9ce83c68e4b236c35c88bf034e238c0228047005600b40d58db90bd21b6c0d1806500ce1bfc8bc84ef1a26278c92b881917221c92689c81d0f5234dc656c045008e00ac01681ab1b72069c47185e900ca018412c81ae93c7233c01490ee903b069c4718045008e00ac01681ab1b7217a4032806710761c9602f867e834f069c46587250e9e37340228047005600b40d58db91bee230c45f825d00ca018446785ef035e1e9451389f30476))) (q (q (ReplayFast.packedGroup 6 0x31e428285fb0c26183430a8bf7273216841e688e2849311c4124848d0dae11c48b74249820a0c8c189815b1f5e1b5c0f28c6d08e2121c63c81f30bfa092429b8029055a470a124c6d7020a092263cc059273616845fb4c6d8dae2ffa633c6d71d490cbe059832f1f851ed66ae82e50dde24ec6338e3d05be25dc6ae86ef0de23f9c00989c1071a23a46b385b913661684329810701163ebc484851d04e21ed2633c013222a319c238850521aa0ba41738f3e98cf273488a4c658e7a0c6c39441298d561aa4094471f8d561aa405a8d548bab18c43ba42bf9356265486b851f002626820a9c671017104366ba89232546254207bc3ab1e3e0eb41d586ab0d521a9c0a993cb0bf617fc07b919924da34bc24682b3071a16d471040f78756054c35586a900fe0afc07b848f024e135c08640f7875a0eac1c680f70ba9054e35586a91826054c03f45d58086063c1d586ab0d521a9c5f58231220e1a0471081d5196e3b1499285fb0baa1b646b4871f10aa0aca07bc6ab0d521a9c03f812501ee08c42da93ca979b266c5e6896e958f193c5638dbc98331ae44d148db91b625f2606cfbd125d2f7e1678de0978724c44978b4911e92e9e05281a325a232ac7694b5b84c608da463d129118d2d3e58a8924956724c449988f5156624ba3b2c7650b152c564cb8b5b13112c3648c891b123e248447993d9122d2b864c18991133a241405184b519492b7e0239118802300446bd442f802210ba56bc0111cf9298e0088db0884b00442124a5f80223f8a186c0110619180e0088602910f0044443445b8022116a52cc0111da10b5600882d493cf00444f3478380221e0a4ebc01119511df6008877c80930044024402f802200ba3bcc0110ef11d8600887608eeb00443ba48ef936a265c4c491291216028c633423f91ce08fa475d07d11e9239e4b889d712d9238e35c910281fb0e1407e8ec491b725ac83e88fc91af1834469c7b11d89233e07d8f1e919717bc57948c7924a254c4da89890e423312461c6a120c2080245fcf01183122ee7808cb8916f055425448a5990e258a40ed1d90a4631923fec5ed1361173e39e8c730b9d1e6e16c820b062a2e9a3c4cc8721c61c1a3bbd0f30e334acc358809723e11b2e6a88d9c8c0b151c2a580048b9f0f440024539a5663a221e0c08f01ee04d21d2d2d50dfa07f428943898be22dba1a0c28b14c90bb60ff86051ef90a8e0fe81bc83831b5416c820b22ca458c83540e58b7a170435785a10f6202341184089831a0a5c0ff86110392070404490bf23a20a8c19c802701ca1e22044c2970c2206340ff81c9202e0bb431c89f90b82168485383890112009a13cd41b091908be2208719076106be6f681a58316144a0abc5a11909034604b848d1f92124435885bf06ba3c0204dcd791269019e2f185b880cb015c02c8bab2341018e30e8f6880c3267c3a089a0808f34844cb40458a3e12c467f402d935a268c4bc895312164b644cb402b8eee004603288d702ae004472788ce8023019446b80d111ce00440ab906706f639ac04082790136234c0228047005600b46dc81a5117601840318067072a12d41e087eb0f36034c051834082af0044032917904f2026c4698045008e00ac0168db900c6019c46d81af0962485a032c27902ae23ac04d88d3008a011c015802d002236e406888e7034a22ec031806700ca236c0d7923709de12c44618ba3201a233a032c0d111ce0d3c4778539034a22ec03288e30d960a7c117406581a2239c1a788ef02ae23ac0d288bb074a019229cc0d111ce069445d85e30c3614e21a0d1b1118509e645b815711d6026c4698045008e00ac01680111b72034447381a51176018c13c834111de0d3c98188db119e12b4a0c434184f2034447381a511760aa403288e30c361b22032c045008e00ac01680111b72034447380650bce0d0229cc06511c50d0669b88ce84f3034447388d7233e08be45f92a702af207404d88d3008a011c015802d002236e406888e7034a22ec0ab88b704f223bc1a7872d11b643f425888cf1b7608ba13cc157116e0344473874111c6026c4698045008e00ac01680111b72069445d93d90a62233c80688c31eba0af405188cb1f8e22fa0abc0d111ce1d0447181a511760aa40ab88ef1c6a01920abc0d111ce069445d872d1dbd019604d88d3008a011c015802d002236e4032806717bd026e06888e7034a22ec04d8ecd11d5026e0d288bb01a2239c1d280d111ce069469888ba802300440ab88ea80230344473874104f2069445d860923060d0446588db0a721bfc0d288bb01a2239c30493910136229c45b88d3004e41f400888c284f314e40d288bb01a2239c032806304b20a7c1528293117e232c461830704f20d1229cc1a511760344473860911de055c81c88ea82af055c06888e7034a22ec1d2c29f2439055e06888e7034a3c5c45d40d181a2238c0228047005600b40ab8db90bca0194033864918d9055e0ab81a51176167c65b92c482af055c962418788f60e944524157918e055c320921a82af069445d818d220e026453f921a81a3055c0c385cf14b2232c0d288bb0c2203444618047008a00b401585390ffa22fc3e58c7914a22d3c6dc4a59830e069445d86110ea607fc56b921b0f7b18dc50e8cbe8a73034446187fd060e09e63de87cc830f09e4465818711de) (ReplayFast.packedGroup 6 0x245a655cb111ab62ef40024c0d85ea1b2c3bd895a8aeb2f8458d40c98ad603f41ef851f0aea1fe45508497071e22f406482f525661d8c3658b3919460e2c1c68c0d06761d241fe8b1b236e382412c8c5b986e2482606c6bb0ec61b9c36686a705ea1b2c3bd8b810eba2cf460682591d7a1362606c6bf0bc6200a365c2f50dde1b2a58dc3fd04b20a5c59c86bf0716271a3b1c47505ea12241c68dc90cd31b2c37e43fda5663c7c58d40c981fa147c2ba87f909322a845e386b70cd2340449f8763127232ac19d8c5b1bf6303449783fd09e217c435f8b950e0621b461490c1027603240084c5b8d6e24dc4e98de30b8d303628f8dfb227624ba3b1c6b701fa147c2ba87f9154219a4680893f0ad60f7c6068763143a290c3a486a70dfa430c289892f03fa40746c892d48ec71adc07e851f0aea1fe45508669092e0e3c6868d210a26316c49b8fbd125e183c0d7890f0ec643b262dc6b71016316c0c58e01121d348635b8d19a5961bea606c38d0a2e3032686c6b701fa147c1ef8d0d1a260e34606c42111d2117c60689369a271adc6544d0d8a2e32a2680c6b7148232ac49c8b7f16fa144c0e8880b126e3ef44978ce58c1e37b2520c6cd0e66290437b8517143932ae24b838f0d6e32ac6fd8c5b19bf17c44974cab8d6e24b43388497071e24dc4e98fbd21da3f34672892e8cd31adc53f8cdf0d6e18dc49c8a7f0a32190c320862b07be03f428f85750ff2125c1c788bd15422f1c655893f172a3c944358b91071224bc1c5892b0da2084c1648669092132ae35b89390a32124c36686f90e6624b465589d3231243b47e68ce58716185c74788f49957146462d85f1125e023c9fd4c5b8d7643b435f89df05fd15d607e851f0d6e21a42ba8a9118da316c53f86370a320bcc49c8b891f3624fa62dc575152231b435b8c5b01fa21a42ba8a9118da205c35b8cc5127232ac4978dfb126e4444783893e998b1adc9658a429957147c35b89391e0613ac5209315127d31b617a847516720e145644575995615d46368dc88aeb32ac07e8cc509d621a428f86b719ca15d45be892b127e3f9c38188e9255515d666283fd01fa13c46558ce510d2147c35b83df127234044978dfb126e274c888893f0d9a2cec35b8dfb126e0e2c16684eb0676205c61e838f0aea4fec30b8ded1d1e0be447a936102d234322bac33b10761f344878d770ae9340607e851f07c614da672c6b719c932ae07e8cc509e20ff42758869102e147c2b586b71a0229fc31b86cb12720f8c29b892f27f6025447a8169195615f229bc8170a6e4302680c33b0d6e1aec37e86fb0d4e1aa435586d10d9a1d744958b39167a0e1468092130bf2200a680d0c31316249c13e8c37108e2be424b87ed071e26dc5f185f90cba356c76285dd011a02d40cd4cab90d21adc53f86370d9624e422b8f25125e24fc9fd8123012a23d46558929153224aa365ca7f08ea02643654cc5902e03f428f857707f2108c6624cff871a19042104cc58a3e3312672ca7f19bf0ba44954cc5902e15e40b392df00552bae04a8134957f2bac25c8abe995b21ac5c883889957099c5db47f188ea123a29bc161005503f635b80fd0a6e1fc428286cf194632ac1c692e299572734654cfe71255328e8898c6d871a2ce623a895d85ea12223f8c0fd0d6e24cc29b82f50ef6257229bc0fd0d6e14dc49982f785ea11d417b46cb967216dc24745378d6a1aec1ef84710d9e141426f84e714fe18dc091811b164e16ac1c2909081fb1ad44d186b50d76445463691ef12160f7c65180fd0d9611c46f48989097e009c315801322ae189c382886910d62a845c887f1137617c491f8c110cf2063429b82591a011fc635a86bb0fe24452636c3df194603f431386bb0026455c35a86cb0c564454382886b172231b43f8c63b0c721fc44b34c6d8d6a26b423889bb071237a44c446cb8d6a18ac35d801322ae445427d841f0a0e3f4c4d687b11376481c643886b172208cc1c4898907161b2a119c6af28360d7207ecca308e2004c35a86bb222a31b407e84fb1fa608cc873818f264a1a9c2d084e92372129207ecc6d0d7611c488a84df09c21a9c244908b01f931b635d86b519524452119c6bb0026455c35a911509f63f4c4d6818f0e0e31b49928869136a07cca0d8aa11bda08cc4c48259097217ac35f4ca38d761ad488a8ca319530eec4b34ca3860611c44b386d709be463c7e943fba20e259a1bec3fb06f9074e0e981d520ce0e149598c959e3e08c263cc4fb229914ce083853298db167c9924bf780be368259ccff101321a023c9c647139e0bea189c20f06260012268c6390b810eee59c86d709a21e4c59c84d108e20eea268c6d71fa613445ff4b3984161b5c23888e38b421aca21dc471226610ec62c431386460b2a082c31311c6041423886d716724f747094b398dae0c4c08285031e41238e109810500b211c45fb815b19c9092636b88e3049241741c285a111c6092408286d70596082c59c8c6d03c92ce636b939b0a6e2ce2636c4710dae3f4c709848f1dde0fa47f3812f1fde0c02471c10508e21b5c4718fd303ca384c0ad8533091e41741f48043025e3bba471c10508e21b5c4718385042645bc16548e38dae041447182cb0d5e082c9cd8615167343ac2df81d5058d238e0098b39020a016423886d702b60c8c18983331f5e)) (q (ReplayFast.packedGroup 6 0xe341c283fb01921aec78f911481a31aec06491150d6a02840c684d9131231444da80d10b7e1abca0d90a70312464c33a82591216254c051801681a3032435a83df0d76445405080e5137631444da84d9131203440c680fd098204ec4088b99105228143c2884f0d7e096438c86b5131226d4622809d072a124c35d911512164f6c6688fcd12a62b4c54848119fe6122209dc6bb222a1ad40728c51137626d40c6841f2012254c09d8097121609b443e8c1082771ad435d9115031a0fea072c18d0c221f642e0847501ca00c424740a181921aec88a83df014204ec3ec84f68e1318e428687088fb30264a0d87b10b7e063c78080430e131184210413b81921aec88a83851e3e03241c686bb222a1f640c7868a81431aec06491150d6a04ec1c2838d07be13644c48925137602843848f1f0fb31ad435d83fb222904ee1ef80c90d6a13644c489251376028438486bb222a034409d8c37247e096438cc09717d504ee35d86b5019213644c480a1222a034407e813b09ed19d67f9848c827721443cc884f0fce1eac21689bb124a26240408097155a242c00f828101b60f8409d89e70fb2342c33a81b08e131ad435d9115031e3c0423a8f6f121612fc00f82811822213c3d587e711c219d438440a18c4a0282384c3c9078e0dec1c7848f0b6722f478f4527940a213c60840a181921ad426c86bb222a02840c78f0108ea3dbca04890a814316cc06486b509b2262405086b50d7644541c683852566149c384895322e6242c25f923e8a4f213c2938b910086425404c8e208e131ad4492826b0d7644541c68c111216025c1fd45279376213c5c890950cf2405c29345b381921aec88a933901420e341c280432566075464a40a18d6a032435d911509b2262406889bb0b6602844a940d1896612fc4cb909d1215028635a80c9124a09ac07e84d913121aec88a84c1186e213c5029015136a2c9406880a11fe6265c2468ef11e3d028649289891216007c1358c3710a21e644238af90142028c52f8aad022e03622d9c6b5124a262435d911522e6242c25f8281186e213c5c89095050620444b344d98d6a032435d911507be0e2c26c870912be178c2d9860f0bfa185c06889b51d7e24944858719096e0f6c91f47198d6a1aec88a838b1fe6265c246842b88563c7a384c4d90d6a03241c586bb222a26b44af85e30b66183c2fe86170e12380c04b8719046200c4248495f871611d4246941b1d2525660c6892491f30264a0d929b0085136635a80c91bf626d435d91150d9624942f6838b01fa0f7c26c803f008211d42ec89970ef6025c78f890b117a12dc1c7923f1e7e211c4d68af921591dee1c584f689b303241c586bb222a13643bd85bf11cb1abca0d82308ef71aec88a838b031e237c02146cb831a185c6f644d98d76032488a86b51ebe259a064c6b7019213641c58b39126a15d623a90c489b315d417b82f50ef6032426c931712bd13662ba82f716720e346e482f50ef6032426c8cbf12bd136617a82f719461b3435d8b39071a372426c875d070a11d43658043031e3c7c34046cb88ea37fa2bac0c90d6e24d428788e51a321adc064893511ca30e449f86cb11ea24bc2ba8a7f0c6e043c49c85f111f22a44965889c91f303f413f86bf108e29441c88a5e91cb1adc064893519522076020803f08ea3cfa365c4750d6e03240c089348aeb032435b8c6d125e24d425984bf1fe6060447a44af88ea0ff607d8ac881931adc35d83df0ad6032425784b9045e272469e892f05ea3e8a117cff30d6e0e2c6f4848d05ea499c498842b0115032607e86b70d760f7c0648ff307fa24c42ba822f0716390c847848d0dda24dc215808b00ea468c36589390e92183c0d78007056a2212365c6b70bca1b2c548873324f224fa215c39d117908be2ba86b7019203f41fe8931125e239440e842b0986148c49f8a410e5e24b449c85f108ae0f841178851185215fc0b388f8845f1afc11790ec903b1adc07e80c907fa24bc472857512623fcc2b5895913161d24312881c93171adc49f892f0d761d744c589e5126e167c2fc85b91256298e3688e2293cb17ac4f28c4e93171adc49686bb04b209fc17f8d7714ca23d40598bed0c2236d485e844116a9256635b80fd01920ff449788e50aea24c4520872f125a24e44ac822f1aed25662f883e107c61afc55f8aa109e214da117c92d0d76096413f82ff14ca23d40598bed045e36d2472c5750d6e032407e83fd12621aec3158a7f0c6e1bb4087893907c60f842f888f9103a1ccc496853715421afc12c827f05fe23d45f688e518fa11046da48f98a4a00aa2bac6b7019203f41fe857514fe14647f2892a903b24e449f8b95195a2e222bac0fd01920ff435b857525961bda2bac0c901fa0ff47f98575071a344a2bac6b70aea32a2365c4eb2346022c25292a511e919a617c85be8aeb145c24443fd87fa1d8a26cc2f50cd10ff617a856b0d961dec59c8ca306f60e2c1c683850d9a30347d184d90e9246dc2ba83fd109e211c3f38a5112c617c422b83c9103a243400f8926903b1304291881d0e050ff61fe82591636316a2bac9851d2215d44c544d985ea3e8c37386cd0d4e1b2c3bd856b0d762e043ae8b3d09b23404550895912d2298c47c4d018d561a9c35d86bf0bc63b1404c8e89056604a46558d01186e3792680c9830bda) (ReplayFast.packedGroup 6 0x14742528d788c07178c36486030cba243c49780fd0d1b17bc49b465d88ea1234552941b11a5180e2f192d1164a172423a822709191726487892f0bea24e22abc5e30d72257c2e483a380ba24da053c3a30aae009405380e90921172635c85e312be243c1c586c904b2170c2f489391556317c49f85b30b4a11bc7318a8b202224a22d9c38b08e237a4749848d154a3f4c35386af0b4201cc3d88ded03a2358a050c5e3009e0f7c4df80a1136a1b0c2d989250bde17a44c489bb0716400c3a68aab138626b489485c908e237a4749848d09d61a9c2d0807309d2022c28e80252742426c1ee45c993120e2c02789bf155625e4361874d135a400c4e1895f127a26d44d1933d10d22f3c2d2846f1cc6009476a931c8b4b257c1c58de9154a1ec428d85a51bd916ce2f186c9136a0af49ca91b11eba13644dd85e713120e2c23a848d09122a947498e0d0d4e1abc0dd8043031637b49a482c912cd157652b80130a3506ee1c5841f082e06ec6f6455593164dda050c04f137e178c05093951fd23d7423f84d9880e317c3bf447f8b3e013c4df8f5d272a38bc12c805d137611fc7f493c11386254c5fb8d2289af073c546447f809e26fc7f48013069e11fc4cb846f23f23c141d5855d12cd11fe2498b6c885b265c051825f21ce2ee2214c0270b3e338c064907317162b443468f668193167c58e87350cb249a45f1843508fd0286050859f0bc638bc064840717de317c474805d005203f41c2826b07222f8c2ed8d8b077a270c4bc8407135a24f423a848b032235047e98127025a4294123895305563f1c04e91ca848f042c123807e877b00f45f481cb13f10e4651c80fd070a017447484071c5e167c341865d1ab6202c1c88d95033611d40c889af0216091c245803d00fe135c28d439199720644609803d143e155428d426b81fa0e1402e898911d2317c5f78407124a24f42cf84850276057c6ad826b0a860ccc186d1a3011601d412b8eb484d7191c04089c3135a175c8d1808b094e242c9d090e709762c7c64c870282bf202c2cf8be30322468c03a81cb0d662fa46678f2f19d904ee04787b081fb167c6d640c9924a02842cf85e3137617d44c4838b1b59029e2cf8fbf15b502862f1806d13763d6449285f512be2622027c6bb0d6a032488a84d91312013c2fb85f10bd624944dd89b5031a23a4405813b0f61013e06486b509b2262435d911501fa0284053826b0132506c1c88925009e32dc3d8805302be26ea027c6b5019226d435a80c9009e254c053890b04d613644c480a1135a12e413686bf109e281435d911507be17241c785b284d703f406486b5014226b4053890b009e254c26c8989097209b435f884715f239a47f9826b061a0ef4a0443fb8852108c1e343bd8d6a1aec88a818d052e25e447684eb091e0e341fd439181921ad426c80a7280e242a186c26b01921ad407e80a1135a029c485804f12a613644c484b904da1afc4238af91cd2265c7f9885118521e644f9884f140a1aec88a84c10a3a130c852830d136a0e444928e1b191208ea1c8c90b135a262414b8979274200541de85c8861b44542cf913f12cd09ae06486b5014e242c26c86bb222a2fac0c69408814f1ad4064804f12a61aec88a8097014e0964135895917d5029e05080fd0982032435a84d9061a4fe44cb86bb222a025c4c489ad09720f7c35f8849108e1f5457c8883215a029c04e838f152222f414c92b31aca1c6423a807f091e03d495740a781921ad426c8989014226b425c86bf108e2be452880fd09820c3402789530d76307c8ab842d014d0c3635d9115012e11bc4048fa3071a0e14697851b053a04b4014926d01d9029e35d80c90d6a02844d680fd09b2262425c86bf109e1f9c88a8097098226eca0580a70a3a147c9fc8ff310120dec6ee40a781921ad405089ad01fa13644c484b90d7e211c4288c2915f21aec88a8abf1b5e13ac2788fa3132e180c856404f81921ad426c8989014226b425c86bb222a03f41868979014e26ec0af80972326013c492415f92f226b425c890b274209fc35f88511852416c26190c0814f032435a80fd09b202841868979046a26244d684b90d76445435b898b124a09f435f884f108e21443f38af90f3230a41c8842d092611bc532890b2742007c7da80db0102029c70b83c9077a0fe428e89e502ca1e343bc40a786f60df424787d709d61e3c0af80a694cb11bc4f3c097050e34ba216c989135a12e4260899727f246ac8568659071e2f8a1c8c0c90d6a13644c480a1135a12e407e830d12f21aec88a898b124a09f435f885118521e644238af914a2130435b9157214a0e44539870312ce0c0c21689d70f16279414382091b4e4c9c47491aa93cb26b448593a1003e059491a498b8c222386142941c861b1aec88a82090d6a0a0c6b2887d061a3dac16c896690fb35bc87a430d8d6a1aec88a941b012e02044d68989071a21f41868ad3013a2ab40c691d10b7e11d40188488861b1ad44dd86bb222a506c04b833b041208d42609157061a336c6f986d911924f6a186c6b50d76445404b8081155a380c4238a511f5a29cc0a1830c90fb1ad435d9115012e242ca0d8209050635943d88af71f6e2492408ceb913691c661c68385202e010c95993968ceb1f64247413b81320fea068d2f119a1028606486b50d764454050818d01a2)))) (q (q (ReplayFast.packedGroup 6 0x37b496a4801819e013c05085e30dca16e41ad88008173178c4dc8b1b0b7202e44004b1b8bc61a9c2cf86f50dee26cc28985e703a237b44c346e5809e033c4b285e301422c6c23a804f019e1b9437881a516aa143c4d585e30a0a26842d0859f13662cf46f689870bce26e45218b7f1382148c99e88690ff23ef44ca90bd013a46646a54b3d8b421abc23a85af059201cc2464b1b8142178c58d86d10df63f9c1c685b90d5a122258dc04f019e25920d2c04f019e028417a82f72561033e05085e3019e0bd417b803919461b3440140cf8002033c8d880a10bc62c6c0678b3d24e211d40d28a7f0dda40620d2c6d116aa2e0424481a50b812e0635786d1071a16bc7f386fb0a2646848d382c296ab16e43598385042523ae49488eb12612cf60508001163f1b447a44b1b81421b34581c72d1e920002509c34b000a45fc39345db9d3615f2067c0a10bc6033c05085e327e61d042ed8025048a4b4436482ab08ea167c3618b03070a042c7ff80008c07180c48a45db8142178c9f987411f22002c364903904b202942ed87810f8214a402f921110d62e445668bd5142624523c0c7410716091407484f68bb702842f193f30e821e042ed800b12da24542688a138bea25aa3c0c00b0bc63e4448889470bea13444a245db81421d042f19039014a0c1c364825900be348a268ca1304890d6e3688964817b26ac28e85230f022e1c4d040a18142178c05e910109a2238405080bd220213442f1804f1246176c4c385f50bde26e44d9847511d2167c99980430132082432e8385151a02d465593f71ab6016c5f19035199e1a6c100835b1ed52a36474859f2666010c04c82090b6e20fc24547cd875622f22edc0bd01421f3488044d1814202f488085e309a221544af85da90ab025c14e818d17d5176e02780bd130e028488084d1012e178c49185f50bde26e44d988e90b3e4ccc23a9031151a16e41c292b320362a8c3ac86b30bb61c4442a4aa3a70a4b546308464951b13442f1804f017a261c49185f51372028488085ef1366167c9998097151a11d481888e912a216dc84e82bf12ca082c8ff93270cce09648ab840d046e2f443834a8d930e248c2f789b30bea26e44749101012e116a268c04f017a028488085e309a2248c3e689870bea17bc4dc89b311d2167c9998043013229ac5928beb070a47d41594a6ba20223a42cf93330086026423a848b0cba0e1495985b708ea23a42cf9333008602647568511024e0acc03f85db1622304c79484652096356c0fb869e8f9b178c4af44d1814202f488085e312be028405e9101031a1344628838d070a02f4050804f220250444b244d1809e02f44c380a1220206342f189b30bce26e41a184d08dbf0e5455144d18746116e883896487470264a0d89f886870e3426840bd87464e5405e8f59053e2a748a99116817b02841d18f5d0bc607b405e43098c8e273c89c4221a0fa088449f84ef002624ca0f6d3950d7223d44968407126a05a433881a30d9246c462f825912524ee4052907d126207b45e78ba9013a287c28e8aff10da21bc614876b06860b4c36f81691a9a15e41fc842309761d8422d41ed8f9a21a41a28309153601243d981ec817b0e8c9ca80a10d7223d47ae892d0bc6013c535834f014a1b248d8825912524ee455f893108de02f49e984a5013a2a3411c40bd88de24e49ca85e31bd202f465c8027125e179c49b859f23f22b4462b819519152b46252903b1cf12afe02789fb151b2f3c4348bf70e0929ae9ca86b911ea24b42f1893514d624fc009893309de2a3449884b115152a3635c85e314d624fc49c93950d922a34497838b1c82278c0dd855c951b11bc35c85e30bce24dc2cf91f91e0a24ac1d58cf295174e5447a8169126235e496c85791252205c80687f9125e3f4424b9287126d29ae37f93a294af24d44988d79172e1fe4434800f16e527969ca82a51a6e009c68b8f5924c24dda4acc97d0bea264a483ca3327ca243c49a893111ea24a47bf8d791775220e32a85f5263e25f232ac9071326267c97b894e8c0725ac2fa89748bb7167c2dc83851b2a155e7948d2503350e8e05086b90bc6155c20385db12be243c49c85e90745176e2ab84070bc61b2405086b90c064b442e4838d070a167c51e8a6b282200022abc5e30d921b0c05086b90aae176c96885c915ca0a8414d875b00261f044418959263e19544be4959802617d448a88f31236244427792d90caa2462441c013120e267c4ba894f25164b644c986558caa00023e0c981123a17d44d445db8142155c35c85db00da1f044c0891d0bde269a3e0c0a10d72155c30183850bb60e343e08719a83616bc38c47c18bc61b0c3a78c5f15ca1b2415092b300da029412c88d7013211d42458507024e01fc04e878f10d21f049018a7313391f062f186c904b22b94150878f10d2220c3e087990efe25648a58aff122925662f788d392fe27dc4b548838bc62b94364825904763ddc9b4478f8f2a2f3c11d877f91ee25144a18db712211c6688380008bb7178c62f80a50d861d3c3018385071a1b244878935125e24b42f789370b3e12141c88be30bb6362c1de804308ea09642458507024e24cc4fb824712511216361874f125a24bc49a890f18be02941c2838d0d92096409d848502be191c040808b234623d40b484bb003e036c3c88a510e06) (q (ReplayFast.packedGroup 6 0x26cc05089230566007c11986af283608b416681ad0f4e1e9442d8a270dc2188c2e3423388de013c2004219823611bc1dc803507be08641198f01091a506c3ec8621273508ce02780b90222146c093813313fa259210cc18d009e046c237848d283616fc01882191a06259210cd41b043a232208dc04f071a121c08d845a8303013c4df8111134200d44d980a1072a12d474b8e17112626e43f191570e76289c5c691dc8273194c926411b89020e1495985af0d650446027803513660f7c009847103e627040889115023613ec2838fd30a0626ac0c0813909d208643d880310466367460189ea8433063c050804f1bda17047628987070a46e490790bd132906060098653138104e6088911502363f4c02784fb0a06141c01a81f31366257c1ef80a10a3a013c00989c10e0621a45e385c5071e22f44358b91222a063c4d589bf130e483c6648995137244cc3d881f123ea1d6496a411b8222445402783df12ca11c41dd84de82230f7c02789650a0a11c475587b514fe273201ac04f07be00d41f78181222a44042cf85f90222268423885052116384c27384df164e44245fa811a8223013c0c0803507de17e44dc85ff124617f44c3859f12764454050811108ea142c83b87db13561f2437d8a41059a25dc72981e9027220ec42088430f722d8c3b58909068e057410c848f070a424403c84ca8f9311d43e447db8fb63fda285c111009e060401a83ef0bf226e42ff8923222a02841ef89c117ee142c44e897703d227644ca8bd3231611243158cff10be1bea4ecc4751cb612543e680748a17013c01a83ef030217e44e08475022226e42ff89230bfa261c88a83df135602f45c4886b1722142c68f47db8fb616c4247413983d24cac761411188ea060402783ef006a17f42fc89b909d644542878139130e26ac22b811113b2270209cc04f1356261c1ef88bd0f9a0e3c4ca89c9057e2efa088c04f13560f7c5fb80bd20421c0c43387d5098e04e40888a5e93b333cc4b248d59e92259242fcfe712c91a0e1049142819f0c1c06745dd8412503a214c47515910fbe23a804f030200d42fe89870bfe248c1f78909003e29bc63d8a9712a2265413480a31c2a34bc245848d0566106c1c285b523e90fbe0278181006a025c23a8f6f091a106c2da845a878b11d41e241818bf600d601a81810b3e11d41c8c3cd00010b5635992b3043a27620e6ce47014f11bc54b4035839a06042cf80350242029c43f83910d7211fc02e82d4872301740c0859f072246c423a93fd135d0e460c081cd006a048453c892d014e24c443f834f014a167c49493b9157e23d49ca82d58722150a053c18107be029a01ac18107be00d4053ca7b000100d60e68035061a004c2b58181014e0e4416a8fea861b218c4d142d580ba15ac9ca8ce3032e032421480a50d720d52053c1cd0b3e06041ef8c2d014e01742a18d9510be503c46a92e90d063382053c1cd0b3e17749dd80350ad606041ef80a708fe1ae4499801308e237e40568fd3225e4e6a053c59f014d00d62b581cd0b3e06041ef82d50ff20fbc1868035014e00d41f783918b3e01746d683850662066c23a89ae8663016c02b93f6806b0f7c0c081cd05aa1fe41f7830d098215ac2cf846f092a1f3403a915d007a4ce401a430d898215ac2cf805d00520e44361846f0d921f348fc8a7b0e6a1d3c78289af05560cc45ee8a1f0aca015c0a7819b061a03b21c8c05d098215ac2cf8dad093226244cb93f9095a125c1c78d9304d60e4224cc05d005215ac35c84ef17de24bc4968d79126212b424b8499071e02746c986470cb20294381886d185215e40ae816911ea121407643ef83020fbc0004a8b83da13621f7c1cd03024e5416a87f90b3e0f7c53d885f08fe1ae449888f51cd224a41f78bf490bf4e542b5859f00ba338c064842908ea029435c8bf506a90b562cf818105aa217c54584751c4616f40da8d309517167c6d688eb88ea388a42fc00103010b560c082d500010f8640f892485ab07340c0859f185a191c43484c10ad60f7c53d88eb05aa338c7918475014a2fd44cc42d5a72a217c40b847f0d7213bc47a8d791a7224c437084b102ca0f8454582d491d7167c4758a7b014f150c1c580a71a6d29ee2cf846f0f9a4672475c59f185a01746ad85430f9a0ccc82e48df8a46200638180a48f5b1b0c76686c90e8a0aaa377c6fb03ae144a1ebc3d713251b9622b906916dd040e02d810289bb2d8c3d68f6486ef11bc23888fb12de2edc4b6435591d624b20e6c475039a06047118000839b167c2dc88df14fd060623a8181222a167c0e685b9154a29fa0e6c475009e388c4b241a588ea42420c0c59f009e0ddca0740cf84c6013c4ca8f09135502e617a82f71945028605080b90dca1bbc53f8519009e033c0c08965100242d407d82128303013c067847513820d544b2804f019e028405c86370dca1d740d2893b12ee0604484827113822fdc3718a7f0a3207345fa8951081a348a1aac04f014202e431b84750dca1b8c37780cf137229fc28c81a512760f7c3a580bd171221a45e789651002137416382c912a20c0c1aa925104262bac45e8909074e4342400c47502462ddc02846e58172028453f8519009e033c7f28964839b1ab42d085ab201d02e606780a10bc6013c37280b910021a9c53d86f51e76145c28981d1039a) (ReplayFast.packedGroup 6 0x2849ca84ff01de0a5415383e1018a029424186b912f24dac4da4483814a09644548219a77207be9558d22830b1ae469c41318eca0292077c031006a04449ca8d370d8e00a40f7867d0262120c37980ef025a052c2c8818482631b2430684ff272a04c41a780a50eca08645fa80008cfb03ec045867c8c4f4f344da4623925a462c49845ad80be4e34571883a83df00c401a81110b5a19f401a8031022207bc2d6c6c70ea211d4098c5ad0262121c3118041083e189627f808b0b4221ca311c0910a3516b636486f3091a04b484590e889ff0a841e2449d896247021a3cbe7202904460188741006a028405c8a03022202941a384ff1ae6188c12d874500be4824434886b179e2f1c5c8849d0c561bb4a009103228a17f43138b6f271a245c76a91b1128912760188111014a188c12d8741068e00d450184ff1ae648244358b9110d22f1c3a280b90df613ac31286c9093a06bc12287810049127601880a5006a35cc904886d185221ac5c888670faa21a45e38bcf00be02841ef9103228a17f4313849d12fe260c5bc84c71daa0e3c07a8945117a000408582c8893b115c5eb9021132212742d64627a78e261425d90dc8c4b00c402f80350142184c30a85fd0c4a24844c98985119626c2312c0350062017c0508b928c4700c431185171fce0002311c0011fce0cfe1c6833e8bfb47344c7456d8d5a2b6a27fc50f0e864fcc51f900524510d1e05c80310e8200d41a383e30936038c0188741006a0f7c05c83470936002c8b683e308de3b3408880a51406028427f8e41091a2a9402f851314fe022c2d088bd074e1acc2df838f25d207442b68a1f013a292c90f83031f0621a44358bcf178e2e445c18f0c8adb3bbc2b244ff806200d405c834709360f8c1c2926d1d0513462b28eda89370f8c2378ea70f5a39bc7418ef916690f8e76687410dd209142688024868f3b343a083471a6e1ba424d43479de63b3401480e50d8e1d0c392905481cb03941c2911c828300040184111960600c2072cc81223900c60278031222a039408889ab0e622352088c04f006a26cc018911501ca04447ba89b90c92028427f8bc7107605044c3862516dd09be399856c82835004088c4ff178e20ec415876b191a20a4614878510461f54072804f006224ec88a8111134200d44d980a109d614642878a7f135629044bb85fd137219241a38987035e248c72981e90cfe09bc52f852514ea05042634347809e3f441f1899484df143c4d58167059e34ec1a3898704de06bc49145fd809e00c488a80e50e5e23521f1c46f07c6013c4bb80a10c92115c82d89090b5a15ec28e8db5094a25444e28c708b5b059c0b0888689ff013c4b280e5009e00c488a803501423d2439784fe84b71bdc12d86f88adb290453f85191645039602789c10062445408889a1006a26cc05083df01ca261c329924d132a11bc2b685fd140a21ac38185ad017917f60278035136616f605085c68b5b396c0978f3f05ce25922b6c04f138200c488a8111134200d44d980a10ada143c93c89aa8adb013c0728987138200c488a8111134200d44d980a10df618ac53f863705f626e492689950ab626ac72d80fb011d156ea01933c81cb013c4e08031222a00d44d980a107be11d486280e4835f185c0d7450b8c2e390c0d7c9e314fe06ba265c45724e9116e13293a48803193c8c54279a73a1c0a0c0c55b1921039605e8ffc8063013c01a89b3006203944a89401130e11d47b789090302248c5a48995119e32e20c0c475009e00c40c68181091e0e3422d41818062233a072c475009e00d408880b90062060413c80e522e624244df8d71135626844d9838b071a261c52a90f512ee05a45d1899508de10aca0d848a84f311d4265847500620396072848e830300c401a83df0302063423a84cb04f21002265c5af18ed10066f4848f0cea506c31085b884f3060423a85ad18ed0606018940122e602e4027898704f206048e8898b059a10ac02789b9137e18b4200442b88de31da200c04f1372261c48489bf0222268401a89b3132a23c45cc84c324de208a0c0c04f130e09e4018803507be248c0c085bd0c421f642484181809e261c8b9890904f202e41bd838d21ea25dc63b846f0302265213cc04f22e6242401880b90d5a506c853848f232632e4141837b124626540c089768467082441f82788433168405583348237016c32f92b481cb11d408d403188ea00c4072811ba83631da072c11b09ed00c608d804f006a26cc4a880e5130e0864018818f1e02176423a848d009e265405083df012e3c7c48488b3117a028c1c78eba8063013c10c892301420f7c01880970132506c48485bf04d21ec427f882b191a08ec051842b132900c611985bf006208c4358848c84671ab424642198c2e1b2c0c685bd00622392072c04f12a2046c05c8111006a26cc10c83950466248c42a818d121233443fd8a0501ca100413cc51b083e11d413c85be880304cc7f88aa487df010485940e5809e0f7c0728b99137108ce5a4856d121108660278951132a086411980350236013c84e8909124626cc1ddc01f04d202840d687a5144e189c2e34233809e336c4b24219809e046c4ca909d121213ac05c89bf006a26cc4bb82190a1a107c4d58233031a170430889b9199220f482d4233809e2544484897704ca265405c89bf006a))) (q (q (ReplayFast.packedGroup 6 0x250c30680a50d92197416a838d0b5e1abca0d8881220e0b3483687d28aab11d40688071006a03bc0a18027006204444a986b912524ddc4888945129a23dc1ef894f07f202942aa8947096a437c6268b571296147495089488aab034401a8071129a253c01880ef11ee04444a98143128a1ae4494802726ee24441fc80a50c9e028427ac80708b2434c5c78eed1285116641d8837178e112e52893a687f3004c1a78949129613bc8d48a4f1285061602f86b907c224bc498893718aa0e542258e7116a101c60a180ef022200c401a80a1079201c4144828f05260f841fc85a1030a0d3c2038c5508964f6c8338e6b1e9e13ec299444b8d7224bc49889371d2e24b20c2c1210846004c26d805f18aa16b40c2890b136a26244cb93f91ea9108e09080a508461ae448589b51312265c89490e71ea90fe623a83f9135d01c601891b100e1108e4978d791f1d01c601a803101de11d436483f9021626bc737888520c601c47e443f98b420e1463b8b5e879311d407291b1076e16841c28c771d4d0ede08591991109050e06880ef022200c401a814312a640340128dcd1a6e0e2c309828f07ba0504224846f1c8213ac2c68c35135a4e842c885a50a3a112c8949020828700c40688111006a050a0f6cc0b0b8d050e35c8dcd1a6e0ddc1c58613125246c480883dd028211bc7208aa50b1a105c2c885b30a3505061c583d907ba10d41db8e631d2503460778111006200d411a8141028607b41f0861501a211d469b838b1d263d746f4805f154a12343578dd109d606ec0218e0d1cf215740c5834f1c9e4f4c6f680a5061a287c3159349060e326c34b85310592219c89b885b268d0346088814303da3154077803501a21ae449b88f5125e0f24498839519a21fec50290fa879307b406886b9125e03bc47a8031022205041f086150286315411a803501423a9c3648f5d1d060e4412c809d1ee2017c69c8cb909d60f241c78c590a3a4f4c09084bb0dc90f2635c805f126e2d44503834f22790346018811103da05041f0814318aa08d407780350142242c4da893d04be03447538f5d1d0602741e48c59071e2b9c503844306061cac9e043c98062034411a803503da03bc7538e8307223dc465c84eb022205041f086150286017c7ae89b501424f4c412934c87233be474140d18222262401a89b501de242c0a189970e4203420f6c141046a03bc0888031006a0ddc01381ed25e50dde309895e83db00c40a1811103da050411a80ef006a009c9bb88f3123e477c48a891712420ddc48c8e8d0dbe205c18380a500260d3c48d8bb512390dde0a08143006a08d401880ef004e4ddc490891703da24548ef891f11e602842378377123a0d3c05283071f064d94434838f179e129c04e8ba886ef0f7c22b81690976375482d84cb0afa13ac5b3891a81ab32e4720808101aa3a0a0f6c03105363bb40a18141046a03bc08880351a6e009c9bb8925123a07b423786c920c60e420f6c921122e247c4798919072a33447a587fa8287050408880310286338c60283e08287050411a80ef022200c401a8143080e18340f6812109b2088635c892d11ea24c46bc822083db1834203895f004e15544798925123e245448c891d122e41f40b484b1014a5064009891a828700c40a0823501de044401a84070c1a136c26c86c9014a050c0f683e082870964237823526960b54479891f122a24743578881060e05a48f44141846a03bc0888031006a068c0a0814307921ae417e91df125a101c306897112be0ddc77f86c90cba0b542d786af2836220460b8cb887cb2f0c49b43c992f20bf63a78cc0828700c40a08111006a02840a18c55137625d4776829b13523e5c04892c90149050e050803100be0bf42e3882b191a050407781a3004a044401a8143121625e4134823b013a028c4cb8a1f0a3a43fc1a78a4f0b223a0c7534143814200c402f82fd0b8e2f1c41d814101de068c01280350d72031c47d88f51dda16446a940c78c5a028402f85c71056323413482370476050c5e3883b0cee0fe421189d70fde1dd421183f90142171c4158c8d04d208ec051809d0f5e20a461481a3077606b406680c708b215ac1e485910a3a287c4be43c989ea15e217ec03100be050407781a3004a044401a80a1136a25cc4d889050d7218b449b8eed0b22269c4c18457003e12ec5b7883b0fca1fe41e483fb06fa1f5c3ef82fd1c1639a41f2414181de068c0128111006200d4050814100be1ba44da89b1120a18b45c788371082294461486f316160292379c9b100260d3c4ce8591134e4f844c146e9814200d408881410062017c07782351656068c01285c7105220ac3c28c8d04763bec000809d014a0d3c2c88f5b18aa472410590bd11911646309895f0489050601880ef046a068c19d84830c1a050423786c90cba0b541c68718828300c401a80ef046a068c19d84830c1a257c2038b2b028216842c880a5060e3bec6918bcf275a21a456792ad1321164619d81a3000248342c8865f152a4cda2c8c735142e432c21b9052828300c4077823503460cec24181410416503a241c2ab186103be0888031006a02849ca84ff07c203bc153848309b6002c2c886b9125a07a4358c93716764c2a2c8c031014200d4088848309b6002c27f939501de0a5415383e112f226d44a9805f1eb5120e01a80310222) (ReplayFast.packedGroup 6 0x49be803101421b54052823b0f7e28148ac8b47168107be1f09381003e315401886a90d4e02842fd8e2f147247e41558f0514f21ce41c78121014a12ec22b83c70fc6294400086d7061a017c46f401581de01c401880150da21b3417a82f7167232e440185fb032900560188015018f49f40524015823a03bc069807100621aac35486a707be005447b8953128a244400f80c71dda07bc17e894c83df250c4a780a1100e116440740c7929e23dc37f80310d5202844a584570976120c4a6864f1d6e0e3c2538c590a3a05645638f7109d632e200ac6ff023a03bc06980710062031c0f78483123a248448b88f30dfe1aac35486a7123e005414d86c908a6122428084eb1fa6452c5634015923e245c490891d08ae23cc49286ab0d521d6c48a86c31baa114c83d801483df034c08e80c71242245c37f80ef00e200c43548dff1dda3cfc8ef81ef122a0104183853508a208ac48f86c1182a09ac52d40c7823a03bc0698071018e4f1c16b8eed23be23ec22893a51209114601886a91bfe3cfc0c780410dfe0f7c3e6941108a10b5e37f82d7120a120e7178ec914710b5e9e386ff0062028432785c7140a21ac40080010dae448a063c6ff01de034c03880310d561aa435380c703de0b5c3ad8a390d86114c5528489091a089c2df841f0a361b5c267810888a7081c2da8e8307223dc465c883f22b90b5e06980310d561aa435383df05ae0bf63e685fb1e1d0b5e06980310d5237fc79f80410a6a063c03880ef0dfe031c0f782690d4e028411586c104d633b4741851d0b7e436c9aa912500be18ac560426b8dfe027439b851d257108ae3548dff1e7e1aac3538a3d2736065477341ef8d561aa43538e2f0d8e34bc3ad80991e7e14040cacf7b1d05031e13486ff01de009c06980310d520284776829b1c5e1b246978081032a007c0f780c7135a067c4da940b09763adc55b8f1483df007c01886a91a5e0204717826901a602844d484bb1e2a0274676851d21b5031e01880a100021b5c06389a724e626720e7c7e10f050656077802701a626244c280c71b350476018811d0d4e1aac994411d9d9a03bc01380d300e200c435486a70c2a3d7408e834f1c4e459c7b686d926723cfc0c5939b039e070c1c2815f1d060e4444b90cd058d057e8fc81951b020014096cc13143d04760698ecd00623d7430a86c305aa03bc9c08c550d4e028409093a30976115c00986d50e220c3402f8c59071e428c40c911b099625e2077d39500e2030c069800b144600c405080ef22da3e9415382d50242029471780010dae0c34291927321fd03be03880c30052034c51180311c9a00c408e813101de1b5488d411d80621aa41ef87cd147204743ad40ef95121b544b340d380e200c4050874101a64e2401480c307c2183426d8c07014a03bc4a98979127a04b461389b4825b1d043068c07080e4e2435486a717e62c4413591ed197203b4096938281df034c038938901861834364825909b602940188c07080e00a435486a707be1ae449493b903de1f3407e8bf3162212148f682d71dd24e0a069c74100e20bf406990270c362a2a069c07105fa477c01886a7080e183426d8eb5014a120c46b865d01324324741809d01a6244448e891522961e3c4348afe81a7477c07780d3128a234c4c040ef91f6240c47b89f71201034e8ef80a1003e034c557894a81a7007c8ef80a11502477c557877e80e300c435591b10052034407780d300e237dc3068ae50d920f8409082d52702007c25d822b06f6057c741809d08a63ed44f7445389b6029405087970f221f9c5288e17071e316428e8703089744a435c913882bf1834364822b070a0e3457291b10d561aa43538cab162202ec1998e851e0a33b42eb815500fe04ec0af422b8c1a2b948d880fd2239034e3928d7d052a38fa038c0ef01a246c401880a101a64e7c14780a51c5e1b24115807107c20b549c08ea706f6081c186844b08ae3152225c4bb1b8e1f8c3f38a5110321e847d9407180620a3c36486a90d4e0f7c0388d2f013202ec0c1887d071a122420f85bf0452466445e83a720ae001465381d9244508ae14786c91c5e4e7c05291b10d521a9c4c08121135224746e08f7900e234bc04c88690176060c43e870500820e341818489194e107c10185bf0452488a069c0ef01a208ac275844b01a626b44c0812112e226a41448ae51c5e3de44d3883b23d5034e01880d101de08ac275844b0d52028402f845318aa4f1c4ba898505122ae40388d2f02d2007c25d8e2f0eb6027404080d313621c443cb8abb18b1114e06880ef045613ac225845305aa4e046e289ee88a700c406880ef157249f43ad444ba3620f8449288f3122e247449089150512416c71788191e96247a16ad161131108ae018927d01a203bc07d8e410eb628e464040ef80621aa42038a231ce228b40778cb91c8203ec6a4838d0a6a16542a380011e3e0014190808f02871aac5368e7908a60ec2077c03101a203bc203834f14461aac3548f010a22160c27d850d143e1b640888e79091a0e148cc41118512063c7af822a81df101c5118a3915724152068ce4d006101c63548ced14562a0c253815b175d00d63cb8791140a112a018c0ef0286009c0688111006200d403888f712a6253435c892926ee11d42aa8407180a252c8ef894302d2136c35c8929180a)) (q (ReplayFast.packedGroup 6 0x23a42fc8a6b07463882042c04f002a26e401880a112ca1b5436b89c1134202144ca80e7130e033c2fc81391365033e0278015132a039c4c380310dae268436a89c10a621b4488a86ab0d521a9c1ef9333019e3c047b78675121235b41c683851892010c7af8e8912a2026490a82591246007c028807f026a02740ae8e5e819f0cec00a804f01ce00c436b89a10daa27043689115137e1aa43ac8d7101de215449180cf13ce2542077c0151392013c4d580310d4e4ccc4c3899506761aa4484816920fa19745d18951071a26cc4c58a8d1545039e0688030810b00c40688015009e00c436a89c10dae268407386d1137e35c435c9115010a005402780310daa270436b89a11356148c36889bf1ae244544a88c1f10d221b45e78c2901de21547a9892281df26ac4848a55174102160278015130e26ac291898b14ca248c4848a5504f605a400f8579102e205440987950faa294406d84c715ae044c3c5808481cf005401886d1222a1aa43538dff0f623cfc020818f220e37642df40d38d4e195c45f40d18c1e127a00ac031002a031e35486a70c263a4a061cb4515e501c631686e4802b00c406380150bf601c457280c2802b01c40618ae50c1a034c03880c305121bfc00a80310d561aa435380d10dae04246a184cf2652422c9d58b271996415c6ac8f1e81a3017c37f801501a6034406180a109fe4f6c6b9880110d221b45e38c290bfa4f8c27780e71322260c6d284ad1e69039e4348bc70b79034e01886a9018637fc03880d10dfe1aac2e68f3f0082044436c40c3806239340618071002a00c435586a701420f7c9c082d501a617ec9fa83e11b5a0dec07386471b260e3c897805927ae047435c8931096a385c3f18af9092e341c294830d01de048208ec6ff006202841ef8997096a385c3f18af9092e46f487380ef8dae13ec89840e780621aac35385fb27ea0f849c080a101ce24f40778e71080e25e44dd92ed10d61c0c00086d7008d03be37f90e704ea007c3818cbd10d1039e1bd80310d561a9c2fd93f507c24e0405086b9126212d4077812116e621a43f287f91b8e115c62a849901cd03be9c086ab0d4e17ec9fa83e1003e39c4203892d183a24e4432886b0d2e039e00086d70619034e22582d501864e0437f801501420f7c0698997136a189c7aa830d0a3a439c73584fb1c1a1382069c44b05aa030c9c08015006202841ef86b9126224dc907924d1eaa0484186851d080e1b5c40e8c78818701c47c880d10bf618348d882d5052a0054050805f01220614313830c80e3034407380d3006201c435586a91c96030a073c0d300621aac07380ef00e301c49be40ef8312030a073c6a90e82143c3a188dd09121b1c07390b91ccd034e0188d0901a20054077811d01a6263c4a380711dda07ba08ec0d3002a03bc4c7897d128e23fc01886ab0d4e21a43d480d100e24ca42038eed1232264c7b2896c81df00c472682190262047400a807101de3bb4115886903df07bc4cc422b81462f3c3fc89fb12d6451c4b740ef823a034c07742199a1200c2077c0ef135907be203805e8263047406980310d561a9c48180d100e23bb499488fb23be34245898900823b034c00a8031128a252c72688f700621aac353937d2652101c7768911129e250c976886b00be266436b8f3081a700c405080d3023a2514068895326fa04c44a7806d220a2532098c6a70d564ca42278910823b034c294856b002a047447e84b1172e1fe443481310e824f12098c11d01a615ac0778988823b034c294856b0dfe005405084ad01a201c4077890b20e62e5c14d87f910d21c0c4778e2b00bd034e00a8031128e034c03886d112b5034e00a803101a639344cb40d3802a25f44a388ff0ad600c435586a90d4e1b6c069896d265230841838919023a264403689930ed23fea08ec96d060e1bfc9568d2281df0054069803100e2047446d86ab0d4e14a4994813123be01b40778eff18461ffa098c0310d561a9c994813111e6113c9e34131a0fa25d42278914823b1bfc35586a7120626044c789712652028c25a8c21060e2ea462486df179e4394434806d0f11034e018801500e2301406989031302263c05184b5001e3294684899a81a700c435386ab2652005406988ff12fa264c48c84bb08ae047440b87a11a12263208ec01f04d202845e787e51d9e371c1fd837d13ae1f5a069c29b0a52034c43487f91c5e03be24e91c1095a23f2069c7e916e501c6069938100e217ec16a86ff002a03bc49e8997096a10b42038e2f14f211fc15540ef81a64e0403885fb05aa005435c8931096a03bc0908a570442338c48340ef8dfe101c53c93b9157e24b2069c0710bf61bfc00a80310d4e0f7c9ca8c070d9209646d6838501de1ae449893b9125a348c11b8647179e364c4349035225e2c0444693d70242034c18640ef80e217ec01886a7272a00546d68385180e1b2412c86ff07be4f044cb89791a4608dc3238bcf1b2621a481a912f16023f5c9eb89ad01a71b5c863407185aa1bfc00a8071080e183409080d3180e1b2412c80ef0d724f0496789b481df1bfc10c40d3880e0054050842280e30054018807100024e5437f86d715be2eb435c80cb27720d32038c6ff002a0f8409880711cea2eb2038c3e50d722c544da401580e2034c077811d002a03441f082d51efe07bc7538e83013a) (ReplayFast.packedGroup 6 0x10fc27485a1020d079628e80310db6004c3ad80bf01821a247c881e50492356c23886d717ea0ae419a41e588e2092436b806f1ad613a421f8b18817f11c436b80c117ea00c436d80130eb609240fd81e50d821a449008601091a0cd41e780be83cb03040f282b985120bf20f2c0c11f2200c436d80130eb607ec23886d717ea1b5c28e82b903ca2ffc17e42b9841e01bc08385a3110907ee23886d717ea083c124851d0c360a4c91e900d170a009c0fd806f04a20ae463341fb88e213a40f2843303f5030623882490dae0bf427f820b079a03042d0941b21010c3618192bc85fb1ae404d42f78daa32ba110c6db04420482132c9a704ca264216bc91d04ca2462137c0151e7100c601886c284cb14a428f80a50026006a018c03104ca18341eb862d014a2d2c6b9847107ae029429485e311ce1b6c056861512fa086448c86b9108235e45b184ff11fd099601888e70002004c00d851f0a3a099436a89910e4e1c8c19486471426197c1eb826f0c2625f2137c5e31856185448c403191ce0004306898f0bc61b6c4d485fb134e00c4056861513023a5c48e4031931e26a42fd89a70bc6147436a87230c8e18b4135861f130200c41f3426b934e26a448e88212241099636a8aca84b7082c30c8471196213cc246422b93ae1e7a10cd38d16de245a102c38b218607be3568156839f395c52141518d76054445841c18d5a122a0cacfe71531054635d88b3012e272c27b4149829205440784163839e0e5a0a9c739069e27b48b281c1116e3e7a09ace41032a32e208ec46f1c822a9428d401b823a006c4b7875113361d3c3a28739015a268c09a85fb27c6267430a891b0bc625fc052845902a504d608e801b12de1d14364829b061901869cd85b907ba2cc4322401b803625fc09a83771265006e09a8933077213fc0138163003604d449984ff1202246c08e8061014a1cd44cf834f1336062623a84dc82c70184052834f133604d449984ff120212ec1dc8027023a1cd44cf84570676167c2fd8ee31236007c13d92ed0d261e5c38b870f1f6a073404e8a8320a1051e01991b100521c9209cd011028104d608e8061014a1cb460c4061826a01844d184ff10c504d609a891b00c2268c08e890104f604e43a6899f03d206244ce85e90c9e07bc3828703040a1eac3d487cf1076058c9d8867f0c661d840a34205920204d448d811d004a04e40c481f312fe1d347b2899e83e7184c1c5814107ba163472041ef823a04d448d81390e9a267c0c4899d0c9e17a45e54189827238bc09a891b023a1d344cf81e900c2268c19d81891c1e0aac42e897f0bea267c02f8c01190d0626717806113460a24431413980c2268c37f833b023a1d6c09c806d10c506162cf805d08ea26bc36c806d101606440e881cb030a0c8c77b41858b3e18342728cab199d04e603089011346218c4ce833b023a018437f875b0c1a268c57289491c1e2f344c6846f026a246c13d91e6826b46c409a9395004e01844d186b912663d649bb413586ee24cc60c8061a2ea1aec0308933026a3b3448d83e308f600043688139133a4d644a48bf50307168455441398b3e04d4766847b0d66000464e88ad042504d63a0805f026a26744c68139272a17ec2cf811d0e86266c3a0833b120241f41028948827304d44ce86ff023a1d0c6b9899b0e821aec030891b0e0621ac5c88ec312fe091450c8024826b04743a1898d1266266c3a086bb00c2193c09a891b03d24d642f485cb129225fc0198a10826b04d48d88948826b04743a1898d133641f49ca8900823b04e409a80a5023a25bc51c899d0306061422d8900830b061451c899c830b373476f811d026a02940c18235030a255c4d141858b8625bc48d82350d7601843a09359000200e42c541838002060c58f89a28307252455c886282bb099429d8ffa826b28e426d899d00be267c1a7899b023a25bc6e6897f0bce30ac77e891a823b04d408e8a4f1265054e4cd899f00be17d43168b6e823b306409a86bb023904d609a81399982267a09acab51afa04d46e68d7d1266345c48d890104ea28e44ce8e71129225fc5a4887b131904d609a8def129104d668b8671133624cc48d890104ea28e44ce85e91b9a4f8c4bf86c31c623a0c22b84bb06f64bd2098c5fb14f1047697589a0822727447de40ef80b6015c1a540ed8d9a1ccc12d40e782ea302407640d38d9a09ba068c59f19f6034a050c38d153d02163ea87f6809f28744ee4015810a0054018804f02a5021600a8031009e26e40688031010a013c00a835a810b013c00a8987014202144bb89b900621aa435383df222a03bc4d980891246039c01f8639071a3b1484e870903e624241dd8951050633e456e83b701761b6445e83a703061cf485b800481cf005488a804f010a25dc01886ab01ce013c00a808512ee445401886ab202e43cc48489b901de022449189b3130e0eec4a840ef802a445402789bf00621aac35388e90bf2357c80b933321e6010c04c8e211ed629aa050c04f002a02844b240e78506359443e40d38c6e1d2447485f9143a1ef41d240a1802a013c4ca808512ee26e401886a90d4e1b4436a86d7222a27044d091ff15ba0b6466d890912a2028c050860f07162b6c06987b11166026457d848f019f0c0c09382c68143013c00a892312a2242488a89bf00621aac4c38b491366))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c85290fe828701e435586a7005a2624a05800f135a26ec0198f5d124a17d423789c30bf647e47828c07071e242c00084bb0c32017c85290a3248901e601680331eba11bc03c86c90d86301c14d835906a2050c359800100c2084c1c28ea682871abc2d090bd12ce46e41624079805a01e42d090bd23463f2203cc96708de1acc2fd800f135a26ec016898900663d7449285f5079a084c1c28ea7054e43fc04890a4806726ec0168989001e270c4bc8033135a1d6c3618a390bc618544da819f124a11647614033801e00cc2fd8615273200cc30a85fb005a288c1e486a70d5601e47d88e3080f311bc6ff82891e7e0edc1c28500806726ec0168a2300661b0c364802700f2160c2a3854b197203ec81f800500ea3c7c7a8808f07624f54a0784cd02860aac0c5815f038501e64dd802d144600cc3648a1f00f20a4c14493fd233101e650f809d137600b451180330d9209644bc800f1386254c9e082651bce468c03c8cb91176321c4348bcf26be24f41ae8a3c84cb003c4e1819f185e1c12019c6c9005a262400789c30b3e03944da81352782179c9e9939326c900b60078613005a37340bd80330eb611bc1c58e93091a41e42d091a3143d00ce007802d02f6184c514826500664e843649011135a270c02e846f071637a41ee84eb225230d4224846884cb00b4309800f02f613640abc46f0716055c749402d80ba00b4132828f1a6d0996016861304ca34dc80881f30d850996007802d0c2604e491c402d801e270c4a9802d26064b049a18d37151225e412c8f95135a27dc4d18ee9036b1ec4102402d801e00b40bdc61314f22aac056402d92a6265c48580a3001e270c4bc907310ba393c49e80471f8d003e009834f001e099415b82b904ea05ec0da87350e7200b4074cd37069e004c1c58141280203a41f7848d1f7e15b215cc4eb28010ade13a817b001e0d3c0098dcd0d921ce4237838b1d2637a408e848d02ae06eca0d82aa84eb05ec007834f04ea19cc364429fa326221213ad003001d099602e800e836b05ec3614189976e242a0bdc613001d04b61d48b2881932d3c4a9400f8192317c00740c9869e26b44c480c9132e12b400993f9001e178c300881081ab007c7da40c9801e1cd4064865f0cc20014835927d0e4e0ca400040c9a4fa003c39a9242801f003c06440458cca1b0c83585d118b1003e0078fa512f1003e02289b500be26244dd85e7069e26b40078c2b124903260078925069e242c06489792742011413d834f135a262425d89bb0bea502c009801b136a453c6a284eb132e0354720879706f64782064d0010e720d3c4d68989121612ec0078925137617d4a0580130036085c02289b51a8a265c3618e3106f6371c5769014808b003c4928989137617d41a7940b008a24f42fd859f135a004c00d80c9132e12b46d6837b025a242c00f82751b8e1f8c3f58af90f5e39a43e38953193e25e2096c5fb0b3e032400780450a8636b41c283311f22066a064c5fb0b3e11bc8fc8f050756291a022c5fb001e24944c4834f135a05ec0368979137613fc0c4890a801f325c30a834f025a06d4022859f18a203245ac8d8d161e26ec007933904c90116009801b025a265c1a793f9135a262430a923d121612ec64b91ab136a1fe43908817057233845b58953008a24f20dac013025a265c1a793f9135a262430a923d121612ec64b8385036a46ac3ff87f9191a205c15c8ce116d60b5a0dac12d0c2a48f42cf81b4825b0d3c4d689890c2a48f448584bb192e4e8436486c308de0a4c14f873528160adc2be934d0a3a13ac50f8e41091604d473c859f267204b215bc989069e18543618735281626ec364829f247a205c40c8bc71722259c15b805f0cee18ac17e8d8d1d4d0bf623786d51c464a0a096c615247a0e1475085bb08ea0bf40968e8300f249f435942fd869e26b44c4890b0976325c00993f9132e06d48d587ff0ff2323440b82b919c20b5e8af8303061a259c5b884a90e36417215cc34f135a004c00d8735176a26ea0dac013132e325c30a834f019236540da89ba856f18544c489bb0bce26d42cf82b9070a0e3415b9339025a16ea0dac19716d904b62cf86150d921b0c0da8d95185a22d438a812d14350ade4c489bb0bce26d42cf8615056e010c3159352857326244dd85e7136a167c6ce8b0f007e0ade02f89bb0bc626242fa85e7124a26d464b8b5904cb0d3c4d6898908ae004c91e802712164e8425d826527f2265c2ed81e717162db2132c4750b3e0d3c00987cd0d86457473c8075143e1c4435941e587524282060c6d506520b2a05fc5a108f244fa018c2fd0062147405f8d731c760a6c06086c882131b5c10582d9079a506c15b40c18bf6042436b8d330b520f3205fc2fd149e00c2030c59f0bf648ea018c031017e35cc39a806107ae26a2030c0bf0036079427784c305fa1b6c01880bf1ae61cd406082d709fe009415c85e30bd21f04132838b0b3e018215cc0c105ae239c05f862d006235cc39a805f171e07ee5f8883883cb18b447380c105ae07a401880bf1ae61cd402f80150d7218a404d8831105a0ddc27f886110721b8460d81e511061f02060c0c103f509260928a4a83f7185435c923d013623848e741e5859a10c400083251532106454140c19eb20bf205fc0010a3a1b5c124847101822fd405f81e5170a) (q (ReplayFast.packedGroup 6 0x252c4a384b108ae250c0b4857d102629443388a031292017c1ad88aa86ef1cb46778954869b3b3408989528573253c3a088af26f90a96780903e806b00d44a582a1808e044e15e937a806b3d7401a82b904ca23dc1508947096215ac83f894302d225344a282a50e82253c22b8112854b0a844a3894d128a0994013803512a613bc00d801312aa437c4a7861b26ea4df2150c03509d6099476682a1026900d601a895326964dea150c953153a4dea01acecd0ad641fc1508ecd128e1d044a78265054a337401a42a184ca23dc7668947096215ac83f8741128605a42bc881710261fe452891c121fa1cb4385895484cb09942fd82a104ca1b0427f8929069a250c7d2874f14ba34dc4a28e751296253c4aa89530bc60244939801a869b099430a833b054209943608d370c1a38bc4a7894d05ae252c2a6872d12aa193c566883714a237f400d820725c5099613286c885430a846e6894485430a844a58d7d1dbe1b0c1a68953206e25242fd8741129e0ee402f8acd106e29446fe835b8d9a3d244a0434d96124dea150cb0905ae24a2132c2a126fa4fcc501903912aa0d344a7894b055224441ad862b0c8629fc7df8265012a0e2c65c89452502251a1adc35b207225547bb834d129e0a9c4a582a90d762fdc566883714a248421adcadb071607ba1a6c74112a61b24150937a866b25947ef8fdc861b19642fc8daa85fb01bc16342f19a7e429a16bc6b9008d0a4e4b982f1120a0b5c1a789a7002626744da84ef05250bc627f893726420b5e366872d1e922582149c34f134e004c4da8293096212ec4c889831b3611bc3648de9071638e47498aa507de146ca0d938f03760ade0c88dec85270d3c4d3816913620a4c2bc857f20b61474018844926de260c2378a1f07a6468c71c429393622054416805f0c5a07ae00a862882df045c0b7404983d601243d942759a5a123a135c60f0716118c11a83dd03160092132ca7f012a13da11acf01280108ae0ff8ca0839f05fc28788a105e2404c0e741899d46122c0c4848c83e7062c6f641898836146c09389fe82eb096412e8d31122905b669b8dcd202207ca078c89718264f2c16340af82ea02bc078416b919a31cc8358bda82cf059c0154143a08241aa09dd1390e0504264d389a9123a17a402f862d04d5032e7cf8739051e0bdc4518a8f088a2b52064cb5d082a4792023d311001d00d647b894511e22532019c22b02d900b60b5857c801f00b401980c90bf6167c00792851f224e542a185571b59003e0648047006a101c4dd859f12f200cc4cb802d1312003c4e1890b01962494976886b0212259c6ab801b00be1a5a084c047080e26ec0168989121600d44bc80cb124a4bb4435800f13864f0464340cb806603240238e2f006a101c4dd800f13860a4c7ac93c10f86457a064c967136a011c0198997005a003c4e180690036101c4dd91fb222101a683384fb070a14ca023c033005a003c4e190e7008e26d4390938a808f01a401a8047001e00cc839859f1aae0002034c035008e4e840198997005a26244d684ad001e439c4e1801b00d22e8c2bc80c9136901a6275800f0036270c0198997006a26b40239073005a262425680690d8646c43ad8925019626d4082c5ef1089032e07d91b108ea061409d848a808f01a40238f9112a5011e007803500d225e44e183070196011c91e89248197003c01a8069135a00cc4cb802d1312270c583875b00da2bf44da4047806a068c11a8069006600b40078047136a167c51c875b01fa3bac03cc3312511011e01a897904c6068c00789c3060e08d4019802d0b86231a01ac033005a003c08289b5006a01a403c8df719c61d3c4a989250d8a0a9c58a4035820a26d400789c3006600d4023802d01962494084860d1ce239d47768ba68213032c4928751020a26d4019802d1b32291458a8952820b17ec53c8105124a15cc4a985fb006a006c0198997135a04245198fa71efe0622084c033132e00b44c489ad095a0414492857312a617ec00780350036270c4dd85f5180e242c73480a30ff632943f3864719ae4232082c57312a617ec01a801b0066265c06589ad180e2794485893d1cd2097c97e40c9902e204c3fc8a511a0e4b9434b4035806a03244da859f00d2301c016802708e2042415281c712ce186436b81050426388c23e4109819226d401a84710286042400041438b3e01a46d68967070a28ea064c03500d2301c019802d001e01e46fb8ce3019101e67e289ba80d300cc016800f0c1a17ec8704035a23e29e2019c033006a2fbc019803500d211ec2cf860d00f213647728caa80f300cc01a806908f618342cf8b1100f2003c26c8f0519560eac05d8333237626bc0c282570f62023c38f4069806600d401680790c1a28a44d6800f1386159c3648bef12a609644bc806913ee006a034c567115a2fbc306859f162200a451484771d8e3c145ee8068806b01e449280330c1a00b44c4800f138626d42f7803508121b247d3893d052a4dac4bc403580661834912890b006618344bc84d90066183451489ad005a262425d8079124a26d42f7800f138643e4741809d006a035203cc0330c1a4e24671900b09b100ce4dd802d131200cc7ae89250bea01e47768a791ce2288c71885fb12a63dfc661890a80f326ec016898900663d7449285f5135a01e40a18967001e) (ReplayFast.packedGroup 6 0x1b54192820f281e011423a908506de46e2022c0ab0daa083c23a8045064a0d3c5418251052a0622022c325069e1b543968f27087e01dc0228244815702ac00786d1041e503c01c859f01aa0f8c69b861302710356055800f041e1b44a07859f1ce6011c08891b101a904460a383c881ab02ac00786d1041e503c2cf874125a2320c7398047014a35cc904886910d62f1c5c885fd25a22e4c86d40ab81aa0a3c69b818502222a3c4518d3104861aa43538add061e1b6c0ce805b00ae091c00680ab076a0e1407d837908222ac2123c24709a23a9a123c06f1ad60b1c8d182db1509090e1478a8f061e083ca0785a1072d04ee3ea84ef023b005426240dd9ebe340a06ac6db022202940c2801b01ba02b43ad8ce125a2047406a89b124e6260a06ac6db014a006c968811d0a4648244348bc70eb6361c5ba838f027611bc8bb84a7013a035209dc0a500364b4408e8523241221a45e38b7510d62e44586855f228a47ac219411d935225c44d3891d0c5a47ac2008459131d037636d8111030a183408e813b15ca037208ec60d071634dc808814107ba117c08e413b8c1a402c3068f91030a04ec1138ae51d06027412180d590d21e5435c892d121e23d449784bb01a9090e3068ae5014a006c2918185270d04ee3068ae5030a029400d85230d7218347c88937027628d455941df8db61ae421183e10d1a0b520c2c1110db6083c02e85fb0b3e11d49fa8573054a36fc0ef85431b5a0e140c287b1011e01441238e2a83bf083c2fd859f11d2077c9fa824319561f340c28f6d1ded0a9636d8a768487180436483230642090c1d381f48223006c0888e710db621fc7f480a500ba17ec572805f054a3154225c44b0d721722227d22b058d112e40f862d0d72188a152c5fb08ea167c1078a2d1bce3d1c26a8d5502db466412b41119ce2029400d86b92362101c0b692d1022224b449b8de31272243c0f48d390cf211643114111854a083c0208110887f1cb417b40778da21d04396807688670e3c86c8c5913250f467f283d1085a148c501801a87a30f443968976886300044b2442d814a270220cc48f0d020e342db91128813083c5fa85a320ba4664824825687f7506c2d791fc87f349b451843e78d5a0bd41c684bc853f167c69f80ab050e0a7a1f2c16102cd0e861d0800487b316845d843d78e5e3f821e9c30f041e33aa1e8c6cd0e66420a1e7c6d507771cf41dd906b0cc23b2a1ddc73d1e6e173a1d3c3ad256d0e961418209049d0e8e0aa80c0872f46e4165439188ea199a00dc01b13421ad44d186b718da24ca1c3c59f070711d45fa437f850e0f1209ac47506fe04d20f9c61703e50e060458f1f056909261078bab04920b2a1bec475007e0e342478f851c1a01d416243778d0a1a1c3a9863d14c2287428a817d06ca16640f1815b088a00121adc4630c1e1a6a160c74b143a0b041b0817d235d0c461888e5c863b1d4c22e8461000a405c1e8831d03ee475a1a6c051058d0b2623a838308510ae60bf88a117fa405c534877700510a8630b818d05e2482c1c04277a4b61d7a132c6d10e6249dc03b87270cca496a122cb9b095108762cf940e83bf4ef41f841d39c1a2bbc164413588ea12242458387011e010a089c6b7125100d610e8265006a044c12282a102f6251447b8135128e12d44a68395122217bc00f895303a6253c30684071466252c83f894323be05a4582941910261e443f1801b0af2077c70b84eb1f39074e132803502260914150817b128a23dc09a8947096a25544a68b5721be006c4a584711cd6447c6ff941b147a074c79f4135843a0a844aa8113129a04d4306894f0c9e09144a98035122209940bd89450bde13d210ec24526f904d60898265006a0914150817b026a13ac4a28955129a23dc36186c9044e3a0c1c88b3504ee0aac53c874f06a200044a5894f1d66087213bc11304ca00d412282a102f6089c741809d026a121c1c686c904b20a6c13b818f220e250213bc94309d6099401a8113048a0a840bd894512aa23dc7808fd312963ddc0b484bb0efe38142bc42278d9211bc753848d044e09da0bdc0250c2634dc063838b02f605041ec82ab08de0e74854941b1c710a860898265006a00941a782a1128a184c1c5900302820f7471484171c810a8612284db006a2444089894d12a6099447b894f07f24df2122c113129a099401a8025122223dc36d8741008e253c4a58245128a0a8400986cd129235144a3813505ea126a122c6db008e1d04122838b16710a863a0894f022625344aa864f006a24442f486db008e252c13288f7128a007c25d8457054204d48a4894685431b6c023894b0e82253c4aa8113129a099447b84eb0a0a08767bb8ac68227044c10e89290d7228bc4a9421d82260a6c7174113822600d413282a1043a3ac423785fb0b3e38bc155933b1e1d087615c8945129e17ec13288f7128e0d3c4aa80351222250c10e894917663c9210ec265006a1b241558e6b09e6087430c89408573099401a88a710ba0aaa150c11300be253c02e894304ca23dc4a58169006a24444a28acd0976115c976884110322d8c2be846f20fd044e01a82651d6900d601a82b90226251402e803482270a841a6907f04ca23dc4a589470962115c01a811312a629f44a181690afa204c528837704ca00d4089895314fa0d34150907f11ee))) (q (q (ReplayFast.packedGroup 6 0x6c005806100be0274007803100e2263c4c9813b104620e40ee8cc901c625f2038c6bb008e10b4009834f013a003c02f8061008a01c49ca80e3004e4ddc62a833b263e179c1ca8b5081c71854a008d37071611d40dd8ab080e31aec023842d0026006c19d834f013a003c005803100c2011401a810909de4b649e3855901c603a403880250c260502074c1e90bd21aec023842d013a003c03084ff0d721ac2071c00b00c2245c479861301d1027636a8ec0808f002c030809d008e011401a8307001e1d0483a8869179e0cec73680390e821bfc0058061008a440c2c580c7835e500204ec045006a0c1c19d80c710d22f3c04e80f11cda011401a83070676002c69c840701c503c602286db0dfe018427f80f1153a05ea078c33b008a00d418380c710d213fc030802726ee477c98c409d8676011401a8307013a031a071c93516b60d549ca890e818f0184022800b1f064da42038030813b011401a83070dfe01840058869179e1ae400a80c7013a27ec4c892ad04dd031e37f92ab1e7102760228035060e0184137865309fe2412005c46f01e216841c280fb154a031c27f93951b5a184c306802901c6044407e8a030da23d2453f8d350e5a1b042df80a50016052419990ea80170184022800b087200d40048e2d21d602741818f8310d22f3c11c935f02e9044624680410196189207ed39509fe0184007851b0026029404882a701f9031e07880fb09d611bc1c2848d154a168403080451f0a0f3405f86d7014a006c0638f730a3a35642b28eed00f24da2063c0f1070a01842d0846f154a12347c283cd018e089c36b803901f60ccc0888a1f20560554090411180b20f3436b80c7154a235c1058039091a011444b814b02b20444090c51b019616fc11482c682233c047d586c10a0103f60308045173d03c6078821308de018402280fd2346304c71c848d0916044428385190266144400d800f216a134402d82c706060cdc09086c306a21b22090c061014a178c306805f0e0a21a45e380d52241044623780fd234630cc0218ae908de03f48d18c33008604442468e3924da03c41098045024204a430685b51cde16c4368800f22ba14d46ed87511fde4754363860522fa0b1a094c6c90f5a0aac53c915c8243018402280351d9a18547ae800f22ba1ae41a78a29255644f40528d3904dd044607e926d08de468c71c802709161234078821300c2011436b820701223acc21d940f17fe1b0c19c835103b616bc0e182aa81fb03c4109846f00c2011450f84a700fe110478f808f01160ec46e68d370716184c1f180c720f203f400993b5015a05ec31d81f281fb37a41f7851b0376032c15b40f188de018403991b91c72351a055c5230e0601e6433806d8faa0472034c0291dad0186036806901e2006c03c805f00c21b4436a800f014a0354090406180da02ac23a806081e301b405586d708e2018203cc0f10e8202ac02e80290bf6167c034806d008a2fbc07e8385042601e4237849523f23ad47828bdd17e613342b2814f02aa472c22789f880f317ec055806d008a03f41c2805d0b3e01e2078caf1022101a6034801b008a0d3c052887f00be011c03680ab00ba04c471782ab01c6112c005406d841601b409480f1003646b473541298c56167c2fd8a3c81e30114036834f014a3bb443f80f12422219c3ea811d09d612ba078c4c100da0d3c052851d0a6204a44358b9110ba01b4776887f00be02ac078896d1232264c4ac8b8e81e301b402280ab103603c2094c04500da0d3c0528eed10fe017c055881b133203c62378eb1143e244c6ff8f3f0b3e17ec17080f080db00e403681530536362424140d58a4604ec6cb406d8072003c02280ab006a0354052806d00be1d6c6c281390252006c12d86c2827326a44b8891d0f8218b41838ac4825300e406a800f008a01b405285232422039609d886681ab02ac022881b004a00e4007801300361b5408880d500ba0734038c4ef00be011401a803100e21954316865502761fdc41c80e511060862038c60312d625d447d84bb00e103964798e691231035601c811100be1b540078045015626a44b8891d03d2017440d89031352009401a87c11302306c41d87f9039a00c46a7898e81573d6416880e501aa02ac02e846f0c124e440228027025221fc758859f02be459c06584d70c8904a630486c308de1d6c2cf88e916222fec4688ab103ea0e147118891011e04a2055c60901aa1b0c237834f022202aa06ac04502720d3c052887f00be01a44cc8869179e4e448b480d5006904e69c88045006a0394110800e8157167c072860927221d6c36a8cf31c464f9c6c68d9d0156107c9a4837c81cb4e440229169006a1d045018ecd00be2c7c39680a501ca2662088c6d50c02196443a8735241a2c848379053163a1a8c22081b70bbd03964348bcf01ab3bec11d925912d9032e20f81c481570ca419381f4808b01140098a03001e01a410786d708e21acc2cf91b1019602ac144829501ca077a065c0ab20220a541448045041e1b5c23886b3276a00f47ab859f1c72184c0838ea302820c8421d40ab808a083c36b84710d66167c048407794960494612404581560c9436a820f008a01dc793843f0a2611141d182e710ee07d203bc04501560c94065834f041e0fbc612813300ee2a0c525908480ef04cc18040458156) (ReplayFast.packedGroup 6 0x2cca0ecc2e503b10a864e790a08033182c00c429f8c0a411214dd2b3053d0a56397830c84cb3d34132429385320ae2148c46f1d250a3e39f831e851311bc489427785062312075c5ff01d509768c680e884b711bc71c42578daa0f5a128c29d0541092632c8894848f145c74542458e5e1f12121c59f196d08fe8b880e884731b4c09c4233a4ca10c2114d2670139089e91980c0844744d4216419393a602720adc6b71aee056c063892e82b7056c498809b02a224b413f88f51aee077c35e8193127e299c75c9262832735dc0ef830913b61c0c49b886913be1fe4634415b83be35dc496827f11ea088c0ad92ff1f95056e6bb81df032624b413f88f5044e36d40ad84411441089e5f681de8447077c6bb892d04fe23d497f8222818f031c0714225840a24ba111c0b30522094a110c0fd027201f469d80c082db1abc0cc85a302d9086634f869b03ee03c202fd26d00bd00060008df4840f00041c041f580020cd20efc00105fd0436000810c83bb000415f40bd800202f20edc001065d07660008b64839b00046b641c5800229ba0e0c00113e906fe000924e8377000494e41b9800210320dbc001037d06760009100831300047ed4185800227220bdc001213d05d600090d480d70004035416b800237c20afc00114a9054e00088b2829f0004159414b80020ad20a4c0010ead051e0008922827300044d54133800225da098c0010eb904a600082ae82430004156411180020ac2084c00112a103f600089b881f300043aa40f180021d62074c001137d03060008986814b00044ca409d800224ea048c0011211021e000862080fb00044d94079927a13bc49a40778002401c4a88ce912ed004e000801300360afc4df8d71098901860008965008f3094000804703aa01e4322841d271e083c192807704a2018488082250fe1011e0008079041e0c9436a82cb024a01dc00980870372011c2a98621001201f40398e38808f083c192825104ae1b542e98199111e0d6402340878002083c192807704a2021c03c820f064a1b54165812500ee094412b8013012202740608553001229247e080a500e6408c1a58583038216ea060c20f064a01dc36a82510b3e02942dd409d80b60674331859f27ae408a048c20f064a1b541658257013a024402d8e950339027610786d50aa6317450040918002083c192825104ae1b545248fc120460d64a024079841e0c9436a82cb00ee095c03c809d01221b540b5807700f204943d8813f041e0c9412882570026016c02b81e103b2002423d83f5014a030434a8e6f01c63d7c119842081c7000488a40c18d3e170420a84650796129a052c2232459027609f820f064a095c04881e101de408a048c6d5033a19645f185f9204611045cd8fd480f300041078325010e0942030c325041e1b541658001041e0c9403b825704a2024444790230a3a01e44df86d5002601840cc89b5058604941ac800900fa01cc04e813f0a923afc4cb89db1c72262204ec001137e083c1258925064a095c0cc89b50bda016c28e80ef013a38e41d8409d800226b44bc820f064a09444df86d517da2fd448582b511da0fec5b44061841e0c9403b82510122223c81180790daa001492d8441086e0b0c0928359008e2f8c3d8806080ef0c9410786d500ed024603c8325041e1b5404880778596004c03b409180020c94107825704a229240f08663033a021e142911480f30c9436a801300b2092436a80791736408a03cc3250daa4174107832504ae1b542d080c101f201e42eb85d3070a16e416181d50086104c45e407980b2083c192825700ae19ac022819c80c300041288257033a489c0dc81b70d3e1d7a02fc08700fd011e0008b7104ee1caa022c0011316445201cc001152225da01ac6b7251e24b2018d24b0859002e00089951d022e5a000c00b0001003e009801a8017002c048800e801700c401c800b0e82280c9e193450576017c00d84eb014a35cc18180790e1900c604e8039008a00d40188047001601844b689730d7225c448a800f04ba1d044ba92f9068e2814181886b219e33bc052409d8072011c030800b0122003c3a0927112da239c4b989751a620aa447d88f1018e25aa048c6b9006100e616b8031808e00e4496809109fe00c2048c04700720af44964031808e00e447d8031125a01844b9800b12da011401a8915169221744b5403980620d3c052800b00c239d47768931126e29e42f18ffd0a3a14c400d8e6b1c1a3fd2018c03900c20114005803119c61d3c6028937155635f46594031801600e43a0800f0062011c0308045006a25b44b9892d0122004c11f80a5233e25ac62788fb10d21fe43034091808e25c40308973001625b401c8741001e00c400d8091013a25aa056c13b0fed02463a0800f008e25c4030897320060294038c65301a900e6023800b00c202444ba88e712e624b44b88039001e18b46bf8a9d047e4be4038801a8123017c0058045006a038c0528091140600e400d8931126a1a5c8b6886911ea1fe4734409181c602b4699818d0016003c01880e3014a0a6c8ff8d3700be002c0308045006a024457092d11e3902b60058061015a440a071c00b00c21b5439c83151e1501c609d8822808f0cec03086bb008e10b403884db0525027609d87f71fa101c603886bb008e136c21640718d76011c216834f0026)) (q (ReplayFast.packedGroup 6 0xac09981390c5605a41e6819d042e0c6c03e800100ee020416682d3086200bc3f9816d01b6051c13dc611071105b606085632186204c35385a113fa294499e810681b718c43bc878d003e17bc91a87970f222814528842e80ef0314099807704f6262c0a340818dfe1b6c078831b00fa04cc09c81690fa606e40b684311316020404c941b028e3b1486185e30182007c90780db014a1e442378bf514a24cf417f431b80ba090c18d416d826604e40b486ff0db603c40dc843102da15e440a88130faa294408e8c4f06120bfc63d807c82db1bfc0dc898b0862083c09c81dd0a4638ec12d82ff065610ac24885a1158605b403f43cd818a057c0a9825b2186506c1e3c6b901390ebe060805d00f90c6e40588e90bf20c6a1ccc30917e90b3e16782ac872718ac1fb840508160ffc31880e90da23f9c37d83370a4615ec3ce84c48713063457b83fb0b810e0e083807e86df3f9c78d433988de0e2c7208aa505ea176402083a28667167c3688382865b4b7451a8fbc86570e3488385b50637063c55143158daa025c46483fb10110c4e1868494855b00bc4198634852b0d2c1a38043031e466a0b3c5e30bf2059a135c4750506506c69742578506359481e887c846b057c721815283030c24706848f070a041a0b6c1070672238a0b3cb4700f9050e3a49028825b0c0437b86f50666287205ec6d10861023619b8309060204b405e807d011a313a096c20f0272029496e807d17ea168c08382ca81df03bc1a740bd97ea10240b685a3062a041c189408d8a3a02f41a7840f1c1a124203cc01d041201e435386a90d9a02340b382ad0e1e059c82681430c56381c0968bc1049217e408d904f03324ccc6d492b4825b381c0b38211209a0604015806c811b01e436a86cd0d521a9c00e812d23020232117c37f0399046e331811b17c508364e389210bee26120c0c6b500d9023631580e9005619645f185f9177a16e4999836b02360ebc00293090086023405a411b888210d4827811a825b01e4366862b003a0c6c844832b0e261c74196818101d200ac1218fed025906068448079065a1c74389832b06361b54366862b003a090c7f6812d23c61b34106412d97c617e40964167a112198c0a183ad049a3e2a08dc2430bf24ccc08d41618d6a00aa03cc59f0bba0072036c2b5121500ae31680fc803b038c117801d00560174497402b879202742b5815b125a007400784b9005618ac00a80e30c6e24e42f8867b0d7e243c424884710a220b44f98c290c52191c32689cf030224a428e8237060605ea015c01d005624e4036851d18d6038a036c02b127201e4007816100da20520b0c02b127201e404e84b90aee1124071801d00560a5449c40798ad6003c2758b7d00f100ae04e84b9079215ac0ad892d003a170c00785f108ae1afc427885115422e443f38c29005636bc86093a902c205a411a81670ec200bc32687710fba3b0c0108d0a846b14dc32683888057027425c85f10d7e2144614884f0fce2e4422b85250a42147c11a867b084a1dbc3c187e10056416c0108398805713b401542358a42149404e84b90be21afc4288c2908ae0dbc0b3c62f02cd007600e892a836b08d49ff81b4846b09ac11a863b19c9007600e825701c50076071801d045f24d43989304803b02741e4892d1272064c49b800f0ad6056c00e892f09721afc427885117221f9c6148b3b08ae12e474f8677045e0e4c0c085250f061dcc1b783e502d211547d0436f8afe3a64015422f88ae3a7c25c83c7077e115472290c10afe08a62928521005713c4015418188ae15f46d783e4803b06040c9809d079224b449c8229121e0074007856b02b61f1c3d387ab0f521f54427883b0d7e0f5c00a85710ade1312114c01d001e0e2c1e4809d0ad6056c49680230c2e23d411481690d7e211c4288af90f3230a406d808104b615ac04e8931013642b495d857c8303003c0c9809d07920e2c2b5815b079a0f5424983dd0d7e038c1178181048e2bd47d4836e87bb24e40c98937109e2e4450283d708922f621ebc90f013a0f2449683d712710f560078193013a0f24496893907160f34487856b12620544876884f108e2e4457c90ad071e0f5422483d796763a7a1e6c56b0c2e31d2112c935013a08a425c822486cf0a2c0ff8b2f1a1e0d9a1e4c0d301c50ed632f8c6484c7222c0848263028d0c962f484008007421c00142a988ea0aa20f2c66303c90a861ba82a08537168414d4265864a0992144c54705110e9e26085688747130428d439789821b62004c4c100110e0626083f286fb13041f8436f89820fb21acc4c107e9006e273801a86ab137c00d434f89c6006a083c10700350d2e281801a868f141c00d40ff81fe006a19cc4d300350cde282801a866b0fa400d43338a12006a197c54500350c9e2a0801a864314fc00d431f89f6006a18ac55100350c3623b801a861311c400d43018d9e006a17fc6d700350b9e2f3862d05b719240f6c45703d90b5e2d183ab1e510b56324855a847308e42fe40c9890e0322168c05b198d0afe2398f56857b00fc6d142bb8bde3a5a15cc03f275d0ade29a846c856b502407442b3851a318a158caad01d10abe3a38a0a855b050c816405f88f6017a155c61111210aa617a841883cb016c0f2414180ba050205ac10b01690a9e23a8c8480cb3a1c03242a5882e) (ReplayFast.packedGroup 6 0x4c315805d036a0e2c03e802b01fa03a4324850f218a2a1c356874b00ce04ca009c62b005e10b4007807900fa004c01580fd01d2192436680d302660084060838b00de042403385a103de02fa033c38b01fa01f44f880671eb6051a05fc139012202fc2758517035e4b640a380a502ba096c181843105ea383466c40bf827205a437d8e43059a02940ee92d9246e1fd4278930680df01bc0f981af026901be1c580d3017e01bc0f7847502f641da037c00f014a077403e81470bd2034c09986cd0c9204e4048815302d230f41c7806f0b420f6445e847518ee06440e883df0df613ac093406f88ea042c06986cd02360aa4247814b0a2e2214218806f0329046e085820722f502fe1c5800f08de0ce455280bf02960afc1db40bf97da0e74153402180f201f400980fd0bce18ac017842d005603a431791f70772034c099807d01fa192409c8ec30442051c0c180bf0042046c72081ef0a26062c2df411b81fa04e422b807d0bce0ee40698133001e02440af816902362de44148c290afe08a42be411b8d9a079c23780d312ba0ee4007838f086205b40c585130df6123c7f382e91f0a39e4812811a82db0f640db81a10dde016c08d8fe6804311bc06981330272192476181470d9a003c1bd838500420e3c1fc816d013a3c7c154416d8772009c1c281e701a61b3410b81290862084c83b8e6f0b5e0722010c109028e04e422b85e7077204cc5bc8829105628dc614876b077e0f0c0af84bb1c8a008442a87710ee602740ef876109e22f7c2bd83050a421e0a05fc07d01fa19240c1846f01a604cc09c8ec3028e115c2f383b9017e05b40af837b070a06cc1c78a0c830704e405281dd0ed905b60698133027201f407e86491d86051c1dc86cd030605b20d9c10b2332092c83584aa82db11bc2df8c9d0316144c37d82f9091d02fe0ed8db4810b03b4038c2df0861004e05f802f085a01e403e862b01a600540718089028e01c486180c102da003c09c80a5002602147e8407181a6003c09c86a704d60eec08480a5002620145e787f9253e3f44038419da18618440ff8fcf0b7105b61e78430817f01e403e802f085a003c09c862b0266036c07484ef017e02940ee8139002a047440287f91fa20304102809102a605a409340bf805e10b406d80e908de038c21880bf227e3c7c1fd848c824f13143ce857880bf42741c292b308de42747b7841b0746049c02f40bf817e0f1a08fc22d046206340a740db83ea30ea03cc59f005e10b4315807901b617e440582490cb216e45f1816d086a047a0b6c3bd0d3e06cc0c840db805e10b401580e902da036c0bdc20f086105b6017842d005603a4315816d086217fc2cf86cd0b7201d40bd85130df505ee1c68fe682db01e4017842d005603a4366859f0c5610c408086fb02ab02847f3411b88d60d6410f4101963e034c00785190a2e1bc423a8cf303ca0e14855837d058e2164004815502f501e6017842d0c56085c03c811b0202082c218411b8486167c2fc82490cb216e484b819b17c6046c9ea869f023f0f2c6d44101805e10b401580e901b71b3410e40bb9e524efc05d82768157065c3364081837e0b2a017c02f086101c60608205012100be04080e9005600bc37f862b00e2167c02e88e90bf23fbc04180ab16220c446d480db02023bdc65541019e523bdc6ad82192095036e2cf834d055502ae0468cdb078d023602e88e90bf2020c04685f90b3e16e402e80ab225e167c79440ab80b6196c59f408d9fde17e42cf830f058e04040288d5b27ee010c5f18435077901c604080e9005600bc09c862b00fa01c4184808d014a4b744348bcf033a47fc66d82950122051c94f820b04ae0422046c2ff00fa03a431580ab028e023406082050716183c8618ce504b6009441386af28360c4491640ab81120672046c2ff0bde2d1c502886b191e0c0c90c80e280e301f407480710271020e2d083850b710206017862b08620b7c58f8f1b0e9213ac19b8bf7015604e203ac59f0bfe4d4a017c02f01d201d4040807d017a04e409980db10d22f1c3fc8bcf012203a437f862b010610c458f8131040a03040468f1b1fce0e34720930d0149023606083371fa211d40528bf5016642f2041c4310dfe06e408480e903b2077c11b4081805e03a437f862b0b3e10c458f86d1026223a42fc8fe70b723c6c2408e2280eb00bc07480750102027203ac075026604e40b480c5005e03a437f862b042e05b421886d105a60b3c426830303720234107886f060e0ab40418a15023d0c1e36883f712f50b3e01780e9086205b4099813902d20e4c16742d3886200bc074816d01fa085c099813902d2031431587cb0fa22944614808d191e0b4c03e82cf00ba057c74c408d8dfe04e418181b9066601f499e8337011a0dba169c6d104e205a46cf87d3014a01f4237859f0bf22d520b6c6ff0ce204c458f843080eb00bc07486ff0c5613ac03a816b82ea10c203ac133005e05ac04e840b01d218ac33882cf055a04cc04e827109d604e40b480c5021e13c418483010df610c47f3838d11d2123c03e8e0d1f0a01d491787d282d703a4040c1d9086100be36e802b0c5600bc04880810339036e6478c4f060e05aa040c20501821bfc36d80f1026604e442a831b028e01f400085ef241e029453281090372098c504402f8dfe1b6c07886310c5a)))) (q (q (ReplayFast.packedGroup 6 0x50e002862b00260084001847508620294017807d008e10b400081b501820e540bb869710d22f1c0a18af282ef0bfc1aa84890b26117465a4171a6ca224c181816d85fe0b0a0a1c5e3014a06d404181430a621a5c436815d0f0a125a0aecdcf0399050e17f8107069d04f621885c5140a21ac34b82ff06aa0d3c0928107066a49ec1ec412d86021bd2057c0a50d2e2f244654005825a167c2fc80052666038a002c13d0c56004c01080670b3e17e400280af000623a4021817101060f02002cd5b1e262ef4002845d257e1a7a09ec62b101502be31580130042019c05741278bf2167c6ad8f1317c62ef409e912f075240ca057c5f90b3e06d4474808308ea202c0e88aef008622ec6ca8331016a065c10080051ab6117434f40038026143c00980af08ba019c010862b0006016c32d859f0bf2273c34f83bd0401000e00180e9085a02bc02d80590042004c03e800102860c7c14f8126828706d40094137850e4c9a093c0c1014a1a5c29888690ff21fb435c81cd06fe0272001c013015e117402d8067004218ac007873b24b6197c5a686a10d360d6c2fc8611118601040e5800307b20ecc1c08446815f0084009862b015e160c2c0831f0a1a3c041be81b50182049c0a1813718de496a09bc0a50a3a04dc1d341438bf24b1c4054137885a01f40008889189e1a6c43485e31cc9049e28e85490c0a152c237842d03e2049c352807d0002178c6278869178e17141c788bd228104d62d183ab08f60de2096c02f002504ae46c8430824f167c09540af8042004c315831f0a1e144478081b5015e36d423784a518b228b45618127025717e4655412787622b9c1ec848d031e3e12057c1b5015e049c1bf80e2824f029406080e9039a049c21685310e0621a43fc8f990d7201f404e818f1015049e39d812c815f191c0938001085a42240574127988644bc5f140af8e761ca2033c021002618ac03381830a1e3c0407481fd02ee04ac0b68135015e0574093842c826b06d4288850d10fa11bc2528c59145a39e409b8e36815f004c0c18f0103fa00840bb812b036a0c7c033862b014a07340ae842d0a62050c09a80ae82db004c0c18f0103fa00840bb812b036a030418f80670ea618ac1da845d02da349c2168e7700fa178c2218c59014a0734422417782ee0082057c7530d4a349c2c780ae82ef0c3c218416d802611743a9862b0cb617e434d41358862004c7f7850d026905763a9812d85ee10c2057c31906c9019e00980210c5602bc096815d039e019a0aec89d0d561d4c302831703ee05b402786fd08c2057412783571cf505b62c286eb06c904b644e86a70ea6118c30793090d4a0a8c02740678ea604b4052889d0d4e019c122851d039a050c0be85bb06320d9c1d38177152502be009816d0bc6183c2fc807d0c2200a405787530c5605ec0c8815c82f700840b685e30c1e17e403e8611005202bc18b83a501c502be06080130ea60084315925b0c0a10b405280af000a117419384451cee21147808d2b039902be1978845039a0a34057416d804218ac009875302fa03a40b6817b000a07dc35281918b02060e09a843082fb1174222869a82f701f43a9805900ae153c197854b111210b405290bb06b6051c06085ef108a0acc0e6416d8ea6167c2b084cd02ee0564538816d252216ea0b6c1971e65050e2f185f90c1e01f461f80c0826b18ac0108013028604d4071415d83ee078435041378bf21582004c2c7001246e209ac30f041e1d4c14182d9165a0d8c116817724320b1c17f8073801201ca093c02b00261d4c3158647000217e42b0869d0d3604dc0fe846114b2010c08785d48223097c04840e786e2389205fc6cd0775019e93f842d0c8e00042fc8c528043004c31580bf01ce00842cf85f901064ccc78f868a8043039c315801300ce02fc010843100fa04cc060827b028e098c2f7813f00fa042421681b900022822073c013017e00bc07140bf802600ac074850f01f610a43158067005603a40098ff7085a03f40dc8c8710d204240998bcf1daa0272033c0130c56019c01580e900f3143c44e804f0d5240f2033c0130c561d4c0338079007e0104230850d1e7e164c21080fb061210f41ac40798c56019c01080130f7a042403c80910526038a03cc7bd00f20294237848d11f2038a03cc7bd1886030403e8b49028e0224071406f862210c2033c38d00261d4c010862b00ce01bc21680bf0b0e0a3c03c80050b6a198434e40bf8ea607f40fb8f010086496c0be859680f31d4c2c3828f037600142cd83650e521624893406f871a1ef4074806f00fa1d4c06086ff000201e405f81470bde2d1c502886b01ce169c088915102fa14441b2859706062d0a088c75303fa1a647808d4102fa1672073c38d070a16ec35680e703fa3c043db804281cf1d4c34e866f03c60d940eb910e817f1d4c115861103fe42ec013866f03c2070a03cc6ff071a1d4c2da85af00f207fc85d82ab0cde078c42b40798b5e16d437f807d071a0e143a981470bde2d1c41587af00f21a7433781e306ca0d840be817f1d8a044203cc1e703fa06a402182590a720432037c38d070a1d4c2cf85f90ac205dc03785111e02121c1558ec503fa00a41b480e7022101be2b0817700ae1d4c2cb859d1b963b7434781ff206a41c2033c38d1fde10c2010c021021100be7a684308043) (q (ReplayFast.packedGroup 6 0x4a608881cd0d6e00e449f892911ea24c431b8c490a6204b2018c031037210b40018bf704dd00c609a81110a1e00c42378e5b09120e340648129025e3f9c3738e7920da42f410d85e3032a1adc423893f14a205ca094c50f026a00c423784890222396c70680270252055c83681910df605fc78c8d491ee2165425386050a8e2d840cb8195108e29440b98968832f178c106925f06e9065600886b7125e304447a41918a1e04d401880fb1cb6023c53f417388de3e0c90882890a3a2b420abc50f01f61b447884031822200440e68193108e29440ab8030826b04440088135039a064c4238191020605ca0c9c6b70d7e337c49c4173a0da05ca092c309025e049404d848e83230c24180850f0df21bec3218373030505ce528817283070c241a7809b20f1040e18483010a1e3f9c0818a0f1ba6392400d4173914a25a209ac3090602143c72d83211c1a0d3a088c1351b92145c088416b8d2e1c0c291898e821b1be408686fa82af05ac0ab896c826b0bd40b94059826a0df402c843d113105fe20a82b682e705cc35483fc82fb256c792896282e7048c37d416b8a6248420abc947106a264a091ccbb0551044e539888d131d04466e482e508ea19041c683e70cd2123a086ca610261040e18481031c1a006c1a7840f20f1040e184848a81cf051403a838d0a2643da06ed3c922d5034e8df85be8197179c16a40b18a2e034c320816a810b0214216407194e60c24180833700e202c450e87070a3a0d54207848881631c1c539833706021bec184851d06aa0d3c20980e714fe048c2478f8306da16ac65a91b30b620a84848810280e30cdc18486ff02622c5c18086f50df207541aa834f141e4a32026c33706020c240ba8311009a0d4424580cb01ba38341a7843d003500f66ec8c50802300442188011007a077c08681ff04b201c444f80e880e300441e3404b82e602c201ec10d0222008c008803d022204340ef80e3009604e403881128097012c008856b01c600f40b580e302ae00f408680750a25055e025822301c6004406080fd03be01f40ab874b0272004432785e7000607b20abc01101c6077c0388011086200f451280e2828b167c62341138e96328437e81f903790046008810d0226098400e893f028a18442ff8de2828b00440898261003a2e5401e810d0022191c0ef81ff0d3a1d2407140118d7a004204dc34f19aa006a008c0e3021a00f408881df0022073c03cc74914861a9c0ce40198032018a008c11304c200f4088810d03be004400e893f002a01e449a803f126e026c27583370a461e1c99e409b80f205d4495403f88de01d42898240802300fc113811304c2007449f8b53007a044406281df067624c42598079126a026c22b870310d221ac43687f9172230a4295857d1c3a3864008411182260514088809c80df11343288c0f047900f6089806f04c2007401e8157172900f60378145021a00f40118226807b055c1dc811300de09840a2803d0c56077c5a985f102fa24d402d8b6e82fb05fc0c186430c82119c0be41838d6a24f2037c183013a00f40ef810d0226097c3d88259012201bc0bc81ff06be0b74218418381c600f40c1806f03bd060e025822303be2fdc32080fd021a0cec12c82c1030604e2058c0b10735031e38183d1086100f601e804b8792077a011c6170046012a01ec03d02ae031c07e822303be0cec5fb8182805b15ac05281850a5600b20c1c62b002a038c31486431062144c218886b07a22e22063c157007a18ac089826116a600fc11385f108ae2e5433b805b802a07ea01fc0c7021900f6089810d03be096401e8261126a038c320805a807b00f453f80e2807b04e40ef8157021a096401f803d0c8a016e02d8059113a3d0c16041578c6e038a0a0c59f1621025679f809511750126297852d0e02012433f404b82ae050200cc2730c3a07fc0f0804b0cb60062089c113021105f63a581bd0b3905ee1c5805d136e24dc4d885f302f61afc4238a511712439472082f5248105ee02e825905020f1448241778bd217940a341438d6e050a0b8c31f061237a20a1c2170042051c02e807d0286038c0aed0c50d5222720a1c0fd0bd210b40ee8ffc80430e2c23a8021035e122208ec867017b00545f84081832624dc49f8931126a3e3435f402181c6185c23a838b0d962754357941b091e0d749c740138d6e04742918934800718ac0098021000600ac074850f1fee10b405e86fb0102050c2378e511cb628b407d829f1ea2016c1d8414380fa2fdc28780fd014a11d486280c10bce2bcc502886b24121a5c218851d1fce0d541a78335020d02067fb850f0df60204144846f027a050a040c05d0b3e170c0ae814700d617fc9dd808082bb1bec0d184750287167c8488c7b1b860f6209ec9cf2792363a040c59f13be17fc89785b880cf0c041aa402f8e9604aa002c59f0bc209347088d288007008400980670006001423a802f008b01146d981b5197228b407d84a31a920ec422e8594808b151c0da8cb9091203ec5738f50805f18ac00980210006001423a802f008a0204030842c8103029403e81b5018214740008c4f10d21fe45e38af30bc6020c0ae843102163e6419382ff020e0202022c0050c56004c010800308ea00bc03e81430e7610b40008045028e10c41078431014a06d406083950bde04f40b882410399) (ReplayFast.packedGroup 6 0x281410b901502f6417a01ac5ff08de001c3688a6301ce125432080590425004e925800d80260034008c00705320bbc04b8f45017100360068013066e0c24120400d842a0274003800d0166148c00a86b700ca219c3ea84c901ea21c4495400d801a004c04e81210d6e243c5ca80650be621a45e38aa10b8e443449b81510972061c497400d802600448958021000e1b441c3800d011500460088021013a048435b8065125e21a425c8aa10325004e00980db0069004e01a80070026082414182f51aca0b2443e4013806a004c0248337000e06044384049a82a004e04e800702420124896808100ba0e2c0388e41034e13ac43387d500250206024912d0242148c04e815f17c2064a024c1210a4600d404e80210f261c0c434886b15422e4407d80490465019e145859f0bfe071c0554049804200d404e80070da221c41c38ce707d6043201ac03525a6085401ac0491ac2027401a876305ea08d405c86a70da20c0437180e110d22a8435f85e315b6083201ac0491ac20274003806702a201c40c98a53006901c60a8805d0286020201ac06702021b4404e807106120cdc01a848a80e3192c0b540678092358404e846f011e01c419b82351c8608340c9884f108e28145288b890a3a019c7b140718092358404e807110d2219c55087d501f6390c275801281f7057c0c9408f88de01246b0809d00ba057c0c9884714a2023c180833701f6476428e834f06aa383444b849109560eb465a40fb9f26019a047c09d0092358402e815f0326211c52880718d6e0192024c04901ba063435592b302460f62024c09d0092054400881a3000e0cec0108193109e211c5c88a0514a204049e285f100e20bec878823902162e22038c6d1013a001c07384750c8629fc3208fbf06e6026c07d8ba50225019e00382df06020d3c0948f1a8093019c09084930022068c04e80070676142c0af83eb0326213c4238b91140a29440388b891f5a14bc02484571306058c5bc40678bfe0484008809d08de142c0af8193108e2944038830300ce2f940c5851308de001c180803101ce29fc2db82f3091e383404782c725d1019e2cf85bb164a190c3208fbf070a0e7c53191d90a3a148c0334121813a02ce35b8934809702cc5f6804b11820e82088c3d3000d0436003830f05be0a2c68e863f06be0bec28981e71a2205d2085c4570091040e1868355069e22e48c24101813a474c8ec40e189f2476204ec007113a1aa43a5850f02ba122415c838d0139037600382ef17f1036e00383d312c5027653f804e81074cb403e407584120a1402a4073865201ca034c1b90e0901965f2893480730c341908bf515861292018c3010625007607f89fc800f001c099803901b6007402e807d01fa000c0108649028e05dc770401d800e10c401c80070006030401880db01fa04e400e807d0bce0b6a00ec031000e00e406d86cd0222007403283870201019636680650b3e055478d40658bfe23ac0a2401d803a00e60038431000e00e402e807d071610b401881390222027409986d1163e04c431b8cfb040a339435686af012201a41388169014a07740a992dd10d221b43dc8c2919e209d201cc0070862001c2168031163e04c40328001000601f409c80c10c6e00e408e933c807300c4003807d00720cdc78d8fe7071a390201cc139014a0774196401d80722c7a003c111003a001a01cc6ed08ea03ec679400780721adc00340698da2096c12381d2800f044449580310206044431b8225126a24fc338800702b61b6c034852300ea24bc10288f501ba4aac381886710da20b4614816508060054156862880eb24fc29189370bd61afc4238a5125561c0a034c6d10062040c0888637044a001c49b8935127e056c19b83091e364aac1668069125e430c10286af01ba038418187d280d324fc2f586bf109e211c5028a5122161714382870312620e3c9dc851d20b22fd2003c6b7000d01962fc86370106387c474805d02221b441998fe704261bec2898075039648c49168065199e13f47954007820618dc62188e9022224ac02e803102221b441998fe70df6144c28c848700ea001c0908068820704440188131163e44aa070c33701c22a9c7f340e1866e1b4408680ff058903766ef892c806b383401a409b81fe00d604d8488806304442878031006a30e41328b3716f63334021812f08ea123c1c285ab021641da01ac0351e9a10c401a8f4d022244aa045c6b7125e24c41a98936806b00c4287803508de396c24480dd13c20dac04540dd806a396c287846f091200c451681111a92431407d817f02161654302854701ba0ec47a840dd8b3e066409e814b04a6093c25080dc806b11d48628475022200d40188431014a03f421680c10a1e1b44096807d048207345ab8102806b11d4287824101c204944b48111039a00d44238a5102f900d601a8192824b03840188111024a0734119919503250496180850f0222167c84883852532123c0928e0d03061be2070c50f048200c4368812d0222040c07091a510d1038635b80e0825b167c5fa4103963e1b4428781030df6060c094c0ff14fd0386498893f1e4a24e2018c0310a1e1cc47f280e0803b1adc00e40318062143c33e40318aea143c01887471e9a04b40948430825b1d1c287811108de396c15e82af0c6e1bf40978aef1d3a29b470f845d16c1))) (q (q (ReplayFast.packedGroup 6 0x3b140364173848601b20b6c1c500d905ae4f4806c82d3464c0364165a4aa01b20b1d1ff00d9057e883806c82bb0624036415ba02e01b20accf5f00d9055e596806c82ab3d84036414b93fa01b20a4ccdb00d9051663b806c82873144036413d850601b204cc09900d904d6104806c826308c4036410d845a01b2083c20b00d903fe170806c81f30b6403640ef831e01b2063c18d00d90216142806c80cb0a74036401d803a025c03680650d6a00fc096804b020600dc0428035018e12cc55e837f0125021600e809500310196097801d80da1ad401f8019041601fc09680850062012400e852300ca012c2cf85f90222040c01b810d0bee03e431c8847026e2944049870680cb01b402485ed0206001c01b803501f22e747e8401d80da0064105807f025a019400e80ef0b3e17e4088810c81df01b400c820b00fe04b435a80850062019401b85f701f2213c502802f007d025e036859f0bf24ccc04b868a812b01b404b909d08de02541c68ae8803b01b417f87b105c6007203fc06d053a063417880fe80cb01b417f80650262183c128820b026a1ab42d08d3f020e01fc4fe8c0924da3d7c9ef82a501dd04d603682ff0c1e4c249998f5f003a010a098c06d05364c2409b412f80da0c7c1848f6e802701b416c8012825b01b48ff801882571e6c036412990aa01b2092c5e5208d048e2378f3e81db1434a0040e981da03a2090c06304da013a08dc0310502013a08ac05904ce018a042c05904fa00c200cc6b50031014e036829700a900b6036824300a60212006c06d006a12dc341804e800b01b401f8005006a08bc29886bf108e294457c8c410e0d00160368075006200dc01f802d20ca00144348aa1186e03e400681c4800b0c0c3828a730c8e0014024402d80da0844016410d80ca4a4c551408580da01d41218c5110aa021420e838500864acc01e81d5023d029e053806c80af01b405b85f90b3e1cf4124810d00ad02ee03680b70bf2167c23d8c7f017502de03685f91a35015e0cd805705a20c7405b401180da00440e2411380da23a42fc81110086026423a834709150446036859f2665043603682090cb221e41418ad318ca1a9c8178159248e3aa2085c06d0b3e050405d410380da025c3bd410181e200d207fd0af00d903ee02485230e0621a455086bf01d6034207cce59009103d63fe892081e701b4148941b04b503c6036846f1bfe3cfc175818f0f62465a076c33900d903ae0368299078903a61a58e8a813f085c036403b8076027a006c3410019039e17f859f0731036e2138e54807311bc18f82ff1bd200e418f82ff01b5038e010803681c30e7468a40df86463cb206ec04b006e00d403c910a81b70c84081407b841e11bc17f8bf50b422b0c08d838280bf012c03d8c4e800f001c02f40d3800e0e5a068c00704b9011e00380468197001c3b340c7800e1c8205fc0071b3902e600392068167001c0cf40b1800e3afa055c007056902a6003934c8143001c649409d800e0ac204dc0072741024e00393c0811f001c11f408b800e43fa042c00726710206003923e80f7001c8734079800e44a2038c007230d01b600380e280d7001c0a44067800e03e2032c00701e1018e003895280c3001c0744059800e25e2027c0071215013600389ba8097001c4da4049800e26b201fc007138500de0038988806b001c4cb4031800e2492017c00722b100b6003806c804f001c030401b827e10c200cc00712cd004e107830f02d900365e28dd70051001e00380130e960064006812a8033001c00c82ef0026227435586a70c6e4c5c0de818f01a5006600380130e96236400c87bd003500660098007113a1a9c00c80a0802731b4009401b801a10c2009c0130036009c218401b802610b409c8019028e001c19d8003003603f45fb802d1712031c2918336805b21a44358bc71722405468f83ae8037006c2184027800e0b7c076401b800e1d2431b801a8027004c6628006803733f40034019800e006400d927f0061006e00380190c6e01e200cc007001a021437f8019001a0294003833b00422fdc060801b004e042401a802f014a14c406080fd027206146778457194a312c434886d01461fe46148e1d005900d600c800d014a0084060801b00fa11d40038301066e039c53f809b0861009e006807d0b3e17fc01080190346001c145806b00ce03ac4ef8255022a02a40d2802706d6037c246401b801a03f45cc8e7f013a04e200cc00700361d240ff80350c6e184475780310092006401f80368093001c3a486371a4e4b546d484170d4e4b6a01fc01b01a2001a018c0070e92184431b90bb05da00c200cc04b003100de00381ff0c3a1d2456c8a1d00c619bc37e888903c600da01ac0bf000d00c600381ff0e920ddc3378eaf03c6118450e8349009d006e003800d0036336c218401b801a001c01780070792006c0068048803700342168bf7000604e407e800706760084060801b00fa179c0658b6f066e20dc52880c6803711bc00d803f0482190c7df401b8b3e17fc006846f000e02c401a8301066e00c410d804d25d201ec1cf801a809b0c04003804d01fe3c8201ac00d006a10c2024c11108610036003800d00261ccc3b14013801a0f240034011853205e404980f2801b004c04e800d05ea02e400886ab121a037449381c1137a17cc14086bf109e) (ReplayFast.packedGroup 6 0x604086825b059a030437085ef2819007600280270001005e00080158256032a000c019000a032c00a842d00fa01540a3800101aa04e40da80c1015e0064002842d002a000406a8139002e032c02a810708de01d402080ff0c7603bc0af815d0326121c0224017803200140658055028e0054216807d02c6000406a8139036a03c406080a5039a041200ac00501960054052807d00aa051c00e8003002e03044658023817a208a00bc60f0716003400b401d800a00042164015800a10b400a80cb000201f402a814700f601a44348bc7003a2d1a00ac0050112051c216807d002a000c0008629105e2f1c2e3801d82ce17bc07980c080330184002c0050d6a006402685f3004600c200cc6b5003a001400c805d00aa00dc2fb803080470064063801d02e6050c20e803d02bd007600280190d6a012c2f285ed009a015401840178612008a006c09903021ec40ba4005800a006408383910d6a006400286d5003a041c0068047004a005c01a88c9005e060408f40178d6a0094058800d003200140238063003a013c02c827f00963f3405183db002e00e2017c01902b20e3407f801d009e016413f80050daa041c464846f00ea0604068825b091e1afc2758851185202a2012c6b50032003402a802f02b203fc01280330069009600c800d00aa00bc0ac838d0d6a012c002804700c600c400e8025009e12dc0518b491d7600dc1c7860f266100ce00e804f00ea03a4055402f80320014023801d0daa003c083811f013200bc039814a805f1b5408382c2801b006409580058d6a00fc00e800d02da0014090802f011e024c35f884b009900be35a801d000a0484031800d00ba00dc0b6803f009e00640a48031003e00bc02686bf109e211c4288b910fce29443cc803b01722e2470c80db13ae1df43eb8775101a42640248033014600d4029853c806700dc0278031003e036408b809c805f00640a480f9020e17e447481110086014404c808d026216dc27b40058d6a003402e801d02da013c036811b000a016435f884f0f56028400286b5001a0074036811b02da1afc4238a510032039c01f805915ae1e2c4288799109e1eac02e8037009e00c400f85f911d20444021810f013e026c03a81b1006a0cf444640058d6a0074006806d02360064073805d0009003635a803f003a013c025800d00b209fc017804d0066018c049889b134a12fc01cc0e3006100ce006802f00d61ad4026801d009e016413f804b007e006401c803300be019c01a8fcd14a64442033c01d0032041c03a804101fe03bc098818100ca021c06480be80cb041c03a80ff01de04c40c0846f00ca01048aa837d01c2081a02fc183010a059401b807527b200d201cc02f003a1ad4027800d00b209fc00c805f02e200e401b852700e1017e35a801d009e003402c827f012a00fa017c02f003a1ad4027800d00b209fc025803f00f200cc0da8037182212fc422884f108e00d45028a5104f21712019c6b5007e007406880490d7e294c99e402f8d6a003402c804b007e00cc031915b005d00ce00c8055001a1ad402c803f003a013c03d80351f9a213c4238a0514a203740da805e801b1ad400e80190292046c018803f009e0034031802f105628143d78c8d109e020411d80cd0359003635a803f006602cc00e80190292046c04580fb01f2012c187815700ce062401a800d01da211401b408b8d6a007400c8149023600fc027802f140a213c0408c1101a205c401b40338d6a007400c8149023600fc0198079011603ec2988100806700cc00c4095805e03445264053803203e4083828900ea0104077837d02621f340bd40518bf20444474804302ae041c029923102160b5c07b805102d5023e00e8019020e17e402a88e90222053c0ac80430132043203fd1f318b1019e00e801901f2052409e8157031a01940c4812304060cfc033814c80eb11bc0bc812280cb0104077815480ab031c308819506861ec404c815e80670c2403a818f0302008e03f848e8013041c07c8157027a0c3c54780df0011007600c8107003a1ad40268033004617cc02a803080671ad400c818b025a00cc032803500b2018c047884714a23b6401f8095009603160838390812b019404786b5006a04a404a803080cb0194019c6b5006604a4018408f8d6a00d4096818b022a023a04ad1c5032d023e35f8103096600da032c019012a001a019c12d0d6a016400e804d03d2062c08a80c50032041c00782ff00ca012c189803500661afc097808e8067024c01f884710a629443b58a9b0065019635a812d007e018c00e804d134a0162019c06300b200fc0498cd3160204640198344804700741f58023024a03d202ac06500a901fe1a5834702be03bc0214075820e0bfc18486b2803b006400e813f0d6a0064083807f003a011c0c8815100ea012a0a8c01d001e1ad40c880350092147c0a88019020e01fc01885ed1d72065e0818036832300640838191003901d63dd824880db01d4036407780ee01b20cac27b00d9064e47c806c83230c54036403d807a01b208fc11f00d904de09b806c800f001c036418f87f601b20c6c3a500d9015602a806c83170dfc03640f781ee01b20c4c87d00d9061e7b5806c830706ac0364089811201b20c0d41b00d905fe89f806c82fb3d04036417b9e3e01b20bccdff00d9027e04f923482eb)) (q (ReplayFast.packedGroup 5 0x60058001000a00240018007085a2fdc02e80c1005a051c2fa800d02662b04034400d80020014004842d17ee047400c800100060014005842d17ee003406a813901d6032c792870517120294181851d08de029c25183ab282500360008005001200342168bf7000e004a006c001000a002c00480030196041c17f8313014a05240a3833b000e04242168bf700ba058c060809102da17d40378d05003e028c134826f03d60c2c417877d0f2a1e8c06c816f01ad001e0058005000200240018007026601b40a3842d17ee017406085f500b62e3a003c0cb001e04f4547830f01f2058c003400b80020014001800d021201f43248011028e008409480c10122179c00580a5039a028c061400b800a000c0008019001601f400881470042030417381390bce1924015846f0a92128c1c7802316f1004e0dc826e802300640008005000600ac00880830265003600680010032000c002807d085a193c00980c10bce0044099802b002a051c0f493b1057633d441d80a50a3a2f1c03f40158032000c002807d0026030421882e7027202140b4816508ea026479f4013801a00040018005002601f42168011026600840b8814700120c9405280650861004e0018019000a04e403e842d0c9e00440998183028e05dc0f4800901aa33dc052807b0861004600a800a801b0014013400b800a000400c800300fa002c06085e7085a193c015800c801f00140098430801700040028003003201f4216864f0056002c0bb800d80462d1a005c0010041002600081610031000e000800501f9000600280030036001400085f90222000c03a80a500220024099805d018210b4298800d02123b6443487f90016025c048400d802200042fc811100063c0403a800911d2010c006859f08ea05142478385016a049c2db815f01a5000e00280010bf2017400b800f0cb22f8c1c78003003a11bc0be8667086100760028019027202940ee8185015a125a001c0050005005e0028019001204e4099842d002e04240088c1f0a46039200bc019000a10b4004813902660004474859f026a11d4359801109de148c069813b026e2054048816d17410046089800080130014000805d0bf20034474815b00ae10b40c3810908ea044402180b70052004408980eb0122002405280a309162bec06784308013000402e85f900ae044c0a080bb00a2034a003c00905f9000e02a843080030014000801b000a006400b81330002003c03e813909de000c05281dd02761fdc40a8fd10182040c00281dd027202440a98ba08007001400c8001001e04e42778017000601f42378007012201dc00e8431020e01540bf8147029e) (ReplayFast.packedGroup 0 0x400580c50195)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h106 h108 h114 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1210,(R u6 Z1918 6),Z2678⟩,⟨⟨Z421,Z3914,Z421,Z421⟩,Z1395,(R u106 Z2148 106),(R Z2885 u64 64)⟩,⟨⟨Z618,Z4023,Z618,Z618⟩,Z1533,Z2359,Z3231⟩,⟨⟨Z786,Z4105,Z786,Z786⟩,(R u114 Z1722 114),Z2463,Z3384⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3784,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1303,Z1952,Z2698⟩,⟨⟨Z481,(R Z3952 u29 29),Z481,Z481⟩,Z1417,Z2214,Z2909⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1571,Z2384,Z3257⟩,⟨⟨(R Z950 u81 81),Z4137,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1777,(R u121 (R u114 Z2522 114) 121),Z3470⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3831,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1349,(R u71 Z2002 71),(R u114 Z2796 114)⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R Z1475 u85 85),Z2276,Z3096⟩,⟨⟨(R u7 Z700 7),(R Z4063 u29 29),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1609 u64 64),Z2410,Z3301⟩,⟨⟨Z999,Z4166,Z999,Z999⟩,Z1821,(R (R u114 Z2593 114) u122 122),Z3578⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1379,Z2051,Z2841⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,Z1512,Z2324,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z749,(R Z4084 u29 29),Z749,Z749⟩,Z1635,Z2430,Z3320⟩,⟨(R u71 Z1155 71),(R u53 Z1860 53),(R Z2646 u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1246 121),(R u6 Z1924 6),Z2682⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,Z1405,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2890⟩,⟨⟨(R Z627 u69 69),Z4029,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1544,Z2363,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z882,Z4111,Z882,Z882⟩,(R u114 Z1731 114),Z2470,Z3390⟩⟩,⟨⟨⟨Z190,Z3791,Z190,Z190⟩,Z1312,(R u7 Z1971 7),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z501,Z3962,Z501,Z501⟩,Z1421,(R (R Z2221 u108 108) u123 123),(R u121 Z2940 121)⟩,⟨⟨(R u70 Z670 70),Z4048,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1576,Z2388,(R Z3262 u123 123)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4143,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1784,(R u114 Z2571 114),Z3510⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3859,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1359,Z2011,(R u53 Z2807 53)⟩,⟨⟨Z533,(R Z3988 u29 29),Z533,Z533⟩,(R Z1479 u85 85),(R (R Z2302 u41 41) u61 61),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4068,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1614,Z2414,Z3305⟩,⟨Z1003,Z1825,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1383,Z2061,(R Z2854 u117 117)⟩,⟨⟨Z567,Z4010,Z567,Z567⟩,Z1517,Z2328,Z3192⟩,⟨⟨Z758,(R Z4089 u29 29),Z758,Z758⟩,Z1639,Z2434,Z3337⟩,⟨Z1181,Z1883,Z2654,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3757,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1258 121),(R u70 Z1940 70),(R u114 Z2686 114)⟩,⟨⟨(R u106 Z457 106),Z3936,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1409,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2896⟩,⟨⟨(R u6 Z635 6),Z4033,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1562,(R u106 Z2368 106),Z3240⟩,⟨⟨(R Z892 u81 81),Z4126,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1751,Z2477,Z3432⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3806,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1320 u122 122),(R u7 Z1978 7),(R u53 Z2761 53)⟩,⟨⟨Z507,Z3974,Z507,Z507⟩,Z1425,Z2230,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z677 70),Z4053,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1582,Z2394,Z3293⟩,⟨⟨(R Z977 u18 18),Z4154,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1795,(R u114 Z2579 114),Z3545⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3863,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1371 u123 123),Z2022,Z2814⟩,⟨⟨Z548,Z3992,Z548,Z548⟩,Z1494,Z2306,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z723 71),Z4074,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1620,Z2419,Z3309⟩,⟨(R u70 Z1100 70),Z1837,Z2626,Z3618⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1387,(R u121 (R u106 Z2096 106) 121),Z2859⟩,⟨⟨(R Z578 u108 108),Z4014,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1522,Z2333,Z3200⟩,⟨⟨Z769,Z4094,Z769,Z769⟩,(R u65 Z1679 65),Z2446,Z3352⟩,⟨Z1193,(R (R Z1902 u69 69) u117 117),Z2664,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1290 u18 18) u25 25),(R u70 Z1947 70),Z2690⟩,⟨⟨(R u106 Z466 106),Z3944,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1413,(R (R Z2193 u41 41) u59 59),Z2904⟩,⟨⟨(R u6 Z647 6),Z4038,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1566,(R u106 Z2374 106),Z3247⟩,⟨⟨Z942,Z4131,Z942,Z942⟩,(R (R Z1772 u3 3) u33 33),Z2485,Z3437⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3827,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1994 71),(R u114 Z2791 114)⟩,⟨⟨Z516,Z3980,Z516,Z516⟩,Z1457,Z2240,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u7 Z688 7),Z4059,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1586,Z2399,Z3297⟩,⟨⟨Z986,Z4162,Z986,Z986⟩,Z1799,(R (R u114 Z2588 114) u122 122),Z3566⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2033,Z2837⟩,⟨⟨Z552,Z3998,Z552,Z552⟩,Z1508,Z2316,(R Z3155 u117 117)⟩,⟨⟨(R u71 Z730 71),(R Z4078 u29 29),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1626,Z2424,Z3313⟩,⟨(R u71 Z1142 71),(R Z1849 u108 108),(R Z2641 u123 123),Z3633⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3906,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1391,(R u121 Z2104 121),(R Z2881 u64 64)⟩,⟨⟨Z609,(R Z4018 u29 29),Z609,Z609⟩,Z1528,(R Z2354 u42 42),(R Z3207 u122 122)⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1687,(R Z2458 u64 64),Z3375⟩,⟨Z1200,(R u6 Z1909 6),(R u114 Z2674 114),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1212,(R u6 Z1920 6),Z2679⟩,⟨⟨Z433,Z3916,Z433,Z433⟩,Z1402,(R u106 Z2150 106),Z2887⟩,⟨⟨Z619,Z4024,Z619,Z619⟩,Z1534,(R u106 Z2360 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z787,Z4107,Z787,Z787⟩,(R u106 Z1724 106),Z2464,Z3385⟩⟩,⟨⟨⟨Z187,Z3786,Z187,Z187⟩,Z1306,(R u7 Z1962 7),(R u53 Z2703 53)⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,Z1418,(R (R Z2217 u108 108) u123 123),Z2910⟩,⟨⟨(R u70 Z664 70),Z4045,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1572,Z2385,(R Z3258 u123 123)⟩,⟨⟨Z951,Z4138,Z951,Z951⟩,Z1778,(R u121 Z2528 121),Z3472⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3832,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1353,(R u71 Z2003 71),(R u114 Z2797 114)⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,(R Z1476 u85 85),Z2278,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4064,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1610 u64 64),Z2411,Z3302⟩,⟨⟨Z1000,Z4167,Z1000,Z1000⟩,Z1822,Z2594,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3880,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1380,Z2054,Z2849⟩,⟨⟨Z559,Z4007,Z559,Z559⟩,Z1513,Z2325,Z3186⟩,⟨⟨Z751,(R Z4086 u29 29),Z751,Z751⟩,Z1636,Z2431,Z3328⟩,⟨(R u71 Z1156 71),(R u53 Z1866 53),Z2647,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3749,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1249 121),(R u6 Z1925 6),Z2683⟩,⟨⟨(R u106 Z451 106),Z3928,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1406,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2891⟩,⟨⟨(R Z628 u69 69),Z4030,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1553,Z2365,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u114 Z884 114),Z4112,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u114 (R u106 Z1733 106) 114),Z2471,Z3412⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3792,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2753⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,Z1422,(R Z2222 u123 123),(R u121 Z2941 121)⟩,⟨⟨(R u70 Z673 70),(R Z4049 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1578,Z2389,(R Z3263 u123 123)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4144,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1786,(R u114 Z2573 114),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3860,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1360,Z2016,(R u53 Z2808 53)⟩,⟨⟨Z535,Z3989,Z535,Z535⟩,(R Z1480 u85 85),Z2303,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u71 Z717 71),Z4069,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1617,Z2415,Z3306⟩,⟨(R u70 Z1095 70),Z1826,(R (R Z2619 u19 19) u59 59),Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3884,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1384,Z2062,(R Z2855 u117 117)⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,Z1518,Z2329,Z3194⟩,⟨⟨Z760,Z4090,Z760,Z760⟩,(R u65 Z1670 65),Z2435,Z3339⟩,⟨(R (R Z1184 u22 22) u23 23),Z1889,Z2655,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1261 121),(R u70 Z1941 70),(R u114 Z2687 114)⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,Z1410,Z2170,Z2899⟩,⟨⟨(R u6 Z638 6),(R Z4034 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1563,Z2369,Z3241⟩,⟨⟨Z929,Z4128,Z929,Z929⟩,Z1752,(R Z2482 u108 108),Z3433⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2767⟩,⟨⟨Z510,Z3976,Z510,Z510⟩,Z1426,Z2231,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4054,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1583,Z2395,Z3294⟩,⟨⟨Z978,Z4155,Z978,Z978⟩,Z1796,(R u114 Z2580 114),Z3550⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3864,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1372 u123 123),Z2023,(R u53 Z2817 53)⟩,⟨⟨Z549,Z3995,Z549,Z549⟩,Z1497,Z2309,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z726 71),Z4075,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1621,Z2420,Z3310⟩,⟨(R u70 Z1102 70),(R Z1846 u108 108),Z2627,Z3619⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,(R u121 (R u106 Z2098 106) 121),Z2860⟩,⟨⟨(R Z579 u108 108),Z4015,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1523,Z2343,Z3204⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,(R u65 Z1681 65),Z2448,Z3353⟩,⟨Z1194,(R (R Z1903 u69 69) u117 117),Z2665,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1297,(R u70 Z1949 70),Z2691⟩,⟨⟨Z468,Z3946,Z468,Z468⟩,Z1414,(R (R Z2194 u41 41) u59 59),Z2906⟩,⟨⟨(R u6 Z648 6),Z4039,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1567,Z2379,Z3251⟩,⟨⟨(R Z945 u81 81),Z4132,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1773,(R Z2486 u108 108),Z3439⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3828,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u71 Z1997 71),(R u114 Z2792 114)⟩,⟨⟨Z519,Z3981,Z519,Z519⟩,Z1460,Z2241,Z3052⟩,⟨⟨(R u7 Z691 7),Z4060,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1587,Z2401,Z3298⟩,⟨⟨Z991,Z4163,Z991,Z991⟩,Z1804,(R (R u114 Z2589 114) u122 122),Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1376,Z2034,Z2838⟩,⟨⟨Z553,Z3999,Z553,Z553⟩,Z1509,Z2317,Z3158⟩,⟨⟨(R u71 Z732 71),(R Z4080 u29 29),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1628,Z2425,Z3314⟩,⟨(R u71 Z1144 71),(R Z1850 u108 108),(R Z2642 u123 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3908,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1392,(R u121 Z2106 121),Z2882⟩,⟨⟨Z612,Z4019,Z612,Z612⟩,Z1529,(R u106 Z2356 106),(R Z3209 u122 122)⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,Z1693,(R Z2459 u64 64),Z3376⟩,⟨Z1202,(R u6 Z1912 6),(R u114 Z2675 114),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,(R u6 Z1921 6),Z2680⟩,⟨⟨(R (R (R Z446 u2 2) u9 9) u42 42),Z3920,(R (R (R Z446 u2 2) u9 9) u42 42),(R (R (R Z446 u2 2) u9 9) u42 42)⟩,Z1403,(R u106 Z2152 106),Z2888⟩,⟨⟨Z622,Z4026,Z622,Z622⟩,Z1540,(R u106 Z2361 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z789,Z4109,Z789,Z789⟩,(R u114 (R u106 Z1727 106) 114),Z2465,Z3386⟩⟩,⟨⟨⟨Z188,Z3787,Z188,Z188⟩,Z1307,(R u7 Z1967 7),(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨Z493,Z3956,Z493,Z493⟩,Z1419,(R (R Z2219 u108 108) u123 123),Z2911⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1573,Z2386,(R Z3259 u123 123)⟩,⟨⟨Z968,Z4139,Z968,Z968⟩,Z1780,(R u114 Z2568 114),Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1354,(R u71 Z2004 71),(R Z2803 u117 117)⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1477,(R (R Z2297 u41 41) u61 61),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4065,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1612 u64 64),Z2412,Z3303⟩,⟨Z1001,Z1823,(R (R Z2615 u49 49) u59 59),Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3881,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1381,Z2059,Z2850⟩,⟨⟨Z564,Z4008,Z564,Z564⟩,Z1514,Z2326,Z3187⟩,⟨⟨Z752,(R Z4087 u29 29),Z752,Z752⟩,Z1637,Z2432,Z3333⟩,⟨(R Z1158 u85 85),(R (R Z1874 u5 5) u33 33),Z2652,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3754,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R u114 Z2684 114)⟩,⟨⟨Z453,Z3932,Z453,Z453⟩,Z1407,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2894⟩,⟨⟨(R Z630 u69 69),Z4031,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1555 u23 23) u29 29),(R u106 Z2366 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u114 Z886 114),Z4123,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u114 (R u106 Z1736 106) 114),Z2475,Z3415⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3803,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1318 u122 122),(R u7 Z1974 7),(R u53 Z2755 53)⟩,⟨⟨Z504,Z3968,Z504,Z504⟩,Z1423,Z2228,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z674 70),Z4050,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1579,Z2390,Z3291⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4145,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1789,(R u114 Z2574 114),Z3514⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3861,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1365,Z2017,(R u53 Z2809 53)⟩,⟨⟨Z536,Z3990,Z536,Z536⟩,Z1481,Z2304,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z720 71),Z4071,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1618,Z2416,Z3307⟩,⟨(R u70 Z1097 70),Z1828,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3885,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1385,Z2063,(R Z2856 u117 117)⟩,⟨⟨(R Z575 u108 108),Z4012,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1519,Z2331,Z3198⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,(R u65 Z1673 65),Z2439,Z3341⟩,⟨(R (R Z1186 u22 22) u23 23),(R Z1900 u69 69),Z2656,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1263 u81 81),(R u70 Z1944 70),(R u114 Z2688 114)⟩,⟨⟨(R u106 Z460 106),Z3941,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1411,Z2179,Z2902⟩,⟨⟨(R u6 Z641 6),Z4035,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1564,Z2371,Z3245⟩,⟨⟨Z931,Z4129,Z931,Z931⟩,Z1754,(R Z2483 u108 108),Z3434⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1322,(R u71 Z1991 71),(R (R Z2779 u22 22) u50 50)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,Z1427,Z2232,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z682,Z4055,Z682,Z682⟩,Z1584,Z2396,Z3295⟩,⟨⟨Z979,Z4156,Z979,Z979⟩,Z1797,(R u114 Z2583 114),Z3563⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1373 u123 123),Z2025,(R u53 Z2820 53)⟩,⟨⟨Z550,Z3996,Z550,Z550⟩,(R (R Z1502 u22 22) u29 29),Z2311,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z727 71),Z4076,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1623,Z2421,Z3311⟩,⟨(R u70 Z1103 70),(R Z1847 u108 108),Z2630,Z3620⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3902,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1389,(R u121 (R u106 Z2100 106) 121),Z2869⟩,⟨⟨Z580,Z4016,Z580,Z580⟩,Z1525,Z2345,(R Z3205 u122 122)⟩,⟨⟨Z772,Z4098,Z772,Z772⟩,(R u65 Z1682 65),Z2450,Z3372⟩,⟨Z1196,(R (R Z1904 u69 69) u117 117),Z2666,Z3716⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z1298,(R u70 Z1950 70),Z2692⟩,⟨⟨Z474,Z3948,Z474,Z474⟩,Z1415,(R Z2195 u59 59),Z2907⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1569,Z2382,Z3252⟩,⟨⟨(R Z947 u81 81),Z4134,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1774,(R Z2487 u108 108),Z3458⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1347 u19 19) u59 59),(R u71 Z1999 71),Z2793⟩,⟨⟨Z521,Z3982,Z521,Z521⟩,Z1466,Z2242,(R u58 Z3067 58)⟩,⟨⟨(R u7 Z694 7),Z4061,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1595,Z2404,Z3299⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,Z1806,(R (R u114 Z2591 114) u122 122),Z3575⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1377,Z2045,Z2839⟩,⟨⟨Z554,Z4000,Z554,Z554⟩,Z1510,Z2320,(R u58 Z3175 58)⟩,⟨⟨Z739,(R Z4081 u29 29),Z739,Z739⟩,Z1631,Z2427,Z3315⟩,⟨(R u71 Z1146 71),(R Z1851 u108 108),(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3910,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1393,(R u121 Z2107 121),(R Z2883 u64 64)⟩,⟨⟨Z613,Z4020,Z613,Z613⟩,Z1530,Z2357,(R Z3210 u122 122)⟩,⟨⟨Z781,Z4103,Z781,Z781⟩,(R (R (R (R Z1718 u2 2) u33 33) u42 42) u50 50),(R Z2460 u64 64),Z3380⟩,⟨Z1204,(R u6 Z1914 6),(R u114 Z2676 114),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1214,(R u6 Z1923 6),Z2681⟩,⟨⟨Z448,Z3922,Z448,Z448⟩,Z1404,(R u106 Z2161 106),Z2889⟩,⟨⟨Z625,Z4028,Z625,Z625⟩,Z1541,(R u106 Z2362 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z790,Z4110,Z790,Z790⟩,(R u106 Z1730 106),Z2469,Z3388⟩⟩,⟨⟨⟨Z189,Z3789,Z189,Z189⟩,Z1309,(R u7 Z1968 7),(R u53 (R u21 Z2716 21) 53)⟩,⟨⟨(R (R Z500 u3 3) u9 9),Z3960,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1420,(R (R Z2220 u108 108) u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1575,Z2387,(R Z3260 u123 123)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4141,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,Z1783,(R u114 Z2570 114),Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3858,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1356,Z2005,Z2806⟩,⟨⟨Z532,(R Z3987 u29 29),Z532,Z532⟩,(R Z1478 u85 85),(R (R Z2299 u41 41) u61 61),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4067,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1613 u64 64),Z2413,Z3304⟩,⟨Z1002,Z1824,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3610⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1382,Z2060,(R Z2853 u117 117)⟩,⟨⟨Z565,Z4009,Z565,Z565⟩,Z1516,Z2327,Z3188⟩,⟨⟨Z755,(R Z4088 u29 29),Z755,Z755⟩,Z1638,Z2433,Z3335⟩,⟨Z1163,Z1880,Z2653,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R u114 Z2685 114)⟩,⟨⟨(R u106 Z454 106),Z3934,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1408,(R (R u106 Z2168 106) u122 122),Z2895⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,Z1561,(R u106 Z2367 106),Z3239⟩,⟨⟨(R u114 Z889 114),Z4124,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1746,Z2476,Z3422⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3805,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R Z1319 u122 122),(R u7 Z1976 7),(R u53 Z2756 53)⟩,⟨⟨Z506,Z3972,Z506,Z506⟩,Z1424,Z2229,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z676 70),Z4051,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1581,Z2392,Z3292⟩,⟨⟨(R Z976 u19 19),Z4146,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1794,(R u114 Z2577 114),Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3862,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1370 u123 123),Z2019,Z2811⟩,⟨⟨Z544,Z3991,Z544,Z544⟩,Z1493,Z2305,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z721 71),Z4073,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1619,Z2418,Z3308⟩,⟨(R u70 Z1099 70),Z1835,Z2623,Z3617⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1386,(R u121 (R u106 Z2093 106) 121),(R Z2858 u117 117)⟩,⟨⟨(R Z577 u108 108),Z4013,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1520,Z2332,Z3199⟩,⟨⟨Z763,Z4093,Z763,Z763⟩,(R u65 Z1676 65),Z2440,Z3351⟩,⟨Z1191,(R (R Z1901 u69 69) u117 117),Z2657,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1269,(R u70 Z1946 70),(R u114 Z2689 114)⟩,⟨⟨(R u106 Z463 106),Z3942,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1412,(R (R Z2191 u41 41) u59 59),Z2903⟩,⟨⟨(R u6 Z644 6),Z4036,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1565,(R u106 Z2372 106),Z3246⟩,⟨⟨Z933,Z4130,Z933,Z933⟩,(R (R Z1768 u3 3) u33 33),(R Z2484 u108 108),Z3436⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3826,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u71 Z1993 71),(R u114 Z2790 114)⟩,⟨⟨Z513,Z3979,Z513,Z513⟩,Z1455,Z2233,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z686,Z4057,Z686,Z686⟩,Z1585,Z2398,Z3296⟩,⟨⟨Z982,Z4157,Z982,Z982⟩,Z1798,(R u114 Z2586 114),Z3564⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1374 u123 123),Z2028,Z2823⟩,⟨⟨Z551,Z3997,Z551,Z551⟩,(R (R Z1506 u22 22) u29 29),Z2312,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z729 71),(R Z4077 u29 29),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1625,Z2422,Z3312⟩,⟨(R Z1105 u85 85),Z1848,Z2639,Z3632⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3904,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1390,(R u121 Z2102 121),(R Z2880 u64 64)⟩,⟨⟨Z607,Z4017,Z607,Z607⟩,Z1526,(R Z2351 u42 42),(R Z3206 u122 122)⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,(R u65 Z1685 65),(R Z2456 u64 64),Z3373⟩,⟨Z1198,Z1905,Z2667,Z3718⟩⟩⟩,⟨⟨⟨⟨Z161,Z3764,Z161,Z161⟩,Z1301,(R u70 Z1951 70),Z2693⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,Z1416,(R (R Z2196 u41 41) u59 59),Z2908⟩,⟨⟨Z656,Z4042,Z656,Z656⟩,Z1570,Z2383,Z3253⟩,⟨⟨(R Z948 u81 81),Z4136,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1775,(R u121 (R u114 Z2516 114) 121),Z3469⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),(R u71 Z2000 71),Z2794⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,Z1470,Z2243,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4062,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1601,Z2409,Z3300⟩,⟨⟨Z998,Z4165,Z998,Z998⟩,Z1820,(R (R u114 Z2592 114) u122 122),Z3577⟩⟩,⟨⟨⟨Z315,Z3876,Z315,Z315⟩,Z1378,Z2049,Z2840⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,Z1511,Z2323,(R u58 Z3177 58)⟩,⟨⟨Z746,(R Z4082 u29 29),Z746,Z746⟩,Z1634,Z2429,Z3316⟩,⟨(R u71 Z1153 71),Z1852,(R Z2645 u123 123),Z3642⟩⟩,⟨⟨⟨Z417,(R Z3912 u29 29),Z417,Z417⟩,Z1394,(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨⟨Z616,Z4022,Z616,Z616⟩,Z1531,Z2358,Z3211⟩,⟨⟨Z784,Z4104,Z784,Z784⟩,(R u106 Z1721 106),(R Z2461 u64 64),Z3382⟩,⟨Z1207,(R u6 Z1915 6),(R u114 Z2677 114),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
