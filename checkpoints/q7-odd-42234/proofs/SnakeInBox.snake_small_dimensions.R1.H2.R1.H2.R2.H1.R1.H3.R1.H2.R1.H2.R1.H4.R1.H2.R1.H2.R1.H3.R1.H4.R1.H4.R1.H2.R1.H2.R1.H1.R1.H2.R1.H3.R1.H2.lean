import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13429788193594314162220) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 3342663) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 131953610063926) (lf 855787295844155546) (lf 855787295844155546)) (lf 745555)) (node (node (lf 385055) (lf 1007735) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 3391859) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (lf 136904298930329)) (node (node (lf 87421443301523) (lf 8523849793) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 16912449541) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 123710025195679)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 101167352037526) (lf 1916945) (lf 101167352037526) (lf 101167352037526)) (lf 1053955576194228418) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 9298240007368016167084) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3375445) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95507501207548606221221916) (lf 109964048269376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1531274456747098180)) (node (node (lf 401425) (lf 1876149) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 3391869) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115557105825) (lf 16644030584) (lf 106115557105825) (lf 106115557105825)) (lf 122060556427466)) (node (node (lf 31337759301653) (lf 7584096321) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 12885426183) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 117657945423896) (lf 66524816023605) (lf 66524816023605)) (lf 14027432133) (lf 66527500738633))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 3195229) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7084401006900703232156) (lf 15705112648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122609976533143)) (node (node (lf 10403111059) (lf 13872496543862660726840) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 1089553) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 8389369933)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 16107044871) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 14966595743) (lf 3506485) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 119858042454056) (lf 101717107875993) (lf 101717107875993)) (lf 100949364644900102929465414) (lf 128108608430249))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 3424615) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 126458467762266) (lf 69823216672815) (lf 69823216672815)) (lf 6510288969)) (node (node (lf 702645114753925252) (lf 14020088513050138345532) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719399) (lf 14362001413) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 10404368998033204142098) (lf 3260687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 12482723857) (lf 31339772698647) (lf 31339772698647)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 123705863938201) (lf 3277117) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 101553901350691461298487312) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 132507057873069) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3457353) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 105565599039546) (lf 35738222026805) (lf 35738222026805)) (lf 5839151171)) (node (node (lf 1433745) (lf 1007715) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 3539315) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738221944865) (lf 131956831289446) (lf 35738221944865) (lf 35738221944865)) (lf 1117015867454455960)) (node (node (lf 118208171548823) (lf 8523751521) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 1187847) (lf 62125695672361) (lf 62125695672361)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 16643981329) (lf 35737953558581) (lf 35737953558581)) (lf 5167996997) (lf 62129454243941))) (node (node (node (lf 565253) (lf 1957999) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 3490133) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187757) (lf 125357211287616) (lf 106115557187757) (lf 106115557187757)) (lf 1531274456746983444)) (node (node (lf 1450129) (lf 8121147479) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 3359103) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305118368) (lf 122060489179290)) (node (node (lf 84626873552489231146975240) (lf 3195139) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 14362001415) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933166964745) (lf 123709890961569)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 126454038577176) (lf 35737953443865) (lf 35737953443865)) (lf 15906480325) (lf 66528037642281))) (node (node (node (lf 79791760533807327459983364) (lf 1080995317913796814) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 13422805064) (lf 35738356244535) (lf 35738356244535)) (lf 999917878962077846)) (node (node (lf 1677893651) (lf 136904768684216) (lf 1677893651) (lf 1677893651)) (node (lf 11611234469) (lf 11274616837) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 139103322218715)) (node (node (lf 6789122479188201341064) (lf 3211529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93089501971846011145191444) (lf 16912449543) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119310502125705) (lf 59930162520101)) (node (node (lf 12819095703) (lf 3424567) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 15704850472) (lf 106115288703129) (lf 106115288703129)) (lf 16040730831) (lf 136904835899593))) (node (node (node (lf 1286289) (lf 132507192074417) (lf 1286289) (lf 1286289)) (node (lf 57727112224777) (lf 3178861) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405495) (lf 138553095848026) (lf 106115691405495) (lf 106115691405495)) (lf 5973286937)) (node (node (lf 1237015) (lf 139104127525053) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 15033171973) (lf 4228243499) (lf 4228243499)) (lf 1026930679425286276) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3522835) (lf 102814874558611) (lf 102814874558611)) (node (lf 65424633159703) (lf 13422362641) (lf 65424633159703) (lf 65424633159703)) (lf 1486237360156401730) (lf 61029942616103)) (node (node (lf 8264866511433774596240) (lf 3350935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638576115739) (lf 136351522422836) (lf 34638576115739) (lf 34638576115739)) (lf 123709085573321) (lf 130857723322570)))) (node (node (node (node (lf 1597573) (lf 139104127639757) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3244363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (lf 6241853523)) (node (node (lf 1695879) (lf 811059) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 16108044400) (lf 106115691421881) (lf 106115691421881)) (lf 104576584825608357357961290)) (node (node (lf 118209782145171) (lf 8389599329) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491191824) (lf 11274616839) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118211393151171) (lf 1843297)) (node (node (lf 6241624093) (lf 3227941) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 1032209) (lf 35737953558569) (lf 35737953558569)) (lf 7315529805) (lf 66528037642343))) (node (node (node (lf 1613957) (lf 69826572574799) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3424599) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665309) (lf 136352327729216) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038939215151174)) (node (node (lf 1812111379) (lf 8523800631) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 3539327) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 6241869901)) (node (node (lf 84628054252200188107210760) (lf 3260675) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187603) (lf 15033171975) (lf 3557187603) (lf 3557187603)) (lf 99135164195684672269221896) (lf 1013431976714764448)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 94300641436780481776779288) (lf 138548666662936) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 5436465227) (lf 136904835916005))) (node (node (node (lf 7379382255801213173892) (lf 1076488969238724782) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 3375461) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956087) (lf 126458199326806) (lf 69823350956087) (lf 69823350956087)) (lf 5973401673)) (node (node (lf 1946361877) (lf 8523833435) (lf 1946361877) (lf 1946361877)) (node (lf 12685025453) (lf 12214255621) (lf 12685025453) (lf 12685025453)) (lf 6778560579) (lf 139103322218701)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 10200743953) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128106595131529) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3178809) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 11275321384) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 136905372803241))) (node (node (node (lf 1679493) (lf 132507057660081) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 3285391) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372703) (lf 15705309280) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509769)) (node (node (lf 47830836387863) (lf 8523735103) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 15435874309) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3211543) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730989123407757334) (lf 14630469649) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 120410282221763) (lf 108203214782563847118569510)) (node (node (lf 6644080675) (lf 3547567) (lf 6644080675) (lf 6644080675)) (node (lf 94905178115550791936065562) (lf 105565330604086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132505178579145) (lf 130857655943338)))) (node (node (node (node (lf 1335443) (lf 132507057823917) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 3178833) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221977629) (lf 131953878499386) (lf 35738221977629) (lf 35738221977629)) (lf 5570600981)) (node (node (lf 927837191354318982) (lf 2040037) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 3539321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691389089) (lf 136355548954736) (lf 106115691389089) (lf 106115691389089)) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 8389402689) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783081) (lf 12214255623) (lf 106114751783081) (lf 106114751783081)) (lf 7896134315035445444742) (lf 106389051217826615441096736)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 100065759117336) (lf 66524279136297) (lf 66524279136297)) (lf 14027432139) (lf 57731273269289))) (node (node (node (lf 581639) (lf 13503584177088541343790) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3359067) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138589) (lf 119860189937736) (lf 106115557138589) (lf 106115557138589)) (lf 103367511432038389123694614)) (node (node (lf 5570256915) (lf 2039929) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 1089543) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 15435874311) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485861384) (lf 6913040483)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297269) (lf 102265856147496) (lf 136901614297269) (lf 136901614297269)) (lf 5302214727) (lf 132506789404873))) (node (node (node (lf 630801) (lf 7584211025) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3506533) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148511) (lf 138552827412566) (lf 34638576148511) (lf 34638576148511)) (lf 53332287348761)) (node (node (lf 86321931657363) (lf 8389615725) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 12885426181) (lf 15906349229) (lf 15906349229)) (lf 6778626117) (lf 1135030266232520860)) (node (node (lf 50031738724379) (lf 3326221) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148056213) (lf 12080021521) (lf 12148056213) (lf 12148056213)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 106113677910169) (lf 3522875) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 109963242962996) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 9150666052579048063144))) (node (node (node (lf 918828892453732484) (lf 8892402629997261095088) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 3441009) (lf 128104447402149) (lf 128104447402149)) (node (lf 864796144299327646) (lf 15033417824) (lf 864796144299327646) (lf 864796144299327646)) (lf 119311441666201)) (node (node (lf 47832447049751) (lf 115457101795695841518534718) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 16107044869) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 105784551419033653416149022)) (node (node (lf 981871590655615122) (lf 3408153) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 15301640209) (lf 101717107859607) (lf 101717107859607)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 11476967587) (lf 3162439) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (lf 8855378520966094717072) (lf 62129722662957))))) (node (node (node (node (node (lf 286725) (lf 132507057873125) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 3375433) (lf 55528088969251) (lf 55528088969251)) (node (lf 103366643761306) (lf 136351656640566) (lf 103366643761306) (lf 103366643761306)) (lf 680003)) (node (node (lf 647215) (lf 974947) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 3424627) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356260913) (lf 138553766936676) (lf 35738356260913) (lf 35738356260913)) (lf 136903761928345)) (node (node (lf 100615582834835) (lf 8523817073) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 16912523388) (lf 16040583343) (lf 16040583343)) (lf 98531217821735768159698950) (lf 123710025162959)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 1917073) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173398212802) (lf 127558852591782))) (node (node (node (lf 73733) (lf 8855504637150434525356) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3391829) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714830349899919622172) (lf 117660629778496) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1531274456747098132)) (node (node (lf 663569) (lf 138555109966004) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 3416479) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115288670369) (lf 16912466044) (lf 106115288670369) (lf 106115288670369)) (lf 999920078253801626)) (node (node (lf 31338296188951) (lf 14167666970339222224960) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607917) (lf 12886007872) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 123710025179297)) (node (node (lf 14832345237) (lf 3506473) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 119856968712216) (lf 31339638497305) (lf 31339638497305)) (lf 14832771277) (lf 66527500738601))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3277149) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298010295745849426076) (lf 131954818023496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060287959238)) (node (node (lf 84672462880915) (lf 16712016089) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 1187973) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 8389369885)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 16107233392) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035271) (lf 1876069)) (node (node (lf 10671579287) (lf 3522869) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (lf 14027448523) (lf 136905372803301))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 3457383) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672799) (lf 15705260122) (lf 69823216672799) (lf 69823216672799)) (lf 8120967257)) (node (node (lf 810731505810817156) (lf 16980484317) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228259887) (lf 14362386518) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 87421711769747) (lf 3293455) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680279) (lf 12483436602) (lf 34638307680279) (lf 34638307680279)) (lf 1663051) (lf 1892455)) (node (node (lf 123708011454621) (lf 3309885) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 126455917625396) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639781) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3490121) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311931) (lf 109963645616186) (lf 68723839311931) (lf 68723839311931)) (lf 5839151123)) (node (node (lf 1695889) (lf 1007699) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362575905) (lf 136354877866086) (lf 4362575905) (lf 4362575905)) (lf 1794139)) (node (node (lf 118209782161559) (lf 8523751489) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 1187975) (lf 62126769446953) (lf 62126769446953)) (lf 118211393167559) (lf 1008928926708908190)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 16644186232) (lf 31339772813353) (lf 31339772813353)) (lf 7315497035) (lf 66527500755045))) (node (node (node (lf 1122437) (lf 69826572574823) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3539285) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 126456722931776) (lf 106115557187741) (lf 106115557187741)) (lf 1761367)) (node (node (lf 1712273) (lf 8121147447) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305052832) (lf 1810525)) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3691421747) (lf 14362402902) (lf 3691421747) (lf 3691421747)) (lf 57729259986953) (lf 123709890896033)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 15704719384) (lf 66524816023593) (lf 66524816023593)) (lf 15906611405) (lf 62129453998121))) (node (node (node (lf 79791760605864921497911300) (lf 1080995317913796782) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 3342687) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956091) (lf 119861129461846) (lf 69823350956091) (lf 69823350956091)) (lf 122060220711062)) (node (node (lf 1946329107) (lf 8523849851) (lf 1946329107) (lf 1946329107)) (node (lf 12684992683) (lf 11275378728) (lf 12684992683) (lf 12684992683)) (lf 4899512387) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 16912539772) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107132035269) (lf 55531981545509)) (node (node (lf 14966579351) (lf 3473719) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 131952670539816) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 136904835899561))) (node (node (node (lf 1417361) (lf 132507191877809) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3244397) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405487) (lf 14630764634) (lf 106115691405487) (lf 106115691405487)) (lf 8120901657)) (node (node (lf 30238247673875) (lf 139104060407996) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 15033475168) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3178773) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407855654) (lf 13422960712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 113813212455107) (lf 108203214782563847118798918)) (node (node (lf 8265006124671624773776) (lf 3408193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 32439015923739) (lf 138550545711156) (lf 32439015923739) (lf 32439015923739)) (lf 132505178595529) (lf 130857723322538)))) (node (node (node (node (lf 1204359) (lf 139104127639725) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3260747) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860077) (lf 125356808634426) (lf 68723570860077) (lf 68723570860077)) (lf 5973368901)) (node (node (lf 1433759) (lf 679987) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691421873) (lf 16644915320) (lf 106115691421873) (lf 106115691421873)) (lf 104576584825608357357961242)) (node (node (lf 118209782210711) (lf 8389599297) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 11275395112) (lf 97318524526761) (lf 97318524526761)) (lf 127007486173379) (lf 6510321745)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558553) (lf 1187966) (lf 35737953558553) (lf 35737953558553)) (lf 6241755205) (lf 62129454243913))) (node (node (node (lf 73735) (lf 69826572574767) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3473751) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021037) (lf 138551351017536) (lf 139100906021037) (lf 139100906021037)) (lf 103367511432038939215151126)) (node (node (lf 3422724115) (lf 7986798679) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 3211649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 8389369947)) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959873587) (lf 15033491552) (lf 3959873587) (lf 3959873587)) (lf 99135754491495030974873608) (lf 1013431976714698912)) (node (node (lf 6375596059) (lf 3211569) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 10201579544) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 128108608659657))) (node (node (node (lf 7379454313395251101828) (lf 1974385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 3391845) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956079) (lf 15705227350) (lf 69823350956079) (lf 69823350956079)) (lf 8120901719)) (node (node (lf 3556974613) (lf 8523833403) (lf 3556974613) (lf 3556974613)) (node (lf 15906250925) (lf 12214902838) (lf 15906250925) (lf 15906250925)) (lf 5167980613) (lf 139103322218653)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 10201735192) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107668971721) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3359035) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 132506789159081))) (node (node (node (lf 1417373) (lf 132506789224625) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3309935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 105015911309487) (lf 131956428636256) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930391)) (node (node (lf 47832447000599) (lf 8523604031) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 15436128358) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3227927) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730988573316399126) (lf 14630920282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 129206375243971) (lf 108203214782563297027211302)) (node (node (lf 3422871587) (lf 3490115) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124557991190806554) (lf 109963377180726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506252353741) (lf 1941613)))) (node (node (node (node (lf 1597587) (lf 139104396091597) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 3211601) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311925) (lf 136351925076026) (lf 68723839311925) (lf 68723839311925)) (lf 6241853509)) (node (node (lf 1187857) (lf 2039989) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 3187075) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 106115691323553) (lf 138554572243056) (lf 106115691323553) (lf 106115691323553)) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 8121098337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 12214919222) (lf 132503030849705) (lf 132503030849705)) (lf 8486430125394151096454) (lf 123710025212121)) (node (node (lf 10805813397) (lf 3260711) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 102264782405656) (lf 66524279136281) (lf 66524279136281)) (lf 13758980293) (lf 66528037642341))) (node (node (node (lf 1122439) (lf 132507192090855) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3391835) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472885) (lf 123158724870216) (lf 139101174472885) (lf 139101174472885)) (lf 122610110881991)) (node (node (lf 82814444134824463330082835) (lf 8121147497) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 1106053) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 6510321741)) (node (node (lf 101715631349911) (lf 3416479) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 15436144742) (lf 3959840787) (lf 3959840787)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 10805829787) (lf 3391797) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719529) (lf 105564391079976) (lf 106115288719529) (lf 106115288719529)) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 237573) (lf 7584210993) (lf 237573) (lf 237573)) (node (lf 8486322024707362447494) (lf 3539301) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705591) (lf 14362329174) (lf 69823216705591) (lf 69823216705591)) (lf 66526426882121)) (node (node (lf 99516071190675) (lf 8389501021) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 12885991488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 1135028616763637916)) (node (node (lf 50031738740763) (lf 3162383) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 12080783412) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560226109437932765320) (lf 15638241477)) (node (node (lf 123705863954585) (lf 3178813) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084382990303170461848) (lf 117659824472116) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192783) (lf 8855486620552901755048))) (node (node (node (lf 253969) (lf 1085498367919390896) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 3457393) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144299262110) (lf 126459138850916) (lf 864796144299262110) (lf 864796144299262110)) (lf 136903762043033)) (node (node (lf 84022336846697872777953286) (lf 8523849849) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 16107217008) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 105785658228184424664121374)) (node (node (lf 981886983952629915) (lf 3473689) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 15302008932) (lf 105015642742935) (lf 105015642742935)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3211591) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 125356540198966) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609906966672) (lf 68726792429645))))) (node (node (node (node (node (lf 548869) (lf 139104396091627) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 3408201) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466155389082) (lf 138550679928886) (lf 104466155389082) (lf 104466155389082)) (lf 679955)) (node (node (lf 9961593105864873607174) (lf 974931) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 3473779) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356162593) (lf 15301853284) (lf 35738356162593) (lf 35738356162593)) (lf 1008925627905540248)) (node (node (lf 118207768879251) (lf 8523817057) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 1032197) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 123710025162911)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 104465886920854) (lf 16107044881) (lf 104465886920854) (lf 104465886920854)) (lf 1679437) (lf 130857387475110))) (node (node (node (lf 172037) (lf 9298226494919463764140) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3424597) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95509714830349899516968988) (lf 119859653066816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1531272257321074708)) (node (node (lf 1187977) (lf 8523817079) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 3441021) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 122060556427418)) (node (node (lf 48930482233367) (lf 3162371) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607913) (lf 13422362631) (lf 132504104607913) (lf 132504104607913)) (lf 48933703852103) (lf 123710025113761)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 123155503644696) (lf 66524279119913) (lf 66524279119913)) (lf 15906513101) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 131407411994831) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 3342685) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808193998979228) (lf 136352864600136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060287959190)) (node (node (lf 1220629) (lf 16712016057) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 10200743941) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 16643981319) (lf 31339638464533) (lf 31339638464533)) (lf 114912455614601) (lf 57731139264549)) (node (node (lf 12819095707) (lf 3359031) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 125355600674856) (lf 136901614297241) (lf 136901614297241)) (lf 14027448519) (lf 132506789388489))) (node (node (node (lf 630829) (lf 132507192107185) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 3506535) (lf 57727649128487) (lf 57727649128487)) (node (lf 96114251527134608856825886) (lf 131956025983066) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510288921)) (node (node (lf 810733704834072708) (lf 16980484285) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449485359) (lf 14630469637) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3326223) (lf 102815008792731) (lf 102815008792731)) (node (lf 30239992635415) (lf 12885426193) (lf 30239992635415) (lf 30239992635415)) (lf 1486230763086635074) (lf 57731273482311)) (node (node (lf 123708011454617) (lf 3244351) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064487963) (lf 15704948788) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573325) (lf 130307900137643)))) (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3162443) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504365) (lf 117660227125306) (lf 33539064504365) (lf 33539064504365)) (lf 6107586627)) (node (node (lf 1302663) (lf 1007667) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362477601) (lf 138553901154406) (lf 4362477601) (lf 4362477601)) (lf 51133398278171)) (node (node (lf 100615985488019) (lf 8523620417) (lf 100615985488019) (lf 100615985488019)) (node (lf 91880723694654925561987088) (lf 10200743943) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486189767) (lf 1008928926440472734)) (node (node (lf 4093878293) (lf 3244321) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 16912449553) (lf 31339772813337) (lf 31339772813337)) (lf 5436448837) (lf 57731273498697))) (node (node (node (lf 1220741) (lf 62129856897103) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3359063) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472891) (lf 15705047104) (lf 139101174472891) (lf 139101174472891)) (lf 48934106488855)) (node (node (lf 1204243) (lf 8523800679) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 3408255) (lf 129205167022243) (lf 129205167022243)) (lf 869299194036617376) (lf 6510321755)) (node (node (lf 84628054252200188107210772) (lf 3227907) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959857203) (lf 14630469639) (lf 3959857203) (lf 3959857203)) (lf 57729259970569) (lf 123709622460577)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 131951596797976) (lf 66524816023577) (lf 66524816023577)) (lf 8707854109071898132676) (lf 66527500509225))) (node (node (node (lf 110512261243017) (lf 1080995317913600174) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 3408225) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211759) (lf 123159664394326) (lf 35738356211759) (lf 35738356211759)) (lf 1777753)) (node (node (lf 3556941843) (lf 8389615707) (lf 3556941843) (lf 3556941843)) (node (lf 15906218155) (lf 12080021509) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 7969822190145161576596) (lf 3326217) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 1032199) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 114912455598217) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3506487) (lf 14966841503) (lf 14966841503)) (node (lf 101716973658265) (lf 136350717116456) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 128108474212521))) (node (node (node (lf 1679505) (lf 132507057856721) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3309933) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405471) (lf 125359358771296) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769369)) (node (node (lf 47830433718291) (lf 8523833455) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 15301640197) (lf 7449468967) (lf 7449468967)) (lf 1026932878649892996) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3277077) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855638) (lf 14362001425) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410416455883) (lf 108203214782563847118798886)) (node (node (lf 2617548835) (lf 3473729) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665770) (lf 12080627764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353743) (lf 1071986469458493610)))) (node (node (node (node (lf 1335431) (lf 139104396091621) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3342667) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 126456320278586) (lf 68723570860061) (lf 68723570860061)) (lf 5973368853)) (node (node (lf 1695903) (lf 13651140118577370775602) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691421857) (lf 16913350780) (lf 106115691421857) (lf 106115691421857)) (lf 104576584816600607743361050)) (node (node (lf 6715326495144419672198) (lf 8389533793) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 12080021511) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023607) (lf 92369177608216) (lf 66524816023607) (lf 66524816023607)) (lf 7315497029) (lf 66527500755017))) (node (node (node (lf 188423) (lf 69826438291535) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3490135) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021021) (lf 12885934144) (lf 139100906021021) (lf 139100906021021)) (lf 103367511405016791359471638)) (node (node (lf 1812127763) (lf 7986798647) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 57349) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 6241869853)) (node (node (lf 88520954929301) (lf 3293443) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 15301640199) (lf 3691405347) (lf 3691405347)) (lf 99135754527523827993837576) (lf 1013431976446263456)) (node (node (lf 4228112407) (lf 3244337) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974313) (lf 98967321215016) (lf 101717107974313) (lf 101717107974313)) (lf 6376005711) (lf 128108608659625))) (node (node (node (lf 237585) (lf 7584211053) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 3424613) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956063) (lf 131955757547606) (lf 69823350956063) (lf 69823350956063)) (lf 5973401625)) (node (node (lf 3557007381) (lf 8255135803) (lf 3557007381) (lf 3557007381)) (node (lf 12684992677) (lf 12482723845) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 1135030266232520908)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 12416622757) (lf 11274616849) (lf 12416622757) (lf 12416622757)) (lf 128107132035209) (lf 13134550210374361710628)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 102266661453876) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 136904835670185))) (node (node (node (lf 1679517) (lf 1085498367919587536) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3342703) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105015911309471) (lf 136354475212896) (lf 105015911309471) (lf 105015911309471)) (lf 123709622509721)) (node (node (lf 47830836371475) (lf 69827243663423) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 1916933) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3277079) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 15033171985) (lf 105015777091751) (lf 105015777091751)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 6644129827) (lf 3178821) (lf 6644129827) (lf 6644129827)) (node (lf 105016045559979) (lf 117659958689846) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353737) (lf 68727060930661)))) (node (node (node (node (lf 1597603) (lf 139104396091565) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 3244369) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (lf 5973254165)) (node (node (lf 139273) (lf 2072805) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115557171377) (lf 16107159664) (lf 106115557171377) (lf 106115557171377)) (lf 121510733373595)) (node (node (lf 1253401) (lf 8121098305) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 12482723847) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489772093574) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3375401) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 105563317338136) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 62129454227529))) (node (node (node (lf 1237127) (lf 132507192090831) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3440987) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472877) (lf 125357748158536) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881943)) (node (node (lf 10134659219) (lf 8121147481) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 139269) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 8389402717)) (node (node (lf 101715094462601) (lf 3449251) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 1916935) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 10805829783) (lf 3424565) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719513) (lf 109962437656616) (lf 106115288719513) (lf 106115288719513)) (lf 7449731143) (lf 136904835915977))) (node (node (node (lf 368645) (lf 7584194641) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 3359079) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (lf 48934106505241)) (node (node (lf 99516339626131) (lf 8389500989) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 13422362629) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 1135030266232406172)) (node (node (lf 50031738707987) (lf 3211535) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 12214255633) (lf 1499191) (lf 1499191)) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 123708011454623) (lf 3195197) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150418326558640242840) (lf 119858847760436) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62127843418185) (lf 9150634525732254580904))) (node (node (node (lf 385041) (lf 1085498367650955440) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 3482023) (lf 97318121824393) (lf 97318121824393)) (node (lf 864796144030826654) (lf 15705342052) (lf 864796144030826654) (lf 864796144030826654)) (lf 136904298930377)) (node (node (lf 84023517438318590189256710) (lf 8523849841) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 16643981317) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 123710025195735)) (node (node (lf 981886983818403986) (lf 3490073) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954168998) (lf 15435874321) (lf 104465954168998) (lf 104465954168998)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 93469629776035) (lf 3227975) (lf 93469629776035) (lf 93469629776035)) (node (lf 104466222637226) (lf 126456051843126) (lf 104466222637226) (lf 104466222637226)) (lf 8855446076609906933904) (lf 68726792429613))))) (node (node (node (node (node (lf 286739) (lf 132507057873101) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 12214845494) (lf 1548349) (lf 1548349)) (lf 6107619411)) (node (node (lf 1302673) (lf 974899) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 3506547) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362592289) (lf 15705358438) (lf 4362592289) (lf 4362592289)) (lf 1117012018962432152)) (node (node (lf 100615985504407) (lf 8523817025) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 1089662) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3277083) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 16107315312) (lf 1515577) (lf 1515577)) (lf 5436448843) (lf 1908841))) (node (node (node (lf 303109) (lf 9298240007367613317292) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3473749) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (lf 1531274456344330260)) (node (node (lf 1319057) (lf 8121147495) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 3473789) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118384) (lf 120960977551514)) (node (node (lf 48932092846103) (lf 3187075) (lf 48932092846103) (lf 48932092846103)) (node (lf 7084346957107568115856) (lf 13422878792) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453641) (lf 123709890961617)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 125354526933016) (lf 66524279119897) (lf 66524279119897)) (lf 14832738501) (lf 66528037642313))) (node (node (node (lf 79790579942186610048679940) (lf 131407411994799) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 3277151) (lf 127004935774371) (lf 127004935774371)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (lf 118761685827734)) (node (node (lf 29138736029715) (lf 16711884985) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 10201636888) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 119307817394313) (lf 3178761) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661720085) (lf 16644104312) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906183) (lf 59930162520133)) (node (node (lf 14966579355) (lf 3408183) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703145) (lf 126455112319016) (lf 106115288703145) (lf 106115288703145)) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 9887797121271134814212) (lf 132507192074449) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 3539303) (lf 31338833174537) (lf 31338833174537)) (node (lf 96114251527134608588390430) (lf 136354072559706) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8120901705)) (node (node (lf 810733705035423876) (lf 16980353213) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3154468903) (lf 14630821978) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3490067) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 12886089792) (lf 34638307581975) (lf 34638307581975)) (lf 1486237360290627659) (lf 61029942616135)) (node (node (lf 7084274890716363292816) (lf 3277119) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064422427) (lf 131953475846196) (lf 33539064422427) (lf 33539064422427)) (lf 132505178595533) (lf 131407411765419)))) (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3195211) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 119859250413626) (lf 33539064504349) (lf 33539064504349)) (lf 6107586579)) (node (node (lf 1433735) (lf 811091) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96716463925156082222497824) (lf 15436071014) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 52232909905947)) (node (node (lf 118208171532435) (lf 8389599345) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 10201653272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023060679) (lf 1004422578034032798)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 16912621692) (lf 66524279136309) (lf 66524279136309)) (lf 6241787981) (lf 57731273498665))) (node (node (node (lf 1351813) (lf 62129856897071) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3408215) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 131954281152576) (lf 103916399665325) (lf 103916399665325)) (lf 47834326425623)) (node (node (lf 1543675923) (lf 8523800663) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 3441023) (lf 837765199746654370) (lf 837765199746654370)) (lf 869298094524989600) (lf 53332555816989)) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187619) (lf 14630838362) (lf 3557187619) (lf 3557187619)) (lf 99135754527527676485877828) (lf 1013431976714764496)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 136349643374616) (lf 66524279021593) (lf 66524279021593)) (lf 1695823) (lf 132506789404901))) (node (node (node (lf 6198790635083801870468) (lf 1080995317645164718) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 3514795) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356211743) (lf 125358687682646) (lf 35738356211743) (lf 35738356211743)) (lf 6510288983)) (node (node (lf 29139004497941) (lf 8389615675) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 12080685108) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 139103053766813)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 1106046) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3522871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280873) (lf 138549740404776) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 136905372803273))) (node (node (node (lf 1286277) (lf 132507057856689) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3342701) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691372719) (lf 126458870415456) (lf 106115691372719) (lf 106115691372719)) (lf 66526426767385)) (node (node (lf 30238650343447) (lf 8523735135) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 15301910628) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3162391) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 14362484822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 129206509478091) (lf 108203214755541699262988326)) (node (node (lf 2885984291) (lf 3522881) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709085556937) (lf 129758144315562)))) (node (node (node (node (lf 1597575) (lf 132507057823949) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3359055) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977645) (lf 15704997946) (lf 35738221977645) (lf 35738221977645)) (lf 6241804357)) (node (node (lf 1695919) (lf 2072825) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 1917054) (lf 106115691389105) (lf 106115691389105)) (lf 104576584825607806998102042)) (node (node (lf 7895918115861830975622) (lf 8389533761) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 12080701492) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 6510321697)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 98966247473176) (lf 31339772715033) (lf 31339772715033)) (lf 7315628109) (lf 66527500754985))) (node (node (node (lf 319495) (lf 69826438291503) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3539287) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138605) (lf 117661166649416) (lf 106115557138605) (lf 106115557138605)) (lf 103367511432038939215052822)) (node (node (lf 3422740499) (lf 7986667575) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 1105925) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 15301927012) (lf 3691405331) (lf 3691405331)) (lf 99135754527527676485877768) (lf 1013430876934635680)) (node (node (lf 6375596055) (lf 3309873) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974297) (lf 100066832859176) (lf 101717107974297) (lf 101717107974297)) (lf 7449747535) (lf 136905372803303))) (node (node (node (lf 368657) (lf 62129856946257) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3457381) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148527) (lf 136353804124246) (lf 34638576148527) (lf 34638576148527)) (lf 53332287348809)) (node (node (lf 83417800140907063963435012) (lf 2072701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 12483338298) (lf 15906218149) (lf 15906218149)) (lf 6778593349) (lf 1008927827197264028)) (node (node (lf 32437539397651) (lf 3293453) (lf 32437539397651) (lf 32437539397651)) (node (lf 103915996881045) (lf 11275477032) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 87046201075363972919820304) (lf 3440955) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184537) (lf 105565196386356) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 9150666052579048063176))) (node (node (node (lf 1679533) (lf 1085498367919587504) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3408241) (lf 97318121824421) (lf 97318121824421)) (node (lf 864796144299327662) (lf 138553498501216) (lf 864796144299327662) (lf 864796144299327662)) (lf 136903762043081)) (node (node (lf 47832446984211) (lf 69826438225983) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 1917061) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3375385) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 15033573472) (lf 105015777091735) (lf 105015777091735)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 119858981978166) (lf 105016045559963) (lf 105016045559963)) (lf 8265082710607389065360) (lf 62129722662989)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007368016167116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 12483280954) (lf 68723570810909) (lf 68723570810909)) (lf 6241689621)) (node (node (lf 270353) (lf 2072757) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 3375485) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115557171361) (lf 138555109113976) (lf 106115557171361) (lf 106115557171361)) (lf 122610245001371)) (node (node (lf 13745439023113) (lf 8120967233) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 12483354682) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 123710025212065)) (node (node (lf 14832378013) (lf 3408169) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 109961363914776) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 62129454227497))) (node (node (node (lf 1368199) (lf 132507192090799) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 3490139) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139101174472861) (lf 126457259802696) (lf 139101174472861) (lf 139101174472861)) (lf 119311441649815)) (node (node (lf 10403094675) (lf 8121147449) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 1187845) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 6510321693)) (node (node (lf 101715094446217) (lf 3482023) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579237) (lf 1917063) (lf 31339638579237) (lf 31339638579237)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 12819112095) (lf 3473717) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 136904835915945))) (node (node (node (lf 630789) (lf 111225344864161882050265136) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 3408231) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 125358956118106) (lf 69823216705567) (lf 69823216705567)) (lf 66526426882073)) (node (node (lf 99516339658901) (lf 8389369917) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 13422862408) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3244303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 12215001142) (lf 34638441930775) (lf 34638441930775)) (lf 8560262142083443769480) (lf 15369543845)) (node (node (lf 106113677893785) (lf 3244349) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405299277976) (lf 123157382692916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192777) (lf 9150666052578913616040))) (node (node (node (lf 647185) (lf 1085497268139327664) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 3359091) (lf 128105521160359) (lf 128105521160359)) (node (lf 860289795624386718) (lf 131956697071716) (lf 860289795624386718) (lf 860289795624386718)) (lf 123709622395033)) (node (node (lf 84023517546408279781031942) (lf 8523849825) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 16644087928) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 123710025195727)) (node (node (lf 981886983952621714) (lf 3522841) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465954168982) (lf 15436226662) (lf 104465954168982) (lf 104465954168982)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 1351717) (lf 3260743) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 15704965174) (lf 104466222637210) (lf 104466222637210)) (lf 712787) (lf 13429734148748914294828))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22244458945145a29746ae45698ad20e124d6c5af132a2b6424484851a6e2b341968d551556353a4d1c05b0002265c495898302be058446a8d64932b2afc55b83bf070611c4237809888cf08c40928123004e008c4548467135915a655f8ab708ea11cc04c446785c208c40798125024606c455e8ab51a9206c4233848d115215a42e0c945151a23022b4c2e10362017c02e805b157a00140008a17145a355c0b08981130e249c49989891362284c0eb8311105a15a42e0446785c2000c55a82411a862652118c2650456049409181b101d2016c01380230006000455a823115a203fc4b7897112e625d4493892b125e24cc4c189e5133627fc0af816111aa268c57e8d37159a0cb46b389b91376251449d89d3133e09d41708d451aca09041f688ad090a119a6b3c32d004e00941a74d65845634dc566832d1a8a35544a28d4f1ac7111c2428383077e2b626a2c30703a235126a7c30703a2274c1f68d45880e122456c83bf095d268e0148027004a008c0018ab513462214453824105c209d44cf8d359276288c31249a3804e008c4d182331a6a26b613a8349869226824d1cae1045600a40138023000a000c55a8af104820a6404182e115ba140c13a85351416268a118cae10456049409181b1157a00a40118005156a0d9411a823115e226b457e8d3115ba352c49d8a051a89352e0138025137635061a78d3a935b06c40918125045608c41b482351a962bc4570829915ba26b455e8ab51a91282e4a08a0a935b0da4092812307d734cc5048349927e2a5446042998052009c01289ad0a1e2a3c49d8a2314a6189444787551a81099611582e704ca353c11a82990f1e1e5c576889915f90a6656881b105320f9c1f58125024603a40138025004609d44cf89a1127624fc4dd8a9506922b3469b8afd1ac3229c4604d5d89fa18c42df876a9a9f09940d882e700ba000c55a8d5d1a9d357e5188a93155d3576578822b024a048c079836915c2352c6ac8afd1a622b743d28d5b91322bb26acc7870f5a354e56e8d518a1e1e0a6a5cae115e22af401480270046001455a82751342268c49f8941152a282c4d68add1a8b34cc29a80850a0634f64af89fd951627f24d6cd311aa509960d882e705320f9c1f5822b024a048c074805d00b62af40018001156a09944d681611a7a2b446a58ae11aa222cc6aa8945145a355c0428d4512b9355e45986070dd613f43184d55804e00944dc8a8d06922b3469b8d5391822bf269cc3b31a713546173805d00062ad46a7c2411a8a265a6a6c4ef0f05352e173805d0006000455a862b01fe25c46a2c92b13520a6a69ec1b105ce09941158125024603cc11a8d3d1a8a2bf26a4c0851a86256a6a3c6010c493516173805d00060a6c4d38d43924e34d26a0caed0f661e0a69fc027004a0d244608d159a2a26ea69ecae115e20a641f383eb157a00a401380250046001455a8d3115ba34fc042895f125e27f42818d3d0a6934fe01380251a6634f6502893b13760d2469dc89b159934ce01480231a6534e621d84ae935b0b9c02e8003130e24cc4d6829a9a6f0ee41c04d359362262402e805b157a12340eb891b062134ce29a85b30a7134c628787bd0f050a6602e805b000600040af8299130e34be53889ac9a5b0cb4208834a9a570cac1c58235069e1dbc4dc8d2995562972693c4d70ea9349639c87529a37174c68d4d23855a1fc2690c2470f7e1e0a68fc3031082026268ec83b0fe1346e181809899c7338c6384d198b3e1a9a68bca531a2b2a8c5474d1381f203dc65f4d11974a034c5ef4d0f86d61db4674c9cb14c729f45314ce782ca0ffa671cc7919de31dc6738ce905560ab41528b7716662bac4688ce318ba15f42bd8575003e026403c81750d9e34361ff81cd0d49342e0ba86a49a1311b41ff4d07927e295a682c20b1785340e079836c9a0308d41b54cff974a1a0c61d4cfd8c66188c67bccf91459339e67482ab054a2ddc5998aeb19ce31e446588d118ee31740b9816d0132332c03c87e90d9a17543504ce799d20a946738b7715d61a9c63c88cb18ee33dc367807899f724ec4dd834c99f325145104cd3801608346694cf78d9a1a9a67ac6cd00f133a66748c7899e710d46654ce999d22ddc57588cb18ee33cc2018ce3919631dc21a8ce299e71fbc6658435080533a65bb8aeb19d2065c63c88cb19c631dc66587ee99e31fac3f882d90b3e01e2674cb7715d6339c0b683fd19d21fac6658c7719df232c63c4ced8cf2191a675c2ff03f933a60e28b7716662bac18180990b9e31e43f788cb11a231dc62e816d1995339e62e8ce591a231e2671cb7715d6232c4688c7718ba10cc2ba807899c325744a8c0671256254266fc927019a3376492800a99b715f43f74cd9819a335e06a8cd58016334e03389251536253a668ca8d199f2aac4e24ccd8f361d4a665c813102201e2664c42707fd331e2878642998b135c61d4cc391fa240c63b889718e933062bb84c6997f08dc11c8cbd801602144948a9d12b932ee4ae8084997324f45524cb794fe2aac5464cb589861fa2659c4ef0edd32c608586468bb709343c145c189fa1b942ed85c0995f0e845f84cad99562fc41d08bd299570e3c1ca8bd6995332a46408c8b0f123262654cca918f61e4463f4ca98f161e6c6444ca5994a329e33186531899329662b864f18e9) (ReplayFast.packedGroup 6 0xecc1bf4d5b80b62af46ad4d73864a12b26a4c797069124ce4998ac91156016c55e80011a9225144e2836b0666057c4c089271312356e4ae8d5383ae24145824349804e008c1a482709a932afc55b8029004e0094011899d144209c43c387a90f2e1eb457c8af115ba143c3be884310821894300809915ca270e384864a9267074402d8abd000224cc1958333159a2b540af8981124e26244ae8ad903ae0f1c213891b1af212ba4cdc78b1a9124ce45581d106d627144a289b912ba2b640138025069e2b341e38b0511f6240c5808af9087608c619284ae810703a4041823101e62b44564822b126603a4041823101e62b44564822b07020eec4ae8ad8932b101c257493395fa1da61e1838086d315f435442e7869e08fe4a189c28463020c564822b024606c4074805b0006000455a8ae104620da456880ff12e225d4699892b12662b344c1899b02be058411d823f065a235417582e71ae626521b4c23115c2020c5648125024603a41b2836906ce354c57e8d5b0ed135e61928af88ed31e1c115811d157e2adc010876915e234c40288add11322bb43ce8af91af22ba40ea8ad91af70f5419282929af32afc55b86730f061dfc322851710861c1404c4769804e00943b4889911362bb4566878d069e2b744dc8677128a191455486df11f22c126a9c787159208ac6b98af112ba2b6410f8aed0f42354a10fc7870052009c01280230f0613bc2878add0f4e2be4192821f160a2b341a789bb1276281447d8531160217646bbc81510fd35d628786710c8d35ce3c381d10f221e2c3ca8af915da2b744ae8ad91adf0c946b78ae9122222745804d71887a01e26b7cabf156e008433885f510fa1cd439b887f0e061c1440b8819013201e418181a5095508c60418ac90456049409181b101d2016c0018001156a08c456880ff12e225d449589331306266c0af8161047608fc46a82eb05ce34cc566832d1ad6265657e8d67137225144e983ed0812265456c4d6b804e009445388c1151e35a655189bb069d34ce1da838084632b840418ac90456049409181b101d20d941b4836704622bf469987d50f961f443df8add15da2be457887391ad635a45744d6d928228a26b5c029004e008c2ef8539140a24ec52987549ad319cc014802700461d54529893b140a14d427786469acb18946b1ca5714fa289a6adc88b0052009c0128a179136285c5664d59869e35565148d4f949e27026a2ca051a872a8c5114d339a662bc46988add11362b340148027004a008c1a789bb127628146a14d338052009c012889911362bb45668739069e1d54212cd07137d08c60138025046222244608d33084934fe4698b04846308c44aec9071609087e1e3821f05190a66546826595562aa2118cae1159208ac02d8027004a0004118815f130624ac4ae8265053110965478aed127626ec1a788a1159909961158abd156a099469f808504722bc2118cae10456009c0128231084a0a6614c8af111822a3c49d89bb069e2b346a28d4991422bb26a2c7391a650a66014802305322b744608a95127e28246a1cd4d0a691096564822b00ba016c55e8027004a2ad41328d3f15e208e4042895b124e26244ed81d711822a3454789451276274c4dd83ed069e24442124d3f805200943da8aed1a66230444783e79a6a2a3a118c3e7046134ce01480270eaa122668b88c0846334fc56682e700b62af411889271312075c44f891116010996132848915e115a627b876a891300a401388c1151e2a5449d893f14a628246998add0f9a2bb41f5c7390ea908c602e80030461099614c83eb15b909065048a7d152908c64d3829a810708ac0928123036203a40148027004a0994118808301e62b442448afd1a6e2b342b482411116223450bc34f142727044ffc941145218924cccb0511962c024cbcad5119e2c02120c5af045634dc56681d100b62af4013802500022ad44cb815f13060e041c2892b077e111c4ae8ad9160a02140ea82ed15d22664554894513720d4c20d8240933322bc47c86df0dda242c4808ae515f22c0436485ed0e65265e69b8acd132e0cb44dc894513a6265456c840913320fb24cac3bf070115a669b8acd132a15a456c8ad50812265c19689b9128a274c4cc83ed119e09024ccc447070912263c3822b0f521e5c57c848915e124be5458998810708c4132822b024606c4074805b157a000455a8ae108ce2bf44ff8ad101fe34dc4b8897312ea2b34495892f1266260c4af899b02be05841968d6711aa26e44a289d30106021417583ed0822090644b8b00810708ac2338afd00062ad404182410f1e356a4ffc22b08ce2bf43c3823515e234c456e87ab15f212263bf883b15e9119e3cb8d5915e108c6132822b024a048c0d880e9004e0094011823101e62b442338afd1a6e2b342448275133e24ec4dd8381077e2b644d1c48b06a5265e69b8d6715991226568822b00b62af40018001156a0b844cb888113460904244808512ba24ac4c189e582be23540b0499784562b446b182e11a6e2b3402d8027004a000c0008ab513ca221c459834f048226e44cb89451256274c4c1815f1a8a0fb24f2c22b15a2358c1708d37159a016c55e800300022ad44d18241091202144ae892b1306057c1968d451aaa0fb44d6c94513a5122669b8acd0b5e265456c84890ad22b5419689ad1aaa)) (q (ReplayFast.packedGroup 6 0x21f24bec023004a04cc4be8941152e25e449d89bb0776266c5668d670e322b526d4c81b1b51266e4548d33118209344cd8af09b33009401183ad026625e449d8a231b2d0f961f28b04997332e451243e581d2020c00180f315a219541f28387115e0d8c56c871915aa283c4a28a7f11362b341d1832d159222641c08aed049a17fc57887391129364e4158d918e721daa6c6c4f9149b1ce43b74a0f9442365a1f2cb0500460094099889b159a0b7c4bc893b1376009c6c88ad9077e1c6456a83e5069d1c66234837e843f09343bf400594a6267a001c0830362016c0008ab5043e0d7407f89711256260c0af8003000a1c642d8c3a70b611c660128023026625e449d89bb1ace16c65668b0507c723ec44f8b008693143c3be40058cd6000e02d81b100022ad410f835d01fe25c4495898302be020c0748afd0006111c1f18d8d159a001416f838706fd0b7e0138025004604cc1a98dad12f10016074821f15fa000c570864d19f20efc1a48ad880072bf402d81b100022ad410f835d01fe25c4495898302c2057c5078ae1010603a4014802500060b7c1c38cf90ce62ba435686010c5228845118945127628e45268b0500be001437186910e3216c42b24cf9957e2adc322864707020dfc0e685d113d70bfc04c4363873e34ea1afccf915510b7e0128023026625e449d89bb1ace34ea001cafd00b606c40008ab5043e0d7407f89711256260c0af89a915c2020c0748abf156e19340938003077e1914323838106fe174417f84710131000e57e805d00062b6444d8acd1ace0cb420489b91376251449d89d313d60fb424782df0535087e570808302aa03a4012802315a2364c56c821f06be0d9c1b18d9915fa19ac0998979127626ec582844708b62b540138025069e33245664d99804a008c6cc8d4b826625e449d8d4a9b332b646b4c027004a226c5668d991ad2267a4c0c05d00b600040af8981124e36d64ed84229b3319346cc866915b9366601380231b32232444c83d50c8e2bb4564850f04e21e3c5784d99804e008c3c387d51b3136b655189ba843f020c0748025004636c46d6836106ca34c4099897912fa24ec4a089bb14462a5c10f8b049b6719c4322421f9a82087c57e44678f2a230210fc22b1b662b7446084670f2a1e845648af1043e2bb26d9c90515d219c4572cd4715ca367637e86449a83009c0128d409a6334c46d54d538bea1f4c192887c9a631934115866915ba367469888c915e20f546a94db191622c126d6c0831b5a36c41c6839b159a226c57e4a539546294a6d8c023004a04cc4bc893b144600a44bb8945138a0dac6d7c8930c4936b60938d7f1b5719ac57e4da9903a01e24cecccf1339369e54b8da5949e25f26d1c50f0c91049644b81249b3b08ac6988d9c952324f45484d9f953626026cecaf10faa354e11a8ac8824b049458047658ce61912092c9011609048e54e8982810706c40aa80e90246049404180f315a2364c56c87651a7f354c2348d3f15a9279602d800113c91d963b28ae9160a241457e889711fe2c026b5c7f50f1234923b2c1d100b62af4000871103ae2624493898102be05843038d9f160a1bb43b28afd1ad62c040138d9b113634b45664d6b804e009444f8d9c8ecb2c146b58b05115e111c0138025113e1d926cfcad915a2009c0128d9f15fa0efc6c684a9159a101c6cd83529b3f367c5808da191f62c126cfcad915a2009c0128d9f1b3b2b341968d9c9b3f10ec1d984a88ecb2b34196834f137226ec4a2893b145a29fc5548a8f0c62225447c88c109de1d9441487870efa2bc26cec34f1b3727044a08a291b2d36661388ac89b2f00a40128d8e9b2b17b443d4d93960a241c57e8d91912e24045804d8f8bfe18926c6c3b906fd362e4df82711b1324fc4d04d87912a26e45558a7e9b071c1c2bd86a89aa72c1446988cb15aa2c0450bc42d07fd24ce58288cb11a22c0457286c90dfa1a92041c933088e03a4041834915b2285c56883bf06fd285e09281230362016c55e8027004a00041b18b0508b6057c44d8981159a249c1a789891382075c4a08a29090f00a4012889716021af43144349960a06c402d8001156a112c228815f01fe260c54e8970810724cc5708083024a048c0d8805b157a000455a8afd142e2bc4243834901fe25bc49389891aa50d2657e844703a205540748abf156e22ac6c18ac906921e1c3d487ad15f22b74287877d1086210404c8b05039e1c144828ae89b072bf456c844703a22c1422d890311f62b5457c8b01085a0c942554d498a2a192a50bcafd088e020c092812301d2121c56c8d491592285c5688d6f87760dfa50bc123024a020c57e8d49159206c42438363142d35ae47d8b009a93229c6a44a1795b22bf40e88a17159a35ac3c387910f161e5457c8aed1ade2b7250bcad9142e111c1e381d1095a12a4192843b15f224545804aa195462a8250bc05b157a00040eb8989124e26040af845b160924ce4998afd0106049409181b100b6000455a8a1701fe25c4495898302be360c0b04d85878636026c1c027004a226c566832d069e27044a08a291a8d360612683809a8f00a40128d46942f00a401380251afe22144438a169aff34ec013802506560d3c1b58d7d999e26e26adc93b14bd24ce5708083024a048c0d880e900022ad449980ff12de249c4c48d5a9af3) (ReplayFast.packedGroup 6 0x2dac2af87c909d615626e7c36d08a22e4a08cce0f0232226c5c5411981d22dbc2ff80ab014e02940438b0b1152194c3198a2d128a288454686210992373c08c8153070e0f347094dcf89922dbc3298e110036040c5a98dcf16d6135c4508b7a9b9f2dbc45480ab014a022c58585610ab21e1c28f8dcf1181384e4608b570f0e1eb42b08b6a9c23029c05280871616045c08d83b702a5383e0748b6f018a226c5c5865319fb17fc4548cfc9c1b23043198e0b824e2a32704c7ad1181381e43e8b869c0b03cc3194e03944222dc0798945145a18ca66eccdd0699380626b86209bff101c1a54dfd8bfe18826fdc8290ed5337609389b8927b17fc05580a515522abc4a2893d144228c466e4df98bfe188a6fbcd170ea537d63c58cb7912a32dc6b04df384a61e126f8c2530f0527be2c086a89287250c4f74cb9997223826f7c33306d937b63d18b569bd713e43b74de9876612ba6f3c4d50ea13796224836c9bc708d43b74de18d7e377e301860519a937764e28aab12ed148e31a8523025d24a654e892899c333840424ddb926614ba6ecc32b06d9375e067834c9b1f034c6c7494f929e019a6eac6df0e65374e2ff8dd181a6188a6e7c7c1075e2d5a6e6c7a11b97135c3a84dc98662249a6e3cd650ea13376318862509de13242ad4927924e33726e2c4f90c61370e54b8d6d0c453706069834c9b7f135c3a88d630c4136f62128752941b2a6c5064dbb8986166c2754db98e72322c41d8c929b6f0d3c1a88387132925ee2f9897a9b630eec6d5c24d052535c621f8d709b43210c128877e9b370eec1be4d9983c61b4c39849a58a2e26926c2c5ab00f21b4c4124d7f8a2a35fc3be864b1086210408980989aff007428a877d0f06210c12b4d6998da19cc6274d679a9630ec3398c369a9719dc33e8c4c9a8f169c2754d41908621f269fc0a701562dbc5bb86730e6934ee62487a5190934d65c38909172534c61d18d1f808a04ca67cccf5187e1e945e34cf58f1a1e3c5de4ae58d521a8432580c10d9e05da570c6450a82192a56ec1bd039212aa568c6cf19e92b262e785c310f92af61e98ab783ca054255ac67f0e69295e286877c94831c0c397423183ca08c2507c3250f7621fa504c325094d279643f82f710e92776121829093a729f450449bb8e06142c32449a590821df24d1c22b0f09268627787849337350c54749979a8618a24b2c7870f921ef4001495d95562942495ca93146116c667b8630824f2aac516405d9a522942001c05d15e100060018afd0b62000202ec3eb15d9016e4b08a7113cd0006000800315fa03c4093892b160a017402d8abd004e0094011890511f62c0444f8acd1b2e288c514893b128225e44e0813306a6359c0eb8423131624e654e89dc925700040018afd024e009c012802312262c0444f8acd1b2e288c514893b128225e44e089a30265121e27c876a87c7201436488ea80032c14093800315fa0f8c243895d074e016c55e80250046000455a892b127625e409981ad120a24e2495c029004e00944dd8a231b5e0d3a243c00315fa0e9c0938027004a008c195834f1376270449d894112f228a4099812700062bf4077895d160a017c02d8abd0052009447d890503ae262c4958a41090d24e607f81d712de2a6c4c443e387c62c1238bc3c71ae50f8e0018afd07c62b32336c3c70461121e3148d470d890d8e5258125810a24e44b24003824e03a409280f315a2000c44d8acd0cda0e1c1cf8486800703a4001812501e62b4438b8387024e0d8c56c871915aa283c4a289d311362b3444b832d06fe2c04223893f88220fba499ca5d1556280a38bc12501e6049c074866d95a2226c566866d15b20efc38c8ad5065a366c6a0466d91362b340138025112e2c044cd8d96890f2b6444b8719132d0496570812701d2049433686730cee2ba456e88991136121c5768acd144e0e341d1893f15a22b2452b8d8515e21e341f5466d870e33e44998ad0824b2b8409381250ce62ba40138025004619b456c889b112e231c2438acd1602288c514893b128225e44e081331a820d4c69681d1080e0cac56a84a908d22b42336c90d16090496570812701d2049456c889b159a19b4568832b005200940118d411376270449d894112f228a40998ae50c521c5c574499b9452106c4a089c106a52666260851a930713bc32541278caa049a4c0c1750809049e0938daa902f205c03c43e592862692093cae1024e1934074812515b2226c566866d15a20cac1f283671ad119b61df8cf887cb049c6d88d311afd020e528875480070554041800307ca03cc5688d3f15b22604336895d15f919b60aa8d3f15b20d8c33649818caa0f960d8800313ca260c49589711116020c01480250046000455a80ff07ca260457e839b026634d44bc498187ca06c400189e5130624ac4b88ab5000203fc041866d12670e3469d466d911a00940118d4a87cb2b84001815507ca2bf4336893315d10f96001889713310b7e28786468007020c0d880e9000603cc568865507ca0b7c57e43eb8052009c1f542df8b620b7a4bec81b10fd25ee40b887e85bf366456c8025004604cc4bc897b127624fc4dd89a112fa2b244cd8acd1ace0b7c6d0898093370ecc55f8ab7004e008c6bc838108de11c41158b05013209c413589050f0e1e5c3d4830715d22bc457c85ed1a3e))) (q (q (ReplayFast.packedGroup 6 0x1ce46434005800a09c2530c4f90f1a2254530876a92b72a6c4ad4e49884a0d2a723c4c30b0101763b5805d0ea1385644a8e150c6134d62778d349c1f021407d896114e225d2703c32d069538163108d630ea934d6074863499d322cc7074b0b99d20daa52ecaa511c101b61958d0280d71e243a840699c0a01ac5bf811900d201b435588970dba2e4c44c8b7b0e72226c5ad88b3015602a405387350c9a230c340867d16a62dac06984f90f1a37e45108aab14ba1dac6c988291c0d01ae034806d00d6225c36e406b823202ac053806b16d619f439a406b9c0a2e0c4748b930d922e3c69a862b015602a40358b0b011601b42908e47107623f45c34a2595262892723c77d0a3215f43f4889910fa209a69ac7b7170e34d45c788fd172534d63db88e90d9234d45bb4a5595262952702ce051716225c08c80ab014e01a40368e470e6a1b72723ce0517162dbc034806d0ce61b72722c7390f1e38aa71fcaa5140f2a4c5034e05972638145c988e90d9238f24e7c9f1139d389e71f8e2693df006c06089ee9c83006c28a81150c95386639c87f51b95288e26b862891d3046405580a700d201b44748a229c1f18c43b58d7794c628ca6a7c2470efd29f6277863094f729f453d4d3f93361882511c7350dad23a65b9811900d201b43558e410e2223a45b78d3f0ce219d45c586db16d62d4c3008e43144637b2514ca291a9e0d32511c64d0f42135c3108a2315462a3c46088a5172523a6034806d11d2383c5c54d399c2e0db2689cccf144123a65b988e90dda2e4a518c7c510fd0d9e1b3877092bf0db4689836a927b257c042493b89f218d2474ce4116e6181c5c988d11c3222a432686ab1206241c47d8b8716ce2e3c6bb867f16a623a43c3893b118123a605580a9014e21fc71388e9105212ac22388f9155e24f454980d314622d6c6e78d3916bd35de45c862b0c9a1aac5b586871aee2a3c5518a230c42135c6f64e199726390432680ab0152029c35583871c0a390c5a9867f16d6240c4838b8716ce12bc474843b10fe2d6c1d28b570f8e1eec70c4e43875a0e6c1d38b6716be34e45ad4e4180d201b436b4e3f90762e0a71ec90516ed2716414887a8b8317044e24e3b803605d44f74e398c0e373a71bc3bf095938d60fd82b09c6708fc1a54e31909e1fa2717c8ff16ed38b6195834a9bf713bc6fd4e1b841634924aec95d1389046670d8b9302322ddc4828cfc9c57082c3aa4e27815602a443e4e1f8fe61d4269ecd3d01093876069834e9ab708d43b641199c36046467e4aa9846a22543b68a619ab62a024e4ca931391251655789419526298238dc20b0696109469341199726046437e8b7311a2180438d8e1b0dbe1aac4528e1f16b6241c5b38aa916be0cac4a08a8d128a28e453f8691112a158c70e8b7f1706386c7138e29900a240c5c34e278fd2240c41d8b869c3b1ce46f6c89d16f525063558e1b1726046437e8b730c02234470f8b5b0dbe1c6c4838b6715522d7c1c7832b12822d4c4528d770cce2dac6f68903170e38743dc87d30f8a2dfc5ab8b7b0e72082c44a8a7f128a38964dc8a511c470d3c30e87549c3b02ac05480a5011602242af887f10fa143c40288509bdb02ac05287870abe143c3208b7f157a1e5c5ab4d77914a02ac05480a711821e1c4818b8710fe23a440a84af16f60f4c6f64941914a02ac054866b01a6370c3118787144228a44a2894114fe270444a834f12061d145c38d7716f52aa645286ab015602a40538e1d1c462d4c33580d31b86188c3c38a21128a2aa44818b8710fe21f447488290956111c47c4e23814e0294710c10b077a05426e1c66b01a6370c4604e1d814e02941c383a71c39387e44f8e1a9c3b2d4c08581509a7302a40538d389c37046403680690dba1bf436d41198116021c5c9870d0e1e1c6c3648119171e23ec5c54e1996f628b45bf4e17946a293c4e64e15945e2a8c5404a2d916617fc27c84d70c6233dc310493b8ca617fc05480a7151a2a3c4a2893b145a288c6e78df916be034c5ad83b3095e2e4c21d8e0591f62e3a08ccb6f014a04640538e0502a22d4c32a85ff0dbe1aac054806b00d2226c44b8b5b171e034c6fc8b93144225145168dcf16be24045b384af0e32110a708c42708fd381608c8b6f0dbe1aac05380a500d22b0c1c3889b16b638445a9814b078a0f641eb80c501ca2d7c5ab8b67003622dc1958e15015602940368ac31132381427589c10ac225045b58a290ca237e270acb6f015602940458b0b00da2b0c70a8b7b09d6082c1a789c1128228a46fc865116d61ef428f85589c2b17fc3e487b116d62dfc32884f91c2716c46fc4e1191362d6c1c385ff0caa034c6fc8a21145225144a08a2d1382373c5af83bf07862d9c5ab8e05912e22645c78b7b0836082c1a94dcf916e381267ec897171504660748b6f0bfe1b7c35580ab014e029408c8b5b1b9e2e2c45486530c6633f451680c501a625145a98a21151a054c3108387099223043c3856116d61eb45ab83d316ce241c5c94dcf8d561b7c08c8b5b01d22dbc2ff8dcf16a619540698df9144225145168633115e2e4a707c8970db5373e5ad80a7014a01a45618dcf02060f1407281529b9f03a45b785ff0156029c0528087161601b45618b5f023622dc195801b017a054c1c383d716ce373c4e68941146a18cc31c865109de) (ReplayFast.packedGroup 6 0xaba76bc7b90ef93b564678c169d1317442e684c69ce7010401e86469c93174428f4de38896116c5f84d93838e05da59fcb3f19212d3e6428bd1191e301c39c88b51bc52d2e049870c968f0244046870c9687233c4658c1e814b1e7c3d48c8080a702940294b3f8fea31f259dcbfb16362f4a59bc11106fd2cce19482d3165f0b1c3f54b2b80ea05da593c041007e1e12317c62f06dd2c8e3f48b0f104d2c0e0fc8b02963f2e5c1e28bd29637082c6964b17865a0e74105834a962715f42634b0f8fd20b343f84b0385920882573c2091a492b0e3c78e48945b19445164abb8f12364a00fcafb003d2a8e5718aa2953b2b6c54e4a9b95a62a6a549cb0315252a2e5758a8a95132bfc5444a87960e2a1a542caf715092a0e56f8a8295032b3c5404a7f958e29fa538caf314e1293e5778a4e94932b2c5244a3f95ae28fa4f4cae713d1285e2348a1681332b0c04c403b805600ea555c02f1d11014e0158052809f00ac027405180560142024c09d0091011e04e804680970274025404980660122023c033008d012e019804a81332aec04c4017802e026200ac0150131004e0098098803f2d0c00f4aa39656007a54ecb23003d2a6e58d801e95272d2c00f4a8b9666007a544cb47003d2a1e5a7801e950b2cfc00f4a83964e007a540cb17003d29fe587801e94e32cec00f4a4f966e007a524cb13003d28fe58f801e93d32cbc00f408f811e007a046c08d003d0106020801e807f00fc00f403b8076007a048c091003d00f601e801e80cf27a4033400b93d2002a4a6c9e9129902165248084926b292449a495594e2255249bca71126d24c65388930925b2a2c4964991951626424b9ca8b12e5252e545894a93532a744d449a79536269a4b7ca9b12dd259e549896694772a8c5404a39954628ea4eacaa313a9258e555896293e32aac51c40bb93e202ea4ecc9f113b125fe4f8897e897f293c25f4959949e256251aca4f147d27ce5278a34912b2a2444a4969950e22524b3ca831129258e53f889492c32a1444a44bf93e612fa05dc969017525664b380ba810b258c042495592c20212033c95900cd254e4a98066926f2554033400b926e002a49ac935001524c6498800a925b24b4005495f916a257a695c8b51a55016e415805a9c3322cc739471b8f4a1c6a02ec73900b936fe3c68dbe9aff005c6bf4d5d9166357265fc037197d1e4e3c98e189b870e9c6e14e41802e3902492c0271249398e45b8e629b2722b46c94e8f87b23a3a736c7891cd939860208e609cb30ef472c4e1b8f1e386a07ec03501f90c460508310861f028418741d7813e075a186c0a10619083e013820e8423009c10840ff806a03fa07dc03501f508f601b823c847700dc11d44ff807213fa281c0390a05140601c850089b700a426d404980460122023c023008d178605185e08097008c02540d7804a035a744c2c91d11395e0558e56933301044cc4d478062351a2fec0ab0bf9147e020851e8a33010428c451d8082147228dc0410a3513a601884e880a700ec02945f7815617da2fdc0ab0bf517e605585f881c700b407140e1805a0382072c02d01c90ca60548328864f02a41934cc39212330a0f3c0a703cd013e01d804e80a300ec02841e9814e07a268dc0411a35045601e8114822f00f408b425b807e096a12bc03f04ad046e01e811a89cb00c427240e7805a039a114c02f045107ae05381ea84bb00fc12e4259807e0962275c03109d5139e01884e689db00c42764227805e089a111c02f044508960178224844300bc1104e7f814e39fa745c02d1d15391e2cd8e469b7700c46dd49258e721cfc3a0800b0422249454d898e9da7069436e8ed180ee1112767c04d02a13b362bd86a09d97145c3c24ec98e661cbc0f286869d8f077c2574ec58baa171c43e4ec390ee172443f4ec18af621143f44ebf809a157a75ec57b0bad3aee28786710aad3ae602681529a9b08ac6a64eb7843a0a5275ac7e50d4d26f654989bc9d67064c2544eb183760ffa757c1c707fd3ab62f987329d57201c40480789d530a941fe495b92b60212753c56f0fd10bbe17782ed06d53a962e587e892af019c52489569d471bb4750c6070c613a7e44787509d3b1cb443f4e9b90ee169443e4e99838212b274bc1e3095524a6494800a9d2b0aac1fe4e938856077c2544e91818a0d32747c7d51d1b1a0c4644e8b817e06540724e8983f2089a743c1fb07f93a166be836e905b22d411b87410ed9016e416882f010a016c2324e83855a0ff2740c5070c8d39fe0dd819303d139f60ee8173039d39ee0c983fe9ce739cc3b54e798faa19dc4644e778faa232273ac803100a228a739c88f0c6939c62fa887c9cdf0c9421684a6904310141fe819719e1205e40c8816903f207c03b882093f32a6c4fc4e6d8e7222b4415876c9cd709341be4e698666116c1f74e679cce22c445b8c5a9ccf2fd44578c069ccb323c4578c5088f3094c1c2447788f2024c23b4e6381e6197431a4e6188ea346a72fcd150695397636886d300f1110603a80770881396e3278dfc9cb311c4083837e9caf16942fb4dbf8e7236fa72ac391066611241b54a8195022252729c8051791343e11a8d0e9a8b01143108d450a692c2e45a823516161daa4f5c03f13d5394633086011c01393e196832b17dd39261058e491c3539360e4864a9c97)) (q (ReplayFast.packedGroup 6 0xdc284ec7cf0ac1426e27d84fd197942661b69097939e225284ac6010d5a3742849c5ff0caa3fe2689c36f1a261892848c803192d423e2ff865501a642365148624a11717d42af50898982147a843c5f50e6d42164e388cd1475420e0cc8402a10319546e9507f86da33ee67d89c6a0fb0ffc165840480b70cac3c487391c362b0c11a8a51083634a4667876d06de0dac0da805aa0f7245c61a507988360e741058a55137a1d4c83bc891069541d60e081e6a0e7135c3009071a0321d42837cce318212dde5bb801500262a2a836c6a50d5206942ce807899a70814669506b8e7a0cbc51d5069916a333c4b1836d06d61cfc07580ef197d419e20886b320cb0d346aa8622a0c7070c08a42eb86da0bac1b750618c1213c431a505f849a0f0c148505d802a005c01e505b83ca054a82cc1a10885415e0d28442a0ab20ec3bf4a418bda2902829c66f0cba315a828c49d12f5413e3768c4ea09b17cc39b504b83ca0ef40a95049864612aa823c6010d254116191887aa0231bf480850439a2a0d32820c6531ec140fe3cd8bc4a07b369c09641f183e2084281dc0d3025d40e64bf8a36a06f0bcc1688328a06b3ef47b04e3f9c7e3d527f1c9571fc540ce0f28f3d877a3cf2818c625205f35b44b4502d83ca1cc2815c39f1b8140a62e185f8a04f14f426084e686c70d8c37c5025880e381a811c4c50b961462810c7310e6e171c2fc501f9316075a80ec7050e063d5a80dc0c50c4940666838960a02f1fcc7a95015806600dc59a9013841609c27bacf7504162de2807c4d30a5d046680780a70156046439b4e2183ca19d471050119b321b2480386a503ba05dc0608d9c92b3180419680cd02ba2562807c0a701561cd2806c039006a18d2805c9470091402613a827105c20c42803c6c9200b1bf439850038d2e1a440ae81590d6233527d2c32d081e3e92800c32d1e463d741a78cdf129d3ffe26c87f71ea53ff63588620853726bc05a829a9ff70e941ce8c309ff3034c3124ff78ce2331a7fac76b111e18c2172c2e505da09ca7f9c741045e1db27f8c4c30b36139a7f7c94b12a53f867f0852e9fdb18043104feb89e23f927f4c739191d0b8e171827294fb17fc53e4fe7874637027f2c6090c613f8e53687fe9fc3049c5014fdf8bfe18c27eec7bd06913f6e25d85009fb319dc6634fd78746375c79189509fab172c2c04fd19fa21a82357c6af02b21a4a4d0c22b13413f4e02285349fa3071c3534fcf84aa1e127e6c24f06f9177e01c80330bbe2c927e5c7b306913f26100834e9baf0cb42078dd685370a6c1f94fc788be117465d4fc583821c327e1c7fd15cd3c6e1998f1a9f8316642fb4b5b96b6004c00b801515013efe1de8f249f7b06c405a81609f771ce43c7875485d30ba414d4fb9937a275a7dbc01514913ed600a8a889f6707bc15b829a9f6303141a840af815e182c3194faf864621fa7d6c10b029d3eae7038f231f53080466a4fa78c1602d43194fa581aa0d427d1c67b1e593e8630280cd0c453e7e53189609f3b1ce438d4f9b8b7a18c27ccc7fd0ff633527cbc80517c93e5626b85349f271ee41a44f918e7a1cec4944f8f8dce3d827c6c6030c0a24a207fc0b501fd1c564e08da51ada26fc4e98d0701a6199402284d71ee634c438a85389f1707ec1574f8987ae19ec4648e5902161914323837f07021c1c3bc846f002a09627c3c04904e13e162ff8c5a9f0730d42248c069f0328a46fc4f7f92c629443a94f7d82160b7a7bdcf7904a6192c3838f5685bf19e416f4f7984a6145c7ab4f7789ae18927bac09d014209d27b9c4d70f4a18847b8c88f1a4d3dbe17282ed04d93db625c8a3a9ed723ac3528f69880e05541f74f6789ae1d627b2c6770ac13d8e15187ea9ec317fc3194f5f8bfe259a7aec32d081e3d6e06a834c9eb307042554f57802e004c01f4f55808a14e27a9c20b0eb13d462e68e469e9f135c5ec4f4d8e7e1d0465e4f4b90761df2558c9d915613d261d28f23865a3c8a7a3c34f0c33223c30c87549e8b35f458b4f43884a0d3a6acc0d31ab237427a0c6030c0a249a79fc7a51a4d3cf6085814c9ba319946e84f3b81a62e5279cc60f12593cde4008f3580ce29ba799cb7d16723382798c5d11cb21c2a797c7ad18793cb608586449e57183451d4f29846608bc65e4f27902a21d2792c10b06fd3c8e2068207069527d64fc89f49e4317642974f1f8c9e194461d4f1d89f233a278dc45b06d93c662e985189e2f17142fb4f1588be11746704f1382ba3352788c597129d177e2ef85369e1728e43498f0b0d212dce5b98017002600544f44f0f939e0daa786c32d14753c2e3188633140206c451d815f065e3c2649689849e0f28442b24a018e721cf45004f0591a623546354a01807216e4280800b14013c0e35d84d90c413c064968a109dff1ce451d4efd8c46289451e4efb8c0e18ca77ccef907560e845da4ef997760e945eb4ef79dee0e641d28bd29def2ed41c78bb6962f102458b4ef591a623446074ef39de63bd462e86ed18993bd637186e718953bce63c8c5b0dc231aa778c33306d53bbe14f87ec9ddb171c2e8855e9dd70ab44104ee981e618da773cee7176e0ebc5cc4ee787360e645ca4ee5990a1e8c5e84ee3838207a2770c2fd060207f276fc2510f093b761568eab0fd53b6e75587e89db3025c2e687f1161e) (ReplayFast.packedGroup 6 0xcac5678a5b047e3e64524838b04160d3c0698ac7215244127ccc011001e00341ea90ce959f003c006801100de2bfc44d8a81160e2b4c5678ac707ae3c4456f8f991596433e66f90bca1531a048874f9989ae0cac5608ab900420e2c10587a51a4e284c7a9873d0e7603540668f989e230f5c008800f001a1a0c85e8af38f9e2322567cad3001e0034008806f15fe226c540832b160e0e340698acf15e63c445248a1315061ef4018802b11fe23f45758afb0cfa433a509c20b0f4a284a788c011001e00341ea87bf219242f2567c8fd15f62b3c56583d519bf1f448644acf8e72034c1c6832b1162082c11a878f069e26fc4dc8a63199e1db4478836a80df2c1c008800f001a01bc567889f218d276e12b877e80e3095c3c2406f9e222b4c5838011001e003403790c70022003c0068a4921520e3c19583e111621204008800f001a1e8c10588fb152610b466f89db120a240c5758afb21ae23045478a9514a636b46c4834f0696063421182bd058a09b470d822b15e62a140088071100a20ec47587e90d9215fc2e5878499bf0e3c19588b104161e8c482890315d62bec86b88c1151e294c6d68cdf069e44641a550d78cd62b1c0f290d699bf082c55c802114a636b47a98753069e12e439e8cdea23306342408ac115720084162842313c6255c2ca87550e7a1cec66f51158162057a037cb0711f601ba87fc8b108c603bc1b650d1806200ac2fa86710ac140063e3876080df2b4c1c7832b1e222c1c4588011001e0034549842d200229fc4818afb00de43fc36490d080df0044007800d13d2234444e8aef00de43fe85f88ea8e8b25a444a8a3b1ada08fc5478625069e1d34460406f801a004400789e90c02034c335806f00e21aac36b90f11b8628845158963047e1d141a750ed81a619ac56080211b8618940c8859313c3108c49b89e0a15322745775001960e0f4c8688f11085a00b4015800d03ca416c25481490cea11b408d4f1195a62c1c458802d00560044007800d15ae0ccc22d90a915264454544889f15023c441c78ac7120a2bac0f2889d15de400456583d320b60524326867f01d22b7c1b687a10b814006006800f00222a4c44e8aef1e222b1c5838a89113e2a041c7890515d60794469845b066622c45608ab900421e8c10590ff21ae23045478a8d14a6350c6d68ccf069e0db41b5861901d208b451d90ed0e762b7c80084d71ee6445e2cb8758a1af00c4016802b0022003c006864d0ca6199c0a58aa3150617d486b85589e230044007800d15122a4c7888b06a1ff0044007800d15122c1c871c903003d3c461cd800f001a004444f8a8108b60ccc458803100562274577866b01a62414575890315f63c441b589c7139e350c6d68a99069e23043c387a10f161d345418af30c4a17d42ad850f21c53c46015802f04563c441a78dad151e23043c387a321fd3c461158ac1157200ac008800f0042003401781ed041a082c5658325051e1e1c3e987bb11822b7c5388a8f09ae1ce45298d431b5a189431487511eba3d047885115801a003c00890a92227225c54951118e723852887c3d720b5441e26b908ea1532b5c569910721522b3c886889b15fd443647d8b06a1532c1c008800f001a42a4885c8fb151142a68858411160e116c19988b10022003c00690a90ce61a045718a7f01e6034c83f50a9a2162c1c22d833311620044007800d215242f4008800f001a0f5452483d714fe442c19988c511322bbc58d89b9199e0db41b580e901e608ac11a8aa315e619144d2877f0e0a210c04c50a9882223248548b070022003c00690bca0b700b4015905aa21700b40158387071a0e3c5638aff22131a0482d5107960e441647f8aea94bb259c52e5103939e0dba87cc60121f1440607c8632a1fb05cc87e86a8a1ff2b2c192828ea1fb1f9c20250fb880e23aa87cc0d320cd43de4b18a8ca1eb10b41fe50f3884e0ff2878c011001e003435586c913d243be3008622a1db00b401581e50cfe052a875c6531bf143a62c6858f1bf9439e0c8818d1bf143961e98ee2a1c717fc571502983ca1cc4399867f20514386124846f0705437e10684170695437615587eaa1b711441b550d98c3e0d3a86bc6410e69435641d8f928e8f350c51d87470c41434e1a7874f0c5143464828aeaa19300ac01790c8a19f17d42b050cd839a071c20050cb9f5a2a8a864c3250529431e47d8a92a18b1df43c1884304ad271639c8235116a3bc44e389cb14a636244e98a630ea209cc29c876d0fe60c1c2ec89c4a1871cec39e89268e2b082c38a834e9427135c693834f111e284a860c011001e00343db87d114e2391452450bf900a2bda7d6c02d00563eb285ec8fd003d42ee3fe90b98e761cf466a5039a07204ba85bc4f9008a1e1c06986550bfe26fc4dc89c113a6049c6b68da50a6e37143118d310bb21b7c35581d10e6542a63e190a915dd42d64b489f31cc533762ff865501a633746e750b3916e340a858c89915dd42be40287e8a15b135c1058e04a1571dbc0788f28a1530044007800d0f6e1f443e78a7114923e7456f50a781aa429626c84d119a9428e32785ff1b9e33dc6e84dc591663712406c80f101a01e2850c2350e7e0dbc07b892ca13f01d403988249aef22cc31a8d770edd121611a80f3116613e43cc80451cc628cc51b8d8912fe273c1398131090a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2444f8a8100562414575913b15f617d48a08aef005a29c43c58739013222bc3158ac714920e946b08a95151a298c0938021006213bc724876b0e5e23bc36486310c0227a2010c00f001a004456b8b0715fe2a2444f8a8122822bbc0168a710f162b1c1d28d61151e294c70d820b1f7616546d68d43120a2bac01580991582008433f8a7f01a613441a7835322be439c162894e805b2b5c88d802b22762bec3dc802d10762bda016cad7160e2414575802b22762bec2fa90bf10e900ae56f914115de0044007800d15fe2a243d080991152135c2ff8ad7158e01bc015838711822a3c6a186251c062a7444f83bd225e2a02015c011001e003457f8a891e220044007800d15fe2a24565914115de1e8404c88a909ae17fc56b8ac7113e2a04583802b14fe0e9c06983e7118100ae007800d00222b5c44f8a8115d62bfc544913b15f6450457787a1013222a4563802d005607940a480e9005e29241d28489148500be037802b005e0c94145837b0959290e8a08aef0022003c0068aff15121e8404c88a909ae17fc56b88d7158e2ae4010820b074a3d4c8b08d2722e6230444488910e7a033406a8a8f151a24c43a381271486165c8a686c495ff225c56b4adb81a645ca56bc00f001a00445498ad71f5a2b6a56bc00d001e00445498099158e4504577806f160e23ec47e88ff15fe2bec57583bf219e42a444d8a4914fe17fc54083a301a645cc5418acf8cfa2bca04cc011001e0034551809915d62b3c54988ff160d2b3e0068011001e2a8c04c8aeb112e2a24565c905160d0266008800f001a026400f913b22fe2bfa04ccac722822bbc037802b0022003c006802f20b62a747108a7f159e2b2c1dd832519be43248ae828b15121e1c3dd8adf0492452c538873921820264381903d088e11a456b8b0711a623ec549889f15020e9c460832d01a62a3c51d8a531a8627543008dcd21e227a43f98f6aa07b003c008800d20b62a740378acf15960eec66f8a89221a003c008800d20b62a740378acf15960eec19284ad03a20dfc074802b19be2a248a590c90f0e388453f8ac7113e2a041d388c101a640f2860c06f08e2044c1bf4acf80220034007905b159e2a245838011001a003c015806f153a388453f83af22822bbc3d18ac711f6229454988c1113e2a3c5408a531a8636b410580d3069e0d4c4488893065a1d4c16290ec959f0044006800f005601bc82d8a9d1c4229fc5638673159e0efc44d88c915020e8c860505b8022003c006911d15263eb64808b0695c71f444644ac780de0044007800d0c9a46045638ae31512416c5518fad077a3c4282dc011001e0034571865315112b8e8c08ac70c9a01bc008800f001a0f148a888c9112e2b8c549864f21962bac541905b0f9e3e6456d51818022003c00686550cd219ac3328aa315062bfc5758acf003e45fe44b8a9311fa2c1a865c64d00de0044007800d0cd219448658ac6a1bb211c86e517d808a3d548948534a2f722243a951798386045a8bbc8630e6545d63dd821ea2e71e9426b8d65142545c620b820d06a545be30386e10c6145b63848644a2d7146c325516581e21bbc7b04031a28200c40159164a2d31e3c27c84d71fa5459e2fa909ca2cb15642ae85f50fb1455e0229156a2c710241968ac2819f107c0678352a2bb1f4c86450cf8022003c00690cea23309641809118a29b181c8ae50c1a2822bbc007800d0022226c5408adf215229fc26b80d32182296452d8d6d047e18a431286ab112618042ff834f13d22a8c10586fd0ce62b2c321872f229a171428d50c18022003400790a914fe226c54080d322822bbc26b87872182007c5098acb229a29c43c991129427082c50988911a4d4586266873b0ea9457e55c802106620cbc493515d8dda18ca8adc5ed10e907560ea812ca2b3251c023515789e614d28aac0e9088e0dfa8a9c6070dc218ca8a8c06f0cf63eb28a7c4f91aed3e3e4578f8ea29b01bc015802f20bf1efc82f514b914a2c1a8a4c5ff0c69451e487801ea28b1a848a1c5d50fd14506008800f001a2264544889d221b4434549513f877a042c38c513d821619d46ce513b92062c1a89cc2ff04b144de1808258a26b0ef40f284a4a26709641c25131818e04ba897c0d314fd44b60f981ed069544ae19b8605147526d649789b4a25316cc2f0512789ae373444786249bab07446ea51258d561cba891c6551b9d448630086b30c45447e15584049e1f225411a8f0ea23b2c1c483911b912e2bfa88cc2f90fd5443e33a8644a20b0aac3f850d792062a22858c30308f901be5838011001e00340378adb2162240454950b1912e42c2227c8b706560e2422780f906d93ea61038fa89eb710647ad50d18dea13d431850b180de0044007800d1e222a227ccc917003d3c4656d8e03920e2c1a6e9c44507fd148e2ff865501a6423c1a689b91382049c6d285229453034c32a8a291ba52b3e3e790d0944719a4511406f8022003c006806f15fe2b3c8894ddd8c0219546e986ed1c0536f61058dbd069d1c560698714959f01bc57f8b07159e19347888ae30c9e19546ee4f11802200340078f9915063c4453f866515d642c486890bca1630044007800d0f9e42f27ccc64d0cc219a46eecaeb221e2b1a567c06f15fe2b3c8584ad3825e37741b74acf801e0034008806f15fe226c5408b0715a6) (ReplayFast.packedGroup 6 0x468628f919f8aba157c2d084eaa33b072468d519b809a0a52833c04d0525400e1808cdc9b0b044c3224cdd80d2361238ac8d52005016e3fa805a8cbb0e8c38a44858cba1212425c60120cd21261958cdc80db0e3403646d99092025c42546d58daa01d436c4f0b8c0e3c2a801c6012005284e3d28a128e2b1e9438a402f804e00ba55cc027157112161c88484a13700e484d5067865a419a794c0371e5145763ca915c9feb22cc7fa51698caa45a287cc32d21f133761c68cdc9e672bc47994e29915e38a286dc8b121b501b645b806ca2c70e748b150d1915e43428b2c65522c93ffe3cf8ffe8d5f23543574a01897a280276cc5d51db13ba645b8ee89f871e3c7e14f7990863de28a6c8af2299410645490409cd3234c73450e18776438207fc1b101fd3e2e17c8f8a8157172c0554ad783f22b5a831c0c120c529c603480150026005c5384a9d80d2005400980171539295e52b9198a2f303048bc519980d2004c00b8015164d465e6028897180546565e6824d191527ae03489ea9b0b00546c2519399462d5c62c519192fe28aa8c7c6bd1ab146360ff84c90ec1462e5478dad1c0d4626199836ea30f116c7784e5b8d7a396a8c2c41b1c5b0e24716518382160edc1c04d8b808a362c70e512f803605da881c0d3071a0d32844c44706d93e6e16082bd04d918be3178dce9f1f440c5334e9f8716082c7a984251c0d38f60fc82229c5f0ab43f54b939a86294c5c94e27848a0df26f7c01901c9372e2248dee99fb17fc6bb4b939d3e18825c7c01d09d52e2e195836e80d301a45c94b87803a1462034cb87171601a471e499d86de26741384b87970e225c5c74b8780d238ba5c1c117217d2dfe84e90890abd2dee6d6835296df1ce43b64b6b845207f25abc64f1f1d2d4e3fc894e961324e465d4119852a0a4c0fb82268157131428d40a985da32ea053c6070dda371204dc4f91c31021e00c817680d3021c5c78069172623ec08c86811715022e36084d30c410226062814880d3021c5c7806919fa2e2a034c11916de17fc5a98655010e2e3c05580a9014e022404580690cfa1ccc5b586df172623f45c3809b10fe21f43f98e2716fe21446e28803145e2dec52987390f1a372a55fc97f025d026e3c38b6f115e2d4c32a8b0901362afc33e87c30fa21edc5b58b7b16ae2dfc8b484f920da280a525c39301a6106c1958cfb17051bee0928a4b0df5390e06983529c5303c437b86329bdb0eec7354d038b7e3e6a5b7cb6f1a0644bc5c54d03810e2e3c67ec8fb17252e0e2288d0296cf15f43504b63855e1fc2043cb93112e2e2c0438e291705176e3da85da91d30e8c847408799fa37b40458089010e23a44758b93120e2d9c21d8b5b085a2d8c19688d3015202ac4818b8710fe1e1c43d88291726229405580a711d21ccc36f81190c9a2e0c41d8b7f0e72460c37e8b6f0bfe28ec8ae8a8f16d6230433f8e4316a5460e5c988a50156029c474873302320224043808b16e61c3c33a867116a62dac7218fac84ff1e143be827f0fbd23a636488e8a3030b0c79b517f870a09fc1bf515f82ea100a0a1c14301cd457632d8f1ca2a317fc78e514b82ea1a9a8a0c1271b89016e45a805aa2770e2c561513994a628ba897c6730231449e199911d9476271c681511b9d0e095a888c4ef1e953f261978fc8a21b054c0a880bd023543c63aa8891069d43b62af90890ac1433e23490cf032a3322867c8a100e611a41d9835b06fa0ff41ff81fb0326088c13b84a4a1970c9443b50c9887e2baa317c8b7112618ba860ca8d199e22dc446836f01ee03cc1b581b511122a545318d890eda13e4177909b12b6080c4a38f869c03222c3338e00a17f0e0489c837ea1570ab43f750a9885e10c403c4ceb8fc20b5c6758820a0db34a40938ff50c6218dc41a888f0c12182c8554ff59a52049c7fa505d860611fc04a884ca0b7197478e503d8b56069403c4f398c1a3ce280ec19302f13f9642087030bad3eb6300866715953dee52a89bd20ee1d527bcc7bb1edf092c3bf4f578ff6379a5afcb5f002a004c00b8a9a9e230c9443f4eeb9dba30cc4838ca29dbb23ec4898c349db7199c8934eab8052009c3ac49a39052268a739cb53002a005c0098a7e9cbb0cac45b91109b8f135c6e344b389663f92006c00d20d9380e006901c9bab003482e480d801a20326d4c00d1ef136160068f569ae300347bd4cf3801a3b72678c00d1dd5023e006808e968f00345a34cdf801a3b6a046c00d011900f6006803c81230034048403f801a00fa669c00d1ce501060068040964f00345934817801a205a665c00d1cb920860068820960f00347554aff801a361257dc00d1b512bde0068d7095a300345684079801a01e2577c00d19e12bae0068cca95cf0034679405b8716016a56fc19702ed2b5e16482ae959728ec54788c0958f066c2554ac1833e07a255cc4d909a2334a2b3c83b0f0112fe6ae84fb0ace12fa521c5f50f72156a2ddc6350b7618ca016cd2515ce00b204cc2331ede1db2037c0f10c6606bc09640318c663754096402f841200b61018cd4805717fc312820b002213441a7835311220cc48738753125a0b144a94021877611a47354011840a0cbc1a7400f87760e0a006c00d001e0044037802b160e2bfc544913b120e2bec54e802107764572010c00f001a004456b8b0715fe)) (q (ReplayFast.packedGroup 6 0x26943bf8b1f0c9a19a43228b97020a0424669825116b538fe44d8e3f0e5a2f6a5bfcb7f1e4301a4143804e9c7f01a444d8be5163e477c5f38bed17c622b444b8beb119622645f088ff12022f7c5eb867323ba19143218f2117b213bc05587f3160e47bc8ea81e310521cd439887f10bda21c40d28e3f15ba3f727e0c5c31f813c8644d8bd91e422f7c330889717d61af45f1889917c21e3426b8be5163e477c5f38bed115a1ce4322864309de02ac3f4882923ea20f43b58b5b14be070c6a186a9242b1884909c60117b93c8644d8be311322f845ec878d09ae2f9458f91df17ce2fb44568739112e2fac33986450c8613bc05587e9105247d441e876b16b6299408481bd14162e5c39a86691e41477e44d889723be2faa908c45b17a50dce22d833306e5483e461872ea41b17e43975201877e47ca58fc89b163e225c5f58be523ea48048fbcbdf11fe2fb28fac83f23c547ce0e581cd06fd47ae4808beca3cf0b1c1934b1f9136225c5f5889917c22c7c3fa8be70fe647cc5f287eb17da240447f8bd717be4804178920b10ee351646284ac963f226c44b8beb17da232c58f91f517ca22645f0872d17b6240447f88fd17ae2f7c5f391f724021bf48f3831d17ba2f649058e3f1a8a11bc5f18bd30e721e34839846b23d538fe44c889b17c2135c44b8beb095a12ac46283d507ae101c43e8bb5172e23842ec87a50cd238fa905c0690e4a078c583887aa3ff09246cd472d9136225c5f58bed0e5a23fc5ef51f3839a226c5f287e90fd617347eec2fb16b535163db91f2963f226c5f6920b110a47d444d889717d622645f088ad115e22c45f18bdb17a63f745ec84d711fa2f9c3db91ff0efa087c90084ef0c822ed45ef837f0f4a19846a28b1ea417226c44b8beb17da22b45f191f30f6e482647e8be6a40f19dc0555205848e0a42901c6730c85475626b91d4a403226c39691f717b61c0c5ad51ff913622b44588be317a61edc8fec2550efd47ee22d91f994762ab447c51f59136225c5f586bd23e947de44d872d0e0a2f6a8facbdf0d661cb45ee86fd17b547ce0e6877f0efa47c62e889eaa3df226c44b8beb0d561acc3508bdca3db0b541fe51eb86662f528f2c0690afa15d40b6817500f233ac04743e987d20ffc5ea4ab7877e0df2530c25103f91cb6315889b112e2fac44c872d14c22f6455b91e70baa2d6c8f28bed23b701a433e890111fa2f5c5f387cf0bea2bcc1eb83d5009e2dfa55bc0690cfa070455b8bed120223f45eb8be7210e1f3c2fa8af307ae476a8f3c89b112e2fac5f680690cfa240447e8bd717ce1f3c5798e7107ae0f5418e804f1dda2d6a530c72d0dbe226c2ff862b112e2fac44c8be10a42194426b8a6123ce47a45f191eb23da13bc2e885190c6213145178d4313aa376c310888911221aac46f86b317ca2f743f887010d4e0a5c5ad815507e20aac5ea51ed9136225c5f5877d0f6e478a8f5c89b115e2fb28f4c4d70ca217fc39c8dc51bb628ba8f3c6510dbe17fc41491e717c61ce478e51e797da23f48f08be6a3cb210c8f1cbe723bf23f45f64ab7839a07045f6890111fa2f5c55b8be694c31cb444d889717d622645f087a50f1a1e745da8be317ce3de453085d516b62fb40e681c112022f5c55bc3d51ae5298644d889917c21e745f3878d17c61e945da8f790f0e135c32886df0bfe225c5f5821f0efa2f4c27785d1116e18c45ad8a2f0e02350c5ee86b30c411cb6034889b112e2fac44c8be117da240447e8bd717ce47745ec8a6122d22f8c3db877f156e1e945da90cb07aa0c9412388c910fa1a043968051095e0a5416c8226956f226c44c8be1112e2fac5f6890117ae23f45f391dd17b245a45f18a610f6e1df427784d70ca222bc2ff862b156e350c31086ab0d662f945ee86a123b315ec2be8518956f281451785350a5e18d402185d901d221f41928bb5008a2e5c34083d7156d45a626b8651115e17fc39c84f90f1a376c5178a5f1b8a23bc3b54ddb94a6350c3a888db0c41298644c889b17c247745ec84d70ca222bc4148a610bb245a45f1873909f21e346ed516991364782530c8af1136225c5f588cb14c222645f091dd17b2135c32891df0d02231c5cb91d903ba1ccc25686ab064a37f45da8a2713a645a45f191e190762f928efc73503ba47668ef91d916b5477e41f8be4a3bb01a43e785f50cfa2bcc39783d707aa476e02791d3a13a157c2608d4694c3226c18191d916b611c42368bd317aa0ccc5308bd90bea474a530c829113617fc44c8be117ca20ec5f1873914c1476641e8be4a3af135c27c91d58f1a01728e9c67d15e6474624c8734a39f17fc3288dbea39b1f3c33e8556a3972f541998bd2a39316742c04de5871237928e3cc1304162ee259dcb3b176d471635486a1033205da8e1c0730db947060608176a37f1e343c48c42a37b01a40098dd4a3771ce403551b98d7a1acc62e453f8a7e15142d651b78c06081466b51b5a36a1aa435081990b461b728dac5c30b3217ea8d9cdbb0d521a840cc85a70db946c60848644a35f09241be41d581a60e7c0ea51ad80d20aac410495f8bfe193c70a889509fa13ec4e7895e9bb7376c3b551ab87ae12a28d4c8971929469e2858642a34b0cac2ff80f301a619541c690b3138e27346a18da513e6188c355803099f733ec85951a380d2005400b80131525) (ReplayFast.packedGroup 6 0x1562154c2a9002949a6215842900f1499e21a843300f14996234837ca4c720f441f8012a4c317d433886470abe0414027525fa4be2f143cb8c7aa4bf1e2c3d18bc6a4bb320c3d18bcea19331d43568c6680d301a48644ceb80d233aa81ec06920790036034800c9c0701a47014dd580d23752406c06910193e260348f889b5301a46d44d7180d235c2679c06919e533c60348cf099bf01a466f401580d20052009c0690025005e0348016902f01a440b4e6180d23982665c069199520860348820960f01a45834d7f80d235fa57fc06915fd2bee0348afa95ef01a457b4ad180d22b42027c069009d014603480509a3701a468d407980d201e2577c06915dd2bae0348aea95cf01a4573525ba4b6320c44b8c80a4b7227444c8c9ea4b31e2c1068d25058a0d2a92bc7b9108214343c0525580d233740098017002a01043c052538e721e2c3a852518c0e1b846e2493b8cb624ea927c2d5044d3ed603480171f69493645a8d29199e489c448836ea4972fe411a8c6ea4931cc439a85a30bf142a603490a8a48f0b6416b835aa48b01a43de855b0aae1a0c027524380d22bac3f5524180d201e456885710d413ede03480171f6d467603483810f0646743bf523f83324702757ceaf121e24446394eaf98ea245464c4db5839a3aba002c0051f75120e1c58235116a1e3c39c820b0eaa294452d8d29199e0f9411f8b6f0ede0dac1b7809904da0d2c1a785bd036a0af4241818d12b636d291ec30104ad3f867f08634a4771bfc6519239921231da91bd2371946233463552379196234463452359936232c64e523398ce234465052318fde1fa417e82aea45f01a400a8013002e28fa916cc2d120e324a915ceeb193d48a660489071835489e11a87990edd2b8e1ea8ae2a44b172c262857ea4471b2c3525221803a15e4158521f80d215d403c86cb02ce1a92065c7bf0efd02ee4a889290196055c05d4d518f82354290ec111070947060e191c0a437145c7f2c5ed1fc9484e47d8beaa4231ebc3bf51e18cce1e8426b852ea3bf0714352511582da100a833c78b17c5406e3e990668c27184c3aa4f9787362f4a71fc3251d89383611a8237041d13562ee84d50a5d2b360f28734934f269c4a741b38d2a1a440d991148de70f8c5f644998fa621fa1f4c37d070a0e1c0748e0c87c71cb45f48299914a23ec4818905120e2fac5f38bdf17ae22745f08e3f17c61ce43c5829907c632dc1c38f9711d61aac3648bdd0c022b340f28499172e19ac6b086f3151e23cc51c8a3b208e05541f44acd80d20a647cb88eb19960c8c3968be90956111c379864d0cce194c5ec8bdb0bea485c39a830324391bce03482991c7e2f8c1f18cb7070e3e5c47586c917ba180466583230d5622745f0872d17d21e2c39c88a516b22b346b08a8f152a2a346a18a3b14c6099480d862309ae13440598bd90bea485c43f88290fa62dbc47c8bb50de61bc47944cb7853232dc8ef8f9711d5477e0348ccb0e3e3dae19184ae87c723445f283e317b932de14c8f6b11d632dc36488d117b93dae0348afb11c6078c3998871095d32de0348299113a2f843968be91c7e2f8c3c58739114a2d6456688eb0d561b246658bdd064618042579211094e0794394872b088e2e5c90b887f0cd620a468d83030c862d6c5ed85af0dda457447c8ce917b22abc27d87d3144a24ac4a08967176a188c8b28b6f01663ca214cc069113a2f843968be91c7e2f8c3c58739114a2d645668b15085a239c4728af717aa16142f988d3196e07940ee84950942127c5cb887f10f619ac41482990e5e3dac5e9837d0456400c5b785cf14be16b43508a531a8613242a78bdd0ea21d542748601058612c451d86210c4a0ce419d818f19a93dae3968be90cd6234c44e8be10f161ce4452839b0666116c6b08a8f13aa28ec7b59212853320a4469872d17d2229436f85d520060df45e9839b08b6358414c88f8996f01a42168bd511a62bdc2f988e511ce22745f0872d17d238fc5f1878b114a1ccc39b86df0c9a32dc43d88290baa47841c384911ac22a545468a6304ca049c5b788f9243608ac8ef51e1895a48441818b5a996f01a457b85f311ce1cdc3268733085a2f54472889d17c21cb45f48be30f161ce418e8325093a48745ed85ff196e47cc5ad85d50b9a2c7c2d6854f0fb932de5e98ef7066632da71fd1e11c7d486619990f6a42b0734399521180d2077425784ad11ce2bdc0e68eaca3bf0e14908501b8d561b2490a4e3f9f2e1cb45f488a51c7e1ee45ec8667113a2f8426b91df242e1eec029878710f623ac18e842d0926128424e87330e6e48646b689f3243648745ed86870bfe406c0a4521d8e061c145ad521b8dbe03a431e8f6117b548663968be90cce2a5c4608ef723e60df41298b5b1db22f9290bc06911c6411466551df80d21e1c43685f310e62bdc47586ab0d921cac5ee84af0c020e1c3108fdd9336230271fcf97163f01a443b8875064617cc6658af711d51cb644d8899112e2f845f58be5163e477c5f38bed1c7e20ec3db8f4b0efe13bc11588ff12021cb45ef8bd717b619cc8ee8fdd0c8a23245ec80e9070e0f5c1bc83d509ae2e5c5e98bb511621e940228535140a280c667836f1122224c6ed410f821e02328fac1c9018547be3f985d910e93f7644d91df17ce2f9471f883b1f262f643db8f4b0a2a))) (q (q (ReplayFast.packedGroup 6 0x3bac2388dec86eb22944538c8f1152316c1268d51189222fc45e821917da221c44284d70ad603a408581131766034c3128a2b12fe08fc096834d091630d46f6846f237a145c1ba87848ad722944538c8f117e22f410c8bed110e22146c0847907820eec5d98c3501a624743128c9d14561eec11f8df1043e0d347308409183d123645288a7191e09344548c5b003a14543c287830f76327448e8c3506ea192c949800e86eb044c9504355917e22f445d8219114a2fb44538c8f1152316c1aa80e90216044c0888bb306ea08ac1bd837904aa094c66e8da9150e123464280d30ad6131c2e7889d0efa328c3d786af921e32722b5c8850992137c3128c491456011455f448d9106082c2468a530eaa13242638579192d12364bc899f04da0c1c069812d03a212342568c3486eb22944548c5b06aa042c5d988a7191e044c45f88bd04322fb44428375193a4a743bf8f930f5e312456d8c8486eb22944548c5b06aa042c5d988a7191e044c45f88bd04322fb4442890f1946034c44e8c8522e6312464b850f253e1e121aac25f114a229c64788a918b6086445c83750ad60d5461a83df123e0e0463c825504a6380c6a48a8686ab22944538c8f1152316c357825308f211c423780150a2e0d5432546af914a097c1ba856b176622fc10c8bed114e323c4548c5b110e221454385150c96191c357838504aa380c63c891b1222327465192a90f72269400b870918d61ab46ac820b25611abe45488a518b6229c6478515117211c42379293002e1df474487030a9e1a222b5c8a5114e323c4548c5b1efa014c2b59279077a307c1bf83810d5e4a8a2b5cc351dd6247448f8c9d18f219d4322864702961c0c382851503c21c945438afb08f2005495782f510f50dd612f88a5114e323c4548c5b0032030c1ba8f7d00a615ac61a891f18f219d489e86450c8e052c0e3929703c209540bd8473243915ae1de8d7107010dd600c825f114a229c64788a918b608642b58375243a071423792971fca4a4c3c24375914a08644548c5b114e323c12f80190ad62ecc45f88bd17da22146b883751102192c948850f02de05c46248c1f18d6034c87c917319464ac644e8c84a55322e4344488184aa006445c81c71c06004c6d48c791cfe171c2ea86471236244464e8ca311022bec9598874910306640cb88eb110212aa6b8c25506fe1c640e289eb1ae24a446d485d502f6380c0398199032e064c63c84af122249ec65188eb110321bc3be456b917230d41ef891f06fe0e0463c81c504aa380c9484219914e22944548c5b191e15ac10c88810a2e4aa495692a6a55319049585285a50a30d2440c8a5114e22a462d856b1102072c95491bd0e0631e444f92b59222328a954cc8f04aa4aa2440c8a5114e323c4548c5b043222042b592b1870a35e412a8c351c064a12440c8a5110222a462d856b039a4ac44f5837b114e323c10c92930c8e1df445288a918b61c0c63c88a7191e22e4959891b19394ace3dc8688a56322942b582192526229c3c28c8ea52707342ea8303076b004c00b8a86843315ac45288a7191e22a462d825304324a4c1da864106ab4abc3c24219914a229c64782530ad622a462d88b92562086428b8641070a0e040e6801505f60d540fe421984a637c43c285d5255e11e40e591bd253a3b8410c87dea56322944548c5b114e323c129856b0a1e1e14957847903964a82957c5d5039a0c0c00a4fe58222192a2b5c56b114a229c64788a918b6227c7f252ad88e227ac1d9846f255746f41c04fe599463bac487847108de32747f28517254b005494b4fe59fca192a951c253150d3f961bd929d0f0915ae45288a7191e22a462d88811766221444183b517a20ebc952864b01d2044c08888a10c863214772889f0c9a328c951837904aa094c8de8a871dd624444878c79193a19c47f28c490ad6011426b92771bb612a44bc81d102614a8e951837ca5534a843c252a5a54a35e4953c89f1dd54a9628b8113237a09541be889f25470ecc77552a1992e4a7e423884523794a76420884323794a6e61a891d19394a6643e887505a60c9a4c8c99112a50ed61da8e6aa52f145428b801300814a560ce81e69547005c009801515454a4e1da8d80a52309546d4864aa51f15ac2eb85a1098d4a362d58078a25314d489485389b4f369c097528b8efe095452b52898f821e02943c5c50a31220694383b7114e22944548c5b191e307c79291830216095412682530d5e00fc06d8f7d0186014c0e281491ae211ec0ef817a8d5f22944538c8f049a2f4412a88a918b6042c5a68b91110a220c44084b10a2a3df4323864b1892193433a86df039a1eb463c89eb1ae217547448c6b0efa132435686211442289c4f88d07208e1abc48d815d193a1ebc64284ed0eaa16140175287876e229c45288a918b6323c79291830216095423484751b5230d43238675250b247c63c521f8e02487a941c83f063621e2940c3d303ca05320ead0a301e6387442486bd0d7e1aec0ea820d13c149fe3c5838f118149f62ff88af1c2949ee1798328a1d30f5425384a9063e067c03c500fa1d2403a93cc3bd0e311a563598694a4ef10e421b8078a4eb1a94350816d0aea01e2939c3c50786013a754c4331d5141d639b90750e5d49c616582b2a4df041c0e7526d962e1ce46c34f198efe3c643c1526b809e) (ReplayFast.packedGroup 6 0x31246479355a3d2316a91cd2f1194648e464d5353910e22b45e38c7b187e2f8c637865d17511abe3578ca126a323f464c534f86060bd49a4887aa69b199c620534b89d213b400d8b2aa693152c2d084eca68f14f426084e8a68b328c64d890b18654ca69948c07116a323a9a1d3430d5f23ec357534399464d064818c9aa67f18ec28c533d915a321a989c2f5060621ea91dc0e31162300a5b5d23b003a4c4c5b5875d267a00540b981cd0d46391c2ba82ad09ca1fac3d987c5109d4cf617f9335854e07f25b5d313247600742758dbb09d201dc85586a1039a00544f582a708d64cd43ea87cf2676227c5b5533b992e325499cc8fd25dd4cde59f8c94a66b073400a846b24564cce35383f711d54cc664b9301992a23f464852eba5d64c02989c75b26254cbe5a188d318394cb6181932b85f61faa989c01d09d636ec03a9312a6034c046515329915a22c45fe5313a6264c9e0e681c50d454c4e00c9312a64b06540bb4deb9cca316c6478deb18914c8e47f8c6ca6430cb449f531f88223a7a91dc75b24754c763298c528337053c0a8819b01c94c56071931518ad4c6e2ff8c54a497492c5e153198bfe314a98bc5ff18194c5607188b3191548ee91d80951b76006400e84eb00ea4c4e0bb86a6a62336ec35352b58dfe4ad2987cc97261b23fc638530b9c964c263aa92e797ca082c5e44e65a5ce399462d53019196325297ec8fb260148ae944922aa47748ec00e92fd25ff1f3c3e184e8a5fb1d6c97f52b5a56a4bf464a52ffa47600742758dbb09d201dc2d087b90fa6025c35386a107f61bfc2ea92ff03fa08a4983c89f260b4ad4981d2fd193e4c064828c76a56b31e495a8ca0a5ff096c23492faa5fb23ec47f8c74a5f70c9c43d52f999062d245c68c8d179e30145f584838656120a970cca318b21b9c63b52dda5c2313a02dcb91169a2f446428c8f17da016c603523ba5ba226491d52f389f2314a972cc8909f2310a91dd2dd003a13ac6dd84e900ee168429e87bd0faa48ec9724e65915a3992725ce4b18f948ee37f90ab0d4e0fec9798229113e4bc491d8c9aa5e7025c97952f1a5e2327497bc8ff18e54bd663c864f18b54bce0fe825b08d2225c64a92ef25e3330c48a8c78a5df3274976c901185d4ba69748c5aa5d7232c64b52dd8eb64b72974ce5b18f14b9e4598e64a5cb42ac36c85d6a5c7315c3738c74a5bb36ec96e52e18dce31b296ec6a10d4e1bfc1fb92dca5bf1af463652dd91d63aba96dcdbb0d414b5e96b92d98c9e19545d252d7989a19945d052d5a5aa22dc45a8c50a5ab2fd44598bfca5a70cac1b54eaf9d5e326c64f891b18ed4b460718c03116e315a967c75b09d54b362d084e4a0d30e1c1c7838116bd3d36834896308c23d32965ccbf06d54b2603c857519bd4b1e3f58807160e42a488a52c58392070c20252c385fe11f2960c1c30182046a1b9c8b106e54afe64686b318c14af627c85ff0a5e282c4b452bb80ea01dc22152b984160e7413852b78cc6194c63c86fd18b53bae1c380e311823bac33583c917654ace22b84591975119e07183a708cd4ac63828703076b00541da52a98b42169c39b52a586324a8e23784aca36f0c943dd8292914b01dc2fb85c90b862292860cd271f4218a48db86209a7b2b4421e86cf0d92285c2348173094e12ac1de81e8915708d454a8a6316de16f45468ccf111a43041b7836b05de13fc0da8d3c914b1fa464b462f945e271c31740e381c622ac45252a1907a20fc8de529390f621d417882c70f8e0c9a944cedd186224046505205842a481255ac5f51569498619d8962914b2294603521d84360d6a789c2f90fe139860ac8f129b7b143c9444d7185fe095a6a4cd430c412afe1058752923b0ef41c148bf9a0e1d5245ec319051522ee28a8040915319ac3338b9e914f400c3c1448d913a328a1aac11308e20e1210cc51708e211bc95242178a2a1e12071c8a5114e323c4548c5b04320d5410b8c9d1236247463c8c3501c60064088848d123e039c039819b034222ec19484ab08e2004c94b87031fc922ee12a846f2439038e07180e502163df433a81e500ea068c32287370e0617e210bc355117e22f445288a7191e22a462d8219042e328c775891118f222ec07180e51efa0ef40f28e21034212bc192805291773a2c06288850032006c088848d01ce01d403981a10346247c45d850f0f72498248fc3bb1b0122ee2728c4917da2f441109173190a1ebc4d28761100616043538c6b1096307c440c46907fd12360888abe842f22941aa80c5117e22f410c8bed114e323c4548c5b110e221410b86ab0346188c07280e71456044411f834f113a32141058bd10782360210bc8a506aa031445f88bd117608645f688a7191e22a462d8887042e2f446a488eb080e06841a680e7137e3df46838c4914264ac210bc8a506aa229c64788a918b6086412687bb091a085c5438881243a0f041dd80e7186a066c0d0891f11d631e43bf929322ed352644388830fe620546de8c8486eb09341dd87bb06e92afe7be83bd1c423604029488187020444543456b9076325a245caf711d50dd68ce8dec86ab22944538c8f06aa2f4412688a918b6123410b8a870222030c90e8d81038a0eec61a891d193a1eec7bc89a50025085e45288a7191e22a462d8375190a1ed410b8df1043e145c770889d002a)) (q (ReplayFast.packedGroup 6 0x300c6458c571c9e0e2c22d895e87c73bdc4608a8f14a624141f18c6d1c562f0a9f3d1c10c8d4f969ae8b91160a2d346428c1f1942323c5e88c07256e0ccc11a83991ac22a3c54a8a8d14a628ec5318ccf0eaa180c5a78b6f06d6080c49485bd25654f8e6a38dbb0d4e13ac03a8d930032071c8e086470e1a025c89953e1838e4c929efc94511f14f7600a93a0a7b709541c253d98026375466e8384a7a731d43328baea79f116c6014ee7983a116c60245c1983a327c6028c5917620ccc22d8ee70b8242ca8efc54f0a961cba76ccc1d089630ca76ac20b17d52dae18e887a87f7004c0bb41eb8eb63b549e783fb23be130426181eb16d6169c27693490f9e1ef436c8ed900e6225c36e934508d6005c9d8c6ff0bad3b6656880790d9648e2273c7c30f9e139a0f5c75b03d52e0e17d82f505b50fee26187ef265a32d41fd86a9039a3b620f5cb6b03d62e0c95ac6c919852e0e0f593408aa32fec1c78be083d74f3c2618ed516d64ad456881eb06ef0a943f741eba56a3b545b58ad108661b3c36485a709da1f4c3dc85510a9e4d249e784c1098600748ef81eb08d6411400b889f0baa089435483fb276107ae98993d308fa007400d847503d6227c072837707be2e0a95acb6b0b4e13b43dc8ed5279e130c260934926ba1f4c2a786ab09921e1c95a91b30d520fec66d8643245611a456693d599263b9c9eb88fb27aa31629ebcc5b27ab4ef49dd53b185b64c4c43485d7002d4ad69e79349039a4ad49968cb5107a005a95ac1cd256a4ec400b51df839a477a9e9d3d308fa07240e68648a7a711d43218707270300549c053d198b22fac602806d17614f3e5b593cd8eb6351a9e5d32d054a1fac3f7857b109d4f260e491bca623006c2be93109dab1d6c76a492192424f24639890b184d4f26484890d185d248663c8c9d124230d29e3cbd117da3f9c5d953c5920e240c61753c38d9601e29e0c5ff18b14efe47d8c5b17da2f441d293baa08723ec60f8c8f17662fb462480d3074e410c23353af812a4eba9dec66b0ca62e829ddcfdd1bf94dbe62b8c0317d246945d74ed98baa005a76aced516d64dbc34c93ad039a351c00e8ed9002d4ee6208840b17ad4ede9d993b598ee243461953b3920223fc61353af812e11fa9b5c01726c300549b051df812a071472386a89dab2dac6dd93491a8e006c8ef8ed50d52225c0e686c915a24dac00b847b0baa4114661536b8d920c0c17a887b19854cf62ff8e049dab2dac2d384ed1a8e4d24264936f039a3b549b580169dab1e1c9d887cf0f7a325c99e8c951c964cdc76a907b25e223f423786fd183231fc98d8c01066641c29b7cb6b1b76351c00d93118d52477e0cc81c502ed2dae3ad8b6a80b7016c64e4b6b96d64c446dd87ef07f61a9a8a3c7cf0f7a213a5b5d31126de4cb45b59147039a3b6400b8013275e1f243e2801f23be22748d151df839a004c4878fb4a28f4c449b7932d16d62d9c9d787c90f8a477c766889d228d3b367668012a28f2a4c8a38a88a75f4e6c9d784e4a6df4c445b5936ea0870cb482153b185ea0c0c43d9340a6a332849a88c9ea6df36ec99393ad26de3b64350536f9b764dba9d7c07724614eb618187e8a6231d6c988538b9a164e2c35053aba2962a129d4cc87105632429d3d04500f14e466208bc9190e314c9c88baa96170e2c58553a58c96190c33d9062a747038c91d8ca0a7434c1437f83b5002e004c885d10b23454e7e4269198a18f2a1c8638a88a73b1ebc9a0539b8b36130c27253418d5e328c9a08c9ea73347043515397a05e37f29cacc1b17d20cb41f75345a68a41ee977933920f54e4e624865118b54e4627c8fd286ef052c1bb8152a71f19cc91c538d994622b4646538b9c8e130c0485389a38e2f529c3c8fb19294e16603838f17d9017627c805ca7070e3c5ff53818e0e005c9bfc01319a54df60aa9320a6f732549bbcc9726cb2404616534f8182045a99dcc97192a4cce47d8c92a62336ec988933326754d2e2ff8ce8a6774cec9888dbb264e2dac9a5934f25b64d949bb937a80e31efc038537b87c2132427487bd0faa226c64b923925f21bfc47e93798026007a9b2d34b25b636ec993936526ef005c9b8c6ff24714db63308c4ca6cb36ec27487bd0faa1a9c0ba88c5007a42fa9b1ca93217a2a1a9a7cb6b26224cec9a583e11b764c9c9a484c90f0e1f3c3e887b709d213b400b80770d421c1c37f85d50dbe21ec193846911364be49b38c96a69736ec99393630d414cee9888dbb060611ac17a86a707ee23ac99d4caf995e300c1c48c30995f32ac657533ba69221ec99d53119b764c9c9a4934f26da11ec988934b1656153c9b286a10baa4dc444b8cc3a6e6330c64c9375920a31ca9b9cc9d18f2246c650537190f6124c475536f96561a9a9b6cdbb264e4c449a58b2b0d424dae37f92b50f9e48e2595c01700262cac275536989f249f29b3c8ff187631bc63691e918994d8e95a801726c3004c542534fa6924d1c6dd8b6b01260c0c17f82f50d4e4d2c2a8934f26c221ec44b9362a6cb23ac24a8736a6c71e143ec889f11d6493c248828aa6c3024c6dd86a7225e4d3a9afcc9711a6305a9adc0e326b632829aec0e3191622b4650512f91d6227c2208197225e13aa9a7d34f26614c9605f9324a6b722bc62b493f927e4d664ec88949dab3b5464a5357990a) (ReplayFast.packedGroup 6 0x130c142933aa603106c38d52ff81e62e2a97dc2f305b5477e21491db853a50528a5cc0308a230c28a2c6671875431e4898c2c9fe3321c629934d1ea317fc6e24a85a7062f9213cc29d04f20b6a273c20b17990f8e00b832727550a167e89145281a005a0fcc285112e07e4350859b09ce48e48ef875b1fe107e61f18285112e431c7a88fd122960f840fc81eb09921e1c9758a8528724bec9a292390db21bfc37e80151cca0a9c1fe92690eb64cdc725854b0fb6153c95484a1060a093c97c8c9723b623f463f931b18020cac838454b8632152a97dd2ff05094b3e98692f8a18f0a1497f90c6a1af2ffc629884917550b9e52d832b07160b9a5a3ccd3168d431e0f583e321ae4c048a59362850b07ac1f18285218e4b3c6dd83f8a59f07ac1f18285218e22741fc922b0b3649a2863ce8311d64b3c68590c6a59f3a0c967914b1fa2023c9d052cf8d3e0ffa86bd0ab0d3e51221fcc6a707f21fba142c3e303f21d6c9a3828521ae3d447e8933b11d610cc21684e926921f4c1149447012e175497d50d78d42166c967454b84860c12142c3e3268e1d6c86b81eb0fb21f5c36c854b268223ac219842d271624846dd941b0dfe1a9c00a83f904860c1414281fca757171c2ea887aa7171a84352859b02da01e29a3c3e327163d449d550d787c607ac9a38ec121ba1d6c9f490d7055a0054a2cc17308094fa63dc87bb27d1435e3ad83e321ae36ec8a553478eb64d1c3dc84e8a8af17442ea8784a68f1d6c1f181f903d613ac2748dbb268e01dc3e0914b1fa21a841148a85266a1bfc2ea8eaf0f0a3a1c2168920a66b4cd41288014a8ab0a840fe545390922a6aa28cb91169a32145e88bed0906301aa27c8fd192d513664488fd191d09e613c83049dab3b545e7544b811e0244046939ea8930ab420250d7803e435c54341f9a79a07e42a7875b09d107e644d875b03f213a43dc944483f3227c0fc9304a88f005499a8ee105e621ea0fcc75b09d601dc1f1889f09d207aca2287d3288e088c0fc83fd084e48aaa23c3e303d64c0444f914b0eb613aca2284e92692511c03a922b210e109c0f291df07fa038437f835b094621ec17e8850a88f42ac8635445913e4d0299ad335002950763f4940d109d4c063ad8dba87c70f8c44b9300822f507408b4b4b812e2d2aa21ca5914164e42a20c25506f94c063ad83e309d21f3c91c83e30eb613a43de87cf09d601d46dd8d4703d613243c39445288651047189300a8870efca21544587c61d6c27487cf2689510e1bf91c10d4d51069948c85183e328c6478c9d180e1ce43fa8b43066650bc7c29070a87f20ac3b8543d976a356c5e94e31a81a451471850b7a16e50ee2088fe6a7334e6432254398f621ef4274531f8fea4c7aa1bcc7b178e30ac58b8be2a86b17fc3278e04a6db3c7c9b68c36a333466462c43e38eb60f8aa19cd431bf9395611a8e54a7b34ee49ec8bd4a863041c8de542f8dfa1a82a16c873095950ae66e91bd070545066478c492726316c7c2862522822882a14c2411ea9509e0f191c10d4950961d38baaa847030401e4f839f06307aa10cc1d0d7a3042a0ec1cb2839507e9718ca0a83b070c351541b8e02506c351510b907e498c8855293a5261faaa0dc1bb0e65506618f84aaa28b15ec8a25417853e505618a82daa8270aa40fe5411807a00fc00751438af6450aa07cbed074230d2a00c57b0dfe1a829f7cc511b9e2ea27d5c73f1f554ef66268bdf1b1e2e921f8d3bd18ae19545d742e987e20ba41f753e7919e4fba9ecc41b18114c6614481489d67065c75952db97e637145fe4ac783422b1a8ccc6bd189944be25384ab07a639fa107c991041d391e1998c029c57466476f8b2687c7351c1f18dbb1fa114f607b909a87c714f41f140bd817a00f229ecd4709d636ec03a80770d4e05dc00c923087c750046a388d707c607ac3c392db281e1bfc37e935f1c8e4d6c35384e9269214f42a787d91c96227c9ec91cb0de61cdc89781e516562a3c9f3940b1c552cae98c8a3a8a7b05549ad88d70f0e13ac2749349165601d42a787c12382227c9ed86f311d61cdc897840703ca14f49f3cc1b232e4f9c650453da6b63bdc9de88c1151e14f464b540f87c6330aa06c7e905fa1fbaa05c38f074e2e6285ec0132346005485e83b4a81331645f58d8f1761501e1c384aca80b0a7c3f5540382e202329ecd3d904920df41c283c1269d50061f19340a7ff1bf432153fd91fa30029fdc319094d4fe618c84ac87c7351c1f184eb1b7601d435086a71fa21fa49318d92a7ef30242288beea7eb077484353f38e024c129f8c8fb183d2ac655883eca7df10441f8510b802a442c1da53ed85521faa9f5c2a30fdd3d8e0b381711ec601e29f0c6a127c21a9a9f4cff10fba20ec3f44f639ec602329f2cc59191a371462351cb9c9e472a9f1c37f06fa00f412791bc87c74d7c0f584c90f0e4cec6a392db09d2153c2a587b90fa6392c9ae84eb1b7601d43538d93238205540e380ad07c61bf439b88eb225e079444f8407093e0dfc9f28cb727c6306c60193e788b64dba9f1cef70a7a2a3c715d3bd118114f66d689d5182e381c7348bfb04162eda1f1d33b1a8e4b6c274854f09d636ec35380751b261ee4056935d1c961f4c29e86df26be07ac264878727c64f949f38ca5113e0f8c5f48afd168a2e2460d8bcd18ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47b42368316a26b3c748b58fb502e61aa405591ad1c9a44d27dac0131f6918464508610a7432d9c5494611a67645ac78e87c50f8e4d74982922b11f61bcc6468bcf188e468c1d2817308da07740e780e90cce38243088a8d0212049c62c93758bfe24ea9a4c3851535488e9968e94a3db1b1c9e151c38cea2b328d6cf1d22d6409c0b986a90156190c32581090d1145ae996902ca28b47b411051438156192a89ad02d204e05cc87e922320fa4b22816c83f2359409e00b91bd22d53c762bd883d0fd12476234891c9b2711ac6c94e418ca23c724d8c95b13620c426d3c577002d351603b91c28eb7198c8a2461191f632345e78c4717620e94022846701a6369a2a7c38b065608d46c544e18cea40b21f1c2d508890c5e191926928d212ac89a81dd20fa0ff49a782a105920f8c1c242798d5205d4150829d0082144418941f982ee09e40fc85a71a890c4e00b81730d5109e60bb81f90b4e09e4364875b09da1ee4661427984f207e42d3817709da1ee49a04279a73a05da0f5c6430cea39020bbc4e102ee07e42d3937528dd05de3ad8dbb03f2169c275831709c21aa436486cf15a2006c0f5827902ee06ec18987d926962bdca0c43138eb636ec0fc85a709d60c5c27086a900361b3c13c81770376024c04a86c915a207ac1898cb519b621a4165861086274d244289045269509e63ad8dbb03f2169c275831709c21aa45689349204e07ac219837702e6153c3ec86d90bae005c18982788a9f1d6c0fc85a7062e1384568843307c24d7436488d709da153c81386ab03d613243c387d3113e190c1fe8ca5058e4d2c69e84a7070e1bcc8a193a128a2323a8a1cb451712322c5e6914319014e8648293bb18994cf66458bcd190239145f444e189c207e42d3875b09da13ac00d854f269236ec18b91b30d521b2c9df44e183f2169c3ad84ed267a1f549ba84eb269236ec813831703d646cc35486cb02e601e41bb86d90bae005c9a293a109c14cf60fc85a70eb613ac18b91b30d9636ec354801b09da153c9a4933d277f05dc0dd8734a67b4d04a3a81f90b4e1d6c6dd831723661b2c03c837726ba13b42a793490d5607ac26487870fa648ac9348acd06460fc42538387267a0ecc9ea533d9c964d749df8bcd1902315c5f4820b26794efe9df946aa8eb07e42d3875b062e13b42a790270c850f8e1f18258a8e7378c7c150498d961ca48248078a8e3038c64588b5180551be36493d6a8db1cac255546ba7763162a34c32324d212ac25381e507b9519e39c8486a8cb324c4888c70a8c7010401e8648a8c30c8c66d82cb225d517e93482a51d065176112832324d20b6a6a2c7b10f7a13b218bc1f90b4e0c5c9ba81eb27ae1b24365871f268a01e43ad84eb28860c546a253d7912e48e29bac7c30f9e13b297dd26908014b9e63e92e71c094ad61058f7aa1cb302c5de8c3f17e6395461044c385fa0be43c24317862e07e495a84c29f8b2bdc25590e5094d3b8e481937487c70be497d431783f2130c36486cf15a20f8c26085a703d63f14a23831726962274771854f09d93b8e57b84ab094e3b8c09d86469f8b07e426186c915a2169c0f5934b15ee0c8c25593ab1f89450e2418c0289874cec1f1801d03f21a640f58cdb22865034a2180170382130c91882cb058e18429e6d35b27ae3282308c4ab2695130e1528ad126090f8e9e681f983f2130c1f188970c221a82a2dd43917d5511e3838709002d510e37f8701002d50e66238bcf190631dc32e8bb0a8371ef402944e189c2007411287db09ba2adaa0ac6bd17f14cc635e8c708c2307e42618611050a4cc29f4cc55180221245d653a1884e0f2c9b3539197ca3d4c5e4536787fa0bc425351db870e1d7663e8c411792314c5f28bab0bfe416c56d44e18eba138455bd26923b601e2308c61107c61f3c3e181f90986006c55b84ec9b270c742554ab780ea364c353461187c6225c3088ab726cb4edc9abcca318f24b3e48c8c34956f07e42618285192e0f8c3e887c303f200743e7889b2692130c7e8828507c218443db81eb09921e1c55b8707002e0c74462887b20060df49674ab787c21b7c386809704b24d9c55b92f88c230f8c44b8610a6134d9464a461183f2130c38086ff002e503437e83e30f6e1f443e787c30dbe13243c393a10c224c249ab8ca2a613325430ac9011852308c61591e91841184639292eb1cca1b7c18e81e5113621ec4148c971c961844449861526122964505939126d3416c61b86691741416e3288655173d185661e8c4f18f6416c5d346119c964da49e2930914a229644b18d6d0bfe184430a8c3714462e829e2cc3d0cd22e9a9b4ce4b26d2510c9845369987a313c9b48c7aa7431f0c9a488c30e6d4e2e4808c29184630ac9a3d16918410f8e0fc84c307c61a8256fc8fb118230745f58c831daa462a1f1c1f90986006c1f193470d4e3f4456f88eaa70717fc62b43e383f2130426186a71fa205b414293470eb64d244758433085a01e426e83e3253745746508c99121630c28aed3c525350f8e8ae87bb07c545769a587871c9645743ee534ba50a3284618890d18e94a169428907120a309a8aec6df0dfe1bf400b831b10f620a48ae8c8b188a315c27c865126954576916915c87c70f8c421887b05e61e127f8ca8d024e3fc28aecc49191e316c7c2915c9fe33fc4620534783f2) (ReplayFast.packedGroup 6 0xb6aa5bc21b064201cc03b83c724ee52aca58941706b63b3407054b5808e14e2a59c1dd0e56498c43d54b187a652be0f284aea95b15f458754ab83ba19b2a54c575215547d69df91f50025529e2be8f1d22d60c4aa52c1a306b5528e0b686a8a94305b43524fab82ea4efc6c184050e120aac0094ebd8bea1bf43388fab1d7a1cd441f81dd1f69527e8558e830aea49a2a4ed49928bd526e41a84fd0ed54eb69d681c51f695266235846d1f693af641e85eb0a163af2a4bc57d27a9525668b8176a927012413a4fb780263eda9d3cb07274d524699788cb1866468c934948f907e0c74235920b095552361ff83fd02da51e2837c8d320dd51de40381f928ed522e1d9850b0a0e4ab459b93e2a9131e1c93b9483105221a441e883f1ab6468c60281dd1bd1521e119883716dd52162cb8750a90717d48d6947d901241128d6c07903c646b2a3cc2a500f151de403857526771b1c2d6526f807200dc3b7514395a249d271ec8050d9217d447585530e5e067433f86a50d4206ec2ba8af703cd387e2ba85ac82ef1e1c2648e1f02ed0b261648e3ca26313643fd8750a217079455a4dc9885a23aa536c3a5100229a4536895701aa3f246e4834e9fcb06ec0c981e69f6317d4338872e9f5717d433886fd208a47b4397413181d204c26f5c111148f141c02049c3a55a0dfa4a0c5f300f11be63338c0a818f227406345b58e021a922a3c92514750d9e081803c86c71cfc3b540c7818e4d0218bc64b0a8e191204dc65b09f20d9c04d40c7862e031c4508ca3183e233c3e28c490f8e2f446508c8f169a2c145c8935d0f0e2fb4982832d08220e941b1866711822a3c6a18dad069a3d749e380cd227a3e1451d808b1f550fce5668bb286c72f445f683a5183e10441968c49191e2d345828b9100a6301c11a866711822a3c54a8a8d1a8636b45318ccf1e9234b41a68f5d278e2e2c7788201018a03a47c181e5029619d462d8f851bd642840458952818f22840634311a60a23ec8f686fd152605ac352429b91f63072063c317265e4cec40187c50f8e014c9ae8787018e322c64f8bcd188a2fa460d8411260a0cb4915836307e60a6c62b84f90ca216d44de892b12820c441d18baf03ca1be44dbc8ef1fbd1be61c384f901361dc407482631f6205222dacbe918360cb478e89d7155e4e541f68155052e1fac4148867107e23e47da86df08e207740e78735020e1a1a14dcbe918360cb46228bcd0dfa44f414d8baf1372270402283a30cd226b46d2939501a6055409786a901d2450a1f9cbe91836327c2088bcd10063c7422388f311e20fcc62b86510b6a0e1c1d18baf03ca12b4254831d0646110c7da81970e0249ba2dac4f9065a10445c48b4515fa3fd451089b914060d347ae80cd24fa403c7d543f3888e2fa41968bcd17122d1457e88031e3a1bf489e829b175e26fc4e080450746274c5318da51fe60fcc3b8822b0cd214dc2ec8355070a3ed49508b6a8b1b049450f947687e713bc27b84f30c86192c7e3864d01d244c44944363a6ba306c982871117d20cb464f8411179a322c5a28afd265e3c743458c03046a116c1c58ef1138e272c4e48dad13aa298c5578d2d069a4e541f6820101620a5c66d87eb1052442c3b888f9035213e427b84f30df224c4523431189f2281c4de8a25065a10445c48b4515fa0d347ae86510bfe403c0668fab12cd0a6e89e8fe7175d031e18b932f2676200c78e87c50f8e214c9ae8787260a1bcc482890711f62c045a48b8d191a30745e78c47065a0e9433388c1151e2a545468dad13aa298c66781271e4652040638c5909f20a6c41488f111de20d43f593e50c6e3fac14b888f0c160fcc3b781b11e510a6e27c81271fea3fcc243809b0ee223cc37b86f50e7e08cc042829b1e51031e1d288c1151e36b47918c47191a2e345a48b010dfa44f45d88dd7018e20a441a88370fd20c442be80ab0352192c7f2947c818f011431583a511822a5c6d28a8d04ca2a5453189d3171a2d24580868b018e23e42c681af06c613dc2da8536835f06dc0d7458d85ba08cc8d18771022613bc4e140c7874a230454a8a631fe62a3c6d68dd7008a3c8c54b8da513a6117422f831109ee14d429b876b0b1a1cfc7eb8953125a262c06381d702650c4602283a511822a5c6d28a951b120494042895b143e26dc4c494790622075c27982731a62031c7945481980a3b9c680547f88220cb41f6547da7da00f2a3dc3a5075e2e5a171c23305c506be0d78130a8f30ebc02288c1152a274ca3bc5350a6e16342f0547597720e645f74317862e4d02a37d2691101045e1c2837d077a045a166c429059a0ff218bc31710064ceaa35d1ed2609452e8a58ca0a8d3311ca2ac6bd1875514662384f918b1179e2f3887aa83311d42398014862f227418b4305880a0c140b98014a7e74cb40e68fb4a7bb15f426387e90ba65072427d0ab055a07f42bd87eb0602213a18bc31726814f5628384c6a7871a94350816d0ae201e29dfc1751a1641f41ff86a923da06942ce86dc8c2341f430851ada3da154a89ac4291d0e5152308c00d07fd154e39985530e610c5e99d8f1d22d60c5c1da93f31e3a45ac1da81730c2243f435283ff20fa0694964461188da48aa18bc31726763c748b593f327b90c5e99d87c50f8e18444508f1d22d63ed40b991350d4a1aa42ba93052456)) (q (ReplayFast.packedGroup 6 0xc9482684ad07a61a1a0a1c6fd0be607e42d685711c921a7c38086ff0dbe031c3e98229292e413433f87d3292a17cc0fc85ad0ae2101c063935d0f0e514c43d8b7b095a050c8019491189e17fc1f45453880e0c74249849d002600547398aa32856514a0a1c5f303f216b42b8878710f62dec4288ee10286023aa4bc72303ca49aa0a1d04d095a0e1c0a188c101862a3c54680e91b5a049c7b08bbf181a082c70354958c9a0fc40f2904ca8bb2ddc2e08b2b282e0c4437e889f018e23ac437886d15f6078c39b84af09565174a4887dd29621a1aa48c7d30cfe0f72a2ec7010dfe11bca219360a82f51dc402848a96570c4438086ff0dfa170436f8b77018e241c9ae8c291856308c54e86530bfe48b439c889f120e2f5c3c3880529b620fc475932d0fd648a41658f8b11a60cb41f48a3b17e22a3c93f45c191f6170464a4adf8f0e12ac253872303ca0e1c02788c1292a15622e0d22b06224c1437f88fb0e02468c18e86fd18b217fc32980c71906323439c86df16ee241c9ae9477292220fc90592c5183a17043ee8c4709f2385419686f324ee19b22e0c31d258a23ec3c387d3210e2f3c33f8bb10b820ebc23784ab080e49dc56f431196ee24141888b2b26961a84638934f900a15d42454b2b86222ddc063935d28ba1a9435094891d9a392c5959417015623ac2168af7087e47042f9864b1d912caea448ecd0d4a227c3c387d30bea154c8d6872f03ca077440d864d0ce223ac9a7842d093e12549af837f23963bdc4608b2b151d522640e843d11d551761888b7727434e84766922ca82f21b4a608afa9d9b51dc40280791d9a23aa9d0ce3d245941262fa85530e5e06ec33f81e69c7b2074475843300e61a948e082cb16ce38f478e87eb0a36219c41f864b0e661cbc1fd81db0d0d0c4647d831119293bbe19283c7094e2dec2cf942e96f717cc0fc85ad10f64c4c2b6885086232dec47d80c724564c145bb947716ce3bbc03c87dd03c65304398886d10ce0c44766c1970d490c469158325260a52c434387e90622487ca5e4b7b91f62dec997922b260a2ddc7668c949f8b176495e4ecd80ee30740638c83191a4d743c388091dde1f7462394b70cce2fac1968ecd05963f140ee94970e653f165b38809297a2a4c93187ea9d9b2024191873929623f145d88467074e1a9454781711e8e3b340ff94169ddf154ca4181dd107a20fc8d14b7b91f63234915930516ee342c77787d3064a311c3339049274217cc7648733285e07749e1859f0ada2a4c43d91a3054e0c0c80183fd09c2101c213849f00a22ec45f5828b01a6119c1d381ff16f62a3a9d0d4a100f1412691588fb1dde0c945bb8d0b085232547e2c073160e0a8c9d04eef91f6031c646922b260a2ddc9ae87870fba2f3c2fa85530e5e07940f181dd0c9a2ec41d78d61152a298c64a9477235a01dc5e78c830e722c1c15294bd291251725bbc0c7120a4d743c390490d321a6c77786cd15a21b3c364881d113e4d2c6368c6f17be07e41918af727565354a698b770fa63f142fb81cd2626517a5bbc73920de2f0c10583a51e8e297c54788c1194a1c24638940d29722ddaa6ac3ff1b6a11aca2fc01716ed3bbe824869911f64c1436586ff0e0247b48d19387160e20fc77752c5a4d211ac25550498d56031c48292c520921f74a2f86cd15a21b24190889f26961d6c6368c6f18762f7c57b84d7132e2e941e984a7095e06fc63886cd15ee2b44190881d0d925354151931124c62a2aa2fc0c720921f7496288fb26ba4c149158c8d1906311c997873909ae32546238667064a47b43658c1d191a1aac583945f17d60cb44cb8bb129620b2ca6b8c590bfe4e5aa6bc675159a525e43387eaa8bf1b2c583832523da1b1ca6292770cda4c4415194b31525412696280c7120a4d743c387d320921b3456886c9103a227c9a58bc318da31bc8378bdf29a607e41918af70e72082c1d28f47151e2304a2f8c709e8f294c6d68f471475517e3268ca50cd61914a4b8ba5020a2b74a5e803ca0934b1447d935d260a48ac64a86c70bea1f4c35588fb0f0e520c41e883f2346077455a87351762193433885c118b211c42ff90491b8649dc379499788ce034c4cb8a8ea5c70f1c10d828aa58b23ec48292c525c61b2463852e391f6241464a92c5818e4b143ee92e30d9a2b44364880524ce0c8415294a70546457c54552e3a60a48aca3b86cb23da0c949348b07054a0a8ca53915f15254b163e992c50d9a2b44364880524ce227c152934b294e517c8af8a8b08060714a5e52c5a60a48ac2fa94770d9647b49d382a5107a20fc8d1817308da077496281cea1834b8c5168c569bc30cb410290c11bc228eaa5ac94929694606a6b91429c0338046e68d270d7e4602a6dc80528ee536693388eaa99f111c225845b1862533c60154d58d922b44366880529a9535e1908805294e10cca6154d5a08a3c742fb54d398220cb45ef54d1853e490aa67caf707762822a66c0a3013a2db427c8536a99711a4a46d269291916de2de85b723c153267ab888f01150d0e1a18624a98f51dca624437864210daa62c325078e49dc25354778be651da21bc3c7086e129a860c4d714a6350c8604ddf8c52188406a8ddea9870a948af82a3151153068f694bf8e66064c35254bd9e3a52ee00a883f27d952e62be84c71bf6337a151c2130546) (ReplayFast.packedGroup 6 0x65c65182a31686307c18b83f30fa631246508667191e1ce49ae8787097e341c54a88c10c2e49dca3b8c968c2f065c1e383250fa6050c65094ab0cda52c425381e317660e6c603846f076a17b476494011dde397c03c44bf990a1f4c6248dcd192e1fcca3b94b724ee01e40f1866c87e73214647873919422d345828b9126ba1e1c3ee8bd10aa617d40f2872f07e62ecc33883af18b63e144608a8f152a2a3454b8a531a8628ec531812722623f0c19c83f9279a43ac26880d10c26253a1fcc73914760ce419d8a5322621b0c4a78a0d0c2e12fc493431782860a8c60f8ca31686065c0638c85191e1ce4650935d0f0e1aac18b8bed08220cb41fc8bd10fa6312433384d7132e2ecc5439305064a47b4a5882cb05b2535c64b4a8798b63e149cb4317862e4c12309cf4124c2249a18bc1430546065c36391ed24ee0c8c18b87d3296201443098c96862f065c8f683230d8e49dc35581430546307c6518b43018e3214647873919424d743c387dd17a217d41f9831703ca07743948bb3009e0ebc4608a8f152a294c6a18a6302ee15642778b4f0ed60ecca45882918b621ec87580c5248d0c5e39a8de9095e19c46038eeb1f0a4862151c143032e0a8c0a18197260a0c5c8f642a3992e342c1518b6724d22a1c49ac80729510c5e64b842910120a94a53831708050fce326866b07e5065e0638143190a323c39c8ca126ba1e1c9158935245a307c920934b113e2fb4a07832d0d4a1a8471e819723824124055935f1892192c3338f85159537867008de08c2f134430b8a3b06760ce449352418d924d2a916c9352456050c933881b086a10cc9208ad11a162a1ca548c96926b48ac49a934a9e6b325c40282a3294e2b4418b8ecd854a100a18bc69d02ea4fac54342a39a162d9c54382ad1d06100c0e2816d160e52f20a1c14326ba322c0638c8105463b3418b8f35080e1ce49a58c31113e1bf437f870117d2315c7da91431836234c225832d245a4606402883f0fd60a5c2ff935907d9450e364926711ca17cc0fc93130b5a1a7c20282fd05e221ea766c3170546050c7668f3591ce37e2766c2a326961b249d04e3d9c7a3b3218bc2a302864c4418b8f351bf1430636f86fd03c6315c25585ff088e47e279acad10d32238c19193ab1e6a324a7acc1cd1eb13cd6a0693f31eb23ed218bc2a302864c4418b8df98622324a18bc14319260a8c56882b526ba050c64580c719024c4447186cf0d56227c379914318360cb4469893511ae3c748c083170fba3114860864b0156146c35493ad28c10c5e63a873917122bf442987870fa62f34105831718ae3294a1a85ff09b225844b18d071442386c6fc880101aa3cd28c0c32315ba4a84a6891bca287050c06382a32622324c44f880506223c748a191810d9a527249ac6c911d621b449a8afaa6234d2c36488eb100a48b2931c32d23f1482e88a816d1d7b0bec1ff49358d9252fa151c0c7028632046458787260a48ac64f82a3126a1b7c37e8c571d7a47a46224ebd99163af46495127865a258a75ec7d3179a17d438086ff1f6a0c742039477107e3c3c9349277274e21ec60d8be90d961fcc1969087158619fc1d18bae926b050c649922b02864c141519477126a078c0ee8b0700f252f41658cdb1512498c57749358286322c0638c8126ba4c1491582a31d7a311464f916918ae51dc9348935285e1a940558b7b832e2dea49ac1431916031c640935d260a48ac1518ebd188a327c8b48c5728ee49a460d927717d20cb43ee8325080e232c39c8b4515fa1e1c35586cb23da2c1c15a82cb05aa535c0288baf01a6288c5108a27145626b44b18d07047e18143018d27069a08141c3838d126a12b41458c03135e11c44f582e902aa360a75ecc9f1196322c39c8c9328ee49a493b948318362fa4430883d107e0cb475e8fb518ae07742ff8553156a258c3558baf144242027dcc46f094d3c3e18e883f24150a8e0a182a31925397e35085cf10f6491c99286a496ef358c70d4b2b939e0dc22e0c29d07f90a8e0a18c9f119648ac98280c71902322c39c935d0f0e51dc15186df0dfa1bfc3808c571f6a47a42ff831d107e311490587d3095e12ac9628bcd070e111c2378c1b18060ccc787449f938e0daa151d30528ee050c64f88cb2456031c6408c8b0e724d7424f87dd188a13b419294b109ae45a40288baf18ae19a42e08c1b054650bca0086a5015605545958be901a62ddc0f18b7ba382192a5bbc32d082212bc2558387088e0d347dc932096570c94a3b94c70cda52ac4f581e325c601e2151c3250b82306ca588baf0f0e1aac36591ed160e0a8c3098be90822034c1968629144228ac694823f29720d345448387296612ba309d1ed064a1b2c58382a3298e19b49719311296600fa2e0c5c116ce49d440494c28b831b2c8f68b07294e530a24fd47729062184434883d107e3af47da8c5703ba17fc25784ab156a0e1c223949908e22ebc60d91271805050e4828b770b82050c9a5831118e10fe610583a506963d1c4df89b9151e341c4b1861311810c464028f1d269e23ac3538fd107f2503421f83fa828717041888b77018e4d743c3889f0dfa1bfc3808b2b29121bcca0b945d080e10b457b843f11ca17cc0fc85ad0ae252540a187dd26c20c94989887b2006366c8e58b7b03ca127c028940b051607fc72f88c096f7))) (q (q (ReplayFast.packedGroup 6 0x349aa48c3bf0f9e1f4402981e50d0205440a9873102061b2c0725485973e2ef461b8bf301e617fc1998235212e0dcaa41c1f7007d51de06387d10f9e51dc39c88ff178630ec6089169189a226ca0b91f729a619ec208871b07462e92a3fc5ff177d505ea0b8644a8ef031c3e19322938b011422d8397138922f663e8c9718a631c445e86e714594fce6a193f31bf9518626b930aa8bb006c08a54539aee08ac1be53f3a7e61892a17c6731b3a505e32180ab247d501e16782d509553f763298fdd21d54fce0c784e0a7d717cc3638ec8a79b17cc93b53ad87162fa29d3cf9f244d48fe350923f0d514e86079839706dd3c067d08f009c7b035471e507f81ee033483f539793ae0fba7afd3151ebe315a9b0cbd71c3a2e729acc5cf0b014d5639c8c2aa69f2fe45e98dd117314c962c99484a6232f8439c8be2a56f174c2e784c7012149069209261a3da1a82923d1ed243e1a824f7c0c113de1aa42ce86a4a48315ec587522d8e72258a90cc57b1645457e0df81c902a13c3698d8f0d1801450e18f84a4a283307462c8c050bfe0ccc4b1513b98b242045f54f35991651c479a43fb8376064c1fd512f8b3a1aa2824c8cf28fd410e34d907ca00f0ccc208913a9f8b2c1c78e4f359caa300a786c33314753bbe1d28b1a9dd7194c62c4b7d96fa53345b44ee3802a005c52748a5914a30f248dc76f06ca258a45ed3311929229663d8f51189d1f6661b8bd90bfe449a3ebcc15181a302c98b8dc48aa7078c39943f387a612b2142c57d0509050e082803c818f1e1c9ae80c702861f643eb88a5148a2e445828c8f1942321464e873926e6457448d8553113e2ecc1f98bed074e316c32f88c1151e294c6a18d8f2102136445e8c969d6b101c216834d065a307a45ec8d70f0e1a2c45e87f315d61d4c0c0820d09c1397e3fb894f00220d3c7a0874f0c4938f60668ab8948b050c0638a4518fe240c6404a45a6ba050c06387d90fae229471e8c8b0e723264415890b1862242463a8c930d92227c5f488bd11ca20445758813148a50048d68c1b0e02234c1968fb50632430271ec90322ba3b8c64485530e722eb4648889f17ce0e9c45e8811102629148d68c1901a619ac37e88d3065a4c6c3a248bd8d9207e445e848a87e71b2433883f295cf1ce43118a21144e258c683833113ef1ce44fb4a4595d61b3c5738a4493ef349455c8750929b25344fb43f38dfa0fca70fc8931c3938065ea83a717353786152915e9a7b2b445a7c31f094d2b96074815095bf05d40484a8791a63c322a9c3d3009a1b240f2867f157a154c80386ff0e02443495291bc948b05b475a9114917b17bc70f48a582864d02362c8fd18e5185e12188bc89c3019c52286c4897f0e3c6ec43f9855a07f21f9c72f0a86190a1f4c3a1172d0c5e338864285471b1c2f7872e832f315447e8c588287031c9ae87870286323c6508c850e72065c36f82a307d21f4c62483f3064a227c95b8bed07f21bf43838709076a122460f8317151e23042338387270a2ecc2378f24862f31e462488d7169a2c145c8885314a637343f984bf0b0a17dc18b44bf94a6349c1068d431bc11226216846b225e0ffa1fccc4909ae323c39c8c5b22823d4451789f314a62a5c693834511810fce0a18c8f07d21f4c6248ca10f0e4d740cb82a326964adc36f889f0dfa503c62d88c11c163d421f4c2a311ae065c0638143190a323c39c8ca1169a2c145c8885326ba1e1c3ee8bd10a420fa444f92b7097e2fb21f4c14326ba031c650819705461f749a5852117a21b7c6428c8f0f0e227c37e86ff0e0217d45f68c5b076a0e9495b88c1151e294c1fc8e1b186a1fcc18e887b26263e1480183e907e50fe637f8701076a227c5f686c914a636b470d8b170fe6307c8a188ea85474c140a182a30fa6312465181970dbe031c6428c8f0f0e1bf49aa42a38286328c0cb80c719424d743ee8bd105462d0c60f922b260a32143c386fd0dfe1c042fa83b5063a13842448c5b191e2d345828b910d164adc7c283f9118112261d783991766301c0f2846f280d0fe639c8a8f152a2a3454b8a53154228ec53181271f8644c4929833b07f21344470841500590a8e982922b0286031c3ee819719424d7437f87010bea0ed418e84e117a232146478787256e0a8c5f683a50912386a270c31d0fe60c5e64b883f10f50a8e95b86ff0e020ed42358c85191e1ce43c3842726ce2b7c77583b309de2a545318b4e832f031c0a18c85191e1ce4650935d032e0a8c18b84e10fa6312426b8617114a0c4464b48ab91d612bc0ef8afa914b227c5f68c1f065a31241928c790cc61aac56888e711c6265c4528bb3208a0f4c50484af262607641da8d1b107a173c9af8ae5150d185e2168f3489c3050c65082a3032e0c5c63c8663113e2fb446b80c7190a323c39c8b4d160a2e44429935d0f0e1f745e88521097f082c1d288c1151e294c6d68e1b0eaa1fcc26c84d107e612fc60f8f2314d912fe216846911d60ff456882c71a790fce6428bd10416323c39c8a8f14a61d542688a9514c62d345828b91180e2d3c19588ab1e8d0c5e0a182a30d9238f464b42a3a60a0c5c0a182a3183e328c5a18197018e3214647873919424d743c3868b07e61f4c624866709ae12fc5f6832d0c2e138462d8fc51d91185e60f8bed082231243339042897f050c0638c850d16) (ReplayFast.packedGroup 6 0x2d0c47f8c1f190a316c7c28bb3065a1ce4817908081c31cb432688b90d0603849a9925a81c32d0c47f8c1f190a3e14624832d2a0502fe05f819501c13e8e7d19364a92f30845ce80d314454d4e62c92e1145a311a7d1c72d113605dca7a88871cca4ca47d183bf1192540433b832526a631e4a4b8c84a9eb1cb444d86ab117205dca82838707aa0efc1eb88c7282e53d432184ef2a1231b45e18ba529a22fe2a84d1cb2a124cbc47f925b179e3b54a4087390f1e542e7a389c6aa1332145e88bb3180e534639c878f29a153d68e594f318ee53d460855059192540419294172a0a18ac33b867b2a0e1cb444d832d28b61044a848c6d1ace2f0c5d2873929395426196945b29f623fc5e883a31765541635595052a0f307c60e88ff18215416396832d2a0a31dc6368c7919de31345e184110e7217fc8b48895187608fc3418fe71749541644d872d065a1934a828ca3190a3e145e88b4308221ce444a878f047e521434193c6aa0b226c45c932f11fe496c62c92e10e7217fc5168969188e35b4341913aaa071ce426b9490aa0353fca8086dca9ff16aca7f5501834a067c25754ff8b4621faa7ec4110e3553eea2d94f729f323fc60f54f791fe53bc8fb8c8517a23e7462454f5989a2e942088a28a9e7472ca7894f3262e2f549c48d59173553c66518c591dce53c2a79d1f711fe53bc6038bd10716530aa78d1cb16022d245c68c83194630145e792e117d61ce4997838b12bd53be20891f6a9db3a2c0a45417a82e3232a75c799178953a697093e4a9cb2f8c5f08bdb239e2f62a6fd4df191153560698baa82ef031c44b8176a92f31245e8865d176534f656886cf0d9a0f0c57b831f1a7a12bc23881e8a92340bc310548597da31245e88f8521594f8e26b8e048fb3033485c41778fb205dca268c8c82ef031c44c8176a7bb0e2c1d18b98a64746f4009819aa3af3e7c24351d5a646321285bc8b323ad05de06381770faa1f643c3868b292e1c44a178e6500ba2d0ca1c949516171cb419694e52909127e0cb88fd18864b948ea4177a16e1f6406387870fb64d14a4b867d02ee472c24f920309de150c39a81e50e5a37548d68c83179e328c6028ee729b61ce458551ada87223f46428bd1299a301a6eacc7f0e72535224fc177265242dc8e59497018e1f649a287db0cfa0a8c8d682b50f0e1cb48a38b432872406464e931b179631fc6008739071608d422d8a87093d05de06387d90fb6525c33e9345077e05dc18b91a71b3a141c08881131baa11bc9f14177818e1f643ed90b7268a525c9ee86ab0e5a19f415191ad056a1e1c7328177228d4f761df867d054646b4039920f0e621a942f483fb238211bc1bf5147983a2c045a48b8d1936320c5e78ca318b23b54a6d832d0e7217fc9978a87112a258c52f8aad047e2944a43949b1f4a3ffc78a894f11f21bdc4ad41779cca031c39687d9268a0efca4b8b43287210441969019263631fc39c89611922341c0bb9146a0330cb4a48873911fa1fd45e88f852032386a8a3ce650fb619f415191ad26362f2c63f8739112a259c11f8aa51fce23845d687f303ca4f7439a85e9228d539e5a1949129cb1ce447e87f518923e14a71c4d720e1538635286a101564e92a6fcc5518fe473c62154dd85fe0972a6dcc9b1056328a02ecb01171a326c6418c4719463164415805ca27744ec5d854d78b56209aa6acbcb18fe30045d68be729a3082c0698d2aa99b1fd480354c78e724cbc2ff902ea987316c5148bb2a28f451c18a932d0959451e3ed9147166642f43f581dd059612baa60c30308fd2cae11a8b2aa6f300549bc54bf8b3217e2a4bc7d924714fce26b8c4880bb17fc45984d70ca2519c02e8a5f0ff21fdc9f9549598fe524647e8c849e1b4b5460c8c552636310c9728bad1802233c7318f0d145d521662a8c9d22d2310aa3bc5750d8e1a82a1cd435183d3b8e0098ee2a86b23f460c47d98fb2323406387cf216e50d4a179416a86b30545f18411065a031c3e18c7b0f9e30fc26b8c8f0fa22f1c628941711d22ea4a5c9346a82f323c47f8c6ea68f240461547d9818e1f0c3ec8c850e72328c5a18c1f0f9e31243e88bd10f0e4d1ca178e651f0a226ca4b8beca68f031c3e187d9190a1f3c62484d70e72328c60f87d117a21e1c63c86bd216e2fb419684110416197438d943517660e2c62d8fa3180d1f6606387c30fb2320c39c87cf188e307499788ad0fa21e1ca0b942f18b217fc44d9346a82f031c3e18c830f9e311c60e932f0fa21e1c85b8beb268e0cb42ff943918b219eca0b534797d63b541969494a16f226c06347d9818e4cbc3e187cf28ee50bc48087d918524d1c61147d9818e1f3ca1787d10f861f6461e8c13178a313c2ff9485113652445f08ba7065a42daa42c7cf0f8630f462784f90fa22f144568bfb285a116c11a8b2b174d1f6606387cf285e1f64606916918151f6639c88ad0fa21f3ca42889b292252845de87d917b22e7c4dc943b865a50eaa50c73922d25282a42c739115a1f443e78787285a5214a55d169295552e6a48942c9657398c0798397165628daa5bcbbf18462f6c1ce832d0e3542d619990b4a96727cc4b454ab977e2fd45d084d70cd22712a16c7cf0fa2014c1eb81e50d02054439a910d039250b2a50cbbf17422f6c1968411293b0e8c38d5497865a082ca4ac96314a2)) (q (ReplayFast.packedGroup 6 0x1914903864aa0db4fbc5fe4deb8cee19146f586429f3f530c5f64f0d90fe3b0c2fb40e1912e22640704de3a0060a4a6ead4090b26138267dc0d3071a33ea6c7cc0711d22eca6b3c68115ad2dfe34083d111912b5e1ec88c887273e8c1c98b968773503456b87ee81c305dc07083b9191a320c39c8b7f240619cc2778d671616226c4648bb10e5a0efc1ea80d3180a2f3c76a8d2b8f1e34aa6b3c6730c8a05dc9a2942f090b17d424288c896ff0ee46418c8d183a038438881770d1631645bf8ca3265e359c623878d00ba2cac196872c9acf328c9978c591166320c39c8c1d23ba19f464d88c90f120e1c1df83cb07aa45045f59147179e26e47914b7f87723074070817719464cbc9a28c59190632342918c4716560cb45bec89b17d52cae32885ff11661ce47cf45238cfa23248e98b7e877303840bb83b90a46480c33984ef16562c2c44d88c90e5a0efc1ea944d292a46b45e5878f1ba9148e1dc9495077250e429183b928992c2e34083d7119123a61998411071a423a291c8cf01c22cac1dc81770a460efc464867d237e399458545238e72038459583b902ee4b5429191bf11d223241e583d72396539c78648e9a5aa1ce4467868111d1148e96a8739119e038459583b902ee19f4464838707960f548e5852323c622548d6823f16362f2a595c3b9268923a678688fd2169148e98d88fd1f090ee6070817720da0e1c1dc83bf23ba0f2c1ea83d7285e472c96a88e918262fec6278be1174e30f407984110a4523a68e588e907d6303498b8bd517722e6c605905b15b523a6628905b11d10fae39c83eb186e2f6ca7e8bbe87d71ce44678cf925aa17fc82d8963147646d452889b9140628bc52f91b322620fac59d8b7d201a35748cc92b3177a3f5c5ec48e998a22f8c5e38ba926fa30fa1dcd06d01c205dc1dc86730c8a50bc2fa8485a3a61cd4397819f037a079a1dcc0e120da05dc24283b907860f144748c13181a4c5c5ea8bb91736195456d8d8e91d341b42429273078a0f0c1dc80e127722cac63d8c5117c62f1c5d485ff0caa0cb456d88e9187e132433e916696574af4836848507720f14070838702ee2cac3968e6516fe441a595c73920da12141dc93b9078603843888b2b296e359a595d06d090a038433e83b9078a0e1c459910723d62f5a242c0e120da0e1c0bb8b2b182a304c98b8c0917de1ce4242868107a20f648e98bd523962ee49808c0a890b30246068c1502ee2e6c2428d8f981619f45bf44858caa135c27c84851cc62ee451783cf1a86363c5ea4b2ba6a64af4070906d1656378c611890118b5378e39c88cf25aa05dc2ff8de307a20f648e58a3b138e297c8e990e50ca246628e9c5f5156a1cbc0a291d29bc71ce446792d5070e05dc5bf905b277a42d46f191b3066645a45f94b7f8bea1cd4397819f23da079c04a809316fe21fc43e880910a12cae39c88cf25aa038483681770cfa1a045958c23120242d2595c64d0cfa233c34093bd0e720e1c38890b51bc646cc8e583cf165546ce2ff87391476271c52f90b323322fca836c0e102ee2324326867d0ce61a04028906d18262e6c98b8c0b2366302444d872d1d3a2b6c5dc51b39202307a836c0e102ee2324340867d00a219cc32687112366399444d872d1d3a41b463d8ba918a230fc5e3937d8bfe2b6e1d18adaa0db104419688cf0c9a42645768b3516f235a45d38c3d190a2f1427c879907463f9c51489b90d5626b483686a511e64df284cc411065a233c32691b52132316ca508d66a1331ce42ff8963147626e452f8fe723322ef2595cb2b119e1ce467a90b52956359c5cf8bf3177a17fc199845b01e60e5c84c4e9d864a0a4c14a81f7249e089c25782d71d392cae6b48bfb174e30f46428bc50bfe116c27c8b2aa77b2e6419991b4a36746cc07050b59f0a312462d8bb3180e13e485a51b382ee232434086730cfa193444d872d1cca4af48d993539856240464752bd9852240464251b3865a233c39c9107236a0e7c61191b3184146d639c8b9f174246ce2ff8f9f9f3e4662883c32d277246cc6118b9d220e30828d9c739065a233c8d980d3069a26e44b189011f0946ce4808bb29f470e241c68b9c99ff246463846c58d8a31e2070c0e124710656341804d236646d42b040e1a6ca3e8c44d80e1070e0f541df83d72652505c0ca8c7718da304463c8bdf17862fe49258b1b08b635f47784195a396065467f864523df418c3524cff8cee53ea0cad4f10d7a53ca070cfa3113612040bb88c90c9a065473280e118ee2ba45988b7518da30446378c7919de2f7c62694d308221ce42ff8a8712c625e45178a5f144226e467f86c30d824664a348683174a4ef40698e291fce0d445e181ff041a2ae4192829512a203b4021898b03ae04aa8ccc5ff0e72258468384d70f1a519c95e8751105247ba67fcbdf210245a467f40e19f4606540709416832b05dc46486770d4a1a84a7080ab0c96044c8e0807500e63acc23791bd0af6173c2e1882510e903867328177119219347d1889b11721cb435280e12842466419681950d0639fc35e8b49171a496c6518bb10e721afc2ff932f01a62a1c4b18a2f144226e48c98d8f01da2ae470e8db707460c945e74195a33251a427c86bd24b6328c9708739265e49f2070c72d119222e40708195183a496c6518c5922760cb4a6341958e5a) (ReplayFast.packedGroup 6 0x32320bbc0630a9a4f5c732889702ee541a4afd4f9182105de44b86df12be38fc9b68a89065a43946518177188d43962ff832d119e385427c8c4911fe30ea71fc3d70d062bca4afc8970dbe257c544889925ae0cb436f85ff1c7e2cc45ba8ba518f231dc63680d311a62a1c208889512c628bc11f8a211ec20d44849908101da1b0c55c4e3f8bfe226496b832d067a1b7c8728b8d1692328c5d88c8311a649f4543889512c613e4517823f1442311c8c9940910021f3c0768ab91c3a48041d1870d1c7e2f3a872c5ff065a1af4467896311fe288466bd0811765257e96b895f1513316c6268a6f91fe31624afc95f174a31dc5fc84111091257e1968a6f16022e345a48ca317623b9c60288d3071a257a537c5ff065a233c51d88ff145e29ae5d98dcf180d1d360098017002a2a0a304c8971839153644b936482ef13e4469927c82d73e844fb412b9202308a05ac7d110ed02a630484fb1c29018e0bb80e1262a322c537919901521ce4640889d26821ce4640889d193e324c3a0873f1112315c2ff8c1b168a2e2457e88031942018c4dc89c11ada05ac8858c450ca202d4045815502561a920b5c9ad0822315c5d790810d561a940aa9179016a39a48f58c451806111c2fa837f0e66128c43f4063992632044018c1b113a327c208832d18ae17fc5a28b8915fa15348858c4527d613e4328874d00c62d9c35284e502aa1d840ff8fa506a2033449680b51442022c4a982b500f2491c0b594bd151102d64d6812723d623cc7a840638ca2324c64088031e3a214c345889d193e104419685ff168a2e2457e86ab23da238415a832310ee20fc7da8e591806018c510808b0255018e4d681271cd218d405a892d14d64d9c03187fe8e9b19442ff8aa5153e289449589ad01163d44095918c8a9b2ebc0698fe7069a0d445e6838703fe0c943b0829510fe1534028412b8d5647b43118fa1056a335a054c0e10152320444e80e1193e4d04070931518360cb462b85ff119e28ec517889513b2258c4dc8a21082202a4640919914de322c0bb90e510063284095874d175e442c6228f51231b23cc6fcc6a502aa47aa3a6c0d3212646341a8412b9942200c78e8c1b065a17fc51d8a2f12c2298c4b18a2117122bf435591ed21020c8c5d78877221620a441f8c451f6a13e432890d103521dcc6fe8fa11cb2132c65f8c0281534664537871101c2306c62b85ff19164c545c48afd02ee1a2c3a180a911ae1b248d68a51144204ac64c8ca9254a1a84649947715ee40a44758baf15d6424c840818109b21382095c6c91bf102a61968c8b262a327c467841126a2315c2ff8a3b145e2584531896312ee26e45108b2b188a442c2fa8baf07e2034c7f3909321020d341a88bcd09b21aac361838703fe1d3405483250e6603b414a81d1008604aa8ccc0e119164dbc8cc873926f94666537936f01c230c498a8c5702ee46649bec89d1901466660d8c8b233232644858ca0a6eb19fc0ed8730a3331b24204832d0bfe46645958963188a26e42fa902b0e5e19fc5d7536f81c248aa9b3c98513563ef41744ebf8cfe17d475f52bd930e3ef2537c0e1191629bc8cdc7391902441e44e930494df03846528c751836322c98a8177220e29bc429890926e529be63a832d18ae17fc64c9305235a4af444e919914a228845178aad19023284a0f8f03165649f45ab8c4509fa200407a87670f1e23e45e694cf064a25f62f8897c81eb235c64c8b4517122bf48cd80f49003035435f862281eb3c544a8806711f229bc41b8801197603d44fb52cb81aa188a95eca8719414a963fc820d1a49075632781d4a033233c80c402d8f1e00b2850c7412141026e3ca809a9a7b1b2469e49978cce265a949c803252541a68de9068a3d31e348f44cfb865633ea93fc0e324fd433e3c692bc9f1b22b49524e0981c6382234ac6010d293d3621890ce9d5722cc1b680f901ee4b2a72fc7f91cbd365e45a8f4c8057365c01541d5871a07524afc8b712bd02ee7c680ba805b3aac0165353a5a24dba850c8b721411d160718744a3af22cc8eb507f916e41fa04dc8b701354cfe4569480a3eb05d48fa51a5916e46927d6c0e31f59122618c8488a01f1944807506999ba41a2985c7432615362e1d18d8a800b1e3c0024cb7913e32da7eec0e31fb94c86a168b0a936302844d841eb8a2a07aa980c46b26cd49fe32993baa17b005c85e51e5916a49fa3f2c7e523c9493611a924c99d70ab46754a4b916e292a8abc79922ad4b8e457949aa57b22cca334d5b916a356a959c8b326e94a963c7948695b719a456d4e098cce3822243c8b3090d119e33784668d2b233434a44d58f3a1352913c8b5244d24ee071893a9bcb0cac6f24dc381c6370a25fc0e3097d3d463288f50a4a30c7c9715221903a4112903c32d27cd395645a8e54a3d7233c99051e387764a926b0c78b1ac140ce33a9032a3a7195c92851cd8bea473278dc8b11e353f261d28fc89b5309546d448c181c623028dac3e128e50e4e2408392995f0cf465751b38ba24cfa80ec097244106ee0dd901ca07b0b6481e51ad865a46644b1519b856a2b446fc519991a63282054cd5d17122d1457e81ff040a082c1068bcd12a2253c192892722ce13ec5d7876f0ed618d407880a8a2cf0f4c8cd514181aa1afc875510781c24d2a872c0e119253c764018f1ca16b)))) (q (q (q (ReplayFast.packedGroup 6 0x41f45a58e349363118c68c91a908c722e41f5854d27ae226442988971cca43f4a0b89b10e5a12042ff8d5919c62cc46368c7918ee2fe45e1924b0e720cac105878f071628ec4b0899f138e297c68384629ab317fc45c83eb0a9a4f5c44c889721fa505c4d8872d07c2193c51b86bd22a21ce447f8d589363225c19287d107aa3a64a80933d24ea1a9403b8073101210a40b9916b10fe12bc66e85f7203607a2231cf8d1f8609b41b592e308c626c26accbd1180e082c3c7838b065652146ac8e3f1765454647f8c84946f193c2ff8beb19062c049708739146e38fc62394e909ae1e3451792f922a2294c19287d1105202ec3a850fd8a9a22e41f58469077e0df41bf948d00ea01dc40394a92592446495087d11d3243f251bcb8d180a2ec40eac32b0bfe448c5178a371b5a25fc0ea4d1991fe325a49ac2ad1a324b1c41e801502e6100c49a90a89c2717fc7094d19907e0aac9634827904e535c68c541f85f20a32746c7c91d194ff634e8400a7df41f41584363916613ec1b153eb928e253c024820704e92536025894d09b54fa646b9364a7cf00e401a80371aed4eee2be8312a6df38f41a5533d8af6528c7e2490d921a517a98acc35180e0e24195841b190a323c5e88c9715861fcc8b5519b895e0bd42545181a7fa301229ec0f90a794306583887aa1331a048864a45919e234c65143eb80c60fac9838be892d70a5414882f304b90fae031872c81eb25ac06b40bb8fe621da031c06302ee322c60d80f50e021bfc7da8ca1148a0fac05d87391902324c44e93411adf0c744018767907e21da05dcca111a629141968c570bfe322c5a2931517122bf436f833d150e258c44a8a2f14be2ab45288f51188a1d9c44e8c811ade3264654882b1cda2aec95292e311f208ac27d8fc7088e116c6018d9b070a4cf45e680e909b23fcc05d4d6f99421c0437f8fb5063a17d4738887f10522bec47290c08ecf328438086ff1f6a1b7c9a085ff150e28bc7a88c45063a39c441f8c9287d705dc03180f50e021bfc7da8c1b18ae322c98a83eb0e72320444e922a87d73284618844b0812234c196922b121632648c08c9281eb05dc645919b02ee329463a8c1b065a315c2ff8c8b262a018c36f83eb1942234c543896912c649f45178aad1ada29445ab930301ea242464c40f591ae03a42ff880109fa234c429925b1e0603d43b3878f11f22f34223845b1ade300a1f5d34b02ef018c0bb83eb2132305439c8899182547a660f91479202302284cc6ff0e021b7c84c8897228e3234208944d14e2314436f833d26fa0c745d4884917fa0efc44c846f1c963c3c2565147912e224439c914727764dbc44c873923d14dbe19e937d1132014419e8c83189e30f45d384111ea228bc6d68fe726de2f129ddc33d12ca22648f4cc83235b23f463f4e7787aa39da8a3c739248d426644b9099191e30ac4808c8ca1331ce492388992131357e6af8f50a133320c4808c2887d7018c0bb86ff0e020fac6479147213231442ff8e65182a323c469832d12d235b419e944d26fa25945d48c3f2126135c44c8c7aa28f30ac4809099912e323256bc7d115ad0fae03181770dfe1c0436f83eb183e426444b922f262e303419e932f228e302c27c865124fa472c1df846f06fe0df4074824928a61e645dc5147983a0cf44b29434a133307c44b90359812240460e43eb912e0faa80cc67d210d0fae196806302ee399437f87010dbe0cf48d683eb18b2328c2ff88d312d2258c51d89f314a22ab47a88c470cfa259464d94db11f23b9c1df88991192496c3c387d5254a451a4b2d37d0f9e4eea1f5c7010dfe1b7c8d6832d1cca1a2c46783eb277a17fc4b489f31ea225948f48c4292cb233c19693bd0bfe2584531889513b2258c4dc8a5112d227cc208867d21321e1c3e487d512ca49bc80c8b85193a2f2c63f92e304163f0c898875506a23e944a78f150c3a367c81a83eea1332c2c84c88c8a77b316c47e8c54a3d323f46245099867a0f541df93e911fa4ef21f5c8cf067a46b41968e6526fa0fac3e187d10f9e47a484c8c4ea3d3233c208832d067a47a462d94a1186d47a62ff91e912c62e7c5de89b91fcd0fae467832d1cca4eec1f590991132313a84cc5ff20b625a44f9889911490fae028832d1cca1c4419e87431d3a42644648387077e0faa9decf851b0e4f1a9ddc67d0bea2b8c9dcc04f21d94df658581e507ae1a0471f87d100a644340a98151020646f4072831d08de2b1a9b7c7d11d3b0f5474e8ae2a35b46b462d92939846240462c51ad9cca17fc9a291ad26de30cc6518c8311a6112c5438a2f155a3d4447c8c47105232542fa9292a6df491c4809367913230a2923c899190946b69a285ff065a46b49238c331946234c5438963145e26e47a88b17188e3a3c5e752478d0217fc1968411119e47a48c689631372491c4808c210f9e279474788c90fe62eec1c38ac2a48f30d46248b171d1e2f428d6d3450bfe0cb48d68c3319462ec420488d323ab361c81551ad8bfe0cb420888cf23d2258c4dc9199120230845ce867d01a60d341c38af2a33330d48158bb2a31b0ed44808a9c93cb1f3c2fa89e4816b0c6c05a417782ee225ca0b8739112e22648c64e9987aa0c94762870d039a3a628c6d1d51905439643e8e5710ed2a260098017002a2264527417782ee31bc647889711fe) (ReplayFast.packedGroup 6 0x3f861958b9717b22f8c5f080f309f2135c3c68fe0a7f731645f58cfb17614eee602933f92022fc2955c2f510f9482662d8c0717da21245d951bf900645aa8d7c7331fca1a928c0ca9d23462a8c1da8b5f1ce6292c5ad5151983e306447e8c1ca2070c5496250b596160f5c0f28681221a42663ed8289095940be1ea93fa9f570f5c0f290989dc31b249a2480d854a20343f74e81991e316c7c29393189232746428dc522721e4a716c3c30ed227ac1bf454b937238b2109c0511506325c36c92eb1cca127c3c3854b24d201e4980831f1b4e0a5410993628a9701dc2b6902f217a11ac153854a9c9f07943408730893f065c2ff8e4b266e127c63d8be3187e0caca71449fa7524cdc24f4de387ae0794340814c968f17fc5fa4b138d161c4402e86ab0d8e47b49348b1308da11ac85e93cb24321fcc41494df11fa2d1a589d1ed1bc23a0c5894d599a162d9c9b182ad0d160034388805d1cca527c41087f310522d1c69ed44d093f23f424f8c7e99eb0cac8814ceb91fa2eb2427cd0b0d42500493a8b13002a33ac91182d5109d2e068f6927496274d8c2be8b670d8e13b45918b13256e14725a3cc8f18b6312485b8c8480bb323464191bf00b92a0e8c08c0680bb017464647678b6a05cc9df9449011916d6049809527750fae0b9847520fa47b42da400d87d622e42a6800d01c21c1c38488970e5a226c44c8b810cee4f5c3e78a8315c6505c5a38c1f17a2328c6038c85076a401c18e87f30ece325a5a3d329282e33d492d8bcf0f1e2d1a67ac8ff182231c45fc8bc318da517c41f9007063a02ea5c0c89911361cb444b83eb001a038438487070a9a22e49eb8a8326522a2ca0b8b8119ea31b48a8925a9703393c5c08c1f18f22f446518c07071653da5c0ce4f168e23fc6088bf9178630ec63694ef07163e725a3d32f1c9e496c6028bcf1daa1ce41c5950b267d2a2e1ea8ae3064a1f4433d90e500a2378a541c3bf14de15dc540ccdd255529261058f46917b2fb49048bea8c7b034c1a84577863a11bc45e419586021fc2006c54d07d615dc0ca88970c7a19dc00687070e12226c44c92391c7e1f3c0278a811d020054153846b063a0ff4934842914923a6a540c7090e0e006c0ba8013233e3af4320949a801b0fac31e8677112e00342bb854d235e38fc91c463d801a225c0ca857707c2226c44c863c94ff2bd459e8b8119c124d65768b3516f2338231ed30f28a50c16020803d0c95003644b85770a9a0fac006867727ae38fc49a87070e12511c182863d19a524d632291a71ab2418c49a8611003211b408a4a4984523b8249ad463017a3eac23591f4801b225c0ca85770a9a0fac44c93d7001a1c1c3849447060a226c121863d802a11ac8164243968e19ec12143058e121c1c7d5846b0025090e5248a83149e2a6c5458a7f28d22a02006c3eb29c2351469e8243003a0ab449a933d0452146c0fe93a504b6003475e424387d6090c2ba8807285a529c020424387d618f4a70419591360fac2a6889707aa15dc44c81950e0e1c2485a94a10cee1f5457986d9217a11ac18c9483283e0a9c1218304a83f3a040ba907d080a089ca0f5483809a459c1498aab03ee520aa50c3d524722b8c19287d10cf60144149829513d6337417c82432907493c1fe50b587d615341ea8e7907d6065438487070a9a225c1ea923915c60c943e894470cf60144149829513d63eaca41419587d6153444b83d50aee42d444c83eb0a9a225c1ea85770cee1f548d38af30c8a0654831861108da11ac85e549b818610ac073549797d630141958beb180a2ec4a08c38d1c3942d6a709239064a1f44a804deb812a024c0b9808d06260ac42ce92fa9a7b3eac0ba846d08d6360c813463d8dba05b435490b50afa00f22bbc89b0a9a11a41f583bf0e32044c1be8f250aee1c1c31e942a8aef15342348577112e22641df837d07d61c640898f251a7a37ac987945a9bd719dc6f591a71f9a005269ed48d00ee15d493a85ab2156446231ec2f305f2101473f84ac8aef0fac2a683bf0e32044c2348b3706fa3c9431e83911c4e3374a0885770a221aa4350816d1a7a1b742d185a70b56175c58986d9064a1f4443f4a6f82160f145378f24a92b0c6ca43c24905254ff66468c830e724ff298ad31519453af675e8402a88f15f4a23883f22094c5698a83b4a90311cc816547390fe21d417b8326a8d30cac32e545b9762516c5f58c83179e311ca33c89315b5514e6418c4709ae4be2a17c11323793a0666981151d0150b69d286a8a7fb1e34693538186360a4a963d497185140be113896a8c7b0f0c1c8902f07860e4431e51af8c8619146ac850b235d47263308665173d34663218645015634622fdc55f0aba16842fd4e5598522fec72a8bc4a35f418c8d4c6a923921a9287ec3c31cf104c6098864a8c7b1c1c384863d19ba1da2817c7070e124e021c8c473235d0e261c48391176937661c48dd89ab3190c32284c51a33418c3544ce385aa08a25a5c64301561a82222c2d90889209e16c882694df27ac1c04a37807a00fc1c049b1a7fa0dda45ec4ad094e06740f443eb87d6313462d889714dd118e8178dd087d7226c2318c8708c615349eb8897113222e41f583e1117a31c468c8a36917b22e41f5854d27ae118c5a58897113226c445e8c3a969711a41df837f06fa38fc8bc8611080a)) (q (ReplayFast.packedGroup 6 0x4952109c6cd24ce2b443678aeb054a26c20cbc78320061df205ac7bf0a32348405a41778b9e172c3be412b8efe174c3c140e1a7361fba05ac519007e1e0a02ec00d11721cb402e81770dfa038202ec8991136225c006805d0dfa19cc9018645025602d40cb91a723ba0a8c8de846b049d065e37e864502562d2c05586c723da49a413c83fd08d211ac68c902703ca171439a40b5801a017437e86730c8a226405a92a10f9e1212095c1730392184205ac00d00ba1bf490180ab0d5205cc3398b4b23da09e43658645112e4a845bb937a80bb226c3968897001a1a2c05a812b04261b7c37f870100ba19f44b28a83217a440c9b188c52602101c93486c70e6e079489d405d9132226c396889700ba11ac85e8ee315460ed45388b5f0e9a468c9be85ff20b6232c27c8e5c80bb226444d872d112e017474e937d290640b41f5405d8e2201745418e81217a42d40cb8ceb1092101c1fe902f05560faa109c0b5025600341f088991136225c109867d1cee4774151824f08da11ac85e85e923a21cbc39a88c90d5647b40f28ae6849f49a430893bf050e0ff40b9816d0db2207c6d34213816a04ac732889911361cb4006821300a6093c99083eb267a2e04404828722d611b4a5043eb97924f743ae4287a4ea5232127c3e1113202d4095889b112e084ca298cf91cca0034541805b1196127c589824f08da3562109c0b51cca226444d8897001a1c443458e9d00ba084c236824f266e325c9d48d3c849f2c4c42742138d16003438880b5112e226444d8e9d00ba0f540958611277e05cc0b690b5042649a45a7807884271b1c93a82130d4104ae0068469077e1c641be824f02561bfc380942a82570efc234800d19b604ac0f2867f054649a4254424f85f20bcc20284ad03ca45e2095c3bf08d2003444c889b0c22336c7458b0b03ca1a04a5c909902a502d644c889b112e0034950824f0dfe1c041f580b50cfa1f3c2fa88c921da4aac09583db028a406482191ec82571f3c9558dd5050d02d61f5800d049e1c0437f86df25420f8444c889b0e5a225c05a8cf928a6185498a40b587d6003412787010dfe4a8444c889b112e1c443e894bd00a2460418d812b08324aac96190b10be60a3c05a82d71049106618d87d11132226c44b94170ed2427c05a412b9cca1a2c816916b0556111c9558b07082e10642ec9115080e04aa1f5c00d049e1bfc95083eb0cfa1f3c2fa88c924e643b21f5c00d049e1bfc38083892542225ca23948108e6226444d8c4107d60e1c1e2875c87d70dfc1be80e9045636ea1c4d3b90a3d093e95083e11132226c44b800d07120fac127949f049e003444c92a107d6225c1c492eb11361cb445c87d1297a01442918e2d088e4fea716d4bd0fa2226444d88970c2205cc0b68fe50ed246042f691af0e6a47b44638321052a0b5c76147698636505c43b8e9b283e2092291d25b232e311c62c8c8d06562caa127c00d11324a841f583891c961da467c824f0bda4ddc44c889b112e22e47f085230d024492291d25b188e316476a84d70bfe14763288e0487d71f3c291424f912e22641c4800d07d64dac23993bf0c224a8428e8e2d19b63f948bc88c70e6a1cc41c285f30d3a093c27684c7007d38b63b48389001a0fac9b58473078a3f3485f837d01d208ac44c889b188236ee67c8e4b1cca36eca308a511a52321c9798a4c9b77313c63d85ff0ca2453a3b4c00d07d64a8444c87d1277252f4291851f0bda36ec0ba8fe522f21ccc3b486c723da09142768321256e21f26ddc6a50d5247b41908ac899b718448bc837e8a3f46f47164389a5420f8444c889b112e003499e927527962e04152880906ee336c8b58dbb0a3e4734a5b94bd28a64e2c1c454bd8fa2359aa5bd33d23021c443458767088e105c9fdd38b08314f2e44c889b001a52041f58017237a337428f84eb1c5a0e048e683c529054ee61e18390a763327461a8917194549d603b86c724e94a8644b934496ef4a8458387ec95cf1e1c57387f327964cda573ca83117a0cac5738b77071a33ac02d53638cfa39dc58593b8a20717bc39292692206482c03c4da7955601e489a91df26c6369c85e513ba412065c4248ceb17612b9e7328b7700b633ac46593bd289a23f432a8a2901a617fc5c28b4118fe107c5734b77991a320c5e78b7722750a1e3e78e8f050e460443e887f05fa111684f844507f94aae85892ab08f937563e78e8f050e460441f887c8833316c61a8c0717da2ecc20d8cfa882f31645808ca3171a30cc6028beb17624ec403686550832105c4e38d431baa44ea9d8cc3308a24fea6d3c5e90a0a369c9d8406b8e72358c03554ab98462fc45ce94a98bfe448aa53c7010ecd528e2f686ff10fa0c8c24d91ed0e6552867398aa30e9a29c45ad8b5f1f6e03cc32a80d3071a0114195823515a533e667c94a118794c8699087011f553a763e88e9d1ace0142a50d4eb18f5527e9bb94528713323c6248c35190a301c5f68bd108360e241958f9ca35f46bc340872ea88f1bfc38094469fc331646418c4717d62f3c7f08bb0a93730ac6118c21216e30a2a41ce731f6e3b8c551874d16b63f862ff8ada82574eec9fd812b20b617fc7f088cb120230ac6108b2b185151a616b8226a88f2a748d1890107694f0e8f693c2a83f11142e054178126025c17e9003080a0ff4147816d07c5) (ReplayFast.packedGroup 6 0x3eaa0fcc6ff15ce065c15186ff05fa0b6a08bc89700ba09443d887bf088a01c444d8117118a4dc49cf933519c64c0208bd23900ba09443df87b11136089440f87bd088a01c437e86ff273e11ac8ef8117289614642618980822f47b4222805d00e21bfc9cf82510f62207c0fc801b09361de426281168a7f3e1424f4117888a017403886ff273e11ac37e82510f7a1efc02986df022e1cb44628fab2602101c86b449b88d6130c263869f0ae24bea128c05d00e21844573939f049e26041508197088a226c24d801d266a094420283fd11321a6c34f9269103e338c1ea82930a7e02d427486fd0bfa16b224dc05d00e21844573939f049e26040cb8041093622ec2608509098a0ff402e8071088a2c2c44d926908522264113881f0ed24cec39091db11911116038805d25421edc44b8611088a36844138014888b017403892a10f6e184444b844510763d2c413896488a330cc2288c0493632fd45a3863092cb2b9c17e9254888b017403892a1088a225c413c70126c911163db889b0c22225c5738445169e004c407c24f130111163db861115ce005c421824f0542226422288768c2317442ea877c8b6b3274642879d1891152686e884705561fc434f88271d79126e38688bb032d125e3869297032d12169f7840485fb211c15587f1130215f402042db8e02510c0098b4e85430bdc179877e849f0be417e877e80e3126c02e824f00e21edc42085ed02ee21f443a82d324c101b65f08c4f17f601b45d3429d98b62fb4603806d176501c6127849b05b6121402e82db0f7e1ef402992a10936093c20b829d112e01c444c872d1136025436391ed24d20a841fe84691f563f84a27931b07c731fc5d68bcb15b6310a16dc49b254201741278417112e0a740388899103e1cb444d801d025605dc585824704a607dc0fd86a10d8e47b46a39269226a0f8c16d84471fc2125c46487270a92316c60391a51765152647e93bd180246945d644858d42170c90744178a2e480a1f1c5e912c901c602e849b049e0a7404b889725420f8c3d8881f03f2229ca258175277e1aa423485cf00e10f8e02e81770d421aa436381750122144c263877d0b920c4c44c84ec86272c2c33e855f1cee013a153ccd718b50a762bd88452481093e24d805d049e1edc153829d003a368400a817323510a7602e849b049e0a9c3db89b1169e2c4c9e186c7062649a4191829d002e11b456e8e7c8627126c02e824f0f6e0a9c4d88b4f2786105c14e8313098a0f8a14ec7b701260a7457383fc87c7105c02e824f0f6e126c15389b10eea225c44d868b0efa065c3c1884302e61c441f183fe882f017412787b709360a9c4d88b13169e4f0c3ba889711361c4434582d1207a21dc4218017062605cc26286110f060f8e223847504ae52f49bb8416854f20ec5c08279854a20243f5424f84f2007424d8897090a017444d8899235205cc00a9335049e1efc462822905aa4c049a2424f803a46a40b9801504a20a9c99a88991136225c20c8ae7049e0bdc1fe83e305aa2c2c11483d5052623242a4805087c7007468c85810d421aa4365817307c509e624d8897090a01742da87b1103e1efc44d89b1044a512c95093c300ee477c214939f02e651bc13c47759176480a13cc9b128961efc3d8889b044a225c40f86a90d4a13148f68279053a2e0c20045b5890a126c44b805d0832226c4d880411626131436391ed0626024c5738899103e4a848ef926921d20892242c49b00ba12142da87bd112e1dd45c088c3249206fc00a933505ae43722dac05d112e12142da87758ece0a8a2dacae708da4d12242c05d090a1ef43d887bf0936225c93a8b81113617e403985b5164e03944078adf108e1dd494f92031bc6520a593cd0b1bc2004c81e90dc95bf203c42391a3153a005c7cc480f964e15f459145b5970201cc44d8897012616d4a53808d23ea06fc07386810e69121624d889700ba49d45c08485294e11b4950448595ce4efc2428b4f101e15f400b8847164526c60ba8cc11a15126e02e93d70f6e26c456f8019003a36846758095108226940958a570efa091c12981fb250e014c23e811b113621f424d84970926232420194ed0d0934863bd88789a3301d47684cf198ee193c62c4adf80ba4f5c3db8ceb108205dc3be86a90a262b7a675d3d7112e26c402e87b715ce11b49b24cdba9aa2f92038c5cb00e133068978e3a95cf065c4f58d1b0efd26c69eb8897277e01743db89b1108204ac0bb877d0a2617140488e8726ca49a443a85ab0d4126c602e87b71362330444b93bf00ba1edc5738b4f162635146f58197002e142418e884321c926c602e87b7136233066d0801502e618424d8c897277e01743db8ae7169e2c4c4d884c506261aa4421816d0efe1b7417985ab0b4621e25a7c03f00821e0a589c6a10d4a05cc0cb84c500812b9e9df848510762c1c593816d06d126c644b8d4500ba1edc3c1877d1086400c158817311363b4c20049658a1a4912453c5131981213e44985ff0c7a2e823b4c3d504960c6414646d9a5c231646028bb110922faa30ac0170a47005418243e387c64cd228fcbe106562fea24fcc4917da2f445d98adb190912169df876721ba005c00a8041050d10663c1877d060221321f5c7bf04961e0a151ccf1108e0052143c8a71c5509e64268070849f1dfc12881fb28b2))) (q (q (ReplayFast.packedGroup 6 0x137c2ad4135809a0f4c8d28325236e459c66e81d9026a0b542574135809a00fc19283d3236e459c123813503b201e481f84af039206840a4413580ea01dc2f8822709c6205c690855a807f227c01f867f0d064c1205ec3d3009a3d8c149403f817a0f4c026814f157a3ae45c180db03b2227c523803f0c2e14141ac813506b200fc05e8b8303b201341e987c11142469400b919e826b04d4876855d0bf6168410d807886b302f4026889f157a04d405e8b83009a0f4c0a780db007e076430b80410a12005c870835912d51416324850728c500fe747889f017a01341e9814f01b62af48cb8eaf07a6013419285eb0526459c2af81f70a0a00fa523c89f017a013455e8a47026a3bb2523c0bd1706076402683d3029e036c55e870d0c2e291c02680bd1706076455e91488c2f085430b8014a293191c3864eb987a6037c0ef8eb88b93494403c40bd817a227c3ea87d3268104d63ea9196820318042ff8c4a817b04048c0804d017a025408488a1026a00748d04135a3020f4c05e81d91d720404083804d039225ac1ab84a8817b46041e980bd1d72079444d9306817b04048c083d3009a036c06f8135225e02f42e4855d0a0a141c8de811b0632521a897c01d042a22844ee8015225e142c8cf45c9817a137493b8079063e453a080d18107a601343e091a5020246f428691490abe036c2e4821f0692046a080c7c107a601349029181020207240ec808d1d72142406f855f0aba168493b914300f1469612583190525178e28685e30ab5465e3e98eaea30319fc3419306a29f453c14984a506f609728a7c09701260c6414989eb094945261e9804d1d72157c2ae81df0b4244ee93b921d00f144be01e811b042a09141485125839211fa88ac5c90baa1cd2881c0b3031a3352880c60118d5379608288bb0f0918563df889716164d12186c64502121852170c8c905770f5417083c307aa0aec0388f83186a0f3c5f68c0706560f645d98c1f081240ac67d8c5b061a22144e08d6d00ba034c37e8ff7189219a4312889921310aee1e78bed0786301c19583d91766034c1ea8c35070e31ac3008de518f2225c651923708361acc8158f9f1372270415d93451ada258c44c86272652132484c850f2399379661a8919136b225c651430d97da301c1958c35176601c460f8409205626e46678de501d23674170c89726ad0aee44d8bed0786301c19583d91766034c1ea8c351132321444b87391946323c64b92cf08361acc6f58c7920564ac44e08ff71ada288c624423d83da0b8415d823d136a0c32874cab90c490fce22381e507e5435e4818c96a17b439c1a650b58cc631c2374cf850dd2316a858c653184542669f98c84965f20245978876a0b7005c9bc4d33a37a33746995043973633d45ea46e58bfe0e3c8f28a8f151a294c6a18dad024e49648a08f030dca1ba4670503f83b20fca817c4c50a31409e4f986349f331ebc3be4f978cd6198c5d2461580261852767cd431b5a4dbc310482f905e3b3a7b7c1fb04ad3d8e8b381f704b93c26600838f17cd3a2e4a9894f125a3a2c07b82ea9da71aec4a746e589fa1b92768cf0902c13b3e11c8b6e9d6f00e401a914916513a2e4ad892701ee16ea372c6e51fbd342e123812a901f029464c8d0b18fd0296052903f17991e9e3d38c9918fe1e8462147a78f4e203c6224e81988a135c6404cc5998a31b273ec66318211e9e3cd87a694e729cc41c46e98dd2440272ec5190f09395618594929c771ec40cb4d3396b634cc7db4e2d806a383a6f5c7bf090914f62ff8a8f151a28ec09387411fbe14f48204de1894e12b4934927705b206742214dd592ca30fc6ddc7a118f5268645b89c912560dac4d08fde8bfb1f042fe4da7864621da6d0cac1095536461e0804d292936365ac8f7516a9356672a8c129a7b01348764d0b8f462f2a675cc831b223232656ccaf195a2fa266bd40b1f2e2e5a660c21d05192e0e1e98ece97032a3c4604b6799362f9c2088c189093212460a4b4f898a3922593c04f0ab52c4e1c58c0295bf311c62c8d8d19052a2e5b386a10d4a15d40b38b071ec502a639f80a88a4f08ac526413189de149c09849db863e3ada10dc32104360a524c0c053029125963c5879518792316190829505ae21e2453c2410a7121265f184111919209e0b891a88f4f1e9c61e480f8f3a32023bccc9b0f36320a3b4c8a7002d1b663d087a317791a7e91f8581235201d48e045fd84961e022a4c4c50ef913b68bc8384893750dc60a44978c2205dc3544485908e3dba222c519032d0b6e12683c3233a39aa121c177098a065a08bc8470fe101c603882430e02017408b87b7088a1c2474c81cd02e6024c90082db107651244ed42db80ba111408b8243012601c4380870902e607343db8e9924020b6c44d8611112e1b7c17e8db5080a1cb420381fb0f06146471f92090db223fc6268bf910922e9217ec09309090b6e3db801d04ae1dfc41d84848487017403881170f6e184412182a39b420052121c44500ba045c3db80710c22065c151870d0c7623241df88990a1e2a2c28a8ae71136125c407824285471844151801505b50a8e421831d1a823a6c39292c4822f01c408b88970e0248e2128c5a709d907e616382b0822f01c42228117112e48e402e889b112e1bf437f81f90f7e1ec43de854900a633748de9483123a) (ReplayFast.packedGroup 6 0x1d343af8a71003e1e5427c83251a6e0a4c1c383c707760f4c4608b5b16be39cc54a8a8d01e6298c6678127097e386447b86369a6f0a3c3a6819b1f6a1d7c5388795003e0c2c00b80150026031c5b980a713e62a5c46088fb070e41a465b8a928ebf066c7da8015002e004c0208cdd0f061eec871428f802a005c00980410076337400f83250bea1f4c147855b10fe1d7c69b401f802e0054009801f1c47066c4818fb49af7066c47d8fb49a6f16a427545678f76159a544c017002a004c01d8cdd05260a3c1c383c707760f4c0ff8b5b16be39cc1958e1c8337005c00a80130336007c54483b490b7267c52f826d10b62dba548c9f30c652a2647e911295030cb4936490d9cc60caca59419b802a005c009819b231a444a1e8c5a900ee51ca0cdccdd002e0054009803b050e066c39642878fa235ea0cdc3b5050e01c45b9890d03362a8c3768a8915461d3400a801700260f4419e804100761d0ca418fab28be1ab45168a9114e128de3db8f4a833724343a68015002e004c143807116e618047db833d007646f444c8a4f15b639cc1eb867b0335243614383b500e22dcc00a801700260f445af80410076193c71f945f0e1639cc3568ddd154619dca31428787a22d7c1da80170026005451f845b1f6e0e2c45880411132225c52791a3041634b44dc8ccf1de208d453887b7050d0f4600b801500260f441df8a3687a3005400b801315020f0c8de8cdd1a6e2d6c1e88e7301a62a741cf8041007624345518e2300ba422c32786770e16190a845cb730c023edc8de8cdd1a6e2d6c185874d22e62a22711c015002e004c0208a9199ba1edc3c1490d802a005c0098a8107860ed41e88e73153a46f466e8d3716b6010401d862b1c462a4448694829c470ed400a8017002629c402e8b730dda388c35991129c4722bc069830b002a005c00980410076384c27c874d121b2434327c67d21150f4600b801500260f1451b430b99a6193400a8017002600ec9628aa30caa39cc185889b26450c2e00a8013002e00ec020864d19a64b14551864f28be19443a6908b003e19547399275070e0f5c1e283d107b22a745af8b5b1f6e0cac18592c30f921ef45278a71041608d439c826d133e294c6d68e22a59f18741a752c399a6005400b8013258a2a8c01d80410c9a1944961508b8f9e422a962c64d256f005c00a937e99a73ed43268015002e004c3298cd2a53b17d42ac4cd399a62a8a93ac64d002a005c009804100761e1c94e8a71256e3ed43ca879124e94ade3c3864d002a005c009804100764adc961c74d1132467a95bd29d14e21e34544529d8026337400a801700821e1c3c15275a0b61d342af85f50cc6517a939c3cb1191495603982a52485494607486449b4719c46d15245834a1b6a2d0c5a10b4e1cca897c679009a0f340848105225e0102920c6bd194548f60848105054600f290ec6410396065a907c677240b143c3de86430c22065c0e58646a40348f43c14f9385be3e4c084929ca3eb2abc47c51dfa1da025477681e78e5e1cd40cf81e6a3b7031431151c98cfa39da8dac6e7180d46be65186e318d1431626090c4a34b13bc8c0cf4b192945266628abd0c4144f62ff8c4c9a83146494380971a813e0e7c191b527ed3dc647c86ed25253b4e89086251c77311c26b8c829b5f17cca394d4190824a6266cc90118492d4e3598c3295670a846a04a919f32210471d47658e0a1d92491c67326c918568c881328b6b23446314047990a0cf42908a91144a29545c88b4d160a42642da8ca10f42199c4609385074e2ecc30a8625008e0d1406a80cd0eaa3d9c86187138fee2d4a30aca2514aa2e445a68b05111e3e143008d2718d608141068345227a3d043148c790d7e4c944a740478cce2a443d088c1074a0e9c8c08481140e289452a8b4d160a18943108345019a1d547b38f9111b62524559804712461c4c29c45b58a4242646428a250c2a16d466c8c791ee2082c102820d17a21f446d78b91169a2c147c28f4105c219ec5d980d314461afc7694f71944a321429090990c2a336463c8f71137a295469387871a762f446d788931f0a1804635807105c2307c33d8bb30c7a10444da4f71911e36be31086bd136933662da85212132321419e8a551b5e452461a8c8f1d3a1edc5e88b0b041634ec7b8849e8b6b18542909099190a289452a8b91169a2c1464e85b5112e328ca6487f50ea21d64447873d0e76083466c8624a3431fd44da46158a4229548d088970b6a185465151a18cd22ecc3308c790a4242646428daf229230d464791978f6e2c2a30ac6691766198463c85212132321464e87930fea323c7a9861517a1460619e87a10cce503c4604daf9b5e453e20d89b49b5f148484c8c85090226f452a8daf297a2f441ce820b1a7641dc6934daf937a28945d9919901a619a46d75149944a29543b187390f1a01746938c6b041618045e894bd17663d8e06986690c493ae68e98c6a9d5f301c6479329046a2e2a6b5c7bd0f92323c642820b1ad513de27984f7197909c61958a5114b6333c1f2823f171609c408f834e9a4346e463486ad18ed2af68e48c3b0cd22e92523cf2d07020dfc382870313d525ae1c7832b0f423eb230bcf39127917ee3df82da8b0305dc2c041959f1606522edcf850c4915761498291063e089a282c21f0bb611c468d43598a12)) (q (ReplayFast.packedGroup 6 0x25c4228b6299cf22ec28b8015084e11b40b783fe8b3f167c9128ce6997344843598cb8a017072c8864fb788da0ff2798c8451e0f211c00a4ee388da0052752c0790dae0c7ca5842779d4a3b8c253831904ee1dfc095884c9dc706fc9d78ae69d4b12bc254827720ba1dfa739c90318fd398e4818c909cbf2ecc1cd8c069c9b07347264e0383ba4854254409192063192047c7bb064a0a32046c08d0122023c00a4ce78fc21df2668d09925d12e0e41d880710f221762cc87e88113201c2f98874803f007c9a0883b0f761dfc00f934124564c1441d87bb21962c1c40483251d3621f42f6824b002a02243be47d999a2230229cd26908da12aa044c0891a3a3e2c934846d19cd022690f9224803f328400f883b0f7620143f587e910ea2cbc8658599250a332c47592671f16415200fcca101c632748ae9373288a22747318bed190a301c9c2879b0a7208ac125824701121f645c589cf1532007c3298c5b1c063fda3ecc247049603a426a8bb301e6316c7018da289ab079442e408984560cac642879b01c62e445a68b051892426426a866709de23045478a8d14a6350c6d68ccf1cbe0dac1b78bb3088e03a41e981e51a6e12b42ed827d011114e6650915d288a2fb49b98e63180e0cac64e889d190a1e6c9c280e317222d3458287d9108a211c00a81a903ba2e0c27787830f82312484c866711822a3c5468a531a8636b466781270a7203a40e481cb1716492472f8bb307a619d42548cdd18b63e142ed84070b0a13c406a834b225a08347454e5f8cce0cac0698cf51db6288c0c88e5e8a7314e4958864a8a733284624866711822a544e98a8f1a86077462d85db24fe424c06286ab17660f4c0a48043051214e425685d9039a3b225c1cc850f36038c26a8d5118b63e1432988c1151a049c31a80e901e62ecc42ec67f17051356642879b17222d3458284d48fb332143cd8b91169a2c143c2877f09de1f0426acc492132199c4608a8f152a294c6a189d309aa14bc42e8f6717261d4476d820d031e1f62731c24d0776247c735846f08e2467400a929f0f82515c3c285170b9617143f488e31d91007e6508bed11820e9c9c28bb3049a39049a0937303ca478c48f810b18b6398c72c801f253e3a943c24e63870e204457586d319ba11c4834929f28ae1e142e287329c8309343dd90549c3f2f445d98bed093e0e8c70f4e3981a619a4105838b065638742128a129c630f5c33d88c89c570e2c38d4e238cf6042c3238f310c89386646b8c7924820cb420888cf169a2c1462d8f8525ea4ba45108a2b144a049c4f8823f154a238498292391c32399402e8c8f292231ac779873f1aae1d0434890471f4e24b42c58f069c33316c1968411067a38445d993c711d217ec6034e118f6e1fcc71f8c9710763d2c3f48875098a4a1a6facf8518b60a9c67b8a6a9b071acc6354d7b8d66319a6b9c843108200526acc7330e6217d43434d379c06192a699c6ed18d1337657b84a896e7360c2bd87070d4206644228ec1161e3f1457594d696bf143476b44bd919a275c51e8aa507de0fb434888e103ea12f42c582b91cc12d6e5d08bbf186e2b6c6274aa399061e7c5e74a9d858e0ca254dc01d00ee16a49184a938cbe38e2544c3b71e490a3e33f804d051d29c607990b31c2e4532527c507225d29264698c34947f22cc8b749e9806a00dc5c58b1893c30f4c6b949a9935224a40ae82e891ef18043768e4091eb310c5d68e8f17950b8e4e489670e723562020c4d7173d00561da8013a6d6066c7da890320b60b8c5388015002e004c020883b1c55148e1a7834b031a0b144f0430b808a1632171c19b1f6a0b8c54e890707690b8e1da85231f6e066c7da879701c60c2c00b8015002623dc549889f16b60e944608a95151a298c66782e3111222344f48b5f1ab623d468049e98026005400b83b505c623444f4936b11ee2a4c5278a3f0ec60c14a6542e3802a005c00988f71526293c51f819b1f6a148c7db87970616227c5ad83a511822a3466780e3237a337452482e3046a4b4a524c19b1f6a148c7db87970616004c00b801511ee2a4c44f8b5b074a230454780e3237a33742238a8914910b8e1718a9a95130cac9a44a4f83363ed42918fb70f2e0c2c0098017002a23dc549889f16b60e944608a8f076a038c469832d149322745278739149123de6bd83b48ebf200c3f5474d81c60e6411a91868e4722441978331125a3ca449e88370ed90b8e234838481372a3466780e3046a0e6454a8a630f2e1db4448836f06d606d439f87711fe6049c6c4809b01e603dc84d892720160b8a291c52307691c5e39c8df48a4700ec54e819b120e3ed201dc19b1f6a00eca2f890507690c162ba88110d9a0c44718403b802e00ec00f8aa30026148a01dc01f15461d7c3a6819b1f6a23dc5388795060a416c192830b002e0054009803b19ba1c5c77187c705260e1c4608a8f1b5a2a2238bc01f15461bf45b988f714e20c1482d875f0e9a097c0cd8fb5061634dc33a87231ce6135c30083e716b634cc3368e110e2d34de00f92b715450f9e23380d307cd23de182905b002a005c009804119ba1eec3c14305803e2a8c00b80150026388c95883048ebf066c7da8015002e004c020803b237a19c432492b121c60a3e2fa87d30abd007e1da819b1f6a038c1858017002a004c01d8cdd051e) (ReplayFast.packedGroup 6 0x135c7b1533598f64cd461f533b8da22bda224c44909214cd65f18bc715b62ea2997c60118c14c9e3008bc0a64701dc03986d729114c8662d860718d54c5625081d925fb133c43d4f0597da321460f8c3517a2323c7828a80976f2f4c5db8b9915b62fca979d2d317ed4ba61918f0ca5a7317c61c8bc117ba38e45d152cd9a0e349a5edcb5b17b54b1622d90b2a56f02540498850a5472ee41968bb4a43f2e7456d8bd68187030c0465043a0862fba827c19907fd043660f832d17d900f6086803c8937413c62f42e3a39626f4171849aa41b0c041798876a40319dc3de850f1fb247a62ea9112a38f492403a819f241915de0498576904b16ac16b8b07102e20927b8ce5317a223ec44f8bce9ca7394c7b842cd8b5640f41665163894a458c16383fca2c749ec1be4f6b9ed6332a729cbb5074e2e5477c81e51dee0e1c5e888fb12062f3c5e5902722c600542f691c71ed6332c72987329ed710f47b54e538bda17549108ccb1ca6474647584932755471e1c38ef71df22ed41d38b9517a2240c5e581e5204e23ec5e79163002a17b466e86d110361ccc2e685d50fd22f228b1c1e508e2337436885f323e61cca813c31d25453fa61a286249ee32f0c4828bd09e330e9410588c1151e294c6d690771c0e349c6054d4b83ca343e33f873683e71d0451d81f30edd2b0e900877c9533285c6014983887623aa4aec0f3072e373c70b8f1a81bb0374046453b8a764b32465c5d50e19218625484af05ea0ca2424c5d1039600523f1d02712d11f8600e8f188d1f390464b44cf907a20fc00a4477a43e3f42218c1bf037a0e12205d329190a323c6038bd107970e2c20542719252133c4a840479006201c58388050fe620a441f87e3107a20ec430886510c61f8400a81c5037e10c4023932904e2328c6418c8d07961a3c5f58c05191a320c0df81cd088e12bc1c3840b179e11dc1ea8c9e88ef111c6418c8d180a2fac1c3840b179e0f4c5d8878b08ee12fc07588491a0e2a5446092fd0c9a4742424c78b16922e340c089f688ef3234641878b138e272c4e78a5314c62a649298ceb08ce230426484ef188e19342ab440b8656386c4ae8d0087971ce46028ca3080611dc60e866d179e1e3c6ad8a63095e0f2c4e5874d193d09c641d8805160e202440187e1107e20f400a88070862011c99481bf039a071443188650fc620a43f9844704e232146478c070e72102c1c3884908ee307c19988cb0cda2f443c78d0e9197307c23b8387180e323c6428bed200e2f441e983d517664c142a991d123da193487c8c6a90932014401883f0fc620ec41e8015038a2c1c40387e10862100a205c4af0d1d09c641d8805160e202440187e1107e20f400a88070862011c99481c50fc6102c138868f880611da138c8cb037e07340e2886510521fcc223846d095e0e1c42491cb04e2260c5528a9f137a272413289ad11f223ec561873912ce1aa46a583d517d21a3c6334d4b967634045da8bc10d1f1a3c8f54ac3870e2fec6408d0107aa2f124c1c8cb0fe6260c5f0841111c223fc355917718d9260e1c388cb10c61fcc47d898307aa2fa420888e1260629763558552930720a43f98a5d0f1e260a52ec8cb0fe62ed420888e111fe1aac8bb8bc293071ce44c1943d08222b0a4c1ca5f14ce36b44e78d01167509c61c38c1317de2f5447d8c1b07aa0f5c8e38bb917361e3c70d823504e1212643281bf095e0e1c23688cb039a218c223866d079623ec9818bcd1806154c11a91ed18ce32046dc86011836124619990971de1102e0df81cd10ca31ec9a3846d095e30542058491079623ec645449191961fcc42488e111fe1aac8bb8c6e88170e1c55289bd11f6322c1e583d517c62c6c5e34047839a07240e288290fe6111c23884750922260c9ae8e651136011c4569346808f01745a18c35190a323c60f8bed18d6102c8b186b317a223841e18e79154a011c6244983888e1fcc41481c5039207342388475092229746a58c8f1306321252ec47508e247a24c1c475088e1fcc41481c50392073423884911686352c4c18c3508161ce45f6832d0d5231ac30086b314b9352e23881bf039a218c41487f312024d9494487350cfa19cca4d4983913648aa248cca3190632349c68c1d265e1ce46198ca32456226c5f59163065a2f3c1e183810d5208ac634860112c2259c5318aaf0ee6260c7b84431837e073443088290fe640f49939177086211c49b24431880e111c98292b708624d949348491239623243269329246e34844708aa5153e289413292c30c02258c3108fe911f223fc3768d4b19894b0e62e88ff18d510c6218843908ed4ade9949237194631a463b8c83191a301437188f90e722ab43008a3b06660cac60e843117d549d63f585cf0fdd3b2e4228ecaa4db073400a4e438836390a7f4cfe9190948761dd8718a23f11cc88f52158d5a31aa417c8b5105d448e20183fd038a11f20b5ca531a8605aa67bcbdf189a2e948408cf7224546f64028c62859b0ffc166819900f1468e1959410a073195481c8f60a31b0ab42014f2b8e7e3caa8b7c495252944be28a912d8c861c0c889c647243a190a886cd470e5d422e3358bac9f2f3e5c9e9505b9152193482d83f10c86191c0e5908b2889438e6658736a1171ee482e50698f6641763088196a0b70fc428788a991522ebc3348c4496c7)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c2169301094e12a47598a9d058e01e438c8e270182023415881bb1022084c142469f9c162302243c5ab0952129c0cf82d300f10a261cc80e3152a2a3404d8a63199e049c926922701f2223c44890a11a060bbc49e410382061a7c144867b0d0231546398c4300ba31943708c890d5a28b44134289912e1f5444d8be70512040c02e8c6519361acc91a86010d3e310c644889918fe540c1958c01078a2b22144c2890d3e310c3308c73161629ba1b2c8910ca213e44598601145e297c7a88d570c6a121c3b786ef016e0d941768e0e96670caca814289a68a0f5c5648288948f042c1eb8a469593327464d869f1886040c6449239113231fc8b48c550fb7042c5234289a68a1f54600923903ca0f5c3c3810300ba319464d86b3246a180434f8c431912226c5f38899065631fc3ed873909ae258c51d8a511442271c6938627068a03148848de3051203a484484ac94df4bbc64d48f581d22e2a34fc69f18ca040c02e484d846a0e2c3c790128d3f29bc600872d065621341eb869f0d0614840818c89023a23d474688c9071631fc3c387390416225c64d88cd0c0227bc44a88dd1c6529be396889719364bc408186830d3e213444c8e8f14de315464e8bcb07ae225c64d8c7f19122e145a08af903ca2b24a1c846922c60df4256842924f52b2635986ed0c0e082c3c788cd0e720cb45439347112a258c52f8a35047e29447c692e30d263e947e1913102b63382537c3d7112e042c5239238904f226463f44b58d261a440c284b519a90416074914c820732740828c55104e0f1444c88bb263631fc621865109ae225c64d88ff18e61a042fd805302061894062904b2689040e64e889719364bb441383c5113231fc44d8be7020a315464e88bb1886225c64d88ff18e617ec5e5820b0d0223243c38a271a0e349c4488c91145608fc510812700a6194472c81e52212054406280e902064a7c1a88db7229a03942038b671666482c6324827904e30049778c9d020a31541eb8899263631fc44b88bb18861944537889b16162f9c3df8bcb00a60e2c88480c522e529be97b8c9a9497358c7a9454b8656082c4b1854a93df0cac1058f7e91771a0c222c7bd11910416907889b0faa1dd4600867b17ce0cac95083d7112e226464d8c7f088a2f2c029838b04164bc40f2910902a203140748105069e03944dc81a1199e422425444458f7e11145858c72909b30bc64e8901104f225c64d47d581c6326464e88ad115e22c46448c5518021f543bac3c50cf63cb46588827166e1dd2413c67b1962145c79681cd14dd1f560718c9911361f540718c99193a1a7c5f388b1180222b464488850bf60f8a3eac0e3113232623bac8bb0c8211e23b4c1cd15cd1a7e64e80e3193222b44578c89241e31522b8c3d90abb1efc46444458e224f5a20cc1ff20bd0fee3ea8c9d117a35ac5e843eb8fc215721c9d469044e01dc78642f787262e645e9839f17e10ace5fc91b517e90a0e3df8d66816b090c05a8897050652f49b242938cf604248b64283a542090e05a805d0f7e38c41214277a4020d22121c897016a032c02e87bf161648e2065c05d0f7e2c2c1ec8071064a540474c86a10d4a3de456483fb002a07144f040b580ba1efc44b889b016a032c1ea83251ef204540b891c91d32540435286a11cfe2b2425681c5002905c65718e9d0d09045602e8f790bf60c941ea8ae30f7e19cc33b89a52a02014400a90e5050e1c243bd93a50d49032e05a805d022a090c0658fd91b7a1c246b940cb80ba04542fd80b50f7e09dc18d80cb04ee05c414180b5063601c419082b3048607f213bc0510486017408a80b50f7e0a4c13b801d1a160a8c38482cf80e2231c34f864484ef01742a686730dfa36743ba841713dd090e02e81150bf602d43df82470496032e02e88970196269445d8923222505c602e81150f7e225c49188c8822b226c02e87bf00e2225c08a805102e20f0c126905f1b561f84167822682e32f940b88c1f1766328c84c8c5b11d2301a0b8cc95185a2eac5ff8a4b18a5045644b930900ba1efc170867d26ad032e00c80cb002a4a5c308811481971c24065411582ee50b2065c01b012a209a05ac0b50036006444d805d0f7e01c444b9239268a0f548e485fb1192014433980cb052a045430891b30831045618f91ed2392006c3df82f70d4a05dc0b884448197493c13b40b580ba1efc44b80b504864f5c08a877d01961304125876928864d141ea81dd05ee1aa40e284ac85ef0c7c930411580ba02d49eb88970f7e04541f5824b05421424028829307aa4d1208ac05d0f7e090c0389443109a02548e240b580ba225c3df808d1a16091c3bf884d05ee024c91c805d011a091c3df80b50ce635446ce8051022a0f0c14940b580ba1efc0468d0b016a47249a242438ae2090a560c4af094e06fc560458197be31b461d8e2b17f1152644288b1176e2fea121c2430a9216029acc5150ef9090e2e7884d26b2024c121425b85fe096a9bfc8b50ec620a42678e4b15514df65e18adb18d94dee5cd8c0b17722b6c609537991fe2f0a9b9c32305963d629b7cbb126de311a9b8c09503ba1c14924536f97d62f3c56d8c82a6d72e8c5cf9073174d3e8e5d88dd118ed153e5d18c6118722f745fb854f17810e4e1c98fa317ad4d2661a88af18454d1e1968968a67b116c2484f63972a) (ReplayFast.packedGroup 6 0xa6a86cc3bd0fb5429e0b88c1b072a429c6044e998ffa254a1a4c3490a1e47a466341918322257c109c50f1d3106460b88c1b181a084c1ae9013183e257c38888fb1206307460c85f5262e194c0c88bb91bc6352c60b883b242d06460b88c1b0322239450750a786ba05c460d838f073651d45ea803f17351d2e3a590d8a11343ac3108fa1214d40d64828c10842730348818c1702e2306c606865317de40d472c83bd0426410e237944094af17d45598d7314ad40d6606931717de18245dc8de31fb3307477ac17127e2306a6f1cb9b02e2306c5b08b1d113e22745ea8e011826034c3d188c11b862a3c5298d431b5a424c2c9802a8c1309346f683bb233910661df88c882e3489c80981711dea1edc304889b15c62f54464889917724e241eb83bf18262e6c5f791a31c7227046058d6d241e4204606417195aa2d8420c867d0d0619dc6088b9b181a226c5ea8899182605c40ea86e7183d106620c86811fb1106644b8c1d0c123bd45cd80511fb2226c3398bd5181a4c5c8408a2b047e22649bd8e9d18124f646f1841920853f6644b95068c13182438888972841182644d86089a2703b406489178c4a4644097460998221aac77a8bd51a261edc3d887bf0f7a30640298917262e4dec3048e4f8d02393c0f283d702a21cdc8b181cb0b8e1c3a48bcef51a261ef43db8c110d5619cc44b8c1d0d66303c37e84170e5e471c2fc85992731182660489170c11344e60886ab1a2630343398897183e30743598c0f1b3a451c37e8673284e1cc2689d089206a1a047ec8c09183e22bc689835d02e1344e5ea8b9b01a6014460586510bfe18ac77a8bef23960e340798899118e304c9bd83eb09ae08ac6895035a11217fc5ea8897183e40d458588c911320f549bd50898d563bd433e8897183a1acc6078c1f22a24c5c7ec8c09161647248449434a2a3143c9ff4ef59132257c77a8bef24160174607901322a2180444d889717aa30749bd8e9d287145461df8897159e454277ad20b00ba307c77a8c15181e2e6c60f8f7f1812489c1ae88ad0c02304c39c8897183a1acc44d8bd5239649044b1864d13722b8c9c491a2a4832f548e580d312c62884311520b80ba307c60a920b1e1948d65f787db12bd482e607860118261ce41eb8c1f115a3bd491a8c0b0f1a135c9058c0d0cf6225c60e94390d662b8c44d93891a4e3814528866112c630443ed91caa46b38fc913d4390c11482e3768a2d0d661822900c205111641aa8e2c1e5077a12b28daca4526be307c78691b5183e3bd4364940111d62bdc21e857508ee503491751b5900a225c60d8c1f1206306285ec88d01aa42f28b6c79d0ff208247b341919822064401dc3250bea1f4c6a9887f100a205440e8afb15fe154c0f185d51eb212ac181803a83230c9460894b1236a307c37c8a8f1b5a350c5298c0b173619ac46b8bef15aa2d8426b87a1113e2f5482180d323461894314820d111e1804992819109c11be637c8c0b1206306447d8905183a30448b688c10f4246d644e8c12a2db2fbc1c7947507362f541928b9b087652c28a9c7050212368a88bc2530079440e0b89229183d111688b862082e318ac98b8897183a1cb444c895f17de05c435586b3181e01742fd9153220630241df916326f619f4222516380ba1a0472788bb03ca1bfc02981530e6e52fc9f0515397de225c60e86b3181e01742fd86ab12be1edc84483c50d022322844c7b70e5a2264027937b0c9e19f42fa90190a1a1cbc55981c1245d05c660f862b262e225c60e872d1132226c4af8bef21122404a1c8c09077e2b3c0b8937aa113225c60e8c1f0c564c5c44c889b12be422481a5103912e307448b8c18a113307ca1a8b0b0f0e304c3db8e3f297a305460593890e72135c28e495f92be4222385c3c50eea19ec0858f2500ba191c79685d1039a1c2a862cbb906ea3062850c0e922a5422660f8c1d1822225c4828c1aa0ff135c849506d866203341a7488b9116223c4498f46a043307444b8c1b1206307a809cc091fb3307c7bfc4811e1b40d444b922884e33e443a98751040a09c2751c1dd0e653a66338912c82c7058c0614e8d8cea3cb230ac6150c453a2e45b8e8a896b009425a453d8ca614f2372c6530dc91c8e4438722938b1e344e2491ba726521242dc8b512351e263c4885a96cf18ac5b34e43804a440a1f3c66b07cd38ce00e90c4815322cc0544e2b865641fa707c33325890f2e45a83ca9bc70e7c7214d01916a34026dec8af1d450bf60b782fc905f1e24952417f9076337a0bac789105d05a619e872c811b05a4046416382c602320b7c16f01190446088808c81b3036404640db81b60232072c175011902b6056808c8037006c0724179803605e20bec01b02fd006600c817c9b6f00640bc411b8032046a5a9cb53184936ae94080528ddf1bbc07c90409ad7319463488fd18d5358e6348c770dc231620cec19d032646326a8c10317592a460808c69180a4f445d88c59139a03cc32a86ed1521342e3598ddc9a07078c810445188a2328a670c601184931ce06280e9029d2d9e96a906d25b618cc6e280f3173d2d8e9208c7896871af46e84b378af62d8a242c485042511de8f68476948b29145a18c1c9593191432586710a3529be4058803137722649a042c7a8924abc6914213802a211452b41bb8ce226ea060c46921ea)) (q (ReplayFast.packedGroup 6 0x28bc44d91d325ce314c3e88e3090d7321c3c684d71c7e0f5c30094bd00a644240628627144e341c44d930a8bd72eac9878bb904aa31f4643805d18c6180446e88d91c962cfc19e854517fe0efc5678c411d3a2b6c5e44545916a0cac6c38cf484ab2cfc12a8bff1696324c3db8c9711b6237447f890118e230b444d8c7d16162f945d580d306560e345148cf518a627041098d6d14463102286c1dd10d617cc29c4255992e4ccc9bb83bf20864ddc2f5850d04aa148459f87f311361edc1df887511921df42e280150a8a396434245cb8ba2172c3504cff8d66384a2f5cc9719fe17ac59f8d811b520e146db87b72665360608988ff11f631c43b28c9299ff17ac10c93768f030dec3c2475d8e061c1400a45eb967e143464b93330f6e1df2286cc9726662cfc6b9850d18a6044c3b2930e8a1b4c3c59f8b9b11362f946b982550bfe17ec29080530a1a041c34083c503b605422a2cb3f0f6e235c74e8b0b02d21d72286cbc917562b6c63e4255967e1fcc6208255108217aa12acc410a8a2cfc12a8509192e2e6c986864f0a1a013a1bcc3bf26c9095662083790a1a324c12a83bd218d09562868c9304aa0dfc5ea8edc8a1b0f1445d437998824c3c2a2804f167e1fcc2fa83791696324c4f2867d002a42740e092a909d50de659f8545009e2e6c2fa867d1b0109562a28b3f0f721fcc12a850d0a120de46168781009e244c6498cff13ca19f42fa88491b03443484e4781820e0a8c1b3437984aa14242868b3f0f721fcc5cd8bd5077e39d488b837c84ab360446b8545167e1ee43f98df104aa041c0de81c9039600f4027878306f2325c9bb930d0f72193c2fa8a4309ba12a46ac887f13020b44934905684ab2cfc3dc87f31ae61e0412a85eb0029360659f87b90a1e37c46c081131e31360628786470ce219dca3245458fe62cfc2a283bb185a0f0c4898c928a8b093492b87b91cd636040e480151ae60bd4a4a85fd0a8a21e24b2c9651b753f6638487070029214643b8ec310a13e266b9915b1ce93dfe1df87189e3335cc9ac81109ceb35cc00a831d10ed36de28a851702260a8c0884c138c8e190c084905c981b168c2fb4c0b8a2a145c91e45e7a4ee124c2f34169992a05a45cdcc93169723ec64b451d8cfe421a0b4c16917922d2c5cd93370fe62f941c583a517fe324c28e87b71cb235cc43a91fd0efa171400a451d992a2e6c5a5933717922f941d28c9307162ffc71f8c4100a62fbc7258cf900ba318c08086b318fa082c26b851d18a52fbe7108f891c452f56237847100292a269568a8896972f2461683ab073a2d2a5dcc89b17c92e6e5d58bc907460ebc5a5c72d1925260693b84a9094e078c45fc32300f117ae3dc85eb10e905e60bc81c31b6d05e6a1181c302f11f5e28b86428df30c8424c458f929e1c4c106875884e346741be406580ca165c2c782711ea652d20c8cfd902e2306c60f8905120648a46088c190322180460786c90622305a0c8c1711836307c4828c11236a06446058fd9113a304c26b87a1113e2f5433380e30df22fbc3eb8a21144e350c6838a8f11822d2c60a87390eaa0cfc4b147d78df22fbc0b88c1b183e240c60c8905182248a40c88c0b1fb2227460984d70f42227c5ea86670c42189435580c501a62e6c72c83bd03ca40cc813922f0bda3b2436f87d7146627cc54b88c116960d1460a8739117d1f5e0b88c1f2452306c4828c11206630340f283bd120630640c88c0b0cce41043eb80e906ea260237cc1711836307c4828c11236a240c60c92290322302c7ec889d1826135c3d0889f17aa199c071835d06561be45478d431476188439c86ab182a305c41d8e75163e23ac3dd84071e322ee277ac67521b1378e3da80c6969705c460d81911816199c460890324520e948624ad58d921bf45a549df8cea32c22b4c8350ad1257e1de94ae858b20ec82a8b2f1f150a6e3dd90ca8323064460a829b12bd06467ec88d703221ee48108c18853746d47ec889f17aa22740c8878702e2306c3b180c7181e180460f92291efe240c60c87d30bea2ee49c483a50536303433882c5151e23043358b9b21b2442c6a58bef23961c149bf9216858b227c5ea817118360e94300889d18261ce48da88d701c62b5458e8a531b5a28ec9008e1b0eaa41b48e584d121b224b45cd89df01a6370c1a986b5058a108a14dcfd9113e2f540b88c1b032246d460f890318321f4c5dc83a50bea48a43b180c7181e180444e8c130f0e038c56a8b61163a194c6f14191983e0a6c6068191182a05c460d80e315aa2d8458e922911f6240c4828c1d1832304444f889d0bea46d45ea8c13262e1e2c3298ef517720e946f1cde31182352c54786ab1996350c83582b521113bd62fa8f110077239401d429b82e2306c60f9035183e05c49148c1f02e2306c881829a9c0307944f0429b9c02429c1ae8671236a064460a8c1f02e2306c0718c130e721e2c14d91cb1dea30748088c0f0c0228ec54788c1120619ac60c8b9b0bea352c66588e31f5d0a6e0b88c1b0536307a700c671183e05c460d9013070e48d4700829b913e0a6a809cbef0ce246d40c88c1502e2306c5b08b1d202643645cd914718261ce43c58ef5183a227c8088bd5181e034c33586011ac2370c3a28a8f0d561ad41988a531a8636b44fb90e90fe643ec1a95147983e05c460d9103913a) (ReplayFast.packedGroup 6 0x1ce45e8878f11362fb410583fb00b631e45c88b05169a017463592152202153444b8ca3247238fc5d983a3231e199484a8331065e38145138a2b09b21344683823f125a3f0c06789528a7f016c2a683fb241e0fec02d853f1c7e4f5a29fcc5b17a2321444d8bed0416016c63c8bb30746196444b8ca31f0a463c5a18887021a0cac5108071180e049c63583bf084b428438c43fb8e5a109429f833d07f51096212853f00b62f449eb8c5b189231e444b88991946321469d909919a2288451381271a0e193c44d8e111ea62fb2327cc8f00ba3ae229fc89900b6225c5b18ca318f23124330853f17a2321469d909926ca4bc444d8e3117da1edc1058c8f00ba1ce48808e048a7f016c63c8c4917662f4444c8c850e5a519c32e44258a9a016e1738c9d112e328c02d8c4917a2109432787b71132226c6428d3b0e5a082c29f871b1a4e296c11f8e1f0eea2c2c603918518691c6e89689a5225e223c24f8c97181620ec82a80891b3a19142bf8f13256114fe5e882e7193a1094327872d1132321410587b711920e1c02d90991a76226c44b8ca318922e445828b4d1f0a4e4c29f9173078a2c2c06680d5180e30d4195841b230a1c6c4df89c10e761cf46838d6d125a3d4ca648e988c9f225c651805b191e017463586b31136193c9238c4917a21e6439c891a8c9f226c5f6805d2202225c91b8c8f084a016c5e88899190a426424f820b0e723eec52885db0c370f143ed45db980e4ca48ce442580b61a04339889b07f7226429f42f58fe62382173d247136a016c6248bd10f561fd444d82e717a22fb410587431892387c2128f6685cf2f44429907b05ea226c5f6820b0ce61fd402d8c490f56014c1eb8a472212301c7b380c505cd0bd6429907b0fea1d0c02d8c4917a21eac02982f507ae42649c99109018a226c2ed8a4b17d90bd602d8743113614fa09fc1dd0a71016e396813f0f9e016c44b93b080b72264642833d027e1f3c64e861b0cfa225c65183fb00b61fd468383bf154e017491b8c6b0d662384203841105ea05c40f1871902f2220202dcc07193a2264642861b191e2f4465194cd00b504fe30d8c8f0cfa04fc9398b0b0832193c5f6461b9132295c33e87bd112e186c20c93b08c372f44642872d04160cf452b8c9d0f3e1ef444b8ca30e222e445a68c0716fe0cac1c593b102e22c2c90784111a5a410c7c28bb318b6399c7cf920919f626e430d80f30d6606e422b81270b761bea5bfcc070f7a225c6518bd11132483c09f8c8500e22c2c1058c6b1766468c35989c11ada0a9a52bc7bd0cfa04f42fa8e3f11320c4c0278a570a1215846a393f48c9f2ecc0278c0717a21d8c5bf83e1112e016c327889909de5344642405b99460cf444c805a96ff26d446b8b7f027a4d125bfc171180e2f445bf8899190a401ca6687f3193a279495891dc8aab2c2c1eb81e5095a12a495d82d100f206940d08737221215540294b7f980e0e2c11a833d021a05c48ad89c71b5a226458d8c8487a3225c91b42e38dda30920cac3fd08ea11cc00a41458cfa15842af84c123a504fe950813d8f9e17d409f83d1027e2ee433e87cf119217d409e90190e5e05140ed81e11dda193c00a84c113ca205c275413d827e19f43e788c917720f145bf85f5112e22646a38e33098201743279237248a04f40a286470e6a0b8c04b9115253104fe5dc867d0f9e23242fa8897239a42740a287370e6a174444c91df027e2acc94c801510761c0436d8073213e51ca09fc7cf0bea19f44648bb9213a051439b91df1132473439a85d1027a04fc1e28b7f112e017491b9225248a1b6c039819928e608a484f82e30a0e1c140618015255651240ca941285c74ca436f81010e1e024c6da92991e0a20a417151df80ee16aca3942e39f060b8c8fa4bb98bea1f3c33e804f0c9e15842608bb923a7226427551c791fa040a8cec32b12c5464607880ed1979451e334914685eb12bc254886105ea01dc03986db0e621cdc95881cd0bd21c3a8b1cfdf286628ba8adcc5b180e399c9d0514781a6371a88eca21024e453270bce172165445ea6d8c8c8c7f104467a463b97aa510400a400d91ae19cc91c867323720034355867b0cee1edc88e905510763d2c88b863b0c7e2a2c948511d8ce64cc288bc89b222e235c5b19455282a23fc8fb8ba5178638e444c92dea22f46e446b92f1022a4d92886c74311723b943c5801f191d34366868ebd0d4a1a9c2e680149a1b05cc68651038e060052863c7ad075e2302808c33d269222c45f885fb17761dd4442920f2021431627c8c20a14f093c8f38878999b1fe4666505d98ca354484a8be6a087328c6428c0717da4c7c64e5035912a08fc7f35021880e10441fe8170a0270c0c9e45011a43e30827c7c38b0e593c6611a8f8f1ab539ae0ee80149b77135c5de4db7916e44724ffc73909ae27fc9a34d85881233ea669cc6317562f945e483a321f1293e0698ba28bd717ac9bb49dd9e42477a10ac5070a1601343268a4f029e054406d81db042a27746694d818e0a3612176c76f05da1daa5dcc0750be6169c83a4b9ba3923a7259fc325093317d424c45eb8bd62e6a565c6011b85236607186070cb62b2a435c78f0656082c1a589bf1372298c6678d5b11e234022f5c8db04aa392c59f805d18c618042f58e3f18fa310426b8c870f1a21ac63886611bb6))) (q (q (ReplayFast.packedGroup 6 0x14c5e2910907163a4230cc9011542233c20888d7067a1d0c30c8af11672318495f932f185623f44708c8911fe31bc3168e65265219cc1df8a4715c62b3c99a462d8ff61ff426d89d51b5a233c208832d150e41ac39d87491cc20ba47d289a68c3324044678411065a23f4456873914760404670860118ca18649938ae30ce64b0a30ccdad14a6082c3c7861906a1179e4808b908b472e142c4c8fd172114064d582e889b7136c25cc4b91711136e2c48d43067a14045b8860109b62dd448a8b43123241745a88b651c7e2da472885a289b714045b88601119e01fc03e807b00b2015402b832d1722136c79988ad14761ce42d144db972223f45c2890116ca36b4208832d0f6e2c2c5a88fe709b514066d6805d1722240447f88fd16ca2dd45c285010f6e034c5858b508b1336b435e86b316ea2dc425c8b8900ba140406280d316a216242d1c89916f116263408dad05062d5458d8b17070e0e2c5b28b5d2212506c20c450180ba01fc03e807b00b2015402b8411065a0d341a8850116a2226449a820b05062d52280c05d0746136e31f8b550bf62d7225cc8fb172107c63a481f0896f12dc7b644a58b2a164c470440b863a0794a5784ad207a4c4a1b7c07700e61b6a1a3c4b90d223f7c2c48a010b72136c4fa85008273251c4a48d9f12a2162c2ca81b30c4d047e08f923700b6328c6478ca126ba440409c8edd03ca109c60f8333068e1ce44508c84868f2f4411a805b19421e5c51d89c714be2a3c1b7876f118203a4316864d18b60d1c0a64139a202047c64786ab0272316c2e383478d56068c06d80790b4e16741a393d518910d1e02d8ca117a238243338a8f1a86476a09cc05b19422f443cb8fdd018a171a08fc05b260a0e1c5e8805b19420e945f68399075e0eac61a813924ee16740d2811f180e2ecc0f2842700b64d048138259055e0d1c2388bd51b3a179a1a3c383020e2ddc64b413997a2016c6508399180e0e945f683af17660eac61a83870daa07941a381a301b601e42d385a309522f5485f81391d121cd21a3cbd100b60d1c650411f80b632845e8903d0b5601e40d1811f068f0e1c1d286dc823f12942d58079033e068c0c0903d0fe648dc02d8ca3191e32845e8879726ba1aac9828edd26824404205830710e20c7408f8819180e08d41a3864d0ca61cd49588c5a868f3b744608a8f152a350c5508d890c46238413681ff068e2fb41e4835a9033016c6508edd20660ef462d84a90ca611a44608c1f151e2a8447084110dbb171c5f6411f80b632845e887971766013c3358dc311822fb45478a95151a350c6c48a63199e188431184c9023e301c1d985c786b62284111411f846a09cc022811f18920dbc2ad8891196512962d58079033e06042e384a5081740f402d8ca119461aac6478bd10f2e48dc3f986dd1dba12ac223891326ba2e445a686d52202102c5d9866b1b8623045f68a8f152a2a346f48d43154236245318ccf180e188c4708d01046a3e6c448833306e21db43b7842101de047c17285bd1611102e3f994af07920ef45f6909108151b7602d8ca117a20e1c1d584af1869171e02d886f26810fee2e383fb180e016c10e805d00e21efc60f82e10dba2ecc40c8897194648e402d91c90ce6226c84c8c5b11d22fb240cc5c71dc2248236ec05b00ba1efc17085c70d024f5a2e3c3fb180e016c10e86ab112e1f44651889b00e20b845f68c1f022a1a04341867b213238649b2411597da225c6518071183e1044086805b0fa20b845d9838d1f3e045449143fb80b60c862fd805c843b226444e9341220e47b41fd8ca10b8e2274651821d10320c8476e8ec310fe0eec5ea872b09590fee44e9305113a1b2c1fd881726810fee8f685c7113a328c10e83fb183e22845f6810d08224a249a083231d862f545e88ca119464a249a08323238a21fc5d993c70bea19ac6d68c49151e431a1fdc21d192e1b2c8f6880d054a1a742bd83fb0809171e44e85c70f624e7210ec56b0b8e087424645c7818e171c02d421d91ae08744dd44a580b64d0210ec21d11422fb210ec56b1132328446b8c8f094a1aac5c886dd260a47b419188191d8621fc43b85f50e3a1c9c4148c490cce1e544608a8f1a86292c5e8821d0ec213244cc8dfd0c86316a525ca8d199e323c6038b05169a026c757925118b51b762b5805d251115ae2b5889919424a142b588990d9248aa2b5c89d113234b45dc930523da0c8c40c856b10ed171e3e580c6894b22845f68cfb070e227444c8ca11bc6503c9c283a7176639645258d3b064a330470f88790b461b740d2819f033212945ea85c30b8e1aa270fc8a111323284a078bed1a764e141d38bb31cb236762678c9699830c948f68cc121963b0c8014d3b913234b644e934099f7016c5e883a519413336603839917a12ee63d780c696ff05cc68447679e3a46fc00a846d1b6a1d9a553c7bb018d292e5378c9692371cf4443c33912c51ea610587a9074a221c66682bd21864faa443c95712a6278c4a58e5508451eaea20943106fd062e0c5818d02651c6e16a81a100f1199641f87eb053e4b22171cc2305c652aa24dc49b174e2feca548c4e8cbb48dc0388a448cb319f4939464f9aa231946008d0b18a916c662c8bb10caa16c4849453f8bde138c2b04163821e058a02dc89900b50fee88f84750029016e642853f191e) (ReplayFast.packedGroup 6 0xfec633861702b218f43fd8c810f8e3f9c5e646178176009c26d8a3913aa233c208832d07de481c479845f08ba07bc30b86928c7b02ec16187f3001a009c30c84db19263f8c267820b10f60c945e643fb8fe62ee40638ec10bd50ec647d85ed017607fc0068dad1542233c20888d7065a0cf41f08baf01a63f9c31f834d179a300c1c38325052a0a3443f8051049a1fcc1fd88e106f635ec0dd8062817700346d688cf08220cb47038351018a18f440c89190176003419688cf082236b47038351018a18f440c8ca1168a235c9829289004a0e1c51c8aa11a8607941d88bcd13220e2c6019033204e041c9ad8c57002616bc2ff8a3b05ea2ee43e287af18ce35ec6228c8b0dda1a4447086510e7e1d042c58f010ac90bd646785ed154218b417a8ec90d5623843f988e910e90bd62f686ff0baa35ec17a462d8bda442c6a585d50d560bd617a88748763235c00693052512079405d832d119e10446d68e0706a2031431e8819194200941c384db13aa0c943e389e11242111c5ea904923d648ec0c280b103ea004c6b78c9283eb0a5c0f289e1168a2a846a181a9039a07248859281188a193433a8c570bfe28ec04581f5076224b439f8c8b1926159e41d875e876326144a981610572089e35988e08177003419688cf082236b47038351018a18f440c8ca1168a235c9829289004a0e1c4ea8d4314a60cf41f08c81076248ec6018e6907160e340c280b1179a2ebc19281e5095a4ebc05d81a9039a072488592810c9a19d47408c570bfe37f451d906b0d661cec76840bb975e079419284ad295e3204062801313d60c0c80d80bb0e72089c6498c8b2502159c3dd8e75011e19d428c801d28d102ee5d7901b188a32047408d270eae1e1c05d422799021ce46498c8b0ace1eec73a808f18160b6408d822687630cb4467800d082236b47038351018a18f440c8c8119422d1446b9305251200941c38aa11a860ec45e683a3175e0794819902726b6264408380130bda248c35588e119261fcc267904523da18b24c8c149029a19fc029462d98ce0404316492383ca352c39b87330c9a1bfc74081011af61882490c1e50ed252ba1d8c00d065a233c2088dad1c0e0d44062863d10320ec448cc0d3175d23a641e8c92904f0c945ea84ad07f6077459f801300a252521d8c00d251218f4192825f06ba0cb446784111b5a381c1a880c510322d1424088d7260a00941c389d514a6047436a81e5295e0ec42238bd513a247ac3b480b10f0e1f4c8618d271889206646b930525120e1c19e80e3074a0e9c47d8e53270a2ecc19290330daa0794a578bd50ed22a9c3e387bb2642321477f8c8e8ed317b4761887d1d8a40f48bb46dd867a0e94729838f17f22fc4700940a8dab0c948e246af899e1faa31ec00d0d5d186600688d710a64d021fdc4a7257637821dac739189d0a865a28afd1979095643a88770efe1df42f685f505422e1c12b42438f8e432a0f8c2c3132207c2006c00d1132090c55088cf08220954642805b18d61acc47087f5193a0b6e3e882e084ab003444c82431a861934635910104aa1acc63c8dd10c422ecc3419098801b22641218dad1542104402d805d0f7e0b8416d805b190a233c2088c9d0fea2384978800d0cfa1a042fd8c5b2132363a16dc05b016a37ac3df83fb0d1e20ec7a58c070b9633d41da8bb31fa22a2c341857d23650a0e308876884ab19cc34086b3054d090e16d824311fe2264636424385b64bc419684111b5a095402e88fd0daa1d0c16d828311ae23fc30c8bc315c60f54121832510763d2ca80887710fa172c2a08e568c331d0c6d68d4314a610441968b1b04163f9c1c38ba5119238fc3268c3b198a3dcc3d288db0eb10b6e141825500ba136c6d68d4314a6233c208832d067a186444c863d11fa1b5458588c90c9a19f433982db158a2c340208bad173e2e8474e85ff115e37f45ca808b0c4a28ec36187a51ea6033485d42db9b5a186419684110daa2324339867d0c9a22646a1833d01a618fc7f386dd05b63a7460046dda8fe3ddc5de46d58f6e1efc6a88fe7179518f6141825500ba36b430c88990c7a1edc8d6463d913210441968b0b11922e9c33e863f0c7a3f9c0288bfb03fe417c5e2461988220cb41c383d507ae0d3448c80d311322e9a141c25500ba24046d68d430822235c196936526ce23f461787b70c3223241c3834d1636034c5dd82831739186633e86730d023084611907f173909564808aa1119e104446b861904aa33845a98c2526ca2384388907b0dba240456c8b21202218b212ac61912022a846a188cf0822235c36a8d212586238447f92f116622ba430087b70dba1d0c3168255116222bc7a58bf9189a143c71191488dab18646d68411065a206441388e9070e0f5448c88990da92466208832d069a2c6c79d48e98c3220644138411065a0cf41f088990daa23f44748acf0f6e3a74464864d19a620ec7a582c50fe2022491248e99542233c208860115f22d043ea86b30c5a238236ac6d52359209e58587b7238d20666d688d710322c2c3db8d6a903310441968ba30c7e3f9c5fb85fb1781186630c88191132317a40cc619120223f447f88270dbb1044196889918da30a436acdad1a860cf436a8bfb077e2b3c61e8e9d178a014c7f38ba70d022fbc8258c4f018a194489046d599ea2e9c1eb8e3f297a)) (q (ReplayFast.packedGroup 6 0x2e646b9304811f18640098c9d064a023c0068ca10176136c4ea88cf065a0cf40708387074e4e145d986d517aa111c490904923d62a9c0f782b718d6057405c40e1802636b4208832d069a038430c8013193a050464287c7082202ec0ff8dad065a0d340ab8c49018a0c94047825f004e136c4ea8d4303ca0f4c7008921051a111c4f59049039207bc15b814d0422193433a89931f0a022c4ab41418026104446780bb03fe00346508619193a36b4196834d02ae31240a080b1018a0c9404780e309b6083410287a1017214045d981e507a63804490828d088e27ac5ea822b0392301c0a6836b0c9a1f620abc3250fa6459c07041419b5a1044196834d0c32004c64e89d5119e0fbc2238e0101c3034c5d940b984be32840718b4d004e294c3c38aa70f8e1f4c3dd8c6b190a312464789251e563d5c66a408f8c32004c64e800d13aa36b4467841111ae0cb49449305064a023c1a68dd7030a2ecc1f983ee811f18640098c9d001a4a2419288d7260a32844ea833d070e0e9c9c28bb30daa111c5ea91eb124205645538c6a8027003494480bb004e07fc30c800d09b627545508d43119e104446b832d067a0f841d888fb19324c140f28013179a0c941fd83d313c252bc22392bb209247ac0f782b701c2023c64082110f8e263c4c9916702ae255c252814101721b04313414183ca278419283d30f8e0a3449089eb039a06a46cf8295295e235c0fa81610342050434586db0e61055e5a2818102ae205c493876109621392047c9d5001a186464c81e5179a278422391eb07a60c94a5780bb03fe0fec55088cf0822235c196833d07c207c404781810312056422188e118ce0b64649874909ce28ec490828d10ee0a045ea901310764a046f794dc83e327542239049052e47ac00680bb03fe186464c83fb064a233c19680b902ba28ec6338db909ce324ca5187eb051a27ac16c8476811f038405d89d5001a186464c81e5179a27842239049056e07bc8f581ff07f62d1426d8aa11a86233c208832d07c2023c10381a9039a07c447086ab0e62193414090e883e31fec0f842818cea4e0a103c1e5179a278417f83d303fe0fec1928b4513d611fc490919509ce0a044928e21020228ea070c0bb13aa003430c8c9903ca2f344f0844720920adc0f791eb03fe0fec01384db119e104419683e1018a061405880e11902023c17f820706f64492103cc81168a350c26a92810c9a19d47408c571bfa17fc36090b91475023e0068bcd07a602ec0ff861919320fec1928b4509b62a8452988cf08220cb480d828d011e31143c384e71916319c492815b0a8e3d5c0f888e081c302c40c280c503ca27841e983250f8e07d449089eb0519004e46b800d260a186447d8b45076202ec01384db147227546d68aa11a86233c208832d0416081c31e82f5070e0ef41a68c031cd2116c0c280b12092004c62280e10c9a19d462b85ff011624dc4ab8fa9130e26bc25b8fb30c2e0204359816081c3097c2088aa11472136c00686190176009c1d888fb11ae4c1410582071b5a0cb417a8387069a03144ea83bd180639a40c2845b2092004c0298c45052e326464081e51a86233c0a58c93100603846338d7b11c218b47f140e18416320464c880309ce1fac07084ce8c5b1804045865118ae042435740e184be014c0a5820b190207fc55081cb0e621aac47087f30ec2038464946178402081c5a280271a8619446ef40139902079464c88cf0bea442c33f87c50c5a421c36f86ab11c21fcc43f831d0646004c8f6870518ce0404348858b1fc50bd600680bb0762186447d8c9911ae4c1412f820b190218f40f284db13aa36b45508d43119e104419682f5180639a41c5834d018a0614058899101d23c6c4e689f30c2e17d4885867f0f8a18b4843840b0396004a30bc25f132203a45a28027188a014c0a9864d0cea315c2ff906101163ea217ac00d01760ec430c88fb1932235c982825f0416320431e8201040e07945a2802709b628e44ea8aa1119e1044196833d07c2409c31f8c5705ea139c3e287af18ce014c64586070dda1ae479589a90b5e3f1c30b91eb11c21a442c58e6085eb10444678aa10762003430c88fb1932235c982825f0176082c64081e5204e18fc19e83e10d1a014c17a86b983ca409c5ea8013238a12a4083832320b20522346c1e511ae19fc316908717aa4714254832320ad18fe710805322161f143168705002518f69ad8ef527450ec600688d72682003446b83b126050fee9d1935d0776093404743b1801a36b4208832d11f62ebc7f3800d11f62ebc1fd83b111ae0cf41f08bcd0c7e300c1c6863c8c7f0eec413463d91f600345d785019b5a10441968dc083e3009c49b895303e2261c4968a3b0c1a05821fdc8fb0f0e02ec013800d09b6275452988cf08220cb45a28baf09ce319c1fd8bcd0f8e1f4c3dd8c81188a4d74645820d040a3cac39c8a3b1eae3ce4730850087f736b4a1d43b18176003455088cf082216bc1d888fb07f6238430b8c6709cf2ee455384e71901185e0068b450176009c26d89d5119e104419686b90d6e151c1f79207056e3c522a3c6b70d7200345a280bb09b6233c196868d02ba185c5e687c70f7632049ae8c8b041a151a30bcb45004e082c7d48c810f5e4d747958c8a87f717b41d888fb001a2ebc5a285af012a36b4208832d11b6) (ReplayFast.packedGroup 6 0x1f63e3897a80f70e1c03d8b5907422d940f2805516aa08745c283251c0252bc5ea8b910bda23ec5c68af710363dac8e8873280f7066c5b281e500f608745c2407b83362d9402a8b550cda016621d820680af1b7c8854055813e2e2402a8b9111f60b6c5c640559722027c5c481f50576027c5c4833d172201ec03e805700fe015402c80a11e661e5c12f889d126a363439c820b133e36245298dad152a241c482875511822d945ba861d0c9a19ac329834f16a22db419590d916b9027e127809f0b4509ae06986691a61027e03d807d00ae01fc02a805901423ccc12f809d013e179c5b288990e5a226c49a805d04161e3c5b886010d6609ac5b48e3f16a20e8c0698d8d0c2a267c3268dad15e6468c1df8b5c84d701ec03e805700fe015402c80a11e661ce43c7820b04be148426b8adb1a4e42b40298b5114b219841eb8d6d16ea189c0629108814301fc03e807b00b2015402b80a114fd093e44b8b8c8443501c1104241913a2e320fbc6ab11d507be3d188c08337244c095c89f1719028612080a1171a226c25c40a184822e342d1812b048207bc12f883b0142066c0fb8b7910061d849088f4b049e1fa465a81fb0b3614ec9128879214e1d9c19182ae83ef066c0508b5904822e340f7825f20aa093c0fd825703ee179c5b241f784822e340f79055045607dc4cf84db16c211a44408b9111f62e2403883bf0e32089675981788337028416581ef20aa3e2c5c881ef04822e3441d88ff12022dd45b2808924d1028641d8b5904822e340f7807f00fa01ec02c805500ae159c49a819b014207dc11590548143101c050809f133e362426d89ed16c22084577844708562d941ce848e8337015c02c807b00fa01fc02a81ef0ace24d441d8b5904822e340cd822b03ee267c26d8b61080634743f58b0702da167a0fbc20b01420274135826f073a0e941d187a516ca2e245a88e3f16d1066e0f7905482572d6412f807f00fa01ec02c805500ae2c0c1748935044a08a467181f705ae04ac1708b84825709045c681ef0142028c3fa879f121e2e243bf812b1052211c42f819b14f229dc83c800d16ca3edc5b042e984be2c0c174856717090ba61208b8d121e22645c442e190761faa120c241170a225c10e8b8885b70e9415dc89f16b109060f7825f045f20ec40287eb0fd221dc43a8b2f05e2170c2cc8327002a2bdc03c88eb0332342416241ef80fe01f403d805900aa015c3c381ef126a08bc5c48241113e2d641d28f751b122a54704821d16d21ee45c24241971a015c02c807b00fa01fc02a81ef126a12e4117c78701420274051872d0f6e1ef444b820b170a2da45c687f509ae3d4c52c8a5b14a6282c1f28a770a6609bc42f84ef1345089e089929e843b240c5c84207972207d647d8b8c83e31e1494f838083df1ebc5c287b1171222744878b8c8313090446041619fe608bc52685bd09fd051e0ee872b25f905061e494ae822b198c63c40e18e021bfc00a40cb863e01e202dc0e100b6032c8e488970cfa04549a240e19132032c02d909901c20e1c1e783d905760f541e18bed176619cc61a8c070656316c8a7908e81c3016c07090990196225c6518141193a52f444d81150d1e2ecc5f68e9d0ce6301c195838d186a316c20d908e8283016c07087bf028e226c0a08bec828f032c02d8f850ce60b820a0cc49194632143fa8147176619a402880cb00b603842fd8c070f3a1efc84c838d228e034c44186251442289c6678d070eb205040ff86730522316c11592fe828f016c07087bf1ace032a070cc851892032c647805d0f1a1ce488080e118b619cc08a8c9d028e225c3968ca30cba1fd43c9914714a22ecc3ed85da828f312402d83cf07b22fb45d991a1228d0506170805a822b0b6c02d40e180ba44046358c85191e1ce4624878d2132032c02d865109f222cc08a8897297a1f4444d8ca30cba2ecc0288bed0d6603848498e05144207fc6948527052104566478c4900ba31ac6428c9d136a1acc3fa91ce81c3016c1ec83c31766243460340cb8196327463c89151369032e065805b15c61532065c54d0196225c5b1865d19461a0c5d986771f0a193463c8899190a226c5f68b43144235b4070923917da016c2fd8c071bea045477940e1824e016c1ea8f8518b6323c732805d0e724d1c63585db084a307a065c89901c219ec62d805b0a9a0f546248c8527ae225c19280cb194619745b18ef319a228b45128c8f154a384405d88e1028e2652070c89700a2153444c805b247202ee1ea83250fa20a1c44d829503ee0e4a047c67122a1004e6d68013011e33ec7ae80e11b5a10441968013011e00346508bd11dde02ec7a488d7260a186464e802709b628e45508d43119e05040b08fe3044d0586345833d094a1adc470858b22024f1c34886210dbe199c8858c4882af19bca1490c6828303846d68411065a004c047800d19422f447778c85067a235c9828619193a02ec0ff8aa1119e31ac5dc814102ae1b0447041578b0a08743f98761192e35bc78e8285002a1394380910b278d050605d80271b5a00340098ca1011e2f447a484db126e261c4ab89af129e3bbc6428619193a31ac5dc80e111ae038c9828411065a33ec1a68201169a27544678f41019a28ec7d4873f192e0ba46478a6f02c206a47c440e1801a4a22047c00d01c2023c94440e1801a)))) (q (q (q (ReplayFast.packedGroup 6 0x4e4645809d0e72020c47586ab19424d74031807500ee0c142ce86d10b4e090491987e90fde503463a8601105220f426786e300320ab4a4c83ff02aa05bc82384c70a0e28f42778c57194a24ac51f401998360abc196801923f20ae49e74063900a225c44f8be9031a04e404e808311d607b43f487ef099e0b6c56882bb16fe4dcc031923f15c10b6e4028897113e2fa40c68139013a020c0f687e9099e20a43f78c8b26ba32844758739048248cc16d832326464dcc0a384af09562cfc55a847107b90b6e30086ab199601e463a81990dc60ae4601832b23f2111c22d83ff18350ae650b8e5918362ebc196846283db04e444b8c8b100a227c5f4818d013a020c9ae8ca111d61aac39c856303da090491292330c020ae4665807918ea06643718691147a28d44b3934706562a6460d42b9900a225c44f8be9031a04e404e808311d60c8c99181470bea21ec25584cf088e07347268471156a4d4a0f6c805112e227c5f4818d0272027404188eb15a21b3c7e2866505761a64191801515ba2dfc57080628273201409c883b0fd207b4475859d05723b0456886c90bee411215cc80510761fa40f688eb0b3a225c09c829b179a1fac622818d113e2fa412092250c021e1456d81fb05f22ebc12b8e591f6a15e42e18367208a49e47c541ed827220ec40287e90536014c44b8bcd0fd631140c6889f17d210b457b843d087e3e2c15c85730ade1664120887b0c021e1418e849d09422b6c28c82af002a2ebc6f781090291063646b925a813b225c6228805031a23ac04e80c70d9a2b4436492e8813b225c4028c45031a4d74475889f17d20904919860103da0cac1968c03183622048b5846903323a0c04e817922650aee44b80c71f5e2b420f6c6ab188a322c3c684d70e72258ca488a510c9a22a432886610eaa315c63a820b15aa1b443698ea51799063644b84d719161ce444f8be9085a2bdc60d82b9065a090430088d503da06349ae832512c62f345288e4483db225c2168c1b15ee0ae412088d50c02227c5f4832d09ae322c39c85f318ea4324330935d2921063602a8897085a306c57b82b9048223543008805113e2fa41968585080e322c3c684d70e722bf45a2887b19424d744148a8712c6225452f8a5113b215a43b5876d0eaa13cc0f6820d1cc226a47e383ee81072bdc40288970be2227464081391916020c5e687d31e2104e641d82ba81071d8c44b8af726ba32842168c1b0572090446a8601065a0b6c105878f0272258c041413984160b6c290889715ee0ae41208601085a306c1968585080e22b4469813918ae258c4dc834b031a2c4a15cc6cd0621063657b85f1112e10b460d832d080e20147f38351175e031433c93151e7904e602a88971836234c456878f04161d8c1968afd10a6235c31585ff1ebe018c4b18a8713ae090452889b9145e297c37681390ea63e947f383511f1a4b8c79b861d019a0ae47b083ed036a38b209cc055046a1bb446888ad0c021e3c195838b041627bc4b48a3b12c635b44f98a35133e271c4dc94a9109a09b48c3834b069e012415f818d0c3e04e2174c7d321950b6e44b8db90e72322c64982bb8f722014865822e849f3e8407b911c8483225c63340e1912e090407091c92472038412083d50f7e20ec5798f4b064a150443e40e18482226c44c87bf01c220ec7a583251d3a43942e2887c81c317ec1278e6704820f5444d872d112e226402d87bf27ae2c2c02888c907d6193411580e100e204041378c0518b238ec5d882770575038612087bf27ae2c2c02885fb049e399c1ea889b0e5a225c44c805b1bd6038416d826f91fa193a070c0e104dd0b6e7738a908577424c2d8838d1a8618ba13bcd3318b109be1f5824728ee09bc422801503ba11dc18f84af249e0a52137c77d243240bc591424f84821efc7188899113609043df827700a209f412785171bd609bc00a427d9d3a02ea137d3d703ba1c143399248849f1efc44b8f4b0efa21149c7911284831efc12088971e964d12120c8970bf6226c396805b0f7e13bc12082f7049e399c9a29055045609bc038827d05271144548427d84fa24045ce8c23184a2d4c6ee427d97ea2e645fb80d30caa1bb467f426f9cce05c47c1826f186630145d88d8518b109be00689c7230e4cfa127c5150a2e4a846f580150f7e41541238897021e1d949b2424189de17ec6f587bf07b23a3c120877f048e4a84a5e824f26b24a5c33d8293021219140e381c10186054406c827d19be2e0c912424f912e226402d8e6726da4ed44808c231852308461384d70dce1af48b14241912e20ec9a2419ba6da348462c8d63180a22dc71d916280b301540118fef0095015602c8b8900aa2d5444d819b04822e342f3858916ca2e1444c8b9a8483016444b8b8883372e4402c8b8916ea23fc12740599722066c5b4805916f223ec120421d8be6283a103c5ed1d8a1cba02cc66700b107d60ed87368337066c5c840a3864a028a0cdc05516aa241448388fb12062dd45b28b8d170a00ee01d8b3e8257206c57b40a387a6406a050c08d00f1027e3598dfc813b0eec73780c080ff1c0c8d3405980b2027405184d70f42229c460407b8f42230202cc05916ea24145c8405980aa2d5403d8b5d071e0e6c1ca8b5916a22d9403f832500b2050203fcb85121e04aa03dc07b16a20e9c5ac889f040d) (ReplayFast.packedGroup 6 0xd43d182f48273396401bcd73251500d65a681ed168a038c01a8b290ca617fc09c88fb074a11da01acb4d03da2d140c68b39006a0e641d783a507562c645868b151642042c5449183012e145c1298d3706a100d60c68b39169a07b45a28035120638244608b41164a19343358663120e143c3dc8b0d16622c840f285f51d76442c8a9912f210e41a46a34035969a07b45a28a8f152a2a5c6c48da5006e2c6416d8b15202a00d4586843b227e2c7400982fe806b07b45a28033006a19ac81d4037806e2a3466781ed168a038c01a8b8b162a0b6e5a681ed07f62d1215dc7c10a1e19e460942b98f423e520f6c03503da2ca415d812705720bdc59842b983da2ca45a688af031a2ce415c8b250f7a225c5a482bb024e3adc32a8b0d16160b9a15dc18d16720ae459287bd03da2ca4019803512ee0aec59082db2392196433e8b0b16222c5420c8b0d27ba034c32a812e8577225c5a6890116910ae60f68b29006600e432882b9161a226459a84d7060a2cc45a688af057628cc4e985350f4a1e7458894bd16810c1644c8b3509ae07b45948035112e2d2472d8a21024e0bde5ab8b4c8573226415c83870a42047402881ed031a2ce444d8b15073e0e8c1c68b2116222c643df824d07d50ae61f981ed165219442ff8033006a135c48b80d3062107b644d8305164207b458682f716220ea40c68b39241e2c9444c8b350f4a00dc0198b1505724ae217bc30503da2c340c68b39241e2c9444c8b35006e00cc01a889b0bf62c5458c82f7065619a426b80d315a6221448b4305831a2ce490781ed00a22264182889b0f7e0f5413e889711922d045a48673122a2cc2182c30516210c4644d8b14860b063459c920f164a226459a87a503da2c3444d8b150746405415cc99f14a609ce33480d3142507b60c68b39241e2c9444c8b35006e00cc01a87750cf6226c58c8b15065615c4588838b0f4a4054105899f133a294c4418d26831b06344568b4c831b09cc0c68b290ec607b402e8b2d0c020c1415c8b350f1a1e3c5928b1121fa3a3c33b8e771cf20f3c44b872d16320bdc4f48b4906564212182c3ef04e507b613983ef04e606345948037006649bc52f8a6714a60f9415c8b35060a0c4458881ed202a4ae41d18b211c622c32188c30524de0ae459a8a67139e29945058a5f14a609cc0c68b29006600e41888e79164a135c29a88970c9a2d2446487930fa22d02188c387078627a2182c72d04e50ae644c8273968a2d341d88305163209cc586839b0572038c01b80390f16293453389cf094909ce1a88305163210941888037006a09cc4e58373163a12941c3838f072a0e6458a8b211622109c11844a5806a00dc07188fb171611de5a4889f162909ce0718037006600e46c48a63149a1dc459e8b351052200c43d8875060e1f1c588839904e5109618285d90bea2c942128b1901c6272c47d8b49113e1bcc1c789e8884b1e54019803913a6199c29b4305884a0634594830506a21c0c746442586a2063459483050cea360421280148877241c59044259206241c5a08b2117aa0c748e243938e0a4dd2182cb0d060a2c441d7866b0f2e038c01b80330072230454a8d8913a6298c1398393149a1dc41838b41167a2cd4414880310ee21ec3e28b250bb214da182cb0d07f62c5407180370072240c47d8905120e2d045a48b31164200ec592879508ce2a545318a4d06090fee47d889f16910e4e071803700721e44a1f42e792022c820c6cb4d072606341888b4485732cd447d82fe831b0ae401c803705ce2cb430388b3006a1bb431c8a3314c606341f78772831b0e4c0c6862b0ec620a44158b4111322cd43c6878f164a2c4433e85f5297a39dc46489dd10f90fbe39c83f287270b9c5968607116600dc01a803907262d141f786391466298c52683f391322cd21f7c6ed00b50e4e1738b2d0c0e194c9f3873905eb2cd417a82ff913a2d22173cb4d05ce2d1417f8351920a2cc217fc2e7168a2d3417f831186a223ec5a442ff85ce2d145a688fb16921b2417f864d05ce2d145a68763006e00d401c831085ff0b9c5a28b4d0ec600dc01a803905fe2d24364835107262c9432d83119206241c5a08b21113a0c447258cfc87270b9c5a28b4d07260ec64818b4087270b9c5a282ff16920d4436488b3006e00e444e85f5166a1cbc52686df14ca194c4f98fde86a31e2c182c89d16690bfe1738b4505eb23ec5a642e78ec6017216dcb4d05732cc444b88ff16910636459803700721e1c0c68b4505b62cd45268a6513e60ae45a087cf05762c9215cc18d168a2d3447e82b885b706345a28787116600dc01c87c30f922d0459282e71662195c16d8a031a52049c3b7888f20190b9e0c68b450f922c943e18b410f961e1c459803700720b9c415877114ca27cc15d42db964a195c2ef42bb8c56194475b41ed83da2d0459a8b111c361fd415cc897169107b659a87390f0e1f3c3e88b251622082c693418d8ca6063458a87631172031c59686070f0e22cc01b8033006a00e48068d77027228cc39c83a513a6298c59a8b110ee21f1c3e68b41164a216429b418d8ca61d8c45c80c7165a181c3c38037006a00e46bb873911422cd209cc8c11c16403204ec0550c62384c51786b114a6350c6d6802a8107194c3338c3680c70ab4152816f02ca15cc03c4019900a225c44f8be9031a)) (q (ReplayFast.packedGroup 6 0x226462f83cb07a212741d8808919e61edc630854f063a09649328bf68a9f1ce41c5886a87631b04567805318722f0444c8c5f099e21a41d888c9174619cc0808ada87a3201c2f9884d0d822f0444c8c5f17ba082c43d888310fe133c3e781dd1c6e12b41eb854e879749a4403846d08d6124c267813e84ab226c5ee889718d21b9c62e805b0d822f0444c8c5f10b6229c5fb8cd904aa1fcc1e88447079631843db8a5716164b4a1e8c05b112e31a44538cd910b61b9c62e8c6304aa2c1c0f18d930d82446c255830710de0f4482a8c6084ab016c44b8c6919b2318c45b825508d63a5245bc05b112e31a466c86e718ba216c63184cf107611b40ee8c6109560c1c1e842558d82226c42d805b112e31a44538cd90dce317409f830707a231843db881904a90f4644d8bdd0d822f044538bf707160cac02d88b10dce317442d884d1132317c10583d10e7208d41368f47133d04fe43d85ed0be604fc00a48a7912e31a402d822519b1220e3db883b10ed08961df871908d20894440485b912e35aa42cc1e5235521363608bc11132317c3d2878f1872295c63048279062139240cc6c11132483c3db8e3125e51b9e373805a8f9b227c63446e7912e1b9a360c72d067a226444b8c690d821f348e48e9d1ad51fd623684ce8d831b0461247cb898a1f2a3f0cb0322891f369618c688f971444a0e45c390061f1c3f485c310e908ee26d892f04751f261cb8d008eef3e2c3f68777226d1f0e81380148f7f206c47547b1837a0dfa12ec0950126146c00e825c8f53044485f479f85921fc23cec2470fc11e4e4d28d7323fa00523c8c6430a2e49223bdd0a91d791d9e5428c928db322b41c0837f04561b623afc0e50d4d1c8e1a8947112c51c5677b8bcd275a300a389ca8d024e2a54531885b0c691bee47f805a8dcf23fc63446e58a3a261a1dac3b518a11b6622386b68d83240402d46bd89ce0fea107c4d71a4e1d44161820e8d7312e41fd46b7a7be2dba150cbcb11fa2f3a04ed379179d00ce019809c80ab0154150469980aa3f8a346c05500661ea2032c03300aa0192341c03300aa46422c7c0550b1d19e602a803321110d96019805506c912d6019805509690a2601980550511199602a871282d700cc02a816a8cb301540198fa889ef00cc02a84f6897b00cc02a84bc813700cc02a809a8caf00cc02a8e428c7f015401987228c7b00cc02a90a48c5f015401990e88a470154291430b80660154185453d80aa14f2107c055041d18b601980551d15187601980550df5186602a80331d9d185e01980550dc9075602a81d48c27015475545f780aa38b22f8c0551e6d179e02a93ea8bbf00cc30945db80aa00cc71e44e180aa13822dec055006627da2d8c03300aa29b22c6c055006616322d1c0550066377a2c5c03300aa39822c4c033218515c601980551b2d120e02a8033090500ae0198055005500be0198055005d15360198055157100b602a80330059151e01980550e29150602a909a8a6f00cc7a0453580aa3f5a299c0331f21149e01980551f8d002e019800a8a3b00cc4984519806624a2280c0331259139e019892689cb00cc02a8cba89b700cc02a893c89730154019895a824b00cc02a8124894b00cc02a8954810b00cc02a8084890b015449b447780aa255a033c05500cd10ee02a8952884b01544a843fb80aa253a1f9c0331e150fbe02a8f2887d7015465f414f87ae053a1f2d4bd1c7e04f21e7c4f90ca2384a1d8c1db0d020544464886703961cd21d5c6d91e5e2f121d4c67f164d0e5634f8b668727241c64b43578c0e1bb44ae43519c8e306a188c7d30aad0c163e0848485a73b2c783411f823e0b4c0c4c8b9031100e60f286790072421a0c4c89f0cf20f240c4803926810bfe0ec810902990bde235840084472e3c11142f5862a12ba178c07901be171a173c2f115390b6e3298c54814b22e446080a5179607bc63f411f823e0b4e45c9306843b1acc632411f913e22e408f9340831b3f7462c411f87920b6c44f82f50bde0b9c0c682d31a9616742d5867f03ca4aa439a8077023e21d42ab911510921c3c0a6821d1076392415cc01d246108761ab9271256e14243bd81fd01b5047e17383c905b6227c17a85ef1a9604040f2867f0e6a16742d586ab00ee48dc15c821d007e038c3c387b90f8a0bfc72582f7018a053407481cb0236047c0c88333212e3c6a17fc7e9099e21a40e684ac85cf0f24169889f05ea17bc0f2867f0e6a352c2ce85ab0d56087401f8427095211b400a85d510ea1e1c3e282e7018a1fa417bcfdd18a50bd633f927705b6079401f83c9268617d4843818d0db6228406f82e685b722e416d910b28890b9e1ad814d05924b0420142db879222e437f8701002a5114169c67f03ca17d42059086843b08741cc82b9913e301447d8c06843b00fc7b841ed895e0b4c430418d8cfe07948438acd095200e49d781cd0e1d06260f283c90e620e4c6a587030bde005493b919a807317d4566840b0eb900d60f2851c806707b45a28b4d087607b45a28039161a19ac01a8b11169a063459c890311f624145a08b4916621eec192803b164a01446d88b190736227459a87a1031200ca01cc03516222d340f68b45031a2ce448188fb120a241c5a08b4916622c8419294b115ee206c10e403383da2d14333803300720ae201ac1ed168a) (ReplayFast.packedGroup 6 0x320c64691170d6e48e422381e510b240dc25642d385224d141eb889b17d6326c44c8aa3194609dc62c88af2782197464182d3191a445c39c8e6d0d6e297c2238a3b06fa0b861958c0485a70f5c45d814e852308ac0a7934507ae226c5f58bcf194609dc62c88af2782197444c8c831176323488b8739046a30141be9265088e498c0b8427d82de0ffa0e9c4d90d6237f20cdcaad14722abc51286b50c460614349414f91362fac0a781d3078a2264641827d00a63b54148819b0cf6042c7928cb11e5a0e048af91f0833732540cd88991c76311c6418ca318b209dc457865105a634845169163191a13bc51b42d3988e19440a781d3078a066c12088991c76328c34082d311921edc9fe42919132320c6238bcf0f4a014c0a781d3078a066c12086011c76328c5808c9b24721a04148877518b219441698fff0eaa45848b6873d017245cc312839d144230cc09381e515ca4532169c60114a20b4c52c429183a622646418c470336090491c8681179e1e940a783c51946323488b873911ee0a4213ec14f03a60f140cd8241188e22646418ca30bf6323439c878d04fa445c91c88f70d020a463ed8c5884fb074c0cd814f188e226464194bd18ee34848d78a2d0e1631620e9c19b048218040a788991c76311c32e8c8319462c045d880510cd2226c5f5936f15b6034c3128a21144e28ac6948d07128617ec9c68c8d0d7a4ff439c878d13fe0cbc19881ff041a0d0419f8c1d052208ac7368a4d0eda326c279883704fa146427b8c331366074c22a830f091d0a461e1829124ca1f449a24245848a0fe2169c1271ada453463986248337325444c8c83188e053c1908bcf0f4a226c76a807102e22fac196805d1c761974651819b18663b641ce8409162e3dec4df89d71a0e0fb44858f53052e326c3f982e08337066c169814f077e017444c88c307161bf46c08b730c862f546d4837c871701740cd82d30f6e053c1df88990642014c44d80711fc207947278e590aaa0544363929f24322f52169c899029e0c8444d8419161619cc7f0419b80ba22640a78321113601c4a2d936524721edc41d9055165e47f472c8253166e00520a7c19b00e201740a786850cf61a0464a923910761edc136c2c51e9647643f8419b829e1a14340867b25c2316444c8c83188e34840cd8a2d09de323491c87b72301053e241814f0d822f3a0a7c483180a226471d8c4719061e945be814f186632549a287b720aa08ac44c8c8304160e2c1958ca321b6271c4e58a531b123d4c64a826d0fe60c1c441414f89061a141eb814f0f6e23220a7c8991c7630143428c83188e1e9412f805316fa053c105838b0906328c4588c9505a608ac91c83d7065644240f280c502a20d3c0748e8485a70f5c12f8053188e2264641923922120794062815122e6194462c93710f220b4c3208784829f2264641820b07160cac65188b1111e1804445875518d2271c52d8071047e05c41a78b171e36031461980e9029d120e60288991c7619746418ca3191a017412086010dce2f3c5be82350e7222c41c5933d09051b9e62386e70ca231643308c7700ba090430088991906323439c868519463014458865d07b252f464d91170e5a0cac4b38a3b155e297c9a28abb03ca13bc9b886430dbe1c0c47c8015088e4fe2373c685180a1b9c5e7872d00ba090430088991906323439c8ca3116238ec623865d16020cac35e8a3b2a06258c52f8d210d622944a5e93fd193608341028abb09e602e2373c05d0482180444c8c83191a1ce46518c05116238ec32e825f046a226c5f592f907164cf2342cc051762311c3348ca31162226471d86850e5a034c19586bd0d83038464a46bd8cba22646418c8d00ba1ce4120860120611a1662388991906226c5e78e3917d5172e65188b1191a445c39c8f188b4717441c081cd13d5023e047805c8b030be47b7454f89ae35947b340b9819a035435e409d91ae4d9405c8ef300ba027424bc8990567038405a409d91ae02e4779923900b623fc44d91f7189a23cc36f809d056638fc0388ba502e2534c1d194ef14523f9c35589b9135a37e2159c8d701723bcc91c854f00ba160415983bf11921a1472c8d7323fa1df400a85c50b96125c43a8d4503324a322c0c0b900b623fc61d88d7013a3bcc44d91f7189a2ba41ae832b071601c478f889902e231b466294ef16361e9474f85811382236c3fd87fd0e7a35b42d1454f8172235c91c8ef30f6e01721e8c7e314be0d84526409b8f2e026c46043cba3c2215c6e642739842241c62441938296064c06142418796090212ac3a304e5090644d88b9048231a402d8901184a31943738c5d07a219cc12a8c610f6e106440c42558d821b9c62e83d10ce621340298c3904aa05c445c824118d2226c5ee8411065a016c4808c251782226462f854f1f3a2fdc1d18bef1745213612a817111720904634889b17ba104402d8901184a31943738c5d0d822f0444c8c5f0f9e295c20c8c610a9e2fda1e8c8b9048231a402d8901184a31943738c5d0d822264625810107a230e433e8e3f0f9e17d452b91dd009e3bb487643d191362f7445c824118d2016c4808c2518ca1b9c62e86c11782226462f8adb22d22e8c8cb8c608797214c42d43b188b6340212ac05b112e31a466c88971ad6095421592690dce3174203889b17ba318c02d86c11782))) (q (q (ReplayFast.packedGroup 6 0x16c99c88d7000a226c0e0817100b6472445e88fd277a0a846a8800d138e001433e805b0746383c32a90f91802090420c87bd00b90706002805b11ae01c40ea81c1113609dc45e826f239219f420c82870f7a05e2148c20b234509de46b800503aa07040f3d33900b50706038867d07ca17d444d822503821cbc39a81e706de3f940cf81bf1ba5070633e83e50f9e232413b889b00e21c3c6da81c11a32491480c42778bea02540f38ec51e423bb2112c7cf0bea09dc8ee83130ba24d8a0eac0710482001433e81d507ca17d43e7807f025239dc8ee804f0e0a42740a2c145002a16a44f24129800a483c11293290cfa1f3c46483870e5a0f9446b889b0d661804290865d00b61c4409e825f120230ac5f88ad918522e74195873901a615144b18a3b083a107c51089b912ee271c313936121fe13642a6842500b203ac4c581d70251089633e87cf119243f41df813c83ab001402d81d523924ce20eac0050cfa481402d93390e5a01c4120860111ae197402d829103aa05e61df8469044a0dfc1be842b02f2512488f825885231cb403882410c02235c32e805b03aa0a1e1df8469044a0dfc1be8429085605e420282f91c690756541932911fa0cac6448103175a31fc5e5820b0e72361c8d140d782b2035c28e896c830b00a4012862682bf15940d9412393e2411a05dc7810c9502c65ec80d3173d0276058818502bd001637d92f1000a027433b87cf19de2264396834918da017463787390482180405d8ba502462fe419588b50a8a258c20d89b9184e468c73b8d048247001404e87cf0cee235c1bc88c881771f3c33b834918de2264636872d1c7e309c05d8bf9078a232205dc41b0e7233bc45a854b15ae2f0a04ecc79189a02ec63788b300ba46e444d88990e5a31b439c8123227a02746268cef174a4b5c67b908117f2288409389631ec2534c48080e91efe309a091c00511ae0c3a05dcc4d000a235c05d92d91c7e4d9205dcc792766048c120913d013a31340028e3f113634448908a21024e016c6de80bb2299048e89e809d189a001446b807100b6226c0b888af17be003451793651c7e4b5c7b08fdf017703a42778e3f174a373c5fc83bf1dae0dfc2388d72800b4fa405d83d718e21b1402d800500ba01c43db81710e5a23247a58e31001a19342778c4d013a28bc4578fde800b016c9f486c51132331463680bb187633bc12091b90c02048c33d8e231c622b8c3968bf90f6e2f0c4588f8f065631bc925820b000a1ce40ea8529274d048e02d86c5113233146368c7118764db4626809d024622bc3db911122c5048e02e8c6f23720a4205dc72d00a22af45d293e918760cf4978805b0526090402e807102e2534c208800d12f2271c0918bf9113217ec63680bb1786223ca4e4123867a090403894d302e2034c24088b1071a33d487f8f1b08b63bc44dc822b135a0a1c7348bc31a62060c7de81d70246262a149d3e925e2180444c80bb80a22e9461d80bb26f90a46626809d1459075645a950283772e9c39c936a829f3d8c5de40338c02451a015cca3029e00ac0dd889b03aa0a441f28a57241e17ec733803305250a469b281d5805606ec44d8beb029e1f3c44c8c8319462c0471f8bb1241e034c62c93c1115e195413b8c7725c20b4c5e78ed50746075460283bf05c222441968c1d00e21c6414880e9145e464a170c34f1372049c8d2863083ab19544ae81d485a7053c0dd802b241e09dc9708c7718b238fc5d8889b17d6226407085fb016a301469090a284ef472452b41bb829e00ac3e788991906323439c827707ca17d433e8bb111361cb406981bb15c610641898bcf1daa30142778d2a837709dc015814f0e5a226c33e87cf11920f945d885f500ba090430088991906323439c938d0cba328c619813d07863014228832b0a8a2a4451d8409138e30746ec80e903761d9400a92ab205a325213bcb7d04ee33c462c805d18ee46bc69082410c0222646418c8d0e724e340a7802b0cba328c19e82d3179e3b543c78e0509a20b84187ce3f276d0b8663b8b0117623e8c06984631442384c694812709fa38a431f42d384ee316402e8d2118ee090430088991906323439c938d029e197465193651d1e2ec47d18ddd08c62884602832d024e30748c980e9243909de396814f0cee01746908c770482180444c8c83191a1ce49c6802b0f9e19749b28e3111922ec41df82e108c500ae91c802b029e023c12086010cee326c32e889919064d149078e7711364e346469117179e2a8c76a8beb0e7209dc60283bf148e2ec406983a30522297c3c48ceb045613bc1be92030e062f52148c2410c02328c6d68a8706a63074203822484ef1ce411a8f8f065628ec3c4402b829e22646418ca318b200ac02e80710f7a05c491c867d268a226c73b88c91616106476a838717623014a4b8d7d1c1d00ce24b805c8057053c9a2802b239248e2015d345194609dc1208c591936197444c8c83179e226c5518beb05222ec432a80d3074600cc646911705a630141df86d901d245345178a531a8636b47ff802a85a70e8c079832b0b9500ce0a7889b17d60a445d880d3179e2264641824118b24f0464d8aa30caa328c13b88af074600cc277804f268a1ef491c867d0832467c00e8ac28523053c9a28ca304ee31641eb829105a622ec1eb8c9b11322a8c65188af0cba) (ReplayFast.packedGroup 6 0x116c6db400d800a003434080331132023c388872d0202033c02085ff168e51fc61b81031ad10106002800d0d02023c44d889900b600cc08080cf0a92230c396864d01c217ac46b865d17b6010451e8aa5155e2384203841102e201c412081290dda411c02e81550279040639680050d02038444c808f0e221acc46f824100e205c4196810103ce31f2080c88f0bfe51fc61b8d69293a2e82067c72d1136001400686810066038444c85eb011e235c32e8711019e090403881710822238455289bd008217fca3f884f041635a2020ca2500822f6a067c72d1136001400686810066038444c85eb011e235c32e868b0c020a1c5ed8171082223845528a250083033c8408ba6801b00cc07088990bd6001402d88fd011e235c32e889b04a2003412081010d6601047258e6519f253940a281bb266a0a1c0bc832d02e1010600682410d6600cc08088d7000a016c04788fd1132226c12880e10bd619743db872d161610645ad85490dda010451e8aa5155e411c4708155080e104402e8171027b0ffc201846d1a3616043bf405d91ae197402d877d15861e0c41481fb11f2111c8104041820224ac067849a801b235c002805b011e23f444c889b04a200cc07085eb0cba017403887b702e21cb44648b0b083200342088387145e04f43be8841158600742f5819703ba1c048d487310d3a010209ec54926d21044277824500821b7c7ef89b1186e313c5df81039c722e82020c6a90d42055435588e1154a2a7c4de89ad1cd22cea019c89901c2001402d88fd011e235c339889b0066017405a86fd027a094432187b70a2a0b3c46440338e5a09043598601000a023c44d867301c222642f5805b11fa235c32e8033027a040c12887b711922c2c20c83870a92096c0e08bb70656258c5288a211372053c1488040838318040e0425b91ae001402d808f11fa226444d82510d661804070889103ce30f45e293c5174e011406990f90c2a3b4c832817103a228ac2038d9312fe005409780e90ec9079e5d58bc915b631020ddc601037607069e28ba70a3e034c4b18a211da506ee3008bb7065627bc8398bbc82070f542ae40338482226c3398e4b03760f5474e88c902062eb46218c7f0f0e00ca0ddce4b0482180444d865d00b633e41288145266a22b40bc832b03760cb4143817083772edc28f41798c0206ec4b180d314a2288476993c51c36053a094c1010dda2d9c5178d4319b64482070c89911360384002805b120223f404788d70cba0944094805d19f2090430081790d021cb40a28c2118522eec61591690e72082c4568c231a4e29444b1832b0c364eea0a2c68100ba014c1eb910903ca05440f381cb0382051488141798e5a001402d808f01c2235c47e8251025201741208601266a22b435989010cba1c440bc8c3d278a2e9c5e280d3008a0e8c76990f9144228ac0b8812712fe029c0978bdb1ad203a432386450eca02ac38184cf220a00520bcc05d0482180439c825b173e30845de83a3041605e46c38e1c82f301740bc425b8e720174120860109ae096c5ce8b9504163eec528896302f30cb40bc425b89ae1ce402e82410c02034c56d866913fe2eeca48817982e20cac0bc8bb684a32f9c0818bad188631fc15083e301a619a410583a311263d0c509412982520384047800500b620ec3db90550efa1cb446484ef165e19343408673048a34747c58071048204043598bdb115e1bb470991630162034c26b8ba6848b05dc817412981c2016c47e808f11ae09141eb83bf02522f9c5d68c4318fe300471c82a0825309141df80e1011e001441d87b720aa02243be85810252489468e412990761edc1df90550b021fac58381e3101201c48f68129118e4012122c0e1000a016c480808f26722f5c6108c2917761edc82a820b0f4a08ac12283c5243e2e744498d8a848b1edc41d877d011241541ed8681165e01e40f085810fd634742cf84c523da40146a040e181c2226c02d8901011e235c32e805d04821804359824507860f641ea932917e22f5c6108c2904a22ccc61542459136001402d8901011e235c1228e9d0fa230846148c2b119245a43399292848b017412086b30c02226c002805b11fa023c46b865d17ce4ce40818bad18861f5463f944d01a645a433484d70f1a27fca8187391b7e4ef4702817106561fcc339937103fe2a0c1c482450e321c0c08887cb0c8509465ce86691841089603b8dae83fb1fac8f3887a83cf054c398873506de068c4a041d583b6041c0a841c18d022c2c0f283d702a207040ea915f039612b44398acc83ab0f5c0f287c31f55070634081e507ae054488480950bda3eac56687370b9a174412881a3098e37bc1b34185802a17b438191c2828b0794085831d295e12b467181a104b60bec0fe801b028504f63818416819f295451289bd030a053c105804101a60e8c313801106a641b4067841d0c7901061058185173e01043d28f530c4e349c8b087fd0ff61cf405c4129907609b2047c899000a19f402d81c102e207541f287cf11921cb40068a2f028a04f41e1808f02522404171412985660172047c00503aa05140478129048105163e785f507ca47248ee8225009e1c0c38281451ec907560e08171000a235c32e805b1136075404782410c02079c8e4920f117a0cb420888fd054251343ea8103175a31fc39c903483ab)) (q (ReplayFast.packedGroup 6 0x56c4b3939682e305c460d405b80b632820cad2230fde1fac89185cf03290a4e1d090de850f0cc42804277849a3b2c5ea8dec8483333c77840918482319c0488c5d120a31aa136c3b306f906e692a8cca836b06d40dc9040812309046338091184a241c63541e7897245642c640a18cde347a048c24118ce02440508c6482070ef43d540918122040c14981c190c6219440d8afb15ee1b4c0f184ab0e660c0c0e685d50029040e149824118ce09dc5ee81c118722cfc5e083a50bea079c4758d4b080e10b45d18c0f065a19ac7f38dad151e07bc08141e78482319c13b8bdd038230e459f8bc1074a17d404886ab199610f4191887f0f0e1f143dc8c5f18c2079c460866b0ca62e8c62581e522160a8425541e78e7209dc5ee820b0482319c1d280911052038c5478a951116298c6e18d5b1746257c5fb41c184ee2f741208c670382317c3d081e718d20b84630873905f209b45e0820b1a4e345c704426d8382079c63482f918be0b84630824118ce09dc5ee828711d6101c2168c0f04da0cb47008ba308ce2a3c6d68a4f069909b60e081e718d2317c1708c61050e23ac216809106060bec13682e3061f073423f428784ee2f741208c670d560a1c5d184d7132d09b604881dd04d90bee0488bd5107a318a17cc27717ba0904633838f074a0e9c5fb8bc117461b540f2828717aa474417142e185c20242171cead09150b8641d8c6280fb0c9403e42a186061d720e0c24118ce22740e0429d8bea1f1443a409181220a4e0f38c688123040c04882a118ca0b4c1708293053a1c9443884aa85270b84150829318c90b861508c650482319c13b8bdd080e10b457b8c0f0da217cc40d887510f61e1c19284a117821cdc1d2820b0c9a462c46042d385a62bdc36885f310361ccc250887a85a704ac14e8afb10e23a5a14ec5f3163e122c439946c8257485c475855315f502864818c6a80c70aac1528063002a15bc80e80a08253169442e40cb95ee337425381e3019502461208c6704ee2f7409481e7071e0e941d38c6917ee2f045d18bd518d604ac04842878da6332c368843d1d4904ae19285ed10f604ac04741298482319c6358287053a04a41508c65237a21ea150c2a118d50ace475873303c62baa094cc6b088e090463382b317aa2fdc0948af70be60242094c2a118ca09dc5ee832b0482319c2fa8c39237a199c58f88eb0f0e1aac4608a8f151a294c6a18ccf05a631846808bc1011e04a2169c24118ce199c3d787bb18be2f041058f72859f11ac77142b38482319c2f68090853b31ac14e824118ce0acc4398871163e0a1a14ec29d18d60ace63282a18482240c633429d98d6124c1208c6711f631a4149d217237a23aa143c8fb18d107060e08c6884ef090463381c10f9909d638988c084df0c941e384a684db133c631425b8ff61092128c5ef1a95087635585ac83cf090463381c191f631aa05ac4a109460d6a037c06f03823e1405a41c18ad61ecc7e5850f0f060c047ec91ef0c9502d63458bb317da301c62d889d194607ec05a81e7138d02d66038bb318b603cc02d8ca119ae4e8c5f6829d016a07020fdca2f03cf350c6d6908111be33d20e0cc071766016c65080f30cd64e8c53585bb0372244430e406f913a1ecc5f6910100b632845d9866b19ae301c19580d318d6070465181e71b06244c890884b20ca30d45108a2b183e101c982812712fe17d4037850f1d7626940cb878309be11b474390d505f901be5f68bb301a6016c650866b19ae4e8c6038c5b053a37d4079806f0dd602d423284a513cd079e02d93408383271c6a19121091906ee41d887882f30aac00a414f9e8a3cd20a2c239089a0daa09ec5ed0be6531493b866d037e078c4f585c882532e8c52785f51872199c2f991bd09161aac09e8129151d04f61d388c10f42040a094cc391a86288c081c89d18bd038633880e08047008c0138274820307941db842708d212a2070c50f0f7237c489781110c8d031e59f8e010d0d02d619582ea80e30f4c7634033876617cc2f68bd5130100369d48829112e4d74649800d02061aac0388033025204040f280b5011e2c7c6658f6b019e2f243c382b506460e1c1e483bd188212ac0708be517fa3824223832b018d04a644b8c9315ee1b4402e4103825223ac0818af68253321c9d4889719262bec21f8101011e227c5e48be5074a0382081d3a9112e324c4828c7103ca02d48264101912e017464940e1a752225c649882903ca02d40678c411c122a3c5468a53199e0384826848b0fe6205463e8e4b1b9903860f293a90da2332c7b58af706460f241de84ab17ca2ffc223832b1a01033e2fa9217210d031e57a8a8f151a333c0678c610cce031c7d640cf9a022ffa063cd43111e188431184b709a602e43a08c86816b4ea441480b519961c9c91040b58cea19fc32693a903ca225c6498829016a206c2f98b1f130621ec399878717ca0c9436f8bc9074a3fc446040b58cfe310432693a9112e324c57b848b0fe6205463e8e4b12ca227c5f2808f17920e941058df71181023e19294b080e34ea444b8c9315f61b4c02ec90518e100ce0638da715a100369d4882925d616d49af80c7085a003456888e31b4d00364758d0d02da2bea002c05b1202038461680e1113217ac002805b11fa023c019800d016a226c74e8be7043a193c2fd94de8083) (ReplayFast.packedGroup 6 0x11a41fe92652602129c74381f88a231b3403c44018c9a3cb420041e9913e10b46e490f507fe1b3c3668aab02e61a6c03c8ab7226a0c8c00a80e5094e12ac28881e90276192a37ec32509122142008c0d3073e3d6c70e801107f61d3c29b86248cc311442dd86611f26105a2bec6d90afa005237dc3a307b105ee0e3817a8a930f6c2a4847d22ea1152320c15b08f7056435c43f789f613448b1423b947228ec82383390b1507861e984af034205320eac25304e106de03f8014800f2f5c2ae86311df20e9c5ce86fb0aba18c477c8bd7074e2e748ae8387000e308433f81d50905001e2ae8bd7074e2e748ae86310c8230ac77c86fd0bfe196c3ca80e3186a001c6de86ff1465001e2ae863119562f5c23e83a70c8230ac8ae8ef9173a1bf42418c350bfe196c3ca88530e22038c1c385e70dfe28cc6e2893b21a21b7c0db88ef01d2001c16e81e103b61ccc2ec823b113a30a211dd0cf126647820f0c5e7002a17b439981e115f623ac352837f07ee11ea003c1e70bee280c0038d2904761dc237fc483186a341c531889d18521ce48678d2711de23b419f8e148dfb13bc4ef828f218a308a37dc14f18451ba63ae8e8c871329248934065911e0e2202fc05f00c912f644884bc86d3038c1b443cd86560f32004c78f00111b9e448874a851313e414446598c023b4a2e1c83d0b85195632a8658850b38bc14246db80e62032345c68b0e1d1b5e34586da8d4f1a2c36b417d8d1605f22bfc68b0afd160e345858282f71a2c0bd40918d4e0242350c6a101211a9635280908dbb500c04840e581ca0242367c6cf01211a7634e809082cf059c048469b8d3602420b6c16d012105ce0b980908d9b1b3404846d98e120242365c70101211b2637f80908d8f1bf404846178d9602422f3c6c90121164e36380908af715ec048457d8e0e02422b6c56d012115d62be80908a4b15d40484515803a1454561438991220e22032c59300c90da63c68368879b038c30b41318a4a04c2011c0230bcd058645a8aa8801300240b04215879a085230cc61920c9026e1cc809a8513196c14446d587e237d2341c49b0dd1066e300819a879f22cc1e7418d831a106209cc7b9027119663028d128c7b221444541a580ea340a0a2c1a5209d02861d780a0817322d40a24025804a02e20abc7ad02ad155e1d086dc87530ea42ab400180021a0a2b4c8ad0ad1009e0138658826b1f0409a4029805218f2237c46f23fd040e5ea81028c131f0430446d19162461a362c3b31385121e81e84868d8321045af46bd8b362a6a35bc3c722750d663d983588d531ab472845058f6a141203fc67100fd018e156806284e709cc20b46a3a21a016a34bd08b08391a2657d88248d0f42c421446859cfa05c2340c779083119f677584188aa315441ea467ba70a016a33bd34d064119cea07805a8cd3497420c453b9dca016a260c4c10a7506fe0df916e8cbb394c22a46418c623be4320915c8c9f35cc8ba46419c8230b231fc6a30121174e354809083ab15743e98d91009a07542fa8ebf002a174c2e888751e4e2314397880515fd053e746875d0492053a1e0c64b0b8a2b8428d414f82160f041c04143828633b2002c005029d031e00280c68c6700143b34631800a32b2316c0050e291876002880e8c3700143914351800a0d4202ac00500a90a0600282808c2b001494d4215800a08522fdc0051ab1007e002801e8b9f00143d345cb800a416a2e4c005115116ee0028f968b6b0014740459f800a3d7a2b5c00522951576002934a8aab0014764454b800a4e8a2a4c005195d14a600293408a3b00149ae44a5800a4d4224dc00526b5125e00293948927001466143f1800a0fc2247c00526a51236002930289070014915427f800a09fa23ec0051ff511960028db887bf00141ef4455800a2f32228c00518e911360028afc8853001461843dd800a0f7220fc005180510760028c98883700144514419800a327a20bc005188910160028c568803001465243f9800a1a1a1f2c0050d110f6e0028be887b300145d743d7800a322a1eac00519010f4600287de878b00143ee43c3800a32a21dfc005260902de77d8607016e3e9c4b48a350d250916122877c876f001406e88a2873b158c3f4438b8e72479419590f687131cec39e862c86f31f4c69e436f8fa6013433f90ec86d31ce430388d90cb613e41b442758cb613e413a436994760f42036c005151a333c54792d123963bfc03642c78ec222843f04017a5d6005c91b42858fd6018c3f441259072049453a4017948a005c0b9828501ca0ab416387f1104238bc3f2857b059e506423e42c7800a29141b78016850b291400b8173050a001498293412786133c13c4285800a291400b816d0d360a145839340802f2914163837906d215f400b4379800a0b1c2be946b0d4d0b1e0028a45058e100c152946b1a190b1e0028a45058e48ac00292690aea4c1469186c70ebd0b1e0028a45058e15ec3f38405059e48aa163c6a9000a29141bc82c728d61d7a1bcc2a508060b643f74017a95a1754152837705b210048668303002d0dbe0b984cf26810d264688696868319ac310862301a218f2190c00519250c4e19990971b9509860028c5720a6373a11ec261047900ae56088ea800b225c002802a85f716046b8840085f3181ca59863285c33a9c03c42a1865a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113408e860f0962275c4b383eb010220dc3b643eb8c1a18ac08e83eb03524cac00a43eb87d6136c1b9897301f912c61ed81710026297c2b489c7089a125c824815b052e1db43f688370afe136c258897307d603f41b9460f8c1e057449f425d8cea38041188325099e20f4809870508da0bfc32491c325761c6c12e88670519006e33a8e0103ca06ec19287c7048635bc49084cf20261d7417f864903c2006c28d47d78fb618c409486330f3b00641df47218aea1fa20ddc3250f761c847a58b831e2e06ea390c7bb064a380486589211ae6404c382910e8d3b1ef47004495892a4ebc23f88eb181a4c4a2f2c62d0c6204a402180a3071904a63ed805b0fb604a420c88fd083913a61529275059d0d7e93a8320855f49d41bb41298c6218b41c680430252124c0bdc31f2676352c2f78af682531f6c021838d0c5a18c429487d70d3a114418f8af7085a04a4319889d0d7a13a2094c54b0cf61f6c318862d071a010c18f842d02e2234c3f085e50cea101437681e526762bdc180845b080e0f6c19583870c6622742da817b0e66166409487ef10520a5c55888f882f719d4326860103ca0c7c99d8af7085a10f421f872102f616b42e685730d16024c0e681cb095a1e7415780c324860314414862506be23e23cecdef26321e722f2c38d008618c40f2862d063e4cec57b842d087a10fc1c3873121c616642f28633281a48c400a8def039605323f0c6310c5a0e34021831f085a10f457b933b0fb60c84154c5310a4a48c404886a1038e0aa234ec67b0fb6242420e4377854a0ddc167869d25f51f5e3ed854b0cf614a41808043071a18c43eb8af7087a10b40b8845b09264cec0b888d3083a0f5c41584170fc216642f2941d06411f860f2873321c61b7c33a88f91abe10123ebc52900860e343168631063e124a3eac82d0eda1cfc280476d905a1db43b5823909ed1f4633a82d88f8715ec36d87c28f9b437471787e90af615d429282cf002a1ed6934827c8f2720cc4134531908a1f32186c30d0fd10c7ea5888eb063e332a1c7c7e904f20c36292807885b31d7418640a381460ba216bc12921c504662f388ea819724145ef404386020e3c02140bda4262fb2021c6310c5a0e3406584a5077e0e3406580430f25011e359871480870e341c386310c5a02f42a880cb06020f6c19587d1064a0b5c2528e01295e0b643da8675080a193481e81e50832105c00b909f0856011c0b88013140a28bc3ea87330bb221b408c8b2b00860f5c29884ef0ef91f5636f87211ea221f43dd83d68f6b0c94a57903d05b238040f282d7082e129400b87f3209a1cc439b807924d207342f6886d03c211fc4f5854b051a493c08d87b50d8e0f5c30087390f1a41c23e8c3870c5a0e3405e80cb0c620c9416b85b48f272c1c19044a5864a1e4a16bc04d0fa6046416b8294871b0c0466b838d07b50c1e38187d68503079433a83070b49032e25286310c5a032c140849285530aa400a42818cea0a02154c2a9022d0c1e40987d08503079429482d90fa1032e2a5867b017a12942e787db082e0c041ed832b083a15443f9862d0c620e1c20285290faa124c16c81e50fa2332c32682810b6a41c4190873b0e7a204403480cb095e111c18387e1145e29dc55687df106623e442f86df0bb20aca3f0ca531a863fa47b347dfa1a21f747b0914d0dbe40a435047dd81f203dc02a44a58c5a01343ed80bd0c620e1c249867f0b4a129409ac1e515d601a403888e31b320c643ae81348b4b07942d2881e8fab234c468832102e22bac03481df0d9e1f523edc38f0601169616c88230b4a438a3eac16d231a069c06c857501211f4666590e3034a169403c438f871e1bca3e5ce93102d02f63e580bd0a511f3e2d285f885b30c7c16c94b08f9b15ec3f447cb900618ca3e1c7650aaf15ec36486a08603107c1808c07083e335c1c385570c6218b419294af0f6f24145fc47b38a4a1a822abc41f17a6335c31887a718021edc5fc855703ca19ec3d987bd95ee10fc2168afb267617cc9d7931324da0b8a3dbc41f120a301a3dac093012e2b9a3d9c8fb18091e9e20f8903180d0c0678489030cf504d60a8900b0e6102f640586328147028c3e98325060202f442081348f27206c57d8af700e11e460b68090874b0cf41d2865c8f130b3c1ff47838a022872091c6b502b2048c31044998bce1a821efc6ab21de179a1c2d441285e0dfa193c0e50d490c6e7468d81252a1cc2168c5f510f621d416887d3064d04ee2fa93130636126443d830102750c6e2fa931306360bcc09dc5f5113e0e141be83df0276343a0e1c1c307091e063768f508ef3221c2ef407780ee01cc36b47758f4a3f4a3b3c7af0f251d962c9861700f11d7e74683bb0f8e2cfc03e805113b601e23a5cb3f00a25254428472d83ba35ca395c7c708a91c764758ccb0e3e1c7490b83230baa2f5425547258bda154a391c1730d961a9238ac5ed0d921cca389c42d11d6332c1918b1f10fe3b0c286872b0e1f364c00a470b82de073a384c5f5146114e63e3832503ba25ec29c4707888e3802380c64d2362172237fd2770be6470a36cc64b0db2190a1c6c38d07b11b6633a80e907b20e341b644c5898a3f5228acf690d49141628a8d7f0db21e4a007c7b50936152c282824d0f26044c007469b8afa1a92288c6cf0a21048e0918a2083f3) (ReplayFast.packedGroup 6 0x115210ac3210173152c30a80b90726227c00d828f03a622742208c35180e323c5f68c850c020cac39c844f183e23545408a3b17a22a3c10a444f990a1ce444f8bed06561e2c582880510a6235c8b5875d089e03a42588a8f151a294c6d68ccf24b23d6c6ec84471d52332c7d888eb1892499c6e685850be112c6460807b0cd631241c58bb2889f36cc3228c49213219d41f38bb28883185405c828f03a623441c9889f003620142a5890718522fc46158bd70c021ce43c5832b12d628ec61089c7151e17d4460866b173a0e2c7c18d0117761f4c37c928319961d747d8438b8ce220148b5807f05b10a3e30a8393113e006c40280b90a9620ec0fe90d50fd622740c882c50f0e1eec2c0878509de0a3c6428bd1186a2fb46248b171a2a01ea147c191003615444838c2917ae30845dd84d70cce01ec1058a8f152a18f45298dad20d6274c8b991611ea63d248f085910049085630a8c8500f63584624864d0cd617d43e98bb3051e013428382150ac213ac6a3838a83a7179c36384ff0d4a3ec405581d280f7199c03d438b88821efa165d06717c1074e31c864b0cea418a05cc89d0c2a12c444f801b10a6235c05c8f832396074c5828c35190a3e1462d8c07183e2fb420486a30ca638ac4608a8f14a636b430c8f5b05262c5c5e8801f191e1ce42de93250be1074e258889f0172472c7c1801b0a96241c786855115b230a4611868717e22f5c0e993550f39074e30a880510761fac14b82cb03a623043c387a110ea17d413941d38bfe2a3c5468d431b5a275451d8ccf024e074c7ae83ed0dde103403242cb900a20ec3f585e70a621c8447582c505961ee47c58e5c81731854258889f0036152c0fe87d50de60e2c5828c35190a3e1462d8c07191e1a8c39c8653065635845478a95151a294c6a18dad14c6333c093925903a63d6c6ae844f01721ae21c5c90711a230a43438bf1185618041c54515900a179c475851503211f5640285e707d253623decbf30f022fd20fec83b100a437413c8ccb11d6499c2f980890f7607f23cec9071e1a30a4611868717e230ac19985ff113e1e2c51d801b17011dce32683f103b61cd439b88e71b691c6e2f387228db3370c5d9447d88520e7c23e83d9029e11521d6c3ad029e3be22dcc8d10de216e434846398d8e190a113c6390db2089a371cda30cca1b66423875c8ccb143c3c242278c72089c6d146398a1e3f3c31c460f8ce21e1c1e1850f22590396307881301c909c63e0824d04e113d620285ff07e213d20cdc4050dda2344557892b137a28941f883d9229a066c069909301da45c401444b989ca12e4212866509b246ea2cac5950b2e37f233dc6c9002918e63ae8ff68c6f1cec0124633804a0d3a219c6df14f903962f384ff0c1e1b1c352828b0aea10cc1528173002a03941fe830327d918c65298d4314760d0c69345fd804a13847c043278bce0c9c2fe86cb0d9249541868015086a05b475e43cb8e72433c27c83ca8c5b18041f3460f99961b1c27f86a50a4a05b403c45fd908e21142fe860d8d960052193c5e70bfa495419345fd908e21142f2c01502e61a922a8c8d32369126630084d91ff90c36575830c864f179c24c85250aea499c03c832702da463227fc6c7093113d671483d889630e4c190408589b6021453987d4850f0cbc14343f58fee379a1f4c5250122010e0218173099d0eb600383ad07d10e861d0800687df23548da4393872630b21f5c4f50dd63a821c6c78b19090a7e2678cdf248615e414f801486c31b843718c5a86bf05f40d3430191f623045f583a717610bb65d58cdb074e18944cd88c085ab113426d805507de27f47f987730f3213fa156c41f0a9605c41a891fa851b143c33888430f7217d49ac85fd1dbe157c0a1804e851715ec350419d8bda33cc69182ad033a10ac2e690830e65007600e8cf31a4601d42bf41e78b261d9493b83231012051c25741bb85160a343e980508253109c29890dd059e00540b983fe808705b43908cf301c9006e319801b0fb618c43ce8128803706ec00d8e670fb61014094830107b60cac021838d0c5a18c41c381e5167e08c470084170f7a005c0f386ab0eca185c16a82cb0ca217fc176949106421fbc577939b08ca40041ea42ed899240042da41e78fb618c409483870c5a0e3411881e5037638043de841907b60d7c93481710026297c5178a0500862cfc20b87110cf6006c733840510a60474180825f07d60a6c865824307ae1e1c2a884f9149a1ce417683610ad219440f386f70c6d0fae3ed863102520e1c316838d046207940dd8e010f7a10641ed835f24d205c40098aad275e005c223867b0036399c414830311f2005436f81c50d490d7e2c992bb0e2a0b3a0ddc7db0c6204a40dd8419003218ca0ddc7db037605c41f581290fb6010c1c6862d0c620e1c1188e0107ea0d7c16743eb91ae0efa0ddc7db00361014318862d00860c041ed81291cce233433d86ed0c0e004c5178a5f155a116c47f88f908a220a46a9829b2196090c20b83d70f0e154427c87390ede0d8431c401b8bca18b43188129064a0c043ed83db0656010c1c683870cf6152c3198019002e10640dd83d70fae08c47008407088e006c2a8825d10f617cc2f6926902e2004c4e383eb0e421b1c28d86d887d7105c3c6873907b605c40098a5f0ad2271c223862b0656)) (q (ReplayFast.packedGroup 6 0x1cec37782ef11d601941f987f3041a1b9c3ac431b800a31fc1938c190092187418282bf8d96066c352848b02ce2baa024caf90a42038c24088c1151e2a545468dad150e36246678f1b1c1e03a407b8bad0a6613544a489b3179601241058f492011017e44f801b000a1c4407188d70b9e23045478a9514a6350c4e982bf160a32746038c5b1f0a32145f6909918920cac6fe86252126063c066805f0b1e162451d87510fe61fe447584e1085a0fba15fc273113e240c15f42ef81ee4532168c89106563d3c3a842bf8036173c4608a8d024e333c1328a9513a62a3c6d68d4314a6038c57c8c7f18024c6c62a8be718860cac26b90d11bfa1894849818f019a017c14988d10dda1bbc4b5853309ca118417788f885272be438888d7064e138460c820d081a0d2a147cc9d1802306462a8bad08b629c213dce171b9d09ce86b8c9084ab166c2bf409d9a8602747d086e480d71fdc26c806b0931087e6da870c800b00142ae41fd9a863e846a186010c42134483586e5013904962df812483eb201402181f50d9a0fa20fad11f24ce0ffc2018475054a005403c857b0d9e1e420edc19b0d4a1b3c03c41bf8cc62fe20dec6cf0d9a51e204ec6011a8602720d9c6050c062a545318a8f14a60fec01789f90a6e349c004409d9472188c04e904683371b343d94195a4aa0c34367843502da1a9475e857c8277083401240b98f0e087c30e4007819a017a002c615000a001c214805b03b6201444e889f07aa0f6c0fe851d07ae1ce405c81710aa20cb4204813b032a1804540889508aa08fc0a7902b07b106562f3831b09fe1b1c475867101562dec352413b913e0f6c0b88409065a112c2a883d70e722014202859f0bfe275c5578a8715020fb45178455052e11041b6851481731854003805b03b607f428e889d100a00148b5819511d6499c2f980b9080a066c3288773057e105a05cc8eb24ce17cc09d875d1d1a02e43999295037e10c40de917f06fe09ec43f41958c2a076c402819483371014402916b0faa07f41eb889f07b622741ea842910a6235c475840724ce16142f981b305a220a426781a9033619fc0fa419b8c02234439c83d923aa0f64069839f080a1bb430088d1089a0cc4197819b11f2114c2a08dbd1c2628bc35a8d431b5a18bc1a941b38dda180446883d50e72113420b85b5014e28b43c68a2f0d6a294c0d98755041a17c20fec89f07b62274214883b03fa15240b8844b065a0a3a0edc007064106ce5298d4314760d0c3ab4007800a18540718393100a227c44e8007190a30d45f681b30c9a194c33582a103b6316c5d98c8f183e0c6c0a7860111aa2a045e841b38726001c30a889d190a1a8c44f8bed0ce630d45828805000a214c46b88c1151e350c6d681b3183e04342048f5d162e46641498bd10d1e053c6478c5b04aa16542f841b38c2a0e4c44f80070ce6227464286a311822a3c51c8dad1a86294c5f68c35160a201442988d707c207f43ea8c8f0c02126410a873904aa17c415a829322e20834665888d1a4e1d544758c490992134430f92670bea0a1c2d689850ac606ca12ac7391b5a294c3a987510b7a05ac2ed83310d5643ec1a640078c2a0e4c44e889f100a038c00282550c9a199c335827303b6241c6148c2b18122f5c0038687173a1ce43c5832d029e2eec105831b0c020e24712431b8bce1b1c18d88ea83b718541c9880503b6065666588e7054a06520edc80522d619340ed42bf899e0b42139c61507260014720822f0f7209ca12ac615000a0e4c44e889f01c6095415f8551120e2b646148c2b18122f5c003878b0e7235841968a8f1e8e294c6a18dad24022a1c106820b1eba18042ff853707f62eec2f38c23264a053c3638fb1258d0c4e835849902b90afe44e889f100a038c42988d70faa45ac4688601120e2b646148c2b17ae001c3c587391ac22a3c54a8a531a8636b48358a3b1b12126410a815d066223ac2de840724ce17c415f82c30be6349c3aa83531842134406982d109ce2e74011883d071619fc1bc8bba84ab18540028393113a227c42988d703fa39041178ef90f0e1ee40c888c1151e2a545298d431b5a274c4838ad918522f5c5dd8c211eba082c7a482551ece3dcc836805f0be1076e4759267086a17cc83a87370e5e076c3ae84cf05a2020a150c6530cce316c0708c48844b230493f8a8f0d5636b481288ea827719c46c085f500fe005423982250e6e04ec57d88e51cf5089666588e70b81085630086b5259505763558ccb07be188415a84d1004903f63f98afb0ea61d440c0854c81730f1411240118e36179c57d88e502da3af433d86a4800b18542a580b900b615ac10a889d083e227c1ed832b0036201421483d5051e0f5c39c801102e21544204800508aa113c300934712ce225422483130a8a0a844f989d7155e08fc11c849707da1104703815d01fa3ecc6978974889f05c420f889f07b60cac40281d30b3e275c1f68515052e0db636586ae80230f5439c889f07b60cac402844d0faa45ac468860112ce225451d8963155e08fc4e78a2f14a22884680836d08aa03a422084050eba36cc32284170b6a193433a878d20e61d5424c83d905860042220c8d10dda1e0447c8417105217d43e98874851f0f5444f83db100a10a441d81fd0fd605c42a88297058a10241f687870f721eec4eb85b5256a) (ReplayFast.packedGroup 6 0x227c00381750c02023477a8277044e127a046c00704e605d400281b507de023466588e309d23aa20dac05f000e09cc0ba889f17da052c00d88c1151e350c10a8c85093236b45298c070656180464e8b0501c641ac51d815d011a057c84c86e704261f047d081fd17a1057e0da8624811b017c003827302ea001444f8bed0296006c4608a8f1a8608546428499152a36246d68a53180e0cac64e8b0511ae0f84216832f11d61fcc0468bd1041641b48d1834b1ece1a32046c1750c02001444f8bed060a0a0484c8ff91765017e739808d000e09cc189890300bd02e6002842d08d2030487a88eb07760b9c0af405f800a3bd40a5889f17ce32245d680b90e72034c4608a8f1a860f7c02f86010c7a0afc052820b002a11bc5e5405f800a227c5f38ef5175a034c0a580b911822a3c6a183df01ca038c543805f183201fc23490f502f30cbc0bc431381ca052c44f80e30036230454782710c02240c6008be719120a3e1958efe84e300142f384ff0d8e029435285250aea40a4127d0631591039646880e50aa10236739800704e605d4002889f011a3bd413b82270c02240c1f18be6811b052c481808c83d71f0410941b58b1e03342c4414b8c1e173a046c1750c023004002889f17ce0cac468801b01c623045478a8d1a864804667849902ba023425f836b01d208ac3718c4309ae189406280d3175a079433a8dab029502366008005088e116c60c842d07fa0cbc1ff88eb1d060aac575875d03d602320bac0050bce13fc36380a50a4a3fdc2fc8af70565012667d83a700922eca05cc3a7074a2eb4024c1e523c61ba2010c0050902235c066906d069a0b042114007800a038c00383c304e6227c0108c9d18b63e146428c8f17da1ce405c8049021a03e467d83a708de2ecc72c8015014a0fbc51d8963140a297c52883cb189205ec2f488e31a9503e639c800501c623045478a531b5a28ec1f785e7057e029400a846f17a2082c70d83430ea902e639c8bed160a038c603801b065647945478a95151a294c6a18dad1476298c6678127105e42f40ba8d5d097203e40da84be804309cc0038903000a0084024889f01c631fc98d8c5517ce322439c8c19150e28bc5478d61074a0e9c2378bad1cb200540528dbd229a4b9407484d4814b179c2ab4049800a10b42348a17018243d474183bd07760aac12c84ec8043227c48183c3003623045478a53000636b46a18a8d0e22038c00288d718fe300498d8c5517ce3224195873912c649644688551217a10b408c87f30ea205ac26c84e0800f001444f8049000e327462d8f8517da325c05c8021070e33ec1d3824d04e237b45d9847117aa079479881f10ba217148118733161e332a010cc1f000a32143cd8bed01c623045478a9714a6350c6d680a51eba12640108bd1041641b40fe40b9800a11a47548ccb017107f66d68bed160a038c60f810d07de3d241278a3a8173001450b80c103fa0ef48bc402194a62fb46428b0507760084138891f183e04341f7909901d20a3c51d40a5800a1e6c5f68b050e22235c2f38327057e307c08680b91eba2f441058fff1e9241b427083fb24fe16241a18752800f012444f8005000e02947318903070e038c63f8c5517ce1bb41d283a7049a09c46f68bad188611c45ea81e509ae07c42e885c509de0a4e39986ab22c502960038049113e398c739890301490a3e4ac85890b1d0296468860101c6001462a8be7014a2a3c1478d430625029603d80a50c12310a147caf9000a038c5478a8d1a8636b40938499042a4534074891f1796082c83681fd18322a1c7a4824f8b120fea0fec005123e10b42348ea911d64f6c194815f9d2e2baa003c049113e001c73185e7000a0afc05c83a50de5001e7398049113e240c00340b98776093448f8ded08de07c45ea88490515001e2f380e3000a2be498d8c5517ce324419382bf18321544798832d017223045478a531a8636b49008a3b1eba1cec0038c430c122f2c1058f49069e41b433c8029004a165c7a94007864e30644608a8f1b5a3d7454a89d31a86294c19684d724fe424c31280070525017e07185cf1886230426b8631151d012644f80e3000a120446b801b00921aac2f38ccb0c020ad402f8b05193a301c62d8c8517da1e6c19588c11fba49fc54780d5019a1364014861908ee41ac4f188d50845017e02485e719961b4c002933b0d56227c02f87a71801017e15a8e6315d639cc00d890311a2038c0028c5517ce37741278bad063e18740528fdd24fe2a3c06a92010051012644f801b000a017c024828f06362c146038c5b1f0a32145f686a311822a3c529835302be22241f7842d065e23ac18287f3157e2f420afc8c1151a049c3778a8f1a86085424c8ccf147236b4529832b01c628ec900873b00ca08343fc834b069e41b43ac840d0c3e14040fe898514221bac0af43538d46230454a8d89151e36b46a18a53160a148438888d7064e307c7ae82bf060a2f441058fff1e92468c270843b0cf208b44a58f86857f0afc00243438fe61d3c6ff88ea8637240c024428fa1ae012602f889f0036001464e8c7f18024c6c62a8be70656324418d80490c3a0c14197828f09aa072c9ba432f800a10b423688eb07fe059457540498dda2344002832b15f2148407188c100922a3c546819114a6350c6d68a3b199e049c21682150932))) (q (q (ReplayFast.packedGroup 6 0x31c466d86bb21a5039601580b1029e0c8407282b1042500ae05883e5029e01fc01582bb0afa191432181db022602ac26790ae85772014002883f281a3f045b5402b829e01fc0028019100a02c419280e5077600ac2168213819618044688dd50b760d4c1a18905182230ec68889fe81cb37542dd801b11822a3c6a188d10c02039451d851f05ae2f7c3548bd881cb4c441a98739068502c603f80b1000a079425283d30cea3dac826848a816301fc002803b029e172407280b11c96016c5f68c85189242645d98c8f1baa0c5c1f383a701a635842f38605151e07ae5298dad01fa3ad447540b181ca01fc002803b029e0c9405883bb05760a3c0f585e709fe1a94055864b08de084c8e08725002907ae0a7807f01ca001401d85c903d5084e002842d03f107ae002803b0642375463e83210c02001401d81d397ca07ac62041b98c0223446ea8e4b0b9228ec5478213118102c60a7807f000a00ec07283211baa392c2e481d3003623444608a8f14a6350c30080b114761fcc28f82d1037102c66a180050c0228ec28f91cb1b921aac1ef862109ae02c2072c07f000a00ec0a7832500320bb40e980e5062f2fb46249099176618b464742ed800a201419283bb08de0a3c2678d9500290a3e0ee84710959039607280050032375440285c900362304547823d051e133c43d87e90be617b42bf80ab091651743938646851f172400280190036230454780e5012a05e48e58601147508f66d68d430036223c4489311051e034c1a683df21f50166069832b12d222542318d6d1b4a08fc35d86bf0c4a468c106854d00b203ac097414f847a053c03f814b05c7017464b42db920a31b216bc8d100361edc300832b12d602c43a2423d829e001403f87bb0076052c7bc89a50eba005438087d102ce08f463e4281800a10b4123c2cf0955059e00281dd0bce1a94171816715f508f63008be518821e840f5c4d705d9053e03f83210297001441d8805053501fe44f889d000e124c02d83db000a0f541b680e5029601fc0ba82770c02006c20f832b03d616d411e83d90b92053c06986251442289c51589631a0e08fc3a490f0847b00140f581e5050219d418f937115ee10f479882d6829f001c002849306da052c03f81eb082e016c07283d507b609dc20f832b02ea41cc2da801b0c021d8c20e844d09020f642e480d3211a18942a78a21144e333c6838a7b21fe08f40bc81711e36053c075808d0f2508f604b8ecb0a2e08ac12388f51a6d053e106840f0da23c6c11e80eb10be16242ee83fa80ff0014249836d000e016c07283d507b60f5c03f83bb029e11bc06083d9062605c406982db082e27fc30085e7057e029400a42db8ce20b6a03fc00707aa0f5c39c841d0926016c415800506da052c07283db0036107c138832b0c0228ec4b48961112a297c6b68d07047e2aec416882f09de01fc20b85b520e60fd427987f3004a18941a685c9080e0c7a03fc0e5062e01fc36f817905590db60038320856300141dd842d08d2285c1c88e2721ea39fc8a182b086bf18043568462868731b41a18ba686a731bc5d483438d5a370a003c00709250cbe1e481df01be054a18dc3a720750b665ea8384855f0ddc2bd86da85172f543d5421f800a11a487a4213a84a2f920fec0c50d6d01ce002842d00e505ee35586a4828715d42e94073828605ec91181fd0afa36d4465807324aa0c320fec28b0bc9076e32186450156418c2e941b997f62f4c5cc8bf301a63b6a039c005085a01cc0b6879103b615ec10f417b828600145758489065e1e442bd80148287001436786cd15d601e415282ae826b3b2c167408d8a661d42003c89d011a001c002866b0ca62ecc62d8ef5011a001c3298c5b000a19ac5d98667189206245f681e5193a32143cd864d01c6301c026813500fe0b640a1933b1996238c18a932d0955050e002807f05b2024c0f281b917a209443988af709161b1c3f98aeb03da0fbc30089ef0e72323c28782df1e623b7c09b835f028504d60468c96809b00141e9804d02f604d42d2408d913a0234003800503fa3bd410943138c9a0fc42e482db9b0206da15dc00508de1d72139d47b0cb90236046800703fa398c1398903057506e60bc8703222a06e439842bb81ca09c444f80e318fe30046448bcb17ce1ce433386010656310c44a807f139e05e43a6819084e7398c003890304e50a3e5d48ba7172e0a3c5cc4273800a193434b866707a6310c026813502f5084e4818696811b001c0468e6303fa240c3268005060e1a5c33381e505b2310c423850f0cca3b7c2618d7105e61fac03484aa83fb001c48182da83ef05e442285e924aa438a046c0071cc606d4481808c82f300141678ea921ea332c0bc41b5800a193404183f1009a05ec1e9813481f3179c27f86c70c721cbc2cc84c4811b1a5c33382bb188501ae376914d22aa23e202fc1ad0a6a407a003c89d000d00864e4892b0da235346de4007800a001c139889f0296017c6428bed011a323c0108ef500922ecc46080d3151e294c6a18dad07be3ad405c88eb183e04343f98f5d01f218142de402180be32140468c8f0e720014139889f17da327458280070296038c24088d7003609c460388c10c0201ac1958a8f1476294c6a18dad07de23544178215085a11dc4f18021084616f430c87f303ed023602f800504e6) (ReplayFast.packedGroup 6 0x1407e803b0056003403893692396006c60b8bff009a2eaa0b3c05926be010400680fd00e2001401d80e5064a00ac44f85e70036472c1fc81b50f763de410380150d96059a038c071000906d60418e4b1baa230454785ff1475052e002842d05020b3c758801481fb03f402cc00d01ca0014020802b113e20140a5801b00b231ec6288bfd17c6194c0da803b00da375461f88d1118225ac5478071047906d6020814b03d5016600680050082227c00d814b100a03940158059007606d46ea88c1151e2a345298127000601b43de81b903b705e46e485ed107a485a0dcc60111a22a346678a8f0036472c0c88a3b0da20ed411c86ed0a7901b600288050bce0464a4482bf087e133c1864059800a01040a58805113e003407283250056329c03686010372372402c87d312fa3b0c353819f050106e6468801b23961c5c16d406d81ca00ac0dc807300820644469800d000a227c8e580e50056329c00d814b100a0c940ed87d312fa028c57b88eb0d560814547806d1a86116c9a742059ac20b6a0edcca71baa23045478a8d1476049c39c92dd114906e6482913c801b039400280410056053c0ed935f03e2081401d820d047e314460a86ed113e2f94109832d001a06e211fc0e503b601040f8802b000a081401d820d0c02020c6ea823f18fa003444f81d2847f076c0158c5301ca076c02081f1000a081401d820d1baa392c47b8c40842718047258be5065a06e438391f8841b001419283bb051e00ec01585e708de00542f686c90aa9081607281db00b907c61ba800483d7241463741db808200141dd832503b2133c23887b1095907661768805000a0c9443d82e91f8242ba0a7c005077610b42348a0881fb0174072c0050082032e00c832080e3079434e808e80832274020404d88b609ea020c00700b6001c19084930056001c20285ff083a01c41eb882b000a01041dd83d50e720f0c44f80c107b605c42a88a8714be2ab45b7822b1b36111c5ea88f90dda0292020c0070642001c02d84930056001c1ea8071078602c420f83d70e72227c00d804d113e0f6c19584050bfe0f641f880f300fe02940bc81710aa2010203fc8d100fd02c600383d7080a107420b805b0ca217fc27c8739000a20ac48490b719d223dc22887f30dbe179c0cd848a80e3124c00280710c12001c03880b1064200140f28417049a0eec02d802b080a16d43288d9b1cb22f540f880a528ae13bc2e286ed052502c60038071064200ac9b483d9049a001402d889f07b610142da90931b36247c5108bd501d2049c8a680a480e301c4058804d8cfe0132058c0070642173c002807107a6079400383d50b6a02c42f380a5057e005418c84af095a01a499640b1800e105c01584050ca217fc44f83db083e0cac02d841d11a21bb4058896112c641c493e8d0714421fdc3fc84f11a4e18941028024816300ac0038405000a016c37688d1082e19442ff83d303ca227c1ed841f0656006c20e873d0e7602c4216817909520c7c2d78845088e204447189a1155e23e441987df0fba34e2058c02b000e101402d86ed11a2105c32885ff000a0f4c0f2841f089a10740b8845b024602c4a5884a9063e0c649d787cf11c6380c23f40b18e761cf42ff832b000a101c57b8e2b211a16142c480250b1e083452d823f20ed01c6003841f113e006c1ed802b00e20c841ec889f07b6107c195801b00b600ac20283f101a617fc182809502f205c4707845b138e09ec6a186ed07be0afa038c007080a0f649b48071064101fe37682f880e303cc02d85b52126288466781271c1e45341938170805700ac07180050a3a152c13b83208057227c44e802b192e02c4038802b00b901c6190802b805602c40a7807f000a0064072875b1baa01c40658c7917da32146248c8f0d5a1aa4300873927c6350c54788c100360cfc89f950311aa307a065c07f029e02c4015807101ca0014065801880e3039400283d3094a0c9403982bb0afa066c57b88ab00e212bc504851103b2125414f84cf02160f0443d40cb9baa1d6c4688059227e2414636860117be31bc61d94d318221ce44ff8fad12c20d14966405991a224146368bdf18de30ec5fc873912d500ae03f802b01ca325c03f814f016200ac07280fd15f6207400283250fa625f457b85bb00b214440ed81eb064231f400d935f15f606043f98e4b120a2f7c63780cb0f1635843028d170b7907ae1dd846f095e15f473f86a483b700140b684890d3503f600283250fa625f457b82e910a223ac95b83031b41016603f802b01ca1f4c29080b10b76076c468814f1c9602c403f860100b20ac448280cb98da2f7ca698ba51a220e9c3a240598c022344725825f0036032c165805918da2e9c28f835e80b31e2c6378bfd00b22ea2065c01b0c022344725800511822a3c5298a3b0a3e472c37e80cb066203f20edc07f00560c84072c005064a1f4c4be8af7100a0ba478884cf15ba3d64570402b829e01fc002802b00b62fb46428c4921322ecc6478dd508ce0f9c4cb83a701a61ce454786050d5607aa015c0b107ca16ec0a7807f0056039419081db000a0eec15885770afa191432180ab0d42174c36791c083b72f9463e814f1baa006c4608a8f14a6000c72580b11b5a350c529801b000a076c2be848926be472c0c88a3b24023d1c7ae86050a6e08342a683fb0ea2)) (q (ReplayFast.packedGroup 6 0x4c7457a81ef151e2a545298d431b5a3d1c6c48499042a41b41a585890a460fec15e8f670045018e00281e50cea1f443ae85ed222a04aa02cc003000a00ec02681e506ba006c46891cb17ca305c300845b00ba193433b910b019e016436f88291c9647e202ec20b0c021e8c46881ef151e350c6d69201150e12647a48637069d016600281e5006a17d43dc80cf199607047d7404d86ba006c5f28bab052219ac020cdad151e07ba01dc00d179231f4002803b008210b45ff83bd03f101063d18003000a00ec0f2800d17ca2ffc60b83a504160ef47b5803500a6310433b8e2109ae01ec6298225151e1fcc5299390807700345e4800d04e6000c01d8c7d17ca305c5d587a30cd6082c19688c11a2a387201dc00d04e6013c0028c7d17ca2ffc5d587a30c0219ac2348a1703a617d433580d3000a10b46e188c10d562a3c6e48d4303822bec31282d303c605942648d930956005443785d10ab500ae415873902c1000e44f8003000a00ac00c849280570c84001c89d000e214c015801b001a000c01d8ca705c62014020804d03221bcc4828c8518b62c146038bd10a7607bc54681270d0607bc5478dad1e922a340938ccf1a86294c10588d7044a134426c91410b6201943a9404d900a001421680431b9206f42014041800e0b8c402803b194e000c015801b001a31b45748bc3189a2fe45ef913d18f241bc10581ef0f460cac5478d431b5a48041a5840711d61aac28882b50cf100ee00380030056006c0068041022a16ec3ad81bf1f26497c85a803b23961a14469845b0de624146368bc3249631bc105836b0e72542a020c0070006214c015801b001a235c1718041007606443798905190a2c14038403b800a06543fa803a8083001c17188050056006c0068c6d17862fe45ef8c79041607bc3d1832b20de2a3c6a18dad0c7a3d1c1a58739080e31bc47590d50d563314310403b800a10b40f483ff02da2bea001c041000618046538005000e00ac00d800d0902235c1b0804d190a316c5828c0717da2f4429d8c9703de0cac10586ad100a2a3c546927f0c323f7401d8a531a8636b409384d90966135c87380af07c2148c8bd83f2809b2414020c003194e001c015801b001a31b45748bc3189a2fe46728bdf0f4607bc105832b151e2a347a38c711b5a4804093873b20ee2014377840718f200ec47586ed07c21aac04e40038082198c0018041000e00ac00d800d009a32145e88c9703de1ab430090d5151e42646a440038082000c4828114800700ac00d8007001a497c42988d711822a3c5298d431b5a000c0268c85180e2fb45e88c8f0656085424c8e1b24b217c2026c9050083001c002802b001a2f7c0208c6f18e2201402c883b21ba10b4717828504ae04d41ff40418c022f7c0158bf9065631b40068bc304161e8c0038ce515d2006c002848111ae1ce4638896313de016452889b907c21d5426c85228057227c44e8041192e00ac02e80418082124c0068005100a01342168469142e087c6e48e8300c60aac0cc90af02fe133c12c835480b30e9402c8c8518f22f4429d8c1f021a045446a86ad0c0207bc5478d431b5a41ac3a38b93042a3e847a4802880b30e94468890518da2f0c60894d30416180402c875b21aa31bc39c896314a226e49678fba809b001424980410056214c00688d703221bcc1d2804d00b232145828c7900e32f4429d820b03de2a3c5298d431b5a18f478188011e9241b42f883fb0b121d4a02cc32d074a24144698c6d17861e8c10581ef151e294c6a18dad0c7a41ac51d834f1e923d74836873b00521114012404d8c9a16ec2008cb102160ef42d18fbe80830104171802a808300ac0028493001a2014020803b085a11a450b821f1b923a0c0318199215e05fc2679119038500ee3008ca7001a00ec6428c5b160a31e45f68cfb17a214ec60f810d0dc2082c35681ef044a23547ee8a8f151a135c06a80cd14723d1c3a3812702d60d1a01dc905182200ec5ef4041892620140158ca710a6003446b81f503221bcc1d2803b190a316c5828c791f0a2f4429d820b03de089454784d914a6350c6d688011e9241b42f880290e7a1d4a01dc32d001a0e94653890511a631b45e18c4d227a1e8c10581ef044a2a3c25b84d91b5a41ac7a48632805700140658492801b00ac24d889d113e0164020804d001a01cc64b80050076006400f8071062d01ce020804d001a01b464b40598082013400682ed192d0136006802b18b60134020800d00b2325c002802b113e007c4028bed190a31e464786ad06c21b5451680a318910166026800d113e3214603801b192e227c5f68c79160a00ac97a805b003e01cc3518c8f183e23041e68a8d0472115c120404d801a00ac62d800d0056010402d8c8503e2323c3c5804d18f20d8497a860700b2392c44f8041029e4d7c30381f1191e016c0028325021a2fb451d82f91c2a2a3c07484f91182438462483a70fa62ecc252885080b300141928019113e07645f68c8518f2133c35686a308e240fc36c404d8082003464b800507760c940ec84cf08e247cc253819b15ed0036020802b000a0394006805901fa00ec038889f009a0fe4008814b0c02059c629414b800a0c943dd8f790e26052c471820682cf1bb400d93691baa0e52008c005085a004408c404d913e00ac02c8c5302ce1bb430380590082) (ReplayFast.packedGroup 6 0x32c0024003913a227c0028003001a0044003845507b60064010838700360e8c1ec81e5004601a40f64023800a396477a80230182001c1ea800d0c3a23ac245843d04a20f4405881d51e62091491840218032004400383d507b6003430e80030042010420f802b0bfe10140ba82708057001c00180a502f205c419685e7057e005416e805b0aa2003422a841d00560f5c0ba8405009a1fcc4f7873d0e760164667805d1e361bd43ee40598e761cf4196820b14a226e47ff8f230c6501362f382bf1e62029400a8179000a122ca0282a88083001c00180a502f205c419685e7057e0054002800d08aa082c5ea804d07b2010470e888f0bfe26fc2028d0709fe1d4c29287f3091501361de91c505e60df2020c005000602945ea800702f205c4196805b0aa2179c15f8015001a115410583d901a6387456d89b91382105c09389631b4a1ce41eb81751e624f6c20283f123fa3f3c07485430061008600180190022001c02d860111a200840b881790082332c47182a524e90106002842d000e016c1ea83db001a115430e841d017223ac20f8aeb10260cac01581e310c20f5c1ee80410cfe07da020c179108a001421688eb15d6078c006881310c20f4413f86110b8a0aca010c011000e000c00c805b11a218041ea83db001a115430e841d065a008466588e3056a01343268041083e00ac1eb806300b201942024059883e0cb41f088d10c02082c37680590e7a1cec02e8a5113723ffc31940638c9a332c002933b001a0fc42e483dd198e1c7c17a875c8083000c66580052676001c02d88d10c02003422a820b004617241898041062a3ee2026c00311c6332c196800d000e016c468860108aa082c20e804d07b2008c20f802b07ae018c202867500cb0c1c3e888472809018e20f83e111a21804006845500061bb402c873d0e7601745288a211ffe057202ec45b04ca333c47c8f1b106620c43ee4059883e27bc42a82ac809b034c70e8d5507bd008e00288e3267600340f283bd095e12a4173927517a90086008800707b60cb41f080030032016c4688601000a0f5400684550416187420e802300d22044575881303c62184010864d034a366439b85e90082107c1ee802b009a0f5c16f850f22a61d7409b84c3034e045c0be857e80830ef41ec83f11c3a089c4dc922d07ad008600280030032008c57581e300d20034008881310c208a40c088110fe6001c1ed832d07c2016c468860107aa1154105861d083a010420f83dd13de00ac39e873b07ae008433a81a51b320b7c28791530eba04dc2618a61034e05f4a114021800e016c22d88d10c020f54006861d083a001400184050dda01341e8841700423d9c5578a5111f2049c41987de809b00140068d4b0cfe17a46cc868b01260ca47ac4041865a2344300820b089a0ef41ec8e1d15b626fc4dc84171a0e29ec093891b12c6386c7a983d7044e101427a8dbd229a03b4299802913f61e4c1848fdb0b66217a011c011000e0f6c19680030032016c4688601000a0f5400684550416113430e841d11d6122c203843f0b0a0d2c4df89b91382341c66789ad024e27c448d89631ada1ce439d83d700460104026841f0da23c6c734822b01d2162c371916d082d01361138ef50b91010620283f10ca2094420b402387aa1ce41eb85850c020f6c226821502be13242da82510bde039c2d685630ade15cc011841f08b63c6c24780e91ae9008e1138bd5080a1bb48a6834901d2055423c80c280330db4008c00500060034008880500da0064032804d00e201045e28bd1176a4a8c30080230d564cec66580591b860c8c5ca814709564cb423f80631eb22efc8858dbb24fd008e001806d0c020014032819107de006440288eb0916008c20385850c9a23045478dad24022a1c703834d0e7604ea020c005000600440388019009a01940c8806d100a01045f08c850c020174355933b199601646e182b506462fec5d3814709564cb423f80631eb2313c885865324fe3f7461e88c109a6132c5468025199e08b4368405d800a000c642807100ca064400c806d100a23ac2458023080e1614326805d118101c60028019001a1e1c117925e80bb1934300832d15da2a3c5468d431b5a2a1c09382151c0e3d241a68fe7087608040668ba70a0219d425d8dbd189d013600683a5009a2fb2020c005002200643d1800300ca0644036880500ba1bcc10580410c021aac99d8ccb00b2370c1918bb3028e12ac996847f00c63d6462d910b0ca64264112405d8006019402e819080b300146658323267620140a384ab00b21c742388727099e04aa020c00500ca0644196820b003220144758023080e1934020834a80cb001440281da80bb000c00280190de601b4402800d07c20cb402e864d00464cec6658323028e12bc255932d00b24ebc23f83dd0fa23d64885808280b3001438e87350bda2f52011c805000a23ac24585f3209a1cbc0ee8f0f09424eac00a4011864200345e48c970006008c026801118f901360068005070e0e9465b40118f46000c026801103224d7c0f78a8f14a636b45f292011eba082c7a48e0720da101c0149017023101362f380050c9a03e41f880350105008e64b800d1792008c63e403b859e00540ee84a8804700ec1ae801b11a20014001848111ae1e8c026811d03ca01641f0842d1b261bcc105832b00c6)))) (q (q (q (ReplayFast.packedGroup 6 0x16c125801900c9092e0c68059008e0334190418d80b2011c058818d003201a20e9c24b270100660e9846d0031074e3d78d7303a6078c12841d38f5e35cc0e98251902e21d443b85f3117d074e30b842b0e2a1c3a0e2c07d24d2023a0c6c18d00b2011c0d0c0cd192d06360958046817b1ebc4d286c700421d9c5ea850503ba044c23c80bc8257016400380cd8f5e0b142b3404780d204ac02380b100b20334190412b808e02c402c812b00d2033464b412b825601a20c1c5f506dd05ee23481e5077a24748138149095209640d08dee8257011c02c80b1000e033640187c3059e033426787230b260abc3b24047816201640238c8f17da307c034805b028e004c54780ff18920a4c64b40ff8f2a199c4604047816204ac0b8806901fe0c8420285ff02be0f6c0098a2f00b2063420b865107ae13e431a80e91ea21b7c8688a5f138e25e4208832d11e623bc02383d907f228a4355873103a20774135872b04ed011e20b86510bfe1134023841f1a02184c22a873f09961f1c70081f504ee07140bd404783ca13e4328815f077a04b422a89910f3203143b88f810456011c5ea8382825b1f1c192828f04ed03fe19086c70c5601641ed8171031a105c0af801314be271c4bc8411065a0f5c226874310a6200c140829f04a20f64069834d137227044de89ad1ada2a940e9904902aa0a5c35287eb0d561d9441490650c52045c15a888f0c06134c34c87ff030629a4099812d12de07ac296882d01fd094602c880307ae19d47968251083d0a7e40186c70c56105c0af801314be104419683d708ba23c422d845f083e3a3414883d90d56185c069875f20ca115444786030c0a1e642b482d485030164401815f07b6004c4e3832d07ae19342e48f2d083e116c128cd0108aa1f1c86583d304a106361498320825702c4140829f01061c4447d817302ba052c09d81370416042c11c879511822a3c54a8a8d1a8636b44ea8a8713a6049c8078f5d0e7e1d047a888f3025610342708025031904ae7ae832d02e6381c2fe82b702550a7e058806900b223ec01182938f8a17d440182770e12077436583230eca1cca140c069000e0a0414c42918d8e155c35080ab0aea192c08994bb02210a0602c80b110060a0424086c70e2223ec0b9814b0276042c3ca866711822a3c54a8a8d152e36b44e98ccf1b4a3d741488053022a3d243a681611c42053c1358045063603a40d6864b03ae13bc4c58fd309a61092148c10b065a200c3e383250b8635bc13b887f03ba1f440a780d31c3a0d340ff84070ec212ac2608e4c85031b1c7d8870906461d9213fc7970f2a2ef213ecc4918b6307c3ca865b00262e0213dc71517aa12b213bc8030181095619081778f5e20ec2b388030f9a1fa458181770ec232d412a40cd808651243f587e9071e1c84155857b0856033213ac0430ba615ec3c4427384f20b8209fc097107a04fa138c46907f9085e583829a80d7220417d87851d96085c94b82cf04f90016002806a813b001404e425d800a1de2091c005055901de00281228007000c03b423b800a08ea12dc00306010946001825c849b000c36b40b7800a02da124c003076d091e0028368848b001413a4241800a186a11fc005123508f600284b68473000ca28418d80060632117c0051b6d05a60018168845b001425a42298006525a113c0050921089600287e283e700140f9421f80061962109c0052a0508360018e3a8417000c9e0420780063782102c00315bd02a600280a88403000c9fe41f780061a020fac005292107c60028b2a83db00148eb41eb800a177a0f4c0030cf9076e002859e83b3000c29441d3800a125a0e1c00327c907060018ee6837f000ca0441bd800a49f20ddc0050ae106e6001848c836b000c33441a7800a3eb20d2c0052255066e0029072832b001482341918006427a0c0c00512c105fe002896682fb00144b14179800a28ea0bac0051c2905ce0018b0082db0014349416b800a1a420b3c00511f105860018c0482bf000c20c415d80062faa0a7c0031761052e0018c8c828f000c651413b8006311a09bc00318b104d60018442825700141f641198006320a08bc00511c104560018bce8217000c60e40fd8ffa096a07cc04307fe3af4167857d0af6174a076c87b027e17cc155926907f9039e32d80a681cb17d46a98dfb06210306267887510ee17b406040d58dda2a4a067c7bb0fe617ac41d90ca819b09f400a40cba91e1d72026c1e30099030618e8014817b1b740e740b98bea1ee443a40b180060efa057c3251aa60eec14781bb0492400c3ae91a6814b001465c40a39aa6133c190406780ce0fec50f84e70bc21334279852e808705b4583804280e7079481386e880e323ec647406d8ce217d47d887371e1e1d72034c0030905011e355804680cb2404214406391f6007a02ec6c70c890166001841a809b10ac123404191f63212015c83b0f7217d47388089165e0c7403c876503c6154c38a860c8047000c64a4021864a0eec147864e803305cc391907d0ec9005e00180bc802323ec5f6400d864a1eec6d8400780064e1a002c0170007227c44e80050a3a000a002c0070926000c2a580e300220f6424d800d000a38847be80528023000c07183db001a11541ea888515b6105c19080190022147200cc00709250046001854b044e126a003c00301c6) (ReplayFast.packedGroup 6 0x2b1c1ee86751816064a008c069004e0f5c02d83db089a057c00883e1003202c402c8047080a1bb430386b3004a105c27c86511ea20f3c8b18a2f1466034c2658a3914c60f640b581c50ac611543cc81f30642027440181a9099e1fa2012c15f0d66016c20286ed07b61f1401283d921020c84510880304ee27c459f81dd032a05540264025a21607940e28025038e0c84026c46d0f8a200ca2482210ec2138c26f87b4804b1f1401240478162009c1eb805b07b6057c00880190e2201644298047082e1acc04d83d90b92034c8908a21144e28ac69489f11b12274c4bf8321100645ac026875d0352077429c846d018e1ccc22a80030f32011409780e9039e05540b281950d2a01e437885630b42022c85584ef098e05ba026c9f10c0211340af880304ee013426787c70b5e09cc0ce82850fd2115421588810ac615e4135841f0d2a02b40d5832b0375026e190880322d6061423680aa804f009c0344065822611d41bf402780220064058871100b2214c0328c8f160a2fb40138c5b0c0e026c0d4853917a21e5c0548c4900a613e432d88c1152a2a341448d8913a6298c0938c071aae24ec074808b02f62eca054c607028e17d43e286b30ca649fc6e188c109922ecc54683a92216049c219409b98b6181c5828147191e09f462487950cb623045478a8d1a86049c49d80e90d663f7415380c503ca07144c88bd1077a0a24603408b8616011411982e50ee1009e0328bed028e323c0088019016201640238c490f2a009c23680ab17661acc565402780ca323c02c80b1003200440238c490f2a2fb40a386b30c0203fc3338dc3151e2ecc6a18dad227e07940e28185042a022c7d08621180e2f446c984cb0656101c013834a80cb0a6400c809b04a2026c2408011003202c438880590e8601940d4853908da02ac47d814f02e6052c09d811508ce034c3ca8601151e2a5c6e183e71b5a369435a84cb1f9202a413540c788da07742f9850d24d20a14254946f07b902ae38281dd0cea04248e18731039e17cc0cc824c80cb026c2408011003202c438880590e8623ec0b9814b0276180407f8667151e2a5c6a18dad1b4a0854055814f01a60f9c2658065022a09ac0228fc9063606b4054c1d701520a1c4c640658f8e0192055c1850046025c026c4cf002a0b3c18e804d102e03b204dc0b100220f8400c80590bea1f1447d81730296011c09b81e90dda008c4018277167e0a740d4811510521e5c4608a8f152a2a346a18a631fea3fcc1b184ef013a0ea435584c9006a06fa023c05f0f8a011c04d80ab009e00e40539269093a53fa055c0470ce21f142fa855f0a7e142c1268015063a0132053d10b03ca364c3ae409b808e19c403e83251aa609340f1911500990046034809b02e2057c1ed8013145e0f5c02d8011003202c4053841701561e0420240ab83ba057c00989c7065a0f5c02d8705014219d48e1810904861cc42f9832503c20932053c1dd02e2057c1ed8013138e104419683d7012a017c20286b314520f6401a910b0306000c0e581cd08aa0ec420f83bd132212a40d18134813701a400880190162026c647814717da307c086801308222a3c05380ff1891029e0a38c8f012a17d402f8c5b0d66194c51488c117661e5c33f837917a1026e04d829880bf07742fa805e8137004405881dd090206a404a80190e2201643a18259065a23ec0b9814b0c02026c09d8795014e03fc33381a7026e2a3c3a087051a86008c10a88030152053c33a81090e62192400180ab0572146a054c0ff152e36945478dad01a60f9c70e834d09a60b0421284771316264c0eb826b0421026e47d8601029605cc0ee85f500be04dc0f486ed01521aac0118803167e0a7408a88290f2e026c7ee8dc302c203140a78107077a2642054c32d029a103420781dd0bea017c09b814b03d202a40b98035210e1ccc125814f039a200c06980c7022a1e5c7ee88c10d622a3c54683fb1b5a28e40938a0d1f92151c6ab8564829b07742fa805f03d204dc0a5817305021aac0118f811452200c062814f167e0a7433f910b022a20a40e5809b029a0ef40b0428183ba17d402f81370f8a00d484387330496053c0e68803211e031c264804f0ab61d845a783b884b323ec085405f8e0a19c439a4011802205c40348059016200641ed805f082e057c0098a2f138e0cb41eb805b0f02101405082430f8e0092121c45500a60ec4710841e8143057c1ec85c921f1017e3e28069004b09dc19040118032016402f86ab04b200440ae814b021604ec196879500d2180407f8667034e2a3c39f87411a8636b401186210c46200c26784d3048600947a481148023004412c88fb0142323a12cc0b100b20964034827d8f8a09dc64b42598162016447d80690f8a019613b802280bf0064032805f002e0944647827d028d094647d814b026e04ec053c7950cb61a7c053405f80d2005c032805f191e051c050cc1f1892004c54780fe80bf1204032801901621c4402c88fb02e6052c085813b0c0203fc3338a8f151a2a5c6a18dad199e3694011821504ee1f1c02981150e9a0584710814f01a60f9c02280a109a6017c18d406580d2019405880590f8a006413b803517ca092e1f88007028e063660f90f917650196058805900d2011e33885f5210e1cbc0f1875d102e0c74384401981620164023818d02be)) (q (ReplayFast.packedGroup 6 0xcec6a18b05068208ec02b8bb28097001c355876503ce0ad42f58657022d00c6071878b0ca623045468739047e2c1426881eb1312251c5478179067614640938a9514c6357426b8a5322622a5c6d28aa11a86120401a8bb30062020402c80611f861ff420981d70096045c30f813280b30fec36183408063135c268865301c600042729041006206bc068804b1f8600a2012c6df0aa900860718021016201a4012814b021604640b08739066601ac547806700b101ae0038d6101fe19ac09d811f029d016600b8161066604640a58739028e05cc0718a8f151a294c0bc8ccf0da23c6c11b80e90a6e263c02c813b040237341618e0c80b31b1c6d9402580d2008407188fb191e307c6428c070e720ccc02c8a8f004a019e300817880b3001c6b080ff0cd6312408f8bb2804b005c47d8c1f0042301c1998c85191e1e2c39c8b0503b201a405880e3151e2a345298179199e01647788d01046e2f4429b898f004a31246e68d270ffa3832012cc850e72307c6038333151e05e402f80252982354a02cca9514c6274c6428c8f0e72038c54781a5066605e43c58b0510a6111c22c8457004a31243b685b7010900960038c850e722a3c529913115421b1c582862b004a3ec43558765022e0ad421b841503662f42024c20322ae1e0c8be4027800e1b1c0f283c90cea079c3984025800e1b1c2f586710bea017c0368735004e128c0f34021800e038c05880210296042c0a381190f1601a40ec8903076601cc019814f0cd623045478a53004a494c69284c9041a07fc338805f015e522c9354025800e2a5453189d3151e350c5298a8d076601cc0a7811902961ce40a381730e2200943008499047e05e419d80490276087c100856901a20b0c0334049800e2a3c6a184990c021fcc52983b300e6053c019873902e619c402f8b3f2916013c2ac84c90eaa189416180d10be100963f980230037001c01283b30035010630b8b06804301a40208071000e02c402683b303b223ec0398b05183e2ecc33588c1151e2a545468a531a86298c02c8bd11f86012401280212132494a02cc73901c60c9402392530992426433880e4809b0f0c92f8dd508de017c0db40498cd6038c30086b3224208fc0648340808f001c01983b3051e009e3f992fd0bd5009600386711b02522c31c4021800e17ac1d9802103ce01b2010c00707661fcc2f5801b83ce0a42004c9fd001100661c68c8e802f0cf4003401380d60aac17b4007800e0762008c7230aae0052003c0070022006400b8012803302c400880070036008432e801928f61bec1ed4019800e006c00880b101260162009c54910760c82008c00700360e1c058801707b600441ec83a3073e1154214832500b204b403e87c70e96205c10381e317aa1da4257401180d2004400b840507ae016c1ed815f01621c4428e800700360e1c42980250cba016400c841700a6011c009817108d21f2c0138320808f17fc328879909f228145178a5f1fbe434437b88ef0ee208cc133858c804f001c1c3801b03ca409c012846902f612a4083842b002a133c1394019800e006c1c380b100b2005c19087c5221647cc13b4017802e02c400383a7074a0e840128bb3000e0e9c1d283a10032009619280070036380404781e517aa1da43e380588023001c00d80b100220f6c23e83db000e006c1c3807307b20e8c22a8059025a0c82008c017000e0e1c0588011003601cc1d38049003323ec0a74011875a006a007c7950489001e03480b1000e126c28e80590a961d9c38287af01c2038c00780bd012607742388d7f008e009a003c06901360064012860100220164003814700b62fb462d8c070ca61acc026806f17660a9c62480f303f6370c515863512fe14ac18d404d800e028402c8011016207140bb8c96800f026c012801900b21d0c003804d02be0f6c1ec84051a16107a026c3f1009a23ec479815d026e053c0b0832b01e6034c6ee94a920721ac451789f31a8636b454b81bf0452096c11e82690a5a2532003c0a1002202c402c81c502ee001a050c0590022033404ecc97000f001c190409b80d2009402c80110f5e006405880210126026c0ee847101420fe404e80a9028a093416685f30b4e1cd416381cb08f102a60ee904d0bf6071ca3740a180b202c400880250126026c2388021009e1ebc2fa8359013a05dc17e847903aa45e4440905128dd027605880590022024c01283f10032033404e8147031a2fb204ec3f1004623ec0b883db21f20f6204dc7af1ae64a2c8fe8f9907f2005428985d1250e1cbc39a8875033e205a049c02103ca0ef48138093012a040a049c7af1ae600543bf8f990bda094c289887506ce205c06c8990809b013447d815d06560582045c1470382013647d8137029e29c40b04025804a01a2013c3db014205c2012c05900220064058802500be009c02683d90b92057c1ed90f902e214e412a404d80b202c400c8011004a009c02f804d028e2fb462486b30c02199c5d990f91b86307c3d6853917a1013614c8059004a1c1402f81dd01261ebc4d2812b059e14e40558d7f02ee160c02383dd007610ac93485f30b42013440b821c809b23ec09d8115029e18043d68dc2808f044c23c870a804f024c3d789a50fa100963d789a51ae600543b3819715ce0a8c7e593590efe2acc18e8f79241a17cc0298817040e) (ReplayFast.packedGroup 6 0x27c02c88fb191e316c6428bb30c0e197c3598dbf0152312202cc007013e22840588325008e009401f80830c0223ec6478c8500b2312204fc007114202c41928047004a00141c3809f11f6323c62d8c8517661ce43c5865f1f0a02ac62490991b8e376c0908a2f256502ae05888fb064a00141c3828f015336746a9409f800e0c940f2823104f6164c93b4025800a009404f80a191f6333204fc0250162001477a809b91f6018a045c0071dea013c338805f29164a7404580030b4e49dc12682232949022e003867100be522c77a804f253a3ec4520875d17aa3f344c084dd0f51018e5e883af176500960588005070e009402e804d800e19d40f28e01046201340e6847f24ee17cc205904c80bb23ec72f404d800e1bfc1184025800e228419280b1000a0e1c77a8047051e013423781b70b9223ec6478c8521322ecc62487390ea229646b680250c0201663598dbe804b001c237800b0eba3bd401880250d56164c0fe8a22804b00c4012856d0d41009600386b7017e1a92006c00703ce155a005c007285e1b12002c0590216002c0ec8069028e02c4006805d001e005c09b813b0cb605cc07181190f4223045478a8d1a86333c00281610666009478d80f7041608340bc8dfd0c4a16240c780f4800b001c09b813b0cb604643d088c1151a049c1328a951b122a3c6a180e307660dd408a805300c6001430386ed07d6453411f8feb01d201f40a7804505ca000203ec1e50292031410f4063826e04ec32d81190f4223045478d43026e01f410686ab1bf901760038059001a076403480b1001607a4085809b02c2047c199808b013d003602c8147120a02c403481d90216002c0068161001e019c09d86670666214c0a3817301c604643d088c1151e2a545468d4313a6333c3688f1b045603a402e8063022a014c02b814f01d60834300849902f245f42998a1a80c71eec82a802280bb001c08c806702761b1c02e864b0cea13bc0a78051041a1dd408a83c7236d0036003806702763bd41d98051001a04543d68e09151e2a545298d4313a6018c3d789a505b1018e0338ef500a2003408a85c9029e04ec08c820d0eea13bc031821f093203440504063800e018c31c85930eca1ca493b83231bd10286106813b0232214c0b9814f00a20324006811522fa286450d8589011a10941618f3e813f00ac011409b806e008a049c4852579016600388a100b1023e00383b3070235e432584711b51016602c8b4a810f001c1e4814103ca0c741918715095200540e486cb0292155406f894080fb001c1d980330aaa1b2c364863a80c7001c36383b300661ccc0ee8d7300c20e144c0856d2435018610c80ba80b301a40ec806100b2002c03e808300c60eac4608a8f1a86021647d8081a132027c62d407d8016018402c807d0fe602041d588fb190a31245e890991c121acc3338b93151d02060038b0710761eec7bc89a51a9e4d6400a80dd02c501f6005806100b2021447d8c4917a242643008e090d66199c69f406183b2001c953800700b201f4043805300c2201c583880924ee023c04983f9016223ec0f186170e6e31245e8909901022eca049c0070792077c06f81490952171c0e4811a811f2c1c01880b080c301f402c800b010e20ec3f487eb00c2408c2c08784810f018c005408590760a6a03ec00710a6016400587630c5601f41d580b1122223ec01386c7190a31245e890991766172c704804502ae2a3c54a8a970bb2294c6a189d31b4a53247e991290b6604c450c81d113f21ccc28186ab0c061882040c5d902ad018600383b300c214c4145407d90761eec7bc8d4f1e964d6494b810f0dba030c124821680b301640ec4061800e0ecc2988bd50d8a09b4a20838522f2094c00a803d0396050a02cc069000e02c40058061023e172c03388fb183e316c7c28bb300b206846424059992e038c41d802b0d4602e435988c11fba1fcc93f8a8f151a03440648aa1047e016401440738f7235cc7c48e7103220c741918079002a16a42f1407183ba1b2c2fd406f800e354c396866c80cf3fdc146875c80c3002c5a58037800e1ee41d981d51e961b0401b8509007a1b1202bc00703ca0f2433a81508017001c450800a8097025436480870c7d00c600383b300ea078c30b89810e2a2f52010c27f187e1eb45e3400f9142001a005c069000e008407180310296042c0a38119026e1ce43c5800b02c200940a7811f0416003c09d40258cbe1f64707400b800e00c408c814b0f161ce40108137028e042c0b980e30766082c0f488c1151e2a545468d43147205e45318265024e08fc19d92e301620764019804b0016140428c8a150a4e0094376849902ce20dc26d856502b60d22012c007029604dc39c92e302e61464293850103d2082c01181e700ae00940e140578e724b8c01a814f1c52136c41b8f8d02ce045436f8b3f0046154c583404b89f626dc1b14031800e008407188fb121e323c5828c5b183e321439c878b0062301c0258bb3023e3e140078c4880970ccc071865f01e623045478a95151a05e45318ccf024e182c859918905d6116411b85410ed604947744031800e23ec6428c8f0f161ce460f802118b624440ec80b101c60ecc0198f850ca623045478a8d14a6350c5508ddb02f208fc89884d1213200c435590eb0096015c3fe80598826045a02bc0e302f2))) (q (q (ReplayFast.packedGroup 6 0x38c5e88c85160a323c5d9806318b61acc93f8fdd03de1ce426c84d101a203245478a95151a00bc5298d8914c6049c3a9809922ca355c07e84e4805301a4002808301a609d402e80b0801301a431580e500c20014071802d11f62f446428b05191e2ecc03186010e7219ac4608a8f152a294c6a18ddb02f2298c7e191312242135c06880b30052002421d40e580d22d2c04080050106034c0ec80b101c30284192803b03c62c1c09f40d388d60aac0694007865e001a06fc129000d03760f38006816b02d400340db84de001a06cc13d000d00ce019800681af040400340d3a1e6001a066c2f1000d031e0a080068187332400340bd9302001a05dcce7000d02de2e58006807f00fc00340af8436001a055d277000d02967a68006814319b4003409b8766001a04bc439000d025606f8006802f005c210409186b6001a042c42f000d020e213800681030f1c003407d8792001a03dc76500f50186030806880f7001c0218091002214943bd40738d8e1a82030c00711420764003800500c201cc03d808100f901ee003800500e6018405881010141018600380050792109c0398085028e046404a80530276020c03d80b103ca05046c984a908da061409b8061010d0216003800500e60f24213809500a60eac04188c1151e350c05881e50282364c254846d030a02140434083800e0014213875b0106079402b8d930212061204ac007000a047c040c101016101ce00380050792109c11880b0805b001c21380f8800b00140ec400b908a15ec587400580d2002c01680810009002e039802d001600141c380b1011e397c47d8076811f001c19287bb007e380411892770be63a6ca7f8d73039a1552039c02d000a01cc040cccd11f601f608a839902c101ce003800b000a0e1c3dd800f064a01cc058806700a204f40e9829510fa21fc3ae883b1ae606443448ea280ef05841cd814e80e700b40028387009a02c2016c069000e22840058005070e02c4012837501c600b40a38c5b00c63e1409c828b013e0a8442080811442049c64b807304a637cc69a838080e7001c002838705162104019807301d20d9c82085130af21b7c2eb4073800e0a2c42081e506ea00cc1c0899101be036c289807d0ef900b6005800506ea01dc016403d800e00dc039809508e21b144c0803d09ba14245214077800e002c0028387016200941ba803301c604e414581e5013e020c42088fb026e1bb403b8a2f1fbe453427780e90efa37cc3c2899101be036c011807d960e15e4822877680ef001c09c820d000a0e1c0128137013e0a2c420809706ea014c04180331a8601f46fe86ab0aaa2124a2b8df306f60d9c4c08e890d7a008a030ca8f151a350c093810500f900b647d8020804b001c16c88410a2e1c0c6f9808f00c204449478980804304541d7814e801701a40038017000a0e1c01081730296042c0a38025029e0ebc1cd811502c2228408c878b0e7200b409d866f016208340058137041608e404d80e70dda28bc51681bd00ee294c3588339041d026e0038325051e00cc018802300b3133c860400b800e22840a5813b064a0a3c019811908de1d7400586010046133c43d87f3160e29746df400b88de002c0068022805b00840028025029e0ebc08a839b02c20c941c380b1051e354c2678022804b001c01081470216052c002838701c6009409d8795005a05841cc8333022a228408c87390162199c0268137041608e40ba88ef03d900b60038021029600141c3810b004a04ec3ca814701c602c477a809f0cce04dc105823901ce1bb45178a3314a6350c4e98a63201e07cc0168115114204ec0a5820104c60812016c007002e04ec0a5817304be228408c820d0e7201dc1074025800e04740a3814b02e6038c08f803f001e0d7408a81190e7202c40f28189221600d404f813703d2082c36f86ab07ee00945178a5f1aae02dc8a68f8d01d217dc4c881b1018a3bf40b64025802e038c6a18a3902f243ac0ca833b0672035a010c00500b2028402c80050136001c0558059004a047401688a1010600841e288fb191e316c6428c49010207c46a18364805b02ac01280b10c02079402c8005070e038c55a800f006a1b7c92f86ab11f6323c5828c1f17a2316c64287390ca60fdc05780bb0b0a029420a841304760fec517825d016e294401640a58ca61ce40718117014a2a9454f8a55125627c411f8fc324a602dc11640bb800e079493b824d01be26441ad80e903fe3bec89c8752815f001c0028387015e194c01a86ab03ca2ad436f867f001e00cc07187f302d21ff43fd80ad04764aa42ce8a2f1fbe13bc1d488690fd102be01a81e5156a409c14794af002a40f49d540ad800e49dc4c0824d17aa037c93a82c906b502ae02c800501560282043c007063a0c8c02e8765010e4f342aa40ab80b202c40028387013e026a025c007013e00c418e832300ba1d9403c85fb00e2128400a856d0c7e012c05f85c6813f001c01981e5204e017439985930eca49dc191814080bb1b243064059800a016402e8007013e01644508025023e23ec6478c1f180e316c6428c490666091a04fc059000a027c02e40a9800e49dca62866d275e0c0c735409f800e016401280b1000a0e1c08f8e01046210e493b85930be61554365847f26262c1c5a54059800e22841928025016200141c38047051e) (ReplayFast.packedGroup 6 0x101424d8875208a1bb43288dfd22c62884277812713e237cc3c2914d02d603a42b187190eed002e034800500b60f54000800d01621c44005840500220f6405b8015082e16d4028801b08aa007c00280190012107c1cb80450caa1e942ff885302e20d4422d8e0f045e271c4e5858914a6350c4e98a19299245f200dc0010f76020419280d9015e21f43b280711ae5005600280b1000200ac1904011800a002c058800100fa023c0088053010e031c04b80ab0be6164c2aa86cb0035004603e85f5221600d4205805c80170014058800d07aa000403385b50642001400480190002019c20b801508aa1e9420f801107b20e5c05b86c700b6002c0b88021004613bc3ba8a051406294c6a189d51726333ca648a230ffa237478d80d1012639a2011c00110761b1c325878520c6160435280410fd50086002800907b2107c02d86ab11be1a940aa90631cd2192c4eb84ef140e1dd200ac00100ce004402886c70f76020419280d9015e21fc43e87651ae607748bb40118d8e01f40f2867523861cc42f9876501560c8ca57400d800a000404d80b1002200c4012803306ea012c147801a800f0024359860103ca19d4003800d0dbe1cc48e185f304990036004801908b601f40f2805701d204241b98185138e272418e8179095e101c25e4001801e01a4002805b0a3a0f5c00680b10002008c00a8321000a002420286ed0d660f5451684170c0211543c787390042107c00183d907e252a4079807f145e0cd419b8a531a8628e46ed8fc3226208b4311400381a617d4041807d1a96442c01d80030baa173400e8cdf00ea0332010c083013611a406b82711102129c25482c9017e02d200ac005001a02c400080230a3a00541908005001200641e285b5082e180435983d707aa11543c787110e72214c016841f00720f642e4802100524f8c7f687fb066e009c51340398106032c069807d238617b401d402d813602940328b07018100560028083014e013c190867100be17d404180d3019601b400a87350006142c0f180790b4e4a72011c005005a0c82010c005004100060028009003202c400683d707aa1ce402d81710d66180401184550f1e00e420286ed145a105c04e8001007e0d44120812303b6294441a8837147a3f0c898864103290006004800500b6101437683d707aa1e3c30086b30e7214741ec83f107ee011c67484fd0092010c0c0807f14c63fcc000404988ba3e344a28166808f0014004801907ae101402d86ed0a3a0f5435983f70c021ce441a88370086076c0be807f03ea28f452880f109b206547e1847a8087002400286ed0d660cec19c800100aa45340ad8a2f1472065201fc5f51a96442c01f8e59099d00fe04d803f160e121c81e809517aa02442e6879e807f026c056859d0fd100e6002802308aa0034300817101620f5c1ea873900b6147401f841f06a2116c11a8179044e271c1c3839706e60f64074803900a6015a01fc005001200641eb83d508aa1e3c30086b30e221ce4429809b01163bd420b85b50b920f6401493e31fda36fc19d8a270ff6009e4e9804880470014004800d0d6602c41eb83d500b614740408325004610143768a2d004e105c14780a28047002400280810c021acc1ea805b00460d4402680270dbe00a46a98b3f1f6216ac0544029800a105c2e48212804f001400480190c020f5439c835102fe28f43598171024606544148835106e05640ad8d5309ca105c07e878d0335008e0048005064a02041ea8047051e3bd423781b70043105c2e48dbe80370164190400d800a02c400f800c80230044041809b03f1003600280b107ae0f5439c805b0a3a05c400d841f06a2116c00684550f1e08d401084050bfe05e41138a5f06420e1c1cb876f01ba0f6427c8035082d008600283d7064200141ea878f08b61ce401383d90f92272c5318d5b1052008420b85b50b922712010c5f500da51f43b2400d800a0c84002808100360d4420f80b107ae0f5439c805b0a3a037400684050bfe00841ec83f100e203cc26782251aa613e420b4021800a002401f9169082d003604080dd009a1b1c039800d0d4a15d4127401b800a02c4190809b013e00cc01880dd160e006c0388059064a012a00fc01106410066002844c8013057c002c0090042001400781f6800b01a40078021000a00640418009036a04643d0801f0275008600780e5001223ec29d401f80de02c200cc00f003e23ec00c8008803f002408c878b02950026007800900d1004603d8085003d0026004802300420762005c0d301be0044166876500160b3a010c043000a034c0418009028e01840a7866b023220ec058801f005a00a400e81150042058412b81ef151a049c06a813701761e12021c0090296076401180050012046439c8083028e01840a7817301c602c400f86010052058403b806b151e2a545468179034a298c6678127066a035409b80cb005a04547c682351ab6293447884ef06e203a4077864909ee19c409d402d81a6020c04080e080530014041802908d2036a00fc0431d9a01ea004c8fb192e001403480830162076447d800900c220ec00f80d304f2018c03d801d016e00a446086b304ae2a3c6a18fed21321ee482a401d833a0072014c061000a2204138809b017e0b24048401381060a14717801280132d2c0ec8009005223ec03083f101ca)) (q (ReplayFast.packedGroup 4 0x79402b8039063a12a4084847e802700043dd8081064a08c4050805103ba03646b9887c802300140048007001a002c35986010002193405b807d0022019c0f285b5002603143138a25154a045c20394af095208c418e805322be0612009c1e50002019c03e815305fe014c0c28e0108d60132008c0050cc20002003c009000a002c359860100021fcc190883b00b602c405c84170b6a001c20286510dda3fb451089f1073a05aa003c009000a006446e8001064220ec3f980b1017216d4067800d0a96016c1ea87fb0ffa107c00586b30c02004c0b88351000e02dc7f681f514421cec39e89ad0b1639a2003c009000a003419080010162033c41d87f300260d440b880b900a6152c02d841f0016015c003810904563b2c9f68de4801b01a4002805b0012001400c800d00161acc00a841700222a9408b8a3d0b6a026c1ae860107aa00040dc8025080a126c1ba86ed0ca211548b1816d02d63fb43d284f1030e288451381271a0e274c8a68fa70eb206c4046802f12e2161c7aa80fa802b026c00087b902720754058803d0c12013a008c005144a0c84004800500161acc30083d50002390401b8053082e16d43548fed0c4e114432680b7018a412a006c009000a026c000800b0d6618043f983211076390401b805b082e16d40dc80250066) (q (ReplayFast.packedGroup 3 0x4420286ed000602c4006841f0d66180441d8d531ce2115418e801507b252a41ab8a2f02e228e400e816d04ae055492b82cf01850056000883b0f72022403e910b050602f2001c0050642001400080b700fa02c400884050ca2105c2fa864d03ca421c205910b0f72023c006800b1076000c044830f01790046004800507aa004400586b3000202c403385b51fda289c6838007082e28945528117080e004c22a87a50ea21cec232875904120c84515897f13a628844f88ccf0c561204006841f0c021d8c02d801507b20e5c0228775031613bc2dc87850a0608ac4fd86d11272005a00ac00100ce004c029807d295e) (ReplayFast.packedGroup 2 0x1d9001e01a4002805b0012001400180b1001a00447338405000e107c00586b30c020f543768001082e16d47f6916314422894278812713e22a941308f6105de05b408b83d901d2101c0c3807d03ca004ca57899108aa0c8c06280950f4a153c03c8585005d000600283210012001400087b90016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h53 h58 h64 h122 h127
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2777 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3651,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4073,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u7 Z295 7),(R u57 Z2919 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z3835,Z987,Z987⟩,⟨Z1587,Z4150,Z1587,Z1587⟩,Z2268⟩,⟨⟨Z501,(R u64 Z3268 64),Z501,Z501⟩,⟨(R u71 Z1155 71),Z3935,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2412⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4005 u53 53),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z35,Z2801,Z35,Z35⟩,⟨Z892,Z3707,Z892,Z892⟩,⟨Z1502,Z4090,Z1502,Z1502⟩,(R (R u42 Z2138 42) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3874,Z1035,Z1035⟩,⟨Z1627,(R Z4166 u127 127),Z1627,Z1627⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z530,(R u64 Z3284 64),Z530,Z530⟩,⟨Z1202,Z3953,Z1202,Z1202⟩,Z1799,Z2466⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4022,Z1388,Z1388⟩,(R u70 Z1944 70),Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3743,Z924,Z924⟩,⟨Z1528,(R Z4108 u53 53),Z1528,Z1528⟩,Z2214⟩,⟨⟨(R u65 Z405 65),(R Z3076 u58 58),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3901,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R u42 Z2346 42)⟩,⟨⟨Z568,Z3337,Z568,Z568⟩,⟨Z1274,Z3971,Z1274,Z1274⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3569,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4039,Z1409,Z1409⟩,Z1979,Z2683⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3787,Z952,Z952⟩,⟨Z1552,Z4134,Z1552,Z1552⟩,(R u42 Z2234 42)⟩,⟨⟨(R Z469 u106 106),(R Z3183 u58 58),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1116 7),Z3919,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2383⟩,⟨⟨(R Z602 u5 5),Z3386,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z3987,Z1330,Z1330⟩,Z1851,(R Z2590 u113 113)⟩,⟨⟨Z778,Z3602,Z778,Z778⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,Z2035,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3656,Z858,Z858⟩,⟨Z1482,Z4077,Z1482,Z1482⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2923 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,Z3841,Z996,Z996⟩,⟨Z1601,Z4154,Z1601,Z1601⟩,(R Z2275 u106 106)⟩,⟨⟨Z507,(R u64 Z3272 64),Z507,Z507⟩,⟨Z1176,Z3940,Z1176,Z1176⟩,Z1775,Z2421⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4009,Z1376,Z1376⟩,(R u6 Z1912 6),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2806,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3713,Z897,Z897⟩,⟨Z1509,Z4095,Z1509,Z1509⟩,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3002 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3880,Z1043,Z1043⟩,(R Z1636 u128 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z548,Z3319,Z548,Z548⟩,⟨Z1212,Z3959,Z1212,Z1212⟩,Z1808,Z2474⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨Z1392,Z4026,Z1392,Z1392⟩,(R u70 Z1950 70),Z2665⟩⟩,⟨⟨⟨Z163,(R Z2853 u127 127),Z163,Z163⟩,⟨Z929,Z3756,Z929,Z929⟩,⟨Z1535,(R Z4112 u127 127),Z1535,Z1535⟩,(R Z2221 u123 123)⟩,⟨⟨(R u42 Z425 42),(R (R Z3103 u123 123) u128 128),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1089 70),Z3905,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2358⟩,⟨⟨Z574,Z3352,Z574,Z574⟩,⟨Z1290,Z3975,Z1290,Z1290⟩,Z1834,Z2548⟩,⟨⟨(R u71 Z729 71),Z3575,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1413,(R Z4043 u53 53),Z1413,Z1413⟩,(R u71 Z1994 71),Z2687⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2892,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z967,Z3810,Z967,Z967⟩,⟨Z1561,Z4138,Z1561,Z1561⟩,(R u42 Z2238 42)⟩,⟨⟨Z474,Z3204,Z474,Z474⟩,⟨(R u7 Z1124 7),Z3923,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1743 u106 106),Z2389⟩,⟨⟨Z612,Z3410,Z612,Z612⟩,⟨Z1342,Z3991,Z1342,Z1342⟩,(R (R Z1877 u5 5) u53 53),Z2601⟩,⟨⟨Z787,Z3613,Z787,Z787⟩,⟨Z1440,Z4060,Z1440,Z1440⟩,Z2042,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3665,Z868,Z868⟩,⟨Z1488,Z4082,Z1488,Z1488⟩,(R u42 Z2118 42)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2927 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,⟨Z1614,(R Z4158 u53 53),Z1614,Z1614⟩,Z2297⟩,⟨⟨Z516,(R u64 Z3276 64),Z516,Z516⟩,⟨Z1187,Z3945,Z1187,Z1187⟩,Z1783,Z2435⟩,⟨⟨(R u6 Z653 6),Z3491,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,(R Z4013 u127 127),Z1380,Z1380⟩,(R u6 Z1921 6),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2814,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3719,Z903,Z903⟩,⟨Z1513,Z4099,Z1513,Z1513⟩,Z2191⟩,⟨⟨(R u1 Z373 1),(R u57 Z3012 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3886,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R u42 Z2334 42)⟩,⟨⟨Z552,Z3323,Z552,Z552⟩,⟨(R u57 Z1226 57),Z3963,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1821,(R Z2484 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1400,Z4030,Z1400,Z1400⟩,(R u7 Z1962 7),Z2675⟩⟩,⟨⟨⟨Z189,(R Z2858 u127 127),Z189,Z189⟩,⟨Z937,Z3775,Z937,Z937⟩,⟨Z1541,Z4126,Z1541,Z1541⟩,(R u42 Z2225 42)⟩,⟨⟨(R u42 Z434 42),(R u57 Z3117 57),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1097 70),Z3909,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u42 Z1701 42),Z2369⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨(R Z1294 u58 58),Z3979,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1841,(R Z2562 u58 58)⟩,⟨⟨Z739,Z3581,Z739,Z739⟩,⟨Z1417,(R Z4047 u127 127),Z1417,Z1417⟩,(R u71 Z2002 71),Z2691⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2901,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3823,Z975,Z975⟩,⟨Z1566,(R Z4142 u53 53),Z1566,Z1566⟩,Z2254⟩,⟨⟨Z481,(R u64 Z3220 64),Z481,Z481⟩,⟨(R u71 Z1139 71),Z3927,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2396⟩,⟨⟨Z619,Z3424,Z619,Z619⟩,⟨Z1347,Z3997,Z1347,Z1347⟩,Z1883,Z2619⟩,⟨⟨(R u1 Z802 1),Z3620,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1453,Z4064,Z1453,Z1453⟩,Z2049,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3689,Z880,Z880⟩,⟨Z1493,Z4086,Z1493,Z1493⟩,(R u42 Z2126 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3864,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1619,Z4162,Z1619,Z1619⟩,Z2304⟩,⟨⟨Z525,(R u64 Z3280 64),Z525,Z525⟩,⟨Z1194,Z3949,Z1194,Z1194⟩,Z1794,Z2457⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4017,Z1384,Z1384⟩,(R u70 Z1935 70),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2830 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3733,Z916,Z916⟩,⟨Z1519,Z4104,Z1519,Z1519⟩,Z2196⟩,⟨⟨(R u1 Z386 1),Z3052,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3897,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨(R u57 Z1234 57),Z3967,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1825,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1405,Z4034,Z1405,Z1405⟩,(R u7 Z1971 7),Z2679⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z2867 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3782,Z947,Z947⟩,⟨Z1546,Z4130,Z1546,Z1546⟩,Z2230⟩,⟨⟨Z448,(R u64 Z3160 64),Z448,Z448⟩,⟨(R u70 Z1103 70),Z3913,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1710 42),(R Z2378 u106 106)⟩,⟨⟨Z590,Z3380,Z590,Z590⟩,⟨(R u122 Z1315 122),Z3983,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨Z771,Z3596,Z771,Z771⟩,⟨Z1421,Z4051,Z1421,Z1421⟩,Z2011,Z2695⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3828,Z981,Z981⟩,⟨(R Z1583 u127 127),(R Z4146 u127 127),(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2258⟩,⟨⟨Z493,Z3237,Z493,Z493⟩,⟨(R u71 Z1148 71),Z3931,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2404⟩,⟨⟨(R Z628 u69 69),Z3433,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4001,Z1356,Z1356⟩,Z1890,Z2630⟩,⟨⟨(R u65 Z824 65),Z3642,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4069,Z1462,Z1462⟩,Z2060,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3652,Z849,Z849⟩,⟨(R (R Z1479 u89 89) u125 125),Z4074,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u7 Z297 7),(R u57 Z2920 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3837,Z988,Z988⟩,⟨Z1589,Z4151,Z1589,Z1589⟩,Z2269⟩,⟨⟨Z503,(R u64 Z3269 64),Z503,Z503⟩,⟨(R u71 Z1156 71),Z3936,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1772,Z2413⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),(R Z4006 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1904 u69 69),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2802,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3708,Z894,Z894⟩,⟨Z1505,Z4092,Z1505,Z1505⟩,(R (R u42 Z2140 42) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 (R Z2998 u106 106) 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3875,Z1037,Z1037⟩,⟨Z1630,(R Z4167 u127 127),Z1630,Z1630⟩,(R Z2324 u105 105)⟩,⟨⟨Z533,(R u64 Z3288 64),Z533,Z533⟩,⟨Z1204,Z3954,Z1204,Z1204⟩,Z1803,Z2468⟩,⟨⟨(R u70 Z677 70),Z3514,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4023,Z1389,Z1389⟩,(R u70 Z1946 70),Z2662⟩⟩,⟨⟨⟨Z141,Z2839,Z141,Z141⟩,⟨Z925,Z3746,Z925,Z925⟩,⟨Z1532,Z4109,Z1532,Z1532⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3092 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3902,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R u42 Z2348 42)⟩,⟨⟨Z569,Z3339,Z569,Z569⟩,⟨Z1277,Z3972,Z1277,Z1277⟩,Z1831,Z2541⟩,⟨⟨(R u71 Z723 71),Z3570,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1410,Z4040,Z1410,Z1410⟩,(R u71 Z1988 71),Z2684⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3789,Z953,Z953⟩,⟨Z1553,(R Z4135 u53 53),Z1553,Z1553⟩,(R u42 Z2235 42)⟩,⟨⟨(R Z471 u106 106),(R u122 Z3201 122),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u7 Z1118 7),Z3920,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2385⟩,⟨⟨Z607,Z3388,Z607,Z607⟩,⟨Z1334,Z3988,Z1334,Z1334⟩,Z1852,Z2594⟩,⟨⟨Z781,Z3603,Z781,Z781⟩,⟨Z1431,Z4057,Z1431,Z1431⟩,Z2038,Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3658,Z860,Z860⟩,⟨Z1485,Z4078,Z1485,Z1485⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2924 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3854,Z998,Z998⟩,⟨(R u64 Z1603 64),Z4155,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2276⟩,⟨⟨Z510,(R u64 Z3273 64),Z510,Z510⟩,⟨Z1181,Z3942,Z1181,Z1181⟩,Z1777,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4010,Z1377,Z1377⟩,(R u6 Z1915 6),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2811,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3715,Z898,Z898⟩,⟨Z1510,Z4096,Z1510,Z1510⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3003 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3881,Z1045,Z1045⟩,(R Z1637 u128 128),Z2329⟩,⟨⟨Z549,Z3320,Z549,Z549⟩,⟨(R u57 Z1220 57),Z3960,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1809,Z2476⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,(R Z4027 u53 53),Z1393,Z1393⟩,(R u70 Z1951 70),Z2666⟩⟩,⟨⟨⟨Z164,(R Z2854 u127 127),Z164,Z164⟩,⟨Z931,Z3757,Z931,Z931⟩,⟨Z1538,Z4123,Z1538,Z1538⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u42 Z428 42),(R u57 Z3106 57),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1091 70),Z3906,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1695 42),Z2359⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨(R Z1291 u58 58),Z3976,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1837,Z2551⟩,⟨⟨(R u71 Z730 71),Z3577,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1414,Z4044,Z1414,Z1414⟩,(R u71 Z1997 71),Z2688⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2895,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3813,Z972,Z972⟩,⟨Z1562,(R Z4139 u127 127),Z1562,Z1562⟩,(R u42 Z2239 42)⟩,⟨⟨Z477,(R (R Z3208 u125 125) u128 128),Z477,Z477⟩,⟨(R u7 Z1127 7),Z3924,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u106 106),Z2393⟩,⟨⟨Z613,Z3412,Z613,Z613⟩,⟨Z1344,Z3992,Z1344,Z1344⟩,Z1879,Z2615⟩,⟨⟨Z789,Z3615,Z789,Z789⟩,⟨Z1445,Z4061,Z1445,Z1445⟩,Z2043,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2788,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3666,Z872,Z872⟩,⟨Z1490,Z4083,Z1490,Z1490⟩,(R u42 Z2119 42)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2928 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,⟨Z1615,(R Z4159 u53 53),Z1615,Z1615⟩,Z2299⟩,⟨⟨Z519,(R u64 Z3277 64),Z519,Z519⟩,⟨Z1190,Z3946,Z1190,Z1190⟩,Z1784,(R u64 Z2449 64)⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1381,(R Z4014 u127 127),Z1381,Z1381⟩,(R u6 Z1923 6),Z2653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2815,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3721,Z905,Z905⟩,⟨Z1516,Z4100,Z1516,Z1516⟩,Z2193⟩,⟨⟨(R u1 Z376 1),(R u57 Z3013 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z3888,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),(R u42 Z2335 42)⟩,⟨⟨Z553,Z3324,Z553,Z553⟩,⟨(R u57 Z1229 57),Z3964,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1822,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3546,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1402,(R Z4031 u127 127),Z1402,Z1402⟩,(R u7 Z1965 7),Z2676⟩⟩,⟨⟨⟨Z190,Z2859,Z190,Z190⟩,⟨Z939,Z3776,Z939,Z939⟩,⟨Z1543,(R Z4127 u53 53),Z1543,Z1543⟩,(R u42 Z2226 42)⟩,⟨⟨(R u42 Z437 42),(R u57 Z3118 57),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1099 70),Z3910,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u42 Z1704 42),Z2371⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨(R Z1295 u58 58),Z3980,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1842,(R Z2563 u58 58)⟩,⟨⟨Z745,Z3589,Z745,Z745⟩,⟨Z1418,Z4048,Z1418,Z1418⟩,(R u71 Z2003 71),Z2692⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2904,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3824,Z976,Z976⟩,⟨Z1571,Z4143,Z1571,Z1571⟩,Z2255⟩,⟨⟨Z484,(R u64 Z3221 64),Z484,Z484⟩,⟨(R u71 Z1142 71),Z3928,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2398⟩,⟨⟨Z622,Z3425,Z622,Z622⟩,⟨Z1348,Z3998,Z1348,Z1348⟩,Z1884,Z2620⟩,⟨⟨(R u1 Z806 1),Z3629,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1454,Z4065,Z1454,Z1454⟩,Z2051,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3690,Z882,Z882⟩,⟨Z1494,Z4087,Z1494,Z1494⟩,(R u42 Z2128 42)⟩,⟨⟨Z315,(R u122 (R u121 Z2976 121) 122),Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z3866,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1621,Z4163,Z1621,Z1621⟩,Z2306⟩,⟨⟨Z526,(R u64 Z3281 64),Z526,Z526⟩,⟨Z1196,Z3950,Z1196,Z1196⟩,Z1795,Z2462⟩,⟨⟨(R u70 Z670 70),Z3503,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4018,Z1385,Z1385⟩,(R u70 Z1938 70),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3735,Z919,Z919⟩,⟨Z1520,Z4105,Z1520,Z1520⟩,Z2201⟩,⟨⟨Z391,(R u64 Z3057 64),Z391,Z391⟩,⟨(R u6 Z1069 6),Z3898,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),(R u42 Z2340 42)⟩,⟨⟨Z559,Z3331,Z559,Z559⟩,⟨(R u57 Z1235 57),Z3968,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3564,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1406,Z4035,Z1406,Z1406⟩,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z2868 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z949,Z3783,Z949,Z949⟩,⟨Z1547,(R Z4131 u127 127),Z1547,Z1547⟩,Z2231⟩,⟨⟨Z450,(R u64 Z3172 64),Z450,Z450⟩,⟨Z1105,Z3914,Z1105,Z1105⟩,Z1716,(R Z2380 u106 106)⟩,⟨⟨Z596,Z3382,Z596,Z596⟩,⟨(R Z1316 u89 89),Z3984,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1848,(R u122 Z2581 122)⟩,⟨⟨Z772,Z3598,Z772,Z772⟩,⟨Z1422,Z4053,Z1422,Z1422⟩,Z2019,Z2696⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2909 u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3829,Z982,Z982⟩,⟨(R Z1584 u127 127),Z4147,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2259⟩,⟨⟨Z495,(R u64 Z3265 64),Z495,Z495⟩,⟨(R u71 Z1150 71),Z3932,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,Z2406⟩,⟨⟨(R Z630 u69 69),Z3436,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4002,Z1365,Z1365⟩,Z1892,Z2639⟩,⟨⟨(R u65 Z830 65),Z3644,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4070,Z1468,Z1468⟩,Z2061,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2781,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3653,Z854,Z854⟩,⟨(R (R Z1480 u89 89) u125 125),Z4075,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2921 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3839,Z990,Z990⟩,⟨Z1595,(R Z4152 u127 127),Z1595,Z1595⟩,(R Z2271 u106 106)⟩,⟨⟨Z504,(R u64 Z3270 64),Z504,Z504⟩,⟨Z1158,(R Z3937 u127 127),Z1158,Z1158⟩,Z1773,Z2415⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4007,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1905,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2804,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3710,Z895,Z895⟩,⟨Z1507,Z4093,Z1507,Z1507⟩,(R (R u42 Z2141 42) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3000 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3876,Z1039,Z1039⟩,Z1634,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z534,Z3317,Z534,Z534⟩,⟨Z1207,Z3955,Z1207,Z1207⟩,Z1804,Z2470⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4024,Z1390,Z1390⟩,(R u70 Z1947 70),Z2663⟩⟩,⟨⟨⟨Z161,Z2844,Z161,Z161⟩,⟨Z926,Z3749,Z926,Z926⟩,⟨Z1533,Z4110,Z1533,Z1533⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z421,(R u122 Z3093 122),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3903,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨Z570,Z3341,Z570,Z570⟩,⟨Z1283,Z3973,Z1283,Z1283⟩,Z1832,Z2545⟩,⟨⟨(R u71 Z726 71),Z3572,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1411,Z4041,Z1411,Z1411⟩,(R u71 Z1991 71),Z2685⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2889,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z3791,Z958,Z958⟩,⟨Z1558,Z4136,Z1558,Z1558⟩,(R u42 Z2236 42)⟩,⟨⟨(R Z472 u106 106),(R u122 Z3202 122),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1120 7),Z3921,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u106 106),Z2387⟩,⟨⟨Z609,Z3390,Z609,Z609⟩,⟨Z1336,Z3989,Z1336,Z1336⟩,(R (R Z1875 u5 5) u53 53),Z2597⟩,⟨⟨Z784,Z3609,Z784,Z784⟩,⟨Z1434,(R Z4058 u53 53),Z1434,Z1434⟩,Z2039,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3661,Z863,Z863⟩,⟨Z1486,Z4080,Z1486,Z1486⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2925 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3858,Z999,Z999⟩,⟨(R u64 Z1607 64),Z4156,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2283⟩,⟨⟨Z512,(R u64 Z3274 64),Z512,Z512⟩,⟨Z1184,Z3943,Z1184,Z1184⟩,Z1778,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3471,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4011,Z1378,Z1378⟩,(R u6 Z1918 6),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2812,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3716,Z900,Z900⟩,⟨Z1511,(R Z4097 u53 53),Z1511,Z1511⟩,Z2179⟩,⟨⟨Z368,(R u57 Z3010 57),Z368,Z368⟩,⟨Z1048,Z3882,Z1048,Z1048⟩,(R Z1638 u128 128),(R u42 Z2330 42)⟩,⟨⟨Z550,Z3321,Z550,Z550⟩,⟨(R u57 Z1223 57),Z3961,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1815,Z2479⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4028,Z1394,Z1394⟩,Z1952,Z2667⟩⟩,⟨⟨⟨Z187,(R Z2856 u127 127),Z187,Z187⟩,⟨Z933,Z3759,Z933,Z933⟩,⟨Z1539,Z4124,Z1539,Z1539⟩,Z2223⟩,⟨⟨(R u42 Z431 42),(R u57 Z3111 57),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1093 70),Z3907,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2363⟩,⟨⟨Z576,Z3359,Z576,Z576⟩,⟨(R Z1292 u58 58),(R Z3977 u127 127),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1838,Z2557⟩,⟨⟨(R u71 Z732 71),Z3578,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1415,Z4045,Z1415,Z1415⟩,(R u71 Z1999 71),Z2689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2897,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3816,Z973,Z973⟩,⟨Z1563,Z4140,Z1563,Z1563⟩,Z2242⟩,⟨⟨Z478,(R u64 Z3213 64),Z478,Z478⟩,⟨(R u7 Z1129 7),Z3925,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u106 106),Z2394⟩,⟨⟨Z616,Z3417,Z616,Z616⟩,⟨Z1345,Z3995,Z1345,Z1345⟩,Z1880,Z2616⟩,⟨⟨(R u1 Z795 1),Z3617,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1450,(R Z4062 u127 127),Z1450,Z1450⟩,Z2045,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2790,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3670,Z873,Z873⟩,⟨Z1491,Z4084,Z1491,Z1491⟩,(R u42 Z2121 42)⟩,⟨⟨(R u71 Z312 71),(R (R u57 Z2929 57) u58 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,⟨Z1616,(R Z4160 u53 53),Z1616,Z1616⟩,Z2301⟩,⟨⟨Z521,(R u64 Z3278 64),Z521,Z521⟩,⟨Z1191,Z3947,Z1191,Z1191⟩,Z1786,Z2450⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1382,Z4015,Z1382,Z1382⟩,(R u6 Z1924 6),Z2655⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3722,Z907,Z907⟩,⟨Z1517,(R Z4101 u127 127),Z1517,Z1517⟩,Z2194⟩,⟨⟨(R u1 Z379 1),(R u57 Z3014 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3895,Z1057,Z1057⟩,(R u1 Z1647 1),(R u42 Z2336 42)⟩,⟨⟨Z554,Z3325,Z554,Z554⟩,⟨(R u57 Z1231 57),Z3965,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1823,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3547,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1403,Z4032,Z1403,Z1403⟩,(R u7 Z1967 7),Z2677⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z2861 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3778,Z942,Z942⟩,⟨Z1544,Z4128,Z1544,Z1544⟩,(R u42 Z2227 42)⟩,⟨⟨(R u42 Z440 42),(R u57 Z3124 57),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u70 Z1100 70),Z3911,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R Z2376 u106 106)⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R u122 Z1310 122),Z3981,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1844,(R Z2565 u58 58)⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,⟨Z1419,Z4049,Z1419,Z1419⟩,(R u71 Z2004 71),Z2693⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2906 u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3825,Z977,Z977⟩,⟨Z1572,Z4144,Z1572,Z1572⟩,Z2256⟩,⟨⟨Z487,Z3226,Z487,Z487⟩,⟨(R u71 Z1144 71),(R Z3929 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2399⟩,⟨⟨Z625,Z3427,Z625,Z625⟩,⟨Z1353,Z3999,Z1353,Z1353⟩,Z1886,Z2626⟩,⟨⟨(R u1 Z811 1),Z3632,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1456,Z4067,Z1456,Z1456⟩,Z2054,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3691,Z884,Z884⟩,⟨Z1499,Z4088,Z1499,Z1499⟩,(R u42 Z2132 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 (R u121 Z2977 121) 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,⟨Z1624,(R Z4164 u127 127),Z1624,Z1624⟩,Z2311⟩,⟨⟨Z527,(R u64 Z3282 64),Z527,Z527⟩,⟨Z1198,Z3951,Z1198,Z1198⟩,Z1797,Z2463⟩,⟨⟨(R u70 Z673 70),Z3508,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4019,Z1386,Z1386⟩,(R u70 Z1940 70),Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3737,Z921,Z921⟩,⟨Z1522,Z4106,Z1522,Z1522⟩,Z2203⟩,⟨⟨(R u65 Z396 65),(R u64 Z3058 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3899,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),(R u42 Z2341 42)⟩,⟨⟨Z561,Z3333,Z561,Z561⟩,⟨Z1269,(R Z3969 u53 53),Z1269,Z1269⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3566,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1407,Z4036,Z1407,Z1407⟩,(R u7 Z1977 7),Z2681⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z2873 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3784,Z950,Z950⟩,⟨Z1549,Z4132,Z1549,Z1549⟩,Z2232⟩,⟨⟨Z453,(R u64 Z3173 64),Z453,Z453⟩,⟨Z1110,Z3915,Z1110,Z1110⟩,Z1720,(R Z2381 u106 106)⟩,⟨⟨Z599,Z3384,Z599,Z599⟩,⟨Z1322,Z3985,Z1322,Z1322⟩,Z1849,Z2583⟩,⟨⟨Z775,Z3599,Z775,Z775⟩,⟨Z1425,Z4054,Z1425,Z1425⟩,Z2023,Z2697⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2910 u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3830,Z983,Z983⟩,⟨(R Z1585 u127 127),(R Z4148 u53 53),(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2266⟩,⟨⟨Z496,(R u64 Z3266 64),Z496,Z496⟩,⟨(R u71 Z1152 71),Z3933,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,Z2409⟩,⟨⟨(R Z631 u69 69),Z3437,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4003,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3645,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4071,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2062,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3654,Z856,Z856⟩,⟨Z1481,(R Z4076 u127 127),Z1481,Z1481⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z301 71),(R u57 Z2922 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z3840,Z994,Z994⟩,⟨(R u64 Z1597 64),(R Z4153 u53 53),(R u64 Z1597 64),(R u64 Z1597 64)⟩,(R Z2273 u106 106)⟩,⟨⟨Z506,(R u64 Z3271 64),Z506,Z506⟩,⟨Z1163,(R Z3938 u127 127),Z1163,Z1163⟩,Z1774,Z2419⟩,⟨⟨(R u6 Z641 6),Z3446,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4008,Z1375,Z1375⟩,(R u6 Z1909 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2805,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3712,Z896,Z896⟩,⟨Z1508,Z4094,Z1508,Z1508⟩,(R (R u42 Z2142 42) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3001 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3877,Z1041,Z1041⟩,(R Z1635 u128 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z537,Z3318,Z537,Z537⟩,⟨Z1210,Z3956,Z1210,Z1210⟩,Z1806,Z2472⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1391,Z4025,Z1391,Z1391⟩,(R u70 Z1949 70),Z2664⟩⟩,⟨⟨⟨Z162,Z2845,Z162,Z162⟩,⟨Z928,Z3754,Z928,Z928⟩,⟨Z1534,Z4111,Z1534,Z1534⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z424,(R u122 Z3094 122),Z424,Z424⟩,⟨(R u70 Z1086 70),Z3904,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z571,Z3351,Z571,Z571⟩,⟨Z1286,Z3974,Z1286,Z1286⟩,Z1833,Z2547⟩,⟨⟨(R u71 Z727 71),Z3574,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1412,Z4042,Z1412,Z1412⟩,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2891,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,Z3792,Z959,Z959⟩,⟨Z1559,Z4137,Z1559,Z1559⟩,(R u42 Z2237 42)⟩,⟨⟨(R Z473 u106 106),(R u122 Z3203 122),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1122 7),Z3922,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2388⟩,⟨⟨Z610,Z3408,Z610,Z610⟩,⟨Z1339,Z3990,Z1339,Z1339⟩,(R (R Z1876 u5 5) u53 53),Z2600⟩,⟨⟨Z786,Z3610,Z786,Z786⟩,⟨Z1436,Z4059,Z1436,Z1436⟩,Z2040,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3663,Z866,Z866⟩,⟨Z1487,Z4081,Z1487,Z1487⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2926 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,⟨Z1608,(R Z4157 u127 127),Z1608,Z1608⟩,Z2289⟩,⟨⟨Z513,(R u64 Z3275 64),Z513,Z513⟩,⟨Z1186,Z3944,Z1186,Z1186⟩,Z1780,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,Z4012,Z1379,Z1379⟩,(R u6 Z1920 6),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2813,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3718,Z902,Z902⟩,⟨Z1512,Z4098,Z1512,Z1512⟩,Z2185⟩,⟨⟨(R u1 Z370 1),(R u57 Z3011 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3883,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1639 u128 128),Z2333⟩,⟨⟨Z551,Z3322,Z551,Z551⟩,⟨(R u57 Z1225 57),Z3962,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1820,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4029,Z1395,Z1395⟩,Z1958,Z2674⟩⟩,⟨⟨⟨Z188,(R Z2857 u127 127),Z188,Z188⟩,⟨Z935,Z3763,Z935,Z935⟩,⟨Z1540,Z4125,Z1540,Z1540⟩,(R u42 Z2224 42)⟩,⟨⟨Z433,(R u57 Z3112 57),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3908,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,Z2365⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨(R Z1293 u58 58),(R Z3978 u127 127),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1839,Z2560⟩,⟨⟨Z735,Z3579,Z735,Z735⟩,⟨Z1416,Z4046,Z1416,Z1416⟩,(R u71 Z2000 71),Z2690⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2898,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3817,Z974,Z974⟩,⟨Z1565,Z4141,Z1565,Z1565⟩,Z2243⟩,⟨⟨Z480,(R u64 Z3219 64),Z480,Z480⟩,⟨(R u7 Z1130 7),Z3926,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2395⟩,⟨⟨Z618,Z3422,Z618,Z618⟩,⟨Z1346,Z3996,Z1346,Z1346⟩,Z1881,Z2618⟩,⟨⟨(R u1 Z798 1),Z3619,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1451,Z4063,Z1451,Z1451⟩,Z2048,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3680,Z875,Z875⟩,⟨Z1492,(R Z4085 u53 53),Z1492,Z1492⟩,(R u42 Z2122 42)⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2973 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,⟨Z1618,(R (R Z4161 u53 53) u127 127),Z1618,Z1618⟩,Z2302⟩,⟨⟨Z522,(R u64 Z3279 64),Z522,Z522⟩,⟨Z1193,Z3948,Z1193,Z1193⟩,Z1789,(R u64 Z2451 64)⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4016,Z1383,Z1383⟩,(R u6 Z1925 6),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3724,Z913,Z913⟩,⟨Z1518,Z4103,Z1518,Z1518⟩,Z2195⟩,⟨⟨(R u1 Z382 1),(R u57 Z3015 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z3896,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨(R u57 Z1232 57),Z3966,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1824,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3550,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1404,Z4033,Z1404,Z1404⟩,(R u7 Z1968 7),Z2678⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2862,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3780,Z945,Z945⟩,⟨Z1545,Z4129,Z1545,Z1545⟩,Z2228⟩,⟨⟨Z442,Z3158,Z442,Z442⟩,⟨(R u70 Z1102 70),Z3912,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u42 Z1707 42),(R Z2377 u106 106)⟩,⟨⟨Z586,Z3378,Z586,Z586⟩,⟨Z1312,Z3982,Z1312,Z1312⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨Z763,Z3593,Z763,Z763⟩,⟨Z1420,Z4050,Z1420,Z1420⟩,Z2005,Z2694⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2907 u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3827,Z978,Z978⟩,⟨(R Z1582 u127 127),Z4145,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2257⟩,⟨⟨Z490,Z3231,Z490,Z490⟩,⟨(R u71 Z1146 71),(R Z3930 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2401⟩,⟨⟨(R Z627 u69 69),Z3432,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z4000,Z1354,Z1354⟩,Z1889,Z2627⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1457,Z4068,Z1457,Z1457⟩,Z2059,Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3696,Z886,Z886⟩,⟨Z1500,(R Z4089 u127 127),Z1500,Z1500⟩,(R u42 Z2135 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3873,Z1034,Z1034⟩,⟨Z1625,Z4165,Z1625,Z1625⟩,Z2317⟩,⟨⟨Z529,(R u64 Z3283 64),Z529,Z529⟩,⟨Z1200,Z3952,Z1200,Z1200⟩,Z1798,Z2465⟩,⟨⟨(R u70 Z674 70),Z3509,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4020,Z1387,Z1387⟩,(R u70 Z1941 70),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2836,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z3739,Z922,Z922⟩,⟨Z1523,Z4107,Z1523,Z1523⟩,Z2205⟩,⟨⟨(R u65 Z399 65),(R u64 Z3059 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3900,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,(R u42 Z2342 42)⟩,⟨⟨Z567,Z3335,Z567,Z567⟩,⟨Z1271,(R Z3970 u53 53),Z1271,Z1271⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3568,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1408,Z4038,Z1408,Z1408⟩,(R u7 Z1978 7),Z2682⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2882,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3786,Z951,Z951⟩,⟨Z1550,Z4133,Z1550,Z1550⟩,Z2233⟩,⟨⟨Z459,(R u64 Z3174 64),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3916,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,Z2382⟩,⟨⟨(R Z601 u5 5),Z3385,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z3986,Z1328,Z1328⟩,Z1850,(R u122 Z2587 122)⟩,⟨⟨Z777,Z3601,Z777,Z777⟩,⟨Z1427,Z4055,Z1427,Z1427⟩,Z2028,Z2699⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2911 u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3833,Z986,Z986⟩,⟨(R Z1586 u127 127),Z4149,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2267⟩,⟨⟨Z500,(R u64 Z3267 64),Z500,Z500⟩,⟨(R u71 Z1153 71),Z3934,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2410⟩,⟨⟨(R Z632 u69 69),Z3439,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4004,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z845,Z3647,Z845,Z845⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4072 u53 53),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 (R u42 Z2067 42) 57),(R Z2776 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
