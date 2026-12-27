import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16980582593) (lf 548883) (lf 548883)) (node (lf 12282306727) (lf 12482723847) (lf 12282306727) (lf 12282306727)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 1187857) (lf 3522845) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (lf 48933703852101) (lf 140202699612375)) (node (node (lf 7896026202252887867526) (lf 3178833) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855785096552431766) (lf 138550948364346) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 13282196226605859799080)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (node (lf 103366643761306) (lf 139654083887216) (lf 103366643761306) (lf 103366643761306)) (lf 999917878962077846) (lf 62129856716849))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 868359) (lf 128104447402121) (lf 128104447402121)) (lf 35738222010417) (lf 68725718556749)) (node (node (lf 84672462880915) (lf 3195179) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147913) (lf 53332690018337)) (node (node (lf 101715094462601) (lf 3391835) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 123158724870216) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 1630363545496281130)) (node (node (lf 12819112095) (lf 1106053) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 66526426865737) (lf 991319))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 1450199766641705027) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 3440955) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 117659824472116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175256455500821782594) (lf 15101304993)) (node (node (lf 32437673615379) (lf 3375461) (lf 32437673615379) (lf 32437673615379)) (node (lf 136901614297257) (lf 119861129461846) (lf 136901614297257) (lf 136901614297257)) (lf 8855446076609906966672) (lf 68727060930637)) (node (node (lf 53330676293657) (lf 13422862408) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 136903762043033) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 819217) (lf 11611234469) (lf 11611234469)) (lf 112163609419908) (lf 69825498701903)) (node (node (lf 30238650327059) (lf 3178821) (lf 30238650327059) (lf 30238650327059)) (node (lf 103366442524836) (lf 12214632502) (lf 103366442524836) (lf 103366442524836)) (lf 13758980293) (lf 1958087)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405299277976) (lf 15033253984) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 120960776315028) (lf 69826438324303)) (node (node (lf 55528894275619) (lf 16644087928) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 1794139) (lf 17114718399)))) (node (node (node (node (lf 1204359) (lf 16712081633) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 13422362631) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 68725987057755)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 119856968712216) (lf 16040468655) (lf 16040468655)) (lf 57729796874249) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 117660629778496) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 16712016073)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 48934106603593) (lf 13577312605488510795824))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 91880723694654925561987088) (lf 123156577386536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595131529) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 3277149) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023593) (lf 136352864600136) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 1941613)) (node (node (lf 14966579355) (lf 10201636888) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 53332287234073) (lf 712759))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 9298167940976811344028)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 12080463924) (lf 1482805) (lf 1482805)) (lf 14631403723) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 3506533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136902151184565) (lf 131955757547606) (lf 136902151184565) (lf 136902151184565)) (lf 51132995510293) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 14362386518) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 136903762026697) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3277079) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 43435608825923) (lf 69825364451359)) (node (node (lf 84023517546408279781031942) (lf 3227975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 138550679928886) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 130857454583974)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (node (lf 33539064422427) (lf 139653010145376) (lf 33539064422427) (lf 33539064422427)) (lf 1761367) (lf 16175194319)) (node (node (lf 55528894341157) (lf 17046741118) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 52232909840411) (lf 17114833145)))) (node (node (node (node (lf 172037) (lf 1144052860462170336) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084410014100092207262) (lf 51133398294557)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 9371954918371161194654)) (node (node (lf 84626873552489231146975240) (lf 3490133) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 12885770304) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 66526963769431) (lf 16175194321))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575613) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 8560262138234951729288) (lf 12986944728738600452128)) (node (node (lf 7969822190145161576596) (lf 3342687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 119860995244116) (lf 106115288719541) (lf 106115288719541)) (lf 101553901350691461298487312) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 12080685108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 119311441764553) (lf 16712016089))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387141674337476628) (lf 139650057355316) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241755211) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 1531274456545656852) (lf 131957301805228)) (node (node (lf 8265006124671624773776) (lf 15033475168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 123709622395033) (lf 139104060407996))) (node (node (node (lf 1695889) (lf 3473689) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 16912449553) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3490121) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835849238) (lf 116560715481146) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 6241624093) (lf 3408249) (lf 6241624093) (lf 6241624093)) (node (lf 11584834534455803985946) (lf 16912449636) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12617996333166656798742) (lf 17114718415)) (node (node (lf 94569275629700) (lf 10200743943) (lf 94569275629700) (lf 94569275629700)) (lf 96114251522628260181950494) (lf 1558296054712582170) (lf 17114800369)))) (node (node (node (node (lf 1220741) (lf 1144050660901912768) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588483047582) (lf 68725987057749)) (node (node (lf 1234000593027235859) (lf 3457321) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 1843297)) (node (node (lf 84628054252200188107210760) (lf 3424599) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 139650862661696) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 61030211084331)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 66526426882073) (lf 16175145169))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 12953559201) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3424567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 102266661453876) (lf 106114751766697) (lf 106114751766697)) (lf 50033081294923) (lf 15101321433)) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 53330676293663) (lf 12483338298) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 136904298930391) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3424531) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 14630469649) (lf 7315234853) (lf 7315234853)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 116560447045686) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 1908903)) (node (node (lf 981871590655615122) (lf 3506539) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084382990303170461848) (lf 136354072559706) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 119311307415701) (lf 62129856929871)) (node (node (lf 2886000675) (lf 1089642) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 8265118743802991411352) (lf 8523604031))) (node (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 92369177608216) (lf 4228259887) (lf 4228259887)) (lf 963883583378350214) (lf 123710025162911)) (node (node (lf 118209782145171) (lf 3342667) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 12483067962) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 66528037642313)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (node (lf 103916399583387) (lf 16912449642) (lf 103916399583387) (lf 103916399583387)) (lf 122609976533143) (lf 62129856946257)) (node (node (lf 10846892702916925472774) (lf 12080021511) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691372719) (lf 122060556427466) (lf 17114734785))))) (node (node (node (node (node (lf 548899) (lf 16980517089) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 12483354682) (lf 12282355879) (lf 12282355879)) (lf 105015911309487) (lf 1810525)) (node (node (lf 139273) (lf 3359007) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 109961363914776) (lf 11879702699) (lf 11879702699)) (lf 57729796874309) (lf 122610245099679)) (node (node (lf 7896026205551489900678) (lf 3211601) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104465886920854) (lf 139650460008506) (lf 104465886920854) (lf 104465886920854)) (lf 6375989319) (lf 16712081641)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (node (lf 104466155389082) (lf 138555109113976) (lf 104466155389082) (lf 104466155389082)) (lf 122060220711062) (lf 13577312605488510992464))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 1106026) (lf 128104984289445) (lf 128104984289445)) (lf 35737953509409) (lf 68725718556701)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 116559507521576) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 53332689952801)) (node (node (lf 119307280507017) (lf 3440987) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524279119913) (lf 13422592072) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 1187845) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 48933972287513) (lf 991287))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 11678351531) (lf 12215001142) (lf 11678351531) (lf 11678351531)) (lf 1613893) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3506491) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 119858847760436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175328513094859710530) (lf 15101272225)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297241) (lf 123159664394326) (lf 136901614297241) (lf 136901614297241)) (lf 8855446076609906933904) (lf 68727060930605)) (node (node (lf 87045020344130017658339344) (lf 14227767301) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 123709622493385) (lf 208915598639164))) (node (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 1187940) (lf 12684992683) (lf 12684992683)) (lf 116561655931012) (lf 69825498701855)) (node (node (lf 47830836371475) (lf 3227973) (lf 47830836371475) (lf 47830836371475)) (node (lf 103366442524820) (lf 12214681654) (lf 103366442524820) (lf 103366442524820)) (lf 14832738507) (lf 1958055)) (node (node (lf 4093878299) (lf 3408241) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 118761551593620) (lf 69826438324271)) (node (node (lf 29140078370853) (lf 16912449541) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 52233044189259) (lf 17114587327)))) (node (node (node (node (lf 9798992004) (lf 16712081601) (lf 9798992004) (lf 9798992004)) (node (lf 57728185999399) (lf 13422878792) (lf 57728185999399) (lf 57728185999399)) (lf 140200551866527) (lf 53332555816989)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 140202699579551)) (node (node (lf 31338296188949) (lf 3391829) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772813337) (lf 119859653066816) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 16712016041)) (node (node (lf 2214846491) (lf 3506557) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 66526426882133) (lf 13577312605488242360368))) (node (node (node (lf 1237127) (lf 3293443) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 123709890977997)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494582086001678942224) (lf 11275108392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769540) (lf 53332287299617)) (node (node (lf 119309428007061) (lf 3342685) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023577) (lf 138551887888456) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192777) (lf 62129722712165)) (node (node (lf 12819095703) (lf 11274616837) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 66526963769369) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 9298167940976811278492)) (node (node (lf 117110136316053) (lf 3309887) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286629) (lf 131953475846196) (lf 33538930286629) (lf 33538930286629)) (lf 14631420107) (lf 1603340847951945796)) (node (node (lf 120407060603027) (lf 3539301) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973658265) (lf 136353804124246) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456747122756) (lf 139104396091565)) (node (node (lf 123708011454617) (lf 14630469637) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 119311307448473) (lf 16980484317))) (node (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 16107315312) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 105785658228184424395685918)) (node (node (lf 100615582834835) (lf 3408201) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 1908841)) (node (node (lf 6241394717) (lf 3506545) (lf 6241394717) (lf 6241394717)) (node (lf 34638576050203) (lf 868452) (lf 34638576050203) (lf 34638576050203)) (lf 52232641372183) (lf 16175194287)) (node (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 1558297154291458122) (lf 17114833137)))) (node (node (node (node (lf 303109) (lf 1144052860462170304) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 14362402902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751548590) (lf 68725718605901)) (node (node (lf 1204243) (lf 3375401) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 9371954918371161129118)) (node (node (lf 84628054144109948558278664) (lf 3539285) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 131954281152576) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 6375596059) (lf 3408255) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 53332287348761) (lf 16175194289))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 12953575609) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3473717) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 12986944728738332016672)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974313) (lf 123159530176596) (lf 101717107974313) (lf 101717107974313)) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 1318945) (lf 12214255621) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 136903762043093) (lf 16712016057))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387139475112755220) (lf 102266795671606) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 5436448837) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184553) (lf 14630551642) (lf 136902151184553) (lf 136902151184553)) (lf 12544200349672429617172) (lf 138554371571884)) (node (node (lf 8265006124671490523280) (lf 819205) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244535) (lf 136904298930329) (lf 2089087))) (node (node (node (lf 1302663) (lf 3490073) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 16912621692) (lf 1433647) (lf 1433647)) (lf 13893181639) (lf 140202833862875)) (node (node (lf 118209782161559) (lf 3539273) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 66527500738633)) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1414163272302936090) (lf 17046683748) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 122610110881991) (lf 17114718383)) (node (node (lf 98967322140804) (lf 10201653272) (lf 98967322140804) (lf 98967322140804)) (lf 106115691405495) (lf 1558297154224209946) (lf 17114800353)))) (node (node (node (node (lf 1351813) (lf 1135043461647171776) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 53332555767837)) (node (node (lf 10134659219) (lf 3506473) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 53332690051161)) (node (node (lf 84628054252200188107194376) (lf 3473751) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 59930564976683)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311925) (lf 53332287332425) (lf 16175145137))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831894059) (lf 11275477032) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 3277113) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 105565196386356) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 15101321425)) (node (node (lf 50029859676187) (lf 3490145) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 35736342732825) (lf 12885426181) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 123709622509721) (lf 2072701))) (node (node (node (lf 1679517) (lf 3522835) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 16040927431)) (node (node (lf 981886983952629915) (lf 3539307) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405433594024) (lf 138553095848026) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 121510330671253) (lf 62129856929839)) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 9150593986187843240088) (lf 69826438225983))) (node (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 98966247473176) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 140202833862863)) (node (node (lf 118209782210711) (lf 3391821) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168998) (lf 12483117114) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 66528037642281)) (node (node (lf 14832345243) (lf 3539321) (lf 14832345243) (lf 14832345243)) (node (lf 104466222637226) (lf 17046683754) (lf 104466222637226) (lf 104466222637226)) (lf 122060287959238) (lf 62129856946225)) (node (node (lf 10846928735012479320070) (lf 12080701492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691372703) (lf 999920078253801626) (lf 17114603713))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980517057) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819750800968704134) (lf 12885426183) (lf 819750800968704134) (lf 819750800968704134)) (lf 105015911309471) (lf 53332555817045)) (node (node (lf 270353) (lf 3408159) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 116558433779736) (lf 11879702695) (lf 11879702695)) (lf 44535120437257) (lf 140202699612367)) (node (node (lf 7896026205551422750854) (lf 3244369) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 16175145161)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 1777753) (lf 13577312605488510992432))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 16107044871) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238779568176) (lf 105180088500219139439820828)) (node (node (lf 15944596496403) (lf 3457325) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446957) (lf 117659019165736) (lf 62126769446957) (lf 62126769446957)) (lf 114912455598217) (lf 53332555800657)) (node (node (lf 88520954912905) (lf 3490139) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 13422641224) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 1630362445917274154)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 95509714816837451367415836) (lf 66526426865689) (lf 1040471))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 12483657899) (lf 12482723857) (lf 12483657899) (lf 12483657899)) (lf 42336097181763) (lf 9298167940976811344076)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497287824) (lf 123157382692916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288703145) (lf 14362116182) (lf 106115288703145) (lf 106115288703145)) (lf 8855446076609772716176) (lf 68726792429645)) (node (node (lf 87046200935750735069642768) (lf 14228168788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 136904298930389) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 868369) (lf 15906218155) (lf 15906218155)) (lf 116561924366468) (lf 69825364451415)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101167217803412) (lf 131953610063926) (lf 101167217803412) (lf 101167217803412)) (lf 15906480331) (lf 1630375)) (node (node (lf 6241361947) (lf 3441009) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399019) (lf 136354475212896) (lf 34638710399019) (lf 34638710399019)) (lf 120960574849172) (lf 13503584177088541343790)) (node (node (lf 55528357437477) (lf 16912523388) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 52233044189211) (lf 140203773386943)))) (node (node (node (node (lf 1089541) (lf 16711950529) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 14227767303) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833775) (lf 51133398294605)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 10201366552) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 9371954918371161194702)) (node (node (lf 48930482233365) (lf 3424597) (lf 48930482233365) (lf 48930482233365)) (node (lf 66524279136309) (lf 123158187999296) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 15638012073)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 48934106603545) (lf 13577312604388730732592))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 16912449543) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 139103322218715)) (node (node (lf 46731190509587) (lf 3375413) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491191824) (lf 11275157544) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7969930299079227113608) (lf 12986944728738600517712)) (node (node (lf 6789122479188201341064) (lf 3277151) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279021593) (lf 139651399532616) (lf 66524279021593) (lf 66524279021593)) (lf 101553310987325458780586000) (lf 68727060930667)) (node (node (lf 14966579351) (lf 11275378728) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 66526426767385) (lf 8121032793))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 13422362641) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 9298154428528259072156)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 136351522422836) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 1603340847951945764)) (node (node (lf 120409073885339) (lf 3178857) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456747122708) (lf 138554573168844)) (node (node (lf 7084274890716363292816) (lf 14630821978) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 136903762026649) (lf 16980484285))) (node (node (node (lf 1302673) (lf 3408153) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 16643981329) (lf 15906218149) (lf 15906218149)) (lf 12027628456416746422278) (lf 105785658223678075989245982)) (node (node (lf 118207768879251) (lf 3424585) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228325431) (lf 105565599039546) (lf 4228325431) (lf 4228325431)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 4093878293) (lf 3539313) (lf 4093878293) (lf 4093878293)) (node (lf 1414164371881812010) (lf 16107044964) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6376054807) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 1558297154291458074) (lf 17114833121)))) (node (node (node (node (lf 565253) (lf 1144052860462039232) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 14630469639) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751548574) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3408169) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 9371954918370892693662)) (node (node (lf 84628054252200188107210772) (lf 3359063) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 136352327729216) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 1117024664621220008)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 66526426882121) (lf 16175177961))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 10200743953) (lf 32438747504683) (lf 32438747504683)) (lf 12953575601) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443753096) (lf 12986944727638820388896)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974297) (lf 14227898452) (lf 101717107974297) (lf 101717107974297)) (lf 123709085573321) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 12214902838) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 119311441764505) (lf 16711884985))) (node (node (node (lf 1417349) (lf 3293455) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387141674136010772) (lf 105565330604086) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241787981) (lf 1958121)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184537) (lf 14630600794) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237829) (lf 1957999)) (node (node (lf 2617548835) (lf 1089636) (lf 2617548835) (lf 2617548835)) (lf 35738356244527) (lf 136903761928345) (lf 8523735135))) (node (node (node (lf 1433735) (lf 3522841) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 17046683665) (lf 3288719403) (lf 3288719403)) (lf 14430052551) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371814563866) (lf 16107044970) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 122610110881943) (lf 1144046262788145326)) (node (node (lf 98967590576260) (lf 11274616839) (lf 98967590576260) (lf 98967590576260)) (lf 106115691405487) (lf 122610379350171) (lf 17114800321)))) (node (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 819207) (lf 92919941079177) (lf 92919941079177)) (lf 1581121) (lf 68725987057741)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 3539287) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 117661166649416) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 61030076604459)) (node (node (lf 10805829787) (lf 1105925) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 66526963769429) (lf 8892402629997261095088))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607913) (lf 109963242962996) (lf 132504104607913) (lf 132504104607913)) (lf 58829979639883) (lf 123710025113761)) (node (node (lf 32437539397651) (lf 3514795) (lf 32437539397651) (lf 32437539397651)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 53328528777241) (lf 12885991488) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 136903762043081) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 90673421238059478307651620) (lf 15033171985) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926681115943859833552900) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3424579) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 119858981978166) (lf 103915996881045) (lf 103915996881045)) (lf 100344827939109294114947140) (lf 16040927399)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433594008) (lf 139652607492186) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 120960776315076) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 16107217008) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211743) (lf 9150593986187843141784) (lf 1720444884026638398))) (node (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 100065759117336) (lf 7449468971) (lf 7449468971)) (lf 57729796874311) (lf 140202833862815)) (node (node (lf 6715326495144419672198) (lf 3457357) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465954168982) (lf 131953878499386) (lf 104465954168982) (lf 104465954168982)) (lf 5302214727) (lf 62129453998121)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 104466222637210) (lf 136355548954736) (lf 104466222637210) (lf 104466222637210)) (lf 122060287959190) (lf 62129856913489)) (node (node (lf 100617059377319) (lf 12214255623) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 122060556427418) (lf 16980582641))))) (node (node (node (node (node (lf 1204357) (lf 16980385985) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 12886007872) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 53332555817037)) (node (node (lf 401425) (lf 3522847) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 117657945423896) (lf 12819243183) (lf 12819243183)) (lf 57730333810761) (lf 140202699612319)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 16175145129)) (node (node (lf 14832607389) (lf 3441021) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026805) (lf 139654889193596) (lf 35738222026805) (lf 35738222026805)) (lf 53332287348821) (lf 111225344864161882050265136))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 105181121517887267174711324)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 119858042454056) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 53332555800609)) (node (node (lf 101715094446217) (lf 3539291) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 131954818023496) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 1630363545428901930)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 66526963769417) (lf 1040439))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 12483674283) (lf 12483436602) (lf 12483674283) (lf 12483674283)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 117110136283283) (lf 3277117) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827363070096) (lf 12080414772) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13826097355) (lf 57731139018789)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288703129) (lf 14362165334) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 14362001413) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 123709622493337) (lf 1711436585126035516))) (node (node (node (lf 385055) (lf 3227927) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 1187946) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 52232909938719)) (node (node (lf 84023517546404981246148614) (lf 3211591) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366241058964) (lf 136351656640566) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 16040648871)) (node (node (lf 2214830101) (lf 3457393) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399003) (lf 138553498501216) (lf 34638710399003) (lf 34638710399003)) (lf 990910679573102740) (lf 17114734831)) (node (node (lf 55528894308389) (lf 17046683653) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 51133398212635) (lf 140203706269886)))) (node (node (node (node (lf 73733) (lf 16175079617) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 14228185172) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833759) (lf 68725718605909)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 10201415704) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 8265145767599913156766)) (node (node (lf 48930482233353) (lf 3473749) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558569) (lf 12885721152) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 53332287348809) (lf 16175194345))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 16912539772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 131952670539816) (lf 97318524526761) (lf 97318524526761)) (lf 8560226109437932765320) (lf 12986944728738600517664)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94300641436780481776779288) (lf 117661971955796) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 101553901283135817486237712) (lf 62129722712109)) (node (node (lf 14966841503) (lf 12080021509) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 123709622509781) (lf 1693419987324829752))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387141674337476644) (lf 138550545711156) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5167996997) (lf 1603338648727093284)) (node (node (lf 102815008776339) (lf 3228009) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (lf 1531272257522401300) (lf 138554573168812)) (node (node (lf 8264866511433774596240) (lf 15033171973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808193998979228) (lf 136904298930377) (lf 16980353213))) (node (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 16644186232) (lf 15906349229) (lf 15906349229)) (lf 12027664488512300269574) (lf 123710025195735)) (node (node (lf 100615985504407) (lf 3457353) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (node (lf 1414164371881811994) (lf 16643981412) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 5839052823) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 1187975) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608588390430) (lf 12765570287955624935450) (lf 17114833089)))) (node (node (node (node (lf 1122437) (lf 1144052859925168320) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751483038) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3424553) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 84628054252196339615170568) (lf 3408215) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 61030211084363)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 48934106505241) (lf 16175177905))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 10201735192) (lf 58826892337187) (lf 58826892337187)) (lf 12953559225) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 100067638165556) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 15101321437)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614297269) (lf 14227947604) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 12482723845) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 123709622509769) (lf 136904835801273))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363464596172608667668) (lf 109963377180726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 1908935)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 2885984291) (lf 868357) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 9150593986187843240136) (lf 8523735103))) (node (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 17046839422) (lf 3288719399) (lf 3288719399)) (lf 14430101703) (lf 140202833862871)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559963) (lf 16643981418) (lf 105016045559963) (lf 105016045559963)) (lf 119311441649815) (lf 1974385)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 121510733373595) (lf 17114734817)))) (node (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1106020) (lf 101716168335497) (lf 101716168335497)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 105564391079976) (lf 62126769446959) (lf 62126769446959)) (lf 119310502125705) (lf 53332690018385)) (node (node (lf 119307280507029) (lf 3359067) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023605) (lf 119860189937736) (lf 66524816023605) (lf 66524816023605)) (lf 53331750412365) (lf 1630363545496281162)) (node (node (lf 10805829783) (lf 1089543) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 53332287332377) (lf 1040505))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 99516071190675) (lf 3391803) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 116560312827956) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979607107) (lf 15101305049)) (node (node (lf 50031738724379) (lf 3539297) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 62129722662957)) (node (node (lf 53330676293661) (lf 13422362629) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 119311441666201) (lf 208915598770268))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 15033573472) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3490115) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 123157516910646) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 15637995687)) (node (node (lf 2214830107) (lf 3309935) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405433495704) (lf 15033204832) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956087) (lf 9150593986187708924056) (lf 17114718431))) (node (node (node (lf 927837191354318982) (lf 3490077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 57730333745223) (lf 122610245099727)) (node (node (lf 7895918115861830975622) (lf 3490125) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167352037526) (lf 136351925076026) (lf 101167352037526) (lf 101167352037526)) (lf 6375989323) (lf 66527500509225)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761685827734) (lf 62129856913457)) (node (node (lf 11745435815) (lf 12214919222) (lf 11745435815) (lf 11745435815)) (lf 140200686117039) (lf 120960977551514) (lf 16980582625))))))
set_option maxRecDepth 524288 in
private def p2476098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346468fc80314bd346619681c10f5e25cc4bc8831106a234c439842d041e046a67fccdd1476079c51f89431216076c67f87b50b0a346452985c9149e1bdc53386cb1a3b1cc43958a731a371ff45354d198a9e345e05182e49a2b33ec5354cff99ba28ec0f38a3f03be079448581db0b0a27ac4d18081009a269c67e8a5719fe293c2e485cf0baa294c52f8a3708ae113c689854d0c36012c420881f103a001404980d105ca0cdc6864d1393d6268c04080a901662ec2688c7fd0ea5343e3d28a770e0633ea67fccdd147611545298cfd14ae1b240f38a3f1306076c67f8d0d8f52290a683c38505c133fe2e6806d13de0cdc17282e1018e0e1407f8c2b19fe01bc03684310fd20ecc20b4bff97fe21ba66ec1db011e022c66e8a6f0e161ed41184cfd8b7a16cc527845514a533764a181db14ce023c0458cfd1a0e3372685c731100a29ca684c72b0dda1b2a683c6eb0e0e1b2c3958a6a99fb250c0ed8a670b0a023c04584430d8e1b2467e8a6b0f46290c100822b044e1c34182833906660cfc52787af149628fc669844912e625e40f08a53106220d449b896510e6337c51b858513d6268c040804d134e16bc52f852b03821e343c186b50d660a7c3ac86030aca028c06781150126065c5d1482192fe2082682c09101161c3423a84ae9a0707042164d01837e2ed65da806a99ff1f045394cfd83b6023c045870719bb33741154cfb8122023c028804f0ece1fac3a9879c99f3095c128842c99ef06e41ee842a99eb02c41684cf3816a153a678c387084d33be18f8387059d33b653587eb198d33ae3f58a6a99d3293c3958cd299cf21040254ce58b62337a671c7c319c3261c41888b105a1337e3d08a56973b2e744b94cdd8402336e3d18a4299b30ff466bc2011949335605a854c99a71bcc668c4550d95333e3fb8a6a999b0e6c1684ccb8f4229ba664ca4b0ff6331e3cf8a76998b0f441bd4cc3816a330660886ca9767207c5d94cbf8d7e193a65ec98b1826153265dc39b0f8532e605a82d0996f12bc5274cb588aa32ce3658c0f0a9532c611c823d0bda17ac09f8145097e12ec5d84caf83ce32a4656cc050d9932ae1ec87dc995302d40f3832105a523d64be88f48797138423243c9879601641e44ca786720f06100822e877f0f041df4ca586720bea651cb6f0dde11d45944ca196be16e45a24c9f993a2c842dc8b1c993b16f42e78b42993713ac2324c8f991e326455086f11645326637e86ef1555325e59686f716e5323e6478b6c992b270437b89d499270c84019811a99232d3c2d98b3e991f2c9c37b8aae991b18042fc8583013e18e40ab4bb78c722eda645c3bd05c532262da857e91df25a44774c878ca61aba642c6e50b05320e48886d1106a2522640c5c10f7131fe38487b898fb301416b491992ea246248ac991122931ee153821a9193214c4ae88c898f320bc485854e984b00540088c2498ef0e9c1704c75868a0af421d485785de10aa416c06b105a215a639c39106dd31c629586b298df30f42484c499892154a636c90b130a24d2635c3370f7131a623a857e98cf05541c1489d906e227244bc975112d3196601894098c706bc630c291082d317e62c87c298bb30445f34c398e9230e262dc3fd183531665cd88b098af2e6c4864c5587e60bf2629c40706f931461008c14989f300c4994c4d988221b2625c29100fd31264868c478d6a3116418893698872344620c985115d30fe337857c987b23ac61dc985128530e63a5805e986f25e461ac93d10e530ce418897290ef25f443b4c3192e625d446948798e26301a427c06b0292213c4bf8878985f0eb41be4c2d87660df244cc899084a20cc46a4c2b866e0bf2614c38d0f85309e4198898984b18642a94c2386720c02610c971183f26144c14c1d8b661ee25d6c3f71759306e19882fc983316bc33b857c97e72fcc10b4c178c5217f245bc837116d0efe1df805e982b0ccc17f4c13906a2442608c54f181f251c4b4890e981b0b4c4888c0b927a22d2604c9851215301e1a687b8980b2eec4594c039322263a600c97317ff25d44b24bfd8d02160a45ec6090f8522464b78890907320e445e4bfb8ece1ba25fcc01300220b4a5fbc47517e12fce5f9889897eb226c478c83511e12fce41989770f5d23a6428896f11d12fc62d8857e97df0cdc17f4bed8e0a1ba25f5c4750b7a15fa5f4c391059d2f9e22a86ce97cb031c2b04be38772017a5f0c5b30af92f7e13a823e97bb23d44be88e0979f145c5e74bdb8ee6145c03f4bd98e561c825ebc7310e3d2f563988ba917a71c7c5e8c98112a326444a84bcf852a01fa5e6c4e504ca017a5e5c24106fd2f264a1898512e12f1e54580b515892f16051854c9787102c34587e69783028c1694bbf830e0df25dec1550bf92eee4198946977316142bd8b88975f00140f48bae976f18dc02f4bb5909e210e02588239046210a5d9c81d00092ec60028baf809620744be8840975b0e9c1be4bab8e762ea61cd87c0974f11d42bd4ba588aa2c825d1c00500d620844bf884e9743213c0354b9f8272028c0504b9d8f7e2e6e4188986973303cc2bf4b978dca0c0a5cac0cb0ac52e4e18f8ad497232b545c7c329153516562ca8b430b4e2c722cac5910b2a2c825c6c30d06262aea5c4cb8917162cbc2c88b32971716742c58b4297132cec5a5858716c9) (q (ReplayFast.packedGroup 6 0x34545378081084306542108a571736297c241861914a617246868a4e8907108452b8b9b14be16143df8983130e20bc4188935121a2514368854d14a6172452786ef090629ac35687f10cba29da210cb9b14be16142d98cfd14a61b4430c8d388103299c0ca8b9b14be29cc2c286cd12862514417883110da24d44b18987104e1efc0b886190c3a294c2e485b3149e295c66189eb134602042958d250f0609ec12987590eae012c53b88410fea207c525884d038210840358115032e1aca68accc71a2a023c04686cd128620bc4b887af0f460c141958a4314960ff421d4c4f9a6606542c28c4f0fd229bc3f787eb149629ac19586ed0f5e2f243664d3b8fd229ba65bc09101161bac37b8cb69a73303c2a94d37838231c2627ca770f8e0144027804d189e34dc68587510fa2155c3234d3780a2013c35f8d34989f1f1c028804f189e18b469ac8030ea21f42627ca6714ee1f1c083858500e201bc028804f009a269c52f8cc714de1ff44008a6b0ea2292c3ab87d10382180c2ab80d1013a090c26383810c02291c32886af189e32aa699ca670e621cac5398a6b1a3f1fac68cca771a171ff4457c79f14dd207626386008f8f299c2c283850f8e29bc40e87310e5629cc53588af05ba0ecc1de8a47149634d44b9883111a6342c3f58a769a170cac1ec84270382347a457c81d0f8e29bc1c280a3032a161402789a7147e0c9416b81f5115e20bc4b88a670e5629ac6858d18903b1f1c5378385020e028c0ca8585009a269c40e8a3f01ae0c942ac82d7116620cc4a386cd0dea1bcc51d8a4f1a0a337a40ec38505ba0b6c69986cd12862514417883112e2261c40e8d35877a346668c8a4a9a67023c04586eb0dea08c451d4d1399a6115460847c7814606542c28d1314ae16cc67e8a530f8e34745334d1b8e56346a46cc99b084e20de41b88d89a270e146898d318fd234be3d28a769a27028c0ca8a670b0a29cc3988b9b14be11ac52985c9149e209c4c38831128a1b34686c6ef1987343c535446b8c3211ac2a64b9b8b0a173c2e28a4f14a611543e3cc110da111ae62b87c6832b33fc53781db14ce023c0458d0d032a292c2358a3f03ce28ec1a987b1046111ae1a4846b14ae16e42d98cfd14be0b845298385077a29cc39886190d961f1c3dbcb9b128911ae3d287f514ed06566868cff14de0654417896311d6234443681db14ce1edc535872b1a26330c51d81e7054e11ac51f8a4f0b9e16f42ea8a5f14ae28dc0e087a9064e10b452183851a5b0cdc1704cc38b0a023c04582311a5a0d341ab8a43147e28dc3d48a570b6633f46618a529a271cac3848a4f08d61c2c51d456f8a561e0a235c1e503be0a9c2c28d2514be16e42e285d314ae294c51b845500661234248846b0ade149c6898327022d3496295878c8f6f33fc5378195105e21b40ed85851a1e295c2dc85bd0b82297c5278a370382349438887b71476079c0198327147e345c08d4d2599fe29bc6878a570b8228dc2dc8a5f038216f45278195105e21b40ed85851a4a290c6968a3b03ce00cc1938a3f02360cdc68b4d2d811e022c1a082309a4b1e9c67d8a769a1b33fc53781db011e022c3758d0d14d6343c52b85bd149e1bdc51d823119f60d04690ca770f4e290a686c6eb011e022c37886ef1476293c11885bd0682343452b4cff8b0a0654417897119fe292c0ed8d198f3e29dc68c87af1a2b1bac3768d149a331e8c5218305065228ec047808b0402089a67fc1db0f42295c67f8a3b03ce1bd451f879f0f4629dc5218c5b01e628dc19687ae99ff023c04587a31486080419c8226832b33fc53787a103290826104842499d3114c365446b889211ac2464cdd8e621f1a40ecd2514cd065666e8a3b19fe29bc0f38a3f14ae33a40ca833519b5065652b8ce919fe29bc66e8a3b03ce260c4a181db14ce0654529881d14e61cc46698a4f0b6e297c439c6190f7d20760ed894319ba28ec0f381e503be33fc52b8ce9032a294c53786f5147e242c5338585009a269c43980a305b60344049881d1a32297a40ecd2313d6268c0408d21089e001440e881f1082012c695c61b0a993486365854b0e52180c3e84873928633fc66e8a3b03b6079c52b8ce9032a294c690887314bd34865378a671a3316dc5278cd30e56200c535487394ce250c67f8a6f19ba28ec37a81db03ce079452b8ce9032a294c6918a37060a28fc2c289eb13460204690897312f220c441a88d310e60b9c1c283bd1a320ecc525835f015202cc52381c105d6012c213842d10820f5c107881f0232218c0744195946e295c51d8a6f0dea16142a385b10b5e293c52f8d2112e625e4418883511a624dc439819519b534a63658d278c06110c2b24d2594e6209e39887c0832b00cc1828a3f13d6268c04082eb0662292c0e0811b0232028c04a82e7070a109c2168195053603a44318867103e209c42e8851017a01ac0b785210d69348618287ae99d3337451d81e7147e260c0ed8a6719d229cc3988d070f8133a667f8a6f121616146748a370b7e16d45278a5308aa3484051854e9a430234045812d01e6336a674ccdd147633fc53786f503ce28fc4a181db0b0a299c67485af14be0b8468b8d19870a0ef468c8a4a99d31bd40f38a3f03b6161452982e1070a0ef45258d171a32348452f8a6b0b6e33a2691c73308ae1b2a690c6f50b0a) (ReplayFast.packedGroup 6 0x1fb43ff88af14ed24ee6108a6f19be1a5c49d89a700a215f45d384610ac6363604d8d389aef302c46a4d67860a109c21281c1054e28dc1ab8a3a984324ec34b804d134e01446108a5717c2358c6a984610ac6026c08e8d77066e033a610cd31184135162c78d449ac715ec664c6d70f71308634b804d00a2192c6108a6f0fe6355453b8a571ac62f82610c04d00a2192c6108d6714ae35646644d67809a01446aa864a98430134028864b14c630846b38a6f0dda29ac3cf87f714ed359e53188091aaa29ac52b86ef1acd360e3988a6698430134028864b1842360a6c5cc330f5d308634b804d00a2192c6108a6f0fe62f8453b8d63934e27bc3d38d631485308634b893b009a01443258a730c061e7c3d1857b0afa29dc52184750ff620c40798a4f1496291c51b85ad185230843d74d878b5a1eba6c1ca571aab1e843d28a6f0fe629da67fc9830f7d33ae1e883d91aa9311e048808b0dd611d42594c0b92d2259a4b9c52b091524ee35f893a9223244460582d09287299c3958cff0d992146428806a9277296c02680510c8e192c4a1893b14de16cc6988a5692771e7c53b8a3714be180c4b98ce5127525ce2c2897314ae16c46238a4e92e725cc4ba89370ca61abc0e08d3c92771eac2c28a4f0bba24ec67587ae9a7720145254c4799d624ec3f587ef0f5e29ac52589730a5607046234c4583821abc62287ae99d7356469e493b8df233aa485c93d127520c64188407148601440268d3b0c961fcc4854d818e5a1efa69dc69700e2014469d4d7b8e561b326bccbd10e4120c6418806f009e090c1bd48318f9e1a5c0388051009e013441883cf0ff635e2418c7cf070a35ec35f87f30fee1a5c0388051009a20c469d864c906329cc30187c3130e20c44a28a6b14de34e406385630886299c6848a629af71f3c34b807100a201346bcc64b1a7734e4665c1551039242e3d18a6e905f1d9c40d46978c0601b44f78651121634ec52b8697199629ac6bd8a6f1b06292c6c58a431af20cdc6c48a370d6e1f8c52f8c2b0b26361c07f8935018e20bc17189831b0135e66c58a431b061a5c6bc8051009e013451f83cf1b1a291c62985f50d6e192a6c6cd7914e6360c525839b1b16290c6bd8a6f1216332c5358d3b14ae19443018c291306261c4178831126a22c46c686b714bd3636046808b1b1e1ab4357852b0382293c51b85c91b19363e046808b0b0a164c2c78a37149e36361a187b9026e1c4c0518a3b06360b426c5cd3b0f52295a6c4c08d01160d3c2e68d569b0f023404586ad0d5e14ac0e08a4f146e17241a78d569b0b0b9c0ed86cc9b071a5c6bd87f514dd36061c28d7914e6180c3e14d7f870a1f0a6bec3910f8535ee69d8cde99971a5c69d8a570fe2332a6bccd3b121601c403686330c7a1a3a34bcd3b121601c403686950c521a5a6bbc06d13de047404d80fc9adb263445b82ce931f263c4c889609acf354c5274d57819604da688c09101161bac3798d109a7734ec6ab8a7712161944301879f0f4e29bc52185b31aa6293c6b38a370d6e29cc52f85a91ada1c0c3dc880b066e292c51f81c11aeb0e6c6b9c6af1ae31f0c6b7cc1f126935b65398a5f14d614ac3568935105e260c6b5c7bf0e76298a6b4c7b9067a205a6b3c08d011603cc6b2c3430269355e485807100da18cc31e86929a77242c301808d0116014402686770d02192c6ab8d3b1486359451b85b501e604bc0608d389acb34ec5218a6b0cee297c32887e914de16ac6b28a4f0df2358449b883112e61ebc1958d3c9a771e8c69d4d6593de269c5fb8d6381f2002a6b0c52b0b4e1ab26afc1390bd935760518d32906b20d449d4d5b818e0b9a6acc08d01160c14189832b148628dc07985b50269355e02680510cee1a043f5864a9a7f03cc6444d338886158a68cc1e70d99242e028804d1a66242c33b86810c8d242e69f890b1a3229aa6aac37d148d1f2e048808f0f961e72485c6b71a66297c53b8a530ca2180c4858a4f1aa622ba485c59b1a8e24d4417890b0a96115453148e991d201aa6a9c0910116354623a87090b7a12ca6a7c5bd0f7135362cf8d4b83821aba6a4c0b505a5351e2cd8d458a561ab245cc9751171350e0f382cf180a2f9a6a0c0f3067604d269fcd3300a20134327866f0c9934f63f78a4a906b349441a896a9a7327bc4d3800a9a67295c6998cca988b31144b94d3380e201b4028804d0d6e1a543f4864e9a37079c16b4d158066079c63d4d13854e0862688c4b5149d343605180b519070b8c51f47c7854e1e12210c4550a95020621087c70baa28dc5338d2f0fd229cc3988080884334bc3f88d2f14ce29ac39587e9084229ca632c08f0116313e1a083c097371fa453947c78f8e293a4f5cd110f39251e63286cc8f8f299c2c281950f8e294c6868d0f14d634bc533872b0b9a28dc3f4808090670d0417f47c788aa153c4878833128e34743684483832a299c2c280a3090628dc3e38a731286294c4f585d5149e11542a7890f1066251c68d86d093d729bc0ca8483146e250c52980a30b0a332c52b85bf149e1bcc22a8c5c93470e143e847c78e621f1c52989438b9a16d4420ccdf14dd1f1e2c287c714de210452f85d11a26293a420c5850c3232f43df481f906224342a647c78b0a2e6c2ea8a5f149e186422a8c830a99120e05181950b0a1f1c6998c4f14e6))) (q (q (ReplayFast.packedGroup 6 0x216c04c406b90aa01aa423c85300d5012e425804a908b2114025482b908e012a002c82b000920a64148004904b20940024d438dee350a67ec73b19f936ce0178db2979f00bc5e74da78676369a5edc02f17b5039e01180e6855b021c15642ab810e0aaa0e1c0850385071604281c48177004405d40bd802202f2154c087055107ae00981ea83db004c0f640e9804603a2072c02301c907e601281f883f700940fd446f804e11ba236c02708d9116e00a845a88b3005422c445d802a1172296c0890a5900de0078036806b003c01a4531811214c2297c0890a5d00e600780388173004405c41f584c207d2705c34918ed38160478e049937007464d45438122150a23cc02f08f1118e00e8462808300a402045458122151229ec0910a79150604885408a7f024429f40cf8032033a069c01901a5034600c80d08583023c16042bf811e0afa162c08f05890b1e04782c6839b02340e6403d805200f20e9c08d03a500fe014803e97bf092c5ef40fd805603f207fc02b01fd040e0158102820300ac0804205805a0812082c02b0209035e00c80d68587023c16141d1811a0742232c01d08c9118600e84609c13006c0fa41f1803607c20f9c01b03e5073e04681ce81ab006406a4e0789c2131a1e5c01d0795381612f82c29c07070418e84269c03061c3278dd980ba0f3a6ebcdd707e62b641fb8dd892af25a44ab4dff88ea16dc25548b192ea22c24a9c98512a537f63d38ad89bf706a41be484d909a01aa6fcc265048537de2478491087a11726fac61f07461f0a6f9c0b107460b42424c04b125e21226f8c72d0f8137be3048b309bdb1acc4b3c96712d224e26f5c7a9165d373e6e78782919323240354821904200126f4c6091b01379e15488238096208c45448e392de238a6f2c0a305a1378e3958b3681ab02740bb80d49bc318243df4ddf8f522b626eec26106f5376e3aa87e69baf335c56c8dd71bb31e9c59f4dd799ae2b643fa87a31675375634087e6839f06740ba81ce9ba714dc2574dd18f0a373e3e0874f983e258a3a6c74d00ba1d3a6e6c20105f5372e37887c69b930fa41b74dc79b861e9c6e2c7a9169d370e56d8dc18f4a2baa6dfcad31b7b1ea45794dbb8f421e8c56d4db980b601643a84415835606bc5f04413882a01e42094db7930e24dc30f87c302d21aba6dac2a707b210926d9c4790a16145c3ce4bcf880a2f3a6d8c28f0485190e321864100bd36be02d805d078d36b60d784169b57161c2a54da985ca0b840c180d09b4f0fec07782fc9b272bec1c68b109967166c6594c4b805a312a6c4c019003a158a6b3c59b0841356613483c69aab31341684d0f8b661582686ca2b00fd33fe0d58582909b25f44264cc996b2172458f4cc3803200742b24cbf8fce0fdc40d4cb58c9a29bc3e5c7a10f9531962a58c0f0d9d27be203830293071cc43df4945854e1e32486c73b08aa23b63df886f98ae152a418c97512191a5e3c18cff12c519363e5864d0c06299c34b88310dd61c2c381870914c628ec5358a4f0e5621bc316863314be294c2c78cb490df1cac53986eb0f96193430187bf130e26244c1897512d226144a2886f11da259c49a86cb0d9a110c22a81e714a628fc3148d8914be158c51b858f0a56351469280a30066083408b856b091d20c63e58d0f14ce1a5c6648a7314d61cb43e5864d0c0627bc529862914be1ee41828d2f10621fd45238a4b071a1f144c1898511a2359c6c98a4318ca0d0c51d8a37054e340a4f7ccc900a21f2c02685471aaa193a34bc7cb0c9a1a5c4f78a63090632fc040864d0c66294c046808b0f9e1ed40968d0d146d32fe02887cb009a180c65f8a6314e6299c68e81950b92293c6618cfd8dde1efc3db86cc999f25d44a24cc99a621f2e52b86970c9a1f2c2c189ef80e201446cb8d388f97295c6678a6f199216f452785850c9a27bc3168a5f08ce1f2c5358a6714c614ac67e86ef0e56122c61e86ca9993333c53789ef0fd2295c34b8ccf14de19342be8d2101f227bc2bd87cf1ab20bd46644da592ea21ba6acc06d009a01c40288d59103a0dec0ab49ef93de333c5378a57009a01442d985b90c9d368620887e69b270f4c3fa8a4a93df19346c9869714ae15f44f780ed1a7127be2be806d13de01c402880fd1b2e15f26c9ca57199e29bc34b8da10b72364a6d1c39b016a0c746708cba9b43295c6678a6f0d2e0134028864f1b222f826cfc1571039367624789871b3725d44764ccf94ae333c6634d958b622e9a6acc06f009e090a69dc3131a751f2e36b86e10f95333e6ca8a6b0fd635646ca8cce9ab3365453587671ab1365e04f881c9ab31a5c6ca8a6b14e6297c02680510c9e365c6ac8971130a260c30187e70ff2292c6148a47080e336a6cbcd9514d61bac67d4d598f46290c3b387e707fa292c6ac87af0b0a169c5d38a4e9b2b19343018d951b2e18cc2d88a73149e1be45338d81130e25d44a2894314c5365e6cb8cda9b331d5c5334d3d9a7a29da6cbc64d14a6365434b807100a2365c2df8a4f0df220740798c851a720bfc0aa8a63060a0cec19a833f148e292c51f8a3b070e350a6cbc64d1b2e18b46ca87ab0d2e177c23a8d910b05365e6ca804d00a232fa6caccdb0d2e364e2be8d9181f234e26c7c4550aa533fe4c28cfe9843027c1be493b83821ad2326c04d00a224ec323864d115f) (ReplayFast.packedGroup 6 0x39bc504484f85a20dbc1b680af0326213a67ac38f19e93c164028b14849f0e4c3e0824f06d93c0e1ec8f01871a3bfe0e084269dfb28fc004891e9bdf18646f74efb830204da77cc625105624a277bc8a506dd3bd64c5890b0d5d3a3e30e8e8e9de714843594ef18b6617345434eef81e604ca776c0b705a93bae2e08e989dd302bc2a6444b909a112c5d04ee795921d5c5654ee58166046a225cce708962082771cb630eae2d82770c6171d491aa645a8c35182622cc47780b50b3e00cc22a842119261aa42484edf909a2e84428882519ce185c2254edd870e3b1276dcb1907a62baa488c9110a993b660798c689daf3b542c1867f1d7531a62df8c689dab11dc75d4ed38106021c10d428184f60a04109444b8896152a768c4550da53b3e5a48ecd8eae2d1a765cb6d0eae2daa764cb110eae2c4a763c7850f060a747214ec5816a380c761cc4305a13b061c381b9084d3afe1c78ebd816e0b4275dc00900593ae601984909d6f079c369492b809624ac313484f84fa213a75ac5111c0d185e30d861710853ace47788709d631154418854a9d5f02d46068ea49d5b185c7474eab8dee2f9a754cd4715213a9e29585a90d593a962cf8cd49d4710f42374ea18e563a7e29587570f053a7661d8c410d9e35741694e9b8b6a3a66079857c9d2f0e1c1684e958a3a1ab2749c5b50ab93a463038e8f8a4a1ab2746c2a708493a2e07982fc9d13078c16741fb843608640ea81fa9d0f0a9c4ce4e85960a0cf456b4e8396ea14ac5924e8198da152a73fc8c1124632c41b64e7d9cfa2ccc2c48b209cfb161c2c78b1a9cf714845da4e79854e0c6c2124e778f522b921f6c2a71a490fae1f683eb176920a605d882910c139d641182ac9cb707941c482a10472396a739c0d905f939c60a28bb090bf217c4224e6f8a56123a736c089010a1aca735cb5f168a194c5a94a5b94b6002446f4e69910e254465887209ccf1e945604e65967e398e3d28b2e9cc31e945a04e5f96e639763d28b449cb71cd412e4e598c2e115c2a54e579586194c5604e5596662cc43298b2e9ca7394c18b8323156d394e54c830d153539461c389a69c9b39347278b510cca2d0a727c6570cba2d02726cb69169e194c5ae4e4b96ca18245ac4e498a1a14542594e4787a60e342124e45953e1bc45894e438a52148c5da44a38946129c3ce4e41927a38fe3d189689c7b03341dd82e29c7738ec54d832d14f938ee18c831714f138e6571873115c138de0d481589c6b0cb4019821a9c672da43048b5c9c632dcc37a8ab49c5f1bd46224e2d805e00ac2bf4e2b835a040a714c7a714f9389e28685429c4b14442654e2383821ac2710cb610c122d521f4c3d907d22b5270ece1d1c3f2dec3988b729c3b1b2c5b94e1b8906298a70cc7a715a5385e36588fc946728cc5ba873116d938562958033091d384e03c86948d23006c00c82e48d1b1a4403d868c9c2301dc03986949c1f383c70885a70b5a2a2a708cb210b562a0a707cb65152616a45944e0d88be12b2507c591141d381637886fb16dd01060458040985f30bc54d831114f130be193830f14f928ce396873b16d528be2c986ae94572b844fd8ab68b2316445a185991515289e2b181850ab9288e07c82fc8b2316442d58a86943f237c304894e943735f450bc7bf14271cec5634a0f96ca2d2c2c98a9294170e4439d89fb140f31643e04a0380b6055a4ffca7b06862ada4fdc1e717d127de5708343151927ce06389ed85ca0b8c4f2c26b03e127362e48c7e934f0c6c0f382ce93430f4c1878424933b0704193842c93230794366446b8b0e11aa4a1c6ed1285002e4ee800a92fb27244be4975938a25d24b7c9bd12dd25a64da896892bb27944ae494f93a2253a49ec9e1127924be4f4892e924b276449249219382248248fc9b1123d23fe4d488fe91fb275447e48fb935a23ea47bc9b911ed237e4e688de930b0fcc617407f934e01fa46ec9a511b900a600b8028803f267c00f48cd801a23320fac01b03e925fe1418e048083005c020403d802e00f201fc017007d00de0418036806b020c01a4039810600e201bc021006d00d601080348073008401c407f934201fa004c00900fd002e513800a92fb284c0054975941e002a4b7ca07001525a64ff800a92bb28bc005494f9436002a49eca2b001524be519800a924b288c00549219416002a48fc9fb001523fe4f9800a91fb287c00548fb93ee002a47bca030015237e50b800a91bb27b4005407580ea002a039c073001500be017800a805b00b400540298052002a00fc01f001523364ce800a80ef01dc005402b8056002a025c8cd009501ae497806a800b24bc002484792ba211a415c95d105520a64ae8828904b25bc41248db92de253a446c96f1119219e4b7886690bf25bc42f483f92de20fa462c97f11ed22864bf88a0913f25f444f486392fa218a220c975088102664ba80989103261444048bf930a2482452c985117d21664c88858910f264448f419b91b6066a0b9c8db02e5212e46d884a910b236c462487591b621d243fc93d10fd216e49e885a90a724f44294883927a249226ec96909b909764b4825c89bb23f426e488191f6137243fc8ff09b9110646e844090b7237c220425d914a09720cdc88703352166441819a90ab22140cd4173910205ca429c87f02e5026642c80989097)) (q (ReplayFast.packedGroup 6 0x26d43d187a713c227a482c89b50f46278400387a713d236c44d8801900360b941a688fb069e23fc3f989d105ce0e1481a89bd054e26744688c1f0fd2257480e87c2a0db006400d906b87660b9a80fc60f0f853f56307854c9b6326d46d88fd4a0270a9c295878a9d130e5c7445011872e0b3c805c251084938de30c8d7c9b63404c4d489b5000e407c6d89013135203c400b8019025e014c81a900b1c6d403e0978e379f9a15f26d8c9b52022404c4d48007136a407c80989a9206a402c0298db10d1201fc003868111be38dc32889d1136a0b244de89a5133e007400c800d201e158c4e286050f4627841ab88fb13b2275483589b907a60e1c73f88b11ca141ae02a805308120df47a7c7e9079d36c66d8906b136900d67a78034a0d71e8c3f489e09b6340d4805805303a2404c4d489b505920154003895d079e36c4835901f8b82407a835d0352016404c4d489b50032005c003900f025e036480f9035137a0e6c80589d1202626a44da800720a20d5c4e288fb0c3232ec1838987131a22c445c8837059e0824178500ba01627a44da87a320d536c681a89bd136a015400383d107a623dc1bd8db10fcd41ae3f989e0a0d3234460f8cbaa0cf0e6c212506584860e0275ec3991d7933c618383d319e1418e0cf8104a0c31c2c3dc5013936a001c809901ea0bf08b44d6505583aa2ec280bc7eb13d1404e4da9035137a0c1c003901313a2405c4ae905d20aa25d282ec39b016a18642cf8910a0ab41544da505b8d6a14ac82cc7f113b9407680e89d0a0af196c7795055a0a23f52829cc3511ad405e80b89b4a0a316cc6c45013a02626d2827c7ff12b941364c38cbaa0971cec3e44d8f8b46363a354c0b50d5141260f38cfca08f079c75550458eae2f62821c7611099410604b81469ec70e847b1503f803a005c29d85b7096940f600e8019207718cc2b248c79056231a7b7c00712ea17147b750398c421efa81ad035201627a2217c2e5085e0b9a81bc43f098140d64da80070fea407a819c6870bf140c601c81169f3b02d47ce502f8d2226c2816c7f513c140ae287807e9d830f5c7605029885605a421250278b7e15f2812c1ff20470ad414b50218ca63512801c79f2005407e3d1893ca03b001c3018619198625d280dc1bd0d6940663cf893ca02f1fa4808501591e2235a809c7f320231e9c4f4500f80a6006400b81370266403607881d0a0171e9c4da500983ce2f9a354c1e70d520b4a803c055002e006c1168231050a0b0a802c7091e4d400e3f789e8a0031bac003880d101226f4005873b1752261c3858fff9f6623ea777c019002e3bba7fec5bd08ea12c2503ca0705a13fee4c387c09ff30a9c4d04ff783ce1bc41538f7111a610927fac13702663fce0cf81d09e4f007400b805709623c9c25a4ff18b0e3fbe0e08cd51fdb31b43574feb88aa3fa60f38c649fcf1fa44ae4fe58fea25ba7f1c1c11fc30e6c35a8d6f0f913f7e7b08d449fbb11546324fdb8e76002a7ecc7130f713f5e22b844f17613f563d489c89fa71e944e44fd18a2217fa7e7cf4d084d3f360d181d09f9716bc2b04fc983d21b327e3c34f1f8b032c1714fc380b601643a94fc18e1e12d27dfc3c3078a017a7dec53b09653eee13283809f73079c55a4fb786fa098c1c14fb586fa0e041468df89f67079c7b84f8d9f1a1b2a7d8c6f10eae1b2c7d7cdcb1f5b30ec4b14f578a5a3d5c4814fab873e06ec2164fa9866e2fbc17d809b080a03fa7d3c337066a283a7d2c40706f5116626784589f47297c004894e975f07845d74fa187421d1c3e04f9f866e0bea281c0271086140a7cec3910c1e24427cdc6891f331dc43f34f97834a03f2281c5031f2b06645d04f9384020d0411640a7814e0b425f1ce3d17c53e4600c801d0acd3e3e2d6859716953e36221855c9f170224041849114993e2604d80ce9f0f1bb45554f85901a2c2a7c1c80d14913e0639d87829eff260444385ea910b22144c64f7d853e109265cc31d19713dee24b84609ef318a42b04f778de23dd60f38d7a9ee719e433a8eba9ee3333c3664f6f803200744e2863d0acd350631e85608397072c2dd8d409edb258c3c14f6b8436085c13b82ac9ddb0e3c776460d8c1a152a7b4c32306362c525d3c5b7174d3d9e38187b89e530c9c7814ea38b523a8a471c52b0b523a9c74786b30c3e3ca222ec45d11c621127b2c2a30f193d8e3a187c09ec335bc3df4f5f8c06268a7aec327038210aa7adc55d1eb313842304f579322210a7aacf090ac93bfe1ec8efe9ea735bc3584f519dea35f27a7c83f10893d3641b893e9e9706fc0b786ae9e93028c2b24f478b6215727a2c84511c637da7a1c5b50ac13d0631985609e1b3c340e24f3f8a562a8279ecc591af93cee2c287b89e730a8c3a187849e6f182479acd7d1ade1ab2721c0891c853b7618e8edc9e67175463f4d6581e617046b24f318b7a2e9a797c88712653cb61ec8e79870e39e2795c6b31d223ca60db8bb49e4f142c2a04f259a1e3c242fe4f0f9e1e17e2791c80115d13c862958f149e2f182c78b4f1f87b23c761c38e029e3714543494f198b1e14ac6a2816b0d653c5e09f85ec9e2b1bf475c4f1380661232788cf090bfd3c3e0d485fe9e1b211c44544d58d6613543574f0b88863ae2784c177013a033a783c8a511a13a8e019848f1d461242737c0270042) (ReplayFast.packedGroup 6 0x269400e8017001a001c62082d31d7a078463c845708aa113c421892101b620f4386897d007211d408d84b1038216dc4e840db934a267c0068ce710862ecc41e80db2061400e1cb81e905ad3ffe341857c9fcf001c301863d21293e4635786030f6a3e42464c8c907e13f4e0a183d703353c9e61d8be69ddf0e1c4d88019003636c61c282e6998703ec18149e1924216c46c442df874602c416b407f80fe26d416f89e907fa001c66187f5127a426c4b88c1f13aa1fe43fd800b0e7641c216fc2df00fe36c43cf89e10e12203479385bd1fa536c603f879f10162782661c07f000e25743f789e9100240624e2c60319851a46301856485bf270403f82df13c2202c003807f10022574348891f13aa423447d800b101a079c80e8cfc85bf01fc847902f13820b7c81689d50de61ebc4b88c3b00fe079c36689d5000e2764398880512b90b7e4ea807f000e002c16f873b1389358e22486ce938b001c34ed00312b90b7e00389d50de640b43d7897118761a4468c891e80ff006400d807f13823bbc7f3407f937a001c34e893d1ac601fc005900711f640b44ea86ed0f5e25dc6059077000e002c15389d50dda007400b8475095e14743c6872b124901fe03f89b9137a001c348891f070e1a7449e89d51b62271481689b51dde248416f900921360bf417d89711882394416889ad016a07f47ff89a8a013001c34e893d20ea420c4da42df9ac6001c34e893d003a005c29b84af08e241da03fcd63003a006400b80070036402416f891f202e25f47778921207e2744827807f0a6e11c4257504f800e1a7449e8db1138a26f481689b521360bf44bc8c35209d01fe4da8405080601fa777cd63000e1a7449e8db1138a40b44ea89b5002e006c37987af12e230ec77789ad040208b280bc0070d3a1e8449e5009a012405c003869d2031413e4da800701b203cc84088fea097070408a5009800e1a7449e900920e940ae39889d8a013001c4ae869d127a36c44e289b5080e1fdc84d89d112e218646bfcc1f1afd3ffe077807e9ac7006c00c8d631fcf0b944d84d63a05a001c34e893d0dd61ebc4b88c3b1b6227146b189dd1fce1c1c4d64fe78dd6001c777870512413bbe80489d49ac740b4003869d127a1bac3d78977184e25c462089d5137a26d46b188fb03ce0a9c728821311ee07dc17d840720e9358e3bb89b500aa005c00d908a8d3b001c34e89d1209e1a744e880070d22247c4de89d51012400400590071ac61bc447d4d6393aa001c39d8bab130e42347ff469d800e1a4448f89d51b6227144de86990d3a27a477789a920e6358c2ea89c9138211543f4895d073618646d58831130e412c82c4eef8d3a27a40038691123e36c44e289bd205a41747f34d6380a6006400b8ff490e31c24257469d9fa6001c777895d0ffa002c348891f136a36c44e289bd205a41cc47f80b503821a7449b893f1b4a20dc08a80d905fa0f4421582a721211a764de800720e623fc0e08eef12ba1ff4005801d002e424c34e905b0d651a764da80071dde25746d889c50c0a237c30189bd20e623fc0e08691123e02d43fe902d0ca21a742fe85f91ac621c446a81151e3e036447b82fd0b06054c201902a9ac7001c83988ff001627544778d630b7a1ec44e0900708aa1bbc75c88faa127007400b80070d6a416e28e852b124216f438484b49ddf001c348891f1b6227144de902d0f4a25f4839905d11fd36c67778db113d241447e94db1800e3bbc84988ff137a1fcc7f389d1203a36242e489c120b636c482c505b8382262c485905a9ddf007400c8eef213216bc2b15099800e41dc49e505f87c62ed2777c007127a3bbc47f89bd13a2417c83b80070d22247c81689d5136a0bf417f83d1213a25741cd8e0311a630cc3d786f5040226b282fc9d1000e3bbc47f8691123e26f481689d5136a005c00d87a112fa42641e882f9213a25741cd8e0311a630cc3d786eb0dea417a84ec3d1205a27544da8007207a362466188df0b62180c4e086f30f5e31144bd8657106e27a478e840711ed426600386911dde27443d0897d11fe26f40e0909b12f2242c84c895d207a362466188df0b62180c4e086af0d6a195c29589e90fd6277284cc007123e42644de509ba05a27544da87af0dea37344d6509987362754003909792e2307c41389249ddf3bbc2da90769ddf26d47779076a12b32ec4ae50938b9a3622839d093136940b6182800720e62784348891f205a23fc1909090a05b40b44f4907313c20c144da80070f4a25f4849c5c11ddd40b6003830520e62784348891f205a26f418d9091a11a26b2816d073205942364da801700363e4e3858f92a0e70c144da8055002e006c8489073135a0804113822d050e1c1c84682c2a12326d418280071b9a0bf447d832d13521e84079897ca11f26b4846c9b50f3e27a41fe8dcca11708046e6822721130a1c161478f8f1e1f9a843c33b01e63152842c0f30b7630fa841c40d081e01fa840c1c1016a045283fc2a70736374283ec2a7084a41ee3e09079983e234283bc7a1139141d63cf89e884130b244bd883712e231044de800711f61eac4da81f720ea0f441045075936a0bec18180f306c1082620389b9070e08246775073860a0c8c8175071a03a1efa13fc27f04ee109227bc4f70a6141be35a84f90a5d40d62238bb09b63001c6c08924936b)))) (q (q (ReplayFast.packedGroup 6 0x3474476500794c6401c8158a4f0dde11543658bbb1312299c8168a5f1a42366453b87e914e640be30c8d80a05b298c803902b149e299c37784550d962eec4c487ff101a1fcc5398a4b14ee3ec45d48a3b1ee628fa815c0510a8e407623280910116405e25a86d7095940263778cd0a00f298c3958a66a00b05542ff4d218a5611543c18fad0d95347e5dd89890f7d291e027806f048632d41c28051148e29cc3e88d1f0ea1291e1c2839b0722292c523837b07ee0fcc69050018736281a7fec137026a026c0824fe781961582656c6f703ce32b47284fd187660dea7dfc72b0e3d26861e989a11e0e0db27cac8310a9d3e4617083b1875e0ec402f4f738e16301a7b7c34d069e00f279ec58d19a933463958cd09ddf1a0c0a885fc9dc316cc2ae4ed789de061c02f4ed58a761c1423a85b71bfe3b5476b8465079613b47708eef1b6219e4362819f0b013bbe3b486750a353b863b586e9050a1e7276bc5b71daa2fdc4b4809b0ac13b56382853b1bfe326c75dc6b71b2938b666786ce9c231d1467441699d1e1ab4357852102d22ed26d8ca43001225a26d4cd9517ee06b407e4d89802a004c3694d359fa217f268ac587016e31e4662cc6d0a99325651b800911fd31e60df861b0d5d30e60c180ce97c70a945da4007800e2f8a5fdc0071f7d2f360038f72976f001c76a4bb1800e3aea5d7c0071dad01d60038074973b001c7084073800e01ca015c007005501de0038076805b001c016402f800e00ba4f4c0071c59190e003864293c3001c6d449dd800e30e21dfc007077d27660038bb693ab001c5e6405f800e017a4e8c0b50382400c08d8ee1107a00e24e4c8e108b5271627684609383110c36549bd8b9604ba4dcc269058526d614c822a8fcb1f942c149b189f23e524d4c79f125d269617182e7069a07c23e4c7a7125d1af632e86ac8d3b0e6c3e4420988ae113c5d7401d83ca077c5d8401b86720fcc6e6401983c20b4a00bc0df0229003605a8bfa800f26d4003800d0b0a005c4d88019066e0cd449e88ff0b4a36244ba4019a05e005e0068585136a007400c8017000e006c104893d0b4216942ce858b124226a44e8897d01e604bc23a85810d7a12b2104c01b001a1a7410489d08d3b26d4003859f0b0e26a44be834320e5082600685850412275400387b90ffe40044ae4209803600344da8007068623fc2d1858d124226944be410f821e10b200dc00712ea006c006407f9e7a2fa200dc5851b1100364da800700fe00344d48343127a41d400389d5136a01fc00689a9066a247c19f88fb067626f41a1893d205a1bd43d78971183e006c4ee87eb12ba0e6c81587c08037001c4ea89b500fe00344d48335123e0cfc47d81e7067626f41a1893d205a1bd43d78977184e0a9c109820920ed003603f89b5001a26c40038337127a41d403f89b5001a26c419889bd0d3a07044e887ed00351a7603f89b5001a26c419889bd003641b44dc8eef205a001c19b893d13aa0ccc47d86f50f5e25ec41b8427085a0f6415389e913ba1fac00dc00d1362006400d8db10d39267e5ce87ae8d3b001c4ae902d00fe26d400689b1066e24f44ea833311f61bd484b87ae80af00cc75c84f70919014e3a3839d0f810036003800d12ea2754816869d133e2574029889718662784003897513aa42347b788fb0ffa002c3788d15124217248024055834a03fa029c937000e00344ba869d133e257481e88df00fe27041c2838711ee014c8288f6f1392274432981c11f21014e0038107001a25d44cf895d130e234c81e841d059226d403f805306c2080402b89d10382015440c840718a60c0c0d2815880ab26d4100902d00aa005c00d870704560a6415b842b0486331202bc05500ae3f9c69a49c193aa27644c388d3000e00344ba81070d3a267c4ae841d059201fc816801918f2002c64a893d06c226b44b88979187630d468489c113a23f9c7e59076938326d4100893711a6001c0068975205a005c00d81c11c0610b41e88299060608ac06c870d0232270424289c50d693256003908d1ede23ec74389d098f3001c00689750d3a267c4ae87fd11a6001c0068975020e267c4ae841d059226d403f902d002e006c1b082010e0e08ac14c842d0382200c4e8499f933e31e44c38ba898f3267c4ea902d000e30cc63c89e1927a1ebc3d086f313c225f263cc9d5000e423447d8fb3192a17246c44c118de23eca4d6c6ed0f5d1a76003807f136a25bc19e893d0d3a40b4003807f136a0cf449e89d5067223ec37a87af12e230ec0f386cd133f001c4ea8731124900364ea807f205a26d4003800d12de0cf419c893d11f61bd406dc7af12e23104654400d816a2754164810700fe40b400e8017000e10740068397200622cc6208bbb11a225c406d88fb06c20a844ce8bfb13a224842e78709096a14ec4d6800a801b02d44ea902d001a079c60680b5133e153a5fdc4551822411a4cfc00d083a01fc1648107040e0d843da80b513aa40b400681e7083a01fc1648107040e0d84003845512421c2416988b31776007400b84b5135a277429d89d120ba267a4d6c9d5000e1bc47ba8924934b1c2400e80171ff9267e3fe895c801b40b44d680db12e225e461a800c81b7001c4da807f068224f4100902d13aa1ebc3d086eb0dda1bcc4be879f13ba248423a8bfb13d100364d680b513aa) (q (ReplayFast.packedGroup 6 0xd3c3dc502b80660c9c10d501d92ca251280bc40705f53dd6079833505fd3a7e37e8e9e9e1720c44c387be9de70e445034e1b816a0c2c1684d99871a3fe26c8c0cb06960b926b6c39b1ad936361c887c09b07343c04d8be09af717346b5c3570f71354e0518c35023534f66cd8f0b1dc134ee1ab90609a73302c4a24d31871a01b4697d0791ff1231e1d987d0874b231c1d24d1d8b961582688c0cb05cd342e1cd8fb31ff53416604854a99f7027c2fe4c01980226b2679c427085a09e41554ced884e10b4421827911520aaa675c7130969339639d87be99bf0cdc4f64cdb98761b3a663c38518a532de22a861918f932d641588610179320e30c842098f707543664be387fa32925e4c0a3070a0b8a5cdc5ab135929de3da82fc94e71bdc019832703820a9c29586b3126e24e444b8d9b1816086c75c86c91a4929be2e68f6694d7095412d842c94cf19847794a63908620f401b4a5f8c0a108252bc86d0235294e18e905c949f1cc441386cd070a076c1704a478e7e339a521c4611dc128ee41182aa946f178c38f49439bca343a457c39f0c461f0a3e5c62108a2152a27cc3430f71120e14f8be288471d0c1528784832b02d416b40918dfa0236019832718f5022e65d806f98ae3f52036c38d0f8101461ce8424809f13e42838782809b0134537804f14e606540268a6f009e29cc52f8ced009a29bc2418a530b3a298c0378a4f00da0144232808b1a22299c0278a730e56334c2958949177630ec485897712c61acc3d780710f3e34f2038c4231a4901be045805109064072036c08b00a201c42638d39196a01345378091011a01bc03686510d8a17e452f8a5b0ca6295c2be80f919b5022e045804f115e29ca0cac79f0f95022e70d848314a6298c0268a6f011a022c037806d00e229dc51b894314d62e6c0ca812d0f461e845218a57067e0cd476c8a3b1dfa293c5238d42832b065469c4b9b9a72013c539804d14de023404583051a7604b40758a429287298c70d8585009a29bc046808b12862eec4bb87a30f4226b45218a57060a03cc0964a778b0a0144241846514c6013453780910116041c2ed85df08ea34142578a3b0e0a0cb453589ad1792250a525c2e50136278251fc1b70d5d1f2e3f68a76890732d43e5856100a2120c230804d14de1e8452b8d3901362fda3e5c051090611840268ce514dd120e65a856514c6120c2ae404f809a29bc3e5804e933f05541c0410b8e621b32027c04d14de337c0268a6f0216013c2be87a31b22290a0cac04d14de03b466f408f8e8a1efa027c7bb009e298c2c2804d14de299c70d81950e621b345dd897713121ebc4138305070a291c641404f94c601345378091011e022c02780510dd61bb437986f514d6293c51d8cfb133e1e7437186e1045e08ac2578e0908ca0d142e18814821701345378cc70f76042c4cfc04f00a21d4a420c0c10bb9042e0268a6f1736042c5358a3f0dd633ac42087f714be169c3fc8a4b0e0e299c5318a3b0e620ca44cf4841996e2102675cb9b021629ac51f8705149d311e481852e82170244045810b0aba294c6239017149d311e623806f00da01c430c860f14be19cc52d410b809a29bc0858a4f188e337c65bc06f00da01c4340867714b6182452f4c47809a29bc3288d6b1316242c6b087a114be19dc52b410b809a29bc66f85850ca201345378091011601bc03680711e8e1a0433b85bf0ae6294c52d8a5f146e12bc30c86eb14c61cec3df8987131620c4619890b1faa1ebc08586ae973701bc036807100a22104340867714b6297c5cd8a6b196e311c2d88464996f01442304c478c12110c6238a6318fb1cec68f86ca973721040288a3f08ca11842d884970ac236342bf4841809a210251fc091011e1f7c3ce49eb8c321932026c04d14c5193639688ec8103183c3df404d947e0204535804d0b0a1934048808b00a21c0c70d819519f627ac6758a770dc2294c23284af149e34bc22a8a570b72297c6858c650c3229ca51fc04d00a22e6c2e48461147d2e6e0288465147f1bac0408a6b009a023c04589eb0dc61b8465b8a3b0f6a08ba4f5c091011e013c02889ea81030134048808f011601445cd86eb0dde1bc45278a3b1aa617542e48a57146e294c23284af01021b9405a822f069a28fa5cdcd1d14ae31f451f804d009e299c70d89a5070a34bc6798bbb1312209c5cd4d1d98fa28fc026804f0b7a16cc2dc8a4f14a6297c5338e1b19e61cac4d28bbb1a420e144c48d99104e2e6c53b4c7d809a31f4679ca67032a35ea63ec04d0c9a014463e8ceb14a633cc52785bd0baa295c51b80b5010133ce028864d009a31f46758a531292304c2c2845519e628dc2e085d314ae297c2a586191a6229ca679c0510c9a013463e8ceb14a611544a48c130b0a33ca675c5c908c2159263ece1b009b1934048808f011601bc036804f00e2014468e8a530aba1584051804d14d6298c2308d390e12273453380c709660c1477e8e090dca291c1158a3b0de23dd40f38c7c809b298c4048a5f0fe229dc3fe8a731016193468e8a530aba158402884610e1e1ee41828d391b0629cc525806f00da013c0268071013a03040638a371dfa0f3c0e0839b175233ac803d079084d3f06349857c9a3b024404580510a8e298c232900714d61ff44048fc114e6297c52786190b3611545398a6314ce) (ReplayFast.packedGroup 6 0x1cec22187bf0abe362a8b7c6731682180c3078b2f0d7215828b6c651188a180c304861916822cbc34285ff1c0e15928b1ca8706561eac5a387eb0fda2d145a48a0f168638bc5cd81c10c0625c44bc8c3b186a342408a84430a921594597443b8ca2459c6e690ad0cf61a145a18b41188a18144f98b2e85830b64328915d01fe026c3d08a870f560ff466b833119162a948b38b4d065a42b433d8685141e2d0c5a086090f5e25c44bc8c1f12161f0c357838503660ba421d87f904ce0b0216cd15d01fe026c3d0916522c60b6458483fd0fcd458e8978b1d227e458c23990aca25f1bcc5a242d985b244bc287916d08f144be3d0916522ba2a1c19580ff0136458c58e8d8712e230ec3f38b47168a0bd417c89ed05ca1ba40ed8707225d458e8b287e705ea0be44f687998e1a1ba216cc7a122ca0b6458e879922da146c8b14d8b965e261c2d28d8a8f331e8416c8b1d0f3245b62399163a27e42b23ccc7a105b22c748b2915d150e0cac07f809b0f5644fc8568535141e1ebc4b88c3b168e1f9c5a282f505f20b9437481db0f3244be366872b16913e3e285847885b345748b280ff01360b6417282f50fcd38d63fb8b4885b31e848ae80ff150e0cac6c38979186a25dc61389711876026c0ed8e3505c60b645978be7168938d63d58f8f065603641998aa51c6a00cc15381191692070489742d98f42457407f8b47150e0cac6c38971183e30ec23d809b0f560b648b18b4d0f9e1fb42ee8560a2c7293c5a2515da2ba00ac8b1516b8b8e43d42b0516983b60b928b3c203081a0bea8b2c7710ee642b28b1d15d066a458601682fea2bf30c43d7515d817e03ac19a82ff040227b2361c133025a05d436181d0839307240ad515b880e456617e915781d600aa8aacadf0b5e36ea8a9c4070fcd410e3b19042a2a30cec62a514f84020bfa1ddc3bb0772017a8a6c42518860b3a8a5c343068200f28a4c5b30af5451e38985c9228b0d043dc514386322a041898a7c86330cac18c8ad4a283181422a8e81218d44fe20690eca27b307c45e513b854e3d7289cc03d095944de1c081a702b10eae1d583a900bd44d63e883b7876e0ed402f513389762ed2898c4430acd44be3fb8b42a25b209c3988d78a2570fcc17d500b84ae402a76bc0c11a3901360268ed69edf01347b74f91809a3e425fdc04d17f52f360268bcc976f01345db4baf809a2eba004c04d0011190e0268642979f01345e749dd809a27721dfc04d077d276602689d897b701345ed49d5809a275201ec04d007900fe026803e80bf013402f51298e0a1da4893c4730dd144963d28b86a24701345d88009005e1ba2890c04d0c6a18c402f511f8b6a158a88ec17f1f89001e19a80cb000d446e18e80a6a23309b41734d0d809a1a143438d0ca22f3a24421511589da13bc2b251138af238aa1d8c04d0761001e0268fc505ca001c888c26b221f061c1e6510d84de09b4174510b9e06442683c806ca20f18644c15105809a1c2425784ab0baa00f2881c57b0b0616fc07e51018e5a36043a78782a1ff144c87ec60117fa17e487dc17b216d43e604d80fc9bf706bc6fd50f789a61b2a87ac04d0c7618fc02f50f397de0cdc04d89eca1e318c42ff484b809a002447b413d90862084056813d109543be07c8302a1db1dcc3f350b7834a42da875c17d039943a60d781a70bf9439e238857aa1cb0c6455b50e3873a0a9421250e1853208ba820c5f10bd6064c82050df81ee01ca86ec7a515a1436e2c4890ca1b3054403950d78f4e2b4286ac7a7156d434e22a859b1d02351a868c1b91c85433e3778c7ca19b08cc39050cb81ee054405048c58b7215ea429c619130626244ab8bd917ae26044438c0b130e333c4c5873118fa348c36687830f0a113c0eb824d0a4609d47218ba1114223144108bdf098205140568f17072a1a8c42950c989c6131a863c5870ca61ab2862caf903ce2a72515ca2b1535430e183831b153543060d58410a17f18042fc817b02ad42f602c864ea1772bf439d8af8a17302d477950b7813e055a85acabb156e29ec55c90b386220f4c78050b18e7642be5638cbb161d25ce37784550b3625ca856c04d001200aa6f7cdef1666183c5a850ab89be18042fc817b09d2193a26fc50909be1502854c3cb0c0217e40bd84eb0c9d3fbe2cf8feea14f07f417d504b816a0c7482550a583060f3a851c04d00122572850c4b10966139c232509f850e08ba84ec1e71d5d426e01d822e85270a4c5d8509981f615f284bcad5212b294c53e4bb1809a2ec2849c04d0d1600246d8802d212300ac181508f9bde1efa354c3210d513ec63958fb09c5f0ca47174c458b5631127e4c7351f911926026817700bd1916322805b0c913d5e0448f569a431bbc6904ff786363fda846c73b1ba132de3778cb68d531bdc354401d80260072104c013041138be2d58e2e988b0cac62250578b1e415a744c31b1d113ab62cd8eac9c6b1bfc71a49b1811226c2845c5af1a81116621f84589f2f027c7cb50838962142c25a5081921a2b5a83bc04d001225ba02ac09f00a941d61be8303034a308407f507384022ac2838c343067e2a943d08ab0a0db03040504c4b809a312a82ecb8720b71e945a6505990ea244a828c6191d5d413e30c8daa9a0b1864682503f873640f618382ce9a0306e468050318cae1824356502d8b82))) (q (q (ReplayFast.packedGroup 6 0x43ba7ccc339229d39fe1f9837c9aa703e465aced90676072c8a7804097e7362c17f455f85fe03e449742579b162fda087c72b195d01a63cf87a122ba043c54b8b4f04ae194465a846708ee15cc2bc847513d231445968ab50dfe00cc1968d5307a206bc866917d1632100c2af8b690cde1e7c5ae8b03065a00cc37f85ad012628c453a89e70f461e846c3897112ee25e44bd88a5117e309c4778c35106e1234247832b09a639fc05080a3018e2fcc08d8b3f0376111c0344e7f89a604e40ad83750be6057421f84f519ce23d45d9823d0985157e2d681c1188a361c301897712f223bc61a848d0236110c05185490abe2cfa6a9c57918a22ad41968475165a00cc37f85ad0ae627a41818c1b04062f3458c8bb716d207040d48d870142354c4bc4cb58f3e043c3d08b4f04ae19448ae8a97059239fc0b28ab5125e03e4877857f183607dc1018bcd0b0a2c645b481c1196a2fdc59f8f99001206a434180a116ba028c3028fed0a993e66328867f16ba18147188c44996b2a5c5b481c10b0a0cb459686ff0066361c16c897912f630d441b811b023233e404a8cb49cff1e7c8ae810f152e1e845a78257035e3e64625867516d216ac17c8203175e2d74100803d0a1a0bcc1e88651146229d44f387ab0afe1b6449789ed13e62dec5b98e3101462cfc2ef8605095e1534622844310622c6463283f303b62c0c17083851cfd3e663cf810f04ae3b941e886510f422d3c8ae8a9705921ba4375892f012603e4628857f05fe2ad41828331163244bc5c08705165a361c019897712f6309c41b832b0d7232d65968a971b0e25e44858c350b0a29d44f387ab16d2177c0e08c450a8e046c26a816f196924ae58c8585156a2dcc375865114ea279c54b87ab165a00cc6c3897712f225ec72d8c35121620dc35c8b690d26177c0e08f01188a17842a3811b09aa05bc4954ee5835e146414a8863801224ba298c72b1f5e1b32195d00b0542086a12bc79f22ba043c54b8f990f422d3c8c28477219a2c641958475165a16b423383d1125e03e4628857d156a1bfc01987af12ee25e44bd88ef186a242c41b848d091e110c2699187167e11545b940e983763b92034c03300d2109410c902b04ae4152034c2a70542339c0258863120e03a40348530a30f00cc5188a7513ce16bc0638b690aca07047ae85210c06046408d86af084e0a8414d819702da2ed28c2c79f021e1e845a79179125d460e2218d08a25f2ad419587ab0eee457c8978714a2f303e42c151779b163142897c5b716d143361fd8c4b06620fe485682fe9f331e7c08787a1169e189471acd8b0b0518966c58b9682d71da43b590ac821f043c207862502d5316e44688448c4b03ec181868b0fce136e34580fb0dce160a264c7670fcd05ae087840f031245743d087ab150e271c5088165154a05ac5a687ef1612093c18181f7099219440d4867d0d0e30b45078b4316822bcc26d87eb1691136e0e0832d0df60a9c8af8c450f5e0f548bb44c98dc61f9a160c0b31c8505ae087840f0f4205ac5848c1b049f03d4015416b8f42043c2078165154a457454387ab049e05ac32881a90cfa1a1c5078b431682070430486af126a307c61487c315e60e141be424f8f421d543b38b4716921bec39682a71ba21e141c2838d12c62bcc4a990cd06f505ae087840f0fcd05961998dcc821f45743d082c118b6043c1e88407081a45e47cc8a87138e29545088b0915e645ec628832b09e600f455287ed169a0e340b58e35084a234460f88a5185201b4127836f09b605944158929099211cc58e912f1b0d132626486f51689132633d87710d321ebc6c385850b4a2c7459786250a6a38342f084c90a3538d61538e3482d70e344b8897b183e229441b8c2900da093c1b68425084e05ac26d8275036a2ed28c0c38d0e5a45fe1538dd0a2fb11dc004802ea2f3043c206840707a20b0462d915d0f421eac7cc8a871612283c5a1832b18a22a948af9179169145ee004897ca2f30cac3d08af307a21f843f58b4d071a3c0489e88d311a22d046198c1f114a1ebc614836f0dd6180c09c8d3522453e66087840d05821f843f18e2f08ee160a717d1230dae160a087c2c105fa0ccc182830303ee316c8ae87a11c5e080c5d887710cf6454c8ba8af30fda1fdc5a38a8716122a945a68b490e5a0e3437d82a700da261c4c68897186620dc10c810f0f5d38be16082fd06660c141818c5b22ba0b243d08e2f1f3145de4bb897912f6182c613890b106e084c3598cf91c8538be32881f70f56080c5d884f30d121a1454389c714aa28445848aa5141e2d0c5a081c11c5e1eec3f58b4922be1bec15387af188a25dc4bd860b0c0e309c41b8213085a33e41d2884307ae0f545d04e2f96862c245a686091c5e2d127ccc2c10606080c7cc8bb0a2eb080c5db8582a2e7025407451718716390a8afc5ab0df6457c89d513d871a3c0489e88d089ef123427b8490a2df08bc1168267058545b619990a6a2c737bc3e142c18582362e07c802a93c32784068805903e130de60f8de097e70cb401987af186e045a21dc87513190b66196803317e50b063d082c1168a44bc58e86f50dda2a945a48333040244a48b390ac85830b643f1915d0f422a1c1608b0906560b6432880ff013e026c06c843b06662a948b18b4d22da2d0c8b786b90fee1adc5a28b4918fa) (ReplayFast.packedGroup 6 0x18147524d5381460b4462681149a670e446f84ced8b62439a618c1c107362eac6794bf383fa0c0a51dc563144e033a425c1fd06011f9619f8cb48abf1e8451d80d31aa6157c5978201040e2f8c584831f168e25f45a28cef0fca10348bd884b135a2c7437987af0b5a2a1c19f80eb229d26b63868cc29097354c0698a3b0abe1e841008be31612081c5978b4712fa2d143f2840715e60e1c1e8831f12e225ec62088a5106e0b3c168836f084a076c05181390532028417a80eb0452089c386803e8fcb034c677831f0f421eac18180eb0136459454387e70ca21f945a687ed0fd6283c5a18b490dda26b462289710c0630ec8c185648fcb0c7c3d08a55138e0e6c4138731130e262c4c68a07199e22c4619890b106e02c416781e90c4a1eb43768b490fee2d0c0e084d519d918963d786cb0b0a34ca2afc20101b62fcc3d581c90abe0f4420683fd22fa212c3f286e90c4a00ac375857f00ee25bc60c8c890b0a0c7c1c38fa311fe1ebc6188e028fcb10348be87e49aa701a406987a11582080406d81c9123e2e7e206917d194928ee06980690f421eac2a38b9f15822fcc1008a3a973f034c3d08b9f060a0c7c19282011aa62f8c5844d538402336454080f305fd32968bc868b10952e7e0698201173e1c3466187a117e6081c4be8b47168a33bc8bd840d22ce329418190711612036454380b51aa62d0c3fb87ed16922d3439690009aa716948258a53186a2d344bc87eb135a2d22677c40f01ea0c0a661c771224d2fce386820108ea1ba40e487e5979e1f92312c40f0c492e7e10080d3173e103c1278302973f2e7c3d08b1d17e62c242d08201040e034c661830305f645948388a8701fe02d404f8cef16921be43d7897118820b441c2838718a62bca677c7070dd211e428a87e699871e845f98b090b42034c2038af3070e2d1c5a286f30f5e25c461d8c1f19a2209c5a487eb169932d620780ef06012fce66c80d297cf1cb47794bcf81f645925cfc2010a8e034c3d58a3b81b60724312c40d22fa1894425d1790d120022312c20101b60724206917d005627a417f8583067e19dc2ef455f81b60724206917d080e212c344917911ed11462d285a11505036e2078cc281a71e7c3d08b4f1b16036c034879f15a2034c58c831f0f422d3c2bf8475165a114417f830307a2189462088d112e2157c3d78d870b42169c54b8b3f16d228ec060892e94771bfc84581b3170e26a61cd84268c4b1e843cf8b4f01b615f42bf8451060606bc1e882ff08ea2cb423b806915a2034c58c831f0f5645f44978403050e189458188c1114a0e1c6778c3311a20b440ed8427014606cc37f8a97007e0d846c386eb04551bfe19f8041025d18961e8800908062c0c1c382d1173e0dba228c79f0f422d3c06d857f08ea2cb42be806915a2034c58c831f0f56080c1008bb7179a2ad449781af03522da437f809305fa02842d387af06c2028c4b880c11812310465a8b3e81b701a43cf80d30f422d3c06d84510dca16145688b19063e11d45968ab50dfe1ebc4b88c410ae615dc18182d9160639445b944518f3e1e845a780db08ea2cb42b985770b0a01a456880d316320c7c53a89e7040e08048a78303067e0f4454b82d916060e1c31284251e3a109c5b481bb0b5e2cfc05a82d1115a22d46208839182625c41b6854f0f5e092c13a84510df228ea312c31f0f3e234c61987af0abf1bcc5b942d988ee2f3c20184051c5d036e3cf87a1169e362c2c280690f3e2b440698b19063e1e845a7858316e60b6459685bf17ee2a5c59f855f156a38c406d455f8e1a157a16cc79f0b0a2dcc16c8ab50f422d3c2c1855f0e0e2e04100806915a2034c58c831f0de61ebc4bd883712e2310461d8651146229d44f382ff06060cfc1e88a9720222dec3958d09201224bc366844908a62cfc04981e10b5e2ecc5b48ce7188a05c4701455f84021ba4772830285b301a43cf8ad101a62c6418f86f30f5e25c461d87a1169e1eac10381e705b22f9c0fb8b3f19120d8417f42d980d21e7c56881e706461e845a787af05b225c454b8c3b01e632245f38b3e81a701a43cf8ad10c4a080455a832301a6157c3d08b4f16f624bc5b98e3101f2079c2bf85850f5e25c461d810b100a2e1a312c79f0f422d3c31289a910c60fe47f6909093531e7c3d08b4f17e601dc21990ee8c4b03ec1fd83028abf1e7c3d08b4f025a18920e4c30321de00aa096c3fb07f245f2069c79f0f422d3c06989a901f23fb47cc812d22fa0fec5cb412d80d21e7c5688ab506462e043d08b4f01f22fdc59686f90a8e29d44f39179191215fc3288a970b0a16bc6c3803316d225c44bb89790a563104477890b09221acc3568443037a180c26c812d1e920b4a096c1e303ce3d12069c79f17022cfc06989a90f3e01a456887a1169e03e47cc8ab506461bec0968a970b4a1ebc4b88c4119522dca096c0f91f323fb40508ed9067645446d380410abe04b45d781c8996b28c453a8cb481a71e7c59f8b81146229d40348ad10f422d3c05180d316d216744d4809301f23e6455a83230df61ebc4b88c09188232d62a6854f05a60b440b8820916e50356079914e81a71e7c5c087a1169e01a44038b8701aa034c0798cb481ab03540518b3f15a203e46a98f99152e035c55a83250b4a061437d87af12e230247ea8b5d0cde17f27f6c20307f2)) (q (ReplayFast.packedGroup 6 0x34a6868842a99a72b845728c458e562b8a5c5c7a300d200c420e83770f3e2bac3b98dbb0f56206c437c6770fcd0dde3cf87a300d22bac0188dbb07a20ffc2048ad515a60ddc54d8ae515c225a4571872b01762b7c3f68ae9071a209c83c8b8a86ef0a443cf87a300d22bac3b98dbb06ee01a43d1879f15d61f8c1e883ff08122b4c5708c4515d21fb456f803115ca1bb456a827313fa29044d98dbb0a56169c694845508a6321466987af07160e1c1c4897919ce20ac55b890b125221bc53e81c10d6a1acc31386590caa2132694c7a300d200c457286ed1b7634a44a48bbb11e225dc24587af08ce450c4b48e3f81da160a694c7a300d200c45728d059a122b8a669c5a70f4601a40188ae50dda2b546dd844308aa2b6464287af12e225ec6208837084e070453e886f223e379455b4c8595aa0c7c8a1886f156d31163d1806900622b943768ad51b761eac3dd838d10361cec03689871302333c3658ba710722b5c1b6836f0f4601a40188ae50df204e44fe8a4113661cec22a8453089201b456c8987199e1b3412681d71802305c56e4c01827e39c25c5c3291d1921be22184550f5b2b643ccc0cb223d0dde56b818d88ea1e6205dc6ed06520a9c8af8a7d01da31a456b85a718023492018c79f0f4601a457580310ff22b52018c79f0f4601a45758dbb017600c40c686510cee1a040b68adf15ba07fc3f58a9b15d2182403487a315c225a45718e391306342c4c08ab7110e0dda0c6c0bb0f3e1e8c0348aeb0ece06343f38625852208122c8c0691b7630cc3d785850af506363d18069017636ec0c6896901ee32120c6c0bb00d207fc3d1879f15d61fac5748031031a2b846dd917d12d22b8c71c85830af6026c2c287af12e230ec60f810b0f822ea40ed838505ce2ada018c0bb031a01a43d18ae11b761e7c57587670dd61eb437a86f315362b5c0ff84751daa25a456f8ae309722b640b687eb0b062ba406c80ed01ee441c53e8bb1130e070429b8da50232146c018855f879612ba0b6c68b02d912e66ca8bf70d161a2485640bb8f4601a43cf8aeb097201a43d180bb156e06345708dbb0f3e2bac3b38e3907362ea450389870146333c4588c33134e2a6c38386e908ea2b5c3798cd30c4a2b6205dc0bb00d238fa140c02b17f902ee0c687a300d236ec3cf8aeb0ece0a0437486eb0e0a2b5c05d86510cee1a0456f8add0b4e1ebc4b888bf06ee182425cc7eb15d10dde0348dbb0f4631142f68a7d027202fc07680a0850301a46dd818d0f462b843cf8aeb08ea2b5c37980bb0ca219dc34085790ae62b7c56e85a70f5e25c445f8281188a17b453e8139017e0282140c6030c0a2f9456c40bb80d21e8c57086f3031a1e7c57587eb15d20a0453e85ad1b0e25c461d8c09183e0ddc56c84550a96186405d437780d21e8c57080c715c638e4694898285031bcc0348dbb0f4603b42be85850b6a16ec3d78ad915be25c422a8d04831b10743cf87a300d22bac3b38dbb060a0c7c1949143156e2a6c383818d0dd200bc05f80ed01420b9417181ef02f20a043f587e706ee0f32140c6770d1615cc0e88130831b01a43d1832915360c7c55b841d22861e7c5758dbb03fe1b944b480bf01da02842c181a902db1a245d840d388aa21ba05dc7f715bd01a606980bb0f42402c2af8aa500d22b043f587f9169a2c245a38b450dea1cc468540bb8f42034c805855f154a01a4560832316923d8c05d87e722a60f441fe8af316120e1c153914d03ce2d1205dd00b0f422d2405d8b450e562d1a086c0eb06c102ee32887a12016157c5528b490df601a45608323021a2d3405d87af12e230ec873410da25e261c3d0900b021a2d0c0698069158206342c840bb8f4201a48058ac10abe2a942c2810d0f562e245a281e706462d2437d86cd129622dc167838505a605b4051889d168616ac5c5912f12ca248c0698a1114aa271c7a085611682180c32185eb0bda092409c809718a602ec579885d10c2050c4158ec709720a04426512f8f42157c8058aa516921bec0348ac1199e439e68c8b448b2336343e08de115e60e145a08dfb0d0a45ea0c6c7bb021a1e842af900b154a2d2437d80d300d22b0419187ab00fa01e4101840d0d1e206c0c687af12e2307c6c687c115e60e1480b8c5306060cec0aa80fe831b164419d9166821b3d8c3d0855f20162a945a486fb01a601a456083231422295434c909121ce19ec8bd82730fda1fec5a68b0907360a9c8938ba920fe281c4c38989131a30cc60588370f5e2514212842d09f6059c086818d1e19449e3968b46a1cf454c3f68af3169a282c5a25091881e19f43f34f638f42157c8058aa516921bec0348ac101a61d545a38f630fda1fec5a68b090e5a41fa7b1d00b0f422d2406987730ee245ec0c48b470eaa157c55286fb00d22b041918a1114aa271c5a190910fde2d343968f630f5e369c2c84f6392e225dc60f8c0b1bea3d8c76350918f42402c5a48b470eaa157c552806915822c245a28faf9eee1cac7d7507183520e0c6fd8263048541561198382a02341e473c500b81a61e8c8004e1595662a545bf8e1516cd40065e786890fc6424c7f6c20303913d26004820321dd2f3e5e791791e921034207917c9e9345e43f386e721dd2f3e7a487e7179e00bc2c14f49881a103c3f08077005638ba7a2c3911b1a3b96442836e9c63) (ReplayFast.packedGroup 6 0x2bac0cc8dbb063e0ddc1f880bb08022b8c396828115b2365456b83190b221f9c6f08d8112c61d5456e860312a61c7c25b903287e306646dd879f15d60c7c1408ad906ee2b7c60c80f712d10c661bb803115ca36ec0cc879f15d60c7c1408ad91b2a2b5c37c8987131230cc605859115be45541f88a7d0ff60c646c345918df202ec29584011bb61e0a1bbc03115ca36ec3cf8aeb03320c7c1408ad91b6211dc2d380bb0fde2ba42c1857b0b6a2b8439d8f9715c60ddc4c389831bc2180c69a8adc86ef00c45728dbb0f3e2bac0cc831f05022b646d884770b4e02ec3f78ae90b0615ec2da8ae10e7643e453e8d9515ae1be466785910d9a0c1419281db0df50c7e344868b1b610a060cc8dbb063e11dc6d8879f15d60a0420080bb15be00c45728ad508162b4c0d3873f08ea2b5c2d086f90afa16ec8a187af12e2307c1bb86ab18510a066dd831f08ea2b5c0188ae50df21e7c57587ad15d20a043f387fb0eaa2b7c57186190a564402140c73f1b7602ec56f82810b7615f2140c03115ca36ec18f847515ae168437c914305021eba3d6c79f15d61fb43f780bb15bd1cfe0cc8dbb063e11dc6d880f70aee27a218fcdbb0af600c45728dbb0f3e2bac18f87ef15d22b843d6873f0b051eb62dd85bf15be32dc56b473f80622b943cf8aeb063e1fbc5748ae10e761bb42c28a7d1f2e1aac3df8987199e30cc40f86cd0f5e028c05a81db060a1bee1728ab68d57180c30785fd15b90c7e18f89688cdb2a6c39d8d0b156d169e0348dbb0f3e1e8c5758adf0cee45542bd43778fda2ba218fc0691b761e7c3d18aeb01762b7c33b803115ca160c2bd80ed0b6e455453e914315ae2b6437c8d87050325c461d87a300d200c457286f915c6334457040bb8f4601a40188ae515aa066452089b30f3e2bac6dd87ab0d320a0456b847509722b642ce80bb0e1a2b8c1bb831f0dd205b457089690fce1bb42c1881b07a2036486080ed0f760d8c53e914303822e6c4b8897912f630ec61a88371a461b3408a904b084e33e405983a4863f01a46dd87a305022b5c23a81990f3e2bac3b88db10d160c7c4b4437795c61cac570431f81ee160a05dc7a300d236ec3cf8aeb03320a0456b84b915b22b5454d8ae10f4601a40188ae50df6167419487af12f2242c4bb8c0b12e230ec15389fd148226cc6dd8ae30e56342469186cd128a1e1422781df0eb625a404980bb003a20844d88c7885031e8c0348ae100d21e8c56a81990f3e2bac6dd8377060a0c7c1949143190a2adc2d386030d4a2b643028add0d0217f43368583013e0a02336c4771b623bbc4b445a780d21e8c54d85a700622b9437c8dbb18fa2ba4336842107de2b62336c5a70f4601a40188ae50a561be452089b3121e30245dd88ef126a1b2c24886b50e7a1cfc01a43ef8b6a1e64065856109d6190c5fd82e983de0ba21bbc5a70f4601a40188ae50a561be456a81990f3e36ec3d087af12ee25e46058c3512160ddc221845508a62b641f78d610d6a19440e08a7d0b6a0fc62bd857d08ee03c485643ef8a56311469282a5053e180c4fe8a41136615742b285b5014629f40e081150d66065c027884d105a339c498860b0cd90dde3d1806900622b9437c85a70f5e25c461d8d04806b06fc0e0803483331e8c034803115ca1e7c5758dbb0ee60ddc6ea8add033207fc57086ed031a2b5c1f78ad510de2b7c29585a70fce19441f887af12f2242c35686b30c0618140e08ad914fa16d42b080c112d10fc62d3852b15aa0c7c8a18c85156e0fc449b86ad0c06181456c86a58b6a3f9a1f8cccf1a090fbe3d1806900622b943cf8aeb0ee606640ff8ae11b761fbc574873b031a2b5c1bb8dd515ba1f9c3fd865115be18246f08d6f1ac106663cf87a300d22bac0188ae507e22b543f78ae903321cec570419980d21e8c3cf8aeb1b761dcc1bb8dd515ba21bc56f83f115aa1fbc574803115ca2e2c54d86fb04e627f45208de113122604605888703321a9457141998332013c1f746a580d21e8c3cf8aeb1b761dcc1bb8dd515ba21bc56f83f115aa1fbc5748609171609cc4fe8a410bd617b425e819107df01ac46583ee87e31e8c0348031083a21bc3d5881b15c61e8c0348ae10f3e1e8c0348aeb0ee60ddc3f386510f7600c45728a9b054e0ca44378adf17161bec6dd8dd515ba09cc4fe8a4113661cac3d688d3124624dc4b289450a521a943d7897118761b347bb81e507e206e41eb842d0d5e05c41d243f18a46390c0358f1707e11a963d1806900622b944378adf0a462a6c153832917161e7c5758dbb0ee60ddc6ea8add04e627f452086a50d5617b4216819106ce23221f8c8cb07e11eb63d1806900622b9439586fb1b76333c61986cb1eee1ebc5cd8443156e16743d68a7c90df1e8c03483770f3e2bac3b9886f1b752e2e3cf87a300d22bac5c58ad50ff61e8c0348dbb0f3e2bac5c58ad50ee60ddc6ea8add15be1e8c0348dbb0f3e2bac3f78ae90c1200c45728a9b0df62b8439d8c7d1bc2110c4c38ccf18661b3468c81e503be2adc7388ad90f3229f471d8b9a9ce301a43d18ae100622b943cf8aeb0fde2ba439d8de1130e333c36681db130220e4619860918fa27f452089b30b3a115c227881f0f5e028c18282e9070a0e9c5698c0106dd2e2e3cf87a300d22bac6dd803115ca2a6c5c587ed15be334c57080bb12d1))))) (q (q (q (ReplayFast.packedGroup 6 0xc0a90bc5f9240a0f2a901c203060543c690b920307ea1c147ac846108c6016c87890b7035239c41818203175e454290ccb651526167c59d52178e0a4842831c13713e6418c09950d196e62dec5c390d10f6e260a90ac7a715d146d657f8b6f16ee2ca45588b83162a2b343988cac833b17ec362819d2369484e2d78c3ea4233d6423084eb0bf1483e58083d9162d483657d83d91621482e0f38acea41318cc64d52078012055a902c5f919a201ec703520387ea1c143b38f5908c2118c6ea87e700b60174878879b0d0e1a140ab80092403091414b91ff8406149a8fed1d50f86260c6c951fba16a2b128fccd47160947ce8a491f30afd47de146828704e141962019064a3eb2b841868ac6a3e719fc85651cd835e47328f8cb4d23df1ea457451ed8d0215ea8f5cae30e5a2b928f4c7a515e5476e8ec91daa3cf2bfc6be8acca3cb2da459f8ad116323fbc54b462f8c5e017a8f0d1e123c742ec3df51e19afa285e50b8aca8b1716942c58a86a3bf0cd417251dd8356069c0508072a3b735f4442836ca3b30e441c68abaa3ab2be46148b0e87eb47541fa51d78e1211828e3c3bb05c50fd61fa91c70c66180c22186eb23ae472e01891caa3af0fd4275870508c1475638483f523a713ac23051d18af645428e7c0311a19473603d81a71c0e18028e5cb6f170631f45be51c99002105a8e3cc9b07e947161d882e6a38725f43d2892e99a317e42fe8f591a0a3342495cbbd125617e28e0c0090a2240128dfcd0f0b66026c2bf4d3395fe2ddc5c18b7d1a662b328dec7c30c322cdc6f88b38a377160c2bd85c11f2d46e65818b8715a2468c6c651b3a34a2cfa773cee715a1466e8cd8b770e5a2df28d5c36f15fd46a606380c5079209c402f51a5965a16245a74e159c2a2caa8d1cb7b0e5a2e028cfc38706dd232e01888caa30704bc17a8136883701f420843f5a1d2106c0cc8155125617e48c183f507e60fdc6e3867f10c646463d38db0a307460c20d819902aa24ac2fc90e92322467c03a8418a33f17e420489eb0d022e4c6d851918806101c8c886710cde218c8cbc7a522f546461298b9d203316cc4f4492b80ee381a20dd18321d20f4420d87d103320e1409c8d0502f210c47a090b7094e1ec47ac84610bf236bc3f186b9082e104c03e82910d2a16d460a82ff060a24ac637c03115fe2c545b28a9306de3c1c77f492b96062dec4958b848837460c8749191233e46ac637841b232e461c8748c6f083601f434a88112346343a637d0e907f246a4637880d0ce24062637d1a921d2110c37591b3234a129c8a885cd0e1631ba8d2d0e9234946de8628ab898df46dc3d28b1d168a2a945a68b4916862a1c0198a330d9614ac63751b7969e2da45968a9717022ad4868852b0b1e30f661e8eb8a3670fe48d991aea35346a48a887091eb217e28dad1b50bf546a61fc90e907a246a46ca917d0b661c547ac8583067217ec85b81391c7a00c48c9caff1706464c56651b59a0a15828d8c33113d946ae8cf91912356202c73851aba33e46448c190e907f246ac8d891b3101645428d9c3f90cfe16cc8c451b18e0645448d7c67f235b45f4856857ea357202c874915107f2469a8d4c57d0af603e401751a7a2fa38d28cfd191230643a420b9197233e205c33791510b8a46962b091a39a0a06628cfd191233e20248749191082e465c8cf91a18cde45428cfc7031029467619387312215465e03e8e07232e17ea8cdc03115fe3d145665197a30601e468285612322465c1fc87b11ce1465e8c180791a0a15848c891970b8a46662d79150a32f1ec440a51918fc646428cac39b1fed464e5198f44a323460c0cc81a71a0a17e42708cd108c1463e0f98270a31b27a45ce518b8b362d0a80cc863001240628c4c00904a52e4e3d4917a971b2e34573830716292e365c68b92a30f19bc6e34a038012280c232518596e62cfc5968b87170232dc5b4518388c61c241e585ff0bf21f8c23184a72016457c8a8c03122a22e12682c09d1a09457e2bf9155813e00aa8a8c7a5169544be4c4806ca2032e24465c8cb1705439e51987c0a1a338745c3503396022b3c58b8e5115650f3602d805d0799402e24b84629ec72c3c1cd8ac69df32b943d48b489dab15cc23c4ec7854e2c3a6c3ca331b0e2dc2746c7a715c131be2d48c6e9ce301a471dc0310f4e2b9a6c3cb790e562dfa6b0c6810a4d342641b913a9a0b05dc0ab45958b2a2ca45a5858f16c933462538560990b2e0c3d08b4c988b2bf45898acb16c63b745484c3387fa206a5cdc3bb17170cc417046fb8df62cd21a3c3471f8927ae34285f893630d34170497b970e2d3432e8b668f5b1eb45a2497997022d2432e8b6292ef1c24231497196d22cfc2c38b4e926324c45a748cb91962df2498cb69209e2cfa465cb77167627ac5b248c980622e0a437cb4b0cba2d923d7ca5315191eb632e8b5e8e7f1e945c046fb8c322d7a355c7a51691169e2d386ab150a164c59946ab8b0e163454545a796862cbc2cf8a868b4320dc4a5459197521efc58386191619149e01883f195ce1ea45a543e780622b321f2c7571249094e018893c82e31e143c187c10f7e149c0b882531df10dde0d2809f02090c7e0f3831b042d0c661f283e717410a060db86af032e04620cccd350177381c2ff4069970a00c603487a300622b943d68ae90f3e) (q (ReplayFast.packedGroup 6 0x4b2686682fca58f2aec6c68b16a58b031c2b252c396ea2d847418782a5831e9c572517f871a45fa95fc5cb17294af62c28b89172a283a95dd2b322423d52955c0cd25554ae61c8836ca56f0c8c1968a7aa56b448469a4b9197222e12959d1210bf94ac69568b2aa55f131c80252ad9636186459052aba24215928ebc15523ae2ef2954c603096e17e2953c155177a3edc1be8601224218ac0c384e30c9d18be004893c8c5718ac31752a58c521572951c40300114a862ae85650196177294ec63123890ab642688a7055942f602e90bca3af180427183b123a30df41c0828d0485067635f857a82e305c427591d703390fd61a489ec833b06741fa91d10dab1b543f351d182e213ac7bd819d253a15548e8529f999e24da94ecc9b02e14a6e58a839b15994a6632e8b2e87d30fa476d5297966614ac58d51ed8d7e47b294acac919762c42949c8b1207d4a36946881aa52300bc0158580a4cb2aac591926516bd4a3e5578b7f16da2bf45658a9103ce0c8403f528d87560dfa945caa3166e2cd45838faf157d4a265a28bcb8f522b82131c263052d0ed61da8bcaa50f1edc08552859f66261a941c90b1a8906760b883f5033a13ac23292818bea3edc8905279a4f22b3a93fc5cd1fcd385e6c38e1716fd49f61a482e0a3e716cc8f9527b8a321dd293ccb2b167a2acc5b88b670d522a5293bcadf0c322b6270bcb7916562cf45b88e1716cd232e4658b60a4eb2c945568b4715922cdc547800d0b121634541527396462cd42d18a8ca31b0d8417e4fe58e56385e3ab8d2087532afc0f38aa285630ea412082b097232b9c1ef8b1492ef07f414b431797220c4c18b8a9e892f482c5b842538f4e2b8a0b8c19d1256094c0ce8eb5200a05c43f487b10ffe46320b8c19d092e0e141298eb5200a110c375892512ba05c43f8800b21ce1cb43db8e16892f094c0ce84970fa224ac2218eb5200a05c43758925123e25743f8800b0e5a385c5dd898917523f920b8c7031d6a401422186eb0bc2249446688dd12ba002c49787570e5a385c384870b12ee2eec61d892111f6151c4c489631d3e05c2938c1bf19e549be03a91ce84a706740cc815504a535e63968d791be1482e9058ab2a4af2dfc3ab8b86a4ab495c59c521b873637c224bc19d07ea125c90d84eb0ab644846eec3b11bba471290dd21b0f6249540ce84972436231c22186eb0ac23f9c06387090e061c2c00588fb124223f44ae894f11fe1cec29585a9187a385a92ac4972436110c2e28f790fe6031c381870b101a23ec49288fd001624bc7d8896ea43706741fa9255094e3d64802802b243639021a3c3a7068d49b658787311621495624b8561018e094a24bcc9b092e129c231449788c61c2424b48cb8c322cda24bc463033a231c38284971022118c382819d118e125c1fa844324aa232a24bc4630e0a119402e819d118e0fd41e59005092e49b41d3837b00ea090a936c7051025125e9268496a4d71d5c57252698642282a933d2230ac1499674f8b6aa4c72aa458692619f622d82709c07d1c25497e10182faa4bb488c0cc8e0724b701ec682419d833a1c247ac846108c613ac91187b10ac1462e3db86ca9a631cec6984e7d9cfa2c748c58b2ea4b3316c5a6525796fe18645b15255a3da1b6c6ea52538f86476455c8cbb15d949468ec92171571493e07790ac9b271f0c3df8d930e5a2bf46148b12a49b19bc2fc411d85f60474181524b95de0f6458252498b8e3f9a923cbb1215a0c02922c72d0f09284e5098aca9db73b6c581524396022bdc30c8af090df21bc5c2524196062e1c58c91a300d948fe0d2858285630ac4138523d86660b82919c5fd0bfe1a14703522f807e0d7411342558f1609543c14599950a2a8c7438b068b17162c5a58b3b0b1a2a4a2c5c58b165e1664542521787362bb2900c93d0f4636c28d0ce6d14b9316e5a18619165d07ae62d81ea9d8f2c4c1e98ae49407280c56c42239d8e2aaa0cec19d2412088c03d8e071e1d43c604d802aa0171ea45734a0387a62c1a111c19d2412485c111867323410b1e1af89ec8447067490490f107ea088c1639237094e206438a8cd71ce10b1e111819d2412119423183cb2016016c253923284470674904921721e20fd434286811c0e17fc91182c70fa23d043f78179094e17743ef920708c21c540ff805d1b5e09141a5829704460b92163c46508c6280c02e870d0fde1dcc1639200a45b0c341928a7c86a326f4099835103a148ae57e8d7d1595472e39d8d8ca0471f9c91a85f8892f110c915419da1e20fd422186eb092e472c9169023245e1c340ce523b83de0b828ccc66f0af5067623084e723323d640ce5239971a0f9a917d023102148166c68ac4a047408c275870d08c1408e9169205245e19cc25391cf08c21dcc0ff805d10360914811522d8e1a118a24bd0f108861bac38a84a7245a125c8e59237a40a066490e8560833b46840ce52358a26381a24bc715092e129c64d84650796016c919c5ff216e15fc8a852318afe03e4738522da1e21c5425384430dd648b491791cb8c06472a917d205033215843438d04a45b1c54253849723da110c64d922b879617e433988cb9712232a914caed07be2b4a913c39106e548962bf809b13d1043618182fb021a00aa911c5f9243a17fa910c7a5168d487e0cc8f41243b06a4682521b8db2) (ReplayFast.packedGroup 6 0x4fe655a909d152d4d0e9a18b7e88d72d7c2358b70a7ef48545c353f5a0be07c4135899ea7e71a1c98e53f188d62ba29f7d1d702aa38ac8e882db0141196e32d865f105a23e481b871e93df2ec485689ef1b614fb67a686b4a7d73edc1215377a6ee2e1a9f4c39b1d0d4f9e1ed829f08554f9629584830f15078e41d8ce7006e078c10d53e38f4a2a5a9f0c7f116c54f7e5998a0d14a2270c73e8b1b252e349424181b90cbe1aca9eec61f0c3a120a9edc1bd0d5d4f660dc86b2909f20c46d288b1109d4f5e14f87848b23261c2c853d58812102c83b53d38baa35ae3898d6aa1af435c55b50dda1ba2b029e8c5d50e1e1ee29e7c7ff159d4f363d48ae2a7970d043f190a7248d4f260e08ef490970cfc42553c7963232e454b53c5961e32e454653c390162bf29e0cafb15ee2c04921872d277f3bd43df53bd8f522baa9ddc00912e94ee63f48b00a76f1fa45a653b580122482414c307207a0b440f08828a767310c728488d870e32e47288a78908b390c35941ed99ce21145d9888d015e0b4416a831b03d94ec61eb919e9a5702dc695521f816e15321a8c03b06a145062c39140a3b70b248ed4a738b5229ca8d7c633243d41c634191ae9cdb10347f649d1835e41c21f7c34b07dd213e18e89d08a0f141c42741699cda05a201ac00f006930c618e8c309eaf36247ab46c39a0a1b0a91bd2370ab90d462e583509d8b0c7476253a98b0e4ea2966c63325990ab604382aca43f487c9d64e2fa15a38ba838c07920e1043e378810ea1271a248494d158c3634526eec05d1bb949762ad925c801b168c00646ff8dfe04c2825c59f2095431e30290c6a1fb1a0487e4baf84062eba9d7c5af233147068e08bbc976f080c5db43e986c60fa29c5c41d27154eb6319855c971b0b245c64c8b8662322a76ac5151da940de2679036809b09bc02653ab810a021c21653a9816e186c48853a78cbe4e960dc86aea7470aac214524ba4962c845828abd1dba2a0a9d0cb21160a2af478f8a82a73f0f649b8539d81a217f29cdd3990fa205e41e3539989ca1d429cbcb0d16223484582539587b231129b0d36117014e4e54b8ad11dba2c629c8cb6d15962a4459386a9155d4d9e9b38b729a431cac6905371a6e22b02781cc2920f23c0a9c7cb3f16322b445c3937716d135f66be8c571e794e362e984f8a7174e041888a7a806b25141528034a7131fc459c53879c861ad29c2c41b0fcd377e6ef8b2ea707462c0365381860e0c2c540537f966a2afc59c8a0b15454df64c6883721654dd65838a0326ea2b623d7c7af158d4dee32f8ba099bb2bb45878b1123b233729bccb1926ee2b42994c0d105c60b941e6932881a302740bb80d0978b2f14171537794a62a5a9bac3111e014dce6fe8b3ea6e32bcc5978b4316123b74543536f968a2b045848aa51f5e2d1a9b6cac71532372c55d4c45988a2ce29b5d32f0c014da641b8598a6cf2b445968ab50d522a5a9b2cb0f15f22b1c5b98b3516be2a349b1c3d91db94d865688b2d167e2c645b48a9708aa4d7e29580b5038231227f5cad1165a3fac55a535da5822e029adcfad0d994d6670c8b02a6af2da49aac7a715bd01fe0f3831b00fd4d4e5808b3d170e2d9c54a8b17159e483c76e4d9f80e601dc6cf53519d1a2dca9a7c7b10ab94d3631485c50ab94d2e4068b18a69343c44f6534788aa2cb29a2c26704d20b9a9a1cb49167211ac5b15341801223f299fc1db1a2d418e065834f0b9a418a62ec45505c60b8405181db18b94cf63d28aa4a677462c8834f279e4e23aa99cc4c50bf14cde1848acca1f717e487d8600a5fb02dc97e533587a21f9a999c95112c110061ff84010c5d3b961c6806d07a63b9298bcc3321224c5c3f3533195462aa454c8a9f209629e2997c513098d4cb65b081c1151d4cae3199312a6172bdc5768ad315e64c2c53f441b80f6106a994c26b02f2017a966d2cd0ab94c9e56f8ad9156e3a9453e532593b21f3c91ec1ef24794c8e5898387159503f62dd80fca1ff145c87f4d97813e365c30084e30bf944e62ed9138986730cc3f35321834206ac09a4fdb80123f6c47e51c7868a471a668ccd126254c7e206878ea63b102c9538072a637138c30053198bfa15940d38d04a6274c4c2fe5317881a18ba98ac5dd0ac54c4e6828564a6232cbc5a1910716994c3e4658b78903b481c40e530da3fa490c37d88cb0e6201b4583910716194c2e0e08016a61347643e0530797d247ea955c05925554b9659592b125c94c165a69259161230a4579530396862d345798f0116114c06076802aa5ff2c346148af6a5fb02bc10452fb98123a922d5cf09033116962d585a516654be62e5855ca5ef443489052f582fa05fc17152f38b963f9a146c28d06f94bc6120837aa5df06642b24f0587b23c12976cb1d0cba2c82975c089010a1ad2974cfc90f6e3e82047c61d011d1d1e564839115f50e4e3a383930f814b9e03b84c6a5cb2bbc6148b04a5c725d430c894ea5c30c9c77f52db92064b6a96fc1531f6e4aca457c3e1115d4b7620284030c5d4b6e5d0852f03721ac296cc085010e10aa96bc00911f54b5629c84f0a5a72fec3e8405185420142952c5c32549417e13081f0915f22bc82f52d188ae1d1436552cf9876307c52752cd8aca172c78452cb83ce042a2d6c953183e260c9548bd688a3114454285ad1635))) (q (q (ReplayFast.packedGroup 6 0x47047678801086242f41f24497901a11ae0e9927b0e121b6424b946108d63b3433f92a321dd3b3693d8709092e518438586d908d643cc37581d31c2639f48e086031cca397c7668feaa3872a2c5418fe5151d11ae93d8709092e51840aa870b0c560a341c2846b0766385e8c28e170f4e2b6456f8ae515ae430e65b8ae088d711aca2a8b1921862b42338c9d91c0118ae20c8ece892f49ec36c870b03a619bc338849723860554004828d02aa002487987ff0806138c6338fb70c5549ee0e9927b289a1b8428a802f22461a540aa84750af215cc14680a10f720e1416d8183060a035c9fe835728a952263958ff6a8ab11ac59f8ad1165a2ad46a18b72a89b49ec0e98c2100fa19fc286851900ee1ba40aa91c11d9e180c64d841904024fd440b87cf28a949ee0e9866f0ce2513423c8c21a4f6312c61086e8a4f749ec89186e900ea521e1458c66a4f749ec1478c6700e951360e986bb0d6e19c42e787b90ffe5134370802f22460554802828d1d6a131c25a8f6f09c5513625984ab00520f2c80253eb80f23b3a8cacc6d1a89461e29586969f732e045b986ef165911ae3d3825308d63a32767d3eb070524be5b990091659125e8c381d287cb090c4cf41d383a620240e9880d03a61ffc6c3849710e2249403a80730016257449788fd12de1dd41f291230b5a1bac38589630f8e4b5a24bc1d30ffe361c03d807d28fa01dc0aa92a7177a18041e884190c0612dc289850f290e1bac38586d921e64654767944d0f7e125a767d1951dce37647678fb8a89b26246058d872899521e37482f30d7e1ee2a41d3bd169d51fea418acaa32b4174a438dd91dce361ca3f8b811632465455a547fa90e3b9c6c38ec91752261c667947ea90f5214a43940ba8162dc2a43cd870f4a2e0458c8ad120fe2ad2a42d36f1691520e59c948196da2a44557800d164d51aea358b38a8ff1b3472f547d88ee2312767c7a51d9d5136a26947b163151363d2944ca8f72e0455a8dcb16e551e65878e450d9551de1008dc6a78b4f1459a4ed182163b429b0cb270eae2c926eccecb16e5332e24986c483a7074c3fe8ccb02aa2ef44388601217a01f42629360999750ec8e1487182aa332c5de44e380b637620e9c87100fa01dc0aa8bbd0c02138c0e99475a17a4d863278243030e267a0e9c87100ee0554300850f0a26137c5de8c9b09c6180c03e807b03a627641db899f04c2200420c917928aa1c2c38486d90f6639f487982ff01d64d84766c7a51d9a2d22a2ac6e905f20bcc10080a105c21ee48828e650146161464794551cca153448787a51cbe2eec5a48ac1154a3ddc5a34ecd9d9a4dba98dc3551e6549663d29258a4d7261c418854b08aa51b2904c455198121c6935887124120554665d31b1995500624f822aa4d749ac384920928c218dc665526ba41218dc64d8541199600a401784af28c1308614a877488d749aca0041d398421ff4953943b18421ff495391c2836311ac5a241018202074c0d84c21984220049538870a8e711cc882547186a607fc15a8228a8db1e9458e5209977a51b4a30870b28d130869048c21254e50ea610d20928de18dc1db947108ee160c610943aa8e318dc665943aa8df2ef4a1d5209a41201dc0aa92a7177a3edc4ec4ed19da22c92a33cb3f165a2b4455a8a97001a2dca438d461215242ac017802910e1482640b946728da18dc9048541199651840179104a8db2ef42fc892b28c200bc26f9104a7234e445b1546b8eae2cda771cee316d151a65de85f9125600bc01484df095d519ea318dc6a8cb1ee424f822ea8c70d046e65461924a24bc005894f12ea23f47f28920a8bf4e5c583544992ca261c3e38d811559426e38983572135429e85390ad2891429e1a090a6a8bb143c255545b84ca267aa2ccb0928af1ea456a462b8c56131c1bc85fea4eb49d45b554559fd62dcaa29cb3d16e22cac5678ab3001a2a52a28c2bf04be09a41bd544f84da3822a26cb4716122b045a28bd51699512e13283cf070151261a0883318960bf2a23c30719c551163dc8121096948ae50d922aa88702d416a5441886e0a32a1fc9d7144229945da543d93a628745308bb4a87700bc0158582a87316f47ec53fd81e60d0c9fe8e8aa86f0adc0fe822ea86b1c44a1050af8c3242ba146c28d070150ce3d38ad6a8631ff45c3542f8e622b22a16c0fb2159425684a8ab6a8571f0c3e0930f0e621bea94ad1bb0c0142be94a9107215d503e54a904b159d11c62bd857d08e2503aa14d4291636167c54154298b3616a45425427896612c42738540a84b2c0c76d8b3f27262da2a11caf716662c345458ac5070e32e2a10c3571901507e5838a8506222b62925d24b15dd5026a048b10a83b2d7c5b18b2120122d82756c3870b36234c49b8ec1084a3ab463c8482a83350645f7541b95de404c54e5419989630aaa0bcbb122dd50561a08fd8a6cf2cfc9b38b68a8272bbc54e8a7314fd50465868b6316ce2d8490d8ac4a81f3e5c864c601219217f2a06c59f109d502e5bc8acf162e2dfc7d78ab2a8132d849968e830d654a2e9458b38a80f2d845ba8b25151e29cc55650a78806429aa02c72b1b95500e183830f1531500655b8ae315aa2b947d78a9aa72f2c4c9cb8b0e989b313482553ff8f76205a9b0d36116e50a26144822e879f09bc1e753fd98960bfa9fdc02b22c1) (ReplayFast.packedGroup 6 0x1fd495d80590fd21ec47c880cf0d2204027e6c7f3196a1fd42e691a920c2289c34380411f9a3ff2080c7e900b22e74080840b0fc21e1603b91228203361c5ce87e70eaa1dc4a05810120ee1e14005531d973a1fd438587e90fe245bc0168f9182aa4c740818bbd0aae0282080c153020116868d487f31ece41849d6855d0c0618c42d08f9113e6076c005892112ba33f447e45a18ac6028c2ae8603191e4eb43fa8d87196a28ec95383d10b4251245bf45a1a6422c5c5b38ab316f22dc454a8acf227616847bb5321942e30bc6708ac5158227e44d78a3d14f62af456481c10b524f747c68ac699c30e6c67051a98fe632d43fa85cd172a3d9c83093ad0aba158c6c380410c06028c8d493210fce1d54a0593432893528c58953438f0a285e5878b051576412454f4785991e5124667878512c6307c34e8a16a35305f47fe4cb5996a46a47ac934326db118431887b524cd4d0e7ac82eb08c2484431886850d0e40149a151a9866e0d041a1936d0f6a07cc9d6855d0ac628ec3188f09013646a43428687001252762069202a3531fd4864807d0fe2091c162874d23514db619b8343080e1ed49d6855d14764a049534cb5996a52749b68f5924ba52cc2aa81990bf201543f182fca9673d9c3dc8f4127dd4db665a949d007e52cc9b686850d0e1f8c923d25f248d52ee539800aa6db1fd489f87b10fd21fc43a694b9058a463c4f993faa31f0f2495d8f3f848e463a3c2cc8f25861e0c3c2936d04463ddc79f8aa8a97308048b754b38f72158c9fd809b0db20bfaa4ec40705fa459c02a8ece996b1fcc3fa85cd172a3d9c83087b90fd2361c3a681710aba289c2b186030c62028c06094b3196a1944a4e8b1716562acc5b88b01195a2b3aa4ecc8f23c2261c4c588b1121652745898afd16da2b2c7288aaea93b52e45868b09293a2aeaa5cd4b5296e2b145608d45157952de18d94a8a96b2aa45528d45154132d665a87e7081e4b9e97390be996b44fc3b886dd196a2072a59c40725021b52a58cb1715662dc45808acf054e52be0f38387229952b65058a9ea957015418154a99de61a7457c92851539529e20687e6a94b0c6c53c54a395ca2b2ca50c39b288d3e3661d8c1f1f1a180c4c1549f801200a20bec1d102fa06042b04ce199c21a729eec52b126a258c82b86b30d6a349432f93dca03b2b7c56b8ab715c22a6c295873b1f664072149c6f118f90a26a0b82930511427e20d84111896427aa4ecaed160a14ac2c78f350c06157492e8560a5ef03042b14b958b9a3f9c065834f25ee17341a78b9502e21ee24e0c9c10ac5526e3d48a9aa93315042555497968652563d48adea927172443c5475930e2634458883728ea47eaa47d48f15da3bcc55d548fa91e52464c3898d116220dc66691faa91f4c2434e8ab899bb234c4c391fb0d3a3372a43c9c502e151d61cd82cea88348cc2b253ef8e9a05c2951c52b1eee3eb43c142bf8e060afa766caef15fa1bf454e49e193c227b2684c7a915a51dd635c87b887cb00bc01680750eea1ba20d8c1d303621fa49f941b183a61fc40d842bf8ece448a0d8c1d307ca0afc0d882eb080e3b340aa8d0906fa1a144f787e922ce0cdc6104ecd83a60f940d882eb25463b3434289ef0f66459a9a1c07513dd0f963fa81d28363074c15f83e50ca21a0434293ef0e161c2473e947502aa00249fa828d08120e1463387e90f6608cc6108d8705ca028c05f9343290e361c0d8948b28825236a038b10a9172c5c5598b2b16ce29cc54a547583a60f949f787090e161bac34282bf00ea51d2a43cb33160e2a8c58d8b3514e62a12768cd87290e3d8c7688bbb1312441ca0854879be2261c66788b11da24f145634ed1a0123b4455081e7157951d67d193bb20ee4d049da92d7001614ac49294658e564024a2acfad12894fbe0e983e50d0a1a0415f92a302aa0024146877308120e146338fb70fd208cc141828b18421ba423c92f528c24fbca2a8b39166e2a8c59e8b35092e1bc496788d0a8c30d3c79954559b0e05542d381030142028c0d8944d288247c2a26d3cd168d51064138987131220c44ab8725096e4014301854ca5eb0d34a3252af9f464eec8919341276a002c3aa8d2112494a8e0e983e50d0a49ee03a90658fbe448a1f2c2bf1a123b341f24feba5ea0742766c709057e34240e98b9d124a50ec005897500ee23f449087e91cfa115485192e30c9934260e98b9d02aa2ef40048601098a1fa4a3a4b9d881243b224bcb330b322ce2235c7bf121a26345908b051542342454143e5857e2494005894f005e00b4014897500ea01dc9a086e90eaa34844909469193612bc2748540857f1fcc0e9c1d3057e054c0d793ea857f0f94405846b092e0f943fe870303a60afc33f93fd173a00242018f48973b00ac4a7802d12ea01d44b7895d11fe2fbc5298efc857f1a547098b9d0a2a143428c815523821ba476790bd04020afc8328e01809a1e7224bc3e5101611ac1f287fd0e06074c24b81550c5601f43b58e13051a308470086e91896521a700c5790ae6028416d87b89843138c70092ae8f9311d42de90a10afe1ee4090c1210079125e3e4896888d720241f2c46b07ca0fcc19e925f27f6055476743e5892e11ac1f287091002385a1f2c46b03a60f9433f8c21005e15cc8be815528821ee21f2c49708d6074c7098b9d02aa)) (q (ReplayFast.packedGroup 6 0x3ad4080900524f500b600f802d144f24842934a17977a01da093cb2916ee2dbc5c18ab1129e260c37b8127130d257603b81550c02142428786e9040a0aec3ce826f28b524865ce82eb22a6101c3b892df13dd04766c38b2916ca2df45b78b830dde461a016c01f0d0a1a1c339802d0ece448c3f189210aca157429385dd040604724a7cb7716de1cc45c14921a24218c42fa8241056614f4700837e805b00b4490801f0ce615942ae85dd018249ba490c3f7250100b60168921275900b600f802c9243007c33985dd005a18cc34286870aca030493d491f80622df2466c03116dd12c60188b64824f333c366803103ce2b32016c6731035007e00f802d0d023652016c02d003e273438487f50962049c3b891a919860a1617987e6824f12c400f85c90e121fa43f88d87005a1fcc4e683050fea049c221925d219203142b081390c0644841428151001205f43b9913f21da0f4462586e9093204bc77c88cd2926247c58b8b0f05262a7a48fd1f123fa260441c891f071a0dba48fcaf905262a72466c74d1b0e0f248f891f723c233740ed898d116251d441b930715d90a162e48709050912c600f87090fd21fc401687f30fea1a1434387df224601d42e48709139a361c093925d0ac217d430184430ca20c14466914718d60d0c94784b1162e2c3c7228c7c89634a3c6c384b115662de45b88b01159e23767288c051eed12c68f08987131a333c41b84b1071a2374153842d05262a340e08b5e91bb2aa45528a79153207042c98f50896312c457c48cd8b92158430184431b0e273418280a11c5651846b588cd16fe2c5c5748b0107a652c2466d1e1130e333c4589479119a28ac56948cd8f5236fc5a28ac11ca22a92258d1b70da1049e18285c90aba158c30186310146150425a8f6f2296049ca4791f0805b007c2e487090fe61fc44e6802d173a233403d877108e6330c8a9820528d201dc6b5821f02aa040c258855b014123364388285805200bca13402d803e172438486850d0e1f8c3ef912300ea055494081990ab9007e00f868117c2452423b802d018b43ec26390c900b642da016c681229211dc2d9887113d1007e062801f005a3d649b6402d803e4844062801f0f663d643428479020240143ef802d0dd104063188460803f1fc400f80c50fea0a149d6855d0ac6361c30180a302022e541ab80c1191e23ec4b7895d296e247a080c2850aba18c42b18a27003e32d43fa81012352233478490c8919b031c6cf4101850a157430193ad003e4d340628cb50fea1944342868702021c2c1a68a3b0fbe00242d6c4790b4307fc37441019df2361c6478bfe803f1fc49a680c5060a1fd414293ad0aba158c6c386030146007c5ca83570182323c0808b7f162e2d9c5958ab316e22b3c905852b128a3a744b141018202285c589410199c2247a00fd34d02020a142ae91210492158c05186030fea4eb46c380c5060a32d400f834d14763c24953860107a212dc8f8944928b216842d688dd11fe1bbc46648ff99c22b1246ecce1158d233629586970eb60d8c4c18f8d18fa33f44c488d1002a114c4ab92d90e4a08cc0eb823f133e228c1c288490d2306fc21345ad99c22b222d0cce11579007e1ac8c8f018e249447f88fd00162374466801f12de253c490897d12ba260c0e08593183e4f72142c7b50189040606287b50b41037e8e283af04c20e02062c0c50fe21fcc65a87f51eb216b42e685550ab20664787813901be17e434287f1007e040464786510fd2361c77c828513da5164a4b901d1dca504c57c40df818a3d643f885ad0aaa3c3c2e6803f0fe61fd449589eb0202037a2d6c7b90fd24fba06fcf590fea15548028690818b03143f88cb50fea3f3401f80df235216b438590611f2201e48b786e3225d4a0e56b87a91639463e377856e8b5b1fc406f8fcd018a32d43fa85ad275a157451385631b0e180c31880a328b247c43fa91fd131a20dc3f88c8f0fea32d43f98c2f295247ec4f98d9ea25f1f9c7b6c1a7219116b63f88c8f01be3f3406287f3196a1fd42c2918f0aca17e498c80a3096e1f9c3f487551b0e3be48f8912f161a2c3c5828b110a5616b47b6512f985e4a24a2685ad1f7e21b44ab912f2615463e06287f101be3e4403c87f51f9a18cc2ab89ed0e9a0b148c74f918fea32d48d493130c6a18c47c851a98ee24e127c8c81d0ee643b414887b11e9f11e437440df8fea3f3401f86850d0e040432880c50fe632d464780df275a15746c386031df22ffe14291fd17fe262c5868b0925062c125ffd1fd292e26244c5898d1816242c41b94b5054e349456b8d9915dd037e3fa8fcd007e1a143438101018a1fcc5ff80de850b522c5b840df8d0a1a1c32887f503e61a4400484790ee632d43fa87e90f620f243a686e905160a1413891210aca028ca2c8ef91b0e30bc944948b280e5244984921b157103163f88fcd01be1fd401f86850d0e04043f980c517ff27cc34840c5996a38ac34386850fea2ffc0aa800901420a3420480c51f6e3d3a5ffc7f50d2301d434386850ca24d0464a90771f464b5ca5d93b48b4315743f1928082031c2c83087f10fbe505c0ff8ed50dd1037e3f88cb51f9a00fc2d0931d0b0a1fcc3fa8c8f020227cc49288fb12d227b44a7800b124225f447f896f11fa0a9c18780a30a5600cc06f872b0f1a2ffc08b4101996a) (ReplayFast.packedGroup 6 0x1d340b8829315621dcc0ff81ef055e129c3744401837a3ad4016845f0202007c0188d0d0d02100492e8273216e149a139d2d320ca1d420dec101003e00c4686827316de2d945be8b771452277c3408651005a4af495f8a93092a180c890863304922e0c4c1898b12161ab435781bd187306dc7214495820200c400f92c51279040600f803116ee2dbc5be872b1a1a00b40808443092a180c890863317061d343df81710526261c5588773199e0abc0ff86d10dd2076c253c4990455125600f803116ee040475a819908022bfc09c8acd16de2d945be8d0d0ee612545c18d332326261c4c083d1199e20e47bb922710362ac41199024892b007c686877315fe49740cc8139159a00b48d787ef1a3a12542538b1515261ba41c3837904060f4c5734401a00a24f2080c01f00622dbc5668b7716fa343434286811872180c890863317061d344c18987199e22c47bb8ab102022bfc1c88d550802103458a83c915ce40f40ed91f69aab2d2c40d8cd72015040600f81011a1930e600f803116de2b345bb8b7d0e562d9461c8d551a66261c6678f771562007c3408b4b1a1a01d40ff87a90aca2b9c04d840d0605355600f8b7715fe194401691af20761fbc2c285cb0146488c58a8a93096e0e1c18e81c105a222cc45a8c4112ae242c468871f0d661e042164c39803e00c45bb8b651872007c5b78b7d0e5634342048b831aaa007c49e4d5598ce40140aa8233096e0df4392838512ae26244134c39803e34342048acd0d022d2c01693ad20764b342c285cb0fde028c2ff83b515262c549cc831d03821f441c28c3918ce026c145830315ce355400b503788b22f7481b50b7881a45b48d8881a8203007c2048100a0cb4b4c5fd911889b3136426986aca067137c2ff4f559b5e1f4273dc70d045127567aa85fc92bb0cd417e4379959a46ac7838e02829b18cc2fc85fd029a0de48a984071fa248d4784903a9243101c490425f82aa21c49b586010a121e7412f8269133d248617591531f6e1dbc3b6815313dd0de61bc89d50fa11b563b784090fcd14f615d823104da1e72123d3330f0500b60168681048e1d9c897802d0d02248412387671baa25748e9863122421fe43f586d5003e3bbc7178c4b0a7a39ec206828728761e74864809d04da09bc88f8d5b245e3802777c68108ee46a48bc92e69cf718c436b84c721f925761238921005a1d9c6ea86810bf23d6498c4921848e00b43b3801f0fd61a045ce8921178638bc23b85830af616d47cb90f90bfa4acc301863112ba037c3838126908305448644247848e18cc00f802d0daa21043019064848f091c01686810bf23d649898eef28752106123802d0daa1a046ea912f24224c6499586031cf64482123c02d0daa091c34088410ee23346438943a90831a045ce801f178632fc8918633142d1b563409213182e4ebc04f802e848f1bac00f86d50c0618cc6c38841048e1d543c742478c66007c01686811fbe1d3489086031baa206c2188435048d210600f86d50c6600b4340860320ca32fa36ac02d0d0217e42fe8f590daa210436d923f19a121063408f908dab1a04a37402d908200b436a8629182e17e47ac90d926251e6e58a8ee515cd1b564209211003e1e6c31986030daa1d543b390328df31be459146d58f3618cc31891210c06007c36a8841005a39ec3fc912f230e380497390b71e9f1f9c20891a905223d3a8c3c8410daa44bc016901d230d44be03d912ea03b1f9c80e840d0402448c28786e8a30f21043f386d5005a007c87d8601034e341480e914f067e4c5280ec411235216b273dc7e7003e3f7c40d8431086a1d34123c24704e2076c0188b2916fa2dbc67e8b828f37210401685f91eb24c643f38767005a210400f85f91eb24a843cd8f910eaa39ec7b6c03116522df47a8c6ef16dd1e6e2fc8f590bfa1fac3f7932b273601ec02e84c68f1f00c45948b6516fa461c5c146d5908200b400f86d50fd61e3c38387f70ff21e6c3ca81711ea24484318901d1eda104497390b707923cfa85bc007018e4c527b6c07b1ed9407698f85269ea3007c3f58f508dab007c36a86030c6618a480e90658eaa40ce018811ca03b007c42086d50c6618a461985269fbf43b41ff881a9f9b43b420685269f234c643f34e7b9b0e00c45948b6516fa2e0c57f8acd0a56289e1c88dce8dab21042fc8f59005a4c6436a4841944e1a1c34287671082448c00f8dbb88f236ea420ca270fd6007c3398651005a1bac4208603224209248e7859504e61fe401889df145229b45948b4b16ca2dbc5c18b1523fa261c4c58ccf1216384435786ad274e06fc73d4f8d9882307c8fe903316e13d469508e0180621fe48da45ad8ee616b2513ca27003e1a1423c8e010d0e1a148324e018ee636ee8ff86e899bb481457b4a27803e194433988410c0618cc5134cb59a8a2ffe3968f60944f361c0188b2916962d945be8fdf1705210600f91cf0ce600b400f9487246e01d44208564824f00c4093402d805a007c513402d803e1a14343802d17fe34344f782eb1b752ffe2049280805b1a14339802d17fe007c8e787eb003e01d43fc879502aa40140b8828d098e4a842714bff803e289c0169487003e473c00f86730812040403a8155288221042ae4a2b958a2b2c6928abc8203448431886330bea0904946402d805a484401686850d0e)))) (q (q (q (ReplayFast.packedGroup 6 0xa401589bc837b06f40168131039a0874080870504be1d9c3188635005a529c3f3840f103a0d440638cc30f3609ba1a8c6350c62367a12fc01f005a04c495f84aa837b00b409892bf039a18c4890821d003e040438287eb0762248424a900b08e206f43b683b1201606f429b825f238a09cc133879c84bf283c30180a300622ddc5b28b6f17062d2c58a8a9315ce260c21d8016839b04c410e802d02021c140e6825f24ba17f401692f30bf2381c676805500fa117c6998c511986408c137c2f313d9097e00f802d043a17e43d181cd82021d9c10e8f91043a00b40808705142e17f40a987e70812448a098c1010ff204043b381cd003e04043f5821d04be180c0988bd10fcd04c6098825f0aaa18d40e6925d005a117c10e801f02021c143f391cd03a209bc2069183103a1264252851b0bee330c97382f920d909be20d80c506a1097e09881cd02021fac016801f043a17e42fe8e07027233b412f902307a23214018837916c9097e0168131039a497468e41cd82620874080801f039a48d43b685f910e244844908e40839b00b4098845f003e040410e870522a6073431a91210ab609bc12f83510da9097e8a981010fd600b42498409215a33b41bb81052896097a249d153254e375408241cd843a24ac098c1010ff2087408084c9026207343018493003e04043f58bd187a200c45b28acd15fe2e0c58a8a9323ce41e478e479b8402330a255c21d0da9124e01685cb039a18c431a81310926087408087050f3612ac40e840f099112ae29b847309551e6e08087670262124c10e912f1b41126e5e8860086f32c5494d8379152504c608087f9003e040410e849b2242248409886d588e2149a24dc493043a007c08087eb0bf217f45de815309364cbc289805d09c648041218fa4893700b4080801f0e0a087424986d50b62129a098c21d005a040438285cb093604c40a9826f0c022f443c884aa893721c40aa849b0c0104c610e8101005a007c38284930b961b5489089210c6a180c3f5813084df102c3f341318b9607449008537096a00ec1378ced06b6028c082813084df00c413746d58bf217f45de81530936131c017949f0a72383224dc53728b9124e00f81010fd6087403e876f0ff2124ca5390c902721e6a238c02d0b6211c21a8c1d10b960d42249c101043a1b52137cacd1706253c58a8b8d19c107360e6821d803e00b408087051b621a143438009043a1dbc75a849b0926117c0cc900524ce052c02f82b304de128a24dc01f005a04043828db10d0a1a1c004821d0936124e6b0810122420acc016876f081a080c3748297092609943ce4ed783fe00ec115449b82021fe408086850d0e36c4004802d043a117c0cc814b00be0acc04f81391fbe007c3f58eb50ede1a0476b926709461ca4686945900622b3457f8b8315ce0f4c7a2421d82021a143438db100121dbc340802d043a4b1406392bf224217d42b180a104e60acc71587050406126c5f6421d82021fe408086850d0e36c4004902522420acc3b78681005a007c10e8527081a3434382916704062fb48788361052e158c0fa94009a1b1034686449b89361e72812c01f0d0236c434286870012159404d949d0a4d3f7e08087eb02aa4014204837d098e1fe42714bed8ece2fb23cdc03115fe2e0c4a7879a9b63007c937435186a20d6c0984d0d829a4632681c22903ea0a5a611c31d1de525de15b897684df09bc1368d5a982f1bd45574bf395661cec55749d596da2d7c5468aab04462674587442f95ee29fc6818aec87e31ea46d84273809a446210ec5cb25ed06f60de862e839b0fc4016414d881a2fca092d22d21ca29ea080c02d020218a433985c3182e1fb42fc874d029a381c0b8807b0a6a143c36284b30ff605d40e681251ef1053608092a500590406080814d13aa08744ea92ab00620534080801f1a1a24f4611863325890876016845f04e6007c10e8c33246a17e431a8c22843b007c016845f04e63f7c3a6817124ba34cc31a8555204a137c2fb92351c0e2f443f391a9198612cc217821d0409409630090d90c0200b490391a91986471c1024d33a046473420883bb08660b8a139d25d0c6609ca611c01f18663f7c3b886e32192031418181a7240d27560a68101003e27540188b7716fa2dbc5668c231a66261c6678f771fbe343461990730ee218bc06291cd0605308e00f814d00622bfc5668b6513aa4974080802d0c6617f43f785f91a3a04e458a923515260e1c99a837893ab007c0188b6f159a2ddc5be89d50c6605346998987199e3ddc558898912ae361c0808fdf1a1a30cc83987550ee21c7c31784b7081e43ec611881a9a1b007c01681011b2a149a5e8c50f219127560a68101005a007c2fc85fd096e04e49668d8700622ddc5668b8315fe466c1c883d11bb610020abc05b00e6055a1f8d2f913a90536080801f00622ddc5b7814d17a218cc495414d803e00c45bb8b6f1a1a04045e8801f005a4afc3198f47029a0fc2805c40925e13436080801f00622ddc5b78d0d17a3007c5c18b7d173a32fc3aa87710c5e054c2fe86010c0612dc6c08bd117ad343600f802d0c6617f496685f90f47381c91a8ced094f454c29344958816054c7db44018e3e2f44873401783820c4400b41bd8f4627ba080c02d003e00c46868b7d16de04040de84430802180c89086331706) (ReplayFast.packedGroup 6 0x1034086417f8ede0adc0ff824502fe3b5c1158e7b06ba12742068977039a1e720bfc76f03ea1f8c14b4175803e05543f58c210519049e00f8681005a1a1c342814d024e1fac700412788121fac09382030219049e03f835b02ea514c2588619024d05d602085d71ffa07440ba817f06f9053638385ac80ff00c459d402d8d0e1a14340801f005a06c403f8b4904be2db457e8b131596127c5578e511162261c3f4930d16fd01fe3408685005a007c03f81b10d0e0534112826f055e2d143788aa4855f526c3788bca84df007c328802d036201fc34086850d0e053425594610b4e08946ef826f1c560d3403a87e91b0e4ca405080a328b24a24a269497055e2b6c543931107a60c4483c9302855f1ea4574838d27e109be57b8aed14fe07043f493c0829b12ac0a682af04de2daa157c4ab029a0abc375865106ee13241bc85a705660ed61a18f3286f31dcc1bc8203081a1ba43f484671b0e459c18183050686036423883b50ae113267228b0e855f2be415786f1153905360a68af0895700d4647407f805a007c0d886870d0a1a0403f8b4916262bf412f8b6d1596127c55781e71ca222cc5dd87e91b0e1b3224fcb49279639da12fc2251ced01fe12f801f005a06c434386850d0201fc5a38b1116d612ac24f826f95f62c44564826f06ee2ab2255cb6b0d022d1c00f81b115f61a1401a8aad04de2b2424fc225279912563f48d8684df0c6c50582638fd22de203fc25f003e00b40d886870d0a1a0403f826f04c639f2137c02d003e1a0434286870362097c03f82250ca209bca3084951b7e127c5a18b09168a2a9456d8a8707a644ec46887e9183e4c4224fd4570f522b7c53e81c10fd22ba498686191de91256340802d003e08943848773036221e41a681ff048a127c11687e903b6361c94486cd177626246df945900da47bc982426f844a00d424a8b4316122d1458e826f154912967d68d24892b515c5e5872b0f522b5c56f8a9b201214aca2a407f80fe161473e85a71ad60acc1a1916685670acc24a8ac116122d145528adb070e1cac1e98ff6892b161ca4a42b395ee161c579407f8ee6194403f870905660ddc1bc8203081a1ba43f484671b0e459c1818305068603642388571122e0ed461d8abb153e124e7bb8b0e88e32b045a28aa514162d321dac917123a30ec60f8875037a4c24a074379a8b20de41e987a915822d14552838729110de65708ab711ba2a6a1bbd3cb28b24f4c1bb83d30f524dc21bbd3d315be2adc84b83518fd22ba2159caf715722be439582af218a1b345dd8989220e4ee2157caf32796342203fc0350fd20abc55e8b23160a2bbc55092b100fe2caa157cd87055e0d445dd82b313124b1a1a8d00902622b1c5b8852b0df63cd2159cbbb187626244b19309282234941538ab2855f2bb457b8af9153a09be295946484bf007c01681b10d0e1a143408af104be0532131d4610b4d097e6ef8225866e459a0a6cddf0fd22cf49e59167060a4dfa01ac70b0b5900b6016868100622df45b7814d0de22ac401a8526829b007c0188b3b0d022d2c58a8b6516fa2ddc5368a29005a2e24343865116de1cac2938203081a0beca4e916d10360cd406c805501fe2ac45498093013607045398b29044a119c0a68570844b00f4340801f0bb62e2432882251292242c35786b30c0614749199138844b1b3436581db08860b9c25687cf2065053648b8919187624dc69186cd0d9631e41124035881a0592016c01f0d022e24328802d00622ddc5be8b65159a2bfc5a58b1516760e1c68a8b6f16961dcc39585270406097c45988ad177624547bb803515621bac3748467029a03642b8425f881a269c65c8ab1152601d4075884a806b29b451486cd0d9608240498074805b00b423d801f0d022e243288409103600d40188b7716fa2d945668b4b162a2dbc59d8d1504c6381412f426396fa2dbc395801f16762c545668a6d13be10243b9847b15621c3403a81ff02aa319c802828d046625fc0fa84b7070a340c76b83051526213c0e088d3126e2554359842d0f021c8a12fc72b14da277c7bb81e706360a9c4a4894b1826227445b8e59043632bc7448a62848b1c342d04225889e00720decb6116be2b147bb8aa8805b007c3408651005a180c01881bc843b4a5c59c41bd96522ddc5be8b6516962dbc59d8d45253e4022016c81b037a1f8c01641bd8d021a143b98dba805b1a143408773005a1c540de81ff00ea1f446d784c70bfe052c1e382af04c506f638a81ff0ee606f414b81cd84ca09120dec715044a459c293402d8fbe102440d802d006b27642fa83b4805b00b420486850d0201d4633847905161ba2016c81b0dd6007c3408651005a44d42668b89006229b45948b7716fa2d9458a8b6f167614ac804872b08aa252461d88f11216258c24886b3006a1e32098d41d166504062a68b32805b10243e6807502aa0df200fc1010fee04043fc8131043a00b40808705039a18d48908631037a156c12f801f04e64d143b38101005a529c3f3879d239a14dc40e401f843a007c36a81010ece087409881cd0c6a448431881bd0ab6097c9c2821d0262073431a91210c6200b40de855b04be0404382826f239a1f9a137c0c50ab618c4890863503a220744de8273056612943ce425f820200b400f83b11242471406f849505c607bc0aa81d106be)) (q (ReplayFast.packedGroup 6 0x261c4c48a931062255c39082331f4a0e9c7528acc8ce3101c8a9801f16761fbc58a86710a26145c2fc860117fa180c4ec80d901e62a4c0688ddd0da919c68a9862f09b6036a2d2c0310b4a2dbc5bb86870ff219c4018803527e618ba343c01f00622cec2d28b8316ca441c4c4895701c600d40168b7d197e32dc3aa8b2917ae12dc300815302aa18bc28b91028b4b00c45b280e3006a00b43f58b7716de2df4395868717fa1b0c31780d90fde2c5400f8b3b0b4a2a4c7cb90f90c0217f4262860313b2037c36acacd20964bec43646c381b21fbc58a801f1676102c5e1815301e21d5430085fd185a2a4c25b87cf159a0dfc825823310da254c391468788ee129c317468580f611dc77784c521f91a062bd8bfd003e177c076943a8ce300d4016801f00ee2ef485e824323ae19c44cf45f580f611dc77784c51919106e87f841b1ba9169623b8bfd01da01da2cec5a5150a167454545db81e2409a2ebc2eb200116b60d581a709362ff2264c0e3005a3342253c153219111c65998b07157e3c7454240e3803e00d401680e3094e00c45b28b3b16962e0c30c847115fe1fe45be852718661dc431784c9159a35f46d38a9289931fe461987710eaa0ff400f833102ca132417d85db007a1b7437394271b0e0ddc3c744a7805a00d400f8b8901c600c45b28b1517062cec30c84b10b5a129c57f8c29130e20c42a6854b0146149c207862f0ee230cc1ad85d705e644a22ebc35b095627b22d6c02d01c612c41e8801f171200c45a58b65162a2cec5c18619006a16b449a93a716ee29b451489df159a32ec4c38981106220e46958ee9094e2bfc293840f257218bc11d823d047213cc76f44b1905e1f9a253c02d09621d9c25345ad9706007c59d8619183e253c3df455f8fce103c255901d13d5141e0a9840b06f912c6071881a86cb40a4694426184c2090a071c7ef0fd6247c2938471003e2e240188b4b16ee007c59d8aff162a2d945368a2913be0bac016803516de141c56684b106ee2ac41b2862f09e61dc499a854901c60c141938a930abe2fec3e793388abf0b8c05f893c8a931cac3ad823b0f8e4ccc5ec40e38e560a9c07181411742214441f88910a92234c46a8ccf1062225c72d900903f6210c30b80370aab02cc2a64549a05207321b2c2a70e56103c3f387550f8e258c4b68953106e2f642648a9322760d944ce41419cb2303c69140e38cbe06e421588d311ae333c4858d230d961b349d38c79089e152400e814101c60262258c165081e12c2283caff162a007c59d8035005a178446e8ab10a0e0c1418e8a9322ae453a283cb15070e2d949d48a2913be0804283862f0312103c3f287e715261d540e08edd19720f5445988b512ae30d44858bd9209608e42b688448a0f2c541c38b6514da28a44ef84f30ee212ac99a8b291a4240244a0894b199e20e445b85071d5912c662884b121591326077895c896331449928cfb00ed12ae10089ac893f2bec1e98ae285670acc5884471805a00d429382eb22a6101c3b889ef02a63b3a236c1c11505097e004825e87ff0ddc5be8c1716d90dde7028f8715610afe15f8f5116510d6e594845516dd0c4e5998ba516bd097e9dd8fa3276a4d044928d21001500d612f802d006a007c7988079036243b43f487f1081a0ffc1e8807d018a43245fe857d0272341423387b10b821ed401f909f13da49e4622835b261a261c4c0898d1b3620e441b831318e642d201ac07d003e097c3b9802d21da0a4403c81b10fd21fc46c38287081a0ffc1e880c5219204e468280350e121ba46df945906ee2dfc7728ae486f31ea4584437786b61c241bb91f1261a3d14772898d14fa2adc41b8f0125ea0c144f64377a1363ccca30830529623d147728ab686b70d6c57b403580f2341403e877321da1fa43f8840d07fe00d47a784ab00821ecc36189ed1df2377c93c8ed124e9097e016825f07fe43b212fc031162a007c12f8b3b16ca2e0c30c802d06ee102457f8c29130220e41c683d106de04e403e90c886ef1f9c3b7881a84bf00c41bb802d0fd6097c5a58b6516fa2dbc5bb801f167601f41bc8b29201203144a48bfd11e2119c4b9437980fa11d40628bfc86ef00b45ce435b96ce2b7c5b08b0d16be1cc4772431395e22bdc57c897315dd0afe37686f885672c148048b0e855f0c4c5c7428389be157a12fc569005a3f320e6d2d90906210c1c48424829b0e24421402d803e194434086850d0e00b49dd917b00123e8c014802f0b0e053415f800b124a4d0412f90a325c6360486d864d13164ed4221890b0e120732137c7f520ed097e3f4814c839b3a54257414d805a473a026c38d1a5d00b601687f50d0201340188b4a809b007c01687ef0ff21a045c48651009a1e845148a6d16ee2df45b2910117061cb430c87bf130e262c66788311216153426c86af02ce01d4049814d15622dbc0bfc44f0de20074085414d8fde1fe41ff8d54821b11b42b8404d803e01fa016c02d0fe2007c340802d0ca204343f5814d0e0a01d40268b8900622d2c5c1930d130e149c48c8203293a2fb406c817588ce15c2026c76f08120554633837d05060ec429c879d009a1394802414d805a1fac00f86850d020534466807f00622ca455886f716ca2ca45c1894f08aa4cec5bb412798ae413a086c02d0d0a1a04093870500ea05d40bf85270406) (ReplayFast.packedGroup 6 0x1b0c6ab8b388d8716142ea85cd164e297c59c468fa67e153a29cc1ad0ce10ae6117822d05723822257c539095e1da4276879c8d0f007c342c7a510c51a0659e8b4d16b6181464346739dea3782338c68f003e1a52299c6710a990ad60ff82b5045d12be2398533095d19c66f7860516b5193e14d83d51eb918be5b98b3f02be469466045f78b66371a2fac3372779176e066834f0b9a447409b45ad921e152c59f455f8ffe2da228bd0610a0f0d5c1a98341069a141c0e9942506820d4c28381d316320d345688aeb167e0d5c54b8b03070e32e43d48b4f116a304c05a866f174e2cb42d1815f0a9d141e1a68ad1167e0d045758357152e02d41a98b19060a2d742838b690ffe2e1c1cd860f288d141e5688b19152e2cfc51889e70d32070452986051c62167c5c391e51d5e244c60487fd0cb222dc41b893517023af49f38cf9270d0c0628380d915a22c0c4008b19070e2a5c34c8b3f278e310446887fd284a2c6418e81c117023b1421683d1054e0c041008ab48a0f2b44581880116320e1c2838b3f0c66145c5a78c911dc2499c4e68f588a2f2b445818b19070e2a5c18e81c10b26354c58c8ad116060e1c2838b3f0a2e3d0481d8daf0b92118228bcad116062c641c38507167e18cc7a0903b0fa217244e2450796322a5c62693c6899308242a744c587360a9c8348424883710741649252858b2bd46c68ac285832b4c6c68ab684bf2bfc7798acc833b08fc392415f967e4d1c5b9402d86b62cea00fc02d0fe6007a0a8c06d22fe261c5568aab1542333c80440fd86222a4a00fc151005a1fec00f80fd05821a1207ec01f033a00b43fd815100f619cc20d815501f9007e0188b77005a1fb45c187f716fa1cb400f87fb162a05442798b3b14da28a433986990ee21f9c1e88527080e2bfc1c6806d130e26044c68ccf107220dc12f8ab1054e1094214832706de0db411d815e84bf12ac262415f8316057c78642478e5a348c0bf86ca834b302c0a9c51d1289054612380310c5e054c0ce81a502a200bc5fe4153806200b43fd8b150fda2e0c5bb87f716fa1cb400f815315fe01b44c48c0b130e22c41c68b3b048e18bc3398527262e1d5412f8ab11b96233212fc40f04021f940b2825f1525054e0188b77005a1fb45c187f716fa1cb4123862f0ce6054c20582c51312255c3f3875520aa1c82262cb6f20122ca2160c02d0ce60b0207ec4771f36101c07e44b180122492235c74120710b166f883850a0d0b068a985130a2e47b492641ed870e3afc0f64247805a19cc3fb87fb0fda091c0188b7717062df458a872d033a04e41608aff1dca44fc57342c1805a19cc5ce425f99722b320cec02d0ce617f424d819c81fb00b43398bfd01fa15ea123c02d0ce63f320f5d37f15e106de9498986830b110c32641578f522a920a5cb3d15e22b6459c8aa301c70e346cc90790f8900d63d49484805b00b401a807b21b2432201ac01f01c606c401a802d03d61fd43f0814b0d0a38ba0a5c1eb036e038c00f81b1006a00b43fa87f10fc210440a5870922461e6c85490ab28e5052e00f80e3036200d40f587f508221f843f881b7005a055c301814a82af06dc07187f11b0e1fd400f81b102ae2cf459c8b35043a2c6c12386ef0d2d055e00f80e3006a06dc01687f1215639f46c381b103d61fd420887e107a2097c160814b217a443c0ab851b00ee13142fb864f030a269405082f901d61ba4622870b1f1a49e446891d908d627520abc0092192055c85f414b8e9a007c0d885fd0bf234140ab8077098a052c02f84b119be0f2416244b1803e06c4385855e858b0b1479f41578012055c26342c1803e038c0d881b70fe239f412f8035005a07ac3fa841107a211e424d850f1a0a17e487d90bd221e2694258834306820b045469279168a35f456344b18dca0bfa160ce7d1b0e0d0c1a0947f08d649e212fcafd15f22c044868aee848f39f46c389c314a228345998b2f167a2cdc5838b39166a2c6c6c987590dde26244c58c1f18fa302c48593dd08a606fc9ef41eb81c6007c0d88035005a1f9c3f887550ee22f6c12f8009293e1c2414190be836f1fa407141938f522b5a08ecb3716722cd410e8b1b0dde091c7df40e3803e00c459d82c116ca2e0c5bb802d01c6047426484b121fa131403d8eef0ff22df4817898b121626244ab89871062333c39690ff1baa0ff425b857b0b0a2ff41e884f30c322bfc5368a2913be2dbc3408fbf220616fc392875b0126027c549823d047217f4327815d1dbe06dc35a86af0efa14a40c9810b26763d140bf81ea8963038c23b811d81c600b401a80310c5e16b46ea8755003e2cec16084c9023a12c487e45a5a6fa30a2258c4b716ee2d945c184b10ff22df4817872d17a50476071802d006a00c431785ad1baa1d545b2801f16760b045c1861909621fe423a811c85831324071802d05821fbc2fa44db914a467a160c03101c600d4016862f0b5a375416084db19de24f2160c031005a038c01a862f0b5a1fbc58a8dd50fd62df43aa8b7709922d945b78ae70312007c59d8a2913be348459485db08ea2a4c5fe90fd0b3e0c440e080d91f2e12dc2fe8fbf0c0627644aa895912b609246d2890b106e045435a93e70581132600f803116762d940718035005a16948a987550ce22e0c30c8b7709921db428b8b7d10362ff4817872d01e6))) (q (q (ReplayFast.packedGroup 6 0x340c19b811f0d1a27cc039897c94af16146d38b6916322ad45b98c97170e2a5c5968b7b064e070401992cf14ad369e2d98e5f0f4a2d0c5848aa51de22d345a3919d15e536867198b869b3f2d0c5a68609168125f66818337023e1a344f9870318d616cc53780ff22c11a366818337023e29bc4e6803f0e0631ac2d987fd0fe2180c404880b02ca453ca1b81ab0056105c8e0868d20ba25f43d28e3292fb25f45a1411f9a060cdc3fe87f10e0631ac301880910161cfc6cf811f229e4554682411f8e7e06c419b8c6b19be047c17f8c2b1b42080c0d384169b431cfc0d883370c060bfc61582031b5a17f26cfc8091a060cdc3fe873f03621fc43818c6b0c06202c9948d051b3e34242ba8683175e0bfa6cfc8090c06340c19b87fd0e7e06c44058d83a65217f26bec9ed01362782684c3371c2636b49a48c2a9a0b453c2fe85ff0aea144429c4d0390121c0c4058d090fe2301c3fe89eb284216cc39f8d7d0362490c682930d131a20dc3d38d0316d134164048d090ffa1c0c60389eb0b6635f43f88d049afb49dc5744d6192d24b147ac900492fb180c5a6860916822ef44be4d098fe2371c3018d091ac2343c06389e89ac317dc6844d5595ba354e3d48b409a67366c75c4d098fe233ea27bc04b120e13da67dc7fd0b4b1c0c6e3902d007a20244058cfb0b4a1cfc9fb8d0916322cfc54b859f038234a4697cc4d0f7d34a659f8987131620c4485854b0d6a057c28e8d509a13202c4ad8703205a38a4404873f03821e9c56c895d0b3e1abc49a8c1f18ce1efa2d2ccfb0e06202c4048dc7205a06c468493f70b4a4d625d2c7a7160516965d28b1915d6169454b4ba592b630bc3d38ba49a3b2c1c5428b3f283e3c0c5784d098e06202c0d88cfb1012371c816924327ee18646818b0711a20e3460f942a9a0b1e9c5c34d038c324dd45424cfb90124d5a668cb3306261c8c2a54cbf966a260c59b4c8d95aa32163d38b1881a739f45a68b4518b62cbc58e80d3260931ce0af8b19160624c462b8c2887d33b6c1f4922898cf38e45744c4d9c3e2e1a619cb5316b61cc45aa4c319faa153c613cb2b08aa2dc2610c60f21a1305e56e83df16152ff65438b431a962c225f6cb170c1e2c1a5edca9515662c5c9708b0097a70cdc6e34bd19d021aba5e0c38d0f892e9656f8ad515d62ba453e8f0315a52e3e33c85b90af9298e3d38b6894bf416408d4a4f96d2291e3d28b428ab315648ee4a3b8f4a2da250bc7a9168527ae3f88dc693871c4460349bd957a3bcc577425591c22394426804b0a0a09524d6c1fd17c5267e7799217140d25de7db90a506f9257656f865715b90b0e2d982c3014615843019253127b25744c640cf8b66033c2b08823a3a6158a067c5b3104619445f0809b1476033c02d8460904716cc3dc8353060a03dc4bb8823170e2d9c54a8ae9159e2c5c0e083df127a109a411c99f1162261c45a890b01ee16cc3dc830506a625dc41189e7146229d458c8b6916e62cb454b8ad115d60e6c2d481c11c063a3c35986af07ba0f6c290861f109a014c67348238b661ee41a9820721aa3a344ad8fa10f4e2ea465d89b3148229f456f87450c3e208c618499f81ee16cc3dc830506a6028c466895b01ee16cc3dc830506a6028c46690d5127a0b424bbc0a311a622c446690d50146234c45888cd05a224f44adc7a715a924f61cd9214919b2c645688ccd170d0b0e4ad88d30f4e22c455b8ad51d2e2b4a07bc5b30ffa1fa440087ff0e161ee4a108c07068203dc16186030c8218cc3e784610ac643c49128be108ee19443498dfb12ee2e0458c8b69165a2a5c5688aeb160607042d4852b27da33c2161c70b28421fa42d987b906821ffc07b803f180e20043fe8ee11a1e3d64466893d112211dc230805b00ba033c6c1869300f20b0c372822a92ef25644cd895d906e256e3d3892092b3094c3d38ae515aa2b4c3ab8caa912315fc2bd81ad112124f6230892b80ba3822492c3871d8633c2490cadf156e29f456a8f1f15a524763018ee0922f48ec02f48cd9e8218cc7884891a1f2213e2b088458c82118207bcda917ee365404d80f71e821a4c7248519043e06320c0c18100d120be6b78d44830320bc42281809097173497b4845905e157c2e6830920c22ad2417c8b116e60d5c55a83551632079c1a18aeb207a0e6c5c38ccf0ffa2e047bb8b7a8303157c2e68b7308f622c4537906117023ee455a804103ce1e8c5c388010ffe38b42218bc10b9a04dc099856703023fca2afc55f00d1207639e8a468abf20c459f847b02be157c40e882f16d2152c30c9430905f202440ecb731702333c59f87e5a0122dea2afc47b199e20742af8fb90fca2e1a2afcb3f0b36157a40ecb3f0b3620245b447e5967e168c54b858508f6057c5b98b810e763adc69d8ab48fc3202c58c47cd8dfa0a9c4598c2720551e8e0f386f10e763dc23c7c8b119722cfa3b7c60b27b51db659a8b530c0a2d7a39fcdef16b62d9c3028b3c8e4750a459085a31515128625080408e2b2ecc1cc8ce68d871b0c5ba46f9814627b236ecfc701961f3c5fd86d588be159a361c6d518121b0c60f834318761ee43758a4f16fe1fa439f46d58f4a2e043f487a5170224d41a18d8716fe089436a87f520c208048a7870b024645ba36ad46106860104a308b270b1e18243298de10d5e261c0d988310842) (ReplayFast.packedGroup 6 0x4cc09b8801201906861a78d651d1606847f547db8a561bc45398eb911e6366c41b896522761f6c8094d2996622d4465b8b5a947714ac51d4d1da212391a65fca59003e29d2639c65d0ca62bac00f8adc97b706fc0b1842c97a317342ed8b950f323f9c275864a94af1efc3db8eb692f73dc47fd468d8b8a3de22a9c8090aa61a343c9c7f116d11a362a980d3066e1fc457587a912f61a3432885530f76034c1a68337060a047c40585a516322dcc55a8b4f038236545f08b2d01b216a401981190f2621b2346c55301a63dbc08f880b0d1a25ec3f88b1916e62d3c0e08a57126a1e4e60f879294af1abc35885a90a3a3544596497d93062d524bdc0d3069e154c3f88a968d1b154c06983370f521fc4575455381a60cdc3e98dc712f6034c1a683370f761f4c2d2868d1ede0d3c18288090e06202c6a88d9508ea2fdc6d485370f221ba40d691bf18961a4c940855292f7034c19b880926a91a36069833710124d54405811f01a60cdc1a687bb0fa61694346897b069e202471487a715aa257456b8e39038216a49df497b8f4e25a46b080c727ea4a72346c0d3066e0d3c182880910164d542a9c68d0aa63862346c11f101647f22a9c98d106e38a43e983e91e02256a299c7d31b8d034e08f88090e06202c7b387f10ffa1614346853312fa2f440698e4d14ae40b42de803f0aa6195c5448b0b197e2bd22a9cb19152e2c0c0e08d291851034e381880b1012047c7b387f10ffa1a344be8bd101a640b42de803f18e6154c6268b1916e62e1c54b8b2d02be2c0c5e08987199e20c4368933f1b1d154e06987031016047c3f887fd0d1a25f44048f670a662f4481685bd007e31cc32886630cc2347458b8b71152a2cac6138b79241e07043ea85531afe244c4bd883717b535fe2c284209ae308ec1b6497b922620dc3d3842912f62ba22a9d32916022cac5168a710b0a0e146b88ba104760b8c05185531212254439384b70c0135c65808b1707120e2c54a81c113c629c42c288430a4a28ee51d86b4829b0e2c0a64d1d8ffa25f406987031016047c3f8868d10123d9c5e8902d0b7a00fc639858523fa261c4188d1d161e10845824d1d8ffa1a34381880b023e25f406991fd130e20c43f888091ece2f4481685bd007e31cc2c28d1d15de108457c4d1d8ffa25f4381880b1012047c7b387f10d1a2f44069902d0b7a00fc63985851852261c4188cbf151a10845414cbf8ffa1a34381811f1852263441b898710620e341ec880b0fe225f44048f6717a240b42de803f18e616140e08f29216610a414c8cbf15c2108456b4cbf87822a842108aaa98e72c1c59f8b3d15e234745428c2907b20e3478181c1131a0c9c41b8aa3085225ee10090e081a71c0c4058809023e3d9c3f887fd0d1a14cc4be8bd101a64a6459f40d38fe225f43fe88090a6625ec381880b023e3d9c3468bd1197e5184639865d01a532fe3fe87f1101214cc4bd87031016047c7b3868d12fa2f446b8865d16322c0c6148987106232fa6b8c8091ece1a342ec87fd0fe214cc4bd87031016047c4be8bd10ca22d3c5848af3150e3c0c188832715b62a94100914f2252031265fc80b023e3d9c3fe868d0a6625f432885850a9a028c172932905c609ac88785fc97a32da45b392ff130e291c418902d0b7a33424bec5330d1a1c0c3fe87f11ece047c40481b11c9a15a481685bd12fa2f445b3497d8b0a25f452b87bf130e333c4188cbf0cae32440af854a997f2cc458f8b531512363c22a80a322d21b4252bcb870cae2d6a4becc4d0cae30ca299c7fd0d1a1c0c7b38585023e2024405897d0a662ccc5838b3d165e40b454281c10d5e24d460f8cbe8a6725f43fe87031ece047c404880b14ae14cc5a18c9d17a31c0c816880916be1a3408f8b611306315c66845338e06202c08f8f670fe21a344be85850a662c645a7902d0b7a2a5c0af88af83822f42299c7031016202408f8f670ffa25f452b85850a6630244188935130e1abc35687bf09ae47f4381880b1012047c7b387fd0d1a25f452b8831130e1f0c12d8585181224d48d08909110e300c0d88d71205a30cc6bf85eb097a260c38b8a1d13a62c3c45787dc9aff4cb45884d719062261c5a29311168d14ce381880b1012047c7b387fd0d1a25f452b85851afe2d146d381b10a9614cc22a80a3163a0b8ca3083851ae22ff26d3d3051316242c069946117f935fe381880b1012047c7b387fd0d1a25f452b8585205a16f42a58da7036236ac22a8b0f151a35fc5a94dab960a2a0c58f8d7f83823f5435780a3126a35fc1714da79a5e11545828a8327924b92697cb0f151a4f248ea4a578b0a2d9c58b8b71169a40b42de8a95165607043578a3b9d6224da4bec7fd0fe244944be94610ffa1a343f8811f101228ec3d28b3f02be36ac41889871a5d25f63f888091476202c3f88a57023e1fc43fe8f670b0a44944be86af03824f8a681d129215925f63f8811f126a307c3d28b730f27260c5bd468d8fe23d9c2d98dc70d1a29bc4e6803f1ece16cc38185850ffa1fc408f8809101608048a7822f00aa1e4c3748ed50936393482e8a4f1a061e945fe8b47126a307c4be4d0396322a5c5ae8c4d038219ca52bc7a5163125f65a2898316991a364f987030d1a1e1603980750f091a367b38a6f0ffa1fc4404880b0bee27342d989ed0146295c3718fa8823f)) (q (ReplayFast.packedGroup 6 0x13b427789f3a58a01ca4d6c707057a08a248bd0cd02c9031e1718075818e01ce039807480ef0d1471e83bb122d01d603b807500511e860af893083eb07d411547859676183c5ac46f58ed61da401442c59b0e4784162860919b91bce5438aa5163a2cbc0068b448d172d346cf8a8715822a9465d907927d10dde54686f114f10a165a986f1154d03d65ab8b4915962a445b18b7f0b26194c0e086091ae9036e34586eb0f0a036c1bb80f50dea323c3798cc316921e843dc86ed05091e8600f8b570b0a17542e785c915222d8c59c86530c0a19ce00f8b570fea2c4c3f481c11b0e19cc5bf46f58fea0804255834120c252e417f8123007d1bce07a868b0dd61e141bb80db003e323c66184730de60ff420382f3139a3ccc3dc803d0b0a173c3f187e905061cfc6c3851b0a3a1bd43788aa9154a2acc5518aa71bc235bc86346f596be2dc47358d2e8de7007c37587e70ca219ec3f487f50dda16142ea87b50b920bf439f80d92692027c7678f8d10da4cc43788b5f1a5e2dc2376c7b92296392207ac68b0dd61e141bb8029212233bc20780f504021b9417e8c8f0f6a452ca1343778dda0afc1bb8201095633bc01446ed96fa2db437a86ed155e00a41008cee8ddb1bd43798aaf09562c9a345c07d00f244fc736840d040619c403a83030fe603ac34587a1168a1bb45a4468b8cf619f401487f716fa0ddc4d68b150cee2d2c5b7867b0cfa00a420686510dd60ddc03a81ff22da1dcc3748d0d159a119c06c809b0fda1ae435b8b830ac22eac2c58987123215c2344c6890d1611d4122802893df0cd47454187830e192a4f4cb19003e2c2a3cdc40d081e1e6c01440db81f227a406d8b9f060527a63728203194925be23a896f0b7a15fc07c895a92eb221c4c049698d161a2401448fd8f4a2c2247bc52b0c121a5a46fcaad06822b8a446c77b08591a1e65c8e1b15a9191e207802888330b241c382cf278a22341d44415838228ea0acc4551505030e0ac88f711be1ffc34383b3082a106406880c30702474402e82650c8e231a20cc8df0ffe0ecc4d2805d00b2191c832441591fa23dc46f87e910021ffc1d980c71ab616cc07b841519be417c20c838100fa027c7e0415991be23dc3f488010ffe1a1c1d9815912ea031c4b4497596822d0c72685a7165e18145fe89371062153405189699b8e17d619b82e282b31ffc3f488df1c9a23dc34383b302b21e945b48b5d152e07042c985f5167e18143d486af15d624dc19b8831178917d606385f505c5237e47b87e903a6237c5de90051d6a4b1247ec8f7076630b404e8ddd134923ee1458df891bf18cc0e9468787661ffc3f4868711be371a47bc07700ea01cc00448df869e0b8c05f8fc50362170403b80730d264a420d3c3b3034d1a1e1d9834f05c602fc9fd46858a5645022c0c03b19d505663fe87e910021ffc1d98b0d16322c4c0ac834f1f8a06c45838b0b0c0a195c3438d4728c22c120acc8010ffa2c4c3f48b190ffe2c341d98a810b02237c58586850c06231c0ac88f7066e2b5440087e9190923de1d982e105c627cc82f80cd034f44dc7e8415987660d3491d82e3018e03347da815900f2069c1218fd091bf0ecc40087ff161a1fa458c87fd16262a042c088f7069a237c17148f7876620043ff8b0d0fd22c643fe8b131502160447b87b513e625ba47bc8011e82237e063896e8d0b0ecc40087ff161a1fa458c87fd16262a042c086570d0e3a9c58288010fd21a1458c46878cae24d445f868690c716cc23a87091b2a215672494268d0b1e9c56a83371399160658781b1160e2c2c302859f0cae136c58285810d5a14743428909110e1a1e2f687a70f4a04e456a8b0907020cdc8bb905f05c11a162a5854d0886028c1718f6f0f661ed425a45818c0a24dc418854d01461e9c171833715a9136e3028ea718da359a258cae320122b82250c73b1bc10fc60e085a90d69088681685c103423dd40798221094216021f2cb230e562c92137cde31669054e2e18fbc80534624004ce2d22f61a1400487f31f45002e0a181b507ae199c06e84db10a9002647b801f14b609bc9da8699001227a4005802f00521fa48518a1f0fea41dc1f294270dd61c4c47e8fdb25ae378463e89890886302c0a984ac87cb23dc00f80090d32287c716917b14b6194c13793b5215a2ec42ea85c9192a25d43d48fef12d22fbc77e426f801227a4716917b005209bc47d870b07ca1fd4a0b834107e109be00489e9001623f4716917b0962237c431801f14b6194c539826e896300243438975192a12c447bc8df10c512c600482071c5e3bf447e89e900161fd45c984b120ee27bc46e88f6972738b45c94e2f9c5a002401490ad2832418a46fce2d232d1a1e00489e9001623f42958e2d22f6450434388de9c5b46b43d891ad0b7216f40049019255e27a671787f11c5a218c00487b513d2465a717d1910fe2218a716c00927f516962d28e1f869a034a706c3571c0b1ee438888169c0315ec2bf86830cfe3e5c14690ac9bf7158c2758d0e9bab1fc49fb4be590160d6207fc1ad17ca03fa6ddc475214136c659f8619170d36ae613854a9b5338fca1d4da7965a2af458285470d322a0c92581d3163e181432b8fee8e5f1cbc7b24d7f869235966be8c1a99f7034c19b8cfa987b115437b859f0a5630f48044d618b660d3c2ed80cb17a2) (ReplayFast.packedGroup 6 0xa9c39584a51eed3f760f3859b1fb93fae3d38ad715ca430c5744fdf97022e1c5968b730b3624327edc80915bd3f3e3f990d694af1bf422a8a5694c72d8c3f88a629f9b2eac3d1898694af1cec52b408b9bde022a7e0d377163125d64ba85ec9f7b50a4752854b02b305645464fb5a9622dfa7d6cfa91502529453d4fa99f520c8418e8a9e9f532aec1938a989e3b3c7473c8a789f472c1c5868ea515013e865bf8b17152a2d9c6ba8b2a9eff3dfc5b04f9b8e5a23da77acacb1dea2b1a7c8c6051c6238fc546900915053dfe7bf8b369497292c59f4da79b4e2c6a7c7cc6d1ae93e369c5938115753e1e3f483009eff2a3c5aa8e3115913de657a8af114fe38c455c4f65a7262c0a7a8c4bd22653d3e47e8b189e7f29fc2d48af69e77151c22a8159163e38c455e4bb197622cc2448c57b0afe22440d68f35a1f2158a793cab715362b6453e800d15ad3c4655f8b0716662a8c5788a85188739446218f1e8de71bcc5604f0d95022aec0068b069dfb2c2c1ec8af481430284039492192422baa77dc7a91581293e5278e651df63bac3d28ac1213a2a1a77dd3f915a13bae54f8a99153a29e49b18aa2945716f42b48ac515522c846508b0d195a2bda450c34d05c5069e1538777157a1bf451541778e561bc43e38965199e1b340ed896312a63efc7d884cf0f4e258460187dd09fe2f640188d89114a307c7d785e10cd2178c32b85e9130605dc11d836f070a22847758d2d147a27e40d34eeb94da28a40d348a1948227f40d3c14d174105de39586f10f8e259466786cd03b63ec43d387a512c6254c5ec8233006225b441b82a70a6222840bb8aff0ffe2bda0bbc3b320d60e0404e8177034d22861038b8315d22d345b383370b720b8463583850e1210942148041184e0c9c0d98b3d1aae2a52298c6f10e561f1c4b1895317b208cc4b2803112da20dc6678faf159a2ae477583d107be14c45618efb08863ec2298cfaf15723bac1f083e313f228f4378872b0f8e258c4a98bd91f7e12f45d088a10a6207940ef823e9df72adc15387d3040e074c9a6837b037a0e143d2899d158229ec4ff8e8a9dd71bc439587c712ca00c47d78acd12c6254c7df84b712d6242c4b08c03183e333c20e87d30eee081c3ee86510f4a1e9c5608ab71df62b0c0e98eeb0bf218a46ca86031bb93bee2f1865713064f3c0de4ef5957a402455f4715955a1cc455540198032400c38a82d682b305645424ef187aa0f5c1c49170906b20d46ba4ed583820c4476a4c398d5e30e43564e579582395c32e801f15a103260648efa8cfb21542bd446d88da2c120ecc1d9180119ee33d867c9ddf1bf48094edf9aea07042f186b29db716e47324ed7950a2c1c59981c1092e205c46b801f12162cc439f8c8691331bf419382a7071a0f6444c808c9dab3f3c6ba467d8cfa00a2699cd33126d39ee44188c28fc30d5c537416b8a2a06b4014402b84021c1c6e6914f035605ac01586e901f203ac3f08f8f007e14f4704822c8fc3080438386e9225200a415b94371cf61274a27879c864b1c4419281070ffa451c1a08b871016202401f8b1916d20e6c0e08b7307822dec14c882720f210b2192c325063a1f845c24ed1970e2da45ae8da118c7378405ecd6f2041025608c811b012a02f2110c3431d163dd463182209d8b3dfc3df4ec38e1a0d043dc8ebf8b9e205a75ec7a715b91136410844d10853ac60068b32832b0e6c0ca4eaf89d6158a756c2a70de2084a74ac5cd069e032c0994e898b9a3a061aa87b89cef404c58c45a18c0a2d742a38ad1152e167c3018e770eee1c2c1a68c07060245dc596803f0a560a242fe91bb01a2119c17281db165a151c5b9815f1f723c9c24542898cfe1a0c2b982890b4200a273bc699290639dc3858c070602176273bc0c319be34249ce4367956a2b440618b03152e151c34c85ad29060cdc1b38cdf1a1235f406890c91856392603d807d082d0d9e58c82a70382167c34c8b5d1c9a1abc49a893f117e20dc2f6899d06ce44ea2d6c5470b5a2cb418087e58e121f222d6c54708f6166c5b9815f0b5a2eec3f24a4b8c0a2d72180c301167e451c07b8dc68603151c283854714961ffc5b48e4903a63ccc1804e49a8721ffc7268e491cb3200458c4a4b9496524c59f4a4b869a151c4008a4a9c9310742a38f330ffe2da452591e50c0a2d740e98300949750e40619483052b034ca30871318a205941008a4b035607bc20b9089052a4bd4374462f97022dcc5bd872b0c5d391e06188169c8b2d5c720cd2916a538fe5938d6716d938f61ab85c120c138e67f78a869c5f1fa46e34e2d9d4a302449a8fef23f1386e5618b0b16a23fbc5444de392ce1ab26eecacb14f62b1455d8abd1aeb14ac1f843ab92163a9a1bec55d0ac2117c78483ab06f90eb61d6837a9ab72cfc5998b31043a40c2037c06f010134be3fa8b689a1b168c7ea854b0f9602cc054903499ff028c16d8f3b0a9933be3048f7f1bc133ae8b780790511337654b8757151d32162ce858b190a16142bf857b0cee3374015459d8b3a486266ec585190a48c42c54ca5952e32563d28a86990b162c23a845188a22a4c59d85a316512f163df8b869763195c5994b9f9642195c5964b9396e62d7c32b8b5293a736244e94a5b95ba181456f4a3b8b0615f423a85de943f06bc67f44ef8eae2df203bc07709db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fca3e8d968453027c06bc01f102d0166039870b06a60a244068229085201641189471007e00a43418f3080b30d4c04d870b1c12016406b9439007e0ad4865802884530a241a9809b0e16007c04f8dc704023e64114906100aa382485e8d04885301cc33f84771e6251f48bc842885130d4c00f809f101a10d46e682888853007c04f8e1685231a0c03d884084d32034764411d94ee371a04dc073069a3dcc00f81d3013e026c35c86bf101a360a04dc269013e387c1a6801f0522269404d8c51023a2bac8c294391b8904761348291134a026c62887a7069a387c00f811d08510a4604f801f1c3e205c1a6843102ca0a266e394391c2d09a61a68f730e16387c00f809f00ba07bc4d883bb04d2205c118826d8b9e00fa04fc09f13b225bc1e1826d03de26c2136c26d12de0a44144851309ca16843d8857d0af63e5c24d4513866e278436c90f285130a4401e826d013e25bc400862d0ffa007c0e9828900e6144c66f8c6b1a1243cc06885d90dca0a0c3004513803e0a246e343cb86ce2da2144c9730b420a2403e8477040a4a5428986e885131ff4136807312e61684144809f12de18b400f88010522074c06290c9079602743da89ec92e71684136896f10020a4400f81d3066e337c4f08a2301a2392486445a1851209b404f896f10020a4431686030ffa007c0e986510d0619fc01485a1066e080c87989e08b431a544ac89951332333c48581312852502435785a116260704548496f90020a4404f862d0c0609b44b9896f0ffa007c0e989970a2e2cfc58c8b69152e0c045968ad102be16149af496f92e6200404f862d0522007c3fe826d03a64d944cb863712de2bec5788c05175e47a24b7c96f12e6200404f862d0522007c3fe826d03a64d944cb86370c06293c5f58baf187a301458d821d150a2ccc2388f4d07e130163ab924b1a4240246029422987b2d845478b371dba2b225f5c7a526e12ebe3858f3108ea16f464d867f293125be3fe826d1002027c316801f1d92517c4b78f4e949f0f44a3183e8932f2c4c5c0939515f925ce400809f0c5a0a4400f87fd04da074c9b286031f5a293c14486951e222fac9c8429190020a421e3cb1d168a2d0c4cb8b468523027c31683c70c061ff4136801f05221bcc73e89731cca488473e89731cbe1e9458e8b43132f3f945a44973967e2dec5c08b2d16e6402460784208523027c31683c70ffa09b400f82910a1f38f46e3429185221e9c214c42915c50a465bd85a11701027e3ff850f013e09b400f81d30686007c03980eb05fa0bfc874829123911bce1a185c117321b5c640450f803e09b404f84e510021ff471e83c70a1e4d742d0c5a10de64dca2d0cc8f1876258c9a8872b0b4224be58c8b69156a0fb459646f3925e16863d384288a1f007c7fb44e5803e371a214cae115b22b9456f8fe515ad0f1e00f8f3327a60d0c6e3828984da1f9204fc26d003e01cc40087ff078e143c272834d013e0476a1c8dc6813f1ff413683c709ca3dcc1a6870b013e200400f81d300e61ffc28783e9059200fc2ec8c8d051217e42fe8583096e04e404e84670dca22841178385053204745c08afd16c62a4457281c11b923c1c214411d87d21ff408e8b3f16d209be2d085ac823b1bcc137946b02391bce9a891c30de6234c21284290622070456f46f3999e366c09889732865139604f826d0ffa01cc40087ff078e007c28781d3132e1ec43da89ed244603442fe86510a22131c27287d1070a137c3794997803e09b43fe83cb0e12137e3e48dc687971a5496086952866371c3d3857d15c22b5454d8a7d15be1944539409f84da1ff403988010ffe0f1c00f850f03a6027c04d85ff0bfa0f2c26f86511c5614448898575098e01744d283851ee64414379c69512b226544cd8ccf106e1e9c24b8ae5096312c456b4695967e2dec61e8b808a1f007c0e983370a1e35f404f870b1a0a301a287c01f18562fbc8748c60878f1ffc40080730ffa09b400f81d326ca143c2ff8f0f0bf2027c4cb83c708c61a54379867f175e3d2441983d1188a4d9c5f5cf1124961c8c8e1845524c63bac3ed8f0c8de719c42ec86f314ef0d0483043c7803e1c245f583c70ce236b453b86ec932f19443fe826d003e074c1f48dc71b4e2fac4cb4da7967e3d945b4499787d231149b28959132a265c4cc8ccf1816242c09894291b4e50243778ea08a1f20043ff801f04da074c03987fd0796137c713932f098e144428785fd013e160c379870b28ee1ba2379d47328ce1e943794e2789ca3d5261ecb69152e2cb45b98c3d156936e63d38f2715c136be02d8db925a51a5671385f8878f007c70985f884db18cc34a8f412076488c6d787d109ca4eb42e6826d1e120f1a136c7fd1e821a543198daf0fa240ec91184e50ea209b4770801f1a5a371a6d7cf41275a17343198695207620044f9863324463c246d783c79a6a131a16ec18304d60b741e34f418c661a5492e8f410b923d642fc87ff1a1e3c3c3388801003e392432881990b9a01543da81390886151c3fe89c508c20bf43e883851b5e0b940ed8ff31fef094c5bd4ff3803e3fcc9de8c909fe725644c988a525123fcc57e8dc915c93fce4ca8ccf0e561b42060c0c100e51a563198695177b15740cc815582aa01ca34ac7ff0c6616cc039801f02aa2ef469a8e130d2a43a476744a58dfa) (q (ReplayFast.packedGroup 6 0x2bc45428b07227a2cca472caa90cae2a9a470ca8b0cae2a22439cdb116d121c66c68873157d212e5818b3f152e2ad4568832121710aee15d906090831e9c3d28adf0de62d0a3d8cf3f15dd1b0e2b486990ca61b0c4bc476b81465282361c01f16ad067e02084f720c5041674a834f0b9a355c0cf884b0f320412360c0cb23bd1afe18786be8c9303e436086490686456a324c6491df11b0600f8b570fd22dfc3f98b630c121fd45898afd0d8217542e68b391852261c4188e3e8d832db400f8b570fd22dfc3fa8b130fe62d8c3048afd0d8232ec4c388b11ca234ec55746c18c922d245658b6d0d863be2324c5c101da192235fc1e7042d19268168acb01f2007c5ab85c11c7a1ee43fa87f316da2abc1828b130fd22d8c0f38b7f0c12085a314d30118d113de1a785c11fce35843608d56882f17041aa80ed0f710cae62f82ce81db01cc36b80ed0afd085e6b68cba81f300c45be8b810f4a1e9c5a48ae50de603e2017ca23005d03e610b862901f22ce40908b271522168c5c087a715ca1e945a4803116fa0cdc8bb832b16da323c2188c5c86572e043d38ae50f4a2d240188b7d16260cac20b807d00f2362ca0c432b97021e9c57287a5169200c45be9177155e0cdc31483d101f22ce40908b271522168c34c85b918d61bac3ff8b6d16fe31741c290e702422c9c22a83270066168c53489db130e26346678da5112e366c41b8e1101d20cac27b441797021e9c57287a5169200c45be86290c92105c07d8bef0dca287a324c0311c8e2df2314cb810f4e2b943d28b4900622df410b83370b1b288c039421780622df45c087a51692048456580f916721e9c57282b5290103e65c0858d01f201ca0ecc1e706423a7444a821681f300c45be8b6d0e162abc37587a5169216cc3d38ae502422c9c5348a2513b603e45f0857f0a2a1b7c87990ef05fe2b2c1e8812d035e0c141a181e71d3a2c4c0148a91112a2344201803304360c7c57e82a11e3e4c8c7288b63116622b43378bbb10722d5c3678d63233e0db422981d88b1b2e043d28b4900622df42d987a715ca04845938c6b0f722b2c1828341067a0d0c5578b13152201cc07c8be10afe14543728b6d191e43bc0f38e9d035e2344014840315fa3c7c6568b630ffe361a090c03116fa04845c087a50f4e2d2457285bd08ea16346c58bf08b5718242d0c39b1976143e62c89a682431f4c23d803116fa04842d085bd0fe63e1c7b98b6316fe2b2c6c3850e8b4304840188b7d0fea2c4c9e98ef90b56451c314412180622df42d085c9139a1fcc2d5886302422fda2d0c03116fa16843fa8b130b561754314c5cf1692007c5ab8b630ca62ce43028a91038216140188b7d0fd21ed407a86af16fe24dc49a8831183e3f545e491628b5700c45be87091df21fd4589801f0fe61ee463587e9068603d22d0c0310fca2df22c6c03116fa1e9c2c6941515c916360188b7d0f4a1f945a445358c0a115437b8cb28a2703dc209450f94d228944ed82070592007c5ab86091bc2261c4c4898d1162255c41b8b750a1e0c141ab835306822a445898ae5294607041cd90b3207a02c44d4842d19f20f741ed82ab1ea2229c5b6889f03c22f7c392450f803e2d5c5938de1130e20c47ec85d50b922a447188b3889332384472889f109a012c5ef86591e2d0666890855d0ac2066422f8648886b032c7fa44298b66270a209c5b30f720aee1a9881683eb016404f801f0e16026c05d85b30b92171401f81f51c3e0d3440b82b71b8d0ae65bd8b73170e3ee49438826856f0f0421a816483eb016404d80bb0b9200fc385822906a607d415c422980b2026c05d85c9007e171404f801f03ea1ed411442978dea1ba2114c70b0452205a148c70b085107d605d8059040207d2144cf8d14fa2adc18e8ad4845308bc11682bb1c1107d62d984e481d72b7c6398ada8177016404d809f003e3dcc8308353017603ac40b868d269a18a42d540eb8ed61da407541d396322b446268ba8817741841a9809f0e16007c11480bb01d611cc374821f096614d429b881681d701cc014829101d502ee11480590e1641841a08353060a3dcc04d809f003e01f40ff8245031a01cc05d93f7102e384c15b88710826074c14b849903e902ee346934d0c523c2405d422980b203ac83083411ee6026c385801f019e19bc3148f2483a715742b1860301463c244bb9253130e26344588837119a4a2491091fb0e62267a075c01f0239026e2e68d3a80b301641ab8f33013601641ab801f03a603ac28782890452105c6e6450f8e1601f40ff86e91c7a11e2144c01f0a1e0162075c059003e03ac37a82291b8e17040788ffe84530d5c077914e81d7026c02c83570452174c830409b80b238f402c801f1b8e01cc0758f9880b30164405801f03a6026c14482b500b2027c404938f26a624f498642b58e160d04a1c803f05690a2604d870b003e0a2401f8dc708530d0415acf930782099c7044289813e026c1448059003e074c4049353192a39943d28b431612294c5604289803e145c2e7938e80b3007c04f805905120ad47618dc6856b0a2402c809f1b0e026c00f81d30852437472f8e65194a0ad405a8b1318462bf215ac0b50a2611542d182b48a272c1418e89bc8853361c5b88b3d152a2dfc5a68acf1656309c2c682b5816a1bbc660428980b201cc11485b90cde) (ReplayFast.packedGroup 6 0x10e453f8aed063a09544db8a0115ee106c4c3898b131a22c44858837085e380c13c8229228e2b4c64683e907ba37cc0f487f115fa1ea47218af31c4619446ca422996022be469d8229217520be1d280f719f50e960e891b7087200f454e83a5131a24fc41787ff0ffa2bf42458aed087229fc12a8af71aea2bbc4318cfb8fd2384a417c48b15da074455c825519762c021d2c1d1157210e453f848b15da0c7445b83a51602494416743a5913a10e453f848b15da1ff457e809115de1ffc3f483a51605122e40093c3105e0d4c83087f5091520be57c8a9d0de2074455c8b010e76095494287be8873074412a809b08720d0c3798a6f139a2bcc57e8aef1aae1fd4406880116062bdc5808cfb105e478a6abcab915f22bf45798a9d15da355c3f48ea09aaf3f345804afb8fd22e9221ccad3087229ae3fa8ba48873026c54e81d115722b4c12a8aed08722c0435f8af88873386470241d183a210e442bc09b0f6351840cf443988721ec227dc4fb27ce10b45d0839d21ee210a3dec3dd036a10aa3d8c7bd06922bb41a68f6f060a074456987b115fa1ff42a98b008f6329fc57b81c1153a09543bb82a70f522bcc4318aef1d9a1ec40198d75126e24fc6d28897106e046442b8d128f7b07443de8a9d1ee616cc6df47bd939a10e457b8aef01a62bf453f82550dfa1ef43f487f516022bb415390bb10691ef60e893588873389c0e8c075066e2734099803f01a60b8c172826b13ca1c2c0b283c1056e4222099c337139a026c2e680cb0d823f1c020813304d6176c6ab80ef00be10e40e887ff07991a9e03a856284ab09543de8af284ab09547548af10b8a1a9c57c87f3160629dc54e880d15da202457e86031dc2110c775481d976e0c0a3decec704a91a9e7138254891716cc709425595ee095457e87fd1602182457a8ea915e2180c2458d0f24ba3b82245c25515fa2bdc3fe8b010c122bd400f8e1284ab2bdc2458b030f7a095430e86070d4d1ef630f860b0d4f3c34580448b95ee007c6e48af4859b1bf44a2425584aa2bb46d3825515da38647548af115ee182457a87bb0eee180c19e91e90b663b849f787b884ab3aa4578825515de0b341d28a9d228e38621d2c777040e00f443191e8859b3aa45788f051399095623d8af70eee3aa4578825501363b34245941b0eae2bea12ac48b1d522bc47938af708f61f4c3bb8a7f0f623c3c295847b0eee26dc5228a01153a3b34a0d894500661d7c166893f11e63c1c247881d04aa37da166c32700660a9c0e08875113a20dc08d8091133a29ac16687bd0749122e7548af115ee14ac23d87770c0625944b5896d1b36242c41b86a71e7e29fc0e086b30ca2195c32e8af515e616cc7708f252292110c7b984671d9a122a353c47b083a2bdc3e98ea915e21ec4353858f01362bcc54e80410de613dc1538ad307d2500c2154f2795ee3c9c57c8a9d0cc229cc53f8f3f8f4e2b4c37991e89e4f1f4c3bb8f0f8e16144c8f44ea98a8e3aa434c860524863c3604f8af49e0f198c9ec481d8dde14ac24193e50f1a1d7c426881c9e0b0d0c70c4eeb9f622bea763c7f31d413aa657b8ea915e616e43f987ff16062c043078af5187e362c70c4ea98ffe2c043078af5003e3a863d28b029d2b2ae44588e47a36e0652715c4752331389e5698e178fe62e92709d1e9160538260ed80909c0b1fa45814dc98c124ee26d8c4a11ade35d26d6c3411c090b0e2d994351386202c14488090585321e2c285d50b7a29fc57981c1190d369e4008b009b2f17343dc4d3b95722c046cb8ba884532bbc4c3803115fe20c434c822915ea182469d8d670f621f845784229883a08a269dc98700622bfc4c5890b106218246b38af1013629fc0e08d3b0d5d365e577898700622bfc4c688371316242c4188b0115720e6c20e869903ea2bd43048d6715e2026c53f803f063a380c6ba829112e61fc41f44d8384020c0a6b8c4770af52f367ba8cbd03fa2f326b6c5bd10f200f46a8870908ea19f435d88c49ac31ffc5804d3b8cae1fc45814d0981460282682c80b15d933ee328865d1d362bca51fc663147d338636686cb03c211321b2c6f1054e33dc8148365109a20744a248859b1a221495c4319904a208442883191ae114fe396875711ed142e29f850b0cea15ea65ec5bb1d31297e52f854c99672d9c2958b7e9937163c9ee4c8d851251d214ad1470529106620e841898e71eec98641778eae05da262c31b0989249618389248a931bc42a44c698ffa3c120cac31d0329318600f8516802f164c00b4c5f80e64faa0a7ce1f19f501ce0a78072817f02fc039409d813a01ca049c09300e531663798c45a2ee0ad2046cb7f15662c5c0468b2a97db2fb45854c3d862202d46704c2f8c0a4e92611cac116822a1c05a806e980b2d6c5b3865316992fc632480f491c3238454b4beba0f247ea5e4c6530a564084359860913b12ebe3248a9091c32a0c54588e11d51293e2a38b810b8a3b446484723a8521c8c599469d98ae3e8a093cb171612049c6f041b795862d6c56e8b0b036e1a721f6ca9b07da2b5a511c2a713c31d3c69249d996ce2c5c0e08a94937b15bc3e38b0481eb03d458949b1955241fc586414b82962c1a4cbc3d3227925e66178a81153e0c5456a497396fe2d8c57e8a9116263b1c89e8b5692df2d345a08b2f197a378249ecb3d1662))) (q (q (ReplayFast.packedGroup 6 0x7443e9905d1cba399c39d8d8d0f4a261c6088aa4929b1f4c07c45f7867a362c62a40bb9016143c2fb80bb13fd24763d28ada833b30ec60f86cb0f7e110c48e40bb8bee0c1405d8ad50a1e29f44fe89b314822b8c570877702da081c1a68ab71fb60e6c0e092e91752261c4c4898d199e22c47b88957106e1b2c88d81e11c0633cc21688a7115209e444f8bb319c210fc67a819c8bef02ec570816d129a1c442fb494d95aa2a6c68580d3156d02ee05d86eb0bef1ee43f885f681772b542878a7d02da0c144ff834d156e02ec56b880903ea2b7c56e85a9038218246f08fe1130e262c2448da51216046435780d90ca22f8407540bb8a1e27fc3f885c915d605b41a68ab715aa2ea44c6883708f60e6c53e877710122b7c70183e107c6081c4fe8a4115c62b843d587010176253456e9043109a12f45ea49ff8aa60d62287c16d020e2ae4570880b15aa29bc1ab834f153627fc1cd850f17512bbe0838357069e2a6c68589fe95db1bdc6854ab9868629ba54ecb2315422c146858abc94d70d2c21a4a338cea33b24a1c67921311e7e19a8fc489f3401c3e1422982e24d32067c711085250d4067416d8f7605b4633822915f51276155842a87f31d9c5e143298e0e0af46d989b682db05b455c87bb15de08a63dd8a330fe20fe20eec2eb1cda424a0b6c16d03ba08a407d8b96845307740b68bb7039107760b687bb08ee08a4014840503b908a63dd840303bb28cc24e8a330f7600c44a78b0104520774535416d865228cc3dd816d12861ba20b6ca331b162bd4576857f0b061e7c93687bb040605b440a86f3160216cc27c8a6b14a62a7257ac5830d7215fa53fc6750cf200a224ec49d15d926de38382010dd11e7e6c58a330f7629fc1fe8c4d0f3e26da53fc7bb05fa0cf41fc49438e060fe2194c7bb07f228cc37a8329157203ec3798b0109f229ac5c78aed03ba074420282fd06060cf4373926d0afe294c2d98a9c86531eec1948a32917b1bd462586e88e2b28cc3dd849d90120fe2194c76715dd096610091290e0a37348a781ab00521bd41439437048a12743ce41ed8d0619fc01441dd94662c0c3dd8a7f06521c541c8869914662be46198609117a0cac4c38981002609640f381dd1162221c5b58a1d14c21cdc4a18a9d03da12fc2f587f11725250e5d28af512852e963818a3295f328cc3dd801f189a1e943d38ab918ce2be4381894295f32a7452986f309f1250e3dd8c4d14fe1e9c63387a515720ca41c885b30f720d0c27c8f1f1e06234c30188b1128529fe51987bb06c61c4457a8c4d0f4a2ae457c926d14fe30cc02c85b3228a0b0a53fcba514fe0c7427c4b03901649b253fca330e221eec1b18b0314fe2e9427c85a91f3a2a742d987f10f7231341a082c2974b50d45194b038c120e441b185bd19c62c0c54e80b51ad613e2581ca330f761fc48a382c318992c0619b80d295f71e9c6264af9901628ca57ac7f114652bc638b85ea81ab0cfc06a4aed95da2d7a39cc7390e6250f2577c7a518992bb63988b6095732d1c3988b44953b2cdc3988b3494ff2c943988b229403007c5c343298652361c40583f98062253a196c3f907f600a2194c3051b0e0cb45598b1706520c6c4a780d3159d0cb61828d870e2a0cb458783290636253c0698a6a865b1c5419683051b0e1cc45888329061e0c6c4a78c6714d64f4402087311b0e1fc44048c4d03424882196ca010e2a13e4193926d140213e438a832d129e202c6c34a6ba85e2b1a500cd8715662a54193832d162e26de405894e89f32a3c3988a8c89af0e9c19883f318aa0bec8aa837f0516098463b4439966e02045aa43a58b5e35c212ac6ad0d5e135c68041d188721c24114825514022c0485d87bf1316242c5358af503a22bdc27c89b70fea1ee46438aec83a307445008b0104aa08a485d87bf130e22c41d28ad308720ed453f870915e2173c406941518d62bb47238ab894d707445008b0104aa08a485d87bf130e0e945698439076a29fc3848af1003e13e42e7880d282a31ac74a8aec89f32c0c5008229074a2b4c27c843894031ffc78684390e122bdc4db87b90b7a33ea4dbc1d115e20e945698439076a29fc2f08305066e0d0455c91b71ef202d4606482f816a022a27cc48b0b7a47a2245c7091ad110e6577822915fa2be437781d115e2115421c825518fa358221cc3a515a613e43798c4515de2be42458b0315ee10e454e44f99c26122e3f98aef04522bf40e88af115ee1fa45808cb715f110e61148afd0de20e9456981d115e2095422a852b0b36152c4878c0911de24d475c86bd14fe1bcc57943a5874a1c2457782291c2e2bdc3858a9d15f2074457887a71606007c57a853521764ee2217c5bd08ea203433e803d08370d4c83043a594d62e946de822915f62c0457683a514fe2bf40e88af104aa1fcc57b859f15f242ec4868c3d15de35b455c43a585d60e9455c902d1b7d0e961d28afb16010e96175822915fa1eec57c90bb074a2bb47e68a9d1b7e2bb457c82c90c5234ec70b8af6874b2be41148afd06aa074457882552636320457790db15e508a64058aed10121fc41148b0314fe1e9c1d2870309f22b4a1d2c3a50b822bcc3f88ea0874b202453f8d0504532bdc3fe8b0103a22bc42a98a53157107461d281d10b8a1fcc53b935883a3122c0e8882f160249441d28ab915f2) (ReplayFast.packedGroup 6 0x34946a2820d0ad6045a235c01f17022dec3ad87591bb207d455a809f170e29d44f38a3108b64b2c22ec25b1dcd116e30e861f0a56252461d890b12c61cbc421937b11c50fae1dc801f0e12027c3a6817108b63b846e343b9803e2e043848b2d1bb22dec0fa8ab5013e2e1c3758d870e9a180c1f5845b045244844c18cfd1312076c0f38c0b1dce24bc1dc927c88b7007c0fa809f036246140e8880d13ed0fae301801f0e12027c3758dd91b0e1d340fa83eb02be43421f5c603003e2e043848b2d16f62ad404f8b870dd608a4318898319fa26240ed81e718163b9c5cd892e8777361c5ba8b7f1a3e042a12dc07519bd05662d985bd0f7646120a3caad1d062c9478a8a8e823f1eec6c387be800300042de8b1f0b721eec2d98e448003047c08785b30b7217042de8585000230f40ac814701f1058e49b8bdc828f16142d985bd0b8216e4087811f000230f40af852b0cae40c449b89351062366c60f88bf0f861efc6c084a104b61d041c280150bda17ac0b1843f028e294422e41478a5638c47ea80a30bea28f454c804b00661bf447c848f09fa130a000c7bb0c8a2c9c5cf8b2d15422c6c5418001028e24dc49a8831183e38c47ea87c3157a028c641414785d61abc0a381c11d09000658d8b270c9a00020a3c6af03822c14356851d149a26fc5048443028e20c47188fd5157a028c2fa82e5070a0e9c1dd81db203e07444c088870bd612dc278872907d61d5c73443eb828e333c22d86f10d99051e49189871b02128422d4001987a28245938b9f137e29345968b1b1506152c4848c091062300c4438935130e36dc2f685eb0d5a28fc3e187bf08d613d43bc825b19ce1f7443b88f507d6130c0008146987b30f4542821d16722a8c6ad86fd1a6530f62a5890f181223bc49a88e117ba2ad47908b8097bb195c75380f888b7195c2f590311d4e136421f84f508b607ae5ee84c2823f16e42b48b63023e1cec650411f8b7216cc08787bf130e333c2de8130821f1eec2d985b90b8216f495688731bde06c40e88c3d023e4954465872d0eae321c0f58b3315162aa437e917f161a3234562810f0df5323619e8c8d00f603ec9644c8d867a32341969246991b19fc515c4771c69047e2d985b9023e16f42e08c3d0f7621cc6dc85b30b7237bc0b6811f0b8230f40d881eb101628aa61ec7bb10e6311461e4c878f7621cc61ec7a724ed07ae3dd85b90b6637bc30185c1188a07ac19b8b01188a205c6bf832d13da19fc61e4c83870a17d20f5c7bb10e618645518a85157e0c843dd873f03621bec0f5880b1e2131de1a0881718cf0adc1484c3d813a17f2610c7571f7d303638683c097cf1b4436581e70dd645145574b8f9e1225da4f4c0f90fe62d8c16487bb0c920c145ab89730c120d0494749bb803e03e24bfc7f301f10ad65888b1317ce2aea156c6530cba27a213bceb903b3123c2218467244a158a0b4c2c90fa63d3c3d38ad5056a2a7c0f386f3007a3eb45408a05137629243bb87fd0e062c5c4048b0d20a22c1c2d98f670f222c1437b80331d3a07644368895126a086c13b8b1102d24ba430f861d1ce905a62d4832b07420a04156866102d11e465fb847509660bdc3c886e8856b1bcc15a492b8362074238acb57175e38c4565463f896216e435387150d6e18ec31f8be11f12303238ac6a70ffe2034258803f0b721fcc7708fcb01463c24610846100ba24ac27190f117c22e3c328917d0e2a1c2c53b81ff0512361c115908912fe0dfc0e88c3d12b226544c988b1183e4c245678e97162d30f65c38ef315a11c566108fcb09621a9c8788b8f22fa1ffc3f9880d0e2a1dd65818ad08e2b3b84221880d0e2a2aec5658ac715323ec45644715901a3eb45f08b8f1f96028c38a83590dae1dd238ac80d0ffe2edc18183d108063ed40e887151de530867e585b924492c0e5c38b1916e62c0c5c042d383ce0b4a608d0f9181b11842b14bd58d6e43c47e546a792b616e431d84610d4d27de4fb8b8092b701d47e5466d8eae094a258c5b90cda40b42588fe70f321adc31d8f7b229112c6336902d0dd61ffc3f9895b03621bcc9fb84b1167e057c6108b5c89631bcc4ad86491d1a37f40d884b10c1e3af2258c73b0f7e261c66787a709612e963078c7c92b7074433687ff205a203432487f30e161bcc4ad89f7970e2c645b98aeb1a622ad24adc66d205a1bcc406895b0de61ffc0e886eb0c921e9c5708ad715d22b6457d873b08aa462a336c7ff13ee203438587f313ee1bcc375864927ee2e943d38ae10cda2b525d2c7f30de64fdc3248b1916e62b44581cfcd156927de3f987ff271a4fdc3f985b9020e20343ff87b9271a50846c389f7191e2c0c3d38aef15a92c0e58c8ad1156a0e6c0f382b893ef2dcc3d389f695f71cec0364af9a022486a57acc1f187601b41598b0695732d5459b8a8f15922ab41908f9c935f183c6864871958e2b2c39d8363135e0f9c43887a7058126be5638987106226bc2c28031159a16cc2de85b9157e2af46418ac4935f0f9c86a898d106e0d8c5658a990de629ec4d7880d24a22aec7d68db4935f262c48589891816261c6678ac715962a64378873b0fa628f44fc89af158a122c55e86cd0ade079450dc75f0eba1f5447148718de62b1c39d81d12612286c19e8603101a2b14304887115863c942d9867f20e20cb492f49ff929a)) (q (ReplayFast.packedGroup 6 0x25404f87a701f21f543d28757168e2d545928ae30de6337426d87ff16c10ae660582cc82fb181471f412f8b9a05f4060812e836706cc3f48094845303747e941b3812a1ffc5bd8b811bb21cac3848b2d0e162ad40208095013e2d743758ee30a5614d459f81b3152e16a409b8b4f10022c6449782a7106a25943018d3c826f194c09b41b390022c6421a84a515a104de5c08ab514e63962082cb2d0e562ad40828ad1094a3962082c5b3165a14ac55a804109ee2a5c44880330b52119c2478d9b12ca20044974095812a007c08282b907d50416082875713760252082c095003e37646c3874d0e121c2c3758b7516f22dec0828b61045251ac09b8a8f2442007c5bd908504a504de0d881d1164a115400f8b7b155a00cc2d187a5168e19bc4628467091a23ac4068af4820b025400f8dd916f21c2c3848b250e9a05c46c386eb0d320414301934f119504165ba801f16f61efc4c5890b020a33743ea8ea6820b2dd465b8b370f7e261c6678aad172a346456440959b0e1c2c3848095020a2de41dd8a8f0fea0d545ba8b6b16aa2ab4592804116f620347718e211d061efc32b8987131620c4458890b1ace408481886b1166e2d1c2c281b30de613dc09b8ae31592028c18482d287772dd45aa8b250fea2dec1d5880d16c10eae30487bf0cae0eac4c54105812a04143fa9256852716a43298f191e55041604a87f50209058e019852b0c1236044c3898b1b36242c2478eb91cde408475392eb087a1a7c2374105812a1c2c38486eb020a1d5c3b18761175e2c9c5578b57101a29a44ed8a251bb2361c77186091bc2195c2d481630776262c66781e51216384451f876f176904166ec80951b0e1c2438580410dd62e045188a7505722ad459687590eb6203471991851dc63b444c190d119fa14ac4c389891316110c0f38da51b36302c4858ee71a4a0414107820d152e16a4751828111d1025638486eb05261fcc21c9257012a3b2458c409585261fcc07c82930fe6376437587090e1610e43ac87570eb60ae455a8b0316ba2bac1538ee70bb6260c4138613073a02522edc7f3165a261c6679009167e165e31f8dc6812b0c3c3f98b2d14ea279c5188983104e185430783851056210c59f8fc710c22e8431f8a97036a2d3c01985970f7a414c04a44398fe637646c38b7916f61dac2ed84388ed7261c66786cb0fe62dec5928455166e176e3d2863f168d0a4e6c3870b0e121bac1498b7516f22dac5928aad16aa2c445b08a2309410a4e6c3870b0e121bac2ed829307da2d9c5548b5f161a3f3456243ed8ef22acc5538aa115562a7c54c86091bc232dc63e898913162a8c2218c0b121635d48108a79154a1bcc88f876b07d91de6397885f0ef2273e54e860916a61294561485f9616182458b472f8e5e2c3c58b8b0520922aea397c2a70e5e1de65b88b2b094a2b3a397ca9d0df327846c045db975e2dfc5938aaf16da2d5c5898b63064e070401985a90a6a37843048b39130e262c6d2890b02321abc06c86510d862f845a442939b0e1c2438580410dd61d643ad850316ce2aa45908b5f161a176c54584350e7e0c4c14945db8e162aa41538b5f16a228644e78a5d05921bac19380330d36183c30a86130bb6209c1ce882b108621845d081b50e5e234c46a86f91a711cbe0da870b15520c9c3de842b15be0f4436c8f9e8df3333c6d286cb090202522edc033064e261c4c48ccf1b4a302c08586cb0bb6251234dc033064e0a9c149898308a611544c38989131a333c6d28c0b106e042c4a28fab0bb70794240882b108621845d081b50129140e020850315662a9c5508aab153e182465b84a11546262c21a890b1aea29e2281cd870082176c4f18a7116b62dc45958b170a6a14ac1668b3d12ca25ac4b68435112e366c485883729162a540488fa122761a6c0f2860b0c0e140c70a45db859201042ed8def0c12187c30e8619086a29644e58b0b163e2d4c544852b059a0c9c0e080330b5225944b18da5183e014c42f80948bb701042ed8b0f16162c145248a050a6a12842958b07130e262c21a8d9b12162a048108ea71d461a7e32c88e88bb70a9c2ed869f064e20d45048b1f137e2c8c2508987131226346678c0b106e042c4a2913b133a3eac0ed81e5070a390c69683dd07d91a7e5468a8915061284317c52b0e9e0b322edc2a700820d3c21a908f130e26244c0898d199e20c46058887106e274c4a28d25252e2c7c591810b03b607942ed8d171861176e1538d251412251473e869f0de617b41f6830f19ee2f6c7214435869e17342ed843488d72dac7108b551b622c4222ec9e9066e2b2a1dcc6590d610ae615c8b811bb21c24596870b156a2e1c8c283b91c6633f40f3845c85733764384870b170e1bac235856b09fa0d0c4068b031dce18bc3cf86c1070a076c15c462f96f62cb45c08b3f2366402462e8bbb070a2624873456b965a2e1c5bd8b81101a18fc59f90090c1e2eec5ae89890362490227ec4fd28ce18bc19b86f889fb2034581845c898701d44f6446b96f62e046ec870b156a1c245c3872d0dd6260c868898702be333c36692cb03b63b9c19b807505c90ee61f583b9003e2e043848b2d1bb22dec0fa8ab5013e2e1c3a681710dd6361c1148ee10aca15747718b4f014616142e6852b152e00cc235898319fa261c4c4898b1b4a366c605890b091e) (ReplayFast.packedGroup 6 0x494413d81a7135628e44fa8aa715422a6c54c86090a56486c8ed8f4509f234744c489810e3a08f40c58145027e120c41c8319088a13720d3c72d054e2be42128d77034d04be13181210e5a007c1a783570c5204bc58f8aa70dfa273c397427b83a20f4c54d82c10c5e2b5a131c121023e2dec588801f0fe62d545b082630de60d5c1a78aad15921fa45bc8e21025e127c26242638242047c5bd87f304f6098c5478b61003e38841d0427b951e048408f8b7b0fe62d8400f87e916f235b42358b24836732ec90d8e20825f09ec3048cbb130e20c466781b30eaa025409786e905a625a46d48f3122922a3c7c88a8485a726044438b9d08120a2c3288d5f070504be3aa8095178609ec3f986091976262c4858989181606cc00f812108ee11d40148b9d1cda19442b985790dca1ee46c382d31c7a01046478a9d025e0fb46a38b3685a72a34541803f06b233f43778d2503b626d213dc1b30c12048453d8ac9142638f43148a99157a1bf439741b38c12048408382d3074206cc55d81c117fe1fcc6ee86af0b7a11d4328857a8367048430483a10eaa36044c3898b131a20c448588371c6209ec58385b303663a9c32887e70af611dc9ea427b863a09ea1d0cac9162232ec1bec31d06f90b4e09080950b0a167c2d482d3183a06cc1828ac9162232ec1bec98b131a242c41b827a85a702543aa8b1b08ea1f24344857a8367041c3f9875503662af46ca868904a506ce04a8c1d060a048408387551b02262c4c6890b106e06cc1ac827b160a0a8e3448d9484f71d541cd81c1135210b41e887810fce194435841b3880e06ca090c11f012a1d545d78b81003e1fcc5ab8b630fd22dfc3048121159609ec15187f51626070465d89871316333c4858a53167230742d9845d2296454c32886af1c4616a428e8b27096a110c6c38be716d90a8e5ba811f170204843aa87e916fe2b2c00f8b570fe62d8c3048baf14d2276c5128ae506161fd458994a30736070465d80b1065613e44c0898d07a20f6c1ee8887106e1f9c67c86511ea217aa13dc7e9003e1fcc32487f501e9048608f8b81003e2d5c3f98b63012a2dd43f48b7f0c122ebc3fa8b1303820484635858504f62d2432986af126a307c45f85eb0bda1c5c09c8bc10f8a331c57e427b812a04846358337023e2e043f98b630fea1d543f48b7f003e2d5c3048c1d0b7a2ce413d8d93130e20c40be427ba2a6101c2ba8c2a8243025408f8b810eaa2dd43f48b7f003e2d5c3f98b630c122b943d48b4902420f443f3865104f624d460f88bf15e21efa13dcbaf0fe62d8c3fa8b1303821abc2c2859f0b521ee459c8b271ede218a090c11f17021fd45898baf0fe62d8c0e08ae506220a8c215827b003e2d5c5348a250242195432c806b12be1d92090cbaf023e2e0400f8b570fe62d8c3f48b7f0c12048459385a90ce50a8e5ba811f17021fcc5b187e916fe007c5ab860911a2307c4c18b6c84d304e40504253807a218a0d9c5b31b16317c40e857e823f1f4c08f80f8828f4b2c557411f8eae48843ab82d3012a1d5c08f8b61028e19b463585b92441051e129946b0eae047c5b087d319ba06cc5bc875d0ebe3b9c151860f16aa06c40e8874704d202d418e8cb91de63104468814685471f4c773825328d61f4c66e8757023e2d840d98b791b4609a2129c757023e2d8404a85c50f72094c3d388de84a71d5c0d98b790fa6047c5b0880d1d92094c7738fcd1d95094e04a8757023e2d842e287b9066e094a0a3c77b0e821d0c4468fab036a50fa08fc7d30eae06cc5bc83eb1d92047c7738147126a307c1518d8d0f8207441c287a715c60cf42fb8c5500aa39fa151c757036605b45bc41478eae06cc5bc87d3023e3b9c66e86990eba1d7c0a3946b261e167c05a87a5147e2d1c1be8c5915c60c2c67182a307460e843a0943e86fb1d5c0d98b790fa633740a3946b0b3e047c77380b5155a0c840b682a380de3bcc4958b54828f1f4c08f8ee719ba0fac76486990eae06cc5bc89d714421d7c0a38aad007a0c846c38dd90de2079c505897b03a20e8c1d082a3164a218c5a3865d0b2630e430189cd086617241be42a38eae29944eb8a211435051e3e983eb1d921a643ab81b3012a0d4c28989cd168e00fc63b93cc823f1d5c1f58ec9012a051c01f8349023e2ab415b8252828f02541f58ec906921ee43ab85bd2441047e10380950fa633741f58ec906921d5c0d98b7914ca275c510875d0ebe4d840a388eb11de366c60f8965054624e4471865d168e307408f42a38dfa0a8c3a18d24823f1a643ab81b316f24c3c08f41478eae4d8404a87d307d63b241a487b90b0a051c4f68dd900ea1154a3543eb8d3206cc3e9841d102d06ce3ab8095100206cc21c825307d60d048a38201007e08b411782fb052207bc84443eb8eae027c40081b30ffe1f4c771843907d6195c01e843d10c6488221ec7571d92501c7654439812a06cc3ab8d970686094a0d9c757244206cc3ab82d38de6094a0d9c09f07d651ac4008ec90eae1f4c66e87ff1dc64cb432b86050b3e1abc7f7893f1dce20dc0618253241a48848bb913b155902560d98095087206cc169875712990b4e16981b30fa63764384870b0f4e1f543d28ae3168e18fc37994068873200476443eb96ae1d5c5aa42d383660b4ca3543bb9876302434786ce85a706cc3e98dd90e12)))) (q (q (ReplayFast.packedGroup 6 0x1fa48f78193017a0414a4b4193817a064c09081dd026e007c05e87e928ae10242c782cd0c12408449a87a9183e47ac6f042cd859a1cfc598890d16a5102609b80bd0fd247bc09b80bd003e0fb409081dd026e02f43f48193081210dc3048d81279910de05e94948813007c4c5890b07da52542c78bc887db1ea456e42cd96aa1cb45a88b1f0a56026c0cf8aa715860b343a781b285732d1c58e8b43169a367c584852b0e5a36044c4898b1816242c1668d75154a026c54340bd826e1fa404a810503ba0ae40918e7d026e007c090873f017a2d9c5b08b330626193205ec73f017a2c445848b05162e0ab465a412394ee080415985d9024620ca05ec73f1cfa0fb405e8b3716f224345b540bd8e7e10245518aa5154e2acc05e902e881314ac15386fd08122d345ad8c05204224d449c88bf181617ac38b82cc88131cb437c43ed964a28245268b1b163a2a8458f8b2b0eb61d6432686530e5a40bc76289871302262c25f84bb199e20c4443890b0a9a17b48638c79185e025c3be83eb909a091c4e442b9826e007c0ee810502420254169803f05661fa415c8b21164a2c1450489bf149a2a0c58e8aa1163e2cac3ad859303820a9c19386530e5a18243578935127e307c45f88370f8a17b42f58f5d1f560e740c88f508573077404a81370fd20b4c01f82b302420ae45b38b0d15522d7c7e682c184b62b1215cc1dd012a04dc3f482d3007e0acc00f8105024214ac1f582c1151e29e45438a89152a163c5e4872d057224e21f5c12103ba2a7c37e8b110eb21d6c09b801f0a06361c1f642c18b520484295809505a600fc159801f020a07041608aad154a2a9c32986b3126a307c00f8aa71bd21fa455942c1824214ac129896b092a0b32129c32700661bf40e085a90a5630d4478890b02363ae46ba80a31a4d04de0ee8105023e02545968ee3169e094c16082c505a62a5c40b809f16ba04dc5b942d38686365a162c1051b8d0b06129811f020a077404a82b5813600fca4182b39f2608041a083c105f6099c8444253823e2cb47718105169e04842958b3f04a6027c5ae914116e5094e40b81dd83ba047c12987f5165a200408f8b87234604840828b4f03ea3b42137c7f51b8d094e04a8e89023e094c3fa8a9684a709bc08f82530fea2ad2137c11f0fea2cb2129c11f04a61fd456882638692130a129c11f04a61fd45b9425390021fd477181e7191e0414090811f04a6098c3048cfc84c71fd45c34253997e094c5008b5a84a7079c3fa8b7b1462279c5a7875b0eb23ddc22d8cfc820b048408f8095020a094c182833d06aa0d241a9842f191e098c13785b30fea200421b8b7b1bb22cb47718b87152e2b4455a8d870eb61d640ce85a9141614ac019816311d607445ae848f08ce3802137c263020a094c1aa8095085e0d4c08f87f50d29098e406810484a7041404a8d4f101a025460e810503bb200408f87f5230904be5888b2516c235d45474105812a041460e8c810f7216e42de812f003e1fa439f8d8703ba25245dd890b131210220eec095020a307464087b90b7216f4097801f0fd2361c39f84390242077412985850262098c59b8b6b164a32dc5bc42638e7e098c59e8a85160e2cd458d86ef259e24d46ba426388720acc6d5854d0f7e028c4c5898d05c627b4172890b106e0e148bb81db04c62b5c5418b2306220704085877f0859098e65b8d751519094e6c382c51dea3dfa0eecd870e7e10e416482c507d504be08280950f7216f42e085b90242047c04a8b7b16322a5c6ec8ee3058217042dc8095020a3074090811f167e461434a826f1dc5041615a82530fe6041400f81dd0e7e04bc13181210eaa361c16282d307423bd421c83eb82623ef41f54439981220c449a898708131efc7d043eb8e462cf45428b07252e3f8a1d0c6891e610b4e097810504a6007c3f981dd056a361c1628263024202543aa803d06b2036c0de83ed08ea16f442a8f30858b1cfc4a48bbb182626243df8b5b16ce2b3c54a8e3116790ad612987f3020a007c0ee873f025e048413187590eb60d346c38d6d056a323c5dd850313121efc5b342b5869a077412987f3003e0414097812104c61d643ad8d6d0262323c28141dd820a094c3f9801f025e0c1404a875505a61ba423a831901460274878807517c21f8c0ee897703a20ad416289d9159e249457442c59b0e3bcc5f582c4856b0ad458b43198b66208c68742d38b661fcc372857b244a25a4687856303fe13ac01e886308c1094e082881704a618fc5fb8bd51b29094e04a811f0a0e1f24090811f04c604140978a97102e141c55a8b2d0dfa2e1c8d18b1914ea279c51887590eb63764581856b0d35041609782630242047c04a87ff04a60b4c19b834d0fd23b8c5968c991bb2041434a42d38fd2025408f812f04a61ffc131812115a22c6454b8ee305823762129c7ff1f0e094c3e442c18e562cb47dc85a9094a2ad42898b3f04f702d490441a797ea344a097c2630242047c3148357069e04bc3ff87e91dc62b4458c8b2d156a12945b9412f869e0d5c08f87750c520d5c1a782630242007c3f9812f162e2c345828a9f0e5a1bf43bc412f8fe618a41ab834f04c604840978b6716562b3c55984a516e104be3f9834f06ae04840978ac515523f345af412f84c6048439687f3003e0d3c1ab86290de61d64182812f03a2) (q (ReplayFast.packedGroup 6 0x2e1c58c8b8116f62dcc3958193017a2cfc04a8ab528f61bc44b1819d17a64b3a0c9c27b170e2dec5c0819302e109ee3ff817083272b4490d934a82e3064c54b8b7b170202f40908b870e5a2da459f8a7513ce02545b9874d0942260c5ae86030c3e18740fa8ab50de209ec59685c90aba110c0b886cb128230ec4a8896317ae2f6479c92450f06372c424804b0a462c6445188f90982000c5ef836323720d243dc427b8de21cb413d856f12ca258c6678f7715a20d249674193817a2cfc2e68b7b170204845c38b6916e61d34250898316ba180c93f855d03a605c47404121967e20045b48b8102421c24596852b16e61c2c0208ab50dd6027c5ae8a7513ce28c45bd8095163239dc252896312d62b444a9890b018610d45ec8fbf03a22a5c11c823b097a0b141498b4e82432dec04a880102420c0428982b482432da45c08ab503260b4c54b8b1904f62cb42e48c6b024109ee13d8b18858b2c645b48b8110c62cb413dc6fd1cee093e129896a83272ad458c8b691702371c60e8193018640b47b783e9152e218c89d8b2d0387094c46b4193956a2c64090cad11f5e2dca05ecb7b017a04840c981a58a8e2da45258b7b170202545b98b691a422cb41808ab5034a2b447d78e58834b0c04164880128c20f2a0c9cb69170240bc5c34121817a2da45bd8b81205e0b3205ec121017905d62d1827a82432dec5c0872d0f76151c3df860f16ba06c44069240812b047c05987f3020a3714059880d01661fcc08f8aeb01c61eec5bd8105024202540ba8ad1271a31ac2e78b2d007e0acc55a86fd09f905d63f98b1915d61eec90d898702ea3b0c58141758fe605d42e28a77160505d63f981278abe2cb2071c11f01661fcc05ec7ff170d02ce082811f024e2d3c9db8127020a047c5a7801f16822d0c5a380bd024202543dd872d0c121fd458480b315b60ed40b5868b150e2a9419b8c6b139a1614847896f131a028c41b85f5070a3a1a059c105024e2d0c08f8b4f003e2d043048121168e1cb405e8095161202cc55280e303a20d9c0ba8cc30052102c62f417585d60812059c105024e047c09080bd27a62c245a18b4f003e2d043048b470e5a1eec50889c714aa2a1c0e0831102ea524c597908f0b4e261c4c5898d12de333c485883701661ad45fe8b450f021df432c84fa82eb2d0c00f8b410c122b041be81b2824f05d43aa8095017a064c3dd8127058a3b0c1008cd70dd211cc196417582ea049c0c980bd020a048404a801f0fea05ac0e183570f522b5456e8a7d0c1206920e1c095017a049c0ba8193020a04840e18095017a049c0b587f528ad070e00f89cd1bde05ac9e9840e82eb049c05e80951dc652540b5c79b28c5049e0c9816b02ea049c77181858fea2c320bac121023e468c396845a824f047c0908105017a064c0b58185088a11ac3dd875b0eb211bc0938a3114ea2c644398bc5167e25c44c389811316193466788311232221c48584430a9a028c0ba81b107d6197c423888b049e147435a81670386041c1fa884a849f0cf4a39832d24be0bf4127802887d70cf4356851d220a51cc233832d1ce615c20bac64d14ea28c43ac875b08f610f47268cef218e13642f686af097e1df404b816103160faa093c7bb003e1fd421e885f211e0ed41568b07130e262c54085a7024e20c448c890b0886153486386af0a3a04240ba910488df1eec4e685c9067a0cdc2458b0f1576007c7bb843d177626246f0444582d6047c3d4844488d72dec22dc7f51621111657587f515a910f65ae87f51615061655a87f5153d05ae0c980bd0242047c0b58ab51552007c55386530c121ea454d83b514f2164c0e086af126a307c2508aaa82d7064c3dd8d8702d6061405e819302422f2c3788f330f522bba0c2c16b030a007c0c9845b088a10f222dc16b2929111630483ec887b04840c98105292a1ea453e81a58b260692207c5a70f5206921b3c07d00f219c45ce41a595c603ac53e93c91b0106160c9841d27fd05ae20e81930f76035c0c9841d0f76205c0c98121083a1eec05e80950eaa0ed401e816b080e1034207802908e6330c06d8d8705e6273463982830fc626240d2851a82d702f43aa8095076a00f408287e706ce43c429c8cdf0dda16142e4807d032637bc08285390a1a0154090841d0f7602f40b58ecf03a249448828ed7030a2ae21b3c30305fa1b943da8854832702f40828121023e02543aa82cd03260d9c3f48b790fea1fa458b83b513b210dc4e685c9228e0c1419b8ab3159e2dc47bb81e711ba252c0e8889d22a6101c75686ed03ee14e4181443796ce0ed454a8593180a2cf439f86811fe224dc49f8acf106220dc2a680a30bea0e147438ab308131e6c0b24367823e0b340c980bd020a04847718b871c9a0c0440083b516322a5c2048b3f14963fc41b34409823e200458c80bd06022ad41da8a97064e04841538ee316f604144e683371dce37647bb81e711ba252c0e8889d106e3ab44ce913b03ee0e141e89074859b007c04f8b8685731fa45ad4193a3de04147174137963a064c5a640bd83ba02540908105026e1fa400f80bd16822c745a18b4d1b3e2c2415c8ac1059a2a1c6ba8935183e12845a242b996862c742958b091b3e2d340d9898b0572242c73e8b2f0d5a243473542cd9b3e2d3458e834f1b2e39f40c9cb2f121a2d1205ec137017a) (ReplayFast.packedGroup 6 0x28a44ef8ba2881708f439243f5864a4ef21f5cc1f02da36321e5c7b90ac20c146f2437d8f52295216fc7a514a90b5e00f8a14859b007c0fa80ec858b148c32a86ac8543196461742839b421f0c5c34279a4be493c17e41e58182158a0e9c1e50e1251840e98d6d1b8d093e3a28d1f25a1079640687090692353c076880106924c6c01e81e5049e19443d380eb1afe46c4196843101a211cc17081f1050642f42fd424f81da047c127899320b6307c6c392590f7d093e07687dd1b8e0f446bf41e581da4c6c2d38d870e7e416c73287bf130e20c42a680a307e9074e75f8c6a822f38e456040ed956a2dcc08b8ad103ca09ec58c80bd0ffa2e1c07688730b4103b608b8ad104f62c6405e87fd170e0e6c55a831b01da2dcc0f385c9189a074c4c38ccf116208363688d5d05ad057e1da8dc6822f03b408b9461041a35b208bd483160202f2076c0ed15a2045c1a480d30179045e0f282b5170e03b45688117152e2ad45b98c97049e154c5c0873b02bd093e5b48b3f10e6053c7ef40ed956a045c54b8321165a07940768b4f017a2dec3fe8b8716e6325c0b681e72596252c45b82df10162e1c55a832100662da42c78a7513ce28c458c81c107362ea44c3898b131a369448588370526415c4d4899d01ba09e4150884d19ce15b474741818e76079c4a486cc82bf2cb45b48ab51632093c497411781da371c13d8117163202f40f287fd170e21cc5808ad10736057c4c387c282bf049c5684117868629bc05e40ed822e1bcc07682b5170d03b608b815f167e17040c08b1901da3a220c0c041022e057c59f84f715a22cb41cd8aeb16e606044c3882716f5057e55a8c970a8e079415a887302be2dcc5b48b2d0b36045c3798fdf0b4a3fa456842b58ffa02f208bc27b022d083e0e8839119c504860a78120822f045c0f280bd0ffa2e1c5b48b3f029e4de208bcab5165a2a5c01981e516d216a42d98117041e15fc8a480d90ca209ec58c81c1052621b46d28c1f126e0ad43fe8b871602074a15acb6918e22e02149c1c1064e0462107c117041e110c2338ab5165a2a5c01981e516d216a405e8b0115a22dcc64b81e7091a336c475420f817a16cc2b180a31dc2180c08b8ab5165a2a5c01981e516d216a43fe880b16022e1c58c8fad15a2070408d843b1975045e2d9820f022e45242bf81ad21f237ea08bc20f156a325c5b98a9715d60c54596803303ca2da42d484670526045c77086410c622e1c5ae82b51702202c58c86bf0aa62b4215ac52b1b3a128208bc4670b662da45968a970b52110c275848d1a1e23cc47780a310ea24e408b811b01b207042be8b190ca2202c7538b808527119c5b48b2d152e16a43018ee11a1e110c051848d11e621d408d81c1163209ee40580bc841f09ec1078603148509ee2d991490afe06b4608420f956a325c54b8aeb062a16cc596803303ca2da42d48467041e2e04295848f11e623bc43a893908c2158c051811701b215f43288ea6841f08345f285b31ecd08363fe8553170d07960f28809170107963bb80bc834b12c46e34193818215820b8cb5b16162a9c39d907e82b30dec2028403005102f65c08b7b017a261c667812115a205640c98b2d060205c455a419382b202f44c38ccf16f62e045b99009032505660908ad1017a261c0d2855f02b22034596812115a22c0c0d280bd130e04845688b19170e0e6c3c7820c834b07940ac812115a217140d28b2d041e50546e3420f901a2c0a0d2c159101a07945c08b7b017a05642e28b870e5a26246058095034a047455a41a5834a2e020f2c159024202f44c388b103ca083c31f41a58dfa0692107c80d15a218a454b8b19063a23340518ebb1a1d07960ac8b7b02422b4405e8987199e0794596820f16e616e45c08f771ad62ad2107cb8715a22a5c4068b1907361e3a0f2c55f15a105665bd8b81170e1cb40908ad1017a262c485898912ae302c4c38831012a2da40f28b2d04f614ac37e8789156a0aec1078b3f10e6351c0ac8b3f16d229d45188b4f1262393486381b10cb6074413a82791109083e0f28095017a26246058b7b17022e1c3968b2d04f61bf455a8b690a561e2414c86eb0a26026c01f8c4f1b8d07960f28ab50e26083c28991471b8d083e0f28ab516d2048456880bd130e20c459f81f516ba38c4106d3d3152d07960908ad116f62e0405e8987199e05c67bb8b72824302f44c5890b1302221c4c489571816261c6d28ccf14ea279c5188b7b170202540b88ab516e61cac5ec8fbf0de204845c381a5021638741a481db03be07942678e0b03a208ec4068b6904f649143c18b2d041e083429182930a8e40dc24c845885272da45c38a7513ce28c459f887310a631fc2c285d505022a5a090c7ff13ce030c0e8809516f602f44c4895717022dcc5ec8239013e2d747df84bf146212ec53a823d180226044438b69024218142f685ad1c9909ee5c0856f16d106965c087c71631064e3ff812082e30d3405e8987199e2dec5c0809516e607d43958b5d02e250e45968fb920122cfc07b863f170e23dc5b4417183ea02545bd80bd1312255c5c08b7317b226044438987199e05c45c387ff034a04820b8cf7317021cac3dd8171165a40245278b3e82e33dcc5a78b5d14ea279c51894930b9e21cc726881719624ef400d81d0817b064c05e8b3f02e217144068f7304f6))) (q (q (ReplayFast.packedGroup 6 0x28743788a2d0e761ddc0d38a19004a008420e82a7102e007c50a8de1130e262444b8c0b1a2634941938a090c5227c20d3ca1d004a008401387f310121ffc40685b9146228945168a0505be27d43788fcd059a27e438486a70962282450689f10b46115419381a709190b7e53b8282859b28747e689f918d60a0a15ac7a714610a0e3d389fc84f700c451442198cca194c05887f3143103b65978605168502261998c5121e20b8a043ce57158902165ab87fd16b1018e0318ae881071cfc7de8cd080cb01945f68bab0875019685887be80c7420457040618fea011e3d380b0808b010c00780211769010e10c82df043200c453680891472010c52e85b914ee0ad2021c04314e2022451c803114da1c2c0228a4906a6307452880470b7a293440582cd14d1011e0188a6d011228e4022841b1491011610c804314e2022451c803114da1c2c042804514ee301c5208a3d07be0c1c076839b11a613e445886030c320f2c5284045883a1a6453882190fa600c453685c10b6628d4528812714a628f2021c219011228e40188a6d010e01940318061008e021402180450ffa29a4141880120c229242c2827b14a2020c51e80c3148a0f643d28a55287245dc71e943d149a290451a84550dde0c447c590150855020e0188a6d0ffa0a0c0448a39100209ec528906114920864041831d146a170416f40838506086416f8089147200c453690610b0a1ff4534808300ca018c0308047010a010c02294391c7a50f45268a3508aa1bbc05a8f8b1d66046a141c219011228e40188a6d06820ad210cc03114da29d410c87e914e1086610c8a4914ea00c453687f314ba32fc30482ef0fe20a0a177c03114da022451c8305069a28f483480ec850700c45368a75011228e43858283149a05ac6a7837d14810a0e0188a6d14ea1fcc52e8a6905062944166ccb714c10a0e10c827b806229b40448a390e16026c4e68c1d007e29543d482b31481086653a80310fea29b210ad15718a108463b489168417032c6c881ef22d5044e1de8b8a82230104400843481db0e6c9d5408981da0114023806100c60194021943d0222076ca1f811301121bc453487fd14e21ce43fe8a711016154c5248219147902260228065008e018c0218061287e021c0448ed3112a225c61d8965021629c43fe8a69012a1cac3c34113808a0194023806300860184a1f943d0222076c043808902261bac3818a69012a1cac9ad878682270c14022804700c2018c0328043287a04440ed943f0f72044c2c28a5d0416225444d8c3b12164684108810b14e2027c3f48a590cae29d2108c305040e1bc437b8a69149a034c40593d11f59082e1828045008e01840318065008650f410a86f1041629a410880d314790856182811103b6081c0438083042a07dc0f989ed269202fc5f78a35062a2902089c2cd1f050446076811314e21ff45348111147a0114032804700c6010c030943f04f60f6a089c111147a0114032804700c6010c030943f02260864524880b008a0194023806300860184a1f8087011229a404a878904f725946678f7714c108661cd831b20f64eaa089c06500c6018402380430e7104460188a6d02220b94173830506920d3c1c28a49146a4eac14188d514e2302c2a983db14d104460188a6d040e028c1928a35007a044c2c2828302220d2440687b904f61c24526411194e2154c53483db12da20dc4b288971b4a021c041808514920c9c08893ab25b20e146968a4105de0c0410c4283806229b43fe80c307ea29a45228a4907b60c9c4b6883725b20c8c14143f5877a49f2089c03114da044c1ed8a690ffa154c53843db808a0194023806300860184a1f8777012a0f6a089c325146a028c041808512ca369408d8113060a0c5419380d905c22904524843118350f6e04380890f121cac5304325806229b40228065008e018c0218061287e021c044834f1e66032c0698a4d14a229a404a86fd0f162594667900914c10c8e1c283bd27562922180c6f114c10b3618283270f72174c51a421183ce021c041821106360c8c524880b14d90ad63d38a4085070f4c6968a4084f729742cd85a90b1e294451a8bd114a90486364854e81db00c453640bda0de1aba034c069016302f440480ed024202c413d870b14ee144ca41427b8242145c07640b182422da407687fd101602c459f827b1f82270c568427b824203b413d80b101da1c443fe88730a0e202c58c8b87197632044c5890b130e20c409080ed016231845ae8b3f0ffa2e1c5b48b4f1262431c221851d0b021e82058c0ed013603b409089c315a20b340768a97064a2bac3fe8b870242202c58c839b063a2da40e08b7b0eee081c4f38a3114ea2d746d08301056a0a0c27c832b0162262c4c683db07ba20dc2168cf90ac60aac7a88443114e22a442688430a3e1cdc43f43018ffa03b4090880b0146383415ac7fd1b4203b44058b19170e2a5c15a8ad1064a528457542b581da1c44090842918d6520a13dcf7315a1048607681210a8e17346488a9704f62b441fa80bc84f703b470f80bc82432da40768b3f02421754180827b1f822b44093c14f102d0486090880102422cfc5c38b2d16d22dcc4058cb7170104860908b19024e261c15a8b8710e632ea090c12115a1116e2db8e2a888b39c419c8201135910f66c580a088772cd43078b52881f) (ReplayFast.packedGroup 6 0x26c5448b5129262c7c37789cb0382136c60f897c87db1b0c54483ed16ae1fc437c8b1f0baa18a408e46f98e5e2d6c1f68b5710162c2c70f8ac31976261c41886f916a2359c5a943ed8e5e2d6c37c8b510d862a245a983ed168218a465b8b1e87db1b0c5448739163e175453b83ec8e731be439785471c811cbe37c8b510d862a245a987ab010a4f4c58f859b08aa1fa471e8b410a9639348ca46f98d862a243f980b10dbb174c36e46c38e5e2d6c37286c315861cbc5ad80c30f56021437c834d16a620043f48b0b0162105458f82951d791cbe3618ac30e5e2c7c43c87130e7216f45a0840907d91ce63618ac30e5e2c7c43c85bd0d4d1cde3d280b08e5f1b0c561872f1c3e2d5a397cb530e5e1eec2a38d2916a616e486d8b408e5f1b0c7b98ac28df316142d18879163d1b0e36185850b3e2d443f986ed81621b763d38a7715b91b2605a8b0b103e4132361c0b516a61eac3648b1f1b1e302449a86dd16161b0c5ad80851aea1b963ff8b508dbb2d4c05a86c9163e363c40086c316b51b263648b5b10021b245ad80b50592041c5a98b0b063a33544898c09116e20dc49a90030dba1fa43ff8e4d1c351b76585831d0f5602144e587ff1f0e50e45a88a3f0682070456e8c1727ce1ad428d83da8d9302d42a686c39062261c35f880b19762c2a35fcb5319ca2d5a353ce6101611a7e01f8cea8d372d545a88b57012a1bf4396856e80fb1bf439592a280f301f403c86708d2b3c5c797876e85270704193829322e6046a348c23b0472145a347c72d0c5d02360468a94822304442e486dc8d030f5c28b46738196190c3e782e88cdb14ac76f42e986960ba2332c4072956314a32fd0f10ac1196e03a85608c8f1b0c5a4462f8a56378c2b7461d8f6a158230bca87161234dc58e4613958e2b2c55d8a7b15322af4561865714e517ee1489147007d16b62d68a9e8bef19043a4845f25a9176e58e86fd1691170677c86fd250516b658286fd162516965908aa90dfa2d8a17bc2f70141103620686468b0306e4241457988be3d1a277c09509dd15ae2b580288a87150c3a684f083db07b424d91488ad71014767430d96ee2b241868ae28abf05b43df44a780f6274425344ef89de2dda29acb65169621bc329801f16b1147e7298ab1266e2b9a28dc3990d21103e1be82ac84ab0c5415640438086103a010c0210086095228bc04300423d42283c043004233821b2c04300420d920a6c0430299140e0108ef0889b010c010844c89fb008461c40198086008400c44fb8042010c4d744f78042010c7eb44c98086008426441cd804207320bfc043004205fa123c0210086091a26dc0430042326a24fc021105112660218de683c7010c0f1449580865032241c0210086120a246c04300424bf2245c02100864b6a237c02100863002235c0210086410a225c0430042214a09ec021008604f221dc043222d10ae01080431cd100760108043003908260108043041110a6010804311c5106e021861687eb0084021844a87b700847214005804200121e5c02110410e86010882486fb00845d943258042010c5d043238042010c42843158086008442643018042010c41642df8042010c423406b8042010c03542d7808620aa15dc0431091012e021804a856b010c42142ad8086339a13dc021008632c210ccb0d055a2c220d3c10b16e22cf461386ce820b2dc45958a95167a309c2d18c64804f457c1bf40258672362c8a740238cee2e9a010c27b0046009c0128a11004224540828a19034e28342c382b4834f041450c8021122a0b7c5048709004a2844011802705ae28c400f8a15043215c42c987a913e20b4c4fe4105804a069c5084021804228143fa8025020a2842010c02514220aec4c082df14121c2401085cf0ffe31ac51689f910122ea4512873b143900861808a0d083a21ac16f8a090e1200945088021004628642c3831513f2518419b89f1052627d40b5812701860a5218ac301141a21ac16f8a090046412c1da89f0860321ac16f8a090e12009450880210046451c2e482d313ea31ac4f889f9060228642c98292860327d440487ff144a28b47e68a1c85bf0094508810505be11ec0128a110046009c00f87f3142a286410c858f0ae2246c4778e6f0dde287216fca2505ae1fc451842d7804a1e9450842b58ae21e9410c82b485771ea44fe42b585ae28c2141c9350d59069e3f981058f4a28c2012c025020a027c50a4105804a1fa451887fd034e04141418a090e12353c3d389fd14ee452c43187c8850700943f48a31056a27c43798282856b00943f48a31034e286432b8801140a1ff45128a1d14e6136c4fa80f71419041601287e91462069c50c86570ffa289450e85b30b8216f450689f109b62822012c1a71432287401285b30b8216f44f88a09145a283465b8a251016154c5028a5313f100965168025144a1fc4518810505be27d2082c80b143a154c3818207020a1bdc50484751a9e18a42bf8d8b06b104164058a05143a154c4fc816d1a1500960d38777004a27d438582b5142a041450484751a9e15fc1a990df102e45941d04105945a069c50c8a1d0e761ddc377810511ed0ad600f82ba804b1ddc50e86f1004a2814177830113e21bcc4fe87f505690c065048a2d143a1cec3bb81a7143216a47378d9b12ca04142b742ef8e120b3698d842e804b)) (q (ReplayFast.packedGroup 6 0x1eec10781ef1b0e08840e88401070a269404e91d0841f06cc1a680511c9a087c3f880950f76361c68384008367014472687bb0fe22fc410c8003010e06cc4c388b10ca20444075830717f2333481f898d106e26244ab839b043e1cb404a870b0f521c7c6bc8b43097a12ec25f824d03ae19641078b2f1af62a1c0e08df3090610b2107c0af016e103a088c70b0fe20d0489f8a7702d652e401f85cd0245014600f8dc7043e07d41168219003e02c408881d107b21eec40b87031602021c02883eb06360b4c46887a516863c045434111803e1eec40b84a70dea1eec00f88170e061eec00f8817043206c4272822f0ca20b4c01e82670f6a0cdc107811102aa4322107c087045a007c058820f25d9099e0d884e50f7219440aa849b0bfa4acc2ab8fb701420be4374422f8362129c3288711068235ec8a390a7007e08bc02a914e845f180495985090a79083e3d6816d15d901461168219003e06c405881d124a20f643d28e65138e2d0c5608c5b1c6e198c33083eb0636083c27c91db130e23440288167015e1a8411d823d10620fd2116caa9035a2a92110c38d1dca17a4200421f96c22d1c0d6c65d0ca602c400f800282e300cc3278171052506764de856f154106360519130819300ec1a580c914d505c64338322822311cc29b84b2810b08b4133822e802f000c0188b588007000c15c808516ae2d4c39d80030fe604445a8818d154e2d5404a8171158606b458582a70f8e37444b28963070a333c6d28c1f259e042c847834f066e076c0ce8a8915ba0b9c5a080a3002d06b63fa800282e3021404a8b5716a6000c3dd8111031a1fd40b84111831a0a145ab80858fe2000e0428b5107ba000c561821f02222d6a001c0b10f4a2d043d38add0de62a240428b510eee06b400181d1031a2a9c4068d2d1ada2c2c3ff81db163e22645ad41ad810a2d4440681ac843f000c0e8818d154e2d4c142820d8e764a148e541ad810a2d443ff818d154e2c2c0d68add061e000c0588efd070a02145a88b53041a2d6a0d6c3850006063408883c9066e06b416e89ec835b0cdc58580b116b6000c77e808516a206345538b5305ca028c4048b5703860c9c54480cb035908361ee81c38e7641f20d6cb3116a62d6c0428b51031a20245ab81d309621cec58f8b410f8211542c48f95130d000e0428b511f0a000c5618b5316aa04446198b5b010a2d44058818d154e20245ab8095050a372c4b192cf066e3af2001cb55010a2d441ee8b5302222d6c1b180b1031a2a9c4e582850eae3ddc9748941177630ec4a8898912c62f646108d811be249147c084d107460a7427a82ad113e23d411f800309810446372808582222d5c40587ab022202145ad8b5300022cc40c68aa7161606b456181e706360e6c5aa8c33104e342c4c386f7199e22c4664820c835b1eac088808516b6154c5ab41118d321ddc088881701621ddc0d682ef1cc106b6058811116b600045988b1f16a61cec0c682850eee1a64553869b0f4a258c0ce8b4082232004058800116621a645858111035a0d8c0618777031a2a9c5a98b55012a14c2088c18d154e0c9c18d8a8902222b0a0d6c04715ba02c477e81d1031a2a9c58582a716a606b4a578ac2835b0004598818d154e04cc19b8a89139a44ec0e18b1e800302c475e86990a8e1a9c0d6821f067a202c5ad818d000239143dc8709163d087e34c85470d4e06b45ad86f31512167c39f86c915860cdc0698816835b1a9c34c80b1035a030c10f88010441087e3fe87ab010a087c4008b0a843f2a240c68aa716a606dc6b68b1e836f167c22a87da835b06343538547158606b43f28b1e835b06345538b530d521bcc544418d8d7e02c40db84ff163e0a1c38587fd0f4a2d042de943908ea15fc33e857b035a087c349851903191afe3f481b689ff06dc3f4847b0e161a9ca10803f09fe45dc14844ff9d7a02c2143c7ff036f0a1c0db873f101a2d6c14381b70e7e1fcc05884ff15863dcc0878e6089ff2c2c14381b70e7e1fcc05886dd09fe2d5c5a98b5b050e2eac4c388b107362cc465c8a8889ff0a1c0db88090e7d0f764048b56850f0a1c04d8a88856f20fc1914287820e0f74561834d292600fc27f8e1f0e16059415b83c1050e52e227fcadd07ba2b0c1a6870b183a354a26dc7e9008d0f7608382c90bf60f746aa43ed8fea1cda1eec3dd0d3206dc30180f70b66343c5ad80a314ee418456e830506a62c2c3d38ccd016222c43f8898703662d5a0dbc4db15860fb459881b70ffa1c4440587f110122d6c58580b116a20e6c65d898b131a242c41b8d7b151207047018c17068236b460e85851c9a1aba0dbc3ed166206dc5ad80f70fd21a9a0dbc3ed166206dc1eecb510fe6171437641b787da2cc438586bf1316242c04d8a8916ae1a640db8b0b06a61fd437c8c1d1c9a3a9a0dbc3ed1662136c56186bf131a20dc4c5890b1312255c4c388b101362a245ab8b530e761eec4e5841d07360c740e08d751c0610b458f829f054a451c5aa809515ba06dc6bc8bd721660f740f0823f1be60f6c4518e2309fe01aa37cc7ab163e33247ec44db87da2cc41a684db0d8716cc83044db9c3e0d341f68b3109b6171483044db9682136c5ad86bd8fd21cda26dcb5707da2cc4a498b1f16a214ac2c78b530e76136c58587f501623d8435e44db96ae2d4c39d83ed1662) (ReplayFast.packedGroup 6 0x616006861902020614000821f130e20c46b341858162186474694331ace20c44c380b10a8e186425087a715ca053c0c2421f8a8e1f0c0d89251029e364a0c2cab719762b52080c7090202151c26f41019b8e151c0c282c9001a02c430c87bb0c5200e4080880b0d3a42ba0c2c713030a0d4c6a78dc6830b02c43dd90d5102e151c0a7410185921e9c84a400d801a1c2410f8b6316be1cec006854705de37bc0c28c9d0baa2a2c0808ac51e163cf2080c21f16c62d7c39d854705de37bc0068185193a1ea456f85850f760cdc3df89871062040405185f513da05ac0b28431024d061617785471bde2d7c1f68b430e6e2d7c10f8b63001a0fd4635816b158a2aa47e6818487eb2d7c2a382ef1bde525c1f6c21f16c61cec00687bb00721fd46a787bf161a025418289891816372c5548629069a2f1c47f42ef843e00343dd801f0072087c3dd801f0162151c046800c843f00342a3870f043216f46a7821f229636ea10fc7f126aa02c210cca470f25022e52380b0801b00345a183ed011504c600f8736801b022c69782ef04322d8c5af873b16421bbc2a3821f0006007c0068ac50e4604c45dd92091312028c9ab8c830f81087e10c821f16c50ae60988c0f19a10866405808a801b0b2410c8a8b1642151c05887a715be098c554800d16bd098e62c85d914ed022e2a38b0d05722b141318723178e022c0d89423116a304c1eec3130a9d022e2a3808b0005098e15c826316c61fc442080b085df1bcc9aa40d781ae000a15cc2b9003e000c10f93e08573151c3dd812684c72c345628b5f1756261c66787772839087e3078b210a8e2d7c18990ce8433007c5a885470e462a2c562882f0309083e5628acb14f62af455f8ac70c0a3e3c6b341a78ffe0062082c4bf097608e4207403985de205a00cc039041e16f400c8a7704310066107803900321f92046c1b100b2074c4ff403980722e1c82d808d156608643798c450431023610c8b2b16e2081c37b808d03b6482c19b82e5014604145a68019167a08646138b2b16e22c043798d87152a168c660410580322cf410c8b2b16e216249048b011b0d02365b88b2b0dee00645bc81a7129622741038039043e08645c3905b0de6514c0828b01011a1cfa10fc219165600e400c8b3d16e22e1c10f8acf00b22acc90586f716f2069c4a588b720b61bcc54a83211a91087e00c8059043e006410c8b0116fe2cf46138b7100722e1c559880d162e3ec45bc421f84320064580821e811b20340464221901212c200cc221057200f45b88ab300321bdc59582630e0617246ea8039170e27343c8905a85bb11ac15642b984c6088470f85fb05710066131880916ce1c0c1108a9516e2278c103803d05ba2ba44058b01162e27645678fa92416083c2d98c1d0f222cac2d483dd1ac61b3c22184530ac6028c649809310da310400c43dd84422a54131880916ce0b74574820f0b661c0c60e8207007a1e4459585a916022b3c40589d9129230d4649834b81460c6216ec2eb05733754131c039041e16cc131870b082618fc149cd9517ee43c435b856084c7083c110803d0526098c14ec8631b2a1aec6a842638072098a149c20f04320cf460e8293025a1b7c17d4293841e08642d982879b1615fa142d3490afd099e1a9870b18cd098e31f88168097012c483422d8b923f62110c21900722e1c379905a843300e49fb420fa0ba00e6107803928c21fd43f893d304310816145820480731fc4110820f007235b411685c918d647c2116c7f3041e08843f880391ada2d343fa89d9162e2dfc00f843723e100e63fa87f313b22a5458b87f116fe08841078acf045a08bc01c87c8845f11d43f887f3229212e443187df048a00f2116c7f50fe2088410791f102d60862110c709041d086604a940a841f1fc45bf8b2b041e2dc437787f316ce2a542d48cb3003e000c3fa8b1716f202546c3878312c625ac4a9890b0cda3efa107c20f0fe62d9c5bf841d1656086404d8ab300822dc421a8acf094a2de210fcb6716fe2cac59e8b7116f20254690421996561fcc5b38b3d0b36007c39f8b7f16e236ac4878bbb20122de2107c7f5162d00e618e820708f61fcc5b3801f00061cfc59e859f1fde02d47188c050caa196452f8913287200e441b834110762ba49f38314810f021c54c917f1575021e1f58963033a26c2028c0511016083c04380b0841f1fd402840878f5a083c39d87d31c9a0144328821f03ea08b410c81d10362098c0438f7712822eec4a8898918424aa43df421986c6083c3e98e4d03ea08b43788095043e1cec02887bb0f4a371c4e38b43067a27fc33192cf0896258c7328e9f139a4bb2094c4a90acd01460288e4d0fe2083c094822d0006086404a821f0e5a39ac6e58963183e254c51b87be841f191c5b141b3880e314c8aa8c2a8253014473580510006083c2f1870b0366301c1a686511c9a0444075821f0fe2025410c8731130608844c381d110620d9c11782e105ca26e467f8231025200fca498e54845f0144726821f0e62000c3f88095041e178c4c1898b1216261c66782190ca20444075822103a21eec3a684b70e1606cc6038585069a076c0f786d1088608bc1d887a9169233f458e949327a61914133851d09e1099e5a1893b150d08be8e8809d05c5083e0d9865100a2393408880eb043e1fc404a80030432))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc05c80010fe6069400087f30a8e03e4058828900c606c43d38ae114fa1cec05a899e80c702e43dd80010fe602c4001860f0f4e2b5c53e85a300c50fd63f9804682ff3f3c000415f9012000208ece67016102e60008809000220342a3811d0fca02e40af80010a8e047422d80030f761fcc2e7817f24a2407c4c388b10b9e1fcc058862914ee1a1c714415f8002151c08e87bb0fe6173c0bf80b9016207444388a7721a904763dd854700021fcc2e7817f0172047409bc9ff016102e6000880d00021fcc2e780b9023a00043f987bb0a8e02e440485cf02fe06c4001860f02be08dc5658137162508de00087f3016208d63d281d383a62b020afc0010fe602e40af41d3968a2a947e68b0882ff21e40e941379976261c41888b102223cf40ca8b4503ce2a92088cbaf14f21e8c54640b98f76151c00080b90e26203404b85cf08ea18a42bf8ba714ee3e5c35d86750cf237fc014846509c60a32080c80d000102e62a387e4812f173c3f988791012074a008c01500221542041c4f50a021a5a006ca79132e2a7a000c0010fea00043f880b9026e151c04185a700a20444000801f0006003430c855f130e26044c58ccf1062221c485854d0a9651642f68bfd1a9a31e40a4809709b24f345e5817f14f102e600081370a8e020c2d380510222007c001800d0c3205b408082c91c3e1fd404a855f19de261c4c48981131620c44ab8887121630942a6854b28b217b45fe8c790292136421f80b9012e4f345e5885d10c22f641be823705ad040609b85470106169c0288111001a186408094590f5e157c4c3898b106222c4485854d0a964c9c6a68a7b091a40fa080c7f50001020e09b8001003e1eec2a38645001a186411a816d07da50a4041847708c6132c3fa87f1087204042a1854d069a3dcc0518577114202841d893288203151ca1486190f7610e4080854b1e761eba041c001010607fe3b98771005225a486f8582810708d43858137001a151c00083ed285205b4088801f00061eec32286190fea1ba43f8846303fe02543a6843912d204042af817d184a153404187e70b0626244c580a3041e287c62590c11816255c48588a109e604bc15083b10e3e133425b84f10a3a1ad43c481bf09050fb62de84750af60f1e3ef8688846b00043fa8001026e00f40d9801f000600343f88095046909e658285ad1f362c4211ac7bb0c3205b4647855f087226240be8c0b033906ce38485bd08ea1fc433e4137826e18a400081370fea4f4c028800d000204dc38485d50fe2192404a9461003e000c30c936f0abe161c4c38981131620c4443890b0a9a413c2f690c70146110c09c851d288a028209bc0010fe21924088800d036608d4a1085471cfa18643dd80630f5204da11ac0010fe219243fa800d0c32025464781010abe1d3c11a41b380021fc432487f5001a18640d94235833a1cec5918eef155506ce38580950abe1d3c37583c68223000408887e30365048e3858122836706cc1a19158822306cc1a1800102221dc420682788223000411a83fd22a606cc379800d0c321fc408886491b26262460580db076a02541e3c16d033908d63f38000836700040d9823506ef39b44b4423580022f3c0d94225844a25a411a833718b235f46154235945610320d9c001003e000c00686190fea08d480f83850fe20ddc0d98d9286ef003400087f5046a1fc400f8003203e1eec5f884a11ec508d600087f5001a1864028898b1216000411a87f1029108d600686191316242c2a385a700a22ff4356851d0d5e000400f8003130e20c42a68981110e17b40b085eb0a9610fc2678443012e2464667852b06ee07040848b05046a15c21bbca8d15061cec384816b06ee29e400e86cc846b119c384816b220905265d78d4d162504065898b0f196e2c12000c2350002151c38183c70f9204041e386f30292003430c85472852157c4c388310a9a3ef41fa8421158d0f1e00082350292003430c80b110160bbe3d28f4f15822a942d08e5e846b003430c80b10202000440587a50f76151c6d6858500b2157c00189871316195c418890b18b2397c5fe8421076a2c720a4c1011602000205cc9871302262c4188887121615342f68d4d18f2025c05c408d8dee3f72000c0b10002023438481278f4a0f1a046c7bb102e04043dd854701620004093833d0f7216140a4931b011a1e945a49127184505260808547001a000419e87b90b0a17640a48648843f300c3ee41278202151c3dd821f024e05942188088843f00042a387bb03a639f400680f9029302c43dd85470c321e9409b4001843e000408086f30a8e1eec01c872322ee00340588619012a157c647816d1312262c07c862f1816242c93289bf15062c9451f844a8003040437985470f7600e4391821f001a02c430c86570002157c4c38831184a151c0d881d10cc6198432b86190a9a028c2fa8385237a260441c87d906da0dbc0b08097029221f443b82df047608d459287cb0559087e080800d016218642a387bb05de0fb44c3898b1062242c3798039043e06c40e8887102021bcc2a387bb0072003430c8fbc87eb2af405a8a82843f087c05843ed801a18642af42ef820231143798100843f000c38a88e10cae38c46a38abc830b2b5c6b38ae082030614080800d01621eec4058fea830b0404058821f030a3a3210fd4330161) (q (ReplayFast.packedGroup 6 0x27ac57240d781ae054406b80bb02020604384842f03f5060605d818115be18fc0e38ade830302ec06b8ad7045a3c8c09a8a9b02022adc5728ae10dfa29f401985a90a5606044788eb9091e110c2338237030a2b6a11bc5b31e6a15fa116c15f01ad07ee11b8ada830b2b94570873b026a2a6c37e80950f4a23dc0c2415f869204d426140d78176035c0d3800115b207ec0d3800115b21fcc5758101026a00f414e891c81af02ec09a8101007a031457480d715b2057c14e87e91b85057e06b8ad901762b9409a8a9b15c21bc456f8ad5020229f456b811f99a6047a06bcae1017603145748adf15aa2b9409a8a9b020229f406b8ad701d706dc3f48aea81af02ec572813515362b843788adf020229f404f809502be334c52d87c7156e25ac6b6890b01d63532062c7bb15be2b940808ae1018a035a09ac10114fa085c56f813501d62b6c2c9822d15ca1ff470f880b15d22adc56a839b038235cc3048003003e3702116c135045a38bc574422d8eee04d456d821715be2b8411680d7046f1fd46e0422d80022b643dd8217020208b41a980c5818a205a09ac21715be04d457583ed0fea1fc4572823715d2035c5704237826a2bac1f687f1012a2b9456b8ae3042e2b7c07b8ad91a422b8209ac13501762b9209ac7d3042e1c2c3bb851315b20004574813510022b5209ac7d3042e1c2c3bb851315b200045748ae115be040453e859f046e2adc6b68ad7026a105211bc21715be040453e81c1083a1c2c3bb851315b22b842cf80b5046e2b5c29584551892296c0d88ad307d23b7211bc2c9083a2b64570821715be081c0808a7d136611ec2de8475092a15ec46989370ca224846a681b114b5085e0d3800115b2171440482170526071a10bc1a700022b640fdc7f30b2d07561e584490d950616001801f15d5054656c80011e4504060a885cd02021ecc8308ae103aa2adc0c28ad526362b5c54d880d15be202c5728ae3012a01f20eac1510f62054457080cb02021bac2e6871115ca3f9c2b186030ce6110c63e8ae8830b04043d981510b9a418454d810115c206145748fcd0e062b92080c1510b9a04043dc418595361ff4570815f95ca2b8c04a8fae82a32b640008ae90fd22bac0af87fd15ca069c56f8f3315ae14ac2cd815114b625743568c6d030905ee1c38d4282bf2b640008ae90fd22b640008ae90ffa0d5c1aa834f15d62b8456a8a9b156e1eac0af415195b2000404f8ae882030d5c54d835515aa0d3c55b817b15d204040a8880903a904060bd8ae906ae2a6c1aa8ad5069e2adc08081d595ca3f34570417b8ffa1eac1a78ab706aa2b541ab8a9b0fd22bac570815f95ca2b8c2778fae82a30d5400f809f15d2143c40b4135813e296a080c7fd15d2000456c87e115362b744058d9715aa0c141a78809156e2b7c304821703ce2b8205dc7fd15d2000405d8ad881af2b5c3bb86990f76040406b411f8a56094c4b5894482031bbc39d8777012a23da062cad514fa1fcc56f81c1003e2b74304800115b22b843f88ae50942262c485822f01d628bc56d40138b6e0242007c00f0026086a048c475050d018e29286a3029a109a02ccb8f0ac2158c275864b02f62efa008c8091671000600087f30162057c08f806300220d3c0b68059012207d405cc0bf13d9024600080110ba6018c1a787b90dd602e40af84b10c921fcc05880030c1e075434b8c7d090251b202cc0010fe6057c05c80110962397a008c15f017200043f980b10a8e047c0088003036207d40e88059101a024202cc001018a16e405c80110006151c0d881d103ea01643f980b102be047c0b681010269031600080b90022000c2a381b103a207d402c87f30162057c08f816d101a02440628135826a333c3658455164e05445824135930e01b47a740c5846e30fc33780c4802305b405c80010a8e02044c38989131a20c460588370022161409a9272802300043f980b102be05b404087a5131a20dc4c48c0b130e225c418860f0126018c05c86990a9607ec5918a8d02023284223801083f7183c00087f3016205b404089871062152c3d2898d106e2624605869908aa327c09ac80d0269016600087f30162057c03180b90a8e1bac6478c0700b216142dc80031cbe0756307926b01021cec355409182da323c587815116d900467b98b6d161e2c8c3078011191e2aac11183270066024468981d509f60f2c21190e3111e1d7c1ef81fa826b183c0af80b905222c14589813512190a4605c815f00c600043f980b10c1e3dcc64780110d320a445418b2715421cec15383271b9625147d5875f0eba2e9422b852d1202240c18a82b507c6438a148c60f02be1154148854b0b462a42148c4550c1e433a0e3c7f31b8d04d654085a3160903be0e380ef026908de33a947c834b202407c406380022024031417f88aa019637b86ca80c705fc05c80010fe602c42a387bb00c6323c03281b103a227fc4a6880d10e23eb40b6811f1de6054405a8a8080cb02e40318c8f000201945938b230e76203454e40658006183c031817f0172151c03292730b4629ec53c8a57175d0196001860f00c605fc05c8001034a203403241a58c1e2b1c4868aca80cb151c3dd948100ca24344c38a8d10623352031c0b902fe00fc148806282ff018c00085d314ee02e4000880909621924406823680c7000440680011012) (ReplayFast.packedGroup 6 0x14ac23640f5958a18246ee40a7804e071c0fa81b101360bbc01380030032005c0b6840f1312255c4c388b10512040c3f8809501ea3bec5fc87a9168e2d145848a870e3e2f641cd903f1be6029c12682f983c2094a177c1b1004e03dc71741b1836200040ccc199003106c60138003008e06c4164c7e9003106c61778b07166e06c400b802700060b2405987f316661fc404a8b390e5a37a447b89891636302c3e382f915450b26164802700060cf63d587a707bd0b26013800305922a8c3d58b390f4e0a4459a802700061bbc58d82f987da37aa164c2c9157e154c59c86f116690b2610382ef160e2cdc013800305922cd47e6873107522ce481f880911621642177c80b05de1fd405882cd101a2c6c5998dd715462ce437e8b370362005c29f82f590020062166c70910160b32179c7f30162069c0008e6285df009c6f58002846b1fa41484205840a18941bf41bd89b6000a0ccc7e90165064e01383f50005043e02a80b08207009c6e340e381c6040c2e68eaf0325038e2d98dfa816702c402cc02700ab1e9c0014027804e02cc04f8059066e0cf41a18055171e038c7db912125dd038e0aa802680ab016419b8027013e00640718343067a0154059801f0162129c201802903323c24346831900a2187430186310abe11844c58563121616140874199813e00640b6801f016207b469a86030abe261c99e87a51cbe2b0458e86f71f65038e02c80b30b92009c0cc914b094e05543848fb708060bd400480a11a6a156c84140598166273401380b300b23074a438ee10dae02cc01384a723e64524201928080b3009c04f801900aa02cc00f80b1094e096c0aa805908060fcc0048d350c060bba02cd25f1d9d0156a3180b3228e0d04013870b183a129c85382d3007e453c17c8055010a4ad2013c027080e1fcc02c8d8b22aa0d5202cc02701661fa420387f50fe630ac17e83430f6a0162013c027003202cc06181dd0ffa038c0588801037a0d420c9c5cd0325077604d85fa837b009c05981a70b66362c5f0857f13a23c6a0d2caa5163a3bbc5a4410f8f4a2ff2013c1a5002e02c4059816d046a0bcc00d833d07e644ac40589cd03ba0fa436f841516c62d7c5b081bd12822eec4a889890f4a41143df90e7168608cc0878385004d105664780b11bc2261c4c480f9199e302c47b92c324ca2af47bb8aa087d3005c05882d3183a1e946528b43163a0eac5a442f3802e02c40d282350f7602cc1f4870305a617ec17987a516862c245a28ac10b562a92207cde10f822b141cd8b0c85e702cc38182d30b66016438180b3183a101420182f3030a00221f4c7bb034a205a11ac1a50f762c0426b8816834b069405985c514ee02c41f480b3101a096c11a43e98166202420780b30c9218fc8a383e8881f17144a187770c7e451c51993fd07d300f414e43df8fe20a42093c553102d02ce0938019000206c41ef87f3080e1cfc05993890fe601440d8800116662cdc00b8de91302221c2f6813906ab0d9c76740b380021fcc3fa8b0716662cdc1aa8aa30362005c3f88b39016637a44c48c0b1dde0ae458d43df86aa049c00c8001154606c405883e907be103c40482b900022c6c59b8b3928d612c439686fd054e2a143e3907f1ba2259455f8385112e0cdc70482e0881f02c400c8001166e005c39f8b3317621bcc15c8a851636103c0008b330de61c8c54281c11ae60e6c2a98abe87bf049c00c83e9016200040d88017160e203484382b900022a145998b3716360f7c207cb390e5a0eaa1f4c1270032000473243df8002202c58343cb8fd2022a093c7fd0f76069c059880101860d5494581b10fd2049c058435796922d0c5a28b2f01da434c58e4355868206c462c8201202e02c43d28b2f024f000400c88010186069c00b8547024e0ed415c8e4d0f4a32945a18b09158203b47f743518f4a521217bcb63161a2d7c562835116c10ae63848c590f91049e2a3800100321ff407188010186069c00b9397024e3164379820f29020bdc15c865717262e7c75888e48573000400c87fd002e52040d380e3272e151c15c876d0c0a501c1a8cfaf15510ae600080190ffa069c2a38e2d05710bde8e18a8c824f000400c87fd034e049a16fc44309e10b2e2418307085a4f9c1cb82548527074457f429181622e12129c4bf0976103a11bc75b27ad05be26a86af055a05bc1cc82d0845b0ad4623412b98be362c8ba830280e703cc74c858305b23a2c181812b05ee01cc5db41fba60232220fcc335080e314c8aa82fc82cf059c16841d985be24b20c2c477052d060607d858282bf1aec3ce4151a2aa0e0a064c5cb01924bca09ac6cd05961f0208fc67b1035040663d81f8818b3d2c06240eb803e005a06bc4750b0503161ed86b28177000c0188ae6800704d454d810114fa000c56a80d715ae02ec5728ae1018a2b640008ae9034e03ac56f40c581ae2b5c09a8a9b01762b9437e800315aa03140808a7d0c7e047c56f40d78006031409a81010e12353c1ac80d70ffa154c57440d78202000c09a8709018a353c6b683588007031408080030e12202c217400381ae03144068adf026a2a6c0808a7d15ae00cc2d488010fea202c5748aeb15ca000437e852b15b216cc0af8ab700060764248400391d623bc1f5893903a240c42538002818b071c0a887771b8e09bc062835082a3))) (q (q (ReplayFast.packedGroup 6 0x1ecc00f800d0e1625e40a785b30dae0a12006c199003200040458011004e07448168097001a0d3460e8817160e2a14501941f003e44f400b4097a05a06640088337183a089440b400da05a06640a380190252007c00b800d009b2c4c04b808a801b0064045860912f2000c008802703a225cc006804d1851053e00c80010022009c0e88a031279051ea308147034e35b20a3d46100320004071808b0022009c0e88b2f16122a1c4e681a7060a0cdc40b80030263007c4cb801681c7022c008802703a215a40718131002e1af400c873f0002154c5838b39071a30a44c5898d121620dc8108b1b28c2053c24b81471bbd064e3d28234829f038c0a7812882671ea400141298022205a071c7ab0f4a1ea41488003004e034c580814704b5034e09988568117034c04583370022038ca4b408b8022038c5a1873700222c34045819316c62aa45628b5f1f9a0b22071c08b01c600445628aa9161a064c5b1802703a204a40588f2d038e234a094c0d3011604a408380e30bae0d62071c7ab01c60a440088129020e022c01e819f0366029a0cfc0110f56038c0cf829081c7038c0694193804e07440088b0d01161ff400c80011666064c3f880b107b2034c0948aa9020e069c562835907d6264c0d887dd0ca2362c5f041b1804e07440d881c7916239445af41b1804e07441ec87fd00320e34460898706da2ea438c8b60834f1ff40ccc5530031064e008821881a700440c980b1148e00445af802703a22c340c980b107b204a40458aa9064e034c562838703ce45341538b630ffa1c0c00c8c1d00022cca069c1930162015400880d316c604a40838d6d16be064c058808b15522c340cc831324c10666045825a83270044586808b1552069c0cc8c1d0dd61fc43f48193003106660d3812900222c340458aa9064e2d0c3f889cd16c616945908033033207dc689889518825254554802703a22d7c72882c0833300440d389cd16421fc45b18b4301162aa40948b0d004e07443d4800316be06645628e5103ce1f320d3c011033f01645994199a6922fba0c9cb63004e07445b080952301022e04581930162316402a41938fd2064c008808b003200043618b328327022c09481070022009c1a68193003203dc5999423178e22d460981990fa63e1c39183dc83330d04087419380220d04045802700022ccc0c987f1058602c20c9c08b00220004599802703a20d34562834100060c145af8129020e1eac5b1873b0f4e3bcc14880a3045e0c62045c08b0fe200440458b430252041ca4a81478e1605ac01f82b281170044045412980222a2c09481470006136c09441478de60f2a094c01115162c3401381d10032000459981931552051c4688129158a0c6c0cc8003068629bc5d78a0b16bd0666554802703a236645314129a8c204a40cf419380222a2c00c800101362cca094c2d30b9a0044013843501961b0402085f5222204a20a3c0111516000459985cd161a009c0e88c1f07d62b141a784350f7201045af870f15f62eba059c3eb0591025e04a82788023069c00087f30166004404b8abf1db63dca04bc011034e00040598b070fe602c404b8a850ba629dc02a4097834e009c0e887f301620fac468870b071a0f64083831d084a0a643d3821714ee09b46274011804e07443f980b1034e00040598b071546025c55f83eb11a23cb400840978166069c0008aa3004e0744583838d0fe602c41ec87bb028e025c1108a85064e202459c81c31669051e17980b3901202cc0a387f30162077402a41478b8a3dca059c0b30fe618fc7a7897f028e02cc31f802703a2069c3f980b107b20e343d28aa503862d120a3c0b30c7e1fcc7a780b30c7e1fcc058933d004e069c3f980b10c7e1eec1878327000627fc0998c9481eb2ebc1938aae8167273405987f30162038e19b80548167069c3dd87f3004e273409b80e322960a72030c2350031016600082c8806b000417a4027804e05b40cc4027804e000c19e80b3004e09bc0598061012a01640138035000502ce0c980b3002e007c04f8039102e018402c81b103e6027c3a685b3082e0c6478481ed056244845de40b3836202540c9806100b202cc3f487f50032103c4c38989199e302c07a81278c5208ba07ac2f7191e06749618acb028e2db2071c8090c7e2734166862906b1030e54f849316210186013800307ea009c00180610186006409380590362030c00c801f002e1fc407180f5014e025401380031df2071c396944c838f3be461b896302ae17040ce41878b5a2c145888b13150216a434740f581c6030c3f88095003e005c00c802700b206c43d880031ada05b461b89632512055c1bc8dcb1df1038e3f8802700b206c43d8800301c635b450b40e38006285c053c075063101660d8802700061eac04d80a701863dcca498e1f003216142d985c502da07d4028805905221fd450b8017186e182477c89350205033e5878b05161a2c4c37788f6814f1c2c0d88027014e0d4c3fa8c1d1b8d029e0d8802705de029c07a80cf1b2a2fdc86f81f521e24554071862b1a1e0a3435b8186819f06c406788090c7d033e0d88027019e205a07ac1b1014e0bbc00c809b004e0a24001801f002e1fcc3f8822f012a05b420789871312262c4588c0b121603d418c80a3038e333458641c78c1252845878b05231e2c4a081c6ad0d5e) (ReplayFast.packedGroup 6 0x640008097160d01360048003008e0044004801f0fd238f4053401180b200340138149011600440e8806115762c4c02680f70e1638f400c851307d6007c00b893510be0254097872d019d0136030814900b2014400f8017013e013400c40618012000c0a4800d0116004401381d100c2030c07b870b1c7a00642898289026229ea061c00d158e052456580090006500c54c80870032027e00481bc810f0024001802703a20f4c00692510385018602c80270012000c0e88387060e021c04f80c3155601841a582d080c30024001802703a21eac45889870f4e2bec03040c38116002400180590f5603dc00c87a70522007c00b86090696528204fc0590012000c0a4808b004e027c0e8408780b2002400181490116009c0e88087013f2ebc18c81c101462492043c0090006009c0e883d30f5639e446883eb01c6006202cc051024e01440438059160d021e0438051003e005c16480978012000c01381d107a60524006808b0002182459c8abf098a2a8a043c3ed00a3043c004c0510012151c15c8c590de60524006808b00221eac9c8808715762af454c8ac714f6083c0db8017003e0a42043c02703a2003400480510de631642a382b91f5a021c5408a8d14f205ec54140878012000400c8147002200340a4800900a21bcc62c854705724e44000801901161eac3028e2d0cae08d2004c051001a022c01381d10012021c55f8b07070e1bcc62c8fad0b32234c4588418810f01442eb80090022052440b805102921bcc081803d053a0044058800d0116009c0e8809f012a005c32b8613029625944b08ccf180632ac061400982922ce407c80510292009c00f837722922f843f4847701f60064004845d22cd0146045805101da2cbc0d680970292004410e8e7d0222021c0288e6501db01440088097029203b43248059024602c4006802701ea0742076c051000200643f4800d0022009c0e880b111fa1e949cf409780a2025c00b801f0162398c000809f0031025e2f0805100221eac04b873f032603b204bc05100220ed42d385e10e1204440a4808b004e07443d5809716722c1c5978e55150a0e1c0e087a50d5e0a4449f816b26d1025e1da8051012e006400885e1001a022c3f480b11c9a04743d28116823b23f4058411180a2003455f800100321fa4006811c80a30144081c00d03b9021e01381d1003e005c3f48f370031014601381d100a202c40a4800d010e192407ac7a515822c245528b4527663cb2043c027001a02c404581d10e6e2b045438b09154a310c5a24051829200340458011004e074400f8017010e0ed47d687e900322fc492880510c1248ac0e98981131a221c41b8f1713aa03d4a568aba81eb009c0e88149001a48ac4c6883724a2022c07a8a991d0e29ea07ac011001a009c928814903a248ac4c6883713aa262c485898711623eb4045832b02222fe478e81e90b260f5427e408781ea1bac3f48149012a009c0e8801f001a004400c8bf11b0e021a07ac01f002e0524006808b00220b4c3f4801917e2014430480950206061c345858f01e9040e0a48095003e005c006808b002200645f880510c12040a0a4c7f1002202c43fe80190002003401381d10f4e000c0a48abf160e39941f583d90de62344238414981621e9c00181490e061ff400c800d0116009c0e882d31f5a053c55d8a7b02da442a0a7c00d029202c43d38003004e074404587fd00321c0c169814f0b6600f460e879100220fac46893a102e205a4587417187d6234478f8a79151a05b4656414f8f4a3d3c5608aa5150e0fac4688f28829302c43fe8019000200343d287a7000631640ee8b2e81eb164c54140e38f4e08d2053c019029e0004a0f40978022000401381d1160e30a44c5890b01162a140e085a700a21aba031c1bf0b01003600680630ffa0252031c097001a1ff40cc864900c61ff46b680a680c700343fe81990c92025c0ce800d0ffa2db404b86491ada2c9c59c845501162c4c0718c8f01ea2abc04f80170c0a05f45d78033011616a44ed8b13004e07444878913181223bc43a8837126a3ae4140864f02921484192817107a6018a0ccc097001a066437981bc8333066404b800d0ffa35b40cf81a08207052c4b381028343027c00b87fd0116004401381d10fd2517c05883d90cae1f744c7814a833f003404b819d988a06f20ccc027001a1fa4058809701ee1ff40698d6d0116004404f80170cae052c4b08c0304b625620a5cc8f033a0f94295878b04461caca464097801a1eac04b823482531c84348871e812f038c04b8aa51612022c00687fd1692004401381d10fa60f640948a87013e44ec72688cf1806025465541298116038c0068b09012e14cc094896328c2004401380d31cfa2cbc3fe8aa50bb62c7419b8b4508aa0eea094c7fd28c202540d24097801a009c1a687e90162025c14a8054812f038c04b800d01161ff4008812906ae051e04f801682531fa4058809f1c9d025e00687e901621ff401380d3292600fc38587a70566000a006c0e30116004401381d1003200040a3800d163a2cbc584805101a6069c5438b490b52185c49a8c1f15f62d12006c147002200343858041012e0684094825b044904a60cc8128812f06640088817028e0034385804103320064000808b0022009c00f80170c12025c21a8649166a1cec0a54097801a)) (q (ReplayFast.packedGroup 6 0x9da13cc3d702860dba13bc60b090509be29586b31d22018a12cc2af01a60c3c07f420f85fe0bec89481ab21e200a49a482e30806096410787490799083e1998259221a017c3a983c50111061638382010309058e2d48162836b06d4107405d80ba4192136c6750749099e2f0869284c71784265415b8bc2056a00bc5ff002d097e2fc801684b717f400b415582aa005a126c631002d092e31a8016848f18e400b42418c66005a11ac637002d08be3418016845319bc00b42258c5a005a111c67f002d058e37e816283c70c3c1b2400f801e078a110c5a90cd908766c4850684331bc412342178622265a107c66704510836285854483eb1cc499d4015802a11320f9c01509ed037e02e80de83db1c3420441dd8e1a1e6a0e9c6051acd07463208578839300c407d41c7a3ea01e2077c03101fd00ee01d85d101de080401d81c6810b00ec3868084838f1c348a78085286e340a0e1c601002d02161008c0d010a42246e64059819a0162000c001061906f60009238836f000428f41b380020ffa0d8c0010a6906b600082c6834f000422241a5800228ea021c001008506860008f6c833f00045dc419d800232120ccc00108a1064e000859c830f000412f402d800200b20bec00106b505ee00082be82e3000448f416b8002253a0b4c00125b9055e0008b9082a3000494d414f800238ea0a5c0011ce105260008b8c828f00048a84137800246aa099c00118dd04c60008526825f00042ca412780020f9a091c00120e5047e0008f68823b000470741178002283a088c0011945043e000835e820700041b040ff80022ac207ec00116c903ee00089de81ef000458a40f580022062076c00116ed038e000835c81a7000457340cf80022df2061c001102102ce0008814816300045c140a78002206a04fc0011651027600085dc813700045a5409780022e2204ac0010bbd022e0008b3a810f0004566407f80022a4a03cc00116dd018603a88230cb501662b085650b62271202ac00116ca2e0c57f913d152501460368de115ed011e0198f6a807300048a18ae701fa2c5200fc001003e005c29a8b831c9617aa01ac407006a480c01a840702a20a2c0e48001006a007c2038151051e454c14580790fee1adc35d86b90ff6361c3a68e2500622e0c5a5803925362b343e090f1130e15848ab88310f0a2cec79e8a928073000400f9017066a03fc332858b008e0b7c1d84035880e00e401a404d80022e0c5bb912d16dd00d620383030402000401a874d0fee3f0c394840705fa007c00b8ecf1bf204e43b387f906f6454c3ca8797079e0e1432889d112d219c419a82db07623e9c01e9115095e1cfc03f85ed1246220c418898b0f8236aa01ac001080e0c0c00f80171d9e1b643718c5f013a454c891867b0a1a01341ff80352362247c018800117062ddc5b78ab116ca2b346f487b7259501363fc94510f39011e0008b7716fa1e143268b3a8073455476740358002047c3f340278002232200cc00113be2bfc5bb8145027e094a008c00105c60b9c0f793011b160d7a006c3af04820e02004c00116ca195c58a81070fba13bc6c589b705b22bfc78f838711a631bc45881391a120b42001c813000300e423d80030002009c069803f0012011c133800304b60006004880b00122004006864900a200e43d5801900022ccc59a873b00222cbc01a8291003e005c39f8c62806b00640008e630023003420b8008801b002401a8009101600243d5801100120bd4028803916722a14599800d002e0eac39d8b34801b014401c847b043a2ce4599800900060d240fa8095166e2a8c39686fd1d3e1a5c4b192cf0df5000e028800910020034001801900023994001803908f60034058804d1c7a098c02a404d80b2000c00c800116722afc01c802703a22a8c37e820d1669000e0018009009a1fd40ee8dc6809b013402cc80b001101360018009004e01343dd87f5026d000e00482f500121fd43dd803908f60024405863f004e0744058805901f221c43d380030de601845458b5f24d22aa2030c0b1004e074401c847b0012202c31f87bb00b21e9c00186f310e20fac4758c8f01f214ac030820d151a16a42d98039006609da030c0390a56009c0e883eb12c624d423d8c8f0f7626ac53c8aab1f022fcc3af87d50fae1d74442878d049610a202cc00910161c2c209404780060034023404d80b2006201cc0090072013401a8b1a809b00243fa80390012200400c80011cca0b340044039809a003403080091016002440688010071018600680b10012202c01389cd10020d4c1a489fe80b32004004404d80121fd40268b1d016201643d3800322ee096a02cc04d163a002401381d1157a20044058019164e1e9c00186f318b22c8c5419269154101464068008809b003439b40118fea0a42006c7f500130024001801106f2014400887ab00b20a44030800d0fd20064000809b165d0036030808b0022009c0e880090f560164148800d070e000c1e98a87009a380a030c009026501660048054801b00440048003001a3bea028c051004e07440a4800d0022002477c800300b22aec54f8b0f0612282c16440598292003400880091df2000ca018059158e2a6404382c880b30524008802703a2002477c8003070e01647fc815680b3009c0e8804d81662342008c051009a004400f80170fd2) (ReplayFast.packedGroup 6 0xb1c03f829b016a0c740908d48858f333c314809f0296035482380fe8583151c07e82ab832609a62cd81bf8c52027a0cfc54701fa01fc0d280d9209502be02280ed05160a44142816b0e6a1ccc07e80af0ca206c432b86630cc206fc0438c69033e333c45882c10295067e04380ed01f623044aa819f06da09a41c782dc833f021c1b1854701fa03b407d823b064a106c15a80b7071e04dc09c825b038608d42638477100a067c0c7891084d30dd43938139096e070a10fc23d008506fe2a380b9837e052a057c0ed0e661cd40b58285051601140a580af010e051c402917701ee151c14882af01fa03ec39480ff0172067403f8327043e362c0d282c304060bfc13486030fa20e1416d8eff0142234409c8ef684d3353449b8935126620c44528c030fba1c642a68375014609a210fc6051a9a24d449982ab043d0b0e117822300510ac63028cc51a9902e619a80b8855f0f441ec816513de03dc1988d64815f052c14880af028e31a415788ad10720ac41b642af900a0aba160c2af057e069c06a8ed901fe3aac04f42bf80fe32a415cc02501fd02be1488c69047a1c640a587350e6602bc158c3870537201407b408d81aa03fc04681f39db2027a057c14705d60d8c07d829b027204dc4608ccf11620abc20e81a71dda0b3ca2182d505ae01fc05788bb1db207cc197809f0dee1b3a14dc14705220a6c15781a728860b5403f80a301e60282157c0fd01ee3b74728829d80fe035407f429b843e22b20d3c1db03ce069c07f428f864201fa121c61b0aa906fe32881b10337457403dcd8b03490116142816b100a05ac045828b050a1ca4022807b02f30a4412081790352066c2ae81bf04b606242da80751e1106fe1488511037e1bd433880290b6a15d42b9814f040626dc17f8075020506fe11781468353097c90e801683373ad4703925b04b505e614880f705260f6412087d1070a15942b0817904be005c09c81a90dea051c0a585b50ae601fc09989b7064e03fa0bcceb509c23d6491a825b25a6128c0bc8d5880f709043e88385118e01ec03f8147048203047a1407b81ee0a4403d83d102ae039c0c4c7a50135039e0958fed044605542b5407b810e03f414887a51c06026c46988b1029605844d3807b030a03fa022c0f701160a2c148828501fa195c0c48293008a039c1f087dd133620dc0cd41b98f4e034a0cdc29107c2051c0a5816100f611dc0c28d3f01fe01fc14d8f5c81cf022c0c482930516039c2798161828e052c0b48fed18be00a2073c04501ce022a0aec1bf03720952073c16b03120a4c07e828b0522195c07b80ed050a1cd4399872b01f61ca4073815d03360f440ab8161004224d445f81470bda04e41c18fb71fda090a0b0c585028e058412b811c833703dc07e81bf0522195c07d87dd132a264c4cc899b199e22fc485883700421ac4147806b060222ac483852f08f61204243811d0d9e076c0cd80870732079c9d1428f81fa0a4432b813b0bd9057639480e70cae03dc07d82bb056a22ac19283e303721f744ca89991336333c48588370042122c35885a90902121c03f86cf03b605740cdc3b31a21057607b8087031e079c24e40e78cae03dc07d86030c161f4446382b5070a0c941f181b90fba063c46c404582d6022c0c4829301fa0a2c148865701da0a1439a87330ec21d8c38b8045051e17cc07e865701ee03ec3948927117e20dc49a87a50f4e026c0698d8b01262fdc04f815d05ae0ad443483250372066c07385a90042180c3e888c7070a063c213415d9b162fdc0ae860b0042161408e80d501820104807428f8fae0a420b0cb9901e62e5a022c0ed0e2e0a2c14887630ec205ac0458189052603f432b80f7050a1cd4399872b01f604e402283d107c630b42358087031e229c156860b037e0e640b085eb1246249c45888371a3633ca022c08b0e5201120c7c087060a052408f802b01fd011609c80fd0522195c07b81470296362c5fb80a1014601d4060808700fe047418e8045188222fc1688f5f0bd501160e0831d10da234408a811b0a36063c022418981fa0a2c148865701ee03b439a873301f60f640c489930fba1d843b187190e2e0abc131c36d06ea053414e418985160a4407b83d901fa195c0b580ed0e52229445f81890e361e9c06982630bda04e41b687a5070e026c04380750879098e30185e70fa20e141b8418985160a4407b83d901fa195c07d80ed0e661cd415587dd132a254c45f88a506c605ac14287290e4e17ac11d86030c1617cc3e882b502860da41928189051e13cc5fd809f04c617da155c8bf0cae1d843b187170562182c15542b3864a050c2f942b18ec21d8c38b85ef028604fc12a42af9186220c78b82ab8be60ad414ec14306490a5645f8f16851f1ccc39a82b506da0dbc38d823b047a050c2378325089211a42204189852203dc14983d90e6a1ccc39580fd01f6021c3d2809b051e182c15d82ad1156062462088a51ca20db407f823b0e320aac3ee899b029620dc01583050849062614880f705260f6407e88d113263c7c0a787dd00fe3a6c2358d3f031211dc133428f87b20a3c4c987dd0e321c5c1b68e7b0bd50a3e45288bf04f60db2145c2850fd605aa144c40d06ee28aa0b6c16d0fd600c4142c0ed019e1cac03c416d82da009a036c16d00d90a0633b826d17862e7401442778c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f430181070c860f0c3cf807f00ba033c91e81b301fe0a9c41a809f0022051a02ec7eb028e0284083815700b2180c31e82410c860f0c03c879f247a03fc07e80f700fe07043f582910cae004403f80fd013e047401986f70d5e24dc6678da50236028c6c2405980b21fb44ad814680b3041c8ae80fd02ae03b407b80fb014201fc0e08059019e027402e838507662fec14980cd03a20a4404d81b1022e03ac03c8695025a03fc0d985491d0e05e446a88cf0312396c1ed814301ba216202ec09d00b2033c07e80f700fe07040ab80ed020e03ec05080f501d61f4403c8259013606c408b80c705261a5409680ff0366152402e80a302f2062489d88d311aa369472d811501ba0f6a0c4c3d70a060f6c7438e5b11a905e635989671289017602e81f105cd04b60838059013a07b407a40c78cca23ec7d2409d80b201fc07e810701ee028406383b3019a0a442eb809d0cb50336149838509de0f6477f88d1119e22946018cab0cae062a063c09f00b2033c03f80fd020e03dc06680790bae06c453980ff0666031a066c0f500b31fac1488059019a06245fd40cd820e1f443a589dd019a0b9c171833303e1016607687eb052203f407b807f038203ec050809f023a01641c283b317f60a4c266874907b23bfc46888cf11ae2294601890b14ce05e432b82950fba04cc3b1836d02860c5411c82ac80b31fac0a387d100b22772083c14f05221fb40a782910fd6033c0ab80ed00f2034c07b80a101fa04b430186430786071c08380cb046a03fc0d982a703de11ec2e58d110ac6076c22186d3129630ec44e883712c6086c67b8945046e00dc29182b683df033c07f82a7036603ac04f8d2512d6242c810809b0b6a01820e3c12d0c860f0c06987a90136071c008c01117ed073680584b8838f01fc09686430492180c07e814f05221fac06780ed01d6055c03c80d301ee03ec050809f034214ac6ba8221106a24dc49a89390eb61d641538ccf114a22fc07f81ef039a0a4c1e98ed5038e0e2c32c85170906114c26e41c78eb21d6c365845304c6071c38e85ee839b01d4835412d825a1a9409841c7828604fc1928483039a35dc3c6412d81a602fc07e80f700fe07040a782910fd6033c07580d30142071c132838507662fec213829303a2234446b809f023a2294485852b025a3b52132c7d104b227144f942218ade258c4b58953121608847df426181fa033c04f81a1023a14ac6f6856e84b316c432d41c7829e0a443f58daf01a603dc1e883d305260ecc463837b04ca13b402f401180ea00420adc14f0521028601880f7038e02840ad80ff064e01fc36080cb0f3e172c1358bfb0c861b520adc305038e02840f6829102b6190c12c80cd00be06260e8818884b30b8c2b2845f17f502860e3915d038e02842eb825901fe071c0ad86430cb61fb404e425981ee071c103832700fe07f636089e50f3d02861828261013602842618241038e0c1403a85651eb2362c12f82ff03fa0b0a0adc3c3247902860e38075060a0b94171826b07660f1432185610aca16346c5855902b602820e3c039038e0fbc098423587860ba20e3c259062e03da0dec6590649060e3a88182836f365425c87730d11060e02f86430ac2060c3e8410582ae03ec38f81050e41062e12083850d321f4c328865d04be096c09c80f5077a0efc27085651e123a4c1b78af2826b189c16b8928824b0a4c07681570e3e03ec094801907160dba05dc60f1e1630c2000c1bd034a049416c814b05a600c405880cf038e1cec0bd814b017606f41fb80eb013e021c07d81b7040e107400092e9026a258c3fd80fd0a56182425088f71a4a31f44c087550eb61d641548453110e1f9c45384990ca20c5411a818b0bd902ee01880790062021c14980b1019e1cec6c68987199e027c377814b01d603ec05d800102161b2c9748e1103c2112423782ed1e8908d66fa861f1ea5049605d8125046a021a021c0fb062a010c05582ac850702c404f80cf01fa06c4097852b0c1230dc14142db8ff603f216cc629026104d661d8c1f02690b4e3f781bc859b16c47a3879908ea365401e84ad09d214342a042c9870a0caa163c03102ad0a6e112825e8517497ca1682fc850b055412d42618f4a0a420b5c7a502d5091e40780f6846b0c2c03f41a58ff2052a0b5c7f7052105663f6814a82af00340b58803050904b635985e506dd048607e8d4d01ed039e3fc829081a317ac79786ae801b003403c40bf8f52026a017c14b028e0cec69f812d005d011617182e101a20112057d3010af901161c0828d04c100861d98fd1185a034417182e70666417a006c16b015e01142a380ed05160a1407e800d028e00840c9859b013e022676c814a8043051c07e86050522195c149873501f602244848c091806221c49a85eb0bda052c38b84bd0272261407b87dd07c20082044c6050526074c2a6854b013e110c0a584750e0a028c76c807f016a021c1d9906b0112417c01e8dd302b10036145814702d602bc14980450a8e0a2c1428729001a04841e880e7100a055a006c8c7048e08d402f815501be003405f90f105860692090c285008a05ac0578293051603f439480870242234c49b880501ee0a6c301807300fe268c7014073829601cc161840301cd0a6e07e808d00fe35343288ea520b2067a046c08d0295048616088311162) (ReplayFast.packedGroup 6 0x32ac7df84b701aa066421085e3018101a601882910012022c067809f01da055c07b8147034205f403c8fb101fe01a4043817500fe03540a740c184520a6a034c03101da033c03c829109de055c0d08009011605f4365894112a22f641198c211292304c60180f71f6203fc0a380691fa20f443ee814f0bc62f340cc854a80d3051c1148225050901661c781668023050c9d8400980220024093803101ee01a4149805901fa03ac060800106360c742eb80ff00fe06c43f58085019e068404f812f00e314ac03c8157018a24d44b180710d650316076815701f630ec45288bf12a61b347e48f1700ce078408240c180121fac02c803101fa0044004812701ee01a4149811511a23b044b18935070e033c06085d70256031445988ad1072221c4ab8bbb019e03dc1c3807902ae03b409181e9054a08e412e412380f203dc06780ed11ba03fc0ab80eb036203f478b80fb0246145c20540c581ee0a4c1c380cf0256175c06280ea82570f547be40c580f203dc1c382cf03d2394407f82d10362033c07e8ec101f604cc095817b010a01fc08b81c1018904ae07681570362033c07e80f701f604b40954133819e03ec29583db013e33d4042807e825b1e343c1841f0eb209dc358412b81da055c0d880cf01fa03dc07d8e03084a146c03f83db010a1e0c04f812f0eb209ba060c059006203f40088009024e03dc0348293022a2344760838701d6034c1e98e03084a146c03f829f054a0a4c06983d3070e01e407d815701da030445988ad1776255c41c8129026e1d643bf8145043a0c92060c293070e0b4405181310c52030208ac0110012049c01880f700d20a4c1c3807900b230ec62088a5117e254c72882cf01fe07a40f081150bae1fac091c0eb013603f40d88f17019e01e407b80fb02ae03b4033810502f602140ee84ab00fe360c00585391bb604a2033c0670eb604a2082c0ed1e2e03ec0828145233e1a042f9410581da055c07d810504a608743ac82b2822b00440048127006201e4034829301ee0e1c62082cf03c207a43f580cf114a00440048127006203dc0348293070e03ac06983d306da04dc02c80fd00f20056149813f028a050c4a980fb02ae03b400c823b020a0f6c3ac8325002a0ad430388808183447c4228f4280d3002403481150181046e0ae86b50d66182c08d40c18062016407e80090fd6033c03c801101da055c0d080690182047409140c18b6a030442781e48247175c09380f7013e129407f852b01f603ac01f807f01c6070411087590246252461d890b12c635d43598d250cb209da091c0eb04421d643ad81c10a56016c3668fc903b6048c49c8c0b1a4a0a6411386d90461048e08386b302370ad40de411583a20edc2d887eb039a060a083c60b2035040e0ec866a80d30044004803101ee027402c8031001201a43f580cf00f203dc008812706ce04c42038ecf22aa0c0c17e8d8303ee048c08181b303ce172c74e88951d59031e35786ad058a14a40ae4069801200440938059006203dc034809e813b049c18280010636048c80b40698fd6033c07e807906ce04c420380ed094a3b3c8aa81230605016e39e8ce8801301a4004814700621e9c12b80d2801301a406381470022016c01880f7010e01e4004800106360c7414e400980b2027c0a580090b0a04745cc80f31d32145413381a301821bfa004c01100b203f40a58293010e03dc0048995133622c441b8e511e3e0a72004c01100b203dc14980fd0296195c1ec80870fba1d540ab809d195a048c37580ff0dd203546c5847700fe0c0c00481af04cd027607e865701ee0a4c1ec838701f6055c0768cad01fe035403f813303823c7c0a188d311ae11ac66788b112163f240b7405b818e051c00880590a8e1eec120805b0ca2041c08e803100fe03ec07b808700f20a4c07e831d03820e1c78f88d311ae22c44858cf5059e07a404e410784823d0c7498f590351031e03480c7028e016401881070b6a06e474d8b990a2a099c0b48c5e820f031c02c803101fa195c03c8011013e03dc0a3807f038204540a5815701ba362c4e88267030a041a08ac15709de0982083c07f010e03dc08180ff05fe1bdc0198d1903ee252c44e831e81bb04ac2018405234d03368be8582818f051c008824100b6088c01881608143122424286ca813b1abc26a813480b7028412d825f0b6a3c247ac856480b31fb44018147211603040a3908b02b216bc4a190eb002218f42ae84430146016c02c809d0ca200c407b8291019e021c03c807f05260c741c383d905a222cc4568c411776300c46887dd084a1dec3bf86ca813b332c2bd4059802205640a3908b0b5e250c875805b0c7a157422180a300b206843628651006203dc14880cf010e01e403f8293063a0e1c1ec82d1116622b46208bbb180623443ee84250ef61b2a02dd08b0c7a16bc2ae8943013a016423086c500b629fc7c4922508062072042c33f0109027631e85c31a8203042ae845f1e120272050cf5b04bd02761db81831f761f4200bc0170ac901760f681b2802f005c75a825a802300c4008405989ce0832008c10701ee03ec05080ed02ae0164301863d0482190c07e8249078648f43cf80ff00fe070402e80cf03660a9c00885d70362045c35780d1126a24e449f88bf181620dc2f68237227606445ed8516802303dc0ab80590c7a)) (q (ReplayFast.packedGroup 6 0x2eac016918a815f0024018807901620104067873b0116021c05780eb0c1e1efc4c38831116202dc0d981a10ff603dc05a807f0173021416c40b7801200c403c80b10082033c39d808b015e03ac30787bf130e333c0438c7d0d9a123450387fb02a102be0208031019e02bc0d0814b028e04442db8286816b183c05a81950d8e1542057c009006201e40588041019e1cec0458087011a03dc0a88bab12f6261c66788b10d961234168408d82960024044c03100f2021c02080cf0112261c66780b10e7601e40a38d1905710226148814b001202c439d91cb0f820a4c1c283f301120dec4a080ed046625448224089801202c400d80ff259603b2034c00901850106018804100d2063a020c009006202c4045804101fa1864043807900d203dc0a88cbb130e20c4529807f011203ac0e98ce30656027c246854b0c52025a044c009006203dc02080fd0162021c04586191976261c4188089013e00b42cd854a8113002407b80fd0162022c03eca5300fe02240a340698062010404587f900d2021a015c339005501a60a58009016203f430c80790abe261c4588147011a0afa022c621049d01063fb80310116021c03c8045028e18a40a580090b7602c406a80f301fe010403481cb0c1e168407b4069845215f201dc33f101e00ea022c7f70062055c0ad803100fe022c043814700260664022831d048d01160098087016a002405880bb030e08a406e401584522e9a007c2bd0e0e329a004c00f001201140a58c8b00ea00244038031001e01140a580690012044c82f80150526051c14882af00fa02bc03481b3006201e40078009008a052c08981db0522055c27789470fb901f6018800f008a02e2007c0090fde00c405b807f00f2021c05780cf00d203fc0a581470522003c07e80ed09de01f40f940b7806202dc045808700f201a407f8045028e0a440a580af019e003c07e84ef01da01f412b809e816f00c4043806901fe01e405781b302ae32ba034c069008a051a034c04500d102be402800880e30ce406a803f078101a60188291001200940a740678b8612d2022c7ef001100de128849880430cb4145401580120fcc1d6400f900e0022006c87b2081002600480690062003407e808b0556025a006c00d01d600c403480fd01ee0054093800f013a000408f831d01de0a4c2eb807f0fd606c404280cf013e0684038400f801a01a40188009002a049c3f580eb01fa022c302807901ee033c022886d112a234449a80210bae026c0d88d1520423fc4007809f00fe02140d9400f81fa033c30282c501ee0a8407d809b036240847f890c70d5e027c03f852900c6021407f81e70436003c1098037062a09fc41e83970569008606780eb01fa022c30280f700ce00840bd81310c5201fc0cf86510241019e05b83991221008606980fd019e03ac0458605058a0a8403c813101f603b40a080210596027c0e0862900fd011606780eb01fa181403c80f701f630246208105018a38c40e98ee90a9601fc04f8209089e0b64175808501fe06cc153843b107a219447385d7006e026c0d8821b1126226c48a890b05420b14072810c803b07a41cb903c802b00c400a800901160674034809704d203f200ac01d001a175c00687eb006203b40ab80d3001a03ac004808b00d203f43028079003a03dc07d80cf0042027c022829307a6019c07f81b30a92050400a8389029a02bc0638939126624fc605842b106e1d640f140af8caa06f200ac2a705260f4c0768ff91342234411e8239002a3bda033c0d301ee0a4c1e980eb0042027c30280fb0c5201fc0e080af115e1a546a680d108ae24d425e88a5117e254c13d806704c502be23a865101ae437c8b287e7048a1042022c475001a00241d980f5008a16fc057896922be0a32057c5bf015d0116087804481eb11d431480f5078e160a07acf9721e2037c8e8402183a6303c804401d806204c4010829300f20034004808b00d203f40d8809b01ee03b408a87eb01fe05b403c80eb011606cc0a080f50c0a22bc227860505621a546a680a9003a3dc449b411581d607b43f5809f0d0a033a010c00d00120ecc20381f9004101a63f6800d80d2002401880fd0522022c0068193012e166c04f8ed9029d0036034803101fa0024045800d0c0a0a4432b807901ee052c0a38115010e3fbc046807e822b01a407e82910cae002403980f5a2ba01fa039c0fd0116181407b82b10242028c49a88bf0bda04e421e400d801200c40458069001a0b0404b400d806201e407a806900120034045829101fa03dc0a78147022a021c097886d11a204cc76c80d500e6027c07f8cad052504ce04380fd01ee01fc0cf8f1f04460b0c14981691fd904be03c808b18763024620812f1a5601fc18e80b51a92024c264411580f2022c0cd8115044608bc8ae8c4b0dea362c03f8c1501fe04cc04f817d012a05fc37b857f1292119c4788f1282671c1423a86e8825f18a406a809f02fe03fa096c6b5045a1cd467c86cc82471cd44c8411583363fb416140f581ea01a64018068820b184490f409181ee0c740a4811f00fe021407f406980d2051c2db8031052202440a740f988ea091453f8ba6818b115c306406980d2030601880ec80d301a400481a101f200c407b8157013e0a44149808b028e05f403c84ef1f621b2c07f89411292300c4a88c13029e) (ReplayFast.packedGroup 6 0x1124237813707a23732001c00b026200c40088293003603dc0438029019e02c403c8fcd01fe0034020800b00060a4460c808d0b5e19dc136828122ca15ec07886db0dce038c34f4011806202c4005801b01ee021c01480cf00f23f3407f804100060a4400881a1036e04c2008c03100060a4407580b10052033c03c873b003603dc00580d31dca05140438bab130e22c44c6883719e201640a8812b130220e400883d3003a22e46678a071f9a003434c821d1112223c0e2810102120bc2005c03100060a440758029019e02c400d815101ee021c07d800d00f21cec7e68bab01fe261c4c488b112ae0b440518055013600640d0808501da00d403f8293001633d4094875501b500660188003052200d400d803101ee00a40678087016201e45d5898702a222c416882cf03d207840ed80310162006c0a880f70052033c04380791756263441b82930256260441c8003052203ac00880b5130e333c39d86cb0886028c4c489571162003402080ed015e016c14c80430eb20c94031856721ea09c411987250032489a021c01b006203dc01480cf010e02c45d5898912ae302c7c08fbf09a612f4021405b806202c400d815101ee00a406780871756263441b812b130220e4001829101d600444c48c0b130e22c439d80fb211a10b43c6875900b2134c12a4055803600c407b8029019e021c05880791756261c667873b008201542d789c080ab00a402082570341000e014801b0fa6000a015c01b0052000a00dc01b0ff6015200fc26d0041006e01880fd0052016c00080cf016201e400d80eb0c1212844c389811316333c443890b0056026c00f902119b202c401480cf00f21cec0208547010e03fc0d98f771d6e020c044402b80b6175c000401b828e00c414880b10052033c03c873b008203f402d8001010e02dc04f81a10a5600bc01580ff00360a4c2778a26816f016c0008031004a3b6401580fe80b701543fd800c808712fc02140558296051c02d80410b5e09b44a1832d00a902ae12481e921ea0b540c686d2812737843df860f1665023e1148cbc80d3183c4ba87be80b700a4034402ba56e0a3c0434029805200ac018818e80571fe40188029000200ac0778087064201fc0178040808f08f41d04029801a1fdc0188079010e02c40068041028e052c1488013013e011c07b805b05260fac1ec88d120ce0a6401480ff02ae32b2014c0410b5e250c37a826d0052080c009870701aa00fc6c5822b0afa513c0af406381f6171c2e1807f013e446c0ea405b8b5e09b44a1816900ab3fb4014404987e60dea023c80f001b00c407e80b1008e03ac304808700f203ec020805b02ae03b42af8987131226044c5898d1162255c4438837011e018c07b81510b560cac67180ff03d2078436381b7013e068404985d701a601541b1800d097e02dc38f827d0e49003607580ab0742012425d800c816f242c25f885b0e3e141423f847d10fe046a02ac0931162055c07e80b101f6151c14983d321663b9428d80550032127c0fd84670881023e07680fd016203ac30480fb036204c400f85ed006a0a4c5f4813f028a07a417c40638ff206cc0db81a080b700c407e80b1008e03ac304808700f2010402d80f702a232ec195898103d207844438063036204c400f85ed006a0062031c0b101fa03ac3048cbb130e333c0ab86cb01da263441b898b12162624605832b03c207a42d580ff19c603ec0db809f1c22112405580cf011e08dc2958d2500c60ee402140ab8eee024c1be88a724e20ab202dc03101fa02c402380eb0c12021c03c804102ae03b42af92e9130e26244c08ccf1816221c68c86cd01fe078402d81b10262007c2f6801b0031016e04381570d9a078468c80ff0d9602c407692e9083a03ec3fc80cf036e027c2b78d2500b611243ad849905520e8c4538a0701560df2047c609009e020c6774089899e10fc0f58458808f02cc0a3806900620a4404380790162010402386eb02ae023c14980b701fe079c37b809f04ae2fdc23a808921be455414b86030592081205bc02b0295023e018808700f202c46c68987116227ec07f802b0371011e01880fd010e01e405880fb0082055c07692e9016e052c0d3810b12f6252c5dd83a3113a262404789830576180c4558089013e1ddc20e80310056421c07f804700fd02de018808700f202c41498391034e25ea004c009050501560048054803f002400f4035801200d2026c0090099001e0048006804f002401340038012000a059c009016502c600480b0814f002405340b580120f22057c0090e99023633b8d9480fb01f407c408997ee16c432f40678e0a14ec033407d97ee437c37a4041801200c403c80b10082033c39d8089011603f430c87bf130e20c465b809f010e01f40758e3100fe023407b8fcd017203fa046c0090062022407e808b00f202c402080cf0e7618643df89871062021c03e80eb1c62023400480b100fe03f465b82d9013d02360048031011203f4045807901620104067873b0c321efc4c3808700fa336407f81b31f6501f60048031011602c403c8041019e022407e8cb7013e021c046807d01ed0236020808d0366052c0128146811302bc0008031010e010404481b303420804048802517c6051a044c0af016a1fec00480b50112000205ac009006201e40588041019e1cec04380f70122))) (q (q (ReplayFast.packedGroup 6 0x13bc07f81b3054e50140bb908d12c60f841f1839d073e254c28b8fbe8017051c0188011002e022c00980f7002a03fc005822301b90056001800d004e03040188079052213bca028fb112c605f460f8015205e03f2009c03100220a440338c550f4a362c04d4011801a009c00180c100620044149829109de01e400980f707b22bec1c68989130201344ab8839047a08e40528124802700c406081c900060b1c013800d052600440a38079052213bc0338021002613cc045860f0102261c4c48981199e255c21590090e423efc3348657047608e425d8517060200941ca8907036614b46e740138062000c1638027001a019c00f825701fa027c0d088f680230b1c0138003018200340188293052213bc03c8011028e004c07b83d915f60e344c08401180620e425b836f195604e432881c2802700c41638003004e003406081c900ce10740458079052213bc010822308ee00ac2bd80f30026027c0d08095005a40240228c7d12822eec61d862312a226244b1872100860e4c922823b040e1262009c0310006072400680c1004e019c0108223005603cc03f84770af6161403c829109de005401280fd0366112c81786191ade28fa008c02701820034018800300f20a4c14884ef002203dc57d8989028e302ca02803d01fd00460a3803100060034060802700ce01e414884ef003e008407e82231b2a027c0d0852b1f0202ac4b1400b806205a40424007806a002c31d8006801f00c4013800d00f2022c0168ba4801b05c4001c0030fee00340a54003801a04c401381c90062003c001808b003203dc0ab860f0f7e261c41880131faa028c03c80c5131a20dc4c5890b199e003407e8011013e03b43bb862900fe00e40e082431a9a032c05e8655040e241409688db0e01004e0018013012d006600681a4802700c400182c10115003601380310006022c007860f058e003404f802d0026026c2c488ec8027009c018800300f2003c163800d013e022c307803d0f7e03fc4c38ccf02fd00460188027011603f40498c5703a500361638011001e004c0138031013603dc001808b0c1e1efc4c5890b02d6003404840138062004400780031db2004c03f819d00e6194403d401180620b1c00780e7004e00c43e98003011600340ce806f0146051c03380250105003e075814701d6052c01880270392000c0088015005a027c00c819d00fe1a6400780f700f2022c3bb8157007a03fc19380330dee05fc0228949177630d4478898901d2015c029804a803303ac0a38031002203ac148808f0371004600c800f81d6052c4078031004e01e4001808b01fa004404f802d001a00fc00780ff0dee07d4076401181d6051c033800d00060094010803b2252088c05891748007000c3fb80270062006c008801d007203dc069800302ae03ac03f807901fa182410b81c11bc21ea414989871316026c6678da512160fe403a80cb036e027c08e83f10d5e02843288119173a0364066401d8ff2000a00dc031004e000c075801b00221fe407b8035052601b44c5890b0fee00c401380fd0c12024200dc5d70007052c0a3801b0052000a00dc257028d000e001814a802f005c03a824d04960554057805e8007000c02480b2800700c4148814f028e00c403c801b01fe00740178003013e1bdc07b82930b5e055c02d844300ea158a017c80f0039006e018801d101e006c06980bf00fa00a200ec0b30296007403380b8803b009c01880fd05260a44008807f003a03dc00d803902ae442a00dc03d0035007600e814a802301540088035026218a4030401180221fdc02a4011804e00c402a815701d600bc03c8011130e333c02880ff008204c43148087013e110c0324051805e0144063813100c316d40304055829602ec020c055008102ee06180b3005f1fe401740a5804e0e3413c4091806206c407e807f022e352a03bc1c9006201dc25f8517027e05cc1b980a5043d01de2f8836b0e49016e9c180268093024402d83f31cfe01dc024401780ea055400b404980b6012482f80ba80ef073c03b405d87a20212000c05d0001033e166800080c30184000407580ea0002065c1ad000103260f68000818f032400040c38416000205dcb8b000102e62618000816f2eb400040b58d820002058cd7d000102be06f8000800f001c00040aba59e000204ed349000102461a3800081130b9400040878f320002042c1650001020e4f6800080ef31d4000407198360002033c3310001018e171800080b70e9c0004059868a000202ac3350001014610a80008087000401086751afa00aa00dc0010e0e006c0b28c511c9206ac23c88bc803b000410089172252000403b801c8083000406589ec807b45dc000403b88ea08bc0c0401d8e0e0af4038801c8057000419882ff1836160c1fd8bb6805300042d78060803b00041088328803303ac05940038002006c29d8705003200f40338153000643d42ad934504e61b843ce401b80020804199820e8033000401d81fc802301446f08b0c801b4574000400ba4920002001c0010b86196a000c01b0062021c07b80030002047c18e80ff00fe0354005809d028d002e018801b010e000c08f80ff000203dc18e807f01aa00a4048809f060a033c058815101f60a4c01580eb008201e40d0873b175600244c389810b8e333c458883901561b343658e1103c2) (ReplayFast.packedGroup 5 0x94400881d7097a0d8c01a823f01a6228c03582bb000a038409d80ad013100460138013001a0b1c0608011039200c403c80170116183c2af8987199e042c00a898918164914128895717b209d463e844f0d2e134c4c6898108f615a4149842b009e08f400c852d0206240c0cb813c8033030401381c9001a004c32c844a802f002c25c8773002d005600680c10006002c0138031002601e43aa80150116183c2af8987199e402404f8019000204c400dc00d0062002c00181b3022203e4344858321e21f9c05384310866018a00cc00d001600c406082c7004e004c0e48015011601e4307855f130e333c804809f131a1d6c3ac8d2318fa042c2278019013604c401a80c9052603fc09181df08de01a42b68667027a0c9200cc013004e030400680310006002c00a808b00f2183c2af8987199e402404f875500360a4c00c8023014d006e0068031058e009c00981c901821d5400a808b00f2183c2af8987199e006c0698c7d089e348c4c088390eb61d6400f80f7014a3b941e98323028a011c131401f8062002c16d8013004e00340608031002a022c03c860f0abe261c667810b03b620c400f807f033a3f5412180a30152086407f80590111007e00680310182009c0098015011601e4307855f130e333c80481be8037002c14483770fcd00660058013058e009c05b83f702721f9c3288068802b000c00587550036000c005800d004e0b1c00980c10062005407b8079003e027c00c809b0262002401a8007052601fc57d838d00b626244c0898d08a6255c41c8887036a008472d823901fe01741b64021801a07240138013058e03043ac875b064a0e3415a8615027e06ec03b836e803f002c0608031001a009c163801501ee1d643aa807908f6005c098803501920a4c07f8afb071a016c1538987131226346678c0b106e01044a2807f09a63a1c1938fab1ead0066018809f0032007601480fc803303040098027001a00c403c8de90c12262c63e890b088635d4043807e802f002c018800d004e004c03c8017011a110c07e860918f9005600580310182009c00682c7002607243ad87590eaa01e420e8015130e26244c58ccf1816242c00e810b0d96110c00c800b006203040138013001a072403c810b03b604c401a8cd90ff602d414980ff01fa06c408b807f0d2a048c30484fc803b000c005801b8366068406482a302610066043801700fe027c3fd8e1101fa047429581631a4a041c01b40178016000c04682a3019d0056018800d004e004c005807909420b6a009c0eb001500463e9800b829600c400980f70016004401e8146802300c400180270392030400680790522)) (q (ReplayFast.packedGroup 3 0x1400b80050262000c005800d004e0b1c060803100260a4c00081a1001e0014004809b002a01e43fd80f7000e45fc1c68afb00fe03fc0268989130226340428239047a255c41c81b507a20492000c0030016001400880010261004600580050022005e01a813080230b1c00680270062002c00280150526004407b917f01fe03240984011800a04c400580c907fa01c4033809c800b0b1c013800d0062004c0018015000a027c0d088f7003a003a002c00b08ea00140ff801a800b0b1c013800d0182002c01881c90026005403c80170116183c2af869718fa261c4c484d3089e333c6058957021649145ec8fbf04ea) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476098 : (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) p2476098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h59 h113 h115 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3303 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u115 Z933 115),Z3951,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1570,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z315,Z3458,Z315,Z315⟩,⟨(R u7 Z1129 7),Z4019,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1810,Z2420⟩,⟨⟨Z524,Z3689,Z524,Z524⟩,⟨(R Z1373 u123 123),Z4088,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),(R Z2672 u51 51)⟩,⟨⟨(R u70 Z674 70),Z3873,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4164,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2221 u123 123),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,(R Z3969 u117 117),Z987,Z987⟩,Z1598,Z2346⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3519,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1174,Z4036,Z1174,Z1174⟩,Z1835,Z2442⟩,⟨⟨Z561,Z3735,Z561,Z561⟩,⟨Z1389,Z4105,Z1389,Z1389⟩,Z2016,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3898,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2237,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,(R (R Z1661 u41 41) u49 49),Z2372⟩,⟨⟨Z451,Z3593,Z451,Z451⟩,⟨Z1212,Z4053,Z1212,Z1212⟩,(R Z1874 u5 5),(R u128 Z2477 128)⟩,⟨⟨Z592,Z3775,Z592,Z592⟩,⟨Z1410,Z4123,Z1410,Z1410⟩,Z2061,Z2767⟩,⟨⟨Z758,Z3916,Z758,Z758⟩,Z1523,Z2259,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),(R Z4001 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1742 u97 97) u114 114),Z2390⟩,⟨⟨Z486,Z3632,Z486,Z486⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4070 u114 114),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u115 (R u113 Z2632 113) 115)⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1427,(R Z4142 u117 117),Z1427,Z1427⟩,(R (R Z2166 u105 105) u122 122),Z2820⟩,⟨⟨Z854,Z3934,Z854,Z854⟩,Z1543,Z2276,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3307 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z3955,Z952,Z952⟩,Z1575,Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4023,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1818,Z2425⟩,⟨⟨Z528,Z3707,Z528,Z528⟩,⟨Z1377,Z4092,Z1377,Z1377⟩,(R u71 Z1988 71),(R u115 Z2681 115)⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,Z1483,Z2225,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3973,Z999,Z999⟩,(R Z1611 u64 64),Z2356⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨Z1184,Z4040,Z1184,Z1184⟩,Z1841,Z2450⟩,⟨⟨Z568,Z3746,Z568,Z568⟩,⟨Z1393,Z4110,Z1393,Z1393⟩,Z2025,Z2753⟩,⟨⟨(R u71 Z727 71),Z3904,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2241,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,Z1696,Z2378⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,⟨Z1269,(R Z4058 u117 117),Z1269,Z1269⟩,(R (R (R Z1903 u69 69) u97 97) u117 117),Z2560⟩,⟨⟨(R Z602 u5 5),Z3782,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1414,Z4128,Z1414,Z1414⟩,Z2135,Z2793⟩,⟨⟨Z777,Z3920,Z777,Z777⟩,Z1529,Z2263,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3427,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1747,Z2398⟩,⟨⟨Z500,Z3645,Z500,Z500⟩,⟨(R Z1321 u122 122),Z4075,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1436,Z4146,Z1436,Z1436⟩,Z2170,(R u115 Z2838 115)⟩,⟨⟨Z863,Z3938,Z863,Z863⟩,Z1547,Z2291,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3311 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z3959,Z972,Z972⟩,Z1581,Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,Z2431⟩,⟨⟨Z548,Z3713,Z548,Z548⟩,⟨Z1381,(R Z4097 u117 117),Z1381,Z1381⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u7 Z700 7),Z3881,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2229,(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,(R u128 Z1617 128),Z2360⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,Z1849,(R Z2459 u64 64)⟩,⟨⟨Z576,Z3757,Z576,Z576⟩,⟨Z1402,Z4114,Z1402,Z1402⟩,Z2035,Z2758⟩,⟨⟨Z735,Z3908,Z735,Z735⟩,Z1513,Z2251,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2382⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨(R (R Z1292 u25 25) u58 58),Z4062,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1914 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,(R (R Z2142 u41 41) u58 58),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z789,Z3924,Z789,Z789⟩,Z1534,Z2267,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3436,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4011,Z1105,Z1105⟩,Z1777,Z2410⟩,⟨⟨Z507,Z3658,Z507,Z507⟩,⟨(R Z1343 u25 25),Z4079,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1952,Z2660⟩,⟨⟨(R u6 Z653 6),Z3859,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1452 u61 61),(R Z4151 u114 114),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2192 u41 41),(R u115 Z2849 115)⟩,⟨⟨(R (R Z894 u81 81) u114 114),Z3943,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,Z1560,(R (R Z2301 u41 41) u61 61),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3315 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3963,Z976,Z976⟩,Z1585,Z2341⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3512,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,Z1829,Z2435⟩,⟨⟨Z552,Z3719,Z552,Z552⟩,⟨Z1385,Z4101,Z1385,Z1385⟩,(R u71 Z2004 71),Z2704⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,Z2233,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z164,Z3341,Z164,Z164⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,(R u128 Z1629 128),Z2365⟩,⟨⟨Z442,Z3575,Z442,Z442⟩,⟨Z1200,Z4049,Z1200,Z1200⟩,Z1854,(R u128 Z2467 128)⟩,⟨⟨Z580,Z3761,Z580,Z580⟩,⟨Z1406,Z4119,Z1406,Z1406⟩,Z2049,Z2762⟩,⟨⟨Z749,Z3912,Z749,Z749⟩,Z1518,Z2255,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3405,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z3997,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1715,Z2386⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,⟨Z1306,Z4066,Z1306,Z1306⟩,(R u6 Z1923 6),(R u115 (R u113 Z2624 113) 115)⟩,⟨⟨(R Z628 u69 69),Z3808,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1422,Z4137,Z1422,Z1422⟩,Z2158,Z2809⟩,⟨⟨(R u1 Z804 1),(R Z3930 u117 117),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,Z2271,(R u59 Z3230 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4015,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u97 97),Z2415⟩,⟨⟨Z516,Z3670,Z516,Z516⟩,⟨Z1365,(R Z4083 u114 114),Z1365,Z1365⟩,(R u7 Z1967 7),Z2664⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1462,(R Z4160 u117 117),Z1462,Z1462⟩,Z2214,Z2862⟩,⟨⟨(R Z921 u51 51),Z3947,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1565,(R (R Z2323 u105 105) u125 125),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3304 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u115 Z942 115),Z3952,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1571,Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3460,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4020,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1811,Z2421⟩,⟨⟨Z525,Z3690,Z525,Z525⟩,⟨(R (R Z1374 u89 89) u123 123),Z4089,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1976 7),(R u115 Z2678 115)⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4165,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2222 u105 105) u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,(R Z3970 u117 117),Z990,Z990⟩,Z1604,Z2348⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨Z1176,Z4037,Z1176,Z1176⟩,Z1836,Z2444⟩,⟨⟨Z562,Z3737,Z562,Z562⟩,⟨Z1390,(R Z4106 u114 114),Z1390,Z1390⟩,Z2019,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3900,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2238,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z3986,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,Z1693,Z2374⟩,⟨⟨Z453,Z3595,Z453,Z453⟩,⟨Z1213,Z4054,Z1213,Z1213⟩,(R Z1875 u5 5),(R u128 Z2480 128)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,⟨Z1411,Z4124,Z1411,Z1411⟩,Z2062,Z2768⟩,⟨⟨Z760,Z3917,Z760,Z760⟩,Z1525,Z2260,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),(R Z4002 u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1743 u97 97) u114 114),Z2392⟩,⟨⟨Z487,Z3635,Z487,Z487⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4072 u117 117),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1940 70),(R u115 (R u113 Z2633 113) 115)⟩,⟨⟨(R u6 Z641 6),Z3827,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,(R (R Z2167 u105 105) u122 122),Z2821⟩,⟨⟨Z856,Z3935,Z856,Z856⟩,Z1544,Z2278,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u128 Z3308 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z960,Z3956,Z960,Z960⟩,Z1576,Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4024,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2427⟩,⟨⟨Z539,Z3708,Z539,Z539⟩,⟨Z1378,Z4093,Z1378,Z1378⟩,(R u71 Z1991 71),(R u115 Z2682 115)⟩,⟨⟨(R u7 Z688 7),Z3878,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1484,Z2226,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3325,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,(R Z1612 u64 64),Z2357⟩,⟨⟨Z427,Z3550,Z427,Z427⟩,⟨Z1186,(R Z4041 u114 114),Z1186,Z1186⟩,Z1846,Z2453⟩,⟨⟨Z569,Z3749,Z569,Z569⟩,⟨Z1394,Z4111,Z1394,Z1394⟩,Z2028,Z2754⟩,⟨⟨(R u71 Z729 71),Z3905,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2242,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,Z2379⟩,⟨⟨Z463,Z3611,Z463,Z463⟩,⟨Z1280,Z4059,Z1280,Z1280⟩,(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z613,Z3783,Z613,Z613⟩,⟨Z1415,Z4129,Z1415,Z1415⟩,(R (R Z2138 u41 41) u58 58),Z2794⟩,⟨⟨Z784,Z3921,Z784,Z784⟩,Z1530,Z2264,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z4008,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2407⟩,⟨⟨Z503,Z3653,Z503,Z503⟩,⟨Z1322,Z4076,Z1322,Z1322⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R u6 Z648 6),Z3831,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1442,(R (R Z4148 u114 114) u117 117),Z1442,Z1442⟩,Z2188,(R u115 Z2839 115)⟩,⟨⟨Z866,Z3940,Z866,Z866⟩,Z1549,(R (R Z2297 u41 41) u61 61),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3312 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z3960,Z973,Z973⟩,Z1582,Z2337⟩,⟨⟨Z368,Z3508,Z368,Z368⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2432⟩,⟨⟨Z549,Z3715,Z549,Z549⟩,⟨Z1382,Z4098,Z1382,Z1382⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R u7 Z701 7),Z3882,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,Z2230,(R u128 Z2894 128)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,(R u128 Z1620 128),Z2361⟩,⟨⟨Z434,Z3568,Z434,Z434⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,Z1850,(R Z2460 u64 64)⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,⟨Z1403,Z4115,Z1403,Z1403⟩,Z2038,Z2759⟩,⟨⟨Z739,Z3909,Z739,Z739⟩,Z1514,Z2252,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2383⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨(R (R Z1293 u25 25) u58 58),Z4063,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1918 6),(R Z2567 u58 58)⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,⟨Z1419,(R Z4133 u114 114),Z1419,Z1419⟩,(R Z2143 u58 58),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z791,(R Z3925 u114 114),Z791,Z791⟩,Z1535,Z2268,Z3211⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3437,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4012,Z1110,Z1110⟩,(R u115 Z1778 115),Z2411⟩,⟨⟨Z510,Z3660,Z510,Z510⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,Z1958,Z2661⟩,⟨⟨Z656,Z3860,Z656,Z656⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4152 u114 114),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2201,(R u115 Z2850 115)⟩,⟨⟨(R (R Z895 u81 81) u114 114),Z3944,(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,Z1561,(R (R Z2302 u41 41) u61 61),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3316 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1586,Z2342⟩,⟨⟨(R u65 Z396 65),Z3514,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4033,Z1168,Z1168⟩,Z1830,Z2436⟩,⟨⟨Z553,Z3721,Z553,Z553⟩,⟨Z1386,Z4102,Z1386,Z1386⟩,Z2005,Z2710⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1494,Z2234,(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z1019,Z3982,Z1019,Z1019⟩,Z1634,Z2366⟩,⟨⟨Z443,Z3585,Z443,Z443⟩,⟨Z1202,Z4050,Z1202,Z1202⟩,Z1860,(R u128 Z2469 128)⟩,⟨⟨Z584,Z3762,Z584,Z584⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,Z2054,Z2764⟩,⟨⟨Z751,Z3913,Z751,Z751⟩,Z1519,Z2256,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3410,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,Z2387⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨Z1307,Z4067,Z1307,Z1307⟩,(R u6 Z1925 6),(R u115 Z2626 115)⟩,⟨⟨(R Z630 u69 69),Z3809,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1423,Z4138,Z1423,Z1423⟩,Z2161,Z2810⟩,⟨⟨Z845,Z3931,Z845,Z845⟩,Z1539,Z2272,Z3231⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4016,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2416⟩,⟨⟨Z519,Z3672,Z519,Z519⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4085 u117 117),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2665⟩,⟨⟨(R u70 Z668 70),Z3864,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4161 u117 117),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2217 u105 105) u123 123),Z2863⟩,⟨⟨(R Z924 u51 51),Z3948,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1566,(R Z2324 u105 105),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3305 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z945 u81 81),Z3953,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1572,Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3462,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4021,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1812,Z2422⟩,⟨⟨Z526,Z3691,Z526,Z526⟩,⟨Z1375,Z4090,Z1375,Z1375⟩,(R u7 Z1977 7),(R u115 Z2679 115)⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,Z2223,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z3971,Z995,Z995⟩,(R Z1609 u64 64),Z2351⟩,⟨⟨Z422,Z3531,Z422,Z422⟩,⟨Z1178,Z4038,Z1178,Z1178⟩,Z1838,Z2446⟩,⟨⟨Z564,Z3739,Z564,Z564⟩,⟨Z1391,(R Z4108 u117 117),Z1391,Z1391⟩,Z2022,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1506,Z2239,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),Z3987,(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,Z1694,Z2376⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨Z1214,Z4055,Z1214,Z1214⟩,Z1880,Z2483⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,⟨Z1412,(R Z4125 u114 114),Z1412,Z1412⟩,Z2063,Z2770⟩,⟨⟨Z761,Z3918,Z761,Z761⟩,Z1526,Z2261,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),(R Z4005 u117 117),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1744 u97 97) u114 114),Z2394⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,⟨(R (R Z1319 u89 89) u122 122),Z4073,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1941 70),(R u115 (R u113 Z2636 113) 115)⟩,⟨⟨(R u6 Z642 6),Z3828,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1430,Z4144,Z1430,Z1430⟩,(R (R Z2168 u105 105) u122 122),(R Z2831 u51 51)⟩,⟨⟨Z858,Z3936,Z858,Z858⟩,Z1545,Z2280,Z3257⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3309 128),Z35,Z35⟩,⟨Z962,Z3957,Z962,Z962⟩,Z1578,Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4025 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,Z2429⟩,⟨⟨Z540,Z3710,Z540,Z540⟩,⟨Z1379,Z4094,Z1379,Z1379⟩,(R u71 Z1993 71),(R u115 Z2683 115)⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,Z2227,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3975,Z1001,Z1001⟩,(R Z1613 u64 64),Z2358⟩,⟨⟨Z428,Z3563,Z428,Z428⟩,⟨Z1187,(R Z4043 u117 117),Z1187,Z1187⟩,Z1847,(R Z2456 u64 64)⟩,⟨⟨Z574,Z3754,Z574,Z574⟩,⟨Z1395,Z4112,Z1395,Z1395⟩,Z2033,Z2755⟩,⟨⟨(R u71 Z730 71),Z3906,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,Z2243,(R u59 Z3060 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z3991,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,Z2380⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨Z1286,Z4060,Z1286,Z1286⟩,Z1905,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z616,Z3793,Z616,Z616⟩,⟨Z1416,Z4130,Z1416,Z1416⟩,(R (R Z2140 u41 41) u58 58),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z786,Z3922,Z786,Z786⟩,Z1531,Z2265,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3433,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4009,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1769 u51 51),Z2408⟩,⟨⟨Z504,Z3654,Z504,Z504⟩,⟨(R u59 Z1329 59),Z4077,(R u59 Z1329 59),(R u59 Z1329 59)⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u6 Z650 6),Z3832,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4149 u114 114),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u59 Z2189 59),Z2840⟩,⟨⟨Z868,Z3941,Z868,Z868⟩,Z1550,(R (R Z2299 u41 41) u61 61),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3313 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z3961,Z974,Z974⟩,Z1583,Z2339⟩,⟨⟨(R u1 Z370 1),Z3509,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2433⟩,⟨⟨Z550,Z3716,Z550,Z550⟩,⟨Z1383,Z4099,Z1383,Z1383⟩,(R u71 Z2002 71),(R Z2699 u114 114)⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,Z2231,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z162,Z3337,Z162,Z162⟩,⟨Z1006,Z3979,Z1006,Z1006⟩,(R u128 Z1622 128),Z2362⟩,⟨⟨Z437,Z3569,Z437,Z437⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,Z1851,(R Z2461 u64 64)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,⟨Z1404,(R Z4116 u114 114),Z1404,Z1404⟩,Z2042,Z2760⟩,⟨⟨Z745,Z3910,Z745,Z745⟩,Z1516,Z2253,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3388,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2384⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,⟨(R (R Z1294 u25 25) u58 58),Z4064,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1920 6),(R u115 (R u113 Z2621 113) 115)⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,⟨Z1420,(R Z4135 u117 117),Z1420,Z1420⟩,Z2154,Z2806⟩,⟨⟨(R u1 Z795 1),(R Z3926 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1536,Z2269,(R u59 Z3228 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3439,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z4013,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u115 Z1780 115),Z2413⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨Z1354,Z4081,Z1354,Z1354⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4158 u117 117),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2203,(R Z2856 u117 117)⟩,⟨⟨(R (R Z896 u81 81) u114 114),Z3945,(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,Z1562,Z2306,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,(R Z3965 u114 114),Z980,Z980⟩,Z1587,Z2343⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,Z1832,Z2437⟩,⟨⟨Z556,Z3724,Z556,Z556⟩,⟨Z1387,Z4103,Z1387,Z1387⟩,Z2011,Z2716⟩,⟨⟨(R u71 Z714 71),Z3896,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2235,Z2908⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z446,Z3589,Z446,Z446⟩,⟨Z1207,Z4051,Z1207,Z1207⟩,Z1866,Z2470⟩,⟨⟨Z586,Z3763,Z586,Z586⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,Z2059,Z2765⟩,⟨⟨Z752,Z3914,Z752,Z752⟩,Z1520,Z2257,Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1079,Z3999,Z1079,Z1079⟩,Z1718,Z2388⟩,⟨⟨Z481,Z3625,Z481,Z481⟩,⟨Z1312,Z4068,Z1312,Z1312⟩,Z1926,(R u115 Z2627 115)⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,⟨Z1424,Z4139,Z1424,Z1424⟩,(R (R Z2164 u105 105) u122 122),Z2814⟩,⟨⟨Z847,Z3932,Z847,Z847⟩,Z1540,Z2274,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4017,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1805,Z2418⟩,⟨⟨Z521,Z3675,Z521,Z521⟩,⟨(R (R Z1371 u89 89) u123 123),Z4086,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2666⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4162,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2219 u105 105) u123 123),Z2865⟩,⟨⟨Z929,Z3949,Z929,Z929⟩,Z1567,(R (R Z2325 u105 105) u125 125),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3306 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3954,Z951,Z951⟩,Z1573,Z2331⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3467,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4022,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1816,Z2424⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨Z1376,Z4091,Z1376,Z1376⟩,(R u7 Z1978 7),(R u115 Z2680 115)⟩,⟨⟨(R u70 Z679 70),Z3876,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1482,Z4167,Z1482,Z1482⟩,Z2224,Z2882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3972,Z998,Z998⟩,(R Z1610 u64 64),Z2354⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨Z1181,Z4039,Z1181,Z1181⟩,Z1839,Z2448⟩,⟨⟨Z567,Z3741,Z567,Z567⟩,⟨Z1392,Z4109,Z1392,Z1392⟩,Z2023,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2240,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z3988,(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,Z1695,Z2377⟩,⟨⟨Z457,Z3602,Z457,Z457⟩,⟨Z1215,(R Z4056 u114 114),Z1215,Z1215⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2557⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1413,(R Z4127 u117 117),Z1413,Z1413⟩,Z2117,Z2771⟩,⟨⟨Z772,Z3919,Z772,Z772⟩,Z1528,Z2262,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3425,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),(R Z4006 u117 117),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2395⟩,⟨⟨Z498,Z3644,Z498,Z498⟩,⟨(R (R Z1320 u89 89) u122 122),Z4074,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),(R u115 Z2639 115)⟩,⟨⟨(R u6 Z644 6),Z3829,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1431,Z4145,Z1431,Z1431⟩,(R Z2169 u122 122),(R u115 Z2837 115)⟩,⟨⟨Z860,Z3937,Z860,Z860⟩,Z1546,Z2285,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3310 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z3958,Z963,Z963⟩,Z1579,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4027 u117 117),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,Z2430⟩,⟨⟨Z545,Z3712,Z545,Z545⟩,⟨Z1380,(R Z4095 u114 114),Z1380,Z1380⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,Z2228,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z3976,Z1002,Z1002⟩,Z1614,Z2359⟩,⟨⟨Z431,Z3564,Z431,Z431⟩,⟨Z1190,Z4044,Z1190,Z1190⟩,Z1848,(R Z2458 u64 64)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,⟨Z1400,Z4113,Z1400,Z1400⟩,Z2034,Z2757⟩,⟨⟨(R u71 Z732 71),Z3907,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2250,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2381⟩,⟨⟨Z468,Z3614,Z468,Z468⟩,⟨(R (R Z1291 u25 25) u58 58),Z4061,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1912 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z618,Z3795,Z618,Z618⟩,⟨Z1417,Z4131,Z1417,Z1417⟩,(R (R Z2141 u41 41) u58 58),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z787,Z3923,Z787,Z787⟩,Z1533,Z2266,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z4010,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1772 u51 51),Z2409⟩,⟨⟨Z506,Z3656,Z506,Z506⟩,⟨Z1339,Z4078,Z1339,Z1339⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4150 u114 114),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u59 Z2190 59),Z2841⟩,⟨⟨Z882,Z3942,Z882,Z882⟩,Z1559,(R Z2300 u61 61),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3314 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3962,Z975,Z975⟩,Z1584,Z2340⟩,⟨⟨(R u1 Z373 1),Z3510,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1828,Z2434⟩,⟨⟨Z551,Z3718,Z551,Z551⟩,⟨Z1384,Z4100,Z1384,Z1384⟩,(R u71 Z2003 71),Z2703⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,Z2232,(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z1011,Z3980,Z1011,Z1011⟩,(R u128 Z1626 128),Z2363⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨Z1196,Z4048,Z1196,Z1196⟩,Z1852,(R u128 Z2464 128)⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,⟨Z1405,(R Z4118 u117 117),Z1405,Z1405⟩,Z2043,Z2761⟩,⟨⟨Z746,Z3911,Z746,Z746⟩,Z1517,Z2254,Z3098⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2385⟩,⟨⟨Z473,Z3618,Z473,Z473⟩,⟨(R Z1295 u58 58),Z4065,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),(R u115 (R u113 Z2623 113) 115)⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,Z2156,Z2808⟩,⟨⟨(R u1 Z798 1),(R Z3929 u117 117),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,Z2270,(R u59 Z3229 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4014,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u115 Z1789 115),Z2414⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,⟨Z1356,Z4082,Z1356,Z1356⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1457,(R Z4159 u117 117),Z1457,Z1457⟩,Z2205,Z2859⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1564,Z2311,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z985,(R Z3966 u114 114),Z985,Z985⟩,Z1595,Z2345⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4035,Z1172,Z1172⟩,Z1834,Z2440⟩,⟨⟨Z557,Z3733,Z557,Z557⟩,⟨Z1388,Z4104,Z1388,Z1388⟩,Z2013,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z717 71),Z3897,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,Z2236,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z450,Z3591,Z450,Z450⟩,⟨Z1210,Z4052,Z1210,Z1210⟩,Z1869,(R u128 Z2473 128)⟩,⟨⟨Z590,Z3764,Z590,Z590⟩,⟨Z1409,Z4122,Z1409,Z1409⟩,Z2060,Z2766⟩,⟨⟨Z755,Z3915,Z755,Z755⟩,Z1522,Z2258,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4000,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2389⟩,⟨⟨Z484,Z3629,Z484,Z484⟩,⟨(R Z1316 u89 89),Z4069,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1935 70),(R u115 Z2630 115)⟩,⟨⟨(R u6 Z635 6),Z3824,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1426,(R Z4140 u114 114),Z1426,Z1426⟩,(R Z2165 u105 105),Z2815⟩,⟨⟨Z849,Z3933,Z849,Z849⟩,Z1541,Z2275,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3456,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1807,Z2419⟩,⟨⟨Z522,Z3677,Z522,Z522⟩,⟨(R (R Z1372 u89 89) u123 123),Z4087,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2667⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2220 u105 105) u123 123),Z2866⟩,⟨⟨(R u115 Z931 115),Z3950,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1569,(R (R Z2327 u105 105) u125 125),(R u128 Z3302 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476098 ok2476098)
