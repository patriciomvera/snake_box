import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 66524816023605) (lf 9150562459341049888920) (lf 1024123)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 35738356260913) (lf 14832836769) (lf 3227927)) (node (lf 4228112407) (lf 128107132035269) (lf 57731139051561) (lf 3482023)) (node (lf 1071961176731410598) (lf 48933972254741) (lf 1080995317645164718) (lf 1523857))) (node (node (node (lf 110512261243017) (lf 16644522104) (lf 110512261243017) (lf 110512261243017)) (lf 136901614280857) (lf 51133398294605) (lf 139105067180253)) (node (lf 118207768879251) (lf 15235375299) (lf 1603345245998456900) (lf 3359031)) (node (lf 10805829785) (lf 13758980293) (lf 132506789388489) (lf 3441021)) (node (lf 1482805) (lf 990910679573102740) (lf 1085498367919587504) (lf 17046683665))) (node (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (lf 1548349) (lf 139103053717709) (lf 140203773386943)) (node (lf 88520954929301) (lf 8412670170696942895236) (lf 13208400242012188368966) (lf 3391829)) (node (lf 1035923583082487942) (lf 13893198023) (lf 8389501029) (lf 14362386518)) (node (lf 828761849185206420) (lf 999917328870719638) (lf 137454121795762) (lf 139648178307096))) (node (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 17114587343) (lf 3219847)) (node (lf 120409073868947) (lf 8486466154191170060422) (lf 1908841) (lf 3424613)) (node (lf 8560118005452542083208) (lf 1728595) (lf 1135037413527748780) (lf 13422878792)) (node (lf 828762948696850582) (lf 14564384969) (lf 8523800663) (lf 12483723316)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 35737953443865) (lf 122610379350227) (lf 1007707)) (node (node (lf 6641530511650192507012) (lf 136355548954736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592305) (lf 122060556402848) (lf 3490073)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 66527500509225) (lf 3473779)) (node (lf 132503030833321) (lf 102762974708232082422267924) (lf 7584211053) (lf 14228267092))) (node (node (node (lf 147339658625040) (lf 14227767360) (lf 147339658625040) (lf 147339658625040)) (lf 1116994424628641944) (lf 14832853205) (lf 139105000063196)) (node (lf 118209782145171) (lf 55531042054213) (lf 128108474425509) (lf 3506487)) (node (lf 125905692598437) (lf 14832771277) (lf 128108474212521) (lf 3473791)) (node (lf 1387172460663054356) (lf 103367511432038939215151126) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 103916399665325) (lf 52232909938767) (lf 140203706269886)) (node (lf 119307280507017) (lf 47834058006599) (lf 131407277777123) (lf 3539285)) (node (lf 1333096279248805896) (lf 16040714439) (lf 62129722662989) (lf 16107217008)) (node (lf 1396180759832100919) (lf 48934106603545) (lf 8121131061) (lf 11274813480))) (node (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 105015911309487) (lf 140202699612367) (lf 3514795)) (node (lf 6241361941) (lf 40136939708425) (lf 57731273498665) (lf 3359079)) (node (lf 12685025453) (lf 14430150867) (lf 69826572574823) (lf 15301927012)) (node (lf 35737953558581) (lf 119311441666201) (lf 7986667575) (lf 117659824472116)))) (node (node (node (node (lf 1351813) (lf 1523776) (lf 1351813) (lf 1351813)) (lf 101717107974313) (lf 138003676356763) (lf 17114816731)) (node (node (lf 7822230220957885309060) (lf 139654620758136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 13356277955) (lf 15504023779) (lf 3457321)) (node (lf 14966579355) (lf 1663051) (lf 128108608659625) (lf 3375481)) (node (lf 1080961228892078224) (lf 121510599237829) (lf 132507192107241) (lf 15302008932))) (node (node (node (lf 1286277) (lf 15435874368) (lf 1286277) (lf 1286277)) (lf 103916399648923) (lf 139103053766869) (lf 139104060407996)) (node (lf 7896026202252887867526) (lf 125907840311491) (lf 128108474179749) (lf 3350935)) (node (lf 1026915284316102788) (lf 15906611405) (lf 136904835670185) (lf 10201636888)) (node (lf 103915996995749) (lf 122610110881991) (lf 974931) (lf 116558433779736))) (node (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 139100906021021) (lf 69825364418591) (lf 8523849793)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 131407143526599) (lf 3473751)) (node (lf 10920940896786848227336) (lf 62127843434569) (lf 139104396091597) (lf 1105937)) (node (lf 105015777091763) (lf 66526426865737) (lf 7852564565) (lf 119858042454056))) (node (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3178765)) (node (lf 14832345243) (lf 99135754527523827993837576) (lf 66527500755017) (lf 3506535)) (node (lf 15906349229) (lf 14698602707) (lf 132507192058063) (lf 16912539772)) (node (lf 35737953558569) (lf 14564368537) (lf 16712007896) (lf 131953475846196)))) (node (node (node (node (lf 1368199) (lf 14631256154) (lf 1368199) (lf 1368199)) (lf 136901614297257) (lf 9224371956933029609626) (lf 2072701)) (node (lf 47832447049751) (lf 13624729795) (lf 1876069) (lf 3424565)) (node (lf 8191210140627843104918) (lf 113263389532354) (lf 136904835915977) (lf 3506553)) (node (lf 12550856883) (lf 8117540287063797563540) (lf 132507191877809) (lf 16643981329))) (node (node (node (lf 1679517) (lf 17046683712) (lf 1679517) (lf 1679517)) (lf 9224227824150620029082) (lf 16980353237) (lf 115457101795695841518534718)) (node (lf 84628054252200188107210772) (lf 125908377215173) (lf 1044961022799544484) (lf 3457353)) (node (lf 127005338443943) (lf 14027448523) (lf 1630370142700273738) (lf 1523845)) (node (lf 101716973625493) (lf 999917878962176198) (lf 2056371) (lf 126454038577176))) (node (node (node (lf 1187977) (lf 138552693194836) (lf 1187977) (lf 1187977)) (lf 1135011022429913260) (lf 14967070879) (lf 8389599345)) (node (lf 1269787) (lf 127008023044291) (lf 1071984270166999206) (lf 3342685)) (node (lf 101716705222793) (lf 14027432137) (lf 1135039063399366860) (lf 12080701492)) (node (lf 101717107859607) (lf 14564384981) (lf 8121147495) (lf 136350717116456))) (node (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (lf 1144019321196298414) (lf 14967054545) (lf 3211535)) (node (lf 12684861589) (lf 128107132035271) (lf 62129454227529) (lf 3457387)) (node (lf 16040468655) (lf 14698569875) (lf 140203773452495) (lf 12080783412)) (node (lf 66524279136297) (lf 16711885001) (lf 136904768684216) (lf 12483739702))))) (node (node (node (node (node (lf 1597573) (lf 119858981978166) (lf 1597573) (lf 1597573)) (lf 31339638497305) (lf 1794139) (lf 8389615707)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 35738356260897) (lf 14564335777) (lf 3277079)) (node (lf 6375596055) (lf 128107668906181) (lf 66528037642313) (lf 3359091)) (node (lf 62126769446953) (lf 102762974726248130400632900) (lf 1144046262788145326) (lf 524305))) (node (node (node (lf 6198790635083801870468) (lf 16912957564) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 136901614182553) (lf 68725718605909) (lf 139105067180221)) (node (lf 100615985504407) (lf 8338874188302428700867) (lf 1603345246266892356) (lf 3408183)) (node (lf 10805813401) (lf 14832738507) (lf 132506789388457) (lf 3359103)) (node (lf 1387141674337476628) (lf 1761367) (lf 8892402629997261095088) (lf 17046839422))) (node (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 35738221977629) (lf 139103053717661) (lf 140204511707358)) (node (lf 101715094462613) (lf 8412670172895966150788) (lf 1612353545167503463) (lf 3424597)) (node (lf 1035927981128999046) (lf 14966972619) (lf 7315693645) (lf 14630821978)) (node (lf 846776247694688404) (lf 1777753) (lf 8389599349) (lf 98967321215016))) (node (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 35738356211743) (lf 17114587295) (lf 3350935)) (node (lf 837756402579759250) (lf 8486466157489772093574) (lf 62129454243941) (lf 3457381)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 1957999) (lf 14228185172)) (node (lf 855785096552431766) (lf 16711885015) (lf 8523800631) (lf 12080119860)))) (node (node (node (node (lf 106662426886276) (lf 136351656640566) (lf 106662426886276) (lf 106662426886276)) (lf 66524816023593) (lf 138003676373211) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 138554572243056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592289) (lf 122060556337312) (lf 3522841)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 132506789404901) (lf 3506547)) (node (lf 797232803100295312) (lf 102762974726248130400518164) (lf 7584211025) (lf 14362484822))) (node (node (node (lf 1286289) (lf 14362001472) (lf 1286289) (lf 1286289)) (lf 1116994424494424216) (lf 14832853197) (lf 139105000063164)) (node (lf 118209782210711) (lf 55531042086981) (lf 130307497681093) (lf 3522871)) (node (lf 125906229469349) (lf 15906513101) (lf 136905372803273) (lf 1106053)) (node (lf 1387172460931489812) (lf 103367511405016791359471638) (lf 974965) (lf 12483493912))) (node (node (node (lf 1695879) (lf 139651399532616) (lf 1695879) (lf 1695879)) (lf 103916399665309) (lf 69825364451415) (lf 1148555359906676926)) (node (lf 101715631349909) (lf 56630687899719) (lf 128108608643271) (lf 3359063)) (node (lf 1333122668064800809) (lf 16040845519) (lf 139104396091621) (lf 16644087928)) (node (lf 11437512784544570728470) (lf 66526426882121) (lf 8389566565) (lf 109962437656616))) (node (node (node (lf 14161207443) (lf 125358956118106) (lf 14161207443) (lf 14161207443)) (lf 105015911309471) (lf 140202699612319) (lf 3547567)) (node (lf 10805813403) (lf 48933166948361) (lf 66528037642343) (lf 3408231)) (node (lf 15906250925) (lf 14698586323) (lf 8523735143) (lf 15436144742)) (node (lf 31339772813353) (lf 136903762043033) (lf 2039929) (lf 119858847760436)))) (node (node (node (node (lf 1613957) (lf 13423296584) (lf 1613957) (lf 1613957)) (lf 101717107974297) (lf 9224371956933029675210) (lf 17114816699)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 13624713411) (lf 15369789635) (lf 3522857)) (node (lf 12819095703) (lf 6107553867) (lf 136905372803303) (lf 3408249)) (node (lf 12282405043) (lf 121510599237781) (lf 132507192107217) (lf 15436226662))) (node (node (node (lf 1417349) (lf 16107044928) (lf 1417349) (lf 1417349)) (lf 105015911276699) (lf 139103053766861) (lf 2089087)) (node (lf 7896026205551489900678) (lf 125908377182403) (lf 130307497435301) (lf 3547567)) (node (lf 1026919682362613892) (lf 5436465223) (lf 9150666052579048063144) (lf 11275378728)) (node (lf 103915996995733) (lf 119311441649815) (lf 1666398940256174162) (lf 117657945423896))) (node (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 139100905971885) (lf 14967070935) (lf 8523817073)) (node (lf 7969822186296669536392) (lf 127007486189767) (lf 131407143526567) (lf 3490135)) (node (lf 101716168335525) (lf 12396716465226540220432) (lf 139104396091565) (lf 1187975)) (node (lf 101717107957927) (lf 48933972287513) (lf 7852564533) (lf 125355600674856))) (node (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (lf 140200551833775) (lf 14967087321) (lf 3195149)) (node (lf 10805813397) (lf 99135754527527676485877768) (lf 66527500754985) (lf 3539303)) (node (lf 1062952877965025444) (lf 14430134467) (lf 132507192058031) (lf 17046757502)) (node (lf 35737953558553) (lf 136903762026697) (lf 16712007864) (lf 136351522422836)))) (node (node (node (node (lf 1630343) (lf 15302344804) (lf 1630343) (lf 1630343)) (lf 136901614297241) (lf 9224362949183415074970) (lf 8389501021)) (node (lf 1252030385236410391) (lf 14161600707) (lf 13134604257418583777348) (lf 3473717)) (node (lf 1318945) (lf 119860593524939) (lf 136904835915945) (lf 3187075)) (node (lf 12282388627) (lf 990910679573217428) (lf 132507057856721) (lf 16644186232))) (node (node (node (lf 1679533) (lf 116561655005256) (lf 1679533) (lf 1679533)) (lf 1126004373065261210) (lf 14832803997) (lf 140204578824415)) (node (lf 84628054252196339615170568) (lf 125908377247941) (lf 1062975421309026468) (lf 3490121)) (node (lf 127005875314855) (lf 14027448519) (lf 1941613) (lf 1089600)) (node (lf 103915996881045) (lf 999917878962176150) (lf 1859795) (lf 131951596797976))) (node (node (node (lf 1319057) (lf 139652204838996) (lf 1319057) (lf 1319057)) (lf 1135011022429913244) (lf 14967038159) (lf 8389599297)) (node (lf 102815008792731) (lf 127008023109831) (lf 1044962122311188646) (lf 3514795)) (node (lf 6789194545579406164104) (lf 16174948557) (lf 1135039063399366828) (lf 12214919222)) (node (lf 105015642742935) (lf 119311441764553) (lf 8121147479) (lf 138549740404776))) (node (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 1144019321196298398) (lf 14967054497) (lf 3244303)) (node (lf 14832345237) (lf 114912455614601) (lf 62129454227497) (lf 3285391)) (node (lf 12819226791) (lf 8043744303020015894674) (lf 140203773452463) (lf 12214255633)) (node (lf 66524279136281) (lf 14564270233) (lf 136904768684216) (lf 12214337590))))) (node (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 66524279119913) (lf 52233044189259) (lf 1040507)) (node (node (lf 117110136316053) (lf 138553901154406) (lf 117110136316053) (lf 117110136316053)) (lf 4362592317) (lf 122060556402896) (lf 3408153)) (node (lf 10805829787) (lf 128107668971721) (lf 66528037642281) (lf 3391859)) (node (lf 132503030849709) (lf 102762089264516544363790356) (lf 1144045712428351662) (lf 1187904))) (node (node (node (lf 7379382255801213173892) (lf 17047175294) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 833265998702641304) (lf 51133398294557) (lf 139105067049149)) (node (lf 118208171548823) (lf 1613893) (lf 130307766132963) (lf 3424567)) (node (lf 725166411895472272) (lf 15906480331) (lf 136904835899593) (lf 3383707)) (node (lf 1387172460931514421) (lf 52232641470535) (lf 1085498367919390896) (lf 92369177608216))) (node (node (node (lf 1695889) (lf 131954818023496) (lf 1695889) (lf 1695889)) (lf 68723839311925) (lf 9298154428528259072156) (lf 140204511707326)) (node (lf 101715631349911) (lf 8412670172896167501956) (lf 1612353544764842054) (lf 3473749)) (node (lf 1035927981531652230) (lf 16040714443) (lf 8389501005) (lf 15301910628)) (node (lf 846777897163456660) (lf 48934106603593) (lf 8121131109) (lf 100066832859176))) (node (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 69823350956087) (lf 122610245099727) (lf 3416479)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 66527500755045) (lf 3506533)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 7584211047) (lf 14362402902)) (node (lf 855784546461073558) (lf 14564384921) (lf 7986798679) (lf 109963242962996)))) (node (node (node (node (lf 1122437) (lf 138550679928886) (lf 1122437) (lf 1122437)) (lf 66524816023577) (lf 121510733439131) (lf 16980599003)) (node (node (lf 7822230218758660702340) (lf 139654083887216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362575921) (lf 122060287901856) (lf 3375401)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 136904835916005) (lf 3539315)) (node (lf 1080961229026328720) (lf 121510330785989) (lf 62129722499121) (lf 14630920282))) (node (node (node (lf 1417361) (lf 14630469696) (lf 1417361) (lf 1417361)) (lf 105016045559987) (lf 16980353243) (lf 139104999932092)) (node (lf 6715326495144419672198) (lf 117111478853827) (lf 130307766132933) (lf 3178813)) (node (lf 125906229502117) (lf 14832738501) (lf 136905372803241) (lf 1089553)) (node (lf 103916265447603) (lf 103367511432038939215052822) (lf 958547) (lf 10201071640))) (node (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 139100906021045) (lf 52232909938719) (lf 8523849849)) (node (lf 101715631349897) (lf 56630687948871) (lf 131407277777095) (lf 3408215)) (node (lf 1333122668064743432) (lf 8781650092566125297862) (lf 132507057823949) (lf 16912523388)) (node (lf 1396180759429439510) (lf 48934106505241) (lf 8389566549) (lf 116559507521576))) (node (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (lf 140200551866551) (lf 140202699579599) (lf 3383707)) (node (lf 10537361557) (lf 48933703852041) (lf 62129454243913) (lf 3424615)) (node (lf 12684992677) (lf 14295916739) (lf 7449927759) (lf 16107233392)) (node (lf 31339772813337) (lf 14564368585) (lf 113643491687329514818043960) (lf 125356405981236)))) (node (node (node (node (lf 1122439) (lf 14228602964) (lf 1122439) (lf 1122439)) (lf 136901614297269) (lf 8191345281055680184474) (lf 16846119099)) (node (lf 47830836387863) (lf 14161584323) (lf 15504007363) (lf 3375413)) (node (lf 14966579351) (lf 120410282221763) (lf 132506789404873) (lf 3449251)) (node (lf 12550840499) (lf 121510330671253) (lf 132507192074449) (lf 16107044881))) (node (node (node (lf 1679493) (lf 16643981376) (lf 1679493) (lf 1679493)) (lf 855787295844221082) (lf 139103053766813) (lf 8523735135)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 1062977070778040516) (lf 3375433)) (node (lf 1026919682631049348) (lf 6376005711) (lf 8855486620552901755048) (lf 12080685108)) (node (lf 103916265447589) (lf 122609976631447) (lf 2056419) (lf 119856968712216))) (node (node (node (lf 139273) (lf 131955623329876) (lf 139273) (lf 139273)) (lf 139100905971869) (lf 14967070927) (lf 8523817025)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 131407143297191) (lf 3539287)) (node (lf 101716705222821) (lf 14027448521) (lf 139104127590605) (lf 10201653272)) (node (lf 105015777091751) (lf 66526426865689) (lf 7852433461) (lf 126455112319016))) (node (node (node (lf 46731190542357) (lf 139652607492186) (lf 46731190542357) (lf 46731190542357)) (lf 140200551833759) (lf 14967087313) (lf 3326221)) (node (lf 12684894365) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3359083)) (node (lf 11879702695) (lf 14430134419) (lf 140203907735759) (lf 10201735192)) (node (lf 66524816023607) (lf 119311307448473) (lf 16711876792) (lf 138550545711156)))) (node (node (node (node (lf 40134926082057) (lf 15436562534) (lf 40134926082057) (lf 40134926082057)) (lf 101716973658265) (lf 9224371956382669815962) (lf 8389500989)) (node (lf 1252047977422454807) (lf 15235342531) (lf 1603345246266916965) (lf 3506485)) (node (lf 35736342732825) (lf 5436448837) (lf 128108608430249) (lf 3391869)) (node (lf 12550824083) (lf 972894631594852500) (lf 132506789224625) (lf 16912449553))) (node (node (node (lf 918828892453732484) (lf 117661166649416) (lf 918828892453732484) (lf 918828892453732484)) (lf 1126003273486450842) (lf 16980353229) (lf 140204578824383)) (node (lf 84628054252200188107210760) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 3342673)) (node (lf 127005875364007) (lf 14966989007) (lf 7584194661) (lf 13422862408)) (node (lf 846777897163571364) (lf 972895731106496662) (lf 1859763) (lf 136349643374616))) (node (node (node (lf 1450129) (lf 119861129461846) (lf 1450129) (lf 1450129)) (lf 1135011022429847708) (lf 17114587351) (lf 8389533761)) (node (lf 120409073885339) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3375461)) (node (lf 8560118009301034123428) (lf 16174948553) (lf 1080994217999302828) (lf 1523847)) (node (lf 855785096552530086) (lf 136903762043093) (lf 8121147447) (lf 139649252048936))) (node (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 1144019321196232862) (lf 14966988961) (lf 3260687)) (node (lf 14832607389) (lf 128107668906183) (lf 66527500738633) (lf 3408241)) (node (lf 16040452263) (lf 1744981) (lf 1144046262788341966) (lf 12215001142)) (node (lf 35737953542185) (lf 16711884953) (lf 2056315) (lf 109963377180726))))) (node (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 66524279119897) (lf 104576584825608357357961242) (lf 8523833435)) (node (node (lf 117110136348821) (lf 139653412798566) (lf 117110136348821) (lf 117110136348821)) (lf 35738356162593) (lf 999920078052524192) (lf 3473689)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 62129453998121) (lf 3424627)) (node (lf 132503030849705) (lf 102762974726248130400632852) (lf 1974385) (lf 13422960712))) (node (node (node (lf 7379454313395251101828) (lf 13422362688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1116994424628740264) (lf 12839492372788972978204) (lf 139104127525053)) (node (lf 118209782161559) (lf 46734412161093) (lf 128108474425541) (lf 3473719)) (node (lf 99517413531813) (lf 14027432133) (lf 136904835899561) (lf 3441023)) (node (lf 11363716799950966136852) (lf 103367511432038939215151174) (lf 1085498367650955440) (lf 98966247473176))) (node (node (node (lf 1302663) (lf 136352864600136) (lf 1302663) (lf 1302663)) (lf 1423205656265465884) (lf 1826911) (lf 140204511576254)) (node (lf 101715094462601) (lf 1630279) (lf 13208400242012188368966) (lf 3490133)) (node (lf 1384489) (lf 14966972615) (lf 68727060930661) (lf 15436128358)) (node (lf 1499191) (lf 66526426882133) (lf 8121131093) (lf 12483625000))) (node (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 1432179870104207390) (lf 140202699612375) (lf 3482023)) (node (lf 4093878293) (lf 1646665) (lf 57731273498697) (lf 3539301)) (node (lf 11879686309) (lf 6107619411) (lf 8523751535) (lf 14630838362)) (node (lf 1515577) (lf 136903762043081) (lf 7986798647) (lf 116560312827956)))) (node (node (node (node (lf 1220741) (lf 139650191573046) (lf 1220741) (lf 1220741)) (lf 66524279021593) (lf 121510733373595) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 138555109113976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362575905) (lf 120960776274080) (lf 3408169)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 128108608659657) (lf 3252619)) (node (lf 1080961229026295952) (lf 117112149942421) (lf 111225344864161882050265136) (lf 15301640209))) (node (node (node (lf 1679505) (lf 15301640256) (lf 1679505) (lf 1679505)) (lf 105016045559963) (lf 14832853149) (lf 1139548160517701820)) (node (lf 7895918115861830975622) (lf 117111747289283) (lf 130307766132901) (lf 3277119)) (node (lf 810742502202318980) (lf 15906480325) (lf 132506789159081) (lf 1187973)) (node (lf 101716973740197) (lf 103367511432038389123694614) (lf 1007735) (lf 109961363914776))) (node (node (node (lf 1695903) (lf 119860995244116) (lf 1695903) (lf 1695903)) (lf 139100906021037) (lf 69825364418639) (lf 8523849841)) (node (lf 6789122479188201341064) (lf 127007083520195) (lf 128108608413863) (lf 3424599)) (node (lf 10920940896786848227336) (lf 1712209) (lf 132507057823917) (lf 17046741118)) (node (lf 11437512784544570728470) (lf 66526426882073) (lf 8389566517) (lf 117659019165736))) (node (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 140200551866543) (lf 140202699579551) (lf 3211529)) (node (lf 12684861595) (lf 99135754527527676485877828) (lf 62129454243881) (lf 3457383)) (node (lf 15906218149) (lf 14295916691) (lf 140203907735783) (lf 16644104312)) (node (lf 66524279136309) (lf 16711885013) (lf 136904835801273) (lf 126455917625396)))) (node (node (node (node (lf 1237127) (lf 14362820694) (lf 1237127) (lf 1237127)) (lf 101717107875993) (lf 9224371956933029675162) (lf 1144052860663316666)) (node (lf 47832447000599) (lf 15235326147) (lf 126459139875010) (lf 3391797)) (node (lf 14966841503) (lf 120410416439491) (lf 132506789404841) (lf 3473785)) (node (lf 12148170899) (lf 990910679573217476) (lf 132507192074417) (lf 16107315312))) (node (node (node (lf 1417373) (lf 16912449600) (lf 1417373) (lf 1417373)) (lf 1126004373065261234) (lf 14832804045) (lf 8523735103)) (node (lf 1253401) (lf 125907840344261) (lf 1062977070778040484) (lf 3408201)) (node (lf 100617059377319) (lf 7449731143) (lf 9150634525732254580904) (lf 12214902838)) (node (lf 103916265447573) (lf 122609976533143) (lf 2056403) (lf 125354526933016))) (node (node (node (lf 663569) (lf 136353669906516) (lf 663569) (lf 663569)) (lf 851282596235411612) (lf 17114587355) (lf 8523751489)) (node (lf 7969822190145161560200) (lf 127007486173379) (lf 1071984270166999238) (lf 3391835)) (node (lf 128105521160357) (lf 16174948559) (lf 139104127590573) (lf 11275395112)) (node (lf 105015777091735) (lf 66526426767385) (lf 8523817079) (lf 131952670539816))) (node (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 860289795624386718) (lf 14967087265) (lf 3162383)) (node (lf 14832378013) (lf 128106595147973) (lf 66528037642341) (lf 3391851)) (node (lf 12819243183) (lf 14698569923) (lf 140203907735727) (lf 11275477032)) (node (lf 31339772715033) (lf 136903762026649) (lf 136904768684216) (lf 139650057355316)))) (node (node (node (node (lf 1188972293469110281) (lf 16107651184) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 136901614280873) (lf 1810525) (lf 114852565098911132447113276)) (node (lf 100615582834835) (lf 14161633475) (lf 1603340847951945796) (lf 3522869)) (node (lf 10805829789) (lf 6241755205) (lf 136905372803301) (lf 3416479)) (node (lf 837769598330101906) (lf 990909030104334484) (lf 1085498367919587536) (lf 16912621692))) (node (node (node (lf 148439304486928) (lf 119860189937736) (lf 148439304486928) (lf 148439304486928)) (lf 1126004372998078618) (lf 16980353181) (lf 140204578693311)) (node (lf 84628054252200188107194376) (lf 8412634141899923931268) (lf 1892455) (lf 3375445)) (node (lf 819750800968704134) (lf 16040730831) (lf 8389533805) (lf 14228168788)) (node (lf 846777897163571348) (lf 999917878962077846) (lf 1728691) (lf 138548666662936))) (node (node (node (lf 1712273) (lf 125358687682646) (lf 1712273) (lf 1712273)) (lf 1135011022027194524) (lf 14967038111) (lf 8121098305)) (node (lf 120409073901723) (lf 8486430125394151096454) (lf 1071983720075411622) (lf 3391845)) (node (lf 8560081976655523119240) (lf 8855378520966094717072) (lf 1135039063399170220) (lf 1105984)) (node (lf 855785096552530070) (lf 119311441764505) (lf 8523800679) (lf 100067638165556))) (node (node (node (lf 117110136283283) (lf 139653278580836) (lf 117110136283283) (lf 117110136283283)) (lf 1144019320927797406) (lf 14832836817) (lf 3326223)) (node (lf 8117414157133615939732) (lf 119311039013061) (lf 66527500738601) (lf 3441009)) (node (lf 16040583343) (lf 46734814781461) (lf 1144046262788341934) (lf 1523729)) (node (lf 35737953542169) (lf 136903761928345) (lf 8523849851) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac39787790122081c1c981a30d2e199438986df0bda175c3d18a058c1618a236fc53d0f2e138450241bb94221e6c2e28241016e01cc1e1802b0e5e06ec3bc8091040e068c34d86670dc6127427e83ed0f0d06ee2e281bb036e28d424e86df0cca1c4c50c85c50f0a083451185ec946b017402c84e109fe05943bb4a2b8b8a279c1548910942328441f1878a942302dc24c805f00ba00ac3978a2b146a14ec29e87970b52284428983930c4a024404581b30012019c51bc4970b8128d603983ef145328a42e887889467283c3bc4a318b0a169a517c2cb145b15ac2604a2b80e61e7c2e5854114530f0c1fc83ef0f0e1e241b182a91222128a513c6130c89289610a81930379288e2eb85d90bb61e8c3c9878b0c16288632f87970ade287e22e8642943b150430f4a1b8c1a11c250cc9cb0f3d275602f805d0a7614f44ea4a178cba1e5a50ac5e10bca1e8c3c98a138a2623ca508c05f00ba011402186290b52169430585130b09283e1268780941b06543c04a0b84da1e02504c60d0c51281e1f383dd0f0e0aa43c44a0580be017429d85a894070eac17480ba8ce719cc01f4a01812e07324ffc2010f0924ee03b893a93fb1bbc04b86670d4e07324fdc5d90bd927e633686e913ef15ac26149f58caa1e8a479c05f00ba23ca4f9c56f0b4922de45b85ec8ce319c401449f180be017427084f713a927be223848a93db01dc0d449eb86c601dc1c349e98a3a083c3bb49e789fa2796154849a93c7244424d49e18e26277e33286df0939277616583a693b7150424e49d98cda275e38185b293a3274438c49d58b521e5a4e9c4f70f2d27464898386939f19343d149cd80ee069a4e5c65b0f0927261848786938f0aa424d890f070527161e083bb07c20b7a4e1c5ab1382240c24e49c18b5601dc10181a884b70a4c19082c284b3096c01b8258937f0dac20b49bd8c5a18ac221894492c70d6c4b149bb8276058a4dcc32b064e12d24dbc331007a10fc2b049b5865a0af24d9c2d909ae136c2b9813e93630f8c42f49af89ea13bc274887906ba21024d6c32d058526664cc89ad0f9613ec42049ad8a0e13e43e949ab8ae6169a4d4c05b00be1e2c1f1848c934f15bc3c949a5802e006c1e08764934700b4017805f0ac216a24ccc99910f12686270801100261cf427a8501133f1d1c3a2899d892212e24cdc203003a02fa4ccc8450a021f5a4cbc679108614043ea467989ce13a43e54435886a19e24cac5770c91264e305864693230fec246498f87be24b24c6c1870b4d262e0bc859e8d731c0435c4989920e1c4a4c3c6690e3126160b6803c93071b1c25186690dc9260611085f492ff08842f9497d8dba15a433687230c7125ee39286dc92f322f41d349778e4a1b2a4bac18302a11abe47586dc84cf00fc133867d0df61aba4b9c34f091525c60958523096d228e12a8253114525be16584c092db0d841e048a38aa200f233fc8a30b81198e01f86630cfd25ae37487250d69252e1b8894a92d30a4416f4967842a17da349c0e1047d15362a6803c8cd719ac34949659222239a4b1c54d0b5125162a8894492c30b2c262495f827613624aec9470d1d256e23689598af2190a4abc2d509ad246632289190c8d25560bd805292a7144c2f84951858e13024a7c5d511c51ab610a85f4848f1ab4123494d8e3e1a5a4a5c4530775252635b89478e3e1b7a4a2c5530079250e459868c8d131b6c34449418a5617c21c5c53112090e161c285ad071524fe46484c2927b0aec01e493b86c60e2249cc193042a077a348c6670d2124de2d986950e4a1c0a49ac557007924ce2b786448e3b1c7c38e493187c617c246bc8d70e450be61f1845d091a0eec1df8373067617c417c82de925f0f74496c369077924ae1f385f0925322cc34a49278c1a105a492c6df0986248e33286ea92430f841ae848c923f0da41ec891d88ba0eea48dc36b0852105a34fc66b0d3d2466237857700a5245e2a585a8922b064c10881e0922719a436349118712243e37187010d8924360d4890b8d8e242636d869c920f1c7c3604905843e17da481c8c50d352406305862a91ff1c9439148fd88ce0f0247dc50d0be11aee33486ba91f30fcc2f848f7874e23d631c86cf8d9e1c5439342cd8bca0d9c22482cd074d0f6e1b483db077923ce2b785a691e3064c10a81e091df17242f648ed8d2a23ae39286e891d30cb401e48e78ba20aa425048e587fa17d2471c60906ca16ca46ac32311a923861b483dd0775237e25c84b7065e153c01e48dd897212dc19782bc91b70d2446d46f58e4a1bd246dc17f00a516be0f484e30b5e060c26188d982961ba446bc7250d192356192862891a716fc118841691a309c41378052919f15d432148cd8392130c465c6a711931c0437748c781c2105a462c6670dc5230e04b81ca91830ea41c388bd917a1b2a45fc6650d820e1a45ec66d0d7d22ee1bc8377001519e6219803c8ce719e4330c0290cc219ca45cc565098522de38986650d2e22ba45ac1c90e2222ce39286a0916319b437484c2915f17240d248ad85aa0ee2455c5e5098122a633c803e914f1c0c452c7250e21228e1b983750015228605383bc913f04ec26d489d80fe0e7244dc2010ff5226644b87fb04021f7a44bc1ef03ea1f8a44ac89510f6220c2718888912b225443b84eb10f1225627284f71101) (ReplayFast.packedGroup 6 0x19e3c4878b06c6111c20f805f00b6016402280410ea600bc015872f0b6e1024222847108e6299c4c3862b00ce1414049806b016a2964005829b052a0c1c3c383c514be2604109879b01ae176c03988c094bf1e241e2836300b601643bc8a6101ae079c10b821b0eee1e6c28485db11de0ea4507c9770e2114162db862b00ce1e2402d80590a0a0f1c1e4879b0eea03444c08a6080cf16fc3c4802b0e5e171c2ea85d10f361de43c885f1130212bc0e18067011514163c485bf141e079c02f805b00b21d4c39785050eea0344039806714c228e40058981043a29a4360829b052a1e6c3bb8665060e1c4c3c38a558a1217b2282c7890b7e283c2db862b14be28e403980770ef2070c5328a6903ce16dc315844704c2190452a86cb0da619b433487110d521414461877c8a0b079c016872f0d5a08443cd8777026217b4282854b0f2d297e3c485bf141e16dc52f8a6584721e0252fc6bf0cda1b2c223864114aa17a4505877c94ab16ec3c4836300be0164017872f07520e9c04b82c70efa075426f879305961e1c183830d095a0a541614a0f86c6111c02f805d00b601642fa80d50f361e143ba85c70bb60f1c10689f114721afc360866d0cca1b2c3898a650bda1904270865f0b4e1e5a4f8c07300ee06fc3bc4987881200bc0158473088a010402284710b7e16ec2db87890f160d8c223841f0c4e29544c387750792296450785f514ca1e6c3c286cb0b8e176c106866d0d7e1c441c185ed054a13844f884b50f21283e1e48a5f0d9619b435f8a0f0ef229ae2ea89ea94bf0f24322824106c6010c3a98a5f0ef21e1453483a9012e1df435681e504221e6c0a0856f0cbe1e5a534c5db0bd21e6c10a877c94bf0f242ea80771472242c52f4a67808200ac03780e494cb17d40ef879b0efa176c531c0970751297e0f381a694b301043a9806b015d261e2dd87890f160d8c02f805b00b201043a9802d0e5e29643bc8a6101a2035c049806b016a079c005821704360a6c14a812f0f360c1c25d85db078e1e1c3c883a909fa1b4c4c388ee94b31e2c02d805900821d4c4c0879b0b8e176c1e38a5901a2035c0358213016929661b1805b00b201cc52c4a558f121e2c1b1844700be017402d80590c8216943cb8a5f0eea29543cd85c70bb60f1c531807314c2296651c81b70d7e0354336809314b1298e02d805900821d4c06880d703ae298a52ac05b00b201043a985f514aa086c53080d114c701ac05a4a6180561cbc033808e94bf00b401583c914ae1e6c52a877904ae175403b826d14721df435f8a5d8bd2025c52dc66d14b31b2c1d44a578cbe1e12524ca49034d29560218041049a1ab413b49d58726275424e86dd0cda1ba452786df0932017c02e8059005e1cbc50a88f30b4e268c3c985630c16130416382cb0f0e0fcc1ff83090f121dd4161829500ee0a5c3bc8a0d0b81294e1e1805f00b60fe42458787083e29461548382949f1e8c30285e107f20fbc3c3878906c6291651e88e6945317841d486390126025c13089390ef90e4e1c98a290f4617841d184990786017c02d8045008200bc01683f907de1e1c3c483630552239c36e86e30cda199c37486c5145e0e0c2ae841f0c52286c245439394521e8c3cf8541093a1b7433686e90726193c3cb4a2994520fe43c34a2994521e7c2a0849d0dc6199c36283c300be016c1f7878906c60aa41c1841f08461e34520c45709150e4e29583930f0d28a6514849d0a7a1e5c295878711ce2902514c3c30dba19b45278a150a56144c3c3879314520d841b183670f1229143c64a4f8dc6199c362860b09320f0c017802d0aba18a420f83f907de1e1c3c482a9149b0d8c1c146df87f21b7a525c05d00b208644dd4a4992ee1a52523c37901c51b7e1e186df0f0d291630883f70eea1e1c048849907860104017802d00561cbc522856108620e7c31682bf05260a5c004841b0b8208c40714a4580be01742d485a50a5a144c2b187770f26007416584c10dd219b435a86dd05e212741528541073e10c43cf4a4387861b7e36f8a4187de1e2251fc49d147b276436e4a298596285436586e9074e0e4c26084470c16158c3214a1184320782048c3c300e602443ba83f10f12174450883eb07fe1e2c3c386df86c60aa41c486c50cce1b8c25186df11cd2846048877507e21e242e8807307861e6c1f283fb0f161e1c1b184fd05522592048c0731422024450c8a290f3528ee10f85f294730d8c1c34393805e00b424c856100be01744d185a5142a144c2b181bb92de1e4a048c0b703760e4c305802b0e5e024431648a78b66229c4fd4393942206ec05b8392945f13842898a2f0f25272602f805909c214044e4439387261e34515c60d085a18b21c9c05f00b60114020840314560e4c1ec8471091528ae20187a300e628a43cd85d70b8a12641e1805f00b601640228041005e00ac397878901160d940048a2b05861e1c1f0878b08e2112c245841f070e1afc362866d0cce1b2c37183a7093a0b1c270830894530f8c1f78a290f1502461c980910116065c031823d0f0128d618c841c9447183c3c04a11837614ec2a0879f0a7a1e5c48080b700be0174022804300561cbc4ea85a50c5618c42c285b70726145428984cd011610042398061078106ee0dd85410f3e283c0dd85410f3e14ec508879b0b8a090405b80730786)) (q (ReplayFast.packedGroup 6 0x245e04b85e900ee28e40e588b30d7d06ee3c68067005600bc20f8a97122e112c3d18a9f088a182c0dd86428cdb1024275879683771e242ed83670786016c02c866d07f61e1c5488aa303ce1e1432f87970ade06ec3c986eb0dde0b2c38f87010d821b4451c89a707552a8e3c38a910bb617b438b87010dde06ec54d467b8cf600fa336c7890bb60f0c3ba8a990f0a19b42844aa18e3e1c144714a9f887228620ddc5630ade06ea54ec2cb0755245e48b8702953308343c249a780e6024c067491780be0174015802f122e2a642708a9d0f3e111432c83ed0f2e1e1c2d384f1134d2a762048a9b94ae1e5a48bc78d06ce0f0c0338a190c16190c3c2820d0cbe1dd43cb83fb122e1e1a54cc78d14320f0c2ed8a970bda1c4c38f87050872238c3c44a978b86171c3cf84390f112a562f282cb15270e9c36887010dde130248bc56300be01742b787930bca0b2c1d386d10e021bbc26084e109ce245a204c05f00ba13842044a9189c213c4281879311e61e5a547c6db0d52072a51ac00901c228d234bc53d09391996332869703492a360cc826d0c2608da545c05b00b208841fb8a7c94eb065411f406794ea1e7c03389cb93961e6a544c199047d29ee1f785f480cf29d43cf806707de17c453d878b151217943c98513142f285c3c24a8980ce17c453d878b08521e34301836709c21e1432e87970a2614ac28f87930f0e1e4416585cb098a2a1e54186ea950b1b34541c66515031c142d94a7f94aa131a53ec08501ad29ee22e8a750f3e29e63d18a778ca21e1253ac43900cd29ce2b284c094e309843224a6980e629a2537c2610ac61912536c195046d29a6152839c92f723042e046a18ba61272333c6ef0cce1a9c0e4421392f61a82033c06708ba084a532c3eb1301298e02f805d0b4d298602f805d14a3144c2d349e9870623ac35f42138f46019c3c48447083e11cc229878d06ca181c381879b0bea17c4528879304261de44f487930f2217542ef84e114c21e5c2958a450f0d29863c985d50bbe13842b489238b66130c491870493d3147c4f448b191621afa46bc7270d4b1c5435242138bbe079c30386ad1302087c3be87750f0a1ddc1328a610f22149428f87870f2e00742b4821311ae18e2530c4e106ca174432b87970a561e1c15483d3003a0e0c360866514bf1a3c0a64a558e4e1bb638a86ec94a317c428989e993d21e5a4fac5d1034a240c47349e98cae1e121c0c1a9070212824e8c9d90d7d245e48b87909383171c1ea807713a217b2381c9c10f4519b6388866d0e06238a0fac1f50f09270632a8784930f19343cd4979805a1cbc09748c18012125a45ec6cd0e3e1c1236fc2150ef10e4e27083928cd31384262440b8bca0d8c16582a9074e22f41c1421189c213a42f987770446087c36f877500ee1de2107c7530e5e125400540678816019c3c4878b06c6111c20f805f00b60164239820f04221e6c3c285c70bb60f1c33485090e221c4c33686650d961b041d38a3907060b1c03982a501a20c1c3ba8787043a01dc16582a90efa1de43c98791032612442e0440b808a0104017802b0816111430584708a13195432d87a30a121e7a334c05b00b2079c10680d50ee914262ed805f00ba17b4270865f0f2e10262d385a90ade152c3c984e50f2108462fa820f0f161e24223841f00b60164015872f03ce08443bc84090eea034410d8073011e1df400485e90be21e242ea878b00be01640228753005e1cbc28282c303521a7433486c714720f143c3851905ca0c1a282c3630a4a14343c38793078a0b2c264c9791471102610887790baa079c1b183c900ee28e435f86c10d8a1b1c33686650cce19a4365868f0dc61a7410e877d04321e143bb85f1081227041d3440989c210243c985190a261e1c3cb801d12e9102627082c700be016416587870a4a0c1c3c882a5094108762f48a628423079c1b186ad14d2088410f877d0eea1ddc3c2809707920ea436586d10cda199c34686bf0dde17c41088787003a084c3c885d114a1084e270851f12ea1e5a108c4e100be016429285190f221e4c2e88383098a0a941638306841f024c3c4878b06c6111c20f805f00ba016c02c820f0ef21754108879b0bb60f1c1d484090d9601cc03b866d0eea1afc38880d70706079c15288ef09c20c3c3c3850309e21e5c3c985a70f0a15bc4fa42118f12107c223820f0ef2175404980670f160d8c0208753005e00ac1088775016602bc1e48077033628e435f866d0d960ea42f085e50f461e4c22b84450c1617c42e085f50992075c322421180b60164015872f0422027c10d808f01ad084604987890f160d8c02f805b00b201043a9802f0e5e1df405a85e90012018406b81e7039a1aa433486d307520ebc1e282c70f0e0c3429282c3060d083e02d805900821d4c282820f0f361ab4059822101ad083e049878b06c6017c02d805900821d4c2e385db078e0ea4365866d0d7e1c441c182a5041e02cc06b81e7043a1422107c2a50f160f1c2ed85c70426065c004809f0eea0844460878705521e440e0812b0eee083c52a48c18f16176c02f8059008a1d4c187830709c20b944f485ec8423017c02c81e7042214262f6877709c2142418787868427016c02c80410ea602bc05a821301ad1416049878b00821d4c0398061016a1ab43cd83c708130d8c2e385db1181) (ReplayFast.packedGroup 6 0x182c55d8aad07860fac316841f0dc52b063058abf88da233a371c8150dc6204c273881c8dc71b8c15488128dc7126c37187010d8a0e0c1c2836500ee1ed2554c76b0ec21d9c3b1875b09ce2aa255ec1870aee169a55dcab3155a240430585f10b22287a55cc369137a2ad6007801307392ace1f38940955b2ad43138ab30c161e0455685750aee15bc1208ab9006605b455d80070ed619e43b4851f156e17c41c889b48cf319e44974abb80a611bc32382f98212044c17c492f802e006c3af8761125e1d5a55ccab501fa068412b4ab78a3e12f255acaad140a16444984ab38a5a24c2558c371082d2abe0b48256955b182c50f492f83fa27d44978762955717542e988509553179c4714a0786d20f741cd48e38552238c24d88c50e111e063c0860b074626a43168241140a14ec2548791049a1e143bc85d3155216442f985f103ce0f741f58a070f121dd425180770dce1a7c0d34aa989521e442e9805f00ba182c32285a704da13843be81e915492a9e02988d108de191a4c3c98709352a964c386a0953f1dbc0294a9382260f024e2c9c507812a0600489c0853f105c20c829f0631294e077841a94531dac3a3800a92bb25740a649879206069248bc2cb09ce1aba45ec29306311abe26086af0935228e00780f912891bee2d988bd074d1a0e3a288a30fd919f61f785f08363003c009839e8137290c3cf820f0f3606c4033879301361e8c30886590c8615bc3cb409b94861e7c1078986807f00fc04d867d0df61a0a38dc569098519de38d8677007d243e1c1890f094122ee13681e48ea71794549420f9486083a392c0cf0ee9083e0d88429041d1bbe271849a8dd313b4370c2cb0d831794539420f8f3e26a410787930bca019c02f805b083e1e241b185cd091a0f0c1fe83f90eea1e1c16586e10f221ba43cb84ed14e60d8c3c985e500861d4c37586ef0e3e1c0436086d1070e0eac03b8093012e1de43be88f1042a17cc29381408dd31e4c2f2836305961b843c8805f00ba147c2d385630be61ba438f86cd0dd60eac260809709ea1df410c87768dd318042e68a808dc3173402f805d0552139c1c186bf0d821b14392871f0e021ba435b86e309820bc452c8563003a1e5c3bb852d0b4d1b0e0cc81e48cff1c54361420f841e19fa2afc7150dc212721c9c1990b81083e017804500ce06c41c985bb0b6a083c51a8780872726a4521879f0abe14343c885cb0725157e521879f0362019c016802f0be62a7c2af8a290c22190c45d85cb0b9a1e443c48391096922ee0d886111352019c016872f0ea600bc1f7878906c60fe448b8791096a12dc15e88bb052204bc0a984da922f0fe43c38917121e294a551c7150dc128a6017802d1486157c3cb879f008601142c184d713520e8c0d88753008a10a41fc87890f0e0b742e68291096a28a43c84a9f8f3e017c02e85a70ade29e245dc1af1176170250cc299063126a650c879b00ce26a254bc4e909411aae35986aa943306c42168a18951f079c0674a6780da038a531c72f0ea6002a52cc54713c9290e21681b0944715bc2824a0d91921b424ebc6091149271616f8009053a27060cf85c0914b275c45285ec934f093413b46cb8ac629842b58792836306c433fc0670c43017c02d848c8a0b182c32144a98a96017c02e851f0b5106ee1b483b883631e34033805f00ba010c020802b0ea60114017841f078606ec3c589a907b20f841f2879b0f1211143c38775152e0d9454c85050f2219fc31086cb1522191c54d856f0a9616a448087930bb227ec4e087130ef21c7c12686c104ee0e0c1c38a0d054a01cc0d885bb092612a44e281d70381242600e81508e471244095851109711c163638909034d1b2e1b28043008a1e8c2c185d71532017c02e854b0b5218ac27089c11465188602f805d0086011430586210b06161428585a88cff288c3cd87870d96019c321867e8d9713842818a630f2d19fe3ba83650f362a5c54c80670d9617b4389871f0e0a1e8c30380670d962a5c2d941b18e5e1d4c31584bb036219fa365c5d70c861e8a282c3c309fa0aa41c186c10d8a1c7c38087130dc627ec2f687930bae1e8c30589170c8506ee1e1878d00ce00ac017841f06ce06ec3cd83ef07fa0fe43c484450eea1e1c28287910ba20aa41c186bf0d8a1c9438086cb0dd21c8c37189a70f46181c225840b0f26282c5308797145313e45274a0b878617442b18a290ef201dc52149a78ba2182c3218563122e1e4c2f282cb0422130248bc56f0f2e13e434b450583761e6c017802b07de11141fe87750f120f0c3c680670086010402285050b5617543bc8785122e1e8c30586430c8e282c4d38276922f0d9c22589f10efa08542f9851f0cae1e5a282c1bb0f3600bc01583ef088a0fe43c383fd0eea1e243c683670786107c48b87a30c0e17842258a670ef21e14282877d13e3025c0f9821d04ca189654786d28a0b1e8c2f087750746010c020841f042a064c2f9850500e627c40e08625049a12a42e0827d14b224e2533c5e100ee28e428286bf0d821c9438f86cb0e461a1410e83a70efa0b1c16587930922292c26b87770f0a158c4cd828b0c71245e017802b03761e6c1f784450c16019c32382610c860ff43ba87890786010c022841f0f0a1e04136877d03e6245c3bc89a7832a0934315854b0b0212442e08a670479))) (q (q (ReplayFast.packedGroup 6 0x267259dc50111cd2ce6417850d10612cde1ee85f094d3251c4a684a114d206a259ac0a707752cce1ef8396966312e425a816f025d2cbe2a5859e965b029c0ef4b2b8922143426b4b298bea086c3d64b2787ee2c9610d85f4964714642f8478d8f1a001c00286b08d03086c2f9467b8d0219ea590c8d505460cbc1968628963f2c7c10582010f852c7e3e482050fc52c7658e81f9040a1f7a58ec7c303de1f1258dc60710312c66236846f000d2c5e19e834706192c56587829d07792c4e2a08804962304440724b0f8036005c1de40b3822a02ca586c34705c927de2ef89f6960f2c1c585c54110fd2c2608880e2960f126c43f409181221e42582c49b0e152c0e29f854110f10ec600883b09603221c40785e709892bfe008800f03812bf62ff882495f704540574af9856a0c1a57bc11501692bd624a84d6804f01640134af395e61f140f987a495e708240f887a895e31d2c3cd803c95df00040cf4aa58f6a025c4014a59873a03ec1cb4a358152077a3b6c1970ed9271e01c80e29367004400781c48ee7006c00c84de8ee31e9c10d87de8edf201410d87b68edb01fc3b4c1c1037e05b409847678a3217da3b2c1fd03491d8e29285f68ec313a4552475f8ba2271a3aec49513651d6e2e68a588eb3185451a440b878a102a005c74900151d5e3a0875e8eab1cfc3ae47518e761d6a3a6c7370eb11d0e3a687568e571d2c3aa471f8e9e1d4238ac73d0e3d1c3e39a87148e1b1cc4387470b8e8a1c32383c7330e151b6e39c87068d631d0c36d40538e5e014a02ac72d0d6100560068014804f00340134023801a008a012c00d0049007e02a801e80a71cac0294007800e014a002c00500a5002e3b6800a8ebf1d94005475d8ec6002a3adc75f00151d663ad800a8eaf1dc400547558ede002a3a8c77300151c7e3b0800a8e2b1d64005470f8eaa002a386c76900151c2e3ab800a8e0f1d7400546db8ece002a358c75100150126024800a808f011c005401b8036002a00cc0190015005600a800a8097012c0054017802e002a014c6b100511a0638786808daf1c5438346b38e3e1b5a345c6b30d151b4e36d86d28b671c342d947098e1616ca383c7070b6519d638485b2805319d40144a0b86c6282a576c5e7039128be2f08a2e93e317a44f849f58a0227d2552c5d31549243e2e8890e938f139c4e349b3800e26ca4bdc06d12f529662768a58946b0de451a440b8ba2102a4d2c5e913491a0e2a5868293cf17444f349a380ba268a575c60f0c591a8627486a086a7182c467405780ae0d4a469c5b911a525a600d8968936b004c4da4a4b8a36292a4d6c01313590b9600d82e485bb006c16e42e180360b82171c01b05c50b7e00d82de8583004c1604027802a009a1afc05f06bd02260078088811b003c046408b801e022a047c00f011d062e02e818a831f01740c7419180ba0642092c05b0249008e00a8022804b005401248db8036236a056c017015902be00b80ae8167005c05940b1802e02c209fc019027d02d600b80b4857b004c15e418d80ba06320a1c0190285051600c8144828300640a042c380260b0a15fc013057d0b1600982c4826b004409a4131802204c2099c011026504be008812e917b0c8445e46c78f021b1a12dc01304b52ba629385f695cf06645614ae58b420cfc2d44ae380420c3238dc4e30e351c062b78a268df31c0437c46998e2a1a6237bc71f0ded2b8622b864695bf16fc11c4add8b420cac2d34adb87d617d256cc56710a92b5e2b18a2695ab15ac42d45f987fe17e2500ca010f612b4e04b87b095a3179c2614acf8b6e0eea4fcc9f90db9277e4ef86ea959b185411f4acb8a4e17ca564c64f10b12b1e29883e70bf1156e1b3884e8a9b153c2a645598ab200ec2ad497b80de25ea38dc5df0e352b0e09d81dc95832b042f185e910d12b0640085e1101d2aee3fc85e9102d2ae62ed85dd10012ab644385e110c12aa601c80370ab92a9e1b584310c5a26fc50cc41302e203bc46a803c938b16b42d580970c4a269213dc113022e238213cc27b009a09e24d2c097079a0eaa221c443088200f24aac43d087e00f24a7c0390076095a46ec1c1037a03e404547818c22185441246c790ea184c40c467991ba0ec600984b885f3182c3c08ab3076219e436382f9002e006402380490e561d644788949134e24044de853b0a961d8c3b485d115512526305892f88ba191a48cc52d14750be656087810c16246430582f90aee287a471c5d111c50be63c08ac107620be402948d192920bc23b5c5e70cce1302363cac10f02182c1d1846706e2191c28289a50aee014c0878113082e10741e08433143119e61d88ac115661e0430583a3034219e423383710c8e14144d288d10aee014c13a8113138919e61d886790d8e1da4371c51f12611b1e56087810c1624641d8867915822acc3c088d1155a24042a5881a87632b043c0860b0ade288c4a985130c8a11bc1d884dd0d8700644aa467995822acc3c0860b0cf20f742f88ab9157613842968241158a24bc55346798ba62b0455987810c161b0c29d86291202107c1208aad158a2a9c3b587610ece1d8c33c82a906ca14b42f985f104320f0c3ad83830bce1b1c4a786db0e151b0e5608ab30f02182c3718ac5154e2b0c00b801904da1b0a562c57704de1912561c5d315522a9a371c5d31566) (ReplayFast.packedGroup 6 0x1dc31382030e662b2c3a282a913c5189e03b85d509c2000c0008bd1034e0aa434d87451192143428f8a290dc2002a0cfc5b90c5a2fec0e3873b03e609042df81b10e7e000c00081a11492067c22388d3180a1ac4225874e8b1b16e40e9862d048218a429d85bf03621cfc3a080030002079c0d6870f0baa2fcc39b858d088e301c35886270e8a292439883fd044617c438384e10ec206943a3869b164623145ad873c949317541b183c900ee292410e4c078b1a16e40e9862d000206b45f9819f046216fc00180350836115418c4bf7879227c22c6c0010b72074c31681ad17e6067c001858d11a61ac25f9c1ad006600c40cc82568b1b079c00080030b72074c31681ad0e1e09042df81b10e7e1d0431387450b1a1c1c314853b0ec21d1c0cf82250e7630141fe874f12a61dae32b800a8b1b0d8c00180010432088c39b819f0e1a1cec60283c90e9e112c4f841d38e82000c0008439085a1cfc358858d0c4e1d140e9871507f217c4591852b1452002c5f980010ed60f24398821b04421cec0cf8c050cae1d3a5f9c013001a000c23a8b0d060d1dae2e88363180e2fdc2f2876b0e9e181c38d476b8e6e079c2dc8647180a09845778bf304421cc20e9c4390e7e1d040008003085a1ac42c686270e8a17440f38363083e16e41e282a907061afc45989770ed617c41fe84730e1a074c225874f0c8e09840e88737136717a446141d38b72000c00081d3043a17843a6874f03a2191a3b5c58d09c2107c3a084390e7e0d8c1e28001000610b4358862718121d12313c1e70e7e0d8c2dc85bd0026000c000801109721494286851f09c21cf4514800b078a0b2c2b28753088e112c3a7864704c207443b587368b1b1d0421c873f06c60004001842d0d62107c2de8035002217cc2fa83c307fa0fe4239870d0e7a16343a28b770a1a189c51489b30bca1c3c30485d513a227aa2c6c5f5078617cc2c68c078896301c3a7458d86c6174415483830d8a1ae434888c50d7e25dc27080030002102c10e87470e9a146c28981930e0e002c387801d1686080c24f858d02a1302e001800109c2143428987451786002a0e9c3c30006000410e89dd074e1d343a382c703a53026154890e83a716f40e985ef09b5301e39c8c058b72191c39d850502fe09842b185bd0066004c0018035000200440ca819904e208b4387873700a618ac0f485790aea28a42ae84b90a4a138439e82cb0ed5300e027858097d32fa44ee4c0197ee1d325ffc5310bed2ff600180010a5a14ac38389f50e792fee39a8bf9832a1ce25fbc1990e710d0e1a1841a97eb16fc1ee8ab497e71cbc00180010bd2025c0e586a90da608745a483670eaa294c3584bf1824a11ec084864693bb17944ee4b8b87b22e2a5f7c22117db02140df4beb807200dc2b04be9941a13125f3c5e5059613d400e84c512d725ac1794287812e179416584f5003a269436886d50d221a2c355814f017a0a1c0e74be58a560c3a5f1c2cb079a00744d286b505e52f861298255007923a6315862904a6095447449858c5618a425b80fd13092f7e37584c497bb1afc36488b30d16072c14180b897b3093c1288bd897b71aac2d94bd9888600f4197862897af294c218862d0c52093c128832f00792f561b183c917012f4e12281a497a30d8c1e480770e0a0e225e7c35d06192f3614882e497970d742474bc98dd6130a5e3c0f104792f1609584b68abf172c2af4bc38ba62f0651e8696973710e4314862d02e22e6c01e832b177f1214247810b02492e6e07a80f917352ef62e882a906ca2eee51e849a977317942624bb7842a07725dac10d01592ece09d821902c12ec612281ff0d32172c0d2493d87360e7407e893c975f001c00b4bad801e004c1d04bab877a0d1c4b44ba987ae0f344324ba78b36123a5d2c9d917471a540d44ba186ca101a5cfc68b0da92e764e88388939b07fc4e64b9b88720e842478489067a0c9c2f8830106bd2e66503839d086e2e5e17b8291057d2e561b5842907351a1e3438b42972713ec34b4b8f92160e225a7c3f9169d26a602d805f1352122a49ac555126918865c786209723003c009873f08720e825c7c05b00be019c2474b8d88722e2e1b4839a971310b42298488970f00a435e4b858a7a126a5c1c62d0b6e0e6a210c42107052e0603b838896ff144c2fb4b7d85260c8415f4b7b8d6a0bba5bcc3df07352dde25b84bb0a4a0af25bac07306c20e7235ac9770d692dce1b183a68ecf0ffc3b348ad87ce22b25b8c4130222106a5b7c779000a001c3874b6d86e20fac59a471b950e1c6a05fc075017d2dae20f8b69848218b25b3c60d0c5a18ac2ab843496cb1a6c4628b3a96c70ffc5a74b6186c621a25afc3eb16490fa61f482d507792d7616d8b4496b70aa424f4b5987ce2c8a5abc2570c592d562b4883096a7159c43c4b5185520e125a7c5250be12d361f5873096970ffc5914b4986c60ea25a3c079034d2d16003800500312d0e00e82f49683124428584b6954f025c3df4a198c1a18b43148a19082d294e30684310c5a18a40b8836b03622a9c5298555007a03bc07c841b073e2c261a188bc94a71834218862d0c5205c41b581b1154e294c07c803d11aa106c0318b0894a705c41b58431036218341cd839f07e60cbc15f803d0526294a1bfc37f09411a1e35c8686967f240c0d44b3d8a1a)) (q (ReplayFast.packedGroup 6 0x2dae5c887428763000c000836506c60ec2466c5e7119a02740f381eb15fe1cd209cc5e7124502760018001013a1cac09c8aef801627e632f87509247159449146ff8006000420f842d0d620d941c343b18eae119c35841d1801619643a141398006000404e872b0b7227e41d881390bae17743a7874d03a2191209cc3b10e7627e40f38aef0006000404e872b0b7216f437f874f0c86191408b8b6b0e8a3034602865b09c2139427f87430e8e1ccc5fa84d90272014a606c71113f20ec42dc86ff0e9e19140e8873703ce098445981c8980b000c000809d0e5617b432d83c30e862e4422e83c70e812dae39d80030002027439585bd0026004425d854b169b196c3a146ff8dfe1cea480c26503910ec639d8003000202743958c0113f2079c1d8873b13f2000c000809d0e5600cc018865b0e8624045b581ad045a095a1d8c003000215bc514809d0e56176457785bd0a7616442c983b10e8a13945a68bf993c217b25a6c0030002027439585bf0026003c00683c3073a0c3c39f83d10e792bbe0018001013a1cac2de80130022170c2e287430e8a152c25d49f98006000404e872b15de1d3c4fc864d0e8527e6001800113f21d54009800f0b7e10e41cf4aef97f216e45b58b4d15de004c00785bf0002000c4fc8755073e2ad42dc857508e6190a5fec35d061d27e60018001013a1cac5fc870f0e7627e412082450e861b6c5fe8c018caa1d3a5fdc11717f52ff62dc8ac517ea014c138864717f7044411d49f98006000404e872b17f21c3c39d82010b721bfc3a7865b0e862dac4fc873117e62fd4577c053158a09cc5774bf588c20d4a5f9c00f001a048408980ce96d716e432286470aee15d45b2c46300a527e600080030e1e16e44fc864306a615dc0298b4d84e209d457749f980060004223845d08c2118c3a08053149209cc3a649878b1e190a37fc0030002027433dc6550e55163e2bb857500a5027604e8bfa8b1b135c1a8c4db0ae604fa142c8c511cd067e5b281a8813b067c04e893083a71cf44d088e6813b0a14001800103a61d1429387070a3e002c39d8183033e0e8c4c3850d145216f4008803517ea2ddc2b2853b0b1a1cf4270873f0e5a01dc39883eb164a1cdc2f384c30de61bb435586ff039a07242c78101013a0d4433d4285800600040e987450a4e1c1c28f800b0e76067c4c3850d14522fd42b284e10e7e175460085e709861bac379894d0d56069c14281c8930f000c00081fd0ea11bf61f185f485db000c00085130a5a28a454b870683a7163439e819f17ea1cfc15484e10002000c0e987430baa1cec37e82ed0e920be4289852d0e9e28a438385df13f22a5a37ec19f03ce07fc5a685f485db163439e819f17ea1cfc15484e10002000c0e987430baa16e417686fd0e1a01dc1e98987093614ec314862b083e09043828384930f17542dc86e50dce244c34f81a716d60e1237ec3eb0d2f088c2fa42ed8e76163439e819f17ea1cfc15484e10002000c0e987430baa16e438381830d2e1b943738947122619ac34f86fd02a20694120862d0c56107c29d842d0d620d941c182ed0b1e195c2b18a1f0e9d1a5e2ea86968b1b1384000800303a61d0c0cf8bf50e7e17542dc83e70a4a14c428c852b0bea1d143838a290016079c4c386e70d4214ec3158241034a1a6c39d86910b19261e0f3866b0e7616360c1814a83a7000c00081d30b1a261c38a85250a62146429587450e0e28a40058547181e1d824c3c0030002303c0cf8bf50e7e2fcc3a282a90b1a074c27085d5000600045fe800b0a8e261a5f9c1d30006000428f8bf300151d6e3ad8a288c4f193c00541d3833e000c000862703ce17dc1f581d30e19189e0cf892b0b7a0ec43a2819f17ea1cfc39e82a90c4e1a6c34e88c5122630146068733182a0f8c2fb4c15833e2fd439f85b90b7e000c000822304321c341e98385083e108c3588453082e0f8c5da83ba981b16f41d88745033e2fd439f873d055217544d084a0980b1cf42de83b10e8a067c5fa873f0006000403b873107d617dc111873b0e0e2d6e12289f48c4f067c5fa873f0baa2f4c39d419f800600043a0819f0e86189c5ad873f06c617345fc870f180a1c341e48077182e1d146068749182a17c41fc873d055224341c44c1580ee000c00085130a5614b4514873d0e0e30540d44c178002000c5fc870f16b61cfc602870d00ee1d041e483630c4e16f400980110972149428685270e7a28a4383801d05961b6c0cc8737012e26945cfcb9f01753056165801d09c201dc1e483630d361a5434e86b912ee244c34482f313ba0e1c4cd8c11869e111c20f811b09153036000800317f21c3c5ad873f180a1c340cf87430b9a189c3a08c0d18222f44154871518270fe42f84c0d8002000c0cf87430a8e2fe43878b5b0e7e301438687410b9a189c6068c118002000c0cf874317f21c3c607c2450ea13036001800117a20aa438a85310a321c1c3b08a28980b00040018bf90e1e2d6c39f8627033e1d0c1fe873b048a17c46038c050015301e28f8bfd0e8930160008003033e1d0c5f9c65d0e752d6e2df83ef15691b8636989a48c4f2fec2c6c1e70b1a2394398458d8002000c0e9c1ed1801067e3a085b90b7e000c00081d3036218a4316873f0a7609041b1858d0be617d427083c307fa0fe4386873d033e1d340c9870f0baa) (ReplayFast.packedGroup 6 0x89c13f86550cae1d2c3a485f1180e090411c86da844f00d43a7800100061cec0d88731003e1d5c1f2867b00a21d3c00180010ed62acc4a982de828f05fc13f403583621cc40008003003e1d5c1f2873708ba182c28286470b3205fc01a872b028e089c06280a517ba1232113c3e50e5e003c00680d1077e048446d414783621cc400080030e762fcc2c7865f001500d6001800111ca088c01a8706803f06c43988737000600041d1801f07fa308c1118707028e1d3c153860b0b3200d439b81b10e62007c001800107460ff461182230e0e051c3a782a7059217c43058c3b0e7e0d8c2f4873b03d20274009800f001a115c57b837b01a2089c2e0847708fa2c346178629060e301c25285348b33027401880030002098432386db08ae1a72164c60b0592191c13080348593000c00084570c121ac201ac3fd0be2138430580350a0a191c2b1817f119a1d1c4a985791646014c1af812109190a9e00180010e86180439d824518761cfc1b185d51871051e001800118761cfc1b187370bd21cec0f48265028e1d0c0e485ff0baa2f6a0a3c73b0e6e0994001800118761cfc1b185d50bd207a40a386b10c0e3062113cc0b0be1051e39d873704ca30ec39f85d50bd207a40e4842d185e1994351401f98761cfc39b85e903621cc439d81e90006000439583c70b320fec4cf88ef0e2222cc00f80998bd207a413180990395007e39d873703d230ec39f85e90006000439583c703621cc42cc83fb16ae1d3c4cf88ef0e26253438889770e2e1ae439e836303421cb4007800d054e19bc45482c9074e0eac224833501261ac41798611003e051c11380cf090222bc12082450c5a1d0a153c73b0e6e07a461d873f0bd2000c000872b078e06c4398859907f62d5c3a7899f11de1c4c4a688b7054e1cf245bc5d504862d1a153c3c711de1c4c48385d50e5a000c00088b7048209143a186610c160a9c526841f0c59267e39e80130022138427e84f1133d22de1e385d5116d2d5e00180011869113e22782c9074d249e0f48bd28b3306840d887310746308c113800300021cac39d865f0caa196c3a4874f0e861664090858f0a0a182c019803108ee249c5ab4599801e0034000801101a202d457b804d0226288c2468649028a16542cc815e981b1d3c493873897fb000c0008c0d09fa1d2438a8013001a14bc5fe4c3b83621cc4001800106fa0fc460d8743175a10a4358860306ce1cec12285cf18731cdc2f48c3783d230ce49b81a49847003c006800101a6035c600c10701690e1628d85f68363000400183850e5606c420f81a10e7600cc01880030002197c32a865b0e921d3c3a1890d04ae249e3058bf5158a014c1388bc2921b182c31641b1800600041c2872b0b921cdc39d81e903621cfc03b83d5124e1ac41b2890d070d249e00080030e761cdc0f483850e5606c439f865b0e8617240d080330062183421686550e9e115c515824104ae1c143ab8371125e08bc49341b1800600041c2872b0e7606c43588c23169906c639d8737180209943a7800100061b6c13083850e5602dc0d081b10c26100c000809d00621a7260ac6090e11300639b800300020e1439585dd0e7607a46008c370e9e30cc22e8741079e025c1b38c14986f000c0008385186b1cac32a873a9803000c00083850e561cec2238c011867000c00083850e5602dc0d0873b03632d341be8033006210e45c8860b036218b4607825717e2191c245826f04e22f7619f80528eb70f7455a469d962208fa1c2c7370e7607a40018001070a1d042f480971866305c2ea807707922f745248705034e280c223841f0d3a1c5434483f90eb52f761c287411866305c1e480770baa1cdc04b85e90e7607a46178bdd0dfd280e1b183c900ee17545014c338e6e0e143a080970bd21cec0f4800300021d0c2e7824518660f0c1f783f90e7e1cf403b836314072f440d386950d3a25dc3448a02986700040018743034202dc39d865d0bea17c43a4852d04491c1603b83c90e0a27aa3adc0b9023612221c2c3e3156a1cfc1c2841f00ee175405b87370e7607a40d08c2f034e1d6c3a28c318bea17c42938224985f000c0008241048a1d0c57586da8eb70f8c55a873f070a107c03b85d5016e068400180010d362314617875b0e8530be34e89130d36231405b8003000217d42f8822509c214c439e83d305520e2424d83650a76282435843858e76000400183850e8609142e783e3016e1cdc0f48077034e1a6c462875a985314ac6144b5187a62d423adc73b048a1cdc0f481a1000600042fa85f1044a301c29385310a36002c3a2875b0e790e161f180b70e6e1cec0f481a10006000460b85f50be2175403b822509c2149c29887450e7a0aa41e983850d8a1b24462869f0936069c29d82410c56183c36d419f80ee17540cf4c2d827e137a602c5610b4913ce009801109c213cc6024c2b86c62a0a614c013001a0d741f0830e86ff0dfc5414c278026004429184bc974b17245d24c25887218b2611c013001e10c4610c36b073d307e389894d13d93076009800d09c22ff44d04c1b8002000c3aa83f117212ad61b48ab498332a0c35181c8982f000c000875507de2e42494c929034d3056312821c8dc31b843544c0f8b6e190a606c4e10026004427b84eb133d30164ce87469787118c32344fb89f62f0a601c04d1805)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc484400d8002000c3a1873b0cb61d2c32e8749002600343a340a58002000c3a1873b0ca219bc3a74053800600043ab80010006007c029800b0b1e1d2c1f186ad0e1e1d6c39f80350e8a17d45af81e704321c3439d870700ee1cbc4d08b2303a5014e00180010ea2007c01a87450006000402987430cb61d2c3ad83e318521cfc356873d0e1e0914052870703fa27d2052c01f043214b42fd4053803e00d43a280030002029438680530e9e19543a583e31852305c356873d0bea17c42e8870f0552079c03b89a105d9014e305892f17ea014a052c01f001e00340018001014e0f9405280d304361cac32a82c90e9d0a9e0018001054e1cc445a872b0e76196c32f86550e861d243a78477183522d6153873107862c9400f47418cba002a153c3c30006000405b82a70e7e0f241e983d50eae1c543a588b518521d44397c0030002002c32e86570e861d3c22e872e854f0f0c0018001133e1d0c153874b0eb61d042f8873b079a197438a852b0e910a9e0008003133e0a9a4d0c0350e8a174c59f499f878610e45d649878e26251c4f34973821a02ba488c593091524262e982a912222cea466c5d3172522d628c8013001a0b541f3830a915f0b7c1e0474786ba2f9239cc0ab03c91cde4a384a08e6b0d9c39a405380a6007a39ac44b075119be39c801f013a09b43098a2703ba191c0be866e8e67251c473472d8ad61d4a380c3a70da223245dc4011803e003400886ff8a362eca341c34506310ec60bb818c806b000c00083b10e5600d4153c7430cb61d4201ac00300020ec439580130022163c3a480350a9612ec5a087510b1e1d2400f86550e9e2fd4153805384e609d4029458f800600044fc43b1803e00c400180010666163c3878a290d06002c38085650e5a086c10c870d0e0e1cec27786570e9e2d3c60b860b0e7a17541e98077003a0ec41f18bf10e820b2c1b186fe8763000c000870d182e0f4c0058a290aca0ec4397844708ba2a543a0472f8c16007c01885050c8e05fc2c08275067e0494246472d80060004341800b0b1e28a4380856506661c3c01885f3159617d427085250e0e0f0c39e873b0cae1d3c60b83e307fa182c2ea87410e1a2fc41658363003a01dc37fc6c10ea61bac3788447120e1aec37f897305e51c0600180010d06002c3a1865d0ea11a0e2c7801f0026000c0008011156e147c39d854b097217cc3a185b5043219443a782a704e609d433789868cd328341d5466582f605022c7c01300222cf2199c01f013a003c008821503810a9e2da801f013a1914323858f0aee045412ec14103c900d62a58c2680670ccc02b401f80060004019872b0e76007c39a86db006a2d32019c25d0006000401986830e76000c000801f0e6a027400780110382087c38386650016060c110870d00660a9c39b85e9012e072c353869107f21cf44d089088ccb000c000801f0e6a02740078011038619a43a786650ca21cea334c003000200cc334868387c61d5a334c003000219a4514801f0e6a0274007801103820884386821f0e0e00cc1e182a70e761cdc1f783f90e7e1cf41b182868cd3000c000801f0e6a0274007801103820884386821f0e0e00cc2f783c3054e1cdc009899d0e8a19a43a085e9012e1a0c1f783f90e7e1cf44d085d10552072c00e86a30d4e1aa448386b90d121b4c5268b43017a30445a4469d823627ba332c6650e851a0e001800104c21c0436d466987c600ce01985ab0b621cdc2ee874b0002000c2f487570bce1d1c2f1874f003e1cd404e800f0022070410f870704421c3455a873f0006000422e85f112a62c8c47d84e100161cf43a2801d07a60aa429e8b050dca244c35d83830cd20bd201ac09d001e004412681c28067000c0008035006519ee2cc87128cd30d3c20f84848b331804541425d8002000c01ac7370e761b6c132874f0c261662019c01f0e6a1cec39b809d006600c40078003000200440e081c3006a1d2c10f87070cd21d0c12e865d0ca21d243a78953183a184c5628a29119a158c321866f88c22d92334c01f0e6a0274007801103861996126873889e7182c21684570912191c08481248763182c397800300020d841b2836307621ac43ab83b90a0a191c5c4894b020e236a11cc3c9043900d600f8735013a003c00882a703861cec39780130006000432a865b0cbe1d3c3a18749006a2e4423b84f30bda138411c873317fa1d1434184bc89e70a9c45a873688ef000c00083d5078e1cc43ab80a5059311742c78504854f007c39a809d03ce2bfa11cc4ff09e61d120d8c36508460e1a01ac0030002170c2e38b6a803f06c439887370e7607a40018001003e1d5c1f280350e86091432d865d0e961d243ad873f180e17c2052c3e5001e003409080a501a1089e3288742806b00d43a780010006007c3ab822708a61ac430381b10e62306c1b2873b0e6e09942f185d503d23062113c2270c1e1ce2113c73b0e6e00d43a782650bc606c439880010006007c3ab83e503d2089c04981cb0d4e232411c83b9058e0a9c514867b0cd217c2153c09d0caa1d2c2f884cb0b8108e639b80350e9e178c39d81e904ca089c04981cb0d4606c43988c1b0baa0004001801f0eae0d841b886b10c0e2a0a113c0350e9e06c43988c1b0002000c00f875707ca1cdc39d81e9013a00c4007800d01a2252c1df812101ca) (ReplayFast.packedGroup 6 0x26c3cd80b30f3e16d41078629005a00bc015855d094a19f2015c0b30f3e16d404d879b041e18a42dd84a900561e8c0ad85910be20244108878907e60bb41cf421194261e4c17c878b09521e442e8821113a9056e0ad8620893b0aa41d3849b0623251c36642ed852e0cca0adc09b0f3602cc3cf802b0f460be43c58a130f26017402f85a70a561e1c16584e10b6a190c22384a9142a1e441e189d50b5a1c02015c0b30f3e026c3cd84a90f22083c0178633005612544a98a610122134c26882ed0f120b0c2e8815b0eee272452784090f15056e0168919026a056a176c5bb07e60bb2015c0b30f3e026c3cd86cb0c0a18cc25487910b6a083c314853b0c5a16ec02f805d0086010401580450f2623042c285df0b4e1384296852b0eee1e1c204878b145e1bac4a386f7093a1a8429c85ad0ba21de41888789049a2a2c0718775083627e4225878c893b0b2c059879f0b6a026c3cd820f0c5214ec2dd8a4f0d5e0a9415483970f1110261f1862081371c0c54d80b30f3e16d404d854b148618a204dc09b0f261764059879f081216d402f805b00b2010c02080450f22290c2e286290a761e1431083c3012212740d589a909161b74462878d088e25dc38b8367075227ec04981e7041a1c9204dc5b501361e2c51087848137017402f856f0b4a14ec0178495092202cc3cf88f30a2a0afc5118447097e026c20486210f0e0f2c2ed83a30f2217142f585bb00b60164048839f093a1e2420086dd118a25dc38b8b490bda024c54740b380be0174016802f0c3229dc3d180b3092215844d1879b0cb227cc3cb49a3816618644d18a16961f0aa4531c423121d02ce50b80b3139526a63c5845d135128e654186a3118502ce3c98a770f4616f42dd805f00b6010c0208045041e18840d5848b07de0f8c1fc83fd07861e3422387890f161e1c3ba860308460d9c4ee85cd08161b343c889070d66124c28f89eb14722e8453185f30ef201cc06c8215016601c24d1c4910a26268a586c08507352bfe1868bcd061d2bde2968af1843217ca577c24d14d92ad629e85388ccb078433281de952303ec4da8009011528de0e081bd01f228da535c195037a2906124824b007928de0b8803c8e9b06743a649058a36241250ec21f0442008a50cc3c914d527e61e68a9493cb14f44f249ef86d20f741cb49d3866203f401e49bd832a2fb24dbc413082a185408280eb01c526864c2860f087e1624184899f849e18aa4c2c60f0c5a18a4128830887a30d941e88a830e2623ba4aac35d07da12124a2c77d000a001c3a6493d926a20dc32a8892926b193432d883886870dac1a189be80d701ac57d470d8eea001c002870c921307a40e448e98b7e07740f08113015d237e07c808888ef1f943f884770fd123762b28752916b0c0c4da415b80ba01640af85ef02b51dce20489d280030004474475b80022f5a3a7c00117b11d2e0008be08e9300045d74747800224d23a2c00113091cfe000893c8e7b00045cd473b80022862398c00116cd1cbe0008b5c8e3300045a2404980020122023c001008d005e00080168097000402540198002006234ec001161d006e000801a8cdf00043b9458f80022c52221c00108851536000854c8b1300044aa450980022372279c001137910d600089b6861300044a242c9800210d2153c00111bd00f6000803c8357017c02d8a4080cf0df4017802d00562bc40d580450082010c3c6836700ce27fc1e185c90746017c02c84010eea01dc1538309054a0e244838713056b14243c242a780ee27fc30585db0b9213842f68713129a2da40d341ab808a0104021878d06ce019c22389ff0c160f0c2ed85c9058e0e9c36686d3129a1c642f68a910f0e0fb41fd87890eea18b403b8241035506ce15a83ed087216e431685bf08720a9c1648333073e0ad407c81b307e20222199c32f057d0bb615f839e856b00041648439054e16e42df8a63072e0cbc15f82ed128a0ad431642c985920cca23bc4ed0aca2a52164c2c907de1caa199c001054e298c49a82ed887216e42df839b01f218b2164c2a70a962bba15ac1710b7e157455482b5072e0e7c1fa81b301110a9e21c85b90c5102e607780e2814b10e4314409d81e20392029c1bf0386087c0984035824a122a007c3a90d3a02e2006c49109b5000e04b80b880030004001800d0e9e003c39586550ea1003e00180010ea200343a7800f0cae1d24018c52b18250036006800f014a1d2c00fc3f916450036006860b003e003c02983a3006a02740188003000202943a58c1707f20df459284f306f628da052c00300020a9a007c00d001e1cec0528c170e95003e007873c854f1d44052c00d0b1e02943a4400f801a000c000800f0e56163c3a4873b014b1954606400f803e003c398801187fa2c92007c00100060ccc38780350e8a0aa402983630ba20a9c03b8389001e2424383400f8d8a231435f88eb003e00d43a282a90ba2014c00180010022086451485f305961794273852d093613042c4800a801b000c00087430e76196c3a5800d07de0fe439f82c90e79003601a87450002000c3a1873b0cb61d2c00f80a5042a1c3c122821b0e1a172c007800d0e7a2ec439082c90eaa2eb45ca841f0d62180c50e42c98006000400f87430e76196c3a580a504321c1c10a870f04361c3402982a7006a1d140e9c3630027)) (q (ReplayFast.packedGroup 6 0x24a649489b2930f00ac00380050e8525e6185830d064e0b0a4b9c11311b5250e0be8718924f02ac1dd471980561c6209cc4ef02710a1e1e68286922b07b44d948fd8bbe28b22bfc19b146915f62be80510afd23ce2e98a6887a317541e848c38ba61282143c1f1050d1b2e27886ca84231594108437b8ba20dea382c5d50e0922ae2ea8bd0913f0f345f347a383da29223cfc5d513d9113e2f0844e8b1f16ec2c741b18b9a06c239ac5e10e691e6e2e981a88f2f184c56247938c1e2bba3c8c3d9171901161a080448f1701a45da47898696191a3c3c30b06760c3a3c2c02b000a001c514477d8056001400387508ef301a44b9466f80560014003866e8d8700ac36147778d161b223bac2150be51dce2e789268e0707a40d246f78c1e18aa36fc8bd0825054600e820902a11b060cc826d03b919b60c988f30cc9188603b81ed034d12ce1328908895314342fb449f849a18ba205c37111f90dfe1bf81a88813150424f437b928e126a188c1cd1286053215ac3670df5083e004808883eb0fcc59141ab97ca2f3418641a383262eda02fc371072501762e589da80b707c42f184e909861bcc3558900808b0a6416f404186ea1702017c5e3120100b616588aa805700ac3c480410f3e18841f789ca805701043cf802b005a1e8c326862107fa1e6a016c02b00821e7c31083fd0f3600b432c8796805b010402f805d005a00bc022805b0f2615bc2858c0480b70114015862107f61e1c1fe879b135201043cf82cb09c2176c1b18bdf0b9a1662022c9a9005618841fe879b0bb60fec3c3836300821e7c2e6805f00ba169c2b1856f0f260b2c27884c10b321baa015c0410f3e272c31080450eea01043cf805f00b6083c1fc848b0f0e29e422383630792173437b81a303561df410e86cd0da2241c464838313d60a9415487790f2200ac3c98a13142d00ae165802b09c2147c29387970eee2f8c2c584c6805700ac25c85f30256079c3bb82870f0906ae1b183c90b9a1e1432e879714261e4c20589dd0f221b3428f89070be627ac36f41a380be01742f287930f0a19743cb856f14a1033e28685f281371854536404383e6173403b82451252010a048c37901c2185420b40678a0e016600e820912e901163c5804508121e6a022c0410f3e26a44e7404384ca230a020ca4300be016c02c862109160f0c22387030a76026c3cd80430f46175c02081e715321dd41f283fb07e21e2c3c3878906c6194c3cb854b0f22024415484fd019e127c0498a5b0db9010604d879b00861e8c2eb87030a7618841e180670f2201042e2878b07b20f843c4878709fa261c2f6404180be016c521848b0086011402083a308e218343168a3301361e6c3c885c500861e8c2eb87030a7618841e181a30f120fb43c384fd17f1068e04d879b0b8a18841e182b501361e6c021805f00b6290c2458621008a01041d184710c1a18b412087030a761c4c4a389e70e2625343c383fb0eea01dc0d140439486182c31689a9148606ac305805f00b6122c22e809b0f361c0c29d86210056010c033831103ce07d454c89ff0efa1dd43c2877907e2082c0c987770b8204ec56189150c82027c26f829b06f50c463c887730b8a176c1e18bf8835b144444f40678e06152c3cb809b14ae1e6a021c703135201040218045148606ac3c6836701361e6c02f805b0916111c31087930cda06b43c8854b0f2e1594365878707da0fec3c48067146506b604d879b0f2619b44d480410086011452181ab0f1a0d9c02f805b0916111c31083c30b8a06b41f883ed0eea1e1c54c89dd141e27ea0d6c793135201040218045148606ac3c6836701361e6c381853b00be016c24584470c420f0c3c481ad07f61e1c4ee831113cd06b63c9809b0f36171433687030a7618841e18775153227844fd409b8e0614ec02f805b1486122c223862107860f8c1f783f907fa1e2c3c487870eea0d8c4bc860b0c5a06b43c989dd0da22324254879109ce026a254c2cb09521e5c27686c0835b0904305802b14261e5c25989a30f2214340d685f29347284c016802f09321572259c7890f160d8c3c3853b008601040228b6f0baa01dc2598791055213e44f144b38f120114021804116de17543c5802b0a1a17cc0f384b309720a945e844b38a1a1e24022804300822dbc03b878b06c612cc4d181a314961a5452e877c934700ac59841ad836a06b425c8679052a17024bcc62107de1e241f1878b06c60ff43ba83f90f0e1c0c02f805b1486122c2238041008a11c451589790f220aa42e887a30a76017c02e802d005e157452786050946138436e85a711fe25dc50549798c1a1e8c3c3878b0056010c02284a90f2e160c2b389a304221e4c59584d905ba17cc1bb82910b8212e40d6815312f1268e270850d13f21e4a381c05f00b6290c245862100820114381879b07c618a45028a1a8e071c0c5218a0491e7070403085088e4b0a7416f470181c208f237bc0430082011421184570f191b2e1e58a9489a70d8c54a44d1852e0b0a252c5d109f2279224ec0e108350bb60a2815e82b70a5c15f40b383d61d8204dc3c307de0fe44d487890f0e17941b185d105961272015c0b30f3e16d404d879b041e18a402f805b005a00bc01587970aba124425287930be215940ad878907c60fe41fe848b0f161e1c3ba844706c6084627689f882b7) (ReplayFast.packedGroup 6 0x1f74449887f10d2221c40782cb081229e436e4c4793a6128261dc85f10ee210416588fc955b30ec55688689497170c2e2887c926b24d45254c458ad621da621c5cb0d5d310643e879d110a1f6c40680e70fe930fe44082cb10892ab62ef8aac987b22343288832987717945564c399116224c329888e986b172c2e68850985f30bc2f485e710c130be40085e5100d30a617f83270579309e0f381ef03c2251260dca4114412fe60bd827e97a314f45dd42ef85960d8c17786bb0e112f360fe814c9787067411f48c786f2231a5dbc5d7040e13c42f64bb588be116c08e4baf864e0cb42474b8d84a6154c31549e38ba2278a4fdc5c513f50d0e1b58343117a106a58cc43106d61cc4314874701de03e41a18bb5083524d649a88350ca222424c8ca4d07060d9442e45dd86ba26422ecc3b9077e0dcc1ba80168baf17742ec85d710122ae632f87fa8e731174324463f810a2c522edc4910a2213622ebc5dd0bb21fec2eb85dd0bb2203c5c685db157118f63058b648bb7196c406845d144517662ed8bf90bb218f431f87390af215ec5e9827517851ce6322864304e609d42308bd28c7f18f42ed8bb717f118f62ec8bf9183616d42db85b90c7e2c6413982750c7a2f440ed8738963319245d781e516320bd231fc5b508de11b431f863b0cde11bc2368c27027a2f342de8c0509bd2f3609e8bcc984f066c002813d1469306e22e8c1a983b00640f24c1b92b6191c13682730e5f09d452745d9983617642ed886117f21cbc4a482731062307432f88809847029c1f28acf077e24bc321827511b530764c9835304ea1e1260dc5d90bb6218422e8bf8982f182c2bb8644982309cc13a800681130e7452c808883c704dc0f14c0d88c214125ecc60b0b811ce639c8bcd04e618f45ec84de9817197c3f8472f8e5e20c2603c0a303c5301616c801a975f02ac5d74bcd8e72079451a8baf17991ce613a8738835b12440d64bfd86be123a5fcc5d7107224f432f888d17e7268441246598cb222325f3c1770b49047600280070e3d02fe08e80be97c715c42b9874897c322345efc65f10712f762d3859f02d6062a58cc46f0156013426a8b1907820dd40234bd985b20b6c002801a97af03d40924bd3800e00143ab4bd18c86303c2da83c105b619ba397c65b11090bd609e872f078100ce178803305e906360b1816102ce06325e6cbc509be0b6400b4bc5892a005a5dcc509011600dc0984bb78c26205a5dac8bd073d2ece305864497630cec16e4baf8af215ec3a44b1996320dcc1e04723910e1f743fb872310fd2eb627281ef0bd91b2e2b586ca97431e5c32285750e912e6e09d81e097270ddc1bc8a2897230f740dd490d887224325c6c5d90bba201a5b5c609103123a600c88e896cb13cc5b28b6a96f70fcc4a04b6b8c5618a4220874a96d3183c2e04b678c5a18a45b2c5510e952d7621c8a0496af137c26c850f05b92d3611e810f01c92d1e3178b4584a2093c01e4b418c5a18a41288746967f10e41d0839b091e0db41ae82be967b07c401749d38b96173c3f6402b8056274a50ec02b143929ae0158a6a934300ac4d0498580562612000c02b00011d6e015875a8e9f00ac3a7474b80561d2a3a3c02b0e8d1d1601587448e7f00ac39f473d80561cf239dc02b0e751cc6015873094a700ac529472f80561cba002c02b0009001e0158006963300ac58c44438056110a2a6c02b0a9916260158588914700ac45144f3805613ca21ac02b08690c260158308859300ac16442a780560a9a011c02b00450096015802491b700ac46d403d805600f204ec23d046e043c04e42d38a2a15c416984dc967700ac38c8005000e006c26e4b1586d20f7c1ce4aef810a03d407b8bed0b7e0e6a54ec3cb15391d962d58764958b00ac3a5862b153f05bc0e14a9b8056001c3954a99805611a42358a9e951f19144a181e4946f00ac0958bc509720cbc51b4a8b911a09944194a798bce23ac5214a7789121234194835e94db00ac22e8613125e190c13888db07720efc1ba80ac948300ac52049d582e205bc0e249738056001c383495d8056078426d897309b10cde07889d48503196432d8832848f0184056410192ba2a5a073c1eb0bce13a42e984a10dba1b9c47588b30cd61a7c26184c5039207340a581a503520cdc080828101ce19dc1234a6982fa04fa530cb7b075524761f1891c94bb00ac21b843b0079296e0cd88f1042a01843b44a5794ae224c301887494af17fc303887294a3222c2ff888c949f00ac00280070db5292e49e888e9493204432a8820948713d426243ad85960f342f286e9141a0eb251ac0a903c928ce0ce870e93ab04344ea4a2f81e60492516c50b09b1288606e823c83f707ec3ef4a1b86ca2a0a4c4c9890bd9285e29d834f0b3d06ae0d58159805605640114a1586be1212509c64f0fe1282e1f183b893ff1fc42b387f693f30b2c2b586ae8c370aa41e2836313ba186c36649f385520f142f083630596139c30d86cd0dd6277431a84c08c37251c483849b0c360e0a4f6c5410d5d245e154891693d70d8c1e2875e93cb07a40fe87c493c3044c13b49db903e151c40d49d580d2038a4e7c02b0c8e25cc3214749805600143a449cb8c1227265438a72935304dc0ee49a382fe1602007c363012e01dc1e481ed13661a8c35489070d121b4c1c3841f001d))) (q (q (ReplayFast.packedGroup 6 0x30d4270817f02f6137c54c852b190a224c5c286dd11d6336261cc17f02ee169432c4a9984b601b44d68c39138f002446383770c22115c20e48c781e2043c07144119482070a205c36b0826105c5be8c5b08210ac62e485c50fd901b603686150c52102c0368615094e0ac41b5834304661702158c40b096201b41588c75118e147c2928ccd093a271c3138377000e115465f49c7893a1854655877d000e1d063a08986918f102c258806d056231d454c8ca30c2a231c4e38cbf8c2a231c65f8412856318540288177193222f424e841b009208bc06e82b1198d127630a83790939017e30a805e953331d41378cdb08d22a6466ec77d0cb6261a66dc26f0c2a31d44638cbf19561df44c3865b153529ce1658a7299b327dc4424cd799ae21642ea87f499af173c2e687e699ab31443fc881d0f8e334e09c881e8d970d8c3654cd1904a32ee65d88208cdf160c3374ccf9996216a666c32105260af264ac413117a0c841498339192a0af2036ca0900d9331e0b9803c80db01b42058cc70a3e3242665c84b078a21a246ec84b111a21a444382cb06c62372663c06d126908ae2e385c310b101b620584a70c2208ac159836b0686170403686da8457115c1154cc598a2204440b87f9102620743e382870f5532de42687ff1076214c3d88c7f10a931b6415882710621ba44194c499126177c442422b8c2208ac624837706f2326402382769893105c209810f117a2fbe02882768457184420584b1094e09d45f785bf06ee0de400c8015002e32fc0f0841518b6038c01c80ef01d60af45bb81c3060614a4068822a97df170420b841300da32fa205c40b06d631b430a834301c232fc2098447045e18bc11980dd18ea09841528cc5198e09fc0a38bf902ee012414882ad055e0a5c01e817308a624d426f8c8715823194270852d0b4a04cc1a78bef14f231244338849110a1f6c44f87be989331243288727196d33262b58638998f0dac30a845708253316134826d08aa330e08e8987198319443be4cbf917a0a4c0254c6d941231b2657c9d3195d32e61b58cb9082932f62b587ee93f315044fc4cbb8c9a208a46bc80d0fea219c44287bf0ad6245446b86389973316c1cd4cb590fe224c434884b1616221c659c2cb0d5d32be43e85d30fe931b66368c87081631d4636827d195e111c0bb817f04f2326c1b58261054a13842298cb3196a144c1cd8aad0d5a316c1a18823197220bc328887e9973311c36e88ff0f02194465bc6390ad620c265acc6d126932ce23c85a498eb013c63a4caf80a222f4657841499630a4416e4caf88160dac0268c5b073631b41f78934995b15ac4424c6d88ae31b2649c841100a21dc42f8c7f0f6d31ee32e87e298db102c3088343021e316c1b5841306420a4c15f841186060e6a205c4110a66102a583c3630ea514ce30a8628881714cc208825b18be102c6368b0704fd30b628d8c2c960f102c5838c7b04b6317c65282c10a32125c6498ca786f2189a649c199191f18542e04c7b8c2a096c463841306ee189e3a186270e3d31b62088533160e185412d8c5f0a560b041bb8ca7000d2c1e205825b18be2c16651861504b6231c20989c786ee1d0c649871e881730d430a825b18be322415284e104da32ac4a2877d000e00143a4898705821c2c205854117a62c142f486dd11d6196c54d852b0a32002c45c87848a67104430a825b02fe05ec137817704d2326420d841301c208bc02486310a65226e44d880b03d220d244dc897113514ce14b8c8b19120a9427089c70a6624d428c8c6c8a6714ac28a852f0a65271e61a84e10b4a114c26f8c7b111a2c1c434888710961b7447586e88823323c208825b18be271c13e4ca788aa104a4e3c25b1956271c6534cab88d2104c654c37706f2012a653c457082910466458ca7021e323418184110909271e0038005138e0b0a653c611191e096c20a811704f9329622a8006994711540038005023a261c649c64d0e55323e6498629191d32862e885c710f5327e3028824993b175c44185df1121323e6498c8f1939316e0318c5a993b096c64c841308ae324264dc601104532661bb83790091324e6478c92992f21fc42d884b110e186c4344c9586061212649c60d0c22324663d8824970b21f45c2888a9873323c32ccc390cb222443278888991f05fc0bb8c8b0b492c1e5838892991b0b041628009138d322e18083270589322617b82910581321e6428c791125321663b888d0cba20e2641c87f0fee203c3ee888710722c2c0f582450ec1318e631880f0bce221a640c849110a219c44587bf18fe203232cc64d0cb131fe04b83ac98fb31f42e185cf0fe531f644785c90fe931d608b810f117a1052639cb0318e621f2636cc3518ea31b463dcc7718f3222c32b883698ef193c61e4c7588a62b02639c53d111531c64408c6f8cae20c2636c893110e223458386dd11d622e2635c56700b531963008c6498d3170c2e6885698cf2bf4632c6051125318e2ef85e3100d318609c880e8a6716942994c35986a21f42e8885898bf045c0878415882a16dc20c4c5d8c9e207a62dc0ed01c531663f787e90dd21f9262bc0d301aa03cc0474c4d8bae31344324c5590aa0d8c4314c5386e20ee2628c81706c62052627c30305ee0ee2626c5d70bca220a625c61108d21062624caa30dda102461d4a799096) (ReplayFast.packedGroup 6 0x1cac3aa870f00321c5400b80490e86012c3ab83c5184e19ec2f645098a66038a15bc0e30c2a0adc5a3852106f2074203fc0e30c2a01b40ca850900fd127e64988788643002c688871e80ff0c8457083ef172a01fc043806d116a0dac67f80e30c2a345424f8627057e345e1938bbe8c4f14ac3134d15832a3252689c541105d2c660ca840a8643038c0ca861500da0c84284c32d08150c8658c8303058212c4071806d064212740ca8ae10bde0ff42844ae180da038c30a849f15c224d2687c8c911f92c66071806d06422c641608d0f0a56127430a849f116a189a0e8c1d10e55344632b87509a1f038c30a849f1632322c63f89349a1b037c22c84149633038c0368b190a3e185424f88b5190d342e3ff85cd1019342644985cd10b52c660718615093e24d4071806d16320af41938c7f88ae121258cc1950c2a0adc2054321832a1854190840b948208da071cb190816038a635c77f10361f1c40e80e70ff1043608680ae8cb316e432c4529910a21f444587db106e31ac40640e381c631fc1f78b9516320b0c682852900720c9c24785f501962efa648c8c7190d31fe58c88c701c60b042958c90963331fc3068b1918fe18340718525136a18a2683c4c310c1237646e885a9a0b208c681c81f0cba204265cc35f009e0cf465c4c95894e170263fc0e3118e147c6434c539026207440f88170f5631fc3fc4a67838606f4110808a8cb316fc20d8b7114cd038e071842d01c6314c4638659085214844da4a6b992a1f82140c28114d5038e50480e29a030dc4229841298030d8c5434ba998022ea41e7883c99ff0fc458640e381c624d267ec56b103933ee1a382de99e70de4679410d822a043420a4b6196c2216a67cc459082a04142454b5596aa20ca67bc0ef14cd33d6430821d0f7133ce2df8c1c99cb21143dd8809187e2692071cce501c50f561ea886510ae0f243de43d587aa21341e787b099cb11ac0278611117a104c1bc804681c701b4071836b0c22115c6728412992b0914408464b8ffa277440340e38c2201b422b8c9506f2192c64c80e308320d1452740e381c600e407582bd06060c042434c9588ae184464a4c6998d208ac4474ce5917a3394234864899e317144284cef83de081c3d44ced90ce21643fa893b0f7d33ae030801699d3193c4044ce78c9e20ca63ac57b0c8908a6114834318ea0e6a672c3451179338e43d85d30fe5336e40882650ff132962098c750835323e62d81c298eb044462d4c539872102e2058a089873231c49a4a5594aa18e2600c7b307961eba3b6c0d70eda30040694b1d86060c04242498982860602463c06d116b1844570440b886226b212cc00501c508b622b82c3090908a6209840b009e22f2036c06d065a096430a8229045a0ddc149829704fa2c74258851f118e337c4c4800708aa22d25bbc5670ad622024c4c989049e321a58ec06d0852096430a822d06ee09f414b8293045201b419682c50a56231c66f8615133e321a1a6c455069908b6114806d065a2c7425384b108522dda0c7c26f031e08b42e04b1d80da0b0e19684290585165e0ca81328a53147c29582be84530964036852904520b241278730845308a412c861506ee09f414b82930b2e231c32c498982ee05ca463c3770c2a262445a45978a5212c412c861504520ddc13e8291052601b4196842f007a338c1bb8615083a08bc0b9859d0b2d14a60368259118e14a45f34a6b9116197c41b498984de11a4003452980da10a4294825900da231e164824f0c2a18aa294c25904520a4c14b83770c2a14a445ac8b50839165e0b984d10b2e0d3400348b58466323a294c25904520a4c1488c8b0a52045c22a8c39000d14a61378271000e11a42ba834c8a1f17040ce869c845301b4214822884fb045c13e441190ce1fd440689150f7d09e60ca8410845301b44d689b50a4208a4652425b82261d22114c06d135a26d429085290a1e0c04258827904b2138412d832d083e0a9422b842d04da30bc11489c710b2219c44783c7163a2622116c22d02e508a61368195148229ac0e18229019612321c8ca410479096e233825a84f30e4445a425b936a22d417b8c5284b3096c258806d065a231c08b8c7519b6339422a842f085a11cc003803d02ee05cc12c86ad04f1339666d8c75118e01b42168659022e338e22a847509a2001a670c6550ca620ca66fc42f0079336e22b88c699b321641b18866918f01b463a800906ee0a4c463841d0c2218346488c7506ee0a4c0368009118e1074306861104b6147c6684cc7902e025c3d54c5998b21fc2655c84910ce2214374888a98eb01b4214825b0962129c03689b50a4231d2652c42d0cb132262e485c70fcd0f561ea83c70f6531d62168c749313171c4c48a4c98eb0cb45bb897c97cf2f9c4e3c281138d317640b83c710292f9e41b888f0cbe222a4bec97d170b223c4e3c8890cba20d24bec2811045096e036842904b513460bf8be684fb013c08788bd0839096e036842d00da0cb416289ad1916096c15289c704fa045c6528447193630d413084e1187214ac28c882509a231744458b8512fa2212268c5df18e109f6036832d04b6322464589ad058a0c0c4e384d104fa14ac28c857d18e909f64e386590a2a31d42c2804f04f931d61a680071533042424644d180da26b419682c51912096c15284d1138e)) (q (ReplayFast.packedGroup 6 0x337e42c886714321fd212cc2730c8d03ae20b848b020a03ac12c4c218852246c610848b020a316a66ac10904ed3346191841c994f18446534ca392c2205a4dfc9bf1842043c62d4ba183322e82613c577149d2e861368ba1151d22be003870a88cf09b4323425b88ce096c45742f3885a309a12dc61106e2328c17988cf0c8e15dc12d4cbb8ac615dc3c28005000e2f4c4b787149517214c545884c9973013c028857504ee1922613c5050b222812457c61106e2119c65188cf0c8e15dc61388ae994f233c65349e79036204c40a854113cd32d61398644994f190c323857704ea261a613c4670c22044c087841d05e6309a651c61108ce190a474c2710cc7001c0028754802f028400b431d863a198c46388908cc70c74331479b88620dac306862d0c5209343a5832f064a329461046d980ee1e6a213c37111d100a601486d9084d23a61bb837911d107be0f781ca95932b2442a4c1f90c6193c433431d863a307c49a4c9d914618a260fcc1b10490c7618e89351042306e2168984948f166c60d83088e67128448187028d7b1ccc35e437f8c0a07ac1bf46cb854a2eea200c413148e106218ec31d126a0d0e306843109e618a418488a301de0d0c610431d8802114c49a8c7d088e0c740598655193a1384414882b078e0d8c36586050a5e2c7c4524401926a31f43068ca3063a02cc32a882f105220c46538c1f0c5218342cd84010611307e3f184e10a5e0d7458f848507860fec4fd8c1f0f59329e2a98631049e29221bfc6bd128e25341bf4ca3885a24d2650c8c1033a1702558c36b072d100661c84850916048c0758ab10801325e1548828983703d424549f7832a306c01e49df93be27da4a8c8c912a125ce00289728c5f1d2c3174c7d8c1a10b45b34bdf820a237607581248d7b1bac4fb431d863a1e0418e860d0c2a32ea18ec9350d7a22445ef831d11191af649a831d0cc7231c46e43c1809e116414f431d8a9631f217ec09f002d0bce1e082fd0775015e33186bd05e20bcc18e805683f31f1c0fc87f8992712b40364c91832a08f2647c2a30091233e23488ce991b0d8c1434c8b90920b2c4334c7d885a18a2465c9f7119600ba380c19d0e0131861bb84170826037418a803c860b122c18284889537001454d4c53800e00145e983cb0e29310e2df823e8e9b06643a64c398856337a613c045078122be0038749115d2a561e28a9497c304b413c4b95833a1a4a18bc317000d2e4e0b6825e890f124c00b407f86ee001c06f841c80db01fc216806c821b267c164406d80da22d4086807f065a121c61c4b47820e29da243c487190d2a2e4b7883a94f3175c44185e7101519be5b0866e945329040ca8a66869b0d5c1a64a098036005c1df49b7885a321a243c51f0a560b12157c88b0b9621e2149caab0fce17443f641d1849e08ea086c42900fd02ce6508cf110ad01fe036807f00120ddc149829103a228240598a79055e104c2dc85fd197e10544db848b14160c04193835f1916013c02884b10a1a149c514814119ae33540f281dd04360432157ca7905260ddc65f8009136e0ab415783ef1972121a53cc29306ee32fc20a851f0a5629e46468c8b19f129e61498377001226dc1f784888b2f0884629447d81161da2059c0b3192108a6118859702e502ce504807f0526116403681d10a26114c295851f088e0ddc27080b30452323420d8a8b0f0108a645a85130a3e2ab42958377054a13841f782290f02208c328882f105620c441385410ad60b2c62140b380fe0a4c22c8455000e114c03681d1116a144c296852b0a3e111c1bb84e10c2a106c06e8a7908fa02cc61a8b079516325c4494a8b986a2c144248859110a2a2c4334b058ca220bc414882b1062186c4134ae1878a0f243d74133908221441e987b681672ab414b82a5055e0e4c01e8185024a169467f8563026632bc6208cb502e61944120882f0ff620c43e487e30a8202ca53cc3770c2a116422a800708a622d4289852d0a56147c14b82a509c22b8461a83930b8229e40ca8c410ca220bc414882b106227cc4134ae18a2614b414b83ef0726123c0a1859d0b2a06020e8c07f03a20a4c1bb84130c22183465f8cd0945302e464741d180fe0a4c1bb800914520744306841b16e202e43184a8b8ad61c3a500ca010ffd28a630a862903a127e6463889111bb222432b8834918f33845f0470f85960f1458346cb8caa209c414882b0d9620c20e8c4571269038e1b189dc80ff038c0e88cbf00da22d40718615118e18a4584849d00fe0a943874757999e2372387c4e10e1e1d0c38f864f0b9e002c28f852b0a26114c3858715155a28a44fc8756918f07440718615197e2c2424e8b710092115c3148ca28cf70d1c1a584de83a3038c30a862903a10c0e3d0887f0fba1fdc073880e83a30dac0e888c706060b042958ca68607038c30a8629060519be44387dd109621a44078839050e1f02181c1d106d608b4292851f00fe13841814627911a31843ee45339102193c443430386d6335c1bc837106c21c543a18b930eae002c16585e50c022722116c50d0a320b020e8c0e30c2a18a407181d1045a0dac1bc8049008e2c12116c36b05820c0c645822c8a13012402580470cdd0ade545880883a30de415b850b0a12074215bc37906e20dac2df836100fe038c2708c4d056e33342848c7d1a1a) (q (ReplayFast.packedGroup 6 0x4a1ebc3d7176d290e2f38a42953b175c54e475b8c1a1d6a0f7c5d703dd038e1e280e293ef18544fb48cf8c22233a0e8c60f03a127ee27289fa95a71174611474f8c1e1d3a477c5d711dd17b62eb85ec8587114c1614ab188ae316a548c431156107e630681f88e031854380489b8342226a519c5eb175128c63198c76938311745da4395872a2a42118c23119ed0ed60ca8a3280d70ed4035402b82e200aa4d9ccf5100d2596192855c86730fac2fb40e981d206f6306842d037a28ac3148171129e0ce412b42c98c1a1cc42a589290c52124c164816d02d22adc61485a8925318340fc854b0e8906ae569884c81d303a449881aa86470c8c27a84ed0fad0c8e42284ef0f950c7e19284b480530c7c014427d80ee07b449441ab904606ac191827d190e03a4609877512fe009449d8cc4915f20c4414882b0ff61eb441388af0f9124ee095821f02ca05840c3814484fb03a430888b50c861dd40bf896504fa09da191c8110646197440f48dd8916237420a4323835603a41918c1312762bdc40b881d155a2bf466b8c51104a204c3e38cfd09ea300249dc0e906462ab440b85f107fa204440a88250fc21fe402187aa880319443e043238c2222d432188cf0aee1cbc13b810f0646100225cc2230be509f6308864701d217cc321857504fa0c8e1bc8377008d09f6087827d082e10741918319092617040d784b88803105c20e8323063210044e041ab8356208a370c3c506c6179465342c386e20f8c1dd8a0b0c22273a0d5c1ab1a05074e4308ae110c21fbc3ea87b903a6210a0d5c0e91262344440a80e90356085410c821b1036205c62887e10f8e1eac1e480131826204a0d5cc351a2220540f380e91036314440887f903560ff4110822305861f843e38b5b102506ae4088817103a03a43d586e110260fe41ae81ab091a184445a8643119e042461346e187920aa41658287134a1f1c366821f120e24ec3f045dd87f20ff442087b705961b844d942c386ba177424280cd17ca0c3414882c283570d74246848501ee0494027804d035628c24b7c36315061a8c37589b312de1ff2688c0e90be5337e3d787b306c6329e543896e99370aa44554a1782da00f24b7c3630cea231415484e712de0bbc24d8563142d03b603180ed0115311e11185f696a3209c3d6807716a130ae27a87d2949718a4615862c93d71fbc3f387ed0fd227ac3f2497b94962202476c8ed0e0510664bd840180120de4341841c81d303a43068401085a28ac0fc86290e8e0ce607780f5053e106419c848a988b02a43324a478c1a1cc40fc874a880303a43068401085a28ac3148a47185705c44a7855c98430a6400d4c0987fe2c924e8c9d1070527564258b611811100607481bd8c1a10b451586290e960c941958cf9080101960b789d5037a019404549658c222592608c749000a315a600ca8712dd03a60748d04922f179448b4b7d85522eea525c86310aa21e44f5884493db222c2b4889293cf337c3df496592ca191a4b5c36b08520fbc1cb49658c862fbc4d148af85960d8c12c44c192d613023c0c9cf07711db6154884a8d5f059c0b481c28c4b0fe43564537800a22ba19bc08504420fdc3b642f391e61baa12cc9a5012e07dc31240eb855206fc039896481d303ac074836b08520fbc24283970b3601b2074c81d01d6147c12c852b09c2100c17980e907c60dc419b8a0b0d5a0b1c3c08815104614dc40d88a7102514de2ef86dd11d633f426040e9986a2ab440a853710ce224c3ce884910fa0d8c1e282cb195a0aa435784c10a861bac48380e9149914de4098aad102a30d464d853710fe217c6008c3a8a6f205440b82a908121b7447582cb11fa2092179c0eb0a3e30d412c852b09c20bcc1b88a0b058e205441188130a6e206a4bec651105d14de1548c630a82102435786dd0ad623ac58042f38a6e0bca453c2a9188d0bce63182f28a47002405642f3907a219c426885f0a460bca074c0e907110cde1f1837112960ee402283368a6f0e8c5568c9b186a209467e881312de1bac61588148a4715ac434437b8ad6212a12dcc4510fd096630886430b2201b429180eb0c22190c2bb8563119e096c323851f0a56138461a8259194e09d4608878517a600142f287150e161d5416582a913d9096628f8c350ac6326c29584e106f6096440e437b985e158c41e8867109a217c179cd070a820aa41bd86ea84b330bc6288675119225bc409410586d610c439d40eb81d60c7408280b883f315542198628820b0c7417980eb863a18440fc810503f20c74410897d04b203ac29b8c930a4718441cc8595184107e618e882112fa0964075825b09c220746348c9b102e175c40a8c5103f20f1c4534259994e196c12c40eb93ce25f4291852f063a0dac308842908262df465c83990aee165407543998c220e6432449e7904225f42918a4b0a5e0c7412d85d71936208c6288a3d13cd03a6074802884b3184412c8647119e09d43be433788260cdc20e4cff90521f8c3cf87ac94e7207440f881314e6205a4e0c493138102e6308842d18b6300c68883791456191c05c8cff13453446216873a99ff0d1420a4cf190c215944314ce18aca2b425f7c04f17dd316e2168c0f0e7526fe1a483450546012a1ccc429137d0416214891b163a0c14082836b0852246c1f68c5b0731100601c83310801) (ReplayFast.packedGroup 6 0x4a43ab849f0802051c0bb89630b42153c4fb44018c2a29d406e854d163200f41ad898b12c50a9e0bb85a6825311440e9408d806a116422a829703a6147c4d08615097200940958043030e258c094842f01ba0a9c120823d033a17c4046847b01fd0a9e0e98297006a147c25c80250256111c25c840113420a9a200c85b10d2203c3fb87a30f810a9e15384010ec7194441444018d261004328882a880310043d687a30fc510065d484008d2719443fd42a7906e203413288d6806b0a5c0e9851f054e00d4028835704fe309c3498451053e10ac2178c391a82121a349c3570a3e12e414f842f187215340c48ae4853f18542458bdf024a105c07a8ade806b074c153829713420a7c22886930eae00d4215842f18721d646a04035812200d4510812d1852012201aca4104960d6c01a47578efa2f4c38a86630f0a25143868c8d12e51a4e228849f8a3e121e11285f288a3147c18fc3fd0be10a7e28f8615097200940958043030e258c094842f01ba0a7a094c1870a3e153401e8c470252250c0af40438efa261c5e98663023a2514386804316dd0a9e28f804f009a17c418f8585085e11fc2a6859e852f074c28f80111a6217c41e18297088e115422c82a704d21144035c06b15f911460cc86150d26121a153c66308a2047214bc1d31a62004428f8a89093e01441ab8bdd068a2374215842f187215342d48167156e0a9c14b82bc893f074c4d08a890a3e17c41e18d310022161c24f8269023a2ab46608334893f18546138487015e2bf2228cbd30e2a1e1468a8972866b219c42c88850f3a212465687db0f7e0d8c16584f5003a23f426087530de20cd422886bb00ad074e2f581d301c7038c3b141d3936e321c6a184470eae074c67b86150c5214ec6a88b77196e127c6a58d4d122e31c26a8c3fd0d2e353e29a85f083a7321c6a184470eae2ddc67b845908aa18543168629002209441268b45064a0cac24e8bbf15f60f0c6a48d331a9635340e9882909a7195c42a41d389a6074c43b4d4d90c6195c4154d4b908a195c4134d498332086450886c303bd33de67b8c868eaf221c425888d09da1d5a67bc61519ee18b26a3c6970a69351632787ba9a8704346434d41825a28a269fc64f056d307644388691096245c43f448783320e4c2498487183934365e5880e999b219c44288490f7e1f6c143880c863f037c30a8d0d082e0f0466685bb063d34f61118ae89513037c30a826b1511043630a842d145604341288b450656235424584851a1a0ff409243398a620ce25b6c7690b8223045dc478f8fee284c3fa46738f1e19ca0f6c7f5101a07b43df4b2d814e086c5b68b2c826f061c09b81629a6f221469b887c9443065430a8a2114cd34ee3fa8837096620321bdc5a90b3e05e40c5405b9082210c1bd87cb00b61ff269cc85910fa21241548c409a6f139c4734b5196a220ba35ec87d1092139c35e4d358a821fb23c5c37107720eec022878a8673088c19c412b8a4e087c09548f191e21b0c49c4bff84322ffa699c32311021f5428388429a6308645654d2f86160a5c4bc49a9833209a44d44d2d90621f8c1bf87c89a5707a40f887c29a5307a40e54d2789de232a692c8cb0fad1e2e3c5841c9a470dc41dc80450825097e0b8825e858b0cbc1624d218332029c10d866496db1b0c0f0446587d60dc45b680a700be119439283bc9a3f139c0754d1d8f2e233c5e9846b8c2a11aa3bcc779047d346e4758c2289930d8c2644d19806e04b41534d158ad613d42694a3789da2fda45dc527043e28da3a6c719000e1d244a2874d1175344612289cc88d711ac683c2710c8d33f63988cf783f22d1267ac6150f2e233c474866308d6191a508c199142133b649288cc821b1854086862899d309bc138853699c309bc138877c91d309bc4744bcb99d22032564cac910b51d8e3f0881101d2115c412876318fa33d23b1cced104905161fc8762825704ac0b2816102ea0512571c6eb148515a63e48c230ff50b260aa812e81c720745718457088e205c412881503422044679860d085a18a4316817104ae03d45e5881301c61b4446482c9103e15a467042c98a762054164881b19fa245a5e5c825179633d632b881e99e72044676c65110453386276802c97970fe45e54cc5907227343e04cc199820472623c187188d08763e0821d101d29ce5068a728e2b001400387149967088c5654ca78a622bc263bc7fd0dc22012164c51f059217c2630c52d0971316e29583ff0be1311e29685a095c703a441046218baa18821c3c3fb06ba2b8a03cc079070d235e30288d685df1794177437f8baa0dfa007c5d5001d2f962738be48c37139c30d4ba18b8a2e82622c4e7005930a630a8c60984f18545ca4c2389de33825eac5d517a90f5e2e483d6946b066c51a4b8d971a16245b34c018a620ffc62341ed83da1e7a0c7c613031d235e61788d685df0f141774ba58bae2e92370c5d10dc12fde2f28c0086ff179c1bf400f8bd2003a1e8c5d707a11cce2e9873284b317a412c4be58bca32ca5dbcc2f1a0d2ed666b8cec8c37172c30d410189d2040239ec3ef0e7909f62ea827c975b066c62248cb83fa232a5d4c36317ed2e862f38bac958b00ec56249f38b9a27ca021c5e9008527362ea89cc922f174448b4b5b8c262e8203fc61500fd2c6601d8b1895fb0ddc6794ae187a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af444942a183a6268404780af006a010c12e809b02ee050c2708c3509a214ec5f5825f05c6111c1504335910e216c5b08ccb109621fc33782211a3d0b8e0ca861505c61c0411e8a6702de30e4242848b05df0ff45ef42e3948208bc01583250829097e4498cad0d25050e56e85a1148227dc38080370819026e61a809b14820d6c0a1844704be0b862708b0685432c14443885b10d2212c30d887e84bf026c520835b12fe19bc61a8587155a0bbc2d3859f088e06145f58c39177e0f0c19a816380b62c144cb80dd985621da057c08f0086074c4d080350c2a02bc0bf817d02c60d32057c08f0086074c4d08035186a02bc22380dd04d205dc69c849f04be1384582425f934234e42238c350b4e19445828831135e1f2206ec0af088e010c0e989a1006a30d406e834f08f217c427082a1006a111c02181d3134230d4008854f160a221c434884b0fba227c3e040dd815e111c047805105c6010c0e989a1006a30d412f84e101ba0a8669c8b05093d03764d08615033200440358ca115f607940ba8237047e03742d2425f8c2a169c2cf818517d6158412f8325065e08dc38085bd0b7e323a0b1c19900221de40f240af811e010c0e989a1006a058c27080af04d234e4134849f0ec625f432882a0815f058c270808f0086074c0a1859d015e2622150c8310f921f8c1bf87fa815f074c4d08c65006a309c047804d008630d430a81990022153c0578afd0726125c15082370826090420f839110b6332c1704391955a060420087210dda0e444298ad51515100646b861e87232a8c37688a71875060632888268287013430a829f187206142d28181005608dc0cc814282c7023c02181d3134200d40b1834d9a72127c200876312fa265c3288d2c85df01342d38177030a30e414f4163809a268430a8199002209a461380af03ca05d411b823f0b42037606e825e811f010c01a81d3134218542438391011e065412e82ef0b2a058c13f829f0856102a177c1d3006a010c047825d1342121c1c882ef06b60d5c6618a41032a185406f823c85df065430a834d04fe309c177829f0b4a10ac2178c39081b05bc514434d832a013c1a6810909161234215842f07fa17bc3ac847c869b037c0ca8acc84bb065430a8011042a109c5b6408f84ba023c1a6816304fd0d360e989a1006a010c2438391011e165430a819900222a242ee834511ba10ac2178419024a02bc24685ef0cc90b864ea887e811f097413081d3134200d40218487155a0b8469c827f093e0424047848d07fa1032047c043006a074c4d0848705c234e424f825d04fe0424089804f04c2009c556835b069a10bc23f8759011e0344206c651115d0d3606f861507810b8630a819900222a242ee8357069a16940c58169006e0b821a6c35713422a2400881990c2a2fac12f82e1824a08f4245840f081a0d341c9829d05c1235e2a0897c88f711ec5b7449f90b6212c41c887f101e1fdc3ee82451a5627d214fc29f07fa121223dc9730efa1e14465894484bb010c01a81d31342097469c8c83134211ec69c405b80b6209a12ecc2703320044544825c890f115422c8cc28723010c0e984870eea127c13f804f01be16140ca861517ba0d6c1c8449f83a6121c4bf8775032a010c01a89a10c2a309c177849f02c61d5c1ab829f163230e224fc19515ba1684520856117d605bc533448780860c7c24381d3134200d4021831f0a9e2a242ee835717ba158c23d849f10b5153e433885910fa21243fa87db0a9e1efa469c829106220ac4138917105d1a4e4338859110a21f448b88488bbb1c344b9853717a61c543318b6f0a9f0d8c570425d815e097223dc651106220ac413882f13e620a2177c18b02d208da0b1c04f0b09049e4b9877d0a6e1e1408e894516de13a4465404383a6268429684b9004a010c22a84591986061c093821f0bf6058c23c817d0b4d049e0e989a10a5a12e4021845508b2330c0128035024d0bb62d3815f88f217c2093c18708b2115429685f108f2169c2d4894302be02360b781348087074c29684b9004a2bdc021804d030e023410f816302ca2fe40938c27009207b661c8c28811b074c0218187009a14b425c802515ee00d44d0808d028e2fe46238add02be05bc2b0408d83a6010c0c3804d00a214b425c802515ee00d44d085f10be6079c0468bdf03da0bb44a1891102be05bc61c42ed986a169c1a782ed105211ec42d42ed98ca0bb42a7888710d2212c43f82a909ce0bba2a7cc65155a0a5c0e6c36315061a8c01781cd012e1eb20f6c52d09722ab4623856318ca07b442d8893093f2c2c60e41ed852e07b4414847b8ca2216214bc82b0ca2219a0f6c2ed186a0d8c4ec869503da33fc132829685db200463b8806811b185404682ed005608ea176c6151886105a046c1870a5a185462385a9011a11fc469823a811b01340288615128608fc11b815f01ba2e4a021c1d31232074c29684b9004a2bdc4d0808d04fe010c1ab829f18720624572816f05d902360e9852d0c2a013c06f808d02121614228847b0916167c2d3816b187111ee1ad847f0781114629685f088031a4c40642978bfe0a5c3288830852f0f0c2ee896f19bd04a643388590fea09f43df408d81be013c29684b915ee185461380b10b0a04642f88481090633e41e083250b3d00d60e9851f052e00d422a8459011a) (ReplayFast.packedGroup 6 0xa6457a44698af6190a232c4950b8110ce2b786428857146c2f9442784e631d220ec72f0c8d10661fb8d3c85e70bcc5214417800a001c005441580fa0e721c5c3f307150e4e1b58611072611a432183450852104a207c3f70d2d10362a08760880320c43d6882b104e1f2419087fa87270dac308842912d6115c36f43918eb62a421bfc36b08621e6c316875b11be0e7a1b8c3f30a6217c21a6c61108d2256219ac52511f10c8616585e50641049e28981268643290c0fb89fc862b0b7407442ef8cf22cc4097803b05790bb609d821912ba2b0a150c81f04bb19744114239811e0a64074423197721da2113c81518a2204c5be881a82c7205c40a8c510ff208e43d5409b813620a2063c02908d600a402280c70a261e5c46781278ade2cea086c2210ecd03761378c74818f00a430a804508ae22d44ac810d02c500a630a80450052024424a80c701be045c11840c781ba011412e85130122124424a802908a6115434081270eea304c02182dd0ae604f426e4023892216ec16a83e71a5e0ef42fb80c700450376022802904ba144c0af80dd184e097402280911836125438f82270ea109fe13f823e84bb011404885bd0c2a0974070823d190e18542168b45053f235424e425d892a0c82118cbc3008d08a65b0825e83db20dc132880c81230114014809108b2144c0e682a703da309c00c41ed8a260734003857302d60bb20e6c3470696135a048c045190e0a841148045190e0a8404880290c2a0e4c0e6804d008e160c11881ed185908c630a8c87005202440e680450542011c12e81ed85322dc42198b4517f50756446887f09f2212a0e6c04505422da42848615085a28ac5a28231062a106a0b5c17902ea136208cc4730be102460148615008a014433d83470696135c28d8ca9023100a602280291a86144c2f9810d092a16ec0b580910092011c660874282d7144c30a804f00a2012c2b88357172a2f7413f81d503ae2842014c0450052350c289857106ae023c2d3859f02d630e4245848505de10520c8c85518aa061643c87bb0fae2b844224119872604fa058ca01109900a60228d430a260b0c048801903da0a7c058807f053200a2058c513030a0d044d54029808a350c28982c301220a7c19a810d0c2a09f466b8c650806135c07484db0ae6037c2e08199027e17cc2f88ac118c2079c2408029016204641308191052e194441481cd0ff50d0623f85f0866b301450540299126203441b826500510b8e2b3884485c32d4c43f40918c2a03840488cd10eb10b0e1bb837900310a9e07486c311b61362150c379033a2da200cc0190036136a14fc6150826105c06f8c2101d109f60ca85c084bf216c42587f70fba1f04570887e84bb136c26b817d0b0508a61bb85088253086457340e989b6250c26b408f868a0d0426b406d89b20d2426d4045808a115c07488b504e2184432188db021a023c1fc85f10bea149429581d306aa12142468559085e01b409280cd060d023e022845701d2043430886430ac622d4138826f0586023c0948cf5119e347438a85370f0a261c2a089168253011422b80e9021a023c30886430ac622d413882c31aa204a4138826f0e2a23a40038537000a1e144c38bd30016151c48b4129868a0cfc63988dd11a61a4c20f865d12f5023e022845701d2043445a82c3011e08a4467851f063e04a2047c04508ae03a445a827104da09bc3088643058608cc012812b0eae0d1419f88dd011e10ac2178c3906f23502119c22111c908a6022845701d2043445a86110c860b0c11483fd02520d14654808f883a0384119808f0b8104a6138826f04c22dbc4748ce10e9a261c5e981290e1908a622b810d116a184432185f11926074c6548345083a038404789be83a709c40b1c26f19c2001c002874082870cec246412781c61d246a440e3843226a2057c88d10721974449405f8042088c62b4045806a114c074810d190e1854229837107c60eec5058ab30be217d469180450a3e14b461c841d00be1e2c062848d06ae166c2ce87250452170202fc61508a60dc45058ab3008a10741f1805f08ca1c945ef8357091900d62f580e3006a0fe44a080ae81bb051c153827e815f02bc6438615085a093431640af806a050c0b180af01ba321c30a842d0c5a18a40938b45045e0c9464c841a81bb058c0a18261006a100c06e80290322074c67382451425090e4428893111634ec3ed89ed0d4e13bc49f419190b621a441c880f0fee1f04094c24504f900a6433885911261e7441b880d0fea1efc09489150792090c351890713ce00a45da4143806a06440a141d3983e343456481291a8a34fc13e8a128323321c0e981630c2a00d4216862d1802093c2be81911311074e01a81d3028504a641b82650251074e0b180af006a321c093c10d1802115422c812682c700d40088143990e037630a83f9085a18b41288b4506b22efa057ccfd190d026e41587fb0f5a0d8c11c408f8926012a01ac5eb006a038a02dc99701ba2102021c45508b2177201ac1d31342185401a8c350086023c02680af032a097402d817f02f208dc520835b08560a7c22382e1186a25fc2d4866f0a76058c12f405b83a600d402180af04ba065404789a1186a026c0bb814309c20a841ad8a4105c60cd44be805b0ec6239c36e88eb160a194431a8831005a20aa171c859110a)) (q (ReplayFast.packedGroup 6 0x26943e740ff8ffe20143e287fd1006140458740ed885e03fa06dcac1102a1fe440d8813102e1f1c6288cc700e314041548a608077144c0488775147624c42f883f901b601c4076856f0ac617cc0dc81af036a0fbc1e1897f0262163401d86af02de16d42dd86830b522e340af847f18ca104c06c811f021e070c40d88130f8e208c28082a9121e108c40c410f847a08dc0878146823f098411b84be81db137409f813102ea05bc2d040db85ba2ec402880da80e3144c2f883ef07f20f0c51d8775126225fc048858d0b6a16ec2de8b8d186a156c06380d90b262b04632840b0ac615c42b980ed047e09fc1308113008e01c403981c3023e0c5435f88ff080e212c3ee887f085e140438f411f874e047a0e1cac10ffe213442d81ab109e1cd4088c6cf080d03b60768bdf038609e40158911022211c2205c4dd027e05d40bd8add0815164e289856f0f2e04fc26e455b8a261dd451d858d0b6a2e3445d856f0c86191426e846302f609da06cc0d90e4a213226ac7fb116a203a25fccdb1049120e589880c839f331c0e7442f9616224a203c63908960a5a1d3c86b0a8221ca1a8caa510b90c560d88389059f2124154887c823f217406c886b109e1f4408f883e851f0aa44f14279838609e4124828e8117022c0e182530e960a3e1ad837a811706dc04580fb0c61096640d88130f8e047e154850113c503fe61a884b1126037c42d87dd0d8e21fc280849b08461b94489899081b715c45ee40d98e4a156a048c5130be20fbc248879b0a2628ec3ba8351053617cc148899d035e17042fe84b50a9a152c29d81b503720b5c14c82cf058e079c2f883c30eba25fc24c81a1097e024426c856f0ae6164c18a811f074e185c06d80ff083e0364425889310721c8c684880f10d22d843e0801d134a025c36686d50e3a1a2c30f828f0179036656080d904b10e9e2178cf884b321cc0a4c651105903662b185fd0806185c06d823504c20a5c225836711ed02463cd851314761dd41a882cf12fe17c43ae8491053617cc148899d035e17042fe84b50a9a152c29d81b503720b1c0f383c30932068425f813f09aa05ec453815f08fe120c32480ff1582036445d809102920a5c1d38803109e1f44416883f0f6a1c941328258874f112c1b383a70d9a1b5435986ab080e22f446787ff08462032467c265039e194455348bd906e108c41441499096224c41c88750e463424407885b10d22d843e0801d0846269436686d10e3a1a4430f828d029122ee6798824916b194440648af8f56204c40b87c718a209623cdc4910a2600640cb88bb0f361dd42f8835107f22ec416e88a7027e01b2453c16b13550d46248835109ad227e26b85710a8d1e6e28989308f171d6c4b4804f048d121e3078439090d1d663ac82468d3b0da434e40ad87ba19c4056875a856f0adc41987f11a5220223adc3dd06d21d6a3b6c3dd06d20dc459b85f5081e149c28d821f043219c4056875b97562382056c3dd06d202b43acc04f022a25a45c840ad848e02b41cd800908820afa338c369073a0224030800911c233ec1de441587ee0dbc20a45498a9219c23abc38900ee31843e04751848a2fcc44947418c1e18ac314824f0b111cbe0398768811f023c18c431d81720c72392c36506c6217238fc87f16c2216c06f8ccb13c51c16314832b091d1c0619f834b0919035e043822107ee2bbc06b46df864221a235ec1f111b22b42349c565110d18461b288748b4f18ac314846b887a1d2a22bc029104910ce276896087bf0f7c45043c183fe09142118704869b243450280f90e8d08be41583c71051037e42d876d10fd02e605c861108ae037c02280c7037a10cc68240b988d60f0405c88cf111102e62c383c108d62e141a68457045e02e2235c3c10b4e2a6c23588208ccb1eac31087e08783199440885a70782199434988cf138d1a4e235877c8ccb196c1e0c3c110460f042d3846b130e233c5f343c18782169c22b86930cca10b4558822f130a1602349c3c108ae0d345118005000e002c337c65f0ef9199605c8bf5149d08be22b86110c8e10b45588345189608bc51543c188ae1844323842d021e317c46a83c08b4f115c332866f111215dc2d386488cdf19bc2c38be68cdf115c3088ab102fe191a332c6650cde19e632d88108cdf184422b84690cca19bc33c85771562208a33cc4570172222a337c6650c22115c23485870172208a332c61108ae09bc3234663925e05fc32146358aee32d228ec51d10c50c5600383148c37146c51d45f78bd228e2285c6d30755135e248850b09ad177642a899306a609d433145bf916624222d3c26f104116762488a2c8b37251c2bec813094a206a2b0c49116ad153e0638a4e8a8f143424880e889fb1d3452741e383ce078c58f41898312210c27e88768a3b17a440444d184821c0a24fc49f1086140c440449d842e008409b439980422bfa1c9c02b153d0d5e44d88990fe507ee67781fb0f4d0c5e24a804882bb14740ae41058596205a06fc61106d6115c2148413123604141c98be7093a037c1ad8357063222f41cc8577062e043c323449f89d613c442240df8c22246c06f836b0852104c24e835b06ae0c6418b826f13291276308891b085231fc24583f117bd062627284f1108105960c4816502de168a243c74f0c59120624a804688fb21ec2a0888e88f3) (ReplayFast.packedGroup 6 0x251400d8015113e147c3c2827d16de24ec4b9897f0e1a0c8411d41b5896a12f42da85f3036a18aa13ec007000a006c44f80450f1a147c3aa81a104fa107c21187430a9626143188629129e16d415e84b484fb001c00287550036227c022878d06ca051c4a287850bce147c3be805f04fa1d0c2a58609053717542d989d10d3e0a9425a85b509a218aa13ec007000a1d5400d889f008a1e341b28147128a1e142f3851f0c061df412285d50b661a7c4e685f107fa1c3211dc93117a5052e0038005003600540a541478efa051c08e8a4f134219444c3423587ba1a720a5c3f904f9051e003800516b61b6a02fc147029608ec3868b2704761c3411a8417000a001c1e1814702961a745e9805f128a17a43be829b023a049c5bd85f10d2e26043c287150a3e25cc5b782cb0e1613142e986eb0de6251c33584a105d62f3214dc147053608ec386822104460f0c11a841700be254c23d429b84761c3411a8417028e052c02f83c3000e001400a874916fe034c0428c6108f508ee11a8417000a001c1e1814702961a745e9801b002a0f3413e8714846b08d411d87150b0e051c0a583c3000e001400a87490d3a2f4c1e6870d002203441108223128a2dbc4b985e905361d0c1c884390f1a0d9c16e85b70c521d1c38582f18c1213ea16ec439040a0e5c0658baf17f908ee11d8987053719743be42998db6071c3a6423b8b0e051c0a583c3000e001400d80150e920a64305823b121a08f439e8b450e96034412b42998786052c0a383910b0e08d400380050be21d2400d83db08e210e41828b1d072e0e842db80cb0e7909fe1b384fa846b051c1e185f48297051c1e18007000a00543aa823517a60f24386814b046630420a5c005000e005400d83c3028e1d5411a8bd3078a1c5413e800b07921c3402f81e70442088c3be8b6f12e617540c1827f0a4a1c2c0a5868f128e25341c0427f828e001c0028755046a2f4c00a801b07860f1438a8b4f12f109f62958bce84f3002c12cc6570ef908d600283c3000e282422e89c10efa330432b823481a3020c09180d0847b243421c8171140908ee1ac8af8828f00140038147001619bc54d420588720e6a0a3ca9b0786001c00281470eaa0f1c12c414795360f0c003800500361d240a3892d0479051e0a38a9b063a0f0c00380050036005410282790476314a13cc35d060d08161e18007000a081438683cf04b308ec5e942058f0a0f0c0038005002a1d2412c820506d20e3c62980d102461df44aa84710cb61d0c1848a0484b310e466e4205854a0f0c0038005161a2dbc2e4825918a61484297870b12e6081454b86e70d3e1df452781a5048a26143a142598786001c002823a828f2a6c0a38007000a314c1e1823b941208ec4e041478786001c002801b04f9017e1e18007000a006c00a84e104f21e1402f8a9b09e213ac12c405f84f21e1427083c3000e001400d80150e92051c00584e309da13bc29b87150e0e0c2c1868bff057204ac3aa805f0e1a0f245e9815f1411051e0a387150786001c002801b09c209f600a8bce828f09e43c284e10786001c002801509ea139c3838537028e24ec1e181471a7a30c213cc4e10786001c00282790be21caa13cc0050e321d24003801b0786138413c8bd3002a314c11e83c70616002c3aa84f7057214da13cc58f09b5096620b8bcf0e2908f6003800500360054629835d0a2a0c3211dc005000e194c3268235882e073e3a189a10db5070e00e8bcc83730e741968a06822b08ec2dc823481d30edc08a80e8835b12445958a6909b500660d682d9027614442488a35003106be408865f0cb6207c5c6882283032bfc0278b1702f71214246817581ee04920b5c4390f22237c318414784322ba209fc3130ada14e208fc36d05660e7c01584ba822315fc118410f86ca03fe41180c710e503b6240831700962cea045c5130ee901fe5b385b90c62154c184808700a501c60ca860f130a09343158bc7061100ee048851312fe24c451d85f10be60f0c1fc83ef00760024038807f171a268463e85b901b2022c40a853b0aa6188c029807304b101fe28989310eea28ec01d849501fe163414d85f107de0fe41e1809100fe209406380ed04f903fe289856f09b204fc0bd88a702be192206dcb610172036203fc5130be20fbc3ba807f018e1fe428985f107de1dd451d803b092a01fc063897f12620fe431984bf0b1a0b1c457407f8122144c4bf89310eea28ec2f883f907de00ec24a858d058e03643198ac10c0a30d403880090be6079c26a807f0ac6136409f816b15ba16845f58a29097e2f6c0e7407f8786036403f86331582181461a810f01b626c4417884110d603fc132811081b7060406d86cd052e03fe4d28b7308961ed206dc2a9128e241c4c88423074e128a03fc8490f7e1f6c406885910ce21f4167801d134a140435a82f080e300ec2898775147612542c682d705320a6c163897f126217cc2f883ef07f20f0c04881b5035e06e409885c10d5e05bc2fe85a10b52158c2b78573069e057c23f8ac10c62036c03f80d901da01c442487bf0fb6203442c886710fa0b3c04b811e80e3036461a8ac1078603fc0878071136220bc3db884110d6112c13288f51349043e4148265038501c6087885d107e1f445528070823f1404530410f884606041548991121e1afc28089770f4a))) (q (q (ReplayFast.packedGroup 6 0x147c3ba42d38b0e182c5fa8635000a118c2ee4187830e067661a8293006e20520c3c15d19ae05860f4881482bb149c51d413788c60012089c19d008d027e2858708811b04ec28b8ac31736044c4ae8be3178a1374054809f011a2ec40128165026a0582046c13b0a2e13741698005030e04dc0ae82fb011a168a283c217180d042e2ca848f0216121227ec5d10942231438b85ed0022224227bc1e91049084e0f586a104260722275c2a50201137e32186450f2e045c00244db810603f41cd44d9968a11044c244d587ee088404280d289a314c460944bd806e209225dc3a3185e21e442088770f6e201416586e9012e19a2251c88d10fe14f438f4041833a0102240c8450c9e212214dc54b053511ee554862a88db256c236846f84e209bc002446d92b6191c63a846f000910c63da87a908621ee2235c86f10122204218c5e71829105e298892a88271d7c4d8406191c2313c1ce80610111102e1e48b9f169105060a081a287af227402340e9877a03a41dc43cf946621943de83cd108d0ed625b84b5025a0aec01e4087810e10ec1cd437586de0db4023437386e60dd4023438f935a11d41834065980a137c03286c287030de41bb804680cb045c549404b955201942ae40498b7a065c2844047808e012c02480048683216c3ee87c10fee080c3cf419f83d6067a18ec3fd12a50c562b9857100090c4e2258872861b2aac58d80d915061b340b1430b8f661f3c41e884d15c2217a064c0c900490c160e680e880ab0fec010805482eb05d424242f18a9625c2176c093123d0b7616e88c7127a268440842eb810a0fc410242dd8c26204214cc46f08da00120dbc52709220bb40cc881080ff06dc03f427d86ca112c54a427983d21fe212cc1e90c16252422e866317de08d666a8a7683d3183c3a08747087e094431641cf93421fe20e5c44b0e5906ce283869112e9052e42287bb18021f5a093c275000904762ca834081f72fbc3c48644813b174468f408185521eba01bc24d0c1e18b401b80810172014e2188028806f0934307862b0c5a0cc40788195006e00f46488063158900de01b80fb00a50206126860f0c5a065404e407b832a093411089bd037e031c040807b032a09343078b4d0f2503c6126860f0c5618b43a380f1192101c641387ad043e1f2400e821503ce026c3688691102204740388832823b209c283814c817b1174331405f940a11ac315400d8a220032003c60915050016003800500be1d0c36d801515361df432f89a1082d017e3be80150cb62a6a02ac35d0a5e0c3200dca9d141e0f5a00ac007000a0054005801b04b2047200dc0bd16de01542f880b90f1a006c3c283f907de072a02ac007000a0a640038005002a002c3be865d0e86182c00d84e1017a2dbc02a8bd301721e341b38785128a07a4527805f03661d542ea85650c1204e409341478da60ea202fc4e100aa2f4c3c6836700361e140028007002a002c3a0853b00be090412887470e16159430485d30ec2049e5fb87070a621c5205ec0b900360014003801500161d240d088f10efa19743a1860b0b02191413b89a7076a017e04e862c80371df402a8bd3046a17a40038005039e047400d85f107de0fe43aa81470e29006e0a581e7039e04740038005002a002c32e87430c1601545e982350bd202e43c683670036151c385805f0a3614642f789730e2a049c5b782330e1a1cf404b801d0eaa02f437284a4829701545e982350bd2073c08e8a7b0bea17cc1fc814a846b073c27e811c839f001c002801504f1072e00380050eaa175438a805517a60d9c00a800b0bca13b416589ca8237289c2b186bc817b1a2436980bd0752046c2238a76829702e43c684e10e2a001c0028755002a002c00d85470e1614f4471414781721e340028007002a002c00d85470e1614f430484f91779049e02a8bd30bd2001c002801b0a8e1c2c00a800b01721e341b382f080ab0f8c003800500361d241df845d0efa001c002811d0ed6005600a814b0e2900560038005039e330400a877d028e251400380050172049c3c682350f0a2f4c6178367059601543a1860b09e62d941208b6f03d208ec38584e70ba6072c386840f12e623b452141cb85ce269404b86d10daa23243558cbb14e2072a02ac01500aa14dc11dc51f0cf9015605c878d0c06049c3c28005000e005411a8bd305960d9c0a38c2f128a172c02a8707081e1c3454289a480ab049c3c28005000e005411a8bd3059602e43c68367028e30bc4a28a871485005602f8007000a1d5400a870b055208ec2708513008a1e341b28a63000e001400a870b0476144c3c2852d12e61d541548147128a01543a186db01ce01c45b7423b800e00143aa80150e1617441548147128a017c13e854f0f1a0d9416e87850bce08ec08e82eb17a60be44c3860308462742175c7550dc2180c0e7423b84fa153c3c68607000e001400a870b0eaa0aa42e882dd0f0a1b8411d42dd86ca051c4a2805f024e047448c85e30c0e2dbc2f9822313b21c3435f8b8084fb001c002827d0d6202e401486da84fb001c00281cf000e00143aa8365002a1c2c4b985010ba20aa402f842307061b14462827d11862dba13ec6c50d721afc4758007000a005438589730a021d541548147128a017c01d897f0f0a1c342f384c31686158c1a78bdc802b001c00282e7028e) (ReplayFast.packedGroup 6 0xd943f340438062010c2f981e70c160034035815f0fee21a43e0885b01be22ac3a8883882bf01ac021860d0be20f0c307800d02be2bdc3f0881102ee205c06c8819089627c43fc41778c162b04307860d0f661ed4225830c82bf01ac021860d01b200c400085fd001a056c0af85e10f621edc3d287af0a0229120afc00d0062010c30680d900d617c41e1860f0025056e18587e880271f8440a881b0f8e004c409406b808600c42f9860f042a00ec48c81cf0f56205c3e3881306422072021c0310cfa17c42f9815b057a2d9c4c2804307fa0034112806b01b6097c07ecbf505ae18d4093406b85f22092021c5f107c617c41fe85f3057a18b41208b6702b603f4006867d130a14ec021881b03ce204c17882fa808719f40ad82bd16ce17cc1128985001a06f4022806b0086057c0bb89aa85e3140417887eb0fd21f9c2f088e285f71e943e687cf19361f0a178c9f510290b263d687e315c220a2035c5f107c61a0433e815b01fa0c2415e862d01de2d9c4c28551001a06f4022804302be115403588a70836125418c415b82b617c415e898507c60fbc06c81bd08b2011422a815f062a2634002415b857a18b44c28af705e2327c63085f116ce09040ad83e707e62b04164415b857a18b44c28af705e2327c2f883c318c22d9c120800d02b60bec3fc85e305910bee00087f710b6037c662890b0ead0b2600082c882b703f415e862d130a2bdc5b388a30aa200341ba815a85e30af407e83090c5a03d4178415b873e0ccc0ad8a8085e30bc4488864285e304dc0af8abc85af305c09b8992859316cc34f87f90cca205215ec0fd0aa6003421a42938c8a045c2824279903a204c3af881484b3184442d425590c2112c43641558fbe20142e981a481fb18a431580fd02a906d616185c082ab17c421e803d02d211fc2d4400d8a3e152c00681b50b6a17cc314862b01fa05a401e832d06522adc0aa837a836b003428f854b096e059c0da82c90be500362a5851f0b52168400685730aee095449489b90e8a17f430781b50be617c40f3893107de11fc556800101b218c41208c330fc109562a5851f04aa16a2006c54b0a3e16a400682558b6a17c423f8628801b152c28f8ae50b4216a425a89b90e8a182c0da85f10b0a0bfc1f7847f001903a61f3851905aa22b41a580e88367247422e8c0f099a0efa078ca77007203dc50a40b38a821f4a040c0810f6102c621c86308003000405885c718d217543f980f1016506b612a847a8003000405885d10526024461a414592620f8c0eb852504b1000605885d50002335c0f487e080b3195c3f14001969e0af430d80b10b9a05143ed82bd109209e44338059000216b43ba85f312fe342c0d681e70f7e20dc16389a5003a06cc36842bd816217340a2827910ce016442488850eea342c4bf87bf004a0c8409587da84f324c402cc145016217344248233016217340a285270fb6138441b80590d1a23ac0a284e1016217342868885000216ac45c4059816217343df805900010676104801d036505160a289310a4e067410a81e7006e00041158279097e209432b8001016217442d58b390cce15a20cec6fd028905b656887fa828b00dc1158825006e205c01b85ad028a1384286852502da06742fa83c3103a204c0e5c2cb039506760a2816d0896149428680370002161c10a859682db291c0a9c03710310516523803712fe17c42f983f9028a112c40c41458002195c038411d8b4e067412a8746800302c42e685c70baa000444487f1111600dc40f4001800202c42e88c350526171c43d8091806e206a000c0b10b9a171c000888f19ae024428f811d156605141ae83f912fe28740c0411d816217344248cd70b8e223c04888850a3e0bec685897f0f7e009409587db064224c44334001800202c42e385d50fe62d3c05885d50b8e1fcc16b816c801b05b428f85f30a9616d425a84b70c1e18c44a782bd023a0a440a9800c82db152c31589a10a9618a407e851f129e095c3a2816d092626d455b42d78baa183c3f040018162171c00085b50c1e20840dac2f10a96147c68c82d68003152c285851f000206d2285c0b10b8e03c226bc197008d03c607888208457135c12982550e8e08aa26bc60b03390b5e2c4837b0c620d6c3a5422b8b122812097c12f10510676315862d0aae1622097c65f10a902c605885eb0166322411580f1102902c642b80b1033a215416b8cd7012230d208ec4910a26152c25b84b5003e00ec177812f052205b40b384d70c6204742d442d7833a215411ac9a11029067642b88290cba216440a803703d20a4a09bc461026d061e305801f12920f8c22e80bd08da256c0eb823482c3124459885f3044a2d2c0d682ef05ae32c2058c857033a21540c387cd10a616ac41481610ffe308c0f886f30d56142c0e4885b04c22054309892f016208cc14981e919ad058642b88290a22067442a81870cba2164305851502c20a4a28ac011042a1dd42d386250cda12bc29a41d78c1624bc1f1845d04ea17d428281d711b60efa288c19d10aa20a432b885a8a171f3459e87fe85a7147c2f8419d85a617c428f819c85a70f8c1694231975a064c118450984c2289a169c3f91076061c3e68853109a0b4c3ff832107fa1ec2169c045109e0f0c42681870f9a214c1fc883b09ea16b416581cb10b60b4c17dccd7186a)) (q (ReplayFast.packedGroup 6 0x144c40a83dd02d501ae4d0800d002601ac17880430a2613840758819103a205440b8b270f5602b441280d18c1603f2056c3cd039501fe1658be8801b041405681bd102e04140de82f110320414021852d001a14ac013807f015a0cdc0688447037a112c412860b0c8610e42c88628820b004c11a40ad80fe0da41a1407f8086144c0568037103a073c0568043006e14ac40980ad02662d943058037097e010c289806b05e214ac296807f020a100440b8af3059627143d5410598c61f1c0828127148501fe056807f026702b401b8013102902b6009806b05e2010c29585130a5a138405681bd000220ec42787cd10a61ffc3d887e70bce080c00e814d06221a3c0d5894d15060be43038340815b04cc00982f1008614ac289800d02be1fbc42188530ba602b4068825502a6221a0afc013102a1fe4021852d0f8e010c29588130086144c295800d015a056e3d58321102d04ce00980430a56144c296800d0fa6210443b8851100a1edc056832110bd049e0ad86ea80270df400080130c1604cc4d08127171a054a093c0130c1618d40af864706a6049a0afc0130c1618d409b41538c160be403582f10086144c27080d1088e190c2b18b6b102e2fdc40e4133934203ae021852b1025004e021852b00262684409401381d6054c0098133006e010c289852d07c617d40f387ab103a09943e340eb82a6004c099803701d62044021852d006e144c03581cf0f561f1c40e8287102d03ae1be800100d6010c289852d09c2003410a86ad032619b41e180eb04a604c20a9c233002504ce006809080270df403580430a5614b4006815302be2d7c0bb81330f6e2684009417782a6057c5af806b05e2010c289852d05e605dc3e887eb15c21ed2179c7ef0faa2b843dc4177801a010c295806b0a5a0df40a9815f16be097c30382a90002177c0bb87c30f4a0f4c03b8b9c82ef01ac1be815302be2d7c16481770f4e0824132c01d05520df4000810082ef2b844d087aa82bf054c1be806b05e2010c295852d09c200340bb815f0fee21fc41c87dd199e097c06f81fd09f905de43587d10fd62b8400887b482bf26840218513155a01ac1788817089620741be800105fd054e00680430a5a144c30c81530fde21dc154826482a7010c296800d0c32054c41787830f921fec3f182a901cd054e006804309c214b428982f102a6057c3f687d302ee20120afc0430a2614b400686190552057c3ef8265934231aa0afc15f046326843f0415f808614b469582a90a26318c1be800100d61384006861902be1f74303819f84ca30620afcd2b061600bc181415390d61f44401886d10ea20b40af87ea80d70bc4021852b0a2614b4270800d033e036417c825906520dec1d283af04620efc1b2880302a62994416806b02bf07c4185802e82a70efc1b28231008614ac178819f0a5a00340a9815e8463010c28982f1033e003429680d916be0bcc035821504610bce178819f01b22d7c17980430a560e94006837b0a5a0ca42708203077e239c481879e877f067c11a43af90da0d9442943a5907e0d9441d437b90d60d9442843298fa20d943e642f38f620d943da419f85e62c9c021852b0a26067c1ee86ad02d719c43ad80a9015610e43c8816b145e2e9a0cfc1bd05e2067a179c1bd06c20bc4021852b0a5a009c28984e1001a0ca41fb8343102e0cdc1b380d110d620fc3e887eb100621b41d281eb05e50d0e1fb8043001a29942fa80d1088e23840dd80c307360e742208b968653010c2958513001a14b40de82f1057a205c056807f87ba17d4006843900fe1e4215ec367057a20fa18cc80106ce200a186c86906ce21d20adcb6b1505034602185130a5a138400680d105f2056c3f687d3100a20bc43b8177919621fa0adc0430a26056c4d0881c82b7010c270852d0a2614ac06882f902b618640bb830d06321e0c3e487fb1022039c0de8c968633034417c8177061a073c021852d13ca144c06882f918c614ac0068619120220940de80df06050c36021852d0a26318c3fb87df0fc6099469581c882ef010c28980d105f2318c27086a7119205dc3fb8cbd098505de02184e10a5a144c29580d105f2056c18685d30d4e232434886a3128e1f243fd8a4303d605dc0a6430d8d4625344a3800d0086138429685130a56034417c815b18c6279418687c502aa1a84120853b0dee1fe2186c6a50e4e0be417880430a5a138418587d10fba09943038cc88617174c35388c90d221a8c4a38a43179a05de1748a9682b71f943e588270ffa210c465884a81a3010c295830b037a204c18581bd001a206c18581bd102e0c2c0de80430a26207418581bd0ff2010c29685130a56009c1788c2f02b60c2c1fb81bd01a20b2c52187c681a305dc46487290de21b4c16583af012610e4068830916d6281433a84bf104a174c65e86388617268417880d90002010c2898c2f0a56205440b8813103a0bfe1e282cb16d61bea178c0430a260d0c022415b808614b4112815b0be908162798439193a08120adc0430a56144c296800d07de03644d0881310360bc40ad87ab05f7207419087c685e31f7c3e287ff0f522b843fe415f82be200a15ec7d10f6a200c190886c837b183c26c84f2808717c41f78042833f205c0bbc3671031010e2f883fd0be20f8c021415f90d620fc3e887eb0f6a067c427406b8fd6) (ReplayFast.packedGroup 6 0x1b456d40898472132c05083bc80db0dcc1f5806d047202841de84cb0be101b6111884507d623ec4cc888d10660fac328888b06e601b44378b89018a252a036c019111a20cc328888b103e23ec43c860f0e82143c29d82d916422d144718c2510a900662eb8889111a177c2f085e31102218c404801900cb0dcc10d83eb166a228416d806d022e01942de8b2c80db15fc602406587d6228416d8b35022e2cb446d819b00c9006644685e31012178443185df1102175c444801901120dcc0c284910a1a01b4135881e80db0a9c03681cd03b60bd2044c88d0bc620242f088630bae22241f186ac803322342f088630bae22241f18019011222342f188090bc2218c2ef88810bae22240548373030a0ee41de84910a1a0c12054c90512ce08540c9850d0221006644685e31012177c44085d7111204f400c8967099e068a00cc7bb015222342ef88810bae22240c2850d003106162eb8889111a178443180230fe2022442a85e31012177c44085b101da061200cc5e31012178443185df1102124400c8b30827b22342f088630bae0f8c44440a9911a177c44085e110c60b6404485e31012008c2eb8889054a0b041168491003202a41d9893905dd02a60448855004621141e9888d0bc620242ef88810bae22242d885ab0952259c0f387f100ee2e3c3cf4089911a178443185df1102175c4448089172209940548c04811322342ef888104ca02a411c85d711121784431836907ba178c40480890cf60b6c1de81d90be902ae10188f314bd022644682650152175c44485df11021784431836907ba178c4048c05077a02ac2eb8889111a178443185df1102099428688790a361f5c2f188090152070c002813d03461fc42d58369180a0f7c3dd820309c20f7404482a509421b9c34f81a900e606944198791048a222a0e1c23906d2045c002817f00c902a62eb88890bbe220428688790a361f5c27085e110c60da41ee85e31012008c42280a903360ef42678a5b03c21fc40f3821b11e620cc3dd868f0385099644685e110c6175c59b888880c3045c15340238bae2224030888d0bbe17842f1888110c6202428c83e705aa008c1ed8369015208e40744061850e22042f2886304ca175c44482871102179443183e70bce20241b4845d126200443568060850f175c44483f90bae2c8c44440238bae22242f1802317fe2022132c2650bae22241f38b591102179c2f888090a4a075c63942658bae22241f385f1082e138429287d710f221542eb888904ca218c28e85e5110214643ba87f113861eec10d85f884cb175c44483e716b222042f385f51012085410d87f113861eea011c5d71112177c2f0888110c61464011837301d100a64378029103d094e43f85cb1125018e0318046826b146c09a41f987ee073e111838481d303a44ab40ed8a360864563802501d904d610c80ed8dfe26ec0b38134811f02e4014804919e6023a075c2190709023e05c8456809310b400680eb008a02e4014860d00920ff447d8981149501c6446800103aa21fc06f8bd0809303b400480eb008a183431480490a1a12440fc8747011e0992024c0eb008a007c00680eb008a02e407680090052183452580490c360de4314862d02e2259465287690e76111c6808071103e06d632b882481db03ac022823901da02e4014860d039e143412986590369094e0758045039e03b4286823904a5099607580450a1a094e30682c3083603bc39841cf817203ac014860d001a073c5254239892a011a0e7c00d0c1a073c01c8aa90c5d073e07680eb008a02e4014860d0cb2011c1bb846481db1834314800d01d6011430680b9064a03b4286855d02e218b2076c1cf08f203b404741cf868a160c341804d062e08e2075ca530c1a014a020c0410172327c63285fd00a702e402980c7072218b41fb8b45053e0dfa020c5fd16d6073c0758041022a094c63a813684ab088c215425396d617f40e780eb00820454092c26f026d0456323895908d203f6138800481d7180407540418bfa073c0068b6b00d203f401b860910da1fac401882d0aca010400981e9081e21ac2d787d080832dac0e78609105a17f40068069100621b407e8041109e094c0f4800d00d2200c01b87eb0e82094455487b5024a191c4a48447162221743d18241022904963da80370fd60984138826f024a0014606833f0e02003c1f1885c808318242fe800d16d6073c03480fd10da200c2b2804084a330046a84235815a110c2ab899e80832dac01b80fd0c1221b43f5882d008208d43e840418c1217f4020884f081e004a020cb6b0c1221b407e81e9118221ac020853d10ba245c268883e80d3066413684670c8a0d2c6018a8f151a08fc128806901c9094e30487d10aca180443980370fd608d62d781e910d5073e302860910e906f62f3800d10661fc443787d71a56001c46586a30dd622340e484c30c1629ba0d5c001001a179c699892282ef04e43e14175801a0044404416b926200340c381450a6904163df8859020a21220afc0f102a71c0419f8174826703c4093c10914ed02fe05f8425117e1a12082c7f50fb62b8443e40f194ee03c409240fd8c1221ba075c60910e502b63078b408083183c020406b854a2cc2021c8390bc220aa009c73d001b0034009806b008600dc35683dd1029010e4d0800d00d62d7c00980430a56)))) (q (q (q (ReplayFast.packedGroup 6 0x207c05c8819047200ac5d98505026e117413988170ff20d9c025841f08720464000881502c6007c298881d02721f1a0b1c499102615f415483c503ae1b92025c02b1766141409b827308ba111c30582930932003440f8a4b0c5a1d2c1198bd70026058c38288150d9a0fe42cd402b801a207c29e84990c16158c0ed8aa90056292c316874b04660cac0098bbf102a0fe41f18bf11026205c2458917026e190463a881c8057076c24c800d0c16107c21a8331087200ac0b78001102a061c3f08233144a012c3d587f901f6087c0b5801f041905ae24c800d103e204c2be816b05520f4c372881703af244c52641878872003440f853d0932182c11c81d7030e1fe20ebc439102a107c24c800d03ae207a0edc499001a207c30586290b4e107c21c87e1102a076c3fc81d78022075c3d5881714321b1446288cd0afa329c3e341db8c1618a421c800d103e14f424c8239038e061e07d820d030e007c55d881309f2076a106c0b9103220541b28001103e14f424c8239103a16044d185e70272138c05e86470f8e076c2988118803702e440c860b0f5608340d787e101a21fe413288150872243411e8a05129e095c07c854b16d603d43c8881b167e205c66383c307da0d9c01188130f8e006c109881c84cb182c0d787e10f5608343d58077017220641b28b6b1749095632f881e84732dac05c8c9e845b04dc32342279262205c0068823017220642f8803107de0ff440988150f56089c48c803b05f5089e1e087e08427182c51185170ade24cc07d829308ba04dc03086c3157a125426e835d176107b66798a490cae003440f41e386be0cec22d81ba83c30f9459a41db8002089a0ecc5d3186d02fe2e98a3e80d302e4034407580ea02fa014c3a3005101fe2f2807e830f00340c341c38a020c2a0dec019056d051600681448337179c109419783c622620c7c381197d061621c895480fb10e41a64035817200d2023c07d008d0386070804680df01bc02340e58336011a004c00901c905d645e882c82c3054c282414b8fea2164433880d001e1efa0a3c00b0f7504f606c8873101a216420887bf10ce1aa404b83c90896051a08bc1ed112503a641683651051005614c8d070029039e039809301a5035e6668836805330bc4d9864b0752277404b87ae8047175c27f85c51149002e1fe802300162154014804510de0d9400088810be22c9434b898109c206f440440238be2002c42a8023108a035c431802911020b2c2f28c8709c2011443780e9000208cc3f880e70d461bac08b8b251011045e4198881103e2424263826115ad039e2f28a1a81af321c5af880900162154014804510de0d940008023108a220422e83730d2e0ee43eb82c70279002e419800b10de02e444680e70ca2222a005c00b01870fdc2f8400b822e223406180290046103c29a84ad0962129c06182b30576103c3eb8b271012035c3f883f700462114014888116ba222c2e7800b071a29740a58969029a218c22e83b8829b0b2c1b3813c829711840a58613103d052e07d818f0c8d002e1fb85f50046046c065839b06de002a09ec5e7000e2b8a08dc489091e11841af41179066035c3f88b2710120fdc014869709c2349444040c38186222c073c40f07ee008c014881f0c1e08d46a740c3882a0fdc061807301cd030e20a83f701ce035c3f885cf164e202420787d703d600a444080230646179c1fb8c3d0bea20cc0618245034e1a6c34a88c91166207c484861304c219142b184c7058e30fc4c7886281d3222c3018a51017221ba06bc221014102d6042822107ee009c06b8a7d09aa041c0748a65016a0cdc0cb82bb17da285c0e040e989aa08841fb8a7d020e105431f80b481cf0e741b6800a80f707ac27488f280db07ac274814c8047300441987d7103e039c40480e900462d8c43c8029110213a413082890235008e03d80e7101220cc01182330fe2173c122806c81d320cc08b807a81cf207c03d821b190a02a630986c104da191c513846308c2250a03dc88b02ea222c03d886306721f5c41981fd0342008c1ff802911021e5460485f50be22d8c40484e110f2207c2e9860f01ce014c152886f037a0d841b2885511e62c5437580c3098a0b1c4c7407b91160ffc0148881074601ec3f880a9000231540228c01181220242f884e1037902a65938b6310f2174c0d083ff05ce00a444080b7101230040a5839109d221bc1b381bc80db1c0c2df8694805303a403688630152086c59380cf0ece000442a8c5510f221141e282a9027a222c0b08383084600a20b0c0a90436033c43c8b2710aa1d9c42283fd0bf6138414286c4827b0584054c0e9111a00640368863106602a443c88e5044608843f8865111162d2c4cc881f0c1e174c029874110de14ec0208367147d045e328888c81d3010403680e9111609545a580270222045c419860b10c602e44378367027a14ec3158241002214744048c3702eb1fc403dc07b103d04f6074888b027a05860e38174827b01b412a8b4b004e044408b899910f2218c05c886f06ce147451f411790f200042e98b27066e1fc2088c50d0d0202a2074c06d10c602e443783670c32180c008851d101220cc05483fd055e26043f88245186d02a647d8cb30a1a0fdc4bf816081430fdc2fa406d86e60284036881f0c2611b2050c51907d203a40508bc480db) (ReplayFast.packedGroup 6 0x6be2a08850835315044204187830e06a43ed8837041607f423e82330fe906a60c380b30a8220bc10581fd08fa08cc69a4187830e02cc08682091a25061e3ed87bf041220da086c5410f6d019e09b864880970f9445040039022000c02585190056061a025c02b1a0a20442f883f9009500ae0158953000500ae1fe800300761f8401587ab00ce20541f1881714321b2434f800d104634444084067800606bc00180670a3619f2033c7c7103604343f080670dce06a400688cd103d06a6408800304ba06ac40f4067821a1f842e981a90f5620440ff869f00ce208c53581a480cf19ac0d487ab1022000c006881f00ce07d440941af8a1a19f20d5c3ef12a506a600181f507ee000c4a98811030f3414025c1ed00962092086c00302de061c0fc810d0169061e001803b1a0a000c01d881f102205840da416f87de1ab2080c375072d00ae001802b102a0fbc4088953103e0974080802b102a20440b08118820300443fc8003005620541f78953083e007c2f888fb0bea204c270851b03ce1f1c08080b50f56056c40b8cc7079a02ec1cb85b70026341205dc2a501760db415f81638072345a05dc01d010e0e6c5df8073069e1a1c05d415b87de0da44f78087177e051619381e28203000c015881507de17c428d87c70bea079c47d881b12a6207c20f87e10ba604045c5807303521a6c46288cc82032aec40b802b102a0fbc00188fb10361f842f8851b0f8e254c40f82390202208c529827f10310406001802b102a0fbc4a98d02819f0df400083890eee02ea015c8110056208c00d81188057108c40c80b90231000e0808b4f019e011440c8815020220743bf88131022000c0f68d31104a1f1c00884f500361eac4118d05003a108c32e851f12621dd440b87e11432241c02b40038ff2000c01587c707fa08e40678815008a20641b28001020220741698cd2800720743fc8811102604043d5802503e6000c1f182d3103e13b40a2812b02de1f1a0a2cc310201000e40887f90f5607cc40980cf102a0f4c012881d0bce011440c83650202205c66382cb06420eac3e386cd0daa04ac4a6868b0d561f84332891500ee0a0c00140cf820205141f782d3164e033c41281611a0905160ad881f028a1f1c40887f903e2058c40e84ef02020cd440980b50f5605be00e89751a361a320b1c81d028a1f1c3fc815b103e1f840b188251a4e20420b1c16302b71fe40a287c70202207428f8b7b0be22cdc40983f702b5051608085270cf904461f785fa820305140808111043229ea088c10102221fe4408816f0a5a089a0b7c811020205140b7876d054105be0a2811102020dc440987f900561eac40e881b103e138c2f380b91032205c663836705960f3453983aa82d7117448f89cf172105863058012820305141f787c7022205843fc81630d5a051459388110bea079c0068b7b104629ac0804057879a0b2c1b385e50d6e1b341d582cd012a015a080c7ab1026007440d87e10ba620742748145179a0404347868d054a253447586710eca328a0b0c11102c2058e00d8d0482c3071c0a285f503ce1f1c40d881d001a2dec4118161016a1f84535840c82c304440a28b7b102620743e385e70bea079c40d84e90f5600740b082ed0621058640b87ab064200c440941458222006c0a280311a0905160228819102a05140b081630036208a0b1c81506ca206c4ed842304f1058640983c3078a0f4c40b87ab1a8e24c20a2c813102a206c0a283c307a61eac00688230be217d429681e704421f1c3f08a6b13e905160228819102a0034411842310260d9440e85410ebd04660f6882482232094067c1ed102100ae11188e480470d945ce401b902200ac410804b019e205c12a80b910320d9c41085d71022182c11c8b8d01a20d743f087f91136006c09b85770222206c08c87c7004607641e38241121a205208cc52f157904462908b2e8037182c5c687e10b9203443fc835d017220641b385d7047206145118815103a0f1c0038713003617b44fd83fb09c2206c242841f0535033e025860b08ba252405e83e1019e03441ae8a9904ed033e40f802b1042197c408404b80562084305804b035e1174282860b017a252440988110172206411c87e10402046440f8503028a033c5698275134605841ec8110828b204440f87e10402204c28180b9103208e44f0891f0221046640887e10402182c05e894908ba02e440c823901a2288c4f0881d123e13c4088c3d11029012e01588211022012c21c890d047a2814088894f04ae03e407a81190a962cfc1f8801a8233095440841118056208430581ae809700ac410860b035e204c40b83cb017220641b388110c1608e43f082010096033c07d865f103e0b5c51182130ade118c3e386c30046167440d40cf884e04dc4ac841c8097205440980b9103208e440e84f107a100ae40880b91032182c006881f0056206c1158145102e2d3c1b388130096281431687470aaa090407a811b07de0ff43d580cf103a084422385050c8e122c19f89a2819f1f843d581ff102a204c40b80cf139a1a6c34880670f8e08643fc8abb198e280a025c02b103608ac3f08b4f102602e440c8145102e0d9c006881f0c16107c21f843d08721d1c40a804b0f56286435f88eb0dd22074248850d0e89012e006881f0472004465981110ff206ac40e402b801a)) (q (ReplayFast.packedGroup 6 0x4963098a27024a190a0aec643196a04da09cc2c9104d04760f385f4800f001c054c0030057184c13680a908ce24bc10d846308c20672003c00700060474105857519d1001e015815d10fa182c00380010872292c085c4390c1630940b0800f0bea121c048cb450742032c382400782ba21f4305809110f2201405c886b0082003c001810b10ee179c09c80070fa61bac12884d114da2104219885e82bb21e432e882e812302e4435837b06ce05ac42f402b905e024443e802b0cba21e2015c00f0bea087c3e986ad100a08cc3db8953006221dc42083210056217a0a5c64701df184c001406f806e003c356860b01f6003411981370a0a04cc00f8580801f003c001402982ba1f8a007c0290c660f8c1f780db07f20ff4309810b04de09c41368137000a190c2b185750296003c43c88631102211403a8a0d1889003e085814b00de00a4138826f000a184c09b86430aea158c19f804104da098431983e307de036c00083f907fa0f0c05c80ef0976068c01b87410a762aa45f8848b083e27ac0078853146e20ea007c1a90f5e003c3fe41a9855213e448b89e300ee1ee20d1c00110b222144248c73059e2f920a5c06f0c2600a413781370c8609c4002833f04da042c130863307c60fbc06d83f907fa07a40a5815d01ad03be1f18c2f07f20fbc41e885d109a218443384ed0e8207a429d88e3136101be014826d021618cc1f183ef01b601bc3758c2f0002166203acce510c501be014827104de001430981370c8615d42b1833f04da042c13083f907fa0fbc1f1806f10c6220442a87bb108a2024190800f188a1f5c62c815d10f101be1fc810b07c600a4138826f000a184c09b86430aea197463640298c660f8c1f780db07f20ff41e180b900ea000c309810b144e047432385631806111c2308473033a00a465b86d11192060401b8195190208fc11b8c6d01de002403785c1092e057469981a30e1e197444041a38cba21120c0c63301b6184c323844700521b4446486cd120e1b4c65b80010172060462c8cab086202b45758bd50976090415487a30ff9060631980db00521b3448386d3196e000405c818108ee11ac2188a1908460d441d6883e833b184c0cc8779151d0606440865d106101d61f1807510c60506001811d8c261e5c11640758c660f8c1f780db07f220f4426819d02fa218405c885d084601d41fe87b3008200041e1856509da068c3f4815d023a1f3c0a08180834714fc430856501722174211804100ee06c435f867f11d61c8430f8241102e2a345db419d87c605f443083fd0f660fbc42683f9107a010431980db00020f0c433860b001a191c4318cf1026e11cc276811d0c5a18a43f482410a7601dc0ff8801051e26c4698882b0f9e27340ce869a830f31d4116411d87c60fbc42680b910ba0fe441e80410c66036c000811d10c6003401d891910ce21843e7842309ea01d428f8775185e2a1c5db4075878601d4209411d823a05f60858002823b0f8c1f7884d07f220f4020863301b600040c388670c1604745d989b102fa12940d186dd185e27620c3c3e30cba20aa0c0c139100104566a880f08217184c06ec11501ba04da050c51b12bd005640280a10082042c0ac87c50ff6172c3d4877b0b0e06ac4038651101e02e45bd88030ffa00544008c2f057a2a0c0c040fd81fa191a0c0c01d00ad00561f785f116f606ac00a891f08ba32e45c882df0a4609ec08387390b2a12320acc52d0cf9042e4028b7b0ffa139c0d5880681432dec59388050b960fdc05b8041021a1ff4050822304421fec3e287710a02157c12280030e42194430f820d190617c420f820b0f2e042c2ba8004821b18640fa81f908fa0604108810c816718640fc847d160602cc0d480b70a5607d429d8b370a560d741fc8158830302dc05981a9160618640fc847d0a5607d429d835d07f224c40acc5a90bf605640c040d388be249a059cd130c3207c403ac61900ea06d4581854112fa10bc015c02b002b1e5c3098abf002901fe1e985e713a100e601c835b065a2efa03ac61900ea0e9c68986190172076a03ac61900ea120c0f682cb0bca01040fa836700fe02cc52183210dd604340ec85cb150501fe1b3861900ea120c0f682cb0bca01045818c61021a2694366891913a62a0a03ac0d31a6a089c1d182e71a2607d42a28b030c3208cc57b86ad021a02cc0c3805b07de007400081af008a03641d3807500fe112422681d680ff01fc0f640d381a62bdc5814227878a0f340d78b270219034e0fa82e700b618640c381ed0596179426286eb129a344c12285cf0349011e02380d283db07d40f6421389d2069434d8695119222cc568863715d908462a081d883ff179c49b862083eb2c0c30c81ff03e908361fb895283eb18640fa8b030c3207e423e85130a76167c0158613022a0cf426f420b8c261e5c09b86428413145c09d84dc83ff15bc0fa41f98cb6344a0fac8d7085d07c632d847c83db150443b41d98bd607620edc651085d076630c847d1606316c30c847d016e07644a681db0ede088441787731a69076e0ec861908fa076c0508001008a0e9c1bd800683b721dc05b85e70ede23920ecc877016e186423e81d90ede179c37586a310ee02dc58182230ede0884417805b098634d42b1825b0056142448441d98c32239423e41d78a8219ca0dac54110bd) (ReplayFast.packedGroup 6 0x97c1e9821503261cbc4f141078022041a05dc88d0b161a4c28c884b0a1a0b8428d87dd00ce138405d885b01be0474252806f0dca1f0435d83d31685047e01b8002823b012412c888d0a7a01044128ac1006e047a05dc067101e2234349850d05c214f428c884b0a361f7402484e100820fbc0168439023a21a41868ac1017e27fc05a87c100260f3404b85b701760e5a08fc0bf0fed045608a8b77000e223208acb770aca001c443410b81e22f9a083c0130c1e000a06bc0d7025a1cfc1ce81bf0566135a06bc1c101ae0712078c61900cd03b60d086330086178c3fd80ed0f9201942d8851316b22cdc09c40ed80ca06dc07640ef8596209a06cc493023d035e2de811f09ad034e30782348057034c3fa802b0fe61f8c32f82310fe1034e01587f30cb61f8a066c65b0fe9032e09b80fc805700ac3fb87e3018a003432887f4818b1f8c054c6570fe100b61b480a91416117c003802d00de0f8c4f78b8b145e123c5d781e281530f8c2fa8b3706d201bc06280a90432034c29a8a2f05b60b642678a77000a03941db81e504d2000a062c36907c62e62054c3e3166e01bc054839502c62e5a054c3e30bea2cdc054806f0ce2146c11240a986d201bc1f18b370bea056c356821f086e14d40448b9705b20f5a044c36907c6282c1de845f048e148c15f839c810327bc3c58b8a80df0f8c1b9800f1262019c2fa8d51011201bc00183e30e82012430782c50a1e0b641dc8b210546116c18d406f87c61e4421c80cb091e05144f74067800e321a026c3e3000e17f452b84531a4610a4022402d8872321a007c007000607a46434007801e001c16985f10bea1494015804d06e62474062802c809b000c026800700560044119800f0be2149c2928499017207a40338b39104e20b43e488370ff61f8c2e7814c80cf001c0f4800f05a600ac00588fb00ce19744424067800e07a400782d30056002c11980670cba1fd2033c00703d201340158011001e23ec617804105a6002c2f885270a4a138405c80670f961f443ed82cb06ce173c4e44067801e001c16981250ac607a40158011001617c427081830cba1af4406404d800e00ac007882b05a6002c32e806e805b11741dc814314ed00ae003800f0be2149447d82d3005a1174015804d02d6300c0af404d88ba001c00785f10a4a0b4c1b980d3141603c419d817a8057003c0158a6c805b003c00385f10a4e149447d82d3017200b4430886d110220c41b380a9186208ac32e80d6805b001c00785f10a4e149427088fb05a602e40168833104e20b44158c6d0f5a1f242b282cb06ce1794378801d079a1d4c36984c1088e26941a787fb02f60134601827500cd00b6003800f05a600b4431865d000e01be0278866805b001c00785f10a4a0b4c01688450cba2124027c1e9000500b6003800f0be2149c29284e111f60b4c05c8003005604940f482bd0ac6035c016865d0de21b4c03a400782fa001c00785f5043e17c4037819d0a6a15dc2ba8595026e001424681090281001e077806f033a003c003856f0af615e40c38137000a013c0934007833a003c2f880070c8e05fc04085750b2a2a640024081801e01bc0ce8d510266013c0a94007801e01bc083819d088e118c09b86410aee354406680d9000e1f943f787e90f4e0f3423b4007801e17d42f8806f0a6a08646a8804109c2041c0038115196e000c040814b021502061548081107a0f240c04115801e17d42f8806f0a6a08646a8804109c2041c003816118e6042c15281008217174c6178bba81b302e41b080d907360e5c5178baf02350336037819d026e15dc6a8810708c6003c2fa85f10a6a08646178157008205e4320844703ce13842b18007083e03346398559195e32040858a5d02e6090430f872115461a64376849b18b20a9436b8b75034d042e4bd865d11a5033605c843f0b12000c12781d1046e0024089406f8006003c2fa819d00de04dc2bd863b0c82118423181070172042c0668233143a065411b823f1482092c5eb800906b2123c172838e819b18cc083810b01b600040ce806f026e15ec01580cd09a201042bb87df0fde05dc3f8410b819a067403781370aee18ec320810b022a1fc463d87f4822b003c2f88233032a08dc124824b14ba068c5df40cd801e17d40f385f109c2067403781370af6041c2b18007017204541b080d911e61bac001802b019a2eda0b6c4391495045600181150342003c2fa84d1033a01bc09b857b008215dc0838007005630bc11284fb0015052e29d874118e5045600385d3001e17c427084d1033a01bc09b857b008215dc08380b90faa1f3c3e887d70bca0d9c5e040cd86320d9c568886c80df000c0a5819d02fe0454037800f0be213842688b23006217d408380070c6609b41388741021601044d18c2f044a236c29d800101b60d5438080cd0d960c1a08ac00f0be213842688b23006217d40a5819d0ac6001c001826d03a609c41aa8701069205ec066823300160c1c1528c4108121b7432e88eb02da20c2083c00f08ba045408382d10bb1041e08a89310a32003c0ce81071806001407780bc822b003c0ce8931020e117408a857b0af206cc5a38004822b003c0ce8931020e11741b98a0b0692300c08a410788ba15dc2ba8595000a12340848107159e24ba0d1c475060204020cec125000505ae3248bef0265))) (q (q (ReplayFast.packedGroup 6 0x17845a78035022e019c169823b07fa33640228025199a04ac09e4035904600d41e18162806b059c4338007006a032c1b38893169e22144248d3102d61f6a01ac04512d600d4159808482d713d40e541678dc6019a0b1c2d300cd0586445858700cd04061588ce281f310e407c8171020200f2023c021042e1e1c15682fd008d057e2e581eb0425056e32880328287001c0a1415393de054c5034149800e032e019882d0bd6052406588728293001c0a4803282af01442bd856082a71d643ad414f8476019a036c3f7044201b2009c00d000210e41f78091184a18a400981711552260412b4101865e04020a6c36916f101b61ba806c82971fc42e98140828b1f4c2e987c281c3026c411408581c20212099c5df03be098409940cb8cae032a0a1c6570065050643c800d10f904e643b882f0fa6349c3f641118a5a087c088413394aa130a026c04d04cd04b60268548807f013401f4127809a22a208ec04d0ced045602686608217147c2a683b4806b10a401a405d80ba21f442c82cf0941041e22d845f0009037e126890c81af0fc411e8439121a0bac1cb84db0e9e095a038c04507de01c2065c86f001a21c205dc31310cd02be019878f07161202050c5791819026e309820b0f2e15d406540878a962812035c07707a6266a026c0870f3201ac043804d0f31021e3c180870cb61e72035c00d00d61e72043c0870f2a26843bf40878cbe1e0a035c7830ca2021a026c7950f06195c0434033820e00cc0268acb00660134698880f0a4e12e43e080a10be20f8c4348097158202bc449885b1096079c10f87f71072091450140338142216c02680df0066146c04d81e7043e088c2f887f70f820f8c41c886911560914035409b809a10ac019c0bb10d20f8c04d803281770284022825910ea21fc443884b09ce037c42d83c5006600345318892814300cc1f7809b88a20132030c1cd00c1021e00387a0810b0e0430a818f1612106a040c82b0142026a03dca57018e319a036c08501ad01ae057889280af01ec375404d8fba041c4258115111a0034449806b03560fbc44384f500ae1ab440780b50f82007408581f706d201341698839010e094c0368089058e0204580841f0dd61bcc38e866b021a053c146861e80db0d6c05d4057820e212c3ee8115111a01ac0d5888709ea003444987f700da21a416580570f8200444078b0110721bac4a6877280af22340d5888710d20b2c33e851f10fe003444985cf09ea1e8400e83cd040620e4122807f054a25ac43a81a5129a015a03fc4f511a22a5a036c7dd0fee0454446806b0cfa147c43f800d1126173c0d5888707de041c42585f503ce01b43e08671003a13aa036c06b06d2045444681ab110e19f428f887f0fba041c42584f507de003444980111072203c122807b0e661a3c375806d05d22c02035c115111a01ac4a9807f008a096408a888d001a295c443806b0002041c3ee82d310fe037c12f8a970dba004463189d880ff216c08a888d001a224c02288750846096452b888700d60004083884b0d5a203c08e8a6505a61f0406f807e823b0454446806b0d5a216c0068893008a21d42118259020e212c3ee888709ea00044348ccf02160b2c3e0897f0a3e037c4f48b0080d7216c08a888d001a224c083884b0fba0f0c1f183fd10d2036c3e0806b110e011427a810b10ea108c08e87f70eea147c43f80df121d0476446800d11260f0441c406b820e0ff43e083e310b60454446800d1126144c01d87f70452124403586c90d3e344441c41158b0e00ca035c8690fee01ac5ea410b8dbe203a083cc130a5600ca05dc437177d02be00680328143112c416407187220112019c0af006602ec42d403386fa03c408e889304b200cc27b84e106fa2234020887f0a7a12f43fb80a1109602ac3e0801100de2b0403840ab87a6041a050c88d097a1fdc29e883906fa000402085190a62221c3ee86270d4207f400886e70f821a7c36c4033982624c4027886910fe22341be825910ea000401980411096037c0ea84a3199e129436e86e50dea25dc4898ab513220c7c20287c1043a01dc3ba87f6806700cc30c810a8067049c0558007022a00cc2b1811d061a0c7c33e801f004a04b440787750142097c2488b2b16620a44177412d8156001c09388690066045444985e9003e19f408e830d0082013c038411d8172012444940a18dfe028409d8219137616f40ee81670761041e03b828e815700cc055867d15b102ae0838567024e218c518888b00920474225863300320d9c0a380ab1012025c1d486d50d562ddc019801f05c617cc09681e70fae007440f840b006e01dc4ff412d947606f2093c0331261047e08f8224820f00cc1e185f08157159c518888b00162ddc31980330eea17cc4ff8219003e19f4498804f032100ce055803300ce02ee001809187de17d421c860f090e30940488012815702ec0338049023a0d9456c836706c22ddc28c82e30c661434170851b09c2159c0a387d710c600741ee8107015627fa08ec56710dd00ce01980bb0c66159c00c403381762b64000863316ee143417085190a36019c02484e10082159c3ca814710de1f5c4228a83177a0f4c00e82a90d6e150c4e88033084a2e1a083c11f00cd02ee00380670092138444686930a36143428c82e1109614f405d80110f82041c42d825901be) (ReplayFast.packedGroup 6 0x1c0198651003a009c01187e3105e004c413810d0f921404518861906fa01ec0768003018e0062013c007006619440098827003a20bc1548a31021a18641be85cd011e009c63081750fc6260c5a8401d800e00cc00e83e305a628c200ec00700661944009861906fa01ec2e68a31104e0a5c02182d30a3e0d8c1e283fd0be61eb40f38029092200ec3f18077005e1f24112801d038e2cc415282ef17aa033c14886bf012a2cac47f89770ac6113c00180c702920134203402f800e00cc3288a3105a60ff43d686190b9a004c4138297008600a401d87e300ee147c2f981e706fa34c43fd80971746280c4bb8a6b018e00ba014c3c506c60df40228831029205d416581cb0896132427a807700521f22017c007006634c404040238466001c0198651002618641be8a31104e20bc3e4802300760aa4280804501d205d44874027800e00cc32780130c32087c48c861b0bea211443c853307c627cc60f40238f5a0f4c413401f8242028c06a4019977a0522009c007006228c401940118c261e5c55f829901f9002e0018011004a006400580070066003401b860f0e82014c0f480910082004c29d80cb004e007c2f180a90cae21e40a3884510aa0aa403b83d30045009e0038025006e004400c8033001a00bc01a8027018900d6003800d0122134c019402f801a352a013c007004a00640f480270022002c019802f0cae0502017c0070c1e014c06583650e8214ec019800d0156195c3dd4027801a138457889988023009400c800b000e003400180370c1e1d0402981e9012214ec065882710661eb43f1882f09f20044414401f90121f7c40287a90ffa1ffc27c801186ca02aa005c007001a0ff4119806f0022002c34b8ac1009e007c02480cb0082009c3e487e304fe20aa013c00d0286002a00fc007001a002c0198657105d00660038033004a003400f83f90be217d42928531003202dc11980110016009c09c876e804f00340038033018a009c63185f109c2050c5aa8ced1061009e00380330cae1f2200cc02507f217c42988525000e007c038804100660034013862500321f5c3e987d5028a177c001809106521c6a00cc3f9004a009c31285f10a4a0034017814b000600340138625005e1fc41fc801f1102001c00c85f10a4a21e4038804101961d04048853b10aa1a841b28a3c805f009c3128007006601640038033003e31bc00380330ace0fe42f8852509c2177c6768143105d009e1fc85f50be214c408f4025804a00c40334025805e2164003807f01960d9401c8035109221f44118199004a009c442805d0f7e04141e98215013a19b4124813080bb00bc42c8035000e01fc065887d109200943ed8501004e22144498cad04fa219c01c8d211045009e012802f10b2001c03f80cb06ca00e401a805d020a009c032886680bb00e40038893011631e2013c849005e21641e28039043600d443e80250fb61404013800700fe032c1b282cf0002224c02e86dd0dca0ff44bb89130e6a039c1c440258072208c0cc80350432009403580eb1736032409a406b807208644118199006a001c03f80cb109200bc03d885910fa224c4428cad09ce09f4433837300d60fac0538b35088e04ca035c849006a21f444284e7000e224c6568c49004a1fd4017885900fe032c1b282cf00021efc1e9807711620e22012c0391046038c01a802f10b2001c1678849000221f444980251892221465684e70e6e2f22012c0390432022c09d851b00d600940c6406b80720ff40754039811200e400383eb005e336401a887d109201ac3ed8501112620342f1807b016901ae03580bb01120f0c01a802f10b20b3c1f180ff0f7e20344338097005e001c44987350d9a241c30d8bb481770ff4044c03900d602240e787da8113001c449880d0bc600d4017884900f621f42808089016b000443e8a3d00b90226017810f10b101fe017808e80d720340178859000e01140658365006a224c2f1884900f600044ec86dd1a6d00e640687bf106e00e40178859000e0114065836503e6224c2f1807b0002067a01cc00700721fd401d8c86807300bc0478035109200bc42c880d0f7e01dc00383d31126178c167807b0002008c065402f805e2dec033402f80ce212403f83dd0be214b43ed8039101a0214442806b0f7e07dc424807f02a600d40038893106e00bc21b86a7011223241638a4280ff00e44068085110a01ac3df886700fe0c843ed407f82b2019a01cc03510fa021444280071892019c03587bf112601040b7803115ee32bc42487db003a00e44338c8b079a01fc152896b019602ec15a403980ce2bdc3ed803510fa02140188997109220dc0b78caf07de01ac2f88007112601044428c490f7e19c41528039152e2e5c36e86e7037623fc335844702a232b41448638810b06ac033405780ae2b42035c40f164e01ac0618035000e224c04280b50a5614a2042c8370fb6203444280071126178c01a887d0fea090c259852b03862122035c0c30a26058201ac14f00ce2d3c424816710ce21641e280350922143441b800700760c743fa87bf010a0984411811702521f6c59882a5176a1b24345828b00d502160478035063a00ec5a7884902ce219c42c83c5000e01ec248850d11261784065813d1a622cc417782a505222ed459586bf0ac623fc2034035906e001c449816710ce)) (q (ReplayFast.packedGroup 6 0x123c04180c100860c2455783db05ee16a200ac01d01a600a402a80070c1610e4486823d00d6021c4a7825701ea046c1e1805700a2012402e80150046127c02d88ee80a3015400e843900fa28141ba805080b71c5c464825518d9015e21c80870c1601ac03e8a05121a061c050849106be122c231813700c21b0c25780d902ad007602a860b0052015c00b802b087201ac01380690032012427382cb00b6034403b805d0066017c00e405b8016182c035802706ce1824014805b139200c2037c713103627ec40e405780aa01c40368055121a0904305806b087200a4003800500b6004c525806f005e121c02b88ef0e261c5c388894d119225dc0d38c6d00e6197c1cf836100e901b602a80698c16061c00d846f0af2049202ac0591342011c02a805880a3155c221839f056612ac0728bd8803f01a41f88439030a0d74247812302420c2403680b100a20d2c00f406388720fb40314077887218b445180a4800b0804002405f887228141f8805f01ad01c64d0801a80d70da41ec845d0095008e21c802900de0076013802b00ae00740358097001618241b3860b00b6008c2fb801904c2061a037c37501ad01ae056801a80c70d745df848f01e603d45c140559342018c408402980aa01645c689a1023200a2031c6551049017e1d082950665015606f801a80971e041dd4043887218c4486830900b100fe305805e805b139c471401f86ba16942cf81690a5e062a004c00900c50036023800d005a00fc0f4801e807f011c00689a10059003600686190079003600680398136011a011c2cb013d00861b48b32803f00c429e8016801b14fc01840078fc2001c4d087e3019a008a003c7e31816008a002c5d70fc6001c02e8b1f040e20c43d6801f004200144158043014e01bc223845d0072012c0cb86091072209c130856b09e229fc31c400580ba2c7c3f182070f5a007c0f3803f104e0fec002800d007900fe00f805500ba225c3f18207000e20c400f8b1f0f5a008441c8071079613c403586d113ba2a742278103007d01ae687883880d301a41f8806b040901c61b0836306ce20a400583f1007a01a4102405581362042010c2c700420154077882a80df041c021406780ce2d72017c26d005d01b620184708013100c004403988a600e2035c36b007101a6306803880cf03e4486402f934200ba032c609027d012e297849c808308bc01b402985ba00da010c3730095007e003805d0502231c30580690035001e58f805d03ce001c00f8281118e182c0ae84270081001e02e8b1f0fc6081c3d6813b000d007e18a8028800f001c28340058a5e1274010801f06ba0e1c0028349068e167c5978165086a1212006c52f093a0032014c517027608242ed895f053a16f40464003800600a202ec00306ad016e001810080b3000c4fc405780060f3a029c00314f1013e0018be6809b000c1ea40498006313201ec003126900ee00187d8806f000c41a40338006202a018c003111100b6001888e8057000c423402780062192012c00310ad008e00187f2803b000c3de40198006220a00bc00310f5004e0018894801f14bc1cc400d804214bc10b80b906ba0fec09b801f091a121418780f7065a009c222400784d62042001c0070005002e05c8038800f001c027801d0015001e00380330016193c0098023009e00ec00688330fc620a4018811104661002006c019001a00940098017001e013c01688530f9a2144274802a805b00640068025002200cc328800f166e1384417802b8032003401285cb002200cc328800f021a013c4ef88308033001c642800a802f003c02780190eda00941ee800708a200b4173801d015d003e007800700160f8c019801305a60132007c01709260acc015806d08322cc428f800e80570f7400b836905660e7452c8493041e00dc0858066802f0f741b4805319d60e6c21d836900a633ac024803d17c20da40298ceb07ba0e7400b8113009e2cdc64a860f004a0074015405387ba0da402788e1077a0d1c19a82de809f00640d5809100cd0136327885480930f740dc403b800e002c019865100320fbc30c86ad0fc6021400e4019800e00cc01d80190049011e0018820808b1c4445987130b92175c0f78a83012625b201cc14910e220b432f803880870dcc0f04039829221c4416886f0cb600e443940418af2001201cc9a11031009e1fa852f004d00d61318126805f183c09280690c8e15ec09b40158172200c30480151016175c1f883d9063200bc01a89d9002a202c2e185c9101a18f43ef40358d2a00d440680151016196c3fd4035802a202c5ae890d0c7a152c12081fb02a900be40480151572202a00ac035001600e40178619002a2f2a01cc03b101a00bc01c823b101100ee30c800a8073193c01ac007101d00be3ff8013001500a60008aa110ad008e011800a804f011c24e8004803b001c0198a31004e008c418801d04762bdc018805b000e00cc017856b005100be1f78b29047602ca014caf70f9208ec41780070066177c49286a0804f001c01980231062177c00e83ef0bfe1fec01387c901e208ec018882f00b6057c30e819b017e18dc1b08056804f00741f78007006611445184023800e056a00ec007006600663b180138c320df4003803300f6004c328801d021a209c41780270f92140400c8045106205242ef8bbc8033) (q (ReplayFast.packedGroup 4 0x1a5437c86a1116e019401d801300320f0c00a8025006e00240038001004e013404c801f006200fc1ae800e803b015400580050c12003400480070066017400a802506ca005c01b800100520064029800313b219d435186bf0df2008400e8065022a00d40e44029800a004602a8029008d001602a8005005e006a002c005078601543058013000a004400a8c5c807f2fd402a401187860154305801513420044009c45d06e6012a008c041025e0f1c32f8862800b01b40048055000e00142eb860b00160054000803f08ba252450f80bd04c2158c008823901f609dc4d1810900260d94541871311de24840c440138bae1ffc428885309ca2e8438b89510085004602a803f129209843058a1f08ba01b40048007000a175c0058015000200442378013069217b43898aa100871ffc3048044807f01b40048055000e00142eb800b0c66005400080db007e268411c8a8300dd00fe00285d70002004c4eb40298c160372011c02f008d002602a822b00aa182c5c681ad003600fc305800b049a0654316858907261e4c6488271001100861b2842500f1007e093811d022a04b415586ee803b0d941558420802b005400e860b005210e4486823d07da019c1d082b9090e05b412b835d01ea123a00ec02900b226841ae806308720fb400f8021029a) (ReplayFast.packedGroup 2 0x2000c01c8003000a000c04d867880030004027400580020382001c03d0003015400081e90035000602a8005004601540048007000a00cc02e800b002a00941b28017006e182c000800d0c1200741e180110032014c001802d13b219d4351802b0dba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h17 h21 h53 h64 h96 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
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
  have u48 := (R u112 Z2435 112)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1388,Z2273,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,Z1589,(R u112 Z2474 112),Z3425⟩,⟨(R u7 Z703 7),Z1837,Z2663,Z3830⟩,⟨(R Z1158 u85 85),Z2132,(R Z2855 u117 117),(R Z3988 u29 29)⟩⟩,⟨⟨⟨Z187,(R Z4087 u29 29),Z187,Z187⟩,Z1417,Z2334,Z3192⟩,⟨Z504,(R u65 Z1685 65),(R (R Z2565 u18 18) u49 49),Z3572⟩,⟨(R u112 Z772 112),(R u70 Z1938 70),Z2685,Z3876⟩,⟨Z1269,(R Z2169 u122 122),(R Z2907 u128 128),Z4013⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4106,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1481,Z2372,Z3257⟩,⟨Z554,Z1743,(R Z2615 u49 49),Z3708⟩,⟨(R Z947 u81 81),(R u71 Z1997 71),(R u53 Z2758 53),Z3920⟩,⟨(R Z1319 u122 122),(R Z2222 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4031⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4126,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1534,(R u112 Z2416 112),Z3320⟩,⟨Z625,Z1796,Z2647,Z3778⟩,⟨Z1001,Z2064,(R Z2804 u117 117),Z3956⟩,⟨(R Z1372 u123 123),(R u112 Z2254 112),(R u57 Z3011 57),(R Z4049 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,Z2303,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z468,Z4162,Z468,Z468⟩,(R u64 Z1596 64),(R (R u112 Z2484 112) u128 128),Z3437⟩,⟨(R u71 Z720 71),Z1848,Z2667,Z3839⟩,⟨Z1202,Z2141,(R u64 Z2861 64),Z3994⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R Z4091 u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R Z1426 u96 96),(R u112 Z2356 112),(R (R Z3205 u122 122) u128 128)⟩,⟨Z516,Z1707,Z2571,Z3578⟩,⟨Z884,(R u70 Z1946 70),Z2689,Z3884⟩,⟨(R (R Z1293 u18 18) u25 25),Z2193,(R Z2911 u128 128),Z4017⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4111,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1512,Z2393,(R (R Z3262 u123 123) u128 128)⟩,⟨Z562,Z1751,Z2621,Z3715⟩,⟨(R (R Z972 u18 18) u19 19),(R u71 Z2003 71),Z2765,Z3932⟩,⟨(R (R Z1344 u19 19) u25 25),Z2227,(R u57 Z2950 57),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4131,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1571,Z2422,Z3337⟩,⟨(R u6 Z651 6),Z1803,Z2651,Z3784⟩,⟨(R u70 Z1097 70),(R u121 Z2093 121),Z2811,Z3966⟩,⟨Z1376,Z2258,(R u57 Z3015 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4077 u29 29) u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1403,Z2318,(R u121 Z3143 121)⟩,⟨⟨Z473,Z4166,Z473,Z473⟩,(R u65 Z1670 65),(R u121 Z2516 121),Z3512⟩,⟨(R u71 Z727 71),Z1852,Z2677,Z3858⟩,⟨(R Z1215 u96 96),Z2154,Z2886,Z4002⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4096 u96 96),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1460,Z2361,(R (R Z3210 u122 122) u128 128)⟩,⟨Z524,Z1725,Z2583,Z3613⟩,⟨(R Z894 u81 81),(R u70 Z1951 70),Z2693,Z3904⟩,⟨Z1300,Z2201,(R u57 Z2921 57),Z4021⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4116,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1517,Z2401,(R u64 Z3268 64)⟩,⟨Z575,Z1777,Z2632,Z3721⟩,⟨(R Z977 u18 18),Z2017,Z2793,Z3941⟩,⟨Z1349,Z2237,(R u57 Z2954 57),Z4039⟩⟩,⟨⟨⟨Z417,Z4137,Z417,Z417⟩,Z1576,Z2434,Z3372⟩,⟨(R u70 Z668 70),Z1823,Z2655,Z3791⟩,⟨(R u70 Z1103 70),(R u121 Z2102 121),Z2838,Z3976⟩,⟨Z1380,(R u112 Z2262 112),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4081 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1410,Z2326,Z3158⟩,⟨Z493,(R u65 Z1679 65),Z2541,Z3566⟩,⟨Z735,(R (R Z1901 u69 69) u117 117),Z2681,Z3863⟩,⟨(R u121 Z1255 121),Z2165,Z2895,Z4009⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4101 u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1477,(R u112 Z2367 112),Z3237⟩,⟨Z550,Z1733,(R Z2591 u122 122),Z3656⟩,⟨Z931,(R u71 Z1988 71),(R u53 (R Z2721 u49 49) 53),(R Z3912 u29 29)⟩,⟨Z1309,(R Z2217 u123 123),(R u121 Z2941 121),Z4026⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4121,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1529 u96 96),(R u112 Z2412 112),(R u64 Z3275 64)⟩,⟨Z580,Z1786,(R Z2642 u123 123),Z3749⟩,⟨Z994,(R u112 Z2048 112),(R Z2800 u117 117),Z3948⟩,⟨Z1356,(R u112 Z2250 112),(R u57 Z3001 57),Z4045⟩⟩,⟨⟨⟨Z440,Z4149,Z440,Z440⟩,(R Z1582 u96 96),(R u112 Z2466 112),Z3384⟩,⟨(R u70 Z676 70),Z1831,Z2659,Z3806⟩,⟨(R u71 Z1146 71),(R u121 Z2109 121),Z2849,Z3984⟩,⟨Z1384,(R u112 Z2266 112),(R (R Z3103 u123 123) u128 128),(R Z4063 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1389,Z2276,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1590,(R u112 Z2479 112),Z3427⟩,⟨(R u7 Z704 7),Z1839,Z2664,Z3833⟩,⟨Z1181,Z2138,(R Z2856 u117 117),(R Z3989 u96 96)⟩⟩,⟨⟨⟨Z188,(R Z4088 u29 29),Z188,Z188⟩,Z1421,Z2335,Z3193⟩,⟨Z506,Z1687,(R (R Z2566 u18 18) u49 49),Z3574⟩,⟨(R u112 Z778 112),(R u70 Z1940 70),Z2686,Z3880⟩,⟨(R (R Z1290 u18 18) u25 25),Z2170,Z2908,Z4014⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4107,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1493,Z2374,(R (R Z3258 u123 123) u128 128)⟩,⟨Z556,Z1744,(R (R Z2616 u19 19) u49 49),Z3710⟩,⟨(R Z948 u81 81),(R u71 Z1999 71),(R u53 Z2759 53),Z3922⟩,⟨(R Z1320 u122 122),Z2223,(R u57 Z2947 57),Z4032⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4128,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1540,(R u112 Z2418 112),Z3328⟩,⟨(R Z627 u69 69),Z1797,Z2648,Z3780⟩,⟨Z1002,(R u57 Z2067 57),Z2806,Z3958⟩,⟨(R Z1373 u123 123),(R u112 Z2255 112),(R u57 Z3012 57),(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4074,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1393,Z2305,(R u121 Z3132 121)⟩,⟨⟨Z469,Z4163,Z469,Z469⟩,(R u64 Z1597 64),(R (R u112 Z2485 112) u128 128),Z3439⟩,⟨(R u71 Z721 71),Z1849,Z2674,Z3840⟩,⟨(R Z1210 u96 96),Z2143,(R u64 Z2867 64),Z3996⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4092 u96 96),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1427 u96 96),(R u112 Z2357 112),(R (R Z3206 u122 122) u128 128)⟩,⟨Z519,Z1710,Z2573,Z3579⟩,⟨Z886,(R u70 Z1947 70),Z2690,Z3898⟩,⟨(R (R Z1294 u18 18) u25 25),Z2194,(R u57 Z2914 57),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4112,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1513,Z2394,(R Z3263 u123 123)⟩,⟨Z565,Z1754,Z2623,Z3716⟩,⟨(R (R Z973 u18 18) u19 19),(R u71 Z2004 71),Z2790,Z3934⟩,⟨(R Z1345 u25 25),Z2231,(R u57 Z2951 57),Z4036⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4133,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1572,Z2424,Z3339⟩,⟨(R u70 Z661 70),Z1814,Z2652,Z3786⟩,⟨(R u70 Z1099 70),(R u121 Z2096 121),(R u53 Z2817 53),Z3968⟩,⟨Z1377,Z2259,Z3052,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4078 u29 29),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1404,Z2323,(R u121 Z3144 121)⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,(R u65 Z1673 65),(R u121 Z2522 121),Z3515⟩,⟨(R u71 Z729 71),(R u53 Z1866 53),Z2678,Z3859⟩,⟨(R u121 Z1246 121),Z2156,Z2888,Z4004⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4098 u96 96),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1466,Z2363,Z3211⟩,⟨Z525,Z1727,Z2586,Z3620⟩,⟨(R Z895 u81 81),(R u7 Z1965 7),Z2695,Z3906⟩,⟨Z1301,Z2205,(R u57 (R (R Z2929 u25 25) u49 49) 57),Z4022⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4117,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1525,(R u112 Z2409 112),(R u64 Z3269 64)⟩,⟨Z577,Z1778,Z2633,Z3722⟩,⟨Z979,(R Z2035 u48 48),Z2794,Z3942⟩,⟨Z1350,Z2238,(R u57 Z2955 57),Z4041⟩⟩,⟨⟨⟨Z421,Z4138,Z421,Z421⟩,Z1578,(R u112 Z2462 112),Z3373⟩,⟨(R u70 Z670 70),Z1824,Z2656,Z3792⟩,⟨(R Z1105 u85 85),(R u121 Z2104 121),Z2839,Z3978⟩,⟨Z1381,Z2263,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4083 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1411,Z2327,(R u64 Z3172 64)⟩,⟨(R (R Z495 u3 3) u9 9),(R u65 Z1681 65),(R Z2562 u49 49),Z3568⟩,⟨Z739,(R (R Z1902 u69 69) u117 117),Z2682,Z3866⟩,⟨(R u121 Z1258 121),(R Z2166 u122 122),Z2897,Z4010⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4102,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1478 u85 85),(R u112 Z2368 112),Z3251⟩,⟨Z551,Z1736,(R Z2592 u122 122),Z3658⟩,⟨Z933,(R u71 Z1991 71),Z2753,(R Z3914 u96 96)⟩,⟨Z1312,(R Z2219 u123 123),(R u121 Z2942 121),Z4028⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4122,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1530 u96 96),(R u112 Z2413 112),(R u64 Z3277 64)⟩,⟨Z609,Z1789,(R Z2644 u123 123),Z3763⟩,⟨Z998,(R u112 Z2051 112),(R Z2801 u117 117),Z3950⟩,⟨Z1365,Z2251,(R u57 Z3002 57),Z4046⟩⟩,⟨⟨⟨Z450,Z4150,Z450,Z450⟩,(R Z1583 u96 96),(R u112 Z2468 112),Z3385⟩,⟨(R u70 Z677 70),Z1832,Z2660,Z3823⟩,⟨(R u71 Z1153 71),Z2112,Z2850,Z3985⟩,⟨Z1385,(R u112 Z2267 112),(R (R Z3104 u122 122) u128 128),(R Z4064 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1390,Z2278,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z463,Z4156,Z463,Z463⟩,(R u64 Z1591 64),(R (R u112 Z2482 112) u128 128),Z3433⟩,⟨(R u71 Z714 71),Z1842,Z2665,Z3835⟩,⟨Z1193,Z2139,(R Z2858 u117 117),(R Z3990 u96 96)⟩⟩,⟨⟨⟨Z189,(R Z4089 u29 29),Z189,Z189⟩,(R Z1422 u96 96),Z2336,Z3194⟩,⟨Z507,Z1693,Z2568,Z3575⟩,⟨(R Z786 u96 96),(R u70 Z1941 70),Z2687,Z3881⟩,⟨(R (R Z1291 u18 18) u25 25),Z2181,(R Z2909 u128 128),Z4015⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4109,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1494,Z2380,(R (R Z3259 u123 123) u128 128)⟩,⟨Z559,Z1745,(R (R Z2618 u19 19) u49 49),Z3712⟩,⟨(R Z950 u81 81),(R u71 Z2000 71),(R u53 Z2761 53),Z3926⟩,⟨(R Z1321 u122 122),Z2225,(R u57 Z2948 57),Z4033⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4129,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1541,Z2419,Z3331⟩,⟨(R Z628 u69 69),Z1798,Z2649,Z3782⟩,⟨Z1003,(R u57 Z2070 57),(R u53 Z2807 53),Z3960⟩,⟨(R Z1374 u123 123),(R u112 Z2256 112),(R u57 Z3013 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4075,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1394,Z2309,(R u121 Z3137 121)⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,(R u64 Z1602 64),(R (R u112 Z2486 112) u128 128),Z3508⟩,⟨(R u71 Z723 71),Z1850,Z2675,Z3841⟩,⟨(R Z1213 u96 96),Z2148,Z2875,Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4093 u96 96),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1455,(R u112 Z2358 112),(R (R Z3207 u122 122) u128 128)⟩,⟨Z521,Z1721,Z2579,Z3598⟩,⟨Z889,(R u70 Z1949 70),Z2691,Z3901⟩,⟨Z1296,Z2195,(R u57 Z2917 57),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4113,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1514,Z2395,(R u64 Z3265 64)⟩,⟨Z570,Z1763,Z2626,Z3718⟩,⟨(R (R Z975 u18 18) u19 19),Z2005,Z2791,Z3936⟩,⟨(R (R Z1346 u19 19) u25 25),Z2232,(R u57 Z2952 57),Z4037⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4134,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1573,Z2425,Z3341⟩,⟨(R u70 Z664 70),Z1817,Z2653,Z3787⟩,⟨(R u70 Z1100 70),(R u121 Z2098 121),(R u53 Z2818 53),Z3972⟩,⟨Z1378,(R u112 Z2260 112),Z3076,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4079 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1405,Z2324,(R u121 Z3150 121)⟩,⟨Z481,(R u65 Z1675 65),(R u121 Z2528 121),Z3563⟩,⟨(R u71 Z730 71),Z1883,Z2679,Z3861⟩,⟨(R u121 Z1249 121),Z2161,Z2891,Z4007⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4099 u96 96),(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1475 u85 85),Z2365,(R u64 Z3219 64)⟩,⟨Z526,Z1730,(R Z2588 u122 122),Z3652⟩,⟨(R Z896 u81 81),(R u7 Z1967 7),Z2696,Z3908⟩,⟨Z1306,Z2209,(R u121 Z2939 121),Z4023⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4119,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1526,(R u112 Z2410 112),(R u64 Z3271 64)⟩,⟨Z578,Z1780,Z2639,Z3724⟩,⟨Z988,(R u112 Z2042 112),Z2796,Z3944⟩,⟨Z1353,Z2239,(R u57 Z2956 57),Z4042⟩⟩,⟨⟨⟨Z434,Z4139,Z434,Z434⟩,Z1579,(R u112 Z2463 112),Z3380⟩,⟨(R u70 Z673 70),Z1825,Z2657,Z3801⟩,⟨(R u71 Z1142 71),(R u121 Z2106 121),Z2840,Z3980⟩,⟨Z1382,Z2264,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4084 u29 29),Z161,Z161⟩,Z1415,Z2328,(R u64 Z3173 64)⟩,⟨(R (R Z496 u3 3) u9 9),(R u65 Z1682 65),(R (R Z2563 u18 18) u49 49),Z3569⟩,⟨Z751,(R u6 Z1918 6),Z2683,Z3874⟩,⟨(R u121 Z1261 121),(R Z2167 u122 122),Z2904,Z4011⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4103,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1479 u85 85),(R u112 Z2369 112),Z3252⟩,⟨Z552,Z1741,(R Z2593 u122 122),Z3696⟩,⟨Z942,(R u71 Z1993 71),(R u53 Z2754 53),Z3916⟩,⟨(R Z1317 u122 122),(R Z2220 u123 123),(R u121 Z2943 121),Z4029⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4123,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1531 u96 96),(R u112 Z2414 112),(R u64 Z3279 64)⟩,⟨Z616,Z1794,(R Z2645 u123 123),Z3775⟩,⟨Z999,(R u112 Z2054 112),(R Z2802 u117 117),(R Z3952 u29 29)⟩,⟨(R Z1370 u123 123),Z2252,(R u57 Z3003 57),Z4047⟩⟩,⟨⟨⟨Z451,Z4151,Z451,Z451⟩,(R Z1584 u96 96),(R u112 Z2470 112),Z3386⟩,⟨(R u70 Z679 70),Z1833,Z2661,Z3827⟩,⟨(R u71 Z1155 71),Z2117,(R Z2853 u117 117),Z3986⟩,⟨Z1386,(R u112 Z2268 112),Z3105,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1391,Z2299,(R u57 Z3117 57)⟩,⟨⟨Z466,Z4157,Z466,Z466⟩,Z1595,(R u112 Z2483 112),Z3436⟩,⟨(R u71 Z717 71),Z1847,Z2666,Z3837⟩,⟨Z1196,Z2140,Z2859,Z3992⟩⟩,⟨⟨⟨Z190,(R Z4090 u96 96),Z190,Z190⟩,(R Z1423 u96 96),(R Z2353 u48 48),Z3204⟩,⟨Z510,Z1704,Z2570,Z3577⟩,⟨Z882,(R u70 Z1944 70),Z2688,Z3883⟩,⟨(R Z1292 u25 25),Z2191,(R Z2910 u128 128),Z4016⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4110,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1505 u22 22) u29 29),Z2382,(R (R Z3260 u123 123) u128 128)⟩,⟨Z561,Z1746,(R Z2619 u19 19),Z3713⟩,⟨Z951,(R u71 Z2002 71),Z2764,Z3928⟩,⟨Z1322,Z2226,(R u57 Z2949 57),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4130,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1555 u23 23) u29 29),Z2420,Z3335⟩,⟨(R u6 Z650 6),Z1799,Z2650,Z3783⟩,⟨(R u70 Z1095 70),(R u57 Z2076 57),(R u53 Z2808 53),Z3962⟩,⟨Z1375,Z2257,(R u57 Z3014 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4076,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1395,Z2311,(R u121 Z3138 121)⟩,⟨⟨Z472,Z4165,Z472,Z472⟩,(R u64 Z1603 64),(R (R u112 Z2487 112) u128 128),Z3509⟩,⟨(R u71 Z726 71),Z1851,Z2676,Z3854⟩,⟨(R Z1214 u96 96),Z2152,Z2882,Z4001⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4095 u96 96),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1457,(R u112 Z2359 112),(R Z3209 u122 122)⟩,⟨Z522,Z1724,Z2580,Z3610⟩,⟨(R Z892 u81 81),(R u70 Z1950 70),Z2692,Z3902⟩,⟨Z1297,Z2196,(R u57 Z2919 57),Z4020⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4114,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1516,Z2399,(R u64 Z3266 64)⟩,⟨Z574,Z1775,Z2630,Z3719⟩,⟨(R Z976 u19 19),Z2011,Z2792,Z3938⟩,⟨(R Z1347 u19 19),Z2233,(R u57 Z2953 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4136,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1575,Z2427,Z3352⟩,⟨(R u70 Z667 70),Z1820,Z2654,Z3789⟩,⟨(R u70 Z1102 70),(R u121 Z2100 121),Z2837,Z3974⟩,⟨Z1379,(R u112 Z2261 112),Z3098,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4080 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1409,Z2325,(R Z3155 u117 117)⟩,⟨Z484,(R u65 Z1676 65),(R (R Z2537 u81 81) u117 117),Z3564⟩,⟨(R u71 Z732 71),Z1889,Z2680,Z3862⟩,⟨(R u121 Z1252 121),(R Z2164 u122 122),Z2892,Z4008⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4100 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1476 u85 85),(R u112 Z2366 112),(R u64 Z3220 64)⟩,⟨Z527,Z1731,(R Z2589 u122 122),Z3653⟩,⟨Z929,(R u7 Z1977 7),Z2697,Z3910⟩,⟨Z1307,Z2214,(R u121 Z2940 121),Z4025⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4120,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1528 u96 96),(R u112 Z2411 112),(R u64 Z3273 64)⟩,⟨Z579,Z1784,(R Z2641 u123 123),Z3735⟩,⟨Z992,(R u112 Z2045 112),Z2797,Z3946⟩,⟨Z1354,Z2243,(R u57 Z3000 57),Z4044⟩⟩,⟨⟨⟨Z437,Z4147,Z437,Z437⟩,(R Z1581 u96 96),(R u112 Z2465 112),Z3382⟩,⟨(R u70 Z674 70),Z1828,Z2658,Z3803⟩,⟨(R u71 Z1144 71),(R u121 Z2107 121),Z2841,Z3982⟩,⟨Z1383,Z2265,(R (R Z3102 u122 122) u123 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z4086 u29 29),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1416,Z2329,Z3183⟩,⟨Z503,(R u65 Z1684 65),(R (R Z2564 u18 18) u49 49),Z3570⟩,⟨(R u112 Z769 112),(R u6 Z1923 6),Z2684,Z3875⟩,⟨(R Z1263 u81 81),(R Z2168 u122 122),(R Z2906 u128 128),Z4012⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4104,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R Z1480 u85 85),(R u112 Z2371 112),Z3253⟩,⟨Z553,Z1742,Z2594,Z3707⟩,⟨(R Z945 u81 81),(R u71 Z1994 71),(R u53 Z2755 53),Z3918⟩,⟨(R Z1318 u122 122),(R Z2221 u123 123),(R u121 Z2944 121),Z4030⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4125,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1533 u96 96),(R u112 Z2415 112),(R u64 Z3282 64)⟩,⟨Z622,Z1795,(R Z2646 u123 123),Z3776⟩,⟨Z1000,Z2060,(R Z2803 u117 117),(R Z3954 u96 96)⟩,⟨(R Z1371 u123 123),Z2253,(R u57 Z3010 57),Z4048⟩⟩,⟨⟨⟨Z457,Z4152,Z457,Z457⟩,(R Z1585 u96 96),(R u112 Z2472 112),Z3390⟩,⟨Z682,Z1836,Z2662,Z3828⟩,⟨(R u71 Z1156 71),Z2126,(R Z2854 u117 117),(R Z3987 u29 29)⟩,⟨Z1387,Z2269,(R u57 Z3106 57),Z4066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
