import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2313253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 66524279021593) (lf 131956831289446) (lf 66524279021593) (lf 66524279021593)) (lf 51133398212635) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (lf 140200551866543) (lf 53332690034767) (lf 1153058410315186360)) (node (node (lf 12684894365) (lf 1572881) (lf 12684894365) (lf 12684894365)) (lf 1044945627757707400) (lf 108203214782563847118798918) (lf 9445881521099733975230)) (node (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 132505178595533) (lf 68727060930605) (lf 3227927))) (node (node (node (lf 13422952585) (lf 3440987) (lf 13422952585) (lf 13422952585)) (lf 94905178115550791936065562) (lf 9224371956933029675210) (lf 974947)) (node (node (lf 12282224791) (lf 3506559) (lf 12282224791) (lf 12282224791)) (lf 141300197728441) (lf 140202833862815) (lf 16980598971)) (node (node (lf 10805829783) (lf 16643981329) (lf 10805829783) (lf 10805829783)) (lf 128657491869899) (lf 66527500755017) (lf 141304224751809)) (node (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (lf 6107586579) (lf 62129856929895) (lf 3424553))) (node (node (node (lf 385055) (lf 3342691) (lf 385055) (lf 385055)) (lf 68723570810909) (lf 53332555767885) (lf 137455464251602)) (node (node (lf 828750302635278472) (lf 16107044869) (lf 828750302635278472) (lf 828750302635278472)) (lf 117111747322053) (lf 123710025212113) (lf 139105067180221)) (node (node (lf 123705863938201) (lf 128653061865496) (lf 123705863938201) (lf 123705863938201)) (lf 15906480325) (lf 136905372803273) (lf 3195139)) (node (node (lf 1387141674337476658) (lf 17047224446) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 1098995421161226388) (lf 140203907735787) (lf 3473717))) (node (node (node (lf 1187977) (lf 3408241) (lf 1187977) (lf 1187977)) (lf 69823216672815) (lf 139103053766861) (lf 2040055)) (node (node (lf 119859250970779) (lf 15435874311) (lf 119859250970779) (lf 119859250970779)) (lf 44535120453701) (lf 1594332549051342914) (lf 14093884496544902529086)) (node (node (lf 10920940896786848227366) (lf 16643981352) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 13893198023) (lf 109412288167125515646877738) (lf 3260685)) (node (node (lf 104465954168982) (lf 138552693194836) (lf 104465954168982) (lf 104465954168982)) (lf 8120868937) (lf 9372026984762366017710) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 136901614297241) (lf 131957099724906) (lf 136901614297241) (lf 136901614297241)) (lf 104576584825608357357961242) (lf 132507191877809)) (node (node (lf 10470228117) (lf 3375485) (lf 10470228117) (lf 10470228117)) (lf 7084410014100092207262) (lf 69825498701855) (lf 8389615723)) (node (node (lf 14832607389) (lf 14227767313) (lf 14832607389) (lf 14832607389)) (lf 58829040083011) (lf 108203214782563297027211302) (lf 141304359002361)) (node (node (lf 3154468903) (lf 119858981978166) (lf 3154468903) (lf 3154468903)) (lf 132505178579145) (lf 16175177963) (lf 3195163))) (node (node (node (lf 368669) (lf 3342685) (lf 368669) (lf 368669)) (lf 137451705696443) (lf 9224362949183415074970) (lf 1007699)) (node (node (lf 2214797333) (lf 10200743941) (lf 2214797333) (lf 2214797333)) (lf 9445602264933595545776) (lf 140202699612367) (lf 16846250203)) (node (node (lf 12819095707) (lf 17046683665) (lf 12819095707) (lf 12819095707)) (lf 7315497035) (lf 66528037642281) (lf 141303956250849)) (node (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1744981) (lf 62129856897071) (lf 3195179))) (node (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (lf 139100906021021) (lf 68725987057693) (lf 2072821)) (node (node (lf 50031738724379) (lf 139271) (lf 50031738724379) (lf 50031738724379)) (lf 116561924391109) (lf 123710025113761) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 139648178307096) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5436465227) (lf 61030211084363) (lf 3350935)) (node (node (lf 1387141674337476628) (lf 126457259802696) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14967005335) (lf 132507192058063) (lf 3408183))) (node (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 106115691405495) (lf 123709890928797) (lf 17114783927)) (node (node (lf 6241361947) (lf 16912449543) (lf 6241361947) (lf 6241361947)) (lf 5436416009) (lf 2007273) (lf 115457101795695841518534718)) (node (node (lf 10920940896786848227336) (lf 12482723892) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 16040714439) (lf 1126030764565946570) (lf 3211535)) (node (node (lf 1107989974287310998) (lf 128657491050586) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6510157849) (lf 9372022478413690945710) (lf 3350935)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 136351858475160) (lf 136355548954736) (lf 136351858475160) (lf 136351858475160)) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 141300197744829) (lf 15101321435) (lf 8523833435)) (node (node (lf 4228128799) (lf 15033171985) (lf 4228128799) (lf 4228128799)) (lf 12175256455500821782594) (lf 135255904026855) (lf 141304358969585)) (node (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (lf 8855378520966094717072) (lf 15906726093) (lf 3178785))) (node (node (node (lf 1679505) (lf 3375457) (lf 1679505) (lf 1679505)) (lf 137451705688218) (lf 53332555817037) (lf 679987)) (node (node (lf 88520954929301) (lf 12482723845) (lf 88520954929301) (lf 88520954929301)) (lf 9445602263833815416992) (lf 9371954918371161129118) (lf 2072701)) (node (node (lf 14966841503) (lf 100065759117336) (lf 14966841503) (lf 14966841503)) (lf 14027432139) (lf 16712016103) (lf 9482770506747171700960)) (node (node (lf 131954281685136) (lf 14228652116) (lf 131954281685136) (lf 131954281685136)) (lf 12544200348022960848916) (lf 61030076833871) (lf 3522861))) (node (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (lf 138551150198940) (lf 105181121517887267174711324) (lf 8523817079)) (node (node (lf 10404368998033204142098) (lf 425991) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 56630151028807) (lf 1013431976714698912) (lf 9445872513900345000124)) (node (node (lf 56628003282983) (lf 1572904) (lf 56628003282983) (lf 56628003282983)) (lf 6375989323) (lf 59930564976683) (lf 3547567)) (node (node (lf 34638307680279) (lf 138551887888456) (lf 34638307680279) (lf 34638307680279)) (lf 122059885166742) (lf 140203773485287) (lf 3178809))) (node (node (node (lf 5570224147) (lf 3506547) (lf 5570224147) (lf 5570224147)) (lf 106115691372719) (lf 139103053717661) (lf 2039929)) (node (node (lf 6241361941) (lf 327697) (lf 6241361941) (lf 6241361941)) (lf 110514274869385) (lf 1941701) (lf 141304358887647)) (node (node (lf 1342130966160048171) (lf 14630469684) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 62127843434569) (lf 137454927306954) (lf 3326223)) (node (node (lf 31339772813337) (lf 139652607492186) (lf 31339772813337) (lf 31339772813337)) (lf 1549304248150851608) (lf 62129856913489) (lf 3227973)))) (node (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (lf 121510733373595) (lf 9445818464107209818288)) (node (node (lf 10256632915856673923078) (lf 3383707) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 141300197744817) (lf 15101321423) (lf 8255135803)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 129207314800843) (lf 1908841) (lf 141304358904001)) (node (node (lf 16040583343) (lf 12886425658) (lf 16040583343) (lf 16040583343)) (lf 6107603027) (lf 139104396091597) (lf 3309863))) (node (node (node (lf 385041) (lf 3162467) (lf 385041) (lf 385041)) (lf 68723570860085) (lf 68725718605909) (lf 2007251)) (node (node (lf 101715094446217) (lf 14630469637) (lf 101715094446217) (lf 101715094446217)) (lf 6644392003) (lf 6510338129) (lf 1711436586065559612)) (node (node (lf 106113677910169) (lf 116558433779736) (lf 106113677910169) (lf 106113677910169)) (lf 14027432133) (lf 136904835915977) (lf 9482770504547611443392)) (node (node (lf 3959873587) (lf 15705047146) (lf 3959873587) (lf 3959873587)) (lf 134704470204565) (lf 69826438291535) (lf 3326257))) (node (node (node (lf 139273) (lf 3342701) (lf 139273) (lf 139273)) (lf 34638576148511) (lf 123709890977949) (lf 8523800631)) (node (node (lf 120409073901723) (lf 13422362631) (lf 120409073901723) (lf 120409073901723)) (lf 15503794375) (lf 1153045214430625952) (lf 2089087)) (node (node (lf 10847144912193109417990) (lf 15033172008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14027448523) (lf 109412288176133265261609034) (lf 3293449)) (node (node (lf 93696104703966975552176150) (lf 126458065109076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1108007568218308758) (lf 140203773485231) (lf 3440955))) (node (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 140200686117023) (lf 9298167940976811278492) (lf 1153058410315284712)) (node (node (lf 10537361557) (lf 12214255633) (lf 10537361557) (lf 10537361557)) (lf 128106595131529) (lf 61029942616163) (lf 140204578693311)) (node (node (lf 4094042157) (lf 16107044916) (lf 4094042157) (lf 4094042157)) (lf 62128917192777) (lf 62129722712109) (lf 3227925)) (node (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (lf 52233044189259) (lf 13577312605488510795824) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 11511308765289750265880) (lf 136354877866086) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 52232909905995) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (lf 140200551866527) (lf 69825498701915) (lf 1153058410180968632)) (node (node (lf 14832378013) (lf 1573009) (lf 14832378013) (lf 14832378013)) (lf 1044949476249747592) (lf 108203214782563847118798886) (lf 9445881521099197104318)) (node (node (lf 3288719403) (lf 12886392886) (lf 3288719403) (lf 3288719403)) (lf 123709085573321) (lf 13429734148749316948012) (lf 3277079))) (node (node (node (lf 237585) (lf 3490139) (lf 237585) (lf 237585)) (lf 94905178124557991190806554) (lf 8191345281055680184474) (lf 974931)) (node (node (lf 100066162573463) (lf 3539327) (lf 100066162573463) (lf 100066162573463)) (lf 106115557105825) (lf 14967070927) (lf 17114816747)) (node (node (lf 12819112095) (lf 16644186232) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 66527500754985) (lf 141304224686305)) (node (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (lf 1745107) (lf 69826572574827) (lf 3457321))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (lf 11658617006051033448476) (lf 68725987057749) (lf 16980582645)) (node (node (lf 828750302635262088) (lf 16643981317) (lf 828750302635262088) (lf 828750302635262088)) (lf 13758963909) (lf 141302345490653) (lf 139105067049149)) (node (node (lf 123708011454621) (lf 131951596797976) (lf 123708011454621) (lf 123708011454621)) (lf 15906611405) (lf 1117024664621465800) (lf 3219847)) (node (node (lf 11363464596172608782356) (lf 116561655005256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 9003002017000365523092) (lf 132507192090831) (lf 3506485))) (node (node (node (lf 1319057) (lf 3441009) (lf 1319057) (lf 1319057)) (lf 69823216672799) (lf 139103053766813) (lf 16712130743)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 4899528773) (lf 15906709701) (lf 14093884496544902398014)) (node (node (lf 10920940892388331929608) (lf 16912449576) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14966972619) (lf 109412288176132714901618730) (lf 3293453)) (node (node (lf 135252682408119) (lf 139652204838996) (lf 135252682408119) (lf 135252682408119)) (lf 5704851481) (lf 8855513644349823500462) (lf 3211583)))) (node (node (node (node (lf 1161964988953313284) (lf 3211601) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 104576584825608357357895706) (lf 132507057660081)) (node (node (lf 14228324501) (lf 3391869) (lf 14228324501) (lf 14228324501)) (lf 9371810785588483047582) (lf 69825364451407) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 14228267092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 58829979623499) (lf 131407277777095) (lf 141304359002353)) (node (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (lf 132506252353741) (lf 139104396091627) (lf 3244315))) (node (node (node (lf 630829) (lf 3211615) (lf 630829) (lf 630829)) (lf 1126004373065261210) (lf 9224371956382669815962) (lf 1007667)) (node (node (lf 1677893641) (lf 327685) (lf 1677893641) (lf 1677893641)) (lf 9445602264933595545760) (lf 140202699612319) (lf 16846250171)) (node (node (lf 14966579355) (lf 17046839422) (lf 14966579355) (lf 14966579355)) (lf 6241787981) (lf 62129453998121) (lf 141303956250817)) (node (node (lf 132504104607919) (lf 138550948364346) (lf 132504104607919) (lf 132504104607919)) (lf 51132995624981) (lf 69826572574799) (lf 3244331))) (node (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 139101174472861) (lf 68725718556749) (lf 16980549845)) (node (node (lf 50031738740763) (lf 1187847) (lf 50031738740763) (lf 50031738740763)) (lf 1630279) (lf 141302345490593) (lf 139104127525053)) (node (node (lf 8265006124671624773776) (lf 426024) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6376005711) (lf 61030211084331) (lf 3416479)) (node (node (lf 1499191) (lf 128656283091016) (lf 1499191) (lf 1499191)) (lf 14966907031) (lf 132507192058031) (lf 3424567))) (node (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 106115691405487) (lf 139103322218701) (lf 2023655)) (node (node (lf 2214830101) (lf 17046683655) (lf 2214830101) (lf 2214830101)) (lf 7047028745) (lf 1908933) (lf 141304358985967)) (node (node (lf 58827831877675) (lf 1572916) (lf 58827831877675) (lf 58827831877675)) (lf 16040845519) (lf 137454927315179) (lf 3244303)) (node (node (lf 135252682399894) (lf 131956025983066) (lf 135252682399894) (lf 135252682399894)) (lf 8120967193) (lf 1974385) (lf 3547567)))) (node (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 136352328261784) (lf 138554572243056) (lf 136352328261784) (lf 136352328261784)) (lf 138003676373211) (lf 9445818464107210014928)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 106115691389089) (lf 123710025195727) (lf 8523833403)) (node (node (lf 2080595991) (lf 15033573472) (lf 2080595991) (lf 2080595991)) (lf 12175328513094859710530) (lf 130857454854342) (lf 141304358969569)) (node (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (lf 8855446076609906966672) (lf 139104127639757) (lf 3211553))) (node (node (node (lf 1679517) (lf 3408225) (lf 1679517) (lf 1679517)) (lf 1548349) (lf 68725987057755) (lf 13651140118577370775602)) (node (node (lf 84122774184073) (lf 1572869) (lf 84122774184073) (lf 84122774184073)) (lf 5033730115) (lf 1843297) (lf 68726792364093)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758980293) (lf 15638257865) (lf 9482770506747171700928)) (node (node (lf 3691421747) (lf 14631305306) (lf 3691421747) (lf 3691421747)) (lf 121510330785989) (lf 61030076833839) (lf 3178801))) (node (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (lf 138551351550108) (lf 123709890978005) (lf 8121147495)) (node (node (lf 102815008792731) (lf 12214255623) (lf 102815008792731) (lf 102815008792731)) (lf 12027628456416746422278) (lf 1153045214564941984) (lf 9445872513899808129212)) (node (node (lf 56628540153895) (lf 13422362664) (lf 56628540153895) (lf 56628540153895)) (lf 7449731147) (lf 61030076801099) (lf 3383707)) (node (node (lf 34638307581975) (lf 139651399532616) (lf 34638307581975) (lf 34638307581975)) (lf 135254830104726) (lf 131407411994831) (lf 3211577))) (node (node (node (lf 3422773267) (lf 3539315) (lf 3422773267) (lf 3422773267)) (lf 106115691372703) (lf 9298167940976811344076) (lf 1693419988264484920)) (node (node (lf 6241624093) (lf 1187880) (lf 6241624093) (lf 6241624093)) (lf 128107132035271) (lf 2007237) (lf 141304358887615)) (node (node (lf 3288703019) (lf 15033172020) (lf 3288703019) (lf 3288703019)) (lf 62128917192783) (lf 1941613) (lf 3490067)) (node (node (lf 66524279136309) (lf 126458870415456) (lf 66524279136309) (lf 66524279136309)) (lf 1549304248956157976) (lf 13577312605488510992464) (lf 3342661)))) (node (node (node (node (lf 40134926082057) (lf 3342681) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576050203) (lf 139654889193596) (lf 34638576050203) (lf 34638576050203)) (lf 122610245066955) (lf 9445818464106941382832)) (node (node (lf 100615985504407) (lf 3408255) (lf 100615985504407) (lf 100615985504407)) (lf 141300197744801) (lf 17114603743) (lf 17114833147)) (node (node (lf 6375596055) (lf 15704662122) (lf 6375596055) (lf 6375596055)) (lf 119860593524939) (lf 66528037642343) (lf 141304358772929)) (node (node (lf 130854635831471) (lf 109963645616186) (lf 130854635831471) (lf 130854635831471)) (lf 5704933443) (lf 16980484301) (lf 3326247))) (node (node (node (lf 647185) (lf 3195235) (lf 647185) (lf 647185)) (lf 68723570860077) (lf 51133398294557) (lf 2056439)) (node (node (lf 720660063086346376) (lf 15033171973) (lf 720660063086346376) (lf 720660063086346376)) (lf 97322144410151951708749891) (lf 6510321745) (lf 14020088513050138345532)) (node (node (lf 123705863954585) (lf 119856968712216) (lf 123705863954585) (lf 123705863954585)) (lf 14832771277) (lf 16712081641) (lf 9482761497348356702400)) (node (node (lf 3691405331) (lf 16107700336) (lf 3691405331) (lf 3691405331)) (lf 1098999269653364932) (lf 69826438291503) (lf 3375413))) (node (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 69823216705591) (lf 121510733455565) (lf 7986798647)) (node (node (lf 102265185861787) (lf 14227767303) (lf 102265185861787) (lf 102265185861787)) (lf 15503843527) (lf 7181492323) (lf 69827243532351)) (node (node (lf 31339370061863) (lf 15435874344) (lf 31339370061863) (lf 31339370061863)) (lf 14027448519) (lf 109412288176133265261609002) (lf 3178765)) (node (node (lf 93696104730989123407757334) (lf 128657088397396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510256201) (lf 140203773452495) (lf 3506491))) (node (node (node (lf 29138736029715) (lf 3424633) (lf 29138736029715) (lf 29138736029715)) (lf 105015911309487) (lf 9298154428528259072156) (lf 9445854497302812360888)) (node (node (lf 12684861595) (lf 12215001142) (lf 12684861595) (lf 12684861595)) (lf 1044949476249747652) (lf 61029942616103) (lf 140203773386943)) (node (node (lf 7315267629) (lf 16643981364) (lf 7315267629) (lf 7315267629)) (lf 101553310987325458780586000) (lf 68726792478797) (lf 3277077)) (node (node (lf 31339638497305) (lf 138553498501216) (lf 31339638497305) (lf 31339638497305)) (lf 52233044189211) (lf 13577312605488242360368) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 106115288719513) (lf 138553901154406) (lf 106115288719513) (lf 106115288719513)) (lf 52232909840411) (lf 141303419363561)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 140200551833775) (lf 53332690034719) (lf 2056315)) (node (node (lf 12684861589) (lf 13422362641) (lf 12684861589) (lf 12684861589)) (lf 1044949476249731208) (lf 108203214755541699262988326) (lf 9445881518900173848766)) (node (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (lf 132506252353743) (lf 13429788191944845393964) (lf 3490073))) (node (node (node (lf 368657) (lf 3178845) (lf 368657) (lf 368657)) (lf 105016045559963) (lf 9224371956933029675162) (lf 974899)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 141300197728433) (lf 17114587355) (lf 17114816731)) (node (node (lf 14966595743) (lf 16912449553) (lf 14966595743) (lf 14966595743)) (lf 5436448843) (lf 57731273269289) (lf 141304224686273)) (node (node (lf 11215841098488869093392) (lf 128655343566906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14698586323) (lf 69826572574823) (lf 3522857))) (node (node (node (lf 647215) (lf 3408231) (lf 647215) (lf 647215)) (lf 106115557187741) (lf 53332555767837) (lf 2040053)) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (lf 14295834821) (lf 123710025212065) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 136349643374616) (lf 123708011454617) (lf 123708011454617)) (lf 8707854109071898132676) (lf 1925227) (lf 3227907)) (node (node (lf 1387139475112869908) (lf 119860189937736) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1098999269653250196) (lf 132507192090799) (lf 3522869))) (node (node (node (lf 1450129) (lf 3457393) (lf 1450129) (lf 1450129)) (lf 11732412989545260630046) (lf 123709890928845) (lf 17114783975)) (node (node (lf 1946378261) (lf 16107044871) (lf 1946378261) (lf 1946378261)) (lf 5436416071) (lf 1941737) (lf 14093884496544365527102)) (node (node (lf 10920940896786378440712) (lf 17046683688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 16040714443) (lf 138004750246123) (lf 3326221)) (node (node (lf 1107989974287310998) (lf 123159932829786) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8120868889) (lf 9372026984762365821102) (lf 3277119)))) (node (node (node (node (lf 73733) (lf 3342673) (lf 73733) (lf 73733)) (node (lf 105565532897432) (lf 138554169589866) (lf 105565532897432) (lf 105565532897432)) (lf 104576584816600607743361050) (lf 141303419314385)) (node (node (lf 14228357269) (lf 3416479) (lf 14228357269) (lf 14228357269)) (lf 106115691421873) (lf 69825364451359) (lf 8389615675)) (node (node (lf 1302559) (lf 14630469649) (lf 1302559) (lf 1302559)) (lf 58829979639883) (lf 135805324288199) (lf 141304359002337)) (node (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (lf 132506252353737) (lf 132507057873101) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1126004373065261210) (lf 1810525) (lf 811091)) (node (node (lf 3825410069) (lf 425989) (lf 3825410069) (lf 3825410069)) (lf 9445602264933595480224) (lf 17114587343) (lf 16846119099)) (node (node (lf 12819095703) (lf 10200875032) (lf 12819095703) (lf 12819095703)) (lf 7315529805) (lf 66527500509225) (lf 141303956119745)) (node (node (lf 105564995960976) (lf 139650460008506) (lf 105564995960976) (lf 105564995960976)) (lf 6241820693) (lf 69826572574767) (lf 3260715))) (node (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (lf 105565801365660) (lf 68725718556701) (lf 2007253)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 43435608825923) (lf 141302345474257) (lf 9445872513900345131228)) (node (node (lf 8265006124671624741008) (lf 12214255656) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449747535) (lf 59930565173323) (lf 3449251)) (node (node (lf 34638441930791) (lf 131954818023496) (lf 34638441930791) (lf 34638441930791)) (lf 16577716375) (lf 140203907735759) (lf 3473719))) (node (node (node (lf 5570207763) (lf 3424627) (lf 5570207763) (lf 5570207763)) (lf 106115691405471) (lf 139103322218653) (lf 16577781943)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 99135754491495030974873608) (lf 16443613381) (lf 141304358985919)) (node (node (lf 58827831894059) (lf 13422362676) (lf 58827831894059) (lf 58827831894059)) (lf 8781650092566125297862) (lf 130857723322570) (lf 3260687)) (node (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 8120770585) (lf 62129856946281) (lf 3424579)))) (node (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 122610379350171) (lf 9445818464107210014896)) (node (node (lf 10256524826167014998022) (lf 3539325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 141300197744825) (lf 140202833862875) (lf 8255266907)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 120410416455883) (lf 135255501365446) (lf 141304358969537)) (node (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 8855446076609772716176) (lf 16980517101) (lf 3277089))) (node (node (node (lf 13691486352) (lf 3490145) (lf 13691486352) (lf 13691486352)) (lf 33539064504365) (lf 53332555816989) (lf 2023669)) (node (node (lf 101715631349911) (lf 13422362629) (lf 101715631349911) (lf 101715631349911)) (lf 5033746499) (lf 6510338141) (lf 1711436586065690716)) (node (node (lf 1318945) (lf 12886147096) (lf 1318945) (lf 1318945)) (lf 14832738507) (lf 136905372803303) (lf 9482770506747171569856)) (node (node (lf 3959857203) (lf 15033958496) (lf 3959857203) (lf 3959857203)) (lf 117112149942421) (lf 69826438324303) (lf 3211569))) (node (node (node (lf 113261375897744) (lf 3178861) (lf 113261375897744) (lf 113261375897744)) (lf 1564735) (lf 123709890977997) (lf 8121147447)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 13893181639) (lf 9445746397716005126304) (lf 9335178535360133824700)) (node (node (lf 56628540203047) (lf 14227767336) (lf 56628540203047) (lf 56628540203047)) (lf 6375989319) (lf 61030076801067) (lf 3178761)) (node (node (lf 93696104730989123407855654) (lf 119860995244116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 135254024700054) (lf 131407411994799) (lf 3359035))) (node (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (lf 140200686117047) (lf 8265136760400524181660) (lf 141303956300009)) (node (node (lf 85837127663781805736280084) (lf 426001) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 114912455614601) (lf 134156258181316) (lf 141304358756543)) (node (node (lf 4094009387) (lf 15435874356) (lf 4094009387) (lf 4094009387)) (lf 62127843418185) (lf 68727060930667) (lf 3522835)) (node (node (lf 31339772715033) (lf 128657893703776) (lf 31339772715033) (lf 31339772715033)) (lf 1794139) (lf 13577312605488510992432) (lf 3162439)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 94905178124558541550665770) (lf 122610245001371) (lf 9445818463007429755056)) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (lf 106115557171377) (lf 15101321375) (lf 16980599019)) (node (node (lf 6375858207) (lf 16107044881) (lf 6375858207) (lf 6375858207)) (lf 128656686547147) (lf 62129454243913) (lf 141304224751857)) (node (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 5704933395) (lf 1135039063399416012) (lf 3375401))) (node (node (node (lf 253959) (lf 3260771) (lf 253959) (lf 253959)) (lf 68723570860061) (lf 68725718605901) (lf 2023635)) (node (node (lf 828750302635278484) (lf 15435874309) (lf 828750302635278484) (lf 828750302635278484)) (lf 1613893) (lf 6510321697) (lf 1711436585126035516)) (node (node (lf 123708011454623) (lf 123155503644696) (lf 123708011454623) (lf 123708011454623)) (lf 15906513101) (lf 16175145161) (lf 3162371)) (node (node (lf 3959840787) (lf 16644571256) (lf 3959840787) (lf 3959840787)) (lf 990909030104334484) (lf 110620845065368920025317422) (lf 3391797))) (node (node (node (lf 401425) (lf 3342703) (lf 401425) (lf 401425)) (lf 69823216705583) (lf 139103053766869) (lf 17114800375)) (node (node (lf 119857371906203) (lf 14630469639) (lf 119857371906203) (lf 119857371906203)) (lf 126457663258823) (lf 6913024067) (lf 69826438225983)) (node (node (lf 57728186064937) (lf 15704342568) (lf 57728186064937) (lf 57728186064937)) (lf 14966989007) (lf 109411845445267746617638954) (lf 3195149)) (node (node (lf 93696104730988573316399126) (lf 131955623329876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8120967253) (lf 140203773452463) (lf 3522875))) (node (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (lf 105015911309471) (lf 9298167940976408625308) (lf 1153058410315284664)) (node (node (lf 14832345243) (lf 12482723857) (lf 14832345243) (lf 14832345243)) (lf 936859236700815496) (lf 61029808365639) (lf 9445881521099734106334)) (node (node (lf 7315365933) (lf 16912449588) (lf 7315365933) (lf 7315365933)) (lf 101553901283135817486237712) (lf 68726792478765) (lf 3162391)) (node (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (lf 51133398278219) (lf 13577312604388730732592) (lf 3408201))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 136902151184567) (lf 139653412798566) (lf 136902151184567) (lf 136902151184567)) (lf 104576584825608357357961290) (lf 141303419363537)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 140200551833759) (lf 69825498701903) (lf 8523849851)) (node (node (lf 14832345237) (lf 13422960712) (lf 14832345237) (lf 14832345237)) (lf 1663051) (lf 108203214782563847118569510) (lf 9408965512754617893054)) (node (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (lf 123709085556937) (lf 13429788193594314162220) (lf 3162395))) (node (node (node (lf 630801) (lf 3277149) (lf 630801) (lf 630801)) (lf 104466222637210) (lf 9224371956933029609626) (lf 1007715)) (node (node (lf 3825410071) (lf 1187845) (lf 3825410071) (lf 3825410071)) (lf 7121298999747529801888) (lf 14967070879) (lf 17114816699)) (node (node (lf 10671579287) (lf 16912621692) (lf 10671579287) (lf 10671579287)) (lf 6241755211) (lf 66528037642313) (lf 141304224555201)) (node (node (lf 11216124826914795126800) (lf 131953878499386) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794259) (lf 62129856897103) (lf 3162411))) (node (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 139101174472891) (lf 68725987057741) (lf 16712114389)) (node (node (lf 50029725442067) (lf 17046683653) (lf 50029725442067) (lf 50029725442067)) (lf 14295867589) (lf 141302345490641) (lf 141304224653501)) (node (node (lf 7084274890716363292816) (lf 138548666662936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1695823) (lf 61030211084387) (lf 3326211)) (node (node (lf 1387141674136125460) (lf 123158724870216) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14967005383) (lf 140203907735783) (lf 3359031))) (node (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (lf 11732696719070832476190) (lf 139103322218709) (lf 2089207)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 44535120453641) (lf 16443580613) (lf 14093884494345342271550)) (node (node (lf 89464347826477860678582280) (lf 12214255668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14966972615) (lf 131407546245323) (lf 3162383)) (node (node (lf 135252279746710) (lf 126458467762266) (lf 135252279746710) (lf 135252279746710)) (lf 8120967241) (lf 9372026984762097385646) (lf 3309887)))) (node (node (node (node (lf 172037) (lf 3375445) (lf 172037) (lf 172037)) (node (lf 136352328261814) (lf 139653681234026) (lf 136352328261814) (lf 136352328261814)) (lf 104576584825607806998102042) (lf 141303419314353)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 106115691421857) (lf 12913153249393756454942) (lf 8523833451)) (node (node (lf 2214846487) (lf 14630920282) (lf 2214846487) (lf 2214846487)) (lf 58829979607107) (lf 1108016365787996358) (lf 141304359002305)) (node (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 8265082710607389065360) (lf 16980484331) (lf 3490077))) (node (node (node (lf 1286289) (lf 3342687) (lf 1286289) (lf 1286289)) (lf 137451571470490) (lf 53332555817045) (lf 811059)) (node (node (lf 84626873552489231146975240) (lf 12214255621) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9445602264933327044768) (lf 17114587295) (lf 9372081034554964132026)) (node (node (lf 14966579351) (lf 10200973336) (lf 14966579351) (lf 14966579351)) (lf 7315628109) (lf 16175145191) (lf 141303419248833)) (node (node (lf 131953275027600) (lf 13423345736) (lf 131953275027600) (lf 131953275027600)) (lf 5704818709) (lf 69826438324327) (lf 3309867))) (node (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 138551351550138) (lf 105180088500219139439820828) (lf 2023543)) (node (node (lf 10404224882845128286226) (lf 327687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 56629748359235) (lf 1153045214564942032) (lf 9445872513900345131196)) (node (node (lf 30239724216359) (lf 12482723880) (lf 30239724216359) (lf 30239724216359)) (lf 5302214727) (lf 59930565173291) (lf 3482023)) (node (node (lf 34638307680295) (lf 136352864600136) (lf 34638307680295) (lf 34638307680295)) (lf 135254830104774) (lf 140203907735727) (lf 3522871))) (node (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (lf 140200686117051) (lf 139103053717709) (lf 2023607)) (node (node (lf 4093878293) (lf 10201735192) (lf 4093878293) (lf 4093878293)) (lf 114912455614661) (lf 2007277) (lf 141304358953151)) (node (node (lf 1342104577880981547) (lf 14227767348) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1712209) (lf 137454793089226) (lf 3293455)) (node (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (lf 1549291054011318296) (lf 62129856946225) (lf 3178821)))) (node (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 34638710399019) (lf 138555109113976) (lf 34638710399019) (lf 34638710399019)) (lf 121510733439131) (lf 8892402629997261095088)) (node (node (lf 10256632912558071889926) (lf 3359103) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106115691323553) (lf 123710025195679) (lf 8255266875)) (node (node (lf 6375596059) (lf 15436226662) (lf 6375596059) (lf 6375596059)) (lf 129207314784459) (lf 135255904018630) (lf 141304358904033)) (node (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (lf 1728595) (lf 16175177933) (lf 3227943))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (lf 33539064504349) (lf 51133398294605) (lf 2056437)) (node (node (lf 101715631349909) (lf 14227767301) (lf 101715631349909) (lf 101715631349909)) (lf 5570650179) (lf 53332690051153) (lf 1711436586065690684)) (node (node (lf 10625473221738958618640) (lf 109961363914776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 15906480331) (lf 132506789404873) (lf 9482770506746634698944)) (node (node (lf 3557187603) (lf 15436611686) (lf 3557187603) (lf 3557187603)) (lf 121510330671253) (lf 69826438324271) (lf 3309873))) (node (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 34638576148527) (lf 139103322218715) (lf 8523800679)) (node (node (lf 120409073885339) (lf 1572871) (lf 120409073885339) (lf 120409073885339)) (lf 127007486189767) (lf 1153045214564843680) (lf 9445872510601273245884)) (node (node (lf 10846928735012546469894) (lf 14630469672) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 7449862223) (lf 58830516477995) (lf 3227913)) (node (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135254830006422) (lf 140203773485263) (lf 3391803))) (node (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 140200686117039) (lf 9298167940976811344028) (lf 141303956185273)) (node (node (lf 10805813403) (lf 1187892) (lf 10805813403) (lf 10805813403)) (lf 128106595147913) (lf 1892455) (lf 140204578824415)) (node (node (lf 7315234859) (lf 15704342580) (lf 7315234859) (lf 7315234859)) (lf 62128917192781) (lf 62129722712141) (lf 3195157)) (node (node (lf 66524279136297) (lf 131956428636256) (lf 66524279136297) (lf 66524279136297)) (lf 52233044189267) (lf 111225344864161882050265136) (lf 3211591)))) (node (node (node (node (lf 10201727113) (lf 3391835) (lf 10201727113) (lf 10201727113)) (lf 94905178124558541550665754) (lf 120410684874907) (lf 1007735)) (node (node (lf 12282175639) (lf 3473791) (lf 12282175639) (lf 12282175639)) (lf 106115557171361) (lf 140202833862863) (lf 16980599003)) (node (node (lf 10805829787) (lf 16107315312) (lf 10805829787) (lf 10805829787)) (lf 128657491853515) (lf 62129454243881) (lf 141304224751841)) (node (node (lf 26941189365801) (lf 119859250413626) (lf 26941189365801) (lf 26941189365801)) (lf 6107586627) (lf 1957999) (lf 3408169))) (node (node (node (lf 647175) (lf 3309923) (lf 647175) (lf 647175)) (lf 68723570810925) (lf 68725718605853) (lf 2056403)) (node (node (lf 828746454143238280) (lf 15704342533) (lf 828746454143238280) (lf 828746454143238280)) (lf 11953832472922519257092) (lf 12986944728738600452128) (lf 139105067180253)) (node (node (lf 106113677893785) (lf 126454038577176) (lf 106113677893785) (lf 106113677893785)) (lf 14832738501) (lf 16712016073) (lf 3187075)) (node (node (lf 33538661834773) (lf 16913006716) (lf 33538661834773) (lf 33538661834773)) (lf 1098999269653364884) (lf 132507192090855) (lf 3424565))) (node (node (node (lf 663569) (lf 3375473) (lf 663569) (lf 663569)) (lf 69823216705567) (lf 121510733455517) (lf 16712130791)) (node (node (lf 119859250954395) (lf 15033171975) (lf 119859250954395) (lf 119859250954395)) (lf 1646665) (lf 7181459523) (lf 14093884496544902529118)) (node (node (lf 10920724719606218145800) (lf 16107044904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16040730831) (lf 109412288176133265261412394) (lf 3244301)) (node (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (lf 6510256153) (lf 9372026984762366017742) (lf 3277117))) (node (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (lf 140200551866551) (lf 1826911) (lf 1121531563521933496)) (node (node (lf 10805813397) (lf 12483436602) (lf 10805813397) (lf 10805813397)) (lf 8560226109437932765320) (lf 61029808365607) (lf 9445881521099734106302)) (node (node (lf 11068532865974057410602) (lf 17046683700) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 114912858317001) (lf 68727060930637) (lf 3211543)) (node (node (lf 66524279119897) (lf 128658296356966) (lf 66524279119897) (lf 66524279119897)) (lf 51133398278171) (lf 141303419363565) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2313253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c45d88c7118222d445b8aaf15260b5454188bd059611fc32b85a50dbe22743a6884703d222bc5b285070a3e22aa3d0c87d0f412cfe3308b3f07d20f8c45d8add116d2e462ca8b8f858a13d25c6c59901fe00d25c5c5970c392e262cc8034970f171c2884a2b94561efa5c2c647170714fc33f4b8184d20792599c27f16652dfe39688b296fb12b45bdc5db0df92de616c850e96ef07b40f248318dbe2b4c4184b758cde07aa5b9c66f03cd2dc629d867896df14d433c4b6d859614021a6c34d0dbd2dae00788ad165a2b8c3cf4b2d8cc22cb43228678965b00345964b698a7e19e25a9c88d0f792d161d18a9307a60b6423f88bd168a1b7a5a5c37911812d2624883d2967b2d2446183e507da22dc45a8b650cd62cf25a4cb4b0cc2191c33c88ab02a614c445e4aef811e193c32d8659117a231c5a983a315de0f5445d82d916912d9e232846900692d9654982d916792d8e32a865911861c544634785906e1e125b0c66115052d6e1f283df16b52d7e3358661117a230c1f588bb0e5e230454cca270b4a21ec54c8a5c96bb0fa41f68b5b91761cb44614b598d4e08c25abc3a30c8e19025a9c8b707be0f8c45d88b509362d4a5aac5410cf12abe1f483df155d2d4e16c83d696a316bc2844b4f88ca2d3616083ba969722dc1f18b3e96930fa445a4b478e9a21ea5a2cad5144d2d0e27d86728f0f22143c34b4187462b5a59fc8b5151a2cf645e815311552b5e3258ad696770b141dd4b398cce0f941f588b715de22ea59bc63907a52cd637183570dc12cce353822a9663011c06887690f13221c3c44b25848e2c92597c5ab0dbd2a9e5538878965b14640b288aa965721fc533850296530eec31f86cc964f0b1c01a4b258d4208aa3d1c7c102ca1d3e3a787a2964718cc3dd889910d12c8633481ea963f128c18c842a963b1a143438691118a22e41d38457163712442124b1988de11c401a4b178cce2bba58ac7bb16271d4c44b86de96231e24443877e961f11bc3664b0d8d722c2e43c8b09911a222a583c661160b1cb433c4b0395a61eea580c6470cfd2bfe0da81c495f72bec4564afd8a6219fa57dc00f036607140ea8af994821eea57bc69f08492bd63a5884495e711fc1e94af1871a135a577c3a315db126c1e94ac7958e1e8a575c59f0a212ba61d2845308491f163a887c495cf229c1c6872f0c36135c26c861d093212742cb8055006a066408482ac95cb21e4571c88d0f7a0712570c7210cf92b7e16583d4958b1c543908ac4902322344084add87460f4c24d8491118e1a4445c4adb87a60f5456cc49905b92b5e162846707752b5643b8ad39132225a568ca8910ed2b3e43d887d10c52b3625283d8959710cc35c4ac985a21402563c86710fd2b16463868711892b0e350822e8f2f21d43cb4ac18c861c8455fc2070cf52a8e3dd8aa2957b08743eac7530fa907a633188a7040e07a41398abb84e2015255cc8a704fa09ec02a4ab78e1e1b3255ac1b51567003c0e24ab1840e19f2557c8b7116a2ab616c8a92955714f4554c2c506092a9e3a587bd15452a960078aa3838a22b2550c5310cf12a7e2c7869d0d9d2a763358a9b85b22a4254cc87d11392a5e16c8514952b1dac3fcc8750ff12a4e1d183d4952314cc28a4a8f8e36126c26b4a6d94da1ef2546c66b05b214e428a47ad90b61eb2545c1b504720702544c89910852a1e0848479066a0d0c2b74a858cba1c4c33e4a77866a29da541c3a307a52a060c1816e947f0da451f4a7f8bba0da402a4a758cbe190252ec6510dc129464448899109928fe0cc805494771a1452889f50d2a279453a8a5d14fe28ec52889f50d2a279453f80d70d1227ec3428a7514ba18e451f86d494ff1a141178a5d94a227d43448a5c94fb16844f94a7b8b361b3253cc84311321e7253bc3370d9929d652889f50d1227ec34a89e5122629ce2308463006929c6324864094df173438586fc94db223443c4a6b83aa140c534c7cd14cf219c4244a6382aa28be517800a94c301e40e24a5582a60752529c4ab09520152528ca530d0a08bc342891314aa27f45308a510ae215ac5298a5f13f61a2c4f2831900aa0a041184a6194aa27f45298685050608c252fc2490b252956529868512261a1c4fd8a5f045e1a1c4fd824914a9297e2b78593049208ba529c6851226298407d8a5f01b228dc52889fd0d0e29544fd859314a528de2b58a370ae1297e52f8a618d0a244c53380d901ae08a4530856b0ae2164c18c89fb00aa1a1c5314a678d0a279434589fb04522984532c58f0ad5298e14089fc94c304a4489819900aa175c1b289fd14a61a1c34889fb13ca035c2c94a5f93ca1a2c52ec9fb048e26d252dc67314b321e452bc74b0f7a070252ac9130d22279418b803494a71a142b74a518bb2175c02a4a4f8ed2293601687438e861d72525c5a10a051cf639e800a9493002c016873d110a1d6a523c8850e7929160ea8a4390ee290644c87c6947f244c51ec59b006928ee34789fd01ae03644898a3b00aa12a42108315006928ee34789fd14730a041144a37866e00d22c9c593006928d632586d49467196412d86e094630b641e74a2f808e1d044438768945b1da40234a2b8e9a223a514c09f07a9289e28d86530ce5289616289c6944725d428d89789443276428d89dc943f260c0f9896a943b03e406d80490069) (q (ReplayFast.packedGroup 6 0x23fa5f7c68f17dd30ae2c7856e9853242c1ee89230c863092613c5690a62179a612c6610c81308e16c8916952b0b4c54a804698431b7c2cf85a30ae2246a60fc2d90a720c0a60ec7211205306e04081c49833054c28146cb9802242c26186cb1246190c330867d183219e257ac1530c66140c57a886a983314fc483890304160f8c4774c1783aa305644e8c1190fa1f2a607c89d181321f442346cb92561244487869112160e6423f842d0ca223dc4818c0f11f607cc0d98c1110ee1d4c40e8869112e101c31986cb1236154c36f46cb8ca21244487869109863004485847f085a0194031869d18121b2c5fccbf90559304e34e858f0ad13046485892b11ee240c60788fb03e619441f089070ce6019c030851906060b6448b852311e5303e6018c0d80c60184605c09f040a0302604c651073211fc60588991811301e031806103da07fc6034c0b8d2220744348897080e18cc36f83070aa6167c2b4891a9813300c43b880f00ce018c03086730a320f844838303060a0f2c15e80bb00f20ec2603c8ef180b027c0604c0387ca23ba600c031005e11f4248847a97ff054c4794bfd818223ba5fdc70f12052fe612a86e297ef081c4814bf5811a030a5f9c6a30ad52fc62cf850095f32be40eb4bef8b461b7a5f6c45d08412fae4818be9840e23ea5f3c69b0e161b3a566c66715992f9634d870b0d992f8e34d86cc97c316bc2804bdf8d4e1bfa5eec3790be52f6e12a825b055a091c47f4bd98b5e140a5ebc1530a092f5635082288e83221c3a04a4f949e011a5e9c1b303ad2f462b1855b06520c425e7c07f03852f3623f84248eb71d6c0164bcb84aa08a25e4c92b178f1c6c4814bc5923e2f0e39789028e7f0c74210473d8e7e1cf25e0c2330562240a5dfc08103852c7e35483a7163d2ef60b58409080e0324066830f061629225ddc63f0c7628a2401c88510052ee61d28424961f192c3928bb9172616645874bb98c961b44367847117112ede34386b911121d4c44b8a3297170e2c5c54bb5867a0ce427a4bb3874e0e8c23d4bb18b9614425d7c2d9139d2eb601a8a7b88d629ea5d5c14308da134a5d4c46d00692e9e295851f139e0b645014b5d85b62d725d2c33f05912e862e5861a973b2e742cd8ba097472e742cc8ba194e600d45cfc24b0da12e7653986cc973706cc0da89810d4e265a5ccc69b0d3e2864426c48313d9100e35d88890ea621344348559080618ca5cbc2750d361c0216bc2d70a1d2e565b384d89727092c01a47bd840a079a04bc0970f792dfe2e3861296d7021c23483c496cb12642674b638ca21b7a400c86710012d762e4850e9697030405f80ff01192a9e26580c08ffb0b141e240019186029c45480010cc22d2a000c001154e230a000c8c300021ff45af8663115e2d744564b5f83da2b725adc6350d051ff600088c3115a1ff43318b5d115d1ff60f6808f0022003c0068b5b0a3222cc39687210e5622ec46288c116ba22bc5c088b1036a08e40e387bd0f7e1d2c3a687fd111e1ae429f8443086622d445b88b906f20bb416583a507a92d760f788aa96b707b45a4c6450cfd2d1635a8b3f95a62222000c8c3000222b405388a9001e2d145a486350cc6197c45788bd036607143de874b0f3e1a0c29f88b5167e22aa5a5cb4515b92d265a48add8c8a19f255cc4f50d8a0eea3bec74b0f7a2a2a0e9c6a50c81025e446879e8003230c5a486610c8a19fc000853f116a0f6c56e400191862b7404788c30cc222dc541847f169222b4322867f0a32003c00680010366071445987bb0f7a1c545b187530e96231c44b879f11561b8c0e981648003023c4618661116e2a0c05383a307aa0d9c16585190022003400088a5115e025c3be873f102a0fc455c87bd0e961ff4176853b16952ae63308ab511622ae40f24b49814e22a45a2c20b11652cfe00681530a4a059259ec04704ca1f963b6885b0fc92ce62ca86cc965b0e94320434d86960d32417c2d906051dc64178749808e1d243b84b1d8472087a577c34300692b9e55a88b095bb2dfc45d4ac5874e2d22553cac511652a8e32b85b90dbd210e354864083a306cc0e240a7814a023c0e880a711860f941f58b39116e22ec46383a3163a2b7434986870d2218d445888c51172117406b8089077d029e0e8862b014e023c4598ac515de2a9445787bd167e1d2c3cf8b2c83d30e9c32041d1814e023c0f488c307ca0fac1f68b39116e22ec45a88c71166210c5738aa30cde19ac45788bd03a219440078b5b154e19ca57dc59700692a8e453808f07460f4c5498367093a015423f825511662d14460838d154607ac4574aa3835619440e88aa30ea6225c36f859f0a7a186a551c00f15452b9e421808f1672231c32883eb11760fb445a83e5116e029c573866f115e2bec0478b3c95cf229c1d183d315260d9c24e805508fe19445a286e31182225c1c681ab0ea621dc33985190c3a165c57381430069210e0478b39118e19441f588bb07da22d41f288b70746029c39788c1168a19bc3358b5f115e22f40e98a270a36169443b87531086225c28386df059611fc1e84b458ca22a4c5a282d90b4a22f25adc52311551e960b287518ea21e92557c5890c2d07a6053808f116607a44568aef115e06cc55781d316d52bbe1038b72955f023c05381e915de2cf457d41e98cc21cb438a872b16ba) (ReplayFast.packedGroup 6 0x31fe1d18a70983b0ecc5f58c1d191a244a63ec56b123530761f3892297d70ecc4918aa1121e10440338063005e00c421684d708ea1dac48f8beb183a2aa6033806115512fae28c8beb122e14cc60ec90700ce018c26b8c1387ce244a5f5c06700c6135c4898beb1256211e2d2884697d71a6c63b48478ca6019c030869109061b7c44e889b10fa2234423881f07ce241c16282fd0596140431684db080e246c1838c1287672a84324890f0822019c0318c7d123e310448d86950cc20ecc298891709b6168463f8913183a19f463d892b0cae2faa63dc69b0df92fae29889171256120c36f889d10fa211c63d8bea9907227c2fd886590ce219263fc71f09ad0ece3308aa10c92104401780310cf21b1438f847518fe0ecc28882c5009a0b741e74c7f8c9213d263dc51917fe140a620c69d14c92a8663f8c7b12463104550869d19052a86324804b009a17942f186650e122a82620c64900960134362858f0bca31042f14c7b98fe1044033806300c2012c017804d00623214362858f09ae178c489847518f60f9c4838533060931ee1628c7a990b10440338063005e00c46428917191611d426b8c8d8e4e240a645c64908ce244c1f38907191314cc5c74c85809a31fc02584f70bce32142f14c878cce0f3a642c69b19070134018831b0add31fe324841100ce018c01780310b2a31f44918c7f122611d41f38907190314f45c74c7f8e46135a63ec59500ce019438e853b0c3931ee1f3890698f30e8c1e74c778cce1bf2619c53d0c391f2e3e581d68ed7019c0328c328e0b1dac02347038e0618ec3824c758a5e13d2639c725120531c634e864098df14c433d4be78b2a2f9a636c0470eda216c3ca813698d730540eb4b978e1e2e5a41ac837106931863398a270a4e245c4838c59874628c262ac6890aea1ad2528ca510ab5313e43c8a26987b023c0eb4c2d8cce0f4a5fbc4130d711d363a687bf03812f0634682390d71291e6068672912f054c0ec47cb836623da3a5c74b11161ad23c8c00b148e1e423a9c6610d97191c33e44118d96104462a8c3d189e249c495847f085a2f02365c41117ee23ec62a8c3d189e249c49586cb08fe10b40f687cb12461a1c630891f074630b462c87530cd6225c48b8c698b4a1b7a630c68700ce019463085190ce621dc43c87530e96225c44586df0d6a167c2b9861898c31a1c033806518d13166343806700ca018c3268c2d0ea6225c36f86e30b3e095412d890311fe0ab411986b911161d2c43c86730a32186c62c891e985b1a1c033806500c221dc44486730d6a14642b9861d123e149c55489068f9723ec34383a30cc2191c33c85190f960f54165853b0a62247c48b88f30b4a054c36f8c0f0a0d1f2e32386610cf207b447d8687011e1f2a610ca8911111f2e28c853b0a62247c48b88f30b4a054c36f889d0e9a1f2c42381d90c5e140a209c8950f8a0702208cc3d189e3154365847f085a013402484c30962104420a8413185a248c3308647184131362f98c27912e226442f4c219256249c34389030e56247c6108677052a0a8447b8c27112e1d4c4448c610d71309e36f859f0b4a144448b4c21923e24ac49386870cfe309c35a88890ea6225c6104c27923e013402585730aea309c48d4c2d987a013402484c30962104c20a891317ee23ec62a8c4f124e24ac365847f0ce21cd46068c4d052a0a84616867307ce318e6318906985b1a1c43b8753112e1b8c12d8c2c98c7019c0308519155131361f583e711de31344834c0d83e623da5fbcc3d1256313c4938c5508fe10b45fb81ed12063034343806500c60abc158825504661b8c62ecb3f0d712fde6318c5d123e30f4627892717ee248c495868718aa11fc216806700ca19cc28c8c0d18d3187430d85730b3e1ad4633cb3f0dbd30365fb8923187a313c261873512263034632c3eb11dd318e62e891f187a313c493892b0d0e315423f842d00ce0194026804910ee21e43a9874b112e222c36f86e30d721ad42cf8255046615cc30c84c30962105420988f718c308e46164c5d8d96193461e8c4f124e2fdc491892b0cde315436583a308fe10b462e84c3178207b434388f711e614a4339887710f21d4c3a5889711161ae462c823911fd2f06343806500c6318444b875311122f0435c4c6180ca018c3718255055e240a62fc66f1871317661e866f0d96013402484b1082630e25fbc66f187a24ac6278c550d9611fc216804d0092191c5fb867f0cfa130c2588411082614ec48f8737124e1a1c032806311ee308444b875311121ae41198239054e316e13488fe9843249c3438c2098b32fbc48d8c578d56190262acc3d189e24ac365864f0ca2196432b892311f6245c3238c5509862a8262acc550a6a19e4395890298ab14c433c867f040e1cda629c06300c2314604f82090181313e365804d0092117423384b0989b1b2c033806300c2030406183cb076e0bf2625c5a11893136c2804c47858a0bf2622c2ad12052b7e0478ade97e30b2c5f84c438e12192c620c667154130fe04f8a92987b00bc018849b094a11e434d86cb0c9630ee3338c398746190261bc2bd078130d602682dc9867165430c4c31857a0bf2365c031005e1b2c24d84a508e930be33786409853019c032871d0a6a186a600c66b0c811b2e018802f0d9611d420983a7122630a46004c2d8456))) (q (q (ReplayFast.packedGroup 6 0x111c0164193832606440ea4d0184c612243714cff80fe09040e14cfd81e2070a3b1c02d105a1d8a67dc68919f315d435b4cf78866275266bccd70be533d65f78b3f18a933ce04781d899e31a1c35b4cef8c922e723a0c74100151d0e0d2802d0e861ed23f8c8750fe133b60c3818503a92eb63248bac99d7091c3674ce981f20232673cc270be933963458ce388661ad2670c63f079d1f9631f863b07a516a62d385a9008e1f941334cdf8b5e1b7a1e8c63d07a1337611981c0969319845a44cdb894a1c1a0a4c11f01ee052266cc5f519af1adc66acb0910c1334e16184f4946f08c411480fb146d33462b9856a8feb22143fa4ccf8d5215aa666c1b904b6087a665ca33130533261d2845d0da22ee4663c42101f629dc01a4a83825a04c45414cc58cda14525d4c46b17510a46150829103c5330e019824c998319841048cbf813e079a65ec65d0e2219e265dc3790b4214742ba85f2997309cc04d81e4996f1a9435689ac996b27c4353899e99670cf41c7486b90d618ca535c65b02a6136c5354cb18cb6054c6498500995f173c14086fe995b19845aa4cab895e0152654c59517c9329e1428054994b06d40d9898099470e8c1df4ca1850e12bc3804c9f863a109a3b3c8850ecd326e38386fd04de1cea64cc1b50381324e53481d499231c2432e8c7a991f1a1c35a4c7d8d522cb2622c6630c812abe33181ea90f7019c03285bf155d204e43e881283b7211c0ed892310f630f61d386610c86327a61acc9b113d2ff633081e897871c5433e487b885a211c0ed8923124e21ec47d8661074e2f0c32388f70c821aa4356891b11fe2ff4352892a97fb08e45db85a30b5e247c48b890317d71cac5b74bc38822076c491806700c600bc0188c8f08f921ee0ed8923082232440ed89230cc2211c1d38411005e00c423e83cf10f6240a445c53b0cfd21ee3238661040e19fc2988c1d18691ffe43e87fe83b732640ed866f108e0e9c20883d3013e23bc1f583e51226114c485441984d208a20edcbfd1256249c3288419123e10440338063005e00c421681db18fa30f448b887b0ce62fac5e1487b8d0e019c032806310f221ec446887d1116227435a86b90ae608cc30c859f14ba09546224c7d981a23ea61ec847082230f40ed841100ce018c01780311787135c23e41db8832247c017803103b62f0c4238411187b114c64989128f8f095461e41db91f630345fe892b124e1a1c3288419123e00bc018842d122e076c12a825b120623fc397847d17d619cc43c888d11161ae411987c697ff193432047c7908e1ab411441db83b6023c4938419123e00bc01887c717fe2f0e5e1847c97ff18ec48b8bfd12561a1c328842d17d619cc43c887b111a21f4445889d0d6a29742b9859f0b5e31f23e3c847074e10441e941db922e23ec4818bfd1256194420c891f005e00c4397847d181a2fac339887711321f1c5ff81da8f9f1fac3e74c9f8d3e190264ec69f03d1326e5338500992f14dc28a4bfd908e325c5fe8419123e104403380630e2e135a5fec02f006211f43268bfc99270f9c62c890697fb211c5e5c6a50cce07a2523c68f0dc11f2e33781e88833211c208842d193210643e5891711ee0e9c33783d3013e23bc4938c07144e21e4446888b18aa246c35486410c9a0f9448548498b3e15aa3e5c4190822211c1d3866f07a6027c47783cf05b20fb448344199932249c6498847082210b447d865517fa106448b8a4711f621e443b888d1132222c3e38c5512361aa46068c55123619ac04788fb0caa1f2c49586870d7208cc47b8bc1036623fc5e581d68f9719542e887ca883323ec5fe808f0caa324c42383a7082210641e78c9b12561a94606867310ee212444c859f0f8e1f2e38382550f95212616588fb0caa212264dc2cb11f619542d28c9b109321fc433884917fe141a64dc655148d106627b86551932249c64985eb0096013431d86671256179c2d28419148d2ff632a8c99124e324c2f58847074e10440318061009601341e9863b0cd6199c48b85e71256169420c867303da07e45fe44198d0e211c216887910f6223443e888b113a315435a86b914ba28cc48d85730466095447f8569083208aa64cc847192f115c22e8913192b0f744854c938a4e2a844834c598cd63162614cad50dbd2fa661e83d297930194031825517922fa41574b6f8cbe2dba5edc06700ca167c30c8c290b16245c2d7891a979301940318bda978b303c36f48478822019c031802f0062211c23c84d7178a2f22639cb0b0ce52f16423802f006211e423d890f124e1a2c639841100ce018c26b804b009a10b436c8c9112462f1448b8beb11ee32543398879111a222c35a8bc1120615cc47f872f123e179c62a891b0d56318618d856897d714642908bea978b248c49388f7074619ac033806309ae1934649888f10fa21ec64a8c61178932566068c0711f5324e5e0890311fe1cbc48f8c5718aa246a648c06700c6323e61184d6991709540f14c858a621442639c41100ce018c26b8c85125619446394c858822019c0318bc709ad31ce4918c238e5a240a60ec53f15512fae5548906908f2fac4238c73123d211e5f58c8d108d2fee56a86729543019c03085190a36308c1814847983a241c5fd892b0766248c550890f005e00c4216891308ea2aa428c8533108e245a5fdcbfb17d5) (ReplayFast.packedGroup 6 0x243c4f589e70b4a36944f484db0a02299c44f8a331312081c4d943b38c9a198433c85310a76146433e8d57076625fc4a588f712ea360c44e8c0912d6357c103897712ce371e0a98bd89b8b0e841cf80cb145d36fe00b81b515661d1464c82370ebd0ece1d9892b16321934330867912560e8c1dd82c709c61b5c5c989c0876706d432686610cf214c429d8d571b0622743df8dbf07662c626e1c9af040e26121a4c7ed080e10246c784dd064a0d24064831310061d6a6e0c5310a7636641bc8a009b7f1934330867d03da19e41d18b971b7b0eec03c84e3038636ee11986d69b071b7c6c18bef0b5e28026dcc9871b6f19b42884db593b62fbc4ee4dad8c921a742c785690d9a1b3c53b8dac9b67082c4e04db19746262c55f89b49b5f192434e858f0d9a1b3c27a833f1b5b042423a4dab9746096c0f78da982a6368a6d3cc111a893696326869d0b1e2c643664da3982a35126d0cd8b0dc5367e2988d9d8cbe19e26cdc25b14a93666298853f13911a0e10586829b2f198c33c4d9583de295255fc663157d364e06880850ef21e2a6c8c25b03ad363e26d85af103e363644d86de9b1722746c4c7bf1931361e10389ba9b0b272c4838d5e9b0736042d28a091376247c6af4d81922e26dc6af89fe9aff14c432f850e9afb16546bdc4f5058e2e4c58c86d69af30b144e94d77810e0f125c8cb9113ed35d636f859f0c9a34cc4de8d6d17de16bc5088a030b2a14bc33684f50c26143c16282c706b60e3a6b9c6630cf935c60d085fa9adf097c12e8a4e9adb192c4918d5f141535ae29a867a9ac3197c6b04d698cc619f410382091269359e33182090cf935960668a489ac72fbc4af4d598c8e35626b0c5390cf1357e34e8d5508e211bc2c98b930d9d357648780549ab706d440f4d59841619f26abc6930d3227c26aac69d0d9a1b4412585928fdf0afc39e87ee9aa71e043824d5196061b8a6a7c805062535364a881fd12d5352e6a581f703fa259a6a5c94b03e625326a4c6930d22267a6a3c6931a4d2e665cc89f89a8b06e40ea4d4393f210cc4f64d4186ba0d9c1814d3f86ee0dcc5274d3d9a7a253410089309a7b07e40fb892c9a7725641f389529a7304ac06e4d37930a2e8c4cd4d3593fa10cc4f84d33932626a45d18a188b1b16342b54d318d1a1a244d24d2f928624fc65d893686430d8c1904d2d8d161a244f44bd989b6195c5ec4d2b93ea10cc4f44d279a4e2662694c25b1305349e5d189829a4b2e8c4c88bef131d348e5078a15140e31862d08558975b04ac06d4ba38cb2096c3714b5192922c964fe8a7d87d2274a44cc36b0962013c09785e70a160f52446c68d0d0e26b2442c885110f221c1f383ed1279221e4e383eb126d22164fc894507d2273a43eca7d13e921d6030802085f30f041df833f08f2040c06182f9004121c64918034907f21bc41f88710d6921ce1e08107077521ae22d886a90e31adc11c8973086625c2437c68b0d1a267a436c03301b521ae22f8034907f20fc4cf868b0d6921a6323885b8a7219fa420c2c718c120fe4d08433133d20f63938bac90771a7c5d148378cae2d42416c66d03d51fa61348b24803b0164009801c805b1fa4016400b8fd2002a3dcc7e90f711e6e3f4879a808f20b40234759905a1d623b7c85b0edd1d8642d87608e8f216c3a3474590ea1d1240bc875102d1e0643a87808ef321d43bc475790ea1d5a270c88709c1201644388048f53221c3d44777910e1dda3bac8850ee91f8644287e08f4f22143d347ed90fa1fb215dc87d0575207e446886a903b223440f47d7911a1f5a3d8c8990f611fae44c881c82ff1fac0bf40778fd601da3eec7eb0fb903d641b80f48ecb20dc3b24823906e208a319c8730c6520e643886328fdb21b431947b190d218ca3c7c86f0c65138641d84e08eeb20e42704773908213823b7c83d09c11db641f84e085771fb415d417f8f6205fa07ac78f01e901de3ba80768ecb1dcc03b40478ede011a3b0c76d008d00b63b2802c8ebf1d7c01647478ec200b2005c74700151d163a2800a9a431aac2b844038d12100a5dec697177916a62d285a8946f1aac51b4ab98c922ae2531c01714c52e8e3928ba29a3f1aac1144d018cb234025a8c4db16a1347632886729973081465c4ba78a522e9a5d5c7271755025600a8094834f01740d341a980ba06a209bc05b026d0216007808494671a4c51941a580ba069204cc0150131055e00b815682b3005c0ac42d380320b4a15fc011057d0dee02f837a94df1a6c537401d801a00721bec05f06f9346e3438a5c9a3314fc5a44a838cc22a0a433c72110cd32ce0338cb290f714bc43d4b978c8e328a556c669172d2a063358aac872b019c1ca438f80ce0e3a1c9c06707250e460338390835f01940d741ad80ca06b20d8c0650361051e0318146829b018c0a6417382e62a020a5c063029505260318148996f0ccc18e4cb5996e32d268bc10904a5345616d85169a27051426c4d11984e1b82675c61506be1872433c6a10c8633aa429c86710a52d763358b5c96f319ac5bc4d0f90ee2b4c5f747bf90fa1efa427c88d109d340e07b82aa8ed319945ef475d8d0e341c2da80470ed2221c3ae8d030afa15ec0164d0d825608aa685c38b09a916362c680348ecf1d9c0234d098cce126c3804d078892341612086b89a071adc35a8241047e)) (q (ReplayFast.packedGroup 6 0x11161ee89d4888311142208a4c9c2f07f46e6c1b51b9936d61ee8dfd03fa278470a887715a62e8c6da86de9bdf15a46f786d29b6b167c6d689db1b6a16bc4ec852f1b71385633985190a4614b44ec89c31c0319ac54b48559aae21544f089ef142e198424183df0c8a383a42acd5710aa380424189d513da190c70a83df1275385633086790cfa14c429d82090416279c4f585a5199538066ab86e304aa085470089df1a6626f41ef8e118cde37444a24e019aae19843218e110c861b7c2cf8ba31362261c55f8e011b5a276a700c5450b5e38046da48558c92226c40e889d036a21544ef88c311ce24844f68399085e120c3f68409080e0324704c0cd01960c1c0cf8a0b1c0b1a74615419f8572226c40e88a3177a0c2c186854d0e821cf43ad8a2d046a067c0bf4855913e21940da8e050906122424389d511ba24344878d830a3214c429d853f1c12279c4f589c513d216941bc85f30bf61a742c7817b03421b3c4d987671726215419185849c13243446e88b9113a302444d85190a6214fc4f389c509b62f845ec881f059e0e746234e059c0a27543308e089c270e6c1ce873c9c1319e429f83db138938163308e091c0a38461ef8e0f8cf219f46b48e0d041624c42988dab127d38367038e0b9b56260a702c9db1b5e381433e4e098cc238223c8c791026d38260da86790cfa38141cc8d8f07be381c1058531127d381e29889b69c0b26c4298820713b236ac4c34e0387b626ba700c53513b137f64b189551bfa37fe1ee8960817b027c05e4dfd92aa190c4a886610cfa082c6fdc3df125937e623f808f16c137de6be881f1beb0e843a24df38c96357a6f8c353149d37be183876a9bdb0fac69d892d1bd7027c5404de99a9625343398ad5174528a63378a289bb3191c6c14da586f2168c2f94d838cc219e2687c91511c2293a3b5c42d08150ece6ab83b30ed611fc6ec89fd11be27ec45d8911122625644f289f912e636940fe848b091a27d46878c591b0627ca687c9f903fa244c48888bb11be271c296867310f221fc43b8c8115a627cc6f489f70a5e343a6f4c9f30cd6168c519898b110a379e1d18de1813e0f4a6ecc76b08fe0ecc6ec848312ae243c4b889ef13da07f46d289e91bbe31644f385230b5e136c339887f10ee299c569850114660b2c4c4866f18f1377e1f389c49bb701b40e24dd98ed611fc1d98d571432231c47589291256259450d89f112fe36940fe8481090a283c5c88c59140e360e291867310f2320443f4d7d89be35d61cf881e9903299c0da84db103e0e841cf8c470a0616cc5174c4782a228ba3b5c3b30ed628644fe892b14360f9c62389d297230f9c4e9476b8766355c3b589fb122625644fc89731b4a07f44fa8b9113e6148c2d78c29985219ca5c8c64d190235d444e8b470ce614b42948b91138d35d64898bef13ee343e6be89b49903146429786731a1e27da3b5c3b30c9a355c3b5897d12c6285c0fe8d75140a148c339887715a61b7c2d285af142628342c48c81180d35d66ab8d751b0622745a386730a5a14a44e88a1318b22a045ae8dde9b0719ac6bdcaeb0dbd35d62998c0787ce27423b5cd570ed6252c47b897b1b4a25dc60389750a4616bc26d86df113a0fac6048b47125e140433982cb1a9630fe3378c3e980f19341d18c0707ce0fac4b6892f1adb0b1454082d9078202cc1804c078a662db61f3896c8ed7355c6bd8b6d0ed622746048b47180e25844de8dab132619bc4918d6d0b5e136c62389cf0a4a140444282cb187d311e32683a31bd1301e32683a3180e0b145548de6980f34ec2918de08ed713dc32686df1b06167c2d785950ed6184c6ec8dda96db35ec6ba889d168e302428c83a31aae2db44918961137a36ac6b689930b5e136c337850105960f3c1ea812f013e12c4442801f06ba311a5b6c3a30c9a14646f0867307d614f46a58d4d03fa301c496895f0cde357c04f85a512ba0f5426d8b6c9aeb13dc3268d57042a1b7c6c185af0a7a35d41f38d849bb736944dc4d7b9bb60e8c6ab82151bd637b444e889f168e21946f2864d1bde248c4b089cf137a35b46be8a110b4614ac1bc85f30ae635ea6f7c3e71a76378448389af0a5235f44e64ded8c9a1b7c6ba859f07ce2de448389af1b0a35f45f789cc9bd71934501891707ce27246f4c2c51bcf2c641dd4de598b22a045bc836b1bbf04bc2584d7d8c9a35f26eecbb5071d376658c8bb51bb1376e3268ddd1b0214cc6c283e71bb536166c289ae9bbb14640da83a31aae377444e889f11421efc6088b4710ca20d46ef866b0a5e14cc43a88851bc225844e789bd14220de42d185fb1bca07b40f78993013e0f4c1ea80c106ce04942584de5833a248c6de842d08de12fc5c9813505620ab410282551326075c0478de394c202ea6f0c67303fa34ea6efca0312b607f43394ddd842a35d45f783e71bba14bc29989cc9bbb19346c1853d1391376e6b689bc9bb32e4c36b4dbd8c9a36f41df4dd787761b5c1638b929bab027c10281e09ba718ec6e8c2051b9f027c0f24dcd846a07021d9c64d1aae198433c867d0a620ecc4f789fb12fa258c50d8a050906372e6d58dc9932a081c4df43b38c9a198433c853f0a6214ec28c867d076611fc63c82cb1b9236cc5a84dc99b92120c48989f713e636942d289f509b61404533889f1466262c10389b49b93) (ReplayFast.packedGroup 6 0x39841ef89469ccf0e6c1ce87409ccb1a4c29d8531142628146d1c5a502a6368c3704e638c8a35ca730c9bf07ba285c72fc6451c9139763e4889b03ae1b8c579c08f15e5396e1058635197d29ce3bb83b314e61a4c4e086931cb929ce5398e5a9cbb24ac7224e5b92561a7c67789c09cb319b4725c09f1c7b0b641ea4a7394e638f41ee8e4a9cab016402e81689ca7248c31a866b1076280c2d28a109c9b075c4c94e4b8d3e248c6774e3d94e62eb26a9c1d70326354c04a4e3193262f6e3378de0975b0f744de4a73975a29cc0f781fb17b62eb40fd81ef1c8a314e47d8c5311dd2f6e3218d69130529ce71e8a7317b6392a539c6430d3e08547298a7308fe38c2539c2150d3e394c3218e5514e622747264e579712164c7204a738d3e1efc5394e558c861a7c10a86cf0d9a118c1264e538c8600bc0ed824d0da139462d289b69c9b163c2ca8e4393722fbc4dd4e3b9c0e14ec2d289ba97b7190c71d8bdb0b1e247c2d1891a9c8326e42d189ba9c7b390c23f8e410dc238f47264e4f8416081c4984e4d8c86240c7184e4b8c861a7c71f86cc9c93082c723c6610cf938f65e48e3c9c8b1a7c6774a73993208cc53986d09c871b7c720c89d0f7e39041198c989c83190c34f86d11c7f076c5394e3d8c8638ee34f8b9c9c6f17d42f981a11a7d38a629d867a9b6f0e6c26f87ec975b190c479869f173a254242ac1b5046e020c0e1477787661ddc34286930d2e286c4f18a0f08ba192c2c786cc8eef0ecc42a8bad13c2286c32687769ac704941564777942e258c4f08d6308fe331c4f08963142e121c244847f074a07f46af887916a6385c43b8a4110fe1d3c3eb81b51b6e1b743bb82370f33070c072821e8eef2d4c4b18a1703fa249447481c50f3226540eb819300d228b43bb83eb01091e664f083a50cde372c4f0866f1bce251c0e5892511d216bc2d185b7140a1d9c0238c590f661e644e881a702b2387600d81669b6f258c50b89e1074a07f46af887916a621dc56981b5038228cc4ca866f13c2379c4a3892511d21b8412e8a2d12c6285c5a98e17109e07f41d288c5036a08dc10b8a4d038a01ec6db8dcb908628326dbcd9309be38a26c9c55b0652158a6b1ca1713c2258c1d281fd1abe21dc5698ba3132a1b7c43c8b53036a358a6b6c7890f5205c4110806b01a1358e2cf83a5124e071403c8d63141a1aa42b8856b062e13c401a845f0785358e2cf8bef0b5e284c502852f1b6d357e33985190a4614b41f58a0513a235b44a34cc78a4614b45028c5913a12eb610a869f175a24ac4f183a508ba192c36886cd198e33bc2c78e1d04992eb65d68d92999304dc25f4bad8d3e192c5d68cc903fa248c5ce89bc9993192c34f845d0d9a0e9410a8d5f1b9611fc6648bb9084200c40268a1d1ac60f0a6e5c64b0d3e117436682151b9633bc2c7859512362fbc48f4dcb8c961a7c22e86d10d9a0e94481824d198e03ec082842907860d8c6b1c58f196d357e325869f08ba1b441198d8a975b192c34f845d0da208cc1d281b5042a23cc4b08cc71abe22746e48d4d04962e4c53b8bad0851357e325845d074a23cc663847f12a2357c41d8d6312b937263df81c300f20efa42ac3b310aa27844b18a1b0c8e38dc6e5847f0cc2360c5b0867d011e38ec29d8531142628142d28a331b9138ee0da889d182226fc1038d911329372e6e589629c6f191c0f78e369c7314c450985a51409372e4f086470cc2360c33e85311b96281271bc1fb1ad22652228c02d1052114242ac8551256387c4f1485590aa364a718c3a714e6331a710c18d1661331e34f86d1198e10926c9c90b0d3e33bc4d84bcd80d6364a42ac6430d3e06d410a83a508ba1b443668e1f00622e5c42a8a1d1799387e321869f08ba1b4436683a51992163c2cd80351c3b03ec0828429078636b61b18cb69aa3388410f48558466190c3308b97077619f403c8105068207b4126803503862f246a843b3876621544b7897312fa36b41ee897a9b5f0b646624dad92e625bc321866107be19f4497820b12d521561d9885513f6256470e89f903fa36b43e288830ce614b471689c69b5b355c4ac81fd13fa06d470f81c513ca123424589d712b207f41cc89111176237c0da807d07c2271c718889d1c5a19cc43c881f1c6627d46d68daf0b3e14cc37089f304ba38d626e8a2e9c6712342458d7d1c5138b671689589c6325645a386731c5b14642918e0113e538a63a08e2d1459387e4ac81fd036a07146ab89d713ca256470f89fd010224f471486e317460954717c98b1baa26d2715c09f03c138a64eb807d010607f44f28399122222ec46f81b5113a226c5a387ed103a19cc20484070a32032c0cf8daf13e9387e4ac8e170c92244445d88df13fa06d421684370876293471588771c522b4c245848d1c3e28b44fa8e2d84ba16dc52e4e2b885a19240fe86730a520eb44fb81c31b7716546dd4e299222237c4fe887715a61b8c36f8e1f04be09744fa85b51459389e2df850e9c3b0ecc42a89d713f619843218e231c3a24f2712c5a31465388e330867d041626d2710c7dd1145387e4898d55136938761f186790a7e271a6d8cdb10dbe386e298853b1c3327cc2d289f690ab0ecc42a8a1b13c638641ee8a18953f192454f4e1993c6190c6da8dfd87be25226dac6611b6619f242ac3b31aae37f442a8db50906)))) (q (q (ReplayFast.packedGroup 6 0x2f042238799036a3b1c3a38005002a234c3c681d701a21f24769c7d7043d1e660da82390f313b4611c8e971d9f08e46d08add896a2f02053ce9315ba07bc0fd80a695bb06d411c8add130e3b343cccd07111e22243df87d50f313b3648488b707ea06d411c8ecd0dc6227444d87bf18222c243eb81d71782087c08984471d153b3646d8909116e0fd40da8ec716120e9c3308e5c95bb198c4d8820715b93b2e6838a2b19fd3b262438489036a08e4763888f11121efc3ea8ad30386087c10e86e100f63882763c487091206d411c8bc10d6e111c74d8a4d0ec628b442b8ec70dc2227444d87bf0fae3a2c10f4ec78b6e16b42c14e9b836a3a6a749c909116e242c1fa89df03fa3b1468e83eb07ce146429185291272270c1d389d91d262772762c1b5047221e443b8b0916a61f5c5698bc11a0e087c371844709123a2a006ce2304b600344aa894d12a23af43c289609d87198c5584ec183da07fc75fce2b12593af612d894d04aa3ad61f589511d533754496400d9c4608541d9888d001a07b475487531d693aee2168eb99ada0efa75bc6df113a1efc0e34eb5801a07ec12d80a69d5b191429d8abe9d530ecc10a888d1c4600340fd81fd03da096c73bc2551ced35ce2d78a029adb01e40e347c388fe392a006c25b05d60034480890911f21e1610384bd8c8e35ca006c2eb0472362400640af8cc62e12053ce7b130d00363ec888f113a2a2c5e087c10f761f0c21684b5097a1d3c3c28ea907d200346b680150026236c0578079172d0036007800d014e02ba6b6c6df04b60fd42708aa30b563ab43238d6d0cc619f41038dc3195a26ea754c25b1d6a3aa445b4eb584b63aac36f83f509c22a8c2d58ead0c8e35a46b6c99116de2632184c25d04be06d411c84870dba1c145168745149a35b4184857b09be1562759c54f02e13ac618b838e9d5f1d8c42b85829d5b261c4d88663040e3ab2270c25d04be1d84516878d09c13ab655185ab13b2277429a86809d57235c46d88d31d462332754c8a9116622bc751c6631ab113865e0844704721adc683825d04be06d4526875d02ee05ec11080d100ea00243d884e109f213fc0b04ea1930e378449c42eb84720bac74bcd89111d392e3378de685d708e45e0842d1c9636241754e9193be0e9472dc64d077d392e4908909074a0f9c3ac890485d70bac5e080a5085a0fac44289df16770e9c3ac42eb978210b4175894512720e943cdc8870eb3193459d42eb84b609543ac82eb11ae1dce6ea88d28eb322cc6ea88ae85d722743ec8bc1088e08e435b8d0704ba097c1fa81b51c9612d436f875d1cb61b7c12e825b04be06d411c8e8b0f821eec3a787b11d2205ec75080d100120bac551876d0ee61d643cd8e9685d7011c382876d0eae13fc1754ea18f161e343ab87970ec22a8c74bc15905d53a465268763145a215c2d585829d1706d46e681c30e8e01ac3c680d09c9722743ec8bc1088e08e435b8d0704ba097c0da84b50dbe1d747258e5b9d420882725c25d04b6097c03a80d10f161e343ab87970ec21d1c5518dcd02f605643e0874f05d705840af82eb0039388e1d98e2313fa259473981ef03fa07ec4cb8a191382396c4a44e23876608544468e4b1d22256474b8e8b1d4606d411c8e231d4b1b8c44e889b0f7e2c240e183ad1781388e0da8239022e087c3ec87bf0386020449e86451c453a2e74b895907ea3a947518911117606d411c8ea71d161b82753c1b50472063410e8d890fb13a9674b8959122222ec46f83f51d3a3a8e0f781fb131626d472d893c9d4305dc3b187af02e115560da888f11121efc3f687d5043e08742aa817100523a7e068807d038d3a760da82391d322cd4745c89d11361efc58487d710aa37345e0821f08963a2c3c3875a9d3306d411c87610ece1e3474c8bc10d6e112c226875b1d3737340bb8abd0f753a660da888f11121efc3ea8e8b043d3a5e4ac81b5047227e40fe8e9510f221dc58487d715a61adc10e86e10ae6152c2cf8ccf13e93a564fc89591226347428c85230a5a14a41f283a713e6271c4fb893d1d2719ac71e8b5d16f202742e580549d230fd40da823908862f0444788890f7e1f54569821f043a1b84371818d08fe12242438dff07b60f7c74888f1119e254c3b083a70cc21e341e78e8b05b207b44ad86810b4a15044af4e91911e08e46c481ef1d0a397c6f089829d1f15540b84de18cc60e9c6f04dff890e122423f8dff1c63110c5e0888f0f7e0fd411c83dd07be0e9c4738921128a28b43c48e8b03de38c2745c1b510aa070c03e80d09d0f020c0e34e4b8766096c7258e871d16262a746ca670f1d3a2e4da8e63840e398a72dce5b1c913a1e12d8e87129a25441ef8d691cb624b2744c081038d3a1e73981fb1d0e34a449a86451acd3a1e73981fb04b6397c742c9311cf719146b44e4b9c9637fc4ac4e4b84b639ec4c589f903fa3a0c68e83e507c2148c1d3866f127a271c72589f29d0707f4740c2391cff21e45a98c989cfb05c41104e7b84b609547398e7983da07f40fd8e77932639d671589449ce7110c738cbc119df223c3bbc7bf15150ece1d9877719dd39be4bc85a512e939b64bb85a312f139ae29b8b7899df25f434f88f719de25aa730c17704411dde1d9877713f639844da4e698b5e27d2730c69f122633ba539c9f70b4627d23bbc77714e6) (q (ReplayFast.packedGroup 6 0x259c6a581b904b60f9c4b68c5912ea148c0a98a451a393bbe4b8897309063bb65d186df12ce39dc4b5476f8d721ad411d823d0edd3b963718eb188fe3782753c3a71cb139de3228abf0a7614c47374da18cc20e9c6f0896703723972598c9730fa225ec1ef8b30966f23dc02a476f92e619841d38487091215cc47a88d1115a1dbc5168a4d0af625dc32288428edf167c2dd85b70b5a25d44bb89790d5214d43b74b3192d624bc10583db1a3225b23e8c3dd12e51dbe2b4861316ba2de475846cb9a8a259a25ec52f0a21003610a83b3111a08e40da800d097a259469a8bc111121f543e8821d0d96278c6d082391a6a1dba365cd35178222243f589f1125223ac46389fd042a223473983990d9607b40f781fd03f6265c50c89c11292198c1388b37080e2ef41838a0f07b635a434089d30c6e18e404f8e590a8215c41ea83690bcd1f464b282550d96278c6d0896504aa1b2c4f18d351782223c60887bf13fa06d411c81c300f219343e88a19166225241f489d31b6314fc6c14b31966218f46ac89c08fa3278c1d1844e8d9727f473981ed03de07f40fd899714323ad44a444bd801a08541d9888d0d9607b46d8895911e2233c4ab84331db62f0412a825f04b60974444894d0fd62b4c3e889551d8212f44b047d189061b7c1cc83df080e0d4c1ee87670fa2080a6d8c6cb001a08541d9888d03de07f40fd8db11d4e27944c589f9127a35e459b89d70dc610e473b4ea7842a223476d898913da24ec7768b3719ee3a9a73bcb3f178136c636581fb03fa07bc00682150766223473b89e5131627e449e8d79166e275c21c8bc111122b4c3228db09cef1b2c0fd81fd03da00341d98ee50ea639da776c9891af224ea73bc6cb03da07bc0fe81fb1ced3b9610a888d064a19147234eb58cc6373a59bc66308fe359c04f8b3699ef110c67b432584ba097c0da89df13da350c47389210732120c5e0888f1112224c3f687eb15a620d420384090dbe0d4c2a982b901921d243b088070f2a0c4c09b8325097d1b2e00683b304721b2c4ac8ee512ad3a8e75a89588d9700340da83b3047208544468ea313ca1b2c54587bb0f8a1f545698895043e1b8c1fd8bc09cf727940da8239042a22344fc8e7b17822a2c3dd87d51dd939ee4478889168e2b4c68e86e10a32148c296859f1cf53bb6569821f07f61b8a73dc9c716f227ca365c9e504b6262c4da8eeb0cc6081c73d86cb13ad39ee0da823908722f0444787bf0386020473d4eeb93ca08544fc8eeb0c9a2a2c3e28895110620fc68e85730a3214b45c789c69dd726d412d898b04aa06d411c89d708722f0444787bf038602043378ec79ba224f2751c00d042a0ecc4468ea30f323b6c45c88dd121a2a2c3dd87c515a6225476386e29dd334741f385190a4627146f289e69d473a8c12d8ee70c8e2a2c3e28895178210cc4c48ec313653b9e11c8ee31dcb10cc3b74d378c9a0f0416288851a6e37544d74ee393da26cc12d898904aa0fac770cdd512753a8e0da82391d463b6c45c88dd121a27542218bc111121f54569821d0dc21b8c59a818d09123a6276dc43309063a9e5e08b3f0dc521362218bc111122b4c1ee884d0dc53a8e12d8e231ce627544c389b10866120c5e0888915a61b7c3228abf0a6214ec74bc9d90b4a2772464c313100e00b4464800a9c4739cc4ea89df0866120c5e0888f11122d1c5698d1d0dbe0f9c28c85230b3e270c5bc89d88edf3a5c5e0400d9c4600344b289e30ede36860f781fd03f6265c50c89491af3191c6b34113822601bc068476f9c4600344fe83b304723a5c3b74b318c8e25941e08d67058a265c43a89c11ab2082c32f80bf140e023c44b476f93c60e942278a190ede2f0253ec1530a0d1dbe4f1876f129210b43ac8a7c8edf191c6da444f93c606d411c864d089e223c3df81c300f20f9c6bc83c0889f278c5e0842d07ce1d644e9400d9c460fd410a83b3111a00344ac89d7074a113c51281ef03fa07ec4c589f90ede26d2512c9111176237c0da82391052223c44487bf0faa2b4c0e1821f0dc21b8c59a80e500d63a9c08b8b30905306d411c8bc10d6e0cbc74d80a701d203c410f882783861efc3ec482581d2087a227c9d704b6262c4da844f03fa07ec4fc876f9d4624f2227c9b504b6262c12f89d700ea1e144fc40a7889e1d1c41340979b9a05ec04b816880eb275c0da82390c9a01d444787bf168e070c68e80790a5a28941e0407593ae08e43268911117606d45e086b7085a37243ec807501e2070c3e288831a3a14b43ac89c680eb0cbc0da8239089e209441488270f0e00b46e681770afa1eec3e282211106034468e800900ea148c3b787b0801b388c1fa81b5076608e410a888d001a029c4aa88f11156368476d86e3113a226c3df8b090fae2f0468386b7043e0874216844702ee1d7c3bc8edf12c2191c1d28eb89dbf07fc76c4edd80d6071a76dc1ed1dae1d4c4b04ed79a9607fc3e1892c9b4308e46d08799119e23c40da82390912121c56e888f11121efc3ea8ad30386087c10e86e100d63882053c215111a029c76881ed03de07f40fd8ed70dc6227444d87bf16120e940da8239178210b455d86471d712aee4c989bd1576251276cc1c700d6021255dc9231c9638ac25384a315753b5e3a98af993261f0c4a2400180022acc57c88ae9dab122411c86b71d36) (ReplayFast.packedGroup 6 0x1f1429688830ce53cde1ba85770be52d0e23f89f903fa3cdc4c5825b1686366e6cd89f29e6f0e8c23f8f3713ca123424589f903fa192c48888bb11be1a4c3378b4313e6148c339887910fe320463889f4968702945a14f3993ee1c944da4f37814a192c1d2869f08ba3c5c2124d338d2600345d186df131626d439289f717de169469989f49e6b03242044ee188120c9c2074d339dc227ca5a1cc5911090ece03b8b43076634cc50b4d37836a2d4c40e81c7010a00240668313081d34ce10a86931a661b7c00689bd0e4a28442d28a030cda2fbc69b8a0a87671a4c5a18ba3001a0ecc39a899507d6251c10289470d262e8c4ca8f338dc63cc612a8e2a9e5f167c25e43b38d262d0c36f859f001a0ecc4a8872512be2fbc620895c9e4719b43204ee18cda34de34e8c7e956b19b434e864b16590ece03b869316861b8c12a86df174600340fe83eb076617ac29485ab0e7219cc43c888116a620d455a8e171e5e0e8c3b983e71a6e08dc77088ed1baa23e2770c25d04be095477b87610f2a3c8c77089889a6f07f434986e304aa06d410a81c300f234da664cd3f19911dce3b988cc9e5f07f4294867310f22d4c32581b51e5b0e94795c45d1e2729841df43b3801a01dc5a183eb0d261b7c2cf86e304aa2e8c1d98f13074638ac102873907ce3bc472c89b70b5e26e434e858b0ad53ca632583a50d3e30ba793c8ed1c9623e2792cbdb127d3c8e69f8a4d026e10c425f4f21919a392c4694f1f8426078a78ec69d14e13c3e34e8f08968701dc349800d08fe120c5a18a1713da248c5cc83a508ba108478c86e1137a1c9450885a314160c5c7874af9890627b41d2847f15f207bc71687bb16a6290472e81d50cd63c6e0a98a029e3311fc24189ed08ba2ee41d2864b04b62be40528f179d8e0efa730c1b5046a068c6e687c10f7621943ea8e610be92d0e1f58b429e27260c39289909de326bc39289cc9d8f03e40444b4388fe01dc1f38b4312c6251c4e881fd1c9631644ca8a0504b6366e29181530ce6290c6a24b4387ce120c23f81b5042a366c4ab8ed7125a34ec7168e4b18b21eec3e2894d12b62904441825b14662d0c0ea4d9b88fe07f46cd86730a463b1c4e28c5913cd3b1e3258215074a1a7c22e8a1d977228742104d9b88fe06d410a887910ee2d4c5208e2d127627147258c591312366c4f34e2d8c960e9434f845d07760efc5dc842100f203e406d8333038601440248233063a164c51a4ae390f201e45714a1d87760efc1998a1c975f06d477844ff9306392c49a40999c96264203bc693036a00345d789fb12b227e44eb81fd00ee2e8c37186df04aa26d439289f70a5234742d2887916a6306c4c589f30cda3b1a03bc9d707ca275c0068f1313ca122c246869312b20e6449e81fd122222ec46f81b507c2271c716867310f221dc441881f148238bc370859f1e2a27cc2dd84ff09ba28b438281d50e821e04066807d013201da78ac53316f138be12a825b1c5d3c4e49e847f1e26275a710c1b50386087c10e807d022e3882789c3e1074e271c5ed898b146626d439289f70b4a27cc786c66b14612ebe0068baf1e223c3478989e113621c944ee86931746261c36f85a513b219b449c86e31362081412a8dce9e271a4c37182550dbe2e8c1ee8a17132625144de8725040a28442d28f0114053c4624189d507ba27b2787cb931e1319242c786d49de308dc67e4baf8d26003410a8ef1175e2e8c69983dd130d2ebe7848f0d090e12240da8baf1212236c4ef898703fa096c5198e1510f221dc5a98a411aa6075c729c06903892ebe23f83dd142e264c51983a7137a1c947298a110b4a280c1ed8baf079d3bc67788f0d87be0fac4ef4f0b82e2088a5e7c1b5046e2f3a784c9611e0f0f744aa4f0592be1c944a84f0390fe299c2834ef18d26003477886df1e0627844ef893913621c944ee83e70b4a270c75389d89e071a4c3718b3184aa2cc2780c66d1b9d3bc623f8ef11dda24e2778c47f1ddf0f744a28eed874e2f6a708c2371d0d2cc61ee8e1113791dbe39289bc8767251c49a87251285003610a83b3111a00344bf894b166225bc3b78ef11dda3bba778c973166225bc4a5821512f63bc444e889b168e2c2441f857312d63bcc68e83eb03da352c77fc66f125e38ac725809f152609c41398367166d3bc64b9897109061b8c12a8ba312ce25ec1f5896b1baa24ba3b7c00d12fe2cc44b7894b1de21dbc776c89d18223bb277ec23b0d6e05dc10e4d718b5a35c277bc25f04ba28b2776c96b0c8e19846c1867d03da081c4b3825b1a8a054c73bc53112e91dbe00683b3042a22344bf8ef112e61dbc25a8eec8edf2cc44b7876f111e3044776864708fe19845b0867d011e07b44b5820712ce2ac60dc8d908edf2cc44b7896b0ede2e8c36f8e7712cd1dbe4b586470ede28cc3308ab112cd3bc600683b3042a22344bf8b3112de25cc4bd8ef1113a226c5a38b091dfa10b477b8efb87d624ba77bc97b074a252c77b8d1d12d607b477d8d4a9def14b477b4efd92f625cc4a586b50ae625ac7798d1d07d607b46a5892f1df738ac725827104e6128c59b4ef1801a25ec1d98215111a25fc4b983eb1de13be6050882c9def1d644b64ef1925e25ec598896f12e625ac7788ba30dc6259c77ac2551ba93bce28c852d12da2e3e3268b8e9de324bc4a5847f1c96))) (q (q (ReplayFast.packedGroup 6 0x8cc51a4a1d874a191c22e869f0dc611fc50e4ab5801a01d438e8721014a26ec19285a5041a26dc32f88690ffb0fa44d74325864a26ea175c075001a095412f825b04ba0bac44e889f11421efc43288350ffa07b40fd8ab5137e26544a3872b0cc6284c57c8b0b1d6207b40da8b31046e071c07880eb157612fa598c1ed175a231449288e90c8e06d45988b72975b068c2fd8abb86f22aea5b9c1fb128e26fc462892511d207b469f85fb097e067409a82a70466071c5c28079168721d40614b31874a0fd41d4842d16620efc03c8ab8956b097c1d28647036a1c8438e869f08ba22cc694890111ae26ec55a83bf00f20c9455c81c7046608dc51a85731c6d2ae60da8235038d1ff6006807505d622743df825b04aa2ae43fe89be9663114471b4b0b928e096c4ca82550b4a3c045024af9942614ac55dcb8513a12ae61d28647036a3caa55ac52b110f1d644d743258b460c92175c25b0d26085444382eb08fe1b745218721132a37844a34a438d2624d47258cca910f096c12a8693042a0294175847f0dba1ff44df8ccb08ba198c426c34918f11ff63908077132a198c0f14349874a2e5c76380891772108c01986a906c20c72175c6df05d626fc693871d13762fbc192c5a513722ad44db42eb874a191c3958721142626545f786631b9501de1038721132901d6349807700ea25844fc82eb03f607bc4c9834913be1ff44f683251db51ff64fc84431782222456987d504721a4c0da87fd0dc61b8410f821d166a11fc244818d1c611ff659889f8869301d44b0807705d607bc4c981fb128a07b44fc8693069227b47988eda8767162427a434980ea258403b82eb03de07ec0f68aba85d727e44b082390d2606d41a482eb13be21342218bc111121f54569821f043a1b8444386e2869327e44b083b31a8639c203ac077069225640fe87fd00ea275c7418e948ffb3bac73d4075875207f434983f5074a289412f807486930d240fe87fd1e0d221e0c68dfe8ffb0d2403b83a903fa22ac47881ff1a9607b411c8693036a221c44e889b0f7e2c243eb8bc11a0e111c3fe8efd043e1d7c3bc8ede910f07f476b81ff125a352c0f686931e651ff612a8ebe869301dc1a4876f8eee22721a4c0770d260d243b7895709063b6c5d182551d4625323b7c3dd12aa1a4c1d28ebd0dc21b8c23f8e8107d6347469d84b5125a2f6c62c8bc1129a256c44784fb1b4d0d2603b83dd0d260d241758edb1d2627522c2cb0b17810bae3498e231ce60baa1a4c0770d260d2424183b31dc63ba445c890d1d890ece1d4869305d63b421a4c3a90d261b8c1758ee6815310cc7384077801a01dc44e8b47015227ec4ac89f903fa19cc2948f38815301dc054834912c20ecc0f781fb132625143c889bc876702a403b834913be248447388c3142e258444d881d113a1efc34981b510aa0ecc78889ed073210bc40f84071c1210221d9c077113a02a41a489df12c230440da876f08fe0ecc4a283db1dde273c4c9858504b63c6c0ea476f92c21a4c4ef8bad036a1dbc5018dab13260ecc4a28791840a027c5b9476f93be227460881b5076625141ed89cf0b0b0e9c55c43b3913a1efc60d4349913a2d1c78381fd07ba3852054c077113a1efc34981b5042a02a423f84830692258450b8b9913da3c6457c81fb1c590d26054848300ee22745a3834912c627bc0fe83a516850d2603b889d0152120c23f87bf036a08541d98ed71c5a255a054c077113e219444e87bf0d2606d40068a43110e258450b892313da192c054876f140636ac4c989bd0e4a28441a4851f0b4a08d40d18b19038e17ec03c83790ffa273a1a4c9451242239c4618a17113e219444d881d0fae227460486931422147c2d287911b1e207c05583491416137421684310d3a1d6c3b18f090e7a215c2c28233019a38dc12f821e8f2318b428082cb187d0d2645088351136207444e8693103e02ac204834909ba03340658791097d1dbe006876f0152251444e8c110f7e06d40068739074619ac6998ab910ea357c4c9825b03ae023c1e983d506ce12c40928de29abf081414dc09f053638aa699c3a312c207b40f78993013e3964715887505370a6c0604ab98cd638f472c8d32815710d479a40a993da24844618961114220d444d881d113a1efc3d08693036a003405281fb1b9a26f43928a111572280c28f83a3110a1d6421681c500f602ac0548165097e0d241bb839f1b7d2ae649180a5003e2ae44424d33811e36444c94ab99502316409784b10a663502443ca4300ee22745a3888712c607f433983e70a32148c4e88de51409221e03b889d168e290c1f588870d2600341d98f050bd61ce455c895b0a36289c6f481ed07462f6c337809f1c562a4c139836709612ae655c86931bda37a255cc8f30c9614642938953058a13d4362859b1aee00d21d9c077113a2d1c00681fd0ce60f9c1d185290a320ecc55c4887925a07f433988870a32148c6f2893e948701dc44e8b47074a290c4b18a1703fa2d0e3268d5e94870e9403b889d0f7e06d4006864b08ba290c4b08f29132607bc7894451865e1142521c45d074a290c3ac8d3a948722745a383a50c9611740fe867307ce14a41dd83b3858a3bc203bc1b500ee0ecc4fd895913f207f4699847f168624f4725898b1c5e366c1d1866b18b20f4c4e3808f0a5a075c52186729e77) (ReplayFast.packedGroup 6 0x96c36e8e4f01323c9c7908a311782223c44887bf10ca369c6df8dcb07e2038c6ff85750cc231e45b0867f1bc624c44c7809d170a14c406d8b1e9bc7191c330867f16c231e404f80a11bc6250406d82df0a622c7e58f82dc9c13198c4214dff8c8e369c23f85f306f2378c7258d191309378e68c89369b97068c2c085f49b7f003c0e34da78a32147c6cd867e87e309743a4881b1a7e35bc2bf83f10a5617ca518c25b04aa369c25b8449088e11fc79386dd090e3bdc6b78a311b7d026604c89429aef07ec25a8e70975b3bdc6b78a1d1463068c2c087c110ca17e23b9cc7910d60d22175c077047201d434981b5001a08541758a311aee362c3b9889d1136304458487d71782341c41f84470866160445c890d12761d6c3c38dcb043e044c6f18bad1311378e3318b8510ea357a6e5c4331276095412d8dca8ee7003403a807705d628c434986e3174609543b98d770d261b7c2d586e304ba097c5d1807500ee0bac0068a311b160ea411c86711b22223c44987bf106a378c6f28ded8ec220646f680eb18d937b625f837907e1379602f805b097d378e12a84331276372e71589889b231a4c10a8bc11a0e20fc22384330b0222e44868d6e9b171a4c727820b04b63b6c49d4d77801a01d403b82eb14621cac349894313d6082c76d825504b638ac4c84a318e5608e40fd8d771b22362c349864717461b7c2d28d9b14613646103876f0d262e8c05489889aef07ec05489ea85d701d4006807704720e941758d77113a226c3df8b090c8e2f042168d909a7f017c69f4d91836a3ae26bbc6931746393c36f872b1aee16946cd8d9081d706d407581c69b7f10b422383bf1b4e01e455c8a4c9b4f22bc71588a89b37197c331898c9b231a4c5d18e4f0e5635dc5f786df0b4a191c33f83a50a62210c4ff4d778d261b8c12a8ba3132238ac4a142eb80ee07ec3b78075001a1cac34983a50c8e0bac6928cc98d523092175c6930dbe0bac2d286470cc6081c5184b0b8a622d22518c3e91b3219fa175c693174626443318207170a0fa44e6419f8f7e02fe0fd8a8a815f14c4500407780ea003403b89630e42254203bc075001a02bc0cf89e1137e01dc4f780bf1616251c1ed820b1a32274205fc483017d01de518889d1812332423f83a705d619843958a13079e0b2c16c8a050a3e1694283815300ee3462664cb0b128e0bac1058693199228146d589951a67198c5c1c64517053326105865f0c8a216a585c89d0f7e2c2a602c3790b4a17ca518c72b142602fc23f8661074e0f7c4a38eb1132a0f3c51985a5140a0b6417547958a722de205fc72b14261a4c5d186df132a167c2d28a05017e0bae1ed89d0817f198c05f419f8e421c7417589bb0c861a4c0da89b1136622cc48088d709060e642178795113a226c3f6881d0156101c2048307019a032c0cf8e0513711e562418693042a1b7c69383df0b4a198c49a89b7041228c2175c6430d3e2be4175889d182206d44d889350f2a11fc33083a71bc20f4c6948983011e2eb60f781d69463216c70147958c86380c3498795130636ac54689b68f2b301449a4441945a1d84220879519910bae4dd82eb08fe1a4c4d889350cc2378466585a51462380a175c69305d61b8a5b9cc1b13612c2e04081fb15fd2be61ef89b0946326dc1d38a3085d734a433181e8817f14e428840af85d602fc4df82eb017e27bc03a8647001a2be44a3820b015e21d43308d5f0cfe265412d81ef1cc902be03a82eb017e00344f78af9128e082c241869310d228146d580ae90d3197c43440af815e265257cc48315f222745858c1103f61a4c0da8b7304b6075c6d5808f150228125b9c99500ee02ba57cc72b1426120c3498ba30dbe265403b85a50cc628144348b0a943b07ec5e78dcd149902fe03a800d143a2be41d487210e3a22743df89bb114220d444f886518221a4c0da89b31166240449a8483017e34a44c181ef03ae36ac6e6808f136e2a0443a89af06f2023c0da81c5193201e403482370176021409a877b097e10c43a340bf890630243df87210c8e198c104867f0a322eb46998875135e0de42fd85f3017e15cc03c81c5038e056c1198b73085a28d434e89b917b2381a699c647180b198c1048b82975b191c3318209166338ec33f40bf813e02fa57cc00d00ea1c8450e8693042a26cc49a84830dc6349c12a8ab5841238aa50ec00d00ea1c7439080a51206007c3fe88258c8e14fc162830509ea0c0419e845186b60e4a192c6630cee1442175c0750c8e06d400682eb064a287444e889b113e22846088865106a26fc3958b31128e082c228899503de07540a98a050cbe2ad2228ca130fae231449283f507521a4c0da866315f23ac46028bad170a21d44e8837916e617cc22882371049301632386631c7219fa5b9c379097e04d46024b31836a07ec598899503ae07540478153140a2a045854b318cc6081c5c28b0b87d2274255dc64714e92ad6732867e943b1a4c33086e10c8e2874509872b137d28761d285a31b950c9617583a500ea191c34981b5001a1c8434f845d064a1b8444e87bf143a24d41df83bb00f22ad44c181ef03892ad63238663041219fc0e3823309c628d250ec647036a07ec796432588ba1a7c00680750e3a1c841d286470d2606d410a8ab5064a287444e87bf120624d44c181ef077e01e404381c31cae)) (q (ReplayFast.packedGroup 6 0xc2636e825b1316198c11c89111176237c0da81fb19fe070c6e68079170a271c295801b061235bc1ba857f0be50c263238355069630dc17640bf817e067e717893c817f1b7412d898b0cc6244445d88df0d2607ec5c289c70a5602fc24583fb087e10f477b8e61149902fe216847f04b6262c33189e5014a2132054c075001a00a403b873704b6262c103866313ee27ec4ac80a9113a1efc5c28875017e357c49e40a984b6262c33186930dbe16944f9859f1c36144203bc721136900a603a8693001a01dc01480a912aa110c5e0888915a6067c37083090b3e25542d2895b0f2a13861ed8952833f1a4c12d894d12a21cac4af819f08fe120c4ab8de11bf5067e36f83db0b3e16944a9879512b502a6014807700ea00340cf80a90613257c395895081531a4c76d8957074a191c18486e10b46198405444b596121f22184c8ab11e208e40da889d11361efc58487d71782341c35b821f043a3bf422385750e8e1d8c3c687af06123b740684309808205c20cfc0750c8e00a403b82390d26003412d894d12a2198c103872b12be0c2449687c30cfe067c5e0888915a61b7c2d2837d8a62256a184c02900ea00344a8872b04b6253433188f300ee0294184847f09061dcc4ab430992be254412d894d040e198c32382390d26067c5e0888915a61b7c1f485a512a621a44ad419f92be1a4c2198957074a067c44d8b090d6e15d4054419f874a257c5f780a990862572014c07700ea003405480290d263b6c11c81b5033e0c2423f8489090e0df42218bc1111e22245848c1115a61b8427084b5121a13fc33083a703de3972270c015002e237446681dd0aa512d60da88890faa08740c6888f0f7e36fc0238761145a1ebc3c68e670aa90df60cf830908fe1a4c76d89d509c207bc3cc8ecc861308e434981b50dc6227444d88a10f7e2c243eb88351b7e2f04683821f1dfa1dbc22384430ebe1de476c419f8d2608e40da819f0dc60c24221802b14562f02184c1fb06fa1a4c0da8ecb1db622dc46d8ec8805308e40da8255005226c469484431782223c3df802b156a24d2015c1fb177d00a612d872b005211fc241802b096a138427f830911ba23342a9cde111a513fe48688ed1bc223e2184c25b08fe120c27f81b504722f0444787bf1122219436e81c7061216040d184b90bf10c260da8bc111121f5434982390106120c03e888f0f7e36fc4488853061113fe4c889431bc227aa270cea113a912d62218ea119ed00ae11c81b503f60df401588db088602045e084419456070a1bec3df121100ae0fd8e710d2606d40fd8ecb0dba121c2238443096e22dc5d689dc8053096c11c8693096a393c270888911262b4c41a86df0ede00a4219888b0d26222456986df036a223c3df8dbf112620d43f5825d04b6097c338837d07320f6c05587ed080e110427f82b90aa600ac6a78ef686fb1a4c36f87bf04ba097c4ee85ab1bd900a634984e111122b4c36f825b1116138444988350ede1a4c4448ad30dbe223c3d0825d04b6097c5888029005628c456e83db16261d243828c6d101a1d5c3cb84bf003a0df42d281a30be205640b14b138b5616e44c8894313d627347538a009463096c12a844314612c462708893106a1dbc4448ad3036a08e444787bf16223a1c34986df036a08e43df8dbf04ba096c12f83db088313fc22089911a662732588c6930dbe2b7612d82551463261c4ee89390b4a3c044ec488b91b6239446985a507b6198c32288e110b623623b7c9090886379227fc5ab0b7227346cd8b8289c3097412d825f04721a4c5e08d070d6e111c22188b71212236c4c389dd0cc6160469f8d6f0b56191436f889d113e30243bb88651b4e19fc5c185fb0a62270c0ad89d905a2141a25ac1fb19de1a4c0da81fb1d9608e45e086b7088e110c45b890911b627742c082eb9ade16ac3b786de815301dc11c86b100ea1a4c0da800d07520bac39b80a908fe120c24484b509c213fc3cc8ecf111e22243df87d503862f3410f44ff83de13fa270c69303f63b3c34981b503f63b2c2418239111e1efc6df890111ae3b2225acd291366198c7258c79126a0d240fd83f1885a39c2054c64704721a4c0da80a907e23b6c371889d11361efc58489b317820e9475d43f18c8e34a449a86630412222a17cc5b905a230d455140a98d2607ec05486e311362c2476740a983f60be405489b2864b0b141e042f983f61a4c17c83250dbe067e0cf889c864b34a4331864716610be654586930f762c4c2cf83f511ae24044598d290d261f043dd87c50e9e1f54569889509c22a8c19289b685d701d4323807704721ac434981b5001a1cac175847f09060fc448789eb0746198425a8d8b127619fc72582f9131201e412d81ef03862d4c72e44b58906243446e88b9090e122434981b503f63b2c764825b0dba364477b8989111e224410387bf10ca369c50e8dcd0afe38da1f8c48909061cac11c8693036a0e946bb83f1146212d40f78add0f32223c44487bf18221f540e181d7043e01ac04a8b11022512d62438489090611fc11c8693036a3c9c79084b51782223c44487bf0faa2b4c10f821d0dc216b42d180470ec21ebc3c68ab901a200a40b84ab980d62ae40b84a31890611fc34981b5118224744a180991c9619840f78ed5161239721f8c3a5090e122423f8647075208e433881b5042a) (ReplayFast.packedGroup 6 0x26bc49a85a5136e19ac5f48e3187c226c2717c3a717b6260a5f4ce4b07462fa44c14e23981626f270dcda70d2608544dd89bd186e302c43b893515a61b8c36f8d2704aa169470ac9b71bff027c4164ded8cda145a605c3ed135d064643a8693036a1c9c4748925142e284c64189d103fa21e443b8b530fae29045698dcd1bc60fb44a381451816265412d81d71a8a28cc59a811b0322168c0238d530f5e01bc7854de58d520e94229842109a20c6418b83909bc7320c43b8ad313a2285c43a8693174626541f689471a9f05146054c35801a30d46a7873316e72dcc6d3c1fd13792dce4dd8b731b221a4c6d386e1113a2d1c61b89bc9b4f167c2d28f15136d36866208a0a9b230954694893516eb027c5ba4b7396e626ea6c5cc59136d35de62089da96e707ec0da89bd0a5219cc43c8b5316822dca6afc3a30eb1353e3498727142e284c641887910ee2b4c668ccd10dc2167c2d28f151409334612a825b132a334469bcdd5128d33465a98e1703fa249c462892511d206d45e78cd11ade0c8c69b83e513c134de32682c5074621cc01a4cd1891627bc1d38cd1038a02044f04b3b88a62cea668c4530eb130d63498c3519a21b8a61acc3519a322745a38c830e4e26f46a68c371375320e50b8a1303fa30de2948672986b1a4c36f859f186a26fc4dd8bef188226e261ac6930dbe167c12d872714262654365c5a5140a19b4227c5330a210036006844f0bfe1b2c395896a963f0d8416e488b8cbe1442365c5ff11161ac4227897f0d2623d446888ad12e6252c006873712f21b2c23f84830912121c4b883a70cc22c7c4b6852b06f230d455a8767186e223c4488889161230444328ad30dc2167c2d189770d520fa44978ee51b42259c1e981b9011e07740ad8cd10bf92ad62d681a1156930d6241897108fe096c4b38de1186930de5df8bcd0eb6111c2bf86b4979b112411e86b8963f198434983cf05960b644ba851f0b4a2f34370889d1812141c0a98b1e979b198412a825b12ce2bf610381e28d97003444586b10e6e113c4bc85ff12fe1a4c4b9894b0d960b7c2958875179a1b8c44e8c1118122bf41f48645125e082c330867f0a6225d41ed896f186e141c28182cb0c5e2a4c047809f03ba259a61bc20b02a60a6c4b34afd92f225cc36585a512ea197c1f4892f04160f6c4b7864715f92f36227897f04b6259c12a894b12e6222c2ff800d0d621cdc3658bcd186b0fa44974bcd840e3ad25dfc23b16f3160435b46cb8d2625b45bc86e3113a30445188967151a25d40a986cb1a312eb632f8a968d9707b410386ca96f3096c58fc9671463198c1038b828bff222c358844f12fe25cc006897b0e6a1cc458f85ff08fe120c4b883a716da25ec349897312962efc5bc887714822b4c52e8a3112ce352c6a28153175928c62cf8a310cde31e41e982d501422cdc0d5827103352efe4a58523175b25d462c8a308bff2c7c4bd869312961b8c44e8b4716f214b42ff896c96f325ec4b9894b1a3a0f740f68d4b04023bfc4b745ff92f625cc4a585ff129625ec29189750a322de2598c5371b5d2c7e12d896704aa25ec4b983eb125e08144978e2b12cd2c462b98aff8a7a2e3a56ec25d04be1a4c3a48d6f10ba08ec2de857d0d6d17fe2ff8ef31461222e227800d12fa222c390896a956b320c370488b889e25ec4b9897d111628c61ee896e944b19bc54d488b889e25ec4a5888b03da35346a582011dfd222e227897b12fe25cc4a5800d16da192c4bd869312e61e5422e86c512e23bcc241867310ee25ac56987250dbe25e42d28c8912e91e563258772889f0034014879512ca113c50c888b03de265c33181ed170621d45124a2b87b627f2512c9c103f625240f7899703da0a6a445c965089e286449589fd0c8a2a2c3e28895178210b469a844313c60e943ac89d3172e0fa41dd8949010e2c9a227c1fd1ce227f40fe83dd13c634d41d2844e8f2b00a40068a1b109a1e52434c12701b5213639089c08f2b1e54014882793fa28643ffc3dd13c51e660fe8afe8f2b00a450c8a1b00521e544958b188f2b00a44fe864b07ce274c3b9c2c50edf0e8c1dd45f180d202522aac18702cd067e32583a508ba0efa054c3a508ba1d6203bc087077d01d6427881d081e18b42b14029801a01d401480770e5626d203bc029001a01d403b89fb12b2244445d88df0d261cdc4fb80a9033e275c2aa86e3166a1b842d685f1127a082c70d8b488be308e40da81fb00561eec3e287d5112a087c5e0811708723a622aac9d70472244445d81b5113a226c3df8b090fae2f0435b821f043a3bf42a9c439089611343a387630f1a1ebc0e3807d075603443f680411d65067e0cf847f0aa607ec0f7893d1316198c6f34553833e0e8c1d482390d2606d4512866106122f044448b0915a63974370898b1c36081c5a44309836a10b41fd8b97043e01e4413419f875208e448888bb0d2606d4371889d11361efc58487d717821adc77e821f043a15fc2ba80e9014e1d7c3b1802d07fe1de43d7880702e2011454581fb1a6d02a60068075005201dc39b825b1316081c05489d7033e34641f189c6817f08e434987bb0f8a2b4c44a86df17821adc2d5844b089a16046b740a9801a01d401480770e6e096c4c5820713ee27ec4ac80a9074602fc5e0888f11221efc3ff88650612067a27fc4dd188d))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c6de42f98d26358429f86790cc6382c4db417f8d26085436f8d271c76365a057c191001a02bc0bf872d0c8a1a4c761899504b607bc6d58e651b3a28120bfc6430e5a2fa464184110e5a391444e8c0918221efc451889f11362fa427f86430e5a349443287d70d2606d47618a1d0b4605fc5248dab0a3e363c26d8bd911a6261445788f913120be46fb81511e6e32043af8dc504be08dc10f4a498b461a4c0da89c9122a22f447089e7131a14ac79b86611afa096c0f781d71c1e02445e78a48943b1a4c50e4d258c8633463968d9e99071a4c69286cb0a622afa5f4c6430e5a1a746d0858f03b61b3250ec9ff1b56263a365c6df17de16944ff44ff8e5a1044321853f0cf218ec41e846d173d02be39686931426190c58386610cfa081c4c88dab015d06460c88951032225844798963001a1c9c27f89530d9611fc67083e112a91b2e4b0895f12a6149c43a86931bd2353c2abc3ed125913fe0c88963001a1c9c4af89610d2606d410a84ff08fe243c4ab8bab0e4e23cc5a08da1107a25544ae863f0c760e641e782cb05b2256c28d8cd089ff1a4c0da800d1682255439388f31b4239144ae89570732363c54e895a832313fc5f484ff10ea06440da800d0d96155c50b8c8313a2378c0fe887708fe29041f68947028a353c26984d7132a0cec12d81d71a8a0e44047815306b6281433583d68aaf21d4006855708fe287449189cf19c2277c438852b1242239c49188c30d2606d46d08e45141627b42d1848b091a38b444e889b113e228c3df8db70fae21940bf88551e6e35bc526875f0e8a28b4066816d044538b62d18a331326353c1f18944943b21d423f8e2d03fa30dc43b8ad310fe219429486931cb2168c3708a3304be38e47438e611e6e28747228e7a9d0f017c02e85fa943b122c0fe8c3710ee2b4c719887916a606d455983e111b6261c5168d4f143a24e273dc3e113a939864e189851a9e0f9449b4e3988fe38e272cc47f1c72368472bc9cb07c2276a71cc46719c2018c03384d49c671a4c12e8dd78b5a1b82670cce1175628f26aac939174f051410282aa9103368472289e88aaf00344408557139d21c60fd81ef128a353c4c945578a56248c6d08a0b17de228c0bf89231b42282c2d18bef113e219479b86931c8a27b40da889b1afa20743eb889d1242239c4618d5510e2277c1cc87ed174e39643ad8d6f0aae1cf4066822290e3248c2338af719c215cc2cd85f310e20dbc07f84d89aab248c72289ed1b42282c49088e711860dc418685f30ae633844ef83991cb1338632484670746375a5d3c1b5046e03241108557081d220643a888116e710446d048818d2607f461b887715a62fbc4e58d251a9e0fb44a044119c5a018c033841109b11b2e5088a1311021b2a57bc64b08ce328a440c1fd139a14b4339887910ee2b4c440887f123e247446088e50d2636847228a0913d6122c2468c81140219ac48f8e4513d63684504847f123a23044728693036a2eac41e863f0fca0f3c04782db15ee27743b28e3295ef192423383bb099e0b1c1c846cb942207f44e6852d0ce621dc56988750d262e8c4c88d4f07da250a27fc00d09fe2dcc4df44ff83221a4c0da800d0d9611fc67084ff174e285a487cbab08ae0e9c730890f15ed2e9e5d589231682368441e8e4513be282c31f863b13da0f3c1cc82cb174e0b645018cd189b61e3c5338be089ff1a4c00681fd186e21e443b8ad309fe3342624cba91aa9243e09e80da89ff003423f8e2d001a11fc0da852903fa30dc43c887f10ee2b4c5a98ab3121e299c624839917561a4c40f848d091622046d0883d0c7e18ec3f283cf011e0b2c16c82d50bbe1d9427f84db122a238471944ff9c72238c48c85a509fe141a3b2c399036a01f4066876498933124716c06300ce135a624cbab1b42391441e89e90c7e18ec2d183cf05960b6462489e6921f07f461b887f10f214a44874e238c6a18e41e74d7788ce388a487c1b516a62acc23f8693042a243c245848d1682242c6d089db175620f431f863b079e242416c89d911b63202487c90f121639144ea490f88ce38b45d58759121e18fc41e4ce188fe1a4c5088a13123e07f45d58d7710f219cc2918a0105b219ac670883c9aef06d45a089dd1756247c6d0883d141218fc31d869f079e27ac16c8399140230d626d881e8d970644349800d186a35dc641887715a62e8c36f89950b3e1b2a6bbc693036a00346bb8e57124625140a28b4113be39844f683991b42282c6c78e73953a280a730c4570922134a72cc40f080e03340648437149105fe11a81a302d615e40bf4e11836a384272bc69303fa30dc43b8ad30dbe2fbc2cf85a51c733c5448b89ff1b431a7454f824b107935de0068d7703f61a4c0da8da10dbe22743df8b411836277a6d0c59f0b4636826bbc1fb0d2630dc43c887715a61b7c5f7859f0b4a38e40da81fb16a6306c6bb4e398c96119c7008d809c471b4470dc63f077d38063ac85330c7a144261ac6931422284c0fe8c350dc622745a386730a32148c7008a009b2319ac28a4c35923e095412d8991186a250c0a2820505562e4c5d4838709b130d63498d9116a630d26c8c1fd10f2226c33986df0a46167c78a8a00986b07f40da8b41183627720c8c00d186a06445f4cda71c3626ec71189bd08fe1a4c0da8c3710ee29045698d910dc2) (q (ReplayFast.packedGroup 6 0x12cc6cd80cd014d05a63498037007200ec48082eb0e5a36ac3228d9f1a1d02fe43880bf0d26222456986df0b4a05a412d8d9a9b47235c3968eaa9b3719146cd40bf82d2097412d82390d2606d45e086b7177e15fc2ba85ef1b3a0bac05f843f16261d8c3ad85ab0c8a1ebc36f8d9b113a226c3eb81710442033606683ff0e7a349626e87ec817f096c34982390d6e0bac6ce85ef0aea15fc5df8bc102d2097412f8da3089a349405f87470ec61e343d786930b561b7c44d87d7036a05c474f82209b470bac6ce8693036a12cc05380f10c8a366c2d28eb69b37366c0fd81ed0d26383c33f872d1c0d05a612d82eb19de05a2175c90102fe23e20b4c69304721adc2ba857f17822efc12d8d9d0bde05a41754da18e5a3b0a6cec8af1adb05fc45945ef91ae05fc469416984ba097c34981b5175e03a43e087bb0e9e1f5456982210dbe16ac2f785ed02e21ebc0b4804690e31a4c6a886e3113a1ddc0f788709aa3096c438c991137605fe3968e62813302bc006817f013235b4491847f1aa207b40fd81ef1b4e25144c988711c5619bc04f802104e609c41eb82d500a935466ce80991ada248447388c31aa233bc451c48d091608e434981b517822efc1fd843d087e087c52687dd145a228c7194d51813235b449088e7118608e40da89ed1aa2223c44487bf1b42070c4ef80791b2d354604c8d6d1242239c46182390d2606d42598bc10d6e20a42bf844d1b421eec4de81c3005601e44a281451aa2045c08d821f0fb202f46088e4c9aa308e434981b51d3a3a2c6a88e329b4308e434981b50faa2b4c10f8e33166a045c74c4d9d813235b412a825b132636740f681fb1ce905762f9815d0bf1367604c8d6d1242239c46182390d2606d454587bb0f8a1f5444a8bc10d6e2efc2bf85751b3a27b42458b129b3b282c21689bd04ba2484461847f0d261aa46ce844d0eb61e9c1d38425018a39f26cec6a913be3a445dc8b3b1d8e05146f24d978c9a32c26b6c239036a07f452c8c36831b08742a586e0813328440fe891d1182239411c8693036a12cc04c8d6d0f761f143ea8ad3112a087410f86e11782063408b83fb1d3a20a26b6c191142102660fe825b132202643e288831a3a14642968523139a36bc50040999376096c4c881fd047206d40e1807901322774015894315bb051405e409983fa06d411c81c300f2096c23f864d01320e8c1e082c5143b0fb44e6417f815e05fc3498da7137628744de8901186e21dc56986e31b2e1b7a0bfc0af04721a4c0da800d02fe18dc31c8d6d15ba1b8c44e889b0f7e2c243eb8bc1043e10b40628a8b03fa19344ef8439163627b256ec63504aa096c56e81ed03fa07ec4c98dcf128935b631a82390d2606d450881fd0c9a2774752825504b626441f28dd1128505fe05782390d2606d4006817f1b3a1b8c44e87bf151607f40fd81ef128a264c0a28d6d0179367612a825b1cf22b726cbc5ab1b9a06d455982390d2614a461b887910fe2c243a78bc10d6e2ebc2bf85ef1ade05a600981689a4b11342258d6e990308e40da81c6962710f421f8d6e95bb28745454a498fba225250ec2390d261eec3e28ad3112a220c37186df17de2f0435b8bbf186e167c2d58a0b0ae615fc46188e7124235bc21f8ccf13d913fe06680c9010905fe3498a1111ca230448e81fd02fe27740c887bb0f8a2b4c44a88830dc62e8c36f8bc11a3a10e4226844b0a5a148c1f28b1315b906460fe8a8a817b081405e417f83fa08e40da83a30322070c03c83bf078210b41628bc1139a223c296817e832307f434987bb0f8a2b4c44a88830dbe2f0468e859f085a14b429189cd1c0228020bfcb471a3902be0068191015e258c4af817f12a2190c38f88f30d2606d46248ec312ba25342d1825b0dc2227460884ff1906075a27fc8f308fe2eac640437d828a134a0bfc95f12a21c7c4798643189225745f7889d18221efc34981b51d86253412d8661160e19f40f681d7011e2b144ab817f12aa0e646c7837c82ff1c7c32186610cfa07b427f40af83220034057817f137e26ec38f86431b3e11fc6418a1d0f762b4c34989b70cc2169433c8ccb0a7e359c6b489af14921c7c2338af719c3134c07f8088943b1c7c50e89b10c86367c34989b70cc2169433c853f135e0f8c6b48d29130636a46654a1d836a13fe321871f143a360a0bfc72d02fe13fc50942f38e5a051410584d309ae1a0419d82f306b60e4255ac693145a3bdc55a4cb1874a114c1df44ff8c8a1a4c7618d9f132a281412d81ef1b4505fe27f817e8ee31dc424744ff8e5a190c27f8c8383da391a27fc72d08fe2eac20881b51962227444d889f0f7e304455984ff04b6075c640c08f0fca20f227fcbe909fe1cb43218ec308221a4c4c788d3130a23e4641852b160e122c246853119022632658cbe909fe11fc39686431d86104465885a3146626143308ce10cfa261c1f18e4e9963263c5198b070b4a14c44ff4c839c8a26220bfc72d0c8606d4761899104b607bc39686431d86264423f8bab123e3124504883d0c7e18ec33c85190a620f3c50082cb09b616bc65840af83220034057817f137d2f3e23686d085f3134c26c835d072105fe321871f02fe1a4c4c18e0d1b5619e432f89b682ff1c7c32182f902fe22743df81b50396198c33c867d03da35a46e18a1d14930f8c4d84a1d88ce) (ReplayFast.packedGroup 6 0x192c23386d10dae18fc5c483bf02c703fc156860b09b103a6349889d0dbe208410c823303fa097412d825f04aa12cc0b1835301d219cc2968523015a0ba43a4881b07dd0d4e4f08939130e26c43918ba682c71a4c44e86df0b3e21444108217043208d411b823303fa097412d825f0bd603a433983ed0a32148c0b184ff05d235bc3a48ee110ba18b42a942e98b3e16d41a9876b05d113fe6dc89d885d319340ac87231b0238046c24163842a058c056c0ad05d219341f940e98d26208410c8235046e21e45a980e909fe3bdc6b78ee107420e7c3a045538b7a0c2c2b0832f081513fe349889d0dbe167c4108219046616d41a9840f08160e5c216879900f2396c4f089db0e461a742c58dee87e71c8c184c5950dad0ba64f78b3b13a1058e4f089b113aa1c8c248890e82b3281470089d081d308cc0fe81b515ca01e407489e1121626c44ea8649107503a6056864d19620efc4f780af8c7e1c8c36840ad88ce114c4f74043801a02bc000895f00861a4c05680e912c2056437186e10b3e168c2d2895d12b6058c44787bf151605fe0f68b0a82c7233c45588f104721a4c35b88a30ae6333c4ab4159915623c411c81b5113a226c3df8b090fae2f0435b8bbf043a154c10f40e9815a08e40da80e902b2223c3df81c11a9a352c0ff81c7125a01e456e415988fe233c45588f104721a4c0da8bc1177e228c225844d12ae29340ac87bf02c6352c0ff8eed1259058e1d681c282b31a4c3ec889d043e38cc59a8117145903ae53681c281d302b411c8693036a1b8c44e889b0f7e2c245e0843912ae07046a581ff017f03d449640ad919e22ac4788693096625540ac89610c8e02b4075889b0dc2168c2d2895d12b6197c05f888f0f7e2a2c0f6867d0e5a254205fc65f0c8e233c45588f1114602fa056c8ab11e208e434981b50dc6227444d87bf16121f5c5e086b7177e087c074857f014e1d1c3bd8a8b038e02b427f415992aa233c45588f104721a4c0da84b302b21b8c370847f01d6169443c895b02c6223c3df81c11a9607fc3368de71259058e46788ab11e208e434986b7114617b44ab8d1d167635346a581ff019a24b20acc239036a227444d87bf16121f5c5e086b7177e087c2bf80e90e8e029c3bd81c1038e07fc27f404384b625344a8817f12c2010c12d894d04aa257c760895104b6253412a8239036a05640b1888f0f7e070c0408ea882c711fc12d894d178210e44ab8eed02bb0f944964159847206d42098955119e22ac47882390d2612cc5e086b7177e15fc0c68baf087e1f144ab888316763474293895281eb124477640cd90ea353a021c96112be010c0ff892d03da096c798894c817f31f44ab4043847206d420988cf115623c411c8693036a2f0435b8bbf00861b7c04cc74d1139010e2bf85ab0bda35bc68e8a6d175d0006057800d0132010c05f80cd000207bc6ce82eb000207ec0f7867104721a4c0da84b30bde03d4447889111121e8443287d515a6087410f8e330dc22cd408b85a30b4a28b43b387050f5220543cb817102b216040d183f30a56058c17485fc81eb00040f785ef03f611fc45188711b5638bc4d940eb84721a4c0da8b090fae2f0435b8bbf1146087c2bf80e9014d0006000864501e9000667780eb000205743dd8a8a82bb2f042268693177e112c3b187af04721adc2ba81b50faa2b4c10e8e3302e103ae000864501ea03aa000c671036a35b400040f58d2603d448a8d9f0e5a240207ac51f0b4a344474340eb896633bc11c8693178220a4451830911b5033602180bf019a06d411c8d89111e1efc6df888915a6224443288931b5207ec12d8671096617bc175887102ba15fc2c085751b3636f42458d6f010603ac06480f49b7b36a40fd847f04b621c46d58d291dda26ca6d5c8711b471cb472f4d9b88fe10b421c8d9b1b4505760da82390f7e36fc0fd86dd04ba097c349815d069a3bdc3b38809102a36ac1bd852b1b9638445264dab86ea0fca6d4ccef1b13096c11c869317821adc21c85751b12368e69489b91366191433182f29b1319143968ab91d86263c521c66105e70e9c42140cd84b602fc02182f303f6290c48088ed1212033447c4a4384b607ec6d186dd08fe191443887771b1222245698a429b13096c32287771b3a11fc11c869309662f0435b8bbf085a15fc2ba818d087e2ae46c48d9b8e5a0df26c4cd29137235e63318c7c85e7010c05f8cef05e5290e52188711aa31cb47244ab9936636844c442f384b619143bb82eb0bde367423f82390d2612cc5e086b7177e10b42bf818d01c60bca55ac72d1ab121c649a872d1d091dde4d887759b42261a179c661172e31e40448de705e634a20c6c0a7091635ba05fc0431aa22474460847f017e06340fd81ef1376250c4c8872d0cc63b0c1798e22831b33bc11c869317821adc225844d1d361d8c42b8583036a36240b4c6930fb222740c640bf93ba02fc0fd81ef1376250c4c880cd8e5a35e205fc4b319de277448e88c104721a4c5e083091051010e11c8693036a12cc43880bf0dc6227444d87bf18122c243eb8dbf17821adc5df821d043e15fc2ba80e902d21d1c3b18a4d0eb61ddc3c687af101607bc2f780cd0872010c0b88e13008216b40c487ed01a200243ba851f0a0e2ad4172837a8087010c0228ab901a103360f785ef01d205a43ad8693036a))) (q (q (ReplayFast.packedGroup 6 0x2f0435b842d0ae60fca04bc09704b60954021800d031a0d4c4de872f0b790d4e0ac825b04aa010c006835309da26bc397843689db07f42f6435383fa056412a83531a5224d427684391782223c5a38d1d0a463852276c1fd13663a0c68e85231d4e26da1a9c1fd02b2086e677800d00861cbc208838d04721a4c5e086b7085a15cc26c8145003e0fca0c6c09702b208e40218693036a003405283e50056248c4de87c5003e22545e086b7085a15cc1f980b387c6273a04bc15904aa010c00680971b4e34a44de89b1043624d40c680e907e20b143268759078a18f405c80b303c9086e4d88903014a007c074818d8bda26ba04bc1590086003404b872f0822096c12a864d130e0d4c5d3801f04361cbc2088693071a14f418284ed0586184c2cf80350286136426b842d08fe319c5e0409780860034397815904b6095404b8353031a10dc2b085bd0bdb3a042c145bd93262e9c4a245838a5a34722b0c1ed03fa0aac0a28944886f26145d3893686a735544c3418d871a1cbc20880e9003e05145ca4097801a010c3978411014a007c0ac82390d260d4c3e2889517821adc216857307e6086c00680430e5e1044052801f02b20d4c3e28895178210b434982390d6e15cc1f988830f762b4c0fd825b0bd606d425982150bde1ec421b801b07460efc1dd8ec7058e15842c185191a3a025c46188e7124227b421f818c8b07006c34982390f8a225435b857317821eec56981fb0bd60fb446188e7124227b421f818d0afa025c50585830a4a280a2c1cb5d063616f20c6c32f0d261d8c0c688570dbe151c2c14437814a10dc174852f09ea0e8c1df8ec70bd917be0ac87c5112a2f04216869304721adc44187bb15a607ec0528043001a0e5c1df83bb1d8e0b1c2f785190a5e347421b8a031186239c490801b012e15844f683f715462c4a2b0c4910ac20e1426745ef814a3b1c1cb81590d2608e43e288950d6e15cc5e0842d11061eec56987d503f6096c02181b5001a08542f683ed0bde1dae1c28b648bdf0e5c2b9842d0d26158418d89ed07ee0ffc36f82210b3e152c2b68a0a8ac312442b084248bdb1ac44c284370cda19045ae856106361abc2dec5bf0ad9158624886a9196e108a2a9c3d509ff0d9c16e4437939e27242918d1c87e71cbc208838d0a7a0c0c26c861d0c260da409e81ab00a90d4e0fd8a8b02b10c261b482dc8437277c10cc3ed1385056612d8043001a01d43948159132a3ab44df41598436056410c86430e52096c3bb83090e5210443218b93161e0e2c31d84d9053e19f20acc353120605621a9c7291792056632181588437190c394821b061334a43318b708437190c3948b6f0822096c34981b51d86234c45788f9131a20ec6248ab9131e0e6426d85af1b1e1ec43f6848b0f7620844288ef71906373442a8a4d086e0c2c6c9821b08190ba61638c748433119c2358457108e2e4c4d8416388ae211c5d4407580861a4c0da800d00ea058c4918a17137a1c8c10c8233172611ac1c58599099e136423f82a3028a18644a2859f162a00aa10cc649124605620b1c25b042a058c1f28219124e26544df89470e5e00860a2820504a2042408284d901860e3401042198c92086211ac38b09b108663918411042a086423581091726093210cc5950e4606d40fe823307ca1b3410c8723082208d4339851917260e2c5c582a309b108d61198a58843334a449a8a5710f219cc1f08523135e26dc16c8bba82c7096c12a816307ca08620b1c6490e4610440acc59506a502b61cc840880eb0954021800d00ea248c50b89df137a1c8c3258467161e18fc1df80ad1726092c1c584d9028a0222056c7230dae058c5c440758086003403a847f015a278448589b10e462eac5c4883d02b21b0c5c9838b099d0566391890b0c920ba2056c47f03fa06d411a864d015a0c240ac8cc70ce5056612d899508fe07f40da887916a6070c03c83a31c960f044a382c502b10c260fe872308ce104459c84cf0c7e0e341c583bf172601e44d78f3b038502b6326847f04b60954056423584b60954119847f0c9a02b605689270432029400f80e902b30fb44e840ad8e46119c056841109a62e3436b407583fa010c34981b5001a01d449289090e46192c2338159046a0c220acc64b1b7501d612d82550086003403a815913c2242c4c389b10e461654324835304962e4c5d4883d071618ec26c829f03c50d4e39182e997521b5a0acc1fd04b609540218693036a00343268159046a26544df8d3703fa249c0da80a5003e03a44e8852d14b508d6391846708222ce431f86c11b920efc44e8079020a1b7c0e1859f0f8a220c33985190c260e2c01a41598c9a096c12a815909fe08664ca89bf128e1cbc5d3415983fa193434981b5014a056433983ed0a4615842cf86df113a1efc0e18079015a249c4e8801f01d105660fe8e7e81d30e3455540ad8e4635da03ac1fd04b609541198237046a086410b82e90aa603a45a386730a3214b4291807512160d4c4e189d9014a0e3400f882e80eb0954174864d015a0fd403a815908ce11a44238a0513a22bec64441598c9a0fcc0ac40758d26167c36f889b0bda01d42de830b1add17b632684ff140a16fc50645bd861a01d22b0c64d09fe281478a89d089ff1c8c27f4553918a22dc391864b09ff119c18442e9919623a446d88d70e46) (ReplayFast.packedGroup 6 0x11fc47f86ad0e7d3bbe20889131196015c45385b71ddd3bc6298888a9ddf1d7447b4eed8a0e35b60d98d6d10953b3e3d0816498b71c5433c406191e610444898c1d120e0184629c3e911dd225e326806700ca012c0268cbd12061cac6cf861d1d9e186a030c64d00c2247c29d89030d071cac3414061809a012c0248b37014a3074483864d0822244c031806106f2240c775820b12560304330808f0cfe14c448b86570b4a17cc4318c531822316c0f788969dd7197438a8d589dd3190c3664ee78eaa00740b34acd874e2b32758c4111226012c024804d088610cc758890a9dcb09bc37f4ee3836607621b9c65106e616ac42b4c5b98b606cc6ea88fa9dc33b0c72480a29dbf31743704ecb8886323a764c4110092013432083cf0d5212c26f5c41112260f741f583e7121623bc6f589069d630e946ae4df18d4230ba550c58b0d99211e2d685fa8823211c550890b0822357c4834c318d4e1902606c23304511b5e2cf8914882310444238aa112161b5c493806700c60184481871b0e5a1cbc4958923123e1a1c328852707da1344477847f1a9e0e8c47d8c0d1a3a21dc5698bef1d962e8c48d88ff0d562ffa601c43f087a2932423caa11216114c4234bc79d9a2de45274aa19dbe240c36b8927178e24ac3438c0300ce018c030804b00920134208872d0e5e248c48f865103b60f842688ec9120e353c23f8d5d154223ec21c83991be230c44078ad30dbe167c2d28f15122d37c632886871196015c0258049114e01340f68d1d166e21e443b81b3161220745698a4102361ae45bc84070dbe3ac41208df09863019c03180610186030403c83cb18620ec276fc9030dae249c5e3892b0d0e300c1d4844b1dbe1ad44478b4708221cb43978923123e0f844838aa11a3a07b45fa4edf8dae249c481857f123e1cbc2084edd889a1ae276cc2bd07612fd60318061005e2fd276bc2090cfd2f1e5e384109dab101c35a83070ae615a2768c66904ea1c02767c5890bd13b362d682611a35079610981e4984716ec68d4c039806248c61184109d97193c3358667122e24ac2d286870dbd32361a583570be51b5e64684108da71b5c31b86d29d93019c031849109a13b162938d1c9d831c343684ebd880e152436f4ebb8886315275cc51d17b93ade65d844310c23ad65848c5498b706cc0da8c5b11f53ac613085ad0dcd38e633286a31c712f5e313861f17ad3ab64c089ad1b8e2692755c657148d3aa6355856e9d4b17642b54187830e375a751c6b50d7215fc11e875a9d4303ec69c4e9f8746191c1dd4a578686295a6fac39f1be93a7607b80dc9d372ea435086d10d9a09245c44e9982da158a74ac38d099d3a4e11c823f04ca1f843ad4e9184f21c02745c70f0d361774742c2770dfd3a0e47d80549d030e3439784d895bb0e9456e8bb89cfb16844bb4e79821203f41164e6586660c6a731c0ff0559398607e80dc9cb707cc32a81b314b50fce1a583f29cb3199428b4e4d8cd6145a5f1c70d17c531263938c489c8f09d42de47858e5a1e1271dc6ab0baa15aa71cc5d10dfd38be38586fe9c5b049c06e4e218c96190270ac4a707a5384622983c29c1f02840f54e0d848201fc0e44e0b870a184a700c59f199d37de34d870b0e0137be38386050e0137a6102809f1701379e0a384d69bcb195c0064de38d1a1ada6e7c6890d7137363448c349b9310e434586b89b8b1ca45b74dbf86f217ea6dec443178136ee1aa85009b7306641454dab8d421b526d4c5a3148d36763718b350ee1366e106867c9b271a843684d8988821ada2dac5b50ecd046e32c826303ae046c3714b79847e2de26c2c3a50785360622586b49aef38840534d6d8f9e07626aac65d0dfd1f7e31e863f0df9090e3a387df048534de06c82309a2312843804d0d8f6221da595c65b02a607dc5958c36998f17cc172850098fb16845e4c4db15e92eae0cb81ae974f1c3463d4b95892a1c025c6c261032629725b2c5bf1cd52d6e0988d0c9673127c5374b278d0e169466c4451860211441824b158f62222256ec36308512ae609482889557164401a4a598d9e1b3452bc1090069292e3e78632922b16242b5490f8b12184a455c0fb04a5228e07e822e912b054c4b248718c7608c242ec1d5023216a242bc5f3159e19ca0c4c18902dd20be31781c0905304940a3481b8d4e09fc114481594761a644d047c58d1a28ec4d047998032293427647778cb629043d881d703aa1374048809314c51a0633385ef895a176c38345ed8e2a39222dec71b1a11158609380a289db0d541f9c11d145906460eb818f03b106363958eac82b30efc1e08109164d03a626d8a4a812f2d6c34040218086003410a81590d62025c127872f0822096c074818d132600844a2418d83fa03a40068159012e063443a819084370514061419183fa0854358824f04b606443e288830b06261449b8205028a030c0828250831b0854358821b049d03a6021800d042a05643588097049e1cbc2088239036a029400f80e907ca00ac3e28895031a02ca074c159012e07ec0748cef07e510de2458aa287e702941f989de81d307ec052821502b21ac404b824f01d20fb44e18cef07e70e8c3268bc1085a0efc1a9c105011103a6021800d0e5e1044052801f03f60e3429e80e9060606344478b471a3a148c16c89d8831b08e40218693001a)) (q (ReplayFast.packedGroup 6 0x1c1a793c0ff028d3c862ba89769e370f844b74f198872323a789c6370ad53c4616a83ce9e17126416a8c789e1316bc4bb4f058a52252a77fcd4d0ce53bf60a284d69db7148c4a54ec9893e3ace2e686fc966f09e413b8b36975300bc309838b17522e4c369401f805e007a758c89b14653aae1c884ce98cf1a1c647865918cd3a4e03980ce9d1b207c73ec89b0dd1396631a85109c7b1cb44b94deb92d206e44b34da5866a0c726c9cb150d69363e09682889afb10ac21080fd01b5351e04088969a1f00bc3808be10df933de4ce8081126533364bc8e7d12e9332e67b89d708722792657c35906620e4a655c09d07a5325634a8c899d1a312a51bc02f146d31f6082825298db0a1460e4c65895a311e2eb86fc983b176437f4bf98332178a5fac2d51c452f860968a3e979b00bc1438ca6977f02841e94b7d805e32aa491c51f16f9010e36c804291f7195c49142e98c9a0ba22f0c65711f5177e01780f9006911de2ef80530bc111ce239803308ed01d636c8074974709047494b7d8cb631f2000c6d900012cae2918b2a95531a3477e49278d1a3b6a014c6d90051248e3478d8e923f005c623405b80b631b248bc8bd1a1d244e10a8d4692171a4c66549078d1a2f32174c59705d1240e3468bbe81571a6405548ff8d2a35f247dc4db17c112de34684b691ef199c5be48f38b5e3aaa1f9c05f07e510de348843689db006427648cb8cd638f242dc65f10b5229e3228b6890831a4c5d147738d2633322ffc6a7195d10462e88e5885af193464441db8c8a367a032c1771d65018e16b8061805e015202bc9950c86264a026c66f193901263318209170500be01789070092248c60e8bf88097091c6c9404991e601240178907155223da024c04d009619c401789070822244c29e8533123e245c32980490bce17fc47f8057124e19240ed8c9480af018442085731dfd01263b9802f120e14f448f804d0096012459b81fd0a66245c3298c3710ee290428c890300ca018c5fa88fb02a606cc0ea825500ae249c38788ef0559015e01789070a7a247c026804b00922cdc0fe8533122e194c2088913186e21dc52089030ee62fd447d81b302a607640ea81190db221fc533887916a62c2428c88cb00ae229c0308581121615fc2d48b2b0a0e189c26e8d07005a29343fd87e305a601141334bf5840a2fd2485c04d0096012459b81b5005e241c208891304722f041ee81c3085a3ac448580790c9a0b141e147738ee62fd62088c6512251dce3b98bf49abb09d4629c66903c51dce32681db83b600bc3b989069827096c6a2491b8a3213d2477c2331cb500be017890280cf193c32040318d461902017cda50062304c322802f1bd63574271859d0e42360a017cc1300ce0194017853b0e561872017cda500620b7c1648c1303b61044489891f005e246c42089270e423c1431d8d5918a521062ba8060805f369460988ef00620b7c164804d009600bc2f38f0905ba1914420863f1d91210602688410c813c2631d856a805f369401882df059200bc6094f058e4233ba017c53103b600bc5cb8b4904160222477cc131b4a00c416f82c91dd623bc20883e9122521061d288409e031a843674847830e211a77fc91b1de71aac2b54eef8e1219e26aec5730b1e3572631c66918c5304e60989229bd715cc2ca8d5c8f47006c3d18c1a9b4b076c60989231d3e242c20883db1225304e2088c129abb01844934cef8c921b32597c651090e2cba55bc69b156d24ae2958da480c324ac491806117f3242c208891307be2fe44774c6384fe078a5fccbf50416240a5ebc68d19de12da495c06111ef242c20883dd1225225e34682391b1121ee04081f103851cfe2438aa2896f08e435b43738cca30c2030c8f300c20dcc491852d18c50dce47980610a323074483852b112e247a030c8f30822244c02b88a700c2248c1b989170ca612dc47d815303ee19cc43c887f10ee2c243a78a6714821cfc5fc8bd70a0a141c35b86b50c5e21ec223844903b20754526811911ee199c4954bf98ca6104448984b711f607dc339887715a621fc3a788791612054c4658057114e199c4958687191e340435b8447089221ec52688f70dbe346c13084ec91ef232c02b85bb0b7228b243dc17902c11cfe030892307460dcc48b865311e612dc47d81f70ce6193439f887b0c811cfe32686850c8112de33783a30ca6193425b86410e7e23da43dc4111226015c0258049114e013443c887f10ee2c245338ad30d6e1ad422384490866357435286ad0d5224ac47f891b17b208ec26d85af02a2140436f87991d551cfe20889130096012402681fd0ce621e458486b70d6a08e421988ff0d5a35721b9c06106e637ac49144b78c9a012c024804d0e7d0dce030892311e619340258049009a23ec32a81f70ce621e458483731256199425b86b50e7f1a24345868d1236357447f83a518ad12de208891306e624ac332864d0096012402684331d62074c6ae437380c2248c47988fb03ee104448986550ce621dc569887f10ca21e458486b1119601940318057114e1b643438c8f1a021adc223844904661cfc48f873106e63b345168a4d034617f448184b717f11cfe024804b009a104448984331aba3ac4216892311e623ec0fb86550ce621dc56986871a0221e4584887b12363bbc43d868711f6013401886df1466) (ReplayFast.packedGroup 6 0x3e7e04e8fad0a2d3e3e3278a9a9e7702740304f258e061c1c34d873a9acb1c6c4c14ce199c2194432a81e5132e3e5c2ee89831aca126c38d87029acb19540f28651132e3e5c2ee898b1e2a0f9c4c24d158d461c1a670c6510caa07944cb8277130533160648d64816302c40514aef8caa07947cb8651132e171c32784bc8df319342998aee8ddb04bc4164653893e01820f2c1e5198a193c37a86ed0df2194c3a6c7031fce07aa37cc6f90dee329a376ccc50c9e079437a86710dda1bac670874d0a2e3e3c0f582d9013e084c38d888499c333143278fe29493256429489f68e9b193c6628d1503c91bd63a68a490dea1bc4653c1eb0796145a524cca70e9a12b42ee8b7c8e9b194c3838fe71059194e14282871a29079666286531fda3c9479d8a051f3e28040f2842d0c6e1a944f38433087227cc4ec87171c96338465141e58ca63e7c5008f3b140a3c947f68cc50ce2193c3a68f530e0e1c044f985cf0b9a1c64221806113b2028472581e48e9b3fb4792842d0ca6331479d8a051f3e28047dc89e7074e1094062897514921acc4ad81fd0c4a187c12a827f1346087c3a687d89f7310cc4f987171ea631dc1438fb89493193c1d38425018a29243808719136d2926312861f04aa09fc4d18239096e292410f4f9f8ca63cec5028f2512ea256c0fe8cc50c4a26dc7cf89f30866110c4f389d9074e1a943278bfe9f3f10b472386370d4e1a9435189a313ce27fc21c857513b2225c03c8ca29e773fb43298f9f19893c963298fed1e763c944f94fef81b2018279dccc50ca63cec4f386a51c8e26da79dc6531fda33147f786531fea27cc1fa8fed198a193c79d893f1fee1c6c4db4f3b92ea256c0fe83e507da27644e48b1718f20b540508061050a3cec73889a29fef027c3f283d11a1231dc1438a3e9feb3fb43298f249fe7063c0b04ff1850e01827f7ca051f3f2ab44db4f2587d63e7c7924fed998a194c25684af00c20a1424d89f31fda37547bfc3eb127d2ade7bf8ab69fdb194c4db4e2f8d36173c7174feb847233e27f4c3c110e602220f0c49f174d026e04d81e09fcf02847d64fe587ca0f8449b4fe3850e383a7f0c2db1fbf09ec13e8060998b194466289c09fbb028413981ea9fb706ac0cd4fd985b63f52662c6510ca6281c7ec864f0f7a252466286510ca6281c2998fd69fb319443278653140e1ef44a482d91faf0fb44e94fd584e609c40304fd387ca25223dec09f0f793f46134822a9f9f041c0444fcd872213627e5cb930da53f267df84bc9f8f065430c4fc586d604c47e1c19900c13f062ea85d300c13efe2e485cb00c13ef60d6861a9f77171c38c87029a2b01842ed8d1499b71a9466d4fb98b9e3e027dbc01f06053ed601a8fb3858e0eea7d8c03301fe0e442684faf961233927d6c5db0bba01827d5c2d507a13ea63268aee906320c425f46bf86861afc73c80348b6b16dc2da4fa7840a2e021ebc5ff1f021bfa1e8c3d107ad3e9621c840c9f472e5c74f8105068200d27d0c08700693e7e1ee83a313b132b63958cac9f3b082400f4f9b8cc231e2760c4670c961a6c7604f998d361c346844f978ca619544c641f9926a07e44c1482989b220a42674f958d2e1a544cf4f938a8232f27c8c6430d4219027c7c66d050a078a7c6c52910ad2f162d78bc517b13e2e3908df29f131ca45b84f878a6213d2601c3851a252c4e328869910f221dc5848ad31c66300c58985ab09162d8a589c25f12061a6458987671d45300e43b8ad31c6621e458489030d321b8c59a848d0ece28b46018ea29f0b10fc5274f8384ea078a7c0c5cd00c1344638c863f0c7a3dec2e785cd00c209e46884f7f8da23df61258a3c9ef718fc31e87df0dfe3de6098849f1eef09dc0304d0d8ca6136c6864f758bba1bfa7b9c4a100c13dc61c284d09edf091401a40638a66018a7b6c24900693dae36886cd049228f2532c63f14c93da61858a4e9d371c8c74d4f6784523d9611880fb1c593d8e09382308bdf18fc31e85ee9ec309a40f14acb87ea21bc5654a5793f210bc4f6402f805e295a74dc02f1d3531260178c48947b00bc51e4881805e2202555c02f155537ce0178df294b300bc52c4159805e056270fc02f1c3d1636017858c963300bc58c4afb805e2bea722c02f1c892e260178b88961f00bc5874b9d805e2e7241ec02f10792e4e0178b92907700bc41d4a7f805e29fa51fc02f147d00d601780348b2700bc2c94a5f805e297a7afc17d04853d763248645142d3d6e322897a948b194c2918153148a19ca261c4c308e521ae017886a9eb30e8c1e04d0d9a1a289a7abc69b0d3e27c279dc3a30cce1a9c58b849b01421c1c1e7836900c23cec1188f5581f603727a9c7171a113d46354856894a700bc5294055805e12bc25680549513196c5448a411e5a18bc0ec4f4f9316054c4f94f4d8c7a2bba7a5c4d309ae0cec1c84f49805e126c3538d0918ee0a0c51f80a307ad329e01786ff0dfa23dc0988ca697c300bc33681e70a2a2f842884f47850a07aa7a2c52912b5335666a85f29e870d947a0c3a708562b342108f3f81fa21a279ec98b07ba264a79dc6a714712d9e0178b669e733cd450d868b13e13cd6343869113dd3cce509868714293cc6017859519a62962577c02f058a1d6427a887315dd2f0e32e8bc29e5b054c29285049e570d8418d4f298bba)))) (q (q (q (ReplayFast.packedGroup 6 0x17fa80dcfff2035448e32186d4a24342a436f50ab8b9e1c64855511f81ae00d288ecd4d1851339e5f785a319cd446e1b3836b0a2d446650a8965132e445e0d9892294a31a242ba8a5119f1445639784cea227213c2ad511198423152887cdeb13562814509896312fa265485781530b4a28cc0f78c16a21b010c4bc8975129624bc4b381530b4a07d412d8c171465442e2d28506a213252c60c8966a20f303c50d50b9874a42e43288cb7220b014406d51038d5215ba880c9cb208a254a87fc5d900c1432e4ec90cb14092e5632e86a50e262e5287ec3cf0596178287dc88d0d7143e616e83d0a1ef223487ac6b921e742044cc5033911e353481950a58d6a42944dc50f1874e124421050ef9332079485650ed9ca21b7a875c999215b010c4b54c0fa0de303c85650e99b8e303c51950d7934a257486b898ea1cf16bc2f08bd90dbe00640c78355023a1dc2872c5750be9438e50a8a19141e281c4b2900f132d43864d3804312f1437e4d2804312ed3c867908978a1bb26ac4d084431339432686486dea1b3010c86c50db847243665198966a1af06e485dc1f72175394672889baa1ab005c28350d3924624b20bdc5fb02f617ca0b8c221043e062c0b850bd8d1a42f2868c5c10e05340e07d8d02a19f18f40f54e63820a398a866c1b9132503ae0758672a197110c4f950c9a19216944c88841134d43264d188411319431e02785e6a18b269c5e089789a2b199468a50c38c6a07aa860c365196d42fe0f28c28a17b08e411050bb84b6291285cc421216a10a26f5cca51bd542de12d8986a16b04ac06d50b393f225141ef89dea163266c1f389a0a15f26ac12d8994a15b26ac5028a0d132a16bc51950ab83561862854d0a90b4a168c4ff50a9940216bc50450a790ee2b4c82750a58aea26ea851c66b079d42864e989fd07ce28627facd4b204621e443f88771612299c569906f14ba1b8c59a86b50d723c241208ff511e6428424489f29feb27fc4ae8ff5131d4286479857b0b6e245a810c99712fe06cc810509f8ac20f4284ec4a5201628fc63b500b894a402a84dc12d00c141de81e8a19141625845018a1120ee264a84cc98f0aea264284bc6ef0c8142564d48bc112f5424e0fb8a44973b1c845ce509188b200d282cd08d20b21ad2847c99d13c6010c4b7508d9782422e4bc8c5512ed42264b38f091465421e62a89a4a10b0a4c14a84d69dfb1c6c77e50838372248a840c23912d541fe4d58995140a285c4b181b914893f1e0cc8fc6a0fb1c84761507b8e42392283ccf0f049200d4199856ea0ef411483acc0f11e541ce35687caa05f26a45058a17142240bc4bd5071a0ce2864824867282d323cc4d181b5047205a425b5055801a41544d5506f941a26545028dc712c541b635c844313b633e44ee506b941e286c4f189d3142a281c75b89fca0d326b450d897f20ae12da756c9a31d5a253a833c1e5205a2862832c9a9143240968128960a0c726ac50d804312f939b6736897ea0c30ccc164505f9356286c50b896312fa07940004feb90f221dc5848ad30dc226b45078a151fd625fa82ec9f713e627d44c5904512b1416e4d4897b036a087a82cc9a50aea269a82bca0f0aea285282ad05320aa010c4ce89a51336268c4d38eb7134141564bc897512da25cc4bb8eb712dd414e00689aca0a3286c32b8a04a09f26e447989b6a09b014c144504b8b5e1ba2784cf0912e941264cb81f312fd411e3958ec2a08b054c0745043943e26f2820c3dd134140fe81f86930d1e269281fc9ad0d2e283a81ec1e51406195c50c503b9a6226ac34b8a0ca073158406d80c2a06f27841ee89faa06b407c4cb865b140d40ce5a38672a06322745a39022a05f15d425b502d83ca19644c9502b85020a0c03041f983f219ca802cc0f1b8d3ffe7ff9004a053223434989aaa04f06642b55025800225ea811cd4b0ce540864b28a1912fe07f44b28a07143229144cb5005a00a286a80fc6570cb226325e7c72f0c31109e5e789e28847108c31f842681b703e406d434986923e6a80ecad311e5406e50d8a0d178a281258ec1b5163940661d3866f079d405e2ba8cd8a02b136c281501393b6136c4ec5011942e284c5068963132a2814807c5a1201b136c5954f4f9e9e2562805c3a7190d402634f8b930da9401e35284a9084d4016343868f141935ce6b98a0aa00721dc56986e30d1e26e2800ca1514022f145044d2f9a5e25027ffc6870d12283a7fecea906db11dc1b64ffb8daa1b3412387389ff326144c8898f131a32ec4c54ff5836629125bdc66516f53fb619c82c89fcf19ac1ea4fb98656029a71ac0d7020a08ba3bbc7770f62098471a4f63825a3d8a7cfca050872279a7cbc03304a11636355858c9d071cbc77e4bcf87ba12444fe425784ae0964516483d8e4e2f3c41e4d6582a216cc28142358e5e08d2644c339067e136256ec4db1911195613882ae8ca30e9456e8cb7085107960f286550ca133862e185c500c12bbe19c839081bf0e9c07e8bb301be0d0c19a8ea88ca333843288f97132e3ee47cf898718b226141f38ce10ca2265c7dc8f9f130e2bbc74180511f2e31644c58b17024235947a54d158ba23452741cce10ca2265c7dc8f971f3e261c3278e8305b631e27dcc4ad095e3a0a7cfcf971f3e0b641f089849f3f19444cb8f970c9e0f447cf83e51261) (ReplayFast.packedGroup 6 0x6d40108e1703fa23cc68d86e3166a2acc5d7891911c635da5fdc87f14ce268c4a789a503fa16bc2f08c29059611fc80c4169a07a408c43c887f10ee2d1c5848a6715a63ab40b4897712ea259c6e3894a82d340f40b4874b92b6348c4ff4169a07a435c2d78169146600844a64585885a40f42c28a19135a286c4b2897f178207f46394585a07a16145028a17135628344b1897d00ea07f45fd88f28b0b10b481e85851406282c84a896112f626a44448021203916162c281cb085a40ec81e83f51a6e21e4649874a9a6f347469b81fd12a634ec1f0845312a934de4b4896d001a0f84229896e992740f443c887f10ee2d1c5848a6715a643ec649895b13fe25d44d18d23804205a2649d03b192623d44b48977001a12cc8734c93847222c447e894f134a07f42d790e709b615ec6b288f3185212245d14c0fa06643da2c2c42d0b092ede6f58a03141625844bd8993135207bc6e3815304b6324a2c2cbb7135a286c4bf858520e12ede81e8c0f1a46408c5018a0b12f6264c4d485af04722eda691c87910fe21dc5848a6715a643ec75690db04723c22377c4e5009918367b78fd0870343b434389be844b213c2ac418389d20e040268183044a1c6412980d704621bbc0f442258c1a0a041378225205606b480385cd06b21862306c23101ae0364129860d00c212a420a460d8b9e3f6a0c1c4eb030608a4117860d0dde035c3208035083e0d121c0c4e90701105e2548eb2870301341c087191a2e08bc1148417212d29862e68618882b17343814381809a060c0848d17006a09bc19d82312156105406c8f810e05060e117822901ae0a04137902b006a06b42e683810c3101360c1804d1c7e3c3c124860f806a0f3618b8ea8862b181466742a59c7e33ba026c2a50306192402683cd08ae33bc39389c0854b0a940c18649009a0c541e6ce3f1ff50c5622b8cef0e4e26f2152c18309d619240268477207a14642a18e3f19de3fec36a8727049235340d880350ce60e1c43b834515a60c541528255209d01360c1864909d61464026897f143238fc67786d50c1a181430782330492396c01a8997068a0c547ef82a4809b060c324883b137a13ac0c186491d3620ec29e8875207a146471f8cef0daa1834302860f049200d41a28315054a09541128a6108fe106c538804d079a083c1dd8b4b200607e2530cbb922510a96118819b1fdd060e53081831d520c5c18c8ccf006a179c06b90270461060e530903d042a3ffc1528a19143625fc5078a07142a168426d9057118e24a428c8d371612213c62a8cf916f2348c2ad80f3064e1d8c3d787b7031203a45338c0910fe218c33985f503fa060c0d24d378a3221e43398cd983fa25925a2cb450dc129461658c4a883b28346258a12854b14645308a5109d60a9469b847f19b240f47ff9121113e219452890a908ee08c411480d7082a10741298f6f068a0dbc1ae8061033641cc0ce85fb2001336681e8fff2242226c5848a5119b2284450b8a0b181a33e266cc635224222745a390a91852408c0f681e2854b14645308a511a6e0a92528d0a91ffe40f4818907713790a9628c84eb14c213a48548fff207a08541148231046603ec1298035214e0a944908a0312c2284450b8a0b19f215d426d888f111233645288c0915a6068c0d0816f228a448437087a909d90a9611984e90a8611dc7fe806103360a941519010a14f0e94836c86b077540467ff903d20da41cc808506da0e61464811887910fe2c2453386b920da10b4269905ca0ef095413490769ffb0dfc18a82d51ff940c612a90a70dc209a48184a61a25e298489585c30ade10740308131046144be530853d0b86333c16e83d11ec63382895c5c5199d3fd681382289ea309b403045c38632170c7a84a619fea14f44e98a61143212441f389fca04309ac8974ff594c211fc7ff853d207a13ac28c8491204219347fa8a0312c2282c5e2815320e6264a7facff5223b27241f389f29feb408432683a7110a44dc1dd85af085a44746148ff51bd2352a88ac23f0d714086894914894c314f481090a10a7a44ac326907320423ffc81e851914c2239c4908a0312c2273c505897b13f2264c26d81ef0366054c6e38bc5108a212c2438489103e1f3c77181d500e20984382878107d20252530c53d225619348399021207a13ac28c8d4b204621e45a9911512ea26340d9864d14c23d6288ac64d20e6408c43f8a67222a34ec89b83e71b8e26128a7c7670f66069a8a6c4530775452e1ee89fca257408429e912b2293277c4e783db13f144ae810853d225344ac1ee9128a22b25644fa8dc713153fd6337902310f221fc5848a6720de1ae435a823302fa08a412a8ff4a14f429c77f5021a122408488a838b070a447c64f514794ce2b4c873d0e711e543c60f781b302a61e8a810d091074e109406b853d21e22c7c28c83cf0cde094c1148255137a408481e9043214e19ca848c4552121451650185e11415450e69489c0a2830794501865b132544fe4eb8379138544f633083cea27725540a98986a2732a24444513793960f9c4fa5001a06a257c500899102a64002116cf6f04592e763218b9ca26b0ab433b82a6a26727241f089d8a2632eac37f512f83560ab2896c9ab20a20032895c9c307ce275a7bac6651ee944a61f089c6a24f197438044e789ce1902892c65d0e22)) (q (ReplayFast.packedGroup 6 0x423649189609e7f108479f842aa10f3024283508183de39c283fc69712d541de4d8896b183624d2839c365063909363248a3d049a1b52538c6a514e14136028904ca0e303ec01a505b931640ee4c383df126140ce028804f0bc540c638d8e9089d32aac2b3845901aa108a026c4e900992f2e26e82be809b2f2c0264f438d4a0da47a150258d4a07a2811c64d0d4a30ea80ec2d52015291652289a3134e16844d25019863215c2630c4db18c13f960f290229e23423484390c49d6719a438081991fe137be13b8da584f201826c2c6671e212f962e7818384ee1c0a06dc04d1fca013406d87191379036e0268be5009a036c35284e50305036e02684a501b52f96324859517c9036e02686a501b637bc333804c81b7013406d8fe4977310946d2842a922b170448a40db81b614f40268717225113b634684ec81b7013427586a50c9a21ac5dc8d850252036a66dc66719b51a5e34b8eb2a023173c03043d784fe19a41eb4a6f94de19a47fec05100a6173414487029fcb1a941d384a50cce3f9420b8def0b9e3ff40305007850a1bfa801c5cf1fe13ff6252812d18593fbe0a184d49fd70a0451b4c6d8cd231b26f1d0811bc52f9671f8be49fcb1a942528c769fb70fac1f289d69df73bec4b94d5b8d26356a7c0c9fb07d6251a5e9c1f317a53d462bf8447191d3b762e2856a9ac704c46b14eb3836a1ec273fcf6f04d60ab2729c7a7031139161d28e4499bf1a3c66f4e458c960eea70bc26918533dbc6144e1192ee08e44d24ddb8b86376a700c1070069376e89580609adb07bc0a98d6c9b2f192c3b74d7784d63d4269bc9691a4719bc6f44c93801a26821a2c389068930a6354822897f7006400b8504976f090476e4b3b8596023c1e8483b8e5e1d2e0a28af08ddf091c36942198e461b4a05fc11f01ee051a026c0bf12ca013434f8a1b14320fd465a903d0a322cea05fc04d0d5a02fc4d4869f0d521a142758519043225845018a0b0b5e285c81e897b001a08e40da80210dc222743df8bfa843340f45db41699fca086449c40bf817e013434f86ad0d5205a205fc53d017e0132152c99b07c2267205fc69f0d5a1aa4342903d0a320fd405f89250e96281203ac9a30b5e2692026c2a500ea40f46148e450e4e01342c786ee809b0a9403a8c291c8a1c9c81e9053054a01d43248c291076013451e80d70fd2438a614c2a513811bbe0269052854b30a415286ef18e740f48324c29854a1bbc03a8543207a30a472287270152423c0069040985340f48754585934e28cc4c8431590a6227a152c0750b0a16540268649107614f428c82a5207e40f400688b111aa23f44d489a312d2253c4cd89a51342353477f85af09b621e443f887718522d4c5338489090e17846b28a2d059e1d040db8ddb0f610a962ca8315054916162ca84570e4633ba03ac0750dde161259dc97f03fa08e473f86728f971134225875a80eb1f2c03a86ef135240f48124a95991a0d544318c090bc129164d189a7129e269480689808f971bbc03a903d148a417c28c902909d20b7c3e590e11bd6352c811887f10ee299c5698a41152a010c73790d8952b235447e89a3129e26042d28b2b02a63b3408d86df09ba141c1aa8a94948b01d42a14169a05240f428c854320be05a40e58a450086003459d908f01ea296e1f2892e948b437c8708575215222c447e89a3129e25a426d81fd144e215c614887910fe3fac5848a67023a33e462a8d6506562e8a03ac6ef00ea161650d89ad207a25fc0da8239143225944bf81fd0a32296a03ac6ef205216142c485eb00ea285c4bd89a912c2151481e8021148a1efc700897b135206d411c892111861b8444d8b090fae071c84a8aa919e203c41978eae97f70e9c07a894503f600ac0e189df00f219347084a45913a380437040758dde16142c4853d0a3201d2276c239036a087203ad03d09da26ac4b189d112fa44b403a81fd20fe03d41f6894689db40f42768a451392268c00680f507da24fa522c4ed205240f4522800d01ea31cc7008bfa98e7252c4968239036a07fc07583e500f2365c4aa4bfb981e347443b8ad314ba00845fd896c981f07f4100892e97f70084552c3ed125d29167008969129e07f468e887715a6266c47e88d5039640a46148a5d08fe095452289a1154a24cc72590dd1baa303a552c487023a07f468e887f0e9e006c2aa8b3c948b03d41f689328aab05442aa44eda05240f4811887715a6291427689a2948b40f47008a5d14662534010896689db37ac6a5902310f22d4c5528877148221fc53388d511fa253c4b4898102a629140ec82611c0230a4281850709da13747298740975f253c0fb89808b0b1464377853d207a0fd42c28929118e281c50c89ad20a6286c507896512fe06d411c84b303fa03ac339887916122d4c6e68bc1096e385c1d58baf065e029a2c2d03b207a0fd42c28925140a285c3a5ca0d12c625f489681fd09661d2c33945858b0a40ec81e80bf1406282c4b0897b13520084006823911e60e9c248889b084a1f5c062905a817f40ec81e83f502d202fc47a896912ee25d44a5800d09661d2c68e820101ea24ba3a5c87f228e21da05fc1690e9634740fe81ff017e34ea3a5c169207640f41fa887910fe21dc5a38b0916a61f5c5338ad317f600345e084b709660cbc3a58c7311e2439c4ae4c738472) (ReplayFast.packedGroup 6 0x9bc38a86430d7e012a8cdd13b178946661058b82879b1ab41e68f6f223f447c11743cd8b220f328cbc66315fb09a457e518d8d5a46328cacfeb2311165e2cb8cd2a32700cc2ce4dbf8a3a36fa80cc5d7203146462d089b8a31f265402489d0a31b12ac8c5c2830e014626815806101b23e4a8c3c6e30dbe09542cf8a36a2eb150433f4a538d1a1a4c50d44178e321a948c3841714a637bc8ba51878d4a1c6438084171bdd46164228f2ca307254482289828b8b1cbc0d585890b8a18526d8c6451b6146062c78a0ea2ff269460e8060a2fb186c659ccb30c2945ee1038f82983b09dc60e51798cba09dc8bbc71122eb173c37f51738b42276a8b8c589204d45ae04b916183da2a2a744ce89128943ae161803486970d5c1a585f88ebb16dc3ae4ea392063a8a37ac66b0de941e62c79078994f0a1465350bd896643aa5e2c68f17891afe35f88669e6314f479850458a3e41127d2c3991f493d063528f409f4717ac85e4c6d805e3e8a632c6a318d929ee3338c64907b1924393883d14f62e4a6bfc5d10d46197438986fd092a127c37f81311afe01842b89027066e3caa3bbc65b0eed38de7438e369cbb196472e510da03e4432751c68d1d45443e80f910e992b136c64a51578cae4582852c6ab045d41e635590789a6334c4852474d8cd21d327fdc6a11ff51e8e0fd87a299371a9c64d51538c8a366a42bc1e510ad008636c8020a29f01748a74eff83ca3bfa81cc127207107e60f281f881d70794075512f8c963c8a895c1e520a5329e2ee8ca69f1b07947c650eb83ca00a27d8c1071f612d0e5c18b42978b195c5e24f318c923cc27a4c6671e912a260a98a8894b3192452c44e9892e13a21ebc6a707ad306632d8c189feb1aac7fa50b9876e42e2822c65b20894276352909c9acb136c6b24fa58d163e92796c65b1e593d062528f4097531cbc5d44897836a225a61bc1e5186d0566326815897a707945e94cdf8cae337a7f5c5d91fd540c62509030a17b13dc89750298cda078a20bc6a5082d400e0da90bc963b1a3458e4f7b8e363dea41ec64910792a8634e8aa09c6b1ab471a4fe38cce3f8a7fbc49b1fed3f763378fdc98cb1a8c6324f298cca3ca27a6c6351e992bb63308aec9563196455848818e4e2202339c1e50ce52f9638c8be49c8b11747224b9d8d3e2e727c9c6ab04613bb63238f929d1719947454b738e4e2dca74ec6d92051378608f8e9c9a8f369c4b04c5b8b66055480a4a6f8e1619a45378c7b200637da61ec52312a1170e2c485c282e301ac0b841d3987a074a60ac58f22ad2cb6330867e9087070c34b87ba83a719843228b2d03a619fc0f686790e520e9c583912b1086378432086a920aa30548758657136d30564bf89ad036a316a421c3a70cc2074c1e9808f0c8a2cb433f8b072256210c0f689c1133240d460a4c5b93c625fc4d6894920ae351a0e9c3a70cc21914596916b03da074c1038c5b206a33e433c83d3079e1cac04782cb22a2454c829800d0b4a26044a781530a3e3bb2812d03519f237ac8a8800d133a24cc4cd8981129e054c29287a298b719845968c5a982b34a44c1904f182a2ac26b6c6612049074e1d386610c8a2cb433c8d6d03a61cda6b6c6610c8a2cb433c8711136e35b46f089c122a2195c014899d22de26826b6d0351ad945be1ef8934a2db45b4292851d12bd45b64e6851f12a545ae5968b48a2d319143205167866e13d28b2c65d0e2a19ea8b1c72d001945862d78dcd1136291a8afc3df134145368a6896a9daf198c76b515d8cba1c4c33c515b8ae617ca8acce7112d545268a489b0a2af13d48aad0610add452649a83df136944e6331867ea2570e9c33083d3079e1a943898d0ea1db1cb41058096a1cf095410f50e383f62522865c34306761872596cb2d0d3e013429f90e69adb00344cc4cf9801a268a596c04d19f235b43528647165935b60268cf90c8e0e946b689a3140e13ac8958975005240d46f08fe899f3013467c853f229133e66b68a0513b2268c34690ed140201345038975036a08e486590e30d5227fc8548cf9111e22243df8ad3146626344ad802b2271438e026853f21c5432e6b689a3140a25d411c81b513b201348658bc1111e1efc4ad800d005640d489ccde1127d441e43185fa965b19745964d6d809a14fc8a48d6c85130a2486cc1231e9541660f781fb126135b602686450a7e13ac8768519074e35b48958e9f21ce10b434286a91fd2378481a910720a642a486c804320b230847565055a0a2418a6b6c3a7009a198429f90ed0a32455482a90e3079e1aa416583d3011e40d48a9912f21b244e486f80431896253c6b68980a273274c4b2899720d207bc0a99138a1b325a44bf894b12ce25dc80290d8a0ab455481a804d0cc214fc87690550d5243728aac3a7009a1984322853f21da45546d089991382195c8565155a2aa195c4219054a2ab210c8355153942a195c8a3515192d237944bf514d808627028a4c6a5009a197486e5147a1c228528a2ca130b4a286a863c051218d44be85485a1141d44ae1d2914c86b3133c1ac90fb86620e4266accd50d69429e32e8715224e429c37e50ed8a760132873c66121bb0e9c86e83d2a16f42dc4ce50e38cc20e9c56290dd879e2c7c79f50db9e1225fa86bc9cb0b5e274a862c9db0b5e278a853c5d90bae369284bc1ef12f5))) (q (q (ReplayFast.packedGroup 6 0xe9c90740db81b627e481189df14e2285c22185c313521a343338291094a018464d80a1050e25ec11c81b5245a25140408b77233d326e06d899301b6170c4d481b9052201844fc902313be29c450b84430d1a1294916894512f608e40f88081233d105e06d89f92046277c5388a170b8626a434686671416326c7a083071afa280c7268417142139369028eba9afb486c2e18c9b094a3d0c7264c9b8b8635f490d4bb99fc601822e1c667052212945388bb90b8646225dcc0db0cce2ee420bc41713792ee65388667074e129464d9231177148be427855c9afb12941d380510d4a35f206dc4a50cce0e9c1e780db094a1a949178051074e35f61b08d7ca4630da41e745c38bae170c64d40db8cce0e9c25283cf14e248bc33383a705221294352836906c20b6c1ad8cdb193610ac13780db01ae2bec0d68616a45f12941488061204648b47ed490392062812916c667074e32aa7edcfdb12720f7449e4acd874e1a940968129241a2b3290dc4a50cce1a945dc83a724352ee6252829100c2036435283a71771483e352920e9d470c642eb86a50ae1240e5e089748f97240c3e58ea2a1a31c64868522b82a6059a912c07d038941ce06882209a2b171c839486d8e022dec6d2473b8af2068c2fa46898a4e14a44a94291894a408c14881d30d1214c468a4689852212941d390230d4a473c32e805324350a4602784a520461a9439d89f90cce277c1d38a71142e489413b84171e521c043838a111406176450586891d7615d4448885318c20c1c43682911af921b63528417142209dc38385d914163ca4501902313be3aec4478c0910da264a912c73b137921b682289608e771a9439d85d910da45c466d51f5a0822672436c6a5094a1cec2ec8a710cce47d239dc6a5094a21b45f285cf23e6260c436873b094a48942e78cdb17ca09544db89990372489e8498950a44b21b42e790738cce12f2436ca71094a014c39d86a5009e199c8fa83a71afa2ee44369072a4373cfc1e94a718cce0e9c538473b85021cec2e78cda8e77486c14084a50d4a199c380873b0522408c913922524530f744ee5225a44e129414086a520463fac9128cdb0b3e478c1ee9013130e2cac4aa5227a44a1a9425291e31fd627dc4c589f510fa136c5958958a44b1a94252902323c6488e4ec83dd13e5486e90d921d2046486c4d8522183ee258a90fc9f30a3627da90ec3dd1369486e1238a38a43329a482252178a46255290ac52912a9094615482af1ede040412852138a46257a5eac24717a9401e3349006a0ff41fc4cc513fa27e277268ac04f0cca474c68a40b7855a02dc154520da41a10aa908cafb15fd3d1e3348f46a41f014418c8d7ca3eb47d4383520d86c22ee2905d03302521c1a51cc6a5147148260b7855c95cb14645728672a40f25f472d8994a40b15d4448885318c1189e50989790472269a2afc627134515762ae855ea40725dc4bc8cfb12f9480613b85d90e0547ce33491f2a3ff193461d51fd8e1e37ca8fdc64d077547e60cf8f0f23ef041401a42918522206a8c9c1ab22f9189e4ba823914091576313855ca233471c65b84f5232644628fac6fd04ee1cea79fcf3f063a2ee40198868a3e70a1438351f18a7e3ea28f7c14b01fe040c1df51ed8d12168466b506d89d641b265ec53b197912a635284a916f547ae13b8f7496d3191c5b44e639cc60222255c7150d4a12ac13c9126a3d3190c38f8678a3cf266c4d3852b129d47962ea8570a3c70a0479451e196f640aa5d8cbb100c131763438c5d0dbd477e1b3836b0a1d47760cb8510a3b7131c33c51d985b644f28ebc9cd0b46272a8eac03304a5216e105885aa3a7145451f8510a3a306642f243158d1e156418a8a46a39f074c8e6c3a70d5a191453a51cb8c861c8402551c99c760182539ca7313f9471e1b283610a1d459e28883690a29327e2118c9f0666459a0e9c64503a5435e1ad84d697fb435c4e4467b8cc23e220e9c67b09222ff40e951b589b6156a8d9c1530b4a305a8d6cf6f0451469634386e3167e33c276fc6871dbd466e1e490cea23313d419b8034a18b283c88c897ea04b1a1c5a2487b836621ea6b6d0a90dc1293e84884d08cf7191433d4a4384de1c0233dcd6d0c8a46cc33d8cad235a074c251847f173a431233dd1b314861cac7248661235a063429d867b03da4092521d1ad1486074c23f91b3173a293c8d98b9d148646b443a91b720d646ec8da50c58cc234648cc853f040e40d48a38cf920a6003400f85a51d3a43244a78981060222740a9851f0596421a80dca0512c626540a9901a9ff343144ec4a4f9ffe40d48d8906b2242227444f8c0910ca41748378ff9234a27648cd89da917f22fc4718919149d47161a1859ca0a307c460d501ba0a2406a8e1c15312a12ff63568bfca38318743098197035946fe0508060a37b2c2472e51bba376270c1ef8936a3770f6c1f4893887272bec27a430186060c0419c8392a3732ac44cc4913922626628d9d1ad236627028dbc09f04122d2a8dac9a11bca27ca8d9c9991bca26da8d8d16d1402256c29589c8a34b40d47ff91a5200146be4d78eb7137146b633086450d5a07a283ad0750bc146ae2cd86d4a35326dc66f89b8a34f054c3d151a587b644044e451a3936e25444dc8153178946861d383cf163e108260bcc170dc1467e22086b8a33b) (ReplayFast.packedGroup 6 0x220c12a91b9138218b450f863b0c7e0794290867310fe299c5c3871709360f3c5f88702970f287c290867310f22c248dc89c10d3626fc06d89b3042a1a144da843321e9220e8dc89c10d3626fc44180db13660e644d886a3137218c450f89830d0a079448088d71166075c5c3808f136e2c5c29089b50ce637d42198879161a2c2411e8e4d19c9220e50f87cf110649fe93d8672970f46e45c389c0a373287c4c1863b0c7e46e443b8ad314822bcc42051b99a52085450f863f0ce6146493d89af23723ea44d851b9943e260c31d863f07ca0e641ee8935136626d446586a9158a413c047889d182246e2579caf315612e1e297863b170d49f629e8fa8a4f30e3493c527b8a5a2542922d245099d49e624d9275241e135c0279244a4eb0e34353863b0c7e126c7fe83d309ae048403041cf936e14844e089830d0a079468e887715a629040e7904f0dc61aac23f89991562023c3f241cf936e14844e089bf1a3a21fc533898322861aac4dc8bd9039e49d293bc3ed126949d62908d1d10f216bc31d81e50c523732939cdc714d2497a938c54d080d49be00a80171dc6234a759c37908663352623c65d20621c4c60e8b7780c2127c62342898c9211b434d8f9909362ddc41e904d051111b63508eb3147a11b412486d0a4db163c34e8cef09ea296619f8a58a2e745cc4ee414da09a1bfc1b5870081c303840a6810a86830d041dd526b80a60a2a373c3bb077e0d042ef46e588ba473a30fc6e70c3e1b92934c2d90a7231646a0cd410601499e24d8b76a4cb15f411f8cf0a4c7112c930c57b191d497e0f281f702a6304a92ecaa30b720d54283525b8c6218b42918c190dba424a61ac6951869496620683290d69495e2c986d49543119c5505255993e2e12929c73703b549461e0833f172d493e16c83d0a49b042423d524b86720cfc26a517d93c6110c50d41ad835a45f2659c09d1761172e5d091dd0b9632ca924c66b0796145287ec01f060918a61cb86291a3a42fc43f847f14ce43f2465c8cb1cd602747df5247899e135c922c103028d490e1b4830295c3190c5705241861a16c42ac4b0d961a19ca04bc72b041614ec04b523f921a036c4944a438d4e290a91ec53b0d0548ee0b6821ca473286c24189ee9a6b34d450d5237913a30445585235845e08a40948db8a46709541149143a2862662918c439168948b64df843913612e868ee8ba0a4371ca433c520f8936133a906c55305ba014405152059e72286c8a286de8b4f054c16885a70a0d31f663e822a8297040408f814aa3e7262c2418988a3c71a847b6822a9217242c4cc51c78d1e1a444f451bf93ce120c4f94553874619842a9519580a204bc8c6c2dd1f3546261d186471fd1154e2a98b60a257058c36850f787d2252242eca070a3e265c0a9903503de06cc49488eb0d6a33544478c1110ba43764cb8a07206a054c7714b2589d618ec323867f1b6612cc4a482c5164942e631d84eb0c8e19e484ec72d1381408e2ca8afea03b44ac50c5019859e0b445174f4d8e562d5252bca5713bd332e66589ef13f610bc4f04f43a376271c1f1893c9e830bdc43a4f3b89323eaa759c6a102c61b3218ed1c70639334e3248035147a334a751ca11140603a4505407b83fe06dc03d81c49aff14cc27a4cdb86be0dac26b4c9f8a7e3d325cac39913e12ae679d83d294e3349c59f90f690e3267c25b89708d4b1bc437981328b87175c2e882dc89571c8c74a44a98d3e42e2088c99f09062682087c111021e075a24ac3e71399105e34790be81b712ac35284170cba036c24a87130dfa408c0e984a91d66170a255c6a5082e036c24a87132046074c2548a71095601822e1c0db082e2e5435284950e26408c0e98a71239e2ae42548d7f0a6219148488c9e882f105c7518cdb10e2105c35290190b86336e06d84950d4a199c6848b7700c204b456245c3882e3a8c20b85c30d4a036c24a8cdb237e3d0266dc5d923e5170e06d871b0e2e105c2e189bb01b61c6c4c180db0e361c348ca8f41137e26644db81b90a363d0c03085d919b609549134f43874e036c24a86a5013a049c0fc842510f210b45848bc112d53d063338ac501b5170e06d871b092a0e9c8118f0d1b01105e20b85c300a2036c3528f40959b1ebc0b74417882e036c24a86a500c2170c5668d088b87170c438c0db0e3626f22e1c0db092a1a942e18871203a3d0c63b501d8b86105c06d84950d4a34245668060a01740c403048718b86036c35288711e8342746844e4d8af615f43af4e318cd209fc38045c38b86199c06d871b0e2e105c24a86a51c623d049058e4d00c13d0681189b1074e036c24a8f0d1e7f0f844d74de390f22c246f14e4d8cce036c24a86a5203a4372718c5c301b61c6c20b902301b2018480582d51b0338c44d74d7d8a52254264dc57f1b0121c614180d910e2463220bc6a501b6125420b8b779a12066463b4a718cca177437e4a3986f606943dc880c882f036c38d84171379170e33383a701b61254352920d079d12965138c3712b5105e20b8667074e014c06d84950d4a3cfc562441781b61c6c4dc80db0e2e1c6c4dd80db0e361c3480582cb137e0794252851b1896105c42244a581b61c6c24a86a523c626da20bcb0919f608cc51c42918b9e401a0f4c65d0ba2321206dc6a501b6197432281e881b712942e1841701b6)) (q (ReplayFast.packedGroup 6 0x3194650806085131c2433091e9174e14fc1444a6594ca2c928c0c53f183e0b6478a835f060144066049100982b1a7460a4be382c62f8a87bc48317dd3fb61778fec9ee7127c7b94cbb93ba27644ed87210e2a27844f18cbb0906217c5698ebca1c71a6c41e4ba78d361c4c3318d0909360a1c33e8ba703be28fe51f83d096e319845b847a58f4a212a85cc2ab0562413e0ca81ae964b1a742c78a9f1dd2042401a4a658d3a29dc61547db90461f6a1daca651f52274c4d681b50a8a191c1d48d8312ca0ed42b991810b122aac50d8239096e223c3df8b25077e2d9c4fe8737209e43da592c079010e438c0e143b58c8e13d416383b514361a747da845d23f10ed61d483b51292413c4e043b5935a08e4446864712ca29940da81fb038239c43df842d111e0efc35b864709ea2c9485c83b51f6929964d683a51aae18fc31e81b50c8a299450d82391f6a15cc8dc888f0f7e070493dc1ed0cfd46e635b8a1a9f6b13d42b78e6506ca15aa532c63f0b1e13d42b78e6506ca29926edc6450cc246e44e0485d86f22172574cd1f077303ec7c943b587720ed41fa857324f61aa4259832f085a0ea449488c7058e3ed42ef80e315d2029c24b85811bb6285293dc4b3065e0ea449488c7141e15f405380e31a612c9621686b113fa34d493d86ad164a407293dc9fd076a0ee493d808712920fac6128a18a4f70ed41dc8fb4a4d701449354d6b8cbe35aa525c1b91496351256acad50ce549de4478b470ce549d631f92498ad60d942b75227874e48162b58571066e0c6a8efc6fd0dfe17fc0988060a373360c33f82950542347a859c08702120efa828c66105b6477c7cd504f93c6191c7f7c20b16593f9e1df80871f690a2e321871f1b0504a6117822902520a2a7edc8f720563e1647b91271eea2df27afc48318cd3cbe1158ec981fa00d2762c1b320a13af67ff91209bcf481450245bb8b76097452e4de38e5e3fba6bac4dd1ae9373e38b863f0c7a3b22200c57518c2100435d419b80c217540cd4d8b9fce49248514d3196ce3ed2694c49d0fca349e09084d0995725242d18940992f250c1f289dc82d33f6c85940b382d2251405989de8b0b161450a4b878906275a5b2c26d0451179628891670bc92bce6a486de95d7168c5084a1f9ede09b415643c593be10e44f643bd877a18e41e24887942e317450c48838e2a2afa375c71b23d518a631d863f195503be9078b17093611a40508de6816318fc05889bb0c5226bc07789990d561a8435689b913661bac07789990d561a9c4e08629135e02c44dd8a1f0c7e07944478889168e2b4c5138e43136e11fc78646eb937e1bac62a40ef816226ec50f8883137e1a6c4e080ef110d220e05889bb143e220c443cc3712a1220e35882150c5226bc058863f10f203bc58489c101b61a8c4d98d310dd710b43ac922c8c5302c44dd8a1f0a4e18a44e0869b0d4e1a8c4df8999137215d46f186728c5302c44dd8527143e260c34281e51202235c4598ec510f221fc43b80ef1612219456989990d561a8435689b91c82390c4df89b30aea3cdc2fa848b091a3b3464786b702f23e12077cd29016226ec0f2890111ae22cc43b8ad31b5226e434e86a9137e2c4c4d940b1930618ec31480b11366036c354869f0d5a27044dc89bf1332450c0dc9157136e03bc797890a81df260c50f80b11366036c3569143138226640dc86a913721a7c4df862922ae26dc0e789af113a2d1c44140b18c52260c0f280b1137e1a74350869b137226648a189c1037203bc4d781cf136e413c61a889a839f18ec16c8c9681df287c93f8983016226fc35089990d36270450f863b0c7e1a1443b8ad314822bcc69340b1943e18ec35880b113721a8c07789af039e16fc25e40ef816226e40778b65136d03be4c180b113721aac4cc81b90d46450c91340b1943e18fc05880ef111e2d1c33986eb13620f841f28b87135d1bae93a927b135d02c6358863f085a48b444386b1085a48b421989b50c6e328c0588a1f039e18ec2978b5d0dd612745d846eb8a5e1f1c93b40b18e2e2c5c24d84d3024202c2077c6851b9e1ad407789c10d4e43ca077c57b0ae6151435883f50c52260c31f86370d0a079448088b30db21abc10a8aeb135e2bfc29e89b109ea0af46c588790dd6204423f83b101de3c347af89b7036630d26c5caff1362287c31f867307ca2e1e49a88cb187a26da575c6d90d6218a450f868503ca073c29783ed126a1f1c23f86eb1107160c4a847c796ba18ec31f8cb307a51bae43b8ad310f2207475e4629943e1bac4cc86ad13661a9c4e086ab137218a44d7927b0c7618fc50f86eb13321a9c4e086ab13721a8435689b30c5226bc0e7852f0f8e0f4c23f868515d642fa3e3ca1f0dd6266435086ad13661a9c4e086ab137218a44d781cf1306240446b88b324f6023c318863b0d0a0794339887715a6290408d81910a22167c85f848b1bea1c12314c399136218a44db8d8b150214dc92446298c7616bc93a86288dd718c450f898303ca46e44e080db0d3626cc4df83991362220c4d786eb24ea19cc43c8877161229045c389b5162e1f1c5f852758c7e14647d44b8796223392375d1b91382220c4d7863b0c7e1bdc2e685cf0dd60f4c0309275013a26d41f58934910746e44e0888304aa2e1c4db85c717e243d61f389b497e31c5c24d8702970f) (ReplayFast.packedGroup 6 0x19848f488751dbe3e5a7e6c531140d3e5e38f871d0c7211b42988a07203e3f3273bc6611cee47a2542d0851f2e25ac4a883c710ea3b7c4c183c70cf62a144db83a30db2196402181ef03660f1c43a8edf074e18fc33089b1136626fc4cc91b70466104c6e451b7a46a3212542c9b7150a270233dc6390cf5466e24d8c769dbf0e8c8db4a858c72371431f915d09361c4c5428edf11ee02d47a55085936a3e5e1e386391c92082c3968b2d0a6227ca1e3c3a3078e3e5c7a1cf4313ad3e5e1d191ba9efb1b447be86cc9d5b27f46fe89e28f4706cc3d1492784b6249a67bd0351bd633e48a8800d19ee467a1e3c6391b1e2c1c29d8d8f0c7e20f46c7872d1e2218e4330867d160e36841e385311d593c46028813d093a3d2a756d035074e3ce40f68519074618fc1cb80a31f2e0f4458f82dd06b6421426b84cf053e050c6f0842d08f608ac1a18deb0ade30548318f112336223c44487bf18122b4c60d8ead12fe259c7378a329f2f40d41d38f390a320e8c31f839708fe1264030826b1bd63e5c383859f1dc2418c6cd919b087249142728407060e15ba922c821103a1efc44d8c1b0dbe25fa7cbcf391f2d489e4e683e312853e5e81a8f9712ea281c7e6c04313453e5e6f590c511f6437a7aacf97053e49347e6426b84d608c47aa822886bf051c66d835f2489436686c8146a35f24d44b581fb12a1466e497893f129224cc8bcc6570085051e7a58eab028d366e4f189d90cae423a6c7c3a30fbf26c4340c93507c626ba1e3c3a30c7e18e43ef83c70d02366c878849b24ce31dc6c791791799363e24d8f491b1e413487c517986d219841e881df0cf945de3309152a1ff12b42e68c76a1e31f7c1d191489e531a544f746818fbe0e8c31f8681095a3ca27bdcf7b13e91a063ef83a30c7e1a04794cd9b224d3ace3458eb29b371c4c8a446818d021f7c31f86390cc212bc03091771b36126c1d187df078e0e9c4db87090de21c1c8788d2d1e5227744eb89c313b627548b9851d0aea3aca794cf29136943c64a389fb07be278281dc98b12b227d488b89f69e5326bc1ef89431d6e2502383c63f244d1a068cd83c70fbe0e8c31f8661224e1c1c38487110e263f8c4df8681147f175c87f4681936e26c44dd91af13690f1e31f8661147e3e1434083c71e5201847f1903a878f0f1c3788516947f28fc379903b179a0b6c6f6503b8fbe37ee1068b0a947f18fc47b8bcd0c7219843ef820d18dd1f7e31f87151da228fc941871507460e9c31f83970c72198494687df095e12b433c80610a32307413b91790dfe167c7708dfb1ef53b8649d89e713aa27144b8898921e2255a6fdc6951bf625d44bc894b12de25b44b389231d6e37ac8ce897c9bf71a546fd8987036630526fdc695250e416c26d81b31bf51f7e1d18a3f251a4a0c81d86610c7e1c54941912704f209dc0308a7b0fbe1734521859f074628fc94683a7072e3b8449f83df13b13b867ca8deb1dc13dee94489da9dc346c460a8dfb09b64a226fdc65b103e211460c8dfa947f1c5431f86390cc240c42de849b1ef63b8451f528da5061c541d3863f072e19844f989e512e6262c40a81b3251e015460e917925194a3e941898b03660e9c4f288150e2a18fc1cb87df224e37bc2e68a7b251b27dc4fa892312b14a0e38a86391d85434e8e389eb09064002702c94121a624fa60ac9dd12aa276c4ec8923130d22664d792831361093633086430e3a1a742c78c150a624a340e98a650e121c8438f928f1132381493a856b0636179c0198335009e066406e8f9304994a3e34e8b1f185522661e783d5025e226425883630ad14a36330864318e130563308643182a31c61d18c70982b190c60a528b8906337a7b5c6a11ed54a261ef8940a50f24fc1ef89f29fb71a843848fdaa50b26741ef8932a5070f6c4da52818d5630027b4c30d1ed149fe49983e913412e1e5c389d4a3d7279c1cc89d89fe327141cc89c29c5f255c1cc89549bef014402785e896732ce46fb82911fe137de7178f731bed31ee37f813118f5412e13c82aca05326b40da897e9f2b3e544d2869913d12e565ca89e2a02f096c825471d8b2a14ec38e864309ea296431d867894b329646774f2f8a720b646c54ee58d4e197438a8ee49dbf2bb4389849b0fbe142c1e84eab9e9600cc0818eaa9da347ac6d2c8f71b4a3e12158c1450e5e0ac22cbc53d0b2d3afe14886529d3b00bc1584c53835609dc157409b8136252c0ff892d1a9a352c0f681e518a6253c00682751c55314e4a581ff125a35346a581ed04d238aa146c343005e3cba04dc94b03fe24b46a68d4b03da079404d872f051a38aa601c1e30c7608a204dc92d028a252c0f2809b051a0abc155819d03ca0a345d58c0318a62592601c23303ca0a344af8043129e091c814896312b628dc343851b0b4a405c4ae428d84ea09a44b28043129d026e4968c0302c624b40a28655013601841c28c03085a252c0f28963051a0aac12a827504d225944a78e9d1782222456986e308fe3a0a146c963125a051432a809b00c20e14601842d03ca08cc0178ebf04aa09d41468965179e167c76f409b813624b2601c1450caa300c030809b84e6026a32ac1ab0ca9194e3348ed12062194a92bc19700c108662338218a3f31a7492b47db84461f6c20651b983ea32860a98c16974f1c9c3694b2594f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35617982f50ace19341d281590fa2036c06a90671926159c32683a51556117c06d82f50ace19341d281590fa2419c2c480d520a6107c1f590648fa31aa4791456781b6163c0ac80f70ae6159c3e882f3142e26a44bd89df128a08e40da80811b122d2e0fd896085e70bd432f864505e52c6e5a58c731852260458d800c98e726b44f1894912ca25fc0fd8081112d30a632c800d211e107c4b48ecb111e1efc7624b4b9436418c32c89949637196482d47d18ace0bd406d858f0b1203540ac8a3b0fa227f44d089f9001a1964660898a9477036c51d864514a7358442d87369477036c8328ea720cd1f462b387d113be0f6c4e747d185ea197c2988b4b22ce474c03091dd03351e6e00689688acf03540ac91f501b6035420dc1e500190bd606d858901aa056455582f50836159a35ec7ff13f9159e0f2800d2082366a20dc86b074a193420d879a875b3dfc4f942f581b616240ac8aab05ea0eb4326841b874a117a17ac0d5083619341d2886b0eb20bd444244e9a4fe266a20dc0db0b1205641d6c1d318e50bd61d28cc881ef294c44689aa81ab035420d909102b21aa406d8aab0b22163c2c48573074e124421285df01ee13a417a8635194613441b7903d20be41946a583ac85eb0e9c248842501b640f41e991a1079e13441b782f5207207b482f90650eb20eb6446908f228e159c4d6897f140e08e444b851b075a2c322b3cdeb0ace253c4d185a51f19159e0218967129642ec4ba44e98cde13bc179441b8836159c33584e50a21107e49780431265106e35491e50ae2174c274806081ab106c32286a9155616442ef80d51962074c32f85310c82107c8b387d08837424435e863d074a074c20d84230ace321220dc6a9092e124c20d87d1a3ca018235ed0910d522c6a213c645188905662138159239d109e8f0849101b6478423f8aab01ae1aa42c885731c6a056421389f91432277c765868711122b4c35e860d13791af606d8a1920ce1b8c12a8c291379109e0ac8e3501b6478423f8aab0ae6079491a84270d7a46948a546bd81ae4912213caab01ae095435f8aab23c211fc2c780db1c6a056491a85730d7a223c5a384270fa11af635b8cf10d7a45f451d44278b12164455591e108fe036c71a8159246a15cc213914b03ca1a1c678888915a61b7c70b8d1d07ba487a70bc1f31ca2385c79e442783ca11fc213868719e2222456986df0b3e4a22213c0db084d4a261f083dd1e2a271a91ac1e501ae036c91a89e2a5073e4c7e28d20a46b1aa42b98231045e095411991a482b32aac06b86a902b138d62c78aab0b2248d20acc3a5045e38d40ac52458466429291ac0d7214a3dbc4df51e19556035c35490a502120e9c21251c784d22f52836c9bb20da27748e389cd1b460f6c4fb51859402196c6088ee322db023c2a950e1811e3b8a869c65b09b630d48c2449f89a6136424f839088bf021c22f83bea0db191c8368e49137541b68e3906d140245b48f092350cee19d492290d3156a26ea869ca011322196c50a90e10c8e27dc1d18c571c8a434a922ceeb137548d63238fef13753cce509868b1e66036c4f551e1a38e41b427fc3a317b613fc51451d18d5631127afc4331ebd471e4dd91b784163462891ca15220341ac8704c6f8cbe1914637508584162c2a836cb0b041626ea28acfd90a2941ae50a86591322195c50081e51422361c5854f97879620b2797c13123a539a61d18f2e9c8b074c32383a520da19fa70ac9f31cd227f264eccdf0bc211fc1658f9a8a273efc2894b4b874e027470a490b95a6242a372d1d10a2d1946104809f10ea2d2a254ca8d03a5067e0cf81d30cbe190c64e419f8ca23914254819e86a70d4c11346518d3e1174328404b8096036c7ff903f0dca472c7cb4651874a190c1dd865101ae0b1c51e8f6d22453e5e4dc868f1381387e70f91ce8097012c73b4f29a3c2449a73bcd2d1e522832025ce770c8a3e5402589b91f2a39dc322804b0d2a26ca35fc233044d012e384804b04de1afa76fcb191ed5206e13f86ff2066206c118824901b939de8e38a0f0d2a27c265dc643197537864a5892312ed32ee38f846c915725ac0d988aa8cf718e41e3907b074626bc4d883db01bd09ae06f83c7074618e41058b2d04d614c44ec83db139109ae1e386390bda2a1427b903504162cb428c83a720f6037c25983a30c7e21d45a5809d1a7209ac030867b20d637844e18cbb13a9378627b90d31bc2120c91c89c51d6e27a26f0c4f7206a3af41ed889d2202261269cc4b3001a13dc6cd828987b6266a06fca85078e0e8c1d3863f072e18e414484f701be392483d820b0bda1cb43958b2d1e7240d44b98875001a40ec5a589a1013a09ac030867b89ca49d206fc0df136a19ec4dd4a85878e21d476f40df878e037c43a8edf1305037e06f81cb0c720a241d38397136a1c7c532846d1f2a37ac455c951124626e206fc289136a17ac27b83c70c7e18e433088ab0cfa07b406f849b224e31dc69c8bf919b60da45424d39893629ec2e18f4b150b02d41e840df8cb617ac1d383971e7225ac0d989c10b4a010c4a8899902a6248c60b89b904aa3e4c68f8de101f6037c69c84d2915725ac1d387131e720e5c32d85eb036627042d2804312a226640a981ef1246305c4dc82551f2622ac68f4289a10a2a1431c8e770e3a0a2273bce77078e) (q (ReplayFast.packedGroup 6 0x2b4c2fa86df12d6067424182071c7a09421dac2f50222198c0458589076a012420f84fd096a361c5c144fd8c8a13f494344b58c8a03542c785890ae6195c02185851a66081c25a851f12a112d6024801f096916161cb839923a2267a25ac5a50a7e012479c8d33040e24d44d9808108723c6466a888f06de204c76c8304883f04441da8a3113610ed617a811101aa022c55585910b1215cc8d883b513ba27646cd89d51386169475989b113ae081c39681431ede42e21dac589236221d417a81110b1e03540458f390c8a2aac2b983b5083e12d421c8f19111e22444448c0910ca2b4c33a86570086242c2c2894f0d562a14622490ba0da250a2c2c5a50b0919d649f814118a116160e58e870bea068427084fd9b4226da270c657086e010c5a286df023a09943f380470032435225acda11365107e2c4858f1556022c0888875076a19141f18da1135d0ed61da80a511310ed61da83b9926e0f6c49e43b58c8a359c39b813f18a10bd6088808b0c8a0a5417a89e313a628ac6d089c085eb0a543228aab05ea138c542887285eb198c322867f040e2702170cddb07690a5651889c08223044441f85730b12163c045903505c20444150853f0c8a00343308d19233219e414a890a854314fc20f421b92ae46cc4f3411184360b84045858f01aa2aac2c885890ae6044427e90351e720a8417a8a0712fe27c44b2899713c610e40d981ef0d6a12d452a42f59e720a8427e81430e5a40d41dc804305ea27644e489a31ede42e410583e3127d0ee64b88e6f246225ba17acf39054213f417a85a520da257c4c889dd13d619841e39059036646f478c42f58e5a40d479c8b45085a1392150d0350541044610d808b206a163c06a8f390b120444150ca1b12fa28144ca8963228a0ee2088c08b0b1e16248d8821b206a035479c8573001a0bd415081110dc6227444d889f18222c2443284e112e627cc4c5895903663652270cce513d6279c60289c48223191406a83a30cc2315c08842a1999613845a286b51cde223c4448c1115a61b8c8f981b303de29548df421b85c2022c81a85910b1209542c282a10436170c5a142f585ea286a10dc21b05c2107e3228b068437086c150858504aa0b8404580d5155616442c785890ae6170c12a903516d619d45a18143226a06bc02983911d56136423f842d206a3ce420f8c7321922cfc6584675a06a2dac79c8233249a040433a82af03da2c6c6658cf7083d2c6e7aa84d906ba134a33ad1b11e7206740d780530722136481a905319f2451c593841e8437162415091b110ea161412a82e1011640d455585910b1e15cc836813f04162c6c33a8b6b04a20aac0ce8233020a086c8298cf9164e418a5b5c72d1687003467c8d39134119d61058f6f217219d411385df16852c6e170885d84162d22150c2e1236e161412a82e1011640d4330853f0c8a163c2c48573170619e4150872d001a2172485c2a110bb347c58d89a08b0b161441fc53f0df70e8c7d4458585c2022c81a858f01aa3ce455580e30b2216242b991b109fa1bec829910f107e2244444886515a643248f9811d0dba159c12d85851b9622c446a8e3713411bee2c882e104aa170e7b78d1e89fb1cb423484e582860be217acf39142a25fc4b289d31a6a21744fe42e18b1e022c2b9858901aa0bd417084e5228609546368d1e89cb40d479c89c11ca226dc4b5895113060ee60d981ef19410b868d889bb05c2270481a89bf1e7239444d9922d16890b8681a8f39077226fc4e089b7136616944d88951130626bc9168f1902a6335444782e1210d0ee64df896b206a3ce44e089b70b4a26cc4d888d7116625444c18a89245a3c6428f82610366054c0f78c671b26335444784dd07e6204c6088741076201a477142f58b1226ec2c4858f01162aac2b980d509ca0bd427e86ab04aa0ee491944fd8ae6163c06a90351e72324c4e042f5a06a0bd48a344e5858a191464f925516d208345b5873685eb27044df90f3228640d479c908f0d6e0bd47cf88890b4a242a045c64501aa163c32e86fb1876332c04584e51bd613f433f867903da1c544b589bf10de43cc5fb44fd8df630ec12785c289cb139427e4a8993660e644d84899a3763d0a2e1c53f113113f637d84fd1556162427885c30bae0b546908caf05f5170e7f58061205638d227ec6a30c8a197432083970b12022c33f86790e2a083483681ed0b1e035437d8c3b199616442b991b11fd6037c4d984fd1e56170c69044fd936e26fc4b58951130626bc02a865b19ca1a2c0d98eb307a222246c984fd011e2a225bec65d15d30154239d18b00c1093e351865d0e2a30740708a7b16f9038635190a6811719147538c3b0df60354555858f1e7a2a14024808b04fe2ba2045c08b08e6093c7f180e098771a8c3228c3a9e7b1a8c32e91689d4f1c547614e3581a63e4a5bbc08701751bee32e871319921bec453c6a318ca0a1c5bb46fb9c2e33243518c470e26197406a8aab0b2216240a688a71d561bec18d85709c2f1a8c32e871319920a0c1408b7699931c4c351865d224e1bfc2ec8f72996321bc35a4c93936e1694370889b161226fc4d98f19136130a632283a31bb2138c43944e192b213844aa456792b2120c4ab445f927a120c49d441fa06a286c4d58a0512c6251c8578995037245148dc42f59ca22d12179d17d13f9) (ReplayFast.packedGroup 6 0x341621f8d0494c30e145304b238cb606cc591887a9e531c4432f86a71e520d748ef4d398e2e1a9c2ff8f730df9287e3358d388c1304f439786090716287a250c4a12011143e38c850f1ef1405e09d80c09c1f18ec7074a618e322982675c61519d617a25bfc71916fd382e3978fbf1c163de2804c2791f753f8e3978499093a3de67df806103561852659c2db0cd632ca6ddcf730e05143e38c85c70cca184c1ad850e9aab1c642e3826f0ed134e616d83ce99fb04f48254aa39d0642ac7b945b9954616e46dd4aa18e462a82657c69d161d2f865f081e2978f08fc0e044e99a72043c4d484e907c2266a5c6c1f30366046a5b5c5b915911e460d981f3048233f458645d783ca2e32274c4e90bae14cc4d145d792d2253c3c884e90a32043c4d481fd0ce621dc5208ad310fe299c4328879161213dc02681e5130237ac0a98a2b1dc6046429e8caf0c9a21bc4ce8b6b1fc626b22e2cf790df913a66aa8999202e13a40e585d70dd6268c7f189ad021e26a43268649133a25a46f589ab20122c248188d1d10fe21dc4328a6715a6290408d8b6b0e5e17125b5c10f13522edc0e589a3116223f446a89a716d616947668b79193629745268bc707e630142fd81530e85171680b84e90dd6268c7f189ad021e26a432690311a3a21dc569899d0b8a1d2c81bc3e51265171623f8499093a337c03085c5134940c60878feb13514026274810f135221e4804501793021e464cc87911266043c4d4864d07ca2672804c6731fd7148c4a74fe38c7218dc31a8d550936388c1e98d0f0e3626625d7c10f23ea26a25bdcdef00aa1c02375c2d90c72362a274c1cb021e2ebc4d442898e361bac5bd410f821e14c44cc8645160e268414484e92509216e00f9180851313a44ce810f0c8a2664876885b051226827d3c72b03b53e562e38c8489d313a44cc4dc58c8e3712274cfa7021e197c2988b051f2a007c93484e8960b191c58244e99f2a13a27d3c10f16d314c45b44f95821e42144cc4f898672305a7bfcfbf0a213d5638481da9e87167c7784ebd8e5a076a087c9991d7a14fc3228b07021d38de1658506821f38dc4ce810f22be24ca087cebd0a7e2664876810f13413af64cc8ebd134e1cac79ec53b1db319146c14ebd9346266c28e8e37133a191475e89a10e5a39244b48ec3129e24cc4c08deb234d3af671b83db133938de71b89990f0a081c4d09255021e13a2453c663114e3322755c4eb231138f63228f889c6f20fc71b89991c7a13a271bce37133238f439687931d3b3c4405185529c7b043c4d08661156938de29d899916d31cac6ec4793993e2da209bc6611ab1043e322923d021e267410583db1a32266a087c9a70c8a082c05289a3116223f47759255135a253c8f3899b10ea195c2d2837920f626ac71089691c6e267c24184331d661b7c4188c5d0afe160444e813501da29346088c510f2626046f5813703de043a71bc6611c8938d60a28205055d2dee7b9866516f6402a2ebce210bae34ce6998f949c4326ac07b80db10dd175e4cc858f0d0a1c9c2eb89ad1a92115c3698b93062e440a2ebcc490c6a1c9c2a290310bad31963348c649bcf163c5f14ddb88ba192c80487390d9936567df8e6a9b0f127404e924e96731a6c3348b389b0b17d42fc852706f535566aa8645135135568208d398c9a2672699c0db207d33de0db922498cb1c344538c6519633dcc3804caf8c9226aa2ebd17f0bae0782650c66b1c41324e15f83b098e704f426a4c6d83721d143a0870504ae48ea54bc5191422258428f852b1406273c31d8a9698b7021c698444f8c76113a626c63f1f5130a62ba85a31d65305e1c8835b093231e2538c7090d363552446c88d14e1206e06d881a980f1b6475e4c058cae49725b5d01f21912d1632c8c1696871a3c80b45a78cb6169a593c12b2415249e32c89268b771a4c2dd4b1b8a4649ca52ac4db248128ae32d8a548957119c25547078cb6316a373c3a31b0919d691689b28ca72f347cc45858cce0f441ea84ad0e0d13f651392130ce502f62c780bd137d138e6138bdc85f311a465180ff05f102f62c78aab0b22162405e864d0746138c2348ca30eb21b9c08284e50e36429482a44e3817a163c0458aab13f60e8c3268a1710e60b1460340bd8b1e022c50b90370b1e27842c4808b142e284c502851b03ca03545558591017a1c6c79c8a1b228a161452e83e5113a251c5a384e309fa34722c2c58f13c216141f289468b0b163c50d825503ca16242c884e30b8642ba27ed2211329138e337809f1f4e418a05ec14313c2284c502851b03ca138c79c8a1b09fa09541f28947017a18ec3558dd1215d02f650284e3228a286c0a18a130ae602f426984d908fe0dbc6268de6817b095407e8107017a08b485744fda28a286c4f08a130a3615cc52e83e5113a227c4a38b4710ca34742f985f503da0dbc0ce8e9d1a25138e35185bd14f637ba25ac6a30e363194329441f810e11a416283bc876b10cc4df411192e2010c4cf408b95560944045846909e23a7a045c1110b12163c555808b04a21cdc6144111955604443318251040e19141d1887309c619fa128c1110b1e022c2c8858904a241544df820704d23dbc601425185ea04442c780d501163ce42c885890ae60ed44bc897112ea39bc4a5896f08723c6432b8b450a3e2244444825510ca))) (q (q (ReplayFast.packedGroup 6 0x223c6048a0f140e41144cb8661052a190c560907b1b4237447d14db3a3d20a566d98a0f16a2223c604823b052a191c4e0872d160e076c28c89651c22281a150c2a113810a566d986611dde274c14a919913810a566d88b83052a1cb41064eef93c60b7c32280b51d770f8c4a44db3941e285450d857516a22244432823b1d76274c6d9852b12c93aee4b28a0f16a2223c6048661138228545189199132e411442d8a06993f327c3c98ce323321cda6d9ca1517ba27f25cacf491d752d465ca89e316a2283c50a897f13821e1439689971b62076c0d98a07206a2594822815303de33ce42587cf19e6154a5a8cb9513c636cc6718b509b6736cc3308b95141e285475d8a1b13fa012c5858e45149627c275dc9e31d76191c77740b9904a191c29f82c5169202e47ac4ebb941e3aec50a896513823e8e4a4897f03f61c8450389e31992265c822884b0f9e43743c9916c9d77278c29889c10e4237625caca0f172a3aec7a4c3a91d5a190c777d07b13813aee4fe8a151d76286a6e8c9fd0a7e33361ed89d2972b37446668a1b07522e544e08643160e190c2988a07009636848624e1189b630646d089969ba3283c50a85750d620ea402586b5087227c48e790689a571cb46374ce3803e2092666c0db033e286a525c57519c5240e1048b008c4f082c580423b8b3e189c32f823b0a2121f63218eee8c4f363c7d1879d0c4e3744322865d04763bba313cfa31b1e1e740a380db0476167c358887d0c4e292c77287151e92043c666855f131a240c44787bf1a5624fc43d8dd913b134ae7d18d8f0f3a08ec69546279f46363c3ce823b0c4e34ae525820b0c8a4592313cfa30b4225045258d8f1f461e7406d814710fa08ec2cf804b1dca1c547a48e11199a263c6f581f1233e02046ec862690fb21f469584330b42279a7d1c23b1b1e28544dd814713ee242c38a8dd907be27727a4c7150cba09d444186370dfd3d0e3c680cf08193ad66ec8b010e42083271bc20718dd385e23f913c9b1f3d0c8544c9193d6168c4f4423b847614c4854423b8a6208ec2cf8d8f14e2324402a82771497292c4dd4627a2e6276211dc53104750ed61da89b2847708ec3138a4ba32226da3cecfa3140d189e29f823b0c4e42a43ce8a07028e21f45258eeb07d224fa525c3db13b11e7631385a11f46051c43e879d07b6276a3cecfa3028e21f42d086271dd60fa44a04627939216844e5423ba15208ec50a865d22f626ea1e4c3c90c8108ee4c889bb0a7e14644af8a011412242c6e8815303ea08ec2bd857d0a96167c8548a151dca043c06d89eb140228242d8906d123a23044728ccd244e27748c287d909da400c12b80c9149908ee4e6859f21522854772810f1412280426d890b03ea054c00d865b028e27dc6e880db13d610cc2d885b3123a2394025823b0732277466686270d764614447423b8372292c3f687b104b2223c3ce87670d76059c3d9823b034d37465028a130b4228326c7ca151f463f32694d14514093326321907c98fb26444c7901f1896263262dc6590019311e006810e97bf3f547154ba584ea19a46e84aed9d8e31f20b8c17101092b6e324912a958b1a442d5848b217d2a9e219911494d30b1c60b84d08de31bc404e8fad19091bc60ed866b07a61bc46424a4f8c923a6a239cf7308e5229e00691cf021d07e644e8b4703f11c4e5348a2a89870f7c485435f816a198474f8ca31e4e13646448c16836319d40cdc9b7137244448c140b5816a2d9c25980df18b62e5a05ac35f0cc219fc8368ed70e2612cc06f8d8b05b62ed4453867923d22c1c43a81470362321432084c31a52474c0cd86af016a132c1e580bb011a33a40828226816b19841e980b509a1130e32084c3174a0f4c31484f518f6066c8e248a78cc2124456280b5149d1c4e33091e9160e12cc06f814706121c4c24886ad2342114c0e94713a36226fc79c8c57138226dc4d989b92306260c8d188ab108a0fdc75a435f8cc221d425980df06be1c7c3968677114e023c04f84b301be051c4e081470a3214c44b590351ca2381c4a8898302a607bc0d981d90e261f3423f8a671c6e44f2453caa707a50d7e29886610966037c56d86610cfa12cc06f80b506be11fc7a584d706b644f21afce4912d6051c72486610a62359c047867d06be32ec0f6898303662704389d0350702227460881d9238626da1afc1470613043c81a914c828f12cc32e87130c8a38f48ae867d0a7e051c06f8aed016a0a4a0a3c7130cba38f4322915d0a7e0d7c31f81470527126c64390d71e95051e1af863f028e191432e915d0a7e1c4c33e81db0526126c3818309190d1bf642783fd18c10d7e0a3849b06be1c4c32e86450cfa076c71e86fd224e2fe41498cda86bf1a8c62341478c8a457429f871303b6197471e81471c2e332445386a3011641348138f7321b1051e322915d0a7e1c4c0ed865d1c7a126c7a4814717be40cc1af4147893619148ae853f0e26197471e8d8f177e44f40a3835b248d3d26389904b1e9131ee0cc909a97bf1c0c82690d885031a9c5ef86fd05023dca0f0c69b03c231ec8038060a0971c4c353827f1a112ed65da83909f071b648804663840e198c7c15041a48617a281fc66700aa1b9c55c4bbf8cde12745df4b7d8e22449435390ff16f940e61049188a06315f466f88f30f3217827bccb671d29) (ReplayFast.packedGroup 6 0x14ec11c8b53193207b45a44a3183e248dc42040418082034249cc939175a28c44f94bad92722eb480f8028975b08547c18239042a2c2456587ad0c8e33ec51889e71af227fa518c657005124e611c89388f5b1eb411c81d312732d4c0bf8c988f5b2c2435887ad0cea2f023d6cb0912722d4c8b08d2b16a62c2411c81b50f5a27544d989391b4624ec015895692731ac46658bc08f5b2d4c10a87ad136228c429d818d130e249c4eb90ed127207c45454a318db2366a3d6cb090472372209bc9010f5a2424518892116a62eb409b8a8a975b28c449087ad12122c2448e8b9511f22d4c54581ef11e12e563238239042a1e144888acb19f624346bc8918826f07b4323803b007200dc0138023004a1cac6b58917172a24a432b80290e561e1447c813703e223b25caceeb11da07ec4784b8f96ce328a518cb53151607f447847ad96122f041d48b53088610e4488890d01b61eb449081d30cbe320404088ed0c8a076c71e872d05e70bcc05a47ad91e22c2421c923f096e07943388039006e008c3eb8b530d1a08e40da81fd0042070c2768b1d00fa0eac068881f0f1a1eb403248278e4e37ca158c1ab0e5e051415882af005e3f1a3ffd2770d69013606d80970099167650d8a19142a16742b990572142209c16b8a0712ca1ffc5a38a2703fa25fa3ffc573171e2cfc69a864d058a286c44783a30ede21cc23c83351d5228c22ceca1913fa1ffc5ca8a1b143228544fe864d0b3a27c4672888f168e0f9c4e983a30ede21cc23c8bad14320b5c5038a2719b225fa5d6c64d06861dba2cec64d172a0e945d6859d08b60eea5d6ca1913fa2e4459f8b8e8b3b03542ce4acf959e17f25caca1913fa1ffc50c89fd058a2e4259fc53300992b06169834f06aa101a529c6ab0d9a297c3684a3b8c923daa518cf491359159e2bd903089533ce48e780f688bf12a454681df09c2012c184845f13c227bc5028d190732081c2b3445f83be0c246d8872d199613846b080971b1e346410390351462117c4b88b9512e528c64ee89db13aa261c6c189d688bf363c0258a310dbe117c1ef89e507322d42518c89b16123dec62a84c313ed159e4b18a1312fa283488b899489c312a41848a8d0a7e191404b808b054218ec3559199021e28c41bfcdeb22190c260ef853f0c8a025c17991af1a3208341848daf0116074c1bf82a10d56043c6cd896b1ce2010c32b8f9e86ff14fc322808b052a4152184c1df05e6346410680970096363c54681d312d626fc0e589bb137226cc4d884390aea3154447888918122b4c4808951136e195c28f8d6509c10c0659f8f1885eb0e1c161830485e72a340ef8d61009214fc322808b03a60c2414ac4f50d560a520efc53f0c8a025c254828b05e61a8417a884d03be0124546896b0602256c2b3894d1c5e37444ae4301a0da0b7c4d88ac11371077e68c86450a7e1a844268d8f0516007c1069181136a0c044ee89db12aa276451d8c0903bd0c064a886450a7e0a2c350884d0096363c68c801f230226d41068a5318123dec261928703bf1a8432b84db0a3e14041658d4107a20c0c18081df06fe3db41144a53913a26dc32b86df090627a451dc89d251626ca426c58f1f690bd63908db085e70a2c29f8645012e043c17982f50e422afc006885b203d0bd608782f3003e0a2c04b800d0cae46044db428b8a7e0a2a179c53f012e0bcc145800c85e7012429f8bad203d0a8627a829585863bba04bcccd012e14fc32282950542213493642a1812e14fc3228ccd052a0bd427a82c305423ab44b28a1b05e625fc51d894903f639c408791cf0d563bba51dc2951d5a14fc32284f5058628ec4e08eef0c76466217ac2a1012e333414a8ead13c619144fe82f50b1e294c6fe4ead8a7e327c2c78b8e999b191404b8cad13810b8635480d522aa3e1a04bc2e119820b8404b90851381025e81a82a105c2333482989c113c60e8c3238661012e315c14a4ccd854233344fe42e185c20a8475642e185c219848c489c1040e13ac58042e185c23cf69068f3c85c3191c7ac82e105293d665858beb04193d265e0897e9e7b0e8c33083d51f3604bc0514ebb87163d22150c2a1142a38463948f3c8543427415042e192fe14c417043f187e20eea6dac6ab23a23bbc93a8e10854336d40ed85eb0c8a0a8405a8ebb1d3a45da75dc645074636845df8b6706bd36d615089d313c63aec3228db49e9311944144eef8ad615bc1b2831a9c2347546d94a89936e2a244554db39fbe08a22f4ccdb0bd1358614a8db30752358470891b720da36cc1d480490a7e2eb40e981b09c230b7c8c789ef0cb2473c8314db38a7e36cc70890ed107e26c2708cc9f13ad36ce14a906d047601242598c9f1476261c4f089d513b6360e2ba8f5e9ac30a5416f86450732360c2598483085e35845298db3231e28345028dd1836623ea6c1cd8308722a346d9c661009241b48cc819a9b0714fc4fd90ed137d358611d8049172b25f44b38f211ebd28ee33881d3239e28ea560c19f15821c844d98ac10e422e5402489ae972b2b0439089b5052a2e5454689ae972b120c8d4889d1812460c4db4ac1833e190c0258ac113ca271c1cc80491ac22d4681d89f29583067c32182951582146429f8d99138a120c5e281531ace2612560c6431b050a5614a8661158214c46d98b94958327044b28a1516a2)) (q (ReplayFast.packedGroup 6 0x23d40e3891d006e00e4012803b0046009c02689170a3e017402f806510c617ec11d85a51252093c4804065806e00e4012803b0046009c0268917038e247428f87a100b223e466080370072009401d8023004e013448b81c7123a147c03287a100b2241447683e905d62442032c1c7123a14fc32280370072009401d8023004e013448b851f00ba017c197879f0f42019443188fd0bfa17ec2b9823b0b4a1aac49480db05410cbe02c8e5511f207b489c41c78c8a071c4804059806e00e4012803b0046009c026891700ba01640f7922a838f1cac5b8404d809a071c54e8905065e248432f8531079a247411d852b07fe49ec72a43ff80ba017c3d09106879b0cbc49081c717d624021e2c65f1f290eae2ca8fca865f2a74482852d02e207f447a41c78c8a19243268921124a23d448480250076009c01c8023006e013445f81fd038e247419783e112090cbe1ee891107ca23b4110cd871b29071e02e805f0a5215d40e3417182e219ca0e3cacf186d05fe6818e2c809b013448041158b1216fc1d5817e809b23d40e38115009a24742c485bf02ff3c4c1d9404d91ea04541108925038e017402f832f1242191432f8f870ae614448b3859f0ba217542b2809700c217e44308b09009a33c447e823316c9045627984f1044224940e383ab123a0cbc490865f022a05fc1e2411581b61aa408a856f079a0e942709060879b382462b88f911fa196402143c5921a0f142b5856f0ba639921e2c91d0d461aac04b88fd00862a2c73886590f7e10e447c888f172a2422197c1fd065d0eae2df856b199e15b431d83331e56389a197c52902e230da110c1c70c9249b448087210e4a1c3c490891d125214a447a81fd02e234720e3c66b038e14cc298890512420f9c1108911079e12747e08516838f14cc48285310a32143447a8921038e19341f08908838f24840fe81c70c8208861f083a31211071e49086a31252160c0b8c87f0e9e395209bc187034904561e689ad012e28644b28137142a14a408a413781aa04dc2df8cce826f25941e689ad012e28645038523022b25fc068c02103fa021643c867280db2d3c01a402196a606d411c81c7001e326402081370fae2c2434684b70d720cbc078806d010a1d1c757878d0ef600840f281ff103e153c10e8221022a01ac0b880d0804304dc0208b090d1a08e435c84b7065e2d4c0da81c7001e03c40428eaf00da048402687d7143200848168993103e096c1d54021809a08e45a98c9900422d2c4a24021814a072c090804d14322c2434682390d7212dc1978b53036a071c00780f1026e021452687d300823abc0368065193207b44de8203004240f42978b5d17bd008658484b7009a1f5c34681b5103e00841d5c54f09d902165a9823919321eb4042425d8e5e38d2042cb53036a08e43eb8b091552095464c81ed0242013450c825b132639d40268b5304722d2c64c406d96a606d411c81c716121a3435c80f1096e326402681370fae0eac036825d02ee2aa4110811507fe03443c587790109097603683ab01e20cbc00787470ef6021612e808482e3372404240658082048410a91228083013409b87d716a62c243468239036a12dc35c8cfb16f20cbc02083a900ca10fc64c81c7001e1d1c3b1877b0f5e05c412ec1ff1695019649c82150d622c2402681210bd6010483281e520ce40f44f6902f074e19343e84041961208e4026812116a606d41e28939143227b44ef8dbd13f2010481680f51d1101065848137009a24e4461812113be1f2c3d387870d1a2edc50c83c504721ae425b87d716a606d40e383ab00fa010440f8065043d0106584868d176e08e435c84b70fae06d41d5807d103e034408a804080cb097412f806520e501062768b1d008201921e2cb090d1a08e402686b9096e0cbc5bc8cfb026e1f5c5a981b507ea372421f83c5116e1d1c3b1877b0f5e32640e381ff02e104865a981210802353454544018efa01346a3812182422eb406d804d109e1f5c584868d047206d449c89ed14222bbc31a86370512280c32e8a0b0802439c2de465d8e36307432e4aef809a048449c8bad16121a3411c8a110e36036c24d8675141615d435d842d078a0e8c643920f07760bbc1ad8aee8ceb126c38d92010ce91716351871b0cca17442e2465d8d461c6c32e46758d461c6c333865d94f6402a090cb5317862c24090868d04721ae42168bad009a2d4c545871703da35744c981f1128a05141be8c531ee504860908b090d1a08e435c84b7065e15cc06d804d026e06d44de88b311ae26cc0f2881f0cea19745f989b88cbb1a342be865c8ceb17042e389b91b9a26da090cb090d1a08e435c842d175a1c5c06d87d70d6206d433a89b307fe087c24d8b1704aa483c2698bf1070a04848084cd982862bea517c8e7118628ba666c38500c1320e38b87031bde29841c2829716ce13522e2c5c50dfd32062508e0a97871eb4545465d8fae23fc2a7865c975b036c584868d04721ae40268d4312731df43d6c1fd01351976662822081c338e479780e0809b19145a9865d009a458433f404d92721eb4584868d04721ac42988097009a1ae40a383b5136924e65a986450f5a025c8b08bc28cbb1eb432e80968f5b2d4c5458939175a1eb4396864719052eb65d68b53151607b45859179136d2eb649c8b530e5214ec8b549399272) (ReplayFast.packedGroup 6 0x14470871b09363c447d68f770e050bb617688e489c300fc1d1800511c2126450f44a1807e0e8c46b800511c2128424d8a1f082b2f9403042ed91b2235c00288e10a5e0bb428782d685db2364176803f0c9a0014470852f00a2377416b88d7000a2dfc47042ed800a238429788d911ae382c25082d791d6233c468800711ce005c009852d03fa0594563858283ef1c941748b9316321b4a0f9c1f311be0014470803f03ee0b5c17641f783e6237c01f800511c207dc46e83a50df20bb600388e707ce23620fbc59511ca163c47188d703ee1c3c47585a3000e239c0f988df0ae607942418bef113e219400c88d90a4e2f720fbc00711ce07cc46f88d70b362e4c01f8b190c9628ec36888d50d3623ac85e88d083e7235c01f800511c220f439384670c7e1be40f986d30b2a166c2728a3c83e700fc46b883d0c7e192c1258d3083bb001c1f688e6807f0014470866b11b6001c47383e11536236201ec2d90cca2a4200cc005153a238200ac00707ce239a003c007000a238429886450cbe19e400a88d70e5a082c42d88df0032233200ac72b11ad001e0028b0b11c100160028007002a195c32d88eb11a6051c3228d6711be23346d8801987d2236200ac007000a00546d888d90a4a233a00ac0070cc2001427b8017003200f426d88e301160054283859f03ba23ac2d288e50a7600fa0eec6a30dfe31dc8138054807f36c43228dd909ea41842b6403d97f60056468884b0f9e005446d803d11a649bc0f788ce807b001c0028db111b219146b383e3119900563e78007000a1d4c0f6926f040e235a003c8e7000a001c475801511ae00f447184db007e233c0f280170026148c3d28bfa807f00fc4674121895a105201ec6670d46170401e401583ca001c47588e50a36005446784fd007f07f446840158cce001400b8015003221fc43b8a671482312c282850711c618bc2cf86a3164a1bfc469825503b900f653d8def0dfd001e00388d3007a239401f8536807b00f446f83dd07ce236c46c80f5874649f201ec00711a600f427680f50f9a00fc00a801703ca3b8c46840f583ca001400b801300321d3c53388370a0e238c2cf85890c32067446781f702cd00f6003836f071a236429080f5007a0f845b388da81eb234c43f8673007f07cc468403d8a42004c00c880105da0f8415e88db074647ea01bc49917b5001e003866f03ca005c01e803711be0f7446d83a30c9a392c23f88d10c8200a47d488d50a321aac5e288e2806f001c01e809f0cde3cec01b80611972235a01bc00701ea2374348803d006e027c00b801909da00fc339847f10fe2f6c3f28a670a2e20dc86788e522e2238a01fc005002e2f1485f88e30b3e1694472838d0a7a243a01ec4f711b20f9c1f088df11b6392c56c8c3e806f027c79d80371baa353201bcfd511ad001e46683e511b60e8c1f688d90c9a0b147f4400591a21434473803711d6001428d88e50e32235a002c8d709c2008c01b88eb01b6237438788e90d161c6c46f84330e32239428688e703ca00fc003803d000a229443c887f161220740908a6719ca2a9c5258d0717f615fc46487470c5a3d0a270c50d09c2239a01bc50d11ce144431c856514ce21fc278867303da07fc0f988d7119a234c7158bdb006e28a22b2c50d11ce145c47285110c9a236c46b872f07ba237a270c4e10ce513c628684f08a23143447384e10a21145e0f280170032146c885451191ae143447381e5002e00642b288e50e5e1c9446f88e90d0e145c43c887f10ee00845338ad31482235441b926f11c619bc2888c568acb1434473853783ca005c00c851b0b4a3c0c51345178a1a239c27686728a230e9c8c3848311b9143628688eb0e2a235a286c8cf0cc213dc00b80190db2195c28688e90d0e235c395872d22c6239446f810f0b4a147c2838a67113e1b7c23f848311ba074c3568c9f10d64682286c72111ad13ce011868b0866339435c8407081205f419480e71d5d13c647384ed8a46233a270c1fd119d12de29b8665174111ce57880b2880325e46f0897487ff2d444b943cd9a66284450189611416420c4d443678b5e41d415a831486bf21bc34c89ee85d7013c0288db30251086634e858b0e4a33bc54f8b93066a30aa0e3c8070625008e01188f082e3171c72c405f8a36168442b405d8b2a2e4c10c405988ca08d2026c71b052500ee35387171a7217fc2e6847280730a34367403786ce3f52013c57523d9009634e8c64804723d402c892103fa00dc01c80250076008c013804d122e148c0b840599202016402e892880b30164484805f120a051c1ed891080bb01744928721199223e447a804d00b2074c4868691006e00e4012803b0046009c48b890907320174492871d123a190c0d9892314ca246202cc0370072009401d8023004e013448b805d124a1c7448e851f0c86071c48881471252195c2d282eb1b422fa447c88bf11ea054c02c8a7920290bae02e8925038e244438f804d0e3a119c02f86430cc202d41af91530142154a0e3c1c700ba249432182ea865f0e8c7258c51024a47ba175d07b1201071e02f890507d223b202fc05d124a017c49480a98e1236c202fc05f122200dc01c80250076008c013804d122e0174492871d123a147c36c86570b4a3a1c42f8ad308be02a4756890d00960196241912080bf0174145892480bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c4f288db20f61b148dd48db8c863b0a46cce8b1b49235e3588f3910de1a2c13f898904aa18ac330866513da279c238d09312ad0f3634d870f079a3a2c33288f716f50f36387869b0da21b3c46b88d904de09d44c980db13da28f423889df07320f3246cc97b0e1e036c4f68a0b0d2a1a6c5088a3d08e2040c4ef82ad07322364334913091b3280c4c981b32119235e3878a9e91ab2e4c78748d396323fea08ac52f0229055e019815691a32e4c5d348cfa00a2d0a0fbc59503ed233629e8c4c919305b40b58770914b18fc8f8486b8e423562431c8411bf22ac2401c4eb1bb10d4e030827b1d8e0d4a3fac86310be30245698c9c8f7346542a9479790061282389c71320891b9e258918c8d8b0e8c330918909ce3ad205cc71d0516209405c801e884f0e8c21344e386160c3c3a444bb89c64a2a1dec4ad0dcd01de36280770b250d9e1638b92839b07344a8434596320ef2160c46f0b320b041a2434f93f211fc2418b9917da27b218acfb1011106f60de89c6839b26bc29589ba837b14944f941a58e92088a0abc2c701120f0a00bc2c11b2d000e28d80f309b6169432b801702ae2fbc0018851109e30244308cc682af146c44e889f1812219466340f389b61a3c2d28657152a1b7c44e889b1812213c280834f18c1005e347851b0b4a195c0d281bd17de000c429884f1122218435a85f30972005a001c51b030a0c5408e85370f2e144440385650d1e169463091b50006223c4488c09168e21945ec8d1d0bea07340ad8156800733c435a80f302ea0c9c1fc84e100060c420dec51b1136227c584884f10ca1ad463085f3064e12ec1bd41a58a36061434785a50cae202440681bd0f721b7c85f8bc519ce226c0ad8b09109e0694678817523690c5628d818509b61a3c2d286570dc2409483a8a99062a227444d889f064e0d3c6048b09109e21945ec8cf1236a17d42f984bb02ea056c1728a38837b136c32b87f50a2e047483a836705a5061626d868f0b4a195c0c2889f1b52061c0c581bd21c906162d2886514ce17d40c28bd890b7169432b887f10ee219456981870be920c685182db1e951f4611d87d0900308fc72d47ef81e6029a3e8caeb14151a3632683a50d5a3092310c215135218844d486490d5a1a3471f91aa8d1b1ab488f4621848e26f230fc71904ea1c0a21ac2b122821ec21f8c6b5120e0c362be857b094103b6162847f13f2285c31f86371f5221cc1e087e5167e27b42418a190d4e25ec04489a907e2027c15a4073861a12cc5cc89ed0d0a207442780730ac6273c18780ec861b1a6c50c84b31732188426f8bef1136207403980ed139d01ce2598b990d3628640398e7281db27b42f589f9152e1a141bc830d142e1a8434d8a19086a03b479b8577061648bc43044358af205ec430885f109e2b4c2ad862115e50c362ba8d4319a906f6889886081db230c34286a10d3626a450c874906ba0c340de84350156188c31883a117de20c42fc889b01da1a3476941bd894219e42d4861f037a226c3eb822286bb103c2058741086a13b2039c6570bd62a5c66f889d1812312c5e282df05961b6431d868500e60b145498c79025e2584258815306ba264c17e8c3f003d01ce66f889b103a27b446189df14ae02b41cc840711f60c3c0398ac10017002c3fd42b59a96258484b899283932c0c0e442a181160a820e3c81d1612332c62a86b50d72102420385810afe039c15a834f005a071a3e6cc9f08bd1f2e0f789508f4b18ec31a8f7c86ff0dfc087479982a6006c0fa8ece8f1716a4250477d8a2e1282011c023145d1dee0118eae8ef3008c7dc45678046159a002c005004636723bbc005004631b23b8c023000a3da23b3c00500462cf23b1c005004640623b0c0231c991d7e00287ee8e87008c3a142438046090a3aec005229d1d6e01180050ee1095e011800504ad1d260028023198916d600280230b691d1e00280230eed1d16011800516251d060028df48e7b008c5d143f3800a0fca382c0230f311bfe0028e668df30014709468d800a008c77b4679804600146b740a78046029a02dc00500b5197e0028d3e8bfb00140118d528017001400545f9800a1d022eac0050e8916a6002873c8acb00140118a2c8a6f001401187048a2f008c00287668a23001401187488a1f00140118760808f001401180468a1b008c3a344f180461d8a016c023005913b6011875e89c3008c52644a180461d6a20ac023123d0d8e00280230b510d7e01180050eb90d5e002802317790bb60118a6285af1aac75483351ddd0ac686689a883e715c41b19204802705140098e8083bb0d7c71040718a52148c500403f8e3243fc20a4019804600143eb81e5037228cc420825b1562175c08d83571aa6011c038806f0f5e207c3b9822302ea3a3a00bc32b06f5005638d849b09a5004e1c68e830562001e24c849d00c1001600c88d1119e077447288d9000e239c0fe80050b060f9c47584a111bd001616b88cd000e239c0fe88d90a5a0774472801503e623a446b803f03ca00144708017002621e443f887700421d3c52088d502ce49bc0ce82e915f609a41028f6f027e0a9a16bc00711ce0fb446c41dd91b2234446781dd119a001c47381f311d2235c29381e5000a23840fe80d1186e235443b8a4124de19b46f4401591b20bb416b88d9002a237c27085eb11ae) (ReplayFast.packedGroup 6 0x27344a991b10b4a071c53e49018c8a1f341ff83a90a760f6c8dd8fef135d22361ff8097090619143e686b1075212a444690350dbe0ea41ed91bb135e272472485a50e562732446c3ff012e120c35883a909521984298888d1af5033e03580e5019d22361ff80970f9a19641ed89848f131e242b242958c8a0a523e6c3ff151a24042a085eb012e0ea40e9802b09061ac422186450f9a223448691a9052b022c14a490d89060e6444d8b09103a260c4db88b312d6374427949058f9a0832480c3a908bd23f63228cad08bd0ffe1d483ff11fa240422f42a181b614fc32286a3054124061ff871f136923f61ff8645195a26d242ec6450cc21cac71443ff8e2626d410583a916162d2447e81d30a76025c01583ff13ed1f163228cbc87ff26d438986d9073217ac3e286610c8a217429889f30cae003406f810f1bd2315c1ff48fd8c8a17b238fc7151b611c4e1d488988cfb081c58543d5939627fc3cc895c85170a6c65d828a82ff1a8470f824702fd0a2e14d828b12021c7c32186610cfa07b40878da11bd647a428c88fd028e2e740158c49012e1a4c38e8531206a24143898c1507aa24c41f1898487ab0f1c11d8147012e1a4c12d83d5059624345048a0112be434c4e6490d9c0a24341f189c887ab051c04b8661227a0f5423f808f18d61ba2486c90d07c6272a486c147012e136c56e8e8d0596385a389c39913b6261c85b8e2f23d61c4c4ee490591fa3cf23bac147012e19643ba49018e3a043c480896b028e010c04b4901828e025c33086571c0e47a247ec6430e3a02d2145c28b05351eae2ea87aa901b12645fa414f8b5a053c5a245398c8e19849348c59183e14e48ed47a386f600b44064683a4d6481214dc29b0d0619145f589be8d070a6c29d86450f461a0c4df47a3920227444b18a050a4a0a6c29d8947137e063439589951bb225f40a987a313c123e659681db04161cda14dc90113a20a6c4f089050c8a240405a894713a20a6c1f189e0853724043228661137e0a6c5828785016a1cb42988e9c8537284c48089d1137e258c29588750c8a27ec26688fd121a243c75588f914363924105829b221d243e47c86610d561ab491c8afd2035243647e89010cc226fc5808627040e3cf247ec90113a219844df85310c4e23f44fd490989d640e2480c8f9137e1f36322853f160e19847a687cc91f323e476c853f12122402285c5dd1bb201542858f9a921326fc77589e113a2051c482c3db13f524060a389fb13a223f61f4894691f31c544df48f78c8a198461847a98f52159247ac5750d1621444478c6107f21ad2478c07d01061e2a476c66117fd23ae28b830c91d31a9c71848d3911e3152413cf8b23fa32bc413864b11a50d9e7c58caf06cd239e6ab8d49135901de58c807686cf150c47240779be60e8c03b864b0d3a28d41b383ba80ef192c03b48e5a3fa209c7c5864b0d3a163c27a82c71bb63bba471c64b165123863258e1b161d237e33584bc91af3ce473b828111ae28da46ec25b145505fe3308207170209a40bf8fd08893111c224877c88f316ac2b2426b8c8e0e8c74f887308f103861308dd6805719144708531165a1944470864501c226cc38a872b08be237c4c489c512ae00ac4ea872113de1cb4105897104d624ec76292810f82219446e48e1805619444ea80e113661c844f7872d13ca1cac4f5871508be27144f38eb713d21914330826b18ad237e07089b30e2a1cac328845f138a00ac4ea872d13ca27ac39089ef0c8a081c58589e71d6e27a413591d08def35c46138e3280571bdc07089b30e4227bc087872d0ca2332c4b88bc1111e1efc0da823913aa1c5404b872b0c8a255c088802b0cb2393c59646f781c226cc38a80970e5614c4088865713cd194607089b30e2a025c39586510a62279c32b86f711b6043c021897091b70e8c32287298cc2315a37bc0e113661cb439587210e2a327c4f786510a62279c4ab8519138a025c4f487f511b9194607089b30e5a2794390872b0e2a327c4e286610c4e0fa449d44cd8cc22d5a024c645009221d4197865086131ca4184853f058a0c142668e9e8d8b19140458db487af1c7405c830881c303844d9421b84fe0f5c0978aae81c3191447180e111b625c2070cdb1138a086c0a3866112ae14c44b886c513de038437b8a43021e2eb44308d1511bb27a44f289eb047614ac2ba8bdc8def198476886f71909038633080e091b7086c1278db1138a255c4f385250cb6054c36289ef03de086c0a386d913d2236c65a8bad0f9221146a2901504aa167c11d87030a760154256919291b727a436289e713de36c410d81470cc2236c6ac90f11bb2139c8c448db9b62271410d814713ca19144ea8eb7197a27aa362cdb10d8a086e3228661043627ac5aa821b13d614ec3388dd911bd086e33086710bd623a446f8d5911c225c433086710bd623a446f8d5911ba025c46d895711ca26240f788e7021e352410d48e98f26117a473c9710cc2255c49d81fb11ba279c472898902a6025c46d86450ce2237c1e38553011e315c771921913d123963308671040e1e145c188de91c73b0c4c448e193ca24ec6d883e91389237633888dc91bf237c46e89e691bf27b472f88de843706e412d821a91bf27b43228ec3138a255c29284f71dc123760ed89ec91b7195c32c89e71c6e2622362c643028e)) (q (ReplayFast.packedGroup 6 0x33441f4898a8cff467c03c832480af19c43238057023e261a33bc67f0a621bf44b389830e521cac7758997206a010c08788db0e5219fc33b86fd0cc2260c775872b15c22e144c28ab5131626444cb89950a32263c7228c29005519fe37e86470cc21bcc33f47298dfa19846ac89828dfb1bcc3308b83130a261c08f828b07b6262a379c20b13051bc634c88c312f608e435d888f11121fb43ea839f0742087c06587768d8b192c58c8ca88bff199c87f85ff15d11a964ef839918691a363458821111e4962340c6b11e7234b438b85c111ad194601589ed0b330f944ea4015828a0052100c2011c39150643c80410e8a25c201dc635007512ae2ec8054832306cc0c84321808e1eda160c38d0e46119c26c84ab0c962a840a1803506420b02266c38d21563dcc7bc44a9947a021c1a243ab8a7a0b141c690fc864b193419240758756058c85483ab099a12a439290a90e3a1b6481e800d00ea1a8432486ce899b42a438e8d730db22e4c1238f0908d601d485e8e14875742a439284cd075514262ca86d2899b42a438e8d730e4a1b642cc86d3048e3c2403a90bd1c2a051411a44c3828a119c02c8fa111c1006643b8a4115a6006443c44a98b2a42a21e0c11f1362066c02485410df50c262239260833701243e2808b136e025c32b8029021e26bc43a819b00560c241dac6ab023e13344d84309811626d424189b712a2149408f89b10c8e468c4c1832f07d224d20cdc08b136e025c32b8029021e26bc4a88525023e26c432383a50d5a066c622898285cb0e94476419b811626dc04b86570052043c08f89b10336191c394419b92a226dc0a981ef012e195c33089b92346371c23f884b07a61f3c87040498116066c4e089b505ca047c4d8830900924622172c9830f96066c4e0808b136a0b94184c0db005626ec4db811f13620b144d7851d187626e411d855e85cb047c4d883a3130606cc06d802b0d161ac44da83b50c8e0f0403c919f11ee43ca0cdc9bb0d62047c4d88647136e022c36c86570e6e0e8c6ec8029021e0b9427583bb085a236c0cd42e58ea624246ec408b87aa022c18482e5135d0c260a38661170a1e4c7ce830885cb051c04b89b70cae38441ea808b0d62010c087868d0d8a26e44dd89510a3e19441ff85751ca21fd417285f287ff195c3588a671812227c47a8c0685cb025c17285e0811738444c1895103de26dc0a981b3028e025c32b83d50d0e19843588e5100862d1408782550d1a19441ff808b0d56347c8ea8eee87ff26e472889bb136e22cc17685750cae1a1c89088fb18ce1bf444d42ed89b6195c343847f091a122c47a8c7918121fb41658509073e0e8417643d5823e26c206fc0df0e510ee60308499248d047e322811e85c301841c284991d0506c624c91d8823f0ee408f86611c7a02d41ff81b119a237ea0d8c3b9023e198471e80b50966037c1ff82e1005610e435883a9028e12a404b903506fe1ca41ea848d091606c4447889d1b92323c8458d6d02fa090484c82610a2e130c460830d1411130e64d8c55117d06c608f84b30772037c3308147012e1ac41d484a905c200ac1ff8e3d016a0dfc39483d508fe0f4c89e82cb2362302463e84c303621cb478880a2898746c44a189cd12be1e6450043d5a36240d421c91212002227444d8b09191e315484c83d512810ffe1ff853b0772047c1d48da1016a1f7a1ffc11f07fe3b5c1dc868085c30ea40e985310772047c33082e1160e486c05a820d16910b8608f83a903a614c433083ff24360b821ffc72d157d0b861d481d30a62198435883b905c2446408f83a71dae12448ec8bb52122108c05f84d087730ea408f81470cc238f422f42a18022003c1d8418d930a27244a990831395047e322818d07fe0ea41dc818d0f8a0ffc70186a5023e130c0c680db00560e6468c820d01b600ac345906d054222ac4c146a5823e26dc322818d07fe0ea41dcc7150bda36c48dd411f8752047c1ff8a8d237507364dc8575135e0734759411f951a063408f863f0cc21bc208fc5311de2063444187150bb6177403086a5023e0ffc32286f3031a110c59681ed16b20ee2352c18d0bba176c030887511060ea404e80bb19d21a92441c6f31f0a0632379c6450a6206346cf86f311151f3665380548987063432284c30bda0122261c645031a0ffc261853f110645ba2afc5751d65130e1ff83a92375086e388821b11d10ee68ac810e831b0ee4194818d07fe0ea432283b9065219848a4820922ea380a1dcc64506520ffc2618cc1151a0ee2261c55f11122b4c19483ff012e1ac41d484a903a600ac261848307b61f34943865718d11f3604b86610d6208245968d670e6e37a4087800d0e27195c6cc455f86520ffc04b86b1075212a422186610d721f343898d670e6e37a40878de50abd1f3619486b10cfa494a389c3a908be1c4a1dcc3df07710ca61ff80970d620ea425484430f9a0ca401582e1111a19644c2890120d608ec84c837919aa14ac4a6488d87520ca4453802a85c3074c32282e0865319143e683ff0d620ea41948531120223e48dd432987fe110c04b888d11362c2464786b1075212a42418399103a101c19486b902fa1024073890d00220acc01687f307b60afa486d0351202223444e8c091026226c1ff809709060e641fa87cd0d620ea4254844307620f6c00789851392) (ReplayFast.packedGroup 6 0x135a14cc86f0e5e017c01589ed053234741f689f11276126c2e785cd0cce01846f786290e010a6626d868110de017c2cf802b13da25c425981e510f221fc43b802114ce2b4c4cf90150a020b443fa90bf148e04740c7875a852f1cbc02f859f005627b44b88b730b8216fc67089ef13e23ce44f3813d10de148433990bf10f211fc5848021133e09b430484d5085a065635c81138466347a02fc971005627b4089805f13d606544f7829912ae0a5c4f4858906a2279c291834b10f2008468f899e852f044c02f89eb12ae00ac4f6829706a2279c2918509069515061c6853d0c25142614b835113ce044c02f89eb0532255c0ca89ef0d021cbc4b8802b13da21e443f88770042299c569899f089e27c43818dbb21561324810444f83ca148c6b284db0b72371c4798cdf072304743b343518226017c4f5829912ae06544f7872f12e200ac4f6852f1c16184c1c6838b138a00d429680d1133e0a8e0698226852f017c4f58957005627b414b852d0a46271473589e6852f00ac4f6819513de044c02f89eb0e5e0a6457d8143055a182c2b9868110de0a5c3ff4299832a27bc02f89eb022625c414c838b1ede267c010887905460d2e437802b13da34745f889f08547017c4f58299071a2714015879913d90a6602f89eb0e5e0a640178afb0286136214cc23300be27ac0ca89ef0d0221bc397802b13da184c30c851905462c3414bc42d09b1065602f89eb0e5e044c41e88810b2a293c5d4899f0a5e06545c986c30716186414e87a51eae279c4ab802b13da2c6c0f18988832b1cbc14c405f80be27bc0ca899f00be27bc2f5802b13da25c40f2804321c627c202fc05f022600ac4f68971052e28dc43c8939133d0c9e3588f35005627b443781e511722d8c68d834b09c20c9c4058045030e36121a5c02b13da21bc225832b13aa1fbc2f9839113cd017e358897113d239dc227829710f22c245bc8cfb18aa0904216805e864f04740f284a109c2145c3da83f306963e3409b43118ab6157426f832706a21e5c188444f93d215d401589ed022625c414b8879161224e467d8871196a303202fc9e90aea00ac4f6805f0bd612cc0f288b9052e3244001887910fe21dc4f38b0910ca2b4c62a8bef08fe13440a2828f07521de42f983918a4e1ca44e2428f8ca224ea02fc5eb005627b41b7828f13de21bc02f89f1072200ac4f6828f13de017c4f88297022622e42a08a37133d0e464f48c910aea3e344ab405f805627b414789ef10de0dbc08989710e360a5c43c8939133e1da451b89e713d215d402f429790de0e42147d0e313e217ac0f0c02b13da079414b41958d4220f20c9c66903c1044e01589ed12e2215c12a8971096600ac4f681e50a1227c408989ef1e72064c0ca89eb070a3f546bb8989133e329401087c911362e342eb8004832b00ac4f6850913e2044c4f78f3904aa25c425981e5117217ac0ca4193889e14240898f3913e2064c4f5828f0c21113e01589ed0a1227c408989ef1e7209544b884b303ca22e439789eb032b0654308439180561f2c4f6428f805627b44f7825512e212cc0f288b9032b21dc2a08ad31482267c68d82690b5a26240d9811b0009064e01589ed0a1227c408989ef1e72065412a8971096607945e7861b0ae6146468e887910ee2c245698a4110e2346c13489890366046c0c9800482270654089828f13d616545e7428f822614244f88255051e0e44342883c872300ac4f6839110ee1f2a1c8c02b13da07945698da90dc627a423f81630e4e1b4c26a81430b250a3e3938b93051e11ac26c41138a1227c412a802b13da25c40f2888d1faa26240d98d77133e239c1c8823317260e2c1c389eb138a149c0758d1d10f221dc3eb8ad314821dcc08d8e33166a2f4c072878902250e4639388a7072227ac02e844e914f11ac19e86d2889f275401589ed071a0f844e24391805627b42f58a990722279c227883c911b00ac4f681e5070a0e0c4f589c50a4e19cc43b8ad31b522202284c19504aa09d4137827904ee3dcc4cf806121c6262438d802b13da25c44f789390f9221e45e9808f0a12184453084d7099e050c1a18b1708f5184601589ed0f9627aa284c02b13da0e141c189eb138a149c3394297907a1a840884195852e413c0ca8971005627b41c2838d0c22182c4ab8061138a2ea4136852d13de03444cf429982c6142214bc297032a001a14bc2970532135a412c02b13da14b4412488b991a1d6a441c3871a2521be01589ed12e2215e0fe8956904b148c4e2872913cd1fd610a89f1196a1c5c2ff47ef805627b451388791612146c45c85a5191e215c19587ee85031a84386866918ca0a0440d87010bba3dca3efc02b13da1f3e29489568f9730dc4ab47998a5a255a3c9c7171fed1a06340886e8b7b036c36c8cb5133e09bc2de47778e52278c4a4809707ca28623a9cfbf00c51ca629986fa8dfb19b45f042f980660be2379c12f1a4d1a3616391ac8cef3dd47b9433b887a1a3202bc0570de619dc37e833b1e7a19844828b8486771bcc33b801f028e1ca44c2853f058a3bb4182845106763a7a394c147131619dc1f489308dfb1bcc33b801f0dfa1ac4145871d10491bf6358828b0df91bce4c3811f0cee1bcc498405793062a3402b46fd931619dc49883e91309170e16385c28de70a2c1ef898a80af261433b893100ae))) (q (q (ReplayFast.packedGroup 6 0x26a2147c097143107ce187830b0f1504a67fa856f0ad604a41b28db282633d0405d40fb813e19ac1ec8fe103d5029e16a8060805726cc07d89e700560cc202fc66d1f9100ae2b8802b095e27c2015c02b00be27b44b881e508e2017c2898f350ae2043423f802b13de25c44f289ed03ca22e405389e9026207cc1ee828f13a904c643c887716122b4c1af86de814f15c409880a68ae3017c2b884b101f6279c335911a8ae303ec4f3802b00be27b44f280550bba3c546ef45138a2615c407d89e70aba00ac4f6805f03ca00344cf86a1048e2d6a2b8c0fb13ce144c2ae866b005627b402f89e509620b6c5488dde8abb3a2c02a451381f60cc44f345098d361c3c745866510d911c6014899e8663017c4f2802b13da0f7419889d486a309a468f40fb805627b44b8835101f609541348989036611c207dc0fb13de2f541a844cd8a06141c26e82d2888b199c53d8c1d16f50d461a8802b13da017c22289e486a3267c07d89ef06a2131e58c83b38c921a6c3878ab681f725c402f89e5005627b4358886f01f6267c0ee81b504720f744ea83b307ce10b44e283a30cfd130e0c7876681f7130c4ea80fb076700ac02f89e513da0f9c6af89c481f710b426384c313aa03ec4f586b11e7227c41d1802b00be27944f683e7138a0ecc43c8b0916221ad2263c0fb08e627aa261c02b00be27b41ee89e488e71a9c01f40fb8056017c4f689e501f611121dec26f1a3d03ee01589ed12e221bc02f8a2710fe219443c884f1612146c10a89e51172255c239815101f627a469685a1077a15d439d91b51a0e13c45664473805627b44378a2710fe299c28d81e501d203ec4f4441b84c2308a1dec4470af61ffa1a5c5b5146500fe3338719007e01542e78e84807f1c643338e91007d07ce01589ed10de19ca097c2db0a2503ee07d834b00be279401589ed07ce0fac4e2893b07460ef481f85d9240903ee07d8255069604bc4f3802b13da27c40f989ef1e7221bc54c89eb07460ecc43b8ad30dae346a1d9c86f00be279401589ed1a3a0f9c28c8fa9138907ce0f983a30c962c6483c83ba83e70d444cf40fb83e604bc4f380fb0766267c4b8802b13da26cc8fe90d113de27ac43780418082313a1d9c0fb069604bc4f3802b13da28dc68f8a3f0b8208cc7b189eb0a3625c472d8b21131103ee326834b025e00ac4f68351133e28dc68f8f93046603ec06e8aab1dde431c16383b312e214643028e5b1dbe26247ee825286a3017c015841b13d90d2e01589ed0d56267c351805f083507ce02f802b13da07941a5899f03e61a8c00641f383e60d2e68f8ea11f2507ce0f9812f00be0d2c255836b218e12c21a5c99f0b3e11fc01589ed03ca17044f88af311360d441a589ee86a32c3c4d9412f825e174435183510ae204bc2e886a306c248121a8c411025f04bc198434b804225c2198c05f13ca00ac4f683e718b22712097c05f0cd604bc88d84b0825f00ac4f6805f13ca04bc5408dde864f19341b9405f80be26ca168c66f013e3cec7ef81ea85830e34923403b80763a6a14bc6390c6a0f4a147c82512ad07f65b3875883c318542638616832b3d946d940a782563e4a02fc02b13da017c2cf81fd13d6029c23f819513e23f140f087271e6a21bc3e790be83c307840fe802b13da06544f880a708fe017c2cf8007032e0c9c15782ad03da42fc47382471e7107860fe802b13da06544f8805f014e11fc2cf8971028a24ec0ff8327217e239c5ea8f38832b126c053c86f014e27c44b8802b13da07f44f5819513ce289c43c90e313de00842de4195814e27c40fe89eb005627b44b882891eae32d44f7802110de21e43e54111840a300a053c0a703c227bc79a829700be07f44f5886f0aea27a4088834b051e21e45848194814f0b040f089ef1e6a0a5c053814503fa27ac2ba89e902220b4421684d106623bba147c86f03fa1842053c02b13da25c40fe89eb10de04442bf8581096622e449d835104663dbc14785990752193416380a709ea14647068a6d0ce50a3e437802b13da0a3c586864d058e246a1a8c05f03fa27ac437857513d2044468f834b805627b412a8d771532174c4f3433186623aa2193c7df13d5044601589ed03ca0442168c02b13da07943558110858315cc14b89ef03c307f40f0429783fa27ac01589ed00be167c4b884b30f9e1a1c437802b13da1ffc339887910fe21dc584886515a62de435b8241064d07f602f81fd0c02180c397829709b2336c26b802f1ac63f0c156429799b207f6397805f005627b414b89c512ae07f4291882513ce3efc09e82c10e9611ca160c02b13da255c0fe852313ce14647f141fd85a207f45b3828e83fb0b044f78681005627b44b88297138a255c0fe838d00be167c41d8aa308fe42fc4f842d1805627b44b88297138a255c0fe838d0e5e344c49d82d1069634744f883e5099a27521a5c2c113de25c443c8021133e0b4416089ef0d0200ac4f68971052e27144ab81fd071a1cbc02f859f0fea133c23f90be85a30a5c4e2838d0e5e344c49d8957005627b44128598858300ac4f68297138a0e3439781631a2624ec160859885331cbc68588d0852f00ac4f68799005627b414b89ef07da24ec2618e7a852f0a5c4f4872f00be167c01589ed12e221bc340829913ce171c2978e0b13e204f485f8d1d08fe21e4010899f0c12) (ReplayFast.packedGroup 6 0x4920e6c1cd078a012c087808b001a1c7414d811f1362025c32c8057039a14d43308f7f03be3be20e6c71d05360f044b541c781b600aa0d8c35d0862102a0cdc55b11921562097c9bb022608ec0e641258096311a089c08b136903e64b5819b0536191434d8709084e2be46b440b59bca025a045c28b023e26c4708808b01f200aa045c08b0c8e114c05a8491069103e6045804b021e051c04b83f501f2015c32c90ac81f30e8c323828b0d62051c0258661177e25ac0cd8c450d5e3f04642408b85161ca404540d39876034c4a987c50476051c06d802b12a21c546ec8519098e25744ac895f0abe0a6a069cc3b01a5037e351891481a7034c14d871d098e08ec4dc871d0e1219845af91b102a6196c025810f037233cc80a40d3828e037c069893d1dd626d206fc0d301b600ac3e2890b01be211443090451a5e3bac4dc40df8096043c0108f211f5d034e05281cb1e79030e3d4816e8097049406191cf0c8a044c069812f0362012c38e8b7d195a071a025c12501f21914330804b023e0a6c35087211b62086a025c1b1024a030c8e7802b0226034c025812f00ae276c4ec895513ba41144228b0903de0a6c390919d1b62037a0f7c9dd1496275a0d8c1250186473c01586450226034c09780570cc2051c1458b07012e047c71e851913b627644aa89dd07fe371a092c0c3239e00ac08980d3025e015c33081250362051c1458097023e38f44ed89d9202625544ee8ff923620ffc60c41b1824a030c8e7811301a604bc0d8871d16fa071e14d809706522e1c4ed89d912aa270c89d8525178906c68e7802b0226034c025812f00ae08ec8d8896b136e06cc32d819513ba28244af8399179106564d883991155049668c80f9025e0832081ca4b1842411207cc0c301f2198432281471c7a354417940f9818603e406191cf0c8a044c069804b025e015c38e907b151241b207cc29b01f2047c061864507aa3fbc2f6853b01bf037c04b40f9823e19848cc89b08187030c33083a30c8a1904356802b1f220a6c089812f11ee40d404b80d30096015c01a8d31058e06540d883bb231201e427a842d0a7608ec83680f90366040c2ba895d13ea07bc24181c51606301a081c1db18ce27d445d82ed13e503e67908124818719841d186450c821ab4089812f11ee229407c85530f72028c859808710ea0efc5c781030dce030c105926b044d049686d81db12e503e607c83a30c8a198432086ad1c5a03740958b608227044c32381250ae6071c2988f87058e0e8c0ef82270bbe3b241df41df8cc22a0c8e941c7824a15cc08986471f0e0b1c8fb8f6f1eda345c5cb412582261984298812f00ae034c02581c70d4e025c0ef86a105364734092823b005619640ed89b50c4e17948b3804f0962028c5b041c782260e8c55d4125838e1c74089872910ea14c40ef8647025e198410483a3180241447ac8d8b19661f1c79784b1024a04ac5bb825284132da408941c79aaa071a0efc12f02263714323872919a22c2c05a820c82e71ebc0b941db89063ebc6c6411383b6044c08f8fdb0535076e089811f0536077c39081da83bf044c08f829b0e3a0a2c4da81df1c05044e08989b0838f14d42e38711224a3ca47de41139f4e044c04b8a8d1d7a037e4e1913f01bd044e353826f0e2a3e1206fc9d712aa277429580d30476276c8e7802b009604bc02b8659170e30a436f829b113e219c432915a81a7236c0698645028e12cc708845f01bd034e08984f711b61aac12881c7012e212406941c7849e0822069c0d30536047c46d812f022644ec02b865b12aa22dc8e7802b0d162e1c36f889d1136302413585190a76141c60c89dd0c5a071a135c8db0412044c27b86ab0c8a473c3308fef052a086e1e386408227034c14d811f11b608248e78ccb025e015c4ec821b012e19645c38ef10b3e174c62e8d770225086e2e88ee48413034c1da829a81a7190c46d91cf0d5604bc1048a5f0b26347c85280fd01a6294c8e5870902fe1a0a104c8db239e1aac01582d71dd2219c38480970412120c4da420991b6473c01582d70d563ba438480970d2204bc02b86591d520c1c32186610c8249d42b583970e3a461c44d881d081e03147c990271f8a31ec2f383d105b219ea0d8c34306810656323925082ff28fc6dc412f825e1ab4172817e825f06c409786a7043609fc8cb814702fe198458c8209032a345c5998b271cc108265438d1e836304bc0d886a704fe465c0bf8c6304122bb45cb4195825e1a9c13f817f0c8e20b453a85ef032906c613f817f0e1229c4285835e825f04bc14d86a102fe198463f412f8cc22bf409740f981f203f45cb412f8d6206c4097817f04d6327c198426b8d6206c40bf83650a760b1492a8f9d060a0e241354365825e0cc60cd896a825f06c40bf85310cfa0cc4330817f0a620e8c3238f23025e383c7bf43318d621cdc6ec427d99ca26d2097c53504fa09ec0978060849b1aac79141b183620932129c253044d06c60bf8531074619844818647177e06c41a98b8e849b05fc3c2808b811625aa0bfc64502fe0a6c08f9197136105fe35091cf02fe213429f824c82ff05fc7ed833082ff05fc1eb8a851be10d7e321870914a60cc20bfc72102fd0cc6350871d0cc21c2440d419f8c9228ec198828f090600ac3108661239e31c40cf433187661c244de430b821e)) (q (ReplayFast.packedGroup 6 0x127431441938e1a064a1e2c70b16710f0664b8158876f192423643b5a43e07721c4cefb02410e1e89b81ae854b0a94185437f9cae06ba1b2d0b106150d8633287cc86bf29240ee435d9a76077a1a7c3e703a50d2651081248687288c09040b18162073204dc09b03bd0d06211802a866310ac015432f8e161a6c7188a6e865325bc57f896c860b146c281428382b2044c0ef851f050501260248f1e85ff01246b942f780921bc2179c0490d4903b602480ec856b012415a42ed80920d3a172c049079901ce024807285af012421a42b18092167214dc0490561008e0248022852b012454b428b8092221a059c049016505a6024816885070124751426b80924072129c04922810946024902c849f0124833423b8092410a10dc0492079084e02490948423012482f420f80924192106c0491e49082e0248ffa841301246d34207809222120f8c049042507a6024873283bf01244b041dd809227e20e9c0491185073602489bc837b012439c41af8092282a0cac049041d0636024821082e301244c94159809228420a3c0490e6104d60248734825f012450b41278092273a092c04913bd0486024897a823f01244a241178092150a089c0491405043e203840d022e3a4a07bc97d086625ca06dcb0901b600ac8798acb13422eb44b940d58cce0b545e681ea817b01246048b470ce63a8a05cc38705fd02d613f866903d609fc35380db1ecd02a60548e7701b63ffa054c0a91e7202d40ee8a3f05063e4c0548f39016a28fc0938667009202a479c80b503ba00ac34585d1147e0a0c68f8233140a285c2e08f330a3607ac90340b5815200ac34581dd1e723484342920506c215ac20880bc815302a406d80f701ae056430740a981521a1406a856a8153036c07b868501520c64118822f1aee3f141d38d17084902a606d80f70d0a02a4211856f005e4292054c0db250603da04bcbf102424042045c049118626a42718a0a80af252450d864b0d420a3c02b899712fe06cc82489c1048e022c58c8ca28117192c03c8087147a28d41db8ae509e9015e32586a118bd012e31d863f0c6e2c5c1dd80a31f121bca024c0490096015c14580a9023e051c04b908e809302a402b828b023e0124322877480af022c024804b021e02e4054804b021e036c0898057016a0a6c665811f12de42044aa40b59eaa022a04bc08b0a6a02d40928171012d04960458beb009102d60458ebd0091025e054871d0536047c04580490e5625bc04b8c6f0092012c08782070169034e0d782ae8183157428440a98c8e022c024804b021e334405487150173025c5858207017102a604585311bb1022e04580a903a61984024872b1ab2200c8c440a98116074c024866101523914275820b231102a604580db012e01240e9804b0cc2189c580820706fd022e06980c101160b7c02491bb0416191442e85ed015203040258d9a8183191c069802b01160b7c024804b021e049404b8483025e081c6649047053610cc0c68975140200841bc883307d212fc49f8135013e21d4060418d81a612cc092809700963794087412f81a612cc092809700560124025810f0cc2015c097818d10d60a6c4939150825f012c02b802b01a6049404b848301160b7c024810f0cc225d4493829b10d624fc2a9808f14610496323808b05be01247758ea71e79034e054808b05be0124338812f13ae27cc3238125051e034c7538056824b27cc32b86d90249063604582df1e7904be054818d025e27620c6c147012e02a43308657025e063471e89dc831b051c02585eb211d04be0a3809700921cb4025810f0cc235646ec87851bd614ec88640f9837a2562054c08b023e0a2c14d80490e42190c1d482df1c922262045c04b021e02a407c89c3023e0a2c0458097025e37944e4412f8096043c07c80a91386047c145829b0116025c0248721001a19646e18c6e8117012412780f90152270c08f804b021e04bc0e5829b0d362e747f8871d139a1c8404588d9031904be02480a901f2270c08f829b1992015a089c663009103e6024871f015223f402440b998b6015a054c83f0c8e01240548ea70e2a015c05c8b6f01a6272205cc0490c8e02a44a9824f13961c546ec8ea700ae051c4e380db0056273411d84c70a3225b4045804b021e0a6c11c857519ae040c6e040a9812e02a4330896d01722c04389804b0052043a05cc04b021e25b402480b90e420a6c010889b0f9207b44318dc28173012c087896d0152191c0248ec3016b015c32c802881530e8c024808b0096043c330828b0f0a2ad402b8deb12da24dc12d81f100423972045c04b021e19c434c869301f1012605a80570116012c08780490cb6003432280a9009213dc0e9802b009602d402b81cd021e0f5414d870914ca26ec34c8194809326dc02481cd0cc2044c06d802b0a6221f409740a9815226dc0e680490226036c01580b9025f0a6c0f4812e8173044c0548c43136d02a602480b500ae022c025810f09ee196c069800c809302a4734896b039a02a402480b9053502a608989b1023e02a414d4113816a015c04b865903bd03e601580db051d02d66608209136202d44db81cd1982007c29c81130ffa24d205ac08b0096043c05a820d05be13dc07c8112841b07344d78645011626c4671808b0cc2240c19782f7187d08268b7811283df1d240d841df8116) (ReplayFast.packedGroup 6 0xadc2b141ef89b6306461781708317136c10a868f03a621145338b09109e227c36f88f30e7e12240618bd1100e00b42b881208187062c06141c98226136c0ee85732516227460481df15fe049c2928c1902e206c6691820680e70734326857300e602ae123861880e707340d7868f0db207742b9830b1632188408981f702b21f443138483039202ac039889b03621b7a039c5770af201cc2a881ee815715cc0d781cd1632188408981f70fa205641e182bd0d1e0c2c31381c9052a077c0ee8729024e1b640e980ab0363187c30140ab861e137c1cf848306f215e434786df0dee227444d82bb103a0b340d880ab0196145c2f943c38d1e189c0e4863f23f507be0e9881d03dd07260ee84830c9a28d41198b9302420b1c1d183c300ce44bc03c86df056a0722313c1f702b20c2c32683a5069e28d41198b9302420b1c1e18079225e05c415a81c91c49188618586d91bc9187e1278c3f1c963f647cb461b9456077a30ccb191b55185e0938729022518461d28f228bdf118c2f745bd8b7a0732307c3a71801182e0d9830b016a05c22f9c5790aee12822c3c02d10b2161a2dec5bd0be604840d986099a4605c22f9c5f302e218160d981208bdb146429785ec8c0705a46af82068c030e943268f168bff0c1c21045f38be604bc215811f03ba15cc1ef812515fe081a2f9d1c70b7b16f418545ef88c200d22f6cdc7022517960ee8483073223ea2efc09f2185177639285c68bb7036411545d98e4a1bba2ebc3a903ba05a41ed88cb024d172e251844900c1171e1a786cf0d9a11845c945c1846e12822dfc1fb023d080e0e986ff0df21f4c25083df040621522dec1b5024116e621090b50055169e6d68cb7220a10922cec74109d9166610481de8a5b1dc42b145278e2e36ea25bc68912be14b44e6441f8e1a107a215c1af0aea056220fc6650cee1c021d5c6a723fd0cbe385869b065e0a4402a4329802a25aa13cc4db0b622b2213bc3ab083e48420ddc81d186a06ec0f9810e81ef49d48158d1e809b10e41cc8b09103a3b52025cf4700a90056090801512e6013402580f707ce25b41ee896f0e520d0c7f240f781ee14f400a897302420f7437d896e81ef00544b98b6d0241012e026801512e604840f288ad038e21e4584804b01be1c6401f83d512ee1a6c4b48deb12fa339448387611a2a25d4051c7411b99018e4b9812107ba0f9c194404b90f22c2400a89730242071c025897d01ee339484585730d460e241ee83e712de25b4752842a809b167400ac121002a12d44bb804d12f22e944a58529181e1664339404d802a09d42078e0f0e36005413a8096802b252c090804d00c60ad400a871b0a5a148c4b68975071a12dc7b98fba80c7028c4bc8f0502410136090827704f22cdc0268d3d002a169c4bc83430a4e19942ed806312d9169e13b82790242252c296852312da25d43328752809b09dc7b98b37024201344b682b5129614b400a40a3856a0052026c3831df9005600a89670b4e21fc43b8a67148201342398dea809b252c026825501be25dc24d8bf11f76167c4ba84db183101365158d1512e900564bc8121009a0054339404d893609e459b804d12da3cec1c18efd0145013609082df07da0f84497896f028a0e8c02645a78ce604822cec2751baa0e222ccc5eb009625f443c8b09038e3154216843901ee25bc38d864d1abe3fdc65182f90111012e871804b12e50bbe54f858f172629dc2b740399bd6091c01c404b898e25bc1ee8120802b438c43c8b090bd61c6c0e3897d1a12199c24d86750c6e422c2168439002a25bc58b804b18f21dbc05182ef0de5164e2e6861e8abf0e6458a8dc88a7718ec65f44b1836a210a0d4c5f5065a17ea09bc1370351040e3458102821f18c4087411184d20442077cff701dd129e10d8cf884ff094c29d40038aea000a01dc27f0075108e24c842287eb0fd4357447b87ea12c223ac3f508f510a61fa847481bb0fd406e431f87ea0c7a18dc3f5063500ae214802a884310840154425884a00aa22dc45b0055118e231802a81af035c01540d981b200aa22ec45d00551186230802a8947129c0154497892e00aa249c49300551246248802a88b31164015445788ae00aa22ac4550055114e229802a86330c640154449894600aa18bc31700550e9e1d3802a874b0e94015434f8d3e00aa0c2c6ad005505d6354802a804f14742ba84b30bd61ac42d080a906f217cc430884f0abe071c158818509ee086c42f8ad30dbe122439f834f236a009c0ba844919a915c635880a91a0d157635880a90d71066e34a819a8aa7196c57a40738d3e01ca25dc5a10975150e38b92788703093c1c0410f8c56043a094c6ab0251053e130814e8a7f014c2e5425184a2390a29dc35f20b9076e34581da8a73192c7f345358cb6233a019c0331d7514c63458aa689cb00cc2724395982e0e5228ac66d0a29144e2ba8ce686c30d843a6450b979a2c82100c52d0401142600788f089c719b47bf42eb96ca0baa257c65716d511c61d6811288db196c5a1445f8c9a34c2140c51f0b4d0046008875e807700ec14044358cb2304a218c6a30cb910ae1d1903e884f1c6c67e44238746287a208c6491dbd103e38c8ebe87ff1a5452a432f955a0cba1eccf81025d0c961d1832487af19245f343d58d4e17fa00bc46f002d0f363248ca8878f))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac14d830b1a6601cc0928171035e074c2b98f5d21c6171c147824f04b605b4109811f028a05dc10680c882ef15cc0be817702c6087414c87d708fe39f2109c30b02e2073400890e3051e096c127857302b61cbc3588f5d0b8e17ac14d8d3300e604940d781d3042603240be8177043a1f6409087bf10f5084e2b98011039a083619181a582c623420b6d0e3051e167c17f852f175103261cc8587087603240e287d91042088c2a8840c82b70c2c0b881cd002210ac09790e3051e096c3e88073024a20f41a78399049e1c9c0d781590aee15e414d8d3303a604840b687bb056a056a0b6c7d50d2e137c2a781a482b7096c2bb85790ae621542f9815b04661b4c21681c50fb2214444e86e9091a122c28b816d044610142b184df0e9107161cc8db70fda153c2a687490fb5056e0e1807d019636dc2d440cb8fb2227410f821d019603242a5816d09421ba42458516819f073c6004073839a1934008857300e610ac0978467107a2344045c63f1f6501ce03980110c9a2d9c3b74073858e004439780730ae6022c067828f02b62984213806109d6173c30a415b8e5e06ac5b380351ee6050c26940cf819e049c27586d902261cbc0b881af03be14940a98dc710961d440ad861519d6066415682a9028a06320adc19d056a0582067c52f16ce382c09e872f1fc6134a045c1af00220b1c02e812f00e605c42b98f6f06160484010889b0116136c2a3811301ca28cc147408b8ae6022c147849b01ca34440678c8681cb14bc64040cf85ba1734641408b858e017409781211ede0c2c010889b108a1f240938171108211fc1d1808b011e0f4c1e8866b0596044c79681de811705c415a8ab080e700442b98277058a10ac097846711c61c9c0e6401180e60a3c045842b025e175c0ee8125059a01cc14783c3011610ac097801104a6033c08f812507be0772067c0cf155a031a067c09f0095031e333809f1f563d1c2f18bcd04190046039828f0b7a071c0d786950786044c26d808b02b215e42bb81dd024a10bc1cc842b1eba074c2b982f30f6220e43f6884510c2203c411885100220ec406384850902033c10985f2819f0e642d084db0d2a1e1c28b80cf081a0c3c2848120819f1a542028e99019d031e0e3842f07321a540e98407015a01ac07281f2802306bc08982df0732136c34a883910461ec43dd842f03a60af41d7815b080e02b418782bf0fe600b4063801082b706bc08981590b4212e448d812103be0a0c2fd815b0389084e0418120811701cc14781cd0116070634d803e811701cc147808b039a06bc2de83c3025e071c09283990226136c34a8169024211cc5d2830b056a0b5c11c80ed8f760702045c073051e071c0ee81cd098e04bc21981af0e3216f41e1811309b61a540e9808b08fe1214240803f08e603b4185812703be1494205817104a6054c1098d650a06145c2cf854b07e20c343818889047a095455e421383ba04bc21988451612084a205cbe50b262ee2045c073051e071c0ee81cd098e04bc21981af0786044c0e985730116188c239830b15fe049c2ec888f111230243f581df081605c45d282068817136c34a852502a6359428182790a92102c2eec0c9019623aa2ecc473038e0774263812f0866084a045c073051e071c0ee81cd098e04bc21984730116208c449821281170734039828f08e6071c0ee8433035e15f434a8407011610221e1c073051e3454039828f08560f0c09745d7898e07321e1c0c1039901ce0398120857704940ee815f87b62a74093407382be01cc36c857305760c2c2eb842b025e3d7410583c30d42183a1e1c12503ba0f0c19fc6a109ea296419f86c9114610a22ebc6d905760c2c0af852f16ba175c12784e31fbe3be22ebc15f0a5e06bc2de807305760c2c5ae866b024a175c1cb8399030a2ec406c84a30662109419a831c8baf04940ee85d90906175a2ecc1250d1e07742ee889d11361fb440e854d0bb2049420385d7874e175a2eec66b0a5e1a3c6bd45d98ae610b4221812f0bb2073228ac2471e010aee0ee807302be049415d83c38a660b361ed8126857707740e686d900e600a4127815f024a14546ea82b787be047a0afc15f03990a560c28c2e834f061451d86cf08c23db20afc295061601cc0af8d2302d1057e0ef81af0226136c17f8073024a1a3c2de81dd02e2054c0e4826304c2057c2a98bc5073a0e6c243802282bf05c42de81c904c2098c0ef811302a601cc09281af0d1e07740e985250a3e0ad40d38f5d02be3d6a0d3c11303be149428f8159056a05c42de81c904c2098c0a98073024a06bc34781dd03a615cc09082bb025e057e22182b702be020c120919e82bf15ec2be868f061a1d8427885170eae1edc39f801d034e22743d0815e857717942ee42b781021a3c221919f04820c3428b8c1b16061cfa0e4c1df022605c40a982ff035e1a3c15a8b4483171be41864073839a01cc097842b03160c2c0e482958db2086c00641ef84b629aa0e4c52f06161b64006864f049e459c7ee8bb0831701cc097842b039a062c174852f1ede19ac5ae8d770a5e2ec41518034831701cc097842b039a16f40ee81af05fe072436c821b022604bc2bd857d0ae6077c0c58aff024d062e0c283a509b604bc326868f0a4a07bc533878f0d1e299c44f86df09121cfc4798845109e136c10a818b0186) (q (ReplayFast.packedGroup 6 0x1cbc26941bb80fe1cbc2678143071600d2064c01100d615cc0dd80c90a5e382c7ea8ef88377004403580e500fe004403585730a7a1cbc1c6861d035620ec00f854102fa4102072c3a901c9062e29784e304e63be20bec72f081e09d4707809681cb21d46a780b2819f02040fd84b081970c2c6ad8120819300441c2872f0ae61724297861280ff0044035857300fe20f431d872f000e09c40d580cb11a21b4c06481e28197131436182ac817319242cb81a480ff0044397806b0196013c1388097002201ac03f853d019609c40d5825d092219bc05983a316ce193405c83bb07ea139a065c007002101fe008872f00d606bc2b980cb0226033c7ea807f0b3e16bc0f0828f0356149a03fc06b0ae6004439780cf1faa06bc09780cb0226136c2bd857d015211fc0e9849d00c206ac12e861d0c2a047c1c684c10992173c093812101721954156828f04360c2c0ef81ed046600842928845113640542f082790dd20b3c12f86790922105403f83a10961033e1c2836b0c25032e705866d1e5e1bb205cc01100d609a405c8185019608a205cc06b002202e4065c66f1ede3d84064c29f046902e6008806b04d21cbc05c82ad028604f406e82268173004403580b9035609a406482a300c103261c280071bc502e6134872f006a0e2c11380dd025631ca039c01b03ea059a035c0110172084c0b881210172071c14781cd002201ac0c2883d025e032c0d7857d08561a3c10a8073024a074c2b980cf04aa03940c5811f10f61f045338853037605f4705811309b62c8c1cb8491084a03242b08837038b0b2c1e841bb8e5e125c09e84d283171cbc0a2818b0376018424b817709aa0e2c7b741bb828a1cbc0d582351cfd062e1c2849309a905de0c285da81cb02e40e3828f02e2033c131826104aa04840e6801100d6061441e812f08561cbc0d781d3046609041868517068e03940a290210bb60182072c72f01ca018409e81c481cb06ac0c682a8819f15cc008806b039a02e40c2883d025e10ac15a8171024206cc0e3828f019606bc2be824f00e604940728a47113a304460481d7011e033c762811e819f071c1478171035e05140ef81c90bda382c06c8497019d03960c281c7051e1a3c10a81d30f821eec4298ad314821ba40ea81d708fe023c06487b109b6044c2978e0b01b204f4067c26d026503261cb862d073a0e6c21083070ac61eac0c440b9839a01ac05c812f0d4220f400840b980e604941cc806b042a05c400881af03a615cc215857d08720324147824f03be073405c830d0f0e03940678143027a382c0898153037621145ec88370a4a0b2c093838d21d60bea067c011017207340d781d30afa10ac0b8807300d60854092839908720324147824f03be0c343c380e50ae6062c70586b1019e049c7f1817704da1cbc74183c70716134c73c8474819f0734008842b035e05c4039806b042a04941cc857d08720324147824f03be02e40e9830d0f0e03942b9818b1c16033c6c3811e819f1cbc70580a503de1bac06741ef84da3dbc0e2c18d0555062e0d78171042a0e6421c828f049e077c072872f03a6044c0c5815303763dbc422902117b2149409385e90a8103960e9852f0bda044c0dd88448173032414781cd019610ac00881df00e604940d783990d2a05c42b980e301ca044c26d80350172062c28c86050aa5062e1c5872f0c3a184c0d58df700c20dac1b4924b05f6049c741817787c6047a05cc38b0e5e04f40a2801f016614f416185410c3a02e40d5836900c1056e1c68c3281cb038c01a81cd002210ac29785731c1604f439780c9049e01cc0928439035e0e6434a81710716033c7ad82b50366090404181c30f76135c3f587b108fe49c2067c52f1c1604f43978c751fc6492a065c42b00221cbc0d781d30ae6167c17f852f1c16184c086838b0b6a00d4071830c819310ac03580110e2e0f52035c073024a05c400881af03a615cc699830b053607340ad80c9025e01ac0e380e50732044c12984db1072208c0658125038e0e6439781df0aa61494093838d0a8242ac2e68061027a2a3a065c5b10b6615242ee8fa480d706bc064812f0af615f414d830b1a6601cc092817103a60a3c127825b00d610e40e2889d019608f45198841166a0c342db848d0a2d01ae127828f019204bc0ad81cd05360c2c699807302e200440d78573019e05dc2978e0b0316137c2a3854f0a5e096c519812503a615cc44e889b10261f5c0108223043a3d6c07386b309ea0c3415e85a900d60ec20c5c10d03a618cc3f687dd113a062c12d8223043a039c1a5830c83171fb444e854b146505de067830b02e20a3c12d81af019204bc14d91570225033e14781cd0022056c397830b00e605c40d78573072e12440f786370c76062c067811305fe0a0c1068541218205da141c57309ea146487481de841b41840bbc491006a11540bb8340819f1cbc2978c75019e382c09e924b0591062e0398125019204bc0d781d3031507be0088073024a12441cb830b02e20a3c064812f02b6073414d81af03a615cc10686350cd6044c17f8213084207bc01a818b81c6062a0f7c38b06663a0c27a811f0a32077c0fa81ee841b12441cb820d043f1094109c45508b200d2106c491072e1cbc0bb814308b2134a0bec5ed03bd05de43483d282db070412740c98d620734008815b0e5e) (ReplayFast.packedGroup 6 0x40344a842fb8b1e19240de8d7f05863db4094405f9b52095402f425f823a130a111c3a709220f3a0d4c1a9044508ae1d38f0c84471e8c2fd42038b1e19241018ea9062e3db2101c34f08ae1b520dec1bd0399078e2488457074e10820dec0291b01017e3508a3d0d8e035c115402980520732019c3a30cce315a014cd4d00520ca401987290d8a26dc4dd8a27037a017c4c141bd90f22d4c0e88079064900ce01989b503370f9c4d7416b934626944a7900f130102be16284a8810f163c7794029806607944b589c1010e00a44cc4087806610440de8595010e2bfc4d74087806643d2036c1d3002206bc2d0819a80bf19a434d8c7e8077192c1dd846f08a100ae18b802b006f0c7c06c8ce08067119c0198037078a3b0401d870d198600d4082810100be0b141a2405f9986127a01bc03308ce05ac39183a315ee2efc03680371e4e165402f822309a501b63378af70746119c59880af1e1601b40438b88806f0e8c514803703de0b72057c72308ce192c057416b874608dc57b84670c960e8c1dd8033177e19bc7638f2715ae0b1c10184d11e3a11fc003849902d6078c0e684b71382353469990a9217d079e552896c83c719bc0f881e703c60f2c372416b84f6478a019c0330d361c341d18667093605aa0fcc3a3046d00ce01980ff88ce0e8c29c40af871a20a426c80ff020202bc1df4033968207e4391846715ee00cc2ca91f70da507e60e684670c9607e41d18af707763c3c16391f684a3492418d41f988ce192c1d18af707760b1c8fb8af71d8e2b0c8a18d3315ee093c25b81f9138235b4128842308fe0c52117c64b074a0efc325834f074a16e42d383ba84070ce41ca41938e8214da0b5cc2d1a1e321a02cc14500b103163488483217d022e58c820a80eb04941cc86950a8a00440e9878f0fda3a34429882104be156c0cd843b06ad00062a280750116044c0ac8001028a064c393846b1106049c28e836f114e091c090830b036a05143478657024a151400884db09a611fc24882f30732218444d8e8d0bee11b412a819d1c6a05c2000c6b103ba03142418f5d000103160ee868f0226195c2a280750116049400881d30dbe226c40e884f236a19240008399085e0d5c204830b018a1a84123822e80030e9c090834f08c2056408985450022071c147868f05f6226c4278c61060e00ac0628075236a22743df81dd0436022c09284db06460004185859b041500063eb81d302d6356c00082030df217043b942fb838e0564147821b08c20d3c5f7847f074e108419b820b05db0034185408b8a8a0044089864b08de0bec04581590b420d4c0e383a5067a0a3c10d886110be1a3c4278ad318c22fbc18382ec86a7044c17d81dd01160564237864b0a8a004426d869506d60a3c10d835311360ea40938b4d06da04821d4c51d09750db61cb8d5b103e0c2c0d98bd504d205c21b5c46f07650d4e0ee928b051d0cf60ac81dd074a2d3475c8126811711bc587864b01150bee2378727028a064c19e82fa86970d3c3688421084a29dc83843338d561a9c0d78bd9051d0c860ba83170add0c7e06b858c861f0084758430d90261fb45e583b085fb0e646ba8c9285f7322447142cf8d4e3a920aac15509ba17520aac5030a0205543b142c98e8234942ea42bf81c21b7c1f986e0857b0c6475442ab808a123a151cb3b0a0d04e671d8ef30ba635dc0308139013a0364099429f8b5a11e2141c5d305050a6e78c86b5030a0e9c248842d2146108426882db21f50a660038ab88523035c852419f8d1e389436f819f0615016e02d84be85070c642b4424b87ce05c211bc64d08be021c5c7421d848a117a0bdc489090e1b6c36e85fb02f6061c1908136842f0c5c21041a58496334a0c9c72702c61362072c51f0a36077a065c453074a1d62064ca010aea2812035cad70c7e20f2020ca0900822692029c79d142900462b98011019210ac0978f5d00a6049403584670c7e0eec16388d1039901ae41e81cc80a706bc008806b019210ac09780cb0326126402980510cde03941c18f3b079e027c31f83a7003e20f417e830307720b0c299870d063e0db20c9c3a902b20b2c16d836905aa044c0c981270a3a0a3c0d2825520e906965ba80b2819703242158f5d025e01ac00885730506085c06582dd1bfe0ea405940cb8ca606bc0d282d90226136c10d82cb051e14642f08845039a1c9c2e383b70732032a0d2c4f5058606940e6421780d619bc0728a910ae601ac064842b1eba00440ef812f0ca60a3c3e881af0d1e19bc0ac857903a6044c23b821b09b60874393883d0b8e0edc31f8bbb07320c2c1e7811f08fe001c0c08121036a033c746878f046e085c12f88530a59087603580c908563d740728011050604bc329821d05210396008806b01ca073210ec21d1be10a0e141806a8523032478a821b041d0a0e7ea81cc84e71c5c5df920f012e0e145e6427197b619bc326827719462efc1e78f271ee20b7212ec4910932127424d866f0c9a09dc65184ff0c820d4c1fa4223893201b632587230da62bdc082822300da0b72111caf7020a28a4044421d8c7a433c106c1e3013e07c20fac63f0c7a1c5c6e78291179a32c20f7cbbf00bd03260e6807f802203240928b6700fd06ee232846908ce19bc5d983ce80ff00440dd807e83c30e1416e41d785ba31e203fc07f0022))) (q (q (ReplayFast.packedGroup 6 0x5e04380f701da0ad404380b1002e22745a38c371e0d005e03b80f703ca00340bf8017153a291200bc03b0bde009412380f703ca05fc15a803b002e19241058a3d00be04fc06b898f12ee257408581b315c630da03bc08700ed02c60bf82b50076192407b81e513ea25640888c3710ee2b4c02f85ef0415017e02f80b082ff021c07b80ed007604246f582b501ee0794006894f12d230dc43c8b5319ba17bc78741098c9217bc084411183ca25cc02189a0810f00ec00b845d074a14e201dc0f70076021c076d22913ed021e01d801701ee07940068087175e00941238110810f021c01d80f7056a05fc0e783dd0b4603b20bfc2b5010e00ec07b81e5002e02944c588bb13ea29cc4b989d712b20d7c0d98c37158a105c43c8877091a2d4c47f8a4119ee0642057ca9d2251021e01d80f703ca00340438249175d021e01d80f7056a021c89480ab07ba0d2474b80c48157163c34e8649188235fc2e9817e810f0ad42c7803b01ee079400686910c92262c4b9895906be26840d9814f186e2b14105887f10ee0cfc5338ad31482046c29b87f900ee0b7c29989f31e9e3864266407781ee44a201dc017004a00ec4bc8f831a4603dc4fb87ad010e005c24186910c9201dc39480af058a246c800407781ee019624a89f6807703dc00b80ab00ee01940f28025001a00ec0a6c7ad1a6d01960f28a7312e60d7c03287ad15a902ae15a8077015600ee00b864901ee00ec39480af058a42a448d80c4807712dc01d80c4815703dc0f2897306be010c7f289a1074621fc53381bd04fd01de00b80770049019634887c30dbd00ee2d18386802f03dc0b480ab002e00ec22e822f08ba009430087e8807702ac07b81e5029a007c02582c30e520b1403283a3113a00ec5a385190ce50b0e07b8206829b005c32480f703ca25cc1d180431be22682055c0250b1e02ac190845d11a902ae34e858f0ad6167c01288e50a32012c06280aa802f005c07b8100810f009447285191f060534043859f0189005e07b801702d1069e1618986802f03dc00b845d0c05005e16783a3002e007c07b81a7113a2d1c10382c5007614647f241a78d2242a40f281a700ca262c4ac8b5113e618b459542cf81ee09463948206802f163c34e8025059e0d9c3ca80171856094422e42cf804a239407b8533040d02ae012858f0c9203dc0f28973008602ac4d04287a38e0092124c025048e0d420dec6a119410536325845d0211052e1d38421084a2c7c84f4109804a091c14891f88203250c1f589f681ef0794012872701ee285441e8b73076e00bc1a78a0f13c60e641f283e11292274c54e9029140e014c28d84db192a30d4165884517760c1444a899681ef0094393883d16e60edc1a7802f020203dc51281090263081429d410983ca0f0402590df211e06f41f2839909b6289c49789331ab621e2080c02f004a20f41a786850e4e0edc5b981e51bd603dc54e8a450086423c4b38399080103de0f282a50086423c06ac3e112d901ae4ee83e1139900be012883d0c7e1924393846700d60eec27282c7005d031e5df880d00c1012e607809a80930be422f402f947a2342014c42318b20c52012c049004a0f340b18049004a0f5c1e68109038e00a421482d1198500960e6802f009200a4025802502d244a404f80d5063d012e024802f0d3600a407b816922521bd404f804b018d03de143802f839a00a40dc86490092379c07b802f00921c3434d86671f32466c0a68bf8805f012434d870d15b6330c3248665083e2f8c51e802f0202134c24f85331e5d03de15a864900920ca434d8029067205a48948667153a0cf42c782cf00aa1904779927501ee28fc8158249013a3e4c669808d07a2052c098433d840606cc0e381cf067a0f74161433d8d2a27dc4eb89f30732343219cc0490e1a0eda104c20901350cde29089c2832317e43bf8565012a064218fc58509560f4217dcd750ba90b4638583d4850f012434d80290e1a3e647fb865324ce0a1c059838307710b0e4ec895513ba404c8b98b2a841b0c5c7544203930e0f744c54049809207320f1c9f3163625620e7c9db07ba27d2024c049243a00a44d840658d2201920dcd21d1361069e4bb90f712e503b690a80c48163192451d81a708c628f2024c1cd009203b405880490e4600a42ca81b913620f841f289af126a0e3429e8541013e18746fb8f3b24ad06e629784e30e4616543248c7514b218fc5df40b1809202c4076c69d0b161c8c10140b1938201240e781e3041a34cc8a1824f005202c44c3898f131a0e6426d88f3113a37ac3f640b180920ad40e781e3041a093c3918029136226e40588999136e0e6456d81b909b641fc4b5823301d9078e391834f08ae0e9c24881e306963a5458f86350445073e0248723005219242ca852f18ea2d7452c863f039e19ac0598d8b05323fb45d0420d949e0122101c16319dd01260e6804921de27020dec9a3008625d20bfc2c3063615ba024c6490d4201242c782fb1882431c0de817f204e30bc93a85e6837b080c68f824901ba3e4a024cd4d0c9206f4350831f064628944e0866f0d2201244db8a9904aa08340f54049a15219bc0f28a09140213f443b8ad3148e0954168804886470e9c617431f866e0c8c19b90a913760c7c4dc4337953a06f2191ca15132e283c503896500a6403218fc983136e) (ReplayFast.packedGroup 6 0xbee00590be8423000410842f980163432177c00b0e8d0b960058b2e85a3002c6c941878016061a167c00b1b11046e005811a8587002c5bc42b780161b2a156c00b0fd90a1e0058d008507002c52e427f80160d32135c0011189092600586de848f002c37041e9800207a2117c00b080d08b6005840c8457000450641478002051a09ac001026908960008994825f00040974219800225f2105c001128d081600089e08407000450941f7800228120f9c00113f5078e0008a1a83c300044e841c1800211f20dec00b0d6906a6005855a834f002c2ac41a580161ada0cfc00b0d7505fe000896282db00044d5410b8016337c5e2889b0312444a015c3a302ea00ac01b8d770892042a0b1c6ab027e055e18b91ac827f0e942298175084104c60058d1d217e1ffc43c83f9044903de229872f01ee12442678e9503c100ae355802b006e08b2015c18508b600aa085c319066104261f3801c81ff2d4c6e68cff0b3903de229849104460df474a863b0cde052a05cc72f19c2184c30a8385017103c608c826681db002c42340cf830a033a071c00b0afe10f43ff40cf85064722060c8790042266205fc001137d00960a18024817306ac03040b180160bea056c00b008a061c0d440ab927a348c4d040a9836a06cc304830a813306d43054083801609042268083233d021e2168439092200ec02e406d8016090458680f101d501761d38491071a3a5426884250e5e02fa02bc491074e0f4a017c491045500961228086801702a4000c0010016009402b84c70436187c394802f040d015e00081e5004a049402b821b04a6438c05881dc80af00040f2812500ae093c02e809903ba01b41664099804a022e51280cc80db3e3c000405d8002093c00bca250165002e000800b004a03dc0b6400b800202ac10d4001804a002c000801700ba00ba00bc00b000203fc2338025107a18fc32481568003002c0b18025001620f41a7808b002e04941cc81210e4e0edc18581b516e606bc0ef81590d0a000415a81711246044c0368099147a2a742724099801600940a2801716e606bc0ef8159107a1a1439383b7061606d41a78125073200040b889230226438c147825b0fa218fc3698233015a20c423f80990dd101b60458017024200040058025031a02e451e8143019d0006012800b002e2dcc871828f035e01b40a28205019e23440608000819f0094005883d0e4e1b0485c40c1804a002c39386d3015a0332036c025001620f41a78017024a0e6439383b7061606d4871828f16e606bc0ac8685017228f407180c1022601d426d848d0fda214403640c1804a002c00b80b9147a1c9c51284e48173049408f81df004a002c41e834f07321c9c1db830b16e606bc3698233019e136c08980b3015b009429981a48117022c0058025015a05142ca823511a102b6012800b0b2a02e4059408b82c6002a031c2050025002e012800b098e002c0318025011608642c780c1041d022e031828f001607740ef80ad02e200440d7808b02b21f440768bef033e120c22e40ed913a227c6048865208a24ac30b408b8c96077c01280ed011607dc18584830226408c29a8525024d030641380248017018c09080ad02e206cc0ef8025024a192400581c70d361c3c05580c1088a042c1cc8159022606bc6998922801700940058063051e077409283db024e048405681710366077c15a81af0d1e04c40ac820f153a0422098c64900c60484056817103660774076808b05760c2c241807480170864005410b804a091c23982e480eb01d40d741098226248c092839b073a05c40d981df035e1a3c0768159029e004408981c901ca03cc131802281db192401287250b2a03b2031c0ad004a005c39286490b2a04fc0768063098e07dc8118109021605fc5c8410b92fe25dc4b3894b12d22c6c4ba410992b2262c4fa89a1021227f2031c025002e1c94324859501da04fc05691290406018c0e78baf01562a7435e813103c5042658d89f2815b0094056810b02120774056864901160cbc147848302420094392859501da0c2c0da813f035e03dc03ac11305fe136c03a419189b607cc2ac417fa17a0d9209fc649004a1c9434e82ee82631af485e8bae82130094056810902172c3c8118131040d0426012872502d244a40988f3081ef062c01240ed8a2a0092063c66f0f7a05a2056c01703ba009405684c7024a02c65d282b6815b005c143820e81170d3c0128725011502ae0e080248117171c5c485ef173d021e6bb82ac807318e4063400b802e00940058249041e086c01c8c410ba6017e7ea8dd48073002c00b81dd00720adc09240398c9219bc638400b8b1e192400b81df051e0774090815903a6093c15a8171036600e4092820f0212082c348848307b60e64217833f024e146405581130b4a054c36f8553113a226c26e8c11181220747718507015a2b04037800a8073005c127820f0b1e19240454017802e009487184c701da009400b869b0cce192401c8aad095a0f242854039804a005c34d870f088a017c1d9864921c6131c0e38039010e0f740d34087931625644f9881513ae27d41cc892280730094387869b1bd609bc01c405f802e015e0608024802f017c052801701ee1ac435e805704d501de3bb8fd680bf005c07b89fd07d6252200bc017010e03dc0f28287001a47d201dc3a717b5)) (q (ReplayFast.packedGroup 6 0x19ac04340c187da082a043cd8b1966015a01bc037026a073203fc52509b60174422889b1b8e12bc12f405d9612213c0de81a7085a17fa01bc05d0056059401b805d12de25ac015807f01a900de09a89b7026a02fc09a805d13623cfc09a8037007330f468e4037805601740608135006e26c40c2887910ee2c2456981910396021c19189b90aba00e493188f319be22cc0c0811d0e79064643c8b09064222cc4c189b90366498c9328dcd0df2128201bc02b018200dc0c28491074e087a0c5c95513b6148c1fa40c180ba00ac06081659382278c14783e100fe274a060c05d005603040e683a709220c2c03f812f024200843e481b5022602cc5ed817104b6186a0aec52302fd030609a80bf026a25ac09a83a70056124402e80c10ce626644db81910a4625344aa8bdb02b9052e0c88982826b00ac03f872f0922017405981450426134a07cc87910fe21dc0108a6715a6268c4a783a9134902be1f081e080ff1cbc24882131d29017603f81cd00fe2704015805d015d03de291852112a5017613b83a5046e0614229805d017312440a540af80fe00ac2298277074a1934651849100f209c46f59143015e25d44a5909312cd02be05f90f31bd6070c5a98879046e26bc2c1855680ff03dc015406f8b1202e2015c02b03ca073402dc24f0316086a015c06f00b600ac0e681dd051e04bc08a807f03b6167c46f405b80de073403780af005614bc006805b061502be037802b001a02ac185406f80de26d401580af00de270403780bf00561ca417480f900de04d4297866b16ba14fc1c781ad0b3e076c2b991c081f300ac07c83a500561934006806f012a2662095c3e703c101be015806f015d016e3358b5d1762013c251805a81f344a40b483a7119501be006806f005502ae32683a5012b0614600406f8e520ba4297820706ca0e8c3358b5d1ede36446bb8bff196606143f2847b0256089a02dc18516ba0e9c6bb806101b20cc42128e79066a0702015c02b001a02ac090828f039a0c2c09281dd03a604bc1ef83db02d202a4691805b11362c2407c807f1d95016e0b8812f0886077c08981d306fa0a1c02d81af00fe072426d826105a20e6c1ce802280b70a1c1be81530106110c07c879f0f9228ac77182610a2e143c3aa8783003a02542f88165073a01bc1a5823f00b61284241833b049213e415640f98a8a110c2f58b09103a016c1cc848309e502ae05589b5005602ac1ee89b0815700ac35e800d005617ac0cd81a913e625cc4ac85230ce621fc43b874f14ce2b4c52089f312b2148c0f983e507c202ac4c58f4f08360e04400835f01f106a6015800d07ba066e2f5896f13b226744aa85230ce621fc43b874f15a629044eb837d12aa148c102816907d60f9c69189872276106c1c0880101f3145c3ae8ee680b7016c061c23306d5016e01b90a4805703e40e680f9001a0a3c18581df0226077409081d3025e03d40938525005606bc03f82ff09b6016c44e889b18122c24427901524ca066c72981a880b70c2c0ee812f03b604840e980c3052a05c2015c1df01ea049c29283a30242074c097864d0bd6151401586ab185e120c219817103660ce444e889b11420fa46088c09161220747d78835145615c429884f304c609843bd862d065a12bc02d40c389b606cc1be828711e6091c0cd888f11221efc42981a9178e030a0cdc571061209ca07cc0f9136a03e40cd41b1858a0d6a0cdc0f5033503e600680f912fe25cc4ba894b12d20e1c29180f512ee3c2433981b109b62b4488440f981f227f407a8b9081f3003407c831903e607dc0bf80f507b2148c43f887714ce2b4c1be83870456371c12f438781ea0f5c01540f9877203d41f8838713e603e44fa895907eb19cc43f887714ce2b4c1d4438787720fc407a83d910ee2b4c43f8a67070e0f9c1ae83a913910a561d1864d05290fc607a83a30c9a17ac01586ab185e0f5c4f980f9131625647a786730366200443f887721261d3c5338ad304c2098c0b0c35f0eba05821ebc3d7113a2d1c1ecc67307ce0d7429189c887af120c19c43b99346253c291867310fe21dc5338ad3075226942c48aff06c90e4e0ba864086b70e8c326887307250a160c8898484e74994250425f91e6337c12f8bd883771c5c12983a31fee2efc04b8275050a0ee2077c1f50e2e126c077827303760d6c16e43cd9112067a1e4c60709a1017633783a308a60614248822317b6108402e8b1e877333341dc430d844e08a476386371945091e2da851704c2091a0c8c0210f920c3c27d84348017002c0c842fd80160bf215fc00b0619097600582be81c3002c07040018002097214dc00b05350b2600582c88193000406443c5801634121e1c00107e90efe005855e809b002c02643b7800211d21d9c00107b1053e005814e8033002c00c431180160c421d7c00b0aa50ea6005844e872b002c42d42d780160b5a1c2c00b0ffd0ac600082b0826f002c09b438380162a621c0c00b17190016005800486fb002c39f436f800234a21b6c00b0f210dae0058bf686cf002c6ba428b80020a2a1afc00b18090d5e0058b0c86a700049164351800210721a7c00b19350d3600092028697002c8cf4349801646d21a2c00b1ad90cfe0058cd6867b002c5a243398016461a197c00b19a90c860058bb6863f00041c04319800244b218ac00120dd) (ReplayFast.packedGroup 6 0x401f88cd0cce1c6424d802518f20b742e6876b08d22bec6414059878e0b82028c001007e2334333871900a201562978b5d0a7e0154804806080a3000401f83290e320f544668365004221e488e80f70ce500de01b800102fa031a027d037133900de000871904ea2e9401f8361119a081c0288096800300040f281cd00b60002015c52f0df900060158001006e013c04380590a5e02cc1c682d91f6d016624e866b044204ec04e8875017612f404681070792134a027c52f16ba19ac32682e90746021c027849d05320f4c09681150c822d9c5c78035078604141864039885a0daa012c52f0cd601647bf4001807200040e6400786020922000c02b0072044c1478121000200dc0038025016602a403782f3035e16243558edd05c209b4044406f908a1f2400381270152348c0b881df02a628ac2928dc7066609540d780890b123b741704025805600045b383a3043a0164012403980de270401c808500de360201cc06f12d601bc4db802b00720e8c5df808500de00dc2f580f7017e065468e887715a610dc07b8d1d10ee2904569887f0e9e21d408689af13062544400815308361d747718073011e405c49a408580de26dc03780bf005609dc29e838d007201bc01b849d06a626c41f289350276027426883d1052e0214178895109ea148c2b98384810b0bd470080ba807301bc4e0803900de00ac0428c0b126902160fc8d80807301bc4db806f017e00ac01b806f04ee00044d88039042a21e443f88771612299c5698f1912a215cc1d48085137103ae7e989e281ab0f844f140a194b625ba042cce11de501be0378001006e00ac042826d00b202cc044c49d027a1cbc04e8e8309a604cc1c580fd076d02160378001005602240f0808503210226037800100560224059872f028a0b840d590211cfe08cc5c582350a3210b41ab4089805602165b383a3043a0096326872f0ed6328c0308d77035602dc012808880df00ac0008037000f01d429e872f026a01bc00f8013000e3dbc14e90ca80df04d413b853d071a1cbc18182f505aa0edc03081ab0049001e397883b028a40840034001810a0734042830b024200040158075025e00843e481b502260a3c02c806e810b03544e080d5017e03544b580eb01aa00040868037005602140a0805180a2127405090f8828326dc010887902863472042d0f309660b7c13b8141136e008444d81b50b7610dc287881907de10e46e4834b111e224c007808481d7266406ac0010056035403a89d307c20fb44f181f912910356000802b01d625a40ad896f00ea03520adc97504ee25b42908d1d074621dc5df8a4112ce497c4a540eb800200ac0ad805901d6081403a80ae81d703ac03ac13d0e5e01d20adc13d0e5e01641528075871a018e24e84d680b304f4397849d16ce134a000c0010616073401580370242016409780210f9206d4089828f00c601be05981df10ea23746a7817080c700ac397803702420a3c5b383a30c9a04bc11c81b50226328c1dd876b00f20b1c18d81c302b61f043dd87bf035e004417f8853111e136c34b81a707fa067a02cc12f047206d4089828f0a7a09dc0928439039a01bc0d7801105fe01d426d84028003016403181e1032200ac5b3800080c70164000802b00c625b41f08b6712dd018e02c8001005610b4738806282871484142406396ce0a9202cc001085a01640f1897f1ce226b202cc02b006e016410c816d017e09dc1028399036a07dc29e806f045630d4422815d07ca082c031831480b300ac000842d006e01644ba814321e63b6c1ab414392d222b429e842d00de25dc76d8d1d070a0d5c43f8877047a299c56985bb0acd01667388058810b008444d85bb010a14da0a0c3e51361021640b8781036a17c41f78765059101660a189a30a7a01bc07c8feb1a39000602c896b0282000450381e3135a274c01085210109000602c80bf00b2050400082a501d744cc010887901ee3472000d0f3006e00ac3268ca300f200046f5914303860d2c3dd8ad30faa244c1fd8b1d133100061d1864d07760b1c138849900020c6c0ad4059828200dc015872f00b225fc4ba896912da1484339887715a63c6c32683a307761dac16e82c70636056c844866f000231e202cc02b0e5e050401b80eb140e078c46389ad2052274c01082390a421f2442283ed07c225244f1876b09fe01643268ca3063601844cb807902b606044b28a0f1456136c258827904b2064a075c141006e00ac075816d03c205940c8c3e1040905960f0872f0c9a0e8c1dd876b058e0c6c0ad822b018207dc27f8225163605fa075c02b0e5e050407582a5004202cc43c889b028a3474269851908fe01bc1248bfd07c23fe2075c72f0c9a328c3b5807900c206ac0fc8165036a08e444b80eb0ae6146430a81991cc5059649983ed1335056e2c48ce10ad90506015813512d600ac09a814104ee052e4d883e5126905060158135138200ac09a80bf005600dc09a8143036a09dc879802110f2226c68e814108fe09244db89b109f20efa0a0c135071a13440a0814b17b618e42cb80348297052c4db414384ee05b44d1899d21e610e47f58356826b0e343978e81099e050c0038afb0356056a043cfbf11bd00de01580370a5e021c1d38491005e19ac09a80b300ae0ba42298561084a0d040ba831c826b0e9c0f74087874e)))) (q (q (q (ReplayFast.packedGroup 6 0xe202cc215030228dc3b3859f05050156711880d059628dc2cf8db30a0208cc41740518746193422981850eb20c8c2298185017100b6000801d005a250c1e083ed074607f44e6402d800225e402a801d005a2854027c71b04de1a9c684402d800228044bc87ad09fa21dc5208ad310fe299c3a7805512be148c691899102a6200420d838102c10076016801d076500c602784ec803b00b400081e5006234f400e8973117627cc4fb83b5131625647a7893d144e06cc0688801212621e443f887700da2c245338a4103b2024c0488363183213742ea84ed0afe06f41958f8c803b00b41c4802d075a00b40188059038e10cc0288d3d01ca038c1c283570b0215d411982410472289c43b8a4110fe1d3c43c8b5301ca071c36c83eb003901661f58058809f01ec2ea4031805a000402d801500620ed44ac80d1016a2682018c47100c602d4000804b038e10cc072835704720e142ba8669009e13a402083a30061018e00080b500a9016e016838900b60794006802d0096000415881cb00c622ec70c811113e60ed44ac893d05f613f4001838308fe047443c887f10ee27d458488650e9e2b4c35582c3083208cc7b78357085a01a456283c50ece061c0c78201015901a61d3821680c7016c01681e5001a000415884710096018a02dc02d00a30004080402d805a0864028822500021eb40fb84fd00b605fc43f8a67040641140f9822b0d460f748ff820480b708643d6817f000207dc27e887f14ce080c0d98877148207940a981d921260464569887916a603940f9826b05620dbc1be80e11832159426e85f900d20742016c0a50002079402882b500b21b640e3801500b622ec4f989f7076a262c4ac8f4f09fa038c40081b32126034443c887f10ee01b41b388650e9e299c52084f1005a07643f387fb02320d8c1338507008a33b42aa82d300df0b9c2fd405b814a014402c8015038e0ad4219805b00de256c29480d1070a0d5c4d1857504660ef44ff406f8002014415a84fd10ee290443f874f10f22d4c0528059002a071c219805b01ca0d5c11c824104660e142c0857501c61b6400ec06f04de1b640f283e700e606cc55984f109da1f9c3ab801d00ea054c849855501e2076203acd1f12b901ce68f898e80df000415a84fd10ee290443f8a6710ca21e407281e51bd62604458894f06ce13c4016815321261f9c3fd81d902320d8c1338507008a33b46df82d280b7029402c800100aa1a9c33383dd007e277202cc2b50002079400682b100b225cc45d8e1913e627dc1da898b1e9e0bec27e83830366200408e887f10ee09840368a6715a6141c1af870501c61d6a02cc2b500020164737834312ea25e417d8fe5070621fc02d887680b30ad402c806f131a256c0d98c370a52053c036887710022b4c14382e5122e15fc223838480df0ad4031c00101ca13f42d2838310fe21dc17d805b90ca299c5698487091216940f283e7097203b40bd85370ece054c3fc84cc80b30ad40008a011322257c27e85230366054c849887f10ee200413182610e9e299c569835f0a6e1d743ab810902cd01465d2805080ab28044d3895f0a460342028c1e5001a0534691800105623e0c2538ef5070500fe3268c38807313843a1825d0bf500de15a800112ea259c4bc896904b60e0a015c269146d004660785bf024100060008011056a07b4015401180020044194820900020ad400880258652026c3d681fb174a047a009c697079900460008011004a04842cc812100020ad40f68013006d00960088001056a07b46a6804b0027004c0664011800200440908025006f047c0fd81de804b00440908001056a086c2cc8d2305d90046000804b0002353415a821b1a461e6c3d680018002345401280010652094c01b80110e2e126c0dd81f502fa0152008c02503ca0004194812f01be094c05a830b0472004431281c703ba10cc209819e806f094c3c981e504a604bc05a830b047218940e381dd08660daa012c037004a073201bc025017e000468a8001006e1c5c1ea849b004a00e40288ffd007e02cc1c685430582018c0918f52807f000424d803e80a3000438b849b03ea014402ac0b3177e0b02028c00104ee03ba01cc001006e1c5c1ea802521e6126c19480df038e3fdc6f5805100720a9401088790ce60dfc89984db077e0cda01cc0391d290146000849b0e2e0f547fb8ffd007f199c13b81d6806f000468a8025017e00940dc8037004a000419480df038e03d44dc89b701ee3bfc43c8b0916a609f41e2898303662acc0518760806f009405f8001016a0ca40e380db10f226643398519006e27cc91181b107b100de28c80f70a4625640d88050804b00dc00087190652037c0e386d9007e0f545cd802500aa04bc0d780110616049411c84391a2a016a02ac001004a015401f849b17ca016431f80b3190e01d40534055804a000468a8055040a0f740f940558002037c194871907aa00940e780370db200fc5cd863f0cce071c5d7922300a2262c01088450f92136c02889591e9e148c0ec8adf0a09014611c843307ba485c1ab4025806e000436c8329007e2e6c38c83d50cce037c0e388cd004a01440ee812f035e004418584330472015402dc12f033e22244488853061605c40e9811309b60ffc16b82f707420e7c2fc825680a3009402881f3000200fc466812a804b) (ReplayFast.packedGroup 6 0x7403d848d19560bea032c005001a022c02fc02f0166016e248800108a619340148ca280b300fc0594055800a00048918d23007b250c1f289dd0e522872006c005001a07cc54e812a802b0e8c193400d800a00f40068015000244a432683a3096e0d74068837306c9011613a8dd30de900f6006803d000900fe0c2864d0c2100360f2800d007e0ad43d68d37009500fe01f8973000a2a745b6403f807e081c54e8004807f00140f2800d00020ac401f8673153a12da01fc0050cd600040f2887910ee2c245a98ad3148201140058a9d096e015416180591d9a0e041b680391342256400e8185007e275c03a829f04ba09247c6847f0ae615d409c89f480b3262c125898480ab00040324045800a348c512836480730b0c2b8803785ca15947a884e0803b2b14071877c801f0b0c03a834f053e00e2002c01d00aa013c002817f0002080c0fb8219008a082c0ff8a2710ee2b4c43f8a670a3609ac1b781e305f60a0c08e8037001e089201bca4115a607fc0f281b302a6496c1af8ee301220bba007c00503c6000410181f70432011410581ff144e21dc569836f0506146c17d811d00aa08540bf887f0e9e00740f281cb001e10dc3b381871fe5003e0f1887715a60dbc141811d10fe299c10181f70a36079401a8037001d01560028001043205b410881b500a9003e0f1821510ee2b4c43f8a67040607dc28d81cb001e097c11540558002001410181f70432011410581ff144e21fc533851b003a0794333849b0cea08ac1a882f905960e5c1e74045803a011402780450002001410182190f5a129443b8a4110fe299c0bf81f70a3607941b781e305f611fc691822502a60a8c77140458002001410182190f5a129443f8a6702fe07dc00e8211174a08948228675045500de1aa8350800b007400282b50096353c04f88751e76017a016c3a709222f6a002c02d003a12cc0008037000a22b4194834312ea25fc68e8e6f00060e0c43c887f10ee0bec584881d10ca299c569811d008a038c562805512ce106c2b285370e82201402c805b09c2306421f84dd06ae0c4c073822c80b7347443b8ad30836145c40487b30aca201429b887f14ce1d04071886510f2207400181e500b604dc21f85fb06ae0dec0738155045a002418940598b0217d40bc81a480ab000c4bb8d2300f60282022c00512ea00b400e832912fe011401b400f8d5621dc5698255042a072c02c8767072a15cc0074045800625dc01ac2130069003e15e856f00c20c5c06c860c8017003c0e888ae800b00dc016801d001600140278045131a281c7a281b31a3a038c562806d10f221dc5848ad314820b0c7668381122d011600e8037009e00140058215005a12cc0f2851b144e038c43c887f10ee2c24432874f14ce290416183c500aa259486e88c7132e054c27081b303aa1f8c3fb811904ce0d8c0228ced0aaa141c03784cc80ab289c43c8b09078a0b0c43b8ad316a6146c07181e50b4a2b14124848d00aa06cc20d8ab30ef90156513887715a621fc533874f10ca22bc4a684e100831f8c0394005801600dc016801d0966079400081c7030a124402088bd131a281c0d984a512b621e443f88770a52053c584886515a629041c0800504aa01540b189d900ea0a7c12e8f8d0ae6055c2b74055838e281c4ff82b70192222a020c01d092200dc0e3800b042a00b40f2851b144e21fc43b8a67148201044b2899721ba054c0d99093011e04641b181c50a0d0106513887715a621fc533851b042a12cc2d2838305f600c402a804100a100c61c1851b0b4a0bec08e8a2710f22c24161887715a621fc533886516a60d3c190803103660984559875b00b6054c1af4055823a44ec4c3835f04c21d6a020c3a7046d00c6457807500a9002e01b8215005a00740f28001039602d4691800b140e24fc01883e513b201ec252895b215227fc43f88770a520bec064886515a62b1424685f5068a06843b340319a4624fc02883e513b1002e01b8d23003a02d40e58215005a12cc0f2851b144e21e458482c300820f1407180311292002c034807b8cde014e32683a318ad002e463884f0002014c82b8a0f001606dc07f4031944e21dc569887f14ce1d3c432887916a6146c0f285a5070610dc17d848d0ece063c182862f09ba2acc25087e100e600c44964041803a00b401b8d23016a014402080ea80d30f944f14035892206141d3842501ae01a401a4041944e21fc533887916a6146c69182690006010203ac2c3069e0c842704055823a1f8c41582ab04c901062488185042a0794059832300aa25041f2818a806f01040168975065225fc001897700020d0c73782fb08fe347445689690e8a05d401b866f074e2f6c49786410c9a018e1f2896e808300b400e81e5094a21e443f887716122d4c427802110ca1d3c5338ad314820b0c57389a3129e146c03183c501c613840208deb130205ac0a990930cea3b8c4d68119086e053c2b240418a36038c25087a709c21f8c25981e50002072c03989ad0e3612d413a849b0e0601042cf857501d206241a440738a3607942d2838305f6123413280ed02a202b42aa82e70a0d018e25288790042268c28d894f10ee2b4c43f8a670966071c4d685a507060bec08e80631bd626040a9814f06be1d6a031c3a70cde071c43c802109d226b41c980f880b7146c0f285a51d9a)) (q (ReplayFast.packedGroup 6 0x2a7409384f702b204840e9812f0b3e1f442d185ad0b561aac0138125073200ac0b881b3007a1b74246829f008e01d44478c11055a1db400483e30bf900f60d98439073216ac2d685a30b3e01343e4889b02360a7c0238075111e222415687eb006b08bc15c876c804f19341d192808047003400d800500020a3c01187d1003e061410a81af025e10ac25981590242074c01783a70922049c0ef852b004e06cc0a780ab024a020c01a803d1136227c584884f10ca0b0c1a78c55062217d42788172807b36a4131875b04fe323419f832f10c208fc225884f09e22b34188403597de33d4289889b085a112c0d1884f084213c418387af2411009e017817101160162011c01b003e008c7b78027057a033c6bb817680471644106401b800a006c092828f00020564089800d0242007c0ef80e5007a049c01a804b025e10e41cc828f0b4a074c0d98153029e020c1d7833d09ba098c028848b0aca008c03a807d111e204c60483b105c6141a028c12f08720a3c2d281d304920a2c003889d047e15fc60484a10502145a025c1711a4602ca01ac215000200140ac85a5025e0e9c2488185006a10ac03f81ae807b00040028159022603940ef801f042a006c092828f0b4a0034090812f05be00f421c804b02e2014421581af000e409407988f5091a1d9c6048d6480970e6414785a503a604bc0d98153029e020c1d7833d09ba098c02a848b0a2215943fd804b00e90156097843907320a3c2d281d304920a2c003889d047e15fc28484ed0fe20afa028c00104d228dc68f8f93218e091406e403d842a000400281590b4a04bc1d38491030a00d421581af09b603cc02e88451136411412f401b800a00043268113001a0a3c0ac812103a604bc1d1801f042a08740ef80e500ae014401e842b035e006c0d9815300aa02f4469401b800200140ac812f051e0034089801f074608740ef8057007a10ac07281af01e6014408f82150b4a05c402f8127003601942168c5519ea4094447848d0ece1e842aa406584d20e8c10e830c80bf0e8c0fe403d96ce00f202bc1f90019015626d85a5085a10fc21e8ca300f20b3c11f84a10f4e042c1fb82ad11e900f63268ca31d8e429200fc0050002083a006c005001a007c12781dd007a049451282cc807b187c128401f800a077400f8125001a00140af402795560914148401f80020014006820f03ba007c1d1866b00020564394812703be14ac1bc864d025e009c1978c570855009e1d1864d0866025200fc00500020a3c1d1866b0c9a315c3e8400d801a05a40068001000a086c10781df051e056408985a5028e0774090812f003e05c40c681b302a60cf412a803d024e009c0d7805501a605247c940558d5628dc0cb823102920aba01ec64d000a04840978325058a01e4763876f085a1afc1a5401f800200140ac85a503ba04bc03d842b03b60a52006c001000a086c1078159022603940ef828f0b4a051c0ee812103a604bc0548d2302e2054c0a7833d04aa098c01e812501060f6c0a985a5001a227444d8c0916123064161834f09ba142400f400d8b4a0df4006853700ea1fe4025c88f1812133201ec001000a056408980e5025e193401e8127022e009c0d786ab00960a3434684f4809719342e1876e807b0e8c0028121015200040ac81d3025e0c943ac8079085a0d2c1198241047e02dc32f832f0ae610ac5d58ef2803f110c2d2801f0afe0ddc197401f89421384276800d0fe2227437c82be803306d411c834a801b0a1c070837d0ac9001600f8019001a0014144863f0e36000424d8f0d01660514149401f800a006400680010e520a2431f871b0936108c6438f1100c229fc0c140198032007c1028005153a02ba00fc019000a003439481e103f2030200cc00d000a006415a808b009500660068005007a006402b8055115a25fc00f894b186e14a443c887f0e8a038c584886512d201bc0f386ab0a663c5417a8fc11ede0baa02ac057003200f402a800500be01dc4a4405f800a000402f801d096e14a4394892d07ca255202fc93107ca261c39483ed130900760d981e50ce601b443c887716122d4c5698a410586002c00e40578032001402f800c803300140068a9d003225b40fc8f1a803300140068a9d003200f402a805713a607e406a40578002001454e81e500ae12dc339887910ee2c245a98ad314820b0c1e2800b00d2007607083810039018e21c839903ca19cc562887910ee20445848ad314820a8403a80e10702159202bc1f9001900660068145014a0154002866b000200bc1d38057013a019425b867310f22c24031897f12ce25bc00c8969030a0a6c32084ef019e3c82031c001001a001401784b70ce621e402a806b004226b4031899680d70154000800d000a0794021866b028a00bc03282a500c601a64c283e1130d019624884530c9a29a43b7403d800a000401e8001000a00340fc8a9d00d5018e0c2802f0cd6088c16d8d77045212dc4774055800a003402a808b00ca24bc456897f129630dc294887910fe2c2443280690e8a038c4b4806f00f6018a037c8ad000239b4845834d1b9610fc1214069805e079a032c005001a022c00b8065000a0034045805500021ca421183a3096e2efc339806110f20604584802105860f1403483ed0002274c45a899b003a01ec24691d705f501a645489491266) (ReplayFast.packedGroup 5 0x2d4c56982c300160c7c4da8571091200dc7668982802700144b5400d801a0004158866f000a26dc00281f11a9a001c64583828023357c7e78324801b00041588001001a01c40028d4d136a004406282fb08fe00ea008c00500023942006c00512a10026725847f09fe000400286fb0a32394417d4007800a00044dd4005801a004400382b5000a022c0044011801a0054002800d03ba001c15a81df00222894009812707b6049200ac007056a00140228008802700340008007056a001430f8d23041d00360068007004a0ad2006c21b000a00041078007056a001469180098022077a003c007000a0004004800d025e0a24353830b0b8a10ac0978bd70241003600480050576003400380150013001c0e38005024204bc00080090c9e1894129827500261c6c218804f1c8e3fdc215830b023e08e400b812508720204220819e802f18fc38d849b0e060004643836905ba178c19281971cc5004e003800904a62e9400b81688013001408980070032071c000800502b20484097804f0cea0c2c21581af004208e426d8845001204941cc84390025002600485190a3a1bec0934019800a044c00381c7025e07742198017024a0e6400c8121025e000400d4019801a005c0b48005000e09bc0e3812f03ba10cc09080a90031005e00b800c803710ac0d7809909b60b4200cc0c31a3d005e00281dd0226001c0e3800102b204bc05a8171002e06bc08181de802f19340198006801b001c0e38005025e077421981211ce20c2a004c667093619d463c8a51035d001e0068007049e086c0458009002e09a404583a3043a2d9c1864009800a001c10d800d049e022c08f8121025e0c2c00481250102006421c802f01650026003821b001a093c045864f0c9a0e8c02d80090786019a004c42307462efc7ea80011f8237b40f583cb0051001e00281df003e0854011801b001a000414781590242074c0978a9d024e14ac0048027024a10e401e802b085606bc0038f19065e4094245848d112221946e590e503420fcc3b384e10366020a015c12f051e2a7409381df0a5610e401e81d3005605c40d9814f010600d4245848d0aca01d4270889110ca372a01ec57f06ea0cba01ac54508720e6427b8007049215fc2c0889d113613c4156881d006900ae0158fdd1f81009e000800502b2077c54e81270a5604bc32683a3084607e4013821d1aee10ac0d7803d03960634023847f005300a45c74047800200140ac812f19ea339c216819d19460a9c15484cb005100f62118d770746087410a8001000a05640978171177e01840c0830d085a0cbc8128cf506e20e42004c005051e000400d8023003e))) (q (q (ReplayFast.packedGroup 4 0xb0c00389b1069e0c84276850d0baa1e3400583531b92043c0df82b30761002e0028d4d0c5e06d44cc81b31306001c4d883e5126a00b40dc4007800a000c05a864d007e270400383a30499001e0008005137639044dc85750261000e0048005000e08ec12980030652071c00080bf136e26ec45989830a36289c0d980e310f201b44088b09058613b43f8800b13620d4c05883e100fa0bf2005c005017e26dc00089bb000e260c28d823b144e21e442780030652008443f8a6716120b0c45981b300da071c07184a10f4e00444dc800b133100462d0857506921c1c0b7400b8cce014a003c007001300140e64007800600040028329017e35344dd89b7144e21e401080b51331000e00281cd000a2704004800b0966004c0068003000e001411d8001136e260c72889b10a360c3c031803080070024002823b001a004c005800103d226dc4dd89831ca2000c28d82fb1372007423f845301960d6409f4009800a270400280bf000a353400980090016086c0028007094a26dc000800510f22c24161887715a621fc533874f10ca010c0e584b3116625444d88011064201d4020802c802300140a54009800a3534326800b000207a41d1800900220122005c005039a002c006c005017d002e00082b1000a353400680131376129443c88771612) (ReplayFast.packedGroup 3 0xf8c4dc89351c760a62008c0051a9a00044dd867310f22c2400589b10042266400883531b9206f462a82330ae626e43558003000a1bd40944011800a35343398879004226640c2800b16a6001c00183a7180241dc1d380fb0bbe09ec2e5400b800a3534000867310f200844cc89bb001600444c1801d07562702008c0051a9a000433988790042266405a89c1039626ec00580e310ee2b4c43f8865161222cc0f2807b1c8226e468d824912a233ec872811d03421cf2005c0051a9a000c3398879004202ac4cc4007800200144dd8d7d000a06cc4c181b5133206dc318862f116600044dd8d4d0ce621e44088b09103a)) (q (ReplayFast.packedGroup 2 0x26ec0018d4d0ce621e458480211332002c0088983000e0d4c00e81bd18aa27042b989b90ba23bca003c0050022260c6a680010ce621e458489bb1166002c4d880750042266443b8a4115a621fc432800700da079400181c7138203841c0800f053e00e42b2825d136a0d1c33583a7153a3e344d785730aea) (ReplayFast.packedGroup 0 0x12004c0068005000226ec6be8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313253 : (runProg 6 (evenMask 217) (s2313253,get4 s2313253 0) p2313253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1395,Z4154,Z1395,Z1395⟩,Z2285,Z2888⟩,⟨⟨Z437,Z3863,Z437,Z437⟩,Z1575,Z2384,(R Z3103 u108 108)⟩,⟨⟨(R u70 Z673 70),(R Z3989 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1849 u108 108),Z2615,Z3260⟩,⟨⟨Z1110,Z4063,Z1110,Z1110⟩,Z2040,Z2768,Z3425⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3737,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1453,Z2323,(R u57 Z2920 57)⟩,⟨⟨(R u107 Z519 107),Z3885,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1626,Z2418,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z717 71),Z4009,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1904 u69 69) u97 97),Z2655,Z3303⟩,⟨⟨Z1170,Z4082,Z1170,Z1170⟩,(R u57 Z2083 57),Z2807,Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3774,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1500,Z2340,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R Z578 u108 108),Z3931,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1730,Z2463,Z3193⟩,⟨⟨Z778,Z4027,Z778,Z778⟩,(R u70 Z1950 70),Z2690,Z3319⟩,⟨⟨(R (R Z1291 u18 18) u58 58),(R Z4101 u32 32),(R (R Z1291 u18 18) u58 58),(R (R Z1291 u18 18) u58 58)⟩,(R Z2167 u108 108),Z2834,Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3827,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1552,Z2363,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3967,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1800,(R (R Z2511 u17 17) u50 50),(R Z3233 u64 64)⟩,⟨⟨(R Z973 u18 18),(R Z4045 u84 84),(R Z973 u18 18),(R Z973 u18 18)⟩,(R u71 Z1997 71),Z2725,Z3376⟩,⟨⟨(R (R Z1369 u83 83) u89 89),Z4121,(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,(R u44 Z2237 44),Z2854,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1411,Z4158,Z1411,Z1411⟩,Z2299,Z2895⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3873,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1581,Z2392,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z679 70),Z3993,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1858,Z2620,Z3291⟩,⟨⟨(R u7 Z1122 7),Z4068,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2049,(R u114 Z2780 114),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3749,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1476 u85 85) u89 89),Z2327,(R u57 Z2924 57)⟩,⟨⟨(R u44 Z540 44),Z3903,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1635,Z2422,(R u121 Z3148 121)⟩,⟨⟨(R u71 Z726 71),Z4013,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u6 Z1915 6),Z2665,Z3307⟩,⟨⟨(R Z1189 u32 32),Z4087,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z2117,Z2813,Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3789,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1517,Z2345,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z590,Z3939,Z590,Z590⟩,(R (R Z1741 u66 66) u97 97),Z2470,Z3200⟩,⟨⟨Z787,Z4031,Z787,Z787⟩,(R u7 Z1962 7),Z2703,Z3328⟩,⟨⟨(R (R Z1295 u18 18) u58 58),Z4107,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,(R u107 Z2209 107),Z2838,Z3574⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3833,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1561,Z2368,(R u121 Z3038 121)⟩,⟨⟨(R u6 Z642 6),Z3975,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u44 Z1817 44),(R u114 (R u82 Z2582 82) 114),Z3237⟩,⟨⟨(R Z977 u18 18),(R Z4049 u90 90),(R Z977 u18 18),(R Z977 u18 18)⟩,(R u71 Z2003 71),(R Z2747 u113 113),Z3384⟩,⟨⟨(R Z1373 u83 83),Z4135,(R Z1373 u83 83),(R Z1373 u83 83)⟩,(R u44 Z2241 44),Z2858,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1425 u84 84) u90 90),Z4162,(R (R Z1425 u84 84) u90 90),(R (R Z1425 u84 84) u90 90)⟩,Z2304,Z2904⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,Z1617,(R u107 Z2409 107),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z694 7),Z3999,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1874 u5 5),(R (R Z2642 u83 83) u113 113),Z3295⟩,⟨⟨(R u7 Z1129 7),Z4073,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2060,(R u114 Z2785 114),Z3469⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3758,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1480 u85 85) u89 89),Z2331,(R u57 Z2928 57)⟩,⟨⟨Z554,Z3911,Z554,Z554⟩,Z1639,Z2432,Z3158⟩,⟨⟨(R u71 Z732 71),Z4017,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u70 Z1935 70),(R u114 Z2675 114),Z3311⟩,⟨⟨(R (R Z1215 u84 84) u86 86),(R Z4091 u32 32),(R (R Z1215 u84 84) u86 86),(R (R Z1215 u84 84) u86 86)⟩,(R Z2142 u58 58),Z2818,Z3534⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3805,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1532 u86 86) u90 90),Z2354,(R u57 Z3000 57)⟩,⟨⟨(R Z602 u5 5),(R Z3947 u90 90),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1752,(R Z2483 u108 108),Z3207⟩,⟨⟨Z905,(R (R Z4035 u32 32) u84 84),Z905,Z905⟩,(R u7 Z1973 7),Z2710,Z3339⟩,⟨⟨Z1334,Z4111,Z1334,Z1334⟩,(R (R u107 Z2218 107) u108 108),Z2843,Z3581⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3840,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1565,Z2374,Z3052⟩,⟨⟨(R u6 Z651 6),(R Z3981 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1829,(R u114 (R u82 Z2586 82) 114),Z3245⟩,⟨⟨(R (R Z1027 u5 5) u17 17),(R Z4054 u90 90),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z2017,(R (R Z2752 u85 85) u113 113),Z3390⟩,⟨⟨Z1378,Z4139,Z1378,Z1378⟩,(R u44 (R Z2247 u43 43) 44),Z2865,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1431,Z4166,Z1431,Z1431⟩,Z2311,Z2909⟩,⟨⟨(R Z499 u43 43),Z3881,(R Z499 u43 43),(R Z499 u43 43)⟩,Z1622,(R u107 Z2413 107),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1892,Z2647,Z3299⟩,⟨⟨(R u71 Z1156 71),(R Z4077 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u57 Z2070 57),Z2793,Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3765,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1488,Z2335,(R u121 Z2933 121)⟩,⟨⟨Z567,Z3921,Z567,Z567⟩,(R u1 Z1659 1),(R u44 Z2440 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z771,Z4021,Z771,Z771⟩,(R u70 Z1944 70),Z2681,Z3315⟩,⟨⟨(R u57 Z1229 57),(R Z4097 u32 32),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2163,Z2823,Z3551⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3817,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1546,Z2359,(R u57 Z3012 57)⟩,⟨⟨Z622,Z3955,Z622,Z622⟩,(R u107 Z1780 107),(R Z2487 u108 108),Z3211⟩,⟨⟨(R Z924 u17 17),(R Z4040 u84 84),(R Z924 u17 17),(R Z924 u17 17)⟩,(R u71 Z1988 71),Z2721,Z3357⟩,⟨⟨Z1346,Z4117,Z1346,Z1346⟩,(R u107 Z2222 107),Z2847,Z3593⟩⟩,⟨⟨⟨Z421,Z3859,Z421,Z421⟩,Z1570,Z2379,(R Z3099 u108 108)⟩,⟨⟨(R u70 Z664 70),Z3985,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1841,Z2595,Z3253⟩,⟨⟨(R u6 Z1071 6),(R Z4059 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2028,Z2757,Z3415⟩,⟨⟨Z1385,Z4144,Z1385,Z1385⟩,Z2278,(R Z2883 u64 64),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1400 u32 32),Z4155,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2287,Z2889⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,Z1576,Z2385,(R Z3104 u108 108)⟩,⟨⟨(R u70 Z674 70),(R Z3990 u32 32),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1850 u108 108),Z2616,Z3261⟩,⟨⟨(R u7 Z1113 7),(R Z4064 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2042,(R Z2776 u50 50),Z3427⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3739,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1454,Z2324,(R u57 Z2921 57)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3886,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1627,(R u107 Z2419 107),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z720 71),Z4010,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1905,Z2656,Z3304⟩,⟨⟨Z1176,Z4084,Z1176,Z1176⟩,(R u121 (R u107 Z2093 107) 121),Z2808,Z3512⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3784,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1502 u32 32),Z2341,(R u121 Z2973 121)⟩,⟨⟨(R Z579 u108 108),Z3933,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u114 Z1731 114),Z2464,Z3194⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,(R u70 Z1951 70),(R Z2698 u84 84),Z3320⟩,⟨⟨(R Z1292 u58 58),Z4102,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2168,Z2835,Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3828,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1553,Z2365,(R u121 Z3029 121)⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,(R u44 Z1801 44),(R u114 Z2579 114),(R Z3234 u64 64)⟩,⟨⟨(R Z974 u18 18),(R Z4046 u84 84),(R Z974 u18 18),(R Z974 u18 18)⟩,(R u71 Z1999 71),Z2726,Z3378⟩,⟨⟨(R (R Z1370 u83 83) u89 89),Z4122,(R (R Z1370 u83 83) u89 89),(R (R Z1370 u83 83) u89 89)⟩,(R u44 Z2238 44),Z2855,Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3690,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,Z2300,Z2901⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3874,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,Z1585,Z2396,(R u57 Z3111 57)⟩,⟨⟨Z682,Z3994,Z682,Z682⟩,Z1860,Z2626,Z3292⟩,⟨⟨(R u7 Z1124 7),Z4069,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2051,Z2781,Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3752,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1477 u89 89),Z2328,(R u57 Z2925 57)⟩,⟨⟨(R u44 Z542 44),(R Z3905 u84 84),(R u44 Z542 44),(R u44 Z542 44)⟩,Z1636,Z2424,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z727 71),Z4014,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u6 Z1920 6),Z2666,Z3308⟩,⟨⟨Z1198,Z4088,Z1198,Z1198⟩,Z2124,Z2814,Z3521⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3792,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1523,Z2346,(R u121 Z2978 121)⟩,⟨⟨Z596,Z3940,Z596,Z596⟩,Z1746,Z2471,Z3204⟩,⟨⟨Z789,(R (R Z4032 u84 84) u90 90),Z789,Z789⟩,(R u7 Z1967 7),Z2704,Z3331⟩,⟨⟨Z1322,Z4108,Z1322,Z1322⟩,(R u107 Z2214 107),Z2839,Z3575⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3835,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1562,Z2369,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u6 Z644 6),Z3977,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u44 Z1819 44),(R u114 (R u82 Z2583 82) 114),Z3239⟩,⟨⟨Z1013,(R (R Z4050 u32 32) u90 90),Z1013,Z1013⟩,(R u71 Z2004 71),(R (R Z2748 u85 85) u113 113),Z3385⟩,⟨⟨(R (R Z1374 u83 83) u89 89),Z4136,(R (R Z1374 u83 83) u89 89),(R (R Z1374 u83 83) u89 89)⟩,(R u44 Z2242 44),Z2859,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1427 u84 84) u90 90),Z4163,(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,Z2305,Z2906⟩,⟨⟨Z480,Z3878,Z480,Z480⟩,Z1619,Z2410,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z697 7),Z4000,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1875 u5 5),(R (R Z2643 u83 83) u113 113),Z3296⟩,⟨⟨(R u7 Z1130 7),Z4074,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2061,Z2787,Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3759,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1481,Z2332,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z555,(R Z3913 u32 32),Z555,Z555⟩,(R u1 Z1647 1),Z2435,Z3178⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,(R u70 Z1938 70),(R u114 Z2676 114),Z3312⟩,⟨⟨(R u57 Z1220 57),(R Z4093 u32 32),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2148,Z2819,Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3806,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1533 u86 86) u90 90),Z2356,(R u57 Z3001 57)⟩,⟨⟨Z609,Z3949,Z609,Z609⟩,(R Z1768 u43 43),(R Z2484 u108 108),Z3208⟩,⟨⟨Z907,(R Z4036 u84 84),Z907,Z907⟩,(R u7 Z1974 7),Z2712,Z3341⟩,⟨⟨Z1339,Z4112,Z1339,Z1339⟩,(R (R u107 Z2219 107) u108 108),Z2844,Z3582⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3841,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1566,Z2376,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z3982 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1831,(R u114 (R u82 Z2587 82) 114),Z3246⟩,⟨⟨(R u6 Z1060 6),(R Z4055 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2019,Z2753,Z3408⟩,⟨⟨Z1379,Z4141,Z1379,Z1379⟩,(R u44 (R Z2248 u43 43) 44),(R Z2880 u64 64),Z3641⟩⟩⟩,⟨⟨⟨⟨Z161,Z3732,Z161,Z161⟩,⟨Z1442,Z4167,Z1442,Z1442⟩,Z2313,Z2910⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,Z1623,(R u107 Z2414 107),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z704 7),Z4006,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1900 u69 69) u97 97),Z2652,Z3300⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4078,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u57 Z2072 57),(R u114 Z2796 114),Z3506⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3767,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1490,Z2336,(R u121 Z2935 121)⟩,⟨⟨(R Z575 u108 108),Z3923,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1661,(R u44 Z2446 44),(R Z3183 u58 58)⟩,⟨⟨Z772,Z4023,Z772,Z772⟩,(R u70 Z1946 70),(R u114 Z2684 114),Z3316⟩,⟨⟨(R u57 Z1232 57),(R Z4098 u32 32),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z2164 u108 108),Z2824,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1547,Z2360,(R u57 Z3014 57)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3957,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u107 Z1789 107),(R u57 Z2499 57),Z3227⟩,⟨⟨Z956,(R Z4042 u84 84),Z956,Z956⟩,(R u71 Z1991 71),Z2722,Z3372⟩,⟨⟨Z1347,Z4118,Z1347,Z1347⟩,(R u44 Z2234 44),Z2849,Z3595⟩⟩,⟨⟨⟨Z424,Z3860,Z424,Z424⟩,Z1571,Z2380,Z3100⟩,⟨⟨(R u70 Z667 70),Z3986,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1846 u108 108),Z2601,Z3257⟩,⟨⟨(R u6 Z1073 6),(R Z4060 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2033,Z2761,Z3417⟩,⟨⟨Z1389,Z4145,Z1389,Z1389⟩,Z2280,(R Z2884 u64 64),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1407,Z4156,Z1407,Z1407⟩,Z2291,Z2890⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,Z1578,Z2386,Z3105⟩,⟨⟨(R u70 Z676 70),Z3991,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1851 u108 108),Z2618,Z3262⟩,⟨⟨(R u7 Z1116 7),Z4065,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2045,(R Z2778 u50 50),Z3437⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3742,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1457,Z2325,(R u57 Z2922 57)⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,Z1628,(R u107 Z2420 107),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z721 71),Z4011,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u6 Z1909 6),Z2657,Z3305⟩,⟨⟨(R Z1184 u32 32),Z4085,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u121 Z2096 121),Z2811,Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3786,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1510,Z2342,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z580,Z3935,Z580,Z580⟩,(R u114 Z1733 114),Z2465,Z3198⟩,⟨⟨Z784,Z4029,Z784,Z784⟩,Z1952,Z2700,Z3321⟩,⟨⟨(R (R Z1293 u18 18) u58 58),Z4104,(R (R Z1293 u18 18) u58 58),(R (R Z1293 u18 18) u58 58)⟩,(R Z2169 u108 108),Z2836,Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3829,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1555 u32 32),Z2366,(R u121 Z3036 121)⟩,⟨⟨(R u6 Z638 6),Z3971,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u44 Z1804 44),(R u114 (R u82 Z2580 82) 114),(R Z3235 u64 64)⟩,⟨⟨(R Z975 u18 18),(R Z4047 u84 84),(R Z975 u18 18),(R Z975 u18 18)⟩,(R u71 Z2000 71),Z2728,Z3380⟩,⟨⟨(R Z1371 u89 89),Z4132,(R Z1371 u89 89),(R Z1371 u89 89)⟩,(R u44 Z2239 44),Z2856,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3696,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1422 u84 84) u90 90),Z4160,(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,Z2301,Z2902⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3875,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1615,Z2398,(R u57 Z3112 57)⟩,⟨⟨Z686,Z3997,Z686,Z686⟩,Z1866,Z2628,Z3293⟩,⟨⟨(R u7 Z1126 7),Z4071,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2054,Z2782,Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3756,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1478 u85 85),Z2329,(R u57 Z2926 57)⟩,⟨⟨(R u44 Z543 44),(R Z3907 u90 90),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1637,(R u107 Z2425 107),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z729 71),(R Z4015 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u6 Z1921 6),Z2667,Z3309⟩,⟨⟨(R (R Z1210 u84 84) u86 86),Z4089,(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,(R u44 Z2130 44),Z2815,Z3522⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3801,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1528 u86 86) u90 90),Z2348,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,Z1747,Z2475,Z3205⟩,⟨⟨Z790,(R Z4033 u84 84),Z790,Z790⟩,(R u7 Z1968 7),Z2706,Z3333⟩,⟨⟨Z1327,Z4109,Z1327,Z1327⟩,(R u107 Z2215 107),Z2840,Z3577⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3837,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1563,Z2371,(R u121 Z3040 121)⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1822,(R u114 Z2584 114),Z3241⟩,⟨⟨Z1019,(R Z4051 u90 90),Z1019,Z1019⟩,Z2005,(R (R Z2749 u85 85) u113 113),Z3386⟩,⟨⟨Z1375,Z4137,Z1375,Z1375⟩,(R u44 Z2243 44),Z2860,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,Z2306,Z2907⟩,⟨⟨(R Z496 u43 43),Z3879,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1620,Z2411,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1880,(R (R Z2644 u83 83) u113 113),Z3297⟩,⟨⟨(R u71 Z1144 71),Z4075,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2063,(R u114 Z2790 114),Z3472⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z3762,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,Z1486,Z2333,(R u121 Z2930 121)⟩,⟨⟨Z559,Z3915,Z559,Z559⟩,(R u1 Z1653 1),(R u44 Z2436 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z739,(R Z4019 u32 32),Z739,Z739⟩,(R u70 Z1940 70),Z2678,Z3313⟩,⟨⟨(R u57 Z1223 57),(R Z4094 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2152,Z2820,Z3546⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3810,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1534,Z2357,(R u57 Z3003 57)⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,(R u107 Z1777 107),Z2485,Z3209⟩,⟨⟨Z916,(R Z4037 u84 84),Z916,Z916⟩,(R u7 Z1976 7),Z2713,Z3351⟩,⟨⟨Z1344,Z4114,Z1344,Z1344⟩,(R (R u107 Z2220 107) u108 108),Z2845,Z3589⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3854,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1567,Z2377,Z3083⟩,⟨⟨Z656,(R Z3983 u90 90),Z656,Z656⟩,Z1832,(R u114 (R Z2588 u113 113) 114),Z3247⟩,⟨⟨(R u6 Z1065 6),(R Z4057 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z2023,Z2755,Z3410⟩,⟨⟨Z1383,Z4142,Z1383,Z1383⟩,Z2276,(R Z2881 u64 64),Z3642⟩⟩⟩,⟨⟨⟨⟨Z163,Z3733,Z163,Z163⟩,Z1450,Z2317,Z2911⟩,⟨⟨(R u107 Z507 107),Z3883,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1624,(R u107 Z2415 107),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z706 7),Z4007,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1901 u69 69) u97 97),Z2653,Z3301⟩,⟨⟨Z1163,Z4079,Z1163,Z1163⟩,(R u57 Z2074 57),(R Z2803 u86 86),Z3508⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3771,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1491,Z2337,(R u121 Z2937 121)⟩,⟨⟨(R Z576 u108 108),Z3927,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1693,(R u44 Z2448 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z775,Z4024,Z775,Z775⟩,(R u70 Z1947 70),(R u114 Z2685 114),Z3317⟩,⟨⟨(R u57 Z1235 57),(R Z4099 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z2165 u108 108),Z2829,Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3825,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1549,Z2361,(R u121 Z3026 121)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3961,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R (R Z1795 u67 67) u97 97),(R u57 Z2502 57),Z3231⟩,⟨⟨Z969,(R Z4043 u84 84),Z969,Z969⟩,(R u71 Z1993 71),Z2723,Z3373⟩,⟨⟨Z1348,Z4119,Z1348,Z1348⟩,(R u44 Z2235 44),Z2850,Z3596⟩⟩,⟨⟨⟨Z431,Z3861,Z431,Z431⟩,Z1572,Z2381,(R Z3101 u108 108)⟩,⟨⟨(R u70 Z668 70),Z3987,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1847 u108 108),Z2606,Z3258⟩,⟨⟨(R u6 Z1077 6),(R Z4061 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z2034,Z2762,Z3422⟩,⟨⟨Z1390,Z4146,Z1390,Z1390⟩,Z2281,(R Z2885 u64 64),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1408,Z4157,Z1408,Z1408⟩,Z2297,Z2893⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,Z1579,Z2390,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z677 70),Z3992,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1852,Z2619,Z3263⟩,⟨⟨(R u7 Z1118 7),Z4066,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2048,(R Z2779 u50 50),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3746,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1475 u85 85) u89 89),Z2326,(R u57 Z2923 57)⟩,⟨⟨(R u44 Z537 44),Z3900,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1634,(R u107 Z2421 107),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z723 71),Z4012,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u6 Z1914 6),Z2664,Z3306⟩,⟨⟨(R Z1187 u32 32),Z4086,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u121 (R u107 Z2102 107) 121),Z2812,Z3517⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3787,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1511,Z2343,(R u121 Z2975 121)⟩,⟨⟨Z587,Z3937,Z587,Z587⟩,(R u114 Z1736 114),Z2469,Z3199⟩,⟨⟨Z786,Z4030,Z786,Z786⟩,Z1958,Z2701,Z3327⟩,⟨⟨(R (R Z1294 u18 18) u58 58),Z4105,(R (R Z1294 u18 18) u58 58),(R (R Z1294 u18 18) u58 58)⟩,(R u107 Z2207 107),Z2837,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3830,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1558 u32 32),Z2367,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1806,(R u114 Z2581 114),(R Z3236 u64 64)⟩,⟨⟨Z976,(R Z4048 u90 90),Z976,Z976⟩,(R u71 Z2002 71),Z2729,Z3382⟩,⟨⟨(R (R Z1372 u83 83) u89 89),Z4134,(R (R Z1372 u83 83) u89 89),(R (R Z1372 u83 83) u89 89)⟩,(R u44 Z2240 44),Z2857,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3707,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1423 u84 84) u90 90),Z4161,(R (R Z1423 u84 84) u90 90),(R (R Z1423 u84 84) u90 90)⟩,Z2302,Z2903⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1616,(R Z2404 u43 43),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z691 7),Z3998,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1869,(R Z2641 u113 113),Z3294⟩,⟨⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2059,(R u114 Z2784 114),Z3456⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3757,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1479 u85 85) u89 89),Z2330,(R u57 Z2927 57)⟩,⟨⟨Z548,Z3909,Z548,Z548⟩,Z1638,(R u107 Z2427 107),Z3155⟩,⟨⟨(R u71 Z730 71),(R Z4016 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u6 Z1925 6),(R u114 Z2674 114),Z3310⟩,⟨⟨(R (R Z1212 u84 84) u86 86),(R Z4090 u32 32),(R (R Z1212 u84 84) u86 86),(R (R Z1212 u84 84) u86 86)⟩,(R u44 Z2132 44),Z2817,Z3524⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1529 u86 86) u90 90),Z2351,Z2999⟩,⟨⟨(R Z601 u5 5),(R Z3945 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1749,(R Z2482 u108 108),Z3206⟩,⟨⟨Z903,(R Z4034 u84 84),Z903,Z903⟩,(R u7 Z1971 7),Z2707,Z3335⟩,⟨⟨Z1333,Z4110,Z1333,Z1333⟩,(R (R u107 Z2217 107) u108 108),Z2841,Z3579⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3839,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1564,Z2372,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u6 Z650 6),Z3980,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1826,(R u114 (R u82 Z2585 82) 114),Z3244⟩,⟨⟨(R (R Z1025 u5 5) u17 17),(R Z4052 u90 90),(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z2011,(R (R Z2751 u85 85) u113 113),Z3388⟩,⟨⟨Z1377,Z4138,Z1377,Z1377⟩,(R u44 (R Z2245 u43 43) 44),Z2863,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1430,Z4165,Z1430,Z1430⟩,Z2309,Z2908⟩,⟨⟨(R Z498 u43 43),Z3880,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1621,Z2412,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z701 7),Z4004,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1886,(R (R Z2646 u83 83) u113 113),Z3298⟩,⟨⟨(R u71 Z1146 71),Z4076,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2064,(R u114 Z2791 114),Z3501⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1487,Z2334,(R u121 Z2931 121)⟩,⟨⟨Z565,Z3917,Z565,Z565⟩,(R u1 Z1658 1),Z2437,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z760 u32 32),Z4020,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u70 Z1941 70),Z2679,Z3314⟩,⟨⟨(R u57 Z1226 57),(R Z4096 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2161,Z2821,Z3550⟩⟩,⟨⟨⟨Z315,Z3816,Z315,Z315⟩,Z1545,Z2358,(R u57 Z3010 57)⟩,⟨⟨Z616,(R Z3953 u32 32),Z616,Z616⟩,Z1778,(R Z2486 u108 108),Z3210⟩,⟨⟨(R Z919 u17 17),(R Z4039 u84 84),(R Z919 u17 17),(R Z919 u17 17)⟩,(R u7 Z1978 7),Z2719,Z3353⟩,⟨⟨Z1345,Z4115,Z1345,Z1345⟩,(R (R u107 Z2221 107) u108 108),Z2846,Z3591⟩⟩,⟨⟨⟨Z391,Z3858,Z391,Z391⟩,Z1569,Z2378,Z3096⟩,⟨⟨(R u70 Z661 70),(R Z3984 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1835,Z2594,Z3251⟩,⟨⟨(R u6 Z1067 6),(R Z4058 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2025,Z2756,Z3413⟩,⟨⟨Z1384,Z4143,Z1384,Z1384⟩,Z2277,Z2882,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3735,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1451,Z2320,(R u57 Z2919 57)⟩,⟨⟨(R u107 Z510 107),Z3884,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1625,Z2416,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z714 71),Z4008,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1903 u69 69) u97 97),Z2654,Z3302⟩,⟨⟨Z1164,Z4081,Z1164,Z1164⟩,(R u57 Z2081 57),Z2806,Z3509⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3773,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1499,Z2339,(R u121 Z2940 121)⟩,⟨⟨(R Z577 u108 108),Z3929,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1716 u50 50),(R Z2459 u64 64),Z3192⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,(R u70 Z1949 70),(R u114 Z2687 114),Z3318⟩,⟨⟨Z1275,(R Z4100 u32 32),Z1275,Z1275⟩,(R Z2166 u108 108),Z2833,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3826,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1550,Z2362,(R u121 Z3027 121)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3963,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1799,(R u57 Z2505 57),(R Z3232 u64 64)⟩,⟨⟨(R Z972 u18 18),(R Z4044 u84 84),(R Z972 u18 18),(R Z972 u18 18)⟩,(R u71 Z1994 71),Z2724,Z3375⟩,⟨⟨Z1354,Z4120,Z1354,Z1354⟩,(R u44 Z2236 44),Z2853,Z3602⟩⟩,⟨⟨⟨Z433,Z3862,Z433,Z433⟩,Z1573,Z2382,(R Z3102 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3988,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1848,Z2607,Z3259⟩,⟨⟨(R Z1079 u18 18),(R Z4062 u90 90),(R Z1079 u18 18),(R Z1079 u18 18)⟩,Z2038,Z2767,Z3424⟩,⟨⟨Z1391,Z4153,Z1391,Z1391⟩,Z2283,Z2887,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313253 ok2313253)
