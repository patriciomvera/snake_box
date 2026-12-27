import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2475460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424553) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 1468216364241534982) (lf 15973810374)) (node (node (lf 1695903) (lf 3490145) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 5436465227) (lf 62129856929839)) (node (node (lf 101715631349897) (lf 13422862408) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719541) (lf 8120901705) (lf 2039929)) (node (node (lf 53330676293663) (lf 16912621692) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 69825364451407) (lf 141303956119745))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107132035271) (lf 1925227)) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 16040714439) (lf 140203907735727)) (node (node (lf 120407060603027) (lf 10201653272) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 136903761928345) (lf 208915598770268)) (node (node (lf 123708011454617) (lf 100066832859176) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128654538801323) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 1414163271698956314) (lf 1810525) (lf 1720444884563640414)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 141300197744801) (lf 141302345490653) (lf 3260687))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 6241787981) (lf 8389500973)) (node (node (lf 100615985488019) (lf 1089543) (lf 100615985488019) (lf 100615985488019)) (lf 12148056213) (lf 1531272257321074708) (lf 9445818464106941382832)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 123709890977997) (lf 141304359002337)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 9445746396616225063072) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 136354475212896) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 13893181639) (lf 15973531814)) (node (node (lf 270353) (lf 3424613) (lf 270353) (lf 270353)) (lf 12819226795) (lf 7449731147) (lf 69826438324271)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719529) (lf 53332287234073) (lf 8121139288)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 123710025195727) (lf 9482770506746634698944))) (node (node (node (lf 1613957) (lf 3522871) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 61030076801099)) (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 53331750412361) (lf 140203773485263)) (node (node (lf 1286173) (lf 12080701492) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 8265006124671490523280) (lf 123156577386536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1144019871287656622) (lf 53332690051161) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234859) (lf 120410416439491) (lf 7584194667)) (node (node (lf 810733705035423876) (lf 3441021) (lf 810733705035423876) (lf 810733705035423876)) (lf 3691405347) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 4362575917) (lf 6241869901) (lf 14093884494345342271550)) (node (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545776) (lf 141302345490593) (lf 3227925))) (node (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (lf 15906349229) (lf 14027432139) (lf 139104127639757)) (node (node (lf 6715326495144419672198) (lf 1187973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578662) (lf 14967054487) (lf 974899)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 139103053766813) (lf 141304358969537)) (node (node (lf 10846928735012479320070) (lf 139650862661696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 42336097181763) (lf 7181459523) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 136355146301546) (lf 128104447402149) (lf 128104447402149)) (lf 1695943) (lf 16712016073)) (node (node (lf 1319057) (lf 3359083) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 14027448523) (lf 16175194347)) (node (node (lf 1269787) (lf 16107217008) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 16711950553) (lf 17249018041)) (node (node (lf 106113677910173) (lf 119856968712216) (lf 106113677910173) (lf 106113677910173)) (lf 8523341871) (lf 17114603743) (lf 3195139))) (node (node (node (lf 581639) (lf 3473723) (lf 581639) (lf 581639)) (lf 7181017131) (lf 1663051) (lf 13355938164705535475754)) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 6241361947) (lf 12886007872) (lf 6241361947) (lf 6241361947)) (lf 4094058539) (lf 12765570287955625000986) (lf 141304224653533)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 1581121) (lf 53332689952801) (lf 3195149))) (node (node (node (lf 368669) (lf 3490121) (lf 368669) (lf 368669)) (lf 7315234853) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 10256524826167014998022) (lf 3359103) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482805) (lf 679955) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 17046757502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074909) (lf 68725718605853) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 128655075131446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602263833815416992) (lf 123709890896033) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3359067) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 10330573015638421454868) (lf 11275378728) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105015777091751) (lf 14899937430) (lf 1666396739890462770)) (node (node (lf 14966579355) (lf 15033573472) (lf 14966579355) (lf 14966579355)) (lf 864795044384964764) (lf 1135028616763637916) (lf 141304224751857)) (node (node (lf 100617059377319) (lf 131954818023496) (lf 100617059377319) (lf 100617059377319)) (lf 5167980613) (lf 195720318304324) (lf 3457315)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 138554572243056) (lf 101716705222821) (lf 101716705222821)) (lf 12101460469257547055112) (lf 136905372803241)) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 13893198023) (lf 17114734831)) (node (node (lf 6107127827) (lf 16912523388) (lf 6107127827) (lf 6107127827)) (lf 136902151184565) (lf 16711884953) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 136349643374616) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372719) (lf 14967070927) (lf 3293443))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 83417800140907063963435012) (lf 3539315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 101553901350691461298487312) (lf 62129856716849)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 4228210715) (lf 999920078253801626) (lf 2089087)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3326221))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 5436448843) (lf 7584194605)) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (lf 1387137825643986964) (lf 6241853461) (lf 9445818464107210014928)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 68725987057741) (lf 1153061708313116862)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 8302034753247350751392) (lf 3522841))) (node (node (node (lf 1302663) (lf 3342687) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15906480325) (lf 1135039063399170220)) (node (node (lf 101715631349911) (lf 12214902838) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168982) (lf 1777753) (lf 16913465524)) (node (node (lf 8191210140627843104918) (lf 16107315312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 69825498701915) (lf 141304224686273)) (node (node (lf 12282290339) (lf 123159932829786) (lf 12282290339) (lf 12282290339)) (lf 112163408068740) (lf 195720318058532) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920688686960707141640) (lf 139652607492186) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13490512067) (lf 15973810342)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 5436465223) (lf 69826572574799)) (node (node (lf 119309428072601) (lf 14630469637) (lf 119309428072601) (lf 119309428072601)) (lf 101717107974313) (lf 5973286937) (lf 8121139288)) (node (node (lf 35736342732825) (lf 17046683665) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 69825364451359) (lf 141303419248833))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 128107132035209) (lf 61030211084331)) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 16040845519) (lf 17114718443)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 1117015867454455960) (lf 208915598770236)) (node (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551833775) (lf 17114587343) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 702645114753925252) (lf 3375485) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187619) (lf 132506252353737) (lf 1657386792661942320)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 1414164371210584090) (lf 6510321755) (lf 1720444884563640382)) (node (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 106115557171377) (lf 123710025212065) (lf 3293455))) (node (node (node (lf 1679533) (lf 3342673) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 7315529805) (lf 139104396091627)) (node (node (lf 10671546515) (lf 1106053) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 1531274456344330260) (lf 9445818463007429755056)) (node (node (lf 6375596055) (lf 12885426193) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 30239321546787) (lf 131954281152576) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 876643) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 138553498501216) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1646791) (lf 16712081641)) (node (node (lf 401425) (lf 3457381) (lf 401425) (lf 401425)) (lf 16040452267) (lf 7449731143) (lf 13503521126143666798638)) (node (node (lf 7969822186296669536392) (lf 15704342533) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 66526963769369) (lf 991320)) (node (node (lf 87045020344130017658339344) (lf 100065759117336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4228309039) (lf 140202833862875) (lf 9482761497348356702400))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 61030076801067)) (node (node (lf 1677893651) (lf 3457393) (lf 1677893651) (lf 1677893651)) (lf 106114751783081) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 2214830107) (lf 12214255623) (lf 2214830107) (lf 2214830107)) (lf 9150449853405299277976) (lf 52232909905995) (lf 1711436585126035516)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 1144019871287656606) (lf 53332690051153) (lf 3178761))) (node (node (node (lf 237585) (lf 3408201) (lf 237585) (lf 237585)) (lf 3288703013) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 8855446076609906933904) (lf 132507192107185)) (node (node (lf 12684861589) (lf 16912449543) (lf 12684861589) (lf 12684861589)) (lf 4362575901) (lf 8389369947) (lf 141304358887647)) (node (node (lf 3020234789) (lf 109963377180726) (lf 3020234789) (lf 3020234789)) (lf 9445602264933595545760) (lf 123709890961617) (lf 3211543))) (node (node (node (lf 647185) (lf 3473749) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 13758980293) (lf 139104127639725)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 11437512784544503578646) (lf 14564253847) (lf 811091)) (node (node (lf 14966595743) (lf 14630469649) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 139103322218701) (lf 141304358904033)) (node (node (lf 96218610196643) (lf 119860189937736) (lf 96218610196643) (lf 96218610196643)) (lf 4899512387) (lf 7315677253) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 138554169589866) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 16712016041)) (node (node (lf 1450129) (lf 3391851) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 14027448519) (lf 140203907735787)) (node (node (lf 1946378259) (lf 16643981317) (lf 1946378259) (lf 1946378259)) (lf 136901614297241) (lf 15101272217) (lf 16712016089)) (node (node (lf 123705863954589) (lf 123155503644696) (lf 123705863954589) (lf 123705863954589)) (lf 8523341855) (lf 15101321375) (lf 3219847))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (lf 7181033515) (lf 58829979623499) (lf 13355929156955920744490)) (node (node (lf 1946361877) (lf 3424627) (lf 1946361877) (lf 1946361877)) (lf 132503030833321) (lf 62128917192777) (lf 1974385)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 4094058523) (lf 12765570287955624935450) (lf 16980484317)) (node (node (lf 6644080675) (lf 139649252048936) (lf 6644080675) (lf 6644080675)) (lf 1441187619047702576) (lf 53332555735073) (lf 3244301))) (node (node (node (lf 630813) (lf 3539273) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 10256632915856606773254) (lf 3383707) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 29140480991253) (lf 5973368853) (lf 132507057856689)) (node (node (lf 1302559) (lf 10200743953) (lf 1302559) (lf 1302559)) (lf 8389107765) (lf 6510321741) (lf 140754603065566)) (node (node (lf 95119098552483) (lf 131953610063926) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 141302345474209) (lf 3408153))) (node (node (node (lf 1302673) (lf 3391835) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 14832771277) (lf 1135039063399415980)) (node (node (lf 10330573011789929414664) (lf 12080021509) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101717107859607) (lf 14497136790) (lf 2072825)) (node (node (lf 12819095703) (lf 15704342545) (lf 12819095703) (lf 12819095703)) (lf 1135012671898615964) (lf 1135030266232406172) (lf 141304224751841)) (node (node (lf 11745435815) (lf 136352864600136) (lf 11745435815) (lf 11745435815)) (lf 5167980613) (lf 195720318304292) (lf 3227941)))) (node (node (node (node (lf 73733) (lf 3473717) (lf 73733) (lf 73733)) (node (lf 97318121808009) (lf 139654083887216) (lf 97318121808009) (lf 97318121808009)) (lf 12101460473106039095304) (lf 132506789159081)) (node (node (lf 1812111379) (lf 3539307) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 14966972619) (lf 16175194319)) (node (node (lf 10404368998033204142098) (lf 17046683653) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 136904298930377) (lf 141303956054201)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372703) (lf 17114587355) (lf 3326211))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 132505178595529) (lf 1657386792662171728)) (node (node (lf 85837127663781805736280084) (lf 15033171975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881738282) (lf 122060556427418) (lf 69826975227999)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 1441187618913386528) (lf 12986944728738332016672) (lf 3162383))) (node (node (node (lf 1286277) (lf 3457357) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 5167996997) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 5973254165) (lf 9445818464107210014896)) (node (node (lf 6375612447) (lf 12080021521) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 68725987057693) (lf 140203706269886)) (node (node (lf 6641602578041397330052) (lf 109964048269376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570650179) (lf 9445746397716005191840) (lf 3162395))) (node (node (node (lf 1433735) (lf 3375457) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 15906611405) (lf 1957999)) (node (node (lf 119307817394327) (lf 12885426181) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 6510288969) (lf 8523817079)) (node (node (lf 1318945) (lf 16643981329) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 53332690034719) (lf 141304224555201)) (node (node (lf 12282355879) (lf 128657491050586) (lf 12282355879) (lf 12282355879)) (lf 112163609419908) (lf 16040927399) (lf 3309863))))) (node (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508196) (lf 128657893703776) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 13490512067) (lf 15570878630)) (node (node (lf 927837191354318982) (lf 3375461) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 6376005711) (lf 69826572574767)) (node (node (lf 6789122479188201341064) (lf 14630821978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 8120901657) (lf 991350)) (node (node (lf 53328528777241) (lf 17046839422) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 12913153249393756454942) (lf 9482770506747171700960))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 59930565173323)) (node (node (lf 84672462880915) (lf 3375473) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 8781650092566125297862) (lf 16040943823)) (node (node (lf 86871888846994) (lf 11275395112) (lf 86871888846994) (lf 86871888846994)) (lf 136902151184537) (lf 1794139) (lf 208915598639164)) (node (node (lf 8264866511433774596240) (lf 109962437656616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 17114587295) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703019) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 810731505810817156) (lf 3391869) (lf 810731505810817156) (lf 810731505810817156)) (lf 3557187603) (lf 8265082710607389065360) (lf 1657386792527724592)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 68725987057755) (lf 1720444884563509310)) (node (node (lf 2751766563) (lf 138550545711156) (lf 2751766563) (lf 2751766563)) (lf 106115557105825) (lf 123710025179345) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3375445) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 7315628109) (lf 132507057873101)) (node (node (lf 12282159251) (lf 1187845) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 1531274456746983444) (lf 974947)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 123709890977949) (lf 141304358969585)) (node (node (lf 30239724216359) (lf 136352327729216) (lf 30239724216359) (lf 30239724216359)) (lf 111063963566275) (lf 811075) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 139653010145376) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 13893165251) (lf 16175145161)) (node (node (lf 663569) (lf 3506533) (lf 663569) (lf 663569)) (lf 12819226791) (lf 7449862223) (lf 13503584177088541343790)) (node (node (lf 7969822190145161576584) (lf 15704563818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184567) (lf 66526426767385) (lf 17249018089)) (node (node (lf 87046200935750735069642768) (lf 105563317338136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309023) (lf 123710025195679) (lf 3162371))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (lf 1400875) (lf 8560262142083443769480) (lf 61030076604459)) (node (node (lf 1946329107) (lf 3482023) (lf 1946329107) (lf 1946329107)) (lf 132503030849705) (lf 53331750395977) (lf 17114718415)) (node (node (lf 1946378261) (lf 12214919222) (lf 1946378261) (lf 1946378261)) (lf 4228358187) (lf 52232909905947) (lf 17249050861)) (node (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 1144019871287591070) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 368657) (lf 3424585) (lf 368657) (lf 368657)) (lf 7315267629) (lf 129207314800843) (lf 62129722712109)) (node (node (lf 30238247673875) (lf 3506557) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 745555) (lf 132507192074417)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 8389140541) (lf 6241869853) (lf 141304358887615)) (node (node (lf 3557105701) (lf 119858981978166) (lf 3557105701) (lf 3557105701)) (lf 9445602264933595480224) (lf 141302345474265) (lf 3227927))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (lf 1433647) (lf 14832738507) (lf 139104396091597)) (node (node (lf 18143619768341) (lf 10201636888) (lf 18143619768341) (lf 18143619768341)) (lf 11437512780695877238806) (lf 14966907031) (lf 811059)) (node (node (lf 10671579287) (lf 14630920282) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 139103322218653) (lf 141304358904001)) (node (node (lf 100616656707747) (lf 123158724870216) (lf 100616656707747) (lf 100616656707747)) (lf 5167947843) (lf 7315677221) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 139653681234026) (lf 128104984289447) (lf 128104984289447)) (lf 12101460473106039095364) (lf 15638012073)) (node (node (lf 1712273) (lf 3441003) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 14966989007) (lf 132507192090831)) (node (node (lf 6107144219) (lf 16644087928) (lf 6107144219) (lf 6107144219)) (lf 106115288703145) (lf 16711885001) (lf 16712016057)) (node (node (lf 106113677910169) (lf 128653061865496) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 140202833862863) (lf 3227907))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (lf 7181000739) (lf 58829979639883) (lf 13355938164155175485482)) (node (node (lf 3556974613) (lf 3473779) (lf 3556974613) (lf 3556974613)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 4093911069) (lf 13422878792) (lf 4093911069) (lf 4093911069)) (lf 4093992987) (lf 121510733373595) (lf 16980484285)) (node (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (lf 1441187619047702560) (lf 12986944728738600517712) (lf 3260685))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 1053962173263995074) (lf 8389533805)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125476) (lf 6241804309) (lf 132507057660081)) (node (node (lf 2214846491) (lf 10201735192) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 8389402717) (lf 140754603065534)) (node (node (lf 99517145063587) (lf 136351656640566) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 123709622460577) (lf 3424537))) (node (node (node (lf 1433745) (lf 3440987) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 15906513101) (lf 1080994218401956012)) (node (node (lf 10330573015638421454856) (lf 12080685108) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015642742935) (lf 122060287819926) (lf 2039989)) (node (node (lf 14966579351) (lf 15704662122) (lf 14966579351) (lf 14966579351)) (lf 1135011022027194524) (lf 1826911) (lf 141304224751809)) (node (node (lf 12282306727) (lf 138551887888456) (lf 12282306727) (lf 12282306727)) (lf 598085) (lf 195719646969892) (lf 3326245)))) (node (node (node (node (lf 172037) (lf 3506485) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 12101460473106039078920) (lf 136904835670185)) (node (node (lf 1812127763) (lf 3162479) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 16040714443) (lf 16175194287)) (node (node (lf 87421711769747) (lf 17046741118) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280873) (lf 123709622395033) (lf 1153058409375531192)) (node (node (lf 123705863938201) (lf 139648178307096) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117047) (lf 14967070879) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 12175328519691929477186) (lf 130857723322570)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 132506252353743) (lf 1657386792662171696)) (node (node (lf 10805813403) (lf 15033491552) (lf 10805813403) (lf 10805813403)) (lf 1414164371881738266) (lf 120960977551514) (lf 69826975096895)) (node (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 12986944727638820388896) (lf 3211535))) (node (node (node (lf 1679493) (lf 3539279) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 6241755211) (lf 68727060930605)) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (lf 1387141674136010772) (lf 1531274456747098180) (lf 8892402629997261095088)) (node (node (lf 2080595991) (lf 12080783412) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 8389369933) (lf 141304359002361)) (node (node (lf 774711505958748292) (lf 119859653066816) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644392003) (lf 9445746397716005126304) (lf 3195163))) (node (node (node (lf 1695879) (lf 3408225) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 88520954912905) (lf 12885991488) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552431766) (lf 8120967257) (lf 8121147447)) (node (node (lf 35736342749209) (lf 16644186232) (lf 35736342749209) (lf 35736342749209)) (lf 4362592287) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 6715398561535624495238) (lf 131956025983066) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 15637995687) (lf 3375401))))) (node (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 10920688686960707141640) (lf 131956428636256) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13893181639) (lf 130857454583974)) (node (node (lf 139273) (lf 3391845) (lf 139273) (lf 139273)) (lf 11745452199) (lf 7449747535) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 15033171973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297269) (lf 66526963769417) (lf 8121139288)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 15101321435) (lf 9482770506747171569856))) (node (node (node (lf 1351813) (lf 3473719) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 59930565173291)) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 1712209) (lf 16040943791)) (node (node (lf 119857371906203) (lf 12080021511) (lf 119857371906203) (lf 119857371906203)) (lf 136901614182553) (lf 52233044189259) (lf 1711436585126035516)) (node (node (lf 8265006124671624773776) (lf 119858042454056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864796144030826654) (lf 1843297) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3342663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 129207314784459) (lf 1941613)) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (lf 450611) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 4362575925) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 3557072931) (lf 139650057355316) (lf 3557072931) (lf 3557072931)) (lf 7121298999747529801888) (lf 123710025113761) (lf 3522835))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (lf 15906218149) (lf 100344827939109294114947140) (lf 132507057873069)) (node (node (lf 12282224791) (lf 1089553) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 14967054535) (lf 974931)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 139103053766861) (lf 141304358969569)) (node (node (lf 10846892702916925472774) (lf 138551351017536) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 811043) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 131957099724906) (lf 97318121824421) (lf 97318121824421)) (lf 1630403) (lf 16175145129)) (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 100949364644900102929465414) (lf 13503584176538449985582)) (node (node (lf 7969822190145161560200) (lf 16107044869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 15101272265) (lf 17249018073)) (node (node (lf 87046201075363972919820304) (lf 109961363914776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8523341879) (lf 15101321423) (lf 3187075))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (lf 3020251171) (lf 8560262142083443753096) (lf 13355938164705535475786)) (node (node (lf 3556941843) (lf 3359091) (lf 3556941843) (lf 3556941843)) (lf 132504104607919) (lf 62127843418185) (lf 17114718383)) (node (node (lf 4093878299) (lf 12885426183) (lf 4093878299) (lf 4093878299)) (lf 4228358171) (lf 12765570287955625001034) (lf 17249050845)) (node (node (lf 2885984291) (lf 136350717116456) (lf 2885984291) (lf 2885984291)) (lf 1144019320927797406) (lf 53332690018337) (lf 3178765))) (node (node (node (lf 630801) (lf 3457353) (lf 630801) (lf 630801)) (lf 4094009381) (lf 129207314768067) (lf 8389501035)) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 680003) (lf 141303419363505)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 4094074925) (lf 68725718605901) (lf 141304358756543)) (node (node (lf 3557138469) (lf 123157516910646) (lf 3557138469) (lf 3557138469)) (lf 9445602264933327044768) (lf 123709890961569) (lf 3277079))) (node (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (lf 3288719403) (lf 15906480331) (lf 139104396091565)) (node (node (lf 48929945346069) (lf 11274616837) (lf 48929945346069) (lf 48929945346069)) (lf 93696104730988573316399126) (lf 14899937478) (lf 679987)) (node (node (lf 12819095707) (lf 15033171985) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 1008927827197264028) (lf 141304358772929)) (node (node (lf 11342766243) (lf 128656283091016) (lf 11342766243) (lf 11342766243)) (lf 565315) (lf 7315431461) (lf 3359011)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402121) (lf 136355548954736) (lf 128104447402121) (lf 128104447402121)) (lf 12101424440460528091144) (lf 136905372803273)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 16040730831) (lf 132507192090799)) (node (node (lf 6107160603) (lf 16912449541) (lf 6107160603) (lf 6107160603)) (lf 106115288703129) (lf 14564270233) (lf 16711884985)) (node (node (lf 123705863954585) (lf 131951596797976) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 140202833862815) (lf 3260675))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 3557007381) (lf 3506547) (lf 3557007381) (lf 3557007381)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 6241394717) (lf 14630469639) (lf 6241394717) (lf 6241394717)) (lf 4228276251) (lf 122060556427466) (lf 1153060608667254972)) (node (node (lf 87650737709102135901454371) (lf 105565196386356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11806208975238779502624) (lf 12986944728738600517664) (lf 3293453))) (node (node (node (lf 1286289) (lf 3195211) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 1679437) (lf 7584194637)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125460) (lf 5570600981) (lf 132506789224625)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 8389107741) (lf 6510321693) (lf 140754602934462)) (node (node (lf 99517413499043) (lf 138550679928886) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 9445746397716005191888) (lf 3490073))) (node (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 10330573015638421438472) (lf 12214255621) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 104465954168998) (lf 14899789974) (lf 2072757)) (node (node (lf 14966841503) (lf 16107044881) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 53332690034767) (lf 141304224686305)) (node (node (lf 11745419427) (lf 139651399532616) (lf 11745419427) (lf 11745419427)) (lf 630853) (lf 1603340847549022244) (lf 3211559)))) (node (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 139654620758136) (lf 128104984289417) (lf 128104984289417)) (lf 119311039013063) (lf 1117024664621220008)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672361) (lf 14966972615) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 136904298930329) (lf 2072701)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 140202699612367) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95669055742114) (lf 113813212455107) (lf 130857723322538)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 132505178579145) (lf 13577312605488510795824)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 1414164371881672730) (lf 122060489179290) (lf 69826438225983)) (node (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744825) (lf 123710025212113) (lf 3244303))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 7315497035) (lf 8389501005)) (node (node (lf 12282175639) (lf 1105925) (lf 12282175639) (lf 12282175639)) (lf 12416622757) (lf 1531274456747098132) (lf 9445818464107209818288)) (node (node (lf 4228112411) (lf 12214255633) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 8389369885) (lf 141304359002353)) (node (node (lf 810742502000967812) (lf 123158187999296) (lf 810742502000967812) (lf 810742502000967812)) (lf 13356277955) (lf 9445746397715736690848) (lf 3244315))) (node (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 1695823) (lf 62129856929871)) (node (node (lf 119307817394325) (lf 13422362629) (lf 119307817394325) (lf 119307817394325)) (lf 104465886920854) (lf 6510288921) (lf 8523800631)) (node (node (lf 53328528793625) (lf 16912449553) (lf 53328528793625) (lf 53328528793625)) (lf 8523358271) (lf 69825498701855) (lf 141303956250817)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 1468213065706651654) (lf 16040648871) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p2475460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc2dd4b7383f218225b8c1f90c092dbe2f185f2907f114c29f47a78f4e20fa512ca2511112db625986ba96d712cc3624b698126023c188822a96cf08041d94b6587e617c25b1c37905d52d86327872296bf103c1f24b5d899e134451e4b5b8bc619441fb85f09043208446987d08f430ba441287a111ae1d0a5acc5e30c9217c23c8c8c10f212d5e0c280f09487290c0384b55849e092c1dd4b53857e0baa5a8c6350c62117c21c438383020e0c1dc40b181620b5a5a7c34707692d3632488c496970de41744b498c2a18023d7c7af00a92d1e1a98724968b07d458c4b43816a137a5a0c4f90e1523161fa85f08f3f1e7c4628b3f86a61c8a59ec51112f91e3e54885f08f1b1e3c3c64b3b956e261259cc35d0e492cde05a82d6966b17c4513ca2711112cce2f88a8f09b92cc6038868b0f8621dc4504b2f846208d4298852f022a046421b843314792cb637281cd164e2cae54085f296530dfc3a34b278dd22c9605a8855839a0b62235c8bf10a90f861f0846b07f12c8e2f1869114212c8639288c30f52234451a4b1f83ea08a254bc36b152d2c7634e8b1b83ee180a58cc30905ed2c5e20589f2962b1d4c3ab83a114b12bc62088af0962711ec032856d0ced2c462078b110c0213dc34e869b01ce0212588c015081e1804302869d03f92c3e28a851113d92c3623b83f896171a743704b09812202544b885110bbd2c1e01e80f6960b15e44ff4b038a7e14dc27b80a30ad2049220fc4f1083e13da580c16702e60f32525c56914952bfe1ce875695fb14742ef4ad58812180240bcad5102d2bee306860295f3183c3714af7856e0f22565c5171595213e456884e95eb101c27a4af18d361802551c1e10c1129ce1fe860891f7078417448f783c20bea46fc721111729fc46147a3922629cc3d147a58d26295a3d1c6f511e61e9447580cb0042007c00e851911f6237c38e88f70de60afc48b82d910361e8c445860b0bf2195448748fb8f4a23ac28c86f511e6032c00f801d06260c9447b88fb057e0b6440a87a911a213c45788575120e2a8c569891a95e31bcc57b891695ab231c3ff4a7392261bd447987a511d6032c00f801d0a322bc456a89070f021dcc5398af511f52b5637989170aaa0d4c56a4af786ba155456a4af192261e9447585190dea23cc06586f309e213cc48b8af1120e1e042c388fb12060d742a58ad495e313ec20588fe95ab007c00e8af095a71bfc1c287448f4b1e944898ad30e152ade37d8706890b121456a4a9d862a2a7255ac021003a2ad23e2c38f0e891e76038879d0f89219e43388c710f91e9656987a5156d2ae637784e08f4b1444483801f0dea1bcc55c88f3122e21b43d2881d14d92bce40c833d0f4220ba55bcad30196008400f801d00362adc47d86f515e623cc47b82bf05b2205c40e879f0f4a1f4c425886d01ee2b2c53984e511fe241c2d9c5b308392ade0658ad3003e007457b8021003a006c0c480f70fa61e7c4338ab695ef241c37a86f314e623cc57ac91710da0d743d2881d05b920163d3880495e70c3446f4ad381962b4a400c8bd10012bc616e8aef95d61c92576c66d0dc52b363368acc95d7289440c4ae9944a21a2573c1f50c052b962d18ae38d5a1d4a570c40b0c012a560fa8a9495bf29fc43d4add803e007400d80f705ba239656887d291bf239446f84f109e60bec17c8177093e2b6e146808495b30e6c17c4ad795a220e256ac4870e812b4e27c8acb0a0623fa568c8c7102d29ce5398903159f161c2784ac195822052443c8c7110d2b3633780648faf220c3eb4a7794ee236a565c40b09e52b2620584f4958f208446988368fb722fc3ed4ac58dfa1c1a561c745091a1d0a3dec07102361ef43eec8c10fb92b063d488d10e892afe15b83ce957b0d3439248038f46200a55dc599089a14fa55cc021003a2ade3798917156b15542724ab38d321d52558c40f09ed2abe46388c4955b29fc40a4aab83ea0bea539c021003a29ca3fec8210f521ff2554c84b08392a9e2ba84f0954b0c0417c4aa38b2213c2550c2c705d11ff63fe8208953f167427b4a9d856e0f4254dc44f0a7d207e3d3881e95330c8c15b8228952f0da40324a9586060bea549c7a510d92a462708a8f911622b44354a8d85b22a2e4368a8991062072543c84b150b231c4334a8394fe2122540ca51103529fe46988d094fb166c27b47f991761fe253dc33b10571ea44154a79803e007416c4a77883221463d2885094eb102c30248458f7e22ec4224a73899a1382538c6110c0929be3f0880b913e202a536c2c106a60b52535c3f50be929a626686f094b3128452c4a678d5e12840424a658bc619243184a6383de184c3024a618d22191252fc6fb0e8529762f1864f0c5d296e461889191a6224252cc2910109295e3b2875294ab1a7c3af875294a7264c05a89bc945728ac0014a518f46222a527c4f909dd29363cf886709bd28ee00181cf1475292e2b38064949318fc322826908de0192523c51709e529160e081be94871ef43d8c0550f271e4c3d84a418f1e02bc3c6c78d000528fe05780b7147b000c51dc0550f1a22fc3d74a3991a62082334c66b0cd2019251bc44d0b3e14da51ac6ff071e1d0a519c65514630d743914a2f881613ba516c3f513d928ae038879111821ef2514c7bd00e1289e3908a258f422322511c0df09e5) (ReplayFast.packedGroup 6 0xfa042c8e30109003e0078084801b0034042400b8016021200bc945002d22c64988016915f24b400b48ad929a005a44fc93d002d220e4a4801690ef254400b48739282005a438c935002d2176494801690b7248400b4857924a005a41ac939002d01ee03d801680f301e400b40398072005a01bc037002d01f603e8016806b00d400b4055906a0152001c83500051fd641a87f480e321dc038479990ee1e623dac89f0f691e6e44f879a8f2f227c3cb479591761e523f9c8bb0fe51f3645d87cc8f9322ec3e447ad91761eb2420c8c110ad20264608808900f22fc40347e5917a1f92419c8c7116120b64638872901f231c41647e391a61f8a3e1c8d30f851fc646988708277210409d409f9082027a3f7c84110651f6642087d88f83220c3e04467915a119a12ac8ad04a906de45681b68de322e437847e7916e1bc23f2c8b30de11f8e45786f08f8f22d4378448f90ba123a233c85b08cd09564078254836f1fc40db47c38fde06da09dc7e702751f063f2813a8f731f8c09d409f8f8e027a038c7c300e11ed63e0807080ab1ee402a47b38f6601523cdc7b500a9000e3cd80028f331e6400147978f2e000a3cac795000530462f18a68911319544444b918dfe2e42588c00f16212f2e0078bca962b00e458a4c0d8dfe30725f0c3271821036e18580da94cf00e453340d1805a0342153c08b054d062e044818a831f02240c7418d81120632152c08b0549074600f81d081a700b406941e7805e079a0f4c02f03d11006018840087ff00c41ff44b5811a12d2020c01b008100fe00d803e8973023425c44b7811a12da05cc01d01712e8612c8c0c961b02545f044cb8a322e82264c0291619012604a84ca806700cc02444c5812a1312263c09509910aee04a84c6818b009406240c3804a030a063c025018d024e04982ba8573024c15c41a38122068a022c033008906a604881a8808f00cc02341a58122069252cc03914b103a601a80e883fb00dc0fe40c9804a032215ec0930579069e04881a687f300a41fc43fb80520fea0efc02703bd077601381dc83b7009c0ed4c0f804a303a1f0c02907c130ee0c483b49873010c0864c378822182261ac8a50e8530ce0cd83d098631b6c24b86e2985f1134352863c912f22b444b4c2d8816143c2124c2b8086043a614c2d5103322f440c4893918e224a613c4c10bb902a605480f0984b199433380649847104425247bb8f7601c2610c5910ead307e13e827b05d130761cb8c1b8afe1d123dbc05510ee1eda60cc6eb0be1305e32587228bab17543714bf997f21aea60ac19f07991e463c8800298270a943c9c0550f262042608c61d0a421c72607c0a1027e031a606c1bb03bd302e45286bc981315143904c078d461d6a602c59b0eb5300e0bd85ba9803187438e4bff88960f925fec78309861b825fdc6bd17f31c8c5fbcaaf114d19ce323863e8ce319c4031867297eb07d417b4bf3858e0e3c19e4bf1946a1d0c5f7c37f13910eae0fc82fe87530eac03f83a897db232443f855b0e4a04d42db48d191a228d25f5c9a9140e2834151837f07652fa62b5856d00c92f9e030806306e12f960bb83ac81b70e6c06d82f897c70d344f04be188ea13125a5c2c716952cce26684fb166522c645886f0950f00f426e8a8708312b6e01b8ada97bf13ec2668b7894d30fd453485f114a222d25eec5a50ead2f6e0b984f68f7722fc3dd489d917e22725ecc2c105a92f5e26e8a8f0be92f563ae875297a7193c3904bd185461b125ddc65507ea2c263908ae909b921a645e886891131c8451285f28fab22f44444057977625f4379805680b322f43ea405796122eec4be805700b214442b94b8f870a2da25bec3b5158e0baa584c56f177625f427880cb161225844c080950122015c02c85410ae6177c3b38781130a259437f8385171e2da615f8bcf16712c264c08bbb12fa15bc2a08bd10b4e14445848ba10f0225544b2870d0dea25741ae80b51672232445e881905ba2df40e08b6912b12f4602b80590ae5213645e884c979f232441282ea905321044144bcd8026028c41f4bbb96822eea5e5c013081e03a427b4bbb979615bc27880df12aa13bc2058bba979725845e4c6fd0e092f1e1fa84e4978b0c841e34bc3858e2d8a5e0c6a30ea52efe27e870a977b2e1c4be483d915620f24bac0950126191c32786dd0d2225d25ddc50d12d12ee60f786028a1b14343854bb791b21b0c455c8ad11552a26259841490db21b454482d6976b0dfc3a14bb38c922dba3dfc7bf00e12ec63af86990ea52b7e56f85b695ff1d8c57f4881910622025d7c64b0e412eb652d86309757032c1754ba98e4a0734467881f05a9234635d88a591a2234c45247a995a623443d488c315792e9e4458724974b222c3a04ba3955e21f25d0c091011e037c189810c973f0afc16a4b7f8a161c1a2b7c05900ae2dfc2c8859b0add2e7637d8b9a908b21140384b9b89fa1c0a5ccc095011e102c308851508592e5e27f81890b6d2e5605a82d8972713ec25985b496ff2dfc5c486f312f92e461c28ad305d2235c412c8bd10492e3e37a895c971b073416a8a8114d52e2e46d8a9309b92e264c28b878df61c125c2c0df02192e0e282870697030dfc3a24b7f80b2015c2b985870ae12df6379898106ba073416e4b7b85461af25bcc3f509b92dde33e874096eb)) (q (ReplayFast.packedGroup 6 0xb04292840b19da13bc27b84df0a2e032c37584cf09a226645ab841f04ee09ec0db879699db25ec4a380af016a266462f851719e133961fa84dd09af1bac53544ad92f6251c48982c1199a31ec16c80af016a266426b87ff1046212c62f89d501be13c427b851707fa27cc1fa8415095a1ec4514827304f6081226bc97b128e244c44384d718b1328e4bd894712260b042a085570aa614ec0888ca3102a20ac19e8343069e09dc5214ca38a8225ec4a3891318f62f64655834514521cdc34486851422198c50b483f92f6251c48982c111ae23543ea8819194631623cbc7970f2a1f843df811b04ee0d0a20fc7bb14521ebc65583f709c90a76379829d19c90fb626783ed09b90a763798cdf19da15f42bf85750a4a339c160837f068e1d0c66a829d0e0a22f44cc8cef13aa205456880df105620e427b833d1902103c20881110cc619b441f429d85820dfc1a38cd50a4a1bcc66f8ce70e8619ec676857d0afe15d46798bd9102a2b444158839067a0cec1da83b3022204ac13b80890b5e0a54151829d0e0e285c4898947133233bc36f87bb13aa1ebc29f80df08ae124420f84c499e71bcc0e68cde99df0b044a3897b19de205451c882b05d6317c04e833c99df0b0466682d7015e251c4bd8c5f19de208a62fc2eb183e317c0684cf199122752677c80f067a1ef419d4ced8a4a339c3a28ceb86fe3392674c4850b69339e6718ce597362792671c8d7103231ec66682c114f223743d388d5101e0dfc1a38ccf07660cf419d8bd905ae0a5c0d780af1736046c4a387df0fc21e544058ce18bd208da66fcb9b135d132e4b084cb12a933761fa85f894df046c537823699b7278433e89e299b305741754cd7839a17ca2f4c4cf0bd21f9266ac0b51876334e56b82d699a308ec31f4ccf868e06041da4ccd85820d44665c0b705ad314646e87a711aa203c46b881905820dfc1a3833d06760b5c1d9809b023609bc6284cc98e0a2872663c16b07993316007800b006d330e01e841c9983103c30447338cae12c435d45358e66292c31e863f0a6a11342278257047208ec469800b1602029265fc1cd0bf11ef613b87bc997b32c419e4b9d973a32d64de89c50de62e6c4e14b9d973a32d465dc705141132e6205860d196f1a443004cb5973a1bcc5054cb38cfa28d2658c7ef11b932be3058a06973b2e745108cad8de62e6c50f4c59839a316264ec543099a0b0427f8a8d1686070c0e48865150a1fc43f1887d0a6214bc2da811502320f7422c8a3c973b2e743828c9c9957155c2a987b098f70b0463d4ca385b2135e37584d70be9327664e8a01143a15e46518745011e0ddc1bf8c9f13ae279c4cd8ca9861a31f2651c5790a86133448b894b0582326e46b88d511b621a43f2882d1102326a64ecc9d194615e46524ca7838607245ae4ca39946329637989fe99471d141bf83770de62fbc4f28c9f194331fc4cc4c9f8a86133416080b51686219443787f1103e14c419782d6951b02d45468b42993b0b0446b88d511b621a441688810de6244c4a389ff099a150c2bc87e519372d0c298852f022a326608c811707ba314c2f185e70f22000c3f58859031616e422c84810875325e26784d10f1932562a98c82992717d426b82d899232e4c4cb4c8f896614242da4b9d93621bcc5ce89ae991b037c0844b4389fe2d0a319c0b5130d0cd631983350a65322e1ea84009913037c2784c87831616f2642c4a70b69320e25685b4990326bc6398a1698ff0c2c63ec0df05f131ee1a78c7983920b5263bc37f13b931d63d388dc98e70a8c1d947c98f921f7a638c38f05d531be46a874098db124c2624c6b85321b0a634c3930722290a633c11914793196259841a98c7023404485ba92db25b4007800b001a20d2630c2c110652cbe3f88891165e18c262fc7cd0f7d31760478c5b9066235262cc2c1150a2b4441982d917b217942f380b7015e0d3c3c687af18af154c1fb84dc989f17946274133899a150c2da85b7090a1ed43f6818b025604cc29884df18ab21a443a4c5386fe2b0445e4c518fba28a2627c5e714553136420843a917b0d1c45e4c4b941215144ff4c498b4616940074c47892a127c2164c4586f20d341d94c43922628244a3897b142e26642db85b5030a05fc620c4b10956290a61fc64f13a130f6145828f037d30760fb860897df27540478a1e9743309431e49518c1a18024a6c49f09360f924a4c039006a13ca4a2ca050a8a27ea4a0c37f071e272249ec745011e2fba498c9311273193c50a4935811e274c5bb89d092632854496c5e30be11f1632a864f141d023e37f87c48067023c0194827836e209a492c6551249248649087209253039417c4925920a24863918353137a15144dd40938126098c486c2570c7d241632a872091c70d4c32a88bf15d61c8a469c039006e1822463c63d116e19e20edc1bb03b523064c48313136922fe0e68a6c917b0b040e682d491770de41d948b9889e0f9245bc63d04ba19120edc25903b522d656383b2802f244400b48b191fa22c2457c8f9115d22b648c88ac913f242444f4883922a220a43bc91d10ed21ce486887290e32404438485d91ea217242dc8ed10b5215e4788856906b241441a408591d20212459c027174100ce0118032808b008c02240478046011a020c087008100fe043803e808300ac020403f8056) (ReplayFast.packedGroup 6 0x16ea313c627046d1f3e22384c481530e441c78393058215f42d687b514522b743f087cf0f6209241a0811b01a602a269ac0df02150a764cc830b053934ce40e87d701e52c3e1608c7b05ae1e6c04d87e10235134e02984d314f7283469489b289a7014c58784d3135229ec6998d258e8a349446b4d3385820d4c0b08d35067929ee4d485251a6625bc48382c106a634dc53d87429a6f0b041a98277067634d6692882e9a6726a44b789071276149455ac2c106a618ac5618a7b91ae235440c8aaf101e333463d8b47067a157469787db0f5d18ae16083530f6a1eec3f0862b168e1c8c2ae855f0f5e202e63d82490fbf29ec40a462b858223244618819105634bc19e44d385820d4c2aa8b47118620ac53f833d06761d0c3a282770aea15fc65787df09f213ec2698a2f1349134e464852506a609dc40c82c117b231ec16b8d2f0386134c3f087e5101618ac11b47df8aaa2d1c4618a7f0e8a15f42bf874306a60b04415833b04ee0cf44668881119220644348aaf0a4a2ad468f87df12ae248c3da8a290fc2046c05b82db09be06bc6014d31816e0b6a691c51919111f7e4348d1f0e8a15fc2ba874304ee206429282c117b2333463d82d71a5e070c05a87df0fc2348c4058519046e33dc27885e901be24ac3ca4caf8afa15fc66f8555168e232440c852506a632bc27e894712f628a43ee8d2f8582333416b80af023534ae0e18c029a3f134405784de995f15545a388c910d22ad44668881118629fc40c82c106a62e6c5ec8ccd18f60b5c4a3897b038602bc6744b0f80a60e4c1c7837f1a3e34ac4e789df061a26a458784f90e3a238c6574b0f93be26a4160835319da264c05a82d7103e233c5a387230aba157c1a982c105ae20743eb89df061a25bc48388e30cc2281c3d887eb031e2c1c4f68b0f1a5b185c38e4d2b86a615545a388c9103234a41bf89a3071e268416082d7016a33b44c34d298aaa349e5a388c91a4b206445f4d2392a6247c6744d218a321c7268fcd1b1a3b2e1c5044d1b8aaa2d1c464881906fe0e3c1bb82c106a60b5c05a8b9b13aa34664cc8d1798fe2792674c3ed196b15f467443ed8f760fb4514405380a632d268ac9bf0cfa2702689c0b301ed34465cd89bc9a1f0fd420c4d0d98fe036c27b82fb073214d2685c0b301560fb63d783ed0f2134264e08d078c1a2b82682c40b09ed340e20586089a03179c2f28790973b08142f985e703d1014e0298b9d141521e61a3837f058220544158a7f067a0cec3a1874502c209dc24685858f3a21e42c24b9d8de632ea3cbc0df05f20bec1cc85688407281c33e8a0480a70b045ce8053136228843cb899b0406279c1bf8cd4840707341014cff99562d0c601c4cf09a21e42101c0b5058214945bf8a1d04060b5c40e87d7102a29fc415881b100613fc4bf894b18060cf419d87450e86058413b85750afa28a43ee8cff160e03c44fa80cb0a2a13c267fc161030a16b408d84d11519034e04e80d298070ddc1c789d7061a0bdc17c81e1019603c40bd83cf052a08122d9c81d0fae2a4c40d884f14a202d427f803d07ea33942d98b06840707341a78351068a02d427f891712fe252c16082d91036205440e880314fe2a4c4408c030e8a1d0c2bf857d0cf6107c342827304f62864101860b007a2b844fa4c03922e25fc4a5837707260e3c1c889d7083e0c342be848518060f2a67ec60319f706f411f479793620b045cd8a1d0f2e279c1bf88bd18b320545688a7f0e8a15d428c84f119ee037c4eb47979362073462c879717b131665cd8a1d05822b441928519195a33b467b89d68f2f26c45cd8a1d064a245c4bf894b05821e5c656851919da1c744eb8cf718b213ec30889f499ef208c46a82eb0e8a2a9e0658aa699db0c9428c8ced0e391e5e29289b1173628741a88325122e25fc4a582c10dd6133c26885190e3a32b467689d70f2e221440a8c928f2f28e44158a7f05d21d143a18c0d03c615f43cb4ced81be13cc2fe82fa995b0ddc1c78c7d13ad014e5ce8053195933561a38cd4994727a41bc89d899431f8c44285f2907f037c56545698a6a07e427b8599198914d60fc841119890a761bb8c7c80a71bcc14e8cdf1736014a0dbc08701160832029c1b706ee0e4c1c7839113aa014c27f8ca080a727544be8915039a20fc67b87410cf6014c3418687142e2844331863d088e2a5c39b8569149614d415a80c906160f22029c1cd107e33dc3a0852519da206c40a881d14a2200c54987d7110220ac4bd894714521f7403888a10ff61efc4ea89130582328c0298051069e33c426784d102361e5467cc22f068133c63f185e30bce07a4345829f0409014e3dd885f0f5628a4655841f19e233942da8053008212dc35c820c99db33b44ea4cf793aa25ec4a3897d122a244c16085750afa01c43fd8ced1036205440e880310562a4c3eb8c7f133233c4121834f149614ec0888341048a33d61178cf383d20812678c0b50f7e1f345148cab083e2a340c284d101a603c2676c2c105b2328e05a8ca0836f0b040db84f909f613fc4f9899919461d142ba8a2e994713e446b8825081613cc06580df095b0bac4ea41b7839a20fc3a287430aea15f42bf897d122a0b0465184ad102a20ac0db8243069e292c19e8b57822214ea0dbc4ad1036294440e8a9319ca27cc3eb8815105628e44bd89471226))) (q (q (ReplayFast.packedGroup 6 0xb041a880b081a715f42bf82c109fe02d449080d30e862dfc50e8913128e2b644f28779142e1a1449288691032347c63d8ccd05b2070c1f64ad985823352492c57509fe02d44908b7f122624544be8947105e15fc2be8a29124a19ec160867d14222b6409483510cd21cc6398833a95b3251c27f80b51242244c16081cd05b22074549841e9243023404480870b7a03dc02c887e81a70dfc05a857d05822dfc50e8913128e27942318779142e034c3e6c86910322d0c69582d881a715f42bf839116fe251c3df87cd016a13fc172892106a2061466687b9103a034c3eb80f0924315d42be8b7f122624544be894708c620bc49288a90e7e2482492c2c104860d3c0e48a4b151a14ec601811119f1248648987330f6118961608a8515a2347c63d82d9038633a214eccdf0c4a1d141bf8377124a0a743a247cf86821cc6116863e8c4b15d402987cf12421d0c31287038e0625ea312c731103233343988819117a1cc438389990aea037c278851713e613dc1fe8947122628744348d1f109a15f42bf8525058218944f2887d0ef2203c50b8685096628a420a87dd07e2046c3d8834f06791cc633d8575058220bc56c83510e0e0cec19e8a1d133208b408880df0a7614fc27b87310ace0f8c24c863f08a52b6656c8b9b13312b6643f883b105e15f42bf8525058218941a383b3067a0a5c383894714521f7408d8d2f1516347a312c57d0afe15d406f84f10a2e1c1c50e894713ca27cc3bc8a170d0a12cc3dd8624924b13f468c49218aea1f3c14ec37f0e120a744f247cf89f213f427880df133118963f48c8684930d5439182490675134e3428c6a88c70e4c1c88a2881db24144e0405389a6014c07689c688bf0b1c63843dd86fe342a199c74507220e4c39287210b6a32d41aa846314850cbe5c389c284a716a438340ed92b623cc4de855501da26ec2bc84cd1736270c19788d711aa236c557882d110224843928abd0a6214bc129845f06ae045c19980550f361f9442c87ed07ba189421d84810b6a16e427f818a865f26ec26689bd0af215544ad892711e6023c3a28741136a0ddc1c9839106fe26dc49289210e4a1f3c129865f06ae0cbc4c487b10a6213fc51487f110f632d2492c8c911861fc4298852f02320cdc2448c4f0fc91f3e186895b124e23cc4908725124a094c32f834506ae27041e583c90f620abc0ca8a2908fe33f212ac6d90c7a04ee23484c481db26f42aa895b124e23cc4cf8d111386095407688c91186233c55787d510d201644128a7f0f4e1d0c3a28ac30aea15fc676898909fe342c4db813b136a0b1c1758aa119ee307c06681e30a2a28a43df8c030f2a26e41f584dc827726f427f857f0aea15544ad8927133e0b9456c87bf0f9a354409d89bd0afe15544cf87cf19e9342e1a68c3a99eb256c49388f31a162b66186867b04da1a144e0860b0e3a180457884eb15b233f2676cd230a3226d41638cf681db26f44cf8d11138609542aa895b124e23cc3928721068a0d541ab8ced09fe33d43a288d711b61f544348825110216dc2da84630f5e35144da82c705d62a8407681e3192e137a6a2c8f312b615542da84630f6221842db817b157a26dc493830d07960e641cd8cfd08fe24146a284b699fb2574005800f001a217267ac9bd133e34444e18ced09fe1554392835706aa1c8412a895b124e23cc2bf857d19ea26d416387cf0e86235c434882505d62a8406681e303ca0fb23e7c9bd0afa15fc323895b124e23cc3e78a290cbe1ec267ac9bd0afa15fc2aa8abd136e1c84323872506ae0d544ad892711e60c3432f87b114521f3c3a188d70faa21a44ad892711e624146a289c11372145469647cf8cf61a2434289bf1382182c3e74ced8aaa2af44db8989064a33b427c84fb13721c744828617138133b64c4855504aa2af44db83250e4a0d5c1aa872112b6249c479899f19da14644da871d058e241467b89c1110e2a1430b8d45137109562aa895b124e267c1bb8393071e0e441bf89b5136e0c3467e88c91196230c46688cf0faa21a402c880114fe22046a384ff196a1efc3fc8d4b0b6e05ec1e583cf068a0a546a481cb0cc233d412a4d498aaa13fc2db8185124e256c65a8d491451352e49383910726256c3df87cd09fe0e3c2aa85751aa6352c09dc3570166061409d80d301e1354e2aa8d51839633946a7c9b91a9b14545174d4b924e256c51485551a9323cc3d8865f1a1728a43d887bb09fe107c1fb80ab1a1634040e285f69a8f351c4db4cfd86fe26dc1c789b5061a0e441c983770aaa256c49388f30e4a1c841a2835506ae191c1e583c902f6352427f865f0f6228a42be85b710f629fc3a0867b0d0e1a0c4df89c10c1618fc15a82af19f935261bf89b7071e26d46a3cced13111f3e31e86d915e22b843e74d4599ca0fd432f81c516ba13726a0c6910c7d134e02984d314f5349e2ba8d2289a7134c160805306a6349c4d4895711de248c4d385450af2350c5a383930722232446188190fe229fc5ec82d70e82133405787e50a5e06cc6a04d2789a6014c6a289f90a96349a6a2cd2900a5350e2a28579168e222c3a24b058aaa2d1c4618a7f17362c143a24d4189120f745154d3f82ba027408d4817839231ec1268817041934f6006888290170b044054c838ab2320a69dca250e4534e615a86e295bb1fac514818b0952) (ReplayFast.packedGroup 6 0x15d451487dd134e19ec0888c870a7614fc4d2846d0ae613ec0948d1f0235205e160838f06fe26844d1877f135a205c2ba8d23166e261a40bc741172619ec64389a48c4b34a405845bb968e16a657582d687db321c499434f86a60b0411788c910322cda117c555168d055e00e801f05b504ce0468c408163014405880d38de626c2058c0510582014c379894b12fe02c44f3837f068e2b644cd8c530af215fc2be8c591a4e146466689d718a228d467b880f015102c648b894b058202c45008579099a150c64d85430af21dfc50c83b112fe252c1608745011e1d045bb837707260e4464f89d7045e19ec341879d10b231c4645813281631dfc50c891712fe252c06988d710d2016440c884d02ae15d46a689f509f612cc058899b1a4e0fb44eb40b189f60b0405a80b119862c1c16c83f10b5a329c5a1415791b6220446c88ab11aa203c46b88250762245c4bf894b058218944cd8325069e16a401989f509f612cc5c98c950d8616ec2ab8299053e05ec3d88add0726055c28c810d01be0bac4eb45a9864a209465682c1107e2b2c5d589d6869f266c48b897f12960b0433d86830d0a19f45098af3190e00cc4fa84fb09662e4c64a85bb0aae05ec2d48155067a0d0c1a7822d0a321edc322810d101a113c06c8237035622b2312c8d710322152069c77f14320ec448b897f12960b0440b85750afe15f4312899b1a4e14644eb84ef071e28d462c868518f633345148c41195616a420580d3191713ec4fa46258afa15fc3bf8a1912fe252c27f86250e8619ec342879d108e321c4fa84b304a6212c5688854990f1844570462589fe15f42bf85750efe286448b897f12960e4439f84631a9a27d42598624902f1dfc50c891712fe252c3a2808f0e820ddc4eb822f0cf631c44fa881718fa266a638c981123218443008603080a10240fc81fb115a31ae66280e105f1313e25986c290ab02d416088548c4b313c25984ff016a21fc45486c3053e32ac2de81850c4a1ec44258c6a902f12cc01e84ff0e821a0c2318817189f20644268c4f18d70fc46614817896621fc4548b9319560a7c40b86c498cb1fc443d4c4f816231ec3d84c4386fe30ee1a38c72960b124c2634af3995a266a3dec49908a51e5e3de8536845f0c343ba89d680a301445c38a0906a60b0468d8b050aaa2d1c461882b14fe0cf419d87430e8a09dc657405199760144382897b128e244c4d788db1102235441688d710320b046668797045e27fc2668543193a20cc2978c990a611e5e02888d70e0a26bc41282c116fe2664579805300a21c1416089af143a235c2928ce70f2e2dfc4cc857512f6251c48983ed13aa037c185897d122a34321f6c57d0afe20646668c7b104a21a4160838f05d2078c0f28a291956347c1f64c0f881e220a3cbc9af0a4a339c3bc8a1711ae20941608b7f13321e5c579c4fb15e627ca3cbc999135e14946718ce711ae20646668c7b12f625f448a891311b6220441282c1181e27cc5c984b3195616ec3f5818b02a60e4c0ab82eb13aa0c2c3cb4c0f9332235c41282c115e52dfe46b881916492bce565883f15e524862a38920962f178c5084af3819631c44ea492586fe0d1c61d4921822a14c23f4c41b1916330a3e6c03d08311ef60b8853c8b53062c230c7b50fd90f5e2dd84610b6d0a760fd860884a700f420d8c8b083900c6018802b18ca24ca028c0511a3902a616082d7067a0cec05781610f7901460298051045e02a43a28c9f16fe27fa054c2530a8602a2129c74506fe0e441c98741011e0b045cd8a1d13fe251c4bd89d5133227943bc8a1716ee1a0c2318841026613ec41f89f282671334099887f10fa21a43f2882d09ba14bc1eb845b087508be2bc80a9973627fa028c05300a202a466f82530e8a0dfc1c883930e82023c29282c10aae2dfc50e8913128e25ec4f28779142e1a0c51487bf00e21f7465587f911420d3c0e4829f18f6206c40a8803105608bc1a0811b000233ca117c947122608bc6018cf084a71d140478b9b13aa0a744cc40a98b5202a438489ae815302a4129470388ca1ec2054c5a90e0615f42bf85750a8214941608b7f143a244c4a3853b022202a43a18ad913ca1de450b8685145232ac1a78af318f502a65bf89471226154c2ab85a90b5615f439f846319d632ac3bc834f18f6285c40d8815103a0a7c455882b0fae02a436043c1901208da129c5a90a4a0f04381857d0afe094c50e8913128e27541c78a3519de0d1c1a789e519561de45148685142d0f062d485ad0aea150438382c11332037c29d84f10222303c28b8033053a0f044f28347067a20ac41b83b48783037c1858105078231f214ec37706fe345a028c05300a20a745cd8bee853b337c14e857d0afe0b0427f80b512422dfc50e8913128e27541c78a3515b227943bc8a170d0a24943e68a28853b0a745cd897a853b15f42bf85750a4a0b045cd8a1d1226251c4ea838f146a33bc1a38351069e27943bc8a170d0a1eec62087e90316034c27c84fb162e13ba069c5bd10fe21a44128d1f18bd01462928053053a034c66f874506fe0e441c98741058213fc05a892116fe2874489894713ca1de450b868308c61f74621834f039231ec546881509a2300c415822f0682014408d4c43928e244c27f80b5124203ac621887f10d2206467f81c305b1034e0698cde8163)) (q (ReplayFast.packedGroup 6 0x320e4ea8b371332068414f4c818a9e15446344c7591861fc42974beb8fde233a3e7c3530582205440f882b14fe233c3a2874116ee2d1c391865d0e0a19ec3418a110c8e196c489894712f631a409887ce853f0c2c64640d380a60a7c069491795261f9a210c29b07650a7e02982c100a2245c21086f3129625fc50c89e706fe0d1c14f44218aea0b043798511039a13bc1fe8421133602d416c881b109e102c4fa803d176f140c68744218f02068419285db0bbe1c74239842109260aea520c5e31719245e02989170de628645db89e69233176c2f084950575245e02980510de6189c0e6891712fe252c160891911ae23543ea881915ba29040e68bb3992620ca48cc98112321e043a2808f0e822ddc1bb89d70cf6284c18682f703f6024e04983cf0792067c1ba825b14912eae0e68bb295d72a2c27048798a2215ba313c6f31431014e02986258e0a26ba231c5930b1e3312029c05315d50a7e3128c3a80a70a7c029884719920b040288beb0e0a27cc30f81cd08c6284433e85e314d62e34442889114fe2994196874288c727cc1fa82c112f6251c4be8915122615d45d589ff0b061334640858108c6206c40a8a51105629fc3f18add197e31443a185e70cb228a4634880906a20454313834088c707344bd894712260b0416c8c75016a28a4231899910f2068428984a70bbd32060e6897b128e244c33d848d0d0a180c0f08a2918ea206c5288803197e1adc1024c75839a0b0463d8ccd05b21ec40578add1a0231c652887c69757158c5d585370bba111c0cf8a970cd21cda5d5cbab0a6d31ae015802f041307341044c598122025402b85dc98a30e445f7c6850e8506de0e681b697d71c144f981cd12f6251c48983f517d6235c3ea881915ba29045354beb93e600cc16080510e822fbc33d8b8513322fac01e80b50a060ff416c841910a220722b7cc51012202542b785e0948317942f38a40853f0a7c575caeb04a50a7e02887e9053d314e45386ba98a3024404a85de853f014c4238cc90582014414f87051332068428e8c5311ae1f5440c8c5913fe133462887e498b3158c2c385da98a725f448a87450e822ddc5f783770cf6284418583cb079e0dac524827f012531464bd8947122607342f285e715ba29025bfc2c106a234c2520c2c118f6333416c8a410f5d2b761fb8657197d0a7e160829f16fe1d1214fc70505820a7c5bf8740853f0e3c1c8839312f6251c48982c10cf619f434184630f7e20243fc80b5039a0b6440d881514a2200c415829f081618240f082050d6e32fc2f983f70bce3404634823702260d441a0405385820144029825315ba211a2a4c54909b931062898c8884a7211c5db825297d7187c3004bb786fe30ec63a87449757113422382ba970b0684185851317092bae42382c115bb2b74382894712f627942ad83470c4b20ec41c88371032203c53f8c7b17b20cf4312833a95bb0dfc12948478e0a285a3f4c5750ee3143c517455b93ca0d1c64042538e0a2792029c77b199101460298051138e26f456e877104a61dfc4db837f0ab615d42aa8abd119e2abc3d383dd15d5156e3bf89b706fe26f43a288d5155e09ee2aa8abc84a71dc456e8051138e256c49388f3137a267c02989c104f615d42bf857d1a9a26e425987e910f21eec3ce855b108e2324557884d04a62bae676898884a7142412948798d0a0a6443c47e9896615f42bf857512b6249c479838f072226d43dd8d231312142401e855b1192213420d83fd0e1e13ba2adc65d0ab61ebc2ac865b0e41156e2ad83f386ae1c9213dc05315ba1c7c3c480510ee2271c1f989c10e8a236c44089bd04f612cc27d85550b690fce02889c7137a2b743b880530e3e1e244e0827b06ee0e3c4da830d07e61d0446d888115d6155464743f380a2271c1c789b507220e4c1bb899f137a2b743b880530e3e1e244e0827b0966256c49386830f3a211c65489890a1200f41f987e911910fce32e8391124e256c1c986830f7623cc28483f3109a25721f9c65d0d0612cc4ad892711e6330c48283f30ab631a24aec87f17da320c3d7465d86aa1974391427b937209ec4ae874484f70ddc1c789b5061a09ec3a0895d91aa2abc2aa890484f7257447a867b0c22180c30081f903f610142048c6b006d082e139827b04152e76153824d15e70d543914aeb98fa262256ec051138a29ee379877090f32edc3a147e9909a1fa242ac2cf06791eb620884f68ee3014468889c2853f0a7c32c81cb173901460288a7b00a2288437987708eeb1eb43d9477180a21c1450f4461899a1372028c2c100a60144058893b120e25bc4d4877114160d4c3ba877f13be0dfc56e874515861d0c69b885510f2232446188cf103220ac3d38ccd067a0ed40b08461031921e64b7893b168e152c43c88bc95bb0d4c16088d711aa237440c8aaf101e1e9c6668b47067a0ed42a5855d02aa2c3a42ac35305822cdc40a881f1056233c19e8b4702c2152c315481790320b5a3bac05300a202c43b88a071416238c4d44771935225bc49d82c10eea1dc44ef8a0706fe0d1c5f5883b107220dc40c880f14fe31ec5ec833d06761d14312cac30e86070c0b08277078328a433e83c081630144160805301621c7c1a9862512ae248c2aa8b471192230c4668869103220ac53f8881102e350c19e833b0e8a2b0c3a1816104ee) (ReplayFast.packedGroup 6 0x1c00284f90a0233e408340538012001c002885d00a6247267cc871098633e42134d2b8a26041a692c6ff173532ee0048007000a220c48e85051a55297e0028007001203bc26cc6f3115904c6192862a81df338c47c8d2501de23d409882498dea2452098c8f919c604c448e415d8aba1c82098c6ff0e0903be48e838f058e1bfc47388e10012001c00c800506a632ec4418d2b01de0b5c40a881914fe28e441588c914be023c56182eb183e0cf41248b470e46058c3dd846502621eba077c353071e0b1c37f88e711c213645a38b211192230c4128a7f10560bac561833d013203bc0ae8c5e9a571bfc3834cbb8a221e04168891d071e1bfc0048007000a32ec191885702ae002400380050646215c163860b117e205451c82eb05d2032c0f084f115e2180c2c9869d010932ee38e860b05a232ec48e462b804a008c3154d278a3e18aa692cce3123a23e40048007000a2424692885d000a0024003838f12121bfc6a1883506a61c7c117838f058e016c02e88c314fe20ac047833d0aea04442b9853a9a4b338c48e88f90dfe002400380050dea348e5cd888299c7349c6718005000e002469188f91a4a1d52693cd231a4e23e2475c4cd11d5349e003800500121d4c692c7691791348e47c8009000e001468e8bdd17932f244414bdd87421da45ee48eb816a23aa68ec6af1a371ab40424ccf86fa333a68cc40b0a4504d61dc81350765345e3b087529a23145c2784d0f86920eca686c29b183e1af267fcce111d917ae55785eb0e4133e627685de8bd72a1441985eb09b933d634f85a30ea533ce2ca8a5499e30094011819702e604125bec0250046043c085817b01962df2677c6010c0a1a740fe4cad80b600940118cac997b073447388e100322b7465e8a6a99db17942f3878c8b6707342d982d895d707341fa8a6b05b21bac5754ceb8c162442674c2a30409339e640885699c716942d1839f0109338601280231a69337e28a840b085533262c3853b0f9e2b3a65ec5e50bce28f265dc613012522ee15188ba995f07341518b0f10760eca656c10f0216059c0d34b058052008c02e842b160a10ba654c3f5039a2f5a653c3f707de28f264fc7e3118532760b783a6993705ac0d34b6f839e2dba33bc06100be19da64cc617085d0dbe1b6836f00c9324e41486f090db21b42704c8b898610b2641c4c30bc132061ae81cd161d2f3e1c282bf179e28c263dc5e30cfa17c4638cb7b173b221c4534b0f8faa20642f98ab58dda0b52452cb29114a2dea545c16b034529e663885f0913f25c4006800b113d29b629d853f029e11b40324a3b838e28ea4acc5e7058620ca475c3530a96239616b8a8b09bd211e2d1880b8d5a1d6a3e7c16d01d109e6175827905d91e8e0fa8311044d1e4e006800f006918ae0d0810e8c4b1a44301455b8c1a1b621e0c4c10bc10a9e266853083d30ad436f40d383d20a9c102409380a2034c0ab89ad0126248c477895706a60b041e0874518a21d0c561867d0a522324461881910560cec19e81610f6a01c451487e1101a0a7c16d8b7f015e046c2668d010fc914a61a984ac87830d4c294429f835e091c11b409386a60ddc1c7837f1342268c31285110f020c344d688f112b21c7c38e82f70caa1c8c46487d50c2207ec2fd89a507ea17c42f180931355070e0198b8482af034c0ab88e307820a7c4bb890f12860d4c160855b1192230c40c882b14fe29b416b8c7b06760cf43a18ac3038602bc0b082770f7e01c43ca880d19c1156e1a982c1168e1c8c2ae855f10161ec445f8815105629fc19d833d0e862b0c0b082771451154641788d7108d153e00e801b0f4629e469988ea8a53235455784ad8caa1c8a1e0c8e31a4a0a7e4bb890f06ee0e3c1c8837f13a6278c18682f703c207341a988bf1036207c40188cf040a2d1c391824d173a157c2ae879282af034c02881570f9e0a7c2a78705078225ec4a3891306a60b0429484ac8a9f1c141e0897b128e244c1a982c10c56205464543c186a60b041e085299192206464543c186fe0e4c27c897b12260d4c16085a7168e1c8c32e865b0abe1e6c3f6850f0a26063c4f98999016a2cdc4728b06853f32043e7870512f6251c489835305820a7c2c08583095a23244618819105629fc5368c7b067631443a181c3078112b62c1858106a60b045a3865d0a52153c2a8833d0f621fbc51488dd18a10a7e3e7870512f6251c489829f0c56230a14fc7cf0e0a25ec4a3891306a60b045a387230cb6157c3158837102a156c16b8b37014e26640d08ab502c2058c19e882f053e20942564ab586a60b0455a8b0f197a3142315c353058220ac53f833d18a22b0c0b0862a99031f3c382897b128e244c1a982c11906205440f882b119e2d1c391865d0cb6192c64989ff0b023202649c541071e27541c8897b122a244c2ba855f0f5e201c56784ef0a6e14ec07283e3022200d41a081ab046d320e382835305820b5c053837f13ca0e3c6414c8d89f21c1a423c33b0c461d0a3e7cb87142d094e16b84d90e0d055e069805104a6055c27c88470e0a1f3c1a982c119172cdc2898998908f1c1c50b415781a60d4c1608051108e322c3a288d711aa2064557880f168e1c8c32e833b067a196c325813105820d4c0ab8a6d0e0a070c4bd87af100e08dc2a5806d161d322e1c7835305821f3c16b80a70e0a)))) (q (q (q (ReplayFast.packedGroup 6 0xfd45488cac8f47073437782d910361e8c5288aeb1201215e27483b1004e0b4407581ff06560024003800507ea20d643887a38c2200a40118cde89d323c40048007000a00640138311179113661ac81cf05b904c62ce84f0810b173429d405d81ce0bfa013cc4f003204c4013891d073a0be417b84d900ba1d543ab81751a39017600c839d0eda1dbc582802900460174274875b0bfe1ab42638428804f04c40428615004d02160428009000e001442b87a3002e1c2c48a86f511c621723d1c131189e2adc48a851519c502166278009000e00144568085123a1bcc55b8882804f0064011802710691366098870b0c222452042c019073a2bfc042817505f1021600c839d15fe1d8c17b8755051e0212098c009000e00145e48bd71202313c0988909000e001400486f510ba0fd43d1885718f232f44468a9309ba155426c4cbd87ea002400380050c1632b465f8017016e02bc32c8cbc8263001c00280090dea2174480813110b60fd405a8d1b111a223c549881f09c21bbc16c81cd16d1346e0048005000e04c442d86f510ba02d45b48cad839a2bac3768a6a97af2404627870b122a32b43bf871d17ae14444844bd7995a0fd4002800700121bcc45686f510ba1e8c42b81cd0aaa31e468d8bd698f3001c00280090dea217437785b318f1346e1fa86e50dd61bb42f584dd0ffe212c4358a511a3532b6002800700121bcc45686f5195a2172691c8e3002d346e0e68009000e001465f85f50c8e178c4398691196e180c1fe81e1082a081425382950db933e633d860099d706240784ce78b221dac5e04c4f8012001c0028bc90012001c00284d9189e2424003800500121bd442e88fd19ce1df4670cce1002d339e47e8c4f12121444003800500121bd442e871d19d633860048007000a195451988c90f46339a656c01711c62da2627cc4f18f32df44764c4f800e001400486f510ba006447e80b5031231e417c80cb01e21f4c54284d90aaa313a63cc37715b1313e66486ef16852f26385888297371d7c3ab4b7d803214646704085894602125b4c8f10f47006401180270c261e8a5b3c0df155505660ac815b0e892b162d280e70eb624462ff84f691f310442d188e98c12239e17a84f691c30a0c15e483583ea089a409c0df0a262b3a3fcc7230c572abc41c44b98596134441944838ff2204a124c4830971006600c88f511f218ac37e82488eeb152c392462b803223d4382824884a713342a584de81630a8c627405b86b231e2029c35905aa092c1d940198c5623b447c8009000e001412980530c5623b400c80b101ba016c0118025020e326c27840f98aaa2ce2058c8f901f224743158775000a001c00488f901f2247400c89090dfe348c02980190c5623b46568909123a23e437f82d1064e02c23bac6ff11da0024003800511cd03e631588ed00a6006407c80050012001c2cd8835121223e415f88fd0a861dd448a85190de632b4456832706ba2ea442b47758032242447c86fd1735069e3ba803e81f323e407c81a700322382473c4f90a321c1c44148e19212002400380050de6348a0d3c6fd122a34745ea40f980a6006402d81a70c5623b447c8009000e0014456891101f2094e27c8519158a220a07cc053003218ac47688f9004a008c0048007000a32b408380cb1792014c47e835d0032242431588ed11f200240038005064e215c2aa8b39057e23244678819104a1e9c16a8b6705cd006600c891d0b2218ac4768253122223e407c86fd122a1d9c68e875284a7144c0128023032e037408340f991f20afc02988fd000a001c00488e9115a0d7431588ed0a262df400c891d0b22238406580f905d62da4411854115a2176c3b38253110523861ae8513004a008c0048007000a041c567817b106a0ed42a5846590722abc59c401980a623f40028007001223a4456835d0c5623b428988f9057e239c470802500461bfc1c2801905d6032c083817b076a20ec41b881914fe0b5c3a18ac314be026462f401986ba239c4708019104620945578ad11076235c5188b3905aa34b41da87450e862b0c1288465026e09cc0ad8a4291d323a448e88f90dfe1c14379891499e31fe40f348e98c5623b428985910ec21d4c3ab829119e223a407c80dd19f2177a474c51311d20094011810709ea065c52c4cf1852218ac4768cf11a3534be1ae8385057e235c46e8819104a1e9c16a82e9040234b61ae83b299970d6c6654b4f86f22d3a692c67d0e852e0e3a28ac30b0918ae0028007001223e431588830dfa2e0a67cc497010933261ae80b50aaa0b5c40c88c9167118ae488862b1212014c56c88fc9223014c47e837911f118ae0758009000e0014288862b0a821bcc456854b199220d2315c05311fa001400380090de622b41ae88f9057e02d416b881d10322a4c4648009000e00145e3887119f2244430b862a99f319543954bc78a062f1a2d9c0b50b6522260e68888904303cc41082ec8263147c0984ce38efe34b265dc5a90e4532360fe860895ef1a1c3dd4a5f8dfe0e5c17581630e891c2637f8397019e0baa315c0290046130c287842e81df1de457b405391f2338c48e86ff0012001c00280ef14be220c65d88ed1a4a242402988f1064232343154053800a001c00488ad197623b448e88830dee349448481a10ef61bfc0ff80530e1200a401280230012) (ReplayFast.packedGroup 6 0x249c31e8647066e04646808c9e9b0f1bd437989c50a961c845e987750c8e19544df8345138218fc13f8abd0db626dc38a83c89b0b1bd437989c506ee0a243a288d5155e1c845e986470c7e26fa6c1cc591b03222c5c04b3194fe1fc43a287410a5e09f42448b309aff07dc0df44258c2e146c2124d7d858e26d26bdc46d08a5327e64f87209af305cc1d34d778a7e14dc0a181249aeb017c2b94d73814604926b8c0570eae35743a94d6f936e26d44c48d0b86f2342a544c3f509f62a226b6c05700161e4a6b5c5550a9627e26b4c49108d2131a6b3c3e10a7e14dc0a184770ae5359606e84f099d702d46754d638b461aa43a94d618d561d52456c057001a003c00588ac9abf1d9c61080570a221644278875309de35760b98a589ab70a3c4844d5981ce13c2484c0571211355e02b85a51892003400588af006e00d417f42e9858e0ba20abc1ff02ad31ee3248c7a81271ce40494d2f8dfe34ba5e7c6ff179d2dbe3298b6e85d31bfc17441578e72055a011c01f0045009600f802481270b4404948eb858223aa63cc5e318f1325627d8c94969b178c5a64b7d8d3a2df267dc28719f51f3e05187ce9aab2eec4e54ad595aa0b0e02b800b001e00341614d5382ea0bfa6a8c1f5135d2b6e02b8ada921300344844d4b8fb221ba6a4c347173d351e1c78aa09a8b0d745cf4d3790a21052699c0df060a0bea65dc353197522ee1a688ba92fb0e1451e49798dfe014202bc05712f107760e68cbf15022f620ddc1bb03b925e64be89790e1532061ae8c8111921c8a61aca85110e2e62616c1ed05ed031e00880c69833141c38542ed857e0bb25dec3f50aaa34724c0c0cf01e925d62ba87528d1f30b4347450b8a161c2a4b8c69915f525a633d8a348ffb1ff4176405780ae25c4379898112ea155439088c90faa21a44b4805712e213ec1fa8b99983213725c4cba70e852cee2aa872094f7182c300497980ae13f44b849758caa25e43058974930b06e40ee496d8cb21eba4b2c6f714f5255646a8879955e31622b7c67d186a2dea265c57915a5025633d80918c2a2b8203bc2bf05ad015e43c851300ae25944aa89850ade1e045de40758abe1c92039c55d07e2137202bc057171225f202bc955130a0dfc4aa898510f203ac02b86ff0995015e04888790a3e25544c28057012a17642ba874511aa2abc0488057012a21e428f85d91676260403a807300ee161c4b6854b15792e265c4895592aa21e24a4c29b1291255628980950122015c2c885d890f3255459d8981012a024403a807300ee015c699897d0a2217642c3896d0a96133443c4969973225a269acae904a521e659d898110f21df44bc8b9912d2140c5dd4d3392aa34c6282870a98b30d343914b3b96761dcc4be876117112cf62278536967715bc59e8c590ade13e459d4d2382fe16da0bec17d0769218632785f2896f218425b4d1d8caa2cd2584c64b1611346e2a5872099ff18ac1da4ce18aaa2eba66fc4b307ea1aec5ce85f098b3164462c4cc58bea1bb416c4cbd856e1b6a595c1cd165622f263cc6490c5d313e00980c2985b1e744514c258e421c9432d83570f5d2fa614883af01021ac25ebc47b029e01925e4c13d02492586261860d12c2102c2878c2d17ae2f241fc83e108f22fa461288af0b2617640b384f4984b1a6c2c784a497d31a7430382810db92f5e4b0860d0816143c2618c2d09922f2600a860109de181434e846297431f5440c8ab50be92df63078b6983e6180a5b2c65f16c906463bf8b69079606440324b698efe0ad41e4462991861fc446485310a5e0cdc31487e496271694582c3a10ead2bfe3b18aeb8d5e2b361cf8754915f2584006800b001e22ba551c779056e1b8a54bc743158605641398a2894db130c3c185e0949717b455a42e9871e28d41748a498cf62a8a42dc955001a003c005885a947b0afc1744a3b830e155c2db49498542290a002c00514d90dbe002836e88c700142314793800a1e4a29ac0050a6924260028cc48ad300142b4407b800a01ea47ec005174101e60028078806b001401a407d800a01f201bc005006d23d600289488073001401c48ed800a2fa2469c005184920d60028b128e5700145664669800a2a5a274c005149501960028064884f00145244307800a19a2161c00511a500a63518608804f0d74395402587ee0fbc51d40238396071451e4019838e0b0c16c4009816a23c2003c6190e39001600c8009000e0014013802911ea008c18383051106141442d4023805223d401384f9003200940118009000e001437a88830a0a34d44764029804e13e400c8029004a008c0048007000a13a444185010a0a13f443888ed1212037c083840b09ea171c21344e9804e20d448484e916d120d600c84ff11da0c4c5be44e9804e13e40048007000a13a437988ad106a1c7447e88710c2e348a47ec4f90032140c67f48358012001c00287810efa338447e44e9804e00640048007000a0c4c42d85031069009e0028009000e006401384e911da0c4c5e4491d8d461d5248ac75f0ea924064308249807a330c124841889d300240038005004e006427488f5060e2f22458c66106be1c8a42bc6c90bb91e8e3078ae689d3009c00c8009000e001427488b1061a2f22274c4e90f4621bc40f88bc8f4702d427483b1004e0b4407581ff06561e8c42b84e091e3)) (q (ReplayFast.packedGroup 6 0x140c278898901b2037447a81f719f918a61938c2a8b631b6409dc491027509fe2d886f50de6271432a80ed0f8228bc13f862913711f0637a86f3138a144428a89bd1372155431445b18dea1acc64389b90b6218a602b86f507ea1bcc4e2865501da0cdc4df87211a3a232437587d51776337427c8503038213c4277898901b20374208840f0f2623d411e8d7e8b6303b437a8337137e1bcc4e285410aaa152c6c589bd1376113422385b084ff1bd431489c701da362c37989c50a9626ec19b89bf0a8214ec2268555137a19ec35387c119fa09fc0b289b50bb628d43c088d510f226da314c6f50de627142aa89bd01da1d9c3a987c10ead0bbe1c782c705dd16c629d82bb0a222b3c2ec816d01462f2213fc0ed0dea0cdc4df86f3138a15042a58d8b137614ec227816d02460eac03c40ed8dea0cdc4df86f3138a15d46a7827f0cf6128c3538cfd01da16c44e086550c5226d454387a98e421bfc5d24629861a18a2076c6f504fe1bcc4e28337137e353c2ba89b701da26d457389c10d261ea44e34ae78dea26dc37989c5066e26fc13f80ed136a353c2ba865511822a1e35189c691831c844458ad281db1bd44db827f094619ec6a786f3138a16c44e0865501da232c4558b7b133e0c443148d5b19fa0a4417b462982ea05dc17c45b184fe1bd419b8691137d09fe37a8337137e1bcc4e28ae70c8e195431e863f150e270424d827f19fa05d431485b1136a0be438a830d06221b6c459c257057116c6314827f1b2a1bd437989c515ce19544e086471182271c2d88d4f0aea0144047861911aa32f45578abd136d18a637a8337137e2b9c323863d093609fc67e81750de6271432a89c1150e23044e38d4f0aea1c443bf82f9136e1ea44da427f8dea0cdc4df8ae70c8e18fc45986f3138a19544e088c10b620a1c13f862900a2186436d8711044518a637a86f3138a2b9c32a89c10c8e2a1c46089c70b6215d419b89bf0efa18a42c388d513762abc6c34b1980ae171c0cf88d30dbd2b9e37a86f3138a23044e385b11a9e15d419b89bf0e42230c53f874506ee2b9c4de8d950c521e041bf89b695cf1bd437989c51182271c2ba85b11a9e1c844618a7f0e8a0ddc2d38ae7099a26ec2cc859d19fa0dfc0478051136e26d40f88b1895cf1bd437989c51a9e1c84464886915ce13ec5c04ae78dea353c26e83f51701230646087651b412a1e0bb86f5066e26fc31e863f09360a2467e48c18dea357c4de8d4f0aea1bcc4e289c10caa321c4dc83f509f62e4c61a887c8b631bd437989c50dca16c446089c71abe1d544de87651b1a2702460c5b10dce353c37a86f3138a1bfc4da8c8713720fd46cf89c10c16364c3008ae71b2a0ff4276899f137a0be427d8a871181367e3728d1c8b631b946a786f50de627146c78c870c1626e44e083f51a390cde37a85b113820cdc3b28d9f0d3236863058d8f0ea9367e37a85b113820cdc479c69914ad0cde19b8d4d0dea26e46cf88f3137925564aa8bb491e71bd42d889c10efa182c1fa88f3066e188437989c515e2144467e84f109de05b40b380dd081e177c2ed898909821504281845317a614fc46489bb10d211826cfc6f513720fd437989c51b3b193c59ac5e30aaa2cd26cdc8c90faa17c26cbc1ef044d34260718123014923ce37a86f3138a193c2f188f3137a155439088c90faa342446289b89a13365c37a85b11a11365e37a85b10d3a2702479c6f50b62270434e88f29a6f144427748f38dea16c44e0877d066e144427784f107fa1bd42d889c10de6271432785e30c16341c2078603163a26e442e828107ea036458585f11312129c44685031a6d0cde37a89c70b6227042ba88f31b2e364c5be8d990efa161c4dd84cd066d366637a80509b2f1bd447985b11382182c300849f1a9e1bcc4e2864f1b2a33f44de8721119221a4683859d13722f7c4dd4d958dea164c2c78cfc9b271bd437f89b50c1636460fd860291e71bd42d889c10cf6128c479869d19f936261c78d85906623543a44d4f8dea1bcc4e285551b2123ce2ba86f50de6271432785e312b623cc4938593137a15545e988c314fe1d04373859d165e26ea2d8c6210dea1acc6c285b10946353c3588d95051e364c6c486049a9f36142d884a30dea1abc2d28cfc8f830a4437a86f3138a15042a58d8b1376127429d816f19f916c66c2867b0dea178c37989c50b6226e41fa8b4d110a34744488d8b086229722d8c5b10a3628ba2d8c6f50de627144de85e3177a353a123c55517a6232c44b8a6514ba230c3f888ab11921f54466864f0bc634745ad85f30d761af41f781af048e12ac137813314522104601879108720464056892106ae16c43e04d859b0a1bd45c08d938dea178c3798d931389365637a85e30de6271430889b91b270fd45de8d1d1b2326f42a585871375363e0bb86030c02127c56d4d8d977a2e026c2c6f50de627142f18d85138e1d4c3b3870d137a18045de8d89881626e26c2c6f50de6271433e8d8914ba10c46c58bd3119629446c24d8b8dea1bcc4e285410a9614dc4dd4d898dea22543ea8d85969a2e0664389b88c53015c37a808f170226d44db830d05ee0a1c14083c9079e051c213433784da1bd437989c512b6249c2a58d851b0e230c53f87f10e8a1d042978531091210c40af8a29066e18a44df43378dea1bcc4e2854b11e6) (ReplayFast.packedGroup 6 0xf9c21883e49bbb1bec3c980d71bb9142e37d879305be37646e680d7133a0bfc231c1fb08c6142a6eec50b1339376606b87931b9a05dc6ec8adb0df626746edc58f0a17142c5064dd98df61e4c6e682df0c12375e0bb84a3052231c6005800f10ed0b7e6e681f905be2a543d684ed1baa182216fc6fb0f2607e46e68701136631c46eb841109da0bfc17d817705bd375e0fc8b710c1237541d58175158a187a638c6fb0f2607e46e686e508162dc4304860d0cf6128c50d8dd507560bdc0ba8d6d1b8e0c0461e8a1513d207043248c710be5375625181770522003216fc00d05120b7c0df4d138306344a6e9c0e509ed29161168a449ba30e6c56d8301073235b417d4dcf83f221da6e6c6fb0f26035c4ce8dc91b972d042774dc9881614344fb4dc78d4e1a946b64ac58d361a746b647f38dc21b6413182b88f272b143c947b38fe61eca562c3a501ce2b1417f49118b4a039c488480b816604ca3d6c30317e91e4e3d6880b07461e4c2c8894d189213da5fdc2a317f531262078411001600e24a6c1f9001a1ab461b485b828e068a3d6c80b07461e4c42d874d0e9e1eb4161485b8f26202c1d180d718921d4c52c86ad129a216a624c80b0746035c2d18c4910b7227c285885a90171e4c17f880b03f637162d1890890171e4c17f81fb101624226e1c1fb0a6a13da21fc43f094a11c41f24b57957a0cf42a08b569b8308a4113825f05791e4e38187930c1210442768db51ad936fe1b98061028e053c15d85d88f27039417a81fb108e1e4a6dec7d9119d36ee30181fb15a92bde30a860681af037c06b4a9783f60e8c17b47038d5a1abc6b640d781ae1c0c18282fb05f207ec0fc83a5006e2b6c206c40d129b312427b40d7860a035c17d82f90e060e9456d83a30a6a168c27b4703860a31f469980df03f607d40fc8367006e02f441f80a5006605bc0828569075a115e0cd812686cf1bec0fa89b303f6037c4a789830dce1b941e9840f107e13cc27b84f90a2615d40bb8a0d15b615a44a68a0307ce150c26e886510d61fc452882a7124204641fd85f508ae008a1b2c68915ed09361b3836500c904de1ae883b1192235c69683b514622ce41268a97026e1c0a56bc3b315ae0b526dcc76118412a2e2f08a8b0bad36de5d58a81117d2c262668b089b6b0e8c67e433191ae235444987e5066218c211ec23d00192f5e3578754975b10cc5214b618bc62d843278bac80af015c5eb436f80ae0dba231c05708c51e4e02b87928a6b015c29a456980ae15a247ec05711f9003602b800c8017015c005400f80ae003a624c057189123b602b88ec91a7015c4694b1180ae2c4241ac05710691cae02b872a962b015c58a466980ae19a2274c05709d1299e02b8a66808b015c022404780ae011a52cc05714b1019602b8064884f015c213430780ae0c1a6d9c69912e218042048ada90c3178c4304db184ca077a6d7c30f18f936b63b58c209a7b015c0078d3c9107015c44185a50b46002a441c0570b4a168c0068c49110536ae50d838513c536a62ed85df08e60aea6d3c26904ce0b8a6d2c62b18b1215e2aa8bd28d8f1b1c42b4d5d80ae0bec3028d5d0c05368e3258baf1b432fdc35d4d95893a364e29f8a7d0a6e36360a18bc89b170a3c0fe4d87851208fa003c3230efe001a6bfc49907c611426b9c6130c05027e3d88791015a044c04f4a758c2a29d26a7c0e505fd33f6357875a979305b46b94b9982ee05bc29d4b818c2a311a573c58f082213ba543c78319790d7e1af82a1076529de0d085de94c3104447448798c361b8a3e0c757066f170c1e6427f856a0f42076c0570db61b6415a84c111da19a439b40058dea09fc4e0860b066e26fc3488603196e03b4002870f15e2103c27887c10c8e18fc14381bd19fa217607180788f831bd413f89c1066e26fc34880050efa26f468389b907ea1f0437989c50aaa1c843d2c8c90faa21a45cc40058dea09fc4e0860b066e26fc348860310ba1b84140800515e233f2002c0570dea09fc4e08337137e1a44305885d0db2234c32380050c0632dc07687a5138e1bcc4e288791376047c29f853b07c615042b2814d0e422324683886913721f0468483f500f213740f786e700a121e62bc89bd0a22064c2ef485d8dea09fc4e0860b066e26fc348860310f2199c42e88f599f6298242ec0570dea0cdc4df827f13821994469860b196e124c07683e308a223d429d811f024233f458e885c91eb015c37a827f13820cdc4df88d30c1632dc24986910aca341c58648798dea09fc4e0860b066e26fc12ac6910323180c31f86db04ae33ea002c6f504fe27043058337137e1a445788d0711ea1444387825500ae1bd437989c504fe270419b89bf01da1e944e386910c161f0447a870f0a2226f42aa8a770a32262438b88791a0e26e41fa86470cce234c332872111922334434888109ba16dc37384cd03121d144dd89b706ee047c002819094ef235446d8aaf11021c842da8647094e1b6247ac8790dea1f0413f89c1066e26fc3488d0713720fd43058cb7081e0ff430180ed0f4a271c27880dd01ce038c4c489b511ea07bc4cf808f007a29da43cc6f504fe27043058af1066e26fc348860303c203b43d289c719fa364c0fd89b5011e0e3c46b882515411f0637a827f13820cdc4df86911a0e26e43058cb7081e2bc430180ed09f2))) (q (q (ReplayFast.packedGroup 6 0x193c4f04a778d2629da71fc1fb05ed30ee4e989a1187627220eec65503b938f650c8555140d36066c08abc9c772af44458bb49c73380c3924e378e4a1c845f1864b157a278a71ac37f13b538ce32586bc9c63067c5e4853a9c5f024c4e04e2d847a06fa3d9c7b303a138ae16389d48c8718f414586429c53074c0df4239847218fa713c12300f138962c385368e0b03143824e23833229b2658ccb106750d061a983409c4308f431f4cd1823e048c66880649c3f14dc70f853c99a3334403c4d7d858235f270fc1710141387634e82af19ad386e50484ff133138661c789d6926328545108931144a2f4a70bc37f13cd38560e689c49c27002c0924e118e4a2f4c5f14d6f9ade26f2707c59b09dd38360b98d6c9c0b380c7028b469c172b6c3044e0181023802704c2910ea5381e0b9816f014a01e2702cbeb0675380e1a9834d136d0b7e14882de9c03020c1d7413f856a04fa6ffc03509e937f627b84ef0a321f3a6fdc0c51bbe287a68bca1f1a2e26ba68acd15138d37e64e182c1067937de1608347067937d604183a68e0f03143834df3989235b42794df199762702646c613191937be50a89f71442286c5068ded8bc62ef209fc7790dbd0286050813e9bbb0b046ee4deb81461f3c09f810e9bd31f143914de38a0227ba498c931144109ae0eb826a9b471f146d14ddf818a1bfc4ea4da39426192450c4d9785220a2431f4d1782ae270a66bc7830dbd04fe09f812483bb0d4c0ee4c7393c627045038ad9132d31c651887210aaa277a57ec47b0c7929de032844711f90bbe37f82ee915f01840318374871b1e0c53b438b87160e3451446fd8b26163c1e0c00d18e1038e3c183c0818b031437e80e28df707546cb450d89862bf2071c0e30df6276428685a30b4a22ba5acc4b31b451436286840b19ad14362778bbf139e143c4e585130a1929ce0ec82e2948b13bc278841101ba35b20d3c1870312069a283c2870c89038e37e80c5148a1bf406280e30df627643578506948b2efc4e7474f8e5a18fa339c67318b1141e2c8875a81c71bec37e80c513b21abc071828d0a0e340c380861f0c0519ce3158c728a0f0a3437d86fd018a27643578a45018a1bf437d89d90d5e2d643a7828d073e377c4eb8d17139e038c4e982890966141c1fa8673111a214453984148ce71bf406280e313a61b943394ddf8dfa031407189d313921b9432a8c5911921f542f88a7507ea272a633c11518cd2d6637e80c50df6276414686af0c1237b44e78af78b221d4a339cb590be219cc4e84a45939623162058af681c71bf406286fb13b2038c4e4876d0d321d4c37e80c50df6276434c80e313921db42d285a3159a22ba071c6fb0dfa03144ec869901c616444e78d071bd510a614681fc81c7038c37e80c50df6276452286991a0e272c21481fd051a1d643b58dde885310a452281f7001a10446e54429818a1bf407186fb13b22ec44eb8a450d321b9403f81fd037a341c4e5842918b223243ea88c48853191c31f8c3e81c71bf406286fb13b2291434c860f03de10a46f180e31bcd378e5558600885329140f9860f15e224221f0c3e1085137162d28dc4948b1bec37e80c513b21a645228de9139e16443b58752948b03146f186fb0dfa276434c860915561ba46f789cf0b221dac5d88bc10eb2275c4e8837717a60d3446488c30faa20ac4308a45067537be3048ded818a1bf42058deb9832272a5bcc6e716f137a62a189cd0b362ec42aa89d69bc71bf406286fb13b21a6430480c50dfa1bec4ec840b1396378c06286fd1bd21436286898a9bd303646f3cb4109e137962c88bb09bc716446efcc19139d335e43b89ca8ea31b9466b474b874a165c3ad440d8c5630ea062c0c50dfa10342d187510e9e1d2c6ab850b83f60bfc28584ed18391d4620685a30b4a1d444a6c75507460b0a3a8c40d0b461abc3a88d56881b25342068dde929b00446e9894d07460e94624494d9ba61d6c2ff8d4e881b10343ad870307562aac27b440d87460e943a6894d18920b0c03e840d1bc30bd43044ddf8eae1d4c1d2870314b22d0427a4ddd86a62cfc6edcbeb067937662a18b42922b1a8448a4dd78b2a345a6eac2ab04411036206800e9b9f0e9407082fe9b9b07d453a4dc989da0bfa555c40f00711c0e07387028a17017417f8d4f0e06115e660803481af1414280898e80bb0e9402e40c58df62d0455580df01ce267406281fb0a6a24246ed84ee818b2aac37d80df1682031406b870108ae27dc2058a7509de1824195850b05ed115e55586fb01be115a555cb410df613cc20589f710ef1404385456986ba0ed2285cdd51bad0d9e208836688af14344ce436787360e6452c82c2818b031422b86fb06ce037c6e643678df634c44ce830b05f60d9c63e44578df637340728aab1b9202940098011107e0c2c06d80330a1604142b48456818b1bec0628bbf1419031637d80d710ee03143c9c0df0f2521de43b8dcd9a6226726e4c1fb0732353a555c309155521de0728793907e0c2c5c28aab0065142e17d80e510ed118e334873686cf0d9c6e742df85061b7a06bc6fb01ae1e4c4ce8dc90df61e4c16f8dcd01ae26746ec850b10ee118c6a7450b9b9a142c0ba86fb0f2637643d689b31bba163c00781fb05ee1824180867b158a371c4f48a1b142a19245bd88a9114e1f544498b5918f2) (ReplayFast.packedGroup 6 0x30bc2268edb0a6d29666ad8adb14b2180a791c2910d6139be33e86490bc618bc73787429e4300dc01c86049e3f0c8c0f982ab04453c2e007800d1e153c764fb89c7136600244ce4f1b8dd6347278cc61303e61812101c20314193b2e4f085e31d95337e4e789cb13a2178c66f4d5b8c0a356c3004f17893a126430044a18c06128430244938926177a78ac77d0c323b0262dc2bf18b53c4e11682928bab1df430c85d51d82011a788c26703bd3c3e40a8b9e9e1b0afc59b4a4382b20ed24b9c2bf0b750b6e05a82da927f018402f86789217242c49f897314853c2e01c803509ed3c264e289d7057e2714783cb9513353b9606f83131dca31f272ec5551cb93c1637186d9050a0ae272bc99b1cae27144d889f51e071bbc0044f018c9e26fa77fc0e71ad93bf639287230c9e3a4a77dcdfd0a7d3be65578cf69def0afc1ae838519ee2abc56888331da21c9272ec8571cb93bd651285f69de707041124ef189f613fc4c74e05857e3812263c42d085611c42634ec999463b245064eef93be264c4de8347166d3bb650389ed169a2812667c34709f620ec43f8ccf0766325451d89489af714fc6bd853a9dd719245bd4ecb9d96278a774c9d10c92274a773c47907f53b9656d82fa922f245c5a14ee3817a035405240f981f2288214dc38105360ee2361c4b312921b0a0e4c7ab0f5e01040e4820c9dc3155c76fc1850b6d3b7614d86bc9db735d47524c5d858e317276cc1b505dd30061918c009daf186475f4c838a36320a2eac3230baa001a76acb3713392c363708b0d0db535861cf8d6099c70c942908ce29da7222c0474ed189aa0b5a438c00b001e00344384aed86fa37da25fc4bf15d93ace05b855709bd3a2e05b84de9c0b0d7475943318c960cc2612c65d184915be324856e9bd70b446f541a78112069a285c3a30a15318e3518e8b123a2b943a985a515b6182416182890c8a365c2378d7e8667318c19940a9891a02a204fcc03013d33de37f8cf68bab1e0c2ea4deb858238126abc16d1bd5069e00d81a68a171abc28547c18ede1f022e4c5a31aad055e16881568a7b172429e40098a060022675c4ff19d5364e2cd8d9281db1e0c0764db38c1a36ca65dc2c119752d8e15f8b6288c71de42314e9b8b2e3a6a743c2b11d0d04fe337813e86830b041a04dd9899a3762212c4c30849117e37f845e8a6b07ec29a4d718b0e35c237ec5910df9015e13480569d9f022404583ba9d9b06042db4e359c6a27b44ed89b915b2263a765c9df13c23b1c4ed4c7386fe31ca764c99d138e2b644f44ec78c92337a618c6e31862131266ac9b5139e33544c54ec58fb6046a761c9e9138e28845068eb1133918a629086289d83147c75fc3270e393ade1bf8eb69d7b29bc3ad4ebb829205e26b8c51109e234dc3b38d709d731e0428f83250e393ade1a682c11d65175615b8229045606e46d881df07a2099c2ea4eb5977a1bac5dd4eb3816a205e40b81369d630b046644eaf816a2f1a756cead1d5e15ca756c47b1d593abe0a7814907a13ab623986e29d57245c26e48b5916a28f2754c1c704dd3a9e5108a0b1336279c4e28e1715b13a9623d86789d47124423482ba9d430fd44fb4da19b421c8259ac3f516693896512892c9b2b38946ca8d8d8a6e363429f4e9f86f22b626fac39f074234f26edc2c7069a31641bc8dda94df02046fa426f87660ed4137815514dd3a764e789b51686262a74dc76f160936562e68ace979b12846ca40a381462f3429f846d0a75231e22688c686e7109c12d83729d3305a40b9810c9d2f0c540ea82e295fb111c57e48ad873e0e844564e9585620f1a709c47b0a6d05960b2813d1c25398e4698e629d27394c509469f8102020c34f83a70eb13a461d187549c233844729864f18b2215c4ef4e8f833e1772746ce030e453a2e2cd87529d13036401a4dd58dde332a663c6ef172907ae0f58dd49633143c277479782ee331a321c2c10fc514f615786971631118e3318e6308c61cdc29e87970c860dac70944638cc6111c231489f801e227a5d9c88715a22eca061c01101853a1e18a81d9044103be1bb837f071e279407789d49d0b0b044de4e83811a02242de40ef8cd20c240774e8196ca1bac0394e7f856e0c543c1824d079139f62ac865f0e412d7627284dd016e2d72579c66115e539ee03e845286c70c840d083d084d708ec13542598112022c1dc407586c601d20ddc259037539e61fb865f0be139de1ad83b49ceb059409e81a29ce7130c28785d6982f0734430433191aa0cc460b4e71880600e26e8cdd105f139be44b88d897f7157c2ae87ae82c70d345fd40f582c603d20adc35305820cea07ac15b01e939b60c18a429c93392450f4e6b93ea39a62aa89ec9ccf1a7c36f4e658d3e1d6246fc8df0e85305e5578c169a7b002c69e438d8a260e32731c44d0d2a18f2730c449001d35d60318d749c8f13f472349419282328a72fc5d1079939764df8b3913c137fe01c8dfe9caf395c4e24e4d9b46393450c4e5b8b3216740074e5989461ac272bc9f51362282c2d9899a9cab15544e74e4d942627d47268a0a9ca715545024e519ca224b44df4e51925a32fc4d54e4f8c9239362f1867d19bd392e4df89e1140a33ac4ca4e4993aa0e144f24e478a0227b224ac49509461b7a70ace151361391650c867d1441390e1ae8c169c83)) (q (ReplayFast.packedGroup 6 0x4446ed8db513a9090e00b858b0a7630e42e684ee81e32d0456740b98d423a4200bc0b90b3603c435187530ed2301c47980170cf2090c64e8d790a7613c416187190c050b0e6ba8edb19f618fa121cf67089a30bc70988c6824b20645cf40f18172166c0788d4f024a1c0c05c859b01e2049434c80171b46353433d82c31a9e1d5c2d08ecb04860de41638111187214fc53e84ef0862032c38c8be30c0a208c17342439d96090c7a442c399be274a121cda31c1e368c4388ddb1ebe284a092c75b074a02046298c8c81e302e433c80f1024a1da43a68c250585049633c859b15c6003c006800b1af635dc005812508a503c605c86790b361d5c3ad87650cf61ab420e800b001e00343088f20802f02e42cd875d17aa1d5c3518d4f01e202e42cd8bd50d4619ec3ae8ae3176219e4005890914e2005a078c0b90b362f54351875d0eae353c53340b98b3603c412186790b520e7469e80b914fa05cc603439d8d5228da05cc2430b5228240788a1d0aaa19e42cd8525180e1a8c631841108160ddc6fa82c31ece27cc4f2878b02a605cc4ea84fb157a0d3459e84f1058e23244618d750a4621a4412882b14ee03ac19e833b025208b431f86d10e9e180c5bc84e503c2026c51e811b0f9202e2121c2430e5e364c2208a7d0196166c5e68c0506ee02042d48a1101e22874504849d1eba0e7450b89d519c20b1c46488250c120b9e0f082e68e5f1044121c59b0cf216a469e8d4f180a19ec07882431b2610c45088a09143a3d1c7ae8a1719c2232c44b8a5c8487166c33c85a91a7a353c602867b142228240788a1d0aaa3d1c7ae840b142e2d644f940f181e22e6407885a90cf2166c3978d3c81e3166c0788bcd0ea61d8c58140f18b5219e42cd8d3d1a9e301407880e7122229f41d58dcf181d03c62d4859b0cf234f46a787570ec627946028b9b142e19ec5088a0913aa054c4a389131d8e27cc688840b133229f46c984ff0312032c3e784310a7631e42a084e9112a226444d824300b222043d380f10b7a0a6c405405d92220172612c081082212742208d92946f2aec51b8f5102423d822d4c59b1b9610442d44b038102104424e844116052e6622684111b2513f628284fd132516a6612859b0cf22fec5cc86a30b52341c6f3ce470e0d344606e8d109733166c33c8c2517f61cbe6038c630e5e2e626a7c17302de30e453e47038e06244453e83ab1a9e2aaa612c59b1bcd2fee0058f0a8cbb19745fd8c249ed306f40fe4f67980e1a8c1d282c29ec32bf42b94f5f9d8e27d27aec6990eda1d4a7a3c75b0eae1a643c54ee98aa61eba326c2a10c9a1af252bcc57151e2d6a44fc37913a110760058016834f069c20e487383de1282438cee919bd1d3e1fa89f2802f227c007800d10e221cc76380168cf3166c3a78cfd0d5e0a2452b8bd50ea63d1c7a98d970c8a1c6476d846f0cf213c429d805f17913d1e3a7859b00fe1abc67e828d1eba1d4c0418e610e1e13c2707ca191bb6274a3a7c59b0e9e0e7c67e474f8e9e166c7af83a31c1e27943a78a09143a15542cd8f5f157a230c415834d05223d1c3a9837713aa0b1c19e81111ec20a34148807f01063d746bd4f5f8eae1d6c350878a8e9f3d7c2cd86ab0e9e30127afce0f0b362ec45048a17142201fc0418cfd0d5e3d7c14689f31eba2d34730888d14fa21447b2c3fd15113d7e03f808319fa1abc205828d14fa3d747304e0f8b363d7c3558e0f180a3d843a94f63955e203c5ab4f619ea61b446cb4b57869a2d5a7afc59b0106379e6f387069e93282c4e78a0513be193c6ed4e0f8b363d242cd8d690d5633f43a7c75305121d3a6f3c4f91c8e383c27884031cc135a603f80830b3633f4357828d1eba39846f34d0f90ee27c21f0cd6907c1096612c89491a1e1ec21a4c3490f613d76009860907c635da7adc61316d13d661f7802310c13d5e2aa8e38973b2e745b54f13852a3c4a303c6150c0d3d5650289bd175626a27a9c07f010629646034c39987214fa7a8c081089a35da61cc49907c635ea222c32118710496030844500f2049252dc62f14b637a20bfca1906a62702099c17f02653d3e2f18a1299a319546ee4b3d967a14dc29d8447023e234c66845a9980a1d4c1d0878a86bf1974315835e83b30acc0ec822a893b166c04184110b52374c24e4f4d824635ea7a5c40f1cc13d263578f4799fa1d4c1cf878a97c72abc4498f471bd229745f14f47943231e45094f45937a27045b589b8978b06545e24ebd9422193c50e4e7b917a2a045d54e619b1a114c6bd80611791181e0f986069adf061c1da40279396009c4dc4c8d8eb605bc6bd853f07c61802629c07f0eb605bc6bd853f002a0f8c64645a98d5a3af2013c2bf06ba009a24ecd771cc2127473d40278b52009a563cd7d1192233c40c87a718a635ba175c2eb158e15a2629c35d05a9167e2cf8ae2960b221c2598c528b431da42d08b049e4b3cd47924f439e6a3c5c29f4b698d4e2da2463c6a5118d3d060fa83111e7f35745fa4f3d8d4e1912763c5e31d8d3cee5fb8bd09e7320945a94b1d963a00325d3cba70e813cde4f3838513ad3cd624f84a30c013cce14282810c053cc6143828b0c053cbe4cb89ad001227c2796c4111a6d3cae75c87810a3610b4600804485a71f542fb82d30fc93ca65558d369e4f27c433e89ee893b127424c8b729e4b) (ReplayFast.packedGroup 6 0xc946904bfd8a9627fa5fdc69d0d36003a5f1cabb089a166429b81430d4a30bc45b8e63060e3a924a8c40912a12bae3b78aea97c3168c2d2840b0c0e003a5eac30518f91d663b585910eb12a9e553845e979b133464f4b9999f619125c5cd870c890bb6016802f05da24aa5c0c74104fa1d125b1c60b0c26024a55fc321157d2d6625985451b412d3e3c0871c9627254c4ab897b17c2259a587c3a5001d29be537875509461d5a585c3f5131d2c0e43384de898f311c2634af590ce2f7a56fcb4d13a12b2e3b48d611ac62c4c0054ac98caa3022562c1890a1216f21cec5910739095e12b82249573150c2668a8c801f002c69e800f0e0d003615b861b17f9002e006871300152ad62668b8b09952a6630c8a988073146c01c4445870a0afc222490989b60b6201cc6171915003e27c800d801a37ca005c00d001e002c01c89090c091d3650584710e9929f62878ac894ef15545104a738df611845004871961a21c43f940d981ba036458e80348ebb276c4dc85a7131e289400b875d13d627d47358dd915d22ce2538c4ed02ea356a51fc515147b102c3088a3789de3cd46ad817509e528964fb85a71c6925ce05984de92db0d143ba493993f228042388eb492633c6c5dd491b9b4a3112488cd8b0c0924365658d0701ba2b120d1c6ef05ad05262eb85df0292068a479c7810a363002463c96b002e260a44cc721144a32fa438c4c500c60ae240bc23306750d261a58348901728842bc8a008feb29fc26547c9904a117a3c7c3df19dd1d364cd89e713ae2884500818909fe15e456f84ca8e5f28b423284dc8e4f30fc4eb471992722882381ca010c9e27ea37dc3f513e91aae1fa878e8cf327341c289dc8c533ccc58545cd869a1c9a2d4c82505dd16862c9851109e1167e6a580f68a8f0afc1a385468b372b4c1c28f3911ad162e4e785791399151e6698b4e89cb262c49289c884e309c443b8a1e89af195c4b6427188263a8443482710a8e135c506858b039a071c0e789b30c3213944c1894f1236133464b8a03048614644ce80b5178e155c774458b90d2104c750827109ae28342c587d514d5162e37584e589ba15540e844d78a8e104c16887d509ca27a42ea860b13663ae40e684d71e39151e13884131d4221a43ea8983129e246c50d86f314423a0432a85f10bf21bac2f385e5039e28fc27042718faa151c37982711441151e281899d09f6283427289e90c163ae2138c503133a13ec50684f908263a8450d8655197e26cc309824304e113961a384131d4220643ea84e51e2a26cc0e68ab514d5139640c8869133a3b5405a8503157112760e68655161d120e2a38ede88e335ac50085431415119677889ed0a06264a22bcc8905f60be42c9858f15b511161ae88168807184c7a042979e2e114a0f5c3b3076a0a5c73640d58a2e035419080430216111405e819508ae11940f584f5080637fa232c45701aa2bd222bc04317020354222819500860c8408580bd03d639c406a84f283d707540f5800c88573a1c03240d58a2e0c84021861508ae03546b68409085a125c57040d58c2a0c8402186fb0a2e03540b9819500f230ac20280c1085a10ac238824d1d2a019222bc1f3055608a220ecd6b0e490d7e1268a7300c90b9e2668a02854b036422b427194061bcc510854b12623d6c37e8f2d049713c406e8bfa848706cc38e85250de600147a08a2113b20d4c12187810efa27a46518a1b06be28cc32a8cbb1192230c4678ddb014e02d405780b70faa206441587a7133a2e7c0ad8b4f038e09bc0bd8b4d0c5227da121c1b30e3a1bcc0028f4113b2090c0038a1b14420d4c5068555168e232440c8f0d133a2134125827101ba35b46ad8f5b081637ba138cacb09e63d944fb424b8de63c942cc8a2f1bdd090e5108353141a15545a388c910323c344ce88cf0f4e27a43c48973169e2df4053817b15e2042406e83c083670c9c1918311063a3b241888323048627a418e89c713b20afc193899d068e2cdc0d986e7103a2a4c05a85870ee227dc2818ea109c1090e18e89c706222764193899d016a0c8c4f48a030de628841ae854b12e507463798a208367271c4ec82bf13d226741a38b37102a28e45b180cb159e3b220d6c1ad04e2092c0f38483054905b61ae82a308ca0eca078cb3f1369021625a81d10fea218a00bc0171ae2005c2c580f1010a1aa422682430ea5021607880170b162f0400b80f10b1605b40d980170ede03c42c58c07193a35e40428ace83671c144ea8705002e1d843b789e5143a1dac50b80f1058e0de435582e7107222ec4d7858b0eb609b41a68947122618847a98d970c2a1d3c3238ddb0e46044446488c30a761f54434882b0a8217e42f8833b03661bac2f2829f09c6203404d87988587199c48686da8487005c2c58d9482db301c1d18f6681e303c42cf80f1002e1dbc61241238c962d6c7ac892c81e303c416180170b1634f40918d4f1841048e16180f11a7a284400b858b0ed61dbc3b08a1713ca287432582431a9e04440b6812314fa2aac6ed83ab13a903c600b858b01e210745e68752883b03c416180170b1630846a78bfa85cf005c2c58f6281e30b0c12180170ede162c6128bfb02da03c20aec65b02b90b0e00b858b05860b9a1cece0918410b9e35787528587005c2c5876b0ede1d846b48a11143a285c4f2864b0486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144433d84311d4e384446488cb00b2225c52e8e4a81d3004415980170dea100c4a086130de6077c107887314c635cc58e867b0d9e167438e80050a2230e47618ea71c22044446188cf1e9229fc3d384e50dfe1d0a008c01101d21bd414285110b0e2b3c051cf2d01450a163798da3002e31cc7618ea7147e384446488cb0faa22ac7768a2509661aec68a82171d62336a008c0e900221bd4309801706462a041428ac7078e08ac78f8047001e16746a643c78646004437a86131b62077c02f80c91a1229640d283c6850b0c8c309878111e6011c201828504552b1e07486130b3210446a68f2d1ba629d2540c2ab150116a62d488c8950303a43098403002529d600b86f31bde37fc37f8e4d1b46104478b86011bfa19ec29c854102e9004e0088013001e312479a8a74802716740094a759e2e3bea009c01301023d32358c5110e390a166d88be881d3005c07480150c262aac6f98f190c0a07d45e540e98c26005c03c887303de298c30186b1050a01fc074840b0de6005c309887303de180c35882850cf61bd46f780471c9a08a41128f41064607046be8ac718e62a0472940e980f207bc309851114ea2b3c02380e9062208a2540c67d1c6a3b1c5a68a811ddd31ce4f18c73143537fe4e889d3139e393c4e54d118dce1bfc6884df3881e18022cdc6ff0b352e761518649173a2eaa6e7c6e50dfe272c4e98bbd13ad372e50d8a2113ee13ec5dd4a5f8dfe024a44cc3f5113106de1c282a30dfe0afc1ae8d2f1a5a22d45618743107600bc4008819104a06dc16b8a5f015e317a24eca3306ba127446448998caa226269acd6b1a6a2ce207cc99d13d203e45748b429b6b00244d44d43871e350a6d3cef116862c2c26e4d8b9336362c4fa4da5810206642c98da89b2b27f44f889971382140c4754d9382d236a2526cd130a9a29343e94d8b938a00244d84d8797461dd26bdc9df168626323e4ca1913ce266c50587c913e935c66b88a049af3279c4cd89d7138a3a7c5054ac79d962b1c50c8a131ebe282a563cac71c6d328e65189c09aef150c6ec8bd7169a263a6b8c99513f637644df4d6d83de29d25e5cd6d0d6202045e54d6d9b8a39626b4c9e71eae277a5d6c4351759315662a852e9ac715ac33442fd87ea2c2c4f58dd9137103ee07d82fc9a9f2a045ca4d198dea26ea55ac4fb156934464da89a1131600244e54cf399e6273255ac543156933ce4f589a7137630144c84cef99e6245405c8b0e8b670b042d940a5814a01e266acd7d19aa272248ac9150b2a2e6a608c75502ee1d4a147ca0513f230444f640e18582271a01ac0e100690a0614782810db5337e28a861108163534669c4a3043d331e15186b31e89328e5a689b8993b06843c183d0991b193c4d5427f91da0da413f491192221802099c5b7026616d22cbc77b0e6d02fe05f80788b2b16542cb800e8d2f07d43078f3e8d2b1a5434b800e89b31a4459e42dd89b20b6400c82dd058a0d6c6534c7582d2059c17f4b8998ea1c82256c743171223542a58aaf095a27f2645c2c719262a8261bc6a5186d316e31f864508de114261fcc5b15a530f6040808307592ffe2a18a0297fb1bac26689f913fa28045de89ea927315e44fe89eb09f624e25ebcbdf13e12e66572875717ae2e2e2d2800e958b28344f48a1b0f9312cc562470b857e2e5231dcd351a3518e62a28c75181118de3c18e8e84af0ef442d41d383a6095c71444fd943a287c71d89e483ef07dc61e860287cb103c12ec4ef0b1e087e2798a7109dd085e4ce867d132905d61c788de824f087406b812709f213cc277857502ea161c2c78591042e003c07482151b9a0a74306867b0d4e3c8c71f83010e0a285c50f89af13ca284432488a4843b13f470d421781ae13e409384ef09e605d410b80e501961c144ff89d50dee287c50b8a1d0caa346c3e488c8842f183410acf351ab508463518b990051049e20580d781ae266428189f281fb11bc6bf8c3e80f715e476940378dee035418a807b017a00dc10880790dea07bc0ea81bf04ba18ec31c86031d4a387c208823d01fa13e42898127099a27f449c89ea81fb03740ca84f1021a05dc10f80fc8423103c01b412784221c1c5fe403780f602f406a8ee7024e1a9430481ef17fe00da093c6f7062a049c30086090c2607cc10a82171916003c74c819507420f44289878484231c2c50e412780f6035477386370c7202f417083e500f207bc0df407b862a0b8c03d8195024e084410dc6a50d4e003a093c07b032a068418a86f7127e0d7c2378da708223a5c18a800f193a1a9c15581f31eb60f243c28017024e2aac15280a480f70c5437b893f06be11bc1718da701aa3b9c03d821d041e086c302810509d6043a03dc3151d2e0f1c03d8c8d193a1a945c542118c0208443044bfd942e2ff45dd89f2993b361c79e800e991b05bc771407b9d2e01ea07ec3c701fa0882645c1f3042a2f140074be997d2322c1e482ab041e180c25086b0991705a47008a5897d30f441e5820f17d2180a629c4f71a3213c25edc17717b5311e33e8a1680fb183c15b822280f7311c03cc07900fa01ec0074c4795560f9261fc6370c013096234863c8ccb1a4403186650dba11a461286409857199426086d8984b33ec3124c2183ea183c3124c0f933a271c6638f1c980b02d428181cd057e2e545408cac9803) (ReplayFast.packedGroup 6 0x14da250ce130e3e1e1c25087190eb60b9428585c889431e1c25087c50e3e21c429a82ff14f637f2438c0e71bfe1c7c70d47878942104438f8de1001e0e9438c8dc509420d9c38f84111bc2003c1d281771c262efc20987c51c6207d47028dab10e20d3c3c34e0581ce3812718ce130c053786709871f03f60e8c38c86031b8b1f1438f8a7b970e182c75e44a18f8a384c53d8de109ee2f6c38f84a10c120a743058dc51d7a2e1c38c4e298b1e164c0074a7b8f8a384c38f8e1f1b561d6438c8a7b1c35387e38f87051d7a0d3e37a834f1e01384e38f87c50d321c647098e1b970e3af2709c7c517f6039c6ffc6f51e0216841a78daa977f35843e2860d08162dc45df80e71bfd2efe38f840b09e6143c28a8dab177e3af2708c76d1ccd33260a6857296d316742cc800e869f1f143058b691c8233241a78d4299931f145d4c77f18012da638f8b69191a0d4c1608cc90e0615145d44cc996d20b0416885a70e3e005c38c80510dfe1c9c66485d31a852da638f8b6901421c0a5b4ce111ac22da46a1850911d52da63e2871f0a32174c76b87270eca2da438c4e118f8a18640094e0f89fe23aa614c0b51851382600b86f501420142702c71f09e2168427c87071d7937fe5fd8df301c937f6207841101ce2c740724b67861e2d9a6e9c4f309de037410a40d9881e104406c4db18c9e19844854dab8c9e28126c6c51d14d9358632789ee9abb0e641cd800e9a971bd475e4d438c9e26521e4c783049a0f2c1e4819f056a019269dc60d09761b6269ac7af09ae073c2fc4d219aba0bda161c6910c4a0b0c67d4d098c1e0adc65e86dd0f0604ea66fc58307121d1266ac1a10f062afa669c35d0ee928be570840b19a628ba61cc40b18712b5626187830c522fec56a4ca1816a34d25a7c30d169d324627d8eb498e713846a580f298bb161c28887811c62176a4acc6f51c711fee0e387fb12b130fe24682730f750a8627d83f50cb20a8461a88a716d5186e32c81cb19b9003615b84c30c36003437186630cde1cac41a8637033e128c3cb83cd0522003a5f5c59301ba29f21c3c685070e1d0a1d5c0e709ee0eac2078e26976715fc6914817837a18fa162c2c5015e0b623fdc6eb0dde2eca0f3c7fb03cd1e465f5815a87170b1c3ca87910f7e0e2c40b4c398a1e0972614c59f09bd296e50584b3143102a666680a8949b188452d40b381662932605c6ff187d0bae15f82ea93c70f1c4f144458dfe11123d0c6ff0f411e3e00a878e97d33a147774bcb8dfe3172077c6f301dd0846351821096d31bfc6a14243802e090a59ac4ff1dc12cce1688004823b1a8c31e4079823a01e2072c0e500f102ee05d8078817b02f403c4097812e01e2577c5431d992b1e09b899694bb263c4c98a5d192124660cf891895573cdc51049e3921e250c4bb8a19143604dc4e0899713a636ac70289e28d5313344ee400b8ed235843a987570d520e840054a8197ee2daa53bcb6d16f6276a53ac2a3123529764c985791321289653b8a0c926b1bfc4eb4929937a282c4c980b5197523162e989ce8f3f2da43cf429998a20a646054121824201e23cfc00f0d4a2b52108c8b70421115e06f845680db01b4037868a8ecf0afc0e687e31e1d1c5e15f81cd194104de3798a3f026e27c450c871718c6283c6d18d5f166a281a38bc6f51382286451f8137002e27f43b4876713c6281c2a28b39119221a45eb41378dea270409b879f0e2d21ce57782d48f3f184c10c8eb9140d04de2e989d313820afc50d83c70a3225dc4a1890f13c636ac3798a19026e0d7467b8819155e1c8c5258ef68e3704dc1ae8c288e2f286c30ece2f078f031450b8a1b0dfe274c1e385d3862614646448a230c3a24a42e9461d8a32288c2088c8902ee3b92250ca5909423cd430e46cf86ce0e6c30282150c3b0bd46e143c7818a285c37a80c5142e286c1e389c10dfe274c37384031e5d174e55584ed075513960bb8a58878f031451f8a16850b150c1fa8b3284330864142861d00250a1612089fd0a86286c5eb886510d2232453f84cd0a8615e44bb894308061bcc4e98dcf1432303442b8b30848304c40508be31eb6003a10cc2d10b4e265c05a86f3143238f40bf82c10b75077e69d85f881d33c440ef80631861028610c80a1014707cc6b940a18c26004419380a30482003c0508af101d1028630983270a3e3b042c48f171e8614dc6c680a10ba60422120c13100210866008821917f604c628c80dd026108660518011064e184c074851f041f161c1f28acf1e5a3982074c0170de61e2469040a38022184c00b86f31d7214641218005000e100c6d180131c9a37fc051857509de13c453a8f4a81471bfc49a879f11a9004e66f8ae080231bcc008801316fa100c15b877f0646001c30985110a2a2bc47568047001e2c3454c859d0bfe37f429d40138022083c0098d4d118a16745fd40138dea100c008861301460ab400980a3008e03a410c8011055a0acc120820f037d028e023820f0dea100c008861304520894051801510e62c742ce87171cc213c2051c1df1e22018c14285110b0e2b3c0518f28850b005c4a08d7d0de63b0c7538e1118623354557871b19ed083e37a84030022184c0f781f3002503a637a84030022184c15680e9044e07bc009c0170de6004c5788aab00f2003c54f821f0c02396c0658d8d09f2)) (q (ReplayFast.packedGroup 6 0x3454507820313a62b1c15f80b50e3e1ce41e3817f1be233441c788190aa1080e0db87390dea0f1c2018e2e836f19f419789ab042e03ac3798a130e7209f433d86f50ba6321c68a89d11e4e06dc66d8eb904063a4c648432f842e19f43798a1304fa19ec6f98519190e374c12080a31e4e10441978603001e152c0f7885d1922168450244198f021ac21eac0a71975085e33e86f314261ce410b86f51a2a02d403a8cba865f27f433e89fa850b150c5eb427d8de609f467f827d002e0a1472286130cfa26b41978c1700090cbe142867d04fa005c7228da3111a294442888cb065e38f4390432f84fa0a1433e8613135a18444f88ac7007a161c69b83fd176d0a1613e8da30c22184c1428a0507aa265400b8a151026274437a832e87ab27bc1fa89ab007a140c2c38d3707fa106442588870dea3942142ca130c2227bc2d38e531922283a13ec6130c2209f450989fb141e26ac4f786f5137e152c44c427d9b46184413e8a011e9e27d47228d5f050a282a1a0c6f5138909f6309861114be357c13e89ad134a37b44d4427d8bc6297c6af861104fa27c44f589ed159223243ea8bab0dea26e213eca5f1abe368c308827d158e0d042388eed14a2232c394835300090d061428d5f177a27e213ec27d0cfe1a041a08db71a310d061ea8d5f0a120d02200cdb713790f566af8335068336dc37a89bc866b00f42598545175e2324466884d1102106c6618031191e3a0c1ea8845080109f601e8d5f13fa281c2848335068208cc13e86f51382305c0ad882b11090cd62a284a90aee10d4245841b10962abc4168893066a1ca21a0cd5f140e15144bb890f12861ce434688a100e20d0444288c310c22d9439481cb06ae1eda1a0c1171abe281c2bd854510561fc4299862d0682352a52fcda30c26297c33e89ad13fa2a0452888cb1a352a0660b8d4a94bf297c3088613006626cc6f78a0313ee2a044468a9305ce3a842a584dd09c6140c053899d064a349a540ca1b175634ba52fc6131502357c5998e4514be336c4f44a5f8c26368c52f89ad1902001252fca811abe184c599867d1a86297a599ca1313562784507849d00092a066d186130c222a045078a1313de26ac4fd89e11ac22812540cda30c2618446c98b33136e282c4d489df093a26f24dbc889136237b44d24889911226dc6cc87f50a8a2e744dd49b793ba15144f348899502279c4db85e311112a061518a811b3327d45ce89c495031fd45408bae9b2727c44fe8a070bc60a12422c57b108935865648d5989663cea6a5c6f51381350e50d8a150c2618444d980331a861bd40028b8b17560734447881f170a303a6a1c6111bdd34be37a8d1499ff18440eec017014226cc3798ea10dea0772668c3531e192da61fa892c958b2b144fb49298e3e23244348bfd09bd0eae38f85110a32334471e83ab1ca6192c2aa86f512510eae38f85110a3200446b58a250a820eac3c38e5487571c4c67f86a50d4e2da4007853b02de0eaa67fc6031be618040fc84e70a6a389c29d4cd18a2235ac2a085190c1633fc3128691196e334427384eb167a370a67fc5111ca61bd428a8519002239a42aa89a91d0a26f41a98a4099a31bd4008871f144a25e472a40119ad615040088cd089b3184c7ad869115e22da459e800e8023184c5be8af100222da426c800e99a31c7c2a08d6b0dea28942018e55071e1bfc71e8cff1eb62da429d80050222334267fc71f1ca6192c692892911162cea64dc67d18f1323630a8b1e91673cc445986dc9837032c5e14bbf8216051464d4ba9800a1c144e14b8b944227a450d849d1365077651089c703ba286a52fca1b144227a44ec89b314f618ac45d432f94be0cba592c2bf070a3be4518449389de124c6d440818102364a545c2911c1929ee32a8c58929b375c608894c881b103472143a587460e94521c6ad001d25a64cf89a711d6261a45ac9eb137223ac4c7487993f6265447589be90e302d44c8432f800a0cba30ec7390c391e463c88b468feb26944ed8c8113710e261c48c1a8f8b164c6ac47278712290a38cccff0e4911de03084c108ee2a2a381c5a3171512863c182b7069f130c43c420f897a384203ac71f09421c9c3e2820f0d321c6437f87051d7a182c03a834f1c821c0c6a18eb91c111c0e38f84a10e4e1c1475e86f51e020afc38188d7103201d40508b2519190d3e381871f0e0a3af403a80a1191a1f1410786990e321284393834f1a5e3c023c3c6ff1b311c0e38f84a10e4e1f14107869912d21c6203ac71f09421c9c3e2820f0d321c6437f8bfb02a619ec3828ebd0cbe1c0c37a8f010f0e350c3fa88c911ae1d043a18581072a01d46d847f5903221a438f87051d7a1bd478084a10e4e0afc05a854b099a2e542f784e28f0f1c7c3828ebd0f8a182c3818787175239023c3c71f09421c9c3e2820f0d321c6437f867b070a1d0c46a8aaf069e334c780434f8e3e1c146a5420f8e3e1c1475e87c5041e1df46d5877f1c821284393834f0e321bfc37a8e091cba1c0c3fa88c2841f1f1438f87051d7a182c32386db052a1b642508727069e1c6437f838f1c3e36ac37a84c31e0235841a9820f1a863ae4720860303c222d2107c71f0e0a3af43e286f51e02182c28188eb0a22083c381434f8e3e1c1475e8787069e36aa3c3c71f0e0a357c75e45c98b2a1d4a24cc49f0932) (ReplayFast.packedGroup 6 0x19541fa8cbf111a223c4438851100a229c20b82070d7e0ff452441d181ce371a0dcc70512f506ce0cc85d10d2a335a07cca3f01f21bcc0d98a1b0a2206e20d9c6f5138e27dc51080f903a2184c13888c9146627a43c08511036607420dcc0f903a21df422d40f983a206e410182e7141a2ffc07c86130de6004c6e542038c26090a07cc1b9141a074437980070c32090c51282e7099203e410144c9840606e40e886190de6289400389e914422ce4464827103e627da0dcc5150a321bcc02384c9144a28844fb8a0d03a203a46488a1a81d30c8c3bf82b70c322a6437a822b037203a2264c2030a320744264840313b113264ce80b5141a27a40c48546898f1b3c63f44a99bf60c240fa807c89332fec370448b820a042428e803288f7039405244798ede1a8c2284467928e244c51544518eaa0e7c2e443c18e0a27fa070c0e108a22abc1a983c10eea280a22dc619036706cc38e43c181c22abc38f8d5f08cd03862288aaf002e0744309824308b6005c0e880a11eb6184c0708691196e12641e084e71679116e2948a1a88a311e42288aaf0a5211ec3bf8aaf08f214a422d847b8e3e38f45a3445b85820d4c5688aaf0a52116c23c83530e3e2cfc77e864704a911e6228878115a22abc1a982c108f214a4358845b8c16116a23cc323064a11da228c15b15a22abc1a9871f05820b446b482d7117e02d44d18451131911de1a982c105ae22fc319446788e22d1a0adc80f155e28c41bf864702b608b42338d4100e9119e55782c115a20d4c519845b966e2b1a217c60f197910965578b4715a215544b7842512f610bc05a895315a22abc1688451117e255a228c6131e2a3ae409b86551d1910be1a982c105ad1096568835305823b445578b3f018a0b044198ad106a6292a02bc2af0f06068464e83cf00ae0b7a070c01701c2286c0e885410c26090c3798a210a222834648851513ed038600b81d10a82186437a82430a32005c4e386f3144203844ce80b50631108e7448ace883712ac2bb85b488331c1450f44018af62bba1fcc5e7059a1f8a1f4c65f144e39e20afc6550e42230c53f88c910d21d043a28b810d06057c514884107d2116c1f7843a87d33474271809b1a010f7e5d78a0483a328fc0e843c78c1618921c5c8c90faa1d420e8c1d10de6289451089f70dea271c5a3827111910cd63728b8c86330d4c2dd42038dea271a0e8c1d114361bcc510877d147e27dc4d985110c161bd400281cd040629ac447881f181e174c75c89d91a8a27a2101c25d15e20f9437585e31e3a285406c86910c4a30ac56784f108a2141c37e41d183a2195451f89f70dea001410188c9167d09f606e85a08073184428d80390986338c795804515aa101421784c91c45053e75c832503420f3c1e588af04c201940a7814b0bc2349c211803282031e0402840398c2e1df426183190072018c23c8f0480730c6413e851b0c2e1df438e83351906040401c83df07f10cd618c851b0c2e1df438e827d06261e3c264431984fa146c30b877d0e3a130c3798425193204042f085df093e0c6431487f3001e1a442c6857100be19dc782431980c611ec782427d89861df430b851b008a00e421783df08ee0fe210bc6ff070a390c4458742840709c44e341f38a4228ba0eec503042d06de3b4816d8eaa363c3a940f183e603c40b68325061a28fc1918319040606dc0ee846519e61bcc72b8969116a21e4340867f04fa238c4c4427d866a10020f9c0f102da0c941868a3f06460c640db8d5f13ee26744ec89c7180a26ca0b6c0f104fa19ec570841904fa03c4379867b036e37bc3b4871d0c02139c58a40f1840606dc33d8c870de600140788a1513d227dc51082711192390a078c0f104fa05b400286f30dea19ec3008411190e180c00b8d5f063e16943818a710a6a07cc019838b177e04321c5c4711b460e2c2068cf31dda35dc6b8431f8c021044278875b02e629620b6c67b190e09f430081b70a22139c379870f0ea637ba078c6f5063e357c379801708e203c40b6867b1b460e2c1e383e9194610347768bfd1b4d1036542886910fa232439087c887d32f846a643c781e21bcc18f80171abe1bd46d1838b02da080c13e80451eaa26dc2058515098e35321c5c471111a294454988cb0e42280450589c51bb2266a18fc1b70de6080c0b680f1133a0c7c28881b31716001218fca21147e28945d78ba31589085e05a86aa81e31bcc18f8327036e03c45c589c681e319ec6438327063e05b410180171abe03c44f389df1346192c44440f19abe19ec6438327063e05b410180f1141627d44e28b9d136103c66af83270ba605b4101864b01e2273c53a89a881e305b4101864b1abe005c18f83270cf6321c2e9867f1c0603c410b88ef12ae248c4d389a51342267c2a284b31c8637ac6ee87191236232c461862d046a055408c8115129220ac1c583e908cd085e32582a3081a0ecc41e8cc681e30de44d080f11ab2272a0b6c203036e28544f080171abe085c2e98327063e26ac4df86f31426251444f816c842f080c0db8a151abe1bd410b86f31425085e4ca8a05002e251410b432f917618ac2e64217937e278459c88cd119e22043d3867b06ba06242b483bb06ee1ae43ad85750b71080e0db8a1b0dea1bcc50c89c11abe281c00b89fd1c1e2b1a0dbc1b70c4e05fe0db87390dea))) (q (q (ReplayFast.packedGroup 6 0x1e609080a480cf1de433180670d2218f403c873708da021c61784e90ac613140f440878cc61a4431e877900f21cdc23686f300ce34244d7863f13e61bdc4e18ca51afe13343048009037a0a1c4cc81fd01b634f424881e919f501e603386910cc618f468480330de626bc31f89f30ef21bdc4e1866906d20dac03c844308d2329436f84cd055e0f0c1e28009047e003c4cc80c701ba041203cc56708c5019e3bc860d0321004e03c83230de601ac20186f5000a03e47ad86130026019c6008eb90a321dfc0648dd304820ff4207841108e2003c06e819509e20434084857509ca029c0438bfd011203dc1a98dcf13ea059c3a040898116138c51686fb1b9e2e9a043c67b0c0607bc10980bb178a109c12d837480cf184c009807908061bd4379806b01f23d6c023808707fa103c208800f011a019c2ce8089026204cc33d860303de389c29f853b014a111c664413381921bcc09989d7141627d451a816795062a22099c0c90de60014008835301ee2c8464889ca826301ac37a80790c26004c023808d010e10447ad800f01f2100c033859d0112032437980050582103c19187cf10ba14ec0f785411ae6089c33d81c101ee373c099835302622c844c541339c323c24556874282632d1c1a988c910320b6a07bc9cf14161bfc1c7865511bd02260cc8088811b1754074406780ce06642c980898a221e046d440678de6001438080c901ee1a14238846517fa0224432886f150a28e440f887d14ba02d404681310dfe0afc786870b00ce153c176824f166a04ca098cd5513ad03de379847108ca00140448865150a29fc43e8a5d011a1d0437f8dcf139d023605a858b12720afc033408988e22ff46d3872e810f184c00986f300d6100c37a800501f23d6c5318cb70c0a18040f0867b0d4a003c10f8511010e0224064408b90ca21a453f88c90e821c9449a40898582022c1a98088811711c4046808b0196232446184f710d229fc2ba8a350e821b9c74e40c9800a0864503408d88e2022c46488cd104a2204177898b1396273c2c58c8e81170b0420e80899c321e844eb4087953e16743e78a9b10b901e6379806b08061bd400280f91eb6184c03c8cb70c02278c352800f0026087c2888519011602242ce8d67117101e60438f5b0c26103c2088013001e011c03c80890b2614442d0885d02ce07bc6d487111b810226201806b0de61bd44f186130026011c00280f91eb6022c04482c11af2380c0f781d3002221cc15e8ef281171194238874d120a23344948881016a2972044c85d1c4e0b046bc8e03014a004405385ba80f33d6c00784030de601ac30986910c4a07bc42e85a100f2167426c8e2707522bf475d857280f31bcc42e85a10d22004c37a800508e21d3404484f10e1e022c03c88fd11a616c2045cb0d052a02940648061028a13140bc86d906ee191c63888c9119e21a43d38d2d0d5235ea044c00502e2029405382c10631021e0358f5b0c260c9c044860303de021c6f98c490a3204c406e84f102e205ac052810d0176084c47e86651afd021e0438c4881131a44352800f010f1bcc28c80dd0e3a16843c4406b9eb6184c351870318c61c3c18f40698e062912033c9f9099a1bfc50582530c76219443787e3103e17b4385404b80961c144bd80f712ae019c4b785110806257c37f86f512b6090c4bf8739011201a42a0854b12d62b3c0658c5d12820bac4b140698e0a25ec07b89570c26019c4b786f512b6090c4bf806b1872254c034896680d71c144bd80f712ae3c5475c897712c6195420b4069810e022405a85030b3e01a2033c04b048625fc39c870512f6169c2aa806704e2146428a887f12a6259c43480698e0a25ec757800480cf090c4bf870512f603dc4ab861300ce258c2aa800712ee28bc648896680cf012c121897f01ee255c382897b0112100c37a895f12b60e141ae85550e31012e382897b0406260c382897b01ee255c309804b0eca013e34c816c809725dc382897b130603dc4ab86130096013c5708966809f231c382897b1306357c4b785450372022404684fb0b7a21f4026caaf12b1012e382897b1abe25bc045806b00d2019c027804b011a013433d86a31216192c36088a7084b2abc59d41b993061c144bd8d5f002e231c07b89570c2601ac0348067009e012c02683230ed21bcc0db871d037225fc23886990d4613e44b383f512ee2c2448541b98e0a25ec07b86f512b6260c6af896f118e104c0dc8b1285cf1e0c1e686e1033212f4007400d894200343368668840f0c2434b41b9810e0224266854309fe30a207bc1b901ee080e379897e81ef080c173895b009a01ac02780690096019c48580870112193c20b8963084a25bc103860b0efe300451f895308ca02d42aa80f71b7a1c82103c203011602344bb80f1040e1b02212c04d00d6013c034804b00ce080c485864f082e258c0ff808b011a10944bb80f10d8222a43ea8baa884b182c04380891d7200e44a98967016a140c07b84250fa5105e1ae87f91d9d0b9e38286f512f509c627c896f07563a0a101c1b90dea090c4bf808b011a080c4bb86550d8a090c4bf895b040f1094453420392b6090c4bf820303c2081c21287fe840f07340458087040d080e101862484871c14379897a83231a443318190840706e40458087011a001430586110de607344bb896712fe) (ReplayFast.packedGroup 6 0x27d44eb899b057e02d4256800b1556140c51086fb007213342708a8519ed12b64fa800b14421bfc28484ad000a0afc00980a11e9e368c5348038895b12b44fa45b1980a0d02284c007095b1bd44d88c051389127e1b281d28937105c2fa420384061fb220ac05510c50e2e24f82fb02ee2b6a0d1ca0b08e2202c5c940b1850e3da2005ca3f0016013e3b2860b009d002e50c89f50016357c505899b0a12296c00b847114e61bec4358a51109e2d346618a1300d626c2005ca1913ea357c50580170162279c3b4847109f629cc4358a51109e2d345448a1307fa002c48e81a3115902c66af8a0b143227d405889b100d6284c0788ec6816327d46af8a0b09f6005c2388a1914b607fc1c585b50aea174c53986fb10d62944455884f169a2f4405884151426191c33d83fd0052301c40b8428871721fc4348a72852b0fd45488cdc84e302bc05b852083cf09c40f3422994ee2db44d24227844e097c11441a389360842098c1a3134e1bd44dd86f3140200e46af8d2913f100e619189f901f2068c4d38701071627f4652877d140200e44ee8c77069a1bd44dd81cd0582320456b864700ea0a542e640399a320e2c4fe832313f2068c4d3860b095a00e475c881b13d62644528813087171bd44dd838b0b62280214cc68505310e2e07c81a3134e1acc32a85290716024a2e6c60b0d221b6a2d4c6550ce512b60d189a7039a00e430589eb1d7226447818b94878f07841e344458d06087a1d5c4fb19510d767b282e88647169c19189cd01f2068c3c343238346269c2e98991000a16cc51f89ea83471bcc0d18a0108e2357c309835d06461e041d5871c86bb34644ee81a308e2357c22280f914020d742018013139a19e407886ff095911160d184711abe28041d586f51376068c2388f151abe03e45008403000e27342d489dc8347068c4c884450a320322222c1a31322111401689ea888b1bcc50085cd13fa1dfc4ee876501f21bd44dd8b39119221a422289f90346264427d83f516f2137428c85d30dd63bdc4e645cd8de6280422289f9034626440168c9113d5111637981a313223c544fe8d5f01f2147c50086550192100c3c08013139a19e407886ff11bd068e0028903016a068c28184ff13d627e46af88f30de603e44ee8a01088a17320d1c6f314020d4c0d145cd880627320d1c6f3140202d40d188c90e49068e43488190346137a2e4c39517dd16c63808ca48b53240c43884448b4b19245828baa8b431d8c57f8ae5110637d43ab459f978224746fa849b093e0842241c92118ca120a2cbc6690b2d162e33687368b0b08cc118851487470e8c587457395e22fec6c8800e8a17142c381456981e2311c50845519d8a074a2a7c23b00c9151e1ad8d6e8a67235c04745218486074a233c21303a5012e02584668a37012c69a402b8056012c5c14515809600ac5d64507809600ac61f44e9809600ac38d434980960d2226bc04b09ad0b76025802b05b9139e025802b0d1d1396015804b194d1116015804b088907ae015804b03d5136602587b284b300ac12c44c980961972091c02b0096048a262c02b0096333a250c02b00961b0a231c04b1825072602581c888b700ac0258948888700ac0258eb6884b012c0158584883f012c0158b5c883b00ac0258c66882f00ac67643658056012c1b24247809600ac123409f8056012c04f43ed8056012c59843c38056012c59740238056012c01140258056012c012437580962572199c02b18050c9e0158c96863f012c655431980563402054c04b005602a2176c04b0056107a175c04b005631a215ec02b06650a4e015804b18bd09c60158798800700ac001425b80561e52121c02b0f19087e015804b14510866015804b0f7d084e025802b0f750826015804b0f39080e015804b0f6901c6015804b00e107be025879a80ab012c02a41e980961ec20e9c04b0f5d06464308190837301d439041919e9e1bec2fa41718da60a4a0b6c6150f3d05ae05e8e890211059e28b84ee82bf012c015854b099a19545c48721118629fc3f88b7702be14c20adc1a11b1904ce205850f085900c65fd8dba805700ac3828946805f16443b8402d8c2a102c28b8dd280571bd4018891f005a248c51f8933005e00ac4938133041100b6018891f147e24cc017802b005a1bd4201892712560afc28183f5016a20843738c7282671ffc44381318a0602d46564031806228fc499802f005600b42e985190dea24ac49382bf0192248c63581cd0ffe1ff444386e514d503263098ebe80631bcc387894b005a00c44a187650efe1bd44a7892f124e032449b81311246100c050892b09b21bfc2a08b8e82631d944a7877f125e1bd4493802f005608240ad87fe8193032449d802f005600b42a285791672166c464892b1002100c1048922806300c4491861301ee24dc0988a2f126504c64a580c91276151464840f780260282018c0f7125e28f4018891f0ba624ac3b4894f005e00b42d4894b0caa032459d893a806324cc4a58655019224ec2848031084a212a07bc94b0caa1acc064893b07620a8c3c48017126e302446588ab16f62dac33d83ec8193357c3be87730f02253c4a1894b125e195407b80c9124503de01684030dea24ac5e789268193127437a8926818f1d543a98d970e0502362d18e648117163c62040898c1a18a2043cd951431)) (q (ReplayFast.packedGroup 6 0x1c8c46787a71282024c37f8c3a804f00446af872311921f545578a3f00261fd4034800b026e147c002802701f1021e35380751bd21fd44648aaf0faa009a035c0330a3e1e040d08da5092604342c784ed00d62a2c705406b8f02147c0a740698016004428f831308ad004e0088d5f01f203dc098800b1e2a04dc32a8d1b11921f54557851f000a28fc00984030c2605fc75c802713de272c10b89da804f2d3456f804f13c1002e03480f70262152c0028a3f0022357c07c8087014601ac68d863b1186140c01389f10026100c0bf89ef13961ea42f186ff057e002a013c0f70262004431d850309f2152c51f877d0baa18644ed871d0622009a051c08700d203dc098854b099a001451f80111616138c43488c919a6346c4c686550baa265a043c06901ee04c42668005147e00446af80f901d202d41fa80871a36232405182d30dfe100c4c540a38bc6004c4ca408780d201ae009807480d301ac03488c880d700140088d5f01f214a459f861d0c8e01d43be860b04a901a6002881908ed013e15f838519ed01363f882a6802301a402680170262133400880870c2601ac03a8a3f014606dc02786f501e1028e0518069009a021c51f804700d601d430980170262133400886990d5e299c2ff8bdd1b820c7407840a3809a021c51f806b00ea01a400b8131099a004405186990d5a1abc0078bdb0dea03c43b48b9881e33bc42aa871f081a0bf426e40a3810e184c3004087809a01a4051804f159628fc37a807500223bc4026801702621c7c078808716b222d2051c04d00d228fc0278017026200440958c6301e2028a095c04d00d228fc02780170262133400885550dea00143ae8c911e5d028e38f855500ea06e420688cb050a22ac114406980d218440f94069800a1bd40a2804d002e04c400885191732211c034804f0ed21c3435780a319fa3cc409b8df30aea316c1a9812b00ea1fd20a2c04d002e00442aa8a3f0a3201a4041807f0d5e0e7c146828914b2013c6608c5b026e184c07881b917ee01d4114405d80ba05143ad405d8d5a1abc02e800e828b29841d14023804617ca095c5551b0e2e4a026c04d0dea04ac373840300a104ae008804d0256232443480050aaa174c51f8da6825708bc002410194fe1d1a074c9b9016a263a026c01101f203a40988579009a28fc2aa810102562324461886914fe023c5ef89ca82571dfc30587210372191c00986910c4a1b64140813b03fa06f4320410181f215e4266871f0aaa373c09581010c420514564828513a6219460683ec828b03e42bc871f1b9e155446488cd10d222041428b9311fe057a095c8d711aa21a45578ac9050904060788ba5037103a637a804d147e004438f80f701f201446e780e91a21013651f80110aaa25644678aaf0f4e01344a080f91396276c1638d0b131e146467b404d802215544ac88c910d213ec5bc804c81c3046c3ee821e809b004451f804d06461bd4704801300a1013602680f90aaa04045ef886911920382080c9cb0996276a070c0f90aaa2b245e980e10af2133437f8c0d09960fb44ed886517bd01362aa804d11a9038637a89b516722722008ca3f032204043bf80e1002104065038101028a04c2080c011002e03e412085d30dea25e44e740e98efe03863058c00802300140238465132606444f682d10022068c07c81011d0a0d4c07087d3104604ac4e7840301d226a43758b8c82570b4474280b507621bfc786870908be0e3c550881503c220ac54c8bf313522c1c0958d3f031e1f743f541018322040400841a38322004400b813102031334074401185a2281c0808011140e0b444c989ed01f2051474280e1104623540d189cf080636d20d1c38f0e121bfc628802a8023264c05a86e70dde1334098801701f2024c1a980110b7503a6023899313da03a46da4191920e277c37a89bd0322264c2328a53034603e45f48443103a1b9c5498a2d09c1068e00b88eb0261064637a8191140e013c07c8519118a1bd44de89df120e1bfc1c282bf1dee13a42f68b248323277c35989bd093a28cc4d488c90faa004c77641458dea152c29289ed137a28b432a88991a3a367c4d486ed00260a3a080c4651326005c4fc84cd1ad626f45298ca109be277c4348acb11920f7a064c1450351001e379800681430b045da88d7099a1f9201cc4cd03b9002e44887e30a56326a003ca3f000e002c20189b0801707fc00580a10072133400385d30dea362a050c0070dea271416084031c2a02845098191111e207c2e98f068143002c003840313621bd470a89c505821bec51080a113ce385c1a388bd1742206c417883b14a20cec6218cbf045a28643238d40814302840648007061a1c4c2c387c517c613bc6ae853505ed03260038511169d028600384030dea174c72b4007800e14644fa89d7014226c42d8899a814327d400580a1008e032407b80390e9a03a40d18a188193144400340a18a32001e0058a2113ae1bfc37d89f5068204044d880c90dea271400982bf142602847a78039099a1f8c4428b4d1432001c3be89e7156a282a080c00503fe0d040058a2113ae1bfc10189e7064a0b440808b630e39080e0e682bf13ea002c51086ff0df60d1c45e8b8d174220547a7883b1472310c6a383c714310636101818c8347282c2388af503450d061a089d7133627d460289b101ee) (ReplayFast.packedGroup 6 0xe8c35688f8896f0a1c324825c895b1d7c55944a990ce2e5a144c6a30ec2375c144891c893b1834690449783f23482146cd33051a2f52249c5250ae11156292845481e314dc07844778a7603c2238ce2701e1048609080f088931124078411f823e03c2232c56701e111662ce80f088af163407844518b1203c2227c58701e111362b280f0888f158c07844438ac203c2220c44d01e110ae2cc80f08847110407842dd889e03c20e4c44701e1005600a840f122104762ac811c8037006c0e440b3899a02ca010c02105b91066030891884e30c7449e401d803a09c2040c177010109fe3bd827e881b0084272401f803e1362203c31d17e103f62d180fc88071bfc4be43ed8dfe351a1f2c3011ba10f7e34d8d3a801b1dec00643d78d3625421afc31506bd0f562a18bde878f01ac4b043c18ec22532137c75f19dd095e6f1828683e305a412b4043808618540f842458a7203c2113c53f01e107c60fa8c8d044e23845fa41b5988238a40f880df061e0bea04ecd7d057a059c1478277127a0d1c2cd8b9111aa237440787a706220cec2a383b3013a09140da826e8777155464843b99d12291a05dce8901750e861a38cb0800b00142d0439f800a167a1c2c00509510d66002841886a700147154341800a314a025c00500950cfe0028b168657001427e4127800a049a06bc00501ad0876002821c865300143a74325800a3af2191c0051be90c860028e48863b00146ef4313800a37ea188c0051bf10c360028d1685fb00146a842f7800a2c8a169c00506550b1e00289ae857b0014504429b800a244a147c00513c90a1e0028a1084f700141944277800a275212ec005142d07f60028784837b001437c41ab800a27ca0cfc0050a45059e00289c2825300144cc40bf800a187a054c2250642011a03cc005141201e427d8cb913e501e60028a09143a155400383b102ce06f403c867b09f901e600280070762282450e8167037a03e42bc80f10afe15f42ba8555122607f446488c3119e21a440c882510561e9c27e837f069a02a405f81110a7e14ec03c84471aea06ac0328129033e087c13983b2833f1f74199811b0136137a05fc005067a0cfc37782cf059a09dc26e83ef009501e600280f906fe28741d88abb0a7e2a6c29d84471aea019405f807910ba039400789d50752067a054c005143a0d3400380f906fe28242bc80a9138507f60028a0904f628720dec005000e03e42bc80f10aea1554374873d197227cc5bc886510d220ac4648b5682cf00142aa8167197227cc1a68725119221a45bc41678aaa001c6c080f8823b197c12e863910fa11642da40fd880e059a00bc0050e0a2872003c0fd023a1a4c31f8017000e33ec14381bd00c635fc65b860f03fa1c0c473875a800f00140038ce7051e005c07889710e0a282450e8c4b13e62af4464886917bd03f600b866718c61b4407e88f50c490a4600280bf0df10a3e002828f036e2792147c1b719ce277c60c8cb913b50a2600b8bc102ee165456d828900523cf41f18c5a8517001450e8b61142102ee05d80a48257001448e812b180d090610488a2811b1d6404686a1001d085e00289131422046408a824084030b1c6498bc2835b08040d641a9842e06a2037c06f02350a1600b80f0831b18c42c2862e80bb142c02e41359076235c09a83b91586337c0c642818af20974637427d8162191213cc4a3092e176212ecaaf1811095622d83bb05360d6423340f981f2287a120c43708661482117c6811db904e61eb85b703a604e41ad82d6845307a425b421795fe1c0a0d4c76315fe06a2101c1f5186e07ce6ae8b4483b70d9451a41b78eda3d7438186a1159906a63ab83a115c6003a0a4c4c30a1e05220d1c1cd19d1067e163834d1696311419d81e11e25064636486cb0f0619b439586690ada067c1e685dd052205dc251800e831f1e0c613859682ff1e0c0bf86690ad6130433685dd078a1b7a0bfc783029e05fc39586d5182905fe260878301da165c36b8e5e829f1e0c00887370c6e1caa0a2c475184904fe3bd87370bba067c18341378cbe07a2098c76f15d63a6c5218450810f3144043412d856e3272095c5950f1503de678821881c30d1c160883b1072206440782d7067637dc13b8161013604b407040b98ebe02e43818b9b14aa0e8a078c131078103a65f58bfa81471a4436e40078ebe028a002c005000d031e43f88c911ae2fb415e40a38cc61a4c0634093897a13043c18e7f049a2a740b4819f15b610aa035c50f00d5006e00d801f0419021e10984c880d7102c3068b7107ca03942794069857e09e2013c3211865004e2618a6d002304fc47640058dea0012005c00f097a163c1c640058022002c13e80270efa28fc00980330a3e00143058af117f60974007860301b218a414084f10b8e191c1ea8106804f004c008800b0a3e001451f8d5f01f204dc034827d0146003c03583250e2a0f9479883530caa021c0138b1b0846316a035c011001609f4051800f00d228fc009851f000a357c38f806b012608b4143828b01d20a9456781311282152c3c840e98022002c13e80a3001e024c143801303b61c7c51f806b1c5a380c03a80268147163c7964093800a0d4c38f8011147e002c009806b00d204dc28f8d5f01f2021c04986470c7e01d2049c0111abe03e438f8a3f000a002c009806900d6)))) (q (q (q (ReplayFast.packedGroup 6 0x23b42e185bf00220ad42518d5d07990b5e3c18e2907320abc16b83370e6d0b5e33484c11c3904be097832484a313e46b280d684030934260838c83b7113c078847702822f2427b816587c61ef2097c201000212dc3c1835304ee0a1c323833f041e04bc22387370b2e113c0c780f108ee0ef421181650d3a05fa097c1db099a04ba107c1b70625076e1bb838f122a03e2097c7e511ae1bc43f786530ca20a6c323825106860cec0978117068a074c10781db01f1083e3c1873711da0ad410783230f81094612881b701f109463f288d70c4628d2100c4b7064a0a3c1c28167068e09dc1bc835300020a1c1288285088e0c4c19f86510ca60b5c10081c7046a1f7c5cf42d782ce0b5c40a882b0622113c16d420182ce0d1c1bc829b016e00740e985e9099e1f6c41782011a7e0c42128c4cd051e0e140b3834704ee0de41a98001050e0a6c6f280f906260cfc63086430fca235440a882f173e0944328833887130b1c266828f068e09dc19f87671bca0c4a1c2c6f706490ce619e833b022e0454311823303a61d242c0821285b7044423b41ef857a2e5c14741e98a5e31942db41a5850a150c26685750e060a9c297892104da045c28a41879222356c07383e4830b089c23b846d052d02a600a8b1108b215ca03ec2b7015201f20c0cad916ce04a20aac4a909b904961bf828e818f15e4063404d809a219208dc7430d120e24561821e822713e464440218aae02dc01084e282030a3c0b3829b0e862b0c0808689030239dc0e9410187120d943a14019816a332c5ca801903a617bc19384e08173206418987e509aa00641934061857a087427d890d0355000e15e81290682032c6754001850e02e407c84b7064a194c32885e3057a0a6c23380010aea15e42bf857d0dee059c03081130faa21a440c8101024a087c11980030fca069418940038bc61344267800300aa07bc42c87e116a2046c0c3889a8007133c26885e306a22dfc19d81c71062000c44b885916a1049640c831f03d204945bf81c70665040640c85e30d121cec3f285e909a20402089c167050e0a6c417889502260cec0aa8351093d044e0b382bd050e0a6c1198235043e0ccc18f81e9016e0d441888111022611dc113804b08ca0f4c2298411149e2392030c38f00c209da0aac3430c6a0444218822682030a6c10f804b03d2071c5bf4001850e0c9425b80b908ce00041a440ef8f5a2a5430781f5187a039c5458b1d19820392069c4590856003a037c4cd0a862c0c5cb4001800203e4069806f0cf6194c32886490bc60af4323818501de04041e7877903c60b1c0e68155110a29ac68381aa82ab178c415864306762c9c1a281290e6e150413841018d121a1c33d85e30536205440e882b11020cec1a18345068e0d4414781e90ef2078c10f8737058e05542a085b9075608a2077c6e715820af414d83cf03c60b1c0e68d0716fe06ac19481d30b660c9c2fa8129110a0c2c06f88f70f8501be069800101f2194c32885e30536061416d81010dce134426780ef0e92071c46b88d51032203c4498b7f068601540f788590fc201bc5a8410181f2178c6c28101110a219440a81a5879e0ce40d2883f14d606aa19cc129043a0cb605a84e1164e0ca46e682c685b7178c15e84cd0a8609c40948dd9020221920c2c6530bc60af414d839107260184266854304e204a40c28dd90a2a31520c2c543099a049443a892080c30dfc1478377057a01841638c7f025216cc0d5860d0ae61164073834081a7000407c8233046a0e84196833906fe0a3c1bb8061058e073463f86530ca20af414d812901a602d416d83271032074c2ab81850f71034e1bf828f05ca194c32482bd053604a416d881b070a200c18f80610fee204406982c6874308d4311800101f2194c32885e3057a191c07786e707420d141a3828f0ef2069439b8541070a09c45ca8128883f20fc0d543a181f20e841e781a517b10f3e15e828f15b222f40948b67058d0e860808814870b207454985e3168604a4138cb67107e0b1c1d581aa834b07040e68385058d049605b88691032138c2f78b7e81df0af414d8d850e920c9c46b81d310d220642ab8b7f0bde073420f82c716ce0872000c0f90ca619442f1829b0c8e0c4c13b838f0dee059c00080ef0c4636143a4832711ae074c40c8ccc81df00040b38277071e178c14d80ef024a1d2433d86870d12078c16381cd034a0d443ef8b7e834b07a40e9821f064e1f94378882f105233641a1412591ae23542f4880f0972090c19d835103a503be13b838f051e0e84138400182ce09dc1c785e30536000411a81c71796133407781a503c60a3c1388347024a235a0f1c779085d069613b82c703c6209c55040ef8cf62fec3a4815311ae235440c880f16fe15441a1406186120adc3bc837701de0f3c0308daf05f2039c0d244c98aae25ca233c2c106931bdc0b341878fde0d0a03bc16700ee09da0c0c1870302119a166c33b06860d2408b821e81730c9425b875f057a02e427d8cf503561a643aa8c1115b625c205cc287064a12dc34c875f12ea1d7c15e864701721d543a98c11050a150c3af8cf50e062b6c16f8971094e06ac2da886716f102e615e82850a8613343af86530ca2178c14d8647017206dc3aa8c11074e0b3416f887d19090b3641682cd086e14ba166c82d10660a9c166841c8747) (ReplayFast.packedGroup 6 0xc320a2c44f09dd0216042819d028906d653e8d03033b1a9c7144145810a074453e408588160a7404240a1839211f2027c0190e0a0a3c14380f904ba15a419f804f02ce39ec16380a101ef373418e40a186fe39bc05082f0809f006438280f9051e0cfc2b4825d050e01fc20985a705a2013c07c828f0ad2097403f831d01ee0b1c3f488a481ef1eb404c8c3d1e45013e1bf8bb51cde15bc46b88d511b21f5444988ab16b6013c2f940998816181c042ce290ee1013e53286bb0c9a12040d7808480331c1407c828f06fe1c14194825d01f206ac14782d70dee059c1608347013203dc09e801909f2035c57381b504ee0d1c1608145009e1a9c154413d82ce0d1c160830d026b0cd416340f7868e0b04223844f08ee04446fb882f101e206445e8b37058e04a428981b5009e09da04cc705051e1bdc0b38347058203e4194825d03560a6c16b86470cd60c1c65788ed058e026400c84f901ae2b9c0ce81b504be0c4c13b85d914d215d471485e70bca2e4413680f703ce2054057807681330b5c33588ed060e113c23b82230e5a04f4130401982ce169c2668019036a007609480b510d900660b384cd01f20a6c1898277057e007453c8c0b0de21f9c3f28eab0cb2195c2c18581103e2a4c46b854d0032116c1c38134803b0afc26685e70bca007453f8a3901ee2b0c1c38cdf16a623c404c804a803b17942f384cd10ca20dc40a84e105e6014c00e40f794fe28e4561838719be03dc20142f988b6135c35e42f3899a0fdc2a4424184821a2a16bc2d7050e285412b8ab685e310c415642d785ae1c14147807f035603e4194837f0ad231ec49682c7110a223453f8891152634942038b2918f210c45b380d716f2149c15642d79a1e0972156c44f088e03c2154c80f0e610a0e08b8aec84430dec21041ed8ebe2ec434c860f15ca1c0c5f082ad1619010e1878042828311240a041d583aa07b461682fb044205cc14183ac843f09bc50a417f8af6087a0a9c2770e720c4c1a98d888217102c287869d0c1a130c6f98607183a10b41dc804481db188403f8541088e1334076833f02a6183c30682c7006606ac1948b69111a2a4c27184dd014e13e406b8b8501be0a3c0858b2b060a059a0a9c0ed11da19bc0a980ed11da19bc3bb86e30db21a6c1548e2902fd054e2df84bd02fd03b639c8313088e23b41a484cd06a6188419f87e3102a1f9444a827700fe0a6c16b8ccd01da19ec5fd8153031903b633787770db603b4159838885af183c38b82c6842f0a1c03f8631046618bc14d818d086a085c1a58855009506562a58bcc82df065415b86e318622afc239817702de0912169c2dd0c79028e65b866518da028a132c4fb0af213342a18b9310fe21f443d8869105a29fc26e852f16ee1d0413283f107d6122462642b982620af213cc513028909a6342844484cb172460684450e81064e3528192849f1dec1b18737056223b2125c161043e00ac08c852d06321f920a2ce290495041e0a28106803f17c42fc85e7049e007a0fdc2b70e561de40fd42258342144c112866b04c908960d086710ef6089433a8475020d0996476877b020e106423a806484c3177412fc47505750896158826906c5088e22080f083f70dac0134193888218f20a5c1f1028f11040a0c45101e104be2ec82bb092209e43204115839203c2083c77b11da1782081c779056e2a8c336872b0cd2009a03fc07f096d01362a68115009a1372073c4cd01e1022e71f8eff05f101fe192808b0c8e00043bb8737002204bc03f84cd089e11dc6208e750bba13040ed407f8116191c00087770e6e0d1409782e500fe09941b6826102ce0cfc04182c705fa0d3c3078223044a0c3c023408385822e341e381aa80ff191c04580010eee004439b8083050e04bc1a2807f098613040d5806506de05040a3814b02ce0b04073810314820b1a081c16702062fd454587a282070b040c981aa81cf059c16084c30356039c08182fb020e064e187812901ae02d459b881d15260fd42704107806634ac169410382ce0bf40fa82f1091603ee004812881cf0bfc17c81fb03ea0b4c0078033020e17140bc407f8c8e022c0008777025e01fc36f86e317f617ec63a85dd02ee354a03fc647000200443bb808b0e6e020c097807f055a003c71480e70bba2a540c9837080ff191c00080110eee022c39b812f1e0a0ae4366807f05be07ec07d8dc9053903ee2ee85d710b6040c07d4083810612f434d86df0db2098430782b8811704bc000864705ae12f41928777088e23b42b5856d0d360f7c36f81ab0566098412f82c7099a020c7148c2308221154660808b09ee04a462782f300120b8c0b342d780020b5c2df85c10c8e38a42c9832511da0aa45fd86de80c7018c02f849285af04bc0008647064a05fe22384cd11da1ddc2a0806b03560ca4620817f0252035c0078bfb09ba0aa443586df0db6213c253860f19860b1a0bfc0e700d606ac2a08c410f8a13dc12881290b960ff426e886b109e1f3416382b315f100460bf864700021e0c0088737064900460bf82d700020c9400881990ba22fec0a7401180020c9447682b5025e05fc3c183cd002235720f8c443089a01920bfc17f0002358c192417f85ae00043238325031e06640d081f117f605fa008c001097a1a6c008832485af0004097864705ae0c9216dc7830e6e)) (q (ReplayFast.packedGroup 6 0xab4227801903921dc415d8669027d006e2878615145d006622381468003000437b80190e0a0af400d821d09f606ac48682bd043a2ea412e84fb035613fc14284cd051e0a6c02e802d081609dc16382bf039a0a8c00e87ff1072229c102820d070607840f2804100521eac03f821309562f4200ec1cd110e2a145688add0042016c16c82c503a6136c24d401b80020a1400c8705057a150c37b8ba900361d7c2568699176230442ba801d10fa16d4253805d00021c1400382870ebe00645d8828f0dee2ea413b82bf0e0607b40448347058e29040d5401d850a0af454283d51b6606aa00dc0250ffe208c41c884b10fa229c02e8285057a150c266828f04ee0afc00d80b706b6239200dc277057a09741428543083610042668739007e1b9400d86210d46007425886570e661b1413984e6803b0a6c12a8189025200740d58d03005a07840d182c6803b0fd465484b30542069a00dc4cd053601fc1438a57003a08bc22d82550356084c0c4801b025200b4163403f857e0a6c1428739007e188435180690e66128417c81ab0426340c1c088fa807f0afc266829b00fe0a1c19f8d0d04261f8c442803e804b0a1415e8543099a0a3c5428ad1036a37641ea8d1f09ba04a40d58025008601da012c02515a2352413b406f8746142c6034069983e139a00cc001003200041448705067e01fc37b8001050a13343b08ba91b7229bc2c88af7073a379454583a714fa06ac04081dd0a2604a2029c57702fd00761ea8a8f169900661e083a51b710006000801d0032014c147806f0dee059c1a38069010732e40d540698582308409a806880df1bdc189801d0002198c00c8691197218fc31e813b00a2183c5be8bb90dba0acc11f406998422592029c001003a00643838cb91c8d000e15e8543099a0a3c0c4806f03de05540f480a710fa0f9c1948431105a2d7c306840b054e2dc4088847a80031c1400e801900c21c1419f8287003a0064000828f013a1b9c37b800302ce03e415e837f03020142001c1670dde1b9c07c82bd051e0a6c19080030e8a235c46d88dd0faa21a440c88810f4e020c0298069025224340d58329192a17dc0e981c7064d01a640c82bd051e0a6c0c481ef017204e2001c2770642134437786e701f20af414785750afa15fc00180eb121a0ca403481c70bee221453f8a390526013a034c4d1099e1b9c14d833300961f2c08d80d111ae2094034400380060d043e880cb14722d4a04ec705067e0a1c00e8019000203e414780e1063a1bdc0b3809d107204045b38b2b058d04060b382bd051e2494094409d910e2a14568809d065a04a2070c70500320cfc14380f9057a0a3c37b816701c20dfc3218815079d03860b380f9051e0c8413b82bf10661f8c41c88d510ca20540298c57020102764868b69035502662f185bd0452194c5aa85f2812f178c32981cb0be500fe5ad81d0803b00fc46b881910d21c1437b816700320af4147801d07aa37640d58129005a01de45e82c6803b01dc01f88d710321c1437b8019003a18840b3828f06b20dfc1e7809c80ef006438282bd06b215e4070803f11ba1e9c46a880f11ae206437b8167051e00743108547012e0b041a38df700ee014c16a833b015e3aa201fc6f7007e1c1400c828f06b20264070c705024a0d6204cc2bd0e860c7404bc16715b204a45b3883f027a06aa01fc70504ba006414783590cf61a0c37b803f0132235c46a882d06fe21a400c801d0e0a059c15e80970a8613341ea8dd90a5e06ac09484310816340c5a4883f04f9025e3828167003a188400c8359012e0276189809c813300641ac870502ce0a3c01f870504ba0d64341828f06fe1c14147835915a609dc04bc70504ba006415e828f05362b641e78129103220fc26281aa807f059c12e86850d060af414d85790e7615fc39f826904260c343d5834715b2055c070803f07660ed4094854704b21ae435b85af0b5a00b41fb81ab186a2aa2041cdd51d65007600c8359003a0a1c2b4807f04ba0a3c19f808311ae235446c88db0faa22ac4408eeb058e224c31784310c620af476381ab125a17cc326822f0d760f9c1f781af09022d7c0168d6d012e0874025840d0afe28ea041c01d04ba0a1c00c82bd06b215a476381ab051e013c1bf883f02522b641a4404f86260c843a1401d970e0d6200cc0190e0a03e400e86f702ce0a3c1bf82c10319007600e870500320a1c02782e500d6035c37b8b6702ce020c163401d8e0a0064143804f013213340ed806b03560a3c1a382c105ca020c1fa82c716ce00720edc7050691026638280f900320a1c076807f051e013c3bb86f702ce026419f844f08ee310459581db1cea0b1c39b86c70f45020e14783470bc6020a0f3c32703a507465b781d2836b13342a68e8a833b035c383404f80321c14190804f04ee1bdc0b382bf031b1bdc0b38663051e1ddc348863f045a0b0c1a3833b0c1a183c4178329058e07345d0404f8e0a0cfc07c828700fe09dc190828f05360c4c00c8353009e133441987e30de21f9441188150fde225437b8167068e33346fb8283166e063408c86870525013e3bb86f7088e113c15684770132059402784ee81332f9c2c5404f89ee144c3e740198032013c0428705051e0064027832106a603e413b831301321d0c3d088d703c2209460d81b481330c4c33d80990dee) (ReplayFast.packedGroup 6 0x3e400982bd003a0a1c2b485a5083d004e0028313018a002409487930001002600280c502ce003416381cd0dce002459681ab00fe004c00280c502ce004437482bd15720a1400e4013800a0a24042831280231bdc0008005041e004c18580c500220af40b386e70dca09c406f854318fe036c01f4013800a03140948005018a059c00682c7039a004415e800100ce083c37486e71572002401d81aa8023001406281670002083c00682c70dce01ac01981ab170a03ea002c6f700261c140028011051200e200cc6a704710046009870502ce0cfc008870504ba00341638287175622144488005193610c400c84cd0559006600682c71756190c442401380260004002866308f21dec00680191ac623b415a81b307a20f346cb8021000223b415a8d630ef6198c0d983cd00360b6c1cd85cb0d2a053a00cc00100ce2d0400c40219c0209e413d401b80021dec16d85df097a357200cc66300021dec39b85970982038c2eb81990a7a0f1424a800e8027004c0b3833f0032001400d8bfb0582003416381cd050e01fc68380210356144c5b48d4f025100660b38025003203e2012c0050262000200cc287099a00341638001000a03b40e682c10c86221440a8a6b172a06ac0ad812880270014009870709f20082009c00d0026009400c89b2804b004c5d48045004a006450a4025857e0092022c005008a087c4e84045800a1c1c2828059131609bc4ce4013800a00340228877134a34c44c3851d002501160028051008a01dc38384f90026095a03bc2e51afa0014022802500ed004e00081a10ef6056c261860d002623b40c88d3880ef178c266838f0e0e322c28081e1137203a457d4045801a0114002819d098618340994051800a00340008051034201f403b89a080fb001400080510342003403e807713a101f60288059800a1c1c02c8001034226d4185850104fe056c4dc4077861609fc0ad81c280b30b040124051800a0f1c0ce40058dee1c140028050804b13340e685e3004a1c1a028c00d00a1010e27c821d0226288c06f830b071631fa01fc2fb1aba10ac6e1403b87ae18342058d5b01522dc422c8471030900e6006830c8037115c02c4005800a0002006c00d018a1b9c372800103520c4c1018dcd16ce1bdc03f81ab025207740b3400d8dee003200cc1b70001004604a80f8801b003400c860f00020adc3bc8011005a102c25f866900362fec37086070976003a00dcb010f2e0d02008c00d1bce000400c82b70c1e00fc006801b03521de40b380f90652004419f8277057e00e40fd810303c604ec5fd838f007613340b740398002006400d82b70c1e00fc13b82bf057a067c09480430c1e2df451b80d3081e0d043e78184801b00e400080190c1e00345be8af11c52003c128870680b300040cc844708ee063c08f872a8073000400c82b70c1e003401f801b067e00e201fc30916ce011c58f4039807209da01dc60f0f8e322c52881e10bee070403e4039800206a407c801900360a1c076860f056e1de45be8af11c52003c0cc85dd031e13040c887351be6180c173829703c20ddc0738c8a803700043bc86910cc610ba00cc6f70e0a00ec0b380010072006410184cd04ee0afc00d832900b204a406b803f016a1384432886b10de1f8c528881f0bda331202cc00100361dec0d082250a26093c6d2866906d2086c083403f8e0a000401d8039003606ac04a80f902ce080c13b82bf003229a419484cd04ba0a6c1d8812901ae02d443684e1052a21944358a3914a222ac384845f00b2033401f826880b3073c1a883ed08be06b406686bf082e12bc0e940398e0a0cfc143807f0076025407c816704ba01646e68b67035604a45a6803900ed0166382803b012a03e4143833f0ad201fc0b3825d04ee0afc02c81ab169a29a403bc885055a22442188c9a80b3102c02c8771099a15d40a94059889e2c6201dc00103521c1407c801d0ad20a1c15e825d1d8e06ac07b870504ba03e400e8569050e0af476381ab1b9a1c1412e80f9003a15a414382bd1d8e06ac19f81670e0a09dc15f80f9057a09740168615081604a405a804300ee0874205834101961f3c113843107c2326c01d889500b203ca021c4cd0a86245a00ec01d0e0a059c021809d0e0a0b1c00080af107e02fc26340af8dd21b9c3728705039a188407c82bd04ba0a6c094821d165a02d42d98ab9172a2a3432b86591036205440e881f0aae0c7c0e98a51115629fc5498881108611ac2fa83ef07fe10f4057857f0afa16ac26982ec815f02bc3a382eb0956123a057c6b516ea09a204ec7050619010e382801d06260c3200ec00104061c140b3870504ee0afc18980f9057a097414d8043005a06ac19484fb013a221c56887fb003a3334375832709ae17c204ec823109623541ae401d910e2a144198c571d660072021c70504ee0afc18980f9057a097414d8129043a02d4021805b03560ca40cf838f19ee221c5428ad10ff633145e384e1199a073c2a981e6808715e41328dd90356010c432409583520002040c31703360304087405b80b61854205807788b20852034cd5d0115010e53f804280b735b4682816d0f9e217416e8226808702543a0404185ba2d7a01fc3190be100963f18885102a24242fa402180021dec22382ad089e05142eb846902c90076270851b015e105a00cc001088e))) (q (q (ReplayFast.packedGroup 6 0x38c163803d16d200744468a510fae21444658d13049222c420a403f8e0a005c09585a7050a03e461082c7069a0dfc01d8c59026e077c46488c3119e1b9437581cb10d229fc3d380731586038201dc01702561a4407881c908821acc323865f0c7e034c23b85410e4a04d44648051109a2402008c70500320034147890d0172144c19481450022104420780dd01b23a2413c85fd007601fc19f813680772fec1428e21047a0ea40b84019802e1c1415e8285001a0a3c03c85550372006409480f9119e1e9c1ee4019802e1c14006828f00f20af4143890d06523672006c705002e003401a81ab007e04a402282c7007a00ec13b81210652169c142831301f21acc00c828700fe0cfc5b4801d110a223453f87d710a203146618249090a02a442f40198e0a0114163803f024200d40d5844f0b4e1a44078844105ba0724089802b08ee07c415a86670032049466b800f0b962174008402b8e0a0a1407c8277071e0d4c094803d062604443e784f707fa1f34425884910a6203c53f8a390fb20d0c062802b04ea0fb2022c035007e011c22787830c1e03ec15b8093023e1b8c37081f117f60664363403f889e1e0c06481a10a260e342ed84c103e2044c15a8c9c801b1c1400b812b027600340cf82bd035613ec2aa828500760c4c13b80f9007e0b1c1a9838f008a33dc4428865118617ac6728133099e13440e28242807f005c382813b001a011c19482bd0c1e03ec15b803f00c608ac59d833f03823bd2006c0170e0a0324075813b06520af409e80331b3a0a1c348813f0c12330403a80a3001a066c275810481471a4446988fd0c7e07240dd80a280eb1a440608075017a23f40df81c9014504fe34880c9007602c4322863f0392234c333811301822614081413d802e1c1415e813b035613ec2aa828500760c4c13b80f9007e018c59d833f1192230c4668353104a29fc440838f146a327c6068cb509a20a4a09dc0170e0a0a1401d80f9057a155465c81b9118629fc13b840b0c1a33e451a403b820e022c3828017057a155401d81ab065213ec6ce828701ee191c3d28b3a8077081c01d4117802e0d341be8117067904e600b87830192068407480cb01ba0bbc0058823055e2abc4b683d0826b005c1b08134826f005c6cd8c58826b060c38c40c7802e04ac1ea84fb10d2031a099c0171cfa04be00b812b01ce2bcc0e9412b8e0a0a6a068c107011502062c183970e890036040800c803f034400f409381260032093c16b00190496135800c817b02f40064121824e003208fc1d90019046e54a800c82270934006410d8f5a0032085ca9d0019041e180800c81830304006410385c6003207dc315001903be182800c81ab0c6c00640c9862e003203ac2e100190096323802500e902ee064800c809301a42c78005017e01640508497037203942a08140808300342898049028a07c420881d703ee09e201bc14b0d4a110445b4027889e003406a802708860452013c00d049a0fec01b8041004e03ec0a681431d2e02ea064cc7d051a30f45f280df15620322071c0ef0019022e00680690d3610442c78b730142022c072843f0791015e006851303423354096810302ee0ebc12684c100ae038a081c00d040204b2078c22701e2050c47e405980b2080c05f4101801a0c0c0fa8a9516ce330402381d501c903d601e80f5041600aa024c1a1089e144c02485d91d46091207fc69907461d62050c00d06020bec55284f7073614d2045c36711d101660068301092e1b3c552808b01ca1a946f94049801a0c5c28981a11aae03a2013c193004e113c13c8513034211dc08a86a701a604ba013c00d050a016402480a1049a03ec013819b01820aac0a8811f001d03ee006824d00ca0d7c158826b0179034e16980d300ca08e411d8471001d034e169811f1c420482064c00d17aa34cc0fc8adb017a381a052c3a90c1e1a443008df316fa2ee462480d310ba11c42788179014a11dc07f85cf0191028e006824d062e0b8c05e80c10a9d018e348860f16fa2ee465b8df301a6312442e8471014a089c051806280b700b402d40f7801a0c040c98068804b1a44012863e81e700340fa8303093900d63b8810b1c5100c6006860d0602125c65b83d70062101401a83e4815f00343068301092e102c6e680ae807732e401d40af801a2bc40c3401b8b221dac05740018ed6164434f85910ed6001c14284c31ce614340008835032e006a076c37d02f903a600681a1062e144c08640e78abe0fca070c72703d5036e24682730849031e2a280c681a30b4400640cd8cb612bc6d040c582b2260205cc44f188102de2a5872111861fc429840b5846a096a057c4c3029202bc0b48dac815f164c28785de81530d9410983950e85018e4698d08807f0adc307803e800300040314079800201e2051c00105210276000828a812b0004095408d800224fa044c001065501f60008eda80ef00041b94067800236fa02cc00103f901463308136808b28e453f838f154e1d1200bc001002d00fe32380a300e900e6307864700ea1a4454340258986183445940218986156a00ec55d07d1006e04682df001d004e3b58699000e183428e84c301121b8436c859504c620d42eb4011889e13c2006c001037900260f083ec800b113c3b840018dee00040d48005018a002409481670022097400682c70626) (ReplayFast.packedGroup 6 0x30a006c7050256005c00180f90caa002c1638621001a06ac1948011099a152c68d80071b3e232446186ed0bca179c0af82990faa21a441585810b06186c66e84e3042601c4025809b015a074c40680cd053e1cfc1a140118e0a003407c8003002e1c1400582c700261c140008003002e06ac1dd82bd089e002c05f803306520b1c02c80150022035c01584770a8224c2008c0010a2606840648041024d00360018705002e03e432a80190022346c4618a7f003609dc006808f0fd20af200dc705000604ac00b86551a36232443487d50a96133400582c7010a20fc15e8043025215e431d8461023a120c0af80ab07de1b94011401980061c1400b80f900160b1c009c28f06fe0d342d440118e0a03e400180170e0a1954002840b057a2cec46488c3104a29fc00882e904ed0046000810701ee01a403e842b0445002e00b80030e0a000400586a3050a0024266854b0e4223243ea8869002206ac19483bb1776337427182bd09f204840e080a708f22b9c06a8591020601dc02f80668023002c351809080171c14001812b002e002c07c80090c4213342a58d1b1192230c53f882b002209dc1898353071e00342e48a35011e0fe40408ac304d2092c4048bf306860d5411b40118006005c3828dcd03562eec5b38120801b000c00b807b1591002e0018705002e002c0d580f90012003413b831306a60ca41dd80130d0a1a0c008828f1b06376c0b084248027005c1c7800903fe237c51a855d0abe235c46a87d5155e007c391401180021c14001801701f606ac1dd82bd065200243428683089e009c09480d700221f544348cdd0be207043758bbb09c2150405381150226040a008c003002e04ac1c7800903fe188441788c911ae057409780e715e61c8c043808f100e007c0678161110a0d0c51c8ed9046d003600180170e0a002c0d5811b021a05cc1dd821b057a040401b81f28017373402d40098006195400b40078e0a005c00183290a963472001c0010e0a0972000c0170e0a00342a5800300120a3c00580110026001c03f834d0e46232443484610652000400d4013802e1c14004800306420c4c07c8011001a152c009872111be232433d8d0710d20ca42304013802e1c140048011051e00342a5807f19720ca4230886911922af2008c0170e0a002c004828f024200440038013050e01fc194834d1c4a1c8a008c0170e0a00240018321062603e4090828f04ee00342a5890d06520044460872111be16042c188c90faa209400c892d050d0066382890d0652000c13b86b30c42090460f86ed0be10046382801700060c4c00480f9051e003432780110b02160c382801700060c4c004828f04ee00342a586b306a6022455e82411192209460f4011802e152c6c0400b802e04ac382800d00120a3c03c807f0a961c84464886900320bcc46787a7119a22043ea82bd007606ac14384cd0d662434094818909922e5c2bb80988013008409880170e0a002c006854b004200d4194846110d6294400881ab10d223243948345004a0b1c2f882f7109e219451c800304ee03e401881290f9a0ff40048608806300d401280330f06032464e81a101d20abc1e580dd075d00963c1860f01f60adc096810b008e066404984988043005c3828011001a0af401080310355008600b8705057a00440018277001a152c2668cb9036e0a1c19f80f90626215c0ca85790502230c16582c917121a243438a7f086e3034025400b8e0a005c0088003001a152c26684f90242032400c8783006a06dc0d083290042029c271886911921ca41a28c9d079604b415780331d32002a010c1a1006a0324087805700650066382806080231c1400b807f0d22191c0088783004206ac01c82c70652000c003831301f2197c13b800d0a9613341a980190252048401e84611d5617ac43485ed0ffe208c46a88c90a6608343848a350a0e04ba00cc0170e0a01fc00880390d22191c3c180210066001c07c800304ee0034074813901ba078461b8e2105490046382800300fe001c18980f9001a0af406380828007005c382800d0022009400181ab00760ca42a580ff0e42232443484610032048201dc705002e0af4018cd1b15d20f52001c705002203cc306800d107e01ac205812902422dc4001857506822c440724025802e1c14008828f00fe01746108079058e00940d5832900321c1400b812b00fe01e42d3865f001a152c3598129024200f423080b310d601444278900803303bc05d4011802e1c14008800d0a961c844648019015e06aa00cc70510d2041c00683d501160af2008c705002e04ac03f8031065206ac61082c700ba03e432f86610c9e041c1d8800d0a96133435980d100d20af423f83d50af213ec432886b150a21a4026837514fe1fc4427887d00a20bac235889d0e8e14bc2db87eb00da10ec0c583d90f9900363828011024204a400c85a7050a003414780f9000a06ac194803f04ee0c4c1908045058e00ec143807f16d22214446888f14fe1f5c402804f01ea2b4a01dc705002e0b1c142831304ee00140d5844f024204a42d3834d0076018a022c705001a00fc142831304ee00642d3828f008a01fc031c705002e0a1407c8ddb1236360c4aa816101b5011614280a4807f1c1400b812b0032001419481ab089e004409081290b4e0a14006828f0d6600fc143807f067e)) (q (ReplayFast.packedGroup 5 0x14005833f000e002c00b800500120034000812b0e0a152c0dc800f067e230c26683c3000600bc15e4003801a005c0958003000a15ec123400f8016000c3828009002e0014095800d0a9606e446487d5002209dc00786e9067e34741f78b5b118620ac340867f00260a3c08b8ddb06f2086408c80b50599004e38280010572002c002801700060034382854b037223243ea8b4d0356102c43484cd0cf6004c094812104a61324055812316920b1a009c00b00061c1400680010012005c002812b0a9606e446487d5169a06ac205800f0dd20cfc68e83ef10c22d6c46187f1119e1334340802d0a2e0b1c04b81c5083a069405b84f500a6032c04f401180ba0002007c005002e003400587050012000c2a581b911921f54430833f032a06c468e83ef169a06ac46688810d0219fc00b80010e0a00142a58353059e00bc41f804b057a04a4090857b1a4500161428001801600043828009002e03e42b4800504ee0c4c007854b02e9003e0058017025600240018705001a000419f8005062609dc07c856919660e3c46a833111be39bc55783db08ba37a4579835700aa216421c848111a100160018009002e000400687050016001407c8569067e003c147837f14f60d344aa88cb1186027452686e9112e20ac11a8231086e045c10b400f80161c14006812b0002002400b8003000a0cfc07c8569020e01a423f84cd0a96346c46488cb11861f5444b83c3169a18c463c85830af208cc11884330a2a08241ab8863096a2fe2002c00b0012005c000800d00061c1407c8569067e0014147837f14f60d344aa88c3149a1ba453f882b08620cf459481110aea089a002c00b0e0a0024000801700060034095810707620cfc07c856900d210ac20880a109de037c00281ab033e0ca45a6801d1a3a221452888870abe224446588a70c6201245798e33046607fc231400580161c14000812b0006003400b810700d210ac05080df0252104427784f901f215a400282bd048e33842aa8ba3176500360058705050d002e00180170e0a003400582c7001e004423c828f14f6233c3d388bb00ba09da008c003002e1c140d583bb0579003e00b87050006003439c865500160b1c310801108f20a3c53d834d02c6232c46788ab0f4e2f4445d84a7090e09dc007812901da0884273400f80061c1400086a30e96002c1638479051e0a8c28e80ef152e02542ca800f06ee1024252844b076e00a45b9817b05ea02f408440118006005c0008705001a195414282bd0a8a002c163806f04ee0cbc147839f099a1a8c2058d03042202c4218863f0c720234237857500ca109c603826706460efc214810301fa) (ReplayFast.packedGroup 0 0xe0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475460 : (runProg 6 (evenMask 217) (s2475460,get4 s2475460 0) p2475460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h29 h42 h50 h52 h61 h64 h107 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4138,Z952,Z952⟩,(R (R Z1772 u43 43) u51 51),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3762,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u7 Z1962 7),Z2810⟩,⟨⟨Z570,Z3916,Z570,Z570⟩,Z1402,(R u42 Z2237 42),Z3052⟩,⟨⟨Z749,Z4012,Z749,Z749⟩,Z1539,Z2396,Z3309⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3572,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4167,Z998,Z998⟩,Z1831,Z2700⟩,⟨⟨(R u65 Z399 65),Z3824,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,(R u71 Z2003 71),Z2841⟩,⟨⟨Z613,Z3944,Z613,Z613⟩,Z1418,Z2269,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z784,Z4033,Z784,Z784⟩,Z1570,Z2424,Z3333⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,(R (R Z1054 u69 69) u93 93),Z1880,(R Z2750 u125 125)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R u57 (R u29 Z1223 29) 57),Z2051,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u29 Z1453 29) u61 61),Z2329,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1623,Z2464,Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u6 Z1920 6),(R u50 Z2771 50)⟩,⟨⟨Z512,Z3897,Z512,Z512⟩,(R u122 Z1315 122),(R (R u42 Z2141 42) u58 58),Z2910⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,Z2357,Z3293⟩,⟨⟨Z898,Z4097,Z898,Z898⟩,(R u65 Z1673 65),Z2487,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z975 u28 28) u52 52),Z4144,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u115 Z1778 115),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3778,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R u7 Z1974 7),Z2821⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,Z1406,Z2241,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u188 188)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1544,Z2410,Z3314⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3579,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1848,Z2712⟩,⟨⟨Z424,Z3828,Z424,Z424⟩,Z1193,Z2016,Z2846⟩,⟨⟨Z633,Z3948,Z633,Z633⟩,Z1425,Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z791,Z4040,Z791,Z791⟩,(R Z1582 u93 93),Z2436,Z3341⟩⟩,⟨⟨⟨Z190,Z3652,Z190,Z190⟩,(R u6 Z1067 6),Z1889,(R u50 Z2754 50)⟩,⟨⟨(R Z473 u106 106),Z3876,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1231 57),Z2061,Z2888⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u29 Z1483 29),(R u42 Z2334 42),(R Z3237 u61 61)⟩,⟨⟨Z856,Z4064,Z856,Z856⟩,Z1635,Z2471,Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3710,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2787⟩,⟨⟨Z521,Z3902,Z521,Z521⟩,(R Z1344 u28 28),(R u107 Z2203 107),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,Z2365,Z3297⟩,⟨⟨(R Z924 u51 51),Z4101,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1694,(R u57 Z2505 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4159,Z981,Z981⟩,(R u115 (R u107 Z1789 107) 115),(R u115 Z2681 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3801,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R u115 Z2833 115)⟩,⟨⟨Z580,Z3932,Z580,Z580⟩,Z1410,(R u107 Z2255 107),(R u122 Z3091 122)⟩,⟨⟨Z768,Z4023,Z768,Z768⟩,(R u29 Z1549 29),(R u107 Z2414 107),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3594,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u29 Z1013 29),Z1852,(R Z2722 u61 61)⟩,⟨⟨Z433,Z3835,Z433,Z433⟩,Z1200,Z2025,Z2856⟩,⟨⟨(R u6 Z642 6),Z3954,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u29 Z1433 29),(R Z2299 u61 61),Z3198⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1587,Z2444,Z3373⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3658,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R Z1900 u69 69),(R u50 Z2759 50)⟩,⟨⟨(R Z496 u43 43),Z3880,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1269,(R u57 (R u42 Z2074 42) 57),Z2896⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,(R u29 Z1487 29),Z2339,Z3257⟩,⟨⟨Z866,Z4072,Z866,Z866⟩,Z1639,Z2476,Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3733,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u70 Z1944 70),(R Z2800 u114 114)⟩,⟨⟨(R Z550 u28 28),Z3906,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1353,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4000,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1528 u93 93),(R Z2380 u106 106),Z3301⟩,⟨⟨Z929,Z4109,Z929,Z929⟩,(R u42 Z1704 42),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3483⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z988,Z4163,Z988,Z988⟩,(R Z1823 u52 52),Z2691⟩,⟨⟨(R u1 Z370 1),Z3808,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1170,(R u71 Z1997 71),(R u115 Z2837 115)⟩,⟨⟨(R u29 Z599 29),Z3936,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1414,(R u107 Z2259 107),Z3095⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,Z1565,(R u107 Z2419 107),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,(R Z1874 u5 5),Z2730⟩,⟨⟨Z442,Z3841,Z442,Z442⟩,Z1210,Z2035,Z2869⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1442 29),(R Z2324 u105 105),Z3211⟩,⟨⟨(R u65 Z821 65),Z4051,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1612 u28 28) u64 64),(R Z2459 u64 64),Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u6 Z1909 6),(R u50 Z2766 50)⟩,⟨⟨(R u107 Z504 107),Z3884,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1293 u28 28) u58 58),(R u42 Z2130 42),Z2906⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2343,(R Z3262 u123 123)⟩,⟨⟨Z882,Z4076,Z882,Z882⟩,(R u1 Z1653 1),Z2483,Z3439⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3757,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R Z2805 u114 114)⟩,⟨⟨Z559,Z3910,Z559,Z559⟩,(R (R Z1371 u89 89) u123 123),Z2223,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z735,Z4008,Z735,Z735⟩,(R u29 Z1535 29),Z2385,Z3305⟩,⟨⟨(R u115 Z939 115),Z4132,(R u115 Z939 115),(R u115 Z939 115)⟩,(R (R Z1744 u106 106) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z972 u28 28),Z4139,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u107 Z1774 107),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3763,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2814⟩,⟨⟨Z572,Z3921,Z572,Z572⟩,Z1403,(R u42 Z2238 42),(R (R (R (R Z3073 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z751,Z4013,Z751,Z751⟩,Z1540,Z2398,Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3574,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,Z1844,Z2704⟩,⟨⟨(R u65 Z405 65),Z3825,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,(R u71 Z2004 71),(R u115 Z2843 115)⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,Z1419,(R Z2275 u106 106),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,Z1578,(R u107 Z2425 107),Z3335⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,Z1057,Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z469 u106 106),Z3873,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1225 57),Z2054,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u29 Z1454 29) u61 61),(R u42 Z2330 42),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z847,Z4060,Z847,Z847⟩,Z1624,Z2465,Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3696,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2781⟩,⟨⟨(R u107 Z513 107),Z3898,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1316 u89 89),(R (R u42 Z2142 42) u58 58),Z2911⟩,⟨⟨(R u7 Z704 7),Z3989,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2358,Z3294⟩,⟨⟨Z900,Z4098,Z900,Z900⟩,(R u65 Z1679 65),(R u57 (R u50 Z2493 50) 57),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z976 u28 28) u52 52),Z4145,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u115 (R u107 Z1780 107) 115),(R u115 Z2678 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3780,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R Z2829 u51 51)⟩,⟨⟨Z577,Z3929,Z577,Z577⟩,Z1407,Z2242,(R (R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z760,Z4017,Z760,Z760⟩,(R u29 Z1545 29),Z2411,Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,Z1849,Z2713⟩,⟨⟨(R u42 Z425 42),Z3829,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1194,Z2019,Z2847⟩,⟨⟨(R u6 Z635 6),Z3949,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1427,Z2287,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,(R Z1583 u93 93),Z2437,Z3351⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3653,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),Z1890,Z2755⟩,⟨⟨Z474,Z3877,Z474,Z474⟩,(R u57 Z1232 57),Z2062,Z2889⟩,⟨⟨(R u70 Z676 70),Z3975,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 Z1484 29),(R u42 Z2335 42),Z3245⟩,⟨⟨(R u50 Z858 50),Z4065,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1636,Z2472,Z3424⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3712,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R u70 Z1938 70),Z2788⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,(R Z1345 u28 28),(R u107 Z2205 107),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z721 71),Z3997,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,Z2369,Z3298⟩,⟨⟨Z925,Z4104,Z925,Z925⟩,(R u42 Z1695 42),(R u50 Z2547 50),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z4160,Z983,Z983⟩,Z1799,(R u115 Z2682 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3803,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R u71 Z1991 71),Z2834⟩,⟨⟨(R u29 Z586 29),Z3933,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1411,(R u107 Z2256 107),(R u122 Z3092 122)⟩,⟨⟨Z769,Z4024,Z769,Z769⟩,(R u29 Z1550 29),(R u107 Z2415 107),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1019 29),Z1860,(R Z2725 u61 61)⟩,⟨⟨(R u42 Z434 42),Z3837,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1202,Z2028,Z2859⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1434 29),(R Z2300 u61 61),(R u122 Z3201 122)⟩,⟨⟨(R u1 Z802 1),Z4047,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1609 u28 28) u64 64),Z2450,Z3375⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3660,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R Z1901 u69 69),(R u50 Z2760 50)⟩,⟨⟨(R Z500 u43 43),Z3881,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1277,(R u42 Z2121 42),Z2898⟩,⟨⟨Z686,Z3979,Z686,Z686⟩,(R u29 Z1488 29),(R u42 Z2340 42),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z872,Z4073,Z872,Z872⟩,Z1640,Z2477,Z3433⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3735,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R Z2801 u114 114)⟩,⟨⟨(R Z551 u28 28),Z3907,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1356,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4005,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u93 93),(R Z2381 u106 106),Z3302⟩,⟨⟨(R u115 Z931 115),Z4110,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u50 Z1705 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3568,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z989,Z4164,Z989,Z989⟩,(R Z1824 u52 52),Z2692⟩,⟨⟨(R u1 Z373 1),Z3809,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,(R u71 Z1999 71),(R u115 Z2838 115)⟩,⟨⟨(R Z602 u5 5),Z3937,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,Z2266,Z3097⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1566,(R u107 Z2420 107),Z3327⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,Z1037,(R Z1875 u5 5),Z2736⟩,⟨⟨Z448,Z3854,Z448,Z448⟩,Z1212,Z2043,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z656,Z3963,Z656,Z656⟩,(R (R u29 Z1450 29) u61 61),(R (R Z2325 u105 105) u125 125),Z3228⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1613 u28 28) u64 64),(R Z2460 u64 64),Z3382⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3675,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z2767⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,(R Z1294 u58 58),(R u42 Z2132 42),Z2907⟩,⟨⟨(R u7 Z695 7),Z3983,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2345,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z892,Z4090,Z892,Z892⟩,(R u1 Z1658 1),Z2484,Z3441⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3758,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z2806⟩,⟨⟨Z560,Z3913,Z560,Z560⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2234 42),(R u57 Z3000 57)⟩,⟨⟨Z739,Z4009,Z739,Z739⟩,(R u29 Z1536 29),Z2386,Z3306⟩,⟨⟨(R u115 Z942 115),Z4135,(R u115 Z942 115),(R u115 Z942 115)⟩,(R (R Z1745 u106 106) u114 114),(R u115 Z2627 115),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4142,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u115 Z1775 115),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3775,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2815⟩,⟨⟨Z574,Z3922,Z574,Z574⟩,Z1404,(R u42 Z2239 42),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z752,Z4014,Z752,Z752⟩,Z1541,(R Z2404 u43 43),Z3311⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,Z1846,Z2706⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3826,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1184,Z2005,(R u115 Z2844 115)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3946,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1420,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1579,(R u107 Z2427 107),Z3337⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,(R u6 Z1060 6),Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z471 u106 106),Z3874,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u57 Z1226 57),Z2059,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2332,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4061,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1627,Z2466,Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3707,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2782⟩,⟨⟨(R u107 Z516 107),Z3900,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1322,(R (R u42 Z2143 42) u58 58),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,Z2359,Z3295⟩,⟨⟨Z903,Z4099,Z903,Z903⟩,(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2496 50) 57),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z977 u28 28) u52 52),Z4146,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u115 Z1784 115),(R u115 Z2679 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3782,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R Z2831 u51 51)⟩,⟨⟨Z578,Z3930,Z578,Z578⟩,Z1408,Z2243,(R u122 Z3089 122)⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,(R u29 Z1546 29),Z2412,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1850,Z2716⟩,⟨⟨(R u42 Z428 42),Z3830,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1196,Z2022,(R u115 Z2849 115)⟩,⟨⟨(R u6 Z638 6),Z3950,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1430 29),Z2289,(R u122 Z3195 122)⟩,⟨⟨(R u1 Z795 1),Z4044,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1584 u93 93),Z2439,Z3353⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3654,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1892,Z2757⟩,⟨⟨Z477,Z3878,Z477,Z477⟩,(R u57 (R u29 Z1234 29) 57),(R u57 (R u42 Z2070 42) 57),Z2892⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u29 Z1485 29),(R u42 Z2336 42),Z3246⟩,⟨⟨(R u50 Z860 50),Z4068,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1637,Z2473,Z3425⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u70 Z1940 70),Z2793⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,(R Z1346 u28 28),(R u107 Z2214 107),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z723 71),Z3998,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,Z2371,Z3299⟩,⟨⟨Z926,Z4105,Z926,Z926⟩,(R u42 Z1698 42),(R u50 Z2548 50),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z4161,Z984,Z984⟩,(R Z1820 u52 52),(R u115 Z2683 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3805,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u71 Z1993 71),Z2835⟩,⟨⟨(R u29 Z590 29),Z3934,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1412,(R u107 Z2257 107),(R u122 Z3093 122)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1552,Z2416,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1022 29),Z1866,(R Z2726 u61 61)⟩,⟨⟨(R u42 Z437 42),Z3839,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1204,Z2033,Z2862⟩,⟨⟨(R u6 Z647 6),Z3956,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1436 29),Z2311,(R u122 Z3202 122)⟩,⟨⟨(R u1 Z804 1),Z4048,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1610 u28 28) u64 64),(R Z2456 u64 64),Z3376⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R Z1903 u69 69),(R u50 Z2764 50)⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,(R (R Z1291 u28 28) u58 58),(R u42 Z2124 42),Z2901⟩,⟨⟨(R u7 Z688 7),Z3980,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u29 Z1490 29),(R u42 Z2341 42),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z873,Z4074,Z873,Z873⟩,(R u1 Z1644 1),Z2479,Z3434⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3737,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R Z2802 u114 114)⟩,⟨⟨(R Z552 u28 28),Z3908,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1365,(R (R u107 Z2221 107) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z730 71),Z4006,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1532 u93 93),Z2382,Z3303⟩,⟨⟨(R u115 Z933 115),Z4111,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u50 (R u42 Z1707 42) 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3569,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z990,Z4165,Z990,Z990⟩,(R Z1825 u52 52),Z2693⟩,⟨⟨(R u1 Z379 1),Z3818,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,(R u71 Z2000 71),(R u115 Z2839 115)⟩,⟨⟨Z607,Z3938,Z607,Z607⟩,Z1416,Z2267,(R Z3103 u123 123)⟩,⟨⟨Z778,Z4031,Z778,Z778⟩,Z1567,(R u107 Z2421 107),Z3328⟩⟩,⟨⟨⟨Z161,Z3617,Z161,Z161⟩,Z1043,(R Z1877 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z450,Z3861,Z450,Z450⟩,Z1213,Z2045,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3964,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u29 Z1451 29) u61 61),(R (R Z2327 u105 105) u125 125),Z3230⟩,⟨⟨(R u65 Z830 65),Z4055,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1616,(R Z2461 u64 64),Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3688,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u6 Z1914 6),Z2768⟩,⟨⟨(R u107 Z507 107),Z3886,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1295 u28 28) u58 58),(R (R u42 Z2138 42) u58 58),Z2908⟩,⟨⟨(R u7 Z697 7),Z3984,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,(R u42 Z2346 42),Z3291⟩,⟨⟨(R Z894 u114 114),Z4093,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1659 1),Z2485,Z3443⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3759,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),Z1952,Z2808⟩,⟨⟨Z564,Z3914,Z564,Z564⟩,(R Z1373 u123 123),(R u42 Z2235 42),(R u57 Z3003 57)⟩,⟨⟨Z745,Z4010,Z745,Z745⟩,(R u29 Z1537 29),Z2390,Z3307⟩,⟨⟨Z945,Z4136,Z945,Z945⟩,Z1746,(R u115 Z2630 115),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z974 u52 52),Z4143,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u107 Z1777 107),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3776,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2820⟩,⟨⟨Z575,Z3923,Z575,Z575⟩,Z1405,Z2240,(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1543,(R u107 Z2409 107),Z3313⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3577,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1847,Z2707⟩,⟨⟨Z421,Z3827,Z421,Z421⟩,Z1187,Z2011,(R u115 Z2845 115)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3947,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1421,Z2278,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z789,Z4039,Z789,Z789⟩,(R Z1581 u93 93),Z2435,Z3339⟩⟩,⟨⟨⟨Z189,Z3651,Z189,Z189⟩,(R u6 Z1063 6),Z1886,Z2753⟩,⟨⟨(R Z472 u106 106),Z3875,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 (R u29 Z1229 29) 57),Z2060,Z2887⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u29 Z1482 29),Z2333,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u50 Z854 50),Z4062,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1634,Z2470,Z3410⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3708,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),Z1926,Z2783⟩,⟨⟨(R u107 Z519 107),Z3901,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1343 u28 28),(R u107 Z2201 107),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,Z2363,Z3296⟩,⟨⟨(R Z921 u51 51),Z4100,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1693,(R u57 (R u50 Z2497 50) 57),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4158,Z978,Z978⟩,(R u115 (R u107 Z1786 107) 115),(R u115 Z2680 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),Z1979,(R Z2832 u51 51)⟩,⟨⟨Z579,Z3931,Z579,Z579⟩,Z1409,(R u107 Z2254 107),(R u122 Z3090 122)⟩,⟨⟨Z763,Z4020,Z763,Z763⟩,(R u29 Z1547 29),(R u107 Z2413 107),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u29 Z1009 29),Z1851,(R Z2721 u61 61)⟩,⟨⟨(R u42 Z431 42),Z3833,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1198,Z2023,(R u115 Z2850 115)⟩,⟨⟨(R u6 Z641 6),Z3953,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u29 Z1431 29),(R Z2297 u61 61),(R u122 Z3196 122)⟩,⟨⟨(R u1 Z798 1),Z4045,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1586 u93 93),Z2442,Z3372⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3656,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),Z1895,(R u50 Z2758 50)⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,(R u57 (R u29 Z1235 29) 57),(R u57 (R u42 Z2072 42) 57),Z2894⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 Z1486 29),Z2337,Z3247⟩,⟨⟨(R u50 Z863 50),Z4069,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1638,Z2474,Z3427⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3715,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2794⟩,⟨⟨Z531,Z3905,Z531,Z531⟩,Z1348,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),Z3999,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,(R Z2377 u106 106),Z3300⟩,⟨⟨(R u115 Z928 115),Z4108,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u50 (R u42 Z1701 42) 50),(R u50 Z2560 50),Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z987,Z4162,Z987,Z987⟩,(R Z1822 u52 52),Z2690⟩,⟨⟨Z368,Z3806,Z368,Z368⟩,Z1168,(R u71 Z1994 71),Z2836⟩,⟨⟨(R u29 Z596 29),Z3935,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1413,(R u107 Z2258 107),(R u122 Z3094 122)⟩,⟨⟨Z772,Z4028,Z772,Z772⟩,Z1553,Z2418,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1027 u5 5),Z1869,Z2729⟩,⟨⟨(R u42 Z440 42),Z3840,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1207,Z2034,Z2863⟩,⟨⟨(R u6 Z648 6),Z3961,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1440 29),(R (R Z2323 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨⟨Z814,Z4050,Z814,Z814⟩,(R Z1611 u64 64),(R Z2458 u64 64),Z3378⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3663,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),Z1905,(R u50 Z2765 50)⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,(R (R Z1292 u28 28) u58 58),(R u42 Z2126 42),Z2904⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u29 Z1491 29),(R u42 Z2342 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z876,Z4075,Z876,Z876⟩,(R u1 Z1650 1),Z2482,Z3437⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3756,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R Z2804 u114 114)⟩,⟨⟨(R Z553 u28 28),Z3909,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R Z1370 u89 89) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z732 71),Z4007,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2384,Z3304⟩,⟨⟨(R u115 Z937 115),Z4112,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2566 50) u58 58),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3570,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z996,Z4166,Z996,Z996⟩,Z1830,(R Z2699 u114 114)⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,Z1176,(R u71 Z2002 71),Z2840⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,Z1417,Z2268,Z3158⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,Z1569,Z2422,Z3331⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,(R (R Z1051 u69 69) u93 93),Z1879,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z453,Z3866,Z453,Z453⟩,(R u57 Z1220 57),Z2049,(R Z2882 u52 52)⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u29 Z1452 29) u61 61),(R (R Z2328 u105 105) u125 125),Z3231⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1620,Z2463,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u6 Z1915 6),(R u50 Z2770 50)⟩,⟨⟨(R u107 Z510 107),Z3896,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u122 Z1310 122),(R (R u42 Z2140 42) u58 58),Z2909⟩,⟨⟨(R u7 Z700 7),Z3985,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,(R u42 Z2348 42),Z3292⟩,⟨⟨(R Z896 u114 114),Z4094,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1670 65),Z2486,Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3760,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z1958,Z2809⟩,⟨⟨Z566,Z3915,Z566,Z566⟩,(R (R Z1374 u89 89) u123 123),(R u42 Z2236 42),(R u57 Z3012 57)⟩,⟨⟨Z746,Z4011,Z746,Z746⟩,(R u29 Z1538 29),Z2392,Z3308⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,(R (R Z1770 u43 43) u51 51),(R u115 Z2639 115),Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475460 ok2475460)
