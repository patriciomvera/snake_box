import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2477650 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 119858981978166) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 139103053717661)) (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 125908377247941) (lf 66528037642281)) (node (node (lf 84628054252200188107210772) (lf 1089553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846777897163571364) (lf 14027432139) (lf 1957999)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 1414164371881811994) (lf 66526426865737) (lf 208915598770268))) (node (node (node (lf 303109) (lf 3522841) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 7084410014100092207262) (lf 14967070879)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1646665) (lf 136904835670185)) (node (node (lf 32437539397651) (lf 15301910628) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552431766) (lf 7449731147) (lf 140203773485231)) (node (node (lf 10805829785) (lf 16644186232) (lf 10805829785) (lf 10805829785)) (lf 9224227823600260169882) (lf 14564368537) (lf 17114718431))) (node (node (node (lf 110512261243017) (lf 3506473) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 138551887888456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575609) (lf 1876069)) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 120409073868947) (lf 12080021511) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 12396576851988690042896) (lf 16175194349)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 138003676373211) (lf 2089153))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 16040927399)) (node (node (lf 30238650327059) (lf 3539321) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 12684861595) (lf 16107044871) (lf 12684861595) (lf 12684861595)) (lf 106115288703145) (lf 121510330671253) (lf 16711884985)) (node (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 68725718556701) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 136351656640566) (lf 11745419427) (lf 11745419427)) (lf 106115691372719) (lf 69825364451359)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (lf 8707709976289488486564) (lf 8412670172895966150788) (lf 16712016101)) (node (node (lf 101715094462613) (lf 12080021509) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 14027432133) (lf 69826572574799)) (node (node (lf 12819095707) (lf 13422362641) (lf 12819095707) (lf 12819095707)) (lf 138001528627387) (lf 1777877) (lf 16980599021))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 17114587295)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 99135754491495030974873608) (lf 1630363545496281130)) (node (node (lf 50031738707987) (lf 16107217008) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 14966989007) (lf 1974385)) (node (node (lf 12953329817) (lf 17046839422) (lf 12953329817) (lf 12953329817)) (lf 35738222026781) (lf 14564270233) (lf 140204578824383))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 12953559201) (lf 1603338648727093284)) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 1663051) (lf 62129722712109)) (node (node (lf 981886983952621714) (lf 12483354682) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524816023577) (lf 16174948559) (lf 16175177937)) (node (node (lf 55528088969251) (lf 100066832859176) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 1126021967399051466) (lf 2072817))) (node (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 131957099724906) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 15973810342)) (node (node (lf 100615985504407) (lf 3391869) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 14832378013) (lf 16912449543) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 120960574849172) (lf 16980599019)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 16980353243) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 17114587355)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 13490512067) (lf 16175145161)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 15906611405) (lf 132507192090831)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 1777865) (lf 16980353213))) (node (node (node (lf 319495) (lf 3162407) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738221944865) (lf 1827025)) (node (node (lf 46730922074131) (lf 3424613) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 114912455614661) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 17046683653) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 16040714443) (lf 62129856913457)) (node (node (lf 2885984291) (lf 102264782405656) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 52233044189259) (lf 17114833137))) (node (node (node (lf 1286289) (lf 3391797) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3506545) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497287824) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 2214830101) (lf 13422878792) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 1744981) (lf 2048178)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 1126020867820175514) (lf 16712081601))) (node (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 1908841)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (lf 1387141674136010772) (lf 5167996997) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 10200743953) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 14564253847) (lf 17114816731)) (node (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 121510733455517) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347790445215167578120) (lf 128655343566906) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 1826975)) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 13893165251) (lf 15638012073)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 5436465223) (lf 17114718443)) (node (node (lf 35736342732825) (lf 15704662122) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029098) (lf 14564270233) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 1810641)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 128107132035269) (lf 1126030764565946538)) (node (node (lf 120409073885339) (lf 10200743943) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 8781650092566125297862) (lf 111225344864161882050265136)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 1558297154291458074) (lf 2089209))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 127558718357668)) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148170915) (lf 129206509478091) (lf 68726792429613)) (node (node (lf 6241361941) (lf 15301640199) (lf 6241361941) (lf 6241361941)) (lf 136902151184567) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 51133398294557) (lf 3162371))) (node (node (node (lf 1433735) (lf 3457347) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 139654620758136) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 66527500738633)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 2080595991) (lf 12080021521) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433495704) (lf 14497136790) (lf 16846119099)) (node (node (lf 10846928735012479320070) (lf 102266795671606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956063) (lf 14832803997) (lf 3244301))))) (node (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 125356540198966) (lf 11745435815) (lf 11745435815)) (lf 106115691405487) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 7822338331541218279556) (lf 62129453998121)) (node (node (lf 84628054252196339615170568) (lf 1187973) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163571348) (lf 13758980293) (lf 69826572574827)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 1414163272302936090) (lf 48933972287513) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 48933703852101) (lf 9150666052578913616040)) (node (node (lf 50029725442067) (lf 15704342533) (lf 50029725442067) (lf 50029725442067)) (lf 855784546461073558) (lf 7449862223) (lf 17114718415)) (node (node (lf 12953329823) (lf 16912449553) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 136903762026697) (lf 17114718399))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575585) (lf 57731139018789)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 8560262138234951729288) (lf 62129722712165)) (node (node (lf 837756402579759250) (lf 12080701492) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 12396716465226540220432) (lf 16175194345)) (node (node (lf 801734203301724323) (lf 138548666662936) (lf 801734203301724323) (lf 801734203301724323)) (lf 95507501207548606221221916) (lf 138003542139083) (lf 16980582641))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 136354743648356) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 15637995687)) (node (node (lf 10256632915856606773254) (lf 3187075) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550824099) (lf 129207314800843) (lf 139104127639781)) (node (node (lf 14832345243) (lf 16107233392) (lf 14832345243) (lf 14832345243)) (lf 106115288703129) (lf 120960776315076) (lf 136904835801273)) (node (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 12839352759550854397980) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 138550679928886) (lf 12282290339) (lf 12282290339)) (lf 106115691372703) (lf 1576329145188204574)) (node (node (lf 663569) (lf 3293515) (lf 663569) (lf 663569)) (lf 1433647) (lf 8412670172896167501956) (lf 15638241481)) (node (node (lf 101715631349911) (lf 12080685108) (lf 101715631349911) (lf 101715631349911)) (lf 1499191) (lf 15906513101) (lf 69826572574767)) (node (node (lf 14966579355) (lf 13422960712) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 14564368585) (lf 16980599005))) (node (node (node (lf 1613957) (lf 3457315) (lf 1613957) (lf 1613957)) (node (lf 128105521225897) (lf 128655746220096) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 14967087313)) (node (node (lf 801725406134829203) (lf 3514795) (lf 801725406134829203) (lf 801725406134829203)) (lf 62125695688749) (lf 99135754527523827993837576) (lf 1630362445917274154)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 16040730831) (lf 62129856946281)) (node (node (lf 7084274890716363292816) (lf 92369177608216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311931) (lf 16711884953) (lf 140203773386943))) (node (node (node (lf 368657) (lf 3457325) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (lf 12953526433) (lf 13134568226422339960868)) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 58829979623499) (lf 68726792478821)) (node (node (lf 1286173) (lf 12885426183) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 14027432137) (lf 16175145169)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 999920078253801626) (lf 16980517057))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 136355146301546) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 15570878630)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (lf 1387141674337476644) (lf 1053962173398221003) (lf 139104127639725)) (node (node (lf 12684861589) (lf 16912539772) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 990910679573102740) (lf 16980599003)) (node (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 14832853149) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 14967070879)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 13893181639) (lf 16175145129)) (node (node (lf 7969714099905612644488) (lf 12885991488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 8707854109071898132676) (lf 17114734831)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138001528610971) (lf 2040025) (lf 1139548160517701820))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 139650862661696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568176) (lf 14966988961)) (node (node (lf 46731190509587) (lf 3457381) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 119310502125765) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 14966972615) (lf 62129856716849)) (node (node (lf 2886000675) (lf 105563317338136) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 52233044189211) (lf 2089213))) (node (node (node (lf 1417361) (lf 3424565) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (lf 1450199766641705027) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827363070096) (lf 12175328513094859710530) (lf 68727060930637)) (node (node (lf 4093911069) (lf 14227767303) (lf 4093911069) (lf 4093911069)) (lf 136901614297269) (lf 1531274456747122756) (lf 1040505)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 1126021967331803290) (lf 2040001))) (node (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111478853827) (lf 66528037642341)) (node (node (lf 12282159251) (lf 3539325) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608667668) (lf 6241755211) (lf 139104127590573)) (node (node (lf 2214846491) (lf 10201735192) (lf 2214846491) (lf 2214846491)) (lf 7084382990303170461848) (lf 14966907031) (lf 17114816699)) (node (node (lf 8412526040113757855876) (lf 136351522422836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956091) (lf 139103053766813) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 131953878499386) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 17114587295)) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 13893165251) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 14630469637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 6376005711) (lf 16040943823)) (node (node (lf 10625473221738958618640) (lf 16107044881) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227824150620029082) (lf 16711884953) (lf 17114816751))) (node (node (node (lf 1630343) (lf 3408169) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 1810593)) (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 128107668906181) (lf 1071986469458493610)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 12013838499) (lf 125354526933016) (lf 12013838499) (lf 12013838499)) (lf 68723839311917) (lf 1558296054712582170) (lf 17114800321))) (node (node (node (lf 1679493) (lf 3359031) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 129757741613220)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170899) (lf 129206375243971) (lf 110016382146554406048989228)) (node (node (lf 6241624093) (lf 15301927012) (lf 6241624093) (lf 6241624093)) (lf 101717107875993) (lf 12544200349672429617172) (lf 1693419987324829752)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 68725718605901) (lf 3187075))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 66527500738601)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 4228112411) (lf 12080783412) (lf 4228112411) (lf 4228112411)) (lf 9150449853405299277976) (lf 122060287819926) (lf 9372081034554964132026)) (node (node (lf 96218610196643) (lf 105565330604086) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 16980353229) (lf 3260685))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12282306727) (lf 128655075131446) (lf 12282306727) (lf 12282306727)) (lf 106115691405471) (lf 1826911)) (node (node (lf 139273) (lf 3490121) (lf 139273) (lf 139273)) (lf 15906218149) (lf 8412634141899923931268) (lf 66527500509225)) (node (node (lf 84628054252200188107210760) (lf 10201636888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828761849185206420) (lf 14832738507) (lf 62129856929871)) (node (node (lf 10805829783) (lf 12885426193) (lf 10805829783) (lf 10805829783)) (lf 1414164371814563866) (lf 66526426865689) (lf 208915598639164))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 116561118134336) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548574) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 48933703852041) (lf 1925227)) (node (node (lf 50031738724379) (lf 15704563818) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 14027448523) (lf 17114718383)) (node (node (lf 106113677893785) (lf 16912621692) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 136903762026649) (lf 17114587327))) (node (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664867) (lf 119860995244116) (lf 96218878664867) (lf 96218878664867)) (lf 12953559225) (lf 1603340847951945796)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 981871590655615122) (lf 12214255623) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 14027448521) (lf 16175194321)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 121510733373595) (lf 2072825))) (node (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 16040648871)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 129207314768067) (lf 130307900350669)) (node (node (lf 10805813397) (lf 16643981319) (lf 10805813397) (lf 10805813397)) (lf 136902151184565) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 14832853205) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3424531) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 139650191573046) (lf 12282355879) (lf 12282355879)) (lf 140200686117047) (lf 1827035)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 1630279) (lf 15638241449)) (node (node (lf 119309428007063) (lf 12214255621) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835849238) (lf 14832738501) (lf 13503584176538449985582)) (node (node (lf 12819095703) (lf 14227767313) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 16711885013) (lf 16980598973))) (node (node (node (lf 73735) (lf 3227941) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 1827037)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 99135754527527676485877768) (lf 1630363545428901930)) (node (node (lf 10404368998033204142098) (lf 16644087928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 13893198023) (lf 62129856946257)) (node (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 136903761928345) (lf 1148555359906676926))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 130307766132933)) (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 58829979639883) (lf 59930565189677)) (node (node (lf 4093878299) (lf 12886007872) (lf 4093878299) (lf 4093878299)) (lf 106115288719541) (lf 16174948553) (lf 8892402629997261095088)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 1126021967399051418) (lf 2072769))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 130857454583974)) (node (node (lf 12282175639) (lf 3441021) (lf 12282175639) (lf 12282175639)) (lf 1387141674337476628) (lf 1679437) (lf 132507057823949)) (node (node (lf 14832345237) (lf 17046683655) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 14967054535) (lf 16980598971)) (node (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 121510733455565) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 119859250413626) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 1827023)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 13893181639) (lf 16712016073)) (node (node (lf 7969822190145161576596) (lf 13422862408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841239) (lf 1695823) (lf 16175194319)) (node (node (lf 1318945) (lf 15302008932) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 1777817) (lf 2089087))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 116561655005256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568160) (lf 1826977)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 128106595147973) (lf 138004616011947)) (node (node (lf 102814874558611) (lf 1105937) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 16040714439) (lf 13577312605488510992464)) (node (node (lf 1306066984232058915) (lf 109961363914776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860061) (lf 52232909840411) (lf 17114833089))) (node (node (node (lf 1679505) (lf 3473717) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 129757943210180)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 6241394717) (lf 14228185172) (lf 6241394717) (lf 6241394717)) (lf 106115288719529) (lf 1531274456747122708) (lf 991287)) (node (node (lf 88255274378863047984037892) (lf 125355600674856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 1810525) (lf 1974465))) (node (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 139654083887216) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 62129454227529)) (node (node (lf 12282224791) (lf 3359103) (lf 12282224791) (lf 12282224791)) (lf 103915996995749) (lf 5436448837) (lf 9298240007368016167116)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433594024) (lf 14899937478) (lf 16846250203)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 14832804045) (lf 3178765)))) (node (node (node (node (lf 73733) (lf 3473689) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 136351925076026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 14967070927)) (node (node (lf 1234000593027235859) (lf 3539285) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12819226795) (lf 1630403) (lf 136904835899561)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 7449747535) (lf 16040943791)) (node (node (lf 10625612834976808796176) (lf 16107315312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9224227824150619963546) (lf 14564368585) (lf 17114816735))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421881) (lf 1777873)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 8560262142083443769540) (lf 1126029664986939562)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 62127843434569) (lf 13577312605488242360368)) (node (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 1558297154224209946) (lf 2089201))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 139652607492186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550856883) (lf 129207314784459) (lf 132507057873125)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 121510599237829) (lf 16712016089)) (node (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 68725718605853) (lf 3195139))) (node (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 117111747322053) (lf 57731139051561)) (node (node (lf 48930482233365) (lf 1105925) (lf 48930482233365) (lf 48930482233365)) (lf 101716973625493) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 6375596059) (lf 12214255633) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 14899789974) (lf 2072701)) (node (node (lf 100616656707747) (lf 109963377180726) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 16980353181) (lf 3293453))))) (node (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 131953610063926) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 69825364451407)) (node (node (lf 270353) (lf 3539273) (lf 270353) (lf 270353)) (lf 15906349229) (lf 8412670170696942895236) (lf 16175145189)) (node (node (lf 84628054252200188107194376) (lf 11275378728) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846776247694688404) (lf 15906480331) (lf 62129856929839)) (node (node (lf 10671579287) (lf 12886089792) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 66526426767385) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 119859653066816) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 17114587343)) (node (node (lf 12013723795) (lf 3277151) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 99135754527527676485877828) (lf 1630363545496281162)) (node (node (lf 50031738740763) (lf 16107044869) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 12953329821) (lf 17046683665) (lf 12953329821) (lf 12953329821)) (lf 35738222026797) (lf 16711885001) (lf 140204578824415))) (node (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 12953559217) (lf 1603340847951945764)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 8560262142083443753096) (lf 62129722712141)) (node (node (lf 981886983952629915) (lf 12214919222) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023593) (lf 132505178595529) (lf 16175194289)) (node (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 138003676356763) (lf 16980582593))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 15973810374)) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (lf 6863008549520194945170) (lf 981897982156300482) (lf 130307900350637)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 118761551593620) (lf 17114833147)) (node (node (lf 125905692598437) (lf 109963242962996) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 14832853197) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3522835) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 105565599039546) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 14967070927)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 1468216364241534982) (lf 16712081641)) (node (node (lf 119309428007061) (lf 12214902838) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957911) (lf 15906480325) (lf 16175194347)) (node (node (lf 14966579351) (lf 14228267092) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 14564368537) (lf 16980484317))) (node (node (node (lf 188423) (lf 3309861) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 1827033)) (node (node (lf 29138736029715) (lf 3391845) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 99135754527527676485861384) (lf 138004750246123)) (node (node (lf 87421711769747) (lf 16912523388) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 14966972619) (lf 62129856946225)) (node (node (lf 2617548835) (lf 100065759117336) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 1794139) (lf 17114833145))) (node (node (node (lf 9887797121271134814212) (lf 3375413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 130307766132901)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 6241361947) (lf 13422362631) (lf 6241361947) (lf 6241361947)) (lf 101717107974313) (lf 8855378520966094717072) (lf 2056371)) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 9224371956933029609626) (lf 2040049))) (node (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 139653681234026) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 15973531814)) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (lf 1387139475112755220) (lf 5436448843) (lf 132507057823917)) (node (node (lf 14832607389) (lf 17046757502) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 14967054487) (lf 17114816747)) (node (node (lf 8412490009117514285188) (lf 128654940913716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 139103053766869) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 125356808634426) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866551) (lf 2089183)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 1646791) (lf 16712016041)) (node (node (lf 7969822186296669536392) (lf 14227767301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 5436465227) (lf 16175194287)) (node (node (lf 35736342749209) (lf 15704342545) (lf 35736342749209) (lf 35736342749209)) (lf 7010609527555859234970) (lf 16711885001) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 119860189937736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779502624) (lf 1810649)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 128107668906183) (lf 1126030764565946570)) (node (node (lf 120407060603027) (lf 1187975) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 1558297154291458122) (lf 17114800369))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 131956025983066) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 129757943210148)) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 120410416455883) (lf 68726792429645)) (node (node (lf 4093878293) (lf 14630838362) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 1531272257522401300) (lf 1040439)) (node (node (lf 88255274414894044026257412) (lf 128654135607336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138589) (lf 68725718605909) (lf 1144052860462170304))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 62129454227497)) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517816152213) (lf 6241787981) (lf 9298240007368016167084)) (node (node (lf 6375612447) (lf 11275477032) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594008) (lf 14899937430) (lf 16846250171)) (node (node (lf 10846892702916925472774) (lf 139650057355316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956079) (lf 16980353237) (lf 3195149)))) (node (node (node (node (lf 172037) (lf 3490073) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 138550948364346) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 17114587355)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 1695943) (lf 136905372803241)) (node (node (lf 50029859676187) (lf 15301640197) (lf 50029859676187) (lf 50029859676187)) (lf 828762948696850582) (lf 6375989323) (lf 140203773485263)) (node (node (lf 106113677910173) (lf 16643981329) (lf 106113677910173) (lf 106113677910173)) (lf 9224218816401005428890) (lf 16711885013) (lf 17114816703))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 12953575613) (lf 999920078052524192)) (node (node (lf 83418980732527781374738436) (lf 3457387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783081) (lf 7969930299079227113608) (lf 1126030764498567338)) (node (node (lf 120409073901723) (lf 11275395112) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 12013854883) (lf 131951596797976) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 122610379350219) (lf 17114734785))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 16040927431)) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 119311307415701) (lf 16712016057)) (node (node (lf 99517413499043) (lf 139649252048936) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 68725718556749) (lf 3219847))) (node (node (node (lf 1695903) (lf 3408201) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 125908377215173) (lf 66528037642313)) (node (node (lf 48930482233353) (lf 1106053) (lf 48930482233353) (lf 48930482233353)) (lf 103915996881045) (lf 7315628109) (lf 9298240007367613317292)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 1414164371881812010) (lf 1777753) (lf 68726792364093)) (node (node (lf 11342766243) (lf 116560447045686) (lf 11342766243) (lf 11342766243)) (lf 96111964126363120197550110) (lf 139103053717709) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2477650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c243ad48d98c6e014402a8c0911b2180a609c7770ea12b6e344866891b318b44d2807300ea17542bb88d913521d4c3ab89a112fe1f3c3e98bed0d122f144c389730eca25dc1a2835306260c3c4bd86690ea22e1439386af11da1ddc32b88db130607144298acc91b318b42bb8575134a17543dc87bd0f822ff44d0899d130e260c3aa8be515b62c5c4bf88ed01da125c46d897313162364608c5870eb5303e474878095b719c433f8adb13153036049808d0ce2125c2624adb8126023456d48cd919e2332605c2d70ea1302660487c513412a96552825898131ecc3ed4c0785b61d42576c1e90d1a196244dc89b15da0bb2602c68d0ca92016402806e98071a1c32a4c018d8a1e0243ac015028221d25fec7b917f92ffe361864697fb1dcc3a889a105ba2e625fdc7730ea12fe6368864490d321a44744bf78d82195a5fac3b10f0923d647a88f7118d2fce16b839a97e32f6c4c54bef81a2046a5f6c08f011a03b41af811897d70b7c3a84be9815a2f825f3c0cb060d2f96047808d064a0ccc1a4897f12e603b42c7811897c703b45ad4be188ba159a5efc1d10c8d2f763ab89a897b7024c0468bd9892e1a542cb84c497af165c3b24bd581760bba42ec8db10b92f4e0e882eb15ca2b2a5e8c0ed06ae04625e7c08f011a0c941a1897301da04625e6c051120603b407980d6821b043c08680aa97970adc10e4bc9856e1cda5e3c46d0aa52f16048808d17870d745bb4bc1841619ba5dfc20b0cd52ef63a989a090eb13a42e947ef8fde21d2544ca8911612eee1a982d506012ee64d48bb78eae25fa5dac091011a08141164213842610ca5d9c46b0c892ec63658782975f0144481830106120b6c06b4bad8d8619cc3224bab8b12263a5d4c199016e04023eec8e50fb9200e401806e974f02dc1764ba5874a10d25d1c33d074a0baa5d0c6990ccd2e7e10283228feb1fd40274b9d93521c0c4ce4b9b8f0a1fa647687e910a60bb25ccc75512fd2e5e1028b70972b02ec2aa4b938cf22e462368644971f1d4c1a489a90f82261a5c6c7bd13392e2e3c183b91713261c5c3c7c10fb71d4c4d447d98fb61f625c2c3b90f092e0e05d82ec96271dd45894b81847608fc2dc85b7024a04a426784cb15392dfe572864696fb0fcc3cc4b7b8176074419f82ee9113238c44443e588ae140c24443e387ca01741f14b79814e03da5bbc2050469142e28585090ca92dd6104866a96e71c5c104866896e30d5418d4b6f94c619d424b8a3e96a7127c5a94b6d8a1a120a5b5c49d16d6199c2be87170e2a03d40414b6b802e1274333866b0e2e083a5b4c50d09112d865b08b69139e19dc51c4b698d0619d44ea4b6196c229825b3c671005200ac48a867d0cb224825b2c33f007a041a5b1c58d14a12d8651e867d13b12d7e1ec830296bb12543334b5b8b1e15e25acc2c5046d2d5e3a086669107233c4414b558c2a124c2bd4b538e2a199a5a8c20b063d2d3e246866e969b07d43344b4b8b361d9244ac6950ec921a6475883a90170adc10f43ff80de0ffc40388c310d11f9e3f388950aad1f9603787e510152d261d88380968f1dd43a84b4586a61d925a1c4970af12d06376806290871fbc421483d91b620f259fc6630af12cf659a8784967722cc5654b3988fe195259bc40d16012cd6544885296672a2444b483f880220fa598c2050cd12c7616e841716392cbe3898b2d892e199a579c20515e52cae1508082965321bc428c8eb10a12c9e3068576915f23ac4574b2591be207e455881e9647125c2bd4b218fd22362411c8e310452c7e3508ae6963b1dcc1cd483f85ba0c723f5c83f08661fac4394b1b8902018a58cc2d506a60c7258bc3ab0f092c563f5883e9627187427185d2962311dc2b146f38de6018a587c1b904b52c361aa8320961712742be4b0991ae2c1e47588e8960b16343b24b038d121d92580c2d5069a0c7257fc5890c2e15da56bcad704352b7e56f883e95fb18842be4afb8b1215da57cc4e50ba52bde2f285cc90b31fbc42c4af591d621441774af385aa0d3c18f47ed8fda226a459c5571166233c44c4af185de2bbe44d8aed9156215a575c87f15d323ac44a4ae786d21d92572caab10a92b8e47b88f495c3187c2be4adf919e237242fc2e105be006241ac8d510691fc63f8885e95bb1c4c3364ad1892e2b4256bcad7107d2b6e23f84c695b32104442c7ed11092b5e3f58ad591ba1d6a569c4970cd52b462c58578956b2ad44284acf85aa0d4c18f4acd87620baa565c46d0c912b262c68576958f0a341204ac58cb2195c28786ef00c52b0e32c86570a1e120a55cc53515712b06392853501052afe12b86be957b1b0c3544abb8d961a9a45cc8f711712ae61528082956f0e342e64ab591d6235a559c1c50cb52ac620d8aaf8c521eb2556c1410b992aae3f588b295531f9c44a8554953700140e98a9a954f0f4c3754aa585c60b9400c4aa38d721afc143850700c52a860e281c29007200c3fbc04f0fbf1f7c3fb47d98fb2001254fc4e50d792a760028a9b809e1f6447187f490b723dc42d46eb8dd61ba40314a9989c6188c2e44a9785ae0f141cd4a958da22a4e1dc87829523125c2ba4a8f89be116a546c80300dd2a2e08e80ad01552a263f488ec950f115c35b4a8581da15e2541c2050cd52a0619e89fa94ff27ec53ec34713910cb6196833313c9) (ReplayFast.packedGroup 6 0x21e6483888a90ef244443c486b923a21da041c90301052196481886a90c32404432401b80362182048c293012100d60128034808700940214045804a011200ec085005a0072041c8ff010500460088082801f003c041400d801a020a00cc963003123964aa801891c7253400c48db928e006246ac96b0031233e4b38018918725bc00c48ab92be0062454c9510031228e4a18018914324ec00c489f92b60062445c93f003121e64a4801890ef255c00c486b926e0062432c935003101e603c801880ef01dc00c403b8076006201cc0390031218647e801880f701ec00c4037806e0062027c86b009d01be454806e800b22a4002484b9152222a3fdc8c30ff51f8e46187e28fc323543f0482d91aa20b2408c8d51021211e4728846908b238c422483191c620c240ac8e31029027646d809c905723ac450482191d62182407c8f7113d1ffe43b87fe901b21dc432480990ee2082403c8ab1145114e467845284e7233c13941b5919e06d2229c87908a509ce4258272836b20ac0da409d901a02723ffc80f013901be404806e8ff7201c037404f8ffe013a3fcc7f9009d1f8e3fd804e800b1f8c00247e18fc2001255fc777157d2d063bb8b4097a719f45e94b6b80222daa5c4c01117112ea619d8ba8983b00ec6144ac185be30ba54cc35718390aee01d8ac083af022415d419d810e06720cdc087033502fe00f80be8183007c06041d58042075a071c02103a900be01780e283ef00c40fb41f9806207e2247c033091d11c601184708a83022c2a0403f8eea2a6200ec01d007d150e0458542956f1d3c55b4bed8ede1d425ebc69b17ad02460488c60978b166c5f64b6d80562db25bcc69717892da60158b68890f00dc5bc40478056121a01ac035008d2ac63b98ab08a9f024c2a740d5804e035206cc02701b1035e01380d681b7009c06d42cd81220b32165c09105950b4604882d085a7024416941ab811e06aa021c0350085011601a8044958f09845634ab980762ae207bc03701ed083e01c820e890700ac24140dd804e0372167c091059d07ce01481f2953f1dd454f448980561222242c02b0909122e015848a83e300a40f841ef805207ba0f6c02903d9305e0138c469773140c5dc4c0f982e303a1f2c02b07c9318e34e876498c309d41674c5f80c20fa262ec4e30b91316e27186bc98b3127c3374c5789c61ada62ac4e30e361ada45fc8cf117d314e24b8591097931460fa848d0cd5313e175885391b6214a45dc8eb117531363ab89fe8dbf1b7c3708062900320040374c4b84f6096a3fec04f11521ff2426c6c50f051f763ee800485730ae43efc04f0fbe213243dc8d510f5312605682ec988f02840af80da988b1c643d64c4384ae0e62620c61f0f5930fe22e853b097d30f616e8c329877138422d4c398e6e1e0c61bcb0711912d061d0839902c22a8a37bc6ef16811bd637a80610ded30d63ba86b89867081418d4c318cee2f22617c20b064530b602f805d0df110960c681911591108e212807d084530ae15b83f3086530a620a8ab8984f18042ff80628bfb17ec2fe8062984b017c03083e0984706442134c21860a0c040b580d6983b102c074831c982f1dc43bc8a20981f29743b98a1495872b0c5fec02b0cb12bae57584aa965700e45954be5804e00ac2b34bdd8b1a15925e6c18d0af9200647188009773115c2744bb58d961e025ccc2b70e7d2a9617e865891631b4423688978f022ccc2a9485f91b6225a3d7c73517ca23223c7c2dd0ea1180e46d88b087130e243168071126e180c4d08bcd0ed61ebc2cd878f0afa1d445bc83170eba19aa3c7cbcd07121dac316875110be25fc3c785d3176a2ff45ee478f8c5a0e245e6876b0ea2217c4bf807300a6240c49b807500aa11642748b990f1e2a925ccc07508b20154274871917b91ebe30189a1179a1ebc316838917722f343b5857510be1d4240dc8db1035217e5cc885f08b2174a5e6c60313422f344bf87b917b92f3630189a1071218b42ea85e50b26263c2bb8bed0fa62f344b98987134a014c02887e912f60d4c16a830307ce2f3e3bc87508fd30ee405d833b0fd22e12440c8db1101180e30187da971b162c5484aa58ea21adc35c84e503822a92301c60317192ed603880510152050a42fc903126e217a5ccc07100a20b7417081428c0718dc3014b89802a127407b857c91d30b543a84603973218b41c4857701da25cc0798575171226943018903126e175424b849d131600642c382df176a1d6c46b88eb11d230045a38998976b0c945e7834b12f625dc0ed8bb497cb23ac6074b898bd20e22301c67f181a262a1c4c05100aa0e246048602871317dc1c448d9919a21ca1c4c8d9132a18dc31685d5134a305c610899d0da21e0447688db11622e244d087b90fa630744d48ac9071215d25c4cc1717ca2e22610c7d50f9e261c5f289a0982f23644ca8c17183a26843398c1f933a1d4c3de89a8983b26543e7899d0cea2fc260dc5871829305e3168637134a23644ca85d5182e26843e787b90fa62b244ce89a90aea1b443c088ed11b622c41c44c1983fe19a21c4c05300a2240c49b87570c8e19144bf81c508ba127407680f30ace006406a82df04161d441a9830106360e241f34c178c5a18dc4d285d50ea61d542ba8577135225fc24b87c117fa03b44c58987130625cc2c38b17182b)) (q (ReplayFast.packedGroup 6 0x1c3e987cf122600643688a9311da1a5c6d6cd7f10f136ae3448900822f009c0128116920324041928dae920300ac01289011b53165c24b84c292032ff44908d9312322454236890110aa215c55587ed1b5236ac4838dad1b5f164c3b24dad9b2624643a7800b0012001c1b8835d113e160c2ad85d50bae21ac30685cd0b2635b42bb4dab97fa24846c98919122a11b40e88b670c9136a648a8bfd1242364c48c800b0012001c05d89050b361d941b78371122621e41dc8bd292032ff44908d931232002c00480071b5202ec482859b0eca0dbc1b8891310f20ee44804da98016002400382ed07721f4c46d4da78eba18fa4a6c94d05d93696476878299db33b41774da3856e23fa6d0c8d505aa242a6cfc7bb11b5367636880189b371a843b24d998d821b4432d89209b2f14bc2e84d95831210826c9c58d17c936462c485649b1f074c3234d8d8dce1b940314d8b86d6034418146fd80be017437e43df87ba0f7c0314d899136155a6c3c39b04f20e826c2c56714a1312e5f9839f053a312a6c1c1e90cad360615b86810e7935fe0e88d3e9afb19dc38186451af730c46bcc8af119135de1de8199087523d65be88f5186135d63b9841707312a6e0e58a9a9ae70efc36c87829ae30d4c18d4cd78762175c66b4d6f8c4e1c8c3d64d6d830e03da6b5c20506ba08ca6b4c0af05d9359e2308a9c963715942b3816f1635144e32786510a2531ae3a78c6a9acb003c00880369ac71c3c3344d618902300a6afc09f01a92ad655a82ec9abb06c413182429ab719cc4ea4d59868626aa5fbc1c517ed355e3e98a269aab1b4439f4d538fa626126a8c6d10e69329e0d48ca69a9f239c40785b6901b203447944a995b212a2653c357194d0abe15784329a9b0cec5c14d4b896a352622a84849a8f17942b24d458cee07445ff4aef95de155a6a1c6190c2a32fa6a0c08b01121cf2379c6f10de5067666681d1132505d60ba819c9a7f180c3234d3d804e00ac48c85f70ad534ee2fb856497a306a42ca8bd09a73150402788909a6f0d0419c8a2e9a6b0e946494a918b222a42699c3b31a631b543c14d2f8d12195a696c5631a57115c694c50309092ce63458b389a4f162c2b14d258b1e159267ec5ef0ac923de3b48cfc8b5b16b447b4bf5966a2fd2691c33f17050ace15986d50e6d348633887649a2b2b245ee809f1a29347e34a8b2c912b16b444a4d1d85c20b7c46d4d1b8b2e2a4268cc33f174e0eb43fb4d1787e6322e1d28c8a9a2b16345ee85631a06035422a85cd0b96017c3ba852d09d1342668485c89a271b7432a4d118cb6239435e4d0f8a7e1b1c39a4d0d807a12aa685c18b015534260c585d09a0f08343374d0581be040a681c15f01420352680c82110dd33fe3458b2c99fb1b8c3c94cfb838e0bba67cc6e30cb52e9e1d78ba699ef08e461a426587661e0c132837e914b25ec0068011001e22822f1c5e30fc6229267ac00f10f133ce00788c299e32a243c14cef815a2f7208bc0ed022d33b642b881f020533ae23f856299d311ec2b14ccb9002332c5464ce793de1c0c4f84ce58172041a671c6911659332e3fa8ccb0fb9026e04d802e99c3117432c4cdf9912337624e8ac299b706f412c4cd994660fb45064cd79136155266ac2df05c222aa669c0ed16853346667820b0afa187465f4b438b322d0a667c20b093e32fa666c0850112087a665c4630aa52f164bf8bc512e53326236864a998f29843818a5e998b28ac3818a2c99872ca41764cc186ae270a65fc011001a00e265ec6dd196d32ee373865a997300f42574cb78d0e195a65ac1d10c9532ce2978bb899630a0c0f64caf8e1e199a656c6890cb132ae33e8aca99531a245144ca781da0452652c8af10a219245f482ee994702b42b34ca18b1e327e0768576993b02b464dc3a505d932660e28ba2992f117464ac6590caa0a140f64c93856e10ca648c0ed06390eb61d68c8f839a0baa0fcc21f043a06bc0fc4c8d88ba071432c4c8b856e0ce42194c898d12199a643c47b08b532160948a9c93232644008800d001e21aa641c80f11722e043544c8183ea087263fc3a5120531f63138629002131ee1f683ab086531e612b8b4098ef034c1eb830298eb062c0a24c7394ce19ec4ef4c71853e0a8c0e14c6f841219ba636c0810a5e31ae35f88eb04b131a6299852f08b5319e01d80370af10ff61f983fd13f531866308a6f0d96299a632c18b028531863228a66988f1d5c4fc4c2f8c8a222a4afc95f14d21b2c5304bfd80522ff2614c029004e0c124b7c47d097d25ae23984be92cf19dc3408a6292c70b643a8408d86060c2416c81ee806b023401a495f8d8a1b4452f42e7800e0024173495b940624dc4f041c1802e070427386be92af159c0b6856292ab03cc18e495188ae11dc49f44b78cd219bc25b86a2929b2cd43c1494985ce00dc01c8320928f017c0a14943807600e4337493f8d6e23ac37f48e58372239249dc9ad06be278249bc1d1159924d6501835f137524be1828303050607ba48ec5a31129240e19c890183a20baa47fc3ed065e10ca47ec5a311ef1a6c3b248eb8d6e09ec35f48e584ee07b243ac77910e90066494801891c7246447248db9226238a46ac90f11b5233e49788d4918724b446748ab9266230a454c9251155228e48a88a89143242c451489f920a2282445c921113d) (ReplayFast.packedGroup 6 0x248407c81170efe21ac4678901164234f45b3490191da001c0058009120e238c3bf802712023642435c42d05d224544358af511da2a4a57ac91505d210b4435805b1242045c0058009000e2c8457a8b6791861d6c33c8db495eb016c490800b0012001c6fd88791afe2d9c2d18be4926f19cc3ad486b80b62484487800b0012001c36886cb125222a4387886b11371a4c598486b9b260dea3bfc0070016002402d8921121e245408b88db06b20d5446188790cf607443ad88d710a20bac0058009000e245448788db06b2230c44d8117001600240038915121e0d64461805b12420d5443c867b0eb6235c4158851115e074449b88770802191c003800b0012016c490893710ee0e8c17386c10efe1b443658db9125222a41cd83990e1e047412a86b7099216ec435813f1b89241e02d8921122a045c487800b0012001c48388db06b20d5446188790cf62bc63ad88d710a22dea483c0bb00b6248408b890703a22bc405d8af50aad2d3623688b319552bd6483842d122a0ba407c821106f61d8405d805b1242045c48381d1085a245417480f904220dec0058007001211b4451869515ea232441d802b004a131c29d8b4d0a9a24a25a6c05b1242074408b82b70cee1cf410b8add8e022d32499c695005600946d44907920e24cc6d688d69267002c0048007121e24541ae88c3040a045c02d89210eb619c433986790ea624a4451849715ba24ca6d6c9070176016c490802b004a002c00480070fce11b445186991b59381631085769203002c00480070baa17dc4804dff8c6e17326f2c3a3060d36e602d89210016002400389370d9621dc3bb88a89b6f03d41914db59146162c5f24915801600240038db51186379448a4db58fa62452614cc291215246623086489137226c467491585ce009c0148db5122a24646dc4db59b6a00ac0128dad892e164426149199b6a002c00480071b5a230c7008919022e016c490890f004a00a433c875b11ae22bc6db8907040a08ca492c6cb124936d601482e7004e36d46dcc305121536d608b800b0012001c6d688c30ce21d6c46b88af1c0224646da89291b721a4c4834db98ce2002c00480071b6e1a444514db780b636dc4904db5822e002c00480071b5a230c338875b11ba2c5446b885100b62484489890f05ce36d443c81d1056e31fc10b887703ea0c6c20b8de29b6b1ca448782e700b200940148dfe9b5b002c00480071b720024003800b18522284489805b12421f3c6d880191b6a36b433b88789b5b016c490800b0012001c3688a9511da37ec6d64e038ed61d42700c02b004e24b62c4856692032e144674117864a002c0048007120224b461488a1022e227c19f8e00822f24044968325121e166c08b4e019bf6241a614c2e7185137ee4878025005235ae34b8d6a92030c944878059004a00a46fd8901120e08141168233052e1a4c70082ce9bf7243c19282e7001600240038c33063a21e41a580ed1209020e6fd80829c03243c1738753126610346194dff840a30cc6fa822c9bfb172429b86b69bf71c7c31187ac9bf319942be4df7863215f26fac297059d37ce0768595164d32b620b87ac80b7016c496802b005232b26f8c2b7077230e26f7c75f063537b615b8deb886637a63c18de7960e21ba02dc2e70ea2016c3b38de280b700ac014865b0cb21a1c173805900b61bec3a98bed126537963e08de38ea624ca488c35703521132109c2e911c21fbc46b88511226002c004800710f21d6448781f512220fac1094911921e0b9c18d832301da0dea109c41712220e941098ba292030b9c19283411201146628c85429bc31b445c94ddf88be2a726eec3cf060d376e2eb87849bb3175c2aa4c8f876e323a6ebc267086537563498668902f1fdc40b4dd390de2c1c5c24dd1854a10a26e7c25508320e826e6c7690ea137261dc84329b8f1db43c94ba5864e0fb45d24dbb8d2e1d92487c90f001600240038dbb1b8d370e0d78a9c995707446554d318e062af21dfc3bf1a6134f60058009000e238c2cf8d3c887b0c1421e83069b7b1144268408384aa020a433c7710b990f0e3f188670785368631285c89b3302ec66b4447888e08b2480cc291215101e1e2839885cf0b9c3d98dbd1265054e21c815308650b9e0058009000e240446188cf05ce21dc16e8755121d0b9e0058009000e2404461840705ce36644768b210eb61d4c2bf8da10eaa24cc48288d50c2e327a6cccd990f060ec448582d51b92243a173c0090016001c6e482e711a9226e3a9889a9b43002c00480071202230c01580270afe16146e142e78012001c00582d5114224044618341120e0d0c4828da111b60c943a9893305ce081407683209b7f08042048320880f002c00480071b7e006448088c30ce219cc2034dcb8c6a044a6e4c00b0012001c4808dc78eaa230a6ccc00b0012001c6df8019005600a46cc4da180160024003890111860cf41998da09b8b138c0414dc38ace238a6e0c2550d7136fe0058009000e240446187530f7a24ca5fec70f19c5101e5fe892085cf101c20682e69b7b002c004800712021d4c46149019202242c16a8dbb921e1ee43ab89329203002c0048007120236e63e288ce9b6f07445654db580b200940148db3846608dc14a82ce91371ed4499455b9136156a6d5c2b7042d24064808dab124236c6338800b0012))) (q (q (ReplayFast.packedGroup 6 0x1543a84075930e1f045f840558eee0e24028898f181201d402a81c105ca158c432895188f625425f8c9a90fa62ef25c5c5df08d2154a028cb8b13522ef45c589a900a203e43ab8bc4975f0d7c3b24b8b971601425c7c6d5056a1cda5c5c595170f024c04783891667185c31f4991868a2de44bb497381760bca039c1410ef21732038c68300a700f41a2880a80a325cc60489a50126023c039807100ea0e2402889a10b2618fc3dc87d30c1a26a44c389910bae014c4ca8b330b062fc2599cb3312f61a243b28353176d2cce2eb80bb170a2ad65998dd880a730244d287cf133a2f6c4c58583116101464b98051132a2e3c02985850712024c047863f0b22262c33c875b11ae22bc3ed8c09134a1ef46f0899c80a30e24049808f00a21644029863e80a3262c4b9855100a22ebc038807300ea014c5c389910b0a30244d2807300e201d43aa875312fe26a43de87c10ee226744c388e90cfe22943ad80bb07722ad25c3c585181226942eb87550ea625fc4d487bd0f8226744c3867f0eb6235c5838c01162e26644c1876f0e3232b2029c6170fb501465c389730b0a15445c58c0d1812269402980510eaa1d4c4bf89a90c2e1ef43e0899d07ce1b143b98417188a2662606c3a31812269402980510f061d4c47689a916421ef43e0875b133a0fa433886811c152e1e4b985850aa22e1c1d18b8b0d8230244d2805300aa1e0c3aa875311da25fc4d48b210f7a1d6c4ce86fb0ce21a0438c8e08971725cc192834306960d2419b897b12ee261c4bf81e9087e0b544aa890e970f307c2a88baf0d8225cc2c2838918122694049808f00e601c403a8b871316164431f8c0d0c1a1d6c4c88dc511ad2e1e4b986c100a6015460487290df615445d78585134a01cc03880750cfe1d6c46b8b07170e2e2c4524b8792e6161433f8551175e1d6c46b8b070e521d6460489a5170e261c3eb876f0ea20b5c4c18e1387561e0a5d7c973064a0d0c1a5897b12ee07a45d74e11877610ca28dc51b0a461cd2707c4e50b9138363468a82844b19bc33382250d45382e6c189769c132cc44bb4e07860a027c487426b84d610ca700c197086937ee0a0839e9bcb1b2c3234de38da236b432248978d8a225a6e2cb071b83175c3c04db9819615a26dac675172136c60a085d09b5b2aac6d4c8ef0f01365e1dc894c9b270b746094b0f81a2159254bc6e508f21adc29a845a852710041a6805d1b1a057c0b28a97072e11343bb8293161e0c026c6c34d060535d616b82d513f635961d589f887b70f6c3754b7f8cfa07445bf8c7e9a870f3c16b83989a7b1b0c3534d29950e34a2680c7ef086533460b68b6d002a035a47fc3ed11fe333e680837e99570c14180816b195532fe16b830107970f2c1e6806299730b6418283010cae19640b5850f19570a1c03148c58fca231263cc69715cd31d63c087850da60ed43fa4c6786d20dac0214c29854a10ac03f872697231b0c5c84c278b1a158a610c51102de018a5fac5c90b961de40c1815d02852f963498bb3840619a25b3c6d7176523564bf800f001a004446a4b4d971a2b440c780f6968317946c84b1d85b60b6449082d505ae31ac283845708b2199c337820f15da1a4c37f4b1b8046008432548c18cd2199c248820b00751b6e02788c10db52b166cb85cc913f25cc0078011001a227a1efc4bb16d9001e00383de954f001c6a14aa3800e3592379c0070de52a760038d8c9537001c58d4949800e333a4a1c007197d24ce0038cd09253001c63c4079800e01e203bc00700ed00de0038036924b001c4a4407b800e01ea01cc007007100ee003803a9243001c4a14915800e309a37bc0070ded17f600385fc9227001c5a046df800e1b7a487c0071841242e0038ac480c7001c0314905800e2a8a375c0070dd524060038aa690f3143c24247b185ce18bc3bfc007006e00ec2be463388ba191225fc50309cd0b9e0038c66842705840a141178f5615f2041c27704b1016e38c866e8057230c3a988aa805311bc2338a9a804f073c0e48a9c804b0d542008c3c801702ec5a6400981ea0c72003c90f0016002400380290afe0094485802706a60d44461889f0b0a2f94471402798520096014857f121e00ac013802500160024003808300b6230c2c08585114624140768113092e15ec31984be80b700a42bf811700b624840058009000e1d943e28db1119d045e0418029121e002c004800706be227c2c189331145020e003800b00123804471405797ea2b32014c90f001600240038915005224141af88c300ae378a02cc7770e3a370202bc0070016002402d8921121e2454014890506a222841ad887903a20d5c489835f1186045c33d875b11ae21445d18877160e0b9c02c8057082e1dcc10989290e261eb43d888cf07d20ee46ba8b1d18ea062c04189250f05020e3b9890f082e020a109c0070016002402d8921121e2454014890506a222841ad887903a20d5c489835f1186045c33d875b11ba2c5415b8213042d00a648a890f0efe242c0058009000e0d4c4618de30f661dfc48582e7004e00a46f2890095eb223c483c03d1972146425549018016002400388cf122a243c3bf890b069a045c1a988c300b624841a788790cf61d6c46b8b07176222a4173805900ae009c014830718260f9a435c6d907761e0a3bfc0070016002448388e300b6) (ReplayFast.packedGroup 6 0x126c63e4ec183d632ac32d4c7d98fa15f2072c35105aa039418f831d1d7a3afe20f8b2b083a2524313857c9d7b3af41a882d519222edc076820d040a082c75c80390186334c0558035031204444998427034b06940a34eb981da127475c4ebd976e0d4416a8c91082a08344a48ebb81da3ae62ca85789d6f105c3b987ac9d6b06fc0dd82309d670a541664eb186ae20fa757c205063d16ee2eb85ba9d5b0f5c1ea80629d5717342e4813909ba018a754c43316532ca41754ea786be0d740214ea58b1a15d2751c6a10b460d743b24337866e26cc19989ae866f0d2419b89fa9d4309e412e4e9f883a0834729874f0635064e0d0841f01d2064a74ec1e30cb53a6e129800e9d330f741834e97873e06240a24e9587920f1c0314e938d162d72748c3d307a2018a138c4cb100509ae138826a9baf09b46eb43db84960e62028c05107b530860288c2098cf01446334cab80a232aa65fc051197d32e60288cb8800f01440034aa780a22a9a551c05115451bce02886f2953b014454e4a9b80a22a6a4a4c051129124ce028893292530144494400f80a2003a006c05100190046028801098fb014463e491580a2245237bc0510ded30760288c1c8bfb01442fe491380a2244a36fc0510dbd2dae0288b6a8577014415d490b80a2242a021c0510085011602880449573014455c406380a2018a482c05112091bae02886ea92030144480415785d60bbc324815709fa1fe22f8c6910e2a125433645ed80a217c42f680629d1f163c2b3416981a205a42b24e8d813e00dc2ba845b0abe122c02f80d69d1701441168ad300893a261ad8c909d0f0a141834cf380a200446794e858a6614dc5e04e838eea1ada740c0511d0218a4313800c991f323c3fb4e8180a218a4313800f18fa230a73fc051122a1bea73ec50f0a2215a273dc05103d2360c32c850f19550f2e02883ca9cf30a1c1428308819b379c709408d819a0d8c0464e778756384c6ed86c10d8a274c4eb8c551c1124de49b875b13aa19fc67f89ce9ceb014437586b899eb01440088cf49c2b014418f866b1c2a19a2739c5311ce3174c57085c91cdf058c7124e6d8aee39ae04f80f6965f19c4342868114822cbc5394e698cd6199c733c2a3041d399602885f50bf2018a731c2e100262b3c1a9809f125d39862f685d09cbf1af435b829f04b121de028800f001a004443b4e5d853a096272dc05108fe33ac32a865912ae144414280629cb314b422c84e68fff005c270825a82431fdc3ee80b302421ffa569c69915a5395e07983229cab07746384e538e4a1eb2712c1871c491d263a4863e9ca305940d54e4f8d0e19a2726c4930ae9392e1d58dda9c930eec15a8432894f14fc23584a69c8f20b40ea4e458c2a18644524e4381e201da720c18d015538fe3ab89f69c7b09d41654e3b8eae2782575c03d15d538e633a8de29c6f07fc1194e358b2615d2719c20d0cd138c628284e89c5f285c0e889ca92b7256c4e44e2d864e0ce44e44e2b831a1082714c5d30b92058c0a14e2794361b4450b4e25814a050a711c6d113da2e145144e2180a200345514e1f84a20e6270ec0eb0aed386e100831a9c330e9450f4e1780a2003c008800d119d38560c68ab89b9f0a8c4a14d8f81ea15da4a1c051128535f63618d7c99bf1a2466f46cd8d9a363a4aac2e112a935863688c38804f00840134029804200a254bc4d5152d337e67f8cde991f0ce464746ed8dda3582636c53718d92f9638b8be49b7f1ddc6e74d438eda350a62ac77518a934ee1aa8dbe82f3162469d409b82f2026a66dc29b19b5020e0dc80829adb02946b64bd386722f4a705c8b113f9236e028800f001a004446d4b5d96ba3826028800d0022003c4904de1840a276a595c0511655250e00789429b8b202444e4da386be16b26b8c32517ad32b61a6840d063531161b58bd6983f004c0f1890e981b0ee4604c32705d52fc6171875097b71c043334bc5807a0d1410f4bbd85ba105c18d4bb785aa03b41a8831e9757004c06a4b9d90be23b43c04b87876225325bcc0bb06560bb256ac3ab1b4526a61b58b4a933b1a744ce49a581a20d9c18249a187621e0a4cec5a513330dc43b2499586e236ea4c8c3ab1c26379c6d1498f837207ba4c5c3cf0f25261e12b86b893070ee46bf8da492ff2ba42a9497b83fa0c6a4bbc01301b5231616a8bec8fbf2aac56a47db835e191a386c8c50e190e2622a866e85231dcc3c741d7802a03520e0c0f30155024e16a8d70811f1db43c740758d962ec432383a3038a0c02028c05113161f6c5ed89a080a301443ed89a080ab1f7c0eb40518f7226a45db8055130601d43dc89a907e6023c1c4809300a2263c2cf863f0c0a1f3c4ce8c09134a0eac1858b79178a25dc4bd803d0d060adc219887110de21b441e882115c6087410f879905221c0c0fc837f1066211c6ae405580aa07024bdc991066225fa02ac051131e1d4c4d08389184e11743e7899d0b3e30244d2805500ea1d5c4bf878f16f21ddc4bb89990d061b146f88d7d12f626541a98b0290cb31245ee405580aa1dcc3bb89a913321c0c432899c80ab01544cc87db13421ee43e78b9c8fb7261c5c387da930f01445d5405580aa1ef44d488658f9e2ef202ac075085a01540e0c9a900a2263c2c48b8680ab1c04028898f18121e543eb859f011e0e24049863f0c1a)) (q (ReplayFast.packedGroup 6 0x54e40583eb0ea6009c07289c51df60f54519834902a622ac2be857501be063418883191cee15fc337866b14ea0a9477b8671096e3884537875b14ce20b629888d708b622bc22e8bac82a71d4c0728027138a0f54519834910160fac4d3893105d206b41058bbf0cde19c43808e8d15e615ec4ef857f0eb6237447088cd162a1fbc76e86410d161a1c5218a75007a0adc6c0821f0e6e054c27c826f10593b763a98edd0e8629d276ec7590e5216443514e8d8ea6009c105866f0e022efc33880e5138a0f54519834910160fac16a80df031a0c4473b8ef714ea29bc25b8a6715421b0c46488d7186230444ef8ad3148512de346868b13be290c2c38edc87ab1d4c0138efb101603944e282d508020d3420584091df23bcc53a8e8d0d023bf425b868b14863bfc455820b03c60c7c33781c306023bdc1ea825c9dff161c16a8efd0afa037c18c8adf0cde02b429883050ca2116a77ecdf71c2912de013875314ce0b54405834d08163bcc53a8e8d0d0203944e2834b04223be477d87590d462e3452885850eb6235c550807b0afa15d418c84b7097614c422d4efb81e615f2550c8bb115e082c18f866f0e023bdc53786c3157a191c11c8aa09d1b009c3a982d510160d342058ef314ea10045108ef908120fac07289df040a2bcc0798ad31c2a19bc338868d0e023bdc2988a6f1d1a01ec0ed8e8b03860b1412e4e8d8ea6299c3618a43085a269c498801708b63a3422e8b5f175a29ec4568aab115e22e43f888ef11922af413287831a1e1cdc11e83b505713be62058b2b05aa0d342048e21063d3bd60078ee49de739dc2be4ecd841622aa73bc3191de219ba405c2d50ea21d4c0728027138a3ba44ef834b05aa3b3473b8ef3093e127424b866514860c8c72b831b0d0a00f46088ef11c4222ac1a688dd14ea31c45198b15038a202a779c701138a3ba44ef834b05d215f42ba80df01e63bc42bf8a750d021d6c46e88cd1de60d341898a330cd60adc6c0873709f23bdc5378ef5042d3bde38e871b1c413bd615b834b0d021d6c46e8b15134e24c436486c314ce1a2c521803d15be2f1410e80b9035e20b2779c9c51dd2277c1a58ef114ea1a043ad88d7115e0b5418d81f51b9e082c03d871b0a6229bc22d845d175a299c23a8c871486381c0e28ad69de31c5438b8e209cef1d4c01380e5138a3ba44ef82d51cee0c8c18d866f0cd2037c1a6848d0ae2125c521803d0b0e19c41a587590eb62b7c46e88df015a220c40f84ad0956041429d845d032a159c528863f08da1e2c3eb868714cd39de4e28ecd1dd2277c16a81f518820c4c106820b01e6252433385750ce215fc73b892f060a33fc0e28ad7148539de2bf80df13be27140568adf1486162c7498e771c0d3b3677489df05aa03d419185770afa07d424684970cc6290c01e86850afe0d2c56b8c11038a237444184ab08ba1964533846d042f1624528402781ca0b5410b841f01ea18a459b8323063a07d4192834f1d9a252c4c289b3139a2b047778ab10f5a283c3b3876f0aee15f45188a2b0afe123424e84970cc6248451180950d0a00f456b8c11038a235c46e8b07110612b4255845d09ea19645148bb108c20ed40134ecd85aa085c20f80f5063a0d3c19283230c5203943de8ef31d9a3bc2416c1d5105a1fe2766c0f50c5215dc2bf857d0ede1dc43b98ef703ea3bbc24b8aff182b3b344d889ab137226fc4db83ab0d0230546ed4ecd9d9a276450d8a57147a292c1d5868518222c246ed4ecd9da2272c4eb893707563b32768c681056e1d6c77a8ed09def18a40fa80f514e6270c4ee8681056e15dc2bf85910eb6290477ac8dd007a2c5410e4ef385aa107c07a83230c521d9c778c7ad1ddf18a407a8df89ddb1c4c28c4eeb89ca397a07fc3490eaa213436282b711da23cc61c883d16421fbc382875b087601bc07f883703f1340668088f29dd30b541a78c329dcf0adc61c4ee5893a127c006803a9dc3082c007872318b1085e770841d042e1e8c3d28e09093e15f2770c2d5042e0c8c770820d1dc7189c4a14ee185aa085c76fc323188308344a4857c8a331dc462044af895614642574edd8cfe0d2460888e10fde237458a803d056e2b7c10f8433015a07141d18308964b010c26242cf846a08cc13e82ce842f03cc07282d51d7a085c334866f0ae2127424f84970ae600dc7108eb71d3e1074729834f069a1d9c59281e30d0e070c1228ed7060e3b6e76d816d1cca035a76dced501ae3b6603184810ac53b5602f81651da93b5e1f3805f02ce05bc76ac54f0c7d085e75e80f301ca0b540fa831306320834102820b154625246b786270cce1d9c3b9876f042e24bc5928b8d1da7243c73bc0d700ba07ba592c7590f7a1a8a56fc34b007a1d6c5928102842f189c2ba857f0cce19c467f86871da216243e08217139a26ac4e889cb13ba27641a48937161239da10bc589121e07142bf821715ae26fa10bc57f0b121f0448781c515ae26cc1a382b70eb62b7c10b4ad7869600f456b4ed1936a28444e78a41147628f41a586c50eb6235c5838e130f82288a767c669041a2d72166c27d05993b36584884c9d971a6433640e581da03922d0c5a11d9339942b24ec783c60c12762c20d083a0c6a75ec7230e4a3882289c305060624bc2898eac81cb039475e835105aa0c7c18e820d0416107c01c8b2b1d87) (ReplayFast.packedGroup 6 0x11ec64380ad0ea215a428285c30a6213aa238c0f50cde3bdc537866b0ce22e5c569868d0812290c5338aa3105a30420d2c75301ea05d401389f7013603644e2834314ea082c5df8671034a0d54569868d1486299c6088aa111ad06963a9866f1dee29bc38080df034a31c4551853704db16242ba41a58ea6277c33889f7068629d44d38931038a0694250868b14ce07cc6a286c304be22b445b88af117221644648d3d05de1cd428b80b709de34e20d2c9df0ce229d43ac8a430d46161c56f8c1103c2194405688d70ad22c1c2ea8915180229ea0bac0270ea627dc04d80d9138a0d0c53a848d093e127424b88ab1486082c2c3867f0eb62374441811116e20c8c4ef80df0ae200f456f8be90955044620584091572382206cc0ed16b60d5c687409b8ea629d452880d90222026c66a849d02ea3aec4e241758ea60b745108a51004e27dc1a1858502ea277c340875b11ae214469183b10f9a29ea0bac585004e1d4c4fb80bb0686335424e820515a62a0c52186710d1a304453388d708da1f9a04dc42d004e1d4c4fb809b01da03d44e2858502ea277c1028355172e2b4c2048e1514862a8c346849f14ce052c33741758d0205d204dc42d0ea631a44ef868102ea27141ab809b063d05d6013875313ee0d044d38931017616143ad88d711be2ba4428881f0aaa155c6918b7b17aa13ec0ad826d0ff21fdc43d8829034a290c56f817516c9069653384a1092e1a2c2388bbf089e22aa088c75312da269c01389f71262025407982e118d2277c1a086810222271402180bb0b0a1d6c46b8ae910a215542ab8d2316f62f5467d84fb02b611741368a670fea1f6422f8a43092e164434584c2822303cc1708c6919ca02ac00a801319a60d5c7588a99006a202c08889330349343e24e8cd516a222aa459c49d0cdd03663a98a75004e1f3453d88b301b234160768cd30b2a2f442bb8579006a185430c8d3b1de922ce60b80ad14a227dc07982e1116631a44e280dd13be0d0c2c2816d0d021d6c46b8ae910a237646918a5d0762183460785cc99cb0b8410684091cad31a61aa8eae925b10041cd48b385c203cc669835717a23abc01a482b8d0e2b0a40bc31f063603d42048e77093e3882405ccd5063e03cc45545bd82ea040a269c0f30aed11466828322829b38545cb414b88da03b407a8ef7138a29bc05d88b31b6903965c6858b0a5225aa04dceb91d9900be0e28ac314cd009e3a982d501ca009c4e2809b0c0a0534405848d093e15b42b9849d092e0b9c5798a4313be205c1f581911df23b9451984130c1a1d4c52e8a21069600f43428587012a25b44d389310eaa304446b88dd11be2384410882b162a220c40f87ef095612b41ea84f5029602ac05680cb15be041c528819908be00ba0a5c4f5023a051c1c285bd0296114428b87f511121f6411f84d2902f15cc40b480b8ea6009c0a6809b05aa202c49688ab102a395a496c0270ea605344058ee913be026c07289c505aa1d5449680df031e33945218d0f1c4214bc29b8c690cde199c1898d81125e1a144e28587015a2b7a6c0cc870ca2381a687cee913be00f4342858701be0d2c4d3893105aa0a2c106831b0cde0d343808ef11dee28cc53a8a6f056e304446e88df119a2c5440f8d0f0e6e07e408286c9106206643fa4ce5813624b40c78753004e202c77489df05aa1854008820d063619bc335834d0e023bc477b868b146629d45378a670d8630c446588c90c0622ec5d68d3d15f71174264845a925b0534405809b102f0b541918815841a2a9a405c09b0322202c30a8b2a90171d4c013809b029a150e33784b7832214dc1528431801a0044455414d8136082c0a68af31dd215cc0a9866e829b1d4c013820b013603944e282d50eb2277c0a684311486161c01e84b7091a127c2b6857306460c7c0c8800f053a070c0e281e305fa299c2a188b5110a12ac22e846d1b09150e3248acb08ba361225bc20b05aa2efc337853702a62b040c78e211de231c40f186a288631d4c013814d0416026c16a8497177e19bc34586910e0214dc5338a7502a62b0418d818f1c423bdc1a68c7114de28cc0e283938d8635ec32341538a6e0644152800e829b19c43428bbf092e290a04dc753004e03944058153093e125c5218393096e277c34280270ea6054c24b8a4301ca2714405849f072612dc4ef803d041606b477c8a330692161c24683eb134e24c416a87550eb6235c46e88e110422c5444187ef086212ac25683d501be13d440a84151442150c0e18239070a0dfc04d814d102d150e3a98542902b1d4c24b8a43093e003c14e81c30a87078c533846d15f6294225bc20b069e2bcc0ed818d1c420a5c74544318692161c3ad88e10fde237c40f88dd11062c544b689a712620ba401e8adf095612b408280ad08ba13d40cc83d50fea1f8c4098431016224b452844318fb2117c06043d59bae0ac410f43938ea6039401389c51016054c24f8ef914660d2424b8a430b0e127424683eb12da269c49882d50eaa22ac04a80f315e615dc4ef8685007a1d6c46b88dd11be23844108b151106207c3f784ab095a13d42c48a5108be23a4036802f15be041405680ab023a06241c98ee514420a2c1c083a708621fd441881f880db0664672402f807a00bc219821d178a09b46e1402f856e0ac43fa804f102a2244017806d0a85)))) (q (q (q (ReplayFast.packedGroup 6 0x19a433786710ae6394c057875b0ece235c583885102e63adc1dc8e1882e7376c17680bb138502be2c285811369026e20f8db6805f00bc05780f5013608344a48943021b18542ba409b815e1d4c07980ed138a00bc04d80270eb20434521849715a615d4335866f02e60dec348830f0b0a0c6c0e38a50821b02bc3a980f301da271407a80df005e009c4fb809b14660cf43ac8587021a05cc24f849d1c423354455831b06f62f9453a867f0eb6235c46e88df115e2144441881f175205d43348ef718e2395453781c517fe299a0bac67f035a12342c3833d12da269c498865f04561a341538a6704a2094c2538a2114de0e943668bad1ad2359a0b9c753004e27dc04d8a33005e02bc08680f301da271407a833d0cd619bc3388ef10eb6235c4578851117605cc16e81c7144229441d28b8282e71d4c05780f501e619bc7788a75005e15d429b8e211dee29bc380866b01da026c013875906360dec706822914ce31c45d68d3d15f622aa086c0f301ea0cf418a83111c2a19c43ad88d710a2043418b8574821b127c24e8175115502be01780270ea627dc04d8a33067a25b449885790aee127c24e849719aa290c057831f06460fac0c8830f021a2154427885115561fc443788d7042e1d6c6088581138a29441ad8df313be29740cc80c5115606b4007866908260a7451081c3074a34d40e28381086a29d4092817302521a1c0cd8a67104e24643ec4199833205e40ca8a7b08d30ee421a42178ce219a2086c753005e15dc2bc849d19aa02bc191819107d60c7c24b8a43093e009c4fb809b14660cf43ac81751dca22ac2098297021a28844318821074a2e8c590886f05da071421a80ad032a06644e2804506f63044338823083330d6c01a811282eb003c209829d144232640e1410d87d600342098a21074a0bb45458380815f00bc2bb8055841a082c553402f804e1d4c4fb809b14660cf43ac857f015e127424b857119aa290c02a89df0d0a1d6c46b885102ea083410589490cc622ac0cc831d06f6163c086813b144231fc0178ba28333127466a814b0312288464e80aa82eb15fc4fb8a33067a125c52189df0d0a1d6c47087ef11ae214424e8cd50ae21d6418f832306f60fac0a5858f144231fc6458ba314ce29d40e2882a80ab1d4c05784971486127466a85710afe009c4fb809b14660cf44d3893104220814757832306b60fac4e2814b14420e940ba8433086a06642c48a5101760bb4427885710a21fc43f688d706fe155c3ad8261051a11a433f805482eb0e9419e875310e221bc429882117460bb41c0837f038a02b408e82390156070c455414b893e307420984151c1102be2bf80270ea627dc05780df01da27140ba89df040a2b4c706866b0cde290c533869314ea052c10b41758afe1d4c2c88a430d0a12dc56f40af8afe009c3a989f7013628cc19e80af14ce05d4521859915a22714528847113be31cc57844718d322a0a0bac753015e299c2be857f004e27dc04d8a33067a19e43ad88d710a205d44ef820508e20b7c16e854314420c841d2835b05da271425bc0bb042d11c63a9857f015e299c0ba89df0afa081419183178cde0c3e0a984b682eb009c3a989f7013628cc19e86790eb6235c42888af0eb208440e88c7f02ea2b2c51081f514a20b745ad837b063d02be2ca80ae8223373c33540af8ea638344ef857d0afe009c4fb809b14660cf43ac89c5015e29d4340875b11ae23745748851162a04445218ad10d16294405d8557191a2f52161c68d0cd504464e28a3313be0dec15b803d043a07d418f866f06420b7c25b40af8d0e19ac5df88148137026c0578111041a082c1618b53128603d40ab42c38ea6044410289df03ea026c05786710d221a1c5218a6702ea15fc2c3857901da27120bac0270ea627dc0e883410eb62b5c46b89c5115e03b45ad8acb14a1055e553857c8223026c057866b0e8619ba072c66f0e2a1c5c00740b781ea102c19140af8ea625b44d3802713ee24c424f849d092e335452180d9172e277c1a08685016e205c1918e5706ae037c07a8aa31156271477882c3035a2dcc2c38c11054e1a1c56f88d704a6299c05788af10a229bc0e889190d9a191c3f0815681b3127c08840b78ea6125c5218685004e27dc1a0849d19aa12340fa820d1292198c54c89c50b0e304401e8ad711ba07140e8888314ce3384255409b804e1d4c4fb8a75013602dc00980f305c233945688c691486277c33f834101b212347728a99081627141918587182200f40fa866311ba2b5c44181d10956325c53340d981e6039205bc09b0ea6036405b8175038f1d4c66a849d004e27dc07a8317061e09b406f8753093a19ac338866f138a0d0c2b7853715460a640e38ad30d1a3a2c5218a67038a304465288d6838f271402181c708e625ac3158d26838f277c338875914861a8c2c38adf034b11ec65141758ea602dc66a849d01ca026a05bc09b02ea02dc072c5890af102de0ba80270ea627dc04d80d9138a0d0c53a896d134e24c406f80f5034a22ac227847103ea0834102894313be010c28a80e50d02290c2c38adf182200f456b80b7015e23740e381cd0fb21f7444187f510fa14fc24784ac88e303d406f80d9138a29d4335866f1dee11c402184c3171a162c23980e512d6116c280860d09d5130e4ef86710eb2290c351858715be) (ReplayFast.packedGroup 6 0x3fe3e08a0c803b24943aa8027102e281c4e48681121a1d4c5068725051625144be86170f661eb450587c10ee61dbc4fd89f9140a0d1c15b83ab07e21b1461c878301fe1c1447688ef100201bc41e8b21119a1fcc41b875b173207e4252801c924b1d4c3aa8027141a24943e089fa926f1dbc3d649258eaa009c4e48755004e1d4c5068725102e243449287b30eaa009c40b8a07121a1d4c50687251416185c3d6877313f20eac5518e12924b281c3d98a0b0c2e1b143d6876f140924363a98755004e283439283eb081e106414e89fb13f21e7c48689c915421d540138817140e0eac49b886f160e384c42689249547379c49b490d804e1d543a98a0d0e4a1e941f582a1081e10644fc879f1516280c4868aa18f66282a492c6c10d72281219ec9fb067a0cdc49289e0921b1d540138817140e19cc4fd83ab0da2384c47688e70c06191456987f113fa0dfc486838095171a34334490d8eaa009c40b8a070cfe04744a2897d121a1b44236846b08c2384c4ff88ed0c06191c13181b112d62bdc500496b824a321249bc3471925249622e846d13fe23860688e8e91bf125c765487b8542083a431c6291dc520b65c68ad10c52189c710482b8b2a15da40bc0270ea61d543de8a0c902b0b8416f87b08cf3107c55741738d8a37c208bc68b1cb500be6a286c31af5009e0178027022e085c3a787590f3e1e7433c8173041a3a7c19180ed0f820dea33cc02f004e045c10b879d0f3e1dbc3b887730ece1d3c07a809b158215dc18e857d03ea198c2bf8325091a127424b88150cf227745978a1f14821d6c46b88dd10a2220c40b8ba315ae33045184817948227740e281d114ca3254561845d194212ac01e89c28cf3009c0178117042e1d9c3b987710ede1e7c3ce80f50aee15fc3a7831d064a15f424b881515820c3c04d86630f36205c476885316421d6c41583b1159a0bb40e280ad015604bc4168937139e276433c890b13a920b633d86810d0a28f44858a389057272c3428a10902f009c0178117042e1d9c3b987710ede1e7c3ce80f50aee15fc3a7831d064a15f424b88150ea6205c6078a1910562e146008a0f0f7e286a415c5d715fe284a40bc027005e045c10b87670ee61dc43b7879f0f3a03d42bb857f0e9e0c74192857d092e205424e809b0cc62b044d086c10f7a257c64a865703da018457f8482902b271c4f789e313d627d44f386850eb6235c58388150bae2bfc4f44173804e00bc08b82170f361e743cf876f0ee21dcc3b3874f1dc23b940cc857d0aea199c0fa80ed0afe19c40b989c713de278c4f589f5135a0d2c3ad88d7160e20542eb858913d1205658b8c0113ca1efc4f84173822e05cc1a08d5882e715fc0178117042e1dc43b9876702e626ac4e589d313ba36642c489d082e719c42bf875b11ae2144583802f022e085c3b787730ece1ef43e085910b1205cc5398a311da2270a0b9c753005e045c10b87670ee620543cd876f0ee230541d88a2702e6289240aca13181e283c50f85d71709085e10b87a18c52189c3d287a11c1218a431384ef041a205416f830f0cdd20561068323033215cc63744ef85c200341068e56842f085c0098efb09de107420f8ee489df3bec17087ad0cca395a10bc4ef0f5a085c560830f0af913be20e841f0f463b847728e0900f613bc405c3190cdd1f9e1d889a10fbf20341c047a985be01da3a1c0ed06ae0c822e1c3b1109916162c58e4c8457159c4ab80d482eb0804190411782ea00bc01381170455150e3178316894f1a642488a8288e30d6c25343178c5a158a129c75b0c8a15fc5f04117840a12dc18b809b022e004c7708471010210743928ec515822e5c744866f0cd20c9411485710ae619c434681c31ca63adc12982450ece13ec5128a4f146a291c4db8a4914260e9460d8bb089f739942b28ed501a9045e10283170136066420e8ee50cde10747728217022d0c5e17082df062d08ae102802f004e08ac17082df114212743378725042e31f2115c027005e12dc4f3820501362fb44f7875108e22fec3b389f113c627d433f86c5038e3b8420e8ec5172e3a2419289e5135a30445848e12838f026c0cc841d0f5213ea0bac02f004e05d41158543064a081404d84b713ce160423889f10cfe071c3ad8ee111ae1c944578b310d1a27b45f68b9113dd150e102809b1d5e3b1410b8ee109f73b94337422b804e05d401782e105be228424e822a82eb00bc0138175064a0cf41a1820509f626cc076831f0456127468e44fb840a2ef42068b7112aa0b7c115849d124913be761801082eb12dc0ba44c38d8a365a25bc20515a5129e20f80e9064111c63898dd482eb081401781c705be026c770841d172e00bc0e3820505be026c770841d0e4a146433783230ae6394c3b386691d8a08a40e182530d1a3a245f2875302ea294c52a8c0f144e295c52d89b90d860e9405d894c82eb00bc0e3820505be026c770841d0e4a19bc19185731ca61d9c75b8e8902ea288c2c089b30176283c66b8a30838f00bc0e382e1062f08ac187c49d007508ae102866f042e185c2be421781ea3af20e3c205005e026c0cc841d1dca383402d81c70cd619bc33886930e463af43d580110af6228c44588a9003215fc3ef8b90838f3bec313800c8333026c1918e571d7a22cc01b4175840a00bc16f809b1dc210741918e890e4a)) (q (ReplayFast.packedGroup 6 0xc562208c9d0ada2a0467d8d0f062a33842154d15861e15e218ac315193a345269cc2d5060934d671789e29a2b102469a4aaf9a72172a18ac409193a0fac68a8b8d1dca16343518d2b0afa0d542e583151c4a047463b801d143a29dc55789f29a732eb42b24d0f99f62a0468787d118e5343e67d8441193a15b42048d0f1a6b3474204861d0b1a171a68ec61d1dca38842bc4d0f993a10246874d158aee15d471080f3093200ea687cee51de533ee64e8a81084e33863068ce0993b01fc64e4ce181022ee467085ca8fcf007450e87e713e53386220807d175a3642540c7a515012abe4af87e6950311043b8826d03122eb42e4850308ae2d6c242444199c211041f28bbd15022abc6728afa955f1de41f285c895030f945de88d50ef2172246ac61d0b8f003446a432d865a28241938a2e865b0cb4540444199c211042e3494785aa2d7a2e3c3e5177a171c55789468b8f0f942e84441961211040c48cc10976171c2ba4947802200344a38488888333841f284410b95339630e801088831dc40c8842708561d3c30e8b2b1c42110418f4bad81422eb2670c2a1054a2c243374cd592be1e0a630cc6114f53306023848b002a251a642cbf50c7d2fa602f806107cd2c2625a8455008d15b649b856c8b9f180c322456d8b9e2c2464e800f053a0a945958c850ca230d45908be91772172400782a50ada31ba651cb2f14f132760c881890b9a172c3ba8bb8990b321464cc7751829325e15b8a2897d3004c5908be904d932161528c85096a31ba642c5cf177201f400b8013090a017c0a1860d0b95306e4af8c1b14c931f63ab8a0298e7009c5ffc01d165f1d5c5044b098b9e005c5848bff0ca231cc007813f0322172c5dc84dd165d31ce17182a118d309440e14c1d8832106c0074bff9612173c00b83e5008e12d45ff819102a631bc0074c1b94da1b0c5394c119afa28ba5ffc5cb027e2ffa584c5cf16121a2c6084c15854a0a7435c4c118b9e2c2425a83e5177a2ffe00782a518dd2c2600b80470906194402f850316122ef60c881890b952c260078b2b16120a74590c74f03852c2600981430ba1173e49b85cf16422c2425d84b500fe02045de842a97d32eb42b24bbd80fe004c2b28bad17792f8616f8b9301a6077c0314bbd97823a1429885ca975b057c0a14b0980fe24dc0408b2108562c24328825c97533454752425d85be020403f801318aa082c0e18e8504ba01740a185cb174714b42988bc0961301fc49b8081164210ac00b8013090a017c281814316112c863b886230b9214b42988b2096b712ec2b24b218ee219bc0df87508b9f005c59085cf09ae2cba2e7cb21126e020403f85cf16b610aa5c9cead17230d341804b83802e004c2e5814300be120c5bdc4bb16e312d42ba4b5b85be1944040801718aa1a2c10584830386018412e45cf964224dc03f80170026173c0a1805f165f1a2c2414b21926e020403f83e50026005c244805f0286173c584842a887f10fc3c94b099d0a172a2e7c7710c46173a57dc695008d2bc625d857495bf007453b4aaf8c3a1722550c89714d524de1718bce924b00744f9490d8a12120a46bc07900ee01ec46ac01d19e509a639b87350f061e0429f815b04d2178a449c11b18c600d210dc1d10672086a41bc7751c1d205e0f48361061110c630c8615001e10c23aac2c90d2608d2222c2d71bb909b65628bb90ba1009e53c801d804e1d5400e40ff8b3a045a00ec01d0ea6283422280ff13fe205c5038925141609b45c689fd0cfe162457f833d031a26bc2c387c113f60cdc3ad88d7160e20dc3628a0510cf1c6449b48379c262a4c4fc89e10eb30b5c5fd4581899234f2136c753141a007422280ff13fe235424f826c888b189c31488d481ff007407f849f11aa1d4c50684450822205c50389fb083627e40c48893092e27f42c0867f0aee165419b875b11ae2c1c3ac8aa090571d4416c82db00751d664338b16888b1d4c50687c1112620ac40b8a07124a282c07f849713fa160433f801d093e235424e8753141a1d644d783370eb6235c4578b07106e280c55780bb088a278401d82db121a1d443b88a00955f22ec57485551bb2175450085190ee2368438087190992281436286a6924b1d4c3d98a0c91271d4c5068aa1003a03fc24f88d501d626bc078849d0ae20b9c0c380df092e27f42c08817140e19fc3a98a0d0eb2219c4588a03088a2b7c2aa89c91126217c0ff88b911da2abc5454445935e154405680bb13c20b640f187f31d8e0c1c222837890cf17542eb8867140103fe07f8924955f1c0438c8a050d8a300435385d50bae13242e58a00858707fc16140ff8ea603fa551c6670cde1a3410749258aea15f440b8a070b2227f433f8595066e26bc60888d7160e1d4c5068d6d0f66282c4868a010ee237fa486c817140e27ec3a98a0d0bae376c5c28c0113c228146ba8bec91bf2724368898313c109b601387530eaa283430b826c906f009c3a98755141a205c5038b930da22a823f9c68d0ce7077456144c385b60b6418744a583ca0c2219ec5750aee127c0758e2084a7163c587401d8eaa009c40b8a07094a27ec3a98a0d0e4a007410188df13fa2a2c5018673121a185c3d987ad14161dcc3b786d113f2281470988ed0c062c843228b93067a27fc6088253135e02b406884c313c112963a98755004e) (ReplayFast.packedGroup 6 0xf945b486a30c1a12e425d85cb0c7e32143eb844b002602842894c1194c630444ed4ddd96f61a8a6e1c6a3096a19bc25d8dc31bab15e40798c729b8724841058c729b6302a46d847638baa1d8a6d8c6a3097612d43a94d85941e0fd44fc4d2987620e0a632c579013e0b9a543cbad060d15be0c58bac87231dac2e4843f07c90396106832281532a1c1c8816f01ca1a446958485008e017c7308c651c4a062c0548c730646083449940e587222a1c0b78c7301ca1d3c30e86210ade13bc1918ac10071039630e862109de0b9c1058ac10ae60392543ca870d222ef2630ca6714de29ec6308a8917692a1e1c8816f150d34763ab8a0a950f2a1c6394c6d8b9618fc0c18aae98b716245934c29942e0fcc5144bbd9a56121428685c896e3287c1f98a3096b728641f98a2a950f2dec3a78d2b090a017c28685cb1c4a15f43318322918717bc5b4456d801a050a245c5e516d110fe2e48bbd00fe2ee21c8ceed02df05bc344856c871f1a54245416f9b8605bc3bc83911186115c21f877916b60e3a1c8c4570ef21af460a8a870722174c0c88d2896b710643118010958b1e3c639490f849e1af21c7c5d3071e2f3a461c19111851eae3a882e505c60b9a21fc43f18e51d4e30f857488830b5c22045bf831a388218aca050d8a281a0b7c3150ada05bc3ba8c150ea61a242df47538eea005c3d28c6d032200421efc55d07bd16fe2df816f0ada0c546c2856118e61dd460a8c551a3a171a2dfc16f062a1d4c2df87ab1d051d4e0b78775182a0c543a887a50ea615742f68577031a029c62d80368f4b1dd400a84e515891d4e5b683df16e105be3d284550ea605ba46ac5eb00c51e962b686890ada1a1c3d283151b6217bc2f6816f03221704328861d165636dc152829d052e19bc144882b07c6235463947a58f4a05ba1c3c2d905b60b9a1b1c0790b8d05be2b683151b86005422b845508f6375434483870ba61dac3b8874f0ca214340b783628ab727c460089ee86c71a342be818d06c630a45ad843d965619ba1b1c5d515be11742ba8df30afe007450e89f30762156a0b7c16f087a0d8c211443d9be615f4188890e86c710f475680d706c60c022adca4d13b627044f980bb067e156a0b7c16d02de0c1a5adc07f16b5375e1a78d389bab1a1c2b64dc39b8636c240bcead102d370e2f283149b6315b418a8d858d162db25c9c2d51725359e1a88d389a5314dc0084d1d8eea2fac6724c5b8eea093462d800e99cb06340c4807705c202aa64ec3b10756279264cca17162e28a2578caf10a1a3174245456d9932064418a856d0aba14346a5861d165615e471082a5193933867568302993b352c3374763803a1d8a64cc3150a1a352c2b68c5d8aba15d25adc08108552c2616f82e100f52b161c385d2918701fc0c48bb90ba51d8e5318a771bc629c22b6c31516d22c242b687538322339415082a50cdd15b618a850d16120e26578848a870f058c0c48142862b15b418a8775070e0e2460a875308f632743b18d8500f6230a3b1c7750b9a0e3c609475387121a2c3a98191062a1dd41c48c151b423a0c29b88c28ea70c541c483870ea61a2c6d0444187960c1a1c4c441193a0e1c5628763062a15b41c484bb08e6361417343898eea34ac1c485d0958b0e1c18a87750ada20dc55685c91a5612ec01d80370af51d4e3ba85cb07130e4435e4387870e0e2423d856d193a0c543ba8c150ea631b4461c6890b8d1d4e3ba8c150b9a2d6c0a1805d1cba30d43d188ab0ea61a244614389862a1dd41c38c150ada2b140c88c6d00220e2434d81910b8d2b1618a8775070e30542b6883707121a6c56288d716b71dd462e800c958b06242e643899b420e2424143878ec615b418a8387193a1dd45de8ce1001a2b1429b8bad16b63262670c7630ada0c5464e8ce109763472670c7751a5617440a1805d1cbd326669486b6977b17242e68d2b175a2d6a3b1cc9906290e1e3ba83e5177a0e1c3b18c6d0b911d8e1f28775002212241c4c0611cbd0e1e15286b6862b0c54344856d062a19441c4838719c21d8c2008c7295031de45568a810b911d8e6708763087e10a21c3c77901020a7414b8bb919f6174403c8387027211e46b34d85801a14bc67dc7791b6110fe3bc878e87130e2467d876b087d33ee18a8689062a361467d83890ada370c6ea8c728b8728745358a7714e2170c4f94dd58ec62354204847b0ec636dc03d8ee51df52f9e75682db17cd370e34383149b0b0c543448cfb18e60c5434483890ec623546c24db78e4e382246ac40911a9339e67389f69b0b0c541c4856d081236126d0c50308ae120a6ccce250b9536163b1865107d61a1c7728efb0afa2a0418c831101da172c5a0811d15be00743f3c7e714d61b145384d7b9d5a0c1a670c7710c3e33826b3c28900c50e26306838896830b54703831e87131d8c67d842701022ee42e485cb0ed62eb45a083889ab329bc3628a7499f71e9467d476380fe2ee45de43898e9e33ec21183150ada109c04082a11772172c5d68389002a02943b1831e9a770e941c047638e9e19442be8577096a1d8c2418be90d1a0c1c6f9837a8713109c15082a5071201e2687c081084133ee3b8856d19c31d442e685c901522a0218ac3150ef209b41c7875095032ee422b807a862b110464e83150ed609b45d68cfd097634ac317c62f0b91))) (q (q (ReplayFast.packedGroup 6 0xfa62f2856287bf137c008438985060fa2054c6370ae9006e00d850d0c4202a4344838f02df352c75240a982de188405488670ee21eb464287230cbe394c00d8e7102860f7c2ba4143802204fc2e940a980360e242ae80a908aa17cc3b5862108ae050c2e9455d87121dac56243898c42006c1c487750ef202a422a8af10d0e11ec22a85d508ba15d42bf801d149a29c45508a768287389400a81428713006c286855d1a96188462e855d003614346a586210711157600d88a90aba11ec3d580a891531a2c310801b0a1a3684241801508aa174c0b18ac51c4a050e57e8142914328bc1dc89f287fb0ff466c47538c6e1d4a430c9ef170a28aa1c7c689071d1ede74a839c8c4318b400d447795123792109cd7f11d9006e00d801708ae1154109802b0c1a172c54084770d121a543108cc088ef1a3c22b8017150200545fa847308ee167c294863e8c1f14dc39344b98c1e184c008402b8eea00aa25aca39148e160c4dd4213803605bc30687b7002a115c5fa84b508ae172400b88371502084c338845d0ed61dc425c86a28427115c2e48017106e2a042e5801508aa11ec310868d0ed619443a7821315be15d42ca801d143a29344ed89f30b8627041d888ed10a6348a3dbc01b0c1a115c2e4876b0e9e005c41b8a810b96005422a86710d0e1a4c310845d028601740f78213003a287453b8a6b14c627cc3658b7a8427084c54346218c422bf23a5c74b0c7d12e660d801d18e6298c77486451512170a1edc29b053e19ba1caca0907ea28ba1c6c1d113b50d8e53f8333066a2732134c757140900ae6848c6f1c5e004200dc0a90ef2006c0158ab70ea100ae054801b0ef20e5465985d1071a1d4200dc395005602a43bc8b4d02de1e4c00d8a8106c60b8c1ed401b8ef211746598cfb1a12006c311826905c6387c00742698ce222a445088cf0f6e00643628689185e2aac4778a931b3d006e3bc868f17e232cc67d845d0ce216bc454801b10c2233c00c88ab0e061b143448c2f0d2a2bec55588af1146154447788c904d112266788644872b02a43bc802b091212e42e886bd072a1d4225cc6951a551226344802a87cb0b8c62143d185c631a21b1c7790b921734281813900c500ae054877902de00ac62a805906c60b8c12b800f027e0e821b1c0a90ef2235c114c2e50ea100ae6db80a90ef200ac3488bbd1a5634245a6869319f6235c242806103e63ae2015cdb701521de40b7836304da04fc0a084b900560f4434c8bbd03fe0b8c1f28e8d045230f463943e58a6614dc33743d185c61de413681390d4611f4031824b07320f441e387d686c736dc0548779169a122402383e500c21a6467d8d090b9207cc1b1802b1d731874758c2e31d1b122c104800e9b6f02a43bc816f0d0e09b40a08e8d1b6d3a3e12581c29d1b1de425c4db78ea22fee1718db686c72fec171836295f71a2457d4db780f201ec03b8db69c0729cc3818a7a9af70ee44264c6984ae0e825a6c0a905ae2f3a557c00f040e122e634800e815302a46bd8aaf0916167c34a8d2b090a14245a64d99841a0c6a6bdcaaf15f602a2557c689015114a62a7807f0a522aba4c8cd990aed230e544864484bb1b444c840a984ba02a434585e516d90e1e1c38d7a8adb1e1464e89e3170a283a25dcc9d0a26278a12ec0a9097615b44618687003a29e45ff8e030f5209726fec60d0b912e0e40a87508adb02a4343856c96130c6c08483228adb12ec2b68c7292671b1439b456d8ada230c25d80a904bb19440b7893301e600dc16f825d177236dc63883910ae615c45578b82926737f44998db716120c8a73bc0a5006d234644288d09bfb2b04106807905c20c8a2b6c0a90d0e15b266cccd9144118860c78dfc8adb230c25d856d18e601fc5dc8d090e9e02dc31080f50cc615f2730ca2114f628cc6ac8e129cbb061c2be4dfd830e172a637c77518dd325e06785a098df138c6fe48c3897631cc3ba88c296d30b541a7830091871d4416f82e111ad15b625d87d684870e0c1c0828f0485144e1dc8a0e897712ec0b7861f10cd12ee0b787710973187c28944b5897612e431f43638c460d8a21fcc9713a90e467048c6f1241092604f803681530e440548b690ada1a8c25d84b504910e4621f88c30c1a0e42717c6b7053e1af20fdc1fb038537760ec81c2887f10fc2b68ddc9c3304f403b47a985c21ea2707c6d1134115b63ba869918aa2da46958485177a3a0c730805f0e3a062c2b64ddd887e02a435184bb096a2da4124cc550aea2b443108e211dee30d4337824919b52da662a877516d212241f280610d7a342474d8e5e96f7191454489a08ec71c94101866e8a271eb464285c8887f02a422e8671087e1d8c289869916f5370e0f283009b6318342ba4b7b890a14242c48d2b1699170619689248a271a64023443f815205bc22e86710d4612ec6d885130b821d8c21f826d0ade15925a6c60d18d917065a6874f0a261a8c25a84bb16f615e4310861d0b8238842b2809f18ca31bc63881f300ba03546698c72990b14c45dc4b4d8e9e144c35184b5097637742e08565161e032c5a68c850cc214dc191831b0e4e00dc17e8c70990b2f0449045138d4612d425d8b6909120f9402f85130ba238942bc4513891201843a78dc30a2607cc33086a3096a12ec5bd85790c4218746db8c71006e395c63945138e9e) (ReplayFast.packedGroup 6 0x1f1438886890dea006c54785870ea11c463bc80191e6a174c0a08710911729d44ef8c3114cd21d63bc84e30e363a0c2f985c880331f3c00c46e1849e1b8435c4019926e00621e8cde507a1006600c88750e230c3c71a4229947a1c0c51d4111998e299a00cc9370031036e258863e8033044434a86890d2e19c43e287791b6e3ca4605805d0452222c06d871100321c7477b8f2b113d222e03988a9001a308402c40198e221c0438e88a51c2e236c0088bf5111637c400c47119242139449f42298ef23c8c114807682231f143bc8db71e52302c02e811100fa3c8c48980770e22063406e859b164d04463bc8f4118ba044401c86e709ca004438e893e90eb1de40a0887500e5317e02f8c5e90eb36f443a4f439466324c4ef4f419e6e2cac55c86689e7f33d43884f3d854a1c9a01cc039007619aa547c49b151d1dfe008800f0efd0f466648a3a822331741e880590022003c01d81109e7719ac33382a30e4d0e4634b82030cd5044608883909e731c0c5244f378cd6373c3334f358a6214b43334eab8cd214d43354db780c2179c75549138c260f42471c2551225228e5278a65148227d44ee800b1385227e44f8bf51b6e228c471800b11493cce14281f09e63093c54e86bc9e5f011411b4f2d9e4e195428380629e570dbc0d485ab02293ca62f98eaa9e4f196414286549e4b0c9c5cd43d19e4604fc62e83d100ed3c8e03e807f02853c861b88c629e3f02ec1784f1d80be017437f4803924625744cb88029e37247c4ac899310053c6628886fa9b37165c6cd4f0b81da0d7c7858c9085830b04100823499eb33d41cf4f1781ea38825a5c37116950cc651289b7066227fa78acacf16562c624a1c943059d38c62e98e310b993c4e53689f5146229cc01789dc9c370b742098e1a9e231b0c6184f0f83ce1972786c29904693c2e595831e9e1303bc58c4f079a3a29ea782c05f00ba1bea6fdc05d03d6242a6dfc65b0036195a6c3cd8704b5266620d899880f301e417281411b7d266609f83d100fa18940a18dfa8d431a844cc414389ca050a03cc7790e42095403c84e50d7d38fe71f89e09dab1f144fa417586b605d2738ca670dc629ba63aca331a9a2712471c00d0022238a451c00d0022003c45148e3801e238a5fdc3f11a752b5e6998c748e231de4388445788ae2b5a2c3c2e517f50f5e3428586811b0f5c0464c5d8ef2317272bc7251c6536063b88e708057139401543cd85c2395a149c3cd05251c460a0871095af11546c045878b0e2b5a449c16d1da916b62d68892811b01740464c4b85ae312a445c0111115050e3bc8142955f0b7c557448b85c6122a005c58300151fce00b87f29d571ddc7554e718c3e39c2741c7751d0501e6390807891531ddc454490f8eee243a3d2c5891b61186e3d288368327186c0c94ca78b2a329a73fc5111cfd39d63b48e7485270b541494949841a25221fec37d07f93bf62168efc95fb13c457e43e58eee0f921e8c77707a10cb6174832c928f0d344a344318c2e10c23ffc0810ffd262e3b6898a99a3158466844bf88ae12fa610c28718413c0e04380890875090e04c82429de71b8c32a8ef30cad3c0628386f89dff07a45b44cb983c632e25d7c5ab175d3bf6195833113593be642188d29deb078c5614ef39b423bb671780830d793bae68787ac9dcf230c7094ee3830a06aa195c327065626ca06bc0a102be035a6bcc33f138931b66bc864691a3311c51045298a5231b2256c8d109593b7628886fe9da3179461345018a02153a766c7d31465307e16c8c1e9d9711b4521427f84fa09fc1834db7801a36da763c1c5015a34e259dc46d06060c0405681c516753b0e0e28de49d83005407b4e6f8b9239bc2e9441187562f2461b8786805302f4014440f881e104431047df8756384c1f687de9baf07a46eb4d0f80fe343a75cc1e516d13a3e51683a513e101ee29a853108b601ea746c59501ed315e3b8871f18ad39ce3b885351ce52a7e13b8a9e9d07138c4754e4189c624fa482c90504f20f9a6cecc990f021e1471386d1075628b2445c00d001e36744454e1f86c2076c1844ce186c23382708c5110b9137ee3b8841b18ba01da6dec5050ba52eb62e6856903122eb20b3c4e302cd157636f855c99ef0eac58388211c260dfc3608cf69b6f003c008888a80f310644948078993b32743c140b581ce00da014c0b500512e9e5d387f69153093c45445ed828201ea0b3c8eb0bd905960b281670605367e1718e8e99f70b8c1cf4cf5853a0e6a679c01301ad25ee16f897a8d9b1b345448d7287d315fc1f44cc193de0ec450c4cb38db20ecc3c14c8580f613a2637c775002e3baa634c4e511d517b63ba85ec8e230b943888e41001924a6171892898bb0b943884c43882a104c31045ed8bda3aaa617c087011210e25fac00d19e92dee1588e10931f09dc4c74b4d88de1b5c3224afd8a3e36f203ac8af160e01d2578c18302ba06aa562c1d11bc902be05789b70b0e28d255bcef906392ace0308ec086930d1c1a489aa955b1d5c5034aa18bc2177c3fa4a8787563b9a540c851160e268456686c1156505de0bf817694ff0ec41bf492d86820d2c4d6417782ee041246bc2dd12590e561ca8a7891ab17b42e648cf882a104c00748a985ca37ea388c141155a361c2f94621801a33ca2f9c5e711a9157627187111d05)) (q (ReplayFast.packedGroup 6 0x38ae1ae8c629b4b11ec2b48c210cb532d67758ed095131e045448cb49a7f34fc6d24cdf9912127467f868919be06dc1118ed29c43167c6a34e118ede1ada1d3c3a9074d17c62f88e209bff0b54741409f925e027c6de44af809e22442574c0b8eee302a6c2c757144135964fd8757146533664fd8d6514150ff666c83fd1b09374e5298a5b0d9629526e1cdd90aae3656520846d14c9342e2eb8c609a1328c42eb8a2499ef18642c9857698df03c468585768a272e1c289894c98d303dc62dc18f0ae9315e3ab89fa982b09a43ab8a0713f627e43818b7c97f3017c03080d5002607c2570c3a519862e9256bc5d5184d2afe6e18062953f009c3e784a10842299c3018a75151e1f145fc8a7a93330f7c031485b83d6018a179c47f0b4615ac0568659038a0bca42bc1d10cee1b4469f477f90a6353452847718d2e3a0a3a9cec70aad12ce25984830abe36423a0cf3509d1130624884750981188675684a500c5187e3a78c33040a3852308c0d300ba3b242a88b6282d3034c1b585a502d2046a280c57701d61dfa1b6cdbb02030d741b6861111523364519836913ee28345288371138a28841d28d4d109e1fc469d811d10ae207c3f6885b01760c943068b270b0e2a4406f8a431ce6160c0fa85550aae04042ea845d084206542e58a8b0c7e19543a085008c230da44fb8a5106ba28341b889c501760db45198a5d0f8a29ec1dc85d71e4917b616b8303197e034c14280628a5b0ee415b8dd3086514660df874f1d5619a438e86b11a12003a244ca1d170e27ca238ca9f18dd10865288ecb14cd04f67a28a4c80771ee401d40a59c262a1c47689d713aa273c03cc6031b6900ee052801d007611c450e871f0f6629dc3b8861101021f04517851911e61fbc3d6807f08421ef453883eb1c223d344ed8c8b0ea627ca01dc0a50c2204f401d80790f820294308877110ce36547158dff164d00ee00e8a09003a1ecc03c8a1d0f8228bc53b87bd14e2029401d83ed0e4233dc4378ad513b618443b887ad00fa2cac1d58a4d18b62a2c60a86710d32298c7a286c1091101e600e80a500f2266228cce130d82315a238c4e30e3e18443b88abf1e52174c63485ec827b219c20e847081531a346c140a5827a1f04054861f014902a605487c1027a01fc30885190282390209ec52d003a188453586110f7a1f043d98a71145e29dc36280a915ae04740c3813d027e2b8450e830f0fbe2b045044e8791de233447686030ce22f244ed868d0d32298c6da8a3e8c3f18443b8861e9c831dc424f8d6f082e39025d1c9cd069626ca3a9c6110ee223a45d1461f9d6e14c429a87531bf914b630887710f7a1f043d9801d14d629dc5388a2f0d8a02a408e861f143a1f7c7438a08815318443b885cd0a5a02a2720c61115c23a342ba433194260cc402b89e89c231dc423884e318aa3844720478787562b546f387869bdf082c6f78bbe9ce70fb4193830c9b0302ec5cd4d339dde026a26bc6ef0e99029603f849f014a135c6c04d0f8d0e199a28cce731a1e146256bc771031a06242968ae08eff00343bf4aa19a662a8456b4e09837a083a238c8670e32107c704427784ee096a15ac2b50d921cda15dce0d040a3d3423882ba9e9b08145454a7d94fa28aa33fc67f0d02273a7a5c1ff1d5519ee6ad8a710cf629826adc9671ab6276a7a2ca3f08da298a743c7251e89187e30f8771198d29f65118db514510cce1998a7c874f0e9c3fb4e318d2e2eca642c6991909316e03e80811e82219a296c52d0ba506764bc819d12e919ee33d89d8984b308474349218d163c9a01dc921007514b629684591c61307653989f10762286a5dec49108b52eb6612879295ef1f045174999933218823d2c1eb1975186e6998de71c91050e0b58142858f0b1c0f2823687bf078432b41438de6018c3c982830cad00fe1b38e7a807700ec0a1861f07be17944338771007e17345d681891dd63d021efc03b0c3e219c0a1861b0ee22ef42f28bac82cf3b9433340a58c3e1dc4040849f17463bec1ef403b8c3e1dc462d8af70f4a02940c3849f093a0aec01d8167183a1462796cf35177219547828f2c9e93007451f8a710cea298a775c64d003539be23d8bf10ea20b9401c4e2994d6298c3658a7697db080c5454ae5803a29c2490c61f1719188e63f8ae51a89059e73784e91c62017c712414397da1c643b88bf100f20b940b389210c46050a642c2030cd92e8e3918eea87bf38a41ef8ba319093d1e51889dd14ca287c4fa82b703a20e947544f45883a1eb2312c3391355188e311862500213ce61dc8f2482cf1dc4311871f02cd3cae3688a029e1b19dc6f149439286373c78646338c66159a791cd2b0d7d3c4e23d8c9497671c745d94e418eea1c6c7204ed3958632540f680610905134e2c984d29d0708141ae8e15186505ce5078a1b1396286450f817313c5385e5088a1b0d06272a1c7c38f003536f6769892e9b6f1c7435f4d8786d62252663c4191ca53176391849b0ccd24fe3dc88a880ef01f403b82e5127d2dce5b9800e97eb14cc29b8666951f29d4533867514850e3e287838e927f361c1d04937801a00e2489c299052a19a246dc29b053e19a2454c60d00331f3c00c48a59e26299244fc20b1b3d21d653089bf13b2002c51e47119e72292a00cc77917e200622c3c49f1c6900663bc801910ea) (ReplayFast.packedGroup 6 0x1dc2214c39f073206242144abf8836106400649438b3e0e1c2b28ce911d703243d843ff8b6a1e640bd828f07fd01ce41b80730f6123063bf88ec902f2ad46e047cb8cb2195c2878caa8a23160c6ec8553171602e40588dde897b1ddc12b8cfa859f30d472c86ba83b30b3c03e8942802307640088ddc87d3124423984bc879700341048e9b0e3a0a9a1cbc20918e219a20e3c49d03833a342ba41a380c2092c1e5839682bb15e475b8574828f141c2bf81470dda1a1c6fd82c700c5051e283857f03461a340ae82c70e9e0e1c03081eb038e1dd43bb8cbb08f60fa40658be718de0c141bc814703810fa63d8824d0f950e1e7328ed8838f0fa42bf850703461a2c0ae874f0d1a01840f5865b003611ec2888179070e110418283070ef60de413c8aff06262c840e3451180c21d3c283857f019615843d887cb037a0914288849f0a9e193e006864d8c3215dc0c2863e8a2315d433786170c1d0fa62bf8507034605743a7864d0c9e1ed42b183e9019639fc288827b0f961ec4187845b0aea14be29784ea8f97070c105866318d215e20d1c5070afe045c0ae874f058e1bfc54e87b50196068c30b8aff0aea0c3c24f81e31db6196403085610a9e18fc0c287c103551ed62b28c251cfd1bfe32b865503d6120403142c781a617e42b241a38afe141c0ae874f022e0b1c3d881e31972196424086fd0cce19a424f820b03fe0824006854f06f218641c381a30ac218fa37ecc710c1e1c9c29a8574858f005c23d82c682bb1d44603815c8df3271438189bc8a0f02bc283857f0af215d4302818f0dd2183430a86170df2003407b815d0d620f6c25b8d070d221c0438e8f3d1b320d3400e8a7114c6293453c8a5913b628bc53586c311ea3a1c50e8dc11a8629da37cc57f0a0e3752374c68b0d632fd479b46218d1a39ea2f6c57f0a0e15e42ba818f1dee19bc1018aa682bb316c0ae4507892e02be05789c1149a160c51f42218a0e396411044478d2e2d2a221c1ff03851016202839888571c6c17bc71d00190b26202800c858f0c3c333807b1e750b16187866f00a22caa117c6691d561c9a0aec2d91a2901460c88bcc80730d8401c80510a1e141c2888db902ba0f6418081db0855067e3818a7082bb00e4028850f0a2236e4576836102ba067c0ff81db134a070c11386f50d6619a434c8045088d089e34982c9045d067e01c80510a1e141c215415d80720d8418183010196076c3d8836100720c040ed8303019601442878507044d01461b08c771d5a2afa01cc36105b20b6c0ae803900a20b14163847b0a1e1bf431080d105ee067a163c2c502ba014416d82d900720d8457686f505920b1c2838511177a15a406882f71e5d0b1e162815d00a22bb437a86fd05b60b6401c83610c42018c06882c7008a12445ab42c582ba014416d82d900720d843e585ed15da30b422186f90c420a1406886f9058a08dc1178045040612445de86671e6a1c9c01d84ea8bdb0d8423d850f185a1be4310828501a2067a221c50705b60b64215c7b1044f0c3c22d415d8d2e1f0416a8c7280a3014417b82d901a61bac06880cb06c200e40cf815d00c60b1411b804509222ef4110c6b10ccd067e287847300c601145ac415d976601842838b1d08b62ef43328045046501460ae8bb300a239f41b08e79102e338437f870f163901460ae83611cf21da437186eb00a21ba448a8b5f0612387c2f682db0f62020c2b4847308aa3c8c335871b0442373c0cf8171031211320aec3611cf2110c0ae8b130f6a1bac02886e9122a251c18481710bda089c22681890855110e346869306c239e438e8203118239e437489150cde352c2b4415d8d261a344758361001a1c6c58987690dd601442218b5f02ba387c5f982db0f6213846354b138d1a1a4c1b08e7911833b7446086fe91d70d8473c819f0dd6188476e88c18a1e15a2416c2050d26358a3b1ca4d0bae2962314c7170e2a00322aec4970ec620b227bcb1309c61dd430e85c902c61c6c62a88eb0aba1bac76e440f89ee2e62206cf4f0ce22cc43348629081e27342068b010f76378433f88c101de3a4a207cf4f0ce2199c31486830d023c2451f8a2f11823a4c24a840f01de2c02784c7bb14462304749841f1e113d3e3388b31165a2d8272bca530cee274a314c6711cad189e3138629092e32140064f2986a23242073cb530aea15dc07380eb16e60c3a792cbf51d6d3bc63a7816503551ea67a68e41040a383455c818d063e12743d44eef8c52189c0064c678d3a38347418c5185c20b7c1874aa588f608aa47ec683162a220c5e58c510955131e34d88fd08fe319c2638639154a15aa74bc9d706ba2812688c72f08752de66a68b7913f530fe20f800c926f0d4c18145c785ae0f3c3b685c68ebb1a2432a45c79d2e350a173ca051b6a280a13ac6e31a21004613a8230801b00342e3400f8f5e30fc6f1400d801a1d7449b400d8022003400782e6926f003c008893692df152c4b74ceb8b3a17dc6754eeb8a1a2f72591c59116450e761ce874f072d3b2e16a8e7a9d8f03ac0738b73006d3ade2b9818f1e6d3a365fa8f37031e15e2739c3a31bb5316e16a82d9090e0c3c62d4dff8d2e37fa63dc49717b2347c2958f3a819b033463d4e679912399c3354e559686338c0758ef09c83383424e82050d1a3aac7a683cd00720b7c5608e551e2d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac00682a5053a19bc162849d0ae62fac16f8f1516423c2c0f9822a83670074538868914c21a5c4ec86710b1a1d5c50384d3147a266c4b0892701e60b8456485790a66198c73183cd063e27c41f580d903220c941af81d1194a28b400689bf1076104c01e821f0436286c1588e8f18fe2154427860d15561fc452b8649123234ec1bf846b0365054e53a801d14e216343ab8a0702a603cc2bc8ac90a6613ec30c84ee89f706447a0415394ea0074538858d0eae281c5af815d061e082c33484fb1592054c56044fb94ea1d5c503801d14e216345af815d061e082c33482df093a1d941af8b4504560d7426980f50ae63bdc37e81f303c213ea0f9c48500c207ca27bc3b9170a2cd448144d3803a29c4198c695053101e62cd8f21066201e427b8e31001911de678864a888f29bc5338a7b151e11dc5d8407980f2163422344578c5219b2078c69706ba03c2195c32b135e278419d89fa888f01e463c836d0c1a17945d4436d8b4a2652198c59b01d6381203cc44700f10a661c98b2c80f31f3c03c41f18d2e0d7430f8d9b17d60114078cd6b16ee09f40f840798fa60a6400a80130f8a2a2434b803b1152164c3068a91164e0db42c384d3008a03c40068203122608c40e281f100c2017427489910baa34742b683310eae23b45038a05140601e44fe43918fa6331214cc03b0532005c34b830f07c20e44335820508ad0a6634b803b0f623d2c0ff86690e4e0a6403e87b103fe1a5c2c98ad3164e011407b835d04692a262c98c78939b169c02242db85b20b6a48fca0705ce27f2431c35d1b75215e489823087c3127433342ff82d60a0c17f83e090971ee471f46738d0611b43394847952a215c47646738da22a22312c1c51585183e34e86728bb33d1c53945c78eae272229fc06d0bb22aa440c451f8a3e26cc31289ac8a3f147c19f833b1399147e4f28345138d13c62eb805686573bf419589e489ab07fc5694457874e1c9c03f8b88874f218c30742db85aa0b6c1878e68873f1ddc3d54271899a09c2077ca2707e62852055c0ab0f6100de07780368727165c34a84971a3614dc0ae41cd870a0fc41f78a8d074e0e0a017c6c30cee2f2446586030c8e071446488bb1a7a35f42788757118e2b8c3cc851f157a007458d8821160e00bc2d786090b6216d45da81cd047a0e041d1839f08ae2eec4bc89410725115e4cf896507250e7e4be894507270e9c54641cd8d8619dc5e488cb0c06191c0e28d7d0eae232445d8abd0472007446987ef056e19040e481cd07261f1450e439385ae0f3c3b68445073e02840af85c6839b084453b8a0b143e0b741a9859306022d141d18695086610dc01a8d95068a06545278bef1385072600e802f13e6278c0e489eb08ae11746be41c9805e278c0e683f707f225044bc86770d862f2446488bb157a34f42668a8d108e0e4c0e781c90481115e3ca8ed11151073633b86c31792007401789f3119222ec69e84c9118e2b8c58387950f3218140e689eb11521de42f285c8839b16c45da8ed4834f147c1208849109601bc3048afc82cb1a8c5b08a390f7205943e28a6482cb26ec5148345007a298415b8b2714a6299c0b281a7148e175c0e6845707d60fd450182dd167e0c8a22bc5d713760d142968c0b13d907365148a17185232641d58d00834f28a41a2803d056e264c48f8ac919ee15e42998663001a0a2c0d386c10daa1b4c02c8a1718520eac2198871107a214c3ab8c7d03f22b3c4198ba713d9069e5148345007a0adc63e8acf13da37c4549870911da23bc479883d119a1fbc10f873f1aee37240e6853f07f23c6a0b2ca670efa28a453082b71836297c08889331be2232c4f6883d043a07d45678c7c80f703d407680f305aa0c64106820b129200343d8807b0cce343c22b8ab308b63acc26a8ead00c60594226407b8f620034314866100f61f2c23c82cd03d63ab403181a7089931563d8800d1d2611d403d4b638d163cea5accd6d1e5a17cc2e5423786d207a40548237050207a46d94aa5802e3bd24ccc47900c524363b48ef2915709f416547eb85b217be16d87b0836706cc4b540c7818e1ec2258c4b11219168e1b585ab16050b963418345056e0eac1f987eb00a5050e17287b0820f379c21d40c99442190435280c913be041c3608e71153a1b9c53d83b1134223b44298ec9015a033c6bc82ec820f032417486550902168c53d8769020e17bc67e814311ed168e32b81c50192277c51085510b4627144cc8a330672015c2ea8565019e031445545a394420ec432b81c50192277c2d18a43067e26761758855162a14c63e787d314ea01c451940c98aa214c432a8657090211ec0f381dd00c61ec40648b590ac914c651086410d4a1b0473886e714f6268429888ec8b47168c72d453190a629ec2a8853116c6318a298ca2107620c9417680ad1cca2f72083c6550cae3bb447284bf0a621ae2082c2e914ce04143bb82e914ce15444ce8bf118260b943d88b63154904163bb8bf118263254172847b0f6103067378c94812f04140838097018109d63b48274984b353c3c04bf38eae2802232c7dd08ca1fda5f3c2d7073d2f3635c85310d792e2e38d8c5892e70ee44b94b5f893e2fd4752499994a216944cc4b598bf229424ccc36f0ec922ae2b18ce909022a744cc88aa96af01fc0408426963b1d840804b1385ba) (ReplayFast.packedGroup 6 0x1c0c3b68a770d8a1d8c60088ef117e1a9c26684cb0d5231cc3ab80b911ce2b8c40788cd12ca267c2dc879902f60ffc1f5828f1c821f944ed88910d060adc2a0873a817328743bb8a6b0ef229643b98a790eda29dc3b18c0111ce2b8c40788ef117e2334362870312ca267c3d7879d147e14f405c85b90b6e1d5c3cc8c7307d61aa47208726817328743b68a770eee29ac3b98a790e061b143bc87630f3a300447788cd0e6e296445f8a4d125625944cf86050c1231cc35486a704c20a341388837138202bc05c8816906f165464f479d8f3a1ec63028a908f3b28743bb8a6b0ef229643b98a790eda29dc3b18c0111ce2b8c40788ef117e2334362870312ca267c2dc85b70eae133463986a9096e1c9e1ff8bc913b5048e50e877714d629c43bc8a590ee629e43b68a770ec63004473880f11de22fc46688ed0c0629343628703125625944cf8a631a6236d455d8a3f0996133c30786470c8a1cdc0d88263158e0a3442481a70ffa001409185b88c1f1dcc5388a790a7f356c25b8b2e8a6302e429f402f8e0600ba296c3390a590c9e1938ae08973005c30742e3867625ca03bc13b00ed0b6616c84b883470b8c0d144a785aa3ca20a4c7191c21051625388148197032c3d84135826a1ec2097c12f0f6104ee09d87b081e703cc3d840c5818a1ec2061c0c30f6105060a087b08147028c3d840a7814e1ec2050c0a10f61025604a87b0802b00540a240f7802a0522009c013028901ee00980f680a7014c3ce88e880a70b54029807b063a03d474f800c892727741eb8a40883f0d146d5407b883e2caa029c531183e01fc040805309263bec62a405380fe14c460f82d500761c9c0798e070f6207140f4849911d215d43b387731d7a31742bf8c891a1e19c403d8837015a0c0c1d1801d14b229344ed8a2f138229c451f8a771bb621a402948cf94e627745188053148120de00e88369183274c2eb89d0915334245134837945e287453b83ab0bdd1c9e03f8c408bdf29645268a770b372ad46ed453185aa3ca40768ebf176d041608280c88a33368c4e28a7b14a2175c28c8a330f020ee4460451986b22f5a277c0bb0b063762269c195087512f62fc89428973078c0e144af8ec218fa1eac53113890f3652b89d314ba26e450a8a2705ca28da0fdc775168e258c2f741638eea2e0a09bc1dd03f5006601d80190eea04dc5f58c72826f1b9c2f981370f62183441b41378dce17cc3ba8a9d026e058a00cc6e70be600643ba8a9d0dc60f3409b85cd180e1d4405187d30c6a0f8c0b843cd8dce17cc3ba83cd0f6220dc27284b90d12236c6db43cd8dce17cc3ba86890a321d420b1c60d0b99032606489f68033183400c40738286304a00cca9d027201cc25e877500761b8c36e86e711aa00643728e950fad01ce3ba8a9d02722be40a186e700e6058c3d88c2102da3cfa0b1c0730ef2138c2e981630282018c54b87b082870b8c0a1437f801a1c6c5ae430f8b222d52161c2c3154508ae01a822a85c303446b342c59a56254443c86b685631ee4023422b86d6166c587863b17dd087e59e82ea843712740ae41f38baa33ba0f8c017093a399a023c01d14e229d43ab8a07008e024e1af859b193e2a1404981b392aa086a049c59b150a127c64f81911e162ae416f82e10589011e53a8757140e00745388047012607c4344815301ea33da0a9cf411d562fd40a940d581b2102c0d9409381aa024a0d9c66b0d62054e18c8c4081ab00743e98a70812728b453a8757140e00745388dff13b20b541a9804707d6035452584d3147a26fc2c18593168a2c0c33887c514c229cc59d83a30126134c51e846d068a00f42c1899b124e23b44798603103620f444087ef16ce01b41ea84ae812729d43ab8a0705aa03545258ddb19aa2d1c52b4047803a29c42c9804701aa29d43ab8a07003a29c404981f10aea15e43448f24812731e45a2835305aa1a244aa8def1b79011e53a8757140e00745388153008e2d143318092808f054c4df804701aa292c53a801d14e227c405d81f10d1206ca0f8c01d14e229d426989f101aa292c3ab8a0703e221d20d9c9f10eae281c00e8a711c822c0c64a8655064a0d645f586c10f1228b46cb8a7282a700742c98a70808f29d424e80d50eae281c269801d14e211740238afb1c822b0c0e281530ae22b0458c8ed282a7035452584d3147a160c53a8757140e00745388b03168a0c944f880bb15de2f5206aca750eae281c00e8a710b1a054c34481b303e632847528663043e024c1158d4b00be143406a8564843f29d400e8a7103e63a9424f8757140e2b2407a800d02a606cc1878beb0cc632842c6829d1642087c613822b03be399210fc15314ea007453881f31d4a1d5c50381b3061e2fac24f8ac901ea003414e88cf093a197c34484d31a5621e435d801b0f8a1dea0f9c61514ea054c0d9801d14e21a2434b858d0eae281c26981f3043615e407a8a750eae281c0a981b3003a29c426986970d1207cc10d8be3137e163453089d90ce20034106809313e20744115833f08ba192445b885905d6087c16e8a1b183a1f1c747421f803a29c453a81530d12298434b89d90eae281c26981b303e60034106809313e2074410d8be3137e0cfc338858d0456117432488b710b20bbc05682eb1b320d645168179077229ca10dc30f0ae62b020f9c58d0322)) (q (ReplayFast.packedGroup 6 0x19347a083b592920c8a1d9c68317310e9e0db81ec870705143b84295852a0e0c34a85a7074d0e0e3e982950b260e0c50b8689074f1ee45a288d087070a542c98c791396283c50887cf143611b43e28a1f0bae28543068575093a1fac01d8b47144235f450c437f8fd61d42168c345007a2c5447e8c8d00e10aae10e84ab03ea2d3a151c5571b8a040a14ac2950d12285c3478a1b0d2e1f4c4e589e3141e211c0bd4295852a164c3dc87c5038e288450f85d7142a183459385870fa6311c0b9c81501e603d41058b731d0619a470b87011dee05ca14ac5a70f8a287c2eb8a150513125c6d8427393f2098e3dc8d8484c30714038421b849a0a24590829505a107367768dbe839716943b241b58d3a195a0d3c49f0ae906063f5830682fb165c58f804317b2125c3188e3482f71f1450f41239c4e1e02028c6470c8a072c232403f953a1bfa007ca710ce2014453c8123007e05f451f868313b6003c11c818102f6069c2bb8e810f4e2fb20d3c21b1d7a199c5f68ee482f71d3c0ee8442801f014453c812314e2003c01fcf490aba356a007c18114e219c4091817d147e1a0c4ed805114f21d9c53b876f14d61b14007874f0c2e070424f817b034e27cc73d8d83007e2bb43da834f090239b42b0854f0c99069e4d0880d14fd05ee51f8a7107d605ec50483ed15ed06062c4812282fb162c72d412394e2014453c876714ee1dbc53586c50076296400787630f0223bc473812314d6203c2db84cd0996133c2dc8129024e267c4b2892b170222fc5388a770d8a19c40be87e112d6201412f83b305561c1c1398abd038a298c32c86570a1e1bea0bec99f12ca24ac4078b810ce2320c38086670cd22cb41f08b6f03ea2b0c0e281b4824729c40288a790ece29dc3b78a6b0d8a00ec3b1878111ce203c3f888ef117e23b442f8a4d14b2003c4958965133e048c0be823f0d521aac38385b5030105f630288bf14f200ec52c8a710ece29dc3b78a6b0d8a24ac4b2899f02fa16ec09481250d5608ec11e81a70a461a9a0d3cccb151a15fc3ee87f70aea118c246845282fb29e43b38a770ede29ac01d8a5912562594538899f099613342da817d1a5207341c289f3034e28241fd818187060ecc0c041a78f3610320c0c271076a0e0a0bec4cd047a1fec453860a824729c40288a790ece29dc3b78a6b0d8a00ec3b1878111ce1fc4476885f14b22934338800f06fa24ac4b2899f0e9e05f40c087e702ce0e1451f8f49047608fc341851113b600fc4e0405194e2014429f8f488143214c6a640518f2a19c453880a113b61a0c51f80510245059e24b8591038101466398497165a334c3358bbf0546010c02883a71e7615f429584c101e5014624b866b165a0a8c5df874f06fe1abc07a80510cae19542be831d05fa11d40c580aa824731cc24b8b2d0cd62efc1518c9508ea03cc0ab40a1814238345ff40a1824619c4007837d014209845ff876914ee1dd4526861f034e0d6c1a784bb138217b44f980bb0bdd028624b87950141048e5388123147e3d243ca816701432ffc5388a3f0d06276c7a486711662028472085351e79059e2c486710d06276c1308bb302ce15e42bb8ee5032205ec597416784363bdc0b3421b80fe086c72142618e9e07740ff86570d6a070a091c671024629ac5688b8d165a092e0c78ef6825f00dc09780aa834f0d5430f41238f2a1a943388a710b16396c5b78b8d17ea3cea05ccce90189028633886831bc219aa007c0b9143a1e740508589001d0286538860f147e3d243418526801f29c450e876d14ee1dcc53c877714d6003c51f879d01721b143818965133e02840918a630dea1e043d78de311da23bc473853d08ba180c46688bf15c6158c6f287371a622aec2fa8e65038a06c413182a904720a3456381a7051221243cc8e9500de0fe4517412394e21db453b877714d61b143b98a790e061de4297842f13e6149c6f88a2f08020ffc1308ac10496158c30a81228a4f1ddc3b989db1bc21a347208413045d10be163838700c207ac220889f01950286007879d017228743b6877314e217542b180a104c21f5a086c54f0a4e0432130c7770ef214bc3b9874f08020ffc1058ac104963a1405b85731e76194455740a18baa158c22e8565143a1db453b877914b2176c2ee877714d61b143b98a790e0624ac4cf8a630c8a1c9c4568aab115e2b8c45c88ef11921e6435487830e6e1cd41f5823904c20e8c21783c3055214ec1ce8a2f05d219340af8015014224445d5400f8f3a02e45388a1d0eda29dc3bb8a6b0d8a1dcc53c8703022e298c5688b8d092e12dc66980f50086003c2ea85630aca18544b7845d08e63194621800d182209445f08e951a060e723ceca1d0ee6328a307c58b0ce2396c30747278baa16c42b18abb08ba173c45e452f8b1212746748c870aea17d429743ff8b120ffc30a8619001a18b42b18565090223ac0508e9500c6091c1ce43ff8b1215d42bb849f1cee09247218565001a17d473282471d2a0e72125c5890aea127c2bb81230ac61594240889300c6153c0f0864d1d61048e2fa8e651d2a0784125839d030e3ac205cca710172048a0bdc6831c82276a05cc0b9143a1ddc535877914b21dcc3b68a77149a1b14639817b0c0a2a4441b8a3f138202bc341881713b602b405d8dd713e505ee50e877914b21ddc535877314f2) (ReplayFast.packedGroup 6 0xb541068d990a7e19ba0b2c59302ca1d940e3849f0fd6068c6138d91090a0bf40658509072e193a0d1c593038e1fac5738765064a2d143e282c70fa605bc3dc85e50c5a17d47328ac9090a0bcc2b382fb05fa032c7368751084a068c07e83fd0ef6086c360824d18ae2ab42a78757141633646f5424d84ba29d20b2c7c50b260b1c0b787b902ca150c2b38ed10ac62b2417982d308ca098c24e866311d2003415380cb08260932169ced10b260b1c56482f31cda1094153ce650f8a1ee424e86630fd6032c3a881a30499059633887c50b261f4c0b787b908ba352c22a80610bea142428787eb1b22006c06582e70c0a185430c8573001a3c543a886970cbe198c1698423181609442458c1b054e07141f581650c9622b445b8ae3108616b42d380468b5b1ee452183d513bd169e3cc85858e0609a20b2c16513a9108e21183cb0ef50b9e2c982c70fa62b247718da682df164c085836b13520b9c58788e101a218ec31685f50b5a05ba173c10b0b46042c4d486710f8a1ee42c2893f0126302c78382e714a210846858a5c85cf024c0858585056231f4626893f05ce175c5f942e78da21e0447686030eae27f460582e68b2f29ec533842114ba162e2eb8de28b0b03f408587c513521f4c15887b90d2e024c2c2825d94f628cc5338a0d04ba277a2c2c10b1352024c3e98c5701261f1407e867105621d5c50189fd141627fc29e86d108da230a2a7c2b70b8d042e3e2810b0fa61a5c3dc810b019e024c33882b11e0e14343ab8a0311be27ea286c7b9019e024c78382b11466299c4fb8447908e277a085c7b90f8a2ebc78387b90b2603e406787d30f8a1d945d78b4b021616142a78b61088e1d5c28689fa888f28cc4fb89df077207442af84468b0b306c2afc777038e1eaa085c325056203e407e83fd1e0e12ec0858c9d0da2153e53387571269042e47688f310a61fbc4ad87571e85033e15885930f723c8434487d30f8a2ebc0e081c7093e14d42a780cf0baa18b4732857701d602d400683df03c208243608eb115b603f4380810b1aca157c2e389de8abf0ff42968f068217279c4f289c713ea1a0c20840cf8f8a1ee42c98765038e070424f8325175e1f4c5ee810b015a033c0628619070e0f7c0f086c11d6238fc2898f068a9f1a242c987651e42071c0e0849f0a6a153c3e287d3006a1ee47698ac311ca07840db81bb05a62b6c3a8855f0c9a3d041e5877b021618d42b9811312ee305c0b5839c8217164c2bb810b095d157e56181e10c5a2db42bb8e1d0caa14fc1e58f188a9f164c3068b27021604242578d470be62db4793453f854a16fa29ec6d11c2514d6285854e8a230d1464943c3960e22bc7098a7d14490b162eb85108567167c320877d0e52278c613845d05660e7c23982c4856719dc368872912f224243ca8ce713de35f429383c311920aca162c777073e0b1424e871d1c8a15d2297c9f106fa14d429789248a6b249471d88f30fde0df44f889c701261f4c25d89e50a3e30aa297c9ed0da203f43e98c9c8a571e540234527915e2c1c322878108ba2b5a286c0f906e20dac4e489831275130651c89cf1446260c4f3426d81fa1de413644758c2a1612232c6191b1d006e00d8ed088c7185430c800c88a72f041f080f30cda08340ab43ff92be1df43e783fe889301143aa440d86b61032221c5790aea03ac358442f893a127c763440d81da2a0c6288eae88131b3c3658f1a87ff007471443fb8812102c006438385aa2ada179c2f3030e004a179ce77030e0052139ca491b822952131c589034d05ee286848482e7385418d40fd8662098c4fc87cf143603f450981731422024c4d885830b26218c4e5817b0d121f4c3e28b45141e287c16888ef0ad905ee50887cf1436285c33a80fd142611b40b98de302f5048e34b8e8307062ebc16f82d5008a03c207ec7cf07f61a2413989b10246278c3e98a0f067605cc3e28a1f170a12ec476885301fa11fc17989211cc903f61ff89cb0fa6283c50d82b707f61a243e282731362048c4f1833b143e12ec0b98b8511e61fbc21d88ed10a623bc50882d101fa0bb21fdc3fb07ff167c3dc886311a10fee0918d3507f623cc3e287d3141e048c4f18173170a287a1fdc12313c609cc4d887d3141e0cec42c87c5143e12ec1754273812609ca115cd8704550db62cf82fd03d6194c732856a852b195c37f81eb03c612f2091c27302e60d4c3e78a1b052a11741b6855f11d231e458189cb142e048c5dd878d1e1a287a091c353052a0db42af8b030f9e31e44e581691362071448e8a11143605cc3e987c5141e287c038883b160e048a1b6c2950b1a0b861a98d3905aa0c0c141891d18f22c0c0f780171dd612120b4c353123a0b541b685a505c2362c01a828302d22fbc03184490f8a2fa214ac58d06a60b54613856711d21e2c14a80cb04160c6c3cf824d9da239943bd81df049a2c8214acc27093a18b47524173852a284c2cf827302e62d143448a170f72288443189cb0fa6283c3e78a1b0baa309c22e8d7d14320fec22a8ea50af2185430c8ef71a0e21da1fdc2d50b3e2d143448695184e34ac6c887b906a61f4c065848510f2082c284831b159e1934213829d1dee1aea0b9c2951426167c139886313961f4c50787cf143617544f187c5143e211c50b8c270d1233a407f848116be070440a810d02e6))) (q (q (ReplayFast.packedGroup 6 0x9ce53a8bc9146509b60e58c4500861a6c63d41cb84da164c0e5426d86d206fc476860314de29d45338d9b04e6290a0dfc35f037e29442cf87d318f21f1453d8a3314ea09b45378a670d8606fc528801113be222c33b852711910d7e3e28a7b14de0d7c53a426d8f8a29bc53a8a7b04da0d7e4fb8d7b1d9909b65378a7514f61b140df8a510b3e004430884c714861f4c51981cb13be1a0c5e486891606168c46588d30dfe2d1419289c5107a1fbc1b68a0d007a2b5432c8bcb01fa11ec24081f50df611046cf80ca83970da463141bf822229bc53a86c50efa15443c085d714ba24fc3e98e6082231f1453d410186be072a04bc659036e3252008c7d30021006e2c98b028023006c6d787b90722006c38083e10256164c04b8b2d00be32243348b5f0a6a0404564831302223644732801101ca029c3da8294802306fc1ef87b50021044618982491cd606dc0c286590ac212ba080c62d0c3210c46c88949040608240658372812f006c3808b2d003604ac3e282b1072227142c9810113be294453d8d5914661c041f08a430b06025c64482d10cd223bc66f87811c2620ac2eb8c0e812f0ac4095801b04da1f141c889c50b2604044ef8a430d0629ec6ac8a33134e24c44b687050e0e044415383fd012d0f6e56c8bca87231f141c843c38ea21e2432b439186d60dc43808d1f02561432136c12b0f7229ba114c627171904ae3ca80470e060f6c00d812b0b0a065e2c98b44825704ac38887030f2a1be43e28a6d0e121c2c67381970bae295449f80fd19820e4405d833b1a9a2e1c428886f0845065e3ca8ce702561c443ca86f90e061f1453687e9072104ae381801b0b3e1d9409587571d2d04ae384870b0e0625744cb87c514da1e5437c801b0fa633142cf8765064a09b4673822910c223cc3f781970ff620941dc88ed10a635a4473880f04220adc2968d1706e635dc5ad879702560b745e785b9078509b600d87030b3e09b43b2422980361c0c2cf8765045209b61a982688453175400d87030b3e1d9419287d3198a1e5437c87c514da265c491895d0e121c2c67383b9045223b447988530fde108c13683c30bb6065c2ee8803151a39241fa8c8f1d2d065e1fc819708d109b67688e21015a340c5c3826c88471cbc36986d51a2235dc0cb880284531c0c3e28a6d0772006c3808a9319aa1b04396872b19122ce43ae848d15b6195c114845d044607144eb8071007a12a21edc09304d10f0e52b870314a9073e4578ae90ea619220adc0c50225006e3e281cf00760f6c00d870302b6073a00dc689039e00ec0888c1b0dea1a5434b867114d229b4537801b0e220f0c4de803b14de37cc13443c3927e03f451d846d13ae00f42c1860d1c6a1234255887f0fa60f0a0e7c6890d2a19c43dc81cf1c061ee402386890f7204443388695039e1c0c52e84230f72290c476860304e736d413944238f722ed42eb827380be29420e7c7b90222306c53681cf00be09ca0e7c8ed0c06191451d846d00be292204bc03d068a0adc7868bb508d611b447688ef11e6180c40d88cd0fde37945cc8d77039e128c3f187f710262a340cb809687b71a24088869507b60ff65218a7b14de29d43e9805f14a236d42eb8aab14ba23bc49f8e6087b71a2434a867118c2017c210438f8b2638d42bc86191d8107c634481f0862f2d1c3f582db09ca12741c7845a818f031c05541d78e0634f20aec69916ed056e01d804681cb1634072815d19d209242b240e58b1a15dc2bc853303ae11fc23d8481008a1a2427d862d0aca23ac051806319ee0034072815a83af163418b857682bb05742b3895703ae09220aec47b08fe3994316815d1d490b9e12181eb1536159c181847b0fd5090e18282e70611000605f800104850e4e46d8e3d0e990bce16a893685df1c043998c810cdd0b9e6d287ea856724541ee8601122a1bcc0f582b3060e1fac169c47b0cb50ace48a81eb0c021bcc2b0865a8437125c548868b1cd22dd467f83931dde31ca0d1cb430b3203ac37485748023078402286891606195c1b982811d6a07fc008415d808a390c079815b8d122c0c772891306e6080c048c1e70461017e0b7859302ca017c31685f50bf22b247528d5f1a92159a02fc1650f8a1f4c0b780450b261ee46138d91015a340c0ae8455090a017c0308bf918be2eac1248ac919ee1814772815b0d2e218c71882030656306c1188df501220e7407e81a3182a23ec47c8853160e32744fa8c9b1461068e53d8b8713ed056e613815d08aa36440b78165090a017c5d5824919ee3b943e287b9014613b443c8d2b0fa62d840ad82a713ed056e613845d0f8a1f4c0ad89e513e227b44e389f50a5e35f407e805913dd056e3e9851f19ee309c22a8d91015a1f143dc81a302b6086c783415b9b2202b4613845d0b260df41cf815a843703f410d8b8683471f4c3e2894906460fac2098ab9053a176407e86bb07fe2e1a0aec16f02ca36443e287d30b261ee471a857904ba185430c816b001a39ac0d1815c854f29ec5198a67088e29d20d1c6971a0602b428f8d0707b61c0438e8f3d073a229460d81a301f909760eb8bab18c9056e60d85c71a3a31f432288b715562164477878119aa056c12e82b313e109760e882ee843714ac3ab8f2a83472e1c29789f682cb164c0b781651c6a15e430a86190c5a00346c88e6b06a6) (ReplayFast.packedGroup 6 0xefc27f81f30aa200ac2d785dd04ca0bac178801f015a1f8c3fe8813109200041a181b484cb07cc58383b1017e064c3c285d513421b443608851038a00746398a630b122ce42b28657015a1a3417689db006a0cfc69b8bd1138100ae58383b1017e064c3be87290f0a17544d086c105d20df400e8c7314b200ac2e141f3960e0ec405f81930efa1ca43c285d5109a048c410885105d20df4132801d125629e452c85c3149a1dd4550884517fe18346f985cd138204740f98f1e84cb2c1c1d880bf0f0a16bc00e8762832700740c941f387620e04694828f1ab9064e0f98b0707621ef43be80bf0f821e144d084ff125600ec52c85dd024629c41df87f7145e064c1f8896507de2a3428a86d114c60ba41be85c30d822a0425f814883e702fc3e08a2f03260fb45048b070f7a268453886d114c634dc19d89db057627020c9cb070f7a1df405f87c10076268453886d114c60ba41be85c30ede28bc360882114fe2d2411c811d0d721af438f8721097e0034540833b065a064c4e041b58baa36443b1414f948e175c52940bf8f7202fc0358b0714ce26843688096825b2fd427d40bf8b26214458386890eca0c944d08bf7159901ae3e987cf017e167c0358851160e0ec451689a10f0a1b442ea8a29025a0c94581412d8762219205fc7d3017e01ac583812d1c1e1f3c516412d90a22c1c1d8837d145232a43e78a2d134221343608a2b0eba195c3ba81c51dda0bac6b88da0817f01ac6ab806b017e038e3e98a24817f2c1c1d88dda81331d942b28325189101ae3e78b07170a20841f98b49029e2a4c27f8a7f04ca10b4091885107620ba40da801f01321ff43fc87f5105e2124408882303e60ac454a806b05d60c9419c833b017e392c07188c11c5a37cc28f40e38b26318c4dd807914a501ae0d880e3170a053c1f9852b1af6322c6ae886d00d61c2c571812d0b662df20f9cb0715262e1427f882107e62d240a7826502460ec44288a7f03e606d617682f1067200840d882b10ffa2a54173412390a22c1c1d88123131a00744cf835f130a2a4c5c283690d8217544cd8a9513262f7405682ed05e20ce40e281b512e90e463dc89a686d300743e7899e86bf0074193c7d3133d00ae3ba802b1705048e42882e9003a267c09180bb12e21f3c198810a824701a40338065009a021c024804b07620bb4178832506be25c42d58b031e3607444ba81230fa625f4193898486bf0ec46a68d5285df0b545c842e7905e038a170c0ed06460834006859508c90aae141816b00c50a9e36b8dad16990a2634d829884e70b2c03082ce849b0344173421b8d8232da088c0fd01930ec45cd407380e6025e3e78a7480e7164c3e98a330e52033c0888a670f8a29ec1988a4313be1a0c0398017019227dc10d824d0d821b943448483012e37c43808ada84db36843ae424d8436032403980170e52033c0888a6706621a243ae865716da368424188e5036e1aec2858eab0e3a193a10dc729019e0444064816993ee299c3448104819301cc0888a670192078c69740738e52033c0888a6700e6032410d8169127e1dd46df847106fd086e3088295070e1d7c0f582e70cb611ec065416994ba044453387c500e629ec52885d70d12294406487290222299c1988a4313be195432b845d038a05bc4e283d50b0625fc41d40c98fa628cc39480cf0222299c3e28a7b0662290c4ef86c1153a006434485a30c2229744e28a510b06175c1688da880e7277c3e98a33056e1ca4067811114ce1f1453d833114861a0c4fb83b900e61b0454e86e70d1212f47698c95187211545ed40738e5201cc198816e80e7044453387c514f61f4c51989f70772277c19c833114862714039865b038a2672039c9c50e52033c0888a670f8a29ec3e98a3313ee0ee41988a43019205a423d807282d3294449f80bb0b06166c52e40c98e52033c3e28a7b0fa628cc4fb83b913be0ce41988a4301fa03245288da10176160c66b8b9b14ba17543ba8dfc81931ca4067811114ce1a24064411182221b44320821b02d21ca4198816f0662108452880fd1486277c34189c5007a160c3e98a33056e384c543834511da1c0441e8881055505a610d80fd06621ca452189df0d061b443be8641019e167c0b4845d1a561f4c51982a7049a0eac54389f706a60b5423b8701038a0b8418080d317d20f9c13c8cab0d7505a6768821b01fa0cc43948a4313be1a0c368877d0c82033c3e98a33054e09347098a8713ee0d4c16a88ed11de1c0441e88cd02d20f541d989c5184e07141a2803d1cca17d41808cab05de396413c86ba84370cc452189df0d061df4320821b14a224fc2cb421b8e5219040e5c33100bd06fe6c3817c81cb0e6420a84130019033e3e28a6f14ea29ec36281cb037e23bc4668011019e0cc4521805f021601143e980e513be1a0c13940e58d1203940ff81dd10ae08ba067c59314de29d453d86c5039627dc0df88ed0c0609b452e80cf14860a241af8a671e42146410d435f8b2629d46a286a113bd0a2653d89f7138a1f4c51983b90efd033e1368a5d14a227dc42f84a1153e033c27789c484db29442c989f710a624fc14480fd14860ec454f80cf0fa631d20e5c1bf11de23345378a750022072c4ef826d14ce1b0c33b835e84db004453781bf11de23340e589df04da290c3e28a750d0629ec362835f8fa6)) (q (ReplayFast.packedGroup 6 0x744cf8d870f9e26244cd80110d06354c044808707da350446c8438817f041405f410788e6158a082c08505aa1fac046c49d071d022e042808d12f20b544be832f130a022c193408d810a022c110899e81170d0419a897905aa25f2042c0bf0106012c026806500ce01a402480851e3602340e28105011619dc0de408b809601a402680670092019440180890116333441d883d115e232c6f289a30f86266c00886c30e7104160258069009a019c02480650106200c0428f1b011a0714044808b020a19c4347899b00221b0c6368738810b02340e2808301120214045824b131200744cf868906d2266c0088683020e333410c832503ea1d94335857f091a12b46a04105820a354a125c289017d041e77c8d40811b02fc12589a30f86266c041808d12f2012c034804d00ce01240328803020e232c3018d4513261a241e1424b811a25e40258069009a019c02480650106200c0f982151aa50886194833f04ca25f210ac3b9067237a478141f380d2019c032804d00921b046978408811b020c00e899f011a0c14183832506ca0e8c4c28f0310e623340f9408d803a267c04689710fa6020c3e7899b020e234c3f78985068a3c0c61783a3177625f41fa839083e7041c0dec7cf1335041e0258069009a019c024806510061ca4008808901161cec6a086c10d8619c432b8992811b020c00e899f009601a4026806700920194401808901160dac44a80d10f9e26244c6899b00221a0c39e88cb0c0636d44c986890f95020e1af80bf130a020c3e7899b020a023434183311311041619283450eca16ac4b8408d820e1f3c4cd87b9134e261408289a3011a3c0c61783ab07ea26046ba8c12820f04144d1808900d2019c032804d0092022c02582151336041c78d86d10cee1cfc08289a312f208544cd804b009a019403380690092041c78d86770da2092a083c1f3020a268c4bc80830112021c0de83a3003a267c110865704b209e43608a9d0cd2336c1e489850f060ce408341bd837a02fc110c215133607cc08289a312f2020c044808b0442195c38086c10e7623245838a931aa5088610a899b03e625e408289a30106022404586570d82006411086bf0eee260400088c90e7e1a0c68f8988837b08544cd8979020a268c0418089010e096433481bd130a0ee419c843b011a1a04341899f0512262212cc1f301061acc32b41bd8106236c0f98211037a083c12c8777049e235c147871b0d66373c32e813b02622662147c667051e2a7409a813109360032147c7770cba1adc22a85030282396212cc1bd04b21b9c32b421583e6085465e8992842b25e408289a30106358c0fa8215051e26141dc82e6851f007414742e7962a21cc19c8f02842b07440448085042a0ce41a08985051f1f444cf424b9afe232a0f9c1c5020a268c4bc8089010e0d7c4c283b906722ca421d41598dba0564689419d8eae25f20acc70f186a1aec2818e59195d041600e87c5133d02360418089010a21c4439883d119a350456e821c8107020c125899e810707cc0ce8325020a08441a3834b066a0d044c2897112fa25e41ec8947011a0b5418086eb1532263c04181590cbe39d2125c1f3033a092c4be87c7130a0d14132c09312e1092e19787c7130907ce4d180bf00960134032806700d201240828f1b033a19c4044808b0d1e266c368873f11922c1c3e98985065e384c4be8d9313010676025804d00ca019c0348049020a3c6c3388089010e022c00e899f0d1e266c0ce87c513461b443e987b9130a01cc39f88cb1192234c41e8b070fde33343c18439038a0e8c1fa8bbb12f90676108801d133e1a3c4cd804b009a019403380690092041478d8671033a20f446581f3044f1f144d141f38112022c6aa41b581ea3bda0c9c49d0cde15d4125857882b319bc77b831e81071984105820d0186003427086b70d761ddc66d808300c22e4a082c689017f00744cf409785aa3632013c02700e70cc403980bf012e1a7458e8dae812f1f1404b8159020a27da0acca8900e5041605f8a4314f6299c54f88ed152a3b32067c6550cae12040ee81e7097a018a05fc7d314661f1453d87cf019e29d42cf807302b22b9c4fb80bf152a041453340bf80e6167c0ac876506ba283457389f70fa628cc3e28a7b0f9e02fc4768853181a071432b81698f9e017a0acc69700e502fe05f864100bd02fe2cf8a670f9e033c54e861102d100ae37b86ef192d000605f8193004e00740ac80bf005629c4583819313421b04000877d18e618a40da89db1e9a20b47144159817e064c0f983b1145e21440ac89c11a9a29342c4846518e505660158001160e02fc4d08a710d8205643ab81b5141210344ed41f38056064c023801d160e02fc4d080010d8207140c981b513b631cc1aa8205044d06d60e281d1196e298a0acc6870d260e345314001803a064c05f8a7917fe02fc58383b11342214417880010d8206d4175832503e628bc0ac89c101760cfc52689db1bc22ce422441f3817e0ec4428800105d60c9419c87a913b5056605f83b110a20bc40568ca7145d048e07980aa80032c1c4d083ff0d4a21441d882f10f0a056427f81b5003e0bac0c980bf02462084457801d18e6298c4168bfd1ae6276c51f87e30ffa0cfc33e881310922b2c00041b58056064c023402b817e048c4108851160e0ec44d08785109a) (ReplayFast.packedGroup 6 0x824246815686b31f3c0b742d18f9e02640e542ad971a18c45ec404f809e224212ec191165502663e787b90132293c5398289148229ec0b785931386160c34487d3146209744ee82d1103a0ab45a28d1c855b270c1448a410b261a243e981c7158609744ee803d16060c94527858313ea3b4c1b980bb08ca06ec0db815308a109763dc8a7b1c563472104c58315d6155a04cc0990d122c141ac829a81331a24144816f1462163453987b914f62c1412e8017053611941ae835317d627744fa82090c5a18545ee838f01fa2dc41d28c8b10e2214c04c420985be2c141a9858d08ca05bc5648313041109ee0f083df04f62c82104c2630cd20d7c77b86fd03c207ca09bcb05008a185430c800d11b6244c10482d906e63ad409b425d851205bc58280450b1a0ab431686150c322f746748943001a028c06588eb12261d44096825d06e6079c1018230855b2c14564829b06ba0d4c78980f285371ee4783427d853638220e6c0190eea0732060cbf10d12030211acb8318e508ce639849d1509084e24c8c3a829b0d540a282050299065e24a8547098905f6119827d046901d6001801d14b1000e3dc83e7000627ac0cb83cc800701cc3ab8a01012626e403a800301fa0f644e987d3177605f451387c5038a28dc1728a5a80eb1f4c03a4197800603f41ec89d3032e294c72b80ef8da2084c70740758746000c3e283e3144e01cc52d800301de0f644e9819714a61f3c52b81d7068a01d44dc40038f9e000c4f587c514b60f644e9819714a6295c4238d5683af1b446f640039816000a03ac7cf037e05ba001cd57000627ac16b819714a629543e28dd314b601cc1ec89d30f9e295c0088e571862232403a835317e5000e52a83e7032e294c3e28a5b06fa01cc1ec89d31236395c3818d450d9a22b455588af117223bc4648abd03ae300442689331aa213cc1e082ad0a2e086442288890482000c26843d98f8a1f4c1ec8a8913d50f6651387b900e60f643e78a57032e294c52d83db152a23b442983b9148a35344dc43db8f72167c1ed43d98b560f621f3c7cf14ad0f6e03983d98eae218c50043cd8f8a296a0cbc197144e1eec039875714021a241ac8dae832f065c3dc8072846f08dc2d18044832f065c3ab80931401065e5f987c50f9e295c1e68a4514b61a241ec89d313720a2451b858305a223bc1ed86c11526065a1edc7c50f9e295c1e68a4514b61a241ec89d313720a2451b858305a2215432b81c505c6065e0cb89ea879b1a243e78a5707b21f1452d8795085a167c58183e70cae2ce414a81c506e60f341ed8d930d8a29521f3c6c117e60f6e2cf8b0307b2274c3e78a57056e1f1452d835313d62a4c47788f3119a1fbc68b80fd0d12295c72d8d93146e29540088683126508de34e823687b31a743ab8a0106ba36ba0ecc04503b10f5616b840687871a1c0ac43bf83562ccc3eb43b599c62e3456886910e2a3ada132c26503f10ece11e823b00590ec61ae86970c3d080e5af81ff04062a9c0068e4315910e4646789c2871f00342098d0304ba23ac0b58251073909763a7825d1abe0ed2126c5a506d609321c6c0d1122a1e441b384a486d3032c2b240878b1e021a1b2c49d190d090e068836703d2090a1afc5771126357a140c9c713ce1a0c4f84091850202421a5c815062602aa1a3c05d09ae09f4485434390b62e4a1a0c41d187d0cf617f865a866b2d4c3148e330019063e0c78486865311f469343278bca0c9c274852500fe18fc2258e50864f1794294419f8022067a034c0d300d10c161ff8780833f067c5354265906a099205ac0b50aed09c613c82188093012436d402d809200b41384051809200b402842c5805a012416242f7809200b438642b980920ae2014c049005a00a2178c02d009225aa090c02d00920482173c02d0092320a167c0491a310ace02485e2800b00b40024299805a1f72147c02d0fc109e601687d884cb00b4024880484b30124016880084af00b402487fa80df00b4024806e849701243fe404f8092013a113c0490ff1088602487f6843301243fa42158d76141416741f39cca36420decb8b05ed068e201839c833b0d543d4414f8c523b3a019c617152100b6016814e80631a6424b8599088500b60d18959006200b401987b90f9e1f143e9859312da25844b4894b033a24f433b8847037a250434a816502de253c4a989390b0611b41a283db09550676431819c837b068c4ac884712822d140ce41a38d12006c0d1829918ce0d4c1ac894f127a25044a587610f9e1f1423281c7038225844b4815312922054341866906461c0477b8df10d8a25720d1c9450f721d5c4b6419d8eae25120c0c615106d053e00e8964820b095c127813b0262136c03140bf80fa01fc072842881130224505408b811622a454a814e8117388c3c040899c16280a043ceef067902163ab80728093021400e899f009225d42c98863033902164d3801d0f72267a041c497034501a61598569090211ec003818080cf04d4031406581a226940f285a0809b0b54656404b8176160c5b2404980d2019c032804d0092012c0418803011602144bc835f130a00744cf80870f86268c1dc82151e0607cc43881c5189d021e00e899f1336089c041835f130a02144bc804b00d20134033804900ca200c3628214810b022c042808305ae0b544c0897d017e)))) (q (q (q (ReplayFast.packedGroup 6 0xb743e782b10b3e1194320872900be3a8c23a8f0b022d038e16e8c130f722c4c04780930006274416e807301c61f3c1988003146a2924525871102de1b1434182b7136e2f246f88c39119627a41d1883d06a6098418040e3811e024c00180e284af03f450e424d80e629e20a5c4cf099609c2087c0ed05ba327c2be849d029632441918ac1021e0d2c09d8948846f082c4978b0b018505460a882ec845708145c583fb172e2c3440a80f51dee22ca111c257114d080e24f845683ef0d3416a831a83e3130c2ba41dd818a032c1bd4107820e0da20c8c6310e99041615281910a6e0032033c255049e041400684d90ffe019a0b4c4030591059636b822082c72f04405815682b32c441b44137806a2f42095c7db03ed046639e873704de13e4110403b807601d2085c10b073904463148e4e8217236c12d40f183ba1a3471b408d8e1e1d3201fc111007e1a2408c8168807f1f3c08c812b00fe03c409b8daf021627fc2c6808d0c32059467b82c70fd60a5429a8185007e0e1c3da84af0ac23c9a09bc0cf01e21f4c168412b8fa61f3c06780f1039e000c4ff859f0232023402f80890d122c0c006837305b60b1c14a803f06da1ed41cb80ca8233073c00189ff01e2033c08bc0430559033e3e780cf0662073c001805f13fd033e0e7800313fe167c63c86970fa61f3c0788117008a033c04680890406024473281f3128604dc1af40f181e2278408c87d313f503c6088822b0222093450180d101e219c42d2869f140e2c3c2b385d5071a11746f18a0a823303c43af81110b4a36ec078875f0222169458189c901e2280c3e28a0b108e1a3c50340f1822216940788764822327fc085c003039d03c63e28a0b06e227241b789fb06d627843e78a07108e280c144836b0f9e042a074c325066e3b2c1a48ba28047164401140b182b21c3c1c940a58da6103a011c4970d222efc0e380f30af1007e3bb8f3080371f3c52540038fa61f3c01183310efa15443dc80730036164c0b7801f000624fc593860d18f203f42ba858716c20c5c24e812b0fd6029405888ed19aa1d5c1d18cd901e60bcc4498cf281630ffc3e7802306621ee403985510c060f440e28e0706a61d5c48f40a587fe2d8451480a514c1007e01183310f9e05bc2c9801b0efa15443dc80730bae044447688ef11e6217c41e88cd0fde03a451c84b51376154c6e1845f016231e45308a291472175c00f8b6113aa10fc1a2803d00e22f2c0d782c505322e3c72488330e160fd40fc40e98bae1f3c19880e9144628b407888b081d30cc43e780230f7201cc2eb8c7916c2007c07489b5147a273c36882b7068a30c45cc8d770e161c242c5846f0a822234447825904420fe472440e98bae1f3c23680e90aa6160c4df41118bae008c3e7801b060a302c6ce40e988da175c71c401b8f9e1ee402380230662006c34485510efa1f3c11b8aa51cce33740f581c50b461ee403985931b5e0b6c0f8808905fa0be43a881110006175c08c855f01fa1d5c07441198efa1dec08c85770156181408e85b9100e23c46008268823335b47218ee51e82236c1ce41118b261a2400c8b270c1a2d6200dc02306a6006a078c9b30b06288a074c9fd135e272417289fa811706840748118811318542c340238f9e008a042c46d0cfa1912011c089010a008c19887b900e615440788b61011624fc07e852b0b261f4c306852f0aea147c24e816307fe04ac5c380a5017626ca045c023066203c45b0808b147a28e436887d30981022e00185d701e2022401183310aa2022c25a8583135a26ac33982b08117000c2eb80f10112008c19881110fa6022a088c5d713da22c44f8408b8aa21df443a808b116223b44dd885f172903c61988089008a021401180f081130cc41ac40858fa61f3c4258023066205bc3dc8551008e01cc1958085127e1d5c50189af0da202ec289408586621df43dc80730006175c3ab89fd135e160c04440798f720212011c5930f9e1ee403c855102221f4c0238c63066212e434e816f0046000c03981c70382088c332826d037a390c67b426d8bae09b4600886082230cc42c987cf02de01e43e98373160501e634480230006175c19887b900e61f4c2c987cf1b5e38ac1928079138e27944f88281056e04446c980fd0ada12ec1f98d00822327c43dc8073025627bc2ad8c37126501e63e787d30f7236bc1928593175e175c1988551008e01e405d811117360b7460983b91456288c3628583102d01e64d983b9038e189410f402380461a2419880790fa61f3c0b782d186e636ba03cc7d30f9e1544344877d066200647968baf0b262c9c3068575038e36bc2c38cdd01e614d40f085f30b962bc425740238aa21a2419880190efa1f4c3e78f2d0046218c1d886370c5d008e3dc80730eae154449f80fd13c20c5403c8023166a3272111c689151632241118cdc84db38ec476885300471d5c4fd89af07722de200fc023003e15620e6c49f101615f200cc93f003209b40e6429b815a08220e7c7c501270cc4049409982760e6a049c29b01260b4414d8099008a073c45180f18ee20b7c07841cf94820b4452789c30b060a6c04c8d9514ca0b541a987cf0ee22d841ae81c50fa60e440e7883a84f302c413c435d85360b543b889dd01321f3c5b082d114820d4c52789c31b2a2eec69c8b411c0e02b40b58cf3041a) (ReplayFast.packedGroup 6 0x2fa462f829505f20c72155c6ed196e0a0c15581f2881b00343148d06881310243e4829888130fd419a863708c90cd6343833486d70dac1b78062880f005473b44058faa06fa201c13304010ff6303825887eb0fd413d87bd04990fd61df816f07cf1ecc13b430385321f241e841fb86060c1c0f481fa87c7120c5b68bac87bf05f41bd85050e810f6e0a1832d001a2dcc46d83da802f005c5b5837306690d5e102822e836711ec32a40d984ee0d5c5f18ca101b206ca1dcc3a30772371c0b743db82820e8210cc6c90d8e08621ecc4c907050f5e5f38cf500f102fe03e8079017d0f36474827687673ba45798693040a2d5c07a853f16e622cc079434186621d4211bc2d506a2129c1508bb701da308c11b432b896e073a137c117020a073a0fbc33f022d01d61c1856f00e907d63ab817a828f049413882691136073a074c76d019f1e3c13b409b84de0ecc06787670ee61e6c1e687bd19fe073425387a105aa0d0407481f703320c8c04d866f05b2078c2b8800d048a3b5c1838893070e33ca074c1cd094e051c77487a10d8207d4106800d01ea2cdc2be86630cae071407483bf06550d063d0849f0cde15f4189826300a503a61eb80e90eb60cac46e8b1506810f5e33f89d90d0a28f21a0c34113b228f41eb89be86831b1451589d7083e26f20e6c3410e461e840e643d1837a05c43618100819f0f443d1841d0682127c067866e87a309bc16a87a11ade1eb47298d3300190f361ff808886570cac4e143bf837a1b140b843b3918a09ba199c61704c62ac40a2800c865f0ccc0bd832f039d0446595811087631db412b8767049a02b43a781bf16ae0e9441b81dd039e09a4176885110de345c3e4817082e71a4416a8172872f082c0b942038d26081410143958b22118c726800c85432edc15084a68723118c41b40b18d0e02c2033c32100cd0b0e5f682c284c71854131401f80ba007a1c7c5af0ef5004e2d78012802b16bc00a40f78b5e03da1c6c5af09d50e262d784e680eb174403a43838b9201d21bdc5cd00e90de670c80748283050403a437789be01d21bac5c500e904ce0998074827304e403a413f827e01d21b9c61300e90dc6306807486df17ac03a436d8bd201d21b5c5e700e90d762f2807486b3138c03a43538c3a01d21a4c4e500e90cde26e807486631dac03a432d8ef201d208cc77500e9005e00b849d1cd102c636e80b08043008408c4051963601420e4c703039103be33b80ee8657124c0b740e78b1e039a16fc4550965019e3bb8066825f205409740bf880a02fa161cf4d058503e616f80f8832f1a440cb414d8d320532072c2dd01c90ca61a68382864f1ddc370410586b60412190c777130d0b062ff832884bb00740e541458ee6331a045c4550961010602085a9011608140208144820b03b4082415d80821a640ae41dd9d1209740ee42018b9601d20a2c1450d323abc0ae82c10be104161028eaf0642205424e88b3020a15f20bec5d300e90576102814502ba05f46fa8c3282eb03b441b8ebb08c608040ba81dd053a0a943a7881508b21afa0eec0ed06b60c7a001c00303b908ce0018232862f000c2e04315800619ea11ac00304690bce00183be801f000c00742e580063d22168c0030a0d02be00180ae828f000c0a342c98006122209ec00302790ac60018f44855b000c5724299800638a214ac00318850a2600183948503000c450427b80062ffa13bc00318e509c6001832c84df000c492426d80063782112c003044909a60018d3684c3000c4b341fb80060de20eac00306f5073e00189da8397000c49541bf800628ba0dec00314d506e60018376831f000c1ba417b800628220b8c00314e105be0018a7682a7000c51f414b80062932092c00313e5045e00189c08203000c53140fd80061a8a07cc0f516a1038e065836902f6159a067ceef1bee1eb2052c0ad02e102660a1809880cf1ae403386b681273bbc433408980062b7a039c003125628745358129024a052a035c0030fad017e69686ba80071f4c001401b8aea063c2bc40198d520ecc35340118ed223a2001c1cf0006022400c8011151227a2008c019039e000c0448a250f7201cc00889b70b56218c02f4011839e004407e87b900e601ac437869707560fcc07c833b08660aa43ab80cf10c627345e14019802203f43dc8073039e000c0448a2513a200644f4806b10de345c00d40198112073c00189d1002203f451283ab0f7201cc1f9891705d206fc51a8359136e0d1401e87cf1496075c15b861b0d060b94523843310e221bc439883d160e23345e58b17109a02940d78a4903aa006441780750bba092a044c7cf0112024c03a4089839602242cf8cb50eca3b4424085e519d2351c008816f0c1a2ea40fd83268127072c3dc80730b5e017c2cf81cf0efa1ee400884650d1207040e38b8312921dec0de8ada811303fc1344079837209da01fc27d10f60e72008c01100f200fa02fc757007d0046008808f01250046071859f0fa6045c3e7808900220d4c48e805e8023298443189d514520adc13080e313da2a4c47788cd1b26297c008810112663a9c690410194c2275451482b714be004449982ad16c10306472838907390226071859f0d122d1443180c102020b742328089038e07040a9838f129207cc191827b01e509a63e781ca84c3364c1ff411781c6)) (q (ReplayFast.packedGroup 6 0xb540df81790b12158c17f82fb02b234ac3d9878d049a079c03a83f3005e073a03fc007079e1bc4240833d0ad101a6034810102e21ecc12681bd02f21624069856308ba35f40e781f916d2076c038c15900c501a63d9824d033e05c401b8eff19d6073c0a986831792232c41e8071038a01a4379898b00fd082613d824c83fb0b540ed81e683f30f7475c41e783fa25ec18f822d031a0a5c21341b3865e0d8c0df41af9e7a10f2039c181052a0b8200cc257037a00dc35381cb003201cc1d48380834f0f541e2839d00260cb2048c0d301521a34576848108f6018c06581ff0121062e2eb8b9d1b850626127890f02d20dd43db41878b2a050205ac59508c602ac05a41778eee38bc0068373070503de3bb8359003e03da0abc1190d6e0c9c19b80628283118c28041398c2a069a099c72517d904b618b87c104ed0476031813906f503de1b5835906a60e0a072cc97070d03061e383c9070d02ae2ca81c6814b0cdc1c14055803a00de36083f5006e0f441df816f00aa052c05287b30bee1e4c1318095170623a45f58cb105a502963b6807f84ae1ecc12685f702e2098c2c4817908ca003467480ad041a1f340df807f024a0e9404a81cf0672330c68b40959e9a3cf4720407f81960b1c16c8245070d015601b83d107ea015424f8e0d07ea00dc1e88055093e01fc2a28591061e03b4021868b098901fe0e781bd07ea00dc1e883bf02de015424f8615010201fc2a881710d8e1b040a987b3049a067c04a80ab08ba029409280e501be03b408b803d018202ec05782a281cb18542be40a5814a15f2060c345018102960e7815301da045c01e8551015e037c22e87b305aa1f344c581bf068a0294703831301ca0c1c05682a281cb0b540038ea108f2070c07940a5868a0b5401e80ed01be117432881e303d61d4411780f306620c4c23c82a301ee3bc40318007014902ae0a981cf0aa205c40e586c10cb607142be80df01da045c01e80af0156049416a87cd1316078c0df825701e61d441a28071089e116c198883b1082132429888bb103e1ab410c8103047e09e204ac153039e18542a885fd012a196c0e281eb024a3aec2be8117015e037c01e80ab867e02ec67640958bf617f42ea817102a61a0c28a855103961174241844f1d76023c08b80af19a2095c2a98899113a220c42c8d0d091e21f4167812505aa07ac74c4055837a00dc0b886c70d920f441df816f07ea1b0404a8055092e02ac338848d0c8205c4720849d0cc6073c40a832306360b8407987cd037e075415b8e9d08ba0392055c153091a1544720849d0cae19540e78815038a117434182e1022e02bc68680a1110e082442180bb00e204941a681be814336640554055806e0efc0b787b307a22d8c01b83f5077e05bc3d9824d07a205c470681cf0f9a06fc02a82d505ba3aec0928257022e345c1d280a110e101561fa803707a20efc0b78095037a05c43d9824d033e38343e681bf02a6073c341855105c2045c057803d0ea20b8408b8345056e1ecc126830b03961db4198805504ae14c407a8219001a20c414581f910722104571881f16fa05dc1fe40558afa015419140c18f9a06fa055cf170639025601b83f5077e05bc3d981bd07a23cf404a866f10162f046838156812b05c436386c90d82125c1fd81bf052a095c1f5855102e2054c7a6849d039e205415b8683012a03d40768319062203cc0068117183e0a741a2812503860e940e280c0812b15441f583fb052a095c0b8848d02a63d3424e81cf0d0606fc15b8815006a190404a845d0156198c18f80e5176e165409283e30762372c2bb40e5864a073c0a981bf0aa2072c08b80af03aa00f468682e9110e2024421806d178a087411381af1c8d02ae7a681cf0cd204b47a0820b106e339414d8116812b054c0b881cf0d060adc246849d102a15440e5865b0caa0714331831f064a03041d283a9024a089c1a881e305a20bf408b8095015601c408e883b1082208444283851a1a08fc22f828e818310cc438883d10a62f141758117176e049203bc32d02820dea01bc7d50f920a6410d81330d0e018436083f50556102401b8c0305be119201bc7c90532086c34386c107ea1f54155807d08c61b041fa87d508121f2414c868704360aac099805d1bf6079c0f08d0f0e2605bc03b807d00f201fc6018bb9006e052c0e7812504d2071406080e5070613c412b40c18d820fd43ea84090f920a64343821b055604cc6fd81e71a1e1c4c0df816f00ee01f403c807f18062ee412681cf024a09a40e2818904ae0e3c1f98acd0402213c08e87f11a7500de03f81b3102a00dc3a880c1027602ac1008003071e0a5418e413b86f204ec1c740c186e6062c09680c1071d04ce36083f50faa1f2414c868704360aac03f807700fa01e4165871318062ee420481871c1a19ac5df83a711d206241c78373040204cc4cc8378831310541ce818b1cb9061e03f8bb90cca115440a8751031210540c3839c83130e3c1b98201026638940c4832285971a1c155807d11360b2c3a6863d08c90aae314889b1c6600342a488ab0e99086e3e4821b0531061e0c3832280ef1f2414c86c1196e1f2414c83f508121f5436082f905561a1c0118b53066a186460180f500ee2c2c241407797d2317c23c8295154a01da17cc6870e9e300c5a9833501ea1864232857d05be) (ReplayFast.packedGroup 6 0x1c4824089800e02220b1c0071dad01ae003806a82bb001c0b741598db205920a8c617171905261ae863f15e20dec10081191e6a2ee42b14019865a0062034c6930b3a15341f484d5008e2b447218628805315343488392801700a4096800b00d2036e18a84b705c901a601480690f82001c03480db025901a6003801d020205bc00581710da204940df8069152a04f44614029800e0074080816f001605c4368814b024a052401d85d70f0223b442f885300520c5417287c1037e054401881168053001c00e810102de002c0b886d10296052401d85d70f0223b430181251bc6191c014894d0f820a020a4c00b003a05c40a4831505ca098413b826d15a505462eb80bb05c6190c2ac4149800e0074080816f001605c4368814b024a05240df8281152a34fc476860310a6191401482ec829309dc00380db803a0404092814b001605c40a488ed0c0605bc368810117be036c3224149800e09340b786d11b8209dc003816f0da2383c3c1825707460cb420082dd0292364c1cc88ad037a08e445c8d308293001c0b780251b26073c56281bc8287177c15340bd8782178405e8b9a80171ef400e814b024a04040058e5504ee001c2ca816f020a03b40e78035026a2f442eb84f7037d04d61b8857680830d6c3ea804080171ef400e814b022e093409a81f517fa054c0928101105a002c0e74135803a00dc104801d022e052c0928023015e04d419d8404826b008c09280bb000e05bc0c58135059104de1b88a90826b0cb43c7412781ae04da091c3fb0141006e1cf8751093a006a087c2630b122e341af40078f9a001a086c1d3076e3022084c2db0ea103e61a781e900a62edc5a040f785aa0d3c31040dd8e32052405486b904fa016c22c837e800f1ecc00340db839e12dc09e40078f92001a039c2dd00e5006609f837306f5001e00c800701af1a2c0b340078032001c05fc277004f009c05f871d08c502fe01381b51645009e24b8d07004d01d60ea80a080d306fc19d827104d2045c03481ce800f0064003801d037e06f412681710202095c03a81250c46073c25b827a80eb0064003801d020209340df8257033e05c401b827b00ea073c3d888f480eb3ba4023805996ae3cf2023c4971741009e2318a90800f009c00c876d000e0df402382ad003a06fc0de81010392073a023c4970b222a4426a86990c32118c0e38579190a050c73b80f3053e37441d04007800e00641e782d70eda011c6168059088a0c0406b8109168501660238c2d079e0b5c3b683d7050a02fc0318f010a96143c06d8c5300261a640f74047931618b45484019803201643718007003a052c0b8824d037e1da4023890d04ae1a341f981cf056e01d409283a51a2e0ce44388ea910a607146918cf9022e0f8c2ca823280eb243434681cf0dc601d46d080f711ee18dc06e40f78ed238bc35b871b001a1af411c825707e60e8c1ee88ff1cbe05ec07c8325199e10ca03ac6e30ed233e474e87a501ee17f447b40478ed2001c60580751b42011c3c7828880eb1b8c3b486bd003e17f43a8838b11ed011e02386e30ed233e432a8c0504ea23945e686b90cc201d42fd863703260e2203ac6e319f2301409281bf039e0ce415b81c507723aa202cc01d0202001c0a582b102a606fc00c805904ae01d409283a5021a095c09283a517a6073a086c10d015e05d413b410d824a09dc0ba811701760cec6c440dd8ed21e4c31681f10ea101d600c87690799016600c801d181609dc3b4800705ba04c4093810d00b20c8403384630736043c74883d301ba01d4091413188260a5438d849f02c62e2a093c2dd0ed21bac48083e507360e6409881350d660954006849b0cce089461e80fc821b1c7438d80a1001a0b840ea80f5173d03de3a88c0505ea07b2023c6e301ee0db40238177066e3a4200cc01901d300740de40198032009a023c33106da1e4a00cc0e9021a011c381801d04f606fc01b815304ae049c1f981cf0d062f2446488c711a6208445d8ae30fde1aa45be8d17047608fc09282d50682182400c41278d1a3d3472082a506ad0436074800705ca011c00e81bf006e054c126825702960ac4080819f1afa19140e788ad116a2b8c45c87ed04f62df469e84c9020a02bc5e385b10662036e1b8836d0705035e67980d71895034e1d78150818b049c5fd409587de0aba047c2230c1501fe19d826e80eb136c35b40078f661f241f385f702f216242328563000e2a140c08455001a2054062820716120a7403a80e503c2070a03ac3e7000e17dc2c48563150a115440a8465030200340bc80c5040e2c2464f81dd19a603f47a0400782f217dc2c4856307ce11940038e5100ea33ac6748011102a18fc6e684630c2a083404a81d5063e0c6c2b981ae80eb05e41f3858908ca394400385f70ac61174056808f00ea01fc302801d037e09340b881250202045c12b833b074a0fcc1768855109e21445558ae310de1e64219872f0e62191203fc0db0ae901d600383e702f216242328e51011e17dc2b1845d015a0044172863f0c0a00740df824d02e20494080811704ae0cec1d283f305da2154427885115562b8c437879908661cbc322406986b60572003c01d000d0046284810c800f0f9c00885f704a60f9c0df81170f9201a400382c1037e0f9c08b87c900d206f4022807f02020f3c12b800702e2))) (q (q (ReplayFast.packedGroup 6 0x600b801d024a06fc000812d04d201fa000c01d003e052c0928003002e006c0bd815d037e0064126803b0bae3ce405d8117015a0a046ed88f30fde000400581710c2e020c2ca81450146073c0c78035056e134c08d401f8002007400c824d0ee6162430b87ab093a15d2000c00b003a006c0bd8019049a00ec0018171002e06fc092815d04ae00041f6886f1916073c099801f0296175c79c80bb0043028c08b401f803a095c00b81bf024a0574000886f000605c400d817b07da322c0e7800b01fe007400c824d02661a3400d801715fe16241318087038e00340dc804501e2390a005c01d003e095c00b81bf024a000c0b8815d0202211c0e7800b003600641268aff02a2162430b826306663af42ba80eb0cbe19940dc81d8803f00740ae8017037e049400181710202211c0e7800b0032093404c801d0032093401d815d000605c408086d1002e06fc00d817b0fbe04a40928a9511da214c47987ef174a034c140809511ce1fc406283ed021a2174301894d108e01444148833033604ac07d830c8037007400c824d00060a4400d800f042d006e00d801d0032093401d800302e2057400b8281037e04940e58257000221bc4648095003e052c6ed85d7017a23b447380c900ae214c3f880bb018a045c15d81cf056e0eb421d819b104e20a412c80210442148429186d31849007e00e801b0032093400b82170f420734131874f1942390403a401b803a000c0b8815d002e0a040df812502022a54476885305da02b400b801d037e000c0b8812502ba040454a88ed0c061b44005801b0b1218ca00dc00301b5006600180170f2a01aa00bc019025a007400d8077033a005a00dc003003a00640968325024a002c2c4826308ca0fec050800d05ba083412b874300cd005e00b81ce80331f0400e812502ba000c126827700f6067403b81cf022e012c00c814b0176006c1df81bd033e25341d1801f102e035c057401f88020b7408b815d026e0dc41968153015e055446b803d103204fc08180df1dbd006e16e819d003e009c00d842b01ea186401f401988020b7403b858904c600646c98465018200341068323005639942fa85f9048e0e341ce8365002639da025c01d04ee01ec03b8117033a073c0018171024a072c0ae842d04ae000440c8079029602f405d80c90592175c2ef86d5026e08840a980af105200f42de804a80f309dc03d8077000600740ae858900f202941df81790592069411a40a584c61624232800d041a0fec001842b0326341c40a832301e615cc1e5810f057a07ca03dc277000600741268171024a0574005810101b2162413186d108ca0fec006806704ae00940e7831503a22f7c69f88ad15560e8c45c88ef0f02175409d823904aa34c40de4067841a04040b8815d01de383c0e788ed045605341aa82bf1d16180c0de82e51d8500fe6fc80b6805716246c88ce902760944124401b82ba006c0a585d700ee100408b80af125202ec40b85550d82217c03388ed1ce600fa00dc7771b26162403d801a80330cb41ae858900f22fc400c401f86e20294030801f0dce0d241ac8169005502963bb837106d6029408e403f807e09540d140a38d1a00c43f980b480fb004431f407b8b2a06a407f826301ca030401a816902820174123807d073a004c00a8e7702b501e61b8800306ba043c6c84077833a049a039c18500f501261b8883680570cb41e3818907ca01da00cc0b91a49000e001812d0faa007409281bf028e0cec38b8391022d005e49681f70249000e3de8003003a09dc0ae8125049a0cd407a87d5037e0a0400b8019029600ac2eb8d81022d005e34381cb02ba19043948017026a062c12b857f0b12045c00083f3029602ec43780bd170e362401b84fd04d61a940244009882a0022015c61900fa1a1c72a8595034203ac05a857b0fe6337401a81b70226393c4bb816d030100663438b530dda03fc2c481c7005601f430c8465030e15dc02281b9031a061472180f100e6006403c81bb03c21d4473281f300c605e40b5813a80331a1c65b80190e9100ae3438589038e2d4c314800d1e822dcc5f2807301461d440bc802b014e1bdc37788eb03e5029e34388db12262f9465b874d03da0a0c31c813a80571a1c5a9800d122618a4015819101cd028e3438b5316e618a42c481c70146029c0f98d910aee18ac1a340198bf2242a00bc32d0d0e0dc45a9817d002e044409f801907be0dbc38786dd02ad0446343811107b505f634381af16a60dc409b832d17ca003409f801902fa0dbc1b58da10dee3c3a0d7c32d06ba16247378562831716540e0842f0269055658388bb0f021a9c2ea83d880e70f0c4728cbc80071ef400e8101024a072c0ae800b0aa209dc126858904c6008c23281530c52003410688b3102a1f540df828100e6095c00083f310de372421a82a9032a062c0e781d118fe2dfc33e8b7b043e215442783030dae17540aa8aab0fe2358c337874b0566192448c8d3b0ae61174178831f0ad606b4001418b80161624232862904c6003410688b300461a4c0828c19008a03cc11885771e660642039c2dd0b12098c0398465052a02840068be503a906063a2863e82770e746818d9081331574172403f8eee235c01f866f171622cc77281690131001e003813a82f3001c1c74177800e3c720bac00705e505be0038f0482cb) (ReplayFast.packedGroup 6 0x6c01b8abf0026016c755849501f9004e044800b003a001c08080350f8206fc01481cf006e0fac00d84170366075c1d1841b08321c643b7803b04fa083c35c80d702ee004a01bc035003602bc38c81128037006c003802901fa00d43b780368037001c044801d0016095c01a879502021b440148315039e1a943e081bf0a7a0eac54388ef11e623343f78b9915aa14ec28e817b007e045c1a2801b012a0bda01fc00b003a1c643b78679017200a40e787c1037e0adc2d4808d1d8a024c777800d07d6125429c84e1086e016c5e081950632030c08a4035806a1ddc06740358112002c00e8257049a040401481cf007e06fc1f983ab03ae06cc1a28035022d00fe00380bf009a09da01bc109005300dc3b78719005203041618455021900a601b80f10112002c00e8007020200dc38c876f007600a401f814b0bae1e04476860310be01040a982e5027a22c466485590afe036c0e280ad0f8204e40438617016a059402e81628083010401b403f806e1dbc30b87510b12044201bc03701ee09da01bc03704ee08145c5802a806f09dc25b80d501a206342158063000e12dc026402b803a0a5406840298016022400e86c10da202a40804023803a002c28881be803f0074044800b0202052c09e858a802f03cc109807080170ab4003c7bd04ee002c00b86870046037400f80b901ee022c003833501ea006430c817916d600ac1bc80790ded008e00b86870a9a39542c88497007e2c9200fc7bf002e1a1c02b8276802f1ef413b8089003a002c08080170faa00a401181530296175c3de801f0f02073c4768603010900a6044801d0faa06fc0058303000620b40e7802902a604f401a801d01120974080867d00161b5c0a580170bae1ca408b80db068a00f42a98531113205644418af4806b007404680e50262012a00bc03b04ee0074044825d001604dc09e8153002e036c08b803b0faa06fc080814b0e52010c01b801f039e0d1401e867d010a050c45a8aab103e2214477806d120e21ac027401f803a0354068807701ea080c14a4017803a00ec126804903e9002e0058687006a01fa005c7bd04ee00741da87d5001602bc00f82630b12119414a80df0c5200340d5820d1a0e38cc45983230ae6038c3a58eb101463992005c01d049a09ec00e81010016073c3ea801702a619f405c81bf04ae01442c48037001211742b1875102f20d72005c01f00d20114005401f8f7a022400e809100ca073c0808e5501a6007c07d815308ba23b401b867d0b9d024613b80650122043a032c69300ca02ac07340918f7e0362033c5910122119470d839480133b9c04440078d0e00d407b80af066a008c20a80f50012186406e875106462dac003834b016e042a00ac0af00ce029c05e8401018e025c08180eb107e366404f82cd0492096c226839d03060052045c0f70d0e1c3c0588d130116199a03fc58901be01fa075c061014a03aa089c8e3012502ee05780a7018e02f40818401107e00244c7839d0226101a005c6930b12071c06f80e3001607fc60c87470461007e05d8d2501f6007a07cc0af065a1d42000c0f900010426084800081ef03dc0004113834e0002088c1f10001043e11b80008137094c00040038006026a071c0e3000104361bf8000820f0da400041058686000204bc09700010196032800082070bbc00040fb98160002078c759000103be16c800081d732fc00040c381860002073c7eb00010396253800081bf0b1c00040dd954a000206dc2d10001035e5f38000815302a400040d595e60002069c8e10001034677480008197307c00040c99c0e0002063c2930001031663b800081832bb400040bd869a000205dc0d1000102e616a8000816f0bec00040b586120002057c2d70001029e1e28000814b07ac00040a383be000204fc1e3000102660f4800081230d3c000408d86a20002043c367000100a6360802907fd012e00082d50095020e00080750c2a0b5409b80fd00a60e5c04f407f8b120e1a03dc26300e901e60638000809732441508b57184603b4585804a80ef0ecc000407580020b54091407180023c5c194406780020d843104039800202a401c8066806300042ae803105a1013600082d5009a08ac07e406380020d3c1028af3020a22cc02281fd01e500ae0008687154a300c6d08687006a0dac65b8c0300320aac1b9802b0402018c23c800680cf000407b80a915da090c0b7850f08f6011403187eb01220a1c0fd405f80021dbc06e405780020d3416a8b5301aa0282029c001069a0b5418f8b010afa102c4a4405180021c3c2c48263058e119436f840d093a038c74d821500bd0136000834d072e035458080a101e61c6c1f0404b8002129c5db820b1656030c672404380020464474404180021c643b78ba109220dfa01fc69902cd00d66fd800080531534348870f011a32bc014891304e500ae1b583730805005e000803f05aa167401580350086065c00b81790ea1005e2ce854d0d220d740a4801706e62dca01fc001040a0d3c0b9403580021534348859d07d20b546b1814f0416005c065812f1cca1b7c13f808c8057000407f82d50d2201040688351072e24ba013c001069a014c026401f8baa0c12008c0010b122bfc07a8563058e00440ba401b87e2380200cc8e90001005e000859d020d002e00081e503b63994038400385d2)) (q (ReplayFast.packedGroup 5 0x1600e8019001e001c00282e5003e16243e08617022206fc3a8879b00110016003801d001e00640018089002e002c0148101092e001418a802d0aba135401887230e4a052c777800d0bae15f418288971c8623bc22e8bbd117e1602002c0130112002c00b8003001e007412e801900520404012814b0bae0c143d78de311da23bc27a84670c06233445f8de512662af469e828d04ce00540d884cd06fa0a44120817b109201bc125800501c2047c059809c802b000c04480190016004c00b801504ba007408080250296175c18288ed0c06379401488ef119a24cc13388bf157a0a346f184670f5e13d447988e70942095c173851b047e1504047888f02fe0482016c007008e0c52014c003001600740448019002e00a40a581010bae0c1447686031b6a054c015c033001d00a6003800f0e0200a400e801b037e1c0401280098016005c00c825d0026022400e800f02a6040419985890c2e095c08885750a7a002424e88ed08ba11ac23080e30c06158c0d68de51cca071412f82f10fbe05ec2328ee1041609140e14029862a08a4172402582a2003a00dc7c1001d006601d800e802b1e54007c277000e01ac00180070032006c00a800e8037004c044800b002e00740078101003606fc00c8029004a052c6e088ed0c0636d40338152804b007400d81bf003200a4012800e8053000c00e80070112097400b800b020209340cf81cf062a0adc788802f1ac223241fb83f907760ef445d802d1a790096131802a8037003c00c80250175006607c800f8006003c0bc8018801f000c0058013011200740038257017209340cf801b01ee073c01481bf150e003c3a84029803a095c00d8029017a02e403a835300a603b406580c901e602941bb836b040238940af8161012d00a60038003003a002c044801301ee073c126819f01fe054c3418029150e06fa014c0b9017a0314082806100fd006e0018089000e005c005801d04ae09340cf81010036052c01481bf0a7a23b44778603119a36d4788832b02a500a6001801d0026001c044800b002e097405e842d02960404126819f00ea0d4c02980ed026e054c172813d1b6a050c6f188ad155622bc2f088b911de23243548083196624cc11e82110571006e04480170016007400380030202095c126819f003606fc29e88ef119a3c440e780d1096e01640314017800603a2009c055000703ec005801d011200a40e78035037e0adc00180170ede095c10b817b03660332001c013002e1b04001805e806b1f0400bc277000e01ac00d80bd0172004c68280750196020438d8615093e014c22980170ca2032200dc0bd00f5004e0038029006a) (q (ReplayFast.packedGroup 3 0x5c009823f0d510036001800f000e00740098089001600ac0008009000a00e43e081cf082206fa000c0170112004c005801d0012300401580050e021c14383800d000205ec00d81bf0f0e073c346809907c22b0a000c00f0112002c00e88f30fde23b441e802b02a600141858027000207340df81cf01ca0eac15b8117004600f41a283f104c900360018013001e001c00e800b0112002401580050072073c006817b0f0e1f040df400d801e001405c81cd04c6162457f807f01421194189800d0332091407740098112006400e800f000e00ac00285d50bae052c04d85890f82185c57f801119d2158c083807300f9) (ReplayFast.packedGroup 2 0xf000603c400040038006001c00c80170016022400e802b02a600143388683039e00e406080990296117466e85d7112e15fc0e04001803a095c009800b002e022400c825d001e0074004802b02a6001460088ed11de217c46688bf000200340a58011003606fc5e482b5039e0b1409980208023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477650 : (runProg 6 (evenMask 217) (s2477650,get4 s2477650 0) p2477650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h58 h59 h105 h107 h112 h113 h115 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477650 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4068,Z929,Z929⟩,Z1561,Z2374⟩,⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),Z1736,Z2665⟩,⟨⟨Z550,Z3901,Z550,Z550⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2806⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1451 u25 25) u61 61),Z2237,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3439,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4089,Z978,Z978⟩,Z1581,(R u107 Z2421 107)⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),Z1799,Z2693⟩,⟨⟨Z586,Z3926,Z586,Z586⟩,(R Z1373 u123 123),(R u7 Z1974 7),Z2847⟩,⟨⟨(R u112 Z772 112),Z4010,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1480,(R u112 Z2262 112),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z187,Z3514,Z187,Z187⟩,⟨(R Z1025 u5 5),Z4111,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1620 128),Z2541⟩,⟨⟨Z446,Z3817,Z446,Z446⟩,Z1196,Z1848,Z2753⟩,⟨⟨Z625,Z3947,Z625,Z625⟩,Z1390,(R Z2033 u48 48),(R u128 Z2887 128)⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2305,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,(R u115 Z2627 115)⟩,⟨⟨Z486,Z3864,Z486,Z486⟩,(R u121 Z1258 121),Z1890,Z2783⟩,⟨⟨(R u70 Z667 70),Z3971,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1412,Z2161,(R u128 Z3097 128)⟩,⟨⟨Z878,Z4048,Z878,Z878⟩,Z1528,Z2348,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z937 115),Z4074,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1565,Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,Z1744,(R u115 Z2675 115)⟩,⟨⟨Z556,Z3907,Z556,Z556⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2814⟩,⟨⟨(R u71 Z726 71),Z3991,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1458,(R u112 (R u107 Z2250 107) 112),(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4095,Z992,Z992⟩,Z1585,(R u107 Z2427 107)⟩,⟨⟨(R u65 Z411 65),Z3756,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,Z1822,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z599,Z3932,Z599,Z599⟩,Z1377,(R u71 Z1993 71),Z2859⟩,⟨⟨(R u112 Z784 112),Z4014,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1484,(R u112 Z2267 112),Z3252⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4118,Z1034,Z1034⟩,(R u128 Z1629 128),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z454,Z3827,Z454,Z454⟩,Z1207,Z1852,Z2757⟩,⟨⟨(R Z632 u69 69),Z3952,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1394,(R u112 Z2045 112),(R u128 Z2899 128)⟩,⟨⟨Z849,Z4033,Z849,Z849⟩,Z1510,(R Z2323 u105 105),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3610,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),Z4158,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,Z1269,(R Z1901 u69 69),Z2787⟩,⟨⟨(R u70 Z674 70),Z3975,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,(R (R Z2168 u105 105) u122 122),(R u121 Z3136 121)⟩,⟨⟨Z886,Z4052,Z886,Z886⟩,Z1533,(R u112 Z2358 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4078,Z951,Z951⟩,Z1570,(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),(R u115 Z1775 115),(R u115 Z2679 115)⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1354,(R u70 Z1951 70),Z2835⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R u112 (R u107 Z2254 107) 112),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4100,Z1000,Z1000⟩,Z1601,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z425,Z3778,Z425,Z425⟩,Z1174,Z1826,Z2729⟩,⟨⟨Z609,Z3937,Z609,Z609⟩,Z1381,(R u71 Z2000 71),Z2866⟩,⟨⟨(R u1 Z798 1),Z4018,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2278,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3564,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,(R u1 Z1647 1),Z2583⟩,⟨⟨Z463,Z3831,Z463,Z463⟩,Z1214,(R Z1874 u5 5),Z2764⟩,⟨⟨(R u6 Z644 6),Z3956,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2117,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,Z1516,(R Z2327 u105 105),(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4162,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,Z2647⟩,⟨⟨(R u107 Z513 107),Z3878,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1294 u25 25) u58 58),(R u6 Z1912 6),Z2796⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,Z1421,(R u107 Z2205 107),(R u121 Z3143 121)⟩,⟨⟨Z896,Z4059,Z896,Z896⟩,Z1537,Z2362,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z974,Z4085,Z974,Z974⟩,Z1575,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u1 Z373 1),Z3712,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u107 Z1783 107),(R u115 Z2683 115)⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,Z1365,(R u7 Z1965 7),(R u115 Z2843 115)⟩,⟨⟨Z751,Z4006,Z751,Z751⟩,Z1476,(R u107 Z2258 107),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4106,Z1004,Z1004⟩,(R Z1612 u64 64),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z434,Z3801,Z434,Z434⟩,Z1184,Z1837,(R Z2748 u113 113)⟩,⟨⟨Z616,Z3943,Z616,Z616⟩,Z1386,Z2005,Z2882⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R (R Z2299 u41 41) u61 61),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,(R u121 Z1251 121),Z1881,Z2771⟩,⟨⟨(R u6 Z651 6),Z3965,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1408,(R (R Z2142 u41 41) u58 58),Z3052⟩,⟨⟨Z872,Z4044,Z872,Z872⟩,Z1520,Z2336,Z3317⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3627,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4166,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2661⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,Z1306,(R u6 Z1921 6),Z2802⟩,⟨⟨(R u7 Z697 7),Z3983,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1426,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u121 Z3150 121)⟩,⟨⟨(R Z924 u51 51),Z4063,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1544,(R u112 Z2368 112),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u115 Z931 115),Z4070,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1562,Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3656,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),Z1741,Z2666⟩,⟨⟨Z551,Z3902,Z551,Z551⟩,(R Z1318 u122 122),(R u70 Z1938 70),Z2808⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1453 u25 25) u61 61),Z2238,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3441,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4090,Z979,Z979⟩,Z1582,Z2422⟩,⟨⟨(R u65 Z402 65),Z3739,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),Z1810,Z2699⟩,⟨⟨Z587,Z3929,Z587,Z587⟩,(R Z1374 u123 123),(R u7 Z1978 7),(R u115 Z2849 115)⟩,⟨⟨(R u112 Z775 112),Z4011,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1481,Z2263,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z188,Z3515,Z188,Z188⟩,⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1623 128),Z2557⟩,⟨⟨Z450,Z3823,Z450,Z450⟩,Z1198,Z1849,Z2754⟩,⟨⟨(R Z627 u69 69),Z3948,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R Z2035 u48 48),(R u128 Z2890 128)⟩,⟨⟨(R Z840 u113 113),Z4030,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1502,Z2310,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4150,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,(R u115 Z2630 115)⟩,⟨⟨(R Z500 u43 43),Z3866,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1260 121),Z1892,Z2784⟩,⟨⟨(R u70 Z668 70),Z3972,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1413,(R (R Z2164 u105 105) u122 122),Z3098⟩,⟨⟨Z880,Z4049,Z880,Z880⟩,Z1529,(R Z2351 u48 48),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z939 115),Z4075,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1566,(R (R Z2407 u43 43) u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3668,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,Z1745,(R u115 Z2676 115)⟩,⟨⟨Z559,Z3908,Z559,Z559⟩,Z1322,(R u70 Z1947 70),Z2815⟩,⟨⟨(R u71 Z727 71),Z3992,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,(R u107 Z2251 107),(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3483,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,Z4097,Z995,Z995⟩,Z1586,(R u112 Z2463 112)⟩,⟨⟨(R Z417 u105 105),Z3763,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1167,Z1823,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,(R u71 Z1994 71),Z2860⟩,⟨⟨Z786,Z4015,Z786,Z786⟩,Z1485,(R u112 Z2268 112),Z3257⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3531,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4119,Z1035,Z1035⟩,(R u128 Z1632 128),(R Z2567 u58 58)⟩,⟨⟨Z457,Z3828,Z457,Z457⟩,Z1210,Z1860,Z2758⟩,⟨⟨Z633,Z3953,Z633,Z633⟩,Z1395,(R u112 Z2048 112),(R u128 Z2902 128)⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1512,(R Z2324 u105 105),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4159,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u107 Z507 107),Z3875,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1291 u25 25) u58 58),(R Z1902 u69 69),Z2788⟩,⟨⟨(R u70 Z676 70),Z3976,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z889,Z4054,Z889,Z889⟩,Z1534,(R u112 Z2359 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4079,Z952,Z952⟩,Z1571,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u107 Z1777 107),(R u115 Z2680 115)⟩,⟨⟨Z575,Z3914,Z575,Z575⟩,Z1356,Z1952,(R u115 Z2837 115)⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,Z1470,(R u112 (R u107 Z2255 107) 112),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4101,Z1001,Z1001⟩,(R Z1609 u64 64),(R u112 Z2470 112)⟩,⟨⟨Z428,Z3780,Z428,Z428⟩,Z1176,Z1827,Z2730⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,Z1382,(R u71 Z2002 71),Z2869⟩,⟨⟨(R u1 Z804 1),Z4019,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2280,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3566,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4133,Z1043,Z1043⟩,(R (R Z1661 u41 41) u49 49),Z2586⟩,⟨⟨Z466,Z3832,Z466,Z466⟩,Z1215,(R Z1875 u5 5),Z2767⟩,⟨⟨(R u6 Z647 6),Z3957,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1405,(R (R Z2138 u41 41) u58 58),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,Z1517,(R Z2328 u105 105),(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3617,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,Z4163,Z1079,Z1079⟩,Z1721,Z2658⟩,⟨⟨(R u107 Z516 107),Z3879,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1295 u58 58),(R u6 Z1914 6),Z2797⟩,⟨⟨(R u7 Z688 7),Z3980,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1422,(R u107 Z2214 107),(R u121 Z3144 121)⟩,⟨⟨Z897,Z4060,Z897,Z897⟩,Z1538,Z2365,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z975,Z4086,Z975,Z975⟩,Z1576,(R u112 Z2418 112)⟩,⟨⟨(R u1 Z379 1),Z3713,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R u115 Z1784 115),Z2687⟩,⟨⟨Z579,Z3921,Z579,Z579⟩,(R Z1370 u123 123),(R u7 Z1967 7),(R u115 Z2844 115)⟩,⟨⟨(R Z761 u48 48),Z4007,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1477,(R u107 Z2259 107),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3509,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,(R Z1613 u64 64),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z437,Z3803,Z437,Z437⟩,Z1186,Z1839,(R Z2749 u113 113)⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,Z1387,Z2011,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z826 65),Z4025,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1496,(R (R Z2301 u41 41) u61 61),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3572,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,(R u121 Z1252 121),Z1884,Z2776⟩,⟨⟨(R u6 Z653 6),Z3966,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1409,(R Z2143 u58 58),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,Z1523,Z2337,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,Z2662⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,Z1307,(R u6 Z1923 6),Z2803⟩,⟨⟨(R u7 Z700 7),Z3984,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1427,(R (R u107 Z2221 107) u123 123),Z3155⟩,⟨⟨Z925,Z4064,Z925,Z925⟩,Z1545,(R u112 Z2369 112),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 Z933 115),Z4072,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1563,Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3658,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),Z1742,Z2667⟩,⟨⟨Z552,Z3904,Z552,Z552⟩,(R Z1319 u122 122),(R u70 Z1940 70),Z2809⟩,⟨⟨(R u71 Z717 71),Z3989,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1454 u25 25) u61 61),Z2239,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,Z4091,Z986,Z986⟩,Z1583,Z2424⟩,⟨⟨(R u65 Z405 65),Z3746,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),Z1817,Z2700⟩,⟨⟨Z590,Z3930,Z590,Z590⟩,Z1375,(R u71 Z1988 71),(R u115 Z2850 115)⟩,⟨⟨Z777,Z4012,Z777,Z777⟩,Z1482,Z2265,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z189,Z3517,Z189,Z189⟩,⟨Z1031,Z4114,Z1031,Z1031⟩,(R u128 Z1626 128),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z451,Z3825,Z451,Z451⟩,Z1200,Z1850,Z2755⟩,⟨⟨(R Z628 u69 69),Z3949,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,(R u112 Z2042 112),(R u128 Z2893 128)⟩,⟨⟨Z845,Z4031,Z845,Z845⟩,Z1508,Z2311,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3596,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,(R u115 Z2639 115)⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u121 Z1261 121),Z1895,Z2785⟩,⟨⟨(R u70 Z670 70),Z3973,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1414,(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z882,Z4050,Z882,Z882⟩,Z1530,(R u112 Z2356 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3405,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z942 115),Z4076,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1567,(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),Z1746,(R u115 Z2677 115)⟩,⟨⟨Z563,Z3909,Z563,Z563⟩,(R Z1343 u25 25),(R u70 Z1949 70),(R Z2832 u51 51)⟩,⟨⟨(R u71 Z729 71),Z3993,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,(R u107 Z2252 107),(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3491,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4098,Z998,Z998⟩,Z1587,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,Z1170,Z1824,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3934,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R u71 Z1997 71),Z2862⟩,⟨⟨Z792,Z4016,Z792,Z792⟩,Z1486,Z2269,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,Z1634,Z2579⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,Z1212,Z1866,Z2760⟩,⟨⟨(R u6 Z641 6),Z3954,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1402,(R u112 Z2054 112),Z2908⟩,⟨⟨Z856,Z4035,Z856,Z856⟩,Z1513,(R Z2325 u105 105),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u107 Z510 107),Z3876,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1292 u25 25) u58 58),Z1905,Z2791⟩,⟨⟨(R u70 Z677 70),Z3977,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,(R u107 Z2201 107),(R u121 Z3138 121)⟩,⟨⟨Z892,Z4056,Z892,Z892⟩,Z1535,Z2360,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4081,Z972,Z972⟩,Z1572,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,(R u71 Z1142 71),(R u115 Z1778 115),(R u115 Z2681 115)⟩,⟨⟨Z576,Z3916,Z576,Z576⟩,Z1360,Z1958,(R u115 Z2838 115)⟩,⟨⟨Z739,Z4002,Z739,Z739⟩,Z1471,(R u112 (R u107 Z2256 107) 112),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4102,Z1002,Z1002⟩,(R Z1610 u64 64),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,Z1178,Z1828,Z2735⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,Z1384,(R u71 Z2003 71),(R Z2880 u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4020,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1491,Z2291,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3568,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z468,Z3854,Z468,Z468⟩,(R u121 Z1246 121),Z1879,Z2768⟩,⟨⟨(R u6 Z648 6),Z3958,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1406,(R (R Z2140 u41 41) u58 58),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z868,Z4041,Z868,Z868⟩,Z1518,Z2329,(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4164,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2659⟩,⟨⟨(R u107 Z519 107),Z3880,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1300,(R u6 Z1918 6),Z2800⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1423,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u121 Z3148 121)⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1541,(R u112 Z2366 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3436,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z4087,Z976,Z976⟩,Z1578,(R u107 Z2419 107)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3715,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u71 Z1150 71),(R u115 (R u107 Z1786 107) 115),Z2688⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,(R Z1371 u123 123),(R u7 Z1968 7),(R u115 Z2845 115)⟩,⟨⟨(R Z763 u48 48),Z4008,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1478,(R u112 Z2260 112),(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨Z1019,Z4109,Z1019,Z1019⟩,Z1614,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,Z1191,Z1846,(R Z2751 u113 113)⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,Z1388,Z2017,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4027,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R (R Z2302 u41 41) u61 61),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),Z4139,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R Z2593 u122 122)⟩,⟨⟨Z473,Z3862,Z473,Z473⟩,(R u121 Z1255 121),Z1886,Z2780⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,Z2154,(R u128 Z3095 128)⟩,⟨⟨Z875,Z4046,Z875,Z875⟩,Z1525,Z2339,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1730,Z2663⟩,⟨⟨Z540,Z3896,Z540,Z540⟩,Z1309,(R u6 Z1924 6),Z2804⟩,⟨⟨(R u7 Z701 7),Z3985,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3158⟩,⟨⟨Z926,Z4065,Z926,Z926⟩,Z1547,(R u112 Z2371 112),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4073,Z935,Z935⟩,Z1564,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3660,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),Z1743,(R u115 Z2674 115)⟩,⟨⟨Z553,Z3906,Z553,Z553⟩,(R Z1320 u122 122),(R u70 Z1941 70),Z2810⟩,⟨⟨(R u71 Z723 71),Z3990,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2243,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4093,Z990,Z990⟩,Z1584,(R u107 Z2425 107)⟩,⟨⟨(R u65 Z408 65),Z3754,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,Z1820,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z596,Z3931,Z596,Z596⟩,Z1376,(R u71 Z1991 71),Z2856⟩,⟨⟨(R u112 Z781 112),Z4013,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1483,(R u112 Z2266 112),Z3251⟩⟩,⟨⟨⟨Z190,Z3519,Z190,Z190⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,(R u128 Z1628 128),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z453,Z3826,Z453,Z453⟩,Z1202,Z1851,Z2756⟩,⟨⟨(R Z630 u69 69),Z3950,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1393,Z2043,(R u128 Z2894 128)⟩,⟨⟨Z847,Z4032,Z847,Z847⟩,Z1509,Z2318,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u107 Z504 107),Z3873,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1263,(R Z1900 u69 69),Z2786⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R (R Z2167 u105 105) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z884,Z4051,Z884,Z884⟩,Z1531,(R u112 Z2357 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4077,Z945,Z945⟩,Z1569,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R (R Z1772 u43 43) u51 51),(R u115 Z2678 115)⟩,⟨⟨Z569,Z3910,Z569,Z569⟩,Z1351,(R u70 Z1950 70),(R u115 Z2833 115)⟩,⟨⟨(R u71 Z730 71),Z3994,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R u107 Z2253 107),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3495,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z4099,Z999,Z999⟩,Z1589,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z424,Z3776,Z424,Z424⟩,Z1172,Z1825,Z2728⟩,⟨⟨Z607,Z3936,Z607,Z607⟩,Z1380,(R u71 Z1999 71),Z2863⟩,⟨⟨(R u1 Z795 1),Z4017,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2276,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3563,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,Z1640,Z2580⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,Z1213,Z1869,Z2762⟩,⟨⟨(R u6 Z642 6),Z3955,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1403,Z2060,(R u121 Z2941 121)⟩,⟨⟨Z858,Z4036,Z858,Z858⟩,Z1514,Z2326,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4161,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,(R (R Z1293 u25 25) u58 58),(R u6 Z1909 6),Z2792⟩,⟨⟨(R u70 Z679 70),Z3978,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,(R u107 Z2203 107),(R u121 Z3142 121)⟩,⟨⟨Z894,Z4058,Z894,Z894⟩,Z1536,Z2361,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z4083,Z973,Z973⟩,Z1573,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u115 (R u107 Z1780 107) 115),(R u115 Z2682 115)⟩,⟨⟨Z577,Z3917,Z577,Z577⟩,Z1362,(R u7 Z1962 7),(R u115 Z2839 115)⟩,⟨⟨Z745,Z4005,Z745,Z745⟩,Z1475,(R u107 Z2257 107),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,Z4104,Z1003,Z1003⟩,(R Z1611 u64 64),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,Z1181,Z1833,(R Z2747 u113 113)⟩,⟨⟨Z613,Z3942,Z613,Z613⟩,Z1385,(R u71 Z2004 71),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R (R Z2297 u41 41) u61 61),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z4136,Z1048,Z1048⟩,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R u121 Z1249 121),Z1880,Z2770⟩,⟨⟨(R u6 Z650 6),Z3962,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,(R (R Z2141 u41 41) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z870,Z4043,Z870,Z870⟩,Z1519,Z2335,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2660⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,Z1303,(R u6 Z1920 6),Z2801⟩,⟨⟨(R u7 Z695 7),Z3982,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1424,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u121 Z3149 121)⟩,⟨⟨(R Z921 u51 51),Z4062,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1543,(R u112 Z2367 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3437,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z4088,Z977,Z977⟩,Z1579,(R u107 Z2420 107)⟩,⟨⟨(R u65 Z396 65),Z3733,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u115 (R u107 Z1789 107) 115),Z2691⟩,⟨⟨Z584,Z3925,Z584,Z584⟩,(R Z1372 u123 123),(R u7 Z1973 7),Z2846⟩,⟨⟨Z768,Z4009,Z768,Z768⟩,Z1479,(R u112 Z2261 112),(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z1022,Z4110,Z1022,Z1022⟩,(R u128 Z1617 128),(R u112 Z2483 112)⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,Z1194,Z1847,(R Z2752 u113 113)⟩,⟨⟨Z622,Z3946,Z622,Z622⟩,Z1389,Z2023,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z832 65),Z4028,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,Z2304,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1695,(R u115 Z2626 115)⟩,⟨⟨Z474,Z3863,Z474,Z474⟩,(R u121 Z1257 121),Z1889,Z2782⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,Z2158,(R u128 Z3096 128)⟩,⟨⟨Z876,Z4047,Z876,Z876⟩,Z1526,Z2346,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3653,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1733,Z2664⟩,⟨⟨Z545,Z3898,Z545,Z545⟩,Z1312,(R u6 Z1925 6),Z2805⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u25 25) u61 61),Z2223,Z3178⟩,⟨⟨(R u115 Z928 115),Z4066,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1555,Z2372,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477650 ok2477650)
