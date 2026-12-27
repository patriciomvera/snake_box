import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2343581 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114800375) (lf 286725) (lf 286725)) (node (lf 12684992677) (lf 15301640197) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 663569) (lf 8389599297) (lf 663569) (lf 663569)) (node (lf 11363446580124630417428) (lf 98967321215016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 9076843046387410583718)) (node (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 139650862661696) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 131407411962027)) (node (node (lf 6715398561535624495238) (lf 3408231) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 122610245066907) (lf 132507192090799))) (node (node (node (lf 303109) (lf 136905708208312) (lf 303109) (lf 303109)) (node (lf 11745452199) (lf 11275395112) (lf 11745452199) (lf 11745452199)) (lf 1035937878814244998) (lf 57731139018789)) (node (node (lf 99516339626131) (lf 3326211) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 102266661453876) (lf 105015777091751) (lf 105015777091751)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 12013838499) (lf 3178821) (lf 12013838499) (lf 12013838499)) (node (lf 35738221977645) (lf 131955623329876) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573217428) (lf 68726792478797)) (node (node (lf 97318121824421) (lf 3473779) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171377) (lf 68725718605901) (lf 9372026984762365821102))) (node (node (node (lf 237573) (lf 14020088513050138345532) (lf 237573) (lf 237573)) (node (lf 132503030849709) (lf 11274616849) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 14228570196) (lf 4362543145) (lf 4362543145)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 95119098552483) (lf 3342673) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472885) (lf 16643981408) (lf 139101174472885) (lf 139101174472885)) (lf 729161) (lf 139104127639757)) (node (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 995415378645057692) (lf 132506789224625))) (node (node (node (lf 647215) (lf 140204243271870) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 786449) (lf 12282405043) (lf 12282405043)) (lf 12175328513094859710530) (lf 131407277777123)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (node (lf 1116998273120780456) (lf 126456320278586) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1080978823225868432) (lf 9150666052579047833768)) (node (node (lf 25841275035683) (lf 3473755) (lf 25841275035683) (lf 25841275035683)) (node (lf 106115691405487) (lf 138554169589866) (lf 106115691405487) (lf 106115691405487)) (lf 136354006204616) (lf 62129856929895)) (node (node (lf 837765199746654370) (lf 12080021509) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 139652943790238) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 17114783927) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 15704342533) (lf 1433647) (lf 1433647)) (lf 4899528771) (lf 15369789635)) (node (node (lf 1712273) (lf 8121098337) (lf 1712273) (lf 1712273)) (node (lf 101716973740181) (lf 109962437656616) (lf 101716973740181) (lf 101716973740181)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 106113677910173) (lf 3359035) (lf 106113677910173) (lf 106113677910173)) (node (lf 102816351084699) (lf 125357748158536) (lf 102816351084699) (lf 102816351084699)) (lf 12544200349672429617172) (lf 1071986469458690218)) (node (node (lf 8486322024707295297670) (lf 3359083) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 999920078253867162) (lf 140203907735759))) (node (node (node (lf 1351813) (lf 8389615723) (lf 1351813) (lf 1351813)) (node (lf 16040452263) (lf 12886007872) (lf 16040452263) (lf 16040452263)) (lf 57729259970569) (lf 13134550210374361710628)) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 119858847760436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 15235080355) (lf 3342663) (lf 15235080355) (lf 15235080355)) (node (lf 95509714830349899919622172) (lf 14630518874) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 778323) (lf 62129722662957)) (node (node (lf 128104984289447) (lf 3375481) (lf 128104984289447) (lf 128104984289447)) (lf 869299194305118368) (lf 53332555767837) (lf 7584211053))) (node (node (node (lf 1286289) (lf 16980345020) (lf 1286289) (lf 1286289)) (node (lf 106114751766697) (lf 1490961) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013001) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719541) (lf 15436529766) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 132506789388457)) (node (node (lf 125905692565667) (lf 3473749) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971869) (lf 128658162139236) (lf 139100905971869) (lf 139100905971869)) (lf 6510288981) (lf 132507057823917)) (node (node (lf 58827831861283) (lf 3441023) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 1826911) (lf 1085498367919390896))) (node (node (node (lf 1695889) (lf 8523849849) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 15435874321) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 131407277777095)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (node (lf 33539064422427) (lf 138550948364346) (lf 33539064422427) (lf 33539064422427)) (lf 745555) (lf 59930565173323)) (node (node (lf 1324114368224616482) (lf 3408225) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 106115691372703) (lf 139654083887216) (lf 106115691372703) (lf 106115691372703)) (lf 51133398212635) (lf 62129856897071)) (node (node (lf 1417261) (lf 12482723845) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 6510321745) (lf 2023603)))) (node (node (node (node (lf 1597575) (lf 8121032761) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 6912811079) (lf 15504007331)) (node (node (lf 12013756563) (lf 14167666970339759226944) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 125355600674856) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 66528037642343)) (node (node (lf 1335331) (lf 3178813) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 136352864600136) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330785989) (lf 1941613)) (node (node (lf 57727112241161) (lf 3285391) (lf 57727112241161) (lf 57727112241161)) (lf 4362592289) (lf 1810525) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 8523833435) (lf 1630343) (lf 1630343)) (node (lf 35737416622121) (lf 1106016) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485861384) (lf 128108474425541)) (node (node (lf 466977) (lf 3227913) (lf 466977) (lf 466977)) (node (lf 1107989974220161190) (lf 128654940913716) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 100949364644900102929465414) (lf 132506789404901)) (node (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (lf 6510288981) (lf 68726792429613)) (node (node (lf 128104984289445) (lf 3506553) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 121510733455565) (lf 62129722499121))) (node (node (node (lf 1417349) (lf 8523735135) (lf 1417349) (lf 1417349)) (node (lf 7084346957107568115856) (lf 12885426193) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 61029942616103)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184567) (lf 16912924796) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192777) (lf 136905372803273)) (node (node (lf 125906229469349) (lf 3408215) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769417) (lf 139104127590573)) (node (node (lf 129204361732267) (lf 1105925) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 6510338127) (lf 974947))) (node (node (node (lf 1433759) (lf 8523817073) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 16107044881) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94905178124558541550665770) (lf 119859653066816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14295916739) (lf 109412288176133265261609002)) (node (node (lf 127004935774371) (lf 3514795) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 104576584825607806998102042) (lf 69826438324303)) (node (node (lf 90673421238059478307651620) (lf 13422362629) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840311491) (lf 1859683) (lf 135255098540210)))) (node (node (node (node (lf 873787397950718084) (lf 136905775325369) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879702699) (lf 17046683653) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 1876069)) (node (node (lf 3557007381) (lf 3219847) (lf 3557007381) (lf 3557007381)) (node (lf 846776247694688404) (lf 136350717116456) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 3422871587) (lf 3473729) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 14227865684) (lf 68723839311931) (lf 68723839311931)) (lf 121510599237781) (lf 62129722712109)) (node (node (lf 89464347790445215167578120) (lf 3482023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96716463925156082222497824) (lf 53332555816989) (lf 140203773452463))) (node (node (node (lf 900799099506311300) (lf 8255135803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446953) (lf 16107233392) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 139650057355316) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 136905372803303)) (node (node (lf 29140078370853) (lf 3260747) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 15301640288) (lf 139100906021037) (lf 139100906021037)) (lf 6510288969) (lf 132507057873069)) (node (node (lf 8560118009301034123428) (lf 3391869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 139103053766813) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 140204310388927) (lf 1679533) (lf 1679533)) (node (lf 1466419) (lf 14227767313) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 108203214782563847118798886)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280873) (lf 116560715481146) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595529) (lf 9150666052579048063176)) (node (node (lf 8412526037914533249156) (lf 3539287) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244527) (lf 138553901154406) (lf 35738356244527) (lf 35738356244527)) (lf 14564360392) (lf 9298240007368015970476)) (node (node (lf 102816082649251) (lf 1089553) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 140202699612367) (lf 1007699))) (node (node (node (lf 1187857) (lf 8523751489) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 16912449553) (lf 31339638464533) (lf 31339638464533)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 128655746220096) (lf 105016045559979) (lf 105016045559979)) (lf 981901281160872082) (lf 131407546245291)) (node (node (lf 100617059360931) (lf 3457381) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 121510733439179) (lf 110621361578709332299202606)) (node (node (lf 15906218155) (lf 14630469637) (lf 15906218155) (lf 15906218155)) (lf 125908377215173) (lf 6778806307) (lf 991351))))) (node (node (node (node (node (lf 548869) (lf 16712130791) (lf 548869) (lf 548869)) (node (lf 15906218149) (lf 15301910628) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 1187977) (lf 8389533793) (lf 1187977) (lf 1187977)) (node (lf 11363464594523139899412) (lf 12215189544) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 9076870068535266164902)) (node (node (lf 4362346525) (lf 3473717) (lf 4362346525) (lf 4362346525)) (node (lf 105015911276715) (lf 116561655005256) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429731908) (lf 131407411765419)) (node (node (lf 8486285992611741450374) (lf 3424615) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 122610245001371) (lf 140203907735783))) (node (node (node (lf 565253) (lf 1121531562716496056) (lf 565253) (lf 565253)) (node (lf 12819226795) (lf 12080701492) (lf 12819226795) (lf 12819226795)) (lf 1035941177416278150) (lf 59930162274341)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 105565196386356) (lf 105015642841255) (lf 105015642841255)) (lf 1695823) (lf 66527500738633)) (node (node (lf 15235063971) (lf 3195205) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977629) (lf 136353669906516) (lf 35738221977629) (lf 35738221977629)) (lf 972894631594852500) (lf 68726792478765)) (node (node (lf 101716168335525) (lf 3506547) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 68725718605853) (lf 9372026984762097385646))) (node (node (node (lf 368645) (lf 139104127525053) (lf 368645) (lf 368645)) (node (lf 106114751783081) (lf 11275477032) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 1062977070778040484)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023593) (lf 14631223386) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 99517145063587) (lf 3375445) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472877) (lf 16912449632) (lf 139101174472877) (lf 139101174472877)) (lf 991321) (lf 139104127639725)) (node (node (lf 1400875) (lf 3359103) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 1135028616763703452) (lf 1085498367919587536))) (node (node (node (lf 148439304618000) (lf 140204243140798) (lf 148439304618000) (lf 148439304618000)) (node (lf 12550840499) (lf 1187936) (lf 12550840499) (lf 12550840499)) (lf 12175328519691929477186) (lf 128108608643271)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120764072) (lf 128655343566906) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1728595) (lf 1925227)) (node (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405471) (lf 139653681234026) (lf 106115691405471) (lf 106115691405471)) (lf 1794139) (lf 69826572574827)) (node (node (lf 1053937981860438178) (lf 12080685108) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 139652943691934) (lf 13651140118577370775602)))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 15704563818) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 15369789603)) (node (node (lf 10403094675) (lf 8121098305) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 116559507521576) (lf 103915996995733) (lf 103915996995733)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 88521290514576) (lf 3391803) (lf 88521290514576) (lf 88521290514576)) (node (lf 855787295844221098) (lf 126457259802696) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237843) (lf 1071986469458493610)) (node (node (lf 1384489) (lf 3391851) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 999920078253801626) (lf 140203907735727))) (node (node (node (lf 1613957) (lf 8389615707) (lf 1613957) (lf 1613957)) (node (lf 16040583343) (lf 13422878792) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877828) (lf 13134568224772871192612)) (node (node (lf 954848892909928580) (lf 3514795) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974287311026) (lf 12080382004) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 12013887651) (lf 3375433) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187765) (lf 125358956118106) (lf 106115557187765) (lf 106115557187765)) (lf 974919) (lf 68727060930637)) (node (node (lf 101716168335497) (lf 3408249) (lf 101716168335497) (lf 101716168335497)) (lf 869299194305052832) (lf 68725987057693) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 132503030833321) (lf 1491089) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 120409073901723) (lf 3473689) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974313) (lf 15704965226) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 125906229436579) (lf 3490133) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 131956697071716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426865737) (lf 139104396091597)) (node (node (lf 10994520702001000833058) (lf 3473791) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 6510338139) (lf 1085498367650955440))) (node (node (node (lf 1302663) (lf 8523849841) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 15436226662) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 139650460008506) (lf 34638576050203) (lf 34638576050203)) (lf 680003) (lf 59930565173291)) (node (node (lf 1324114368627269666) (lf 3440993) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 140200686117047) (lf 138555109113976) (lf 140200686117047) (lf 140200686117047)) (lf 104576584825608357357961290) (lf 69826438324327)) (node (node (lf 3020251173) (lf 12483338298) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 53332555735073) (lf 1859795)))) (node (node (node (node (lf 1335443) (lf 13872496543862660726840) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 16644087928) (lf 4228243495) (lf 4228243495)) (lf 6912794691) (lf 15772442819)) (node (node (lf 14161240211) (lf 3162371) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 126455112319016) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 62129454243913)) (node (node (lf 2617548835) (lf 3277117) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 138551887888456) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330785941) (lf 62129722712165)) (node (node (lf 26940786647049) (lf 3342703) (lf 26940786647049) (lf 26940786647049)) (lf 35738221944865) (lf 53332555817045) (lf 140203773485263))) (node (node (node (lf 4899282953) (lf 8523833403) (lf 4899282953) (lf 4899282953)) (node (lf 62125695688745) (lf 15301927012) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 128108474425509)) (node (node (lf 729121) (lf 3178765) (lf 729121) (lf 729121)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 136904835916005)) (node (node (lf 29139809902627) (lf 3539273) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 136354072559706) (lf 103916399665325) (lf 103916399665325)) (lf 5973385289) (lf 132507057873125)) (node (node (lf 128105521160357) (lf 3187075) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 139103053766869) (lf 111225344864161882050265136))) (node (node (node (lf 1679493) (lf 8523604031) (lf 1679493) (lf 1679493)) (node (lf 8855234388183685070992) (lf 12886089792) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769480) (lf 65427989127207)) (node (node (lf 981886983952629915) (lf 3195163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614297257) (lf 17047142526) (lf 136901614297257) (lf 136901614297257)) (lf 101553901283135817486237712) (lf 136905372803241)) (node (node (lf 125906229502117) (lf 3424599) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 128658296356966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510288969) (lf 9298240007368016167116)) (node (node (lf 102815948431523) (lf 1106053) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 8523620447) (lf 974931))) (node (node (node (lf 1695903) (lf 8523817057) (lf 1695903) (lf 1695903)) (node (lf 6863008549520194945170) (lf 16107315312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 131407143526599)) (node (node (lf 10805829787) (lf 3195179) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550665754) (lf 12885688384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14295916691) (lf 109412288167125515646877738)) (node (node (lf 100617059377319) (lf 3375461) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 122610379350227) (lf 69826438324271)) (node (node (lf 11879686315) (lf 13422862408) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 6913040483) (lf 2023543)))) (node (node (node (node (lf 1089541) (lf 136904835801273) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 17046741118) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 59930162520133)) (node (node (lf 5704491029) (lf 3227907) (lf 5704491029) (lf 5704491029)) (node (lf 846777897163456660) (lf 138549740404776) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 87650737709102135901454371) (lf 3522881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 125358553464916) (lf 33539064504365) (lf 33539064504365)) (lf 119311307415701) (lf 68726792478821)) (node (node (lf 89464347826474012186542088) (lf 3359091) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421881) (lf 51133398294605) (lf 9372026984762366017742))) (node (node (node (lf 237585) (lf 2072701) (lf 237585) (lf 237585)) (node (lf 91882494649641645491191824) (lf 16644104312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3293453) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 12483739706) (lf 3825639465) (lf 3825639465)) (lf 13893198023) (lf 132506789404873)) (node (node (lf 55528357437477) (lf 3359055) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 15435874400) (lf 139100906021021) (lf 139100906021021)) (lf 8120967257) (lf 139104127639781)) (node (node (lf 8560081976655523119240) (lf 3416479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 139103053717709) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 140204310257855) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959857203) (lf 14228267092) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 108202919607636519910162470)) (node (node (lf 6241361941) (lf 3359011) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184553) (lf 119859250413626) (lf 136902151184553) (lf 136902151184553)) (lf 132505178579145) (lf 9150666052579048063144)) (node (node (lf 8412526040113556504708) (lf 3359067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (lf 16644776148) (lf 9298226494919463764140)) (node (node (lf 129204361715875) (lf 1187973) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 140202699612319) (lf 1007667))) (node (node (node (lf 139273) (lf 8523620417) (lf 139273) (lf 139273)) (node (lf 93089501971846011145191444) (lf 16912621692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1053962173398221003) (lf 9076870068535266394310)) (node (node (lf 14966579355) (lf 3309873) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 131954281152576) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 130307900334251)) (node (node (lf 127005338427555) (lf 3506533) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 121510733439131) (lf 132507192090855)) (node (node (lf 11879686309) (lf 14630821978) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 7181492323) (lf 8523800679))))) (node (node (node (node (node (lf 141841429446660) (lf 16712130743) (lf 141841429446660) (lf 141841429446660)) (node (lf 15906349229) (lf 15435874309) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 15504023779)) (node (node (lf 1319057) (lf 8389533761) (lf 1319057) (lf 1319057)) (node (lf 11363464596172608667668) (lf 102265856147496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 9076870067985174806694)) (node (node (lf 6510092321) (lf 3506485) (lf 6510092321) (lf 6510092321)) (node (lf 105015911276699) (lf 119860189937736) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 129207851638955)) (node (node (lf 8486322021408760414342) (lf 3457383) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 999920078253867210) (lf 132507192058063))) (node (node (node (lf 1122437) (lf 136904768684216) (lf 1122437) (lf 1122437)) (node (lf 16040452267) (lf 1491079) (lf 16040452267) (lf 16040452267)) (lf 1035941177349128326) (lf 13134568226422340206660)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 109963242962996) (lf 135802505322663) (lf 135802505322663)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 11476983971) (lf 3342661) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (lf 990909030104334484) (lf 68727060930661)) (node (node (lf 92919941079177) (lf 3539315) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 53332555767885) (lf 9372022478413690945710))) (node (node (node (lf 630789) (lf 16980476124) (lf 630789) (lf 630789)) (node (lf 132503030849705) (lf 12080021521) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 1491040) (lf 8120705081) (lf 8120705081)) (lf 16040845519) (lf 136905372803301)) (node (node (lf 125905424130211) (lf 3391829) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472861) (lf 17046683744) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332425) (lf 139104396091621)) (node (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 1135028616763637916) (lf 1085498367919587504))) (node (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 15301640209) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (lf 696403) (lf 61030211084363)) (node (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117051) (lf 136355548954736) (lf 140200686117051) (lf 140200686117051)) (lf 51133398278219) (lf 69826572574823)) (node (node (lf 1053944579064430763) (lf 1490949) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 6510338081) (lf 2023651)))) (node (node (node (node (lf 1204359) (lf 1144050661371723958) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 16107044869) (lf 3288719399) (lf 3288719399)) (lf 5302198343) (lf 15772475619)) (node (node (lf 12013707411) (lf 8120967233) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 119858042454056) (lf 99517816152213) (lf 99517816152213)) (lf 14027432139) (lf 57731273498697)) (node (node (lf 105563922088080) (lf 3440955) (lf 105563922088080) (lf 105563922088080)) (node (lf 855787295844221082) (lf 128656283091016) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530437) (lf 1062978719843958954)) (node (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 35738356162593) (lf 990912328639266970) (lf 140203773485287))) (node (node (node (lf 1122439) (lf 8389615675) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 14228185172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527523827993837576) (lf 13134568226422339960868)) (node (node (lf 954862087049461892) (lf 3547567) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675685277862) (lf 125356405981236) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 7449731143) (lf 62129453998121)) (node (node (lf 15235113123) (lf 3408201) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187757) (lf 126458467762266) (lf 106115557187757) (lf 106115557187757)) (lf 12618104422856315781190) (lf 68727060930605)) (node (node (lf 128105521160359) (lf 3449251) (lf 128105521160359) (lf 128105521160359)) (lf 869299194036617376) (lf 68725718556701) (lf 7584210993))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 132504104607917) (lf 12482723857) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 57731273482279)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 16107618416) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192783) (lf 136904835899561)) (node (node (lf 99517413531813) (lf 3539285) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 136354743648356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 5973385289) (lf 139104396091565)) (node (node (lf 10994736874783114616866) (lf 3506559) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 53332690034767) (lf 1085497268139327664))) (node (node (node (lf 1433735) (lf 8523849825) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 15704342545) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 135805324288199)) (node (node (lf 14832345237) (lf 3506473) (lf 14832345237) (lf 14832345237)) (node (lf 32439015923739) (lf 109964048269376) (lf 32439015923739) (lf 32439015923739)) (lf 6107586627) (lf 58830516477995)) (node (node (lf 96218610196643) (lf 3473761) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117039) (lf 139654620758136) (lf 140200686117039) (lf 140200686117039)) (lf 104576584825608357357961242) (lf 61030076833871)) (node (node (lf 7315234859) (lf 12885426181) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 6510223393) (lf 1859763)))) (node (node (node (node (lf 1597587) (lf 136905775456473) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 16912449541) (lf 7449468967) (lf 7449468967)) (lf 6912860231) (lf 15772442787)) (node (node (lf 945853788618653843) (lf 3187075) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 846777897163571348) (lf 128654135607336) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 62129454243881)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 139651399532616) (lf 1548349) (lf 1548349)) (lf 117112149942421) (lf 68727060930667)) (node (node (lf 89462576903014139050622984) (lf 3408241) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4362575905) (lf 53332555817037) (lf 140203773485231))) (node (node (node (lf 9740205152083120300036) (lf 8255266907) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737416605737) (lf 15436144742) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 130307497681093)) (node (node (lf 729145) (lf 3195149) (lf 729145) (lf 729145)) (node (lf 35737953542185) (lf 136351522422836) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 55528088969251) (lf 3162443) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 8120901717) (lf 139104396091627)) (node (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 121510733455517) (lf 132507192107241))) (node (node (node (lf 1417373) (lf 115457101795695841518534718) (lf 1417373) (lf 1417373)) (node (lf 8855301943827497320592) (lf 13422362641) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443753096) (lf 57731273252903)) (node (node (lf 981886983818403986) (lf 3244315) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288703145) (lf 105565599039546) (lf 106115288703145) (lf 106115288703145)) (lf 101553901350691461298487312) (lf 132506789159081)) (node (node (lf 6641602578041397330052) (lf 3473751) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 131956831289446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8120967257) (lf 9298240007368016167084)) (node (node (lf 129204227498147) (lf 139269) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 6376087631) (lf 974899))) (node (node (node (lf 1695919) (lf 8523817025) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 16643981329) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 131407143526567)) (node (node (lf 12819112095) (lf 3260715) (lf 12819112095) (lf 12819112095)) (node (lf 94905178115550791936065562) (lf 125357211287616) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698569923) (lf 109412288176132714901618730)) (node (node (lf 127005338443943) (lf 3391845) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 122610379350219) (lf 69826438291535)) (node (node (lf 11611234469) (lf 14227767301) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 7181475939) (lf 8523817079)))) (node (node (node (node (lf 73733) (lf 136905708339416) (lf 73733) (lf 73733)) (node (lf 12819243183) (lf 1105937) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 59930162520101)) (node (node (lf 5704687637) (lf 3252619) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091763) (lf 139649252048936) (lf 105015777091763) (lf 105015777091763)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 126458065109076) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 59930565189709)) (node (node (lf 89464347826477860678582280) (lf 3391859) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 68725718605909) (lf 9372026984762366017710))) (node (node (node (lf 368657) (lf 8389501021) (lf 368657) (lf 368657)) (node (lf 97318524526761) (lf 16912539772) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 155035032059931) (lf 3326221) (lf 155035032059931) (lf 155035032059931)) (node (lf 66524279119913) (lf 12886392896) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 55528894308389) (lf 3178833) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 15704342624) (lf 106115557138605) (lf 106115557138605)) (lf 794713) (lf 130307900350669)) (node (node (lf 8560118005452542083208) (lf 3441021) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 139103053717661) (lf 132507057856689))) (node (node (node (lf 385041) (lf 140203773386943) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 14630469649) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 108203214755541699262988326)) (node (node (lf 10805813403) (lf 3522851) (lf 10805813403) (lf 10805813403)) (node (lf 864792845495992488) (lf 12483035194) (lf 864792845495992488) (lf 864792845495992488)) (lf 941365585509941392) (lf 8855486620552901755048)) (node (node (lf 8412526040113757855876) (lf 3391835) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 131957099724906) (lf 69823216705583) (lf 69823216705583)) (lf 136354006204616) (lf 9298240007367613317292)) (node (node (lf 129205167055019) (lf 11274616837) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 139652943790286) (lf 811091))) (node (node (node (lf 270353) (lf 8389599345) (lf 270353) (lf 270353)) (node (lf 11363464596172608782372) (lf 17046683665) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 9076870068535266394278)) (node (node (lf 14966841503) (lf 3375413) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648939) (lf 136352327729216) (lf 103916399648939) (lf 103916399648939)) (lf 48933972369429) (lf 130307900137643)) (node (node (lf 127005875298467) (lf 3539301) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 121510733373595) (lf 140203907735787)) (node (node (lf 12685025453) (lf 786437) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 6913024067) (lf 1040503))))) (node (node (node (node (node (lf 1204357) (lf 17114783975) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 15436128358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 15772459235)) (node (node (lf 1450129) (lf 8389402689) (lf 1450129) (lf 1450129)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 1908841)) (node (node (lf 10625756967207516209168) (lf 3522869) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911211163) (lf 13422559304) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 1071986469458690250)) (node (node (lf 8486322024707362447494) (lf 3506535) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 8191345281055680184474) (lf 132507192058031))) (node (node (node (lf 1220741) (lf 8523849851) (lf 1220741) (lf 1220741)) (node (lf 12819226791) (lf 12483354682) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 13134568226422340206628)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096552530086) (lf 116560312827956) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 12013854883) (lf 3162439) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810909) (lf 139652204838996) (lf 68723570810909) (lf 68723570810909)) (lf 990910679573102740) (lf 62129722662989)) (node (node (lf 128104447402149) (lf 3252619) (lf 128104447402149) (lf 128104447402149)) (lf 869299194305118384) (lf 68725987057749) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 16980476092) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 132504104607919) (lf 12080783412) (lf 132504104607919) (lf 132504104607919)) (lf 119310502109321) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 15302312036) (lf 8120639529) (lf 8120639529)) (lf 8781650092566125297862) (lf 132506789388489)) (node (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 126459138850916) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769429) (lf 132507057823949)) (node (node (lf 58827831894059) (lf 3408255) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 1135028616360984732) (lf 8892402629997261095088))) (node (node (node (lf 1433745) (lf 1148553160883421374) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 15302008932) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 135805726957799)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 33539064487963) (lf 136351925076026) (lf 33539064487963) (lf 33539064487963)) (lf 6107603027) (lf 61030211084331)) (node (node (lf 1324083581899038754) (lf 3318163) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 106115691372719) (lf 138554572243056) (lf 106115691372719) (lf 106115691372719)) (lf 51133398278171) (lf 62129856897103)) (node (node (lf 1053944579064422562) (lf 1491077) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681115943859833552900) (lf 6510321753) (lf 2023635)))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 16107217008) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 15504007363)) (node (node (lf 14161191059) (lf 7584096321) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 11275075624) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 105563922071696) (lf 3522875) (lf 105563922071696) (lf 105563922071696)) (node (lf 855787295844155546) (lf 131954818023496) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307530389) (lf 1071985919098699946)) (node (node (lf 57727649128487) (lf 3457387) (lf 57727649128487) (lf 57727649128487)) (lf 4362592305) (lf 999919527894007962) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 8523833451) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 14630838362) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877768) (lf 130307766132963)) (node (node (lf 954862087519248516) (lf 3383707) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989974287311014) (lf 126455917625396) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 7449862223) (lf 66527500509225)) (node (node (lf 8338730055520019054755) (lf 3457353) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187741) (lf 128657491050586) (lf 106115557187741) (lf 106115557187741)) (lf 1777753) (lf 68726792429645)) (node (node (lf 101716705222821) (lf 3473785) (lf 101716705222821) (lf 101716705222821)) (lf 869298094524989600) (lf 105181121531399715726917660) (lf 62129856716849))) (node (node (node (lf 1286277) (lf 2089087) (lf 1286277) (lf 1286277)) (node (lf 132504104607913) (lf 12483436602) (lf 132504104607913) (lf 132504104607913)) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719529) (lf 16644489336) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 125905692598437) (lf 3359063) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 138553766936676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120901717) (lf 139104127590605)) (node (node (lf 102816082665643) (lf 3211649) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 69825498701915) (lf 1007735))) (node (node (node (lf 1695879) (lf 8523849793) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 15704662122) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 135805324288167)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (node (lf 67623924883483) (lf 116561118134336) (lf 67623924883483) (lf 67623924883483)) (lf 14698586323) (lf 109412288176133265261609034)) (node (node (lf 100616656707747) (lf 3490145) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200686117023) (lf 139654889193596) (lf 140200686117023) (lf 140200686117023)) (lf 104576584825608357357895706) (lf 61030076833839)) (node (node (lf 7315234853) (lf 12885991488) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 106389051217826615441096736) (lf 1728691)))) (node (node (node (node (lf 1597603) (lf 136905775456441) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 16912523388) (lf 7449600047) (lf 7449600047)) (lf 12027736546106405347394) (lf 8634112179769926238370)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 131952670539816) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 119860995244116) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237829) (lf 62129722712141)) (node (node (lf 89464347826477860678582308) (lf 3441009) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4362477601) (lf 68725987057755) (lf 140203773452495))) (node (node (node (lf 756683911430455428) (lf 8255266875) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672361) (lf 15704580202) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 130307497681061)) (node (node (lf 10330573028833030733832) (lf 3244301) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 4362543157) (lf 138550545711156) (lf 4362543157) (lf 4362543157)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 55528894275619) (lf 3244363) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 139652607492186) (lf 139100906021045) (lf 139100906021045)) (lf 729173) (lf 132507057873101)) (node (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 139103053766861) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 140204310388959) (lf 1679517) (lf 1679517)) (node (lf 8855301943827497287824) (lf 13422960712) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 108203214782563847118798918)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 109963645616186) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595533) (lf 136904835670185)) (node (node (lf 8412490009117514285188) (lf 3490135) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 136903762026697) (lf 8855504637150434525356)) (node (node (lf 129205167038635) (lf 1187845) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 8523604059) (lf 1007715))) (node (node (node (lf 927837191354318982) (lf 8523751521) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 33538661834789) (lf 16644186232) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 135805726941383)) (node (node (lf 14966595743) (lf 3522861) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559987) (lf 126456722931776) (lf 105016045559987) (lf 105016045559987)) (lf 14698569875) (lf 131407546245323)) (node (node (lf 127005875314855) (lf 3424613) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 122610379350171) (lf 69826438291503)) (node (node (lf 12684992683) (lf 14228168788) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 6778806339) (lf 8121147495)))) (node (node (node (node (lf 172037) (lf 136905708339384) (lf 172037) (lf 172037)) (node (lf 16040468655) (lf 1187975) (lf 16040468655) (lf 16040468655)) (lf 927851487757353094) (lf 59930430971973)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 12215287860) (lf 101717107957927) (lf 101717107957927)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 11476967587) (lf 3391811) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 128657088397396) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217476) (lf 59930565189677)) (node (node (lf 89464347826477860678565896) (lf 3424627) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389105) (lf 51133398294557) (lf 8855513644349823500462))) (node (node (node (lf 630801) (lf 8389500989) (lf 630801) (lf 630801)) (node (lf 106114751783085) (lf 17046757502) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 155037179543579) (lf 3162383) (lf 155037179543579) (lf 155037179543579)) (node (lf 8120639541) (lf 13423263816) (lf 8120639541) (lf 8120639541)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 55528894341157) (lf 3244369) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 16107044960) (lf 106115557138589) (lf 106115557138589)) (lf 8120901705) (lf 130307900350637)) (node (node (lf 8560118009301034123400) (lf 3473789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 1135028616763703500) (lf 132507057660081))) (node (node (node (lf 647185) (lf 140204243271902) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 14630920282) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 108203214782563847118569510)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 1116994424628740264) (lf 125356808634426) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1080978823360118928) (lf 9150634525732254580904)) (node (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 136355146301546) (lf 106115691405495) (lf 106115691405495)) (lf 16644776136) (lf 1957999)) (node (node (lf 129205167022243) (lf 11275378728) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 122610177917086) (lf 811059))) (node (node (node (lf 401425) (lf 8389599329) (lf 401425) (lf 401425)) (node (lf 11363464596172608782356) (lf 17046839422) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 8781695141208057757862)) (node (node (lf 999903581619609754) (lf 3391797) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 103916399648923) (lf 138551351017536) (lf 103916399648923) (lf 103916399648923)) (lf 46734814781461) (lf 131407411962059)) (node (node (lf 127005875364007) (lf 3359079) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 122610245066955) (lf 132507192090831)) (node (node (lf 15906250925) (lf 1089632) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 6913024035) (lf 974951))))))
set_option maxRecDepth 524288 in
private def p2343581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e842358b3d10522d0c41a8b2914c627fc5f38be50676016c5f487e70b0a2fae249884497d311ac59e882f10c62d125f3c46b167a20a45a1833917cb2e842358b3d105221245a14be3839e0c3a5d1c37906ee01da5d0cba108d62cf44148b43106a2ca42db8a6313fe16e402d833917460c2c5edc1f9108d2e8e2358b3d105e2e8a5e7c60b0fe12ef63c4885e972b25d44dd89aa970b027455547019332261237ecb85000911ae23586fd168911ae5ed8b430e0211ac0ee81df03ae298c51889ff10622ef4594847508e611b45cb801900ee016c06682710b722f8a37ecbcf14c611ac38081d713fe2f6c5a186fd0676016c2488b948dfb11ac38086fd17b6211c5a14bdb8e0211ac0ee81df03ae298c51889ff104e20ac5a28b2908ea11cc2368b97003201dc02d8bdb019a09c41bc80ef06192f8e18680fd0b112f6e380846b03ba077c5318a3113fe209c4158b45165211d45e48019176703342c44b9588d61c0438186fd03ba2e545a1884b05f22ef44308b44972b298c518882710562d145948bc910bd1c0623581df146227fc3808bb30fde2e5c5948831168a2f6c5ca830c97c322a44bc4bdf827a2a3a5e9cbd3129d2f6e4ff8a3108d6077c5d98b9716522f6c4188b450fce0c1c4304ba5826e2e925edc9ff146211ac0ef8bb3172e2ca44158b430e022f5a5d9c46b03ba075c5318a3113fe2ecc5ed8b45104e20c45a18b2901960334062807717562e4c02d87070b6e13142c24bdb976611ac0ee81d714c628c44ff8bdb168620ac59480cb019a03145e48bb91756016c2c2849f0e0d2f6e2358bb306121c045ed884d0df62f3c3f84bdb9766298c4ff80e317261c044234bb397b62ecc2c78b2910622d145ca886497b728c453187011766163c5948831168a2ee41bc8bda976711ac0ee81df03ae2ecc5948831168a2e543808bdb97420c325ebc6f9108d2f0618687e910c12ece5318a3113fe16345e48b45104e2d0c5d985b900b51c0623581dd03be298c51889ff06022f045a28701168620ac5948b970b1e2f262ed85d900ed1c065e08b4508d60be417e831503ae298c4ff833b06620cdc5e2805b15e62f245ed8b3f17ae20043f8870110c12f76403860d0fe12f6e3be886117b31f943834bd791162d025e7c8091589225e44b800497931f9c3f587070ebe1df43c68b3f167621142dd849b16322f5c5e44bcd914a25142824bc9979e2aac3eb87cf179a2f2447e4bd785660aac5624bd58a062f4e457894297a3191c32086cd02a92f3e34386890c822ce25e6c7db1797027413f4bc9915e25fc32c815f176d2e96002813f17492f06235830103be075c5318a3113fe209c4188b4316520cec02d8bb38b6e16345cbc4f709ea0062235ca6313fe2e5c23587eb0fda0c445d98bc1168a209c4188b4316520cec19c858d178f16dc02d4bc197662e5c23587ed06220c4c3f58a63146227fc1bc8377177201dc3858bc5168620ac59485d90b1d2ece5cb846b0fda0c441898a63146227fc5de8b4506f20ddc03b846708e62f02235cb9714c628c44ff8bb3168a2f1c5dc870f08d60c44187826f04e22f2400c446b9462298c5d98b45178e2ee43878709172e27fc5e2846b168620ac594847300ee0ddc5df8312978f2ecc5a28b9714c628c44ff8379061e0c4c3f7826f04e20064235870d178a2d0c4158b290bb6163a5e2c33b172511ae53189ff08ea11ac5e0cb2910562d0c19d833900b52ece5cb8a63146227fc413883116862ca45d98475177a0c445dfc26f04e200625dec82716860cec5df4bb38e1a2e4c19d85b906221fbc2c64b9794c628c44ff8b9701c22ecc06580cd17562eec5dc8b45104e2efc5a18b9317792eee384870f040a124c02d4bb3972e038453189ff16522f044158bb2972f2e5c066827116520c2c4188ba3972a2d125cbca63146227fc5d58b97019603145dd801904de0c2c5e287090e1e2e4c2398b4300ee209c5e34b9793fe28c45948831168a2e8c00c826f172d2e8e5d189ff14622eac5d0830b178a2f243874ba3965220c45a2837917452eee5318a3113fe032c0628bad08ea2e4c3878b43104e2eea5e4ca63146211d42388b2900ee20c45e3c37716892f1607c8a63146227fc11580770f2612fc5a28bbd104e20c45a18b29018a2e4a5e0cb2910562d0c5de8a6313fe038419c805b09222f025e1c80110c52f06594882b108a2d0a5dfca6313fe209c4188b4316520ce4236805a977b298c51889ff0e1a1c2c3098615003203340638b2910622eee5a28bb98f2a1e4c03b4bb785622b125dac8c1116b011c44c88b497672e4c5a14bb18ec219625d7c895112600125d6c61308ea1c325d5c6130c2a00625d4c88b15e52e9e0028ba5808e224c4d988b297470c2c5d0c26915892e7e4008860973b24d44d9893c973722bc2088b9992fe195a5cbc30b172b0dd45624b938e861d0402d4b9188e617642c24b8f84c60cac1864b8d8fda1fa42664b8b87c22c1a5c4c7ff0cad2e1e23783d2970b018c44b89b511812e0e46080629703229c4de4b7f878e0f0c38344cd82ee1a02258c4150ba213342584b7d85722af25bdc53b0a7e2c1a5bccabd05722a7a5bbcb77169a2d5c3448b6496ef2ddc5a3869116952dde345869d16a92dd65ba85350a762c625bacb230a622d025b9c0cf000e016a5b8c0270116037c067806500b5) (q (ReplayFast.packedGroup 6 0x7c3fb8c63902626ac4dd88ff0501318613082cb0559317e2838c5d9156252a62dc50718b325e44cc894898af0a0462ac94b18a725c44824c51925a313e4dd8944989b0b644114c4b97c2240a624c2d502a206e2623c9c51385310e2f98c3c9883274400d815105261fb413382650c8a0fb400c4c3d804600843148b95102530e62078656983317cc314418f831e1a1c4f28c19142230e4615c805071930664f2868702be275c4e886ab0d321a943578a0d140a28044f8880b0c0a1a0433e841908361e0c3c380771432304c158836910ea27b2609c9d1003624ee136826b003123064ea800100c605ac4618397934e238a1c6c2d1103d063e0c7815f016602c4010801f003a27941cb8a11100a307c4f0838d033e239c45288ff118227a413482ad05a20e564f683950509230660f89e10ecf008400f839384b60a021c6c9e502be01044ea8001041a0e4c3e7876702d60e3403188c11132234c05e8839017d0e4e0af89e50726083460f89e10082008400f800112761f543ff828102d623f447088af1132242446980bd0ca60bc249dc15f13ca0e4c1068c1f13c201044ea80010ece05ac1c680631182226446980bd04b6194c61582f1096322bc4844393900a31021c6cc1f13c2201425184b113da0e4c23189e904b60e3461587d70fb222bc4a7897f184d118e134846305610e3625184b113da0e4c1c68c1f13c2096c61589c518791d9e402804111c2226446980bd017e20e462144b1900a275c4e882d1055e0da41b38076872f02cc0588021003a1fe41cb819f05db23ac45482ec88c7275c4e8837306e201da1cbc20d016602c44ea839700c6306445f4397988e0e5c3fc8463115e26a44094463841a0114021804113aa000c49d894f12fe30b405f88d111a6235c44a8899113e236447c88e11272041c11d8c130ece118c2584c47841a00040b588df1833225460c4c4585a22082621c15f183e278412d8653185622bc61e8c4186ae0e3415782d113d9194e11781010ca530f6117810112120bc4329c315072627b416883ae85df1acc40e42ed935e204a175c42d04f722ac49841cb8e76211a0c7c15f016602c4010801f041e072c17682e905de063c17589e5187a1a1c326869b0d32195432989f11422201460f89e104f623f4457894f1336310429487e2988314b427289f5187f155c40e4c3d93ca072c17482ed016602c4010801f003a067c47388eb114a22a447f89af04f6278460f8a1118771fdc4094c3586d62862613c4150a5a12bc32b42eb831e083c0e582ef05d20bb4175815f016602c402089d5000228144f2816b101623844718899113a234c46180bf00c617542748c270d0e30d4508881f05a230e64f68c37820a27f261ac6870ff21aac3528a0d1402181433e86810ebe1e0c2038a19186714b442a8953186326b44e44c278042007c00e819f11ce23ac45288a911fe26bc13d89e1183e284447ac7f9102523ce16b881e831f083c0e582ef05d20bb40af80b30162010c02089d50002063c47a80bf13ca13a461387ff185622bc4a7899b185a018c460889911e607342fd87e2985f27c4208842c985b1ffc27485d5082a14b2615c021003e23f44d4827b13c2307c4098a10984f13a44f2820f02be010c4ea8021003e0004502816b1016237c47088e3112a226444e88f311860734031845b0baa30645088c1f13c209ec47e88ff1206241445788a5115222ac4a78989133624b44bc894b184e008c010801f0d7e30a43e886290a0e28044fa860507f219f4320875f0e221bba614c52d080e1a042f887e2984f30544f84c2589ce141a611c6bb18431e0c3e54c158046007460a4c1786820eba47ac18f041e057c02189d50002234446988d7112a226444f88c111c223d403181cd182e27844f28c1f1832284260fc261100a0b341564c1d8682285260dc341108d306647c88d9008601044ea8397020e222411d4c178162008400f827b11fa22bc4bf8c12982b10b42538430982700040b587ff082a17ec3b686568397010c0208001017a072c46b899111e9304612d831f04f9303e47e8c0d938a25fa605c49b00b530261f08628980f17cc3134c0581de1714248849f0e19300e19e805a97d712445f54c01926a26cc4904bff8c8a190c24e874900b52ff63228643093a0ff25f2c4c317c92fee0ef870e97f317d438986f097ef05c4360868097eb1dec3874bf390061fc25f8c5f50e361bba5f3c9c513112f961158076976f200442f4ba38c2200625d0c5f50de911ae2358b3d10522d0c5d0884917ca2edc5d0846b167a20bc5a28829168620d45948a63146227fc19d833900b62f9c2c4858b0fce11945d1886697cf11ac59e8be5176e20bc5a282fb10c92f962358b3d106a2ca45f380c5105e2d145188a6317920ddc5db8ba110522d0c4ff8be50672016c1988861108a2bcc400874b1682222c59f4bef83b20c4a5f3c46b167a20a45a1882f168a27fc531883516522e845db8a3117920ddc5f34bed8ec22cea5f3cbc110c2211419d83390fce016c249858c976f2e842358b3d10522d0c41a8b2914c627fc424833b0672016c4228493176e1fbc17f858c976f11ac59e882f168a28c4531883516522f9c5e4885d0452215c5db4be7974211ac59e882f168a20a45a188351652298c5188be7174612fc2c582fb10912fa63f3886297cf) (ReplayFast.packedGroup 6 0x28144f88a010822323e2f9865c991b0acc402892b0f62278415d89dd1913321440f47b192e624ac47288050046008400e8261183e1954468815f06ce207c3438c8513ba06646178a050d7e1acc35c89f11402283421887b10c5930be4e88023003a006c3258183002604741498297067e02ac2ab8c2e990b1a1c011801d0a521b5c6178a0492730acc40282c113ba207c369887914190b9e4028021003e007405b88cb115223ac497889f13c231f418a82e7143232244f682d106d60e9c157822f02be24e440f42e7803a007c05b88cb115223ac497889f13c231f446488a511fe20140108c8513da0b4464589e905ce0a02645c35f11b1235e0bb867c913f20140118021003a307c166815f103e1a1c46b819b113e27c2644c80501720c5464389e906320c5c50a89e104c2307c16688d11092057c40f82950a32235c2ac4c8784d20dd41864c8590f627f205ac9e50a5e150c2a080b5142227c4641c8050046008400e8821103a0b4c16886870da21afc36589dd13da28345028a01047217cc0cf8629190331cc4734c7f8f2e217a176c6870d2e1a2c1764c7d8042007c00e80b7050a31dc4644c7b844e01da488c6b91039234616688208087057c60f40418086010405e88d1112a244419448d78042007434386d711ad31e616b882098ef26ec47f4c75925a31ce4dd897498e31d3402d4c6f816e26c4635c9711199304e368881c8163098c1864001817202c400089e5186e27b46098bc997920dac1af8c41943220cc4f44bc993ae27446208a15105620b441389f913d2286413483131012218c1588221179131064eb89d1186a27a441988371072286450489f9101221844318795179130d61348c34982727b44f2810113fa304c1b5836706be28644f48873142231044368a1498cb008c010801d11a6207c41089f50d0e155c0cd89f113ba10b42088529140931263928689180d310616888050042007c40f8c3d13c2096c14086870042007447f88a511ce066c43b89dd0da6283261ec80505a2207c4eb801b0682098460f8293075e04740d381fb04a61b140ab4c1393da2794010801f003a304c508880505a2195415582af13c2096414088ff114a239c1d6881f045e24e60d48938982727f44f689e5182621fc50a4c138172304c4f08c2904b2096c4f48c3586620c32614c7f913ae2744010801f050223f4457899b10e6222450c8a0d10122184431877d0f061e2c5e48a09140a27e42fd84e90fc530964348a1898270d0416483a893ab20b441389e906ea286249cc19513b9238e19b830c91b309a415548d783362772469c023003e1a4244fc42d13ba10440bb8a04913b0fec02d469189ca141a32ac80504c20b341554651915223aa326c7e311fa27144cd45e588e6163a2eac75100b514a6360839585b6207a176c9f118822802109c78310c101163fb86990089083e2dd8844831f26ec4dc41698046007c612410786ca2e3a059c26105920aaa030cc35055d0116010801d05da066a001c24f075d000605980b1031e27744f283950d0e018400180450d0e27944ee89d7003600043f2880b1012281450c86910d161a5c63540018fb61f643e7868713ca27740af80410042007c0008c6113c20a0447e88af129e041c29684070caa05a450288e10d02226430688d3141220dc05e41078bca27f2030c9e513ba057c02080010426059c470889911a602f403083570fd220241538a19059e0d6c4f6406186ae0abc167839113d9000e05880b3031e0e5434389e513ba000c022ca1105a6201440f4003816202cc0c783950d0e27944ee815f00060964022880b1012281450c86910d1628346328a00808b09640af8c6105620ab44f082cf04b627b44f4837510ea2862001c0b10166063c1ca868713ca27740af810100061fa44058809140a2864348868b141a280443a89ed059e093c1538c4906be27844f4889d062a0eba001c7f90d0e27944ee815f00822754010801f000231844f0828111fa22bc484894f1312266c4e1800302d2281446f88e1112a226446c88d3017a02fc2748c290baa172c4608107041e0c5c17840038ff2275c4e880450082000c000864d0ca21a443f18a0d09d214a44fc80bf10aa234c46b8a191132227c470893902ce0184104820f08be2f2437a885f0efa28221cac9e513ba057c08080b913ae2744010801f072a28441698805183e0ab415789e104b21fbc1348c1306ae27a4471828511fe22944968c3d140a227441988371072286450489f906f62f24631c4750b1d30f66098023003a1b045c68407083210b44f848e393ae006c18a831f062e28544f68821103e211c42483af0dae127c124805b0b7a156244ec04113aa008400f8001050a23f44578909129e0bc4107816711c2238c44c889d11a6230c05f8c2d00c50e564f289dd02be1fe463188131356229447f87df187a280412c8395101228644388a0d0d92319643a89ed059e093c1538c4906be278412d89e8872b0964010801f18c20ab44f082cf0729318e010801f18ca28144058c6118c62782483c8ad120d31964eb801b18ca310c4f08a0104c20b2c6308151052e1f944048293143203ac4388a0d0d922ffa636c2db049e06fa635c833104e20c45068a0113e227a450a89f90e8a190c320814f07ee016c2dc833b109931a63a287cc98cf0d0c02d4c658042))) (q (q (ReplayFast.packedGroup 6 0x195c5354d0790fe29da682c3650755340e0df8d0182ee292a67fc52f19fb139467dc09d0a0933e643f8a6299ef1a8c67ac3e10c4933ce62d862499e314b42838cef880e33b61ea844e99d721a453f4ce9882214b2673ccdb1495339618a83af14a5337e66f89b099c71f345394ce18d0e021c5338caf0d3a29ca66fcc5d0a0933765258a7f19b70dac1d64b9b973626a266cc44f14ad335e1f08cd58c4a334e62c850299a31fc41e78cb90af22112667c1c5039215b42b580bb08ba11645d34ccd8fa204f46648ccb9896189a664c7d5013a04f415d8280926b26cc49a434f8786123c201434d869e01541a64cc789de1622107ccc518ce1d2c1074cc59092211c2de8c1c998717cc2fa8b570ef62d7a660c177037d319e1a28c66997f126424a8640997b1e1c0bd867c99770b3c1544cb997d611da65bc85f10c60dbc5f24cb589360ff2659c49b080532466488cb315121a845844cb38d5a1a7c5484cb18f0e1f2a657c04b009a02243ad87cc995b2c543538b50992332445a54ca399321d3c3a88ca2995729cc43b8a7e99531a1c014802b13e61a6c3538a071406329e3028644994b32643a6874b19472f1c02d8c9b868a212264cc845108e0d0c5e34c97857600cc05b4c91961e1a9c54b4c8999122c2c3538a9299131a343478a88978f16e45e34c85897e12cc3e54c838f1213643e54c7d86d6218a638c3410529319620d867a988b09841554c418d7619f261ec0e9093e31c261bc24f074d30be1f68644985309240e0492f933224ba5e4cc4f13552ee6100805a85d70bac32b4b8182be0ab24fac36b05552776457897f0cb927563be8bb6926326b44a9490997a614b247fc9c5129d118e11c819e808b30344b94001800228444f28045057e0b144f089ed191a326a022c9e5000228444eb89d1008a324450c8809170227b45e4836b10c6218407d84c5177201dc5048229106e118c4f44045800201144f288091432324450848eb82be197a05ac1510d92190a022c9e50002284405a88cb13da324450c89fd06d602cc4f08889141a30a412c886105560ac43c182cf02be011450248cb80022e0450848c58e9a23061a388469147104432b489f8c0e1fc2022c04513b9000e16a80028fb7098c195829280c3018c45188c4800302d44f288050002227c4f0806105660adc15d890913d901864f2889f13c21f6c4028021003e007414088ff120a229445588c911ce24b44a580b713fa04144f682d1191631944f4815f1066018244fc8050caa0b344ea8a15113e32644f68c8b06d6310244fc655183e089c00f801d13fa227c45488cb016e04040828c3d13d9227e475892f113d00064f28805016a00041598c9913da23044f082bb121327740118021103e321429486870d9a24b45028a01114a17cc4ba86289183279400082b3016a32644f689fd0caa0dac50c836906ce09844eb886d142a0d0461e829501ca042a3d8c8051041194e18f82f2872725fc4e2892a8003007400f80b513ca00044fa89ed05a2201464589e9072602dc3d889e105a2201464589e904b6207c3438021003e007414088fd11fe241445788a511562424473892d12963194644815f13ba0abc0cf83570ca60bca3d8c9e5000202d446089f513da0b44402881f0d0e007400f8c8b13d20e4c05b8101004202cc60f82610f620dac1b3815f115e286461e897f192e28544ee819b11da22ac4988c2f140a1ae44358a0c8727008400f88c91196229445488ff11d624bc44f839313c127d661b8023003e007405b88c71192232c45788a51152256c4a288eb125e227c4f08c7d19460c5450a88490b2214244fa85b313fa27e460ac4e90b9615b2460c9e5100a230461b8c149183279440288c1182b31144f648c1803a007c05b88cb115224bc47589e5100a008c0108821103a320c169868713e2277460a842d0336067c11884111181328e1928c7c99430b344114c9f819a0c4a612c74700b523be1a0884891d322b447748cd8e661f1a173c9ad11d1010662d8c08800300044f280b505ce0104508476787f21902020c9d700362e044f6804105660b1c15f89dd13c209844668809143221c44348a0d142a093c1a08847052a0ebc3a5874d01ca016a176c74b0f9901065c089ed0172007c00e80b71192229447f82ed13ba327c4f0876718fa27a418a8041190e309264fc7f9119a202c4048a0514321a644388c4310d228345008a15068232763a28846919b02cc1b58c9a85db007400f80b7119a22ac4d888c9114a23fc01082ed13c21d9c63e828113d20c5412c835f06190bb6176880919372864648c87313f930763a58c7085db0b3c3fc80b318c2204c1b58177143228144348c1d05d93236404836b01652e0644689fc92732e0448042e793ca201400080b505ce0acc49c8a19193227b41b58c8d0caa0abc45789e112fe0aec40f89dd0d8232443ff8a0499330acc4028023003a0adc16089e113ba307c0bb881f140a1a1c36b87ff13e2324420882eb85d6261a649cb81128d24e600089e5016a0b9c1598805127227b464688af12fe324c4f082bb13ba325e3fe881f0a521a1c36b86d30d9a28144f88a0d140210443b28c958be6195a649c7fd100a098460f865506ce207c6488c93140a1ae4506887713f9324e4e8864b030604741498341142a21b44fe4c918d0e057c0bb86d70d9a) (ReplayFast.packedGroup 6 0x207c3f98803100229ac53f8bb188222dc63b58656922f0c5404b82b3051e0a1452347f58fea1a9c3468a73148629ac40185291842294c43d8a7e8feb1a1c02489db0d3e1a2452b8a6b0aae200c057828f103d16ae04b819314de17d430c852f0112021c026804b14f61d6c414871b14c616ac52d855714ae1fd44de88a712ee189c343869f19c51fd628c871b105202240438085009a012c4208887110621b42cb8a5314e629fc52f87c90f9a206c1d6836510ba2dc466345ab89ca169c5d88504832729bc2d588a51192245c4c087f514ee336c6868d6103252ec66498840832717d40988bb1148604f45238a531486350404b81310a5e26e41498a4b062a201415583571ab20b0405b8193073135060988d409ac31fd453b8d611a02291a6b0c13d1abf34a45214d0d8fea29dc68682db05ae290c09e8a469a1b29bc09885f50b5622944c087f514ee336c5d88a43027a291c3ed8d0d1a63021c042806700ca207c1d6880510020e22686ca6f026217d42d588a513021fd453b8cdb1762290c09e8a470c32021c042804d00960ebc1d6834114f61d6c68686b914e6292c1b5886b14fd3436044808700d2019c66e8a730f92342c3d24cdd9106298a5d8c087010606dc0e0815f0d0e1b4c3608a73176229aa66dc7f514ee04c404380850106336c5298cdd148e04f452182db03821b041d68a6b0ff6343266ec2d7010e02143fe8cdc99b7336c68ecd0f14e5344e16682610525343e4478a6299b71fd44598a768feb14bc2d588a5130226ac3fa8a5302621fe466d8a6b0d160b144094cdb9a3a204c15982c31496290c043808302ee06da3fac13114de021c0428d131abe290c68787f514fe292c1678cda9a1f17d46878087010a020c0db81c102be1a1c40983af0682291c6988a4b14fe05dc535876b0cb1357e09e8d5d948e0d0404380851496356e16483ae9a2704c453785f50c3201340258a7b0eb61fe46ad8a431a260224043808310260acc43e81b7038229cc0af86bd0f9229ac3af86589ab7021c04286a510260acc4348cdc9ab304145314d4d87be1892310c3d9081210b22d5c621148604f45238d4d0b5629dc52582c91aaf294c6aac88d14c5354e2758bae9a9b1884521813d148e04c46a689b90525354638d88409a9b188452185ab14ee35346a7ccf914f5353609e8a471a8e298a6a5c7111089352633582b09a8f0d046a2c88d14a534f61328267003134ee2fa871d07c618922d5c621148604f4523899d12ea251409885ab1a0214bc69d8a5b0aae295c3538d3c9a871ae440f4d4193720a5a69eca6f0bea1894388871b0e2629ec5398845116616cc28c8a5f052e13a469e4d3b89ca26e42838097052d339604480870e221c4c67145ab8c42290c09a813b128a14bc4eb80790b56295c2ab8a5b14c60f8c1ed84e50c4614142d48ba693730984525462393ae01e404d8ba68b57188c1ea8621148604f45238135027626e44ce813107c20f7c1ec8a5b1a7629cc6808a630c3201a4032804d0096012467284e309d216ac52f875b0b662124292833705160294067858d198e11e42f183d11a6720043f84ce5916629bc2fa8067143e34f414b850f14962014156881f0fe21ae4094818291671ff43ff8a7f14d6224e35c8c208b57275c03c87d909d2001452f8893112a22cc0238d33010e02142d58841110e339269dc62114860f8452d813d148e04c430c804d00961e9c3ab8d3b149534fe0828a529a7b096413187e3106e293a69dca63059a098414b8519108a220c53d4d39910634ce53d85b3108934061668a4a8c4304c404380830c4229ac6998a770d82340269bc44f0ab134d604480870e221f32699c62114d604c46994bb5976a018a699c087010634ac53986bd1a0334040dd465b98fa292a310c975026229bc2fa861900d2019c026804b0c96188453987570f3e1c4c34486250cb629dc695c88914c5196e1ea8a7300d2019432d8a5707c2296c5318883195629ec400885f108a349e2d985de91330e4c215465b8112021c041806900ce287c36b81bb0382349c22746218c9625140988a6f0bea14bc0448087010601a403386210cb61c4438d87c90f9a29ec3af87a50da61b5453b88470fee34ac0db815f0cb225fc45789a9187634c45238341113134c60438085057234b66738a529a5729dc3fb8a57128a18842fa852f05662e6e5cd8c3a99d7026413f4621826214bc04380830d0e1a2c3468621038229dc52b82d90aae291c52d8691813a1a4232dc975026229bc2fa86251a5629dc32d8a4b19d60afc5234ceb8566021c042826105260b1452983ad06820dac6758a7a91330b14529465b8a5e29bc2fa813107aa196c52b8d2b14ee30ec4d488af12fe1fdc1ec8d2d113234be208865c91331dbc089818b13ae059c47088979132225a696c7f7114534ae04380830da60704694c2d31495196e325852f0112021c041806900ce287c36a87cb0376113c0e0875f02be101c159865b12fe22bc4d48c3b14ee349e1698189002e1092692c3750561348e12d8a4e9a43104452b4d1f8ebe218268ec6870d3a29cc68e8c218112021c6104d1d90ea29fa68dc3751495346604e82849a2f22cc0234d159a162182689c089010e1a1c34e8ce29a230acc5e54d0f859e292a686ca7f1a170dac5254d098bea022404387110e2629cc3e687830d0e)) (q (ReplayFast.packedGroup 6 0x340c40f4953862a09f22d5c19314de17d42d58a7f0ffa298c43b8a730da235a452b8627008a2ec22d5c5ab14de17d40c98a7b0e36189c4b988af12fe254c649ccdd14e5254e3688d6314ad16ae0c98a6f0bea16ac31387110e26211453988b30da2295c6048a5b1a12142c6b784e914bd16ae2978973115e16ac45986d10d72295c5358d6709c613942748a5b1ade297a453c4e50a0516ae0258619009a1d5c4228a73102a16ac6b68a5a8b5716444bc88a91292206c40a85610c3214bc0348067009a012c02489db09f6139428185c107c2295c35f86d719fe1e7c523885f13720a5c2b9815702461fc2214c19314de17d430c852f009a012c214855714b6298c2d588a70da229cc3ab87130c4e25e445489491a8216442d3884514f5229e45385ab0852155c52d84e514c6064c53785f50c3214bc0448087010601340258ce50c4e25cc4bc88af115225fc4a48d410a0e16442d383d514f6113c20388450eae22cc61087cb14d61d7c32b45ab8d0e229c40089530d0e29cc35086890b55270e043808313130b4c66049539842207c535868f1abd229e5318cab0852298c53f85d30ffa155c52d84e5032629bc2fa852f0112020c67288a71286252445788a9129e25e42968cef0c55229e297855714b629fc531806900ca178c2728089010e020c033804d0092350428385910b4e164c1ea8a7b14be113c3e588490f4a106443d847914a616142c5833109ee033a3ecc4e50112020c4e189c9115e229c4a1895319e110a652b84290d0e1a3435385ab94d6290c6948c928853295c21484e914be1f643e984e314de14bc0c985ab14b6298c2fa8089010e01a40328d3914fe178c43b8a731ad2189c4b988af12fe26245d88d730ebe1f2a6b9ca6f0bea1bbc22b8d631ae316cc2c24d3994ae10a42748a5f0fa6138c537852f032616ac52d8d6f1a7229ca6b7c80114ae15840c986190a5e29bc032804d009601244ed8d6f0eb616cc292884907fe0f0c1e380150b1a1fc417f80ce9adf17d404480870f9a1f2436986b90ebe290c53580330822195c4bf88af125625cc216862707aa1c6c29285b314f534e621484e914be29bc29781930b56296c5318619009a012c3d387571a7110a6537852f032616ac52d8a630c32013402584291a1229cc3ab8cab100235b6531806900ca223c69c8a530bbe196a684ca63032629bc2fa852f116634346848a7f0ba635a43138973115e253c4bf852d176210445358d6b9006207a6b4ca6f0112021c03480670e22339435c87a50f9134265318d0d1166064c2978a6f0112021c400881f0d7229ac2088d67115e25cc60387110e361f2453d875f108a34242d9898514be22a42e589550a59359e2088801116629bc2fa894f12fe14b432b85c90ebe217a686c8b3032629bc2fa8089010e206c67287cb0c4e1d7c4b988af12fe340c53f8c2119c1340e43d897594a6231e1688a4a885329bc297819314c617d4343869f0d1a1a9c5398a6b148622cc6108a7f105e33944ba88af118e25cc315842919260acc16d8d3f016d324e04380831a0525d6401899b0fc6096452581770feb0b4c15645ab8bea13941f08507129222a44bc862b1a1a30222b0c1930c3214bc2d587f50ac225d453b8c9314c522fe16c881e912b225445f80629ac7013402586190eb629bc2fa8089010e32bc3e488b30d721d7c670c8a314d5324e53d8087010a221c4418a5314e60ebc40d8cae92eb29ec026804b0c321d6c53785f50112021c042888110d221f46708a5314fe29cc31383af0f9225d41598783114a29ac4d58c3a8ac318642d58c931ac60134025804913b6211c42487570a3202bc0558013002a023c13385610fe235964048a4a8ac3185c61086bb0ac1358e026804b0092276c400884710921d5c28c80af0156004c00a808f04ce1fc444986169ac321ec5294bb18d0e1ae45d88a6a9a6b05f460f4c938b5634d464988489ab305f43424d4f82fa1a0266cc08901061a1c3538cd8992701340248c929a6b16ac0348065009a01244ed88490a3202ac00a808f011611e42f1858e992714642e0491788f2163a3fac5ab0e2229bc38d884714f516ae04b8a6f0a5e16ac53b8c930e221c6c53d8d3505220a3c3fa8917135622944a288450b22146452d8d4189ca141269aca6f19261c6c53d87110092276c0578519108934363898a730d0e34d2649c5ab14ee0c5404b819314de17d42978c93148e0afc1428903115225e431386870d161a745358a731842338e53f8cdb90e6298a649ca6f0bea0a4414787f50c4e25d445289ab122e353a48dc8291081245e1a08a53058a23d23fac08701061a1c35281c1148516ae18a861914de0224043804913b616ac3fa87110e2629cc3e68845102a1ae428c80af01560a2c0098015011e185c3f847f58fea298a456c8ad12351fd618a85ab012e064c53785f50c3214bc026804b0fea1a1c40a862712e625e445788a9129e25fc481891714ae156428c8c9314d61ae43ab884499271a1c3ff84110cba195c0af875f0ed629fc42f85c90a5a1f845258283183e291a48bc8151036019c50f804913b6155c36b86bf015e02ac145801303060ab452547f58c3202240418069143e013402489db0fea295c2ab80af01560a3c00a881f0806200c212844e8feb064c53785f50fea189c4b98979115e22a44bf8903122e) (ReplayFast.packedGroup 6 0x2efc0f04cd1809601240348801108e2084431839b1a120d2c17c82f719a21c326e4c06700d237226e5c06700d21cec6e4c7a10f3e201c1774dc780ce01a430386050f3d37164448a729b8726146e0cd2b14e536fe23b870c930b26143be8a7f1a8e36f666d8a769a8f1d14670c089010e1b143e649858e8a022404389850d621f324c2c7450112021c033806914d61e943e68a630d0e1b1436386c914ee295c52187f70aa2338452382bd130a204a670c7450112021c3e686c514ee351c4234985935e26644c28ce09b7718140a886b70c89314e4a58c5304fd35763c1878d14e629bc0c9869f1a5b1c4c4614c17810e021416b8c169a1b004c00b84f8918717d431340639186018a685cbb10ff2021c0428ba3148e0d0468583aa99c31d7c3c18d2d19c11f660448087010a1f346c488430ebe0eac1ab88550fb202746ae4bd18d6219025d8c2c5057e3574529465b94be012402685c10cb617124e6c80710bd196e53188a50cb629dc2ab8a5709d2172c5e88a7f106232ac4e688031a19273653f87fd0a5e02240438a6b082214b44aa8957133225c44c289cd1b7636243e486c50e6a299c53785f3176136ee53f8089010e021403380690ebe1e9442a873510f60d5c3e68a5310360eb2686c089010e361c35c877b103e1f343a28a6714961ae44e18a430d4e34325e8c55714ae14bc400885f17a236de6db8a729b731acc2d5c5ab14cd36de4478db59b56294a5e8c75f0112021c3c18d2d14d61ffc208852d12aa26644c286570d0e1a345e8465b94c6229466d8a7f111a294c6b2865a915302240438687115136ce3af87c89b631d143e4496f92e225ba6d7c015019a245a6d6c7ef08ea2eb4184858e9b57292c6d4c087010a0dac6d3c2d1075936961ba88609a4f29bc3be87c8914b229453d8d271b4733e453b4d2d8f061df453585fb14dd349e4528a7b1b46021c0428d2714c6221c6964d27914a369453d48a5914a01a40328d269b4b298c44389749b4701a403285e29b430d7c5274d9f8112021c40e86870d721f243628a6b0e22363c5334d9d91d2067a6cdc7611b3317ec32b4d9786ae21826c9c0971b2536560438085111a292c529836b0755364e1ea85229b2336143f84d8f827a301a6c6c13d0c51362e39a8089010e1f326c4c089010e1f2a6c3c089010e1ae43e54d7f8d661e8a6b9cc0d128535be04e82809adb2724673c9ad1305337e09e827d18963022634c7350f492f466348a669747153c04e8cdf1025253e3068706914b01a403288a50bc522be4348a76914b013402485c7114a22bc400855a915f019403485df0aea22946b785c91746156c52d8a630b2222ac457826b149522be40f87ed0a6213942c88a1f13b622bc53385ab129e1e345358bd314ae10f422283d319ce00624a7c7ed00ce012c430870f06060782457c6870fda021c0428069143e012c4ed86b30d961b14535842314ae29cc3ff841109a214b44a788af125610ac1ea888f07a6294c00c83af04ce210c5e849b98096276c09081549157296c45589b9148d22ae159825919fe02744a588ab120a09fc52582d104d235b2673c26d149530663658558974735bc3f8806500d2177c2bb88a50b92164450f89db1ae62e8c60c86090c1600642ad804913b6339c16b80af0129339e043808519cd30665358a5b14c614c445285c90b22021c0428a6717a6295c6bf8c1914ee16ac40d83ad075e21744218d38983330644524d858026005430b4ba397461fc26c1c951137626726b9c7f114a6306453b8d7317472f743028ba314ce158404a45ab8d0e16aa6b9ca6300d2287c6b98609084a1564044808701061b2c22786350f9a36026b9ca6b14b614c45338bd314ae35cc6bf4d81911e29ca5e9c7ff09ca10441f0852d17a6140a6bfc089010635fc1e683c7089d35fe044808300d2287c02689db084a100c2274d7d8d0e1a24347881f14e6290c68182d9085235ee04e8a469833203c2ad4ba3943e276c3078ba2928b098430287f091531f2c3e687830e8a29ac3458a66914b296c4548a770a6a16440348065009a012453185e30b8e22345298d79183226ac45289451a82292c04e8c8d148d35e604380850566339a60cc7f90112021c04288130d0e222453987cb0f9a217442183aa915322a44108979900a292a454ca5b0b921644454490992123502454cd75148e0acc2728537013a35044a189451292252c45788a5115222ac4a788e712f22414525880505a20b4c5298a43103a306429687ff199229ac3598a6698331a1c60c8a6b0d7e1acc35c8a5714ce29cc019813d08c5306634384070112020c2088a570d96113453383d5027a30626bbc239033935d64688a4a9ae7223c3688a7291a320144684d6f809a01242b985c09adb294c18b8a4e9ad326bc5f08cf69ac70194024809301a1346e684839b1a360d2a6afcd0b14a534e6034806700962004430885f108e211469c82f903c204ac0968cd10e0d34e6034804d0e161c242ba83d108ed3426410839b00ce019419b88d106fd340e04480870efa1cd43e44ce594de17d40c985ab19ca189c4b988af12fe33bc40084290c3202240438083009a276c4598c210f9629ac3af8657080e104452b8557089e296c20183c5013a0f1c52389b90fe133c61f0850299df298c53f85ab0112021c034806710ee29cc3e587a51006)))) (q (q (ReplayFast.packedGroup 6 0x26ec4c54e3181ba0ea2717c80710c138b60e7822c9c57038c1864e2981f60c3261ec847187a2122713c7370e72016a712c1d70615388e0fc81e29b3310446cc496781b609fa45dc04712ce22ea710c5d71c3f13a42964e1d8fba189270dc597162d386607b83ac9c2f24bc2174e15831e25424dac5f31635248e4da89229c270cc44234dfd9bfa2b02708c127024a0c2a707c1e3061538360fa830a9c171e344334e0983be0c2a703c32b075137f61678e01100a20245918dfd164d381607980dd0215380e366881e9c030b3c6454dff89d22c5a6fec87110d22c84592824f06620e9a6fdc3f70c813096189830b01c22eea3aac74918491d4e3a980590ea936460498d90924f26cc4934df982ee0aa26fbc35b157937d63fe8ad29be71ff45ad4df180ae01543ab4def89de16cc4248cc70707161410280e117d6016a1c0c5cb15510abe1c1807107010a9e15787e9054d235e40588d69a9f18444058d4e9bdb08940f14deb8b7a16ec02d4de980ae01641a54de7900220726f2c531114d378e14b829301d602aa5fecbfd1bc300ac3224ddf8932137266bc5f319ad260e1a089829bbb1b4c45f4cd589ce151466a499d933a1f8a6edc1450c8531ee0178c7a9bb31e2c6ebc37710c13756013802b0a4533c62a284e719e1374e36286489ba30df44314dcf84b62aea6e6c13d1af6363a6e5ca3b00ed36e600a8017186136362c4858b079e11e26c5c5f30bea2d4a6c1c0e10b1935ee625827c9acf0f0c23c40458cae01143124d61804e03ac60e4d3d8fc6360c2964d37804e00ac29248af9a1629ec1848a77114a29ac4578a7f100e21f442f878314e522be6858a7b061222ba685c30914ee22945318d0b14d621cc4448a7f1abe29ca685c65b0b660c245318a770b22342a690c25b04f934762818c590c51342e533868b14b613944398a7f111a342c5294d01982e31464478a52930b1ffc6904309930a0c246da4bd58d120f842158c510a050c261848d1c930b298c65583098cb634042d98a5b061229ac6a38a67130a20046818bd51afa33924c2c65b1a0216cc52d8d4714ce298c298830914d6164453f89850ba61b445e98a5697ab196c68085b314b6351c53384e514c614c41848a6b0b22200440e86870da2295c1f08bd51acd340653d8cff94c621b44438a5319bb36ac53f4c9389a225fe208865712fe27145dfc92b173300cc2174b97862a21024a5c80504d20ac22d5c9c517310c262d58803114a252c2d5830914c62e5c6c58caa919b05f4158466393b6287c69e43098cc616ac306865b10062294024804d0b8e13bc3f883091276292a184c60d0096013423a858f1b6e0c246d68bf50eb9198e2d58b97119a298c306865b1006019c02589db143e324c53d873b0c86198c3c68caa8cc7183433e8663177d324e2d58b971926233604480870ef623324a3c9ad128d2e5e35c85ab100622945318cab12971e3442f45ab8cb6164453785ab0d0e1acc35c86bf14ce29cc52b85f50e2625dc2d98a6314b614e42728cd68fb3316431245ab8b56200c40e4663823a2e5a2d5c8030cb62294044808313b601343ec860f0c0a299c2d5894b0b66296c2018d7b0cc634da4a5c5ab0fb2181453d808714c6220c6578a728b571f6430285aa8fb336e43ec894b14e625de66e8a7a92eb26b44bb494b9006207c53d8089010e1f2c3c18a7f10de25d2455c86d14f51f6653788030cb6276c50f804d0b2216cc6dc894b1a8e308453388b3103e29fc677882f11561fc427a8b9708061f6466c8bf714851f6632d8a630ba616cc52d852f143e01a420f87d91ac1252e4018db9103e34042c888a51006196c2d98a5b1b7235ec533881f056614bc0338069148e36342ac809d19fe252c4b889051b96191421a86810cf61e8443182a11495372e32d89db143e04c4140825904b61fc45278b970af6047c1884d8d8566196c2d98a5b09ca164418a88430c82190c1ea81310a06252c4b889051a3135ee40f8a730096013430c84290eae211c6bd806700ca0b3419b8c1705b20dfc52188630d4233ba6c4c5f30d1e36325d5c0670096276c50f8baa977f1fc4383870908ea04ac5df46638cc619cc6c447058e0a0c4a5d5c12d1756078a6dbc065009236c604880ce9277276c50f893a9b3f09843f84d6590e629fa6afc7831399348629686571a371c044aa4c698112020c50f806908a611541f584248cb7196c53b8a6318d221cc6b28a7e98d3196c53b8a63114a21cc53f8863111a357a618c2730fe1260e19b837e8cb736c4531865b114a012c024898314fe20044318821103a217c6db87b51a36211a4c1ca63130635824c2c089010e019c0348d8918d21f324c1c65b1b62298c43b8a73122229ac3fd8dc914be173c418884f130a21546188982930b021c0428357118e0eb2488c8031221260e4c189771b622614533865b0112021c53585f31b3e1f3434386d11a42195a6cfcc17148e021c042806700d2210c39a83af0f4a0b6c6c48a43102e367a6e4c089010e1d7c3e48d870e6a29ac3b58a6e9b8725e446388209b63012402685c49a13022404387110e361f1c3bd8a6e930b012402685c51a1229dc4c28a631b8a02240438db09a1326144528d4712f2298c42f8caa99a31044268842a930b196c452806700d226146e38dc314ee372c6e48cd10f460bbe40182ee977f) (q (ReplayFast.packedGroup 6 0x19ea776c7450c813bae27883f307a53ba61ae8bb49dcf1fb41554ee5942629dc76d8b5e9dc714f45a14ee190063b7276fc6870c4d3b7635f881c9db73b0c2de85bb1db32e4c76bcc67108d02f64ad856d017a15aa76ac16502c61bf2769cb390b962caa768c37d1585297e52f8011001a003c4c84ecf8a6e14f458c4ecd84b62572765c91d17ce333c37840bd8a5a3b1c4ae80bd04ba226c46a4ec98ffa2c9a763c5f30bf224a2762c83310722cda761c84510920d145c94ec182be067275fc26b03053af64ae89c69d772fac1e9849d09362112002c5f90bee17cc28183e1000924a62548005882e00144944eb98b4a0f8c2814eb790122b3a75ac461126f226c49b4eb39632172c58b42b99d660b0c15c8a809d672a1c15e8aa29d632a0c15e8a9e94630c5c5184eaf906620c456d4ead9d5a174c2eb8b289d5b2d142e58b3683a307443854eab9682165c5994ea9896e13042294ea7950e1a8457d4ea583be3092751c0a7067e0a52750c2c715053a7e565871b158d3a76019819e9d372d142cb8b369d332d443528a9c9d2f03dc0854e958eaa016c749c3fb0c8d3a461128229025d3a3e0bd86849d1b389c3834e8b80ea12f4744c70f14560782743c6bb0cf53a16416882915c53a0e26084bd07a53a06035806f0bbd39fe26084249cfb20ac4148b2e9cf72cf42cb8b2e9cf31fec5644e719ce239de5b1871b16a139d63b086ee9ce703ec0674e7196c639ac5a845618ac2299a737cd8b0e361892736c9a7133e39ae2fa86249ca7394c5ae871b169537860148de0973313445cc4e698052009c14b4e678c2a178613287f08bbb178403985dc9ccb01bc03585e29cc720b44138aea9cc313c430987f09cbf2dec72ecb410aa62c426bec5431af9396e307867a97db2fb459e4e598d421aac5a64e57852a0a6c13281569cab0b045414e538e2a1c945a44e51800e00241394e4f9672165c5954e4d8a4603b428f4e4b84ce13cc3f84a3b914a16c451d4e49905620b456d4dcd83e61c2251fc3c307de28fa51cc01304ce28e26bec53d1681310e02b80ce986b00a4013829a97a700c40178684947f1c1c515875c9453047c5144a3d827a304251dc5750b6a28ac02d4a39814a28de14b82950402055a51ac3ff0a3d28ce2ab86bf104528c612d82b5145f04f413e4a2d8aae1b2c4114a2b8e0e07e43874a2983ea0552513c13b180d28964008d7c94471a3c6e64a218a662f4a50fc309108928763458c428033283c00c4a1793ee287a4fdc9ef143927464f389d0938b285c4e249bb93fe26ea4d9ca13136526b650d89ac934f282c4d349a593e626924d1c9e31345268650389a0933f280c4cf499d93be26724cdc9eb133526464fd8990919b202c46649d386be30d226ac80309a901de4ed807692e3276c4b8496393b2258a016c0250059245600d8914806f009401b4039804a00e200ec07b003901de4e980768023004403b400f801e01da006c00d00ed006651c8018943f28b400c4a1d945200624e8ca250031271651e8018937728c400c49b3947600624d6ca3f0031269e51b8018934b28ac00c49a3944600624d0ca350031267e5198018933b288400c499b944e00624c8ca2f003125c650f801892c7287400c406d80da0062035c06b003100c60188018805f00bc00c402d805a006248ac9d1003101be0378018808f24540234005922a0012450c9911141226e4d3889a9163269c45848f1936623c246fc9b311bd23764d688dc92bb26ec4ce43bf93760efa4adc9bb12b9242e4dd890a91b7271446d48b9938a22e248ec9c512b507c648e81f08237247408d490f923a243a467c91d119d255e4b88962923f25c44ab47e3934a1f8a47bc9a30fc523764cf87e291b7266c3f148bd93421f8a1dfc91f077d07c647b81f08237237408d48b991b6046a023c8bd008d22de45b8046914322e402340059142001244dc89b00092fee30a8bfa999f20dc6674cdf8d4e337a022c5f30089335e3468cd6984f1ffc6134c3d810a30f26c8c0911b212e8e15f8ba29b5f13dc6d74cb7806232da657c087195d310e3fb8c429c8f201c1094df98d9a0e52466c26b1199363e4058df891c7098c47149459016251265ec68f1b1d2fde3088cbc8a53200c294423b80fe08ea5fac60d17e90f9601183e487cf008c1f344d58c222fda269c08109a900d604084d2803b007401a4bf190522fc23edc2d70fb5377e0448dde996b00ac65a4c7d901231f24e1c6c1138532ce0158cb2884b00c4212441f8062107a210c0310841108e0188422880300ac20044e18112138226ec08909b9137e04484de8153009c05440ad804e02b2055c0270155094e043825284a3021c1284257810e095a086c085021900de0168036821f02140874039805a00e2085c08502152f960188be4830f00bc0c34181805e06021fec02b07f902be01380ae84ab021c12a415d805205720c2c02f030906260178188830700bc0c144038056100a1ffc02b07fd1016015840482b700a40ad41578052055a0acc02902b1055601481549c0b02147024d67891e359a1a7c02b069d391636688229c8703bc2e38e4180b20d5271fc4730b0938f6239870c9bfb37f41af8ac09c771cd44234e39898a12dc3e54e378f8a12e43e64e3588e618343c78706933311cc263498f9332263a719c1a5089d24064d689009317) (ReplayFast.packedGroup 6 0x1b5c4114f7f87c63dfa839c9e713fe41cc50d907d10f627ba83ec7ef1a6e0024003800b20e6286c4ff8c2b0f62156483dc6d11ebb21dc00c4efd8d0e002c004800714063d74359873b13423bf450550798bf6261283bc78f1d1141d625e858ca0e71fbc69b87e900a2013c422884913ce0984134834b18fa0dac61587b110c21ed41688051009e3a5c2ac82a7075a1b5c1148252a0e300240038341066209ca674c7ff19d12e263b08b88918704fc461506f8e7e1cf402d506d80ae01543ad4d1b9a361972835c7ff08221a6c019865d20d30e4c21750678da21152832c3cb096a1092831c413082a1bf2830c3470692016a605c847108a0d1c1a48c0a9773211c422864301de2ee282fc339067637ac02d905d893a211282dcd830b66212442283390676127402d4ff789ca14dc7fb505989ca14dc04e8c530a0d415e1e08424a0ab038c18850538fd20c3418981f706a9414618681f70625413e05883110446388a826c1510c85411e19282b5027a411a825cc73132941262fa90051a59411e4ba89010c4e1f7c13e504586ea0c2a821c3e109ce41068028624a07f20b42358adca07b298c007800d137540ee3ff8b810cb93cde3068f36a07317e412e895ca06f0b341544c55863e167413f8c550a0940d60bb82d303792276290852301de2272601cea318053a263f68e88a0671dec33e503182623042817c2bb19bd40b616882aaa037236c80d502b87f62f42814c08100f610c452a50278e8a211279ec7110e6a3cf2812c4e70ad9408e2eb8b34a04309343e4501f8d3a2a4280ec1fd04a5406e47e8fdca03324742b550178a0e405662e88f6a0270adc5e550118bfa2572807c2050695403621b83c107fd402e3508d2ca0130c546904ff599ce24c42a08ff49a5b04f4696500798aa141a802cbe1117917563a785d4a0073d8c09e8a64a00325d43134fff8c0e1cec014802b0c8d3ff62fd895c9f0b011c4a0431d84b60c747c24ffb98ce21227fcca3116553fde04e85069feb10447f9c6570fba14b27f8c6b30c853fbe2ff81630cb13fb61e18feb891e0ffa7f4cfaf0a493f9e208842a9fcb0f546534fd99fb210aa7f1c7eb0a493f86247858c9fbf190c32386cb07f93f7615d8bca9fb713ac2964fd991fe24aa7ebc803100a2b227eac4e912b93f4e272852c9fa309b413589fa9467200c5194fcf857633ac78a88b49f9b12d426f4fcb9ce616327e4c5571f153ece7d985849f8f1ccc3204fc58c8e28a43864fc389ee09b43f84fc18d6218143a286429f7316647dc4fbf96be17d45a64fbd84d63eee30a87f09f7302ec2b64fb7806610b27dac0fb01293ece07d858c9f6305fc3424faf81be022c054496784b6259a7d6c73b1099259e18e89669f57101c2174fa98e76191a675c25b063a33aa7d3c35d17053e96265840d085d3e8e07b85e29f431cc45134f9f891a13727ceca47001a004400789a29c37169c70d4f9b87f2329a7ccc80515a53e5e007899c9f2b003c4d94f938d8a30aa7c8c76b16ad1ec616887b09f1f11b426e4f8d87f219227c5c3f90a3d3e266908f151f0f04cc5d34f85813e0a0a7c1c70111793e063978ba69e7316cc422884909de3ce41c14f7f9a2e0f6c5d74f7d90061a127bdcab10ec62aca7bcc09b016d3dde18a88489eeb21244238751178d3dce256852c9ee317e42fb88969edf2cec3b58b3c9edb1b1c3e24f6189ca236a64bcb3f0ec62cf22f5c90518d63174481892f17c202742a4803307c23d8464b85eb08613dae1ea86449ed3181c3214f67824a07827b2cc531a813d8e03d807f033d3d861f086a70a061f746044f5f87722572316c3e10c593d76501873b0e8a282c3b18a0e9eb72d2c3b18b489eb32be43b18afa9eaf16e464d4f558c2a07543844f53813a0a0a7a8c4e511b93d3e15b8a869e9b03dc1d54f4b8022003401746f58de2121437a40bf817e0bd27a1c6050e663d0a7a4c6070e7e191a7a3c03308613d163028f438d62190a7a0c13d0c593ce61a28c6717d612742c68f390a493cfe6158ad08707212442283830b113cf64618b1e9db33b0c2db85b91db137be5c988469b0716cc4248845040a13bc69b8def1b061cec3a7805b01c203ac2c685251e7712f46b34d838b662124422820509de34dc6f78d8301d6016c5f5858d1e73022c7394d83840a13bc2d98d370a4214942ab849d07fe016c1e18d829e6f1dec33d45a58b52169445a4f35857a3c5612d8f1489ff0a043ee84ff0c513cce15d8c57813a315c7964f318d66329a797caf50d662bda796c54919f50ba637982e90add3cae4f78a5315f2211c42485bd17253ca65348bb49e4f1abc5844d9398e631dc3148d9305013c9604b85229e47058444a4f218c0213b44ae4f1f89921f3278ec4c90f913c6e32286410406055278cc7450f853c5e65f84dc9e2b0c6c493c13904f9248649389209e1f1cec7878deb10893c4e57682d1157d3c465ae84d116193c3e3a88607108e08040fb86470e121c341f984bf19713c3600f802105013c2e486895f199e0bc2784c6070e762114423864109363c1e07785c09e0b156440e4f038302005c08e8bfc9e033c0458c8533160d3c06298853916053bfe6158ad29dfb17ec77dc41113093be636286429def30ac5624ef585a22b0a779c4c3083d3bc658689f314ae3b6a70bc0331c2d3bbe30286b31006))) (q (q (ReplayFast.packedGroup 6 0x428e04e8c54a1430d9484dc331061542664758027005239a61a0829893c715444ff49db9cd2278a475c0090016001c47589b313b60064847c88913fd41c610f82529fdf0bf40f04e5190fa00624fbc17306ce0a9a4efc1dd0e11276e84c90a31436277c3f487ed005600a44fb8a030c8a191c3da89db10c127de84789df0566428c50d90710016002400388eb136627dc84d899d0d4a204c4d787010fd2276400d8e5110c21d7c3c1877d1342362c32c86571fde0594831509b93be0b3c4f350958e6a384a4fbc00b0012001c47589b30fde00ac013852f0a46153c4fb4f81989e257430d85029bc313a42b549df8012002c00389df2142286a4efd08f13be394484c49df8fde001c005800913be285c6ea852f11d626cc84789a30fd2096443088630f061e2c3c4877d13fe268403b8a0b0fee17ec2ed899109d220d446d82bf111a26a44fd8de11025277e84787e92132428c50d89df1ca22184431878b0f121ee470c80769ca30d941b58e5093bf42648518a1b20e213ec7c089dea0e3002c004800711d626cc3f487f713a2281c109c36b04253e063f4804f00a6211c422907121360dac63e88610f1617042ed807693bf42943f6802b0052191c50190a31436425484c8009000e002c84789a311d626cc028804f138a3e0415e89df13a2093c134836b06a60e9a7c0cde10016002400388eb136609644ec8025003600a440989ab135e31cc63b870104fa09fc09e8137027e027c4ef824f21221b5435e81b713e626840af83e10be61974312840b1f0142968518a1b21320024003800b211e268c3f48315108e271418f899b06ca3764430886307521e2407b8076a147002c0048007214323ac84fc9b3212721cc4ff5091804a00a48484de18016002400388eb13661fb401280290d0e378450186a52125427607e80fb061d426e0278053177a17642e050998016002400388eb136627bc84bc88d13fd42560058009000e23ac2a789b2a127277c848c24f038142363c5878900ed422e33d907f8d021e1c0c05007845e13246d945eb827a17ac1404c5387c2302414087dd200d142662985089e6708e40cb4efd90d6006269bc411186b17ec5c449db853a279a475c7e91e66208479988eb143627fc0038009001630d44e28d370b2214bc83f8f5d13ee276c3f487ed103e3bf43688a03211a27ca83fc52f1e6623ac50d89ff000e00240058c35138a276c69b85910fd216cc2ab899113e620c4274907f13421044674895112aa256c380856b08ae21dc507881f0ffa1fb40058009000e1a1c3628a030be626145b8875f134e1cd4383507f80160024003908b20fd3cce4758a1b0ffa27fc0038009001630d44e289db1a6e1fa412c87ef0fda3ccc2d98dd50aae264440d89f3106213a46f08a03212225444ae85f30bea281c4d39093083e1e3c33e829f13cd424e65489e6a12314bc0058009000e33a429689d1140e101c654507b88a23f3422a4f3393fe27dc27282b30b2209643f6800b0012001c83d881b1bc2280c799908f134609cc62b82d3027a2672847c26113cd41ee4ff89f70a62276c3f487ed00160024003881d1dfa280c846907b134942360058009000e2884503908b8d723d7277ec9f709ca002c02980290c323f7c3658efd13e542261f0813d1a3923ae79988ea96e71d7c4c248eb9a6e002c5b987e90fde013c029908910c21314475879900ee176c2e08dd50aae107c4f38ca9103e19ac1534ca98fd21fb414f881b0d0123ae003800900161fa484488610ebe34dc5b989ff13b61fbc02780531342422c2ed89910b8213a46ea855713ce14bc4f98ce912aa1c0420887ff0fd232a440f82a70d0e23aa654c9f3082214bc3f6800b0012001c169881b133a37846548a030be62612845c00b000e00244d087ff1a6e30d44e28b731cfe1fa48448861098a27ac4ff89db04b200ac012805300ee177c3c58795045216cc26f8a0b13ee20dc2fd84e50a62279c69e8411134a113c226881b054d422669b80070012002c5b989ff13b6217407e908921162684846807706f6279a846c9ef01fa21741ab89eb0b2209643f787ed13b2013c00580090036014c00380750bb23a2c1bf89910b82282c13084e9107237542ab89a30a5e27cc18b8ce912623c2a845c0fd0fd21fb4845807509820dfc151c2a30d09422e3f487ed001601dc113867d0d0a1afc20f4b738fd2218c84489ef176e08ac4ff888f141e1e2403b837d13cd276e3f487ef0016002400385c90ba6172c50d8991176e218c11589db06f20c14845807693b72edc3f4886304561fbc4ed8051009e014c4f3837d00ee2dcc845c4bf0b1d42261b589e6a10b1fa4840c36510c530d64ff8d37009e014c41d85c50fde171c6ea8557186a279c840888713dd3cce13489e6986b3ccc0058009000e206c61a86b9210530d60058009000e421441d86dd186a21b450d50879daa197261ac7e900a2013c84385d90bb601dc3c58dd910c20db41bd8351186a3942843c7e90fde002c0298bb713aa218c3c5878908f201dc839c0f90b1d3cce3f6802b0016002400380290c8a1b148414d3793fe1fbc0058009000e34dc4fb9073138a279c44389fb1e66280c7c990829e670024003800b04c2268c2d384e504b24204843899d027a3cca843c00b0012001c842c6d32107220c00c508185a241fe3f4881ea0fb) (ReplayFast.packedGroup 6 0x16c3ab80ed02a20a6a507c007141e0d0403589f31437042c1d74a1392ba26ac4094a0f8682280c4f983ae94070d04074884893ff03941d549f581d2042a4f3c9e713e70b244e849eb81c603424f3c9710682279c127824d13d6211a4f7c0ed015527ae0038c1d0e8a395c076884893cf001c1a08c3d075d268e43889ac80ef1cd400c807711d726cc3d4c889137513e61a48848826f1834403868480ef001c0178c1f13a1014e14a829905b2055a028c6d70ab1013e1f183db174900ae09d8135174d00a6003897110fa222c4e28ffb13f5009e003802f04b2096c4e8899b004b2024692401b826e0974140400b86d6002616782a6800f0024003800b0036286c84f801b14361ea44f3800b0012001c01289fb18561b447ae89fe804b006c50d887b13fd006e4f3800b0012001c404801b13fe00944d9908f111a283c10989fa804b27fc00d89e710121ea402880290d7e30ac4f7888f141e1e0c430807706f60944641401b93ce2024475800b0012001c4ff801b1366423c44689f5141e27ec167836b219d006e4ff89e71012002c0048007004a006c00c888f18a60b444fd401b93ce20243d4801b11d6002c00480070da21df4846881d0c2e0df42ab87f110c6176c27c4025a1b2009c4f388090f520144027802b004a002c029885f10c239fc03b837506d612dc2ec834b089a21242ab85c08f534364871801b1406279c475800b0012001c4f987a9142e42b44c884e91baa27bc84b8a13100a009c4ff89a30b9621ec50d9093134217cc208868d19d226144a889550ebe31dc380886120760dd416989eb14622672849cdd513de27fc4478a0f10f6286c0298d5f212612dc26e50939baa27bc84b8a1313fe21ec50d888f141e279c40280510d7200a43c188610f960dec1284dd5800e002c00490d913e6438c00d8a0313ce42644d1909305660b4416789b31baa26743fc86a310261f9c09e8033135e19440cd815f13fe279c475887314360dac15850938012001c00587a9142e42bc84989b2a15f438c4f388eb00122014857881f216627fc62982ab141e1ae486a5093901e37543f390e69bab001c00580090f52285c2af8dd48f5327cc4f3800b0012001c3d489b321ae20248498a1aa1af006c501800b0012001c3d489b30d461fe41f084e521b2438c87582b3102626ac6278507212e27ec84c90d6a1d7002c00480070f5226cc873c9ff13eb002c0048007111a21cc4fa4c5380160024003888f10ee27d64fd89f514351ea600480070016009c4d1801b14060f8427290e3013a141c3d4899d0576314a3d4c94917c2250c60689e7100a006c50183e100160024003802905a6268440f85f308221ffc34686d30c4a195c3d48018a1b3002c0048007138a439c86c89eea1d3027462950e7800e002400589c521ce286c43689fea1cf27fc4f3836b1012001c004800b138a23ac43f902d142543963698824a1c714f44ff49df8c1a1e444ef4c5b8f1a2182629c6a707c2316c6294321864204fc14250e189d2172c2964197846a04ec0cb50df8d1e10441f08fb6a1bb0c5c12d8a22a1b7418c2964327864e026414250bda17a060a4fac9f513cd435e04e89a2a17b08a485e50b3a1ae279a857c00b0012001c01490b3134242bc00c4c53827a314c3ef8c08a1a30f642fb862880ef01dc4f350c99f4a3b52857c01b14061a243ff85f30012001c00589e7100a23ac4ff90af0aae27cc20890c9138a42b44c884e90b9614b44aa87012075432644189fea15f1ec44f349f591d627d2848c5a7114d40d63bf87068053279c01280291e631b0481a4a0b8b0a281e262870693c71e4c2ec886693b7169c79649d986ea219a00dc02b0016002400380291e6226cc00d89c510fa283c864800b0012001c79889b30036271443e8a0f110227ec84889e710d2286c1b58809005600a486886470c8a1ed4430401b801600240038f3113662764015801b0052423c50790af0e8a267432386491e8a281c4ed85f10d8e26844f987f713c6425c4fd8a0b102626bc38086590cae102c2078ed480ef0dec1be80769fff08a41584f3193ce002c004800721b6006479882d121c13cc60058009000e436c00c8f3121ba3ffc86f90e193de223c4ff50df80160024003801913ce201447589ff10ee286c63e836b10c20aa411484c50f3d43760058009000e436c00c89e7100a23ac4e2888510d627ec50d82d113e9436e4f3802b0016002400380291f26374c4f78745138a436644389fea1af23ac15650d5844e060a798c02b00523cc2013c9e711d6009c01482cd052d434e20f8684a1a31f944f388eb0012433e430878b03060ac2505c75f13ce1f943038a0b0ed6433450d49db91d60acc15e89daa123279c16786c9212143361b58860a15f1d1485750cb8232044c13e4fa98c0e3ea2864c6b1194d129e25384d2a18f0cdc14c50c590523ff2861c4e70b3a1412493c321124d430635e867ca17f077418950bd84421c2285dc22b070d42e60ee837706253e1e0f18310827304e47c350b78d82208a7b2c09d0a6e3d9285ac821103a1b3416e45eb813a17aa629c13d0d4e314a859c6d3212142c60c08684940f00ac01486870d32281a857c02b00521b2432450ad8056009c2d990ab89de1492854c29707360a62851c4e72145429e3f3885e940f329c50350a58bb61612824c6a12091)) (q (ReplayFast.packedGroup 6 0x139487a46738ce62eac66cccab14c52eae3398a730096013467f8a7b09fa29dc18488450eae1f94317881f1b8e2124430839b16f7343c5294a258d2643d233ac5df10bd19ce67f8a7b09fa29dc18488450fd61f946a3867314fe19d43da881d0ac222cc52d855711321492459c89314d6351c5338a2519c919d667f8a7b09fa29dc3398a7f112629ac6a388b314ce0c2442287110fd61f942f88089010e217c3e585c90d0e1b4452b84110cea298c29c88990a3e296c27283e10a5a1894639895091330f1c5c4467589fa29dc67f8a7b010e02243e586871a8e3394533467399fe29ec27e8a771a8e299c18487e5009a213c5bd860f0c2224446c385610cea19cc44c84031756290c66c8cee9757012c6ee815b1fb522663f5855711312dee67f8a7b09fa29dc6e4884f1a8e299c044808700ce01a453587a50ff61f2c34386d114ae104467f8a7b09fa29dc18488450e221fac677804507aa0f8428f8a5a9153096c15d8a2289fb13f4671455d857e348227ecdc119fe29ec04480870aba29ac27e87450f9a1b1c5318b7b14ae223468a8a5289fb355c67f8a7b1a1621143888849062a340c2ae8d851756299c5358a6f11521fb43f585f10112020c033806500d235e447790a11f3a293c41b825b1446290c27e86250c4e0f540c9851f14b633dc52b86d508a913f63fb87eb0be225cc4be8be111b6241c4d7827f04fa30ec04b819309fa148452d455d810e02243c187c90e220134307860519fe29ec6818c210d760ffc52b8a670c9622bc3f585f10a7e15746aa851f14a6298c52d8d791ad227ca2aec80f0fd61584292855c99ff33fc6d14d159af21fdc3f285f10d2e104440989af0e02195c3af8d14a253221c531512790da298a6d0c25b1b42292a892c4071e6d1a0e3f28682a247202c3f8505788a6415c22a512186be447c06f8b8ea23f0b2414a511d849e1f12849c6b72125446e1a28b9299971a9c09e8ccb1461446640286d3222f0b4c40f5115866e098c1854c5b900e316a889c7130ddd3fae5bf8feaa2230ab486a82aaa21f03b465a910d802a02aa885c1df0e19440e14b829301d6440a884c2630526441e199833500b54416132860b052e0a4c321864501d61274881c20500b5264e0308992a20309bc13889d0a1ff219c3f28708989b1b0462650fd8fd20c3418980ef03ee016a843cc0d11fe3fcc29687750fba13ac8434ff3981a23fc7f950fb85b200da87cc55921ef00dc2274cfd8a6e33f287ac5411df533d63898cf4a1e7182c32350f189ee13d44e850ef893e03bc02d44ed89da226a876c339108d43ae4248845067630722a5c4e70a96284a27cc4f91725439e0ba867c9a9b1cbc6a650e395923f5c6a150d991062b3286bc79906da2182765c8351d9542ce525800f001a00444e850af8c12182c4e850ad849e1f3284fd09915fe21d45b7509990d22204580509784ce18343f4826517a609841318e8909260f0c1e4867b0d0a06046dd90938d7a1d7283ac4ef20ea331a847c7ef0fce0ab2832c45520ca1142056c08f0159423607580a8a10b1d84558506f888a32d2830c6d314e6417e6878db4a0b720e44ae503b809601241b58375069533ce1f08cf29ff70a5c0478cc49fb7021c04181bb103606da1d9c3b31fb5302e033806500d2138c277852d0b96297a003c00718153fbe003905a9f93001c82f4c03800e300a7bac00720c1175600385d49e97001c8374def800e37ba76dc0071db52ee60038bb8913b001c44e4383800e0e0a79cc0071ee93b660038ed89933001c64c4f0f800e3d2a76bc0071e713a560038e949d87001c7614ea5800e3c3a746c0071d4901b6003806c9d03001c7404e27800e3a3251dc007147501ae003806a80df001c037402f800e00ba018c00700612f4e0038bd2987b001c61e4deb800e37aa3aac0070ea930960038c249bc7001c7134cc5800e378a652c007198930760038c1c841f001c1074ca3800e328a633c00718cd314e0038ca4978f001c5e34bff800e2ffa02dc00700b52eee0038bba9727001c5c94bc5800e2f124f9c7f9102622244548a7291d70c54141428b81de038c1874029800e25c414580290aae26ec4d988eb0032083c44689fa91d70a2c014855711d500a676b8849005227cc3f78b8918a614925c4c49d07fd22661ff85248517001c0148ed713e61fbc4b8851f093a0ffc7fd8c1d17260a2c4244029a076001c76b87ef005226cc7e489a513e61cec4d38745003225c42ea87e90fda00bc018852f137613447f7852507aa18e434089a10d2617ec2088899171140ee00389f312e217547fdced70fde14847f7c0eb109100a676b89f30e9e1d140148018851708143f787571be20fd414585249daf001c4f98971108616cc66289bb00323a04447887713f626b403b8c7d210a09ca4f9c845137616ec4f9801912e23b5c44789fa9daf001c76b4e7f891e11da732c1f71fdd37560fe825498a703ac145c28b01512e960038e6493e727cc4224a0f81c2033a4f9c00712e2331400389711376083c4fd89f310f626b24f9c00700de16ec2d984770fda25c46f581f70e1a269c19c899b062a16440038991107226ec3f4825912c6245474084e90b96218c6af835713423c2c2fd87ff11b9079e0f3820693cf07d40f0407793e6001c50789e7068201b44b888ef108e01dc0ff849f04a6) (ReplayFast.packedGroup 6 0xf541ed8455089a1b542038a430cba32f45138135031a291c31180b711de34fa50fca5b12ee29cc605842914d617cc4598a771a9633da459c08514fe340c50f88b30e222dec6f34c0b94b625dc539842914d617cc0428a7f14f6368c687897916f71a1c368905f0c4925e60428a7f0c32022404387cb0efa32ba4bbc9770c32342c6958a77108a25e4388842914d6021453f806700ca01a47ce8cbd148634a4527c80120c2207a4bcc7a71496021453f88010852186413082cd11a2207c60f90610dba44442ab88af802625e2455c8010566207c6d58a5305824184521442994c622bc52b842914ee2dec4554979823a331249dce1d0a0522ae2148a77127622bc52b808514fe201c30c8a63149e1e0c6e24893802e100a214c8af14ae10a45238a4b0d7e021453f88070bd70b3440f4429981629dc4bc808514fe10a43c6880709fa22bc52b8c0b14ee1afc33d8407112629cc455893b14b617ac15d813d0d42333460b87df0c4e292c4be8da911d23ccc5294c1789ca02745318549050223f447f852d0b922eda605c08514fe10a43c6893b14c622bc52b88070c32203c5278b7b8d763712527c4fd0112020c026867b0832156c2018454885324ec52d809d115e295c0428a7f14c629bc2148a77149e290c3618c211b8910a630c80890106013435f8429229e1152527c2bb14c624ec52d8549115e295c3528a4f12fa2f8448389af1992204a49dc8af14ae021453f8a630112021c49d8a771112308c5394a4f827a17d40428a7f0112021c696862714e61c443c186bb0f8d034e0698094938713c41f58560927722bc52b808514fe201c35f8c3e915f22bc539893b16f525e64e18a428ac3147c2b08524927724ec53b808519b924ee5318dc5115f021453f889314ee1e0c4bc85eb100e13f404480870f961f2435e8a43058e00cc49d86851816292c0438089010a29fc3c187cb0d7a290c3e48711112629dc4bc817d149e189c3128cf7027a0f5452d8a4704c222bc27784f309e23a048534c0b810a29fc531897d11d2066c09e888d10fe36545238a53068229ea527c08514fe224c53b8a630bea29bc6818a3590fe29ea49dc033058e1c444bc8a630aa617ac2038a4b127610b4496892f18e626bc31287d1102524ee203897907c2296c3fc893a915f186432588af010a29fc51a851e9277021453f880709fa204c4d789a90ca223fc0cd893b027a367c5234a3597ba064a4bcc08514fe1a8c34f8a77112629ca2f5c5eb149524ee6058a629157021453f87111a1234e453d45eb94c6021453f85eb14ee36a452988ab0f063602455c5eb14ee021453f8da914a6298c0af880709fa19f435c8d808bd722ac52b815f0c32192c457808514fe201c53184fd00ce019402480690d4625e451a8c410fde0964130893b04d209b47ce8a4f015217ac60b8a5b120614842928be11aba0f043424c41810a29fc6aa8a5306d6057c40382b0982f04f451e8d211eee29ea51ac15f0c32298c04380830096290c51a826104d6056c0db82cf1a8928d6521815f010a29fc4038d5514a60dac65d497985660b1c16282bf1486294c523836b04c2363a455c15f1496298c27e808514fe161c53988ab118f222453b48ab89fa021453f858714e6298c6d48c508b0f201c3c18c40810b36f469888c714b60c248a68a530c32012402680851006161c51a91510a4e148427883fe8b0f298c0428d3114ae4534529884f0a52290c3538cef1956022404386b90ef61f2a042cd3114ae231c52d8309229a294c427861909fa013453585f30d1a370c6778979010a005427983ff0a4a02343f8408594d61fec53185d314ae14e4208897900ce0194034804d0b0e3e7404284e30fde13bc2788c0b130a451c4b88477123e1d7c47b8bfb1a45161e5318c17115502160328a6b0ff6298c2e98a570a7210444bc884f00d2178c1848087010a019c024804d1f3a02a429283ff0786292c1688c8b075a293c0678da11066161c69e84e914bd370e8a68dc314a5454663c80a8946b00542798a34a24f00540544d31918e296c8a68a530aae370a463cd3114d6200c8a68a53224e1ae4463881e9a6334c4893c84f19b134c6034806700ca4534529912714f6305c7ce85f3109e021c04288c7075a0ebc6d0831506620e2469891190da2290c8178a56a29f114c1e0840291c323840b5514d90f6298a8a5c5f30cb1358e402826909de13cc2788d6312e2452618981250561451e27e806700ca01a441887f109de297a81bc261206d45160ab811d183d34263928a730d7234228a1c4f709ea25c28a0c735108944fe27485d719d128fe1f98a3ea27b1e8c38442139012084a75fc2ab1d7e0a9a89dc6b3103d44e61ba86549ee713d43f844af895e3dca5d9c4f7176544de0a5829888c71ab401982c108c536de27e85890fe2098c6db513581560a62899c4750b09133635b84cc878b0f143f849c39386292a898c2bb20b144be34985fb21e90f361e68424a25b16cc32d512b819a0c42850c71b0c4d417e1f08a569fb7058c44d4dc98fda1f9416782aa9b8f157c28f4dc18a7e3bea6c3c4e51df535a62ab80ae9aaf0f1c2014cf58d3e33d2693c0cd0b19345620880449a1f022404387110e36349a682c3c707fd338e04380851a0919ce81d8a4a89fb19cc67f8a7b09fa29dc18488450e6a29cc82f8cd89757))))) (q (q (q (ReplayFast.packedGroup 6 0x1240434b71910e2bda002c4e50009230e2738c548f3b1b8c737479b8e3e230a341c7fb16e119fe02480df00b5170e341867e8b7f1e6c03a879c817b16fc02b85c2805713a405e4021804200aa027c021009d315612d8c54995f1a5c6e04cab8ec244ba63dc7ff1fe531a629b90de98cb096c8514c518ffe3fd2620c54120d528fe1e38a3e984728147944c218bea444a60bc2b521b9249e15a892698171d1c8154bbf90723ee2513c5391f4924a63478a2687770eec49443bd877a3b1a5d8c8351e412dee2628e8a96e317ec5b84a7f8d1e3e8253dc6931a6d29de2fa8cf494e714d46a04a6f8c223a3a535c615221504de3c6813693ef0b3c4fb4a6784d24112531c8011f31296e3048eea913308847b346358c6a226252bc12b1cc9279e08f89e694a713144314a4b8092003c00680111341291e4428abc948714dc85149f381fa217a4ebc8831589270e2608bb693730124007800d002227ea4b8cc65118d24ee1be82b0918f01240068011001e2f4a3fbca9902ee2d5a339c04918f5021e0078f0e80970554323404994c6012c0248a6719fe29ec0438a771a8e3602184c8cf12990226198884880970124533804b14ae021c53b86cb14a630ac52540878612298c6e28089010e291c3e6465b8bfa104c32b44fd87f21492184ca630092299c0258a570d8e371203cc2c906d60aa2034c5a71bc90196009814b1989012e0328a7b14c6012c49d406580ca012c529804914ce298c6a387f680cf09bc3f8406594e6298c628804b809601945238cd88097012c033806519b1019e0248ce114cd01966d5804b94c629dc67f8a7b1aca298c2a8804b07aa35e403380651089019e5318591225a27cc52d89ab189e3792032ca63148e3712026c0330582067a025c065084e019c535807910063c14025804d09fa01245338641148e270c3ac83091092200c32280690a4a1fc4046828d211901e653184fd0092299c0328641148e231c539406989fa01a427984f1083e25c408e868080cf192c032804914ce298c27e8067009601a40268641148e270c53987590f3e22244478cab14ee294c4008309103e21841cd884880cb01245338a6309fa1a1c29c865b14ee0c2436286cd0d6629cc5218a6b0ffe10445bd8a7f100201e43398647029601944dc852d09c6139452d8525051a1fc24dcc41114c6134429c8e1712a90196531806700ca01a42e485cb14be450c6db467394c629cc025804d138634043ac40798cb629dc343804914ce1b1453986cd14861acc5358b7b14fe200418484fd00ce012c034804d00f2191c4e187590f3e2184339884880f31a1c0248a670d8a29cc3668a430d6629ac5bd8a7f100210443ff8a630a7213f403c89d70c7626e45148bb1177e303447f8d370a5a29bc2e887090ebe195c32f85fd1da92efe53185390092299c3598a6b08221a1c3628a730d9a290c2688bbe976313f427187f096f710443ff8a6309a214e42e987651fe62efa1e7c3cf08ed28d62d384e51745196e531865b1b89270e0248a670e76270a452c80904d20dd4154465b9496291c66d8a7f1012196c67c8a7b108a211c452903b10c5196e531804914ce291c66d8a7f09fa191c0a58b7b0cb6211451a4b7b901213f48a18d9e949f004c0544a478092299c3a289c2943f098466280132221270e67f8a7a92f31b1447949779a1a1fc249dc88714a522ce40387f09157049c0c046638d66200c4114623823e055a214c3371099021604b829a8107313c639893a8093021453f8a63009229ec43f8a77110e36d2024c08317c226bc2148a6b14c6012453b85550d162ec461d4049810a29fc30c8d0b14c6012c02486231092294c455888f14e622cc1a58a4b00d2019c0328f9d062a021453f8801010625f448391192076290c09e86629167021453f8a630c46294c4478a731a0620042148a6b1bba290c3478ce51ae9198e27e827d050a096404e87f11496358c52d4623810a29fc30c8d0b108a212445583150e2210a4535806700ca01a41a083311b523e746e78a2314860b6c5274083885229ac2f9897714e622cc0418a7b010a29fc6878edf12f1020e4598a7b12ee29cc531806700ca01a44bc80831f3a04f452186d31a0d020e4598a7b12ee29cc0428a7f1386294c041862314c6287c683877d09fa01940248069061220045db8e4b0bbe39cc27786630b19287e1958ce2938722cc8948a7a8fef223453b466389fa13bc23a86630fe115863be819386ca2182041c8b314f6064c0418a630612341a041c8b314f629bc38d862312ee29cc2148a6b0be61864044808300d2158452b89c312f21a1c3fb86248ac322cc53d8a6f0e361864026804b0eb6188c4bb8a73085229ac2f98a630112021c033806500d21a3431283d50ac2138c2778a5f0b9636cc87a48b38c4625dc539842914d617cc0428a7f0c32298c033806500d2342c68188450e2222cc52b868d0c4a0f542b084e309de297c2ef85cb214e1d7c87a48b3810a29fc30c8d0b108a1c446818a6b1166064c2ab8a770d16301a459cc690c32342c0428a7f1a06270c422871114d617cc044808300d21a1c603862503261fde1ea84250899188e30c8c0b1a16298c52d854912ee29cc0428a7f181610a453585f3116629dc5d8868b0fee204c4d88c6b135e1c046818a6f1a7602240418a1f14ae352c60386250326) (q (ReplayFast.packedGroup 6 0x1ad420f4e9382fa05bc37045138a260d1c1a48e928a271fbc14c91670a2645a62ea884ca2cf1fbc0538298a2cb0cbc196805aa2c71ad44b851618fd6191c1fd851122bf21348aec33b0672016a8adc849108a0cec2ea515988b22ed2749c7eb00b61754749515786be0aa28aac4111a79454e068805b01f20ce48a8c1d30615453e8a78a910d322d1a8a7c68b0d4a2a4a88dcb410b262cca024c049223543be02490eea1f7012487d50fd809243f2881c049220544260249108a1f3012487c44f9809213e2875c04921d544160249104800f01240034fef80923fba7e4c0491f91300e0248c029eeb01247ba45d5809217527a5c0491e9537be0248dee9db7012476d4bb980922ee244ec04911390e0e02483829e73012479c4d838092360a76cc0491db132660248c989daf012476b4e9580923a52761c0491d853a960248ea49d1b01247464e278092389a007c049001d0036024800c802301240084deb809237aa3aac0490ea930960248c249bc701246f14d6180923582652c049194930760248c1c841f01241074ca38092328a65bc049196d319e0248c6698a701246294bc780922f1a5ffc04917fd00de02480368073012401c4be580922f9202dc04900b52eee0248bba972701245c94bc580922f124f5c311061603e44f5514d8d761e148a3c41b0b85450e0248087001a004400780310b8544be39a870aa25b01242da85b100b544a627485cb19d142862fa90a0a22708040ad510b8c22183c4d9510780923dd4423820305313e5602480111f29372e02485d90bb6372a493c897116a097449350f790c2315415850e5809237ac3ac50df893a127c292504d809205448268645093a440a86ec7e50fce3a0285bc049220d428e1028203053528d63fc8a34a13f012435f90f6a10b01245c98708a0d7012419d833905f6016c5e3846d0b153e5e02480111f2d41860248f750e8a37ea82fc80b05594116822887d10fe2cfa822cb4111062d9281dc87d11022bea714c0fd1c513fce20784cb085d3ee63f487ed0d02396c11481809f4b21e457f4edf8a7233a24c8c5b10b191bee33a8b6f10562cda33ac82710622cd20d9c0491dd63c3c7dc873b0e6a210c5c9874301c603b42de867504c63b7c188846b05320acc37d86f903be04c40ab805305960b540d181b313223e944448b6910622cc27d2cb3310622db24c8c46b0e6a1cec388899116ee201c33e49918fae26443138b4d1e43223457a499197c226bc3e78b7510262b3a33aceeb1f721cd44c88f0f1d5e3c8456e8aeb0cea20047f9467580923bac7878fb9172616f47ec89911dd63c3c7578aeb1f4a01d403887950ce93e9602489911dd63ee45c98add1e1e3abc57587351e421cec076874310863e94430885f01fa3ca425e8e8900a63fce4448ae69f4b01244c88eeb1f722e4c7878eaf15d603b442187930f1a3ca47d28ff3157540ae4478ad49fe709841588299052a068c0c14fb9809226447758f0f108e0d1c7ba833709223abc5758fb91fe63fd43f287ed0c26218c430899b098a1e540068e1b051e0aac55d4ff58e1a1c1c11281e09fe701247dc8991108e0cdc7758f0f1d5e2bac7ba8491068e37ac07783410026185406a870d0e0e08943c98f29021e3f6442b80fe9fb334347334fb98092264442383371dd63c3c7578aeb068e3dd42488f6704561e4c7dacf291f4b0df455d4f298092003c0068011133526467758f0f10723ca41a08af1165226444468b329ecf1c1c7b3870a9f431f9442c87069da31f94430499180923bac7878ec510723ca41a388431eea12444c886551585264602482e513221c3438382251e661e4c768800e9323012417286150c262644799870b04561e4c768800c9f1701243be8e270e1621847b3c6151e67088c0f04f29809220e47758f0f1d8a0b9442381cb1bde1cd43a180ed01d23c845948889111e2ccc578880105ae0ebc14d8e570362207a790cae510722cc2787c0490b6e16e47ba8dee9dd7012427c88449dbf012419b8def109203b414a4ec7a13e2daa747c0490e8a37ec5dc4e8b8dae2092740c04907f23e2c32086451c9a127c101805a9cdf200c85b4e659002208270ec2db21c9386e3f687eb1f69385e25d83c908ed371640186c10cf9370e3cc88669b831ac433e4dbd8d6a19f26dbc76b156136d61628aa29b670df41bd8f9c91e323c468b4dab84821f226d4c5f51425368e1b7836d1f392f265e48812836b01240da80369b432adc4438aa29b3725744e388549b2b08041854d81882235e63b580449aeb0b441544d5d87c214cc27285f319d235744a84d6588ea107a6b1c3e10a661ff427285f308221a346ae8951130233a442886569abb31cc6278625107a140a6aac4110e3601126a3c3e108221a340224d4589ca14cc66b4d3f892211e269dcadf027a2a1269cc2b5150534de2c7858501c6033a698c0550b8d34b63468689161d348e2f98d229a572dc459d4d29956642145574d238cae1a3c3448a969a1f386c58c859d1651342e1a7858f0b0a038c684c49b0b8d341e41a8d039f06366a680c0eb06a933fe47b8cf998ba3cb267ac2d3062604940c14cef86f633963ca886099c714c4272868908220f842688fd919d13386115879e99bb01240078011001a271266dc21d037d336609e8c5699930f542284cbb856a288a62ac229010f) (ReplayFast.packedGroup 6 0x5c0098403069e100402b8445019e48a41c483850f62203400b9211243d48a62ec858aa4230d3c03a807323ee28d61c28c5324a1203603a826f2422203483a84ef060e28d4305863d0d921ac49144a35901a41d417d884d09de4844137801706ae0f543438a350da21ae41ff8059091e125453591f70b0a1724911922b0262048c3f8880515a6457c5688f6f9ede4916918897519ce18a4341522b89de161435c9223098a172453586d30da241d417d884d06ae1a1c915835f0fb62b444148ad3248a3dbe4e4885510da3dba922c97519ce47fc341522b8da601d491551ffa46247fa341cb49168e2c242088682a3ff18a43ce8ab1027a2a5251ac80d20ea0bec4269211146a49428afc827105e2d8284cc39f0f913e467c88b5e995f2d243b58b46946b41d406284ef002e47dc23283ff088a1b541ba805b06ca14841708faf028e4422406d211002e203436886c50801203690880170d0e491c30586c70c7a1b2435883fd00ae0164247849514d647fc84c85c9098a21141378075002648ac1af8187101a04bc3f882f909c644d49268a35248a2dac5898caf16c14266908924723fe005c36383fd091e1ac4364863d0c1609bc03a915f0b160c1c097818706be3b1e84c8ec6a3ff1b1c2ec878923fd491e908826f00ea005c201834f0802016424a86bb0daa49243f591f724ae13142c0924702ba047c188832b2455491e2628075248e09bc17c924b025d495e00b9211069e47dc8af9250946b28d45ac525596d62d0c4468afea3ef17643c491f6a49316342c282fb0bb21314924525388524946926924fa48a2dac4398b42a49b2d145b6887f16dd492e0c3835f2455492603a9247909a48ac1af8ad11be737cc922c86910da2d02915c2510f910a963f8812f054a203251acb3b16ae2c7451a8aae9be72d1443f8b6c9af348cc9158e5316d22d545ae8b4b246e37cc6bc524396de174c5a1524196d2174c59f523f8c222fca91ec65f08222c3291dcb5b10ee2cea91ccb6916aa2d7491b876b20f148de5aa8411161d48d60c3812ea42348449168845246537ce3fd8df2a4672d9c5b78877168548c66c58b490bf62d1a917cad1245b48ac5b4886d167d48ae4359226a45304bc0c382a50fe1489e4418b44a44b2da44378afa9053209c4148b6280d32d140348b26a4471ffc6f952218ba62d0229dcb450a762db290fc84523f948762e98b38a43710a48fe5219909647f290bcb6716de21c45b55215964e2c844388b22a42309bc03a801706ea17648af92031002484430586cb0c7a1acc36687f1030e13bc09783fd060e123c2c552118bb2457c9018801242213bc2c29213897e217a908c0170bb2457c901836506ea09bc03a83d50d0e0d3c20085850b161afc36b87eb09c60c1c0c3812f026248365688ecf241a483e442888315e548365aa8b4b16422cfc2f985a71a39482e3ff8ac8a2bf4824232915ea413162c903c2fb1099480e1b28375240648165b38aff11162daa901d03b159d48064eb8acca3ff18f4305826f002e0ff424784950b16131c18384210ce204ba8fed04516ce2dac4448b42a3f7169c57951f98ff22b3a63fc80718fd47de2c284ef0806100424a8437098d47d621f91f3892a0ff28f8c2b3055a42ca8f7c05b08da389a8f6c227070d47ae5ac859d165910ae20884e5085609ec47b51e980ae01641a94485890a3e228f3c13d056a066a8f2c6c70ecd44ce27a9132a3c7054416a829aa3c305943b78658a357003c8d54d038bf6340a0dfc24f0d7a06fa8efcbc7068616e44e9835f0196477608583aaa18f098c86351db89de41d46b3858ca3b316cc2778f39108a1cec2ea80e101d641d42c68d670a49475e3e487c3043207cc3648250a133426457e886f16d9475627485cb0a7614b25fec14517f9474e0a6829aa3a3181435b867ca39f02ec5d351cd844e06028e5c6110c1e27428b1c60522c547263e8813d0c4d471e30286b51d0138a607d8269062638a40fb81e2a38b2a3c3558b3ea387211442483450ba947062c98f2ca37f1e2c43051bd82160eb28ddc039036d46b61bd837d002139362918e4d01512e36361841917193dae7b58506a28f1e5c8a350c18f064302461c09d15aa230c57f4f799ef246b28dccc550d01133630284cca36f3a5c1d551b598ce212a8d9c87d16d146c610e87c8a35f039408551ad81fa131411591ab801a00444d64f79898a03f4115800e8207040c7bc51a98f961f0c0ff8250a34f1e0c43251a584c20b2c8c751a3911a26e28d0c8890031129e21684a7086109560df81bd03f609528cfc05502ad46760fd8252a33712d420f519989ca1ff469e5197893e465c1d580e900b607e4702830ea32f127c0ff805b01c60a2c186821904de094c39a81e2a32b0b6c1d383a9049203a402d51938e161c1c09681e0a3230dbc4304caf8ed617ec657518f82ee417a19ec33f067a016a8c5d18b0b1146362778cc723171614062846d00b546263f5870f145622628c3c2d3006d389619c8e2490471b5c2ab82d31045461641b883515b545ce65291732301460e2ab86d11bcd4606423884522ff16ec7ba517da016312c51e517b83ee07928bcc8030d7e207a8bbc1450c8945d6424884522e71d2c7ba5171946217cc3264ef38cfa3bcc340516f87f645b60a5864683b7076c007516b8bbe219a8b3c6850cfa))) (q (q (ReplayFast.packedGroup 6 0x4a2406752c7843a0dec962c36d0f924a5a961d20f25832bec4438b3ea5431484946c4450abd49f6220849509b93dbe66991db01f20a942778585091e0f0c7b74cd3908a49f466981a9251a4a8490c50b18d82200c85852bf801a006295ec80504d21fc295dc9c51dfa26b2950c1a919a649f4950928d069e2f7c91286870da21b4c35c8401080a13d400880590b0a13142e487c904a20d7c5688ad31abb21b46ae8b18a5434a349284b95972a1e72946c34f17be4a0e1ba9281a56242ca93eccd3069e06a4115822706c20ddc10e8371253e163406682fb00da212c93e4b7d96fa2b3a93ec3c7244a0abc1ea928125061b4435d86d524f94a0634387c91d8e3df49408b6316d24a345ad8b1512e6303453d4cd383524a844228cd2a57332641c252b784c231c2959c873167d4a2e5b48b4511122db2669c34f17be0abc3438cd325664a2c95acf6124a14ace1a7858d0b1613d427b8ba499a70d3c95883d51886334a958c5d90b0a4abe27a84f700dd334e914858d0b160044006867319ba1fac27187e710ba285c81e89a7133e1a1429885a719a61e72621c011001a310c201522796de489c5b44d5d90da2c1c59d8d5d16714a8642292a0a55b4ab4419882f15c54ab6575883716c54aae3fc87fd16d94a8e3fc8b570ff62db2950c1a925424a8a954d21715a14a562729048a42f21ac56651b3a42e46cc94a8b6c854b022c15252a3869e4a7c2c68585254601c403a834f0bc61612951ce8500e24a2c94f868706f60db442d91fd0d7e4a8c953cb67254b2bfc4478b42a5470f5472992a71b224a8c90592310fe2096495252a7a4ba13944428aeea54b41045634e859d0a2ba441b8b60a5470f1c03652a1843a08ac91287c8a53f13d427b806ca53b2d445938b151aba2d6a94dc071253301d42f1529590d62d92946ce7116dd4a2e2008405002a310a912c441092a101251ac05700b20d42157c437078210020d4c1a9055e4a440078a35250e4a3491252878c1618f49435225946a06a41579291001e0ddc8ed82fb109a0d8410e822b002e4a2c947915fa2be3e945b7515fa44a457a947c6d10f9212541ff528b946a0abc8ed82fb109a06a4948800f06ee0d847634a3583520abc948800f043a088c11586732516182c31e83f907f61c24097928f1ace09ac8ed8a3501c2037442692950d8a206c1d7929795a2483c5665295a52a003a8d9c86923654a5610e822b09ba4a4e3e491fca52303f407c8cc6a51f13bc0098521054a476a931ce5324c62d3a945d28b251b1854623528b80e20abc27780170026476c06782a52513015c7b7d26707fd0abe0d48017055e3dbc305863d242a4a1c00780cb01fa162c6b3846d03be0ff438486b50d8e1e8a943c26f044e4a160ec812ea42b0ddc1bc800e9edf0abc0d48017069e100490a8f6ea5072b4c940d2251f4b3e945b3522590d64892931cb610e262d9a90ac0fd001e48261bb85e29f971fac42682fb0b193dbe904858b0196003c1b083771d8e3d863689218905320a47b042af802e004c15787eb0c62100c1a780571f961612157c1a91ede0abc3659262a41b398c4198ae8988f08ac1118708855f06a47b78441086e111400b83d508060d3c5ef8057146a0164009800f019e08ac2c58707241a16343f38a6f188e1b5c0ae8c7911a20aba8afcb01110a2da2623c84524620874115813106ae1a1c8af8ec70f920d9c36d92150286311a8afce631ec3457c5b74e799cf22b4a623cc47169e2d444348b4c988f488c2e4862912e6311c94088551a52373c7b0528196de46cc5b6527f8a6a2c9a93ec7c90db5483600980cf0b16003c10e822b101a0db442d858d0f9229bc2718845241949ee36b91fca41b04c4343920ca4f32af493ac88f15893dbe00b840107fa182c31e8057091e28d651a8bdf81fa03e42c54a358026003c33980cf044616343f7812e901b0df41bd800e8353203451a81a9088a01cc277801320ea1484152c0df019d06a6039880d00ea06a41c4826b070a28d4277801317be182c31e83fb236a3dbc93a84bd098a1c1c9199075054a033c93bc05503c949d62778e3f09de01cc03a83890c163dbc135801320ea1fc4067880500aa0794152527395562ae443b8ab2a4e312fc3e44f6f84d6448a5efc073101a28d400b801307fe015c06790748d0721b47b78bdf0d0534be9118b5b1a5e2c528ffce7123fe49be4368b38a4db2aac4368ab8835328d4277880d00ea01cc00985d91722161483a8465097612fc067805501be038406e81e50352499e22285208ca7096c32941a989de005c1ff860b0c7a499c9358bb70dc249943f8812f101206b40d483af06fd49ae403868524d3049c3f852678c161b24358921124cb1fa442f52118fe204bc4048186946b005c908860b0c7a28d42328fdf07fa498e363921ea4c317ec32c525f89ca2b0292ec4e51641493658f85fb1639492e404885e946b48449258a35108a48ce3629219a45a48ca51ac80d242201cc03a924b07120e1431e860b146a48642628707249a0fdc8da91fca4b70cf492cc2c90525495e2728ad8a49b09ac00b83fd1d26493290cc0730026162c06780e124314936097805903c928d6039880d00ea28d4925d2110c7a182c4068073002e004c91480cf00ae03844268fdf24930ff4923c6c723f948ae3fc87ff16ad4846406807500e6) (ReplayFast.packedGroup 6 0x44cc5d989d09dfb42dc14c4c5198863f2c2778c51109a0ce419d82fb1fc2016a628d2d71f964a446218c5124124bb406181a90d0e3de41f589ad138a49443688efc9ef34a4497685c909de0d5c7f692f10b1a1d7c2628f79060e004466e88270e1a26942f8860d14961fec42a89c919ce228a96bcfcb2522310c628920906ea4b92904cc511f964a446218075241131467e5929109de310c06181a922662ecc663858500da01bc17d8fed109a337496b89ad10d600643688c50a5af06a40618c43176644cc036806f25220dd48594fcb9886030c0d4834f17be349c71f92d725e22174262801125e63f2c38682f910994bce200806f24a21b4435f87a2a5e31c1c38587eb060e163296bc22b16fe01b271fc5850b161fac183870c9887211462192d707e606a494880c30c62311c71f8b7b001a271497892510d8a48b2978d2d72522030c6218631188e06a41f98e3f16f6003442e870924fa40f40f081f30f92420a71fc4ef188e331c2c28e3f019e11cc02a80e11e66213438489c525e226b443489b31aff1b146bf52f19c7e1614239877d25c70064441903ca5af030c6218631188e06a496b80fd16f6004400686830d961b1c00c92e3108a3372971c0fd001a21f47ca52d78186310c3188c47035244cc34186cb0d8e49ec71f884524cd38fe27b8e3f001949ee07c806b09ee1622933c9c51fd739444d9468393f61a0c1fe4c43908a49ec0d480c318864a44277928125ae00540069075098a0a949338feaa5af06a40618c4325224b5c27792e307d62e92971cfed0b1a033c02b80551a0a3fd296bd27b0352030c621929109de2e4466e81a90186310c948927b09de2e44008800d2502217481e8feb23da26cc941c6d1210547b6008887f20793fae7f591ed07fd4a0627785850b123fb41529266a4f706a40618c43252213bc03a822b03a22dfc7f5846d00da11142208521054a331c2f180a5043a088c115836d108a1f24971927b02b1310e1a78bdf03a2310c957858516f613146ab91ed80b23d9a621c34f188600442c684030fd61a0e02c8ff483a308ac0e88f66818721140d48683018618c48f683f309de476c97780cd060a1fc442d9251100a27428f6c1a90d0618f406191ed25ae4a0436286cb13f64a0c90c52818352030c9409250a5df2ecc7b78584a5030d9494051ed80ea088c10e929f1ace349c2c6806d05f603141f891eca5db003425e8d2789ee349a940d2d706ee4a042ec8dcb1372220466e528186ea0ddc96b8bb31ede4a02061c8450185300e13082c918060a4a175cb5f16222d5c54c85fb0ed6104401982eaa42f485c569442b9ef610aa975c29b054a1632215caeb16c62c9c58a8ab916b6096c2fd842aa5bb1b1c8d940c381861a0c91992dca5cf1e8446352dd8186494284cc53f0a6a2c0a7bdd2dd164d334e7bd8ab893f7123c1e183fc818727ec34181a925ce13bc1fc83fb23b6334c42c880110b616146b384b31ede030c02d902123f9334e96b82a513f60db41b586830c7a18c40d48cd30fe2176442e8091118e49f4139833d0536478c84c82d70dc14b9e1b6836b0c6243c4973880110b6161424783c324914ba619e8298a5cf4b5c66992e58bb242ca4fdc84513f54b8e05280a3069a47b6103805a93f727ec34191ed0d8a457a96ec53316294b3e5b18b1516d22d6c20884e50bf61d844c251ed9d8e27ee3418631035247b41f984ef23b64b3c42d91d90fe202444fd52cfa59e202466951ed8d0618f431881a923da176442d88451ace4b7436292e30fe216340488e7300ae3f7c8d69296a5c713d427b92c313894b768f6885b0d0618c442e92d70bb249f46b3884503524b743f8858d01224b8c139837b235a337481e887f1b954b8e3188d9f06fe4b8610e9292a5bf2bb457b8a7b15f54b7627a84f713f727ec4e2888713754b5e0398d6717bd4b465b787fb16b147b60d491ed259e13d427b929f00d60dfa967c5890b0a03e46b3924580ea0dfa8f6c6830c7a18c40d4837d1012334c3f784f509ee00bc7b782ad0b160a94067805701c20ff47ef82990d9e0b8a669c7f10b1216140488f6e8d0706a466984ef25221a0c8ed80cd05f603144268f6f0b0a47b41b0835f06ca49446bcc3d50d0e178c5d284c5098212dc1f583ef078e016c85890211af147b666984ef0d0606a48ed80cd1ede16142e482fb109a0c14062830725220d5c1ea92d125ae0e1c85d91ed043a01b41e083eb07de0f1c02d82071d8e3df46fa813110521a1c5698ad1248a21bc4e492cea5b31dac42a52d786ee4a02968c37509de494440287f1078e2e927b7cd67078601ba341c8451ede1a0c90c52cd84c20a5a8ffcd3b154131d663a8f469b6f36dc5574d818e363602628c8691f291a0e7b78cd325221a0c96683888d074b447b78e8519a64a441ab83d50d0e4b5c2e492d9088a146c2f184c5096e426492886d30d72488c3e4824d073a395c3418b6116de2d64589876b10aa31444e44683a44647fc936897312fa3034483868325b72d445758a9d057628f296cc7b124a14b5e27792510da23fb42c252d5854a4b4e2af8520a5a33dbc6699291070a4b3694c92cc886f10dc96552cf90aa2be43b58af6a59b334c27780751ace1612965c3c1083d4b265b0876b16b14a2693e87c89edf334c27791db01f20a947b785d910ba49f49638011001a)) (q (ReplayFast.packedGroup 6 0x217438351b185260a6c13380aa9fa3030c14e857f03a218c462391b109de0fe42d9912d1fa247c494486c923f917961398db10bca0032944c29d03a218c4370877d0e0e1c2423981f3251147c631888071c6a1adc5ee878d086e22ac3424fd1988e0df41b588090fe24a4c1368fd11f2a223481e457f89ea15fa8d8cb75053a07443188c47018616441ea8687196a1ad436786c724564c0c3f387ef09ee15e43838793260a061c8d8836f001e47c2982c37d101a31548f8cf9523e23fac50b5303a4562dd4623849b0b220f5498191b106de328c2e380e30b1e11cc85951b1a45646c48fe530386fa0dac40487f1252609ac1368fd11f2e3e5450b82c31fd54bf63f88e6704ce01aa904c8091b3d15fe00a847524110a760e8857f053a4bf407e85e300ea0e146519232a6034c049818b3f10f22bca981c87710f62bea980cb4525ff2da44478b00a5fb0a740e8857f01fa49442f1807519460e1242dcb6510ee2d0214ec1d1053a005c00a857f01fa030c2b9863110b617643f891ad002249f4139836d25e2001c94b4f79989e229a14ec0c303a23de42d9829d24660a74962c0c325ae3de214ec0c31ef244b42d9851703a215fc07e85730c7a18c442d85d924fa4bf43668821053a0db41cd839f001e079a14ec7f1053a03f4962837ea5fb21748fe80fd20424bc4006903d23463e5297dc26104ca099c4e84fcb89ca2c922bfc0c30afe005427a8fcaa5f30b3450f52f78a66229a284cb2315ce2a6455a809d0576096c284521381da03bc14c457f81863de42bf921325c716cc90c528380e64a0a948c2cb2599484e2bf80c31ef216cc0e886c524a115fe0618f790b6a074427786311fc215fc94888010fe236c42c792131acd4a4697a80c294f72d845898b5914f62d9a7f3c33d23c53ac6115885e8aff030c0e886311ef213bc2bf8fe10b6614741fc863d07aa1a1c36486b10d8a48ac72f9291099249f425c807510be0dfc3f490a9159e3ac440989af125e4b8c43f8b131fce2d62971cb071fce2cea948d12d09de4b8c1b6924b25214b8e2778fe125e20dfa2bfc37b101215fa7bcc1d10c7a18c40618687196a1ad436786c71ef1496e130925a9ef3126c7ef85911ef24b1e651922b23632dd41ea8007207646c4902cb4116ca223c57e51b185723faa81dcb211632223c5774feb9792229a7bcc49b1fbe47f24ccd2050dff40ec5b2888515f915fe94892930fe10746061857f0dfe03f42ba81d113322dfc621c4c5002126662bf80c30dfe15d40e880fd133244b471e85b30a3a15dc2b9849b07fe11046218f790b6603f42ec8fea9f5b420c66e4c4381fa38f43688c431ef3178c1c48ba525260252621c0fd10ba17648108fad06fd266624d8cb31aae005c5bd80108dff030c7bc8c430b661bfc4cc92189c7b075400786151c7926662d986d124a11bfe061857f1ef2310c1f5912d0b661104222849b201a46c437f836f06da2664400885f0f26003c7f5ccdd001a4b8a4ccc9990f26003c7f5499993323d547f5ccdd001a3faa37fc5b309de4b1c97a88010dae2edc115837f104203e416e858f1cce1bfc725806aa5eb16cc8fe52dd863e0c6455152c786fa0dec404885f0f2649969618cdca363030c2bf8f790882126c806877d16fe100c277851d0b6644b44cc8f5520421df45db8fad23620dfc07c806b24ca025295cc2b91caa2bf28d8c77d23613eb61be837b19ba003481e887f1f293de624d92b9080915fe061857f0a2e3de496380fd1f5a4b72979c33d05294bc611591b0a58f3de4061857f0b664b747b092c6a5cb4b845a1887b15fd4b86437886d15e54b76061857f1ef24b5e2d99250a58f030c24d857f257313bc7f683ff002a4822941c07507113de6061857f0b66126c7bc80fd10ba176493e92b9258e00440068cdd001e40f494183fea58b1fc49628e4b05b94b16036826505b94ae62ec885d01fa4b8495accdd23da372a94cc5f10d0a48c27bcc57f09de030c7bc80151f970f0c9044f798afe13bc7f080c3225a16cc2da849b07fe11047bc92911f96200435f885f097e163c6c880cea52709ac136806e9f973f2c8fe924b8f1240827e5c37f1f96492c3cb84bf1b0a4822948cfe11ace0034904c1a90b1d3f8603980f91ace163a7e5c36b10121fc4135826d1fa226ec44689b29ef3030c2bf84410b6608ac10e885f10024a4a2bfc0c309360d3c6598d57002a13d40d4857f1ef2163a7d6c5e300ea0e143d883889ef33de407e92b901fa4a627bcc4f5002e005442d85d9235a38fe62888469aff204c4d58c73189e18a44538b1a98a33dd4618457f8186126c2028cb3244a0d3c2bf92b498870d3c65980150352216627a858e8aff00540d484f50b1e03f442e85d9002246b410e92c48353038c07c80ce818706a40618c4318a218c431e8c471afe15fc1f9929110b238fc976806f0bc538fe42c84ef188e2ecc8c68cc700de075c17d83050e12081c44f87bb0cce1e8a42cc4ef10b2217442d870906061fc242cc4ef231a331c0eb83050e12216444f4d7f9f5a0ce419d82f900b6123c386457f98a215fc6bf86cb24a135fe71f8c43018631443188c470afe27ec97884c51afe494271fc57f01863144318863d188644cc71f846d13f63f7c96e457f98a218c462180c31ef2217442d92f10e1215fc181889e9ef3310c1ba80c30352) (ReplayFast.packedGroup 6 0x16129a5c087054d2ea627b8ba89bef2b4c6fb8abaa6932ba456e85a715b148869108b6ca68f139459351d7a3ae1c229a2c86d15b92fa65f49250941709241d5423f88e6282a103c23f040d281e2398a06a68709841658292a68331541534be9908a2fa299fc5890b1a17646b353219676228c5834ba98fde1f9c158808725c600ba348cba9167d084658c86911555073617a82f304220732852c82d26412fa65f491fd1eab176c03980c310c61f9c8528589091e359c3be8f54a67b1df44324be997d247f296acf0d13c12fa65f484ef25aa2e4493e81d10c621df40ed87090f92475c126824703c1249e4938b829c630384718533b8fe221846d887bb01c203741d552d583a22fa41fc84ef25aa476a99acabf19d22b22878c2b121e12fa6061933509ee1f9c5f491fd0bb221843c58f95207a4ce643f8cdca66f1fbc748929e93ff03ac4ff468393f61a0c997800ea66b4cd48fe53259ace4c942ec8864a66b074436389fb07fa16142c68057092a1764901878b0f92091c92a5333918e29bc5e941d1a5020742998c2d5052d4cbe38382250e190e5e5928691156d05060a0812e82cf0e5c0b3532d80e21e8a705c8071c154cae43393250b0907460e891fca6530534149532784860e9a983c7991c5d1f063e091db260e1482992c4bf1acd4c663e091db0a42176c15241d183a24c6412b9140a633074498c87eb09de0d3c38393238efa494298cd31924a14c8618f82f483b718540ed870883ab18540ea870c9eab03040648f5500b54c7e15890b2a63b1614983858ca6373fb436f877b129d4c660e8877d2632126c659912d07fe11048109254a63307443be80c317224c64220925510ca218481087c90bb61f941238709001e07827aacf5500d54c667f684010b1a429496a531596b233a4589530b9b9e2a7a984c84524a14c1e07d82a483a34a040e84d6d9ada21525becb7d153d07460e892509aab2d345af8b111aaa2d5a981cfed07fe126c2c241d1818607443f384ef10c632cc42291bf250d4b8e3f787e702f20ac294bc13d156d07460e89281908a095e2d98cb283a30744220825701864954940928725271e2c12387c8a50f17642ed92b4a5031b54685886507ea1e2c3c487bb0f82359c2da858f1af2480c07982df0759480e00680ce9af30cf4621ce0507551f062c2928100e6359a12bc0c31012218c2ed85d90f82433462a82b118a6095a3e0c0c31012218c2ed85d9237e26e481e888d1b95108630b91bf001d095e949826b04da26cc036806b23da27120e8c0c31c8e3fb41ff84010dbe015c24a849b132247dc85280cf001a1e2c12287c88187030c0e8920304ae13d41e183c718863f843e0863d0d8a4af421092871af20e1c709922e8ecb4a5c3b2876316a54a5e5aa876b16b935e61b0930b0672457a3e0c1d104ae310c27a8fe1078e0f0c90180c3252e16cc3e0842124311f060e8920304ae13d41e380c3252e4af4896851d18863f841e083c3002e1b4c9719309070e0cb43e0930302b20b5c14a47c181864a5c89681d12406095c27a83c7257a310c7f083c307824b8c98483870b6616d400b80151af21f02971c377260e4c5c5db84b900214a5e0e88257188613d47f083c70786480c061849b080a1b44210928700aa43b42e35287978e4862210c4f5262e200498a4257a4060744061849b260a108494b86310c7a1acc3668fdf09de44b412b92e28b7f0034270d03d1372131e44780188843030c24d9203260a074494b86310c7a1b347ef84ef0a3a44b47f08257257a4a1c1c3832d220210842be85be884313bc35992bd220244b41c3832d0d96138421084c70aee16fe18881d3012a2742263c5bf098e36bc00789d0a50f074490180c309364c1494b86310c7a1b347ef84ef225a095c94342f7900a1fc212bc37706ca200412b82f70fe14a5e061849b24064c140e884030b6648641ba8365252d4c0e1319302a60b1b1436883fea407074406192030bca4c12985c223043a081a3e0c4f50b1e0c1c17d82070f824c2a7c3c37104d23e1a621c3c7078613d43868c4716fe0c1c2c780fd1885480e06181d1261e480a932cc992601480e0e89265240646ca98bc3770bb2004298ac58f060a1fc2932c0c324ca16cc982c1d1260a4942989c26922454c460eb870ca4cb49940e880c3261f43b45e352658186126c20286bb03a249941e183c1244a4c1c95186d50b220f543438ec706be2b3c750930d10d2153c592530d964e153e2a78feaa617081c97887bb098e0042983c37706f200442ec8789098d499606192650b664c1c9284fe181fa3f82943c07500e24a1c2f18daf00d94c2603a927d25e14c0e1378158a4ab4c0c92a5307818649940e885b3260b0d941ba8ad126074c0c57e888716814c0e43f888115e53bf61318efca5c7311c0eb87090e1a11cc3d15265818632cc65a86c724ca074217bc30305ee081a932ccb323fa17965e3829d86723ce20e8c0c309360744318863d053a311c2f2930324ca1b149718fdea607005c2bf8b7b01fa0042962c5750e0e13143d1506f8a2e41ba932c5e5258942d601681b69fa3494465193008bcb0a740e88631188e18f4061849b251215fc7e886c51fbe200427785b50a2e16cc89687f124ca4c0c85a836f1c7a179285ac80121694c0e40092fd18f20dfa932c37d06d64a4c93252898aea)))) (q (q (ReplayFast.packedGroup 6 0x160431893130d6218f44fd8d270b1a1f6453d87f10cde46cc4268301250929ee3f4826f102d1f66459826f0c2f26ec8d089b28b03074406187eb0fce1fbc27784f70c2e0d3c2c08a6b265e00bc037806b263d160642284ef0b021f6430b8f6108011f662c084ef0c2e100436b86d108060164703828f01860f54422815d09de13dc3f787e70fd61a1c70687d88c2f13bc2c084f70fde1f9c0e880c30d9627ec6bc88450b0213bc70386c50186185c90c86c50c7a1fbc3f387eb1c190e4e668839314f538364318b9f0bb23a443cf461789ee1fbc3f386169c0f1acc35f84008b03211406181d10b0249425f7d2971535160627b87ef0fce218c9b0858117de4a1a6bcca6b0c2d205e036806f00d64b9a33fcb670ec62dba30bc02f21e110860ef8312851f074406182630cfe0a3c24d851d225a42dc7068efc851f19fc27781d104c6030c1ea868708520a3c6bc8421088a146c40d88151fda0ffc98182970fe2349c7d980590246055c4d2806d133e27140378ba50d821b4c52587ff173e0064208875f0e4a0112210c1d10cfe13bc1478d790852098c1ea86870a42029421086bf0d721b045f9923f0032267430689a5133e27144dd872509a2154c63a8e6c884319fc2778521014a07441478d790852030c30b8fed260610845d2828f03a219fc21484ef1af2030c290861726063fb42109219014e3a5c1ff80591f66178c32a8075098a2b4c40b81230fb64b9240bc6d304c61fc440b928f1c0e0942210c4ef1f6614840528263100217643f8865513a220042148a6b024610843ed8db08c2f02940538d7904c60fd474a90b700b6200418587f103a6075c30b4e9584c60fd436890b700b6454495d4d7984c618c431e83fb0fe2205c884428fa51a0a3a170caf50e362be2147c1d1085219fc27780c30a42029c052828f05c23a547f68fb326ce18446bc910aa6cf098c45992509af301b46bc4e9584c60fd485b805b061602c40e981cf019626cc6bcc9c500de47b2170c0a704c618f41fd86b7128a442485b805b05c20c2c05881f31af10a3e33f84ef0a4202940e8842926c2074433f84ef018610a429080a7014a3a549b3848f07ea00e436f8fb323fa0a3c8fb9250a6cf098c85b936700b53a568fe82630c6218f41fd8e95216e4d9e18581d326c148be4d989a393460062341c87115a50a3e1318143001e07640b6824506160a3c0db467f83a2098c061867f093632cc85b863d01620a6490980cd015519fe0e880c30cfe349c21483d50d0e48bc201840100ae1a0c36886bf0fb24d9c1958db0a6cf098c185811f226942462d38b1e8fb3285c4d0899f003227144dd85f30e4a14c43ec9090a4a72d3c43f8b388d0707443419252a6cb003c9408e9104361f22341d22f0186074433f84291a4e1a0c9b0826323ee3d5400781d906160cac92a536193664d6e4e2887f137548be0e8863d245e1b143ed84291b614a1609789d0a5034a14007522f83a2030c33f84290d06349c31e86c707fa015c92a8263065644d290dc77d23dd1e8e383932f0f451a0e90d81d08cff098c247834f216e18f418580b11dfa033433f81d703a63dba0e8d06f25021a0c0e8922f264b1ae490c522f83a248bc277906f0d064c9436893051fda015c02c849b26b620542c2858d1f6639cc2f180131b2201d43bf9360a6c721b4562536183c21c2a9adc4ef263a1482992c683243148be0e8906f08021b442018057069e32cc34180c3264a48bc40282d126b54c960e8906f08021b44992535b85be0aaa837d06f23b241bc0e886cb196a2112967d2cf164d4c96341915ea46713bc98e91db1ace01cc152506f83a248cc341c1d10186200483786830d661afc7f683ff0802015c24d84ef05be1fc43308860a0df07446c18845108e126c6598bc7040218c47ef468381860744341906f264a4d84222935b1cca0b448ee536189de20047f683ff2606015c4c885db0bb239cc9018ce51b214d6e0e880c30d0641bc9ad535f95ba221c56a535d968e2a4c57b8a31155d4d6e6d8932589de2004368930510c63fb402b899110c2176c2ec878b2405491e13082cd259a1fc40918a36a0df074434184ef01862004318863d0d8a0fec3f89247264a41bc9acc7b123bb4804568506fa0de206c8ee82df1c621632992cc7905ae0cf428d829aa3bb200440d886310c24c942ed85d90f2a4d2c006800f04e51a0e06181d110021a0c201840100ae016422286d10dae36c463c886310c247a42ed907123b94b1e09e84e50a623472341c1d11002030c318863d0d8a1b2c7ef8cb513f6015c16f87f110c621842ed85d9266e1a0c3cf524783a21b146d8d2c3254d2fa640d82aa85bf1fbc2c68fb31b6107460e88be905be16cc65a86c70d9e1ad42c88687258d0b7e0e882df0d6247f216fd25117d2126c0e8863d0c62030c343924709de0fe42da851d225a397c91591fd24aa1b249ab875f0f161df43c482df264a07dc19e92e91b96218c2c787e92406484406489b2a5d34d4443f8b5915362c4c5b092e9156d4d465838b3b167a2a3c55592e98bf64d4216fc24d07560e9c974935505bd4d5e8108865096e49f29aace9718f94ba697487e91d2e218a668cb5916ce2d0c6688b12a48f491c65a46ff8dfe4d4e63e8ace97d321145f45351857a2e6a9a6c58b269a033a9a7cb61167a424458f534d89ee) (q (ReplayFast.packedGroup 6 0x11406181d102da179412b416d893605b4924840282db15dc89682af20a209c40b642af84de074c189416d80da4a1c5d240dd84d24402022c04509ea0f0c4228585135a01141e183c702da0abc27a801501860cac74a933f0bb2176c7398a0f0022015406e8d5d07261b5c6d88efd90020eac535d07110c10e4e99f8e7300ae0f543438405263214bc40d930714d64b0c1c94d5d8bb613d499f80151ce6015c1e18801002e0f54343863d07da0fcc3598d671e020e4c6ae92c305a229aa6aec2731aba4b0a74ac9ad2431357616b833d25d5246e16b829287df201481b43e9898a1e82195c9ad008a0f0c1e3816d055e13d406183d50d0e16347d980c5243236c45cf85d90ebe31540088d5d06564c1c10f926324620fbc1f48c430dae0b6c6fe83151e0222941c9920b1d2218944b9897b17c2303462e89bf269e246c2d393209d232ce44418b4a90eb4b7c57c43e99aba005c0ac86dd07d2081a1f7c3eb07de1b748b28e0510e938c68488b3c8657098c19582d71c6138d671a8e6b156139b695e8ad29c6b39ac7a08a949c630c2c10c83a69c4b2c3454a8ab1163e139429b90e89abb18f41f88207a2ca081c02d49ad908a26b4157804507860f1c0b680c31ab9383612383aa9abb35e469983c7078613d400a8d5c9af320046bc4d5d9aba200499f85db267535762c182d11ab935e62ec85db10c21e2c0084d5d8b1a29ae7188e72935b211402282af09ea0f0c7d98a6b135a34ce9728b6f168a221c58049ad855e1b146998045078613d47d98a6b0d721b442e48687135a0abc36986c5008a005c3688d3309ea0f0c7d98a6b0d72030c34385c90bc601d40c18d5d15a209a44028d749a67011415784f507863ecc535858d018a0f1c1f792bd00b62b4c2f189a3049a4b92535c5d9136600424d6d29d16dd268687a8b46855f01141e184f5055e161243ac243075516064058fb0855f2114157448f891e2db457e887b1681123e247887510e62bca247cb45111a2c0217ecaa7027a2a2a157c045078613d47d99251047f47f42ec801124aa49f49494207839e081a0ecc4e519d105b627a8fb3047e4cbc0084045818616040b68845008a1614247930517864862022c1d102da21142c0828f01860f541578f3b1a4e16347d980c505fa20042ec8b9f18aa0114137923f001e359c0ec89b3061636c469981231af211149ac4045934e27144dd8883008a006217ec84505fa4862381cf7b259d0bf60e8858102da0f541478845055e3cec69382fd04de48fc2c680c51f66030c36286d3260a016424a815d13420c2c1aa85e300ea131438187c90fca04a41d082a90b05268609692bd0b072b4417fd36315a50bf634389a7138a26b443580190d8a1b4435c899f134a488c6c089a0855f030c0e88a6b02da0abc17f8b9f137627143be9082855f030c0e88a6b02da383417e82af0b05383636286d11fda349c704c9c5135a21b44dd4e07969636565a88877167135e61ff86dd00b20d5412182db2375359e31887f0936720046ec4703a57a48d230bc06d0d661e7c5cf40458d0e1b1436886b9133e26944d08b9f0e3610443ff875f00890bf606181d114d60bf42c1cd2725750bf630b80c303a229ac0b68581051e123c25e85830e0a0d3c7f69165088a1afc29082fd01d6414c3f8461781860744535816d0b020a3c31886b30d9608fc30b89fb05fa123c2c18313113e45940eb881520a603ac44e44378c62227c95e9100855f160c1868271257505b690f80c303a216040b682af086e1c0c2c683010e1621149914703891e0d3c7e4916524a910de06181d10b0205b41578631108a10dc30b8ec7091e4592157ccd110961c0c5d9918b136627140eb8869055e26b2381ccd10e06349c9b047038b060c3c3818bc124a129ae535858308411c163f685830e0933461378e0885fb09c417e806d2279185e2c683010e1910de2c08631047e07443be870924fa075c8f7832f23ad1086137842085ff176c13880cd21724bb2157c77d21fd05b6422925105fe3344157858103a2030c99f80cb243e05b436f843708821764007929321d649520b6c6d51fda47dc007878b03b205b4122822c886f0744137858101864cac21b87e503a6365430b4cd1908a0abc318863d05fe487c364861724a1268e25b84c50f91185e0e8858104de3d5430b85d924fa4d9230bc26f0b0a10dc6b381d300ea484221bc5850b12123c062805a85ff16040e892ef1e76349c17f89b321d64d6a200cfdb116d0bfe0e8858125de3cec69389b3134616040e8933f019a185a157c1d101860abc71a89df05fe10dc200826f03be003c53dc0cb062510de35d86bd2635100615784010c1a16040e880c3086e29ec30687e90cce213471287070676123c02d4a7ba45e1f6613887f0886f0abc8d984018186316a17fc8450b020abc0e889df0c1a4c4c8f886b123650abe17f81d1055e1aec20080c31c8e49447e4884a855f16040e880c3055e476c06580cd086e4c223d4c4c1098a1a1221bc8072656176421b86170c22003c3cc9332855f0bfc2c081d1051e100c200834f055e01643618d271f6616140ae87a9108a46ca3d4c8070bb21ea43f687d88f53185c30892810cd64cca337c7a900310bfe2c081d10c621ac433791db07f6031402d82ff23660ce442642ff819a22cc17f826f109a499a337c6b503a2) (ReplayFast.packedGroup 6 0x38b60068f969c1b24f401a4d7f861a0c2c0628d7e82cb05943bb914a9aff075c02d462383ea188a6bcc3311095359e09e90a097032e049304d5588da46d2698c4ef1fd1342e4c789ca9a1340447c44c5184c2191c3f2860b2221310e31d873d22052e6e071858e890f282c8968fe887fb13bc05383fc80c301844a08486972b0c7c12d82f0890f10b4217848709a503ce31c80f296ff0cb40fc830a941744b466349ada5da2eca116c78b048e08b247cc37921651eee2ec8bbc8bcb10445894573860a11bc2c7450989ae1f22222d25118a6123a220c27122550ff68968524872703345d99051061a163c89680ef0922171a1a7c00d1f290cae239903485d70d8470642af846a308a14ec5331df508fe828912c830b225447c823a82db1dac4c240c380b234c2058c0b10622088c0f14045830a05b40618bc301e60614022849b055e16cc992418581e605b40618185100e218a0e8c4f50022032c2c7418581e6011424d92510b66061420286bb24c9061607986b11fa103ce0b680c301e62f0c07981d1047e0112079c1d1030a0d3c022849b080613d40b682eb0b1e2f1c2dc80150b22030c07990ed019e01cc038832b053a079c5d6432b96ea48ac202840307aa1a1c22088630daa211c9188809000e0c5463392b90a123fac6bf82fd163503ce0e88185069e011424d840309ea05b4175858f0b722f1c00a80c30726033c079832b0db6123c6338a0a865707440c2834f008a126c20184f502da0bac2c780150b720e4c06780f300e201cc5e380c307fa2dfc5d687bb03ee0caa1fed2250f4a40842474393808a4c3c175c1d1030a011424d840309ea05b4685418582da030c0c28bc3008a07440c2823f893635e20f3c1f7108d06160f3818520de030c022859102da074411f8ca31e822dd41f6922b07aa1a1c364844110c6211c4048865000e0c543af8509157a22349a841e7830a41bc00a8045047e16e41e184f502da163c067807100e62f1c1f680170c7a18c424d848f18a6319c37087a30492079a14ec79f10c908fe0c2906f078605b427a858f008a038c0e88d08830b05b4061823f17860612147c06d0f3d06160c285e50089090658c84d1160506160c291fc847f1a440c2c1d102da011424d80c30d8a1b24363823f07fa218c00b880921fa0a3c0c280e30196004402d878b048238b211fc1d102da011424d86c713f60ff427a858f01c6016c14e81d1008a126c36389fb02da0ff427a858f01c618c402d93110d924a8c2c880c307aa1a1c763824d22ca0e9c1598b7507260bac4348feb164908f6930923c83a305b406181d117861a440e8816d008a126c3629305002a1b447f685b3225a16d427780c30b1e08fc11e80cf00e601c493e87a5204234ca11ecd33049a08f211fc1d10d8a1b447f684ef02da163c022849b1a0a4c142d9912d01862dfc5d6932f0efe1eec0fb801101e60eac69942078be6228a0e8c0450b6647f44d68045040e16cc89685b509de05b406181d1002a0f0c1f5858f047e033c079844124aa48c436f824b1cbe48ac1ea868726ae0eb43af82b3088a2dac5898b9b16b1111672f922b1aaa21fc4098b39172a2cf2220c77d16fd08fe061816d008a126c10381d1078644b41f586df09de163c2d9823f24a90a3e3c4886483a326b4061816d10c62024022849b040e16cc89681d107fe43f42208ad1019a032c92a9293249647b47ca4207808a16cc8fe80450b660fcc14783f9018626b40e8863d0c6244b42da816d0936218c36490fd019a15f4065931124aa397c915868726ae081c3af878925d23e5211fc24b047b4594621416d808a126c0b6823d047e0abe35986bf080908fe022849b02da08f411f85730b22030c1ea86871eaa20042ec85db10c20abc6ab84050806111436b80111dfa1e5464c8007108e48c43f8882120760c5412c82b31ef610dc447905915450abe7aa85d90bb6030c022816d1002218462a875f093608f411f85770ae617241ea86870c6218f436686cb1ace3f7c7808259002a005c00887951dfa2f1c64c8007108e2f8c81d831518a20abc7b082a705663dec4478aed15ee13946554f7ba0b22aaa7b0cb3d111e2be277ec5c71b62015407480ef1df93d56022849b02da08f46bcc23f0d23499490c423f8d8a1b44202423d82da011424d80c30b6608f435986bf0d720ffc3489218847b01142d9912d0b6a145c0b685770936030c11e8801104235e46d8823f05b63a5c36e83eb03a2185c8b281f3075535e66bc9304847b01142d9912d02da15d424d80c31a66486411e929b049a1b4468289a324fa178c81080f70f4a0eac6aec1f70e19185e8b2830e886f2a5c5908b4b167e4b1c55942af96ba2d5492e923720f108fe022912d0bb2030c0b688010aee15cc6b383f303a20abc13884370c2d08f6022857701860fcc89681d1055e41441388ba482db3574022823f0b722f1c0b6849b01863d0411e92650d2317642ed9307002108f636d823d16822d944478afd04923d5211ec871251617642ed8011047a1a447aacc67236d21c643892b29e83328c74ad2050d231a444468e7391122bea5f1c33917c535766ae8045047e2f1c24d80c3091e319c12683ab13463e8a6aec045047e2f1c0b685d90bb649f4008878b1b5508fe0b692510bb608fa4d6d2d700890e4e955930d16d90cae1d5848e82db))) (q (q (ReplayFast.packedGroup 6 0x1a45b78b2516262d0c96485452486361a034c2b90d8a0a9436886871e8201a458a8b9190da2c1a034cf01246201a45a88b91243a361a034d22307c201a46c08b3d1c62174c510406980d231647384f41963221b45934e7384b60c5c66f40db989e140c06d8506995f164467e4bc99b6e2ae25c8ccaf16a1204e58f876b164d0a9615c86c50da21a1c4008bc30f76217c3af878b0f6a011440984ef054a16c42da891706fa0dbc07c920b0b1e115c5c88b7196762dc45ac4b9195a229ce9188a732642228c4438aec94e726044c58acb17e22b1a409c2b91002217c3c5875f0f762f0c36286d10d0e204c902837d101a46b4525800d0ffe26944cf89a71f46285a409c6c50ebe1b44343920b15922b045688ac7157e3a7c7cb42b9888a0ae440989bba56626ec5b28b41111e3b6457e49bba566489476c8e728cdf0dbc007800d002219ba409c81323f926663f2885e90270ae422286d98efa217c85385798fca2e4443292551f1e46dc96b800f001a00444dd887f069d14d629a8bc914e50ae62bc91f10db20ae47a086da85731114946857923e241cc3639231088a2dd491586d90d0e2664629921f178e231415c930b102640dc9abcadd111a2b5281bc9ab159620dc81b5073888a15e48f886d90dbe03cc6518f390e8a4264422923d0b722f1c26e81fd04021f24323878b0fca1fac304907310c547c627785b307051b6622286d90daa47c45b28b41111e4d4c57e51f1a44a47c473952259116223459f4e739ce62bca8f8cc7d16fb2b344448ac48db315e45be8f410db142663a785b710892df6222928d088a15e484c899918a62df459d8f8b911a2bda4ccc8091f1626645de8863111a0df48d6903c96fb15e462984450af21b24918922b0d0e487c9128bc723e223143af8b7d187626bc380932111462234576521b95d2340e43f8adc8dff2cec43f8b588b5f2b4443f8ac48af31bfc22285792435036e06d85ae8af315e437f844510fe22045628999901231f47c588630f760df44dc46ff8af211144cc8c7d0dfd2f6e98291b68dff2b3443e8ad08af315e494684448af32dac37f844482df096c681414182de05048bd8bda83ab2f1c2bc874303a94d461b6836f069d3d469158f5082931d440a48646a69f2d5492e8b5d25e62aca99fca93152a17ec5458a9515021394841533b95de35bc551532b897e11e2992c10516794c8e0a89290a63f005c3048c30851f13dc27a92af051d49160399244a63701cc00a846f019e163a98cc58b0dee2112989c84517261bdc2c580e110914c365628ac11e5a2a7a984cafb062e2aca982c07300e21e7a979c5fb21054bb664690b29ceb17ec73a528184564a028fbcad11012218c11591f6a5d72eec0fb8350a5d30b540a1829aa5bf0b5497952d786da0dbc66e52cf80ae127c9a652c7964a33f455b528f959e202494788609f1f1e2c1b688649f1720241bd886287270de4035832b89ee0e4a0f0c6070655076e303877d0e663e2c7c7870903b6475c810929303c141ce48b847920e54aee248858ea52f3e7418f8f28972b20b45ca42a5998e42ac07c82a4973709c411f4b9188e64a5c5cd8b90a20311cc88041e78e6a079a95cc223225e15d48a052b38efa1cd40f3885ea5434994567529d86d62b3a94bcde306554a369468acf251f20241be837b0f760d3a946ceb710c5420e41b9082a50b0db48df528186de42ca93ecad1191a2ada932c809219949866468ad0a49729a47e88a54a1ef202487b524986ea202413490f692531c7c49441d983b22c2211fc577047d38c67188b6093b320244ec523d977a202491241d9968e076458d523595c22b5c92b8ce8a3e32f1c3a691f0a45f1d7c3c58a4b001e003400889a5040e267a912c07300ea1e241bf8864922f480c0088916a43f487c3f38382a43f217c3da8844a4372b44902c8090f764812908c37b10c14816404885f10c61e2c8fbc37d19b9354e68b8d5312b93e8627789ff254242aa746c3771d1a01b2677c80919dd23e61ba88f89f1f3e3c2ec84dc9f17015c02c8f8a9f1f1df442f88650fca3e841958f8ea3e32f1c2db824b09ba1f220f3c1e7178e21120f3c0550efa1f940f39084a3df00344e843fd80aa0ff28f6c7e9052908b61b6822ca377202443087bb10193e2e90d8f8b00b546de1b785db10c946d60068a169f171f942368f8a888b11148da928aa31731cc8c54937926e117a8dac44510e2216a8d8c5b309de212442283371eea1274249931d2155462e2f9918aa3432e4c2dc918d978a21228c5cc07009e18928a8cc4f19f944f6066806e9d9b20cc766512b88ea01b2885c2d5068216cc5e385b9029a46c2787cf0f1dd544065158ec692cb21ac59f45af808e25942d750ff81ca039c14a50f1964221ac5924f9f8f923e7c3854f4d81fa3d32848c2230619420e12d88daa0f3096c7b24147a4b6051c888506f98b232f20e7c1cf0615414e2d98ca52282211460e8d6101c2476c8555037a4be257281ac011207940468b28361075513fe6398c7709fe25727f5c2d5029a06da7f4c4ef0a3d3f6e56e825b15553f46040807b082210ba6bfc26906be45946bf4fb18a6607627d1c71b1f2f0f8468a4f95818a02a27aac06f08f1021609880849dfb285c2d389ba91530c7c4544efb819641445054e8d8c2a09bc746439384e20e4a763d12d2319) (ReplayFast.packedGroup 6 0x2e4c6f78e3d010e00346ea820121691ed615c844d08561b5c40082db25f111369398f97057210ac5db8bc304561ed422693712616429c1bf80f9263216442dc8def062a2a7c55e8e551eca40ea98cd319176d4dc6226842b1f2e0ae45db87b524e62f0c4008a1b19c212fc5ef85910b6e487c0d4858f09c646dc65dcf61269a4d8465d936ba0562b729b0cb3b111e2bda65dc25b26c2223c18b8b39151e1c4c65d536184b620dc57a8a870ffe41229a6caa3111e2aaa8dbca9715ca2acc57d9309056a096c8db5343955a1c4c558521f9b224a5250dcbc306fa08ac3c991ad101a16fa226c7b50dba10ac7cb82b917862edc4008c99196e3d5c76c836f19c212fc25c8bdf178e210c0ff8a1b103600dc2268cdf996613d498d47b5a4e63e5c15c842b176e2f0c11588010da24acc62987b5177a487c42385b70b720c5466f82dd25f315644105295802a13dc995858e99bf48c46d9837d235a203448b8f29001a285c3f7911104b6267c4d2899d0566337a939c42b1f2e0ae45e18bb726b23c3c67084bf17be16dc91d8f7524e64d349a190a6a4e73e5c15c842b26b23c3c5db8bc319c212fc5ef923b10024d6c97c90a697bf2f0c4228df117bd48ee2db8bc71eea080c423442b9f2e0ae42158ca30d8a4c02703cf3921323dd2215c42b0f4e381c15c92950dae10ac9b0923b0f4e3e5c34393010be6488c3d3883b0ac63b6495692730c664dac5758b15268e096c451536ba6d621dc06dc9fd14c2036c583529588564d847cb8d95a44636543d392951db24c0294ad36f255a4a5443b8aeb15722a749a38b6304b6412294acfdb151e2aac94a8b3ca6df2c9c9b5c877163110ae9b082b908561b5c3698b2116962acc5aa85f315ca2da4419825b161e2cfc2a28b69248248dc8cc442b9f2e10ac5aa8b5b18a64da657b887b167516ae80a850288574d847cb82b9244610ac3688ae516d22d2c5598a9724ba20cc2f9825b11b625cc47e8cbd14621c4464c8afa88573e5c36e8c5324464d84343936726d64da41c1884509c61c442d5842b26db2bac6dbcadd10f62b52215d2ad26ca488c82083e11b6e10ac2f48b44a0832a245528c1715d936de2f983e11a2a410412d8db6a6d3314c9b49366a6d74d9c8a093698b2216aa9b3cb5110a32bd443d8b388b573c042f993650b562ae458a8a9d268e42222d5c5ab160e21ec57645ab8be60f844538a210822250c42885aaa6cb2c9c58c887b15dd4d3688588ee97bf2f7c9a6536185723e5c9ac930126b7326416b8f57068223bc5e3932d8406428c9968292a6b323145e39174a65b023405552db96aa220c59d4f83863e2aea451cf8311454afe65e8a829a8f1ffc6a34d4596422d2c6a28b0ea44b01cc996521d893e1d72902cf65164d46de7b28b208bc3182c2f050a790022f0c42f924519c1314616b8e648c671d943b08b628c5f18cc3178c50a0e7155c4685069801e4afa803d0690cad0196130806522213e8e13280648e4f0f8458a40db89ca1ffc1f08533040e34544c087290e4e036a7cbc0691f2e48646d88c7d15a13e5e03492191b6231f49004e679632220c5904e318262025c9664401909e4862034c2b900d227542008e3093972d6c244c86d1675100603482b913aa1b4436986c50d0e100458a8b6f091213bc5a292230a72272c55c8b51153a04f4575831f04b6104496d80330576240c5118651125e1c04388819f085e401c10349cba06e2b4a244c2b90d8a01a44ea840116a217cc5b78e6315d61b4458a86d3153a1a1c5939223268e12247d18ab88913399c569440180d20ae44ea86d30d8a1b4434387fb241a272c5748a1514f22c4c5a78a9b0be63e5c5a19243082214e48398ab717de096c69e84eb08221fec01982bb210e25cc47288fd125632f40cd8f1519d610bc2448400a0e713bc8394f9793962c9415c86c5169e17cc3688b1315d201a44ea920d0ff61b4c34384e51f2e399c5684f97956e2fbc12d8f96a0e740dc56849cb80d20ae44ea8d3305721b1493782b90da201a44e589d50da61a1c4368a8f15ba41cc9368ac510da2c1c2088a6113fa17cc3fd87b10a5e0aec51e890311fa1c048438851264141ce2778ac5206f20144544e67900a0b3445484f709ea399c50f4fa384b604f47cbc8db12e63022042c3e10082096446d897312863024042850680830f8414a8293012e04c40204e67a11e358e08e802e93970ae436889cb10da2c1c6b18b1898f715644684c038da22e5e2ac87b091530b3445449cb85721b1493748a99cce0a96130911080d30a9471882a505721b149188e850da61b44343806915d22dbc50a8a7925a22c4c5a78a9b16864b249218ad1082214e44518c7b0e0223f449589cb006621542168a2706ae3e9c1ef86551f9e2ada034c2a505721b149188e850da61b443438e7100d22a7458a8aeb16c639dc5a284111a662b4c5cb88a915712e5e54e82d7162a14e41308033147226044c38c73031e09ec850842f026217a45cb82929473010c697406980d2033e4368b3c80d30ae436882a5172234cc3b5868705721b4436286d3054a01a4738871b24621fec4368a8f264234544c083d518e6262c8508cbd17e204c4936845705ae28e41fe8ac5180616c42c580cf01f21952738d26f16a101a615280691c632cec5ad8d8190da2d62034c2a505721b1491886d10d0e)) (q (ReplayFast.packedGroup 6 0x96c66f44498c0e38fa12bd1410e6a211c5e381f7175a095c9ac930b196e07f471b84250f8a1e043e68201062a16e42c88c53015e11343f2870d0afa112425c8cdf1a722af2224c7e90fce1f943e68bad0892206422881ab025e02540164449904a11240e0444d903e207416e8449037606240ea861524d106d62808141089a201440e81b51e721d1471f88450c122f1c10081fd1ba647d43e641b5835214040a0844d100a207c1598c5326b206d42c885b9178e3074423831503fa1f1471b87a5045608a4158825919bf4d947b284b8996f16dc2dc8bc7183a211c642c1fd17bf1f3471b84dc889b14049ac930b0352050455d844d14373ce43a28e3f108a1f945e3881d03fa08042ac87cd087e374a226cc5326b211320dac8450706212460e874b0fce13d4070881f103a100c2c58d8d0ab2321425d84b3036a113a25ccaab154621ec55c444da6ca139488241a98a020504400881f1b4606a478782d7059a429a0d4cda3035231f450d850117862edc0d4837d17ca20040a0881f230e0b4c63e881d1b4633842ac84b9089e0f545ef8f39213211344218591177246dc2f8936b10022074297903b1ec221649b084e5106e096c3ff85aa97bf2edc25f8bdf0b72337a0d4c501028220046d1881f05662edc5e1822b03523b641bf80f9263216442dc8def062a4c2c81d8f6510b34d3455941a98a020504400881d1b46207c5e18bb7214e33849828ca319320b6c65b839b097212fc96780370ab22124227921f0352216412b4da38a022edc5e1822b1002050495993590f76314c6d18801103e0acc6d991ad06fa203400689b91e52292c0138a1709ca02744d383170ffe17ec94bc27f252b420c47e4da38a02314c9ac92b3028220045db8bc304564c2c1bf80f91b461fac2718e3f15764416918920b15822af454f8acb062e416684188fd202538fe84c87451771368e3dd92b30706163c94a85b70b72487c23c8c1d002e0f4471f49c193821a6c3498a9693832c3c34a8a888a0305044e08da30a020b5c6b99218a037181c6cf4f8382964412280c1410a0227046d182d71ae623cc80d87e505721d542e38efd893619026d1c9c1028230ac5688efd24323bf498589c10a0205044008bc310be207440f8df9196e0db41b782b30ab23e0c3c98da29f0700dc985879f153e12e422783d51f060acc82c8ac09dfb4c2c4e081411dfa0bfa93bc86d15d53e3e2fd8cfe9dfb20045e18f8f103e1eec1b782b31b474a5c0088da3001e003477e8f65142d47de2fd88daa07b07ec3e649c19a6627046d88bb70f1247da7f0c5591bcd3ed64fd8e85a65e279c38649c19a6627046d84a1b9002286c42f4d51a48a219a4e0cbb70f161e245e18fb517862edc3c4878b138246b41be8d51207927065e188010a02050440f8de70a5e2edc3c4878b13aa0dfc07a80f9158227040c3cbc31002050440f8bb70f121e2c4ea8ddd030e3a143f587ef09ee13d4035814b17fe49dc0974e8581f23f842c4858f092211e430487f1050e19124e0ce85069a4b7416e92950fd613dc27a80ad00d605145ff86430c8a03c438883d50b2221044e08c5d09c6140a94ac5890b1e124423c9295263d17ae40285eaa16b14dc85a50e98a6e43a455753738b223d929b8cad5262730ac55d528190de2baa874cb0b1526139485ac2bb21d135ce400881e8a0335cc85a8c7d15a235cc85a8c7d0a024802939c131181148a64428af2a16b36c4280cd7310022edc5e187bb0a0231f494045019ae620043dd8bb723ee35cc4008141103e14041669079958a26fe4438abc8a0335cc40081411bce14bc40f82b313aa48c474289bf16722c6456e8b3b167a3f6c55592dd0e361ffc27288db128626dc47e82111082140413f49bf9ae62f0c40087bb176e1e2c3af89d51d0a2fc469592310ffe26fa5f8ce85110e2bbc2d38bf0937f26fc1be8d51910e26e24dfc9bd26160dfc4df88dd01f2115c271858e97e32b5457a8af925ba35424dfc9bd137e23744c784e516362fc458f4965968625945a24d63859a2b12662c26109ee13d48478d631989405680a8cfca037050447982d70fce20942c485850ab2037c8f6833d08da124c26d84650f861f3410f87a481bf022c06f80aa9f2f1a3c8504f4989ca406a6b9cd731a6538f62f983e10b5535ce0a08c939856160a5eac49f092e1f324bfcad10f6b21b4569442b863e49b219fc55910490ae619f80ed23d9090634d8a9082830ae47cb8d831f2e0ae421581410d8a0904226d0991e722f0c5db8383108a13d439d85d526563384070922884830ae40a086cb0d8a10ac7808f971e720c5470386cd194603cc5db875f10021a1c2c88bc7108608047a490f30c8e429c2f887ed22220acc8db844d26c21ffc78082410f6a41e456e47b5a0f22a146498ad684833c045818a8b048225fa226caaf15022a9455587ff192505069398f97057210ac5db8bc304561d7c41d86870ac6113436b86d30f6a0504853837f01f24c642c88ac924163c046b9903b17aa375657a888f16712f5606d888f17aa2bb26b9cb3f161e2c845a583e1040e35cc6f24bd589ca0a3e20884d117a9050615c86d31f2e2edc0a08845109237a410293130ead050615c82d31f2e2f0c1be86d3176e08ac40085b7178e3754670921f097e06a42c787eb0fde05041474dd5978e16e411587930afe) (ReplayFast.packedGroup 6 0xb444758ebea37716b4027936f164116b63ff85db0bb2013c2d68ae51e5209d482c8d919b223d5c085505995ba3fde4418ae88b5b013c2ec85db13ee16b2672c36d19c927de2ed85d9100209d44fb8ed91eae3a5c6c8879f10c20dac8594d9199323b64651880106da218410f83ad07560b6c633834321de05742499269141f16346c88a0e93ef20044fb92d710c231545688fb185a20a9a4fbc4e504b60c7c41687e3120e46ec81a8fdd158a27dc54745ad90022b6465d825b06da218410f8283194632647ab8b1b0e22042c1d683ab05660b6c18a8a2315150a0e58c8b2111062c92027c7ff18a6013c5748add24ee17642ed8e351e51013e6298fb120b2160c7c9825b09ca475c5308b4516862ce404e8833063e1f8c46d890712860a0c7fb8cfd0b5a013a8ebcecf04b617248dd8b6f106646642088b130da230aa8ddc4e504b644162d3882d202941667a08b249f6317642ed8e3521663c7e168836b269538d64009284997700340088e3483b31ffc0ec8cbb15ba352e56a888f15c934b65a58d2d1a9532ee45a81d9207636c498088011796176c2ec825b09ca32ec79c8315220a1394980825b111e3c7c81a8cef20264a5459e4cbb89ca200413a8fb1137232ec55e4fb189ca200413a888f206a49d465dccef11d632ea5e5c27515f64c2456688eb20b22f2a4d2c00d0022003c4d24d4b96962c3c1f08fb11442352c4a8510593722af44758cef150e2be494a8fdca0b3096c13a91b72026164447e88450e764d3a5e5c27516962a5c8db8bcb182d3c7e93a8acc9c6b003c50b48eb85a64be42bec6d7222d076645a81d915aa23ac2be4d4b98e618945e5c5911a9515f62be8adc91d720042ec85db1e5246fc1bd8aba83b322d48dd81d91a66286c7678d3304b613945e58b0115e6294457a8833013a1f8c46d8907128616a47fb8cfd0b22013c47588489797139412d8317056e404c7b288fd0b22420c46d914110662d8a0ecc8b5179646ec2ec85db248e176c2ec88010b9249ac7678a1b04b60c5c78f86d30da238d40ec4f1f862e1394400825b04ea207c15991051e3e4dcc8a04f1f862e286c12d8f1f20b22d2278fcecf04ea47ec47e9083267e4c9478f8b3ca20b286c88c91d72209491e4008cdd0f1621841bd8ad0a45f1ccc6234e35991238d42c885b70b722f1c51084dd183a2a244238a3103fa240c3e48701245d38d66448275108a4504923871112e641041f08e34a4d726e48df837b157907660ec895118ee404a923c275108a45043888c17267d47ee18b825b2025475e8a087350efa2f1c12587c4a3772f2c2e48b2526ca17642ed8a1b16362c6457782751d9e46ec2ac8b031bce104434686d315160bf45188ccb0066240c3888651125e1c04026842f245e3c761178f1ca3772bbc0828a1b16361b4478f8a8b236b44645604f1f9462305c482871112de21144238591178e17bc0fe8f1e94371b1450d4bcb97964b0a890c49909bd2fc6007826b101a4b8c3f84bcba6be20ec6998bcb105a096c2ec85db17e2139446d894311fa09d496e825b202647ec67e4bf190021df44308ac10efa33bc8dd91ad23692f2e41d8d3304ea4b74416825b10022fc4362881f0566368c27288db11fa2f2a75cc4eb082634f25f8c82d04b6368c27288db04ea4b7412d883b136e23f45f8901315e5368e5778887163122d60d48b411b4622d43d3887726a64a2a45aceb911690bb626d82ec9d73314c5b245a9813e16a428248b5a6a649422d2ceb9224222d42d29187813e14128a9c837230d4486394813f180d368e0d48afd1682368c7da47c189de1f02147c4e5051d34563468d14a10f201492346318e66454a06ac01301a918be318862e8a9f1fe42a74e2981fa38a2421c8431c253a3e3638e8ea0c31b1c83042078d1a081a0b2c7fb02c918ce3d38632927709b449d4d599016356219ac33522413a968ec8ea49e171ffc84348a3906a3c2a3e0c7c10a3d07863ff88a283b707840ed4d078bf6341a2a5c7f90a950a3e2a2828e9a2b1ffc68a42119d9e08428a9c60723ad03568a980d49a6316cc698462f8c0a18ba29ac7f90a69061603f8184847b1ffc11e40b184c602c28cbc61124d538a60388e289087210c8cb510780b2441a827c263209d36663ff8d98840f1ffc10341658d1e0592919c51d246549ee07e927a975313d45d451e18bf647827dcc0171f713c267528f0897471fe45d14e8d8f2a3a327f5c2491fd518ce3258632a14b096c852457f8afe44ca329c82d0ca54a3607e9316a3ab1fe48ea493b901224ea860c8072181470627391c09ab318446ac4dbd8c0a36f261dc68b1875439624f90e4a25314e4894499189de26426e1c8071b85448613091208293182c0a44fe98b663fa2934c7eb266d487e16492b6a41b130420f44cd90161332411c8051045443e28e910ea1af201c86b4c0b8c0a302a902c84f241939fe1e18e7ea1df081487751879db22d7a853c7bb26a2218a7b4c73b1ed13ed64478b649b670df448b4da38352123c0d4928c9a732c644468aee83c31ccc0f045018c0e1cec3208fb50c8506d62498756835306a40da81410a02337e6159300996f481455c4501835206d4226cad308932b1412bc877159906d60d4850102824d6462981b50e6a45044238591062a112412b8805103e0acc226936c8afb21ec575444d8972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c48538d448c633a34007921521e10e4e407804f004a098c7038a1b100235bc36289b31fc21eec2f5863123ea18243058393001a42ba1c9c5db072547d613187f124ea13d46fd926900b611e40a5800f242603142ed858a9bf71d1c6fd46318d8a379c4008d9103521df48fa8630a50b0b64701527780ae01543ac527580aa054c5ff5269a16e016c06280b09f8f1b3416c904c9a8b021c00890b301ba3492012c025101e013c6a28af30d122bfc4368b011b6220044d987bb1f8e26e42ed88629a8b0094407804f24d2286c40086891a8a36c2935d05103c549a6012880f009e49a44008689110e36c43dd8dd919ba176c1bc8bc2a4d3009450dcd3314364c02154c80504d20aa232dc7ff0cb542e62268ad09adf203c02786891b612e662088b989a8b26cc3dd8d19206906a636281a89a5b36645b04d198bb60de44314c35a2322b1249bd11915a11a2679c909922b900962d28025260110de4838d6e804b16940128af504732ce406dc88f169500962d288592172203c027915323421c442d285632076036c57b8afb15f21ffc344876104722a1c8058973181a452c55e815f04d2009211ccaf715f62be43b08d4715da113455e40dba07620ec21b8b3b08d627f459f8bed167a1ffc34484e501b634645478239201641244b98c7304ba30345f38995186a39d43d98415082611fc49b4d19889a2b1221bd03b111e48c45aa8b5d086e164442483151a5a491c54b82b5027a32f44be89071a3134b66968b0f0b92351c493c75f176d10de29884e51a8a2a5c65e897312f625f460688ff18ba241c2d4868f152e1ffc5388a0d0a62139421b83e307b6309c8f089269a8b3514923c44d1599454e9878844a17316946d84e8d9d1a09c406690b8a1e3032c21090a780e2176c7da83929f8f0ddc1bc89b89f6b11d40e84e8d8f2a0774746861308ea1c3a183c5d913c611cc3c98bfb255e4ac42c780c3243a0c1c3854f7385a60aaa2d2c80f009e16946e5d0eb0b6e16e48ae8c1d108d16962d28d3299eb201413482ab19ea0ac26c8c6131ee51696407804f100226cc3dd8d8513662f0c1bc85a519b936162ed8cba8b4b26cc5e183791372221c81a42ffa1e22c9a055c82d10662dba027c0ab05fe013c5b68b410b4a4942027c2ff0156013c55a8c8d159d300e85387bb1b964d448df4b77899217ba475c1511f060fbe0e081bd0436062217fc0ab1f6906a63038fc68157013c05588eb26b606a490c83ef26b62b440d482fe87df300c61542098da215620d4d35b035217642ed8b7723ba200416b836b07de08249a54b778352176c2ec8b771c6a42ca475c1a9155623ac5598d8510ee2ae26c2c1a911d62acc55585d90bb63e746c88883156d355612c8d75261523ae6298ab724da17642ed8e351f391e8e9ac8d328157013c3d193010f4620046aa910510b223ac7038f0f04c20b3450f8cc524761fc484388491b0a03ac05548eb900223aa882cac51edb2b344478abc9b430b6436b881e9aab36c43d1c7a31a664d6425c47a3835217642ed87a326b23e745038a9e8f4706a42ed85d90f4622d45bbca07010e307a503c80106f646fa45ad07915a11e8e6d08aaa841308a4430404f809e2d5c45a82090be217cc2fd8b4d16be491c5bb8b6d2536493c39d8c53140e1e8c9628d5496ef2d342ed8dcb194647f43ca82470e663db40ed4209809e2dd45a08ae7164622d4923820916da493c2d2cc5310ee2d92104c25b245617246e591051946314c8a98b7716ca2d3410484e516ae29d450888f711b634f462e8973082a16945c1510584b61394915910516d5491e0278fb596822bf445a848f1f6a372c3c5928ea45f4ae48df4e8b85b63a2a8ebc31720253ec6531881c9b0311345604bcb9f262b024fbd013160107668098af4809f22d402781d9167627dc7d88af723ae3ec457b8b3b1b020e224fbc1d916762d645b889f710da2d6a4fbcb59167617642ed8a4b1c6a220c5aa41d993ee3ec40ec89f70be648646298bcb0b073e4c2c14bcb9ce22d3a4fbc1d9260207642f98d3314364d9a0ecc5f30bb2176c0ec89f717963ec66518ed924612f2e40085fb17960db443087951e532d845ae8c4791062cf25e5c00d002240d40078fac93ef176c2ec8e35001a0044007899f1f2642ca0ecc5db0bb220042fd85f30be227dc0ec8fb117962b7c5718c471e512f2e40085fb0be61f442f88bcb245e491c4478b39188e2cf2923caf915ea311e39d8795188e2182917c9b9111e40d27d8cdb103b3176c2ec8d810bf617cc2f881d89bbf1f2c6ef87c49b0320042f88a1b24621df48a08735251221820ecc801197646fc1bd8ad1100246fc1bd8acb03b22bd44438b38997726e481a888719b927de2ed85d90be617c49268b1b197640ec0ecc801245e46fa027c8b5009e2cec0ec89f716b63604629887716a927de0ec88010bb2176c525836d10c231544fb8fb1241527de2ec85db1496076471a8b1d13ee2b820eccb3b15ee07648ebc87b16b516b69b08b5483b3176c2ec8a4b15ee2cec0ec8389911e2d520ecc801237e0dec564404f916a07642d6804f071246ee5728d9595ba15f643b8aea889b20142be4389a37616b494d804f23ae096c272922304ea48646518ed919324ab438888bd17c211341c4880511d636545a58cbd152d475e2d6929b009e03f4226c44d100a) (q (ReplayFast.packedGroup 6 0x25c610f821b0cf91f6611082250cf9171e559857b9642497425dcb4b152e42d45874465992e2c8219fccfd164d07565878763161907467ad8b50821f00940ea8dcb021e1fac308860d03a203345d9833f0b1e030c03a84650af50cfe06687d91765043e01281d50d72043c40185c7002e2fdc25d80730f0a4cbc4b8867b02fa466c1c387cb073e0cfa5f2c97f1649277e02b8e4092ff14c45a145c7804a075435c8803065612ec3c293370cf6163c20e913c897707546e5810f004a200c35c830307470d8c69941d5804a075403a83a30fd6183c308860d00de03345d9858f092212ec061857b8b8e078c0778440897707541d187eb004a1844307806f019a163c5d984910c1a01d48ae84411c461a421d1d219074609bc01288030fe212ec044857b0ae512ee08783a3004a200c13787f103aa01d40398387097625fc17d857b109125fe2b9858a897712fc25d8d588ae709bc2db8bc722ba074e0e9831087470094401810f03aa4abc1d187f10ae601ba0eac1d524311f6695d8dae865713d427b929e86074d2c3398be50cf90756087802503aa183c308930106c60d8481a91ab001a3d720eac10f004a200c1d18303002e09bc91f81d5060a1f6435f841f06564cca3ecc10f004a0c0c137923f03aa0c14401867d0ce60cae1b19300860b08ac3d041d584de41ac0ea81df109a0c440628b928607200c1d1830309ea25fc40b430390060e8c19587f1257a0c142c4858f0b720c0c40b83c9269a08ac1138f7c86070c0c76c8dad210a01ac85d43a389ee1f62195c803253e13d43f88c63060a16e42c78dad07924d4a087d36d1b960cac01286b9100607440878785265e19ec20e84b500de384469987cb0742207a0e8c60f0c223822087c0250d72200c08781d104de2fdc00780cb061a207c1d180fe83a3372c19580250d72200c4ef929f09ea318c06192692696004420c82470f0e377a087c0250d72200c0e8826f17ee05ec007877b01960c34087805701de3632087c10f01fd07466e5832b004a1ae440189df253e13d46318e43079207442c78787018a19f42e3821b093e125c3e3529f805e00c43404c638b0a1624065934b079200c24efc32b2552277c3bd8de3118e2f4c062929f18c5390e6e580c3004a1ae440186810cf600bc3c38c5509ea078c065935f1c860c3a9b7c41b213d2e1e20e8b86a6db0094980936ba6b648629afc26317e54d6e2948842a3732c9c58a8ab9153a42d45a849df86564aa44ef8011001e00c48dc53538d0219ec11487a0a37346e4999534f88323ee29a6c7a12161325e3b18b1e94f7325c5a2417b8cfa05ec0928a7b228536b65c98daca6971a0462a867aa64f1b04401841f09aa4c9a9a1c55905dd4cde25f84bb0cf54cbe33e84c30d014c9e20f802f0d014c961bc83771a894c7e01b8454993f17ec3784c8984e2327a120cc8904822c22712ce25169109061208b46a5ef25ec62e92f6a6332c945a78b13156e2a6c27290b4a62f080c0ad530f802e3c6a971c2db264d4b7607283ae9b0f361c962d0e9168d4ae65b486930e054ade01c81c0a5674ac4320849300b54ac632282030c814aa694a80cb06561084035529580e201cc7da528f880e114a507c849068606d45074307848e0d9c1835289941229b45da4a01940229945da527585b61b4c40f526980e601c4065806b03a2078c24886169087210c0444fbb96b22d3c2f98fba80cf182c0335091a1220c428ebc7cd0f86087c1284fbb8d1a302224ac26f1f750fbe0ad83ee88a7114c228849509bd336e56e8b1915e6475c5554173a4d205cc66d82a6a4d3021c12a49c193822d5454986ad161548ee07680aea42f0b4c7014d3f8b1e34fc2c451a1967a223c5ae5153a6862aca857cac715961c4c5664cd9840205725edc20506a9101624e840492ff46848a947a3805e0ab2183c3ad074e039c08540418be61a340204025804a0c1c407804f0f4642bc5628307215e0094629897e914b27244a3930c860f0094407804f060e3364400836510c62f6c43085d918aa22948efd0a723b943c64418ad0a14f0d9419880890b6e3f868ca884299b34864012880f009e32640448bc703fe477c5628025101e013c0448c99178e07fc8ef825784ae2b4a2c1ccd915390c1e2c18025101e013c76c8fe110020c1c74686309fc3009476c8fe1101e013c6b792169fc30094407804f16de35bc9544583804a203c0278fe10b061e8e4008e350f45160e0128fe11946160a7f0c025101e013c8538fe110020d945ed886310c2176462a88a51582203c02780251fc2429c5ed880106ca218443185d918aa2294564880f009e00947f090a717b620041b2886110c6176462a88a5158a203c02780251fc2429c5ed880106ca218443185d918aa22943af85c9194614c486c90f0914b0b4445251f598562b2a878cdf916ce2d8454d85fb0d2a361c58986cb1e7d42be012880f1ade013a853c025101e013c6b78fe110020d947468d1913c642ca7f0c02519464862787cac51adf20142d2c2d1191500962d280248f471eec318cd191a890e4e4008ddc804b0e4c318880f009e00943d18db094371d8456547a384c60cdc42388491be22f1c91d81f9088244d2318c80f009e18c43d188011d1a27543dd85db1a89242627289088f4700943d186318726203c0278025260220047468f0f060e) (ReplayFast.packedGroup 6 0x1ae43c182888b7f08946ba42898aea217c43085db06fe089c5e78302844b061c40082250f761ae43c18d191b65089611288d9090e16fc277851f0aee44b429181871c1211bc40082890d822072144c2dd051202941999091191116fe2ed85d909de061c704846f1002206c6d987990b7d36ce6eb91429b0b0f2472d48d9830e34dc46c4d518f2e35426a1c79910bd34de4008d4291b335d40c388d90bb2176c69b89b31c4534de46c85db0bb2061c4008d37001a1e646eb4d3789de061c704846f135a32262ed85d913c613825e7c5c30c1e483246cc187044a16063c18bb6844b11bc11244c78d82207a243c187100213bc61884870c1a1e345ee8fc3257a2f4c23a8cef1d11121e27781871862200446c82d3059a121c30286b31f86322494f448791b2061c27784871fda131c5e785d90bb64b2c2c08057132232ec901458187fe34144f187990b012f3e7f6880126063d6c8d68862898f3fb427781871862200495e860f1a0a4c0c2d885d90bb6349c0368d44890f0b342778187186211bc5e785751976121c2ed89e3001a26e481a8e23098d121e0c38cbb0aea2004277848710c6016402a8db2979f061c40085751a3232ec6a248d991b22f3a2dfc9e30b7d32ee1bd9306979f20045e7881e986309ac91f425582ee09525e7c18708de1ae469b48d9900223625d2c5f51995121e277848694e709ac5e748d986ea23624f1c5d90bb6004245ac3c1260521760888ba68c6b13bc2ec879308e644042c7861322790ff63038e8083b7005400b82731cc1061e400818703b63a3468c83fd13c635121fece8d1a320ff45d2885e87fb1e4c99241db88de076c69b424585ba207a0edc18710021eec8c1877d13aa176c0ed86d32232377c12290b283b720040c389d50bb61eec0ed89b31a89076e40081870efa21844ea85db0f76414c23781db06f632ea0edc18713aa176c8c181db10021df443087bb20a611bc8ef8223043a3e7c3888de30c620ff455e8ad115922b1c2f98abb116a4102318cfed0c6a1c3a112d1f11b61061e0c385d923e211bc40087bb1b61061e4008225030e1e7c42f85db002200340079035003211bc44789b8830f414c112846f030e20043188d8510c518c61be8cba830f08944008631044a11bc40084ef23be061c1c9925d07a30dfc42e80f90b1e34fc00a801707a230c20c3c46f044a477c4008a730d8a207c16e818724bb218c2ed90b2830f0dfc42e818694e711bc11291df0ebe414c905918309de090456890b30bb62f0c07c858f08ae29cc5b851df90022edc43085db06fd22d64438b39151e2b746658aaa844b11bc1129053140e22d2853cddf09de1f2402284dd0a4a123498e508da6ba2b82112c801044a21841bb8d7499130fcc78d881b1c9908961158225191238d42378db09c6b13bc2d991b110923fbc8468524991311bc6448d369aeb11bc69bcd831b6111be23790a70aeb176463f446f9a6e38d423785d918fa4772237c57508de1fb469b8e3523962004006836d10c231546ba91dc987f1b2c61f4575a396200427790a70bb242042ba50a79c6a477c8ee8d37a14e3b5a2bac85f097e34da237c80108de13bc3f8826f1b0609ac2ba446f89de200423787f104e2360c7e185759c6a4772237d1cb100213bc2ba85d900de11bc8408d368aeb477c2ba4b998a7a1a545cc51dfa39620041b582d1268221822bad1cb0aea42cc16d880106da4b8c1218863075a039c74b4575900213bc3f88e35239642cc1b6806d10c6218410f925d084615d447991df04e546f64418a8e8aeb13bc36e8a5b01e615d4292851f13fe206c8de525d87d6155c6288e4c9c6b472c40087bb1c6a49d40078011001a388c4e8921590020dac1688ebe9c471ae471151cb8bb60dbc5e1514d84ce2fca873c79121cd42ee20f934aa0bf05dc169905ea0d72b5c57286ad15093df699b83c926953d763c8870e9eb7163c2c280e326350d86012880301863464061802510060d8435c89b30f76388e3c191429b5b0dd4466436186c2030c012880306ca42049838ba58bb235121b0c0c3004a200c1b085d91b5a1afc5378ba49b87468457c4a6f802e003c20f879914dd36b606183610bb20094401817b174b2e944d6800c82f71844137800f242a1e640bd4ba581860d842ec8025174a26b61bb930686c3030c012844106c231fc0074361935a0094061844106c22e9600884e0935b00940618441001a1e5c5db444186ee370a1b0c02518fe030a087c797083a19ea061c025021e0d8430786110c1a030c06580fd1c85030e01284410d7236b46158dad0882372c01286b906c21834308860f0fda043c2f1929b174a130425b84c5019a26b42e18c63018605dc1288f8721de1f1a6d6c02508821ae41b08611021e200c6d69275103a178c94d8559030245326d6c02506c2183430887ed021e472c0668dac8883009498083610c1a1844307810f25362e9490c8c990662388c2204dada5360e1c6314c9397d6349a1b0c0251b5a0d8435c8dcb1925390e038806b04e2318a2b9c55912210d860878361004a03f49b58dac87d3188c18843619b5a0d8476c921886c336b40878025100648649ad808906be0d842bb92e707d215cc26090b11b1939069a391b89c1309bc91f4daf92a214b26d6d3011b9634ca6c6c4c1098a19ea64bc221044a3df2631d26b0625))) (q (q (ReplayFast.packedGroup 6 0x19ea6ebc125030123560bb800a817f2ebc44d8d1711aa071418d80be9b830dd45674db38c2228da6bac1510c9135c61b2833110c6211c3f48b7f178e02220fac1f503c50f4691e93591c7e1f943f5886307a2217a2e8c4150ba135960bb91d08ba317447e946ab95ba2ce42728a3a8d531aa43558a889aa318440b8932e90cf35145b288671695351672c901f15312e2e58c8b8b1671350e3028dc09a632b5c53b8ade9a4f2ffc0a7805a9a3320dc2fa8d3c992f18148b34c958d6618149a54be3808a009430688010f2a176c2ec822704460c0c09b870f0d7e35920f3c1e717c532267ed8cda97c71e549174ba9874e0eb48b2833d040a039c1a94a0f811a328c1b685db0bb220245cd8ba9043e32647ab9355141e43bc1d5408d86da0cc40468848979f24442e18ddf087632c25cdc80924212e1e56a908315451a5e59d8697160d1a8e0548b0b0d462d1a539cea715e929be8058af4947717d48414857967a2ce4555900b151d16164248585108915de9658f1a811b2f1c2bb8be2808b01148298857011a495463e89fe90af215c0229053011a495493289ff8b5e2b3a42bc5db0bb20114829808d10ae495248bc015122d215e42b878b13b3110460149cd83f61f1a48bc0c9122d23660bb9146918f1e0c35d85c282f320241bd817904d60ac245aca4520062902022c045011a47f476d8e9490cf1a9454b47c1969e32545ac475b8d9e45da0d6c2bf153d0116022808d23fa47640d646df8d6a18149584689a60a03e44334639829643ca0e7c377039d16fe3f288628af3181445941ad8b6646c44228849035a08143ab448796c217d45a743f588320f4a125c5f1116648c2123c60f0c2201b20d6c4ef07ea124c698858c808b06b4022808d09de47c4123877d0af2217a123c639035b011404685d90bb606b476d92b5008a02340d68edb23fa1df42ec8e8d06da1a241238ce50fca28ec8538fa11bc508b62fe8eb8835b011404692550b66450474a417b9a8a20248594045811a01148f8925518fa2b3c02291f1011a495463e85ae829b092c0a681c081531a2c34b8b08808b02a404685d90bb605ec82980450b6a44b42d884dd24aa4ad4126868906da4a4c877875503f20e9c36f81ad045901160bd90530bb6176404692b502f6414c0469255008a17643c58689048e0db485384870b7e1d544ff90aa830f202453940f3a4ca42ca022c17b20a6176c2ec808d256a05ec829808d24aa0d942ec80a90d1237640c387e9008a2dfc24e80f30eb51a263c582471bbd05ee04691fd23b2023497a817b011a47f476b8845109246c42c2cdf1201d05ee04692f5011a05ec8fe8fc9109105ee04691fd011a05ea064c0c91a7d02a6054878d100e161442f46618f1a27322c2c0a90f1a18342ec85db04e2161423a841f026e19cc62d45858c1a3d741118c5a815316146af80a88c7302348f891fc8c6b183c308806a8b7f18e40224589900e350a2c2c0a920a617642ed808d256a023405490530aff435c92a40a9811a4bd404680a909de061c91992d2890f157c3e040a9900e02a4306878d1d1a09c48808e0b06f2231a138c8070bb2176c46340a9900e02a43c1885f0152201c2ec85db14de121c1388d4506ee2e6c0364487900e176c2ec80a9011a43ac6ec92b488834ce481a4271a51a391a054c807011a13bc24384410152181403387f104e215fc2d9885f0f2e499c68c80108aff201c27787f104c609c497785891f2a42aa054c487015213bc2bf80451fda35c43a9457f811a16fc97a808d090e1104054880709de16142c48bb3019618d442f879714de15fa31ac8070c6a22cc30886611eaa219c24992068c6b09bc01445bf890e110404684ef002a005c3078b8700220de40658c6304c616fa243c8070bb617644d68d44821f201c307810e815302a42438441100e27641ba82690f2e3bec6a244878152121a2dfc55f1c9915fe1a78e5119b9121e403885f0f2e110468c90b288df2d7c5a6871b16d5089635186a5151105fe0ba91d08153176c2ec8807015235143cc817f179e19f20c3c08d09de371a0bdc55f1fd102a640385d90bb605ec6d9879913c647ba046c801011a155c76e8186812328c4625900a811b061c237880109de121c048860d0f1a02a411285d90bb6023446392cb192e3bbc3188708844b1e3430688011c1635442bf841f026e19ec8cb82272161023604880a9030e13bc5ee878d0c1a20042ec85db147629bc4638525263a023489540a9830e13bc5ee878d0c1a200424a8e8d04e218d45e989e31f690246243818708de200427788d9044a181435987f1015216fc1f986891aa234fc96590bb01221a04038932711551a262ec85db217516fe27792b10c8a44b414381210a4a068e04682728153200427781870c0a1fc43598e090d124d7c138929f07e64ac432286411e3644b40d18525218249dc0544225890e061c23788010b7e35d42df822511b2121c0c3880109de349c64488b52606005400b860f0fe23ee416c82729913089469385bf090e061c23788010bb2176c965934b191234148ed805724061e6414445bf830e16fc48882251a4e16fc6f34d27808a3fbc3a94c898b6216cc6828753008a4d2a2dfc4ef030e38241128fed11b211bc400881b0a2e15d468c8d2725de36cc3cc878319110896243818708de200411285bf1aeb) (ReplayFast.packedGroup 6 0x44007800d0062200464a899f010e04dc02787a3003227440bd8c1f133602447ce400b801642ca89ad11b216544ae4a391c0a2370b44884c36b054d1e8e3d190b298db1b4c6364c1390061ae479b49c58aae304a3d1c011001e021c0068c1f100a3e744e282d11f26322c3d182a7133e266c12c836b185649d48d586870da21ae47168833134a292c09e85f30ff6442450b8c09004a25cc52f84e711b5442604382d1054e0dac8d58805001a004400787a3005240d44368cdc938b00340078011138a021c60f8f9d21e640d42ef910913aa01147119249004e460c0278a5f149646144d285fb09d2172c3ff9154938b003c008800d142e2714884c9b9235621ec81a49c5810e307c7ce89b9056e43cc008800f001a01147119249004e297c525899b09ce20e46328317138a404c47e87ff1eca236c2c885fb2282013a880c4e9209128b63dd8a2ca1e714f481a50dd90e640d2860c4eb0c022572826cb270b4e2dba820c2612099377e6ef9041235142ee4778c1b1f7337c45074d5d9fde0b347dc4c7587c21a9c2a484d118ea29da650c80519411db622d876d0ddd0f0e87780ef0c26191c24d83c31aba016a858c4f107e614948778646a15701145618af116622cbc3be9264a14f29740228a7ca11720ac834507f8ba6172c834cad3008a2b0a76bced71731410626e805904a1407e02a85c4a01f0d847564ff596de173c59a4fef8d7235aa7f6c6110c6a091c03791429d373a6c5b74fe98c1e0f048454fc98b2201148ba8dcc87d3098c8758337108e307490980e307d13ee635c880311e63ed65628abd1f5b21ec5694fa189ca2c627cfd3471ebb01146ff4eed8bea2b2a73bc357061637da5fbce9f15a110d673b8b6e883f2c4c1f08b4e850f200c20f8e090f061ae4143814b1e8a1d144798d32883f181435c8287029619141328fc710062fdc00b88f3103a10d48cd841f0f0a46a26ffc4e51bfd0a1e77686050d72200c2f588bf103e3d741e083cb194e0a1c5f94f9589d22b0a776c6050d72200c94f82671f8e17ac40e8f5d1f2a155c21a8eed1f3d3e568cd841f1f2a06049974f9f90061ae4302929f04ce3f1c2f58f5d103a23cc2ac843b1f2a06042c38d329f2b25c46584f5d8c0a41fc7044309861202da7adcca1158934068288d0106193d5e562887b15793d564178831165d074e13781d29e3f4ca402d4efb857e23d276ed129166d3b5e49588ff22513a360a9805a9c7f1d148f24e319202251c593901304b62bac0618b3723822d12207c40b081e1bf26e8d11b164537366878b351686164c59244c79006131a664c4071991372e04b8a369b5738c42834479a66e11e2601cd1916c52f8e20c83ed089d2f3e3f687ef07a52de61b783a88bbf177c02285e2941f127c2e04445808a11124ecc33d23a6016a432c0450bbe21924ddc6050d6a19024d3c9a700aa015c6998f751bd621224d3c2d71d460984569487185ae3a8a3ddc6cb0aae43723cfc2510432087418546d98e4e190403a821f0db21f0a393c6411c6e1f3436cc43f1e2d1aae2738b368d0719cc73780248ce70b4c56945db84c60a5488480a70406016a2ecc2b7064a16747b2412b8fd20114387812b1d123ccc03a807122d515fe3038f4b0c8e054c0a58ff50922016a2bacacf159a0114341444190e24a2a1e8cb270e4e2d42138c7391b9a1f12113c1ff040a0eaa0f3c01120d10236404837510c5013e008800d001e269a022c045011a013c012880118b61e34306885f17c609c2027c04f011a079c8fe92870db1079e04689bb0bb2176c76c8ea6809f01140468cef1d1a079c220804e83cf02344dd8ed903ce3a52046c045011a0f440128575044e15fc2ed91cb0b0236c22bfc00d0022003c81a8e231f59089e86b93070f32089c10e8db10d722f3a1e8c08d23fa49542bf880907a20a243dd89d88aff02344ff404f8b5e013a220d25523fa201c2bf85751abe300c2ed8440811b011404683d10ce600942ba8cbb1c460034008800f206a00644478f1f137119ce046867318a602343398c7d0bb220241b588610d56283c3cf467387a2202474a87bb05123a9a1e8c8090bb63742144c78b1735023602283d1004a15d404691cb21ae42ca046c04507a200942ba8801011a441435c89110b021e0c14485db23be2184339821d1962278e21d85c2933317d467f466f8a5e3b8478043d187a2314c1e889e30cde023402289988cdf201c2ba8d5f21ae218c337935093c70f44629808d008a0f44355899996fa013a355c5db0bb2435c4f1834f001a003c81a888918a600621e8d1f9008a2dd40468e9526b236ac6af804f02822de435583d11c7e1e2c4cc46aba4621aac4468aef15f22bdc77d8af49b573a549ac91f9008a2dd404685d90bb63a9c3c58dcb009e3b748df87e51dae42643a28e8f108a13746d58bc69df7139461d8b8713513b76027821d1dae42643a292f10f8a1b1c26e4ed796f21aac75cc88d15791aae59d8b19167a2ce455586ab135230ea6e5ce950bb2176c753878b0b924c2c8fc804516ea201c98382271a86372c5778afd15f22b5457a84e516f217d45c389a91a3223d420386870b85372e5678d71911a2b12046cdcb1ae217642ed808d02f5372e02283611b963a52753c34f234640d272cc6c1117d394690991349a7f032c69f47498e921f1a704c6050d62)) (q (ReplayFast.packedGroup 6 0xcf478f402985aa1fb43f4826504ce00a494f80f9005e01241f9849d20da27641468108809300bc01480f90fd2099c13287ed253e1fbc16a8dbb0ea6093c0248493093e0fd4292828d256d0126017802901f236ec3a9824f20da1fa413382650fda4a7c3f782d5067a016c0a6803907ea176c7be402f805203e43f4826704ca1fb494f87ef05aa083c0178dbb00de1d5c101804880df127c47740498eae09240e081b9007205d420c83f50cf64cdc3d0804508f500be16a83f3093a37c43ab8203021100a616a86bd0d861adc014849d005e01246f889d9221e23ba024c08b009100be36186b7093a0ffc35e8753212628fc33580391fd500a635b86c30d7a099c13287e90fde1fb401480590926127c292828d007223bc3a9802f179e4bf4036c06f00da002a017c6b70d7a1d4c16a86710cd206dc121909680531adc36086c30d7a099c130826304ca1fbc16a833d005e1d4c3ab8029049200e47f586710cd62f3c1d2866708f6442c6e34667a5060e9a1d2c7e90fde1fb4022847b1d06217a017c33d0d821b0c35e826704ca0b5402480a71726016c01c82491fd605d4338802f179e11c400591b306de382c74b83a48bb70ebc07a8ba881f3012414682650fd21fbc0538b93014a183416a929f021203e402d8249038200e420c83f507d71bdc33d4109893a0fac02d8039185103e63f4860d21ce1fbc02c8493212e0f4c1fa8679007206f2024c60d0cce04242ed87e921ce012486f80f88bb70b5414a92df21de127429241098fce1fbc27984f12662050c94f40f985aa428c7f392df0eba1dec84b40498cce0b54851860d0e762e4c02487411bd631c414d91ed25d2176c3f782670052279c29283eb078218c4340878f0342315408480f101f20e92333cedb201a1adc35e82d52146183490e875d17a612743c786670a4a002c72587ef09e24cc40a1806aa01b1adc36186bd05aa428c30680750f2205d4806921d0eba127429287e709e2434a806d0a30c1a01243a08deb18e247b43f78685201a14925e9c6b70d7a0b54851860d243a1d7484b849d266214940a187e709e613c45e950338abe149a060c0c10b193ff67e28ad29ff345941b183aa9f8b202c0bb86bd1d513e763c3878500153aa630690329d4f2cac3508a8c9ca30df44304e2d859a2b1a684c11d030133764198839192b2c040228af091b30dec1be88d90015226644c870e987f011461f87090e0e3ccc02c8e16987f011439e873f1c2e3ccc3874a5f8ffe4382529c6cd1ae5292e367876683c313a40f0429d89ce175c14e416d8bae05b23ddc7bb187d285e303873b13d7211432089d189362ee24dcd013157926961be800a933f3e7c46d88fd03b210a454341d984ea0c5c13e81d923f60bf2229caf11ff22a32214c27515ea2bbc09e84e50c9a4cea0ecc1d916350f2e9228a5310c1034e03980d2870f01d41c340b184c60cdc18880b100aa01640fc85c108510d3e166829482f713a42b6408b814e2e4a03bc3371092022c03b804501e716cc061408b866e211c424849f0062098c00980871bde016c827808b220d021e02a80ed00a501de19b88471092127c018826313d607e46f5805b1ca203b408f8052809f3aa4229403184c60cdc4238849039617543a880e32426052c058401985ae0b3455e40119de60f2c340400f85ae306c1a088ef001e0ea45e180e91d2d003e1b7836d13ea0ebc0ff8252801b2c243898b0c8017003c008800d001600640b9834f111240d2005c173069e267c8d5802714961e0c0058cdd110203cc4dc400b804e292c4cf91ab0f06201c43081731d4e009c525899f2356201c3c18173069e002c7168087001e00440068031118e269435781371c124a640228a5f009e20d40bd8077041e49941b28a172616152a4cfc17321ba0d3a4b1c6a51acd009e0b9834f004e43748d541e78fbe097444d8ed500c61ddc32c4027801638b40b9834f0d3243cc0228a5f02f623d44d584e9004d05ee0058e2d02e60d3c008800f010e003416189631371009e008800f001a05cc1a781e7133e17cc3fc804514be05ec66e882b12ba009c7ce8173069e0044007800d13a2323444089b882f70044007800d03ce267c2f98173069e011452f87f9192a3e74013895d107205ea64ac011001e003403b8c94933720d47fe49158e76181c7e241e7a28626e448a90b302e60d3c0058e2d0d3243cc0068087001e00444b188f51356011452f87f9191a20241b58f9d0562009c014886119ba21f40f384e90efa43140274963856644244e84915801e00440068a17122a33748a189b912c64bb47ce4963801e00440068a17008a297c2ce84e7001638b40b9834f0d322e8a48ac04514be139c0058e2d02e60d3c34c914313721fe48798011001e00344b1891500ee3e7481a82bd004e23d444489ab03ce313c63b87450b52211c18a833118ce266c23e88391a11450e0b9838b1d4d44d64038e0f8d6e1814340400b801632560b98ea6933b17543a8873b0676383a0bdc17b1335002e81a8173069e002c43991aa8017021c00547a38b26139c62b44e1935623d20b9c011001e00343d1801902e6450c8d54173810e44d4008800f001a1e8c270402da2ce46ac3d18011001e0034016808713a2446c4dc8c95133a1b041698172a2cf003c008800d0f4600648a1c877206944f612d9170992b) (ReplayFast.packedGroup 6 0xe8460d91d705b220942978ad3100a200440187f30fd21f9c7eb8077108a16dc7578ead183637dc3af8855139224c44a382d900ee21142dd85b71bfe3ab45f5884701de1644674852d080e3aec06980971a82360458140d3843e0a5c74281430f4a034c03543a19bfe20047568805035e274470983a1049e20945698eaf1fae2014563880526161fcc2f988f7123e2b0429787f31fa6101c87c49d181de475c00e834a922f09cc4238c67122d062610d81890f4a005c6df4917900a1e1e7ab8a62887f2a7c5638a2f150509ce31a8845108e03bc40f881d087e016c7ba8c6722ba07f43e687c517be155c21d8e17004a1e1c340891704e61fc419584d51a9e0b72139c29f024e09ca48bc04500263f0c0c08f57045518d6422884701de1f943f5881d087e016c7ba915d03fa1f343e28e3717be155c6b4843b1c2e009479b8f9d0f0e18d470d8916887f207c077805917aa16ec24b83a123ae00746ee834a835f1b143a2843f13a21f9440f8845108e03bc0fe83a100b6126c24b8dd3035e475a4e8c7450d8a27aa393c9d1108910fe3a286c50f9a1c9c3a286c50f9a1f9440e8845108e2f540778bdf00b610fc1008dd28e4f32fc5dc421b8452086c3e246d98e4e1b6432141939002064a7ccd001132d3db6431836f00150c1e03883069bf71b1c6fd4ef985663a841628ef9150d0ffe24f90ef07fd3c7e61488609e0f0afc5404ef9951e21cc4448a9d152e0dac404828924ca1e0c75f41198bfe257408c865c9de718348914a3f87ee00e2507c849141e211a334c3490cd10ae61a08ec3183637bc3a182b8878728fc1e145e19a1a1782741c0fd0bbd1c0e75687029cbb39742e58b309cbb01149204e4b8bd62b32722c341183a1d343de92dd1cad385e4228f07108d382e30581548db31b640fd825097a318145e84dd9908e21242ea863b242515fe06f90c6806300c439d8eeb0396001c077857e814302840354dc7886647ca122c80304893686686806698e32f0c4308c55a60a30a626285de97af172487a4bd38d8a17aa5d9c7e50e4d2dfe3f287e91f8d23ae30387331df1111e36688eb1c8a1914223803881cb03945bcc3a9075e087412942b981da0b5c15c8da11cad0f0e303873b03962114077805b04020f0c7ef4a3f8e82211448acbeb093624524f7c4e921051e0688c8ad287fb155c1fe43238c0e19043218e85145239fc25f870886434cbc3408ef325964c3a142c77f0f02002a00dc32100360a141918f7e93b32d144ec8f99162a27bc1988aeb06822ae412d8ca31d8a2cdc2e585310b26139c27d8df92686488c5ad912912a2313c4ad899b0a0615ac5b183d508ae24524f7cca3166e172c27d81cb13b22c544f78df9153a4d0c5ad869b0e063e4c56949ef962a072c401884716b61d1495c49d98d963bfa49fc8030d86445a1c3c073070d233e131831091632ca44368b3691331c24387849308ed21d642f88611bb203f400548178a5a172c561466786e242fa23fd15d0b7643aa12bc593166d08ae2268ad2806b4cb4460401d81b64464562866706c2164405e807704ae08ac06d8dff0da644643d3818b1d9e2af45618a9f1f5a4c3404e82b7020a379c4a1894d189e156448e88cf12d2109c40b80b70bde007456588b1106a24fc2b5847f08b600d240bc7350efa211c3e184db22b9199e8da80db8cce08ac2c880db158a1134169875d160e131c59c8a211675036e12b881701b6200c3608f04902f11347b640db84ae16b478083611bfe199c1158257017a164406d86f9961e223c57640db94421be406d8acd0ebb201490b46f999d2338c4aa80db111e1c043668a1710e9036e06d8af48cf317ec59e467197ae4272137c26f0cdb343491f46699be2211a333c257207508ae2e48257201e200442f808d10c608ac1bc800b177a44122edc88f1599095e1b080bd1c26127c198919506be2b141b080bd1c26127c198919506ca0d7c16d85c101d20ebc12782568b6b45947f044f58b6a00921ffc30d16fe038c02d40a3814601aa1f5d133176601aa1e9ca8b16362c742f9868f0c4d0a9640282a486db43fc085402786de0db401343a589e613c403587eb051b0fe43ad424996ea150c12484f309e201ac2a0814b16221ad47cd42498a862dd429791c71cb9090e321864102a60fec02d4223801606043d441b98406055a0dbc7ef1ff5069e306878d113204da0a6c60d0926385c1f5410986c60c2a037c67b034e1a12024cf3304460d8c005402986820b54014826718e20a4c050820300de016a014c10906820b54014829b23c60a548f692e9243e098c477806b093e27640748003075e37c412181b100922de42208ace805300a44f788ee81f313dc27a806a80db2b0c2c98ac4809318340058f7d20ed00be3f6826504ce205a014c2d5005200bc24e8493093e053402483410526050c035860f09e20fd41e9806d1b8e022e40188f2809300a4017849d093e05346dd82d501f201240b881430c2204bc0ba87530df2371404587e70cfa1b0c01c81b7073a316c8d9408b9b8a022a0bac6bd049e06e20a6c0a509e61492084c8030d8223ca07cc02905aa0a5414980a502860126024806a80db19b43f8406b80d601b2024c0290c1e13c45f9802909e200bc24e8dbb0926183c1fa849f0a3e01243a9808b97ba46ca024c2d51fde157a017c2d51d46)))) (q (q (ReplayFast.packedGroup 6 0xe45c4801707dd021e0698c1d009221241a29119010e3ed204ac09500d5062698581891581021e40e852f009245d487591192616034c60e88491ac20d143a58735035e01141e5827313a2021c10f91830f0648c417e84e324162b245628abf082241fc69e42fd8a4a2e246828db8810f213c7cf8045079606bc4e8821f0f0648c49058087158106264dc8a9e810f4c2c13987e3120e336c04385931585021e985827303110126069874d1bd601243dc80871002218442f821f103e0e7c10e85df04a2007488c83ca810f0124043824f22323ed2043c1af01a61cd43a68bc71bd637fc02487bf183a03b407190ef0b221c44221837305fa395c87d82d7010e206412887e900ea415c31a42fd9d5a164419f9223246237fc1e98ab9166e2d8c41a82fc87a748c46ff8f55153e0bf617e8b3919fe2c6a17ec8bd17c2405417e83d2867f488c12c930b0f3e0c341888357073e070c40f8fd7067e1e945654373888620141b94443835e034c39a874d178e37ac02487b9183a03b4071859110063fbc6ae844304a225c43f587ed0c1e205a221cdff05a20e7c6fa8843261609cc1688a9f158e2b145658999158103fe2e1867b02520602024c049103e03fc16992751f6a034c39a874d178e37ac0d780ff003a09cc0248087103e0b4c9858591109e0f147cf89d1043e1e0c918920b0311087e4f9886081ff0124043881d0a5e207c0d780d301fe087c1e284430bba274600585df0f162eda2eec74d1bd6213c7cf873524620acc60e80e901c62f1c87785910e2211ec16e8c8706fa09cc43188610b921d7c3db85dd138e21544cf8ad8938f2ab456f87ff0fad267e139885515422a1456e8adb197a31648e04855806e3e7c3ff87d715622a0452289e115521a3c765898512e6101c6768e6a8faf096c4cf45dda46228145348b2d16a62b848468ecb11f911ee1b783aa8887012440e80d30e9a37ac2ac43c59c722ef210fc0d301fe0124043874d1bd60dcc7828e790e6a06bc918881f0e9a37ac60e80e9178e43bc2c8874b0e2237fc756833f006e0b7410f8f55075640447fc8357001613643e5875f0986366c22782591aae0f14659437381a61cd40d79231010e2074297881f05661d346f58bc70b221c44615833f1eaa12e419f8851244637fc9b48373070f2a1c43d8a8e86e73ab465e868f12e625f460688ff11b623a40b2825d000222d486d433f95722a745a88b5b20de0cfa07fc47b0faa1f8406987350e9a2f1c8778c1d01c6012440f838706e609cc04381af103a03b40748deb0e9615644528ead0bba245c07f85590a5e0d5c15084430ebe1edc42a89c912621f5c296491795d6096c55c447b81a61cd43a690ef183a038c024881f070e0dcc6158087103a03b40748deb178e06bc2c8874b0ab211ec452c2890f06357c641800b0d5703f4430447b8ab237fc13982b31d5a17749b386ab08f603fe452843b01fe1f2a452cca901fe3a1c72d87eb102f02547f640ff81fe3e7223dc52f06ae0a84221875f0f6e11ec3ebc407213e355c34046ab8d561ff45a246ab9d921ff42c1c583157111ee0f28c0315d507960f28d9a8887278c3e5437384d20c341b983111f0e0a847ce812d0cf910165d28adc870f0124043881f103a034c60e80e90e9a37ac5e3873521de164416e83ab0ab20e1c3e5843b1d0e170c30891cc870f37fc1ab875f0f063e747568df506c609cc56988a510a907963eb8c32810f2074297881f01a61d346f58bc7035e1cd48778591183a1d2c47982cd00ee37747da884f07963e7c2ac808708f61fb43f7826504ce01ac0f28fe907e90796139923103c909ce8c28ae310722cba0f2d20b04b223dc62e891f158a2b04453881707aa101c5e741438d562c9a043d213010e048c4bb404981a63074076874d1bd62f1c0d790ef0b221d2c38887e9100620146ff804903ca021c14a81430c6a005c01b88190806419a0f2c0d30e9a37ac5e381af0e6a200440288030fe61fa460e80ed01c643bc2c88711080a37fc0d7923104e50126069874d1bd62f1c6ff81af0e6a20044019231100a1fcc3f48c1d01da03a407190ef0b221d2c38880490886137403a8635070e007456992ad26164a0c0f288dd075639dc4e483a0870f37fc4019231100a20043f98917075e0e1c87e92ad2616271c569491790023ab448b49c79bee3af41d049179002298c15988050fe61fa416e8e2507560d5c941831103863f5c3d2c82f0ed621546858c9e8c6b3c0414a8ac11c5a2b2466b8abe8887034c3a68deb178e37fc0d787351002200c91888050fe61fa460e80ed01c643bc2c8871109b209cc2028087052a005c01b8819084a1142202cdff1002201440187f30fd2087c186831106ae070c5698f55100648c44028801074227244e3897513162b1c7eb92bf15622f2437843a190023ab440287f310aa2b2c3b58fd6843f48c4956821e84e7164400e92ad0286087e985818991ee3174986414385b20a52024cdff1002200c91888050fe61fa407480e321de16441ea84051966136400b808714c63d5c1d580491d9e0c4498592ad0b562b02069c845108e03bc31a82731002200c40280d3000e126c02d8c6703ee08040fe87cd0f8a38dc0a190530a2e06244128bdf088606ec16e4143893600942e040d384e620144008635108a211c48b805917aa16dc2dd84970f86) (q (ReplayFast.packedGroup 6 0x3b521f7c25b11ed0f4e10f837d0ebe1df4431923117ad0e860d780490da61ae421f820722e60e1c1e28541227e254442885f31d9a12e2104c4111a3633a2103c01b087e0e1c02486d10d721b4c0d78b0516162c0c56b88390ffe45cc1d04189831245cc00d8ac08313006c0c481851581062602486b91592006c56083ef087e0e1c02486b90da6482c5418ac315762a7c41c913d041e2af200dc2070036062427d843f00921b443698190840f06241f7401b8092006c36981af05ae0d047228846831b30f41d7418989f6006c10487b0803713ec21f80490d7206bc1e98801003617740c683cb03123f2476789d1158e087c1f0875f0a06250c6068207159106361e98801051206344318bbd134906361e985dd003613ec21f838700921b4435c86d30d0e06bc2e4855909d6234424587ff0319177600d83d3100213ec02486d10d721b4c34381af07d23b3c2ac84eb10420b7404683750b9221843af8d868a43211c6f48e1689d70e1c02486b9035e17c491891410e6a1df438384911c2d122e5578b4715ee2a4c57082b51ce5006e02486d1035e2c2435c8b0b0be60e1c5828aed14aa1b4c54489f109f610fc34385370582122c1f490eb160e2a942c8813d2382027468e894d120e006a245c0490d721b4458587ff070e2c1421f86d3035e2b5c41c83a10ab2234455f43d380921b441e98aed162a21ec58343d387a613ac1c3848b158513ae27d83d309d610fc1c380490da21ae436986870bba122c55e8ead0a41122e27d848a8bbb13ec54e8b5b15a631a42f98805059a24b450f8c7324e5148627d8f0110f62cec2f98411144205b42c88eeb167913ae0d78ac709172344104c20900910f4e27d843f070e012436886d3035e122c1e991b889172cac54690b515510f4e02486b9070e1b4436981af07a643ac756859110a2288487443d380921ae4911843f070e1b443698687035e175c0c6d2c50a6613ec674895118ee06345568adf15ea096c15b81d8831b14cc67489550e0224bc4a88c7308220f842f983d3191e10b4604818d070110fe1c3843f1bfd110e59684e7163910fe1079173030a0e1c02486d10d721b4c34381af087e14bc27484eb16562c1454689f91552297456d8af1165a2ca45188033120619444978442887f10fc40287e10fba138c1c380490da21ae43698687035e208415984e909d62cac5828a8d13f22aa452e8af1165a150409e80331b262ca4473892d088743248f3443f870e3e52214c4e9166d1016918827312b90fbe0d78ac687a714cc2f98411144234f42c8914104e506261c38188878b2ae45a88aeb16022a745ad8ec522790e865848aa515ae2a24576913d16150e7e58d8ad915162c74553913d15dd0e1e02486b920a600920c4c0490da60b740c487871041062602486d10da606bc0c48dff067f2b1c0c8ca9f15062b0485a8abe8313012440a86d10d721b4c34381af030a3ed41e589d1043e1d7c3be8ac304e648c498582dd21c6078455f418588fe3292069c79b030902fe2c985aa810f2f846044049835e034c39a8c1d009243ac8ba8849068a021c0c4881f05660cfc05f884f255a4d9c1cf87fd0322213c1c3887b15b90e1e25c936504b6139432691fa83232a8c5438ad504b610a205fc087009245d40c4881f01a630744248345103a0e1c16e833f0a5e0acc18a90eb01ae1d3439a8711035e02fc022828904e609441e288a513a248c410f837d0ebe1edc43185c9074206445798aa3150e2bbc56a8af104b604f43d143a1938e2d1a0c8d23104e6064456c8add15b62b842c9899e832348c40c88aa9154e2aac557859310a9064612d81d9120a31740c88a8d151e4704545419184b6305c09e8b3b165a1e8c58e40bfa55a286453e8ab916a22d145b18aeb122e2c0454e8b27196e27dc09e85f5226238c404e81050916164c47e89050fae0f6c48680bf18d633340e480b7032222e21cfc5f515f221ec59e4387867e06247824381950a096c5404373954642d4577433f8312207440f808701a630740248849068a0c548ba90eb0e6a1c440d790530aae0cfc043804922ea062440f80d3183a21241a2881d05ba155c82982b31ac21d3439a8711035e0dcc5958ed316a22c24274828904a20f146ef875f0f0648c412089a086e7414c1c38373151a2a3c54e8a890b9613a41448251078a377c3af8783048243d45494373a0a645d41b98ab915522aac1c08aa5051213a43538251078a377c3af878321ea2aba1b9d05310920c54875813d06e634841cf890315da2f84353862686e72bac56e8adb15ae0dcc144862704a225cc1e288ff1bbe44a43c18ae0873f04f442483151a42312c1cf43878be248c42fa8b6305121e0c1c38d5e873f305c09e862b19960f5458a8b0b0a4a0a243c18d5f0fd60e1e6c68dde867f0acc1c3833f10a204f43fe839f15e22be456a84e90bea2e1c47e8d20873f21ec59e8405160d0dce54286a715ad0cfe555887b1545062604380d3183a01244248345062a45d48758735035e200440292ad1bee4c2c0c4905315a62af41d08e5513920bf6480843e831320149858803246220046fb92ad0fe600946ff88dd13920e84569408781a61cd402490eb010e2004956917522324c2c0d7874d1092358417e880324621fcc0128dff0fc6241c60e8345062a062217ec8030fce14842ab85251032) (ReplayFast.packedGroup 6 0x1cec399863b05ae36c231dcd7301cb1cec39980e522bd111e16c8151088d039639e833d05ae1e1c39f8f4b0e6623cc366863b01ca0a6a3d0d1eb16391e1e3f48f4b0e7a1cec399878722061fa487f8b7f22be0cf4249c3af09260ea23c3c73b0e660b5c8af475ba09a2d122f1c80b1f863ef4035458f808a1cec1a6c733243102ae0558e6315d103c61a680f08b170d7c1988089108e13de24f83a9074e03a40ff805a89ab1fe43528da8834f183451581a680530d040148846893b23bc24f884689331f943f682ad02524442249c21d233906ce21f81b3078511e62b6856b01b20ed45d3446b88720ce45e28deb108910e642485bd1bdd02fe5ae80190bea02fc5984383900644ea181c0fd0605091612282af8ffa2da2122c2450ffe2d52122c2450ff2491c5b242458ff22d9412285570705091654b87f916ca1afc0228b310faa2c845668c2b15f62cfc16085930bd62acc15791b70bb204f45b3824516950e0e3fc8ee116c90cfe2c983e10d4e3352195c01903c9056e98b815b00b22f7a123c6c105a6091a17eca9f056e2af216fd07f1589005627780150b1e3dbc72642479e6233040fd815a8193011400c8d32802b13dc00a8073019107960229218836b0b4c737417195ba2a849a4925719fd00d61a3881b0069006600c846a8187006c9804019803216dc5e3801b01e6009402280c3087e328c64c8c6703fe14a40dd82d105ae2b349858df502e206d47cf417182e20caa0ddc3af074e03d44fa41b590ee3e840b8c87715562ce45479049167900be4018c4c803307940dd801501e60094401884500321acc3028e072132175440f8fc308f205c416e4019803603cc0128803008a06ec00a81e5018616140178e5909ee21144248205036a4c748a68db3210e0064566887915a507960dd84f7003603cc0128803008a030c6518c991be22124477838318ce2fac24e84991f660b7c3f8852905fa14a41238c2b03c90bf69b785e2848f200c35f866503ca0b4415641e5a4be0cfa0ddc01b01e6009440180450186091c249846b194632642948df1109223bc16f83150fe2138c0dd86bf237215643d8930b0036171c2ac882110ee0acc58c8b8b1ef506ee00d80f3004a200c2498247008a030c2358ca3193237c416f87f109c62124633852911de0c5421f8c2b103e20746fa930b056614bc0dd9353080e2aec195843905fa02e42c585c903ca34f456585f503a110e65608853158e3bb48cc432b96c62ae45b48b5120922a7217ed30b05e60bf448641bb80e636349674171803603cc01286b3100601140b8832b0b1a038479c41718d66200c00b8387028a35440b884d50eb6371421c87a112e206ea249c60f0c2201aa235c01b008a4c02123c845003603cc0128803008a124c12386b30eae08144244247848e36147f68478848f12fc3d0932b00e2091c7be40f381e6360a148c0eb04020a441a5443f887e011441492ad01e701140798361109245746498e34887f09cc3c383d3003610fc23587bf04e60f4c41a87870f4a2be400d91a08b132f0c63f858911f11efe3d2848a848b1e9403b88010d661e7c3028da1048a3c6c1348cbb06ea267439343d39cfa0f4c5b047a58112384c1b2849f0b691e7e8ad8deb0ea243b23cac26906ea023443084c5260a43da3c3cf5516c620d459b464d8d8a379a31aca8f216a2ce2275cb2509d62c4a2eec7ef20bd040e081859f179a23222d6c5ad05763d3a2d6caa305822a02275cab7153642d45a744b995de2bb42a683c48917223c578443f966220d45ae43e996863cb459243d3906a2cd21e2caef1546230c57843a18f261e54005439f8b0a3ee4290425784ae2c9a1c3c60b17f90abe59887a3156508d656d8ad923822a82118c45b22b1081e3fe8b00835f183462d878d0cc203f42ef83cb16f613046ac4189a6023b6c5ae8877167901262d6801b8036083c02486d103122e5c00dc189003610fc1c380490da21ae43698687035e081c1f490eb030a2c647808aa716362c0c58b8a8b163a172c894813d0be610444c289510ebe31cc79e8e1700b22fac24b87c904a20864503870b1025081e0c48805087e0e1c02486b90da61a1c0d7820704622b5456f8a4d13d22a1456d8ae10be61ffc2a0823523fe0abc1e283d313a22b7425185cb225208244a88c7321a23b52157c0330a8210444f48a4d0bae05b487a8f0b15c61d7c472892b0e6a013478e842e846b006c8b98ad88463062400d843f070e012436886b90da606bc1188b17163a20e43ff8c7b073d08c6103843f070e012435c86d3035e45cc1188b2b151a2cb45788aa908a61ffc2a088fd227a23fc762827319d217244ea4231840e45cc21f80490d721b4c34381af046a0abc11887ff168d0abe3ff8aae84631f443ff8a9315ee4d7459d8033027a240c47e85cb17c21944497891d0c5201345138bbf07be08c415742359072081c8b9843f00921ae43698687035e08d45028b4715262bdc9ae8aaf006604f4481890704b619443f191e7009a17e47b8823111c108d60d780490da61ae421f8839040e45cc0c488050da21a1c20883a1194a0c541e989d109461e2491e88610b920d5c2a08ce912a225544ac891f12b624bc38088ad2496122c5568a9115ea2ce401982bb020a2efc2178399099e08c411a8a00891710442f98c8f07de2a044f080330c42))) (q (q (ReplayFast.packedGroup 6 0xbe11a8abb0bc62b940178ad9051e05c4401883715c61ca49a18ade906f316c1b581ae902f417c49f826b04c200e41234813897a3a0a2f1c1710d721456409937088c718342f1402f902e00bc550817108c6006c76d8ae510aa14a45718ad720d62a1401982bb0a2a2b7c8ff900b12fa23a40cd815f15762b7443b911b15d514560b886b32625118e0b8905915ca1ae4989443986d6316a1a2c315087100be55d8171068a00bc28a8664805f05c41668a33068a3fbc1308803052a4b34017852f1a6a396456b8ae515ba1344098820107aa2a1483581571e8e0fec499833d11d2118c56a402f859a4b341308295040200bc3318d3502ad0d160b88345106e34d406886650a4920de0b882cd1fde2b9456e82610a320a5496682011bd63fda1a2c34502e11996130880318621fc4307806a868b328413088030cca307a147cabb051e2b940b886b918562b5456e828f15ca006c574859715b60114940428f9b2a1e9c56e883715b216440b88803008a2b6c2cb8ae9108a212418a885515ae0a3c56a88ef0a523b6c1a28aa1150a41ac57185d5057634ec0198adf201625f44748907033609f455d815f06d6355242ac5571dc1214608e8154906f13ec56e859326922b6c00d87f3808a09b498045018d6614022becd9d12f905c640b817105a22aea0b8cadd106e05c43f986cb1ae615f241bcae502e22b7455d8f9310a11fce3f9881680c3478403047f3906e15643f9483782e22b8442a8a851576205c1688f9315ba28b4572883715ad137e1fc912109be1d9c32480591c1520de41b857c90ab2aec3ae817090a741049918f8310331824035417195c22b7c0b8823510322aec4118ad70d1a2b740228adb100217cc27485cb21ea1d7c430836b10a30a3c56a4843887245fc7754837808a3b5c56d481995c22b7c542868f046a011456d81710be620642ab8add15ae0a3c27485cb15aa43d43af92651575206655d87b1102f2b54409c28f15b901862a08411125a254461680608f7f29fc1938ba6851f221c44787be846b46ec00d8ae9268a2baa0b8c17115d636dc0128adb02e22bac56e8ad90b2608d455d880515c2139c56f85f305a20a3c56b868d07c221dc68e8ae50262446450f91fe851f2bac43b8ae50da2207a11ac53715b105c61478ae115be17cc11a88130ffe2b743168ae910022b644418ae50da230ac479930b02e1204e56e823510262b5211ac28f004a006c5728add102e40ac5718add00362b9456f90bb154208d44a48be120162a1416d86d71ae5205e1478801102e33944008abb05a20dac2268ebe902f2b7400d8d4a851f009456d8adf15c22b5c40b8ae515b22b742c9828e902f2b5c56c8adf0a66009456d8ad900362ba42ce8ad707c2139c5708cd70a061c6c4a18ae311fe27542e492348f7f1efc5744815a2522b5a409c88715d11fce3d88aba8e53186456b8d3107c24bda139c7f304e518b657480ab008a392209dc69f0e5204ec316480d86d60b3c1d345138a26052c068408387c2020a3f9c04525591efe00d8ae484873d2c12146658cca05f43c3c0d10fe11db62f9820886130c24282473f968613445b3446388c61a464478a8e88f3007c23c41e78faa079a081c09b020505be41b816e83b30e2c0ec4689814a0ac2002c8d3000908263ff82088d07006c638416d8bf605b2337c01b001d199e07d8688845b1ffc116412b825647f20d3c78d034d0cae1958444870f005c1c3463b8bf61db22e8c0450d0516d629885d08b1f19bc5ba40c7818e390a279c0f925dd13c62da8088888f13bc6624441808a1a42211c2690ccd0e6e3c6894e869b203c2204283971a0292136ced900310346278826c814b09ac068406b814a01aa063c0c700d50336066806a811f023c035426d89e601aa068c26d00d5004e00980d084cf2cd42e58b42825737e46d840f1910e2bc2072c0dd113d02b64418b3081271cec1a6880101ca207405680930e76163c1338dcd1002213c39f87330e22181c3658db119ca043412985c901e23e7c780831515a2392499a8e15108102b639f873d0e761ccc6d8880101590396072863a815b339412980ac81cb024c133880101ca163c39f873d0e761ccc30386cb006e1e1c6728d7304a60acc056810d01e20c541cd88610f26448409583d51e36113c00b842482572b34985828321e23dea086c80119ca217c431879306de05ca078cce51e9a002c6148b7b097a343409587f0815b2004840819322ca3d3461440938e76163c13380bd100203947a58607088e1b2c61584231e360fb4035826d0fe202b40498cef03060ac449d8375021a03c2223c4470c77099c2ac44478e661cec31d44239a1a061a1fecb43020a2bfa133c26710021cec39986070f7e0ff43f784f309e201ac21187f31036111c42f8861211e2fc425e837523111fce39d87330fe5108e3c9880d08461fce6158db0884720045f443fd84ce0ff4400873f0c0e4af43f88fbd04da01ac3f987930dee108c52d47f38256218423891ac8f7f1ccc39d82670c771ec46d84447900239421fec6cb0aae0fe401b906507f9099e39d873323b9039631d826101ca200430384470c760994133806b0fde1cfc7a5873b0e661efc05383f30a4a43bc0748db10faf0b5c5bc47bf8e76039439988011b62314460c88f28c7718ec62182d70f0f1cec3998db08c77) (ReplayFast.packedGroup 6 0x1acc11c8f2e873f2edc400821f1736002c26082cd11a215641cf86dd0cca3564068439f8c5e144c6cf43738d7e1b2c0dbcb4716921d845a54035842e1d7c5cf8375005e0dac4008019087e18640db86bf06e60b3446886690aae00d48a28a1e86e734a46e183730ec22a4c0488af686e72cc42748372836f18645db8801043e2e6c00584c1173e0dd4017836b06ae172400c843f0dba35641cf80d10cca16142c88dc3036e2c3c5448aed01222a920dbcdc3092618640db871322a628345388b3115f64c24518825b09d224044514493952e1a4454341b78bea06dc57d8ccb156506de2498af1154606dc12d91008927223c0488aaa873f00642ac88d1073d11065698b6316d218cc35981d10d7e2c543608803042e1a1c53d8b69153a00cc4478b0105a20db455c900b027a0aec4be88e90f5a067a1b6c261188a124c1b4836c842f1c1410b86b30ea6110210bcf291b621c1435986c10fa21a1c10b8b4f16ce2a6c589867f00661eb49308a9b156e2fbc80582bb0af90ba654d8b4f12ea402c93e42178e0a1b0410b91bd152d085e38286b3042e17d474842178fa2085c5878883160d085e6d892190e0a1acc931843f0ebe1acc3438217032600bc359888316720ba45558c8d15890ba615d917c842f00cc3af8193005e192c5a58b31167e154c1748779038e085c2568ab31ace2e542588972895b323456642e98b2e132c2e6845b095a10bc496818f12b6262c17488408ef329c442789930ef11f3e578859715fd18ce3198b5a8e0b1f3c382489d96161d84586487589d20822382c7650e0a2b323e8c7d1159a1f4435f87650e0b1c145b4485d900243323e8c6bf0f9f1f3c4418bec8f9f2d645b3876116c11c16402875f10c20dac6d846658cca421a1f5c80504d236442778805257a3ef41f580cd0846163483a800b24f61c12230cc0108c119b63bd8708898f0b4c263452b8c323a643458ffd16b513865748b61166a2adc2fd89ee89bf1fe434c899b09c1124e1a0849305250d1616388f485373ebc68041538536054c44e8523052a0fcc97d429b852e19b414d43298b96174c64a420787f21b2c2ab845508a212d426f41b78c32062c5398afb154604f42d687d313da294457681b70066081c2a0804515e22bcc268852b01320d14473892d033e3d1c3108329046e0f7c42e80d0868b04f43ea8c7318ee402c441827d15f20d1457f43299546062c2d6813d0c3229cc0198afb09a214ac04c80970b9615043ea87d113da29447a38621144e0f541ef85250b22220c57f8deb03d2345c4508935175e244c3e7827d062a0ca4795900b039225cc79188b88f9f1f4c3e7890311fa2f8448e900b08c215aa295c5410faa0a04481892f0a5610ba40cc5a718ad15e606e8578869f09841a747db8ebe1ebc76086848cdb1fb485892fa868f37ac1a3866c8f7b182c40c466d8b7a37ac2ea81530cda0a643f692fb0f6b0fcc323466d9bd6054c2de85d50a3a191c0a48818809701643a7804a8c4b2cc48e08ab28a132214598437395f62a5c122913d16a906de1b98aec811f2fcc51b81b7011e467c88644d784ca19b2269c5f307c2317c1f743c380620f0a252c2bb153d10d67818320819f04d44028c2b24ea117c73880cf151e21b454e40cf826a30ac402927508be10d40678b6288bf1ae41688307242910d609a8c2b0d7248c43d8852f0d0e0b4440289c50f4e488c21a8b5b162a104422f8ab91ace0aec4b9897d181a241c32e8a3d02be00bc1af82a888bf04d461586b90f4e20144e2927505a21ec4297843516b62c545a2922324621a1c21f82e104c2195426b83690f7a0db46ad8315008610446208c8f1302063c2f48840886b1a1c2449223246210fc1708b910ed6104468a886d1b320f7c1ec8981130e00cc4c5891f200e1bbc89f84a508be2e742694135887e0b845638acb20f22b1409a88030d7214a47f7885511e62a0c1598abf153e1a9c6b3897d120e28f401787750f6904d656481350d1a1a3c55f8a830aae3a2a09acac5026a2a0c36982db1ae61ed209acac9158a10d455f813512a21ed40229129158504d65628ac9086a2afc2fa89e5149231cc4ad90a10c4a32f44948d4d10da04c409a83d9153e2b4c3ed804505be178c5618f95239e165c2b64435a3061ed21bec78911f22f0a030c0331302018210ac65d042a195a170c37d05c2221c284437d907622941be8e531076142443684351d3e0b44183880124ea48522c4c8030b1212dc43a437d90760df45fb489f81962e3a1bec83b113e0df4237489f913e394c35c8c2a86fb20ec1be88e091a71ff4710489f913e0df67298711107624ec1b582e106fa234a49dce471ca5243635e81770b850a8e40587ed0545227e170883b10de10d23c2c785113d2386434843491a7220423748c38506463a0dfc2cf02ee00e40df48a5914a11ba1bec6b919761e0c2c08e470f860df425b8e22915b0b347f7451b813a0c22284c51b16710e7619e839d0a112296929887f0a371c6c59e436786ce0da400544d786ce0da40058fef0f6220141308147228a344c854925b143e0e7426b85190a3649c42504147900a3fbc1308059028d227e35d84d90f851dd63c183651c5d086e40387830d623d146a1821b1a111ca61648c8a8a2b1f94773428f8eea30e211ac6bd223905c62738ba2805f05c401786bf0a29)) (q (ReplayFast.packedGroup 6 0x289c310842f085a08ac30d8731168a2c542678b6f057600cc29c8a7d143234cc2f6883f016e026456988b71a2e30ac44d88950d7209740b0827d181e34ba115ca9d16a2066490c8b6f057609d46998ad3100a30ac16886b919162d6c01789170856288a0eac4070822304c5ad4199968a006c76d92fe82d72d6c0128edc822f030c699408f859a098469a808e821f1c2438684bf08ed040e3d88ad281a7034c90c810316b62c9c05f8b6900322d8c2fd810f153a2cdc5a28ed7162a155c56987b12601043e1158b1508523ab4512410380322cdc5a28a7d14322d8c5b480bf087e200c08186870d821afc3598a9d162a2d442688713260200cc087898d132e2fe461087b308ba116c117823301ea2ae415d900b027a25f4474819b022e1bf207ac2d706820e9c1d780f51406042a087ca9d16d225d48058ab905ae0db456940d381a6040e77f930081a7034c00c922681a72d8c0698b69168a220c5b7810f02062b4a087c4fb0d0e1b0436b87028207201427d8b4504ae050c59b8b510bea2da43898a9d067e2c5435f8b5b02062ae4166836d2601040e54e8b51168a32f467c897a81a71a1c27d86b30d96009438140bf83aa06640698103017e24fc56940bf8206036c0ea819902d602fc294810f148d0e7e562810f91b20b4c1418d8e8207036c0ea8199017e1d7c081810f14f62bcc54780450326065c42e8b29005e21542c78aab094a08e66328b188357248c1f2410f82d6220c06d410381b622140b540db833202fc3af80db08ca040c06dc75f017e06640ea880315a20e7c11c8bb7103a2e7c2ab80fd103e177c03a84c11b1a451c08784b70c22060429481ab0796113c06d905d08050e7e0ea81991006034c05f875f0c0a3bbc6de841b073e129c59389d9260112b67e98f7912a1129e4018bb706062e7a1cfc557238e0fe4068811d194d07560b581d524f20e7c0cc80bf0ebe1192249c559036911964018bb7173e0dec07e881f00160a8426085c2873f0754980423981a62b4a10bc803071a2b4a0eac1990a5202fc0cc816b03aa085c168823915890dce322811d1e3508e616882b307163c4c177852f0ebe200c7778a8309a21d7c302867d02be101c3568033085e24cc47487ad0339085e05f8d6b033107560ea80d30ebe2c5442e8abe83ab066440180d3017e075410b88f31571085e3af819710ba2a7a0eac199100602fc1c6827519220e7c0b5419982d606643b080d30c66200405f81d5071a2b2a0eac16b047206620e8c3cb0bbd0666069816b0c6602fc9b08801071a2b220b5c0d3017e2d745b4875f02d5065e16b8d7282d7392c400881d0a5e2e7c1ab8bb70b92207c10f8b3f008a2cc45388a0d1566177c56684e909820dac1ba82a105a62bec01785c3152e0c5c12d8b550276155c5879237138244a401984ac82772c842c991b681a7034c566884f020702fc66f40d383321d8c8fa80bf86e6040c05f8217109e034c3b1818881a70dcc3b286bf03aa213c10b88030d66040c09d8f590d822a5c01981d116ba17d43b88773055e1a1c56682d106da334c09e82bb02d600bc766908311ce25cc069819e82d70d7c9ad413b86e6213c1c593008207085c00c837309d22cc43b18b2e817f0dcc232813b017e12ec1b98465027602fc10b884f0926334c03b802f04be1f7c3b286b303a21afc0ea83e10d82192c00c8687087e1d8c3b98a0d14e22cc454b8acd0a9a00cc16680851eea0d0423e8f590582040c2be88e7125a21ec253893d1282011c46f816b032d15f66398c4f1b5618a225dc373109e1d9435981d10d7e2c343608a9516ba1f7c09d82170d0e10fc2a690b519a62b2c16680850682066643c8f5882771ff41b940bf86e6119442787650d66074435f86c1042e006421f849319a602fc5ae8a0914da2cbc54a8b0d07c215340cc8c73189e257409d85070bee17e444d85030136166c45b419986e61d943608a950d7e2c34019854d109e1acc0e883e1042e00645978b5d10061a1c3af843f11ce24b4218842d0f5e1eac20390430be24a643ed815f058206645658f5902620d0468940bf86e6119442787650d66074435f86c1042e0064343843f0ec617d45068a7116622a5c587895d2086153401983e1125a1c7c38e80bf0b56129c2cf8f8489270dcc3b286c10d661afc23284bb0ec62a5442781d1216a2c321b9c03506e6124c56444cb9002006433782d9250a42ec258c8ef036e306a249c03514362b32220caf515f62a1c57c8af318ea2bba1b9c6bf006a2afc5668687042e11043af8b9f1002087c5db80350d821acc2ef8373073f2b2c5638a83094a2a7c09e900b12fa23a43d68e9c836f37ac87781b686e701d440080770cd2260c1e58e971092211c3eb82d7036f07fc0dd403588821d7c4008217173e2edc1b585c900321a1c01a875d089a1b041699231104214bc0db837302be0e7c44e93610ec221d4597439f961e2d5443a8b3086e7098440087f4836f06dc3af8b9f06ea2edc01785c9003234a412d837316ba2d54598923709d21ffc68c43738ebe2e7c1b5804904731d847b04035842e1d7c5cf8375005e2edc1b583570b920064343803506e60e7c11c8d2904b6124c5068a7116ba2c3c5aa8a9716622cfc9849237006615042749129095b2554498892f114617a42174493913a2fb49b08761152a3b5c59742398c96) (ReplayFast.packedGroup 6 0x20ec1848045097702643c09218877f0fec5ef430986120efc561446598b60434181cd8d06050efe18483bf0b2e2b121dfcc77031e20b418f88410e2213441df83830d6614021dfcc7708ca0c7c41681cd077e063c420871109a2145c18484f30975145e3628d730a03190c159903089e71f740c7831f105a21041ce895b25864b6c2fd85ff0bfa2b34416872d0e56220c62389fd021a473c2e4856c897720b4184825b09751346416830904b617c430284bba4163f521dfc18f107602643668e9b108248b46998711049e2ecc93a4309839a0c2412d83bf0f4e12ec96144cf87e6143410644bb8f4e0b44529838325b6220c59484e90ffe431459e848599de48521dfc4650a5e0e744ad8c77031e20b418f825b077e3e4c1688a53167e28345988383152e165c5aa82bb108233ac2748e5d0ad608b424243bf900a11941ce8c77031e20b418f825b04ea0b9496086c52232207c1598f0d182204c447584bb19122ca45478b3d0f7633ac58384e9099e1c4442085a11f122ec422e860108121ffc1df8fe51675133e36c8f450be22cec264c7ff12b912ee63b8c11026223ac12d8f0d073a063c416831f1076221c54387cf15f221043908ceb0e223e247a290c109431ffc57b446588ca1ec425081cd1f61128636292c288cb07347d886c5240110b61d5825320e201d40388864882f09d42528a82839b07344378c77063e10b44368af308ca2ce420b8d21057630d45474417826204f420b8a8e88cb10b4437886d08562bca221caf11f262b0a216c84f24590c76303820c839b213c41d831d039a21b490c8b3908573e4c56241cd909e48b463b81cd004a0c7443688031fde49d41598a3d151d0c760e6886f15de009463b831f04b64b0c6888fee839b0c74427818f105a0c7c41d8dcd116221044368f41245a27f4273842b0ffa0732215cb390c0a10aa18ecc77063e096c18e842d162e2cac7ee8ac30eba2a32216c31d10de10b45778b1b179621ac590442d989e167467e442b89ce167459c818f063e20b4420871118ee313c36286410c860f5409885031a4214bc1598824863b213c0c7882d063e20ec2158a05163a2cb43d084431082488c0e6c71b0e5e1cc41ce890b18ee20b418f825b1d9a40e42fb861d239e073418e88f0885720b412d87fb0be637fc4ae44298c1a19b21cec39d077b29441dbc88714c10e761ce8a59077229d463b8403077a30440988417148204f41db44179c3a1b4c16d824f0aae4ada201ca7107a3220c53043bd877a29f44368a60877b200493a82bb14810ee643f8a60876f29947c98a48873b454463b859d14ba0e7453a809d063e096c13f84fb004a200c18f825b0576404c5208a4914a237e440b439d8b3a21a4853434f876e3d7a193c3b90ad63f4c24083bd09520f94490841686131d7404c42f7808a494215cc045088a0264366844484af026454e82bd16d908ee28e851702a503e607c84f31e761632119c5f904be236a117d18d1089030607c80ef01d6030423a8094842f005c30a810e841b029417b41a986820ae43348a0e81571bec1b080aa833f189459f416b8d96024c303864302d619020ccc3f708a905ae51483f707da043a082c6cb0132045c61584488187181c7b4873b1d0a190473f83f707da01d44f3810e8133026406186cb020a034c50b81052431051e01280f917e504160cc80c3822e02640618557020a034c0a38edb16dd051e04c80c30aae48b4082c6d11f61030e5a8810516b617cc54e868f01862ae409e8b4514fa28645938025166e095c0a1814716de0aec40c85492382097468e8949129a0f8c1ed8be1120e1efa0a3cad3153a030c55c82bb022e04140128143168a095c5938b5105a2160c2c58916820b04140a3801b1a65051e980810581321afc10b40c38132030c56982cd115a28cc08280d2820709849a792fa8187040c69980c302072b4c04c8261100a0b5c1569111115e155c63c4099953a026455c811703522d44656820d16b617cc5698103033e24aa081c09915722a7458a8117035232b41068b5b15a609845a282d702d621c420880330a722e64217842d16d213241ea801b02062dbc32a80cf06ce378c3bf839d028e0d3c02d851908ce12820b5cb5116b617cc58a8539164e3e7c1e8816b0afa2542106c803041a08ae2ac8c78841b0b5c7f781d581a63b6c90c41a985ae2c545a281d5050e1814359866301a606a42ac41d596b62b4c4028f9316d2034c76b8b37004a13bc80d41a9934e090a0cfcc0d14710416306808e81332a7458a8033168a14e413a82bb01322c9c7cf8e41013a067c58081050612095c3ad8361004a140400c419f9f3e2c9c58a8b4513b22dbc4ed894311fe4d0c0b540998132034c00d8b6f033e033c699419f8132034c0ccc01b15a63e4c699409981322dbc00d81619db64c0204cc83b0132181c13a8a9d162a00cc5a2853902c209ec90c81d50e6623ac0d48a2907aa10b434d866d16b5058641d8905243202643038a9d057609d439988eb035204c451483f307f630442f1810f09de39b204cca9d05762c540198a7d14322d44656813d03322dbc90c87a7013225ec476890521a2067c0cd832702be058465e8b5b10061ae47544161841a1cbc39888b7117623ec11d83252196226a04ccb15153a2d44656813d033248640ea8b6f00662d1429c8c6b04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc03d84c9135e194449788b5033a3d8c0af8131149209842338a710a8610c4184829888cf1aec25d846689931a1c47a847114e21aec25dc53f14a911c64448a6088cf1a1c306807b01021dec35d86851f562952218c88b14a20d042334309812e1a1c03d807d18de23d2124c80b149104de18486b514aa1ac43598a750d0e092452282bd086204da233c87d14f110c652a853f14e9092618486b30d6a295435886870862092409b44318d660b1c53a413794ea01fc03d808111ea26bc328892f033a3d8c218815f02620f5409b8fa923650c2620386b514aa1acc184434584c22922184ca750d0e01ec040853f085e24bc4d7834485fb234c59a41d596de4b243e041618a561a745b440d384c2447a04cc09909a2034c0b084ba81332c9c04c81d50ba23ab42c184d116d22d1404c86cd0dae1b045a88b1519c62d6a0eac0990f02045c0ea81170ab2026436b8efe82b70b6c12786d318da37740e0811d02b50bc6087810d1be507361d391e91751050e50886fc821f0114086890b18ee20b418f825b028641140878b41167211c426e81cd167a181c3be82fd0e12070c178835708ce4cf20e6c4dd18ee0c7c12d810d021e2d042648a8f057a30440998f15208a050c59c84710ff227f402282e5073a063c416830910821c840e68fd4861304345a087f913fa0e74485825b0b42168c45b8f450612431459d44dd821e13245478c77021a2d0415e8c1102663c543fc8143167227f402282e5107641141ce895b1216063c416831f04b61c443998755108239ec06b85a1176222dc8e7830905e64294862895d06ae1bfc37691a70b9215c2264c10d021e2d0441d925509920dac2d744c99076043492a9045049e050c0878b3918ee2d04238831f04b609d415f827f09061d1c5d482cf0b5d120e2298b85163111c618f81310ab9043e086804505ca20ec92a90450286063c416831f04ea21fc2cb8b4d10821c44087847116be181c3be870914521b2488e4471831e0c7c416810d008a0b942cb884110fe20ec92a904504b61c8439184c9021a0114172904504b6128c2388357090511c60868a11073a242c5ca8653038e02ec5da410f831e0c7c416810d008a0b942cb88410e22050c43f8b4d208a096c0878b5f1e8a11c2264d3510907391c238cb57245613a4862410f831e0c7c416810d008a0b942cb88410e22050c43f8b4d107649548228607021e1df499e870708cf12f473f864688a71b2412786491c6e1f341fd83f909b907364858bb10dd60732184c56709da04548524143808a04340a182e5966621fc5944143828618644ad890b031e20b418f825b05ca165c420871105c21df417e84570b963782087c25b063e20b4485877d05fa0114086835726a22e5423884670386145c3f2810e85fb1c2c38381c30fca365c17842e59076043492a804518ee063c639882d063e2d04172884105fa04fc69088110b5e1e6c603836b1cf6316c37f42fd831e0c7c41682e5108216842d1810d16821fe44fe8045073a262c12d88b705fa39ec2fa895d0aca13b40e486f285fb04345a0883b24aa076c0a142e59076043492a81431682186417081db8efa49942d741cda39e0bd20a1d045021b242c0c7882d063e0c2428084f3021a210438882e1039a220c0a181db05ca02b20a1c80102862d2a172c309031e0c7c416810d10820b8438884f31002242c12d81db0a2e13a43c684c883b720b4086818f09e60c2418f884105c21c44400890b028507362798309031e0c7c416810d10820b84388880112162ce43928b3f02871df428b410d8a020c24639882d04b609d40868e7b1c9e17d40a192c3015a165c2748b3f12ba215c3ff85291675050e184810d0286033c0e684f30a02096c63b810d1cf620f4184839d131620b413a875f0f0648c40ed86ef0de2446424181c9038a0bf49058f0d12ce354a0edc501061231dc12d827508a64d7427487ff218907362798501021a20f4400830918ee31cc12d82e5176e218407e85df00ea12dc1e5911908a646a42cb84e90d0e1ae459c8a8f23921012086c59109e620040a183091216073408692c3230627543be8de310c20d5c07e8b95038618c42ef84bd0e1e1fac309861501461492086c1cd09e6164440081430612242c63b831f04b609d4172810d0a32460c3be927510c249948c8835703b6105c2ef8b95171209fc25e81c3012e3f8c387451989e614041848c77105a096c74880ad0b2e13a428c84c9a5b617cc264451990020b942948837151e105c51e41cd89e620042808309121620b412d81cd1d22145c3c692db0be61ffc4ae84e9015b02b459445178a32217a0e6c8010a39050e2808309039a063c416831f0286145c5a88099166e2c9c2ce88410e4a2da436985838ce6209228bc5010612242c0c78c4f105a0c7c41d827510023734420871105c2145c2c189d50efa21841ab80fd172a070c384870b0c2612f40b98477091a4bc22c1ce910e4a067a28bce671b461df49328ac08287140418481cd031e313c416831f10760b940a188011b9a210438882e10a2e399c6d189d50efa464443085df096e12f48108f668a2f0734280883b1b9a145a28ec9d50efa1466430835701fa2e542ef81c3097a1c2a28bc52f189e3e7c67d4143966e2c9c0a1859d1e5a2d12280c04509e7073441d84ba89a31e0404c4309839a) (q (ReplayFast.packedGroup 6 0x62c05b8a75026e29c40b9815994020ad453c8311024205620b9c13714e202dc53a82030e8a05ca101c13714e21ac408680b714ea01fc3f6818b1e8a04840aa805907722ee453c413788ce02de0868a45016e00f402f803f00ba00ec0459289026e086453883090d6609c209bc21914e21ab43508a55088e2992086c34500fd02de03f82bb068a291203fc03d007e017402f803b021a280403f8a750d4a04dc09882c71ec619444d781950aaa298203fc08b007a00fc02e805f007604345008137026201ec03e824900fe1a843538a7114aa298417388c9122221542978a59016e027410142e7989e006c53c885514b213944ed82038406291203fc03d00be00fc02e803b251201fc0408f6311ce0b9c6398997214229e400d8a71017e1c4c3d94249807a017c01f805d0076022c944810d140217d409b813100fe020412486870d7229c405f87131f321eca124c2b31ad508a653c801b14e1043609b8131011608a452a824914ea0e6453880bf0d5a04341978f62821b1acc302807f010223b4173827b132e1ecc38882ef0c8214bc08643998492086453a432f85660e0a10cc01b043229e2124c2c704522954357813702623d8c32889af065d08a61248399026e08a421486051d0e1e0c53e839d14e910a600d8eef14c210a453c42298d6a18140c58a71086229d44018eef0d0208a46848c2b09750e661cc8a7108ce111e53886b514c22924615888f14a110c62388a708733092420c86b5026e18140c5839914ea006c1438a6114f22154214867d06e6047431f8dc7139a0552214c78310da29f21ccc605073238fc0b943c98a4a038c04a43998832181409b8dfb0d6a062c1dc8a790e8a19046e38399079240f402d43c980aa055408e8587077b29f41cec87314c10e663a29061108d0ad615e813d0d4a258c6408f62826f0ad453a8173056a29d409b832514890cbe29f88f4864b11c45388311857a00f402f803f00ba00ec04592891f82280409e86a50bea3d8c47388e50ca231cc4d78627032a1c442978311108e2984198831d911a2942188c03d00be00fc02e803b251217d4639862907aa31dc3fc8a4d04e6096c84184ff0502138c7928a588613017c02e803f007600f450090031902402a15ac03d00be00fc02e803b01164a2410c8a79003629c415a87110e2629943028ff0856b022c10c8a79003602fc5388137148a0ad4530821914f2006c5388803111e10c452842b5807a017c01f805d0076022c944807f01021a1c35987b31402412c80542719856292210cc3b714a20f445388a6110da29f43c1885d149104de09b8a75040629c41e88a7909760d0448d42039006006c35c88f3077a29e209bc13702e70ee453c4137826e025c2a1807b00fa05cc0828a51068202dc4648c6b189e26c40ca8a650c0a381c52e820314b223d427386871ed5080e053834722d1065635288f482e70acc16182930682294209bc10514a20ee47348a78820b2234530408b84e204dc0458104821b0f54814408b94f20ef40458109877229d2082c27114f2100c08281091e862992084c10d148a09c453c81090ef609c453c81370c1a062c75487d902be04940c0815d032a29441928172832b09c453c81371d52057c0ae88e7073a29343ba8a7d10d2169453a41738ca2246403f807d056a0e6443783571c5e29f2086c77b148a09c453c81370c1a017c02e803f007600f41848a0102e604340ca821902b9065618a807f00fa239c328839d123229346128bbb06ae0cbc52882b5073105ce01e803f00ba017c01d8137061228041388a790fd23cdc7548bf50792057c06e815d149a0bc4473410d807a00fc02e805f007604dc1848a010ef629141388a790c1a04340af815d11ce256c1ce8a4d06222fd405c84570e12378c0b980c5100e297437d8a7d09d2175c2b841739bc603140a6415d827a01fc03d82bb0329043609b827114f23aa4084c803100e29d44348a7c820b2914306818b00be017401f803b007a28a40828a0102b2057466c8121023a080c084866d14e104261388a79026e183403f80810e4a1a8443e8a75100619f4997875f0f221ecc0b98997132a411c0868a5102122932184c60d061104160c58a290c1a041453883098e6619b2082c18b145204141388a79026e183443e8a7510060dcc33e878d0611041631f827114f210a4538887d14ea18340c58447008a2eb4386831d09de04144fd431d863a2922223c60d0e121c343c78e7e84e309c4538844709772944246c88f14c1111e1388a71088e119e2388a74888f04dc4018431871a2922138c1370316067210cc15f04923aa20cec60d0ef61cd438487070f8a1f0c1388219091a09446338e3a826f10c409b82b3049218342338a45149209843f88447033a0d0476d8c1b243e283c07684f888cf0aec09b4431826e29e453082c714ea1ae44418a70861321ac04c419d8582294209bc137061229d435f8a550aa6298209bc30914ea1afc52a86b914e200f401f805d00be00ec09b8a010d0e062c0ce8a45116a239c4768c7704f640a41f08a5907a229e476d8a51146211ac526419d861229d435f8a550d7229c401e803f00ba017c01d813714021a1c03f807b0862057c0ce88ed04f640a41f08a5910860f4453c4431861229d460f8a488107211c42188490e2229642c880828613092409b86870316) (ReplayFast.packedGroup 6 0x34fc07e8313018e04b418682b50fe10c3627780dd00e634fc07e823f008a0c32236ca4f0a490c36247808924a10306065830d20a211b421080c100b5039600b807109de44b40f18fb30a4a4274234915d01d645941aa406780ce039406344dd84be00ea194c7230e420ca2268cb412442172c0228b3289932efc11844bb86ca022a253c01b10762d542f98466891b3c2436683c288f326d458e44718b7637ac6338751108d119e5a5801b169d112e1978328889335b48a54143953621b4547403b8076050a223c03b0df9018601d8060846300ec1184431807611e2214c03b231504e601d8138881f00ec20741e78076079a205c03b1efd100e01d8ba687ff00ec8e743d180763b2a1dec03b1e15008601d8020877300ec83143b780763f3a1cec03b1dd10e6601d88a2868b00ec5c140638076018a197c03b1129011e01d8046865300ec68b432580763b5218ec03b199d0c461948af285cf0b9c5684309953e4c2c82442b5900a0ad4568880105e70264173c01b08910ad6402880126c60262154c4110a662422112c2251e4e2a42149d0a1169e2c94243841f0c510a3e3e492f104a109ee37c8b0684e303ec61441238246047460f8249958a2af44478887159a006c568421995862b1c5628a83067e2afa091c123091e202410c412384ca048c74a9255091e45cc0228976846b35c455e422996763e2c5ab421d866e41545074219958a3ae456742038406221c5478b39167a3e5c59d420395ee2bd45438f9715f1070636a844a833b011485d4083810618b20b9c89302ad05761a08b79022623020a8c1511535056640788f51a8a2a5c0ca8b4a82a321fc5474137904e422a089c3af03fe2de2086cbdf109609346f5410582a20b5412786c9038204340828038821b0b543648151049e070419e8747147e1922084c6bb1962087472340b7859a1fbc3f387eb011e4442041ce4910722cd203ec7350036306c55a810900fa02dc041884680fb01f43bd8735046a006c54c8b110212306c55a8edb16461e9c629807b09ce42d2084c7351836006c5a688450396285c63386c9122902de00d87351622211c00d8edb16460f845ab85f30e6a306c55a87a706622b9c629825b00f6139c41c810d016e0424951824f11b62a644b98d88821b319c24b8ec2821300ec00d833115ce1e9c6338c5300f620e476d8b2309ce1cd460d8ab504b611f418a8b570d1a0f842f98a11016e1f245b692a30ebe3b3446d87e3130225cc487828f0cae1964314840b022604fc8e788971f4e0bca041cc670e6a006c26d8109169a01f45ab808315321b54856407d8ef601f2084c6071d1d020e00d8c6709b602dc0418b6c816f0d0c63383310e6a1df49498beb2325020e0418edb06620c5400d8ae710661fec12d8f491645020e00d8cc30be617d45ab8b5f00fb1aec39a911d033901ee598801b1665017e306878d100619ec4e184a680bb09a482f403f95e649d459f403da102218c42f92c306f21e244e8403b80f629d40868a79003629c401d80b714f900ee03e8a4100f629d40868a79003629c42468a5105b6042402f805d007e00ec01e8a531ae6399450086870dae14bc52a8137148a0d042658083125a492a09bc07d148201ec53a810d14f2006c538848d14a20b6c6b986d700ba00f402f803b007e294c50087a5149a3994297868704da297441c805d007a017c01d803f0212308c2f9924b0ffe13a413d83ee821b01ec53a807d14820edc1e88a5114e20b6c3698a6110da35cc53e410980f629d4530807d148204242948a50821301ec53a848d110e08a2008c7eb00210416367815105261fb461792fa81170cc43f4808907fe211a03dca4914c20c740828a4501162984444887f10e629c453c90a7041e01ea082ca6100fa2904165887f111a222453c8a51020a29c2045c08b02120afc522410982122922001c341187a000a084cc8d07790416127921f068230dc1d78369235d022e1628a50810309a48ab407f84c20d0492c407d811629d41ce808b14ea01f40828a5080fb022c53a82c7021229e40868a7114fa083c52c90a714c2164c0458a750a8e017401e805f007600fc03f8c230d3201f404088f5136225bc2f785c918fa2922084c08b021101e6404826100f104360458466816f21dc530408b94c2022c53c801b14e202dc43b90a6816f02dc52a805d007a017c01d803f00fe308c0458a7900363b5c53840b780ba00f402f803b007e01fc611808b14f2006c53886950316298405b8a7d214e223c528800f148a0aec03d87bb1db60c24944407b80f601f452c84e70b26152428d40b794c2022c53c801b10ee29c2045c403076e294402e803d00be00ec01f807f184602dc0868a550d36492c02e803d00be00ec01f83b714a2022c522892d12660bc44748a4d14920b447c9835f055228040af815c821b1b4413840b78a5e1ec4524408b94920edc528805d007a017c01d803f00fe308c6158f930f621a1c3688a010a5e29542f980431fa21ffc20889dd125501fe03f8a75043202dc528848d14e101fe05b8a5100fe222c538407f821a291405b8a5100fe0c94045407f816e294403f808b910229e203fc10d031601fc090808b0d621fb478d863f0e4d022e0868a4500fe00f402f803f00ba00ec04592890316056205bc10d148a01fc01e805f007e017401d808b2512))) (q (q (ReplayFast.packedGroup 6 0x184639818f04061e746a6884107b2168c0104443910e20ec69985c92586275459e81cd1a5617ec3ff8045165213a4017903f110a110c5558fdb05e21f8c4838ac522322a3c6449183160e0f9c03044438bd609220e6c83b1a661604961406982a201a461582de80d305440e6883b24323ab42e486b900d21b1401282df019e35fc02c8ec6876b218c42f8789004d07360a885c9039a2f0a1cdc2b5205907361b582de82a320ec2e484d1208a4954928827110fe011459484e910fe1fe441d85af10120dac84091a7267a0e6c90d86ff167a32345558fdb021e420c15f831f09be26ac47e827f04fa054461d8131049e0b3c59c81cd09050e6e8d3933d0cf21bfa1cac2cf118509c64078d7c83a716f460e40d58b7637ac2d9915d01aa074a0dbcca524a9042635d8783021246a2044cb2900f62cc4044848a815b23442f5855709fa1b72044c55d015a2cd41ca80891d8606dc8778c6717d60e6c27841b78aba02240568b351d863b6c03d8847141e1d0c07483b5158502261ca8a8d08862cac2ae807b015a2cd40ff8aa9027a02240178b31165e402c4be890704e20aec6908315108e212477a81b684e302b459a807b08862c5c1388315108e37c4507427188862cac03d8b31072a15740568b3503fe2aa45468b2f201625f44838089005e096c09e8f5283ff306c0ff8575033902b603d80ac81e30ad4083908104e2064a03dcb2900362cd4078855d0f4e0e2c855850915520e5454682bb08862cac09e801b166a157403d8d6712fa241c608802f0ae21dd42c745098aba14240cb839508be2b0a284c01b0a122cd22c7c48d158501ee2ae8b29072a110c40786871d4e01ec59a858f1552065c078458f88860e547538b310aba2a3459586a7160a1a3c59687831a6e0acc8c18dff101e01ec6e68b17166a2ca409e850918ae1dd442e8dce8abb1574594458da43e2b0a2c5c8770131160e2a290888aeb006c16b834102ba3bac0748a0e8abb02642ae886d16691576407887700f5154615a8d1e89db177461884ec872b2ca42a886c1072a2c5c2c18b310aea2bc443b80ad01322cd476d855c8aeb160c4478b308aa30ad440f82d3158514262ba8af0872b203c2c58af1072a154459a4395872a1b4c284458b8b160ad416d84fb25f1162e2268ac2872b0e542c1d11915850e5641d82b5072a36c222ad2b10c8211542c18cbf0eb1160e320845508a21cf47e643cd8d96155c1e64575910e2ca22b8c2b5005e0df64d9837d10bd159e5d78328891b0dd45cf84c5140e492407d8cf488872ca42218af1091a006c2b3448d88862bc42468b308acf221c59a438593aa0e12181c3030cc1159643088130e0d110e15a8df90ace159422184f1890a2b0a221c5650ace2ca41c58ac3088615545988883166910d63598c2b032e0bbc30282b51bf2435c2788435030222ac1b9850d247d119615a846486070c0c62d45678716159c2218b308acf026443b8b288acb2b0c16883828abb2b0c2aac01b0a7f0dac29f44f1856a181435983208113384c044849f09e20d7c561455180f612364478b28870b33bc15a885f070a2f0a240cea5091903765e780dc88c301d403885de876b0dac27b82cf0859089e4248847076a4a7427b849f044e2d342ea875101d20eac5678809059e29aa113c6191be21d5c1139355159d0ed642488471bde1d0c074929d07520eac5678cef059e094a1a6d28b069a216a1a4ceeb091e3a543be8735108e23140778f75066e12447b38ed11c4d0126024822882cf03b41a4829480c7059c031410d8c0a38fc086436d900e01d43cc8c96838f256c4a8410d8e8a302c3588c67021905b6208816c8363071c0e28230825b0b6c52940f5876a1204230812c80ff006c166807f01ea06c41b64047808e24921c2c3850f260c322a4c26b05590f361fc845108aa12d41e690651d01150e5db8ddf096e46a2029c26317f642dc029453f856a31c21c2d225070914ae58785532471148e15a86830036138c670821e8a3b0d64118451b98ce212228cc5bb190a37aa280c059203d07fe07a88ef03fe37aa27ec6651a6a034227ccf9315a113ce03a87f111564cba276c247104600e212ac605131225c412a44e3856a177c0058eb1178511d629385231bd6052406841bb983a212c6f5824d0375004640580d102fa00421f3c3e7160d11a65838a8f0d5a2cfa1f3c69b167507ee02a874903f62ffa1d1cb13168615442b18267262a47543c184071c110d8e36482cb10a50cb6746925a861b0dec4d2423f8fd645b406842058c0e3a1432341f98d8e3e320eac1c70392111a096c48107cd03e64058d6481cb0e9427e40c196b217940ea4015808a01c406580c1002e00540fc80e504c6318c07e8cc70b6634ca072c1f90182005c06584ef025a16cc00c8fb3198e03e42348e290aea03948ae874d109907e606084ef252a11d43098fb3225a075c9888205213904b60228d33002b030400b80cb008a0d8c44f812d047e331c50585b30b620cb430b81f903e600541d392510aae206c5ef9218847f04b41b1889f0182005c06584ef047e03e429280e500aa449a11fc0f706c6032c89685b10c2e07cc7fc412d86c6030406584ef08ea3ecc4c8912d03ae185a060c0cb008a03740608cc7141616cc1d19050818304b406e84ef01fa08fc0608fb2825b0374065807309de) (ReplayFast.packedGroup 6 0x2b22047c45d03a901065f388db0dde1bc412f845d08b20714201402183b2008411b8165011e357455b80410da202ac592820b169e2dbc15a809d1f961ff429b924301822a6c5f782bb15a20b440a3825b19162ba20a3c28111fa23fc46d852d224a121a060c237056a49d2047c021008208dc3688b6f056a023c55b88f325c9023e0b28b2512fe00940108b431fea37342ae84e704162d3c5ac85f325a202ac5b78275011e2a6c5f7868f1a3a0f6c5a18b25142a0fa404e8cff12862424606841503cd023e0b280251b9a2d0c59280210aba139c1058b4f16b217cc96880ab056a34cc67f8ad104b63804574408187c6166c453404182ca2c9401081470aba139c568820b083e2c4c0558b4f16de285401c854d00822adc275809d0a0e250c4a48c0d17c2023c9688b5903363eec2f9868d09a609740988ae90102057c64786590eee103a040c2d3056a06f404086d31b61023e82f826b048d010656882610082030482f820b0c1a059404740c195a20b345898165164a153401081470aba139c105841f169e2dbc5ac85f30d1a15f44a8913e808305945928021028e15742738ad104162c4c5a782b501822ba413481d705262d64275854d059a1ca40208a1f0666055e09181568527075c0b28b250042051c2ae84e7041613ac0608ae915a200845b782b50e5222b47d241d795a20304574826905a6463c10584870042051c2ae8b1302ca2c945a78b6f16b24b24346829c8183082c243814702ca2c945898b4f00422dbc15a80c11536408c0eb8e5916b24b243468baa83af2c4c0b28b250a6600845b787fd028e082c2438b610aba139c20f8ab72106250c1cb40c195a22c4c1058b4f03161a9c060813117de09841668297012e082c2438b6102ca2c9401081470aba139c5688b13169e2dbc299816d19e62d6445692628183082c5a78b130d4e062c010814716c20594592855d09ce2b4420f829312e625ec6068c5d03ae09643ea825b156e0b34060853309ae372c28341d784162d3c58986a702ca00840558b6f1f961ff40eb41478416059456882e9028e4c62174c8170049051e0b2802515a2082c40b8165004a2b444568b67059a09841058b25083e2c4c5a78fcb0a6634d451b80970a0e25245f08a7716c218340a341d7969e2d8424390050525066e010816501562c941058b4f16b200942f9855d09ce405a0b2cad1168600845b7823705d2066c29e816483370ad421f92050cea09a41f5801509de364427a912d050a3ef4066cde303ae0334385842308e6002a0b2c2e916b20084968823704162d3c5b78a15056a34cc88c8c2b138a0b4454d868716261794183924300660ef449586211fe6066c4aa870102ca323c0b18446833700845b78a1515360ba45ac83bd11ca4b441058b4f056a0bf475f832506ae066c224820325910ba60108b6f15a208dc35c8c2b25c9099e1978e0c846f008490c4231856a155c83e420b83b2008427c921883b3008469941c98442375a010c1c9153642e401041c98392008402282b503162b442f58ab704162d6440e881f1856155c1598aff1b62373496387ff1286253448381cd005e138412d81d90e660c8a0e6c48d0399082e0e48ad10bd6062c010804510aa37349638c4f12d230ac022802104ce21545f28dcd168636c41fe8b770211072656880210d7e1b4436b81c903d7121429f41c980421b446d841018fd609840228d13052e03ac51a92eb06a2440c3c981f7079e1c32010c021126e040479f8a9b02022d0c5898539008a02242748267004205ec5ac93150d3625543808ad1140e150c3af877d1a5905ee3c1858108c2150a080cb43162614e4022808909d2099c01086870da61b1435c8a9b169e2d642f985e50ffe1db44c2815f0ebe2b445db9265091a2bfc0178083227a307c55b40219b62122c5a780210be62d9c589869f008a022413384e921ea14242a84021808a2d6401083d301061e340c992a6804304045ac8b13091636c415a802116c21e342b840218a522d9c5a7873f0dc602fc010817b17f100865a7852915360084610817b85d22632010c7131686011404485950b321a7c50a845d004231cc4ca817b0f65008638985f50042189a0bdc237022b082c118410196b22d9c589848b169e13c421f8b61017e498c243810117c2263c5fc8db10a522d3c34f804501122854735862707be0f640f5811517de03c401783ff02f60ba44af410196b213c405f8b61087e2d0c589855309161cfc5b3804512c225b4953852903921e5c3cc92d704ce17bc0808ad105a2369c80e83a883932d642948b4f008a022450a819305d200bc4c68bf9184207240e2845908ba0ffc0bdc26702f515c6430850986d62b42278c2b50f1a4a9c0c9883715a1066e54d8ab717de0aec0cd448b96862c4c2458a9b16ce011404484f11dae2d62278c48b15362c4c5b386ad0e7e13c455b86b30c0a2d0c15a83210a72057c1b983d500660aec7a3893311d235dc5688c2b15fd13c61438b670d66065c952448b8eba2b42241c07106f2318a132c265226d110e3a38efc86fb397459f4319813e100a101c02509de40da0e6c2b506f9054659e80698ba6172c04c8045011100f641d85c902a20ad40348311258634cc443888513aa011401e8b29207e2cf40178319039a34ac3ff85fb08861a1c36886d30d8a2c1c5478ed305c2)) (q (ReplayFast.packedGroup 6 0x332c58841d3a2e601145998e470b9604fe55a8b5704b648ac274813f09d220e446e898d0c761f8c4878a110bce08b40ea82f50ad21bca09fcb4d156a20e41f7895704b623743f18a1107320c740ec838f027e07c20e6d17308fe2b9c0228b33062a2bf45a085910b7a37ac0f481f7039a391c2e58b5703a62d7c2fd922b09d2076655a825b107228441f788dd12ae0e645df851d0ad5075e4d1923c83a71df47689084839b37ac0fe81d3159e066e404830d13462ef202cc48f00b237040cd41c586f20ddc00587890e6a07345de84bd038a1c2a0e6c7350fca1c240e2c2f9108d066e2478eb7033502c6247804524aa0d24058419b80b23a54247886110c61df461480fb159e09a40abd1491c510166567848f1d2a0a24404804524aa055c5a68745204e211c07785c100b237a424b82610bc2066c0e28789061a0aac15882cb030507163a288611e321b24147419b8f061ac478c4157891e20240228b331646139c6e88e9524aa2d0430c8157106e357c3c18e4703a23efc1868a99096e0424588833f03361c4455a88c1051d055e5ba84d115ce07342478045166620e459184e71ba2495457e8b4116ae48ac0ab8a210be62a64347913d156a0d245af81c5128e24c467388dd0a0616d48f083b309b907466af87831c8e2434260830c82af2b9c0e6848f008a2ccc41c8b751ba22c8c27484d11d2a0a2492a8afd16822d5c9158a210be62c4436a815712be15ac22b81c516be1cd43be870b232607cc3e241c59072257c2b5896b03a205ac22d81c482af123c0228b331072374459184e910123a5492a894711ba141412d8097156a31848ba815725223dd40d08bd483a317cc41c8a1112be26341cc816b204a15ac18e825f08b611741ff803b0e3e1dbc37841cd891e011474a925515fa0c5418b815715690716447839106b2099c2f7415784c245d44628847141e1d140b392130596055a058c33704c6283c10e921301c6047c05841b98f06087c0e88d5e83270e2c00d8b7082d711642cd856a828f313c3ee924d0a0614141a783dd0632180c2ff8b52821f014c577883b019a4b0c8c18d32819b20ec6998aed25862bdc5798045011244a44a8810f005e073455e401584d2005427782b5092a0a141f58e6109ea033489640dd83be33444ef821680f70f843538e6a80a701ec0ec90d901ba05ac02986d1032e079a078c2b507961aac4e8405382d613ec0e281d903d605ac06e8393008a014c91882e10431014e0b580dd07260764022807b09f60ad44ea877d10c203f44e884bd028e1ce46f1873700a63f645bd80f1137d014e3f686150c2606e405090a900a649120a3c9d5096e12f415a877d10c20e4c383870b134618540f98f3301e20a3a06ec1d9153e13ec76781d903d6482c01e816b008a022441584e700f6169c15a809d2382250c60688ff123a2b242b5856d110e115c05c8abd03ae105c6328001005e064c1b290810ebe118461489090b6a2a0c209832501ba2b1c347914a81bb482c02284fb056a3684022808909ce242499a8407028e318c06383ed01b9075e0b5807b03b2221c55e812d158e05ac022808900f647040ec85a71056221c55e82db09ce07ac564920b056a17cc0eb8cff159a373c12783b503260d9470c8c2883d7076403d89bf03d613ec76781d902d60114044820b159a34dc3ba82b3005e319454f420b910601ea0f5c16b09f6079c0cb8c510d7e15620f3c1d9137e01ea0ecc1d902d601ec27d81e71d9e011441d88871b621e0c35c88ad1bce34dc2ac844d056604242c483c483cf0b443d885590d7e35ca0ecc1e7059a0764159816b09f615640f2852f008a01ec41d92c3039a221c1e241e782d613ec0ec855903ca0ad440f86d12585063e0c7890b039a00bc022808910560ad4420871105c2221c4ea877d0aca499428b87eb1546446481b41e585a235cc22686d103d507660ec87b1258507663d8816b039a05ac468804500f613ec41d91191bce16b436888870971066e353858282d701ec0adc86d0131051e022816a80f72b140cd807b0d96056c0a3419b82b620ec4b2819b158a32346d8419b89f601ec0cd86bf004a022459c8b3b1a1e2aac273815b167e40fc3ff8cfd03af17cc39289431292251c46d8be1137a312413b88408337056c59f8b390e4a40fc27d819b1a1e2b140eb8aab19fa251c4de888510822bcc18f8d6f005d075e2f58ac4833704ac0adc19b168a13ec0ad8025011201ec36882b5103e3bdc5798ac5059a07345558fdb0bb1056e03d86d102b6066c5a2891103ae10ec1cf810883af0ad43c18d37118e21841508ac483374b840adc07b0da23bda095c83b03c901ee0cd807b155613ec15a822a80f713ec0cd8b0704ea04ac0eb807b004a0d840178fdb063e2b147c984931672056c54787dd205d075e0cd812b09ce10ac0ad41c58ab21932095c09d09f63c040cd82b5245a01140448d0f218625344a38907137a04ac787802e82572cfc81f883b063e096c4208fdd0e4a2a3c0958b3882b700e458382b502b618d20cdc4fb10762bcc0cd8aab24522cfc7808d33056e01140448c65005e09240dec08d06ea391c246419b8336483c59f86c509f60ad42ac8f5a83372c1c27d8b390336009459d8d0f007a28820cdc4fb241e15cc59f416585a62b120a3cc2b2585030636e88370b0902ae5658abf1956) (ReplayFast.packedGroup 6 0x2cca0a5c1831a4904de2bf88e28207093c16a83a681d709a47ff40a7911a2ca2037c80910c648f4186406b86ea20241348c2901f6055a033c6b50c0a1d9c1fc8ca702ba3a042ab806b026e029c39d80eb00ce4944403878d0af230fc03740678d6a18143b380a70e760574740855700ce4942075c6b50c0a1d9c053873302ba0fe41fa86f70295019e35a86050ece029c399815d1d02155c222806b026e201c5ee878d029a05fc8b1814b00ce3a22053c6b50c0a0574740855701d6040c05385790699029e08186b50c0a05741fc806b1b761d9c36f80eb21ca03947d78137194e10641fa91270352052c05381a51bda12fc18791350609052e03586b507f2329c20c81a9034a170a081c06b07f236ec09b86b50c0a1d9c36f80eb21ca039408182830345040e35a860502ba3a0407585570fe2201c1a640eb8d6a18140ae8e810aae1d9c3a280eb100e4942075c6b50c0a1d9c035815d1d02155c1fc8745194e03ac21d81030f064942081cd4303421f2a075c06b0d6a0fe465386050ece382470787b71c65029e07590ef01c901ae35a860502ba3a042ab83f9194e1d9c0358745014e04740d340a7814e1ad4302876700d61d140ae8e810aae079c92840a78d6a18141fc80a704c209ac78d40a7901618140ae87f080d71ad4302815d006e0fe436f8ca70ece06a403585d51bd61494051812111661ad4302815d1d02155c1a6406b8d6a18140ae803703520fe465381910206052c0358243014e0f220d4c15d07f21ad4302876717c60fd4259912080d71ad41fc8ca70296057436f86050ece439493b852525660fd403541918d6a18140ae803707f21b7c653876710a23c6c514801702420644872927708d9064635a860502ba3a042ab83f90ece11140c885c3083622620c8c78f0fe2448433b844e82bb0fe436f86b5194e18143b387e7074a05744288dbd032206a40d984750a4e1eec872878d24a106ce0d485570a161ad4302876703661d3c28d8e948367155c8fe41a9874a0fe436f86b5194e057442886050ece1d1442a81a78b0e49420c8c6b50c0a1d9c1d287e707f21b7c653815d10a236f4287819107f21edc98f41918a1e0e941fc86b50c0a1d9c0c8874f006e41ea0c8c50f074a1ad41fc8605006e11520aec3f901a2052c65341378c160a32020c835008104d63888a4a81eb201c6a140ab8c1a201c181406d93fe003e4f280ab15060574564800f00da2b1c2f9868f01ea2b4c0228ac3158a069c56881370b2e06a4297855705be3e5455f91290eda00cc0c8895112aa058c09a8c7312b624bc3718d4d0ad618845138eb48353069c568813700da03d45698ac5008a05745648ac70be6003c15a824918a2220c5669183026a2afc2b0920b05be3e542a9930b22a9069e07a8ad3056a003c0d385571042006c566804500da2b1c0ae80ab1506482c7ca81a91db631e43d28acb087e0c220d4c2b505ba01dc42183cb0a45069e00d8acd01ea2b4c56280451586057456480ab15063b5c55f40f5a6c60b9a036c0f515a601b49b18ad081eb003c0ae80ab006e03d41e68abe81eb01b45688ac5008a2b0c2cb81370c32003c27d815d159202ac54189e500661a6c2a9920b1f2a0b7c208912912a225544ad892f0ad6289c7db80f50d3600cc2088553225225544978a270e0217ec104821502c61174223419181562a0c0ae8ac9158a01145618ed7159901b6007815d159202ac01b8a8300362b34562806d157e0bcc0228ed7158501b600d82070aae0fe41a385130a3d003e0f4815d159206440558ac100a62b440d38abd07862b2c2fd801b03662b14012806d1586139c00787a5153e4c2c9058cfe834f2b040298ac515a2006c2ed4191849205745648ac71582014c568801b159a2b140128ac310ee2b4c90581910be601b427381a90f4a2a7c9868abb18ba20e41f74191958e2b040298ad100362b340ae8025158a2b0c27380ab056a1b740c8888f11e62af20aecac502ba2b3400d86b915a2014c43681f115822b4c09a878303d505761248ac5034e02ac3d389d710ee2b44569836f178603dc0ff82d702b907fe562887715a6069c4eb8ad1056a09248c8878d15960dbc5e180f70ebe1e9455d826d1f2a2b0c3d382df01562a0c4f28a9f094a4c2c08a8ac70d66181421a8855158201b43d18f6502620c5432187510859045641c86a10bea1c4c805897312fa31cc5f3891d07a2241c4ca8bf918422efc2f48f15022a1eca0d3c0ab150627941058acd0492275c568826d158a0b7c7ca8ac310ee2b4c27187a50f2e31fc25e8abb0982069c7778acb017e42bc56381ff0bea2a7c252813d2016085e4b9897d07a2241c2c88f771a41082e00d86b91f3a2b440298ac103d604d40f8c60d158a0924436846515a507ae00d8ad100a62b0435c80ab056a0a1c488860510aa3bbc6a183730a1a13cc96540ab815614a412440ab958a02ac56882b5049249d486c40ab803602ac3f98f9481570b7c12481eb00362b3416d8edb046202aa0f5c24900a30ad416d882100a2207a0f4cad31582014c17341398ad6117422c813883cf201c3c18d43239a060423091a683b3202478f8c7c83a74a7409fcb4115fa495474a848f008a2ccc02c9173036e2ad418a847f15ce0734422902722821c445a68fbf16be074c268813f1abe03f423085df06fe12dc0e88a990212)))) (q (q (q (ReplayFast.packedGroup 6 0x20e42748aab056a36c40488b3d035e120459d8b390ffe44f2048c08f15e600d45478b3f002600bc0228089107213a4555831700660b747ed82c101222ce405687bb0d962c646448f7b11fa0f540a58b3b0ffe47da0a5c6051e36343461840ad95e600d401982dd056a03c405682ef0c0a0a7c0be87870ab1023e0198d63003600840298b191a66460c019803515e60b7407880438d7205ea019c11702962bcc01a8a8f0582010c69b8a33167e11a45838033011e057c6bb88e718ee2b141c18a8f002600bc59c8a3109fa2aaa056c2b50d66181460f8320811f010c15a800f054e0ab418680a50f2e055a021c14b011e00d45478af313fa2cec0568a2d160e0f9c01985410822003c0788bd3167e010c3ff82c11aee239460688ff0cba197c25785ff0bfa1da422340ad96761ffc0a58013005e01140448839011e2bcc01a8a8f056a2ce434785f3227a2aac0568021007a003c60f815f104214bc2ab8209160d02b601a801b015a003a0a5c013005e01140448839011e00d45478af3056a207c41085590d961afc59c8b3b001e1ffc89e81c51555023e08b805d808a13a40444035856a00d43698165103d00d60a88b3b0ffe2bcc009802f056a2cfc56282d3022e0114044883909d22214010875d089a207c4108b39160e1564343852f0be6104401a8fdb03c2052c69e403596761a1c0228089002600bc41c884f167e1ffc4fe8843230200d459e852300ba1c44251898113162fe40478e7482a3131c562414b8b92249a078c013005e0114044883901d62cec5478b071fb62aac27487ff07ce10442a0913d167203c459f814b0b920e1468381508297150420887ff008a02242748013005e14b46558951167a0bc408fc481004103c6022808909d2004c017801b004200f41788dae81d703ac447819316a903ae44780eb008a022489489550e0224bc20885390ffe13a4009802f1072221c010801b13822a5c559913d0066119c21784811e2202fc6cc40eb961e006c4438020819b01140448af3150e2bdc5768aa3019a44a40108955003624bc5cc8afa81c3004c29040dd859a003a06ac01313aa1df407840138026003a064c31115f22bdc57d8aed09d232aa00ec11f03e900665438a6f15f100564478aa280270ad4134801d0026011427780191cc20fac23185b3002a00b691680208033006400982d10191006600e801304d20ad427787f1005a006430284988033004c00c8021008a007469980cf245900b600982b505a6207c369832a802709a415a820b06ea3dcc1058375003a09a406e801301aa2e7c0468deb08d613140c88339039e00b410340d5803a004c06880dd04160dd46b782b50a02035432a814a81ab0dd41348a67056208840c18ef303c5004e06e820b037a0dd46b7801d04d20ad406a850101c20774075814b190e199c0718012829703bc1aa40eba272082a070ccd10c2a077c60240dd84160dd46b780eb02f2052c668842101c219545ed80dc8297007410582b504d205e40688bdd029505e60bc820b003a0ad4134878701a203ac1ba8d6f0caa0a6c29283c7011a21840638c2882f3082c0de837504d20ad40ee82b102f2384467a80e10cce004a0eecdad041503ae1ba801d173e023410e846b18522334714405d967a2cec2fd9320803b007401080531ade368a00ec01d00ba081c105405d803a09a402e820b06ea38bc0468191185101761b0826e803b00740ee8b9f0415007615a801d06e203aa00ec01d056a0d8410c805d030607744a542199a1a3ef202ec05d00be082a03bcaab16322a3c85a8b0680bb0174134822f0c1a0d8415a81dd0432352403b42199c56283a03bd15d178a2fac383405d80ba184c30a87eb003a01dc1b082b5045e48ec1178269012a038c5c98def0b820bec1808beb05621c2c075818280bb00741b08269056a1fc4686822f00ba07761ba820a833f067c590405d84d20ac485e818317260774145401d8432007402e820b043b08bc10342198042014c6fe8da2841735bc08b420780360ad43ca4205805e2b9a0ffc09916d9079e22e84590805071613082ad115e44420bfc6090f6901ae1ba880910c601ac430414d90c22fac5ec40a78efa1cd442381c510c2457419d87e517d6389a044c08916662ca40bf814d165a2ca40448b3310e6029c59b41a5849e1af471c415da1ae201c63f8f6c829b02245998b2903ce2cd40ae814d034a07ae19883650976218c4308c291e9a1ee470941b386620d9425d908110c219c4614415d81122ccc594888903662cdc0ae838b215506ce594808910e62cca0aec1b301122ccc0f38b3502ba2ca20d9c6e303d62cac0448b3303662aa456d825b0c962ca43fc8b170a8e37fc20289ab057e30ea0f5c1b315522b6c12d81e7166a02245998b290ff207ac58b88891662470c3a28591108e37fc6338beb0936081459782731f1d07c639d81cb18ce2fac1fb820483d7079c59a81e988e2470a0f3c08905c9052e677814a836702245998b2905ca222459a8b31068223bc8b9849d0b8203b42c641a9868238ea0d3c7f918761a2c1598b80834b21cc59b415d841e057206ac5bd01a9068e0708012832303ec24140a7814e2b0a0bfc88d15e1029e0448b331652029c578836b1c8e05764448b30814f02240538b32829b05345984157900e183c8d6841d0d09053659480891112) (ReplayFast.packedGroup 6 0x2a3c59e84e920921ff4021c03303fd00e635c804280670ad4000838d06d62e7c3359108805b000400a86b300850056000802d002a3e4c0074015802a00041368021056a00cc40e803d007100ce0008015002605042e48033007300342138001002a0ad40169275048209b402280210132004c017852f139649b4436814313fa2ce415d8a3d08220ef447e402d802a0114000802584da00b200ac025002a2a9c009802f04b62c74044800d084e00446ff8f011d6633a43ff8951133625741788b1f023e11e200ac001101e01240ff80151db600e200ac80f009207fc0108015007f014c0074015807e220c044801525b5014e0008c2b2232117a024c00f011200fc2e7884f001a109c00082b50092006c76d838d0d0e21dc274852a809300fc4368020802b0034009802f22520054559403f81120124006801315562cec7ed8b3d09d21ffc20880511a0e1ffc00680010716004c01782b5167e00fc00d8a8f00420bc4030405196760034213800107160ad41f38693007e2a3a024c025011200340008013005e2c645558b3b1db613a4010803d05e215044a88ce8804b0224006842700020044009802f09f6014c27380210036009459f8aab16763f6c3498f010ffe10440b78b3d09023b0c59c85911c79009601284fb00a20002012c0250002014c010801b001a109c36e80439856003a012c0530042009400084fb025a0f0c01cc555001d0096044800100a6008427d82b5013200e40128df9078621dc0298021003613ec04484e7002600bc5aa819f055e2acc5ae92f3128500e604c800d0a8a014c010801b09ce0044009802f10ee2d54559809d055e134a012c05310ee119a006c001001a00945cb800e804b0094007800105a235cc35f81e4804b003400082b5001e009436b838c804b000415a838d0086009400086d100721ec421e805f0092023c86a80171a1a04a4106408f8736000202fc00105a21fb43f780a51d76319c70b8a0f109203a4089404980020b4415a82ac8087000416891788073008402982fe801b00345838557000200ce01982d1001d00ce15a8820801b003c00680010aae1ec2006c001001e0b4403482b5006620ec00d8edb1de20e3406d8b0f00fe00342aa858a801b004c0178aa5000209b404484e900362c3c4f8852907062a24584800d0576402c2fa813d042d00ce01c80210002003c0198c2b08be056a01cc001056a49d4019c02111062c3a00ccedb09950006000800e802b0bc44a84011802600bc40788391066022402281fe8003004c01780110002009404488391bfe005412d8043006636c481d80490b2600643ff8cfe80330004008801905a611340614019808636c402485f30bf6009404780e1011200cc009813b1ec2024c6ea400180020044021808f0066004c15a8559036a045c17781af015a171a000c0010112011408b40018022010c01980010b2640ea000c011008640ec00881010042158c6ff8013005e20e435f801504b6010c0478033089a16b409d800100d2045c447805f1e5a3d943d18a8701c202fc57c8943063604cc38883d1123a18042b6816b07fd00460088015811e0062008c0390022005441180430066004c017825b1b6209ec079875d011214f441c80ab111e375425083110be60136208804c8157004c017883900860df491b84a70ffe01362748d3c8073004400a804301b90056411803905a6010c04782b50d82095427640118022010c0478013005e00dc2d6801519ba2bdc5518a8715f6128412d810f0042045c0228089019a13a41e68af50be6412409e87e31e56241c4a94015811e005400cc04310b100560198043022e00544478a96802b023c01b80110086004c0178045011203c441c84e9079a00545aa8b4b048a44f200ac88f0065004608b885500221acc3258013056a20dc01980450112010c0478013005e0ad405f80b70182164403484e9002a27b45518f2f15f62be42fa871300320f444b94011811e0ad42d68011008a02240218033002600bc055881d017e02dc61885cb019216142c884e9002a27b45518a8715f62bd408a8af8802b010c0478033002a004c017831704b6010c648803304f6223c5068b5d152e2d2c518813d120624043288399071e0132064c605099e3c6a00ac015156502de6d8804381aa02dc08b9183001e446402140b7822e03548c180b72232003a05bc08f006603ac066400d801a2c3a048c4e911ba2634048408f82960b6409180b7011e00cc15a81171c06377445f8045011248c405f8db104f61a1c0648049111e0df427490f482a30114044414b801e023c0918151029600840198117008a02242cb82cd17a60a9460f811d1a260c540c78951110e34ac8948aec82a336c40a5c00f029609841668123011e006c15a85eb0dba18bc28987f0829731ec091c08f056a048c27d800f059a11340e24123801e41cc091801b207502de05b800e81ab006c09140b7816e0b3406a80c3856a4be205bc08f01aa009409180c3089a0ad40128fd9016e22a2061c0130d96030a091c0210203014c6d140d59086023c00981171b620e4c06a82cd206e0a94091810081bb00cc1c48af6815b09ec447844081231bc40d886ee811f00d4047855911a2003a047c6bf0bd6003a01ac00f1a6a4694068894509f900ce01980dd022e2bcc01a8a8f011e004c01780450112)) (q (ReplayFast.packedGroup 6 0x218207ec07502a2164c6af8e470f06118407e800b0f0a12dc02987c3032e1af403b41dd8e2245cc60d805883b707240164123906a256c091845d0ad5008e170871100462d3c59c8c1b1e41076620983db0959075e57c81c1911a2cf2091c95b12ba409412f83fe8047323401180b18d16036a011cc8d24620544274827101561c4400d80db22e602344228847000e018c2e4859101623dd4139813f092e075c4468af915de1c7c5108aed00460b1c09186d503821f0c2038b7283af2cf45798b190e3e0b14011c54f187614d44d4809b0466008a0e7c6a9152e1abc58741c98e2200940e481cf06d60c341bd8375019e07560e881d7118209420e9c06100be1c4c01e41cf8392391c38880251836033a0e4c1c91c8e02620e4c36b003506c6030871500bd06060e481810e121c3c00b8741097a06c20e6c7f91faa0542012c045004a2a8c4468aaa808301044d44025953e2aac02287f913c20544427836b10120734559802f156221fc55b820f03d631f472388611d9e3e7c55085c9004a2abc3af82b3059e17ec540869909be23d44c2825f135e0ee438091e0839b01144448aaa824f06cc0f8402588c20dac40481cd0bbe03dc15382ab075a049c1278024839b20241b5878910c1071612d9296803f20d400f41bd8ac617120dbc5630b8102f62b180bc836b158c68641b18ac611da044c5b1011106be2dc8088818b031404440cb819602220d1c5b70111067e27780888273274c00c401f803e04e20cbc6a72111064e055933e83230dac0ec416d89d205b20c7c7ff05510626052918e82f71b246934179803e0c62011c023081505be423809882d7144411d4165868212720b0d0ef09ed056e36188d882af164c678414d8ffe16d2046cc7d011903d63c180f4829705840ff41438d2e01d20a0d253007904fe9ab82048277486c10241338dfe00fa096d1c500e904ae74c81fe8253287403841239df201da08fcf0700ed04567ce81148233030c0e880ce822f0afc6da408d811a01ba08ac6bd11ae1fb48c7400180023e42089c00103a501660008058821f000409f410180020732058c001016103ce00081b681e3000443340eb80021342070c001044d037600090328077000401d40db800208a206ac0011f7d033e0008e94819b000423740c980023d42061c001091d030600092aa817f000492840b780020d32057c00123f102b6000853a8157000491540a78002493a04cc00123f9024e0008e92811f00043fb40838002397a03fc0011dc901e600082e280ef000454c407580022d02038c001142101a60008afc80c700042ad406180022d7a02fc00116c901760008b6a80a7000458840518002157a024c001164501160008ab480870004370403f80022d5a01ec001169900e600086da80670004928802f800200cc017838b24a900d60008d7c805f0004019877d005e4a8457e40338efa029c39a9141108e00d41a1803318cd00d68a080350e6a029c3be804501de0d2c0fe81f703ae42143098cb9225d00d639a80a70efa23144238eeb1eea00ce0a684911ecd00be00081db24a900b60008ace80430004022808909d213440078b6b1d5615aa00cc01900020dd472391fc8033202413483750562011400c802d101209a41ba82b10042060a016c07100ea4922012ce47030500660928019062603ec046402180022024700925480330c2c0d18312801f003c1e980451051003e000800f0df600643be91fc8037000492a4019801e022441580830df62b44009c8091b4900460578094801f000417b400d800228445738b5f0176079a000c013005a00d400080210032003a000c00100364b6a000c01b001a109c008818b0c96009436e802f00421a6c0008013101e150401e803303fe0ae404484e919d2003c4aa807906d61214380815f0aa208f2019c01b001a109c008818b0c96009436e8401005f00b4009800106820d1c4244025856a0004479801280230044000805d003613a4012808880230ad4000801305ae004404c802f06ae31140074019856a0004009807f11e5004600d82b5002600640108033002217cc01c928511062a5a01cc01b1d21004600684110a8200040098019004200f467489550e0200443ff8951032e1a1c022808912b600cc2cb856b023243d410482150956018a019c00100260064010803d032e1a1c0068a8f025a2ce42f990f50aa20dac00740198026000400d8019005900be00685410c9600bc028884f00360004016800d24320624136816d011100be42787ff003600b4006801100d23b7c49892190312272496c401b805e006c010800100260b5c7f782b51bba25e4016800f0406033a017c08909d2000400982d71fde00fc04c801b0042122401f809900020ad40098c790a5e23cc343801b004200f416b8fef001a37744bc800f054a15240af876d24dd00b60008013001a0ad4213822a802b01dc59c4013801e00040068427172e005400080390002004c136812b0041004e00a8001007200b400a80010a5200340448011002600bc00782d10f6214bc02980bf008628345598a9716960df45ae84e904b617d40198099055e34646cd908311ba1024206835d11fa26340ea83450dea0eda021c01500860122029c0011db610e490c404380020b4440788770085012600082d1002a14a401680110026203c5558fdb1672) (ReplayFast.packedGroup 6 0x54402d80490b26139c08780610012003401d803f0bf620d401e8011004e04140108044804f00f40a8803f0bf620d4363807502a201242c984e71d9e00dc07580ab00a2018c6648d3c804302ac67f401180c200040ff815100b6043c004800d007600fc2fd8835007a1c4402980210dca004403b869b03c10046364824f020a44741c387cd1c6e2f7c3c5802700163c5c02b85bf01f61fac3f6860900210086029803f02a201d401081c72251016e0878009007a00040ff81e90e22044c04186c9049e041488e845300b6019403c8e370f16053c3f587ed0b7e002c07b80fb018e11ec04a80a306a5020e00081ff0226002401e8061007600fc2fd8151106a0034388802d01124794055804d81d6014c041804c811320243f6860b219d016e8f286c9049e0efc320405181563b3c2d5403b801200f4302800103fe201c388805b00a21ac47a280f50f0619047048089096a00ea044c1fb0f8e0684428405180b6002401e8605000207fc38881b100ba00b404480930c8e01440908155040205ba028c6050e22191c044880702a21fc402881b50096055402a8201036e2132028c605100e1fc438889bb0c8e07a406881491bd62134028829101b9024e02f8605100e054404d86b50c7a028405287f1014e024c09781b506da14448b0917b1099029e30288070fe201d40688cb52386223c03440a182a205fc1f88845108e03bc0db409b8c0a1c9a044c605100e1adc07c8177099a19043cb83c1061a1a2202dc00103fe09d40ed403b88663c5a000c009007a0004302805b00920184417884f001a01d438880b7021e022435884e70b9e164c32083d501823b3c6f285ab12861ba480c4001821e002401e800d00b6000401d8711109e02260e980be8077018401f85fb109e488c024882f00ea139c2c980b7021e041467f804480030004102884f0e2202cc05f400180c201d4006805b009200fc4279223000201dc01d8711014e074c087403b8bf620bc03884e70b9e164c46e87e31b3604444af835d03de07b42b5845d08b60c9408d803a80b7016c05340798c16376a032c60907e6190202dc10f109e083c05b4059835e0532006c00d021d01460689161023a051403c82ac806b081400c802c801b00b412c8009007a0184388800d00ba06c405d8059006a02f40a880be806b0b24751816b065a125c605823f00a200d402d4051847e0d8c01b82c90c121ef431781530f86014422784c30849016e605803f0112110c90491e50d0e07fc0b6805280b30b2402e82590e2201643f5805b1d4603448b7832c80b709d402d81c9017d016e38887eb016a1f9c03240598e2209640808035059201c44a2803f020a01dc01b80cd1f46016c196833d01ae0cd40698329040a028412f805880b7012403880eb00c6016c02986c709b6066202dc7d50fc21f7c34d8209031e10440b1809b00b612b2066c2c90199040616480750b2e169c024819f019b3a8c19683fb0a4a147c3de91e500a102ee006804504b6081400c80be80b70f5c2b3405987622eba006c7111c26081412d815f0089002603a80610e221864066800903fe20bc05d800d040a016412c87e10202306c1988d79008a164401689d306be02e4071830b1c0a3cb41d5894303e6247402d81a30b9e4092080c101017505360d1805a81fb233c848801c81bf0cdc88a88e301be0a5414c82cb0c4502ce709810e80b300341028619017613ec030800903fe20bc06685f50e22030427288db1286016460d8d79195e0112006c0eb0e22018438e871f0c32033400480bb01fa17d40a6802d1016065c02281ff01821394006835706b602cc034400d905e23744af807500e21c446cd810f03a6164c006419789f607fc417871f0e3a17d403a8071032e1dc43b98ecf018213941f78c5d0b52112a0cbc1970e3e1c7427d81ff105e17d403a80711d9e03042728d1911ba0fbc6cd898d18ba2e842d484a90739065e0ff871f0bea01d403887110dce065c1ad8069018204440e9c847108a068c63341978dce07fc41785f5018213946cd414d8c32033403085f50e3e00240ff80bb0e221c7407e9223000200fc417815f008a13941f78d9b18ba247c27d807500e23b3c0a685a90739057e60d810e822320bc273859311ba366c4af835d099215aa080c4fb00b103f627d805904b6306c02240bb8c32074c0668049041e043a006c82f0ee21dcc372856f0176112a004c61903a6033438880090092083c65281011089002627d8ecf0c32018406681d3001203ac0a884e70bea1c4400680ab015e03f40e4400d80ea05442c984e70e3e1c742fa80710e220034430885f043e118400584b70f861a1c0ee804501fa00fc51080530daa01dc0cb802d02460dd4102400d901200b2004c07502a2164c298861900c2074c38f871d0bea03ac038875f0f161e0c3c4803f0156002c00689511302002470f8c2d00ee104c34781de801b05442748061106a01c4627895b12ba048c6a08503204a096410284310172044424140098c32074c3c180ab00ea05442c9853109f613a40308835019a1c7c2fa80eb0012187c45385ab128624742b59025001a07ac02c400d840a097c00640098f0600fc05589810f121d7c27d85f50cb2057c016830d001201620cbc15101d6254470f8413185a17d44c08071005a065c3af81df864a19620cbc8090226))) (q (q (ReplayFast.packedGroup 6 0x152c45e8279010d011e4398ac48073074c3a68c1d00b2326a015c4e70b2633fa00ec065000e02dc00a8165068223bc0a8884f005606dc02a80ed01d22de490f82b31f3e007401c80470072001c05b802b002a00740ce806511de05940a881b701d2018c4278f9f1d9e00dc1a0805516f20acc076921f183609646ec92130c7e41ec0e788f513522b1447f85cb2669011e767804e8073005405b800711de306c0b28151005606dc00e819d00ae03b41a08265243e015403290d702ba201c1298f4d0445007600a8065000e02dc477816502a200ac0db80e900c6213c7cf8ecf006e0d0402a8b790566038c08380ed243e306c38885910ff21cec03580f102b200e44d589a918e623fc00e82590fbe484c098817320f6189c0238b38803b313c0318ecf003a140c1ea907b266a172c5c540578fda18dc909402b800e005401582c916f900ae2588006802b02dc00a802b00ca2df4021c00706d620240c88861260a285c0938042809f2a0c56584df159100ae05b8007002a470c2c881e9004a054442787f902ba09c47cf85c916fa01440c88073006e018c0158889164202745d189090d0e4a3c0e7402b825a00aa00ac015000e02dc02b8b7d10120dac4309305185231f200ac06500ae00e400380b716fa31f4404836b10c21d7c012801101e2054442787f91db609c47cf8159006e018c4d7870100de00c46918015080e013c2bd4031967200c458d401581e201bc031803700721fe46918407009e222400a406f967600c458e4057800e02dc5be8c7d10120dac43084c5004a019400881510ff2435c62d800b04e203ec0ac8139135201bc5a584e900ad01be05b802500ca0044003827102b226ac6398b7d06d6316c444885680d7201c003815d21ae05443c6860d043e06043d4800a80cb02dc5be8051800e31f4404836b10c200ec62a8007059e0dac63e880910c233bc1d08ec301ee05841558dc90752295c386849118cd00ee46a80068063164c5d1402b955605c458c4027800e0d7c84d4023858e047a009c4e909a9001e00980cf000e00b2009c0cf000e2af40678d71000f004c0618c9d204e03bc017800702a200ec0db806b1bd1004e087803b1d9e030c00381170026031c012802702a2008c4d58c4f23822ce2013c0c7000e045c0098023135223fc4d582350ff2033c0618007004a313c0a880a502d2139c017808d1b1601ac2e4827312ba096c7ed8ae10b26055c0ec802a8027025401d80c3046a3d740038117004a033c017878303a2004c028822511ea26a43fc81d7147604fa011c0bb0129007623c905b15b1001e08780b1004600c40118235003a09840618809019e23141448745000e009c31c82510306066c158401d846a008c00e80cf0e8a01ba00ec0c300760cdc1ba89ad14ce007409b402381860194011808280df030c1448e4703aa0c32011c0c3046a02f4067802304e6031c040806f15f1020605481c0804709d40e4802280df00ec06181510ff201bc2e4884f1f3e45d42c8813f13da01042fa88c50512098440480811302032406d8cd71876069c57682b30ebe059c1558c1d036e066c24b80a304a1032657980c302a207440288a87067e2bb2040c9ed027e17d401d80c3109e3e7c3fc815118e6313c4ad898b12ba33dc281831d0ad6097c0408aec8153030c11a803b017a033c09f91750b22031c4278f9f00de172413987f902a22234465804101922a3c08c80a901b50326161819481030f6c378845b112e01441a2876f01b501062fa89ab1352313c4ad88ff0466020428185050ada15ac70f812307c203641dd871f00821dbc1dc40c7807634e205ec261018600ec1ba80de817730ec06d40b3a2ea0cdc13180b3183a484c07180fc816b45d4462805881670cdc42340b180763b3a054c2c51875029e47a854f1356164463b900910950296273859f230d028e36a87c281431ac4302872717a1026e58f85f51635024e034804480e305e41404069856e01a201dc03b0186019601780ce807700ec03280c302a2009408780cf03ae045c0c28071106a02542fa813f04b6043c067815100a202c40494095821e020e57a888d16710146723805102b60c3426c810880cb00ec0618151004a020c3cf8273021e033c0eb8117027e03cc81380650e8a096c28c80db0d0e17ec0494083821e00ec061802502a2045c06781d7030a20d409f825b0106036c91880a901271fe413884e91425020e01d80c3004a033c0c2813f04b605440eb8835022e1fe47238d5f0f06020c0e8830d04e2089427484c111ea356415189ab01a2092c4ae4083819e0614028407998762b22032c6050e8a0192038d027193a1d146f5820103f1019660586b11771016e40a8ae080af2b9451d8b5c80a3201c0dc404d80be21dc03a4047961244a45a3403ba2e6033a013c6c91ae900860d6802c802309d415e811e801b2b4400c8ae88013180430181788003002401e80110362017400081e9021d0006030803b007e004402f87170e3200242fd800103fe054441a800d00ea01242c984e7007e01c407580c901563b3c028822d12be236c02690251286109c28283e501b2011a008c061007600fc2fd800103fe054441a800d001200f403a87a7021e0e2c02d804909ce164c008883b193a319c07580ab1d9e014423e822d009a224421381ab139d004603a800103fe) (ReplayFast.packedGroup 6 0x2fa003c00304b600d2002c00f00070014004800300ae0302001c0050182000c0048005002e02ba001c0050ff2002c0248045007a000c03b82bb0182000c00287f900ee04f4004805f0faa001c070807f062a35ec805400b800a1fe4022800300ee00f409e80050ff20114001807705761f5403a87a302a20302004c00500160024060400b81560012004c005000e084c057400580120014003820f00390016005802d000e00141a0800b0006007401c81a90022009c42788ef193a16447cf8ea104e209cc4f28a8315962b1c5608abb05be01040ca4011800e06a40594005800a0026005802c800b0054003820f1d9e004401d8015000a00c40038745005209cc005930b0072008400180272386327410d84e90b220c54633834308fa126c01580370d0e1b1c47a89ab135231dc4ae819325aa3cd413f924d028e002458640378c82382c324402b95c62a1426f8ae0800b001c00a820f000a05440134005802a002c0108003000e09c42748011004e07ac017930b04e600ac40390d702ba391c3c1836f0bbe128c26080ff0d0e23d44d5800501362572002c593135626a4627895d11fe47540028ac68057453c9188a12804f002c569887300232b14005c0070016004413082c9004e001c05a88ef1836059c24f81b6804f001c1a08ea3037500460058007041e002c01387450142004403a800b004e00e402480450e8a00a4102825b00620184139803f0bf600aa008c00b004e00dc008803b804a21cc55c40118016001c107800b004e1d1405080370062001c3a280290072000c008836b238632740448c670936012c0da8186806f09c401880070e8a00a401c8003151e2aac7ed8b3d057a13a426f8b3b021a3f045e88b1902620f541088437129900c600380030396450448a8c66802300444398b63153a245c5938b5b24fe139c26f40299c26001a013c007001600dc014833106be274c13480270116381415882eb0756049412681e2805300ec01b802904e2001c005800304e6010c1b5820f24ca009472384e90ebe0044918914f11ea00c403789ab135e26a4094895d0e0223fc1c0865b2296309c19240438006010c139827110e62d445b18ab904ae2a7448b8012808709cc1388b39151e2cf45558fdb057a004a01bc029000e002c107802f0e6a00ec84a84e904e2000c01b8b5114322d1455c8257164e2a740958aeb122e172c09e8593032a029c41c8535135626a41f0809f12b613fc7c088ff08520c9a01bc87315ba00dc555403b8072002a01bc25b00060044138887310662ce45478fa116321a9409e8195014e26ac1a783e318ee40e479a80708053001c005800300ee01f4022803d0002018406a803703fe0dac63e8e47005200fc4b98cbc806f00dc005800700fa01844178075007608144e9820f017201242c98c152256257a01dc03700ea002c003807d00c220bc12d820f0056012201bc00b007600dc102403b800e0cc41af89d3018a032c60e810b1af20eac1268058806f001c005820f0092139476780eb000601dc09e807d00c2000412d90831a3225cc203807b0c56189c02983d50d0e00dc03184508017002c02b80b68017002c05b8017800e470c00e80e118ce126c1b5800300861814466804a801700740018077000e03c401e800b18fa015c022813d002e000403080d50c4e25cc014c15109d2064484180fb0272081200bc00702a2213c03a800300ee3b6c7cf80490366164c10282bb04b6315a005c01d0099000e00180af018200ec0554003800e014400187450d9242b4127805505da319c423400380a2002c00180068017014400b8029008e013c274800700420194138806b03d64c2c139800b00e6057472381a51d0501ce91886a31425002e02880170052011c027800700d607ac139930b00ca09c401084e9049e1b541768c8318ce2b1c03990d702ba3d340054073a46225744d5807880d700a400b8ad280cb00a4016404f805e2b4a023c029002e41a2014c01700a2001c12782cf010207fc5a8807316b61a2c01480ad00d613a402382732462020c1a08d5b00ca040c5018b2706ce30740278e370daa2c52041c05100d609cc27481ff122e2ae44ae89ab1df50206003808d06d638640c84047800e01f410781a9005e2c9c55c8b51168a164c0a58ba2805300e402840178052011c00b404f800e0d04042402980a201cc00b8029009d01ce00382cf049e1af4040404f90e62cea014c01704e2013c02880390052020c343816d00e5020e0288007059e093c040c0070102319c3a58bd5108902060c68006807300e4003404f80a201ac0038735009e074a035c007059e0cc41af8c36809f20c400b805104e23f1400381a900d602042138873009e2c62040c831002e014413887351f8a001c0d4806b059e093c0398e37215a0d9c1d38c6709b6013c58140738daa21cc583402990e62cf200bc02d00d60124028800700fa035401e824f03160b3c039803f011e05d40148189022a005c1b49113074d01ce00382cf09ca014403e8061105e0004127876b1a8e014c07586d505da319c61b83af06ae0d7c1b38d9b040a38dc12d8c1d14060112035c007041e0142032c20f000d015e00e800706820382026c04d03fd014602b8051016d015e00e802c80ab1d145ef8497204d013e35188731672139c5558b3b160e3f6c56e85f309a6)) (q (ReplayFast.packedGroup 5 0x40018009004a001c15d811e800f000c01082b306d60064127880d075a010c073817b1d2e16fa000c009004a000c0008005822e01a2000c003004200240178019004a0544159836b000a00b401f80750002081401e8597063e00744de8975197a01dc127880d075a039c9aa40058012000c15f8024800700140048151005e009400187d30faa1fe40308001000e192c07a80af0032023c102802d063e01d40758597003a26f44db8901123a09f413f8bbf003d001e055800380160134004802502a20064001800d005a001c1028a4300910036004836b1c8e00240a8800309d20dac0178019004a0014006802b002e013c018825b09be006c12782cf074e0eb402180e70a2a05ea006c01902a209c443f82390095000e004802f003200940a88011000600b401f800700c2000410284e90bf60c7c01b89b7003a165c03a4003800a00240128011005e00640a880030056005c018825b09d217ec006815109d200ac01780310bf600e44af803512a2006400b803306d62024138802900a2137c47a85cb14be2efc00d864f059e014c28a813480230014004836b10121e0c30286b101ea469c03380f91c1236340be857680070014004802506d600bc00c815104e2004400988f510fe011c0258699167a13a418f8a8f0bf6071412782cf012e0e9c1d680e50086039c001401393560bc4681401184e2004447a887f028500464d589a905e223fc02d8adc800b004c022803d005a01d400481510b2e003c005802f0002001405580af0eea00541028077063e28f449c801c800b003c017800701aa0184000811300ea00b40a8859709d2010401d8011131e255c4db8005003a02e418a831f00960c3c5e081c30ebe009a002c0051829000e00181bc8033000c00c4053800a0242028c0030745013e0018be4809b000c036404b800604ea023c0030265010e00191e88083001445e403b800a23da01cc00511b900de00288da806b00144ae403380062852018c00316c100b6001805c8057000c5ac402980062d0a013c0050de1007600288408037000c54d401780062ba2009c01300060502009c00300261bfc001801b002e26ac7718c3a802f00140018009004a005c09d825b0be6073200dc0030012009400b813b05e226ac1388c3a802f000c00c85ae8027000c0a08003002600cc04c40138006026400d8013002a01b2009c0030132002400d877502760094009887f167a005c547401380060024012809900361dd409d825b02a22d8454d8003000a3b8c0094017947a312c4b1400d80062d844d49083001900561ca81be8023001406a800711b5003e00180988017000c00d40098006) (ReplayFast.packedGroup 1 0x9a00240058c8d001e000c00081170125000600180210002005408f800505760112002c0030002008400a80228003000c0048025000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2343581 : (runProg 6 (evenMask 217) (s2343581,get4 s2343581 0) p2343581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h64 h112 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2343581 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3026 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1100 70),Z3925,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u64 Z3277 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1293 u58 58),Z4032,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2644⟩,⟨⟨Z739,Z3566,Z739,Z739⟩,⟨Z1462,Z4101,Z1462,Z1462⟩,Z2135,Z2739⟩,⟨⟨Z945,Z3786,Z945,Z945⟩,Z1582,Z2315,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3101 u122 122) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1148 71),Z3946,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1796 u107 107),Z2557⟩,⟨⟨Z453,Z3327,Z453,Z453⟩,⟨Z1353,Z4049,Z1353,Z1353⟩,Z1952,Z2660⟩,⟨⟨(R u65 Z826 65),Z3632,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1492,Z4119,Z1492,Z1492⟩,(R Z2166 u122 122),Z2761⟩,⟨⟨Z978,Z3839,Z978,Z978⟩,Z1624,Z2337,Z2856⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3183 u58 58),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1193,Z3981,Z1193,Z1193⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R u12 Z1392 12),(R Z4066 u27 27),(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z872,Z3696,Z872,Z872⟩,⟨Z1520,(R Z4144 u112 112),Z1520,Z1520⟩,(R u43 (R u12 Z2232 12) 43),Z2787⟩,⟨⟨Z1003,Z3878,Z1003,Z1003⟩,(R u65 Z1670 65),(R Z2377 u112 112),Z2904⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3259 u125 125) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u121 Z1246 121),(R Z3999 u112 112),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1875 u5 5),Z2621⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1426 u76 76),Z4084,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R Z2063 u112 112),Z2698⟩,⟨⟨Z899,Z3738,Z899,Z899⟩,⟨Z1562,Z4160,Z1562,Z1562⟩,(R (R Z2275 u76 76) u112 112),Z2807⟩,⟨⟨(R Z1051 u69 69),Z3907,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R (R Z2431 u107 107) u112 112),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3038 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z3929,Z1110,Z1110⟩,(R u43 Z1748 43),(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z3281 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1298,Z4036,Z1298,Z1298⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨Z768,Z3589,Z768,Z768⟩,⟨Z1471,Z4106,Z1471,Z1471⟩,(R Z2143 u58 58),(R Z2748 u125 125)⟩,⟨⟨Z950,Z3801,Z950,Z950⟩,Z1586,(R Z2325 u125 125),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3110 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1155 71),Z3954,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1815,(R Z2565 u58 58)⟩,⟨⟨(R Z468 u76 76),Z3335,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1370,Z4054,Z1370,Z1370⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R u65 Z834 65),Z3651,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1505,(R Z4132 u112 112),Z1505,Z1505⟩,(R u43 (R u11 Z2183 11) 43),Z2766⟩,⟨⟨Z984,Z3858,Z984,Z984⟩,(R Z1636 u128 128),Z2342,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1200,(R Z3985 u27 27),Z1200,Z1200⟩,Z1843,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨Z1402,(R Z4071 u27 27),Z1402,Z1402⟩,Z2011,Z2686⟩,⟨⟨Z878,Z3712,Z878,Z878⟩,⟨Z1526,Z4148,Z1526,Z1526⟩,(R u12 Z2236 12),Z2792⟩,⟨⟨Z1022,Z3883,Z1022,Z1022⟩,(R u65 Z1679 65),Z2382,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3265 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u121 Z1255 121),Z4003,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,Z2626⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1436,Z4088,Z1436,Z1436⟩,(R u57 (R u43 Z2076 43) 57),Z2706⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3759,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,⟨Z1566,Z4164,Z1566,Z1566⟩,Z2285,Z2813⟩,⟨⟨Z1057,Z3911,Z1057,Z1057⟩,Z1720,(R u64 Z2449 64),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3070 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1754 43),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z411 65),(R u64 Z3286 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1312,Z4041,Z1312,Z1312⟩,(R u70 Z1940 70),Z2652⟩,⟨⟨Z792,Z3598,Z792,Z792⟩,⟨(R Z1479 u125 125),Z4110,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2148,Z2753⟩,⟨⟨Z961,Z3823,Z961,Z961⟩,(R u64 Z1597 64),Z2329,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1168,(R Z3964 u112 112),Z1168,Z1168⟩,Z1825,Z2570⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3353,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R Z1374 u75 75),Z4058,(R Z1374 u75 75),(R Z1374 u75 75)⟩,Z1979,Z2674⟩,⟨⟨Z845,Z3658,Z845,Z845⟩,⟨Z1511,Z4136,Z1511,Z1511⟩,(R u43 Z2224 43),Z2771⟩,⟨⟨Z990,Z3863,Z990,Z990⟩,Z1640,Z2360,Z2875⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3219 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1210,Z3989,Z1210,Z1210⟩,Z1849,Z2601⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1408,(R Z4075 u27 27),Z1408,Z1408⟩,Z2028,Z2690⟩,⟨⟨Z886,Z3718,Z886,Z886⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,Z2240,Z2797⟩,⟨⟨Z1034,Z3896,Z1034,Z1034⟩,(R u65 Z1685 65),(R u43 Z2387 43),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u64 Z3269 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1261 121),Z4007,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2630⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1450,Z4093,Z1450,Z1450⟩,(R u121 Z2098 121),Z2722⟩,⟨⟨Z928,Z3763,Z928,Z928⟩,Z1571,Z2302,Z2820⟩,⟨⟨Z1079,Z3915,Z1079,Z1079⟩,Z1725,Z2488,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1139 71),Z3937,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2541⟩,⟨⟨(R u12 Z433 12),Z3320,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R Z1320 u122 122),Z4045,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u1 Z806 1),Z3617,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,(R Z4115 u112 112),Z1485,Z1485⟩,Z2156,Z2757⟩,⟨⟨Z974,Z3830,Z974,Z974⟩,Z1608,Z2333,Z2850⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u57 Z3124 57),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1181,Z3972,Z1181,Z1181⟩,Z1829,Z2579⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨Z1388,Z4062,Z1388,Z1388⟩,(R u71 Z1994 71),Z2678⟩,⟨⟨Z856,Z3666,Z856,Z856⟩,⟨Z1516,(R Z4140 u112 112),Z1516,Z1516⟩,(R u43 Z2228 43),Z2783⟩,⟨⟨Z999,Z3874,Z999,Z999⟩,(R u1 Z1650 1),Z2365,Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3255,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1216,Z3993,Z1216,Z1216⟩,Z1860,Z2616⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1416,Z4079,Z1416,Z1416⟩,Z2043,Z2694⟩,⟨⟨Z895,Z3724,Z895,Z895⟩,⟨Z1536,Z4156,Z1536,Z1536⟩,(R (R (R Z2271 u76 76) u107 107) u112 112),Z2803⟩,⟨⟨Z1041,Z3901,Z1041,Z1041⟩,Z1696,Z2422,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z315,(R u64 Z3273 64),Z315,Z315⟩,⟨Z1283,Z4011,Z1283,Z1283⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1456,Z4097,Z1456,Z1456⟩,(R Z2112 u107 107),Z2730⟩,⟨⟨Z935,Z3780,Z935,Z935⟩,Z1576,Z2307,Z2831⟩,⟨⟨(R u70 Z1093 70),Z3921,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1733,(R u57 Z2497 57),(R u57 (R u43 Z3002 43) 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3027 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1102 70),Z3926,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z3278 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1294 u58 58),(R Z4033 u27 27),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2645⟩,⟨⟨(R u12 Z751 12),Z3568,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1465,Z4102,Z1465,Z1465⟩,(R Z2138 u58 58),Z2742⟩,⟨⟨Z947,Z3787,Z947,Z947⟩,Z1583,Z2317,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3102 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1150 71),Z3948,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1797 u107 107),Z2560⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨Z1359,Z4050,Z1359,Z1359⟩,Z1958,Z2661⟩,⟨⟨(R u65 Z828 65),Z3633,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1493,Z4120,Z1493,Z1493⟩,(R Z2167 u122 122),Z2762⟩,⟨⟨Z979,Z3840,Z979,Z979⟩,Z1625,Z2339,Z2857⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3204,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1194,Z3982,Z1194,Z1194⟩,Z1838,(R Z2589 u122 122)⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨Z1393,(R Z4068 u27 27),Z1393,Z1393⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨Z873,Z3707,Z873,Z873⟩,⟨Z1522,(R Z4145 u112 112),Z1522,Z1522⟩,(R u43 (R u12 Z2233 12) 43),Z2788⟩,⟨⟨Z1004,Z3880,Z1004,Z1004⟩,(R u65 Z1673 65),(R Z2378 u112 112),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R Z3260 u125 125) u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u121 Z1249 121),(R Z4000 u112 112),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1877 u5 5),Z2623⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1427 u76 76),Z4085,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2064,Z2700⟩,⟨⟨Z902,Z3739,Z902,Z902⟩,⟨Z1563,Z4161,Z1563,Z1563⟩,Z2276,Z2808⟩,⟨⟨(R Z1053 u69 69),Z3908,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,(R (R Z2433 u107 107) u112 112),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3040 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1113 7),Z3930,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z399 65),(R u64 Z3282 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1301,Z4037,Z1301,Z1301⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z3591,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,⟨(R Z1476 u125 125),Z4107,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2144,(R Z2750 u125 125)⟩,⟨⟨Z951,Z3803,Z951,Z951⟩,Z1587,(R Z2326 u125 125),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1156 71),Z3956,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1820,(R Z2566 u58 58)⟩,⟨⟨(R Z469 u76 76),Z3337,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1371 u75 75),(R Z4055 u112 112),(R Z1371 u75 75),(R Z1371 u75 75)⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨(R u65 Z835 65),Z3652,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1508,Z4133,Z1508,Z1508⟩,(R u43 (R u11 Z2190 11) 43),Z2767⟩,⟨⟨Z985,Z3859,Z985,Z985⟩,(R Z1637 u128 128),Z2345,Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3208 u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1202,(R Z3986 u27 27),Z1202,Z1202⟩,Z1846,Z2594⟩,⟨⟨Z622,Z3436,Z622,Z622⟩,⟨Z1403,(R Z4072 u27 27),Z1403,Z1403⟩,Z2016,Z2687⟩,⟨⟨Z880,Z3713,Z880,Z880⟩,⟨Z1528,Z4149,Z1528,Z1528⟩,Z2237,Z2793⟩,⟨⟨(R Z1025 u5 5),Z3884,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R u43 Z2383 43),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u64 Z3266 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 Z1257 121),Z4004,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,Z2627⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1442,Z4089,Z1442,Z1442⟩,(R u57 (R u43 Z2078 43) 57),Z2707⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3760,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1567,Z4165,Z1567,Z1567⟩,Z2297,Z2817⟩,⟨⟨(R u6 Z1063 6),Z3912,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2450,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3076 u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1127 7),Z3934,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u43 Z1760 43),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z412 65),Z3317,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1317 u122 122),Z4042,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),Z2653⟩,⟨⟨(R u1 Z795 1),Z3602,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1480 u125 125),Z4111,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2150,Z2754⟩,⟨⟨Z963,Z3825,Z963,Z963⟩,Z1601,Z2330,Z2846⟩⟩,⟨⟨⟨(R u12 Z161 12),(R u57 Z3118 57),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1170,Z3966,Z1170,Z1170⟩,Z1826,Z2571⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3372,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1375,Z4059,Z1375,Z1375⟩,(R u71 Z1988 71),Z2675⟩,⟨⟨Z847,Z3660,Z847,Z847⟩,⟨Z1512,Z4137,Z1512,Z1512⟩,(R u43 Z2225 43),Z2780⟩,⟨⟨Z992,Z3866,Z992,Z992⟩,(R u1 Z1644 1),Z2361,Z2882⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3221 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1212,Z3990,Z1212,Z1212⟩,Z1850,Z2603⟩,⟨⟨(R Z630 u69 69),Z3443,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1410,(R Z4076 u27 27),Z1410,Z1410⟩,Z2034,Z2691⟩,⟨⟨Z889,Z3719,Z889,Z889⟩,⟨Z1532,Z4153,Z1532,Z1532⟩,(R u12 Z2241 12),Z2800⟩,⟨⟨Z1035,Z3898,Z1035,Z1035⟩,Z1687,(R u43 Z2388 43),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u64 Z3270 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1263,Z4008,Z1263,Z1263⟩,Z1892,Z2632⟩,⟨⟨(R u71 Z714 71),Z3519,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1451,(R Z4094 u112 112),Z1451,Z1451⟩,(R u121 Z2100 121),Z2725⟩,⟨⟨Z929,Z3775,Z929,Z929⟩,Z1572,Z2303,Z2821⟩,⟨⟨(R u70 Z1086 70),Z3916,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,(R u57 Z2490 57),Z2999⟩⟩⟩,⟨⟨⟨⟨Z35,Z3098,Z35,Z35⟩,⟨(R u71 Z1142 71),Z3938,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2547⟩,⟨⟨(R u12 Z434 12),Z3321,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R Z1321 u122 122),Z4046,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨Z814,Z3619,Z814,Z814⟩,⟨Z1486,Z4116,Z1486,Z1486⟩,Z2158,Z2758⟩,⟨⟨Z975,Z3833,Z975,Z975⟩,Z1614,Z2334,Z2853⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3158,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1187,Z3974,Z1187,Z1187⟩,Z1830,Z2580⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨(R u12 Z1389 12),(R Z4063 u27 27),(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u71 Z1997 71),Z2679⟩,⟨⟨Z858,Z3680,Z858,Z858⟩,⟨Z1517,(R Z4141 u112 112),Z1517,Z1517⟩,(R u43 Z2229 43),Z2784⟩,⟨⟨Z1000,Z3875,Z1000,Z1000⟩,(R u1 Z1653 1),Z2372,Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3256,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1223 57),Z3994,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,Z2617⟩,⟨⟨(R u6 Z651 6),Z3477,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1419,Z4081,Z1419,Z1419⟩,Z2049,Z2695⟩,⟨⟨Z896,Z3733,Z896,Z896⟩,⟨Z1538,Z4157,Z1538,Z1538⟩,(R (R (R Z2272 u76 76) u107 107) u112 112),Z2804⟩,⟨⟨Z1043,Z3902,Z1043,Z1043⟩,Z1701,Z2424,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3274 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1290,Z4012,Z1290,Z1290⟩,(R Z1902 u69 69),Z2641⟩,⟨⟨(R u71 Z727 71),Z3550,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4098,Z1457,Z1457⟩,Z2117,Z2733⟩,⟨⟨Z937,Z3782,Z937,Z937⟩,Z1578,Z2309,Z2833⟩,⟨⟨(R u70 Z1095 70),Z3922,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,(R u57 Z2499 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u121 Z3029 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1103 70),Z3927,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,(R u121 Z2516 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z3279 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1295 u58 58),Z4034,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2646⟩,⟨⟨(R u12 Z758 12),Z3569,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1466,Z4104,Z1466,Z1466⟩,(R Z2140 u58 58),Z2745⟩,⟨⟨Z948,Z3789,Z948,Z948⟩,Z1584,(R Z2323 u125 125),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3104 u122 122) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1152 71),(R Z3950 u27 27),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1798 u107 107),(R Z2562 u58 58)⟩,⟨⟨Z457,Z3331,Z457,Z457⟩,⟨Z1366,Z4051,Z1366,Z1366⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨(R u65 Z830 65),Z3641,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1494,Z4121,Z1494,Z1494⟩,(R Z2168 u122 122),Z2764⟩,⟨⟨Z980,Z3841,Z980,Z980⟩,Z1634,Z2340,Z2858⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1196,Z3983,Z1196,Z1196⟩,Z1839,(R Z2591 u122 122)⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨(R u12 Z1394 12),(R (R Z4069 u27 27) u112 112),(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z2004 71),Z2684⟩,⟨⟨Z875,Z3708,Z875,Z875⟩,⟨Z1523,(R Z4146 u112 112),Z1523,Z1523⟩,Z2234,Z2790⟩,⟨⟨Z1013,Z3881,Z1013,Z1013⟩,(R u65 Z1675 65),(R Z2379 u112 112),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3261 u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u121 Z1251 121),Z4001,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,Z2624⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4086,Z1428,Z1428⟩,(R u57 (R u43 Z2067 43) 57),Z2703⟩,⟨⟨Z905,Z3749,Z905,Z905⟩,⟨Z1564,Z4162,Z1564,Z1564⟩,Z2281,Z2811⟩,⟨⟨(R Z1054 u69 69),(R Z3909 u27 27),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,(R u64 Z2445 64),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3050 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1116 7),Z3931,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1751 43),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z402 65),(R u64 Z3283 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1303,Z4039,Z1303,Z1303⟩,(R u70 Z1935 70),Z2650⟩,⟨⟨(R (R Z790 u76 76) u112 112),Z3593,(R (R Z790 u76 76) u112 112),(R (R Z790 u76 76) u112 112)⟩,⟨(R Z1477 u125 125),Z4108,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2145,(R Z2751 u125 125)⟩,⟨⟨Z954,Z3805,Z954,Z954⟩,Z1595,(R Z2327 u125 125),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1158,Z3958,Z1158,Z1158⟩,Z1823,(R Z2567 u58 58)⟩,⟨⟨(R Z471 u76 76),Z3339,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R Z1372 u75 75),Z4056,(R Z1372 u75 75),(R Z1372 u75 75)⟩,(R u7 Z1977 7),Z2666⟩,⟨⟨(R u65 Z837 65),Z3653,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1509,Z4134,Z1509,Z1509⟩,(R u43 Z2191 43),Z2768⟩,⟨⟨Z986,Z3861,Z986,Z986⟩,(R Z1638 u128 128),Z2348,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1204,Z3987,Z1204,Z1204⟩,Z1847,Z2598⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨Z1405,(R Z4073 u27 27),Z1405,Z1405⟩,Z2019,Z2688⟩,⟨⟨Z882,Z3715,Z882,Z882⟩,⟨Z1529,Z4150,Z1529,Z1529⟩,(R u12 Z2238 12),Z2794⟩,⟨⟨(R Z1027 u5 5),Z3885,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),Z2384,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u64 Z3267 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1258 121),Z4005,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,Z2628⟩,⟨⟨(R u70 Z677 70),Z3514,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1445,Z4090,Z1445,Z1445⟩,(R u57 Z2081 57),Z2719⟩,⟨⟨Z925,Z3761,Z925,Z925⟩,⟨Z1569,Z4166,Z1569,Z1569⟩,Z2299,Z2818⟩,⟨⟨(R u6 Z1067 6),Z3913,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,(R u64 Z2455 64),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1129 7),Z3935,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1763 43),(R u121 Z2532 121)⟩,⟨⟨(R Z417 u75 75),Z3318,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R Z1318 u122 122),Z4043,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),Z2654⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4112,Z1481,Z1481⟩,Z2152,Z2755⟩,⟨⟨Z972,Z3827,Z972,Z972⟩,(R u64 Z1603 64),Z2331,Z2847⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u57 Z3122 57),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1174,Z3968,Z1174,Z1174⟩,Z1827,Z2573⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3373,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨Z1386,Z4060,Z1386,Z1386⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨Z849,Z3661,Z849,Z849⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,(R u43 Z2226 43),Z2781⟩,⟨⟨Z994,Z3868,Z994,Z994⟩,(R u1 Z1647 1),Z2362,Z2886⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3237,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1213,Z3991,Z1213,Z1213⟩,Z1851,Z2604⟩,⟨⟨(R Z631 u69 69),Z3445,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1412,Z4077,Z1412,Z1412⟩,Z2035,Z2692⟩,⟨⟨Z892,Z3721,Z892,Z892⟩,⟨Z1533,Z4154,Z1533,Z1533⟩,(R u12 Z2242 12),Z2801⟩,⟨⟨Z1037,Z3899,Z1037,Z1037⟩,Z1693,(R u43 Z2393 43),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u64 Z3271 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1269,Z4009,Z1269,Z1269⟩,Z1895,Z2633⟩,⟨⟨(R u71 Z720 71),Z3522,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1453,Z4095,Z1453,Z1453⟩,(R u121 Z2107 121),Z2726⟩,⟨⟨Z931,Z3776,Z931,Z931⟩,Z1573,Z2304,Z2823⟩,⟨⟨(R u70 Z1089 70),Z3917,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,(R u57 Z2493 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3099 u122 122) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1144 71),Z3941,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,Z2548⟩,⟨⟨(R u12 Z437 12),Z3322,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1349,Z4047,Z1349,Z1349⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4117,Z1487,Z1487⟩,Z2161,Z2759⟩,⟨⟨Z976,Z3835,Z976,Z976⟩,Z1615,Z2335,Z2854⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3172 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1190,Z3976,Z1190,Z1190⟩,Z1833,Z2583⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3380,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1390,(R Z4064 u27 27),Z1390,Z1390⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨Z860,Z3689,Z860,Z860⟩,⟨Z1518,(R Z4142 u112 112),Z1518,Z1518⟩,(R u43 (R u12 Z2230 12) 43),Z2785⟩,⟨⟨Z1001,Z3876,Z1001,Z1001⟩,(R u1 Z1659 1),Z2374,Z2898⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3257,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u57 Z1225 57),Z3997,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2618⟩,⟨⟨(R u70 Z661 70),Z3486,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1422 u76 76),(R Z4082 u112 112),(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R Z2059 u112 112),Z2696⟩,⟨⟨Z897,Z3735,Z897,Z897⟩,⟨Z1549,Z4158,Z1549,Z1549⟩,(R (R Z2273 u76 76) u107 107),Z2805⟩,⟨⟨Z1045,Z3905,Z1045,Z1045⟩,Z1704,(R (R Z2429 u107 107) u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z3275 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1291 u58 58),Z4013,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2642⟩,⟨⟨(R u71 Z732 71),Z3563,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1459,Z4099,Z1459,Z1459⟩,Z2121,Z2736⟩,⟨⟨Z939,Z3783,Z939,Z939⟩,Z1579,Z2311,Z2834⟩,⟨⟨(R u70 Z1097 70),(R Z3923 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,(R u57 Z2502 57),(R u57 (R u43 Z3011 43) 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3036 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z3928,Z1105,Z1105⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 Z3280 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1297,Z4035,Z1297,Z1297⟩,(R u6 Z1918 6),Z2647⟩,⟨⟨(R Z763 u15 15),Z3570,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1468,(R Z4105 u112 112),Z1468,Z1468⟩,(R Z2141 u58 58),(R Z2747 u125 125)⟩,⟨⟨Z949,Z3791,Z949,Z949⟩,Z1585,Z2324,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1153 71),Z3952,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R Z2563 u58 58)⟩,⟨⟨Z466,Z3333,Z466,Z466⟩,⟨(R Z1369 u75 75),Z4052,(R Z1369 u75 75),(R Z1369 u75 75)⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨(R u65 Z832 65),Z3642,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1500,Z4122,Z1500,Z1500⟩,(R Z2169 u122 122),Z2765⟩,⟨⟨Z981,Z3854,Z981,Z981⟩,(R Z1635 u128 128),Z2341,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1198,Z3984,Z1198,Z1198⟩,Z1840,(R Z2592 u122 122)⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R u12 Z1395 12),(R Z4070 u27 27),(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2005,Z2685⟩,⟨⟨Z876,Z3710,Z876,Z876⟩,⟨Z1525,Z4147,Z1525,Z1525⟩,Z2235,Z2791⟩,⟨⟨Z1019,Z3882,Z1019,Z1019⟩,(R u65 Z1676 65),(R Z2381 u112 112),Z2908⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3263 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u121 Z1252 121),Z4002,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,Z2625⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1434,Z4087,Z1434,Z1434⟩,(R u57 Z2070 57),Z2704⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3756,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨Z1565,Z4163,Z1565,Z1565⟩,Z2283,Z2812⟩,⟨⟨(R Z1056 u69 69),(R Z3910 u27 27),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1718,(R u64 Z2447 64),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1122 7),Z3932,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z403 65),(R u64 Z3284 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1307,(R Z4040 u112 112),Z1307,Z1307⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨(R (R Z791 u76 76) u112 112),Z3596,(R (R Z791 u76 76) u112 112),(R (R Z791 u76 76) u112 112)⟩,⟨(R Z1478 u125 125),Z4109,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2147,(R Z2752 u125 125)⟩,⟨⟨Z958,Z3806,Z958,Z958⟩,(R u64 Z1596 64),(R Z2328 u125 125),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1163,Z3962,Z1163,Z1163⟩,Z1824,Z2568⟩,⟨⟨(R Z473 u76 76),Z3341,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1373 u75 75),Z4057,(R Z1373 u75 75),(R Z1373 u75 75)⟩,(R u7 Z1978 7),Z2667⟩,⟨⟨Z840,Z3656,Z840,Z840⟩,⟨Z1510,Z4135,Z1510,Z1510⟩,Z2223,Z2770⟩,⟨⟨Z988,Z3862,Z988,Z988⟩,(R Z1639 u128 128),Z2353,Z2869⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3211,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1207,Z3988,Z1207,Z1207⟩,Z1848,Z2600⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1406,(R Z4074 u27 27),Z1406,Z1406⟩,Z2022,Z2689⟩,⟨⟨Z884,Z3716,Z884,Z884⟩,⟨Z1530,Z4151,Z1530,Z1530⟩,(R u12 Z2239 12),Z2796⟩,⟨⟨Z1032,Z3888,Z1032,Z1032⟩,(R u65 Z1684 65),Z2385,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u64 Z3268 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u121 Z1260 121),Z4006,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2629⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1448,Z4091,Z1448,Z1448⟩,(R u121 Z2096 121),Z2721⟩,⟨⟨Z926,Z3762,Z926,Z926⟩,⟨Z1570,Z4167,Z1570,Z1570⟩,Z2300,Z2819⟩,⟨⟨(R u6 Z1076 6),Z3914,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2457,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3087,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1130 7),Z3936,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u3 3),Z2537⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R Z1319 u122 122),Z4044,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4114,Z1482,Z1482⟩,Z2154,Z2756⟩,⟨⟨Z973,Z3828,Z973,Z973⟩,(R u64 Z1607 64),Z2332,Z2849⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u57 Z3123 57),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1176,Z3970,Z1176,Z1176⟩,Z1828,Z2574⟩,⟨⟨(R u12 Z553 12),Z3375,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1387 12),Z4061,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨Z854,Z3665,Z854,Z854⟩,⟨Z1514,Z4139,Z1514,Z1514⟩,(R u43 (R u12 Z2227 12) 43),Z2782⟩,⟨⟨Z998,Z3873,Z998,Z998⟩,(R u1 Z1649 1),Z2363,Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3254,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1214,Z3992,Z1214,Z1214⟩,Z1852,Z2615⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨Z1414,Z4078,Z1414,Z1414⟩,Z2040,Z2693⟩,⟨⟨Z894,Z3722,Z894,Z894⟩,⟨Z1534,Z4155,Z1534,Z1534⟩,Z2263,Z2802⟩,⟨⟨Z1039,Z3900,Z1039,Z1039⟩,Z1695,(R u43 Z2394 43),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3272 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1274,Z4010,Z1274,Z1274⟩,(R Z1900 u69 69),Z2637⟩,⟨⟨(R u71 Z721 71),Z3534,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1455,Z4096,Z1455,Z1455⟩,(R u121 Z2109 121),Z2729⟩,⟨⟨Z933,Z3778,Z933,Z933⟩,Z1575,Z2306,Z2824⟩,⟨⟨(R u70 Z1091 70),Z3918,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,(R u57 Z2496 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3100 u122 122) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1146 71),Z3942,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1794 u107 107),Z2553⟩,⟨⟨Z440,Z3324,Z440,Z440⟩,⟨Z1350,(R Z4048 u27 27),Z1350,Z1350⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨(R u65 Z824 65),Z3623,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1488,Z4118,Z1488,Z1488⟩,(R Z2164 u122 122),Z2760⟩,⟨⟨Z977,Z3837,Z977,Z977⟩,Z1618,Z2336,Z2855⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3173 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1191,Z3978,Z1191,Z1191⟩,Z1836,Z2586⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3382,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1391 12),(R Z4065 u27 27),(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨Z863,Z3691,Z863,Z863⟩,⟨Z1519,(R Z4143 u112 112),Z1519,Z1519⟩,(R u43 Z2231 43),Z2786⟩,⟨⟨Z1002,Z3877,Z1002,Z1002⟩,Z1661,(R Z2376 u112 112),Z2901⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3258 u125 125) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u57 Z1234 57),Z3998,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2619⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1425 u76 76),Z4083,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R Z2061 u112 112),Z2697⟩,⟨⟨Z898,Z3737,Z898,Z898⟩,⟨Z1561,Z4159,Z1561,Z1561⟩,(R (R (R Z2274 u76 76) u107 107) u112 112),Z2806⟩,⟨⟨Z1048,Z3906,Z1048,Z1048⟩,Z1705,(R (R Z2430 u107 107) u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3276 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1292 u58 58),Z4014,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2643⟩,⟨⟨(R Z735 u75 75),Z3564,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1460,Z4100,Z1460,Z1460⟩,Z2126,Z2738⟩,⟨⟨Z942,Z3784,Z942,Z942⟩,Z1581,Z2313,Z2835⟩,⟨⟨(R u70 Z1099 70),(R Z3924 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,(R u57 Z2503 57),(R u57 (R u43 Z3013 43) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2343581 ok2343581)
