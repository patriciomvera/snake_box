import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1917034) (lf 286739) (lf 286739)) (lf 15906250925) (lf 129207314784459) (lf 7047028777)) (node (lf 100615985504407) (lf 252231819058266134) (lf 132505178579145) (lf 110620845065368920025317422)) (node (lf 2214846487) (lf 69823350956091) (lf 4501428942933745877018) (lf 8188166236)) (node (lf 56628540203047) (lf 5167947843) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 13423149193) (lf 126456320278586) (lf 13423149193) (lf 13423149193)) (lf 11879702699) (lf 6241755205) (lf 59930565173323)) (node (lf 119309428007063) (lf 35737953443865) (lf 50583441129540) (lf 140203773452495)) (node (lf 12819095703) (lf 106115691405487) (lf 6510321755) (lf 140754602934462)) (node (lf 1035927981531660455) (lf 12027736546106405347394) (lf 436899747296051232) (lf 3195205))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 6375989323) (lf 1941613)) (node (lf 120407060603027) (lf 33539064487963) (lf 122060220711062) (lf 141303419363565)) (node (lf 106113677893785) (lf 9371810785588483047582) (lf 123160135155868) (lf 3227907)) (node (lf 8560118009301034107016) (lf 1035945575865442498) (lf 7181459523) (lf 3277151))) (node (node (node (lf 10201768082) (lf 131956831289446) (lf 10201768082) (lf 10201768082)) (lf 1080969475564880044) (lf 1712209) (lf 62129856929895)) (node (lf 4093878293) (lf 4362575931) (lf 53332287234073) (lf 1007667)) (node (lf 160531650748450) (lf 9445602264933595545776) (lf 69825364451407) (lf 3326223)) (node (lf 1053944579064430763) (lf 8560226109437932765320) (lf 495452590436827174) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 129207314768067) (lf 132506789404873)) (node (lf 118209782145171) (lf 105015642742935) (lf 1080978823360118984) (lf 132507192090831)) (node (lf 4228112411) (lf 69823350956079) (lf 122610379350219) (lf 2089087)) (node (lf 96218610196643) (lf 13758931139) (lf 140202699579599) (lf 3162411))) (node (node (node (lf 1679517) (lf 109964048269376) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 13758980293) (lf 4501501009324950700074)) (node (lf 7969822190145161576596) (lf 106115288719529) (lf 50583441014804) (lf 8855513644349823500462)) (node (lf 1318945) (lf 106115691372703) (lf 6241869901) (lf 141304358904033)) (node (lf 31338833174537) (lf 127007083520195) (lf 141302345474257) (lf 3211591))) (node (node (node (lf 5570224147) (lf 128657222615126) (lf 5570224147) (lf 5570224147)) (lf 11216124835161333678124) (lf 7449862223) (lf 7584194637)) (node (lf 120409073901723) (lf 4501284809600976371738) (lf 53332287348809) (lf 141303419363537)) (node (lf 1008894837821505688) (lf 292768064666533936) (lf 53332690034775) (lf 3227913)) (node (lf 10994736874783114616866) (lf 3837319128084159971396) (lf 1908901) (lf 3195245))) (node (node (node (lf 30238247673875) (lf 139654083887216) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 53331750395977) (lf 69826572574823)) (node (lf 10537361557) (lf 4362575901) (lf 123709622509721) (lf 67076786634802)) (node (lf 11611218085) (lf 9445602263833815416992) (lf 105784551419033653416149022) (lf 3277077)) (node (lf 3288703013) (lf 1663051) (lf 1071984270166769830) (lf 102265856147496)))) (node (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1679437) (lf 16175145129)) (node (lf 1253401) (lf 855785096552431766) (lf 745555) (lf 132507192058031)) (node (lf 6375858207) (lf 69823216705591) (lf 122060556427466) (lf 69827176546366)) (node (lf 127005338443943) (lf 47833655337027) (lf 1843297) (lf 3211569))) (node (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (lf 16040452263) (lf 15906513101) (lf 4501501008774590709802)) (node (lf 1269787) (lf 105565532897448) (lf 423386749323591702) (lf 1974385)) (node (lf 53330676293661) (lf 105015911309487) (lf 6510321693) (lf 141304291786976)) (node (lf 97318121824421) (lf 118211393151171) (lf 8302034753247350751392) (lf 3195211))) (node (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16040730831) (lf 132507057873101)) (node (lf 981886983952621714) (lf 104466222637226) (lf 48934106505241) (lf 9445818464107210014928)) (node (lf 2617548835) (lf 106115691421873) (lf 53332690001999) (lf 3260685)) (node (lf 129204227498147) (lf 114912455614661) (lf 129757942939812) (lf 3309935))) (node (node (lf 47832447000599) (lf 34638441930791) (lf 12396644407632502292552) (lf 69826572574767)) (node (lf 12684894365) (lf 105565801365676) (lf 123159866687640) (lf 1007675)) (node (lf 30239321546787) (lf 5033746499) (lf 140202833862875) (lf 3162395)) (node (lf 7315234853) (lf 58829979607107) (lf 1908841) (lf 1490998)))) (node (node (node (node (lf 145140367032329) (lf 109963645616186) (lf 145140367032329) (lf 145140367032329)) (lf 7449468971) (lf 7315497035) (lf 1925227)) (node (lf 3246879176145877778440) (lf 35737953558553) (lf 5839151171) (lf 131407411994831)) (node (lf 14966595743) (lf 69823216672799) (lf 122060489179290) (lf 141304358756543)) (node (lf 127005875298467) (lf 56630687899719) (lf 53332689952801) (lf 3277117))) (node (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 1695823) (lf 130857723322570)) (node (lf 10404224882845128286226) (lf 1531963) (lf 122060287959238) (lf 508967238281003088)) (node (lf 10625756967207516225564) (lf 140200551866527) (lf 761885) (lf 3162371)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 9445746396616225063072) (lf 3211601))) (node (node (node (lf 1946329107) (lf 128657893703776) (lf 1946329107) (lf 1946329107)) (lf 132504104607917) (lf 14966972615) (lf 16175177933)) (node (lf 6241361947) (lf 104466155389082) (lf 729161) (lf 9445818464106941382832)) (node (lf 11208532131) (lf 106115557171377) (lf 69825498701855) (lf 3211535)) (node (lf 129205167055019) (lf 128107668906183) (lf 495453140528414790) (lf 1245208))) (node (node (lf 10256777031044749778962) (lf 30239992635415) (lf 123709085573325) (lf 69826438324303)) (node (lf 14832607389) (lf 1564735) (lf 52233044189259) (lf 8255266907)) (node (lf 56628540153895) (lf 13624729795) (lf 123710025162911) (lf 3178785)) (node (lf 12684992683) (lf 120410416455883) (lf 7047274537) (lf 1753174))))) (node (node (node (node (node (lf 548883) (lf 1966192) (lf 548883) (lf 548883)) (lf 12684992677) (lf 120410416439491) (lf 16175145191)) (node (lf 118208171548823) (lf 279253966913847318) (lf 132506252353741) (lf 110621361578709332299202606)) (node (lf 4228128799) (lf 35738356211759) (lf 4501428942933745811482) (lf 8188166204)) (node (lf 10846928735012546469922) (lf 5167980613) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 630813) (lf 128655343566906) (lf 630813) (lf 630813)) (lf 11879702695) (lf 7315497029) (lf 59930565173291)) (node (lf 119309428007061) (lf 4362543145) (lf 50583441129492) (lf 140203773452463)) (node (lf 14966579351) (lf 106115691405471) (lf 53332555816989) (lf 1153061708313116862)) (node (lf 1035927981531652258) (lf 12027736550504854511682) (lf 141302345490649) (lf 3227973))) (node (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 7449731147) (lf 7584194667)) (node (lf 120409073885339) (lf 4501284810151336230954) (lf 1777753) (lf 132507192107217)) (node (lf 123705863938201) (lf 9371806279240076607646) (lf 121510666272924) (lf 3326211)) (node (lf 1400875) (lf 1646665) (lf 7181459491) (lf 3318163))) (node (node (node (lf 10470203538) (lf 139653412798566) (lf 10470203538) (lf 10470203538)) (lf 1080969475564880040) (lf 53331750412361) (lf 69826572574827)) (node (lf 6241361941) (lf 4094124077) (lf 6510288921) (lf 811091)) (node (lf 95119098552483) (lf 9445602264933595545760) (lf 69825364451359) (lf 3178773)) (node (lf 1417261) (lf 8560262138234951729288) (lf 131407143297191) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 981897982156300482) (lf 132506789404841)) (node (lf 118209782210711) (lf 104465954168998) (lf 1080987069898670284) (lf 132507192090799)) (node (lf 6375596059) (lf 69823350956063) (lf 122610379350171) (lf 69827243532351)) (node (lf 100616656707747) (lf 13758963909) (lf 140202699579551) (lf 3260715))) (node (node (node (lf 1679533) (lf 117660629778496) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 14832738507) (lf 4058770143806306730026)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 1761367) (lf 9372026984762365821102)) (node (lf 35736342749209) (lf 140200686117047) (lf 6241869853) (lf 141304358904001)) (node (lf 3837174995301750325284) (lf 118211393167559) (lf 123709890896033) (lf 3227975))) (node (node (node (lf 3025491222364862709779) (lf 131955757547606) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11216124835161333661736) (lf 14027448523) (lf 7584194605)) (node (lf 120409073868947) (lf 105016045559979) (lf 6510288983) (lf 141303419347177)) (node (lf 1008911880453079196) (lf 292768064666533920) (lf 53332690034767) (lf 3178765)) (node (lf 102816082665643) (lf 3837319124235667931144) (lf 1941669) (lf 3342701))) (node (node (lf 47830433718291) (lf 3959840803) (lf 62127843418185) (lf 62129856897103)) (node (lf 12684861595) (lf 11658630518499585654812) (lf 119311441666201) (lf 1040507)) (node (lf 94569275629730) (lf 1597507) (lf 105785658228184424664121374) (lf 3326229)) (node (lf 4094042157) (lf 50032947060803) (lf 127558852591782) (lf 117659019165736)))) (node (node (node (node (lf 40134926082057) (lf 128655075131446) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 5436448843) (lf 15638012073)) (node (lf 18143619768341) (lf 104465886920854) (lf 680003) (lf 140203907735759)) (node (lf 10805829787) (lf 69823216705583) (lf 999920078253801626) (lf 69827176415294)) (node (lf 127005875314855) (lf 56629748359235) (lf 53332690051153) (lf 3309873))) (node (node (node (lf 148439304618014) (lf 128655746220096) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 14832738501) (lf 131407546245323)) (node (lf 32437539397651) (lf 105565532897432) (lf 396364601467912214) (lf 62129856946257)) (node (lf 53330676293657) (lf 105015911309471) (lf 6510321741) (lf 141304291786944)) (node (lf 128104984289447) (lf 127007486173379) (lf 9445746397716005191840) (lf 3244363))) (node (node (node (lf 84672462880915) (lf 131956025983066) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 13893198023) (lf 132507057873069)) (node (lf 1286173) (lf 104466222637210) (lf 5973401625) (lf 9445818464107210014896)) (node (lf 2886000675) (lf 106115691323553) (lf 69825498701911) (lf 3293453)) (node (lf 129205167038635) (lf 119310502125765) (lf 1892455) (lf 3252619))) (node (node (lf 47832446984211) (lf 34638441930775) (lf 12396716465226540220488) (lf 69826438324327)) (node (lf 14832378013) (lf 105565801365660) (lf 119311374549144) (lf 8523833451)) (node (lf 56627600613411) (lf 6644392003) (lf 123710025195679) (lf 3195163)) (node (lf 7315365933) (lf 12175256455500821782594) (lf 7584161895) (lf 1523770)))) (node (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 5436448837) (lf 61030211084387)) (node (lf 3246879176145877762056) (lf 4362543159) (lf 5839151123) (lf 131407411994799)) (node (lf 10671579287) (lf 96111964126363120197550110) (lf 1810525) (lf 140203773386943)) (node (lf 127005875364007) (lf 56630687883331) (lf 436900847076180048) (lf 3277119))) (node (node (node (lf 13825851550) (lf 126457259802696) (lf 13825851550) (lf 13825851550)) (lf 62125695688745) (lf 5436465223) (lf 130857723322538)) (node (lf 10404368998033204142098) (lf 34638710399027) (lf 122060287959190) (lf 508967238281003056)) (node (lf 106113677910169) (lf 140200551833775) (lf 123709890977997) (lf 3187075)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 7181492323) (lf 3342673))) (node (node (node (lf 1946361877) (lf 131956428636256) (lf 1946361877) (lf 1946361877)) (lf 132504104607913) (lf 16040714439) (lf 16175177901)) (node (lf 2214830101) (lf 1548349) (lf 5973286937) (lf 9445818463007429755056)) (node (lf 11476967587) (lf 141300197728417) (lf 52232909938767) (lf 3244303)) (node (lf 129205167022243) (lf 119310502125705) (lf 495453140528414758) (lf 100065759117336))) (node (node (lf 87421443301523) (lf 34638307581975) (lf 123709085573321) (lf 69826438324271)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 51133398278219) (lf 8255266875)) (node (lf 30239724199971) (lf 111063963566275) (lf 140202833862863) (lf 3211553)) (node (lf 15906218155) (lf 129206509478091) (lf 7584161865) (lf 1785946))))) (node (node (node (node (node (lf 548899) (lf 2080894) (lf 548899) (lf 548899)) (lf 15906218149) (lf 129206509461699) (lf 15638257865)) (node (lf 118209782161559) (lf 279253416822489110) (lf 132506252353737) (lf 132507192090855)) (node (lf 6375612447) (lf 35738356211743) (lf 4501419935184131276826) (lf 8188035132)) (node (lf 10847144907794660253730) (lf 1459208065542299714) (lf 140202699612367) (lf 3227943))) (node (node (node (lf 147339658756124) (lf 131953878499386) (lf 147339658756124) (lf 147339658756124)) (lf 12819243183) (lf 7315628109) (lf 61030076801067)) (node (lf 6789122479188201341064) (lf 4362543129) (lf 48384015106068) (lf 9372026984762366017742)) (node (lf 14966841503) (lf 140200686117051) (lf 6241869901) (lf 1153061708313116862)) (node (lf 1384489) (lf 113812943986883) (lf 141302345490641) (lf 3342661))) (node (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 6375989319) (lf 7315742797)) (node (lf 102815008776339) (lf 4501284810151336230938) (lf 6510288983) (lf 132507192107185)) (node (lf 123708011454621) (lf 1581121) (lf 123160135041180) (lf 3350935)) (node (lf 58827831894059) (lf 44535120453701) (lf 1941737) (lf 3342687))) (node (node (node (lf 10470228117) (lf 131957099724906) (lf 10470228117) (lf 10470228117)) (lf 3959873587) (lf 62127843434569) (lf 62129856929871)) (node (lf 6241624093) (lf 4094124061) (lf 5973286937) (lf 811059)) (node (lf 11342749859) (lf 9445602264933595480224) (lf 69825364418639) (lf 3195157)) (node (lf 4094009387) (lf 8560262142083443769480) (lf 130857454854342) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 117659958689846) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 1053955576194228418) (lf 128108608430249)) (node (lf 819742003801809042) (lf 104465954168982) (lf 1080987069898670280) (lf 140203907735783)) (node (lf 4228112407) (lf 34638576148527) (lf 121510733373595) (lf 69826438225983)) (node (lf 127004935774371) (lf 112163609419970) (lf 8265145767599913156766) (lf 3309867))) (node (node (node (lf 13691617436) (lf 119859653066816) (lf 13691617436) (lf 13691617436)) (lf 16040452267) (lf 15906480331) (lf 4501501009324950503466)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 52232641372183) (lf 9372026984762097385646)) (node (lf 53328528793625) (lf 140200686117039) (lf 6510321741) (lf 141304358772929)) (node (lf 3837174995301750325256) (lf 127007486189767) (lf 141302345474209) (lf 3342663))) (node (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 14027448519) (lf 13429734148749316948012)) (node (lf 837756402579759250) (lf 103916399583387) (lf 53332287348761) (lf 141303419347121)) (node (lf 1008911880453079192) (lf 292768064398032928) (lf 69825498701915) (lf 3195149)) (node (lf 129204361732267) (lf 3837319128084159971336) (lf 15906414757) (lf 3162479))) (node (node (lf 30238650343447) (lf 3959840787) (lf 62128917192781) (lf 62129856897071)) (node (lf 14832345243) (lf 106115557187757) (lf 123709622395033) (lf 1007723)) (node (lf 1368103) (lf 4765294659) (lf 123710025195735) (lf 3227927)) (node (lf 7315267629) (lf 58829979623499) (lf 1071984270166769830) (lf 123156577386536)))) (node (node (node (node (lf 145138219417609) (lf 131953610063926) (lf 145138219417609) (lf 145138219417609)) (lf 3154468903) (lf 5167996997) (lf 132506789159081)) (node (lf 18143619751945) (lf 1515577) (lf 679955) (lf 140203907735727)) (node (lf 10805829783) (lf 69823216705567) (lf 122060556427418) (lf 69826371108926)) (node (lf 100617059360931) (lf 47834058006599) (lf 53332690051105) (lf 3178813))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 15906611405) (lf 130307900137643)) (node (lf 32437673615379) (lf 101717040758936) (lf 423386749323493398) (lf 62129856946225)) (node (lf 10625612834976808796184) (lf 140200551866551) (lf 6510321693) (lf 141304291655872)) (node (lf 128105521160359) (lf 127008023044291) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 1220629) (lf 139652607492186) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 14966972619) (lf 15906726093)) (node (lf 2214830107) (lf 855787295844155546) (lf 794713) (lf 8892402629997261095088)) (node (lf 3422871587) (lf 141300197744817) (lf 53332690001951) (lf 3326221)) (node (lf 102816082649251) (lf 119311039013063) (lf 56631493189671) (lf 3187075))) (node (node (lf 47832447049751) (lf 34638307680295) (lf 12396716473473078771788) (lf 61030076833871)) (node (lf 12684861589) (lf 103916332482716) (lf 123159866572952) (lf 8523833435)) (node (lf 30239724216359) (lf 13356277955) (lf 123710025162959) (lf 3244315)) (node (lf 11879686315) (lf 12175328513094859710530) (lf 62129454243913) (lf 1572928)))) (node (node (node (node (lf 11275534473) (lf 119859250413626) (lf 11275534473) (lf 11275534473)) (lf 7449468967) (lf 6241787981) (lf 67627415085163)) (node (lf 119307817394327) (lf 3825655849) (lf 6107586627) (lf 140203773485263)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 6510321755) (lf 140754603065566)) (node (lf 819750800968704162) (lf 56630687948871) (lf 436900847076180000) (lf 3350935))) (node (node (node (lf 1204243) (lf 128656283091016) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 6376005711) (lf 129758144315562)) (node (lf 102815008792731) (lf 34638710399019) (lf 118761685827734) (lf 508967238012370992)) (node (lf 123705863954585) (lf 140200551833759) (lf 123709890977949) (lf 3195139)) (node (lf 8560118005452542083208) (lf 1035945575462789314) (lf 6913024067) (lf 3162463))) (node (node (node (lf 1243008891927830546) (lf 139653010145376) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 864788446912544936) (lf 16040845519) (lf 1080994218401956012)) (node (lf 4093911069) (lf 35738222026797) (lf 729113) (lf 1007715)) (node (lf 11476983971) (lf 141300197695649) (lf 69825364451415) (lf 3260687)) (node (lf 837765199746654370) (lf 8560262142083443769540) (lf 468430992672604198) (lf 102264782405656))) (node (node (lf 100615582834835) (lf 279253966913945638) (lf 132506252353743) (lf 69826438291535)) (node (lf 1302559) (lf 35738356244527) (lf 51133398278171) (lf 8255135803)) (node (lf 56628003266595) (lf 1613893) (lf 140202833862815) (lf 3277089)) (node (lf 11879686309) (lf 120410282221763) (lf 7584161833) (lf 1835104))))) (node (node (node (node (node (lf 141841429446674) (lf 102266795671606) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 129207314800843) (lf 15638257833)) (node (lf 118208171532435) (lf 101717107859607) (lf 1008921229322191048) (lf 140203907735787)) (node (lf 2080595991) (lf 69823350956087) (lf 4501428942383386017818) (lf 7248511036)) (node (lf 10847144912193109418018) (lf 13490495683) (lf 140202699612319) (lf 3309863))) (node (node (node (lf 1417373) (lf 139650460008506) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 14027432139) (lf 4501501009324950700106)) (node (lf 7969714099905612644488) (lf 3825541145) (lf 50583038361620) (lf 9372026984762366017710)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 761947) (lf 140203706269886)) (node (lf 26940786663433) (lf 118210990497987) (lf 141302345474265) (lf 3162439))) (node (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 11215908654132681343016) (lf 7449731143) (lf 7315742765)) (node (lf 120407194820755) (lf 4501275802401721630746) (lf 729175) (lf 141303419363561)) (node (lf 123708011454617) (lf 35738356260897) (lf 1826911) (lf 3178761)) (node (lf 10994520702001000833058) (lf 48933166964805) (lf 1908933) (lf 3178861))) (node (node (node (lf 1237015) (lf 139653681234026) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 62128917192783) (lf 62129856929839)) (node (lf 10805813403) (lf 4362575917) (lf 123709622509769) (lf 679987)) (node (lf 11611185315) (lf 9445602264933327044768) (lf 69825364418591) (lf 3227925)) (node (lf 7315234859) (lf 8560262142083443753096) (lf 130857454854310) (lf 1376296)))) (node (node (node (node (lf 13020446866) (lf 123157516910646) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 1053962173398221003) (lf 16175145161)) (node (lf 963857191877664914) (lf 101167352037526) (lf 712787) (lf 132507192058063)) (node (lf 6375596055) (lf 34638576148511) (lf 122610245001371) (lf 69827176546398)) (node (lf 100617059377319) (lf 1630279) (lf 9371954918370892693662) (lf 3178801))) (node (node (node (lf 385055) (lf 123158187999296) (lf 385055) (lf 385055)) (lf 12819226791) (lf 14832771277) (lf 4501492001575335968810)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 423386749323591750) (lf 9372022478413690945710)) (node (lf 53330676293663) (lf 140200686117023) (lf 794717) (lf 141303419248833)) (node (lf 3837174995301750308872) (lf 127008023060679) (lf 9445746397716005191888) (lf 3162443))) (node (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 14966989007) (lf 16175177963)) (node (lf 981871590655615122) (lf 105015911211163) (lf 5973401673) (lf 141303419314353)) (node (lf 1335331) (lf 292766964886405152) (lf 53332690034719) (lf 3244301)) (node (lf 102815948431523) (lf 3837319128084159954952) (lf 1613989) (lf 3285391))) (node (node (lf 47830836387863) (lf 1499191) (lf 62128917192777) (lf 69826572574799)) (node (lf 10805813397) (lf 106115557187741) (lf 123159866687688) (lf 1007707)) (node (lf 25841275035683) (lf 5033730115) (lf 123710025195727) (lf 3277079)) (node (lf 4094009381) (lf 58829979639883) (lf 130857387475110) (lf 128654135607336)))) (node (node (node (node (lf 145140366901257) (lf 105565599039546) (lf 145140366901257) (lf 145140366901257)) (lf 4228243499) (lf 6241755211) (lf 1080992019110232232)) (node (lf 3246879172297385738248) (lf 35737953558569) (lf 6107619411) (lf 140203773485287)) (node (lf 12819112095) (lf 69823216672815) (lf 120960977551514) (lf 141304358887615)) (node (lf 127005338427555) (lf 56630151028807) (lf 53332690018385) (lf 3195197))) (node (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 8707854109071898132676) (lf 131407411765419)) (node (lf 50031738740763) (lf 105565532782744) (lf 122609976533143) (lf 62129722695761)) (node (lf 10625756950164884652056) (lf 140200551866543) (lf 761933) (lf 141303352131776)) (node (lf 101716705222821) (lf 127008023109831) (lf 9445746397715736690848) (lf 3178833))) (node (node (node (lf 1677893651) (lf 126458870415456) (lf 1677893651) (lf 1677893651)) (lf 132503030833321) (lf 16040714443) (lf 15906726061)) (node (lf 4093878299) (lf 103366643761306) (lf 6510288921) (lf 9445818464107209818288)) (node (lf 6644097059) (lf 141300197744801) (lf 69825498701903) (lf 3162383)) (node (lf 129204361715875) (lf 114912455614601) (lf 61029808136231) (lf 3219847))) (node (node (lf 10256632915856673923090) (lf 34638307680279) (lf 114912858317001) (lf 61030076833839)) (node (lf 14832345237) (lf 105565801250972) (lf 1794139) (lf 8523833403)) (node (lf 56628003282983) (lf 13624713411) (lf 140202833862871) (lf 3277083)) (node (lf 11611234469) (lf 113813212455107) (lf 7047274569) (lf 1638472)))) (node (node (node (node (lf 13423018121) (lf 123157785346106) (lf 13423018121) (lf 13423018121)) (lf 7449600047) (lf 7315529805) (lf 61030211084363)) (node (lf 119307280507017) (lf 3825655833) (lf 6107586579) (lf 140203773485231)) (node (lf 14966579355) (lf 106115691405495) (lf 53332555817037) (lf 140754603065534)) (node (lf 1035923583082487970) (lf 12027664488512367419458) (lf 436900846807679008) (lf 3178821))) (node (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 7449747535) (lf 130857655943338)) (node (lf 120407194837147) (lf 33539064487979) (lf 999917878962077846) (lf 508966138500743216)) (node (lf 123708011454623) (lf 7084410014100092207262) (lf 123160135155916) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1035945575865450695) (lf 6913024035) (lf 3211615))) (node (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 1080961229026328744) (lf 8781650092566125297862) (lf 1957999)) (node (lf 6241394717) (lf 35738222026781) (lf 6510288969) (lf 1007699)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 52232909938719) (lf 3293455)) (node (lf 1053937981860438178) (lf 7969930299079227113608) (lf 495453140528185382) (lf 105563317338136))) (node (node (lf 118207768879251) (lf 279253966913945622) (lf 123709085556937) (lf 69826438291503)) (node (lf 2214846491) (lf 35738356244511) (lf 4501428942933745877066) (lf 7315628093)) (node (lf 56628540137507) (lf 4899512387) (lf 122610245099727) (lf 3195173)) (node (lf 12685025453) (lf 129206375243971) (lf 62129453998121) (lf 1884262))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a450ac6eb0e21284e00d83e49423101c22f4a0f875e1302506c22d05a1282e00d80ae941305a40e04a07889a1792502c38706f5280e08f82d28ca31944329802c8eaf1d5c0194a0183f6077a4e7c399139d25c61cc897093ff1a1c38f49fd843e087413e49fb863227e62ac871293ef114c31c4753804a1f0c3a949f58aba125c25749f381ee16c24f8c6ed13df190c38149ed828a0d924f5c6eb0e051e6e3cd80328e7b1cf400349e9871e1c3c4f3c54709811e46290892e8e7f091c012873f0f211e8e3e987a28f431f5c3d0404f809e03a403149e5803602924f1c15d05a1274e37789d293c31a5c39349df8cbe1c9a4eec17f0b7e176a4edc6730e1d22264448032931b15344c649d983b60b424ebc5810e4d052608980e70291273e4e785d893ab0b6c38149d38a421c024e8c40506f5273e37184b2939b1cbc24286d893970e1c1f0497792ee1c3a44dc2d905a203ac44d49c98a4225ba476c65b11d91e9e3ea87a6938f064c14549c584ca0c4416249c383320a4a4e0c399096926fe29a870501ba16724dec3191377159c38944d180e2134425949b98772113422d86d4936f0ccc45649b588de19842fa86430d7126ce262895893630ca44d7c081051926b641182e1106526ae218848693530bec13e49a78d2a0cdc38f49a584a21a5436c49a3867a1c824d0c12109811d5e3ea8756933f0ddc206499d8e4e1c7419287368f9b1f543e6499b806601dc3ae87cf0edd252e375894a93331bac3804997848a1afa4a7c00b00a2253a4cac6f30e21264e00583b5011a13024c8c6970e39263e157835e931b1bd4387496b899225aa4c5c18d0bcd26261c784ae930f0e6423783c8930b0c0438849838cd21c3a4c0c60f0db525fe13d85de92fb09fc454827c8eb71d6c019497b873212ca497c6ed125d25e624b896092ef1b7c258497580ce12c2464c6f1119125ce33089718b7617624b7c46f09be166a4b2c3470b39255e379895691670e7c459803289af135c4b2496d82f2176a4b5c46f0b3525a604282ab0159259e04280ac92cb04cc2ce4963848a06b24b0c0710961257e12286ba92bb197c36a495b8a3616d24acc48f0941255e331870e92ab123c251474b804a0fcc179874a92a706642f74951833217aa4a7c40d0a31253633985d89297154c387494984ca09fa4a3c46f0d71251623786be928719cc2ed494189321ce249fc2fb04fd1cf63eb873c927b04c43acc759006524ee1c784b2927318c4314841907e524de379867311fd24d60b685da926718342f249318e960092497c6430e011cee0c9891e8e731cec39c492d85f20b6c1b2492b873212ba3d7c0330d021d7c3e187d085e71f543d742f185e6009c17849298dd61c12475c48311d5249e1548925832606fa491c1970bd5248634881970bcd247e154828a920f0edc483491d88660e3248cc3b51232179426086910d1e246e045803a923300341da85e50bd61a440ce49178d221b6248ac01301350f5625d83d50981244e1d8837a8e4b0cb434a8724922313b42db490f875a1792486c6f511f9242e0c5828e9213064c14749078d1e1792482c3af0979240e1c785ee92030c4447148ff860e1c4247ec3070e250c6e019831b0f371d743e7879a91f705b42ef47978fae1e5a47cc5bb0be623de1cc85d8887f10f421f47bd8faa1ef23b0c7c50e8b00cc3a2876091eb11bc2cf48f386ea0eea478c67d0e1d23be06582d891db196401648eb8cb21b6a474c31f0519239e0c985e691cb0cd416948e38aa61c4a470c58911bf1a8438e48dd875e179246dc22f007510fe21f870e91b315b425d48d78aee1c8246ac3af097d234e33985e08ee31f543b848d18e26112438847738fae1dca467c4af088e1c3a466c66f0e1d232e12d836691930b8438248c78afe101c28c48c58a8e12ea461c5830981230632f85e6917f102428c48bd871e130245dc6690e2122e62c084c08f0b1f4c3c248b7873a12bc22485d8916b0ebc2f548b38eb61eae3e987aa916316ec374455b892e156c1ce84ae8f171ddc3e7878a915b116c45648af83b618fa456c2330075224e44986ed10b122ae3308856915301d403988a782fe060443dc87b000d225619c858b0e4d224e44a889303b2076c0e986eb0dde21744278409080e1004007803b005a229c065833901f20b4a453c895112607640ed86eb0dde217442784091132229600788a381961452450c07104fd225e0bc827c912b225c44a889303b2074c377884f0192030c44c8891005a144444fc4350c71225644f85191129227e44981d9112a225c44cc5870b0a00ea449c6eb10ba2264448863f11261bbc42784070076227619b82d891331bac42e889306720b62449c89901d622540648893113718ec31f8207085a00b244cc89501920b4444c863f080e00ec375889a91271bac449489b866e217244cc11d046600ec34e88978dd6217244ac6ef109d224e42e88918d3e223e34e803a8eb31d643a6c0250e7f1cfc3a6488d8cc2176a39cc739000d222e00380250e721f543a548898eae1f543db4887880e22162c2851091070c443884881875e12e243fc3a508060dea43ec2cf0a2921ee019873d0fae1d6243cc759006521de1bb863890eb064c2f548738ffe17cc401487190e2211426f883690e3132c267883890df1fc4436c29b0fe921ae26a84c71089) (q (ReplayFast.packedGroup 6 0x1bdc3fe8afd160313543fe4aff8c8e1c0a57ec9bf0a5e0352150c2a115f704cc1a6421989aa099413f8a99092a00fc022821909452bde0428af715f30edc2604af78556061c530c32914c12bd617c831114e21fc24a4c6f70e26238c2a389490ff12bce0bc8a4e82e716fc0b985da95e31d243a74aef8b3604142d04aed88da108c35c4aeb87222b92574c21103592b9e32486b89313123c4c44ae5893212ba571c2410c961aea570c48f095d2b7e096875895bb11342454adb80820b2256bcad70a212b663aa81c8826b16742cd8101026a11b452c496b899211bc4b580df0b3d240e0b6890295af047c28b4ad5826a1d443be4ad3833617ba568c50307d218e2567c19505150f3e00983a3879a0e8c1e748dd8c0a237210cc2c9058a079410c852d10f12b360e1863a800b0ae4518800510092b2e171870303ce0b0a532c67114c92b2618a831310f1299e1328a6694c30c9c01d40d58e260c4c18a87050e02166c54b82e3083e1d62002c7fd000a1fec06a84d50922153429784a300b629843e8c2e30e0903562a6871306020c4c18a84d501a9001600287fd0fce217415182a70fa21f643fe84d50a5e238c38887130ff2197c2a38559010a12ec26084eb0e0a1c0417182e50c8229ec33f867b0ce21ffc4008803076e180c36886391583109c24347d186260c5426a86818a5e1c1438082e305ca29ea002c0050fcd02561708133069500163fe852f09aa1c1438088c9152e0b6c17182e50c821fd456488e30e221c4c3fc865f0ab22b2c000867f0cf619c43ff88011006180c31c86d1120e2374560400189aa14bc43c875700662ac43a6878f0fa2000400286490c8a107c21182490d02168425485f914f20252565c52f0e02135454b870505b60b8c17288c90fea2b2438985590e22197c53d820b0cfe19ec10e86710ffe20044018acb149e1fc2565c6410572180c2f381990c761b4c0fa81dc94f72a5c3ab8ac30ef2107c53d4ac98c82135429782b905f20c5418988790e9a0e043248645083e108c40188010b361684250870d02521b8c24a8aa906ca053c12c825303ba18ec34287ff0bf229e42ed4107820e011405d4ac7821a040c04c44b58222154443c4077896a12bc0248076958b00fc24d84b095871d34561887888c7118c2cf4ac38aae2a5c21f853314b6167a560c401090d2afe24d804509612af63b889308c4b18940e448cf8aca233a55dc56511e12a5e2ab8a96955f1d5c55788789573200c33487fe956f20043318802956b04cc3ec4ab38c1223724a4c4eb0976019c04289490fe12ac626a875710f214b45588aa909452ac602d8057155f24c41c0873c955b0ebc2f74aab8c1e1b4a554c493092a1cf2553c75710f21d6c3a089310a5a0e02552c15d03b92a8e247884c95430214482c4eb12092a7e1db803a953b02c428a4a9b842608740d5438189260e042504a9984fe27f43b68078952f10fc2cd478b81761e2c0e44a95891e12c2549c0130359025604a81ac9523004c1e74a8f840605aa546c5bd151716fc43d4a618922128428084ff0e261c3c05b841508862982544c6850bc914b6298852d0e992a1e3348882950b124c24a873894ef14b453b4a8388de13842cd449f893e1d021e3c3010e250e8e1b683a2878b0f1c1e2859a9503021425d4a7f8b8229f624e86e894f704d42d04a7982ee05cc43d451f8a3e29de234859a94eb04a41b24a73848a0d22538c2ab030f02141464151835e06b40a8818694df05e44a14a6d90ca11bc41e4a6b85e624c2534c38500ba1dac3d24a67862209fa532c23b0d79298e18a8a6186261d6252fc067051929763b3874e800f0e1400387a494ab295405c47758e821dd23b6c76d0eb5296e09a8a598e861df252bc7fb0a921fe206ac4910a3a166c2ce843f0ea21df409a80d50a0129563b9887894a7125c2584a518fea0a8c3f3485d8fce0a743f8485590aa2174427855d108921762a685531085215642e884d0a922152527c26504f9113e227845907c9293617d82e10691292e0ed889a949311b42338758948f208c41982fb058929161538013035d290e116823102bd29060ed86510c7528fe3288638947b18242f24a3b8de21bb441149438b76250a51cca35102a255c4094a378cc2189a51ac3110e2528ce36386cb0c7128c637886eb104d1f9651884df09ca1f92518c83909c61f82455c8ab10b12706044828c8faf1bbc378881c8fab07d431d47d3805203323cec15b0f391f3e17d829706911f26204837a8f8718e40fd863e8f6304cc150834e8f3b07dc0b5478984ca0bec14b8896804b1e7401240078f3a001a3b5c79d0ed500ce3e180328ea31f3c3a847438f9e1d0a3a0c7d30e811e063e987808edb1f4c3b647678fa61d9a3a4c7d30e911dfe3eb87c88ecb1f5c3d8475f8fae1dfa3aec7d70ec91d563ea878880671d7c01947518eba00ca012c75500491d3e3a780248e871d4401240078e86001a3a0c741000d17b614f85ec9363133c4e049018dee240247cc66111f1234e2dd88d2933f0aac4d847258e561c92441c6f7110524ee214899e8bdb134c038828304fe05b4373893b0bd928be2698960945b03e42a28a2b80560bda514c01b0159289e2038510944b0edc2f74a238c221b62510c4070c71287e22e844f0db1287636984510db5286e17c8a149433101c34c8638942f) (ReplayFast.packedGroup 6 0x155c4664c4989d60f9a3e7c2e10f9d311e2ab88f0988b07bc0f581aa918305b44604c4383b618ea620c18b051530fe0048062987b01b404c4c3b8656247a61cc52f133130de212841f0b41118e2ab8462921b15344864c3586f20eea619c6710d7930c606f834a985f125c2ae892a985b14ac294874c98571c4c08684b09853197c50d4c2785d214e43824c258a6e0e0c2504bdd847a2f72611c64b04861aea610c4ff0e020fa43208638983f0cac3904c1d8ce20c5c50a4c1b8e8a1f142b5400585ce001260cc1eb0d75305e1848c158cfe2852609c6410e0530463758c00981f1bc4606c2e10e05302e1738348887b10f422486b898130c1c4504c078812144243ac60710e930160f68348836b0a4c0da828c8c3f13fc30f870e9807133c4954c018a4e1c025ffc52f125d2ff606585169763278c0ce423b898e2ec20b7c23b02de06b25bccb790cde1b7c387437587ca0dd41f34bfb80661e1c0c14bf98caa0e245fbc63908b60dea5fac25b0da52fce0ed863c97e308443bf4a558e021c1432482e51261141e2c180c70a29127e21a80f90059127624e849e8213141c27f810901b229525f7c60b17db06442f34beb865e1c822cac7050b2a0d2a5f4c71111a2040c10988788b73121439785b897cf2e4c133874097cb00945f1c7cb0c992f8609885310b392f7e330880095e7211c579881a97bb090c3ac4ae586da2b925edc65f0c4d2f6607c80ed05a92f5e37a855d0e1d2f56214840a97a703ac0664bd183ee07725e7c0ef06c92c6e21e8b1a979b054c0c24bcb890a18241f04bc9896611142584b4f8d362d3a5e3c6970e3d2f1608d808e978715744ab46c38d8616d23cdc60b11cd0c763cd831c952b01bc2af8a949783082c0cf4b7d833e08c45be46cf86c60d7c3678730977b125c5de4bbf88c20f825dec55d09612eee3a3801497730c2c3ac4bb78dea15743894bb5892e15242584bb38a5e25625d8c48f09652ebe22e8638975b1a742c287268207040c08287129757178c2604ba9844a09825d3c7270d8e1c825d2c2ab010a23a25d1c08509d223625d0c3350e4d2e7e14982ab011d2e760b6829297371bc43814b998dda1c125cbc28b0526021415b4b958436083c1a44b9384d212543744b918266135c2d0843d08e5222e1bf888a971f149c3778704971b124429384a2971711bc35e4b89866e0b420f4c1e906912e1e16d82d2970b1a1c39b4b3d814e2cf425d4b838c16179a5c0c1d905b12bc6578801496ff11142ec4b7d845218ea44ec1d911392dee03a827e96f315941ca84ae96ef1c4c468876096eb146c3824b738cf21d5a5b8c31904fe043c3894b6f808202e25b6c31900da09fa5b5c5370e012da61b783f296cf01d425847998e861e6417546818de21a025b2c5bb0dda1ba25b1c3250e4127e637b831513f12d861a680dd06912d7e20d841d12b12d765ad834b01be036c4aa4b5b81ca03844aa4b5989d612ea5abc56511992d56127823496a7063c193829096a30c5c4fe8710969f076431d4b4d860e09f24c2c6f713092d2e3428ab29693051c1b34b47825202925a2c6690d751f3e12287ce9687123c4954add87c62b741f34b418236145259fc11d067d2cf608c814a9677195c32a802c967305e42de8281166f01cc3a04b3587360e7443d437586ea0f02599c2d303f20b6210ac21502a6071a598c2450bfa1af2597c7030e020ba4173841d14ed2cb619a82d096571bc4449881e96531454593c51901f210ac0164b258e9a2c72591c6e904fe09f42de806900da229a590c72d11ad2c7e08d808c963b111458dc11110f1126613f821b05010e4624c839109652c66309801b07c522362dd888c8ac315844784b178d0a179a58ac35911d52c4e2b0870e9623120c2dc4b0f89221402586c2590dad2c2e2638a94960f14e429b8a62960b14a42958a6295ef1dc40834af5898e2b8256fc44b09111d863b0856895630de422983b895071bdc189877e94f70e0c1e44969828e13a44b440178e8e005a53bc471004a1eea4a4c3830a4a128203bc4cf00ed220622283cc8fa3139c44044e18bb21b8c25743cf89c20f3a3bfc6710e211a060a88249126214cc3248700849314d41728704843311bc2708a8314ee167c29a8ade82a30b8c002c64b0e05000640286f70ffa1f9c00287350e620d1435887d115ea151c2ac85570aa61fe400087f70e2205443f8885d04ca293c4fe8acb02e221e43ab878f049208643af860102c229120a8c4df0aa61fe42ab85590a8e0d1437b81510ce619fc43c87570efe1e3c12486810c02137c1538013035a175c1e583cd0836164c382870105c619320a8c26f068a1ffc0a88af70fb1054630082a700260544109821d035905463ab875b0f1e1e14124815080031bdc3fe87e70e2200043f8885d04ca293c4fe8949159605c455887d880030d1437b87e7160a1ffc33f852f0e0a1c0417182e50002135453d4001854e000257ec65f14292bd63e88ac98dee1c4a3e8c6b1068a1bdc3fe87e7062a0c4418987f115fa151c2ab85530e1a2b243ab875b0ff21d7c3c78785160e2bd43ec82a70fa21fdc0098249148a05440b9816105c607c43814249849207b4584c2e30e051f463f38b07160a1ffc0b9852f0fa22ac2582c60916092c1e3f385f10c0217e43fb87ff160b0ebc48c895109822c0e044800e95fb))) (q (ReplayFast.packedGroup 6 0x42c2a384d10b121fe42c287fb092e15ec43584fd10021be43fe82f90fea1df43f983350fe21c6c43684af0a5e2f844d984a30c8e19141b68931007e1d3a3bec10b09a216143fd874985c22e3a38dc10b09a216143fd857b13a61ff22f6c975051d13f608584d108aa1c6c31c85850ff615ec27dc7fd0c82274a268c10b0e360494652803b0fea08ac19b87f309a2200431d8641181d1346085812500760cdc3f986fb02f61fc41328ca50fea0be41708c0f0586188c64a86e882f70cf419d803a821705ec401810b066a0cf4195833b0fe600ec3fa8c0f1192190c28d8801110e0fc629387fa821705ec40182f90fe20fc426884fb09fa1fcc19c8337064a00ec3fa87810fe6267440185ed125e200408586ef0ff6221c203853d167618e2085c92f10021fcc61387010c82192431c863b0e860fa4203840503b61ddc3fd800f0922141427f803d021602e22f6c7ff1006146c29387fb0a22221c1f4880117be1bb432185bb0c4d13f627d84d10ffe1fc41f8871d02f6200c17c826502a20364527827f0fea0604396832f065a1ff401d87cd0d02092421c8757021e01b4297813489f713443ff87f107e21c740bd880305f221b414f872d065e0c9419687d90ffa00ec3f9868108721bc413281510a5e13f449787010ff2200432089f709f513f637886810a5e123c62d892f0e021ba440086410b7a16fc31d873903862b6a27dc75504ca1bc425c84c109d6019c3fb8285136a14bc0c0817f039225bc3ab810b059113463f883f10e3a05ec40182f909a21cb41978325065a1ff401d87f30f9a1a0412484fb02a213f442e829d053e1a0c1c783ad0fee11bc2f646838c0e17922f6ca7b15e20f3227ec26509f610e4527827f02da17bc1c783b7075a1fe43fb88a100ea11bc53d8757079a1d3c0ba8749002913463f883f10e3a05ec40182f90e6e1fd4436859101b21fcc19c8337007613ec27e8683071e0edc3fc84cf0f0229ec5ae8abd0e8609143be834d099e13442f6848f026e01d42594a7b88d629ea55ec7e7099e1d3c3a486070bce17b40b6801504fa0f2c52cc6e106fe2f9a3c0c2e704860d22268c4cf0c0e1f9c2478c2516ba091425984d1069a0d2403a813705ce2962341c8030bca17bc0b6827d05061b84373826700ce13043fc84cf000a181c3f38c27184a09143a781ab0f02058227ec7f7075a18142f244fb8be217ec2f283ad0fed0fc60bd88030cbe08cc1f8832f064a00ec3f9869d0d42115c378826510021ffc2dd864316ca24bc31384fb0a363222209c1470b6d0fc60bd886d0fea08cc32f880305f203643f9833900761a7435088010ffe21cc3768643125e16ec2ed8c230e061ae4314862701ca104c10a87551261036637882e104ca23246078151149e0b14161842501b2190c4988b9502a62b620bdc2f902f608cc343868d0d2620043ff803b0dda0cbc19c833d0fea1fcc3f882e104ca21b45b288c9181e2b2c162827f084a036449884fd15ed05ee17c871d0e521cac3fe87f502f60ce419e83f082f71c74394872b0d0605ec01d47cd8ffa130c271886b09be12ec3ec84b90fee020c1d5803a8d071fd43fe82f906760cdc1f8c7f10fe6099417086f111920b1428d8521016232720bdc4390e3a1cac3fa87290ffa1ac438482f909aa14bc46487f3066a1fc44368abd10021bb461387050e0207cc32289310e9e1d343b882f30f9a1ee41f88b910dc61b9c2498a8504fa0fcc0bd815302fe1a0c3184b918ece135425084a3007e000c1bf8b9100b900fe5f3827d04fe1ba401f81570e710fc63768491171a2dbc1f8862117ce1ba25b7c50509fe042c5b74abd8fea23243f9864f0c7618e40e981db07d2101c1fd8405005a003c3fd8c7901a600f43778491171e141427f84a103e6042c05c8423157932a6349871c994f185436d4ca5865e0cb401d4ca38aea15e401d4ca1810e003a64fc12100a5327628a87fa9583112c5604c9b80f6003a64cc1f504b9325e0c7891e992b123c24887f90b021fea649c12f149132460c681bc991f021c0638052991b066c2f34c8b824a179c2f2845911b5322628887fa990f080c16844438e261c3c27f821f08861eba642c7f304ca1fc2641c42b0819320626285490b3531fe28c851101da033263ec0270a8931ee02880cc812b1fd43f887d90fe60a6417d809498f31c0463bc6ef0ff52f7e4018bdf0ffd213e2978527109d31d663a85190a2203b4217854498eb112c213848a8297052c0a680ef003602aa44dc1d9113531ce07a82f698e3123c3744c6f867631a2636c58918d71a7438e4c698d3e1c7a633c6b50691319611986a898c70eac25c4c61824222b262fc01b0381302600d81be8d4f08c401d46a5853230222a0c6a500721a9a29fc53f00521502561c6eb15852f9e3728be697f317e44b64acb8de22b2a51cc6f714710fde1fb8bf8878f1bdc1e342498de209220a8c6f102a129fe37c8a7e948b1804522494d8b76253262ec67313292fbe3488bee98b7131c4aa45618dea158251ac6f71469271637b89c498b31a5c2f74b5385522d4a552c229154930d62298c3497a3056c5e84b1f80a22c7a1f1c3e3089a0f9a487c90f00752f160288bc498af09945b24c558622293a629c52f136524f6097893c98a31534290859a98672fc46194c4f86ee0e32626c55312ad312e19a828a919b) (q (ReplayFast.packedGroup 6 0x4cc5784d1d8322340206dc0db15a9324e649834c9a3715dc38e4a73854629ca68cc6030bc9345e395871e9a2b01f415b4d13867a15f439341f9823e0b6450181f903bd344629788569a1f1cac3904d0d8ee202e2685c6950e4d342604282ab0521341e19e803a99f733b42c58cfa9a0b0cec0c782929a07064c45a4d018c0e179a67fc33d01020a425c1c68d170533f61da800e99f733b42c4803a8fc3137426c87e099f30edc67bc33119eb0ccc01d4cf38d4e17aa39dc19305521cec3038c6099e302144844969810a25a2550c31f05a525a655082ab12d224240104cef844a1b5a0f4c1e9047e06ba676c089098133ae34786910075080636c86d1040209725d5c58b01162eaa674c68d0e561c8a673c40915b133963508a2499c7190c35d42df85be2922670c7370e412a7646482c50a362a72130c1bf037a07f41304cdf8d3a1c9a66ec5e70336243a66dc44d0771336639b871c99af147425040598ae6016266ac22304bd2dce33d8b7299a70aac4744cd18d2600ea4b2c4cb0aa61bac297870512ca238a667c5270a09333628a85110186100401647db999a1f7c14d87da999b0a9414f8808999717f435c4c2d848a0a825f4c6fd05c20c044648c0f06960d24294852b180a1d345f442bf857e18a2582c6fd150630b45828b138cde2c4a582c31502a21bf4582875714a930b654181510dfa1c4c46885630eae21e46168a54999300741ef4cc7869208f412286b5030607242ed86e50585036617d80d8998b075c01d4cc38bde179c660c605077132fe351871e997b06640c5861699770bbc176802c9973181448743ed87da1d6265bc31f051530160f98c0483d307bc0f44b4d852e099c0b88b4c914f07cc3cc4493892612544534cb585a20b4c0e980c3005932ce304868f075a17a24b3c2ad12cd32c624b8549125525ee267897a995f0ab40c34cad8e52235a655c869060e20d206cc29b01b132562d985b7085e1222647c2f90e4d31ee17d80d88d8712e426084eb01191b0636086c298c30a3c2f58c610bcd31e622b8c298a3222e42888c0981da0f525f3c04d0119280e0928a0297c708c40ce4b918dc22f9a57bc4c912552b6631e8639045a077255ec2fb14f70a6c4be4a4384560772059c45306f2102a02cc401005a14f405f851480971d3439e80590166012a45ac60d1169289e04482929373059452149b58d461c9a3e6c5b30b6a139c24443d5823631ea1aac3d5007e201417c86eb0e26151c1aa86411332146c3e6880118ba1ffc4da83b708a61fe42888bb70ff526d601f880505f228543e6880118ba1ffc1aa865f0b8a17923e6c03f100a0d5432089990a360be437587130a8e0f543e68959944e1fea3e6c03f100a0d543208c1086ab00fc40282f90dd61c4c2a38a150cbe0f5421c8355100218e420384530ff62edc2a685630ff21ff425c84c309ce13a43fb87d9092230445c78a7b171a016c61281f310f200943388be286ab00fc40282f9142a0f5462e86630ffe200c1aa87fb176e1fe4301890686ab00fc40282f9142a198c4018c5d0ffe1bac38985470cbe0f5430185e5120e0eb41d98453089a1fe44dc85110da225641aa873487ab00fc40282f9136a190450a865f07aa00ec57b822b100618ec3bec64310010f5601f88050f9a0be437587130a9a1fec2a38a150cbe26d4320877d0ff216441ea8121023a130428c8515186a0de42158545081a247407b863b191e003c0ed815b0fe617443038000936b1f3401f8c3910091f3601f880505f21f343fd8b91142a266432f851b157a047401d88db045626d431d8ad9156d2e4632087cd0ff61ff401f880505f21bac50a88d10e26197c2a38ad91006190c33888010c7608ac01d80fd023a1d1428a87c512b215a256cc03f100a0be437587130a8e285432f87cd0ff61ff41ea8af70242047456c8515098225643fc4af7807e201417c8a150cbe00ec46d822b0c76200462e87ff15b7180c2f34ad9806a047428c8515186a0de429e891d0a76180c206802d0ba218ec0e98bd08f9b1ff41ea87f709b200fc40282f90dea2edc24888d10e221c4c3fc856315b61f3427487d915ee2e345c78c2514f6016c0f98879004a2b6257bc03f1822201256dc03f100a0be437a87130ac623441ea87f709b2082c43c8a7b8922149c5c68b8f184a26640f980e10e990f561ea87f914f61df43fe803f100a0be45db87fb12b22af408e803b11b608ac01f880505f226d431d880118ba1ffc30285e6936b26d42e285e70ffd2af655e851492b3131c01f880505f22edc3fd851b0a7a14ec4ac802d03c61bac50a899911a21c4c38284230ace2d6c49880250eae2b663e586710cf6193255ec03f100a0be42a38aad8dd61c4a53dc03f185220124fbc0c305ad1df601f880505f21bac47143d593ee1df4273803f100a0be401d8125024213041ea83af07a60f643ff8afd007e201417c8c5d100226d42e8863b0dd62f4445d832310061cd4368477d93ee00ec092877c93ef00fc40282f9046608bc1158aad0ffe3174400863b136b00fc40282f918ba20043278975942e200a436c4dd0fb11f3601d8ca30efb048425d471b8ce6200227ec6151811134614f87f08217047428a403f821613442c287fb09fa200437c85890ff2125c2bd87fd0a8e00fc19583250fe21fcc38d82650dd2188429784fe807f) (ReplayFast.packedGroup 6 0x13025cbc68b113529c620386890c711b3e367880490170c846d146cf8d9e151c433871b0e1d1b3e30785f11c662e5c402880b1c66219c30786110b8e17c45388511186a1b3c25c84c1010a13d2367c5f11c66183c30885c710ce202c53885150a2230d445184b9098213d404e85c9014235fc36782db0e0a34442978df29aff032419082cf034238c2694c403007529c66bf831f14e213d469484b898fb00ac63e4d7f8a361c146bf82f905b60b4c076854508223742704c4d51c15374617c851b0e0a0b6c168879d05a6032428680cb1ba2278c6aa84390ffe37cc40082f90a361c1416d82d1038619cc2dd894d12861c3c318821b0ab20dc471a4df38fda2164537880e9ba3003c1bd8d29871e1ffc4a68800901738cc30785f110162e5e4028e2b0ffe1fe45cb870d0ce6355a5cbc94b1ba1202e719860f0be22e5c28883e9186a219c15c84c1097213d404288051afe37cc704870d022237e42dd880b129a250c3188627072e086c0a981e7038e00cc3c64b979c66183c30885f1100a1cd44338e27172e0be46bf4b97945a0b4c16880ed0a8a00ac2178d29045a077c4f18b969c4f28b428d88671afe3824400870105f237cc38681110b76202c713864512860e5c1c9821b1c6b13dc16881c30c620fcc3a287b49c67183c2f8859109ee201443388010ffe1f063e08c5c9c57219c7154e3182be00ec717c403001d38b640089430ffd080e10182f69c5735fc4024e298526019c11d4e27929a37cc38d89949c4b00ec06485189c4712e427489929b4300846d04e218fd6211c424880d1c3f05e46a64e1d91ae169c6bd4e1b8b560d9270cc0e11261383e6a685df073220f2704ce0f1c110b5665d82d49c1b21ac706892f1765385e2b7857300753856297880e9c2714bc42c4da384a60d9248fc2a91b46247a708c25b05520d7a707c6f30e1e1c4c3398df29c1b375c6b6884a9c17136441c4d57907a217c4248d571685382641988fd1025381e2ee86e315ed37fe700850f1bde0b640e981d9005a03d40078dff1ad138163348de29c07377428782d29c03145c166863c9bff048c0294dfd9b0a1c3a6c3c6950e56361a6fac70d0bbd32f62f881cf1bea0b440b68cbd05da37ee43388051b0a1c446f98d4d1bf3204c18388329bef35540cb803a9beb073c0af4cab995620526f9c831060e2042405c83b105224dc4054df193de24bc32180e50d7618a431681eb0b821d2a6f7c1db05b137b642c894b109137ae01d81951aa937a6430885f1bcf34444974de593de21826aacd550075378e375870e9bc31a1c69c4ddf97e6003a6eec6391b2e1ab26edc19b0515376641882fb1021375e297885a9bab28c43824dd39462373a6e8c839108a215c4b888589b9f372c3824dcd9af6275c22d83ba9b9735ac3f94dc98e0a371e36e86f11032208447b881a9b8b020401d4dc38e0a1c044d68643104a232441a4dc18dba1bc43f4882117f2201a6dfc56d0a2136de4c287f48f8319cc2dd894d12861c3c10d844502221d443e0856911ee1fda5d9c8491766216251cca391b6e208a6dec051001d1df63be88029b7714bc40f4db985b6359a6dbc957104936d6694863a9b67220c3f84dad84ca363e14e8d8e998b33146d64baf880e2eba6d8c19516f936be203856f0a2136b631d86a71add261e3fb87fd130e1ffa0f6c6bd03da1ae26d5c2c7058a085c0e44da990162054408881311f220326d3c6870e4536963788d6b05860bec3fa4da383660d7a523cd9b1ad627bc5234da185620292579c81b101a20ac17d8af29b3f21644468856979f03d45e74d9d8a5e21126cdc83505f620526ccc07316690136026800e9b2f18e4116863c9b2b058c0af4d93818e003a6c8c6a3032217ba6c7c311112d3636662863a9b17074431e4d1585260a2c68a800e9b13066c1494d8784a61b5a04ac0950ff936166c286690cc6217a6c2c8610ce621926c1c8330c8620d26c0c1d30c7935fe38d87109afb16046bd88ad0e3928462c2869d142135ee2c084b89af335440e9863b0c7a101c3564d779026190c40a4d6d891e35b2066c00b081203326bac53d005935ce401892f100135c63f8871b110535be0af800e8fc7137426387e288271cb42094d6d898e12826b5c2e10fe933be1198cee819b1464076811d019935a601d845517f9359e29787049acb1fcc3f888011ab21ffa601c48f18052ade55b8804989f10a46274d638e222012579c80d15e61faa6adc85b10ae21644078d5b0fd9358601c833e8e371c6c3ff4d5f807602241d8800e9abb01440474d5b82f222326acc265091e22c2074c051163e03a40574d5789b220f26aac1d502bd354e19b833900753546119822b0c75353e39786d681d303a40664d3f8ffe34fc3fc4d4d8b76176a6a5c48f109535263308d478b762fe266cc32b19b13516247881a9a87097439a86d690cf1bac376886688bf2fcc2a0845e9a831ffc3fc88031a7f200447c87f69a7b1ff469dc80316472ffc4004a8d96461ba418b8a8c9a7300b42008a3e9a6f048408d82d89a6b1cbc2094d33861a0c3c43c4d318cc216ec2f985d89a5f05dc33b85da96231cbc5884d2d864e0d9a695c25b0c1606fa694c6d70da208840fa861104b9244624289109a4f125c2a484cb095d349613686e89a4717bc2f286070339348604384c09a3f020c01d4af18262)))) (q (q (ReplayFast.packedGroup 6 0xf6626083d9097512b64018c8510ba12b455c8db2895b20843f488070cd22fe40bc8c1d16e21c3c2de82810bbe12b422288b2857b085c035808f0b8e185c15e887d0b8a17241fc8617146217c423282f9036a247c55c81a504de1b3c387491f8112022c0078cc5080e2ebc63f46cf8ffe1fdc36787f8917b03b428c487d9462171c2f888191042209433485c50b920fe426c87110e1e0be42a381b500ce273c40d80890116003c63f840719890af6035808f14620af445e84648d9f15945fb446595721c4215ec08f0fe50aee267839912fe273a10bc08f146201ac2f882bb0c261b3c10b86131b0a1c3c38889851a82151c6c282f9036a022c0448d73057a146c28a83d517a6039c48f8d82857b27ac4018801057a356a10bcd85146213dc40c8821104a208c47c86430e1e1ae46b1846f08d611940888df1042e1d82367c4f70d9e36146d946cf9b0a28c440c8821104a208c40388f90c861ae43878d6308de119418c83170ec10aee6c28a310c2e200c40087f300021ffc15d84e70ada12e41c78d3085771fe42478d6316ca0aec4f7406b80d620121e5c7450f760f2a035c08f0d9e193c538860f0c2217c403547c1821e1f02035ca3110fa1fcc57487ff00d61f9a5fbc399142a23dc2ef8313062a16fc5fd406b80d6197c31d8bd90fee0d543fc83991c512f660ae8b7c94f31fdc60187f880d7285417c831506021fdc3fa87f90732133c47b8abb139e177c2de806702da29e4148806b05561f62574c7ff0fce217464288bd112e1fc245ec3110fe121f63ff887d095628c427b87f3000216442b68ba30fce22f432f8639081230d467684c10116363400748bd8e2222f43fb4913854e1f6245ec313062a1f6427280130e1e1d8421f8397079922160bb8ae890fb28c4442887d1041221642e80010ada36cc32f8639186a13040338a670fe121f6642885d09561fa44038179112e2dc4140831700ce21f432f867d0c721d442048c350ede12f446184c11b1a15b400784f5007a024403c487d80ce1c3c2ef854711791f06082809887970f2c1e6841b08e91d2e3f4829d100d1b3e2f8808f0c22183c4028a3b09ee1fcc40087ff000216443e0408f8b8a023a284ccbb154107ee17681fb05a10dce316862906e61d2a1adc40d17f9073e3078611011e0d6c2e481cf066e0cd419c81a10a1600ec284858510fa057a0e7c5c70be22e9c2c28587039e1b3c01d8d55134e07544f1872b05b2030c17b46cf8b0a16041df86cf05b615c42c085470d5b355c3ff88710d5a2e645708d9c8d9f0b4c065850f8a1e0dec00741cf8ae216042c283bf0a8e2ccc065850f06f6003c0e7815f05a205b416d8d570ffe16ec2ee86ad8ff22e641cc85418a5e20e2285cd691145142601d83fd9c5e22121adc08f06b635d4284872b145a0d541fe45099aea269c22f8509145a0c945d385870075142622f8d5307f9117e2c28ca887fb0b4c2858ba686b731f42b88729174e1c744d3833919a10b3634986d6811f023c36782cd175e0d6c6a8812500750d6e5d78ddd081214242008dff1c050b362e386cf011e0d6c1fc83fd1bbe0b34200840703b6059c31d8ccd005a1ab46a88bd887fb032c59388a30a3235e46a88401080e00b4718803a859b171c16643f988120dec31c845b1bb90d6e1fc835b05990fe65f981db02be101c31d82310d590d6e1aa8b26859b0b342038bf7001d0b366ee8409001d023e0478804846b0e9c1bd408f8d9e3614433845f1406023a0c4c5150a22030c1fe802c811f1724047835b0d9e219c23b80c3019200b4166854105a2057c16d818900760fe411a4541818600b406481d500760fe42888d751a790b3659380c3005a003c1fe8de4811f0d6c30986cf0b8e05a465e8b33019603246f582db059a0bb40ff808f001e36144338cab031e00ec201823596ea1442047cd8510ce150411a8cab036a0a2c01d800f055a100c489808e99571c4465589ef1bf137ae59980c901960b440e5803b001e100c6f2c5110a3635ca6adc643125e18b46a1c51b07d21442593c0cb11462ccc59382d291df10ac2a2435b8d9e0d6c22fc54710ce37f21adc6cf08be0d6c25ac0c908ef2ccc6a1445f9b0a219c501435b8b921b3c30b8d8510ce171c2f88a031c02350c061802d096a053c22f803b1aaa37ac387820b02da278c42e8dfb05b61c146b387110a36356c088847f06b6139c710856508ee379442f44779286176c3f788130dca2ce43ad435b8b5e0d6c2d8445f9b0a11dc1fc843708be35d41c783ab0ffe25346f644b59b0a280c6a184b511dd350e59482d2896b082c1e18d850196030c007802d06d610441fe851106f6146c6ba838f074e38343ff83850f4225346fe871110b212d442448ef9a86077c4774e018be2219c6c28a030c2e15042e38e2703960b440ff8e010469389e4338d8514062ccc0658d43039e057c700c16d1c59350e01d887f90fe003a501c2f90e211b3e4028e270d9e183c30885471c6a074c71b857314060b6c5cb8a710dd61c14387851b0cbe380469c840105de121c6a14e3794e22e5c01d4e358c7638ce32f85471bc538c609080f700a538ae247897a9c4f1b3c5cb8a710076032428a85190802146c375870505b60d5465a4e0b83a637ce6668d758a7635d26e8c4e91a69368e260808309e92e5e6a88b96990f321c0b54d7f986a) (q (ReplayFast.packedGroup 6 0xf0463245c79b7e253c2d6c511181214622a0c2e10de22dd221bc45708190f66419829b1025098e01b8d60821703ac016408f85f62282044c3490696083407f878a807f042c0e784370c2e00fc51d806b0be2023c131865f036615046b98b9b0a36144428a84570162319435486a707b20a4c04483d51aba039c27685b108c216b432188028b5b21943f78b31106515062f8865f0e5a045468a8d651c410f665cd8d6b190a35dc52382c48113139c1ec8ba31af6022415b83a7159e003a131c71d0e5a098a047c08f104220943f48823022a1984321895f102d10de03581cf021600fc3098da51a8228ec3f983c118ca2c84131cd6b100227bc40142358c8628da0d9c037006a1aa208ac72d183d044e274808c807f042c2e381cf00d617c401f8617022617142e48db50d3e08d434f865f007610dc0f181a104c6294417882090c6e2f6428889870a32146c066811b0526321408a8af283431cb45f54163967618cc29e81a0822b200c6e087010c921c1442e8bf71ad6131c08a41138d3a101c3e18d750a2100fe0358db50d3e17142468613039e042c2e3803b086e00ac2448541077e1f244c38637007e145408980c70e5a058a01fcdb500d617142f8810b0c26123434f803b086e171c2a083bf0f92261c31b865f0b92146c01f87210e5a16b4178850d0412049c0d980671b2a003c03d87e317a62fdc6e489cf1ad6206a4c3c5191b16364a2a0cdff11ae150461a85190a22046c4a7c5a711b115062608e1d1681123634e8a20886f35d402c8510834302fc289410b8216073c0d043c188b631e20d0ca3b1ae6146c6eb8d111c2614443218de080a301444a7851908561452085cdb50b8e073c03585f10d3a1a7c08586130b9231d411a843707821234435869f0d3a197c3fc803b0a8206844c3851b0a22145431b80c71add261e42e8c851b82200c3fe87050e021ffc0f98649022a09243f387f10e9e05cc59c8c70822b1fa4403817318e22d6c08a4541867a267c670448d89e2332211ac23507b200ec08d80870116003c28c81a10c6e057a21bcc07057b31f415e411596721d3a085c5c71b6a01ac34e869f039e185c64f83bf0f9217142f8848d0cbe00ec6e3810b0ff2045428d85411a22144428a8437073218dc05f80c70bbe00b4007816d1b2904562f88e090ff2371c6e4870110060b6c0f98649022a1ffc4c387f305ca1fdc3f8874f139e0dfc4ee8b36822b0cbc61d81b30229327e64f803b18fa144428a811b1bf9042e39b8dcf0e42146c0854c9f80d600ec6ff82bd0776368c6e642bd8812301c15e8c9e9bc30fa451b4ddf8b7e1ce26dac06b1b4b0d54393408f811e208441286611045361e197803a946f16ec51b47c3880e1f0a66cccd90e4d345639082331bfe22b463c803a957b099455e4ba7979215aa5a1c117024202b244fc6f10e0121c66a58e0d10290746200889e82c7003c178816302be06cc0e846c784aa0d7a08ac2a906be045414646ad8e0626b43138661104a303c41a41cf8c1e01ac3638ba70a8e16142c385810ae221c40e788ed018600ec19b82d305b61ab2438ce2700751c6619c8b27001d1b1e0358ba70ae2183c2c085870b0a151c36381dd1b4a21c470186f10e3215045a18d9c83bb1a1c3278de11be218ec6c68db5161a361c0ee47198e02379401d864108c2361a363c06b174e15c430785810a8e1844365872b0d8e1c6468a8da59bbe36144388a3b1b9e2d0e5a18d109a2b15c42c088710b0e16142a3863b0c7236340e18bd90812377c6c28e031bd634546428da51c292e9e0358e2d174d044e28a85b5022600ea717c52f1b9d38b601f806a9c4f2e5c32880c3113922f62038e27117a221a714c6fb1c19389e3288a70959b0b843788c0f058619045664e0d84ca1ba2701c821103620646a2892a9c030cec38f4dff8b02048408e85191bfb0f646bf4dfb855e0d9a6fcc3371496003a5cdcd6b173537c66f68585090d3786014802b1bc137b6343871c9bd71ff45fb8dcf0dbe2bda6f2c59b0ff9377e2a08bd29b6f1c1c38186f11b7536ce2c0871c9b0b367441588c91035360e03f800e9af320bc464881e95df19b43598aef10f135a614d830512f9358e3fe84e30fb1356e065800e9aab076c0af4d478c9214cc4cc4d25892a0172673ca851a4a1ce2668c26b0e712c1e498874d0eae1ee40978b0693ef27dc0618ccd84560b4a662c1cb05a132f665d832106c9276e37989da988304cc02e49c1855231044e0800e99571fcc1e387f4986330c401d4c9f801a339a618c68b1b1907460b181d10411302e157814706d12ff620487c297ef2084464883097a72064464882897732c9c64f803a923f0c2448f4baf82da0a2a11ac40904692a6e5d287f283572a6c50a8211043606aa082c10506992c1e23985a095d3074c0164a6d85d230c43824437880210da4bfc23f1815247e6138bb8922314e45ad870491671cbc0a3891090fb121427385ae8d9f085431844ad895a189c2dd883b10c2251c42b44ad90ca216453686b888cb36dc3f9406b80d620121fcc5390a6e24c215ec51901da2cea03ec07d001d085e2de85d8811f20843f488231a8e201a035c08f146201ac2e385f1042e0af41e18613095a1fcc00084650ada17142e483f90d9d11964018a310ff21194263848f06260c5446781510eae2c1c52a46cf923e) (ReplayFast.packedGroup 6 0x378462c863f081233020e7c3950b0221ac17b832d0a8e2484422884914ea1a543958253039e1b4c36c86ed0c8211844fb4a758b020f14490c2f7065a248434a8d1681e30d841b38cbb040e03c417a49f78e06167c16d8a74924316041ca886b05ee0cb41a2820b0a8e222442d88651bae218437685bb10e6123c4df8955116e2c2c287859c91130d14444885910be384c4aa8b0b15c21674049839d0202036a444c8890be6379a444cb0b15c220e65ff8d9e8fdb209437d8870872b160417b8e3d072a0f16424875d10950e562c0886b072a161c2c2854715c20e3c3028dc8872b0bdc71e85810b0e16142a3886b15c20e3c1e283950be237221e2c8651c2638ea1cacb0b15c20e542978c53125e0f121cac38f091e1a8c105885b10722fb44978c25072a27c456985ef0fda14e470a816d053a01d462287588a1f04040498ad4877f14bc5f08b210eae0b9c49842f78b021fe42a38d3d0d62160443582f70786082c5708b0b0ffa14bc629859b0b3a393c21d84730202222217bc2f706b733b429787fc85ef16043fc85470b020bdc6ab8e57066e16042c283bf0dda14bc629870506fa143c16d89f685ef16044358d3d0b0e16142a38603124237241c782f71c460d6c3cf42f78b0a16042c38d3d0c06372434a8de1071e21ac2a382f70f3f2b846c2435b8016032c1ad8ccc8ebb367449744a592c201d403988790eba1e8402e84a51c9e0e12037c39b0cc2123c37d86e904da09ac39c8b350ec61e7c037805d166e12925f6c60717d939662378395128a28ac2cf4d9f80ce215c6cf839d073605b44548293101d19963328b30878b20fc1e28dfc9caf215c41c8c031089395636682210c7528a651485189ca70cec0ca82929ca30ab400d82509c7f00dc2038c7e971338fc39344d189a21f62514c45306f2320a316c2af145106260c48b888c5718ac316412d825a2922727c4210836166a662c01d07c127de4fb8cc49c9b20044f888029c970cb434f87229c93275c38e832f0e6d391e60385150776046c45c4a3390c2208451988109c8b1d5c3404e4390c2208401d8a3318de20422e4c7370b91282612a8a0892bb11844ae4ced9476373a515c12f17b9143e51585850b0e33b419b8ccd0196143c169420584ae070410286d499db00ec0ea8d5305a128ce06c883092a7160401c83b7053233b44a9462b8dba18aa365c697146610241dc8c5911b608a45e386cb0c7528ce7138a3304562f1a720c6a3136a38fe38e832d0e6d38f63958cbe97db1a8c5f6498f8276263a17bcdf11bf20b6416880c305ee28ac24386d49c7721644b7883c9c730ea41ee43d58b5a1034641802907a934a6393811d190614641bc85e485331a8414c495398fe34a44a9800e9c6f0cec3934e358b0a237a65fc32d197d38c634d8bec9c5b371c1bc8dc89c4f1a6c31f4e2581920ce47064e238d46003c1d485e49c430cdc4da435b945628b41ad4e0d806a3452701c921007537fe22c845d0bc937f64258d4b095d345668a82d89bf3089c11185e69be308a411685e69bd7074c329863a9bcb178c36a4a2b805228aa4a9c45708a6254a6f0cdc911b622b42f34dcd999a2ee2355c2330d5537262f586a70bc9371e22b84530bc9370e2f3845b0bd520ee22685b68c2f185c41d4dc18b7618a243fc87f070e003a6dac47d0ade1b6412c83531aea16d26d9c25d03ea07fc1684cc5998a00b25cbc64f172d062645181d5039606240074da383a62cec31e4d99891e2032640cc8101922c9c6f7800e990300d401b8c809b1710d432e425184a2063c0df4ccd999a0b5a6b7c7bb08e5320e28c8c830a290a5e14b87e69acb05a42e84d61963e14626aec4b9186a1442130c33104c10bde10382f6921702144854d41880e145a697cb910e9d333e44e8cce971700a4013865c8beb17d45c54719913a2eb438c803a9a2b2ccc0ef42178736085a688c6410c86216444e848d199f2d0401d4cc986062cd2663c58719630ce43904c9f847a1aea5a0c3390e3122765a080cb11391c660648def006a161c38c8c81881238925a0c69f03b22d04204863e98f310240ed800e955701d46cc41dd8d3e1cac129864f15560772634c6d9135726ac3694c5f865a31a2614c6950e3d122e3278d50886310c4245402380461932604c25502d22ce25ecc38b0059284e2768485142529560a88a54857717dc15d41f9824a07e25cac4911729238634b8db3178e238438e858b007608ac31f8d51085a236c05985ee9553301466344438dea110a48fc6eb123d012e554804a94ab1bc452a41dd948e07725dcc0cb17712f5651d8dc296f315945bc4bd3876a388a074c11b01d107e601a81f882fb16fc0be41638ae6058a45ec58511792efe2dd8d2e972b1bbc6674b758a3a32025b4c58118512d0634f8df8834315f40d040cd819a301a264c4c91961066e0cd8a9e882b10545b4437786ee2f5224fc207093d2ce61578c5e966f2bb41c24b218aaa2bce097859c82fb19b40be85da959f19b45ca85da94e319dc0c08d4c948f193c5384a21871e2efa4a0c49b128127be29786e912aa1a042de85bf139f015c39c49878de2373a14cc2630e4d023e1328299011d253e1c7846107b921066888bf6885f10d421786da8fdf109c24447c982b2003a3c5c4bb097230d42d646738e36201230bc83d0ce621022e4c71d0e42))) (q (ReplayFast.packedGroup 6 0x2ecc0378b210c3a0be45ae87810d8619b43ad875907022e4453d46c3842e2bb46978a7a8c3b036c39045e18cc225cc47c8bff073a224c4178d110b932cbc35c44c58d62129426285559066204c06c8822898b2ffc40f880f01b220ba252c73701b6237c0288cc7007511ce2aa84a5180611ca1dfcb61192507de0fb81de872b3214638407990ae207c2dd807883bb178413e839b172101be1ce81dc805f1ac4247806f0be61e7c41088311022376437d8265053631c42e085c3077e00bc0e2849916ba0b240398775017501be247812f0ffe19842dd8217116e0e5440488070df61ba4136826b0e821ecc49c81c500dd0e56330848f0b7622dc10b888d11f206044548395161504be42b85bb025d12b630e861b18e112962aa8b0b0202167a21bc1931a0108be3ab873900e62f220eec55115c104be422881f101e01e62478e2880a3129406d888900a21a7c03c87251b0a122c4eb409d84ca027a03cc0db1132014644480db094a22ac02887250d2a38dc4eb82f9013a00e444f8841007e08941058079025e1b2c404412f80a2222406d809d007e1a5425288ab13ae08943928039113e38dc17c820b108201e451d8265013e0286717882e813f0b8454e40799476207c6dd8823102e201c61387010b760a6c5c986410c8a191c36a87430ea624c4230876f0f1a16842cd812f02661d5c03c867508821b3c141409d81b6129444488ab00a21a544eb822f15b5014606d80391112129445580351c822e2401f85c918ca1a9c0288d09144e31fc49d809d00720f54729800e813b31d40ee84b909ea0f8461d801c80a3200c44480db1c8223dc25288ab0b920d145c480390cbe082c3ff85f30d86027401e805111720e3c2ec86810b7a377a04ec0db0072222425288ab1c8200d45c486a7044e197c3ff85f318ca31fc49d809d19061f4c21b409d81b631fc1f485c9007e28ec00681dd098a22e425c84f5095a027404f80a10c820d7c0df8a8f0ba11b0e407885902a227c44978ce31a920b9436148f7903e208c5ff882491570f143928d84913f130c7048d7b09760e9c1ea488981b60cdc68588030ffa22745ff87839c2635ca361c5370e7d13161d386c2894b12ac262886b01b61e0c44486950e4a38dc420889f0a5e261c2524839919220cc62b8808894b1c9434a8e3710821ac4255820b100e205c25285510aaa1d6c41c88230c9e3544393483998a614bc24785bb107229645b2489f891e207c407882f04ca0bec5b28acd10b1222606d889901b613143c1889f041600e45c4865f18ca200c51d848f095621ac2f987210e6e0d1415f88591766208c124850f15da054444442bf8b762ffc3218b6513e20afc40f489f9bd2226634f8b888f07036c19b8d0b0f0520e637681cf18e215442aa826904ce21e439e8b99184e0e041738b068f07131443987828f3f215c2f9885a8f07131444e8337095621ac1058de90f3e1d2c3c18e1310ca20cc41c86dd0e021c1428786490c962d6c444c5550aa21d6241cc89d091e036c19b820b116e20e432f821711ee0e544444839866e1c9a3c1cde905721e0c6eb87a58dda2e643808b5b0c8a229a3c1c48f0b7622dc33088f912e6085c3c1474b9126216c688885911561d2c6e082db03860b423cfc0db066e0d146704783891e0e5441c84b08e97224c42d8d110e051996259858584f217722c0c55516cd131625580350072036c17bc9b51c421a8c11782f7198501be24785f30b76198447c8973116e085c1ca84b117c201ba1dfc6fb05360bec13289a904fe1ba403980750b82170c39e878310f206142338664872b15543a288790f4a2cdc6b6859303da14b217bc00b0bde07761bc8c7e81b7036c44c41cf8dda131424784d7094626fc6298b99158a166c02e841b05ce297206dc5810ff20bdc0e780db04de22742c08395068a21ac10585470ffa14bc28786f112aa2b84585859d10422b141ce81010126266a06dc1cf113a160417b886b0d3e082c2c3854701b6211440d8d9d101a0efc0ee884a877f099437889bf0e0205442cd859d0c82292431d830f01fe070c16440db839e22742c0839505ee21ac2a383bf068a082c29780db0de2143e29789bf12aa2b84585859b0b3a10ec28740db891e2084403895515c22c2c4b0859d073a01d406d43bf839e22742c0839510d6082c2a388571656203c40f8265091e1ba42df8ae115562c2a1cac5810ff2073c2c0886b0d3e151c1ca898915a50e560e782f71c7a1604435869f113a082c2c385850a8e2b84585838f18b237246c8816d045217c431d8641072a1ff4297889e872b207c4128dbb100e1d2c3f48db70b3601d45ad8c4514910bde3fa85810ff2151c2c0820b039e227443582f70b0a161c1df892104de1ffc1ca8b0b00ce394c19d8c0f0c8234145be8292872b207c6dd84d70f3e0e744aa8b0b16420e52490cd850fea1ac410584a510821e7c1ce839b1241129640f88211b761e7c1ce839918a62c842cd87451c9e35ba1dfc86b04161cdc6378e430f3e36142478b0b18060e741cd83bf105e205c404824909490efe1df8921957a1b2e70a88c8877f207c4128dbb17c2314c590859b1c9e29241df864b1b6d0e56562899a85ef160443582f7039e0e541c7889d0b02151c3cf43958d3e161c2c28581151228f436542f7839e160434f85870b0a1cdc5e3822f0456) (q (ReplayFast.packedGroup 6 0x62419d8e37136a08c4513815918fe0fa44018a3b0ffe08d44004189822e00bc3968729034628ec0c4809d036e155204ec8251b3602720dbca3b0c8628cc2dd802f0d5a2f541f4851b1b7d062651d8035007200bc2b889b517a60be41ea88d909d21f6c04e81891046204c63d8832813b00bc2b88825106a027440a41a3900200bc3948803005e15c401a8117066e2c9c089838f1a6200bc2b88e210ffd044e01785711172044c25c4117805e1cb43948117100620040c4c64317361fca08bc02f0ae2045c71b822d0e522cb416d8e4c822f045c017872d0e5216440ac80d98312206c425882b01b220320c4ca3b1466062440488071aee303a0c4c48f098e0624432882301b220ca0c4c5bb16ca1fb447c82650c8617cc33088170d7222dc5974159805e1ca440086ed0efa0562018c48f098e31c42de85bf039e00c46b44159805e15c438187010a360b6c0c44117805e00d401c857105ed036e09d8dfa817f0cb461440958b0e268a03cc6951c0101be1bc83b880a3193c31d402f805e014406d8079017e0f044eb809519b20cac03780a1007e045c45c8b6919f60214144844b0806003c0e8815902be07840fa81678cb61b520acc5cf02ca331208bc0db0782275c19580a1007e00dc02883ab08a60ec42268c7f0a2214642d68c7d123a030447686d50ba209740db81b1051d028601b8952812b036c03c802f017e0f0404a88c7110e38fc06080a0812b02fc06d802f00f20f0438e80950e5634f205fc07901b6068c03c802f017e0c944eb80cd8d2634f205fc02f01b601e41aa89d70e421a4c39b40958782098c4eb4079805e014406d803b00f22d0408b803f012a0cf40458721067e22e425d80cd03a20f4c146829305520d740cf812702b202fc59d85d0812b045c03c80db00a200bc01d80cd1ac6036c017807900a200ec5a08117019a07441e18095065e275c32f82bf02ce34845b488c30812019c08d800f0a2a053c28d8c85057a1fcc40187ff0de21f643f88a55053e2a1414085d50dd1059e01780db00a200ec03c8b41022e025419782bf13ae197c06681d1078600fc1c781670a360af640187ff0ffa17cc2ec86e30b7a16fc25084a315da001c02b87d882cf0e9c283851515ae003c08d80bf080218cc25d802d07a6059c2e840cd9682020c11788b91c8e0af41dd409580f2045c06d8051005e00ec5a0833f019a048445c83bb045e02520e8c4f50f15045e03c80db00a200bc01d8b4113c21a5c0e282f9065e048408b811d1c922acc25d85190a2a13d4200854501ee07446d0816d170508be0418b5880f3036c017805100760c3439089d700f21aa4395822f06b501e606d802f00a200ec186807919d234f2186c121023a28a445c422f80a2036c01d80c91c4a0034641406f880e1a7471f8519018228fa017c0db005e01bc117869d175a101c3e1863f1486002471f422f80de00bc02880db045e0714186832b057e1c9c32f87f90ffe1ff43f9803b10d61bc4297848f0946200c4398a55133e1f644f78057042e3342186c0db00a200bc1178d07067d08be3fc80510702361c435802f00de0e0406d8051078a1ffc15f822f0fe61fc415f8873091e160440187270d02197c186422f891e2cac40f880f00761e7c42d826501fa1ba42de85bf07f20c34336822e87f305441fc8a54861b09944ee8217128208bc39c8181061a01cc14243c59b0e27821c0c02f01b60d5419fc727170a1c8215fc72b1b4d0746642886f0ffa09f429788091192201a0cec15d0339071668389e083670cd45d68c81007501be01780db00de068e34e88bd133901be037833900a200ea050c1d10a8901be38c802f805e036c050806f183e1cac1e281a31bd2036c60f872b091e0cac393865f0f0628ec15f8802834700bc03780a101b6307c395832b0e4e06cc59381a31bd2036c59380510e4e1aa40b6865f0e9614bc0e288650be6383c2ed887f0dba36e44f141c58dda1df438041a386562e7c625406f8ff2028419f8a3b005e21ac27b838100de2002097cb3902b2068a037c6b1068a04bc629852f18b61c045cc86450c8e03843a680250f721ed43ff85bb00de11cc20a8879114e071433b863087030e0469d885a87032c8c0978858867f036c0178325067e0e046878d3a87030c9406d8d0f10b50cfe01780a1064a2c8c358874b10ad0286050802e861f190c132848f18e21c0c2e085c305ca0b8c4978537039e0c3c5bd40a181b6028469e41cf8e9e24c43a0822f00e61262050c68d0e561c7203cc7270e421a3439b402f86b600bc02880db17420cd439087370d2612d401d402f89ee00bc19f8d851082123c03c8e131072208a03ccd8510d628ec05087f1039e01e219fc7f90fe221ac01782b9067e20bc419852f0f490cfe27b87fd1002073e14d852f091e128c2c08c530dda2e64613870105ce19140e7874f004a1d342a887670f6a21e420a8303070212b42dd87fe8533032419c8476805f00bc02880db094a0a646c284c50d1a1c9c19f86031a51131651d885b106a219440a8dd7104a0bec14d82e10b2a073a252c0db094a1a346d244ad972618c402e820d15f50e0614d84ad042609a4620834c805f21ac27b86b1098a17841c088f71b0a00bc41980d91025178635885f31bd10e061c0875d10910e0643584c50d621cdc6f485e110b2384c419881307b2) (ReplayFast.packedGroup 6 0x15c446c88b909ce169c60383ba809718642c887090096203440488071022366426386f105c205441fc8c27190a02263de87550ee21ba42de85bf0e7236ac0838abf016a2e9a025c0891056205c418848f098e1bc413286e902a20fe414485bd0b7e1ce4039823b00962f2409b408981121b84132881b013e2082044c29b02261bc417082fb02a226a449f8a6d05860b140a980450111044e14d85910e12206c6a28821013e131c2f986dd116e044c13e827f12fa060403a839b18362b82089c8210be6351440d84c7013e1b7445b85910e120be4182830318362c2c13d89df0bb5036621184251ad9031e01f802f0ae202861aa89e0813f001408b40958f1a071a01fc02f0ae202840638095007e0f0438e403f818e00bc2b880a1012a38d401f843914760364424882310be027c08a88130226099424788650dd20fe40a882890b7a16fc39c80730476012c09bc5d51a660a1206cc0d9005e15c409b81150142025471a8847018e073a09bc0a1012a0364063845f06b5044e3498db50e45036605080c7012a027c51d8e350ffe16ec0178571022a0e5204fc0c7005e15c405080950e3a117c089851b17a9025605080d9005e15c404a88d7061a00ea04ac0c71476028406c802f026e00ec41180950342204c132809f106504de06c802f026e0774063802f02b203640508137029e28ec0d1881710623564404415981b2028409b814f005e05640eec03b034220aa0acc02f01b215c4050871d0d1a031c0ac81a3834200ea0acc4c71476205c41a880910de0c3a09bc0c70142036409b814f1476056440d880d04ca027e17d802f0ae2027a0acc02f0ae21c841a28a3b167e056440885bb07290566247834503ba00bc2b88c830a2a0dac28d8b9116ca2fda09bc0d90142031c01785710e420be438e868d026e053e04a803a826f0d1409b82bf102904de1a28a3b057e209443882e104ca0bdc60740c7814203640178571198e04dc06388d70e3a00ec4568d7d08ae22e42748d60818f031c40041178be60a6c144814e818f031c06c80a1022e00bc2b881a308be2d8c41a40c781b2028408b80c7005e15c409b8cc70b221c2427b803b0872117c4258d4b10c220542638b650b760a6c0ee8b91073608d425987c500ea09dc3a2867702b107763768c2703a21c0c38082e70a6e1d3a0e8c6450c8e1d3a0acc4c7091e2e440ee839b04f212ca08bccc7022e00ea09bc3350e41045e0178571125e146c38e8113805e15c422b8510818f331c71a803a8143200409b802f0e5a1ca406c8113066e00bc39480a11006190c60786ed03a22082050c6ed02b200bc39687290ae2028401d830d0236031c45c8cfd1386027432182bc822704dc01780d902b2032401d80cb022e1ca40898802822f00bc2b88116822700bc08984531b7e146c4974137826e20021adc81b1056212c17089f0866f20d43218b9b102d078623886b8826f04dc0f042f78c460b0a09bc137005e1cb415fc64314760af66e58702826f04dc40042999806089471542898c922daa0a7cc27098e123c3a7803117221b941cd8664826f1bb409b802f0e52053c42381d11095053e3768137034610e4017872d0e5213dc0a788351062190c2dd85f30cc217641cd892f13e228dc6e085390a6e0fcc0f28a6a829f00bc394814f100508d66fe84b3044b043c2b541e1805e1ca4401414f805e16440d18439026e053c14a829b03c20cd4625802f0ae22c9c49789f10a360b6c4f183fc83c3190c37688110be607820a7c643034610e437684f7000a1c0c16d82e9125e14dc0a7865f0e2e0b440e18372829f00bc2c88729034610e409b86430dda15c45d0814f1b5220441e185f30cc217220a7c02f0ae2323c06c81a3006e24bc28d850b07fa053c32186ed0e0600bc2c88729087204dc29b82e9000a1d3c3c28d3f07862cbc43986b90d7e265c330866717ba061403a828283c3198447c85c8826f068c06c81370d4200dc26384d9197220da09bc1a30d4200bc2b8872705f22e8421c80370e5a1ca406c859103c22194409884910660f642478b5d197204dc612883c826f1e043a6877b026d07863fc802f0e52078428d892f10050786017857103461a845d0872d10de03640d180370a160ff40a7848f0dda1a8401785710e4e0be45d084390e5a1ca42c8870909ee089440a883503c229b403a8073197220fc612823505ce2bfa11ac74f12621d043de856b15d50896017872d0fea24bc29b89f116b6123c37686a1005e15c439382f9174210e42c880050e9a1dec3f8813783c201d40388bdd026e0d320f0c4b312060a0a0d1c02f01b215c414c803a822f0cd45d0845708b638746df40d9805e15c408b81a3031203620d1c33b0e41062646b82330e3903660c48a3b005e15c408b81a3007e08d406c88650d2a1c9439189ad044a0a2206cc02f0ae2045c0c481a3007e08d451d82bd03c228ec2c880d90d2a1c8c11286d30db2190424282bf1056303440d42bf857e20246068806857f123c2dd8b6504ca20642fb83990b0a38aa15ec82110c21a54392872310620894170828998261b4a11ac117005e15c42c881a303121ac406c81e1865a1c820e8c643005e15c44978d43146d073e6428b65036f123c3fc41a38d461c720c4c117005e15c419b872082b300bc2b885151452169c25c4117822e00bc39480350ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd44028ab911fd17063258b448b5b162465445a78fae373a1f7c54d13b50fb61f783ec8b2b00dc01a86ae80a7014c007458f865e0d922bdc0ed05a5088e11882230da510d60a3872f06d101e603c82de83f710d424f81fa85ff0d7c17f81f505a10bfe66a828a85fb094c69642df983e06842bd41558b7e1ba40aa85dc85bb0bf417f82dd05bd0bde17b85e4825b1674096859a8af715ec01d458d8ff2295c2a98587805e20122c2c125026d15f62bd857d00751606344868b00750e4e3c08c27072515c631d84570c79156e34c8a24885b18ec31f842d0815155615488e88aa30cc45c0434185f2271a16bc2d705a204741a045458b1600ea0fdc2d303f603b401645418ab239120eecc071149013e02781dc89b7124426d8b8d0942309402d80571115076e0ed82d68a23291c3278b971bd618e431d8d3918f2228c07b8bb88a1719fc18987108a0f16f453e44cd876a0c3625c8575097a0c3425c44c58c0a12d66ff8dc8895b0c8c16844a5898212ec1d784f4893304944d0448d99760c8c1b24487828e13b431644738b6a16cc24284f288bf0eb451e44518e5a32fa12fc1f504bd10962698978882b1a34559436d8e5215dc391414b89da006c1b6411980362a0404289670232052a1fec4370086064c43a88ad02420a3a1f9c62109fd00ae01783f30c7618e4521802b01650fce01786550cae02cc521863e87b31c3c10f871287ab0abc46543c7899616721e2c7150e261bd43348852878315341e343b98a6e0e56322899887270a243a6429d91e219f422285de82e71be4458401782f20a742fc85db0dca0a0413e810d0b7a177c0b982bb00e201cc59a8739002e22121c0c4970aba0424257837107e90dce54b8ad50b390db6242861507c90cde2ad85f3092e24ac1cc897b0abe0cda1aec25b0c2a27321adc281050609a41338cc8868715744c1433b89ce235219bc0731152177c2ee866d15150a6e634829b040101fe041807f1c06003a187c2251bf21a444d5430d896e048c6e442fb80b6128a17bcbe30bd50b864828ab3010633aa021c875076a064c3038dc3086e289c00789c31372246a012c6ef09222e3c38084a103e603842118743004a1da43e584910942108c377864d00ba010c02086e90c422e5215fc6ef000601045ca8b0f057b11041fa429b890e00ac12e4299996600ea142c8450a42210a13cc239069909de551802f022908d61dc8cdb00721a3c10042259bf2245a0eecb3318e60b4a0e7c071099a2ed20e3c393072e21ea0e2c36d073d06ce2e186e88313371c206411798122f6203dc01b055e031c08b84c309d613b403d4117968600ea03dc07b065e378203dcc0902b2006c0a780db055e031c01d8323024a0474007811700f600b41c585d11676320c0c441b1864600ea0acc8e710ea0ca4456411782b2006c0a780db055e031c1a1813b0242029402a800f00be00b417a83690362172c68086ab15b2100408b418990aa28e4402415981b6006c15780c700762d0c19784ed0e61053e1d489ca81b7006c15780c704b62ce401d81690036096c1578d2b167206340a7813b124e031c016807b0f920ea41c383e102b2036c1b4812101ea02920acc6c91a4501ee157805f00f5053e0148481071623b46f283e0825f0abc00d812f037d04de2c6802f0b1d01ae017806a822f045442784a2822b12442478842818f064412781be813b214c42d8bb51095021e28e8549010d022601c8035049e06fc46d835e80f701ec09d89e4810f131c4d98d270b360df4510404b88a211742db403f9a3e12ea018c6f30e1d00be01f802f0ae2021c635803f010e00c401785711c96068a018c03f010e012c04e802f0ae2264466780891bda00c205ac6530faa1b4a018c8351096218441288151b361bc4132829b0061012e01f808709ee00bc2b88991199e022404e804b18be068a044c02f0ae2235c0c4803b02420474044409d98de053a044c8d9117214642738c34810f00fc01787290e5a021c04480b5104a027441a40b5807e021c2038089005e031c21c872d0b221c2427b80b51056205c263811510620fe43de8299105211ec508838f047608945704115943219045cd40c7805e15c42e340b5807e021c05a809d813a303a05ac03f010e02243f9409d8c821232044c4070d3a00bc2b888af1be614645fe8d5a810f00bc3948803007e021c04e802f0e5a02243fa409d805e15c408980c7123602d2044c02f0ae200fc0438113013a1fcc08a85f301121b94373826b022e0a5401d8d13067a197c49a828a822f0b84378826f0c32303c0a88289184e1fe42f98acf098e22dc3a7875312621e143c6875705fe2aa2044c2e10de200bc30c85910e1213dc61387f902a21bc424784c701120fe208ac02f0ae2031c3ff40d996be036435c41138d3e38da063c9e10676071204ec02f0ae222740d94087805e1cb4394803f199e031c04388250de20272018ca6d11922b2c29b8030810f00bc3968ccf0ae213dc02580b50b5a10240438809100e044c01d869f1192303c28d86410a2a36346de4113805e15c408d85410a29021e017872d0fea13dc01785710e5a333c02580b500ce0a6c089802f0e5a333c27b8571009602d44108c85053600bc2b885ad0812019c13f828105f205b40bc89d70fd21a7c31b803b00b2021c6ca800e8227099449f40b5805e) (q (ReplayFast.packedGroup 6 0x1fdc0098099068e04cc7268cad0ff9085640082f90fea08fc150865f0d1a085440142a18e4e1c7c2bb8d190e6d08fe12288030d1a3462047c4d300e2125c2598425039e2a545e48bbd071e151c3fe8805011e0be439089e10e4e1ca4400865f0473200c10ec245042b17f4671408f811e01c437788a1050629b44bf86e502da05d462c803310f220043c6874d07da0854322862e83d315f4658803a82571fc43fa82970fce1fec09587f10fb201c4269802f100a1abc32f87f502be1a945a682830dc21b9c134816d043a233c4de84b310f20e3c39e85e9072218143fb412b8fce1fc43fa82970ff600bc40286af0cbe057c3ec87f906aa2d3409582390ffa358c61682a1100608fc55981e90fed08e62b688d900ce2c7c13f8477190907a600981330542026404d834b08c608e4034806d01c22a9a095c7e70fea1fec017880506aa1fe43f882970d5e197c0af85d30fb2130c1e786190d861fdc009860103d204ac40186c902660a8404c8463047201b43d746c98ff61fe432f802f100a1fc43fe856d0c9e18ec7058c85195627f45b684490ec104ae3fa87fb005e20141228c2d0cde19c45398b6102561d843ab82db126232ac2088cb48d872acc2738803185a1ff21e7c4c30ff2197c3fd802f100a174c3f882970fce2004433867b0cf223743fb80130c021c4c0f487c116e61d143b087ad02660f3c04d834b08d23862357c7090bc3057c50a45c78e121ffc2e387f08a8b15dc25c883b1929136e29384da804b149c01242c18a6a1c1213ac2750dd1011e2a485210e0a07cc02341018b121512023c4cb092e12c42f083c70dd21404080804712620b0468646ab8e5e096c35546ad8c8e276c62e8b2512991aae2428ca68d531ca44d386a38afa1c7234ec68d11290b3639582cc8d2b1b4c50e86ae8367099c0d9468b855a33c225ac4bd0972020c25a407f876a0edc03f468989da16e2332c567185518fe12c802c8c6b15f439140cf819e046c00440cf9b7a046c067458f827e163a319c59b0b3a107c49e462391e219f45bf428b98c20a2a30fc60d00d504e60818138816b1a1458b80b51549158e2b1830b0e250f560a3872f07a917566e58b8e8b8b11c435f4585821a1c4a182c4550b0904ae182812b069915ae37285d5050103fe248851d09461bbc38280e109421c0421181f312621dc42808041017203fc2ce45258a720bea28ac5371ada108c4cc43b9984e0ee4498891f16e61c42285c30b1375106e33883090e210fde2ac81030b3900960128b8c82330ab4275811887af13a454040d58dd6035206cc6eb01b10cde267833687771bcc30f41d789b2075a1cec6f70a150b7e26f88f4844f089c72a40c5801e3832030c6970c71003e062800e80bf017c007403d807a003a005c00b00c1018e0058062819f002c06740d180160342004c009019d0236004808c857705940dc81bb0c26007a0f0c51d15e5075e2488948832f1244292841b0941058e3968c6f05bd01d603a8b0a82bf0c1c3f84159892220b2087c7d70e0103a630381590085032e718862280b300bc32780590196200c51887ff100a1ff43f980d99306155c541854080b3016401781630c9e032c5188b3b01a619040cb80d9109a211c40d85f30cd21c3c21e828902a2298c38840d98c82193c59d80d3005e032c0b1805901d2065c2c884f7091e28c426380d9104e218c144815107f217cc3a687bd0f72075c21e856b021e12cc715815e83af2b84601839d02bf175c0f040d9898e123c46780d910422a0c144815102bd0366263848f119e17cc33488bb1306036435c86bb0222086c3ab875b0f6e24c43c2847104820aec1cc81550305065e518886910c220944258abb0e060b8c4cc850b0a6e057e0af893081d3193c074880282bf298c4dd875680b3195c6ba8b3b1b7e15b402c851508120306060800e81d303a40b187fe81d300bc0658a311676034c32080e9104e17cc334870f0e060a2435d85df142a07ac5f88b2481d300bc402802f019628c43348711005e032c5188b3b01a60c4c33485f30e1e0a240a88b250bbd01660b186571aea032c0178b3b0caa193c3208dbf0ada36bc02c86350a2a00ec07387cd0e66057c2b68515001a00bc0ca8b1f09d2357425c85b108c20f5c07482af1006201464281970fd220843348cca832f1fc43f38d8f0ffd065625d84c109ce0eea0afc1950b96057a0b1c3f702c6101c31981d70076065c2e285e683af058c32b805882c70fdc00486571aea032c6df81d702c618fc5528665006e15bc63f4665801a330a0b1c69902c600ea0ebc1d71c4d0fde32b8d7507ee003c6038e170812389c2e28df087ef00bc32b8d7501962cec06085151b5e145c2a3856d0ae618cc01d85c51b9232341c78af5109a203451a881a819700bc40280cb0cca2cec06186571aea145c2a383f68ccb032c59d86410cca030c16d8641170e04943448d41199a00ea344c02f0a36266440246658e061c1c297889287ef18d416c82f91559032e59d80c30cae032c59481da81972cec06188bf0cae0774065800f093e03dc6e640cb83ba101c28c80ed019600b41fb800e8cb7123c26388ce8ca70e1c71c4637828e13b42d8462380761a64487462189aa128a30ec055168d143e26583d90a1d178606e80e5078d173e0928de0860f1fd418388048b930ed42f245c78ba6) (ReplayFast.packedGroup 6 0x13041da8cf9030e0a4c4e180a3050e003c0cd41af8bfa06ba11cc23910f11e261bc8d228ad715ac2594783938603123bfcbcd05850e7e2ed85df0b7a0e7a3bdc63915821b523bac66b15dd1dc62368ae68dbb038425143c5862e3052011c1f30f2a1f1c01182ea81d719a41e289770e1e0be403386dd126a0a4205fc647161101263958049017e0402024c72b17d60122004c0eb00111dbe3468ada8e2b1d5c5dd83ca89cb139448a4201890a1ca410045a58da6169436a455b8e2a0b62181c2ab060509e6574827889c7096c2ad4451890a183c36844258bf22efc2dd862314de31744ed8111063506c619081b083431cb422881a1084a1a8401d42c189c6026c160476995061d5c1fc476781ba16823aec1491c211d5665183d68e97096c21a47438afa1cda065c6eb119e14543ac40a5855e017c052402b8c0a1a5c0658d010bca0ce40c6802a8e6733ac65c472599d62b6a391c605075e022c58183871c5a0dea38ec1650c0e324220fc6850da90dce1fb837287e717dc4b840478df214844e983f3008d035637589bf0b361c0438280d5083e229a34fc8ed161916b62d689a700760404658409380a21a1404945498c963114381449f854e2a4a1e3c69f02010d462a483c6859b0cb4197803b06a2127c16646cd80661e4a0b8c25b1815011662a8171008914ce1af86cd06c50e5629983948b83158c2b0875680df371c03742438486170236bc63b19321b5a056c13d010202b238cc03b08fa15d46e8406380c6360a38bc2e514c510b600782d2875b2dcc498419d805e1a5c2f385e5075a0ea4216822903391c5607580ce8a0f141c4be47078762274237dcab917ad029e05380e700a506f60de81fd037d0806304868d0c6a0802378c66f10f11bbe18b877e8d9f0de436746e18f3a321a1f5c3eb13210c1638f83050c710fae1f58bc68d9f0ec46ee4137807200d409b46cb8f0a060a143c28700a51b264838ceb191a00ea20bccab100903962f980e50de619a421e870e81cb255c2f986c90d96044443c86f30cd228dc6e089eb0e0203940f284170e991b2e37988ba8d9319a435d820f12851b0e3348bf10d751abe01d83331a2918966c184ba889332ec1b043dd8c2a0f72065c60d01950dbe0a384eb06de16e2024c72b0b5a1aba022c265110628d41888a6716a22dc42248a9900660124022878d0dd2271416481e50c49097e110825e86e70f644df837281ff207407f881e8d83131c36042c385860b2406b81068d832d6c453462189221474310450f8dd6143a1b7c4851a6a0dbc6514689828e1a22357c72500751ab62fd89468d5333ac66e46a5875e237430286a10bd62eac6e4469d8c1a0ebc27584b48cc31c7c38e8d51020118f6156890a8c6b1824112462f898e136441b45ff8dba176a2f4c58d0ff9173e01a8037047e0b5a2e3c5f30cc21ae22d5c9eb125a28522a2c72d0a89163e30a8485134a15f41ae86ab04b61a4c01d813f0b1e127c2da41e98e521aa44d3869303d113f612d82af09f9156e30888ea848f2fc41234511827e16ac2c08d4e898b139454840518d0a014225fc0a5015213b40104477828e11dc21a447f94c2184423bc47d143a1b6450f849f0d81118e5c7885288af1cb462f8456834715dc3968e4b0345117639686970849115e39684250342223a0d1c72d18da068a223cd1d0c69109638f871d065a15f220ac6870c750fb6427870487d737fc2e743cf8a561c121b7c2530e5e051c21a8367093e33ba13fc53d1aea368c0e9850d080e09fc16c435b803e28221a5cb4f00750d1e233854b0b3501a6034828083c3153c0f0433b84d61ba2183c7430e9e1ddc3a0836f16dd0c0e6ed8dc50519026e06e80e101350a8632286ac852f149c428428388fe0e2c1f3427f8aa233d213cc63b0c7a115c205423f99ee0b4211cc7a10709085638f8c8b0e3905762ff82410c962512095c60d124902e637a8b12812737c464c86d4811f138c2a48bb501260f1a046c3af0c0a17ac17b815d011e04ac3e884c1163e023409080b9082a3382095c6050bd60bdc0ae8923020237fc26285cf0af2047c05cc00105b21fca047c90509d6023a050c90509d60ebc047c8dd0c0a020c25c845d19e501b63f3808f0ffe1fc43ec87f5052e1e243f9806d0ff600bc40286af0dd6171c38d865f11fa151c288406d8fea05e403687f909a601c424b84b3152a0d6a036c6ef0fea01b42a3823f11fa2012036c0a100da01a403386ef0fea17e40bc80b914da09f437282670bba25b41c78447097e130c4bf8527171a2abc049827881731fd417c830706061c9c32f85df13ba35341c781c7100212fc3fb84e7067d02863fa85f902f20a0c14082f9060e1b9411f89df12d9023e3ec87f10fea0a5c3f3812b0dde023c3fc80a1100a057c5a68be911fa24342b188d114da25fc2a387fd042a019c13f82830dce09a40ba875110f21ddc3a6873d017214a41f58504842b0cec26d87f6814304ac2ea87f50fb204ac3f887e7052e023c3fc823f0142019c26e8214814308e40508800847338843f38239112a2be401d42398cbe1a3411c42158fea023c3fc823f1c421bbc1508801042a09fc1418a6d12fe1b940b6817519ca00ec07e869d112a0fb43be8bda8543388434b89e1112a0be401d828302da156a11fc5470aee1ff429084d6842b0be43fa8215075e))) (q (ReplayFast.packedGroup 6 0x149207cc0f90af508ae3c587008453180424f4221854e13920fcc6010989077e25685ce83bb1bd42b141178c26045a06dc60d01b507361938c96837b2984181414f8e56163a095c6050ca50466347845e80f31cac03c41158c263022075c605029d02b61c38b18809f006c306812a805f294443782950fea0a943ec81cd10d61fe42f48119015a06f43fb801b005e201408a87ff009e200c4398ab9130625dc07586f700ce187c3f9826105210456306812b04a20a62017c1cd005e045443787f9023217a443582950bd906f60e687f9023206f20e6ca5110de1fd415287d906aa32ba0dec7fd09be21bc14a84ab0bd206f40e687fe83ab33ac21b41cd895629444378295039a12c40338908839b294443782950dbe0454017880506821c4a0dec4ab1362019c1488af705f21b7c08a88e30b0d04663fe84ab0bd22944437816d03261ffc08c87f70bee0e64703411994a221bc0c987ff02da1fd415287d9095617a4027880310e604644028ab90bfe260a08cc4ab005e1fec52887f5054a1f6400d87fd10d60a545da80670a3a316c30e8350815b21bc15287d901020a5467f829110de0ccc20b40778a321fea035c5f70732138403b867d0cfe1db2027c7f500d6002c402804f09da13ac0ea404f80d6002c40287f510de013c3f981bd082e0c043fd8547176e0f043fc83d70ff9013e035800b100a1fd4528886f009e1ff408c805992ca1fe2027c06b001620144378a510c2a394400d8295036a02b42428a1300b21fe401d8205074a116402782f9176e37cc3fd41bd80d600bc4378a510c2a394400d8295082e151c54085e9015a291c01d412b832604ac0de8ba9138d039e02c886f0fea00bc3fd857d17421d243f9404f90de0a54525807d009e02aa02cc05900d61fd415287d910de0a54448833d135d016632f886f14a21fd415287d900d606d43fc878b100a1c44387898517ae0be42a387f30ff6320401d840700b209fc5f981dc80d71fd415287d914a221bc03580e7036b0f5c651818f036901ae03587fb0ffa20043ff886f039a0fbc40241cd80120342073c06b022a1fe43fd87ff100216ec3fa878b054a1f6452881a510de09bc0ef867317be19dc33a80090fe607343fb84cf0bee0e64374826b0bba24ac2af8bfa80d720043ff802f00d6039c40241df8ff21fd43ff8a5110de1fec5eb88050012372c15287d917ae201440083f30fee39340e6c6151ca21ca435740e790061df4072406b90021fd43c582a50fb21ffc528886f052a00bc4028673039a1fe40ea806b07e61fda035c06b0036284c24284ed06ea0f9c2b7845308b608146ba85130b62039c5ec41d58ff225943fe41cd810a2e8c08c87f70bee27a44a641b5810a0ab4147419f8be6176a0bdcd830e8505665a98000829b14843fe406f80de1792087c3ab02f60a4a07fc9070075033e33083048167185400d84ed06e9002e00587290d0e02cc24586a28167002c39489fe80171a1c327800b0c721e2c1f4802f0ff61c2413b884f1b4a151c27f400b8d0e193c31c83e9019e012400580b3021e053411587270a8e1e2c01787fb109e382407f84ff119205620a6c6870c9e033c31c810f016600bc0808bd10e4e05341bb803b0ba204843018d7e829b1a1c393864f019e18e4087804908a6098c04284c0821f225462181d9007604040cf400b8c9e1a1c0248639019e00bc00587270916043c19a8339059e0b2c01d814d080a114c1fd84c10a7e09e45f380fa821f0124068c02f109e169a005c64f0d0e19840248639019e00bc3fd86190a8e162c0808589029a076411381cd021e183c36a853f084e102c01682f10016034407d410f87d21ac43f2810f0fba1f7c42788c8821f1e2c4278705021e140c6bc81b503e6035c2cd882908d22f920dac4d71af102ce307802f009213ac0da8427089602cc1bb8b190f3a17420dac4eb0daa08840fa825d00360f941f383ab06ed067e20284531b06130209bc78b0e09033e3278414801304dc596833500120a4c114815b13c62804146802f0e1203340f4819f109e064c0da82ad0ba2358c1be80cf04ee128209bc13705b61e2c017870508c627c414b419f833e1a3468c8ba108b207e401d413783d20b6c3c5802f07d9033e08084bb174213041e9869311e5002619a802f0012156c1684009866a002416982db013b00bc3c583f10e0900260178335001202741168ba100721fec6de80cf0052103c0ea8137096e02141bd884f1ac60df424884a083ab002401780b1066a02741168ba10a8e1fec384878b0aee09dc1f88500813b34540ef8027019d002619a802f0012075404e40099a6e002204ec1c3013a07a4066c02f0ff6149c6b9409d8f262e8404e808b019a00ea04ec793174221ac017878b013a21241428794813b197c033802f0ff6294c5da88590f2a13e4318862b0b76190c42b868d01391e56033802f0e0a24bc16d809d11ca1a4c08d803a8f27019c2a38101005e1fec4358a530ff10026168800905b11b8637085d08f171e2c63b474380be014a38fc33511361c7c3a187268f1700bc37588048d5f006c30a802f090a13b42be85b70b5e0f9c07984330a85199e346879a8a83155c2a041f7805e1fea098c1311455056e0ad81f68c6700dc01a86ae895f199c64f42878b3612bc21d8632833706942fc82b7175e250a051c0851502) (q (ReplayFast.packedGroup 6 0x200c02a8049003a1f9c0088591005e1ffc4b1816d02f21fc4042810f0979012600881f7009200ac2c8802f0fea006c30987d91ac604cc04c80670202147446284d6820316443fc85e91a4e253c2cf4055808e004401587f50b2200bc26183db00aa006c3ec81330132019c278802b0fea07dc28e89e709ad011e0fb887300561fd440180490b2200bc3ff804709860154309808709d61f64099851d0c42078426b83470b42016c2a3846108da0f845ee838f074e0d341a7897305f20b7416d88010e4e1fcc44880dd93b210b2043c0870ff1015601587f507861ffc0fb80550ff2349c1cd87f9092e16442f484c309e214743108b7509422f840cb8091158a29a202ac02b0fea200c3f382450b22130c0fb870909d602dc03687d9056e119c1378c2d0f62078417c82dd05b61fcc18e8c4b13c62f02023c1f7009216440238055100621cc3ff81f7016e11841ef838f075625cc40084fb005607dc3c5814d0e6e1c146e586611aa60f1c19f40b78fce00ac3fa880310e6265c598864100f3197c5ef87370cc101560fb80490b221fe443585e91a4e0e3c1ef8461029a166a023c02b0fea07dc30983e708c2135428e80870ff216840238ab480930df424884d519ad011e309859116322b741f183e7074e00a421885d102ca360c310805516790106039873c800f0104003402b808e012403c87fd09aa200c03c87fd03ee274c324878b029a1c140f98047095604b43f88345068e00ac2a781010fb203743a680b714b61ea443c885d0b421acc23786b70fee1a743ff8181073d037608087d90056151c401878b00f21ff40fb814d0e0a35cc023824901ba1fcc2d0832508de1c9c3fb822f112104063c5807903ee0534382812d0fe20a7c10780b780f21ff40fb802b0a9e200c0a6834713a619243c5870503e635cc09687f1068a229c3a68d3310f2293c0b6818102ea1ffc3f386971a0100ae0fb8079100605343fe834713a619243c5870503e619046b98047025a1fc41a289c9137e16743fb88a70e9a24c469980b70eae296c105829f0202293c0c081750ffe1f9c01589e0816f07dc07e80b711222b42023c12d0fe201e43fe834503ee1fe443585e9039e2ed402388030f1605344e989bf0e0a07cc09a404780f207dc0058047100104b60fb8079025a200c00588010092011e3fe87f90bd2011a03cc14f00f2058c066407980f2053e39681a3034208340b982110fce053c3fb85f70ffe1a3422342118346068410681730e5a18042fc87f70ffe121431a857d19d1083626883d510b906860d1872d1006068446b820c8343068443941a3865a0cbc65281a309a205cc108880310e617ec3508cb90fed08462f8832d194a0cbc396869308fa1b6412d87e70c0217e43fb87330ffd068e196857d194a1cb40a381a30fee084423e85b5059a05c442e87e70c0205ca108cca5065a15f40d187f7028e200c2fd820d09d21512106c1f7078208343ff845d07a62002106c1f70ff2125c0b9820d0afa13443f88325194a1fcc64286fd03461fdc37485bd066d068e23d84ed082505ce0b981a3065505ce3f8821102e607a4642417383ee002c40087e704fa0be41b687f9092e05cc1f4436d801620042bb836d19d2197c70f87fe84fb09f444b816d0ede1ffa195c1f70ff21fc4396880307821e2c17c832d064a32942be87f3190a10e452788a10a0e05b43ec87ff028e117435085ef1ae611344ad41a39006068c1f688008423084402487f88423053c3fb87f103ee125c10883d50fb228bc038854712f633a43ff421184b61cb4652869308fa288a106c85d0e5a0cb412783bc825b04b43fe834503ee1fe443585e9092e1e2c0a684ff1a4e26fc4e987910e0a0d1c1b88419114e0fd41798680825b1ac410687f70d4a21cc3ff87fd03ee1e2c0a689d30e0a35cc3208211025a083e0708b8c825b1ff435881f7029a35cc3c5870513a607cc107808501161f644488cd90a8e0404105812c84230cac2618d6315023424080818f1b61083e3fe81f713a619243c5814d0e0a07cc49887a70e9a12ac106832b068e1dd45ce839e841b1ff419586b1068a07dc26f846f0f1605342d089d313921c146b98347025207cc32485470a9e163406e811313c21c9c66f8931114e00ec3ff865f0eae022c2fa820f0422049c106819f01621b9416443ed83ee0f4e293892e87831cb41e088d70ff10f0639683d307821c821e9c7e70fe20f4c1f4c1a10ffd0f4e6a4845710010f063f8857d03ee125c2a3824f07a60abc1e043d38afa0cb439681f7092e151c1b38147078328bc3ec43bd852a2d242684047892e011c32289d2874b236c392428b83320a2a1c0c143059616c2125c5670b0a26c2123c2470495024e301809286ef0ed436743758aa6143a13fc31f04fd039632180e4804f009c6d1435189ee150a1a0c4f7081d0cf627b840a8673145c3fd43279b261fea187cd5b0ff5030606087fa860b100c3fd43038a1a1fea061c0c30ff5032606487fa85ff160c3fd42f78ae61fea178c56f0ff50b3e2b687fa859714f43fd42bf8a761fea153c4070ff50a662bf87fa852f10243fd429188021fea147c00d076a0bda142c6f50701024e327809284ff0aac17f42798a4e0afa03dc60d00f508d611a83bc84ef00e4187426b85c61c5a131c6f50b8102fe37680be84c31cbc23b422d89ba) (ReplayFast.packedGroup 6 0xe2100c46f0bf616443c587310d7e08dc4ea8368807300e44028641187100e63fe88050c8200e440089991822146c0e741fd8036184c23d84ed1416113c4f941e58bf61c0c14481fd0d7500e63f8886f10ba1ff42688147100a00e440181a5068a18643318b8b03ca07dc0168d8b082211e431b87f70bf624bc29c89f119c607f660e81eb0e7d07de40286630de62174437829504aa081c501835e83cb151c4ab40398c82217430888ed0cb2193c0fb803910ba21bc12d829509a209843fe4039900a2004069878b10ba1844437825b00721fc41a284d1053e07f4483812f03ca1fda0fec86f028220143f882950ff2238c48082f90fe632ec1af41e589be1ffc38d85f7072a1c0c6e08a7113f6079456141f78c8200220facbef007507c60618c9c83d3181c27485c91a02063431241e18262073e15381bf85e232220d7c5590aae1c2c38686bd03da2fc43668246835b1534290837283470a4464441178be61344275885d003621bc14a8613022e2c641f1838f0076093c47d81be80c730fc03141a1854e18e20cec4fd0c2a096c118812f0d1e036a0cbc0c3067106260d882d282ef297c5de41758f162aea0b9c78b184d058e1878c9c829b00e401b868f0c0632e468c84370daa0ecc0a6825c82b70cec673414f876a0dea0a6c91d03fa174209ac6030d9104c615f82cb005904b639784e282370afc165863f0e5e287436d81b11c35044e06482f71939043e23e82f10b69025604a803a821b07d412682d6820b202c01d4101890a260207fc6110e5e096c09f88eb0919039e03b8c9d0856062205bc03b1c0637c405b408f851e023c48c40d18de61ba430d870e814b050405240cf818a34541da811b023e1302066c6110d2a1b4c1198a0c816f0c3c16c40b18a8e129204fc03502b6077a04ec0a3010a3624030409581920b4a047c0610d223232043c4f50971018617f82990075017629882fa8017004400387fd00160174043808f1a260024320806106f21014569803a811f1e2c0fb8c0100561fd402387e700aa200c3f887cf0fe6021c02e800b001a00443208061169e1e22043c05501990176023802b00aa200c008865f0d2e20043fa821d0fcd015600387fd0e52004434686030429002e00880070ffa002c40181e90fe61ca4346802b0fea01541008609090a199c36c886f0fe208dc5264055800e1ff400588030e520044346802b008e180c68c8d1b0469011e00880070ffa002c40187290d1a3474351400b8012004435881f70f161df434b835513c2151c023400983ee1e2c60040078022002c3fb802b0b221fd42e981f716021244310851d094201742cd80070d4a1fe46938ac515ca10ec02a400783ee004401587f500161fdc30285910a3a017426b87d9010e124458084a11c9e188400487f1033a200437c8a7f0366001c28040878d3a006c043405d80161fdc00885910c0a00ac01780090a8e16341d786a50bd61fc40b6828100ce283a005c02b0b22004400588030d1a01742a3858d01a22254710860301fd0176005805d03ee137c01587f500f31674099802480bb16440a681f68017002c400879103ed002e015859100161cdc26f802b0fea164400588030bf6004434b81f711c226443fc85e9019e25ac693851f0c823962004c591002200ac0fb800910061cdc02e87f713921e442a38991100101760158591001207dc0a68737002218141f58d7280ab147426a86210b221fe42f48af5011e2f841d0805d0ed61eb2004c1f70a3a00ac3fa85910016200437289d3119203443228647001201e43f84011802200ac6e5809c80231ffc008800b100216ec00480550fe21914323802b0fea0ae40fb800b10021be4248852700f21ca42d687f9098e31c46b684a304d2099c488830680f3149c24886f90ffa2c043108b9303661284613830680ab07dc008800b10021be460040118ffe00ac3fa880310e601543c580790fe6004440080090efa16ec4f885c70fe21c0417482e7083a1d4c31484af13ba0252008c0790fe61e2c02a80110ffa00ac3fa880310e61ffc0fb861901621fc461189dd0922027c2938b8f184e0a243fc82db12621d3c2bb82f30f4602dc1aa8727112210b41b5873904f22e3425384d9070902de1aa89d8816301e43f9878b00aa00ac3fa880310e61c7c4488c23066a18640fb84910a4e2e3c613828905b624c447289d905e602c400785010a0a0dac15e4079805607dc6b58b8e80ab01542a38bdf10061ffc336866b0cbe00443fe802b0fea1c9c17c80790e3e044c3f98dcb01ce319c5cd40798cbe151c39382f90f1600ac3fa81f710de149c1c9870110f21ad4082405597be197c0fb80498f16011e293849118410046439802b0fea200c00887f709be11bc0fb8047034a01541e683c9009207b435e8aed15e208f416f85a10a9e152c2918758809307dc2c8804880ab07dc00887f70ffe21cc01587f5100616441cb8055009313ec024405588de137c0f686bd047a01542a788790a5a075c09885a080ab11bc2cf851f026101260fb80110fee1ffc0158591099201e43fc404783ee00443fb87ff1006164426487f908de02da008c02b0b2200bc3fa880310e61ffc0fb80470022015402487e7048a04043fc886b0bd2125c0d681af1a4e2ed40bb85d71662257c0f88287077e148c0868a488203011c439802b0fea)))) (q (q (ReplayFast.packedGroup 6 0x3222023c2a7004e078201ecb4f188618e41538297052206c401d8cbb0859008e33886f08013134404887f110de0d1442e8047100a1e2c05787f7012a1ff426f80090ff217a401e880312de0b7c3898535062e0c645bc8ad4801302243f9802310ba21bc031832303620edc004860b19d61792004c0a501121fcc4378063036202bc3fb80950ffa137c42e8047100a1e2c011800909a202441a28295100608040d6877d01bb1a640d040a581121fcc43780630362008c05787f7012a1ff426f885d008e20143c5800909a202441a2812906ae0d4c052880308de181c6e380dc814b182c50e4063812a2174023802300c60b6c268886f052a02941b0898f0e62182c48381f481bb06b42d0859f0a36151c64440a5815e1fdc04a87fd09be2174023806305b621bc14a823704b6200c39885fb08de0d8c35f81290dfe168204ac06305b62174268886f052a1d2c268886f028e02bc3fb87f101121fcc42e8047100a1e2c011806305b600240d28345100602943fc84e9018e1df45a780950c0e06c401d84cd01b9031e6088701059e146c25c8c890b620edc3f740a5900a0a2426c87f305b62d6c360879903ca30440f1865f156e04c403d80a50c7102be42e802309a221bc14a80af009a1ff2057c4d110ba008c34e87f9099616344378047100a0d1429780d4809b051c276804c811300f440180630fe20b94171885d008e2014188878b0046134438985470512285460e874d0cbe150405787fd03d21fe201ec02310de134442e806305b6096c004860b007a07d41aa898e807b1a3c50386d480471fc43c5886f011200f401680d310ba011c402802310062ae443987ff00c60d141448a87114e30643cc403d90ba011c402802310061ffc01e80e5100100f642e87f1008e20140118803157221cc3ff806305b61e2c4ee8a87078a1c443f982f904e20c644ec819f0bbe0a743ad85bd071e1d0401e838907fe0dea044c85d0fe2011c40280231572018c16d800910de09540b48209011220040e988830fe5022642e8047100a008c40180e50ffd008e3ff806305b60024268885d10de0a5412d80230be217dc3fb801b033a045409780890daa0504240802c804721743f88047100a1ffc01188010ce635341388994804721743f88047100a018c16d829509a221bc12d84350ffa1ac404883450c322c043c58c4713f60f143a287cb0eae30e40f980230c9a092456a8c36815b18e46f580a5852200b201fcca3007d018e42e87f1008e201405288030dd6031c29b853900c61fe424784c7119e1c0c60e89bd0c961d62031c0c70a4e146c268886f015a1ff40a384e9059e16c423080630be2031c29c853710ba1fc402388050dd6029440181a510de0d143818c1d0c961cfc3038ab90d79018e06385390a4e14dc28d84d110de1fc405687fd028e217402388050dd6029440182950e06393460e864b0e9a02bc3fc84e9059e018c2d88c8905222b7a057c65b137a21e2031c14709da282c24380af00c5031e42e804712522012057c1fd015d029605287fd015b217402388050dd6359a054c70f12ba166a052c86f06aa083204ac575076e12e203dc0c303b603ec02f82970671002642e87f1008e201404a80a90c9e2ae4401866f0f1621bc2688b3b028219540048641052a02b403d80a50fee08043fe84e90ff226643818c11137a146c16d876906c61fcc2d181f0814b181c00d84ed018e1c74218803b01d6326c052407b8c820024054864f0caa2cec42e8047100a025455c80ad100619bc43784d102820a5417c81b10fe603dc3fb801b09da1c74218807a81ef1e2c40282010e261ff427487f901b7159c3b440ad90ba011c3c5886f09a205044018805052a01343fb848901b6080417c81b10ffa1c4c3f98547160a0e02026c01b141618b438e804d075202b206dc85d008e1e2c43784d10282200c40282950fee122410087fd0e06304416d838106be0bdc127803a8153025442e87f1008e201426880090c8221bc14a8ab70e36096c30888ed0282036c07b835f041a07dc07a87f301520c4455685e900fe12d207bc141008e20141d28121023a049405480f71822327206dc86f10ba1fc400484d1008e025455b88050e3623b406980db0cb2200433d8679053e0d1408b803b01fa2b541aa87f709b22174437825b09a208343fe84ef0a5e042c2a3859c822f21740238095100a1c6c32f8d1c812b1fc442e8047100a13440048641034a21bc1a28295022e193c32a8b3b1006034c0a0878b03ca1fdc00d8613015e1fe4263821105f209cc1888bbd0fe632ec0448094822f081c42e813b0fee184c08b413b90ba1fc40238805052a21bc26882f906221fcc0fb8803062e09cc320834509b204ec2fd87f912ee08ec58e87971c9a1aec5ad81eb05d507de476814105de14ca09dc85d008e219c400880509a2190443788030bf61ab43fe814709d207dc35c870f08c2151c6c585b0822f1fc442e8047100a0c443f984d1001221bc14a82151006083c3fc80af0d3a04ec0a081170ffd085600d825b11da036c097814105de0222107c86f10ba134408a801b008e20144008803189a1ff427682830cb9081e108885c815f13ac00d8207041e02bc01d806301ea0222108c047142a2012107c083040f13ac316410b8276263c04182070216049a01cc01b0c263122004c6410012) (q (ReplayFast.packedGroup 6 0xb3c43e810104b204c2046ccbb005a072c11f407984b604b43978cbb019a23b40a2810f01f501663278254801b1ff405d86b1001a20142a685d30a4201640e2807901a90166290886b06c6274c13287f8801b201405d8133015206ec02c87350c06241c006808d04ee0a6c0bfc65f0bc10036301817f026a0bfc0064133900a02a439a80bb0c0606ec099805980b21fd2099c1c7120e2fbc030803b01fa032464e851b133204dc16f864103e61fd419a81a1100102a605487fc801b0324319800d01cd01060d9804081530d1405d80a90392035606a8804815302ec05481330c06070c09488048387241c04781b1016e00d417f81c2838f21ac70482e11ac506fe301868500a2193c01e86390f3a371c2e88877038d04ce054820e81ab14842a680d4815302ec40281c904b60d143018275026606fc2978c3906ea19045f780a90a8e1fe40e1c907036200ec0648077193a03e447741bf8fe6092439d81c28267096c30186850c9e107c099803d037e17441e88932839321ac0e2ce090142358a0e1c7f30fe220044fc8883017e0e541d641338c061a1412f40bb900a1ff405d813282ff04542a882a5038502ee40287fd0176000426a83450a5e04dc16d820f0ffe1f9c06a83570a8e15340bf8800817720143fe80bb0267135409941c38aa207dc01d8a2d06660b4a099c6b10a5e30e41b1813705be07cc3ff87f502e6305c19a875717ca1d8c2118c37094212a40998d24837714bc19340bb8ffa02ec094c345025102ee05d81bb0ff9042e08a8def0c7618e4056810b03b20a9c1778270837718440dd418986d206244e08cbb060a0ec41c4837a8377135425582b904b60d1413a8c390a5e19041b1813705be02a416d81f30a8e05fc0c488010fe21ffc2dd8c5d072a0f140dd87990e8a250c46980e10f5a17dc0e284a883130c7c5d2823682ff045403b82a7031102ee05d87fc82530dd43fc40bb868a02ec3ff87f3100214bc26a8c3901aa02fc32285570492298c62e40bb84b6184435886190c9e1ffc3f98b010a5e30e413a8363049237541a0839d05b60b8c019875117ca1e343bb8423186e05fc25081290dce125470880bb05f2298416481c30ae105fe3f887ff0fe632146b8831118aa299c30c8acb058605fc0e4425f8c9e1dea0a7c113022a073c0a741a196961a145a7863904f22b040d04149863e2e9455082d10292097c1b243219332274c28d81f68323064434d832103b22d521b4c555039a246a0f2c78b03c906ee3c581ba82b71e2c0ad40a58f160292084c78b0211031e3c580c681531e2c05443638f160fda160c78b05810d7e3c5854883671e2c0d940458f1601121abc78b08490d4e3c586c2848f1e2c12343078f160c1a161c78b05850d3e3c5891086971e2c5a843478f162dda1a1c78b0c450d063c58c46867f1e2c332433b8f16142a19cc78b08350cde3c5865a866b1e2c1dc432f8f160e4a0aac78b02a90a763c5829c865b1e2c1ec42898f160a22195c78b14d90c9e3c58dce864b1e2c546431d8f162dba187c78b11990c0e3c58c70800b1e2c00242fb8f16233a179c78b17e1040e3c5810285db1e2c5ab42eb8f16234216fc78b152d0b763c589fa85b31e2c37442d78f1610fa16ac78b0a090b163c582c485931e2c16442c78f160b1a166c78b0c610af63c5862684eb153413a42a580c20a9c03b429f8f161c0a147c4cf185d095639785810da21b4c23e825484c71e2c131893105d20f3a143c78b186509f63c586490a521c0206ec0dd069509e63688ac10c71089e342863b0c12121411e86d5044e326213ac78b13a6148432080a884e71e2c24b855d17ae233c33283d90f5d09c6216803a84cb125c2ae83bb0885098617c89ec84bb051407d425584a600ea125c327024d08f624286090da1060e2df8b31030504e63c58138833b1e2c247865b033a2994117423b8f1630744f580750cb608bc3ab81eb0f6e171211bc75d1541063e397814705fa1d5208bc25b06ba1cbc154820d022e063c3538ca318c508d63c5872f0d5619046008701059e146c43e42338f16092a08ac0c30ca20452117c78b0cca032a10ec2cf0975086e16787d081f70bbc07d41d58e5e096c154820d03a908560648113166604c2108c51106c9083e00087f2841b04fc194836681f706c41b2402781f60a9c013420988de06ba103c2070fcd07de03081f6840f2ae45fc87fe84031bdc5438c5514ce0994188877e83ef256464e80c9007507c614b837706f507a648987e683cb1fe41a187fe809b0abc02641e1843608a20edc0731779071e214833c837f01445f78bd08377124c13a415b87060dfc0ad893083730a5409d8a51121202040ea41ad8cbe114430b41a18c161b5a0cfc2cf07ad06765af8a76830304ec0da8a5082cb0b3c25c414f8aa200ea03ac56700e9042600183710211045608a80c90b0105063fc855d082d04ee3fa82a50fb1013e156804e825f201437d87f8824b09b439e4121829e0d0401b84551325047618281be822f06e40dd8615003d0456061810b14820c3a085c2970c7103ee0e98d8103620c0c16a40f793ba03dc2de874081ef27742ed85d90302071a057c4e9007d0296377870f16361c4204ac165031a06ea044c165031a3552031c147008e06c403182ed0d8d018e0a3813100c60a4465d807b0059018e6cb803b05ee) (ReplayFast.packedGroup 6 0x7cc0ad84db0b862f9203bc0350c06241c057406f8e5e180c4838ceb007604d46e48de11c0623742e485e7044a094c5f782230906008447680f1179e0ad4274807f014d006e307848509da02cc0a5801b055a116c1418205005a050c0fe405980da0adc04583330519012e402804b00ee0ae401887ff0fea149c248813704560b9c1748c170ac207741318879084610643b9831d094d012e4028077006200343ff804b0ff20a3c3fb806f00b1012e1a282b9001a012c3fb808f064602d4065408f801a012c3fb83450572023c065c7d909222e3c60881d7016f08b445340b58af204fc39784e9010637442d98127090603b41a8408f8e5e13a40a3871904a6202c65e82db016a2c42025c0ad009501be006832301fe04fc307872f171e304416d864106ca114412c859513b210b40b583870ba10166025860f00b20f0c3978345057201bc6088641035a2f5c42483570fd501be397812d0d56096c1ae8cbb11da197c1308a148097183c397806f009602dc00e836f011e32ec1ac842e816f01bc273860f090a1cbc1f2828307560d4401d825304b9023e39788b3028e202c651404b80de139c397812d04b60d741a881450096097203bc0770baa00c203bc80500ee00c400686b10ffe1fcc29380b70ff2023c056c13f0e5e121405640b78a4e14545db817504d6375205ac51b026d02b62bc84e70b6d01de05680770a3600c435888050ffe1fcc047c7f70bee08ac09b808f05c60b940eb8be4815b00c405683c300ee146c40287ff0fe61fe42ae8515176e35b457a8313062a05d41cd8238815b201400680770a361ffc6e987f30c1e146c02c8801011e17e411a87e6811f08ac09b82e5073a0a8203bc07700621ac440287ff0fe61fdc2fb839d03ae30445c782e305ca0a845f240778d6201dc047880501961fca047c077001a183c0188059100a1fe43398bd680ef003401885d500df139c242872f0b7216bc0a28ca311da094c08040318062180c00680b5011e033403782f7019202b408980770a360b2c5588c4f026e23b42e882db021902b606482f7006e02b42428113057e0b2c09888ed00ee02dc00e822701d6103205bc60304ae05a420f893b0ba101be066860319d602dc03782cb026223b4082810b007501be05b8ceb00de023c30182f101a902de67580ad0c06121405b813102ce093412b8db302320e9205bc48501ce007407580b681cf07d465982f1023a06340b140cd815a023c30180cd05ee0324073811300ee0b2c5588c4f11da1744101810d9512027a073c13d01920bdc01b8603090a13b409583810b6223b415f813116660ccc073841f081a01da066c60319d60334082803b00de0b2c09888ed0217093436985a90da901be67586030076023c06a810b00de065a085c60311da37e42d24105815a023c301847d05e20354165813111da059c0a680e783fe043206ac06f1911033624284ed025602de08c80b6815b02b41918214815b1cbc3018ceb015a051406640ad8e5e180c67580ad019b23b436886d3090618fa056c72f05960bbc0878104811f180c1678907019a023c05b80c90226039c16586850c9e02b205bc603074a02da066c603120e0b3c10d8bef007603240898077059604c462788ed1ac902d64028031001a1ac43f980b5019a032e3fa8dcb06021fe428a84c7053e0cac0658c0517c903363fc87f300a2200406687d909a6032e05f87f9036e032a066c7f901aa18bc0db80bf0197145419b834f067e032c531867b142902d63f986030b2212ac05a87d901f604d406680fd0fea372c23283010692084c1a340fb8fe632143f8831106962db41a340b589d202d206ac4850e5e22cc34482f7059604c4675869e819b180c48382cf03aa04d4530808f027e022c4e1824a816b0c3403f821c80a31cbc30180b500a100c64028031001a1ffc06687f9036e131c1a7833f00f21fd460b80cb03c60b9c098829f0c8e3014400814f02bd01e63ff82b900f103363ff8031001a033406a871b100216ec3fa82cf095616440b98c17142a378c49b82f902be0c2c1eb87610336110422282bd059a234c0e881530d9503363ff82b9001a01e61a280cd100201e41ab87e68167121405940d58c9e011c08a82cf193a01dc1658131052e02b40e985811a6e0652066c64f008e06c4085858102260afc013813080f304b4308807919760b2c476811a806300c440240bb8e5e184412d820d00b100c60068031017618bc2c886b10ffe1fcc3fc81b70fee0d3c1ce8515073205d419f897b0bee1d4443c8745045e05543bb87bb05c6041c23a829f0792079c1bf8125058d02ee018800d0176372c3ff87f50fe61fe40db8301098e0cac14f839d180a08ba054c72f0c1e12143278059020204fc17b8259015102ee397860f090a1ffc3f987f9036e131c1a7833f073a032c0f180bf0262200402c813f05ee16d2054c1310b6900c635880311b961ffc3fa87f306020cac464829f0a6e301462e8be4806312ac0068591017602a43ff87f30fee1c6c40085bb0bee17641cb8031132a0e7418a876081531cbc167887d01520b2c47640bb801a1cbc32780a90ffe1fcc05d87e71b5a1fc41aa80cd0a3604c46ea825905b60842066c2cf039e322461a82970982022c6188b0281771fcc327872f0c22096c5fa80590cbe04fc1aa888306ce0aa43f840a98e5e))) (q (q (ReplayFast.packedGroup 6 0x11c1b44037808e377401d82910192142201ac2cf193a030c0fb81a3039e0232018c2d711010076012800d00221ffc40287f31572285c6f18315003a1fe42b28768803b00943ff8007002220140728801001a21cc55c8de30a8e1fcc5828a1706260c5417c801d0b2212ac3b083d708720b5c21e8343053a1f6435e86410b7a16fc6ee8297138206543f38067034e13741fc89cf012d00be14e8760805b17cc3348c1d004100960068802803f0ae4105889b06362bf200dc2af028e018c32b8b3b02620bbc03d400f8ace0c5456440078ffa007c00d800f09a2003400387ff0fe21f6440188050fce381410381790ab2155c37186e500d20c9200fc02b034a006c00784d1001a0d144028ab910e61ff43ff87f11ac61f64401894b1bc6285c18c83170aae1d5c3ad87470f5608240d78019073e166413d8098801f00ac00d800d100a1cc455c87fd0ffe200c4c680e51c0a036440085470b1a1fcc007814905b632ec09b851b0345003e18f836913820a6418283b1001e021a00dc01f068a006c0158001100a1ff40068ab910e61ffc3f888030fce252c6f18a1702f215642ab83170eb621e43d58ae30ee200941cf874d08de00a629a8767026d00962ab85590cd2137c2cb8287035e1d6c18d81790f560e7a00fc02b068a006c00f82b9001a20140d28ab910e61ff43ff88031296378c26a8a170ff21dc40d7820908c2164c3fb8039133204dc1be88a701c212a2010c74d0e7e029435e401f900a007600687ff0fe2200c54387f2803700ac00688050ffa1ffc401801b0bd2381200dc00d10062e9406c87f2801b003400e80090372006a00ec01d0036003400481d50fce244c00680090036008400ec00d005e1ff4003800d0036002439d81e9052a00043f981bd196e334c347819900fa0ecc68c401b80aa00a40068009052a20143ff801b03d204ec12d872f017604b430888010062317417c836706c203c40a282f50d560d6a00dc805003a1fe43ff80290b220034004826f0d62024401287f514a20a8c00d87f7073217dc2678233003e159460b8714804b0244402801d0ff21ffc0148591001a002413786b1005a1f9c2fc81b7098e00940ba834f00f20cfc3f9839d10f21dcc01a854711661fdc1cc8c251c560f2c3a6899b020e06a4171826d1bea0b1201ac8050ffe00a400e8de314f202a438d401f899e007a018c31f089100b6397825b001a00241ea8171028e11fa014c01d100a1ff40068129005d007e119806a803b00740068009052a00a4397818f03d2096c4028611017604b40188673003e09445048695005a19040a285aa8063121427386ab0062045c2e683dc80530604004401d801a00bc01481e90c22096c00e88050ffa358c13a401d801a0a54004802903d200bc12d80370c22007400f84f504a2018425c84bb0116357a00ec00d001200bc0f48035052a096c01b8031003a022c581800f060a073401d403783160aea00ec01d00c2130201ac31f031100c61d383ab14c22702014c00d005e002414a8085174a007440287fd041e1354308825b04ea18f412d8611010a0184260818714c2116c1d8844d0daa23b4060817a803b00bc00481590fe5003602a800c801f0e9c502400d900a0074006800f00621fe40af8bb6803b20141a280290572003c02585d300621ac400e87e309221fe42ae82fb04e60cfc5db832d177a27d4084831b008221e2014c00d001e012c2e980310d62007440287e3190a12443fc855d04e60344608401d8062003c04886b1004a131c3fc400d801e012c018801d005200343f187f9006a0adc4028bb705f205da01ac4910c06239c0c98875136e0a4c1c7806709650036014801d0096003c018800d012200d4358862f004900d63018035090a13b4049812b0d5202041998782806b239c43a82ad136e271a014c00f003a20140a08030803b003c02586030062003439781d5004200a409f8329003a13cc01a803701f20d440fd8483086616dc3708123138500de09f872f162211cc08f8508806b003c006804b004200c402887f3100a124401b822d0fb10076006804b001e1cbc01080290652075400e8603090a03ac01a81bf018a270c1458bc515422c542844035801a012c010800f0062014401a80d3100a1fcc01bc7e309221fe440080bf176e2f5c10f822e806b00c4006804b001e1cbc010802903aa007419487e311da08f40808259005a0e2c5e5838f0bc60a4c033849109661fe2014c60319d633746468d1909e600ec1d9845919b616bc2db86d101e623b2010c1d50e5e051c15582fd004200dc0de40218c0633ac01d85e71a3211f40cc83b30da201f4476805f097d003e006804b00de008403b800f00b201b2007c00d009600c4037802100ee180c2bc87d1003e01b403f82b30e3a00d4014864f11da196450080530cbe1b1400781c10b9a0482029c0bd0b92328402980f503bd00a600f807f05661c7401a80290cbe1a1400783b50932033a007cca1001e014c03280ef100a286c093407f8666010a014c603120e17244c5800f1942014c03280f500520cf41c685d10c72027a036c03100de1752010c603120e33ac01d81351b92380c46e8bef1bf20084158806d0c061724274807f015612ec02f88ed0b4901be0068031009601bc05683450d621fdc293849109b2128c09b80e1004a1284612822b114e) (ReplayFast.packedGroup 6 0xbb443c801702be0cba00bc00d0002200c005880505da1fd400184370cbe285401a8289123d004e001800d0002002c40188050fea0ce4255801302be2854195878105d62ab432f8d1d0d062a7c07e8015803e001c3b04013801620140018001086e004c32f8464802710dc43a89b700850046051809d06620182007c017000700444028003100a09bc006800110e61ffc3fa88031572090c50b8309051205cc48f874f05ae0d0c14e87850305000e000800d0ffe057c4ba4001805620140008009004a00341a288030ff200540f48289001e30445c78b050d810006402801b0032000c012800d0002164440187f90fb21f9c26985fd00261fdc302834f033a2b8c460835e8027134c01d8013003a026c09b80df01c6088200ec2ed002600c400e874d004621e450a82f303c100762b3801c80370094006801b100a1fe42ae8de30cbe012455b401b8002051c00c8003004a003440188050ff21f9c2fe82ed004e1fdc267800f0fe2307403a8757036e0d3c1fc822f0fe6078c3258ae302620a7c32f8ab705b60082007c00d10060bb4000800300361fcc0078768804f003440187e70bfa1fe400180010b220f0c0db84c70a2a0d3c0ce81510c961fcc11d801b0fe1008601e807b1675006e155814711d206f413f8cb71976066415f811d00f90066012801b100a003440187f90fb20bb42698003034a00042c885d3068a1cec3f88c1d00ea01c4019875b0f0e00643fb839117220a040c28157060500660068803183a0bb403a87570ef21d1c03883c3003202641a781388037000c012800d0002013439d8803100a1fe43f887f7099e2de460e80750e8a1ed400d827d160a2f0c5db81db0509006e006880300060094000804d0e761fc440287f70ff230742678b7900ea1d443bb875b0f0a17ec0d28345040206dc3f98c25069e006c55b8020804b000400180250012009c4b481e8804f03a40014025804a00b401388050fb20d140144027805a009401380030002086c3f088050fe21fdc3ec8c1d0bf60a2401b87e7002600e4017803b0e9a14e404d81368077192c120829f03de291201cc103187900de0068003000200b410d87e10b2212ac01388050fb203ec01282890fee17ec3f88c1d068a069401b8de3142a008408882f901a614e402d87611ae604dc25484390112064459d82db06fa00ec0f8842c806f000c000800d0cbe2adc68e803d03ee195c0984021983a00d401040318c9211ac115842103f100be01188790062378a016c02500060d1401680a1100a1fdc13e8b050922149c6088b8f09b21b74453402d800213a40a38091004e000c255800d0436059410e83b5076e020c6c1803f005a20143f387f1008a1fcc6fb80c70b9603743be402d855e181c1278094804f000c000834504de03a401289690fb220143f3802700532c1413e8491171e02dc60840278bfa1f64255859104361f843fb8013004e1f0401885690ec21efc33881ab02de1d7c5718160804f0cb46f18aad0cde2b1c3b4831a803b2b1c556401791ba38cc00b40018056000200ac73b0005000600087f90ffa20141a2837480030054000801d00122a6c0f4401d802a0004006880500061ff440187f30fce17f4187801d0fb2009c3fb846f0026057453282c10432156400f40278c0a23741d7865f0bd614bc50a8de3046204dc17c854705b6005c5d8401d801a200c3fe8003174a02843f887f7183a0b7426f846f02ba00a400f4017875e18144a88723098100560018015052a0ff40044015834a000c0068805068a03a43fe88030fe200546b182dd061e30743ab878f0d021fcc00e87f708de17ec62880170cbe2adc68e803d0c820c8200ec7fd001a0b743ec8d6310060074373826704d230e402e864b154d00560068803034a12ac2e980910d3a1fdc26f846f0bf60b741878c1d0eae1d6c3a387ab002a0e8a00fc30f10f2351c3a6401d916a23740b6865f0502378c03380b0800f02e413e875880071ffc0038003004a17cc008800d100a0394400801d004e1fe455c80091c0a07942b38565003e2852013c009063e2e9401381e9005a27041b484910a4e12841be8706803b004401288050fe600743fc817501b6381200ec02500222014582801c805b06d4436401d8956001c008800d004a20140728801157217cc00180090b22067c0f48e05142a0e7417c831513821d8414b8439087a19046ee401783da091c35e4003804a001c2c88345001a007400888730ffe201455c80e5142e378c0888017025e09f405c802f0fe20f144ee88790eb612743b2803500061d344b6852b0b7a04dc1fa80d705a9000e1e287570f6e1e3c43c87650eb6277424e827d01ca00b4123852b0d7a04dc23880d701ee0b5400183f4806b192c35d81eb053d00be05c827d142e0ae41a2826f174a0c6c3ec817d06a613742488527171a192c11684a100ae0c1a00bc7ff004a001c0088805142e00344398ab91bc604440728801003a00bc2558565042e007c3f883c513ba005c43c875b0fce1cf45c8801b093601cc16c87e30ad5007e17c82b9068a09bc00f831b06a6190401b402f942e378c08882f901ca20042c887f900721f9c01387f1078a05e40174027806a04c415f81fb004d00e650b80e51002378c3fc8289022216441a281a500361f6401c87f1078a1d8416b834303da1b8c11680208073)) (q (ReplayFast.packedGroup 3 0x24528813b009e1a2c3fb87f90bf6005a002c00b100a003440180010fea001c00287f8800f000c00680010016200c00385fb0fee17f43f388051a0605fc46e4007800e1fe400688030016201400087f5000b0ce40db8173098e0014117400780021fd4006880300261f9c122800b100a0ce4255800702be0cac3c082eb155a0d340818014800f0034401800b100a00043fa833902e6003c0ee8b8f05ce001a007c00d0002004c3f3801900061fd440182450016201400787f706aa00443ec82b7175e08a200cc00b100a003440180010fea105c2328dcb0e1a29ca009c00d1006002c40280010fea0ce400987f90676) (ReplayFast.packedGroup 0 0x600340008803000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h42 h59 h62 h64 h114 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4058 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),Z1886,(R u60 Z2667 60)⟩,⟨Z506,(R (R Z1346 u59 59) u155 155),Z2049,Z2829⟩,⟨(R u7 Z691 7),Z1538,(R Z2299 u173 173),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z916,(R u42 Z1698 42),Z2420,Z3491⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4084,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2706⟩,⟨Z563,Z1392,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2849⟩,⟨(R u71 Z729 71),Z1562,(R u62 Z2332 62),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z949 u67 67),(R Z1769 u3 3),(R (R Z2461 u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,(R u7 Z1973 7),Z2753⟩,⟨Z613,Z1434,(R (R Z2222 u105 105) u123 123),Z2887⟩,⟨Z777,Z1585,(R (R Z2378 u106 106) u126 126),Z3321⟩,⟨Z1003,(R Z1798 u67 67),(R u57 Z2505 57),Z3754⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u90 90) u106 106),Z4154,(R (R (R Z471 u66 66) u90 90) u106 106),(R (R (R Z471 u66 66) u90 90) u106 106)⟩,(R Z1213 u72 72),Z2011,Z2807⟩,⟨(R u6 Z650 6),(R u62 Z1485 62),Z2241,(R u57 Z2925 57)⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),Z1635,Z2396,Z3390⟩,⟨(R Z1054 u69 69),Z1848,(R (R Z2620 u59 59) u179 179),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z1895,Z2679⟩,⟨Z516,Z1365,(R Z2060 u72 72),Z2835⟩,⟨(R u7 Z700 7),Z1543,Z2304,Z3211⟩,⟨Z925,(R u114 Z1725 114),Z2425,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4090,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R Z2722 u181 181)⟩,⟨Z576,Z1406,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2855⟩,⟨Z739,Z1566,(R u62 Z2337 62),Z3298⟩,⟨Z959,Z1775,Z2475,Z3644⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4127,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1187 u8 8),(R u7 Z1978 7),(R u62 Z2767 62)⟩,⟨Z622,(R Z1454 u157 157),Z2228,Z2893⟩,⟨(R Z787 u72 72),(R (R Z1609 u64 64) u160 160),Z2383,Z3353⟩,⟨(R Z1027 u5 5),(R Z1820 u164 164),(R u122 (R u114 Z2582 114) 122),Z3811⟩⟩,⟨⟨⟨Z477,Z4164,Z477,Z477⟩,(R u57 Z1232 57),Z2022,Z2811⟩,⟨(R u70 Z664 70),(R u62 Z1497 62),Z2256,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u114 Z884 114),Z1639,Z2404,Z3417⟩,⟨(R u6 Z1069 6),Z1852,(R Z2643 u113 113),Z4034⟩⟩⟩,⟨⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R u7 Z1118 7),Z1905,(R u114 Z2686 114)⟩,⟨Z527,(R Z1373 u123 123),(R u57 (R u42 Z2070 42) 57),Z2839⟩,⟨(R u7 Z706 7),Z1547,(R (R Z2323 u105 105) u125 125),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z931,Z1748,Z2435,Z3546⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4096,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u70 Z1947 70),(R Z2726 u181 181)⟩,⟨Z580,(R (R Z1423 u90 90) u124 124),(R (R Z2193 u59 59) u171 171),Z2859⟩,⟨Z755,Z1571,(R u42 Z2342 42),(R (R Z3311 u124 124) u126 126)⟩,⟨Z978,Z1783,Z2483,Z3663⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4135,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R u71 Z1994 71),Z2782⟩,⟨(R Z632 u69 69),(R (R Z1476 u89 89) u125 125),Z2232,Z2906⟩,⟨(R u1 Z795 1),Z1615,Z2387,Z3376⟩,⟨Z1037,Z1826,(R u114 (R Z2590 u113 113) 114),Z3824⟩⟩,⟨⟨Z484,Z1327,(R Z2033 u8 8),Z2815⟩,⟨(R u70 Z673 70),(R (R Z1529 u90 90) u126 126),(R (R Z2272 u106 106) u124 124),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z900,(R u1 Z1653 1),Z2411,Z3441⟩,⟨(R u6 Z1076 6),Z1869,Z2647,(R (R Z4048 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4078,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2700⟩,⟨(R Z552 u140 140),Z1381,(R u57 Z2078 57),Z2844⟩,⟨(R u71 Z721 71),Z1553,(R (R Z2328 u105 105) u125 125),Z3247⟩,⟨Z939,Z1754,Z2444,Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4105,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨(R Z601 u5 5),Z1428,(R (R Z2217 u105 105) u123 123),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z763 u8 8),Z1576,(R u62 (R u42 Z2348 42) 62),Z3317⟩,⟨Z998,(R Z1794 u67 67),Z2487,Z3690⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4142,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1204,(R u71 Z2002 71),(R u114 Z2791 114)⟩,⟨(R u6 Z642 6),(R (R Z1480 u89 89) u125 125),(R u60 (R u42 Z2237 42) 60),Z2910⟩,⟨(R u65 Z821 65),Z1624,Z2392,Z3384⟩,⟨Z1045,Z1833,(R (R Z2615 u59 59) u179 179),(R (R Z4016 u26 26) u90 90)⟩⟩,⟨⟨(R Z496 u3 3),Z1336,Z2039,Z2820⟩,⟨(R u70 Z679 70),Z1534,Z2278,(R u57 Z3122 57)⟩,⟨Z907,(R u65 Z1679 65),Z2415,Z3469⟩,⟨(R u70 Z1091 70),Z1880,(R u60 Z2656 60),(R (R Z4053 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4059 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),Z1889,(R u114 Z2674 114)⟩,⟨Z507,(R (R Z1347 u59 59) u155 155),Z2051,Z2831⟩,⟨(R u7 Z694 7),Z1539,(R Z2300 u173 173),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z919 u3 3),(R u42 Z1704 42),Z2421,Z3500⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4085,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2707⟩,⟨Z569,(R u60 Z1393 60),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2850⟩,⟨(R u71 Z730 71),Z1563,Z2333,(R Z3261 u125 125)⟩,⟨(R Z950 u67 67),(R Z1772 u3 3),Z2467,Z3635⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4123,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1178,(R u7 Z1974 7),(R u62 Z2755 62)⟩,⟨Z616,(R Z1450 u157 157),Z2223,Z2888⟩,⟨Z778,Z1586,(R (R Z2380 u106 106) u126 126),Z3327⟩,⟨Z1004,Z1799,(R u57 Z2506 57),Z3756⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4157,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R Z1214 u72 72),Z2016,Z2808⟩,⟨(R u6 Z651 6),(R u62 Z1490 62),(R u60 Z2242 60),(R u57 Z2926 57)⟩,⟨Z872,Z1636,Z2398,Z3412⟩,⟨Z1057,Z1849,Z2639,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R Z1900 u69 69),Z2680⟩,⟨Z519,(R (R Z1370 u89 89) u123 123),(R Z2061 u72 72),Z2836⟩,⟨(R u7 Z701 7),Z1544,Z2306,Z3227⟩,⟨Z926,(R u114 Z1731 114),Z2427,Z3522⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4092,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R Z2723 u181 181)⟩,⟨Z577,Z1407,Z2170,Z2856⟩,⟨Z745,Z1567,(R u62 Z2339 62),Z3299⟩,⟨(R Z973 u148 148),Z1777,Z2476,Z3645⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4128,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1189 u8 8),(R u71 Z1988 71),(R u62 Z2768 62)⟩,⟨Z625,Z1456,(R u60 Z2229 60),Z2896⟩,⟨(R Z789 u72 72),(R (R Z1610 u64 64) u160 160),Z2384,Z3372⟩,⟨Z1032,(R Z1823 u164 164),(R u122 (R u114 Z2585 114) 122),Z3817⟩⟩,⟨⟨Z478,(R u57 Z1234 57),Z2023,Z2812⟩,⟨(R u70 Z667 70),(R Z1502 u26 26),Z2258,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z892 u66 66) u90 90),Z1640,Z2406,Z3420⟩,⟨(R u6 Z1071 6),Z1857,(R (R Z2644 u113 113) u123 123),Z4038⟩⟩⟩,⟨⟨⟨⟨Z161,Z4072,Z161,Z161⟩,(R u7 Z1120 7),(R u6 Z1909 6),(R u114 Z2689 114)⟩,⟨Z528,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2072 42) 57),Z2840⟩,⟨(R u71 Z714 71),Z1549,(R Z2324 u105 105),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z933,Z1749,Z2437,Z3550⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4097,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2729⟩,⟨Z586,(R (R Z1424 u90 90) u124 124),(R (R Z2194 u59 59) u171 171),Z2862⟩,⟨Z758,Z1572,(R u62 Z2343 62),(R (R Z3312 u124 124) u126 126)⟩,⟨Z984,Z1784,Z2484,Z3665⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4136,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1198,(R u71 Z1997 71),Z2783⟩,⟨Z633,(R (R Z1477 u89 89) u125 125),(R u60 Z2233 60),Z2907⟩,⟨(R u1 Z804 1),Z1621,Z2388,Z3378⟩,⟨Z1039,Z1827,Z2594,Z3854⟩⟩,⟨⟨Z490,Z1328,(R Z2034 u8 8),Z2817⟩,⟨(R u70 Z674 70),(R (R Z1530 u90 90) u126 126),(R (R Z2273 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨Z902,(R u1 Z1659 1),Z2412,Z3443⟩,⟨(R u6 Z1077 6),(R Z1874 u5 5),(R u60 Z2652 60),(R (R Z4049 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u7 Z1127 7),(R u6 Z1918 6),Z2701⟩,⟨(R Z553 u140 140),(R u60 Z1382 60),(R u57 Z2080 57),Z2845⟩,⟨(R u71 Z723 71),Z1555,Z2329,Z3257⟩,⟨Z942,Z1760,(R (R Z2456 u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4107,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1170,(R u7 Z1965 7),(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z602 u5 5),Z1429,(R (R Z2219 u105 105) u123 123),(R (R Z2881 u64 64) u184 184)⟩,⟨Z771,Z1578,Z2357,Z3318⟩,⟨Z999,(R Z1795 u67 67),(R u57 Z2499 57),Z3696⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4143,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1207,(R u71 Z2003 71),(R u114 Z2792 114)⟩,⟨(R u6 Z644 6),Z1481,(R u42 Z2238 42),Z2911⟩,⟨(R u65 Z824 65),Z1629,Z2393,Z3385⟩,⟨Z1048,Z1834,(R (R Z2616 u59 59) u179 179),Z4017⟩⟩,⟨⟨Z501,Z1339,Z2042,Z2821⟩,⟨Z682,Z1535,Z2281,(R u57 Z3123 57)⟩,⟨Z909,(R (R Z1687 u105 105) u113 113),Z2416,Z3470⟩,⟨(R u70 Z1093 70),Z1881,(R u60 Z2664 60),(R (R Z4054 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4062 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),Z1890,(R u114 Z2676 114)⟩,⟨Z510,(R (R Z1348 u59 59) u155 155),Z2054,Z2833⟩,⟨(R u7 Z695 7),Z1540,(R Z2301 u173 173),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z921 u3 3),(R (R Z1716 u2 2) u50 50),Z2422,Z3501⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4086,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2713⟩,⟨Z574,(R u60 Z1394 60),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2853⟩,⟨(R u71 Z732 71),Z1564,(R u42 Z2334 42),(R Z3262 u123 123)⟩,⟨Z951,Z1773,Z2469,Z3641⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4124,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1181,(R u7 Z1976 7),(R u62 Z2761 62)⟩,⟨Z618,(R Z1451 u157 157),(R u42 Z2224 42),Z2889⟩,⟨Z781,Z1587,(R (R Z2381 u106 106) u126 126),Z3328⟩,⟨Z1019,Z1800,(R u122 (R u114 Z2578 114) 122),Z3757⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4158,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R u57 Z1229 57),Z2017,Z2809⟩,⟨(R u6 Z653 6),(R u62 Z1491 62),(R u60 Z2243 60),(R u57 Z2927 57)⟩,⟨(R u114 Z875 114),Z1637,Z2399,Z3413⟩,⟨(R u6 Z1065 6),Z1850,(R (R Z2641 u113 113) u123 123),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2683⟩,⟨(R Z521 u67 67),(R (R Z1371 u89 89) u123 123),(R Z2062 u72 72),Z2837⟩,⟨(R u7 Z703 7),Z1545,Z2311,Z3231⟩,⟨Z928,(R (R Z1741 u66 66) u106 106),Z2430,Z3524⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4093,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1152 71),(R u70 Z1941 70),(R Z2724 u181 181)⟩,⟨Z578,Z1409,Z2188,Z2857⟩,⟨Z746,Z1569,(R u42 Z2340 42),Z3300⟩,⟨(R Z976 u148 148),Z1778,Z2477,Z3651⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4131,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R u71 Z1991 71),(R Z2776 u50 50)⟩,⟨(R Z627 u69 69),Z1462,Z2230,Z2900⟩,⟨(R Z790 u72 72),(R (R Z1612 u64 64) u160 160),Z2385,Z3373⟩,⟨Z1034,(R Z1824 u164 164),(R u114 Z2586 114),Z3818⟩⟩,⟨⟨Z480,(R u57 Z1235 57),Z2025,Z2813⟩,⟨(R u70 Z668 70),Z1509,Z2267,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z898,(R u1 Z1644 1),Z2409,Z3425⟩,⟨(R u6 Z1073 6),Z1860,(R Z2645 u123 123),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4073,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2692⟩,⟨Z538,Z1375,(R u57 (R u42 Z2074 42) 57),Z2841⟩,⟨(R u71 Z717 71),Z1550,(R (R Z2325 u105 105) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z935,Z1751,Z2439,Z3598⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4098,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R u70 Z1951 70),Z2736⟩,⟨Z592,(R (R Z1425 u90 90) u124 124),(R (R Z2195 u59 59) u171 171),Z2863⟩,⟨(R Z760 u8 8),Z1573,(R u62 Z2345 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z986,Z1786,Z2485,Z3670⟩⟩,⟨⟨⟨Z421,Z4139,Z421,Z421⟩,Z1200,(R u71 Z1999 71),(R u114 Z2785 114)⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R u60 (R u42 Z2235 42) 60),Z2908⟩,⟨(R u1 Z806 1),Z1622,Z2389,Z3380⟩,⟨Z1041,Z1830,Z2610,Z3866⟩⟩,⟨⟨Z493,Z1333,(R Z2035 u8 8),Z2818⟩,⟨(R u70 Z676 70),(R (R Z1532 u90 90) u126 126),(R (R Z2275 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨Z903,(R u65 Z1670 65),Z2413,Z3445⟩,⟨(R u70 Z1086 70),(R Z1875 u5 5),Z2653,(R (R Z4050 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4081,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u6 Z1920 6),Z2702⟩,⟨Z560,(R u60 Z1384 60),(R u57 Z2081 57),Z2846⟩,⟨(R u71 Z726 71),Z1560,(R u42 Z2330 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z945 u67 67),Z1763,(R (R Z2458 u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨Z368,Z4108,Z368,Z368⟩,Z1172,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨Z609,Z1430,(R (R Z2220 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨Z772,Z1579,Z2359,Z3319⟩,⟨Z1001,(R Z1796 u67 67),(R u57 Z2502 57),Z3750⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4146,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R Z1210 u72 72),(R u71 Z2004 71),(R Z2803 u126 126)⟩,⟨(R u6 Z647 6),Z1483,(R u60 (R u42 Z2239 42) 60),(R u57 Z2923 57)⟩,⟨(R u65 Z830 65),Z1632,Z2394,Z3386⟩,⟨(R Z1051 u69 69),Z1846,(R (R Z2618 u59 59) u179 179),Z4018⟩⟩,⟨⟨Z503,(R (R Z1344 u59 59) u155 155),Z2045,Z2823⟩,⟨Z686,Z1536,Z2283,(R u57 Z3124 57)⟩,⟨Z911,Z1693,Z2418,Z3472⟩,⟨(R u70 Z1095 70),Z1883,(R u60 Z2665 60),(R (R Z4055 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4063,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),Z1892,(R u114 Z2677 114)⟩,⟨Z513,Z1356,(R Z2059 u72 72),Z2834⟩,⟨(R u7 Z697 7),Z1541,(R Z2302 u173 173),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z924 u3 3),(R u114 Z1722 114),Z2424,Z3505⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4089,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R Z2721 u181 181)⟩,⟨Z575,(R u60 Z1395 60),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2854⟩,⟨Z735,Z1565,(R u62 (R u42 Z2335 42) 62),(R (R Z3263 u123 123) u125 125)⟩,⟨Z957,Z1774,Z2473,Z3642⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4126,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1184 u8 8),(R u7 Z1977 7),(R u62 Z2762 62)⟩,⟨Z619,(R Z1453 u157 157),(R u60 (R u42 Z2226 42) 60),Z2890⟩,⟨Z784,Z1590,Z2382,Z3351⟩,⟨(R Z1025 u5 5),Z1801,(R u122 (R u114 Z2581 114) 122),Z3810⟩⟩,⟨⟨⟨Z474,Z4161,Z474,Z474⟩,(R u57 Z1231 57),Z2019,Z2810⟩,⟨(R u70 Z661 70),(R u62 Z1496 62),Z2254,(R u57 Z2928 57)⟩,⟨(R u114 Z878 114),Z1638,Z2401,Z3415⟩,⟨(R u6 Z1067 6),Z1851,(R (R Z2642 u113 113) u123 123),(R (R Z4032 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4069,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),(R Z1902 u69 69),(R u114 Z2685 114)⟩,⟨(R Z522 u67 67),(R (R Z1372 u89 89) u123 123),(R u57 (R u42 Z2067 42) 57),Z2838⟩,⟨(R u7 Z704 7),Z1546,Z2317,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z929,Z1746,Z2433,Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4094,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R u70 Z1946 70),(R Z2725 u181 181)⟩,⟨Z579,Z1418,(R (R Z2191 u59 59) u171 171),Z2858⟩,⟨Z749,Z1570,(R u62 (R u42 Z2341 42) 62),Z3310⟩,⟨(R Z977 u148 148),Z1780,Z2482,Z3661⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4132,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1194,(R u71 Z1993 71),(R u114 Z2780 114)⟩,⟨(R Z628 u69 69),Z1468,(R u60 Z2231 60),Z2903⟩,⟨Z792,(R (R Z1613 u64 64) u160 160),Z2386,Z3375⟩,⟨Z1035,(R Z1825 u164 164),(R u122 (R u114 Z2587 114) 122),Z3823⟩⟩,⟨⟨Z481,Z1322,Z2028,Z2814⟩,⟨(R u70 Z670 70),Z1510,(R (R Z2270 u106 106) u124 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z899,(R u1 Z1647 1),Z2410,Z3427⟩,⟨(R u6 Z1074 6),Z1866,(R (R Z2646 u113 113) u123 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4077,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1124 7),(R u6 Z1914 6),(R Z2698 u124 124)⟩,⟨(R Z551 u140 140),Z1380,(R u57 Z2076 57),Z2843⟩,⟨(R u71 Z720 71),Z1552,(R (R Z2327 u105 105) u125 125),Z3246⟩,⟨Z937,Z1752,Z2440,Z3599⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4103,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1952,Z2742⟩,⟨Z596,(R (R Z1427 u90 90) u124 124),Z2214,Z2871⟩,⟨(R Z761 u8 8),Z1575,(R u62 (R u42 Z2346 42) 62),(R (R Z3316 u124 124) u126 126)⟩,⟨Z988,Z1789,Z2486,Z3689⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4141,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1202,(R u71 Z2000 71),(R u114 Z2786 114)⟩,⟨(R u6 Z641 6),(R (R Z1479 u89 89) u125 125),(R u42 Z2236 42),Z2909⟩,⟨(R u1 Z808 1),Z1623,Z2390,Z3382⟩,⟨Z1043,Z1832,Z2613,Z3868⟩⟩,⟨⟨(R Z495 u3 3),Z1334,Z2038,Z2819⟩,⟨(R u70 Z677 70),(R (R Z1533 u90 90) u126 126),Z2276,(R u57 Z3118 57)⟩,⟨Z905,(R u65 Z1673 65),Z2414,Z3446⟩,⟨(R u70 Z1089 70),Z1879,(R u60 Z2655 60),(R (R Z4051 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4082,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2703⟩,⟨Z562,(R u60 Z1385 60),(R u57 Z2083 57),Z2847⟩,⟨(R u71 Z727 71),Z1561,Z2331,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z947 u67 67),(R Z1768 u3 3),(R (R Z2460 u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4109,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨Z610,Z1433,(R Z2221 u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨Z775,Z1581,(R (R Z2376 u106 106) u126 126),Z3320⟩,⟨Z1002,(R Z1797 u67 67),(R u57 Z2503 57),Z3752⟩⟩,⟨⟨⟨Z448,Z4153,Z448,Z448⟩,(R Z1212 u72 72),Z2005,Z2806⟩,⟨(R u6 Z648 6),Z1484,(R u60 Z2240 60),(R u57 Z2924 57)⟩,⟨(R (R Z840 u89 89) u113 113),Z1634,Z2395,Z3388⟩,⟨(R Z1053 u69 69),Z1847,(R (R Z2619 u59 59) u179 179),Z4019⟩⟩,⟨⟨Z504,(R (R Z1345 u59 59) u155 155),Z2048,Z2824⟩,⟨(R u7 Z688 7),Z1537,(R Z2297 u173 173),(R u62 Z3178 62)⟩,⟨Z913,(R u42 Z1695 42),Z2419,Z3489⟩,⟨(R u70 Z1097 70),Z1884,Z2666,(R (R Z4057 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
