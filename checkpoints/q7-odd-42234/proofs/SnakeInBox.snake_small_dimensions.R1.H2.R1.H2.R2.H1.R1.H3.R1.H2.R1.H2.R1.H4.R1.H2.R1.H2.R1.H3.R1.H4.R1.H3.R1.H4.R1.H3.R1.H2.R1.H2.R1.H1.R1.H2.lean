import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 14698602707) (lf 139104060407996)) (node (node (lf 10134659219) (lf 138553095848026) (lf 10134659219) (lf 10134659219)) (lf 136902151184553) (lf 1558297154291458074) (lf 3227925)) (node (lf 981871590655615122) (lf 140200551833775) (lf 7315693605) (lf 3473785)) (node (lf 819750800901554310) (lf 128107668971721) (lf 1135039063399170220) (lf 14630469639))) (node (node (node (lf 1122437) (lf 12483067962) (lf 1122437) (lf 1122437)) (lf 12685090995) (lf 990910679573102740) (lf 1153061708313116862)) (node (node (lf 14295441557) (lf 136355548954736) (lf 14295441557) (lf 14295441557)) (lf 855787295844155546) (lf 121510733455517) (lf 3506487)) (node (lf 8117414157133615939732) (lf 141300197744829) (lf 66527500754985) (lf 1089543)) (node (lf 1400875) (lf 129207314800843) (lf 1144046262788374734) (lf 10201735192))) (node (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11437260579666835849238) (lf 1777753) (lf 17249067257)) (node (lf 7896026205551489900678) (lf 12953559213) (lf 17114587355) (lf 3162443)) (node (lf 10805829789) (lf 8338874188302428700867) (lf 136355549880488) (lf 14227767301)) (node (lf 1417261) (lf 15906480325) (lf 9445818464106941382832) (lf 16644186232))) (node (node (node (lf 1433745) (lf 128657088397396) (lf 1433745) (lf 1433745)) (lf 66524816023593) (lf 136903762043081) (lf 3227907)) (node (lf 7969822190145161560200) (lf 69823216705567) (lf 17248805081) (lf 3424615)) (node (lf 11611185315) (lf 98530627489893313900199942) (lf 62129722712165) (lf 17046683653)) (node (lf 3154468903) (lf 14966972615) (lf 141303956185273) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 12214632502) (lf 1204359) (lf 1204359)) (lf 7084346957107568115856) (lf 14698569875) (lf 1720445434923434078)) (node (node (lf 12013723795) (lf 16643981412) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 999920078253867210) (lf 3490079)) (node (lf 1286173) (lf 9371810785588751548574) (lf 1612345848116068390) (lf 3219847)) (node (lf 89464347826474012186542088) (lf 8560262142083443769480) (lf 62129856929871) (lf 835591))) (node (node (node (lf 188423) (lf 136351925076026) (lf 188423) (lf 188423)) (lf 12685090965) (lf 1540282755513507862) (lf 70927023841345)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 35738222026797) (lf 16980353237) (lf 3440955)) (node (lf 10805829783) (lf 9445602263833815416992) (lf 62129454227497) (lf 1187973)) (node (lf 10994520702001000833058) (lf 1053962173398212802) (lf 1974385) (lf 13422362641))) (node (node (node (lf 9887797121271134814212) (lf 119860189937736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 855785096552530070) (lf 48934106505241) (lf 17249050873)) (node (lf 48932092846103) (lf 139101174472861) (lf 14967038111) (lf 3211601)) (node (lf 2886000675) (lf 117111478853827) (lf 1630363545496281162) (lf 14630821978)) (node (lf 11879686315) (lf 5302214727) (lf 15168323762) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 12416639145) (lf 14564368537) (lf 3514795)) (node (lf 50031738724379) (lf 106115691405471) (lf 17248788641) (lf 3391851)) (node (lf 30239321546787) (lf 927851487757353094) (lf 68727060930661) (lf 11274616839)) (node (lf 16040468655) (lf 1712209) (lf 140754200363192) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 121510330785941) (lf 14093889002892771967038)) (node (node (lf 7748434236364146507923) (lf 16107044966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105016045559979) (lf 999919527894007962) (lf 3375401)) (node (lf 12684861595) (lf 1581121) (lf 62129454243941) (lf 3359103)) (node (lf 128104984289445) (lf 58829979639883) (lf 69826438324327) (lf 16107233392))) (node (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 103366442500244) (lf 122610110882003) (lf 70926889590897)) (node (lf 47832447000599) (lf 106115557187757) (lf 139103053717709) (lf 3440961)) (node (lf 12819095707) (lf 13356277955) (lf 66528037642313) (lf 11275378728)) (node (lf 102815948431523) (lf 7315529805) (lf 111225898279995991730552880) (lf 14630469649))) (node (node (node (lf 1679517) (lf 131954818023496) (lf 1679517) (lf 1679517)) (lf 1515577) (lf 66526426767385) (lf 17249050817)) (node (lf 101715094462613) (lf 1564735) (lf 122610245099679) (lf 3490135)) (node (lf 11476983971) (lf 954873085387358340) (lf 131407411962027) (lf 1089638)) (node (lf 11879686309) (lf 7449862223) (lf 1024101) (lf 116558433779736))) (node (node (node (lf 401425) (lf 131955757547606) (lf 401425) (lf 401425)) (lf 101717107875993) (lf 16711885001) (lf 3195149)) (node (lf 120407194837147) (lf 140200686117047) (lf 999920078052524192) (lf 3441009)) (node (lf 56628540153895) (lf 99135754527527676485877828) (lf 132507057873069) (lf 12482723847)) (node (lf 12819226791) (lf 14027432137) (lf 2072701) (lf 11275108392)))) (node (node (node (node (lf 73733) (lf 109963645616186) (lf 73733) (lf 73733)) (lf 12282388643) (lf 990910679573217476) (lf 140203773386943)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 105015911276699) (lf 16980353243) (lf 3359031)) (node (lf 14832378013) (lf 96718788228421268288241696) (lf 66528037642343) (lf 3473791)) (node (lf 8560081976655523119240) (lf 120410416455883) (lf 140203907735759) (lf 16912539772))) (node (node (node (lf 40134926082057) (lf 12885737536) (lf 40134926082057) (lf 40134926082057)) (lf 1499191) (lf 999917878962176150) (lf 141304359002353)) (node (lf 118209782145171) (lf 12685107357) (lf 69825364451407) (lf 3162439)) (node (lf 14966841503) (lf 13624729795) (lf 136905372803241) (lf 12885426181)) (node (lf 129205167055019) (lf 15906480331) (lf 141303419314385) (lf 835601))) (node (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (lf 31339772715033) (lf 119311441764505) (lf 3162371)) (node (lf 119307817394325) (lf 69823350956079) (lf 140202699579551) (lf 3514795)) (node (lf 1351717) (lf 47833655337027) (lf 1071986469458493610) (lf 16643981317)) (node (lf 15906218149) (lf 16040730831) (lf 8121032793) (lf 128653061865496))) (node (node (node (lf 1450129) (lf 14630551642) (lf 1450129) (lf 1450129)) (lf 16711688377) (lf 1794139) (lf 3211535)) (node (lf 120407194820755) (lf 105015911309471) (lf 1153042465383121056) (lf 3375481)) (node (lf 100617059377319) (lf 128107132035271) (lf 139104396091565) (lf 13422878792)) (node (lf 62125695688749) (lf 14430150867) (lf 141304224522429) (lf 136350717116456))))) (node (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 14430134467) (lf 1153060608667254972)) (node (node (lf 10403094675) (lf 835684) (lf 10403094675) (lf 10403094675)) (lf 136902151184537) (lf 1558297154224209946) (lf 3162391)) (node (lf 981886983952629915) (lf 140200551833759) (lf 13134568226422339960868) (lf 3506553)) (node (lf 1384489) (lf 8560262142083443769540) (lf 1957999) (lf 14630838362))) (node (node (node (lf 1220741) (lf 12483084346) (lf 1220741) (lf 1220741)) (lf 12416606357) (lf 1761367) (lf 2105473)) (node (node (lf 14295474325) (lf 138554572243056) (lf 14295474325) (lf 14295474325)) (lf 846779546229620890) (lf 139103053766861) (lf 3522871)) (node (lf 1302559) (lf 106115557171361) (lf 57731273269289) (lf 1106053)) (node (lf 58827831877675) (lf 129207314768067) (lf 1144046262788374702) (lf 11274616849))) (node (node (node (lf 237585) (lf 139650862661696) (lf 237585) (lf 237585)) (lf 105015777091735) (lf 48934106603593) (lf 141304358969537)) (node (lf 7896026205551422750854) (lf 12953559197) (lf 14967070879) (lf 3195211)) (node (lf 10805813401) (lf 1613893) (lf 131957033337000) (lf 14228168788)) (node (lf 4094009387) (lf 15906611405) (lf 1859795) (lf 16912449553))) (node (node (node (lf 1302663) (lf 131955623329876) (lf 1302663) (lf 1302663)) (lf 66524816023577) (lf 136903762043033) (lf 3350935)) (node (lf 1269787) (lf 69823216672799) (lf 14967054497) (lf 3457383)) (node (lf 11611218085) (lf 118210990497987) (lf 68727060930667) (lf 17046741118)) (node (lf 11879702699) (lf 16040714439) (lf 141303956054201) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 12214648886) (lf 1335431) (lf 1335431)) (lf 8855301943827497320592) (lf 1744981) (lf 1720445434923434046)) (node (node (lf 14161207443) (lf 16912449636) (lf 14161207443) (lf 14161207443)) (lf 1414164371881812010) (lf 999920078253867162) (lf 3522847)) (node (lf 6241624093) (lf 9371810785588751483038) (lf 13208364209916567142438) (lf 3375485)) (node (lf 89464347826477860678582280) (lf 8560262142083443753096) (lf 69826572574823) (lf 1106022))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 12416491669) (lf 1540279456911376406) (lf 70927023808625)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026781) (lf 14832803997) (lf 3522875)) (node (lf 12819112095) (lf 1597507) (lf 66527500738633) (lf 10200743941)) (node (lf 96218878664867) (lf 1679437) (lf 111225898279995991999184976) (lf 14227767313))) (node (node (node (lf 1286277) (lf 13422592072) (lf 1286277) (lf 1286277)) (lf 828762948696850582) (lf 66526426882073) (lf 141304224751809)) (node (lf 48930482233353) (lf 16980091053) (lf 17114587343) (lf 3359063)) (node (lf 11208532131) (lf 117111747289283) (lf 1630363545496281130) (lf 819205)) (node (lf 11611234469) (lf 6375989323) (lf 1024121) (lf 100065759117336))) (node (node (node (lf 1695903) (lf 14362116182) (lf 1695903) (lf 1695903)) (lf 12416639129) (lf 136903762026697) (lf 3547567)) (node (lf 50029859659795) (lf 140200686117051) (lf 17248755921) (lf 3457387)) (node (lf 56627600613411) (lf 963883583378350214) (lf 62129722662989) (lf 11275395112)) (node (lf 11745452199) (lf 12396576851988690042896) (lf 140754200232120) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 138550679928886) (lf 1597603) (lf 1597603)) (lf 1466531) (lf 117112149942421) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 16643981414) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 1810525) (lf 3424553)) (node (lf 14832345243) (lf 35738356162593) (lf 66527500755045) (lf 3383707)) (node (lf 128104447385737) (lf 58829979607107) (lf 69826438291535) (lf 16643981319))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 101167016476820) (lf 122610110881943) (lf 70926889525313)) (node (lf 47830836371475) (lf 106115557187741) (lf 139103053717661) (lf 3522881)) (node (lf 14966579355) (lf 13624713411) (lf 66528037642281) (lf 12214255621)) (node (lf 129204227498147) (lf 14027432139) (lf 132507192107241) (lf 14630920282))) (node (node (node (lf 1679533) (lf 136352864600136) (lf 1679533) (lf 1679533)) (lf 35737953558569) (lf 14564384981) (lf 17249018097)) (node (lf 101715631349911) (lf 35738356244535) (lf 140202699612367) (lf 3539287)) (node (lf 15235080355) (lf 954875284410613892) (lf 129207851638955) (lf 15704342533)) (node (lf 12685025453) (lf 14027448523) (lf 1024085) (lf 117657945423896))) (node (node (node (lf 663569) (lf 136353804124246) (lf 663569) (lf 663569)) (lf 136901614297257) (lf 14564270233) (lf 3244301)) (node (lf 102814874558611) (lf 140200686117039) (lf 1153043565163249824) (lf 3457393)) (node (lf 56628540137507) (lf 99135754527523827993837576) (lf 139104127639757) (lf 12483354682)) (node (lf 16040452263) (lf 16174948557) (lf 14020102025498287898684) (lf 11275124776)))) (node (node (node (node (lf 172037) (lf 116560715481146) (lf 172037) (lf 172037)) (lf 12282388627) (lf 990910679573217428) (lf 140754603065566)) (node (node (lf 14295408787) (lf 136355146301546) (lf 14295408787) (lf 14295408787)) (lf 105015911211163) (lf 14832853149) (lf 3408183)) (node (lf 12684861589) (lf 96718788228421268019740704) (lf 62129454243913) (lf 3506559)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 140203907735727) (lf 17046683655))) (node (node (node (lf 110512261243017) (lf 128655746220096) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973103861798) (lf 972895731106496662) (lf 17249067261)) (node (lf 118209782210711) (lf 16980091067) (lf 69825364451359) (lf 3211591)) (node (lf 1318945) (lf 15235342531) (lf 132506789159081) (lf 12885991488)) (node (lf 129205167022243) (lf 14027432133) (lf 141303419314353) (lf 15704342545))) (node (node (node (lf 647185) (lf 119860995244116) (lf 647185) (lf 647185)) (lf 66524279136297) (lf 14564384969) (lf 3187075)) (node (lf 119307280490633) (lf 69823350956063) (lf 9371950412022486253726) (lf 3391845)) (node (lf 10773348923200854310916) (lf 56630687899719) (lf 1062978719843958954) (lf 16644087928)) (node (lf 15906349229) (lf 13893198023) (lf 8120901689) (lf 131951596797976))) (node (node (node (lf 1712273) (lf 128657491050586) (lf 1712273) (lf 1712273)) (lf 12416524441) (lf 51133398212635) (lf 3244303)) (node (lf 120409073901723) (lf 140200551866551) (lf 15772442819) (lf 3408249)) (node (lf 100617059360931) (lf 128107132035269) (lf 1135039063399416012) (lf 14228185172)) (node (lf 62126769446959) (lf 14698586323) (lf 140754468831452) (lf 138549740404776))))) (node (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (lf 132504104607917) (lf 14430134419) (lf 2089087)) (node (node (lf 14161191059) (lf 15704342628) (lf 14161191059) (lf 14161191059)) (lf 136901614182553) (lf 122610379350171) (lf 3490073)) (node (lf 981886983818403986) (lf 7084410014100092207262) (lf 1612349146718330950) (lf 3539321)) (node (lf 89464347826477860678582308) (lf 7969930299079227113608) (lf 62129856929895) (lf 819207))) (node (node (node (lf 1351813) (lf 128655343566906) (lf 1351813) (lf 1351813)) (lf 12685041813) (lf 52232775720983) (lf 70927023841401)) (node (node (lf 7822122132367603810436) (lf 139654083887216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855786745484361882) (lf 139103053766813) (lf 3178809)) (node (lf 86441664369572614550798358) (lf 141300197728441) (lf 66528037642341) (lf 1187845)) (node (lf 58827831894059) (lf 981897982156300482) (lf 1080995317913600174) (lf 12215001142))) (node (node (node (lf 368657) (lf 116561655005256) (lf 368657) (lf 368657)) (lf 101717107859607) (lf 48934106603545) (lf 17249067249)) (node (lf 1253401) (lf 16980123837) (lf 14967038159) (lf 3342667)) (node (lf 7084274890716363292816) (lf 46734143692867) (lf 136355079848104) (lf 14362001413)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 1859763) (lf 16912621692))) (node (node (node (lf 1433735) (lf 136353669906516) (lf 1433735) (lf 1433735)) (lf 11511308765289750265880) (lf 14564368585) (lf 3449251)) (node (lf 32437673631771) (lf 106115691405495) (lf 17248805025) (lf 3506535)) (node (lf 774711505958748292) (lf 118211393167559) (lf 62129722712109) (lf 1187975)) (node (lf 11879702695) (lf 16040845519) (lf 136904835801273) (lf 102265856147496)))) (node (node (node (node (lf 1597575) (lf 128655075131446) (lf 1597575) (lf 1597575)) (lf 8855301943827497287824) (lf 119311307530437) (lf 1720445434923302974)) (node (node (lf 12013756563) (lf 17046683748) (lf 12013756563) (lf 12013756563)) (lf 1414164371881811994) (lf 999920078253801626) (lf 3178789)) (node (lf 10805813403) (lf 9371810785588483047582) (lf 1612349146650951718) (lf 3391869)) (node (lf 89464347826477860678565896) (lf 1663051) (lf 62129856897071) (lf 15704342535))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 12684927125) (lf 12617996333166656798742) (lf 70927023808577)) (node (lf 30238650343447) (lf 68723839311931) (lf 16980353229) (lf 3350935)) (node (lf 14966595743) (lf 5033746499) (lf 66527500738601) (lf 10201636888)) (node (lf 102816082665643) (lf 5436448843) (lf 111225898279995991999184944) (lf 14228267092))) (node (node (node (lf 1417349) (lf 13422608456) (lf 1417349) (lf 1417349)) (lf 855785096552431766) (lf 48933972287513) (lf 17249050865)) (node (lf 84628054252196339615170568) (lf 16980091037) (lf 17114587295) (lf 3424599)) (node (lf 11476967587) (lf 117111747322053) (lf 1630362445917274154) (lf 1089636)) (node (lf 12684992683) (lf 7449731147) (lf 991333) (lf 105563317338136))) (node (node (node (lf 1695919) (lf 14362132566) (lf 1695919) (lf 1695919)) (lf 16711622839) (lf 119311307448473) (lf 3383707)) (node (lf 50031738740763) (lf 106115691372719) (lf 17248755873) (lf 3375473)) (node (lf 30239724216359) (lf 963883583311200390) (lf 139104396091627) (lf 12214255623)) (node (lf 12819226795) (lf 14027448521) (lf 136904768684216) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466515) (lf 119311307415701) (lf 141304358887615)) (node (node (lf 46730922074131) (lf 16912449638) (lf 46730922074131) (lf 46730922074131)) (lf 103916399648923) (lf 14832853205) (lf 3457321)) (node (lf 10805813397) (lf 96716463925156082222497824) (lf 57731273498697) (lf 3408255)) (node (lf 128105521225897) (lf 12175256455500821782594) (lf 69826438291503) (lf 16644104312))) (node (node (node (lf 1630343) (lf 119859653066816) (lf 1630343) (lf 1630343)) (lf 103366039732372) (lf 122609976533143) (lf 70926621089857)) (node (lf 84022336846697872777953286) (lf 139101174472891) (lf 1826911) (lf 3547567)) (node (lf 12819095703) (lf 14161584323) (lf 62129453998121) (lf 12214902838)) (node (lf 129205167038635) (lf 13758980293) (lf 132507192074449) (lf 819217))) (node (node (node (lf 918828892453732484) (lf 138551887888456) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953558553) (lf 119311441764553) (lf 141303956250817)) (node (lf 88520954912905) (lf 69823350956091) (lf 140202699612319) (lf 3391835)) (node (lf 15235113123) (lf 1630279) (lf 1071986469458690250) (lf 16107044869)) (node (lf 15906250925) (lf 14027448519) (lf 827477) (lf 10201366552))) (node (node (node (lf 1187977) (lf 138552827412566) (lf 1187977) (lf 1187977)) (lf 136901614297241) (lf 16711884953) (lf 3326221)) (node (lf 120409073885339) (lf 140200686117023) (lf 1153043565163184288) (lf 3482023)) (node (lf 56628540203047) (lf 114912455614661) (lf 139104127639725) (lf 12885426183)) (node (lf 16040583343) (lf 16174948553) (lf 141304224653533) (lf 128654135607336)))) (node (node (node (node (lf 303109) (lf 117660227125306) (lf 303109) (lf 303109)) (lf 12550824099) (lf 972894631594852500) (lf 140754603065534)) (node (node (lf 10537345173) (lf 138554169589866) (lf 10537345173) (lf 10537345173)) (lf 855787295844221098) (lf 121510733455565) (lf 3424567)) (node (lf 14832345237) (lf 106115691421881) (lf 62129454243881) (lf 3539327)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 140203773485263) (lf 17046757502))) (node (node (node (lf 6198790635083801870468) (lf 131954281152576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1396149973103861782) (lf 999917878962077846) (lf 141304359002305)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 14967070935) (lf 3375433)) (node (lf 35736342749209) (lf 14161633475) (lf 136904835670185) (lf 13422362629)) (node (lf 837765199746654370) (lf 15906513101) (lf 9445818464107210014896) (lf 16107044881))) (node (node (node (lf 9961593105864873607174) (lf 14227898452) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524279136281) (lf 16711885015) (lf 3195139)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 14967087313) (lf 3424613)) (node (lf 95119098552483) (lf 56630687883331) (lf 1071985919098699946) (lf 16912449541)) (node (lf 8707709976289488486564) (lf 14966972619) (lf 13872528070709319761976) (lf 136349643374616))) (node (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 16711622825) (lf 52232909840411) (lf 3326223)) (node (lf 120409073868947) (lf 140200551866543) (lf 15772442787) (lf 3424633)) (node (lf 783718705347707014) (lf 128107668906181) (lf 1135039063399415980) (lf 14362001415)) (node (lf 35737416605737) (lf 14295916739) (lf 140754468831420) (lf 139649252048936))))) (node (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 132504104607913) (lf 14698569923) (lf 70927023726655)) (node (node (lf 10403111059) (lf 16107044964) (lf 10403111059) (lf 10403111059)) (lf 9150449853405433495704) (lf 122610245001371) (lf 3522841)) (node (lf 981886983952621714) (lf 9371810785588751548590) (lf 1612349146718330918) (lf 3187075)) (node (lf 89464347790445215167578120) (lf 8560226109437932765320) (lf 69826572574827) (lf 1106020))) (node (node (node (lf 1613957) (lf 131953878499386) (lf 1613957) (lf 1613957)) (lf 12685090981) (lf 1540282755513507910) (lf 70927023841393)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 14832804045) (lf 3391803)) (node (lf 10805829787) (lf 9445602264933595545776) (lf 62129454227529) (lf 1089553)) (node (lf 58827831861283) (lf 1053955576194228418) (lf 1144046262788145326) (lf 12885426193))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 855785096552530086) (lf 66526426882121) (lf 141304224751857)) (node (lf 48930482233367) (lf 139101174472877) (lf 17114587351) (lf 3178833)) (node (lf 1335331) (lf 55531042054213) (lf 1925227) (lf 14362386518)) (node (lf 4094009381) (lf 5436465227) (lf 1728691) (lf 17046683665))) (node (node (node (lf 1695879) (lf 138552693194836) (lf 1695879) (lf 1695879)) (lf 12953526455) (lf 16711885013) (lf 3482023)) (node (lf 50029859676187) (lf 106115691405487) (lf 14832836769) (lf 3539303)) (node (lf 1368103) (lf 118211393151171) (lf 68726792478821) (lf 10201653272)) (node (lf 12819243183) (lf 8781650092566125297862) (lf 140754200363224) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 1499315) (lf 119311307530389) (lf 14093889002892771967038)) (node (node (lf 14161240211) (lf 15704342630) (lf 14161240211) (lf 14161240211)) (lf 1414164371814563866) (lf 990912328639266970) (lf 3195173)) (node (lf 10537361557) (lf 9371806279240076607646) (lf 1908841) (lf 3416479)) (node (lf 128104447402149) (lf 58829979623499) (lf 69826572574767) (lf 16107044871))) (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 103366442500260) (lf 1540282755446259734) (lf 70927023743041)) (node (lf 47830836387863) (lf 12953559227) (lf 16980353181) (lf 3375425)) (node (lf 10671579287) (lf 1450199766641705027) (lf 57731139051561) (lf 11274616837)) (node (lf 129204361732267) (lf 6241755211) (lf 111225898279995991998988336) (lf 14362001425))) (node (node (node (lf 1417373) (lf 128656283091016) (lf 1417373) (lf 1417373)) (lf 855784546461073558) (lf 66526426865689) (lf 141304224686273)) (node (lf 84628054252200188107210760) (lf 9298023808194401632412) (lf 122610245099727) (lf 3473751)) (node (lf 15235063971) (lf 918844288368394372) (lf 130307900137643) (lf 835589)) (node (lf 15906218155) (lf 6375989319) (lf 991317) (lf 109961363914776))) (node (node (node (lf 927837191354318982) (lf 128657222615126) (lf 927837191354318982) (lf 927837191354318982)) (lf 136902151184567) (lf 136903762026649) (lf 3178765)) (node (lf 50031738707987) (lf 106115691372703) (lf 1153043565163249872) (lf 3408241)) (node (lf 56628003282983) (lf 1646665) (lf 132507057873101) (lf 12214919222)) (node (lf 16040452267) (lf 16174948559) (lf 1153058409375531192) (lf 119858042454056)))) (node (node (node (node (lf 1089541) (lf 105565599039546) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 121510330671253) (lf 141304358756543)) (node (node (lf 10182981046451145187332) (lf 17046683750) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 103916399583387) (lf 14832853197) (lf 3326251)) (node (lf 12684894365) (lf 96718788228421268288241712) (lf 57731273498665) (lf 3441023)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 140203907735787) (lf 16912449543))) (node (node (node (lf 1122313) (lf 12885721152) (lf 1122313) (lf 1122313)) (lf 103366442385556) (lf 999917878962176198) (lf 141304359002361)) (node (lf 118209782161559) (lf 12685107373) (lf 69825364451415) (lf 3391811)) (node (lf 14966579351) (lf 15235326147) (lf 136905372803273) (lf 12483338298)) (node (lf 102816082649251) (lf 14832738507) (lf 141303419347177) (lf 1187940))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 66524816023607) (lf 136903762043093) (lf 17249018049)) (node (lf 101715631349909) (lf 69823350956087) (lf 140202699579599) (lf 3440987)) (node (lf 8338730055520019054755) (lf 43435608825923) (lf 1071986469458690218) (lf 16107217008)) (node (lf 12684992677) (lf 14966989007) (lf 2039929) (lf 10201382936))) (node (node (node (lf 1319057) (lf 139652339056726) (lf 1319057) (lf 1319057)) (lf 12953526441) (lf 136903761928345) (lf 3162383)) (node (lf 102815008776339) (lf 105015911309487) (lf 1153043564894748832) (lf 3252619)) (node (lf 100616656707747) (lf 128106595147973) (lf 139104396091597) (lf 12886007872)) (node (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 141304224653501) (lf 131952670539816)))) (node (node (node (node (lf 565253) (lf 119859250413626) (lf 565253) (lf 565253)) (lf 12550824083) (lf 990909030104334484) (lf 140754602934462)) (node (node (lf 117108525703317) (lf 139653681234026) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844221082) (lf 139103053766869) (lf 3473719)) (node (lf 14832607389) (lf 106115691421857) (lf 66527500755017) (lf 1105925)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 140203773485231) (lf 10200743953))) (node (node (node (lf 7379382255801213173892) (lf 136352327729216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396146674501730326) (lf 999917328870719638) (lf 141304358969585)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 14967070927) (lf 3490121)) (node (lf 35736342732825) (lf 15235375299) (lf 136355549880520) (lf 13422862408)) (node (lf 1053937981860438178) (lf 14832738501) (lf 9445818464107209818288) (lf 16643981329))) (node (node (node (lf 1302673) (lf 14227914836) (lf 1302673) (lf 1302673)) (lf 35737953443865) (lf 14564384921) (lf 3219847)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 17248805085) (lf 3359079)) (node (lf 11342749859) (lf 56630687948871) (lf 1941613) (lf 16912523388)) (node (lf 3288719399) (lf 16040714443) (lf 141303956185305) (lf 138548666662936))) (node (node (node (lf 1234000593027235859) (lf 136354072559706) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16711622809) (lf 1558297154291458122) (lf 3424531)) (node (lf 837756402579759250) (lf 140200551866527) (lf 128658095751330) (lf 3449251)) (node (lf 819750800968704134) (lf 128106595131529) (lf 1080994218401956012) (lf 14362402902)) (node (lf 62126769446957) (lf 14295916691) (lf 140754468700348) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d4291889091c7214428e884c91c31cfc2918750919f0b242ff48bb8bf617f416387608a5f22ec426852f0fe522ee28a85170fd11d8625288ce8eab0bc430f4745858a08c23a0c1190786257239ec17704951ce63a985670e951cce16b860a8e5f09fc2f4470b92161c2a392c59711d11c7e16b860c8d9b241421346cb8dfe1b3235fc27f0bd519f638986ca8cdb08040c646658af2198e16585fc884b0b34165842489cf0d6c28244258aee01521b9c211055e08ba063c0c712010bb602e86630cf9031e053842501621ccc3328251018e25ac1b9873905da19b42f586df002e1a5447b820f05e21d844b486bf0eba0b1449f822f09ce052c48186028d7f1994128896b124e17aa332c42501621ccc05389390e661a5447b82d102ce2382286c40112bd10963a280a70a1a109449582510bd5109622e84250e4a1c7c00b825504be1ccc397869511ee05e40bb88bb087610e41f0813900dd14363a2845d12d614344b087388a1b25ac3a280a70a1a19943b0450d8e8a25ac28682d712761cca332c7250e3e131c21e861f0c360f8c095892c8a1b17ac136827d0e661cbc3a781711229142e2c98608884b195c39c418984da17b20c3c33106d1031e063842512021d140648441014e061c39c818912c111362c5850c8313110431186430caa256c4ac87610eaa1cf43a088fb06ca23ac3a78355096a162c30487110e2e19b433286910dc21134399894f0a16062428e85ed05021cba226c26f0d7e17b40b38188830f061c399896b08991a4e37f8692889b110449d41878e8a25ac0c382d105ae250c3b041878882029c4718761128e24843a78741089a1cf42f384c70a6e14f421e87550e5e0d540c348e38192110405385e711ea18bc3aa894d0a6e238a47ac0c90882029c47a84411252238e4aa873d089a1d020c3c01d0032248c100818711c614224b5c74b0c9217443ae46698aee25721b9c251003e006412f872f11ee17a43a7850f0a7a1cf41b9835b0cd21b924b4c5e90a1e14f429c874f0e7a1d541ad89678b161412481c1d902c90dce28781670a7a1d3c39e835b0a110bb612880c50d7a083c47b869512760bb42f4850f06e61d3c38f801f0032005c0be800f029608bc11982c3014a11ac48143738a1e007c00c853d06e5249e233892692cb162c288850692970d6c213442581621ccc05384410896112421280c90eb21cf449d89650c46195c32986410e721d543b0860d0e2219b4357894b0635259616886949237187448d861e92c707c40374189803a0064287853d0311258613c85ea92bf12f421c492b88ae24aa36dc70f0db525762bc8054929f1d3c0b8872f129e0a042f646858db21a124acc44f12b1256e22889598cae1d624abc5370bcd24a64a9860b0bce1d3c29b892892ab1c7c47583f90bce12d421d83e112a61834314862f0eba1d5429b84a906d20cc420c49538e2e199434e823a92a30d3420c46998d321c4c35749478882179c4a7873d089a251a37ec6650df9252e100894a929b14e44a6874e929f1d3c29e894d82e21cba4a5c72f129314f4488494792421d021e8c60d07a2182a4a2c2d70475250e263861e9283084414f48f58bd623d413e872e86e70dcc39e493f84de192c2f48017058a083c47b822f0652052c0c781d102c924f616285fe927709b42f5493984da17ac233892b8e8217543a548e18c8219243b0875d0ba61d04233826d0bda24ac39788e10e9d06260c4872e9257143c32087610a7a1d3c39e892b06b61c6446b850886e70dcc1ad874e8d2b083c13682488ccf199c34a4937899e0e84248493586961062499c4b10bf51c36387870c9263195c2f349278ba61d0248ac01d003208ec34c866d0d22245439789270311245648a874a925f115c2f548e1803a006413685ed0bd6143c495818911c21c42496c45d0c82131c27b8439087a100c1ea85e706f20da2495c6230ca6182c494c58b0ea9249e287851d0a461d5439e8461124b194c2f349238a1e147429187550e7a18fc23085e692430fe4229891f898e10e248ec3fb092a122a48dc4d90b3601ba48cc2c700a9245e32585ea922b11742e8875d04fa244e32485ea922309f42f6490f8c56162c2ee860b121b1be4485c7130e21242613c85e88d7f1c9438f826f049a0bbc176806e8cd30dcc33486be920324043ac49078c26241636686ff0e2d240e39e835b06e524062e6874a91ff164430548fd8c9a17ea47dc3f908aa10ea47cc2c5065123de107826d049523d60b8874e91e7190423a85ea91e3026c20d48df876e237a475c3f908ae10e21f1c3e311d523be0dd855c91db15842a548eb83ea01ba474c63f0c35239e1dc81cf00a923960c288e38dbe2386389869091bf0ee42fd48dd8b3218e430d48db8476141c46cc69f11af1bd437148d581fa122a469c0b1047923460b8823a919f128c02a48cd857e231233cc5570aba076c1dc80548ce319e432fc0490cbe19c2465c5850a0d196632c80009193000402486590e0e19ba463c7130d3123162ba857300a9230e1d084d30911230616e860a82e705cc0ba865d8002017432e87090cf122fe33c805c917b0cdc19985549177100c20280149173026c20e48b782be08ca45ac0a1083922ce40087e384c21f8a458c8af1112224c28888a0915f22bc4418519110d22be2898525112122b62e685cf10b9) (ReplayFast.packedGroup 6 0x73c2ae469985a6094c0b8823b0d320c5a28cc519121d1cc62888966802b1d5c00a47238e8e1d9a387c7430ec91c2639d870e8e0f1cd438446ff8ebe1c1a37bc75b0dfd1b663b186f68dab1cfc36c46d18e5a1b52361c7510da11ade3a686c28d6b1cc435b46ad8e6e1ad2355c7490d5901be394806e83c71ca4355402f804200ba03cc1e300f101060108040807b008401e403f804200fa037c72300dd0036006806e8017002c0374009801201ba00ac79100291d9e3bf80148ecb1dec00a470f8eee0052384c76f00291c1e3cc80148dff1e5400a46f78f3a005236cc77900291b563b380148da31e2c00a46c38f0e005235bc76b00291ad63b980148d5b1e0c00a46ab8eca0052032c0650029018e0318014806b00d400a403380660052017c02f0029019e0338014806300c400a40498d5a012234bc6ad0d2d000637b80008d031bdc34046a78e121b0a347c7090d1d1a0e383868280ff1bfc03f432f8e1e0cba345c70f0da91a2638786a6824b1ad409246878d6a1aaa33fc6b50d0d19ce36c86728ceb1b64368432f8d6e0cba092c68b024919ce344812480ff19fc03f40498cea0122330c6730091000633080008e8313f44774173805605ca047c0770e810236046808e848b086412249e5850a27920adc01d02b502d601480b486c300b41b043eb80e60faa04bc01b012d0dce13c837280f301e44f64187806a061a471c02711c50226018808886db00d41b6436b806a0daa1b4c03506d10d460138350808300bc02043f780f60fda052c0230149082603c8208841b01e4106414580ee051201ec02f007900fe017803e87c700d41f140bd806202f205fc031017d030601880c082ff00cc0bf40c38062030a105c07904150606019818082fb00cc0be4353804e0d4a1a7c027069d05960128164937f0ed44df4927804e249a4f7c15f02c606fa4f6c1c904151bd6388860a8dd71bd437549eb80760382374c70f0dd11d062fe87410bfd27a62b7857100a919de0da829c80bb19dc02e49e7839e06fa2e0c4b7084d16f62de83bd0b81279629e84770bdd278e29e85e893c31c442d649df83960a724eec3f109e1276e2c8860893b306ec14e49d786c610da4eac97d10c9274e29c85e88e2716ac36fc7130dbd1b8638b858b0a221b824bec5cd10b915f6152829d022219e22bdc57b00a615f2047c08f12f91ae638386b88dc31bfc370850693a314a44ba49cf85ba0a324e6c8c10c16272e16a880093930144027857e938f0fec24f85ff124626a624481db0222237c02a499d816226744cb4309826a04e44754307861201a41834997816211242154963932e182a4a7c6e10dfe1c5c305491b896612c402a48dd895a12bc02a4325864a0c8412345b382720c2a18ec233045e046c052405f8c7e017c46e80310066018c032872311ee16cc371891506391b8e16289a88b6723743c58031006623dc3b7863f12721dac0b884310ef2148c30e85830a0e1b8c37a869f123616cc4a782c505761ddc3b9892d84a60b4c11d491b8c7e23742f38457063b0c743bd48dd91ba017c31f891b0c7e24b42cd895f898e186a496c05f11ba01bc0958135125924e629c896c926700cc4b148f98b360bf430e48dd89ae2372219c023004e1072218c46112ad0c762ea878680c30fe422b841a80bf18fc03c807b0f5a257c3db89c71272186c30e85c10a721eb42ff806100be1d9447c831d060a17942198431041e24ca49cc63f0b6624e42f349c78c7e1eb44e2c2bb0bfd270e09a843e9383044424746778e0e19da4dfc333074d26f6011811b0cd110963a684249377008c013841e85f70bec12749b98c6e186a4dbc63f0bcd26d610b85c88dbb1bfc36e4997932e1c624d9c65512c126c62a984908d471ad435149af8aa60a924d6c08d01fd26ae46b86ce93530aec18249a78a22259c4c1860c934b11442ee46f38dea1bca4d1c3f9086d268616a860a8d9b162c1ad86cd0c11267e058825512ee0b5c4cec97f047923e603c807704f223e233dc67b00b9266e1ad8999884e1b3c4cbc6f50dc614124cac2110b91264e108829c8e231c44389c7130dd9264605080e08f5b1eb43e2c7c50ba21eda3d6c4a90f59263e2c28504931b0b4430e497b813608d23e0c97b0f8125f64be85c88aa31544152498b88c61afa4c4c1710a0d261e31782d712a61c7a4c2c7170d3b1bfc34e49838e2e260637f86e092ff1b4436c86a092fb003c00884fe92f717343db49798402062a3d6c7ad0baa1eda4bbc0b108510c762f5831d00c2017c15d893b060925d610085ac92e7053c2e449718b0e18224b7c40901fd25b613e85e892d712642ff49698afe18024a7c6390bf924de49b894e92bf18e42fd493788ce24da359c71d063219ae33586b292bb0d6c4adc5910a092566136820f045d25562c88506929f17343e0494d896a12224a3c0b1127f0b4c11e493988ae24de2ea87ac9267092c2e4815302f919c6338805c925702c411f466f8cde012232dc4b509e9196632d86589253100449b447f8346069c240847f01d203bc1c9838f1191183e31782d50c1d1b0638386c0924f0ccc1da8352848b052c122823292470fec24549198c9e24544818577126524562ff85fd096619a2044c0890179240e1648918920316a445848f588ba21aa471c3bf06a51fa647187f70fd2146c3f948e391c6)) (q (ReplayFast.packedGroup 6 0x132c53c4751951e1d6c51d807a8e5b11144bb443395121cec1108023000e0014001802508661a7c34e88d70d6229f43ad8233046a09f415386b5062e08043ab8a970ca600840038003000a1b0c2848a6f000e000c00286c315261d1c1ad85e70a6e1b52219c735000e0014001823d04762a5437b87350442008c00380050006009411984330e5a09ec3a844338e6a001c00280030162173c39184330e1d2a5639a8a9504752a3e003800500062a3a54cc6f7151f172c2e78a8e952f1cd454ac2210046001c0028003004a08cc13e8750838b071418b4a2988b228a24fcc1b905491ab60fa830c80df2a2439d87350442012c003800500060b44169861f0c3a1ab426584cd098201ba1fac5870c15030e09480c280df27e403781ef05490b8e32a85370bdd02b617180ad0479009e1fd841e8043009c010850f07ea2382549c45708670fe4219407b800e0014001870f08ce01ea548c6a3047d2a3639b86fe9513001c001800515122a3437f4a8f80f61bfa46dc1711516236a546c2210046009416282349517088412887989513088401180250b961d6c13c8232950f18ec30d4a8195021bda542c4c10c3d1d463a886b49507173437b4a818b961bfa53fc5cf0ded088600380050006088437b8a7d8b9a1d323a8c1710ea10fd61fa838a94f704e409982a094f313340374a7788ba29c632b8960844308845388a6e94eb118c3a1c2850bd5061610081848443001c002800304421bfc3a18736931f13d42ef84f08ecb08043b247438b8e119c21947378ba61d0a110c747000e0014001864914ee08842f584750da21cdc53a476f86b6263a39bc5eb088217fc15385c7000e0014001823901620b1439d825504221cdc3b782d30ec6287c11e84b7096a1a6c35586890916038c4e742218c9229dc11085fe933f11144cf4a77895229ba53ac20f0e0d29ce1ee848e94e3171c22b8432943f02c411e86a10cea25da3b7c7350ede0b1439d82550e6e0b4c31b85eb08ba11c43a3873f016208f43508675143e265a271c14509c604ac30f4a6f8e8628ee2ea874c8da7114c51d467f814208c2189c42b048326ac28440cf82e202c41ad85230072265c36786d30cce19fc351818b019e0c4c1204a6d85960b3402a4a6b857a0afc48d805514d30f042fd4a679376127c2ff85fb057a0afc1e0805494cb03d4247438987ea0e22531c29f039a0a92530c2ad0d3106a60f081490351183e4a082a303da279a1ebc62f0c1e1c444e84323895217ec2ff81db07ae01541de84ef09f20c8c52fc12d02890f5e08b811b07ad2976136824694b704bc05e4a5986b210aa52bc34d146d2956005800d0061142e25c850a94a710ec1f0818694a311442248872949f119c00d4a4d896e21aa525c4a9092a2202524c5250fe1291e32b8a02948b195c00d43d78c9212a421084f909e60f5c1dd85e706f60fda521c37706620d3a520c3fb092a106a51fc60912e2162c4474a018d8e0faa163ca01095e0b1a3d6c3e909ed01ee01180270e8612a4210407780ee01ec3d684f8947b12a451dc3f908350b1e50089c7058e2372515c219145505ae0b5850694730ccc33ec3b5069d0dc633e8370946f0fe422a8418946b116420d47b987f6127c20d46bd876a123a33ec67d0d791d3e3a787b89467118c2f64a3185aa1832517c937091d28b6516848889070864240c4fd0b910ebe24083af090528b6099848e945705ec12342e186720f6c1b442df85c20b7c45f4a2987f21072513c00b0d69281e00586f6818f281c44d401b84de17aa00cc01b0032031c0664a138802118c50942c9893e17ec2ff83fb059226a2512c1510379288e42182d31029288637e86a8943f0d6c3a84a1d910e161c4424a199076161c41e48cf894a233a141c283143106ce27e81b30aad1f2605887c89437003400480329207164444a42c98592240c46f83c1091e286c20f49a98bfe17ec4d4848a938f23142fe49c187ba26fa4ddc49f0bfe17ec0ed83fb1376271c4e0811b00aa237c2478a1b810624da4e0c1db07f6127c4dd841b083e11ac1e0834f00aa0ccc4e046878d0e1c7250cc4630bd5285e25a80a711d5285622b85e68f731ee43c486708a4314844414a13816e10e2508c0b7049125560b889548daf1aa436b847f0515283e4828608941b19ac38e42dd85ba08f2505c8850b22220a504c2e105be19c2503c5911125281623788c984ea17aa077c0ef1191280e2378a028f671ecc006800900161aaa34cc2010d31280e14185ea940317ec2ff82c9118927fe10c817c835f06bc2ac457d837615f24fec0a3058608c24fdc80d0ace20224fcc133020127de0f781f302ad27d603683dd0aba1d240de49f3806a00c421d40c1826e03024f8c3e106d9243e4e5890e93db0b5416e88009397183447789ca92cf227c2b3888c926f04cc07f47b7926e1eda487c8170e3e1ffa3bdc77b1132159c44348ef85ba18323cec0690b4d1e66012802304651e5627e82130b911e461fe84fb0b911e2e09b80be8f0f0d341c2453386920e12294c5290a6622223c1c2130b92053c1174075846208dc1098164808301d4020477f84be094c3e5477b8ac615a44424779842a0ffc2e44777817209223b5c00f042a1daa3b9c05101fd1dbe0128023046d1dae04d8767846608c40eb81648ecb0b4c12983168ebf0e8c1a047498aaa) (q (ReplayFast.packedGroup 6 0xdc4215491f88ba247a580c41b083e11941a74aff80ee129c255805495fb175443346118c22260c2834aa98b162aa44b24afb893a123a219c077001200342194af98ab615540f781bc95ef15542ac84fd03da06f257ac0770946129447388dc93d301dc4f485fa95e7205c3168828935705c42918508802f0a0432a8016885b0d6c2248ac3135610b2578c3db06720e92577c011017d2b760978adc822b04540a24aed81ea0a8a575c365086d2ba62cc861a95cf04d40484ae58342152a571c45d086d2b861db83a695bf04d41824add810e03fa564c0770c3e2b2430d4adb80ee00244704ad98a0a145c28887f695af05e41234ad586022b3a569c4d715a3167430d4acf8b3e1872566c1f50b492b2e03b800b001a002437f4ac9826a0f8a563c1f311992b1605d8438919b01dc46640cf8892033a54ec25515391dde10d87768b4701dc08780548b43168403685a2819f094c0674a898b0a2a224fac3e513e92b0e28d876e94df13f45374a3d88a628f2512c1eb1449023e0a6808e94b7021c52d46c380ee002c004800d0d851c2603b800b00120034384493380ee24ca466c00b11990ad615a85fe9583192c2fd4abf841e02dc135824a957b083c18e8a99001e008a55dc01101fd2ae6050827b04652ade13b822e9407190c5014ab588ee150a559c14d02c92ac615d8600955f06ec2ab4aad814208d2555c177048d18f631e893c9553260c3084a5d841e2972553c40113692a960a581649547094c28b81710a0e1b9c35189448deb161c37a89d0954315b42fd47c588d6252203bc0770f8927fe25b894a9233003c07f41fb83f62462126c24913fe093254fc4070b91235620488d4824b0b6c09245358a6a19b601c825f0cd91f062c389a080ef01dc32487c0953b0b5c4694a9b8746122254cc23301020c7254bc33b06d12a5631d85fe952703f41514a8f896a266a546c33706a52a2e07e848e8f6f0cdc1a740778f6e01da544c51b149d2a0e19b873a94ff028420d4a7d8a7229e613985e893270aec4c9467d917a19f2539c71d0cd60c5a011c023049529be0dd855a94cf08cc117811b14cd29b6108822f14d70adc15c805494cf076c02a4a59843a087c3834a5584fa09fc01e4a4f8892266a51dc3f908ae106250fc3c3023e015250dc9f3095e1d8c33482bd0bf927ce2ff85fb057e19a24f4c747059a17fa3d2c4d905eb0bd430f401f8f4a002c004800d0e0d007600f801d0a051e861fd8a7312451e2e045878a8da31e84005800d00121b424e3c5c7048e092c09a80be9353246c11d823d02e202c43eb491b91a221b248cc1ff0ce1000e0018a66922b000c53548e7800629b2470c00314a9237600189c68647000c19148db800626a245dc003117523360018a1a8593000c164457d800615f2032c00300c9018e00180628063000c01840678006019a019c0030065231600189f2806b000c01a47998006246a3b1c00311b91d8600189e8863b000c18e475b80062452334c0030cd11d5e00189188ea3000c3b0474d8006239a02ac00300a919e600186788e8f000c462473f80062332150c11f02260a8239dc3c1069d1cde2c2899a8def12dc304464f876a0e92194c1d30415078e08880fe81b312a447e408f839606f203ac0750c961ca203ac08f00ea0b1449e85fd086607541e1857e811f0b142ff8003058a193c19481e3011e271c03a85fd078615fc0ec82370dee036405089610e6b29fc38746f789520292327c2790e51023e00182c503c6013c327832904f21bdc047893c8c9f0b1408c85fe80eb0b1432780750af217f2103c5d50d6d01d632782c50bfe000c03a82790dee078c047420582260402047c91b0e6901d60f1864f058a023c10382050bfa000c3348075023a17fa047c0030c9e0b1404783288e6b173c387443388661ca61e786f68e4f08c411a827d02c910ce001857503c62314166864908651c862ea870e886723742ff43cf8b9a1ada163c003058d0c4e31d85fa85df0fc41e242c78ca20b1a171c53708e2179a011c023049101be23882e2802f14e42f740078cae293a002c4b712e1000e0018007000a01bc3a6801704da2a0a110c2ef017d033625b8428812b119c32085ea80f712dc306406f84421e6202fc1e70415012e0a284f6804b26ac215402383e205f2010c35b0625005e3a68007000a000c541804b000e00140018021002e1174391401795121cec0038005000608840118025046609f435a805f002a080413f86d1046a0a9c010844115161cd43938721002e02c411e869f0d421a7433386850cea1ac418a8317027a18cc37f847100f6287c39f88e1007229644cb818b019a0f3c0b4816d012a197202fc007000600141108023004a08cc13f86d10042178c11a844115162a2439d87350e52017c3b182d700de1bfc2198747143e12dc03d86ab093217ec2ea842488671174010406f800e000c002806f0e462a4c39b405f800e000c002806f0e462a4c02f8a8c80df001c00180050d8608840118025046609fc368827d0d6a00842208a8b15121cec39a8471019e1cfa026c2bb0469008600380050006008454c804b8e6a2a2439d82d70ec61904037402195162a2439d8735044201340258023000e001400180250866188c1198235151e1d6c13e86b50ea21bfc16786330c521d5c3b1802111f21b0c46d858311d2) (ReplayFast.packedGroup 6 0x225443a88a30fbe10b440946258c4a18c25c9c8a11126214c44d881110e61f74216c0b108592e4609c813112452e3e1008836945f1dec517888a97132e245c6c4fd07312e26034830707f6004c0078b5d01fe2e040288b7f069d2e1e17e82ff00150c1e30a8306970b189c1614a2f913a158445149558fe2220c442880911fe260c4aa43078026003c18385c306a6249c0288a2f09110e660fa81ed0aad0c1e00d8b8506fa004c1a9892716fa01441cc8b87171229c4183893b171719245b74b8996de17ec326815f0a812e1e00780ff091a185c2fd8b6e970b004c1a8439987322df609c813109190e66007800b126603fc0f6848f0b8e055a0cac3030602002a00dc19500360e645be837d069a01ac036830f06160fec20d8b83843225cc051816100a92e0608780fe96fb01ac0ca801b0026003c1a7805101fe1e821ccc01b07f60654035800f09a612243d0839901fe043c5be8b7f86fa106a5bec013069d2de6117823504d604525bbc8e70c012c76200843692e70b04133822e87a70df41bb843680370654036806b0026003c1a9892706a201441be80ff12e60c3c18583d30036192c5b743d3832a01b40358927001e004c1a9805101fe25cc18583d30c020c842fd497389a612320cacb1d07f6065410e801316ee14dc1a78053076a0eec4b98b7896f70d6c12c899c96472c8c4554b7987f612241f287a1052608741b9853900da08242df85e1045d2576442886b110625744254b77963a1e845bac2930c022d965b28b678b962d9a58ec19500262c7429b8350963b12fc58e83d296e722a4106c5cd1119065610e81950c2a1e8414980f505362dcc29e834d041a01525b9c54316e309f459a4b6d84fa08ba591c5d111192bf62e88886841b058403681dd06e60832536c591133118565b68ab115f90f9e24782930c022dba161c8a50c5220f20cac2c30f420a4c07a829b0a7e0d3402a854102ba07740ca8a6c858712fc1618927002629bc2d083e687a72db430a42eb964621ca161c4d3163a0f4c175821d001e2dc43d083fb05360a4c07a84890b920e641ef814f0f6e186c29e82c296e3134c58e8b6f96da2bf657e888a96db17442e9885c963b2dac1cc8b1c96d71234149860087a7134c1e9853f16d30dec1be84ee8c2b2d9c45343d389a6004c30a83d307cf12241fd835306a20eec1bb83e687a70bac269806b00260e641e98927069e119452084f1014204525b3c5cd11152d9644485d1114d2d8e15f805496c32b2c5afc5d10d6d2bb65358aec9537101c54d46d980161b62026c21100992d761fd87a1137e123a5adc06900d6169222ccb2508b229fa5acc4591452028420d83bf0f32239c5abc163046d28a60508a2881df03a40774b558c722cc25a9c0b708be10f44a1861b06060f8a575c45515d52d4637e89a4969f138426f8418969b132c5434b4983fa2d22318c63111492d2e2ea8868969304e41f281f50db3002400686d883fb0f9409c81f5001507160e281fd03192d1e421863511492b96572829c822f045c0a241d1801a00240058722833b06740cd81d104152b5e107826915ad2d162e6884a968711a457f841a96830c0412345bb86ca10f2161c06d00d6015408083a1058608342bd81dc858716ec2db81dc85830b0c1608054967f122c24480f5073a015255ac72f156a1afa59ec457134519de15e8676952b12a454a4b3b8c76250a139c53d08d609cc2f647cb84d2083c533425d84ba1f3412b87ca84bb098c12e880094bf13e452f84ee96631d6c5988b36967311ac29b89b6966f17f42fd84b111cd2cbe13c809492270fe459583f9164a21cc2338b2f07f22c944898872966b057c1174b2f87f22c944398b2f0c9212a413f8323166717fc2fd8b318aee239a597c3f9164a119c4394b2d88ce29c2595cb2b10e9246e403891b0fd92cae2e8886a965312a41894b278b8e05841658234964b0fe4591c5cd10d52c862dc84f2963f0a8c09881008567171c051823485630acc1588054963b180458dc2bf057a015250dc38f0ce11e76035879c838f193450d41c5838e071258cc25302d2251258bc10100aa04c415e8a1f83620a72290ca1f0a421fc250fc5130a5a1fca03bc077143d295603b8a5494cf01dc5334a6d80ee29b250dc077143527ce03b89f2858f01dc163400380ee000a48ac0771229239e03b88e691c301dc47048dd80ee2372191c0770645236e03b88da937701dc4dd48bb80ee22ea164c077059115f603b857c801701dc005400980ee0022006c07700191e6603b87988ec701dc3b1476180ee1d82212c077084926f603b89bc8eb701dc3ad466980ee19a23abc0770ead1d4603b87508e9b01dc3a6403d80ee00f201fc077007d0f8e03b83e280ab01dc02a467980ee19e23a3c0770e8d1cfe03b873e840b0a8c14e813104092c56440807b1155128603b84a1093a0152589c5c707fa0ffc119815f00612c460508117023219fc2e3841a961f098c22585dc961b01dc47385fd1617076411a4a0780ee00345034b098c3a2b1c1274adf8b860f041e1841e886b229416b883c818310d406049638b16146c4b14379898e250c30d81f5060a2b7c095843d06f213da218c653086129ae03b8a6a960f075c08f82ce960b076c0ec8236944f01dc0068a268227044c56e4b03885610e41fc8405014910ae04080bc86e3)))) (q (q (ReplayFast.packedGroup 6 0x16b24d6c2c1156d021e0438030933f288c416472b90521cac16a883e923704dc48d492785ae205a48dc12f09192386261848d024e13d23b5c20f04d208ba39ac20f16f106ce2e784c30366122a2e7c3a1097e1222272c8d713550df640e880710660b4c48d4353971e1fc2138c27107f62752138cb65176609c4516806b137e0e745bb427196ca2ecc39a82710c0217ec4fa84e1148224dc1ce88e686a32eec10642718e6a1dac5b28bb311c2006c1a98351124e01441be837f0912123c49b8541135a2b7425a84bf097a17ec163827109ca03742e788a910e62194408883f133e1f724bec0810061173e2e7897c8e6b2d945d98bb911c214fc1be8bbf06a6249c0288735091d2f2e2e68810971315540f7855a9183208446088088ed72ec42608bb50912122c1be837b124e13c409389f482bb05740ab41b380d2169c0d942718ed605e4123824f04e22e225e4c163045d2f1e2e88808975f2ebc5ae8bbd083523864708b65176619345504bc5869a239a5e1c81705ae1ffa0d9c0f101f206cc02a4bc18876172405c84fd006124de2448bbd091d06ce0d9806291c323841fd88e311fa2d923c5c5c7049e091c135878a91c32d945d98bb9126e0df45df8353124e23825dfcb5d0f722ef609985be977717345db493796ca2ecc5dc8a39069e23862478051011a24da3e7c7d3088e1f3a3b5c00911c2233412740c381c21dac06180de977312245d78926976f208416a8836976b28e41a783bf0911209641282d510752ece24f88e2976312544714baf891227d403589be975b0b4c41b48999132162c2c3888e913322442c88898975709e41184ba7866e101c4ca4b9187f62cf45c8843a974b07b40f381dc973b06d42ad4b91899e2b6a183c211060d2df6321896096e308bc11b8b1d842a02921bbc37716392dae316862b10792d8624d805496bf084c10a88c485870b0c5b84b49823a047c11a4af784d22e82546c1f50c3525ce1078972951709ac5d04a818ba2208235ec1350262018c10d80908037006c24a86bc91e30034461c009159622f60058b5e8ee709f42a14735811a03fa35ec01b073312645b7430f91ce17f2183ca6b0469006e187873507f6006c30082bd057e0a4c35e8054803722f439a8b91061e230c1cc8ba7060e006c28787730692232a3b9cb91174e12d41fd82d114722a042c183e51692003436a87730d86184c38b898109ce2e940e848bd8e6a2e4418788c307322e9c183801b0c2e186426988bd0bf62d821ccc30f060e006c0fa81ed073223c454085c501fa0e7453582a291871cd45c8830f060e006c54d88d51246019435b8067052618042e88aca8e6b0c3c183801b124e2df454588c311e22a0430c83e5001a0d4403387350a6e169a540c5550ab2170c14d848e91e307d445e80649187122424685c30536156a3b9c009150119f609880630812122a187c30700361dcc5c888f1061e18042fd89f50642185c185430f91e2006c183877317220fec4fa830f002200243d083e50b7e2dfc33e430f91e2006c18387731722230c187830b07f62a341a48067000e2e72546ca39091e03fc028804f0f6e2be2461c8f100360c1c3b98b9107f6230c5b5467d8cfa2bdc1a749f587f612242458a390b7e2dfa478c01b060e1dcc1fd81f5175622f433e806506fa23c23b9c92716fa2eac3b98b8d091227d41f28a8d15ef014c57b4773924e1dcc006848f06a6170c0298af8975707d40d78af69753260c47f4ba780120f74545c409151525ee10a897a970b2e9c43446258c4a22ac453862b11450b0e1618b850c66210a5d3c857088621da39bc89f10ae229443b8737112d2e8e1078a9904951cae454889b10a621cc44988ff06b6260c4ad401980321caa216c86110b22014422885f0fa210b44314b9f906620bc41c8ac310792e560368304860f006c18383fb17222e7c5ae80fd052618045d18489172a0b9c5d44b95860e0fec5cf801b16ba03f45d184890526180414c8b9117562e541868065066e17225cac2fd172a2e9a5d5c2f7175312fc5d3c00d16c12e9622b88c4974726fc1998066973f0c1c5c883fb173e2d742fd85bf0f720df451c84e109112e7e1838b9107f62d942338b9e9743083c1194b9f883616fc5ae436788a60d9a5cecacb0b96281a5cdca3909110d9e21c89a315b602e41b380349733194c49d4b97937e12225c4c087017d240e481889c96d700340048b608c6318c457e85d110962024442888310d610b43ea4ac19042173441443cf84f608c2183cb6f0bf61924560892716de0c1c00d8b6b16fa12fc1e74b7580120052465cb5f0dfd0f3e0068009079e281a1f3c17111950c1e560892700360c1c1f34ac1924e2df400d8b8916de2dd41858ac113a91d16107874496eb249c5be8b950ee62dd42464b9589a612245c6c4070812019a3b9c00d00121dcc1a94b89924e006c183848f16de01a40468b8183c618024eac9d50b9f17542e7888896eb185c2fd46258c4a22a431388a08b7f020c5c04307880e102403242cf80a2014c167401b80360c1c5c8800b171a2e2400d83071722002c5ae829307f603d410e81e703da07d42df8b7496e322ac451862f108116fe0098b950b7e2dc42a1834d00aa05840ee45bf8a6e16fc1dd834e972b17843c14b7597120c1c5ba8b5c9713006c1838b911712002a318c855113a) (ReplayFast.packedGroup 6 0x27d41fd848b0b7e107a21fc5c301fa26c45494435809e2ada1bbc27b01c2064c11b42c9880e1d7a04ec09d16e5077e46b86f30b1a141c0ef85ac813b10fc04e82c9110e18ac44442c9813a188c5b2843f0b9a2284317883f093224f207ac2b50591027607a89d507f610fc29f8b65093e222439587d5004e220c443854108ca29045f3809d0ca22ebc04d801b07820d2441b87290afe0ddc13181b110d6264c22582d10a31009e24f83fb0bfe17ec15d88e707820ee449b802681eb17344ea83fb087e14fc5b2849f0e561f74449854108ca29045f380a300360f0423988e70afe226c5d7843502c626b41bb883f0f9623fc43988110e2e1a7454e409d88e60b1c027809d01ea20dc5b187d5176e098c227885c84ef1d1c252873f0bfd080e0d088ec83d7075c0e9819683bb09dc16284a30ea2058c101853b12e608bc109818103e207ac19385f503b915de13b82c5093e1d44252816316e110d6328896a81eb12640288b77059a013c10880f50cee15dc21a81ed037612fc261843288e712643a3801b12de180204ec47304f602740a189ea92df12644f488e70bee0fc45fe495d95ea27a21bbc45b097a0ddc5f34929960a1282491c8a310822e3c415475b93ae2d7a227c44f0a311d5e2e88874887f10fc5b9472b88da29fa2dcc21d054516de0f6829e8b2312244b7848c887f10fc311854593aa2d9424f875b154217ec33489bd02222d74013453b84ee058c0cb443f8a1e151429d85b912ba224c429889b0b2210fc25a89db0e2e260427384bd10e510fe5b289d50eae127c1fd85b912ba151429d850f1246122446d8a3905c216dc013810f12521cac56e843e92bb16e42a2853b0a1e27cc25a85cd110622144ed8717130212f44ae49f38b722d9457685cd141627cc41088ad07f61d5c4918837176e236c07189a10b6e1c543008689054e0a324f9c9f30b6e2ac22dccb650ada006c57685fb0b722ff45bb4aed893e2752555c219155526b61088053056e058c4d6876b11652b9e15b8163042208ba279c21f09e62b9c004457784222bb402a45458a8a16dc5b285790aee1d44600c8e70bfd15162a2801b17ce2752494c49f1561164e07e821f09e624a415284d1037200222bec4fd043a15f21afc59306be14125bfc2f905ee281a5b1c4a107f62adc0518b7e944f00245134677980219dc5b14c01853e0a7407a8c008ebf13ec3af416f82de16542834c01836a01525ffc02d005614225fec39d07892f9e1fd846517cd2ace0e58ab297f71934301410d824e04340a24bf988a610625fbc0b906c600d25f4c09b004d2cfe1fd84188dd71bac38c48b587f622d255bc3fb01462fa22a7c3fb092a2ada21acb3f091a171c2a782a2836f183430484350b1606da5fac8990c1522ce45988a897e712844914bf189a62ba25f7c85506b621d25f6c2bd0ea12fae17c82f700152a4e10f8a9297d3128420f44f381fa23545318b60870313d41c084f2940f00245034a59842e29625b0c49716c12f9e24a841897cb298c2504be392820a8c0f681be97bf101c00680fb09212eb64f6899e974f1fac0b88804973f058c11949d9860e08440e589d89723159c41b4031806a00c421e41cd839a156a471c8970ffa227c4218815105a0f9c46c892c852b2bf4451401b8036126414a48bb8c9622ea14ac01b092a2dba00dc01b0022101c1998337052a238a590c46716410a56300848f145a172414a81e282fb05f452e4b8588ae2e425b5cb9f10752d1e2e8884a91c7006c4718b4716d52e062e8883696d70ccc5b7846717a52d1e5d3801a96432c8427848e380360ccc203801111c62d942478a2d170124ae402892b0fa1287e5d6882093c3277c45488a10c5e20fa4efcb6b168d26661ad844313312766535829c935f18344d78971086922ce40882d7107d096e459825704b61f9a4d7c83b0e3e203239bcb850e6d23e631f88f88b2f18fc2cb861c890f171424389ae92ab08744ec41b3843a06ca48dc8990c11211e40682d7107518564b8858713c110d621a880e836f20e416b880a836706ec152401b8366006c1088615036e0efc20b84a114d6277c1834631901220dc16b8954836f18545ef84671482026c051801b07f62adc0d98ab1143e28e41a78bb5145a211c1dd84b5097e246c34a88cb15620844537800b036e0a741578a5f0ca618c250fc211069a29ac02a8a1f11952f8641b856710752f7e0d988e395622d9230ac8e30c2a06ca281c1590a052f762e6889a97b303ec261848c86e30d6c1b84bb38ba620c2138c5551712169a0d9c1b3176609c432485fa96972d2c446491b923602fa5e9c3fb126e106a5d8c8951116228c3fd8841102629862c58aa29187298445541b384e22dbc2338a4117620fec0d985370b9d06ce1388b6f08ce29045d883fb0366173e51c8936836709c45b784671482026c1fd8bb1069a2f4c5ec81b30b9e1e5403288c297b720b444b88a50ffa210c34c881497b30fec49b8b5d137e2f5e03585be94c320b444b88a50ffa210c530881497ab11d45384bd380362a141384bd18ba2220a5e7c20f04da2e842e4814f0ecd2f364108bbb8baa206a5dcc235045e09fc0524a858c822a125c7c58b1341139649684e50d3d24b60b8892c941b28344d04847880212f424447cf8f9e2944225884696f3206416a882e956f11a453f4a238ac6)) (q (ReplayFast.packedGroup 6 0x3e607c888283a720dc3148630839327ec42382d71721036e10481c903a60a72019c39901b600ca3c6c5d110550e661cc878c8f7711d43a185430bcd1e365b7864913891d4e438862f10651cce428862f105d19c615a8b6e8b2717443ea44c391321cca067c875112a21543ef87fb019e204a15fc06900d6130a15ac649093225ac45e82b5057e2c6c1de88df09ea13bc5ec847502891606028804f0b0113ce3a9878d0f7619c21b1c74b0f0a1ed4338403188c2100421b843906ca0d8c2408401006225f42c982e709e5274e140865513a5238641588e11081030620082110b92120401a80fd087e13440608009012208a42dbc5b7054528462008211142209b455e8bcf1566029458b4481843a120253ec64714f90ce6200843708720ce41b28b5e8fff100421b843905c22d4a3f2c8170fca208455187fe924f08f416e8926926724cc47b4b638a8617b2499c9330d29254e16b895296bf296c570c49115c2122a572c55f0bee2b925aecba912b52d662b089d08673100421b843906722d4e52d84909427100421b82e10911284610b8a13016e09d450884cf17d6008a13bc27711792cfe2318401142602dc55384cf152e10ea4a9c9530c1527be4f78ab296430e845c6848e935b26b442c4b1d8c7e24e258bc22d054528fe4418887111a1fc428e8630887f03f42e1843f147e124254fc27d0a7a067252ccbb1115528fe1ce8a6a92bb16144ae49a786b626aa4aec51d07ce1b7e36f897485f723340068adb003e296417d41bf94c606fa1aec35d0a09252e17f861e917b17ec5f685fc8deb0bf417f87088aef14f429144c387462f7a1ebc4fb153d0dae004800d11790bce5e38812806700cc5e6408d84a62512019c577128e130425a82f316de0dac24c86490bf617fc4f489c911ce0ef45a5889900660f5c4d640338c9212642ff88e711be27a44a384c304da2324019808c87af0a2430987170d96252c2ea884b08e21afc52f42f3928e130425a883110b221a442e82d516de0dac24c86490bf6218c4ae855f0c5e162c51f89a707ae1c5c1ad87eb0d3a21144f282f281b72dbc06d86f4961b0c0456b49e384fa278a582c7d5101225dc4bf8750959f2b6c46688f68c7318e443a4a798a22274436f8988938f0a0429e85ee85e729e44e341e385e62b3a046c48f011a078a57dc2f30c7e166c30e46d58012003400586d495eb16144304a798a7a29e2082c00f02090c8e3248322806710040194add893e2b72576c51509cd0f9e28e83e6956b09ec55a489f8b52227a332c64d0cca1d8c599437988b60de24d7c605135d13ce07e84f2820b2c5c082432388ce0c8a0efc51103bd2bae1088be295bb2efc3a2436787f20d9a55bc0531619183e108860e92e707d44b9416f8a2e05ba4ecc05313b119f609c867c956b0fe45ac4433801610ca3adc5c70eb5252e221894a95270fe4575445988461162548c4c716a528ce1fd8afa85130a245d64745893e2cfa133c2670e891f3e2eb87ce8c9f0ccc327407783b601da505caab02ee0c040ce48e384fe28ca3fec89711c614743fe49c790b220c43e88751100926b62ea886a92f7118421c8bf7086d251e0ee8b6e91c3204c49687fa918711d446148cf907220cc40087cd105e2dec3f348c3850a17ba047cb89011e156a45dc26d0bd11d4612a89468b230b0c461431d82520512019c20f0812101c4e3803306390296041810f0149148e14285ec81f3148c3f8409d81f2077404e457790be175444141dd8c9212644b585fb11ce0ee41de88e10b21036e13e88bb0c9624f42bb81dd0ea21afc06d8b048a77175429d46f586d622ec3258279119e0b1449e8751156a16fe0ec8b05163a08ba21ac6491359105e2b086f486d7191c332875116650b26451858b115503fe443858b111903e604e897b16de16fc4fa809d04fa14f41fd85bf01f228e45da801b09120d2c2c08417160903e604e853d01f209f41fd843501fe2a445f4821501362e7c25040ff859203fc1b5497b96de02742df897b13e92306460888c913f22642c2889e92f716fc2a183fb1416006c1a683490b02076c0ec897b15231e544654a0b93d602724fac57b13e7006c4f5c3fb092a119c20c49d780162dd24d8c97d0ecd0d1e1a38856935b11c449d497386062b1c56d88f68b1b00242c647558c861d524b7c6e704b202c454845bf813a16fc5b740c3814209fc23780c281f3115c07c48c988ea2322019c14b006503e620080f9087124761368795041e2f3c2e4802309f625f247fc011017916fe1fd8495123a119c59085bf083503e621b82e101f1236e505888c91a7220c2e888948c7320ac42a87fb108218e4409448d87f6127c46d447387f6044e24a848881f312240898490813b11cc04e8b6501f21232406c80d0f9721bc46987d8891b18ec24c8a8716b61f2c204896b0c3e078c2468acc8f97126431d88da891b0f7c246444f80d62e5207fc06b00220e7c07f849081f32d944ea83fb093e113c2458a9b01f21e54031475f82c61daa3a4c2d316d51ca61d087488b2301441e185908cef14243728675129517d62fa88928c730d6c27245bf824e16fa2fac92d10211636005800d0d6d15162c6884a890b12145f2447388e615122c6c883129621aa29dc85f10b2139c42244a580d601b42cc83050c41128e180861c88e7027431c8b64889f) (q (ReplayFast.packedGroup 6 0x194c233827d0bdd148e387846f0ffe14e429147ff8012002c006870f08de1ffc567802f018523c6006800b0012298245fc4d50d850e2622b87fe81af11c41c44095917e0254368827f01ad230e2548aa081af23c404ac09511860024005800d088222fc38787ff03a200d4017844907121b5204ac00900160034220870f0ffe074404a86d501ae1124478c6d10e1e1104006800b001200bc56d80a101bd035e04a86d5117e1c3c220800d001600243ff81d1089229e204ac8bf0882025406b85e10ce223c206bc00d00160024465870f0882002c0068009006a00bc06b87870703239c54a40d788821c3c45f80030b520254006800b0012179c56d803511f6136c254838116d2108406b8322812b00340058009012a1c24530c07511e10256006800b001222fc56d88cd012a1c1e47b8706812b00340058009117e1adc36184410bda14f4513809514c21b6204ac70f012a22fa387c00b00120034103c2070e1d0e2629b8388840f0034004800b040d29e613f86d081bb027c0a180dc94b32a5425481db06251e1e1f88786918b12a420d47ff87f223121f0c35513550d961f083650ffd277625389dc94a719a40518a3c949313bc27b81190289271e592841a8667195c23889c6839b01dc08f84fb077e0ccc0e680548d9b12dc36642ab88ce2902154c2ab0551287e09a8a5c942f0a8c14e81310d59267e168829d0513267c1448bc29427205c314882a93f727ec409496792ce22aa508c8791102159c43d4a0790f2175442d4801900218a44094a0390ea18a441945f3855a17ca35ec65308ba179a206c40d082a1af2493c5391221243e26384ee830f269c0c3806b08551abe357890b0d621a744878a17124d25261fc843b086e04dc4a4496f92de10aa4fec137085527364e68bc30c150cee10e833a93bf19244ef49a788ae0fe44d349df88ae275e13e85ea934f294c475496f80d604dc0c38b3c929310ac05e841b002212c41a7409988de0ffc04c49478aea1d8a49ec4670ce116ee26285ba925719242fe85fb057a1d8a494c077166d23b61a6842091cb10fc46043418b8a171c1a048b58ba221e244fc2c116ae015227cc5fb077a13e234bc27913f91896051827f08de2c44070461184a605c4472898887df0b1432585fc872b19242fe85fb01eb12b447340e58226039431283951152228431780f5107d0e5608980e50c4a03d44ef41a9913e225a07ac0f513a903965b280e5093205d6328893c81eb194424c80f481cb12d40898479116222d43ac87930f7e226c4548811114222cc41f8889112616142b089af16ba184430a83ef0e2a1c640ba81ff07920cb434486e90de623b42d583ad072a1b1434b82ed009206a407282ab139d22d65b289d5022612f424c88b1096a0fec494892b116a2dcc27089af0b9a29fc38b883710d61f5437e8b0e92570fec5a78026868f21a41a3888c92532b742708026922b09543ee48df8b9a221a461c00d13ad1f8e54689428e8b2d245dc452d81f62b82295ca1f101114a629388a10a5a221a293c52914921fe2292c5251142221c29588508a4b149429388528a4b14943a2425784ae1f8a3b7c8d907cd0aa6154865e8227044c15a811313a9130642c8863108a1dbc42f41138982044a296c52d0fed22fe2c688198b9a281a0aac1550b910e1e2a0803d070d123640c882115da2072089c48d0225147e441884b10d6147c273468f8d1e22fa14bc2970e9a1802089c11316c922d648a85fe8e8b14c442545278a4e2222246c63b09191d0e44d88890ace229a089c6410225026604c841c89a711bc1fd8a7f014209fc494846f04fe22d400d85ec84ef0d6c4ce424d97022102089c11304fa0252089c1130e8609dc269824d150a1d14260861a8e8b160c2ce82e08e87119c260809d0bcd0bc651c82f10ab1134e08984c10e490bc651c8a830ab9044e1fd82f109a6186c1ef81128e4711bc3a146f584fa2b9a375c8390f9a20cc41787e709aa2002104c5d1041118e631c889485eb2a0c00d42f187f612544f584c1172d000e001874484df14f42f3424d849a0a0404a424d849a190c1378543121109be2358b7c849b0bd4501864317e22ce457d89d30016289c56d800d00121b543688035170a1c8c361824d09aa1c1a126c2f104de093226ac35b135605c44b742f58c86135417a46718c92179a2b4c06900c6087c0df449b90820b5c40941bf837e0a9224bc92b10b110fe50e888c87df161c17d433b83620a8a19cc5870ac20bee2a486eb0c150b8617f82fd170e1bd417d800d0b1a00243618acb144e00542b4863314f10ad601884c10ce2251a141c27f11e5034e3298539118500c601984bd08ba251c0698657050629143ff80310671034e01984bd128e100422e8ae3056a034c16182110b920cec17089491422296446f82110b921e5421f88ca85c312f44a3821108022b8c22e8a1305c2125c24d8b61092229ac07e8bb902c200d2069c4bd0802117421c8ae30ca610c42f589a70ffe034c27b83ef152e26524d3c4bd08022b8c21882e10922194c22e8aa7167e2a5c08683ef09ed25ae2c987de91bf174451f48bd8a3a25d2261c2c3112a22ac45188410ff6204c44e84c313060f9a423c2c31156222c45188410ff6105c44e452f900218bc407439987e2297a07cc52f01f2212a104c86b1096220c40489a70fe1) (ReplayFast.packedGroup 6 0x218c418820110be14741b986ab10c221a431784030de21c5c03a8a231342157c1ed886688070644431818f0fd6217c28e837310c226045c58401927611c422e84c087b724ac40d408d8fd620145d3808c832319945b7418f96de063c29c864712d9063e0c88b6f06e62e2c13e896d13c617ac0c783da83232dbc5c588bb12760644017886883232dbc53e8b8b13c624ec45d885f10ba218c28884010c5e20c43dd845d03211006422837310be1aac15a885b06d60f6e22e885886e70dcc5b743898c82179a1b9c3730c92239c35a437396de15cc1ca433d80260cf457c4371899a007a1b5c4e713061bda10fc21f00c50d9632488c8868f01ac1c442e584220a8a0d7c8d9131103062e1855707be156a052c34705ca084403681b90b6e0a7417b81f514b6029411a823106ca12042e480c102ca1f8c27d845700a606bc15a83a486cb170c2018401060b155c2ae83b90749030603682110902172421d81650fc613ec0608053074a06ba052c2110b6e06e414e82f714b60bf40348083021e029418284bd11d50d1e1088365045e08c4559829d054604c41a3801e86cb0b94108826d06ca2acc0dd8235064e172427d806312fa020c14f8371003e04e41b587ac86e301ac18684d715a6178c21c4365853a0a8c465813114b6007c26b859d15a6178c21c843d0b860f6c2ae43478106043c052810107f2115c267891d16050b961088373055e09e45598231053a1ecc15182e505ce007c041810f014a296c08083f908ae0d9421d4327880a100c031431f8b8629ac114841b077e1072110c2f713f1027e04f811f0835020629c85df04fa02040c780f593d203d435a418f88ce11d42ef8441004a063c3b184af059616fc3314025910e212c44187d5110a20241ad8ac3016200920c7c42308ce0ad423a85df031e0c4c31e85ff1392239c27183bd131e12d42ea842c831f1754211886906e210b2040c467056a11d42ef827d088208e4107802f063e2a640c780810442212a18fc42308ce177c017820f056a14e4287827d08821a5412582d1031e2db447384ad13d22d2c44c83710c261c5c36589810a761512040c4230322083c15a85390a1e053413e8ba314ba23dc0b182d1014e04d43b1830b017e27a4036808109b608c418f898f07d20c9c1a38371896e281a1a3c897068e0dc2193c4230e6e10a444c8906844314e42ef8423029a1104428884d1092200c42b8475096e162c0c8873316f22aa42918167014e23da0c8c20f04fa0b14133822f0322063c193822111ed00be29c827d0eaa132c2668b0d005d1d561ca84750eaa2a1c30f89730b3a0f644e484e3131e01dc3d2c4ad0f4923365a3885491970a8c14e8131061922fe2c586f68bfb27242fe48b995362354031417d841e09b40118069026a05f22dcc1bb0b710c7e18f811690330d3c45c80628f9f1f3c43987dd0892214a255c0a30956106a3ffc76309de27a42fd83bd0afd1f8e0ec8164803b00743a547b385d20a72204c2e9003d08860408220880f102420380628f5b04e44e147a5939216fc2bf45878c962422033c587114101962e6887880c7018c0338065003d03c6078848e8e8b12dc44044458c861f54222886a8e4309b413c86428e1f261403d404b921e248426384ab0176012a322c0a300a9188632284c70c411c26050846911891c1e2e68836819b01ec48280cc8dff09a457387991561136626c84d7003d1b8e4c289cc8db3007c2658ad083c7078c48446d5896e2662368c4b714d91b0e40788090a22202a338c45d0ce11ade181801e8d6b17fc25788dc8d572bd4431464390d620dc58288208b47113c30e83e50c3d10463cc8411164d163613c891688670f0420c438980da0c321b5c43908c22a5a0a6c64902990c6e0518746840b106420d83c10b45053615d85ff040a053424f82b4840b0aec2fe85ff07860844007820511ba01543078083156d0816027811d0e4d053615d85fd0bfe0f0c1088205039e1e6402a8745023a05343934305842204042db830d1281081e10882bb040d082e2ea8878840f2c7c4c941e396fa11c42a141d18c86078c56987a5005d035e26387e2812b157c30040758b0a22f201ac63b062603d42fe401f8b1a002440c400d83aa082a005c7470c0100260058009001a00d400a801f005e1b6431386ff0c5e01d2017c113003e188c0058009001a00d400a8adb126600bc38486330dfe0e5421989e70b4a187418286e3042208142ff402f801600240068b2f040d007e006800b00121adc1b586ff0c922b6c499801f012a1b644788709006a005401788cd0d86162c55186b5153e0e2436a4095812a002c006800908ce081a04ac641001a002c004809513ae1ad204ac00b0012003456d88cd0e0e035c0e88641012a02c435f86d0812b1b0c0b888f10e12094c0058009001a00d400a851d01ae07441008641012a1aac33a8429096a08fc34f869d0de61ac430f861b05a2160c18d85b102761eb2355c17104a61a8411f4523819a12dc50743898d861b6406b81d1001600240068035002a02541c486cd0d56009c46543898d86035c0e8800b0012003401a8015012a0ad436687b280eb01d438440d78b1a0034004800b07121c8201ac5230daa002c0068009006a00bc06b45238012002c006870f07120744567801f0a461b443ff88bf144d1ffe29c870f0bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x11d623a86be88b7116c11b436586ca2f34410848d0f1a12ce3208322891b0a0c1b243f7896624a44f44365904212341b2409b8a66026a1b2c82d150220ac41188270b162f3459683650c920c8a1b2c82306ca0fdc3f2459d88de17b2246c1910f190fde40b882301a6209c2ce882d07ee162c540882b06ca19244e68a7513ca1c5c4c0848c8b3b0a1447945878a360daa2bccac1104218ec1418323177514c62d685af0a620faa2b4c63b08b62b542b2c1e30c3d0fde1888a1315e618bc0c8882687ab0fdc1ea84c51345158e1aa84b51345151631b861c8a7704042e4450d84721aba216c7e90a19105e31784168137026c5e043ff842a26c207bc0f70ad10c9e109842c84430c9c4bd421b842e0882080c3fd0435026e10c810080c7026c03140f381e6018a07bc0f700c502e605c806281fb03f40314085810a018a10dc3ff00c5020e04180628203086c031408b8116018a03ec07d00c500460088100820f0044083400f801e040205ec00f017902fe00780be8a1b1fcc3eb884d112219b441c418584be061226dc8a31156225444088550fbe21d426cc4490d990b2644a8881059221541b58874802b00543ed449b893622aa23bc80b0fe620e43b28822801313644a58008819f033c420445b95aa0c0c36c44058c8208dc17f82fd0db108de320861f0c3a167c0f1421f8ef21e44031421d912a23844c28404840f0b2444a41cb8eee2aac0314193843a087a08ec45b0b75027e08e8799093e026c0e582068133171412581530045005601284db08de11dc05084630132027c20e85c707fa10b400a409f88ee136c2318099014209fc237809f0b8e17ac53f8911077e064c11b85f90529064e0b1819309d3189402a409f814209fc2378ab90cfe10b40b18063066a0d2c04f8054813311bc007801107fe026453f83bf1031118e02080c307f2118c4c544e781422a2a26dca050c920a5223bcafd1146192423b86be857b12cc15e873f0f3217ea259c5ff09662372260c46f0bd5118e13f846314fe13a44c844b9895a14e42f782b4895f240c2e888da895b0ad40f8857b13e612b224bc9db092e256a256c27d056a119c2f64497896a0d5459e41f183e20ad221ec05113922dda216c27d116d07c60a68649137505fe0f8817e882f162c4a9440592462252201c4d715d110062ce859f003d0f8e1fc802486af115c01243458722286a191c19108ce0c8c2f5432f86b619da187c40b004909be21b843b129204dc215841c83bb115c4d941d1906a0b5440f41918c8e064459940918122018a0e2c61d0272186a0c8c1910af21d8a0c8c6470bf6064425880248323191c187418f949a21e20c5c467004905b63178416811b084415d804d0546020c087820681031fd42b387f0807312a45fd402593aa2dbc012802f8c92056a012cb6f0c92064404685d5005e20dc01c888d0c5e00944258b6f0b5210d4238826f147d00e604685d5110a00bc41b802510962dbc0c8863713c61fc40a68821086a2024441876f125900c616685fc805f02342ea8b6f004a212c325847112c1009604685d516de06442d4836f007226b40188623004a20dc2c3808112c10096018862316de0e54012894713d1009604685d5032200c4317888d05062dbc3118039135a110c1b785a9004a22ec49d802f080500c604685d5006222345b781910b5205b441b82c7031d05b604685d5006222345b7816d096a26e42c183950abe0a0c3ea8637007226b40c8888306b6146c28286e5130219d43788997117a20243f888bb005e24ea0b6c28316de18dc0468039135a110c1b7814d032216a42ea87210bd617a4040c0810a8505a61a986148063023401c89ad088617540c8803110f21b3444140318c0a00c201cca77011a17540e8888d08462dbc0a681910b5220dc5db862f11ea1924338893b0bd6262c287880904a209f43ea87f106a605a425a81dd10f212ec25c803911ca056e4f486b500ee0e5201cc0390c5e1ed43c287170e3a1a4c34e866b0cda062c58c81c502b605b43474169811a17545b7864913161f5421188f50bd609f43f8803904a224ec40486710a1e06440e8888d106e18bc0a68bb710421ed43c2874b1462261c38b87150e3a05b40b486930d3a19ac336893f015a1d940e2815b014e02a4153868d0a1a1ad402e865910f222141c8834506ae0cba0e8c08d0baa2dbc0e883e3101107460c88b6f03a2100431b814d0b5208e42d18b3b098e2b344dc4401811a17545b78637084606442d488f5072a131c3ff81db0d6907460c885a903a2063a1f7c0b104b225dc4bf82dc87b713141b4437386b61b421b8c62f1341064604685d50322221a10ac213042a018a046c8ad011908ee2b281a30a95078e2658370831f2dbc1418279058a18f43d283ee811b2194046865704f2063c23885ea831f063c43482b510b629dc42c84b70322218c42f837310c221145448bd50fa1063e0c781910cae078a046c8650322218c0c787eb10be0dcc430883107b620145d383e704a61b9c351808d047621a4168864112860a0c24b43db90ca20c41ed819110c6063c32084010c66219c201c8bb086a150a1f1c6411286117426383030bd62a1c12183e308791006320885f031e1fac0c888630a3a0dcc430840300ea1bc44c0840088070644431837310c2157c2b1839510cd0f6e0c787eb0322) (ReplayFast.packedGroup 6 0x5fe44685a90352174401788aa82af08443c882f9043e06ec2be817f02ad0bf6098800e85f3084427e831f00c608d2171c211043e06ec33c85b885c3155c2ad83df07490a0e4fb85a6844717443f8421d861216c20f5c0ff1105000e00182b483a70a7417c82f7003d071632982e283532c8c187886908ce192449d8a71029a22942f5827d0ff902ae05780ab0cb9061e44c80cb035222920c2c46713e617b20c0c4a101fa06d415b82a282b7085c1eb83fb136a120c45c80fd0436123c3d0801f0cfa121a07ac5c70831029637088be801b11740068a150ee617aa03cc3f908ba2b8c21d84c9085623fc1a7841c801b11741fc84ab01ae00fc0068ae30876131426484df169e007c369842b04da06242a1817915ae079c0cb816302be01541a580b8801b1924311845d14e2035c0658355001a06242f6891104a201e425380f502b629ac052415b819611740c486491222188c53881d30ba2130a07ac2f306ca0a242c8821d049a233414a82ad0a1a258c23b40799476061c369400d88ba0fe406b803f0bc203d45a7841d08322bfc00680810a86083c5e481eb02f205dc1b3400d93d6129c578845d07f212ac47580a715fe192406585e10c4629c401f8b0300d601a42a1896b06d21bd40b1801306ca06040cb815b0b4e003403c855882b70bcc5918899049a095437182dc81eb035c5218331094e0eec1ed845d07f212ac53888eb063a263a06bc45d0d7e238c01283f914fe28a426f84a714862cf2065c641031617ac13e8389127629c40c2815b0196035c2a181910b3616642da81e3003e13dc09584b901e906160e283650c82062c1c4850f094a08dc065858301ae0a0c49d85d106f206120e2c025046e032c0e281e303de07cc30c8641031617ac1c4828304220a7415b822705722bfc1118a5e846f062c53841c5831629c4065823703ea0e540c584a50c820b8c11b80cb0b06071417082ff07da11d452441c58c82062c1c4850f094a0b8c06582370b06035c1b282fd08b6071217ecacd1276113a11bc6410c3d07162e881859082204c44a87fb035e24b20adc641098e0f8c48f8ac915c5032e320895f019619040c585eb04fa0e2449d8a71038a035c2a1819101eb174431c40cb8c82062c2f5827d04a20e2449d828314e207141b280d705c60bf42e880cb046e151442088950ff6228c40982d307cd032e320818b12760a0c06b85d101960de440940cb8506035c2e880cb06f22252065c64105060b8c2e880cb06f2228a065c641038a062c538893b0712143c2f5827d05060bf412885d10c36078c0f6817f089e0b4425a8a550226101407a817113521a7c350869d0cce235c33a86b10a120d540ad884110ea1f7c100818512f21cb4058815910ce10a40658315054e088c1c285330c9e08542ae823509fa018a111c4dd06f6108420c82230b86055c08040f58c82062c2f5827d01ea1fea202c3e706f21fea1f3c9a90d3e235c1f3889d06f312cc01242fd8c820de40e2c61d0c360bf40f14129969a0714251801e81af062c3208a71127617ac41b880904fa1fc406b888b0252221c3198445080a220c442812f12b9111606b888b031629c441b8129110e18cc32085eb04fa1fc449d880906ca0ab434c8882825319040c585eb04fa1fc449d880905061f5453882e31106212c26a886b0252009206bc641031624ec1418a710966053442e80d71676111430f40d7850612cc42e814d0c82062c49d8a71072a07d406b89b9088b12d42224395829a19040c58a711276168c1ca819103c6186c3ff85750b4912e632088f90ac91296238853d0711100e22e8a4486af25d4184c7110ded074e35e8911031228fa0e4c8370c520d945db82ad05f6268438a870d0d1217cc23d828c8253119c4db8b390ca6002449084c7094a2cf41b488ff061204a431085b509ed04be2f885cb0e861dec2e985fd0ca617c42e587430ef6005c2ef846b12ad034e2628a928103132456240178be2005c5b2406f84d619fa00bc0d30c260d5c3bd892706de034c30981c90982009400b83f90926018451d8187134e27f457140178c2a00941b780f9010217c40e489fb025e28440698613002e2f8403787390ef6159c3c287b503a6259c00483650a5624b415684e50d3a158c36b40098c7e23e42018008839312e40e443f380a20fcc1df8a5e8973034c1ab861283932e643bd412f81a6184c3bd855f056a27cc35e40d386de005c03785f106b617544fd80d31422044c4b381c9025e1c5c4c089ab09720202097c01717c217c408989670c520ad41fd860d096a27ac24a8b9a81a717c42ea89fb00de034c04084d5025e13062e884c081a717c42ea89fb00de0d6c3bd80d3025e265c36587170c4a005c5f081c90c5201ea312cb1d12cd18562e888848bab1dec13cc653031624ea00bc5f10b961d0c2e8801680df220c2b3888e802f0094260812f11061dec2f8800708ce27ec00b808114ee09e4309806f09aa177a260c5d70be21d0c13f85f10e8600943bd85f109821674311863f0caa143c29c89670baa18c2309c86f0ace21aa2fec8610ace21722efc84f0ace212a2eac653140904be3ec85670fa9021e043812f001d021e043812f002116fe32688c28b7711a421045b789760b6c30645af88ce24c22cfc135017d12363ca806287ab119c53883f9147612ac52f83bb07a9)) (q (ReplayFast.packedGroup 6 0xe4431589710a461c54374854b034a069c0014261804a0284395841f046a0f3c39d81d900260592059c2b506360a3c0d281a700ba02cc18a41ad956204dc23c85cd0bae00942fd860116ee188c15382c5106e098423e82d908b2295c3ea884b08a2098c2e688210bae00945948665111a14945db81ac85b300940c78b2916e509862e68601058a17ec55885d704c22edc15fc63b16e50a7e236842084c304dc2e680250c020b1441b82a70bf6188c5bb8ab110421d2c1c68313111a28c40aa87170e2a11ec4c086890d160a2c0d08281110a156c2ac81bf0b8613ec2c18063083e0d34369851e8457171c13182610faa0f8c3f841bf89fa156a0d6c28d1442177209bc5cd071a00945b3813700ca044c1fd849f05b212242fd848f054e12d431180e3111a2ac41628155904220dc5db828d0d0e28c209bcb670b9a21e401280270c9a0094013838d093e0fec244813707822d3a09bc38d004a009c2fb83fb093e28b424784890bae12fc270801f17a6081411581ad0422074c07240fb88a621aa033c18700cd03de3ea844b10d503c61fd806901f603c400980f7042206fc09c8491067e172207bc0f107f60afc1d184fb145a12840da8b9d03b629ea078c0fb0226064c07b80f117e6298c0da82e9056e015a078c0f703260fec09c8137090a03c451640f787f6064c035852d027203ec152815501ed019e033889a81e303ec14f8a63073a06cc07880548003000418740ab845a08a40cf402d805a1fc2014c8b51101000e014800301550cbe001802906890aa600182a883f700a400181fa81df00a400180ee85bf00a400182de8637000c0148a08800300a4000431580521962187c029000619ea02ec00300520172176c02900060bb2024c00300910c2600186608607000c32f42b5800619ba140c029000611fa0b9c00302e5090629c85ee8457127c5bb831b0f71089e1a683c480671254019421394de0edc184407180e22d9406180710c4605843b189e90cca278426383130ffe15fc4e4845f01af0ef427184f481870094038862302c2052c1098aff01860fdc11589e1152a2ca415d88e7059a089c11683bd0782108423284690882138c06b84f5096a2e4c2e6864281af092c06b82468457199406141958496167c123419195fe191458040c396ca01c631181610296057c00980cb02fe01c416181c501f20104120822b1406064440081950186033c314883510721f34467882f096e181c5274195940603e40ca8629112a1fec42a804510ce05c4221832e8457188c22e85eb0456009457f86d284830ad42a789eb08ce0fcc1a74195976621020c8c8f714ba23242cf4071819605fc3118191029a07c41b280710ea609042a187330e5e22ec4f6852f119e18bc0ca42418c4611c43b1802f032211d42f58227048101c63b1802f0322262c038845d0ce2089c2a182418c0627241cc857e832b00543fb887d089212dc1f740d7860602fa039c195048d01c62f485eb08c2150a02dc55d07ba0c1202cc2150b8e11b40508366805b17443fd402b85762a52014c78906660164016877d005600a40128a15125e143c1288bff0dce1a8c11f826d0ed90166199878500e201643cd8785005617442c589650f2e235c325814d0e321dd41b8877080b31e1431b805a805b0164016879b00e6090431f80d70f1d090603980590f0a144428b878f12721da2039c793062a0162016c059005a0c543c9402d805a0c3c3c08029096e10bc36788d700e61e3c0c8828080b30c3c3c0802b005200b402c879306f60904217437b896e0de6065817e861f0c3c199c0590f250c562898784861f07c4140c7970ba21e1206bc5110f0901ce015802d089901c63c7819100b717443cb40598b9a1e1202bc06900d6074c465404790fa064443f40458e8a21d2021c7c51199000e00183d70f85000e06b87bf000607c43d8400381ae1efc18780d70f7e06443de805700b2011402d8043008e1d3c00185110f69000e00187af0502015c02c804500b6010c023874f00e201cc1ed400381ae1efc00187a300b6016402b80470086011401289df072a1f0a140c0d70f7e000c3d183150f8606443de83790f4e0a0419987af08ba245a199c05700b2011402d8043008e1d3c06b87bf062a1f0c0c887bd06f21e9c1bd87c7058e13cc00187a306661ea428d858b03e21ec431184b70daa2a243d587230f3d0dee06b80cb0f7d0c5606b87bf00061e8c1bd87a7062a274c3de43d587aa0f8e55c815f02010f560508ab902c62d0a1b1c9f10f0d035e2e687b480071ed400185cd0f7d000e0128b2d07ae1f0c324846700061ec402b8059008a016c02180470e9e06443de80cb0f8e162c25483630a3a01c403987a706f208743d780d707a90d8e1eb87c303221ef402d805900ae011c0218045019611c43e38363029a163401784350f4e13cc144816c87b7162c10e43d7808a011c02b805900b6010c1cac5d106c50e261a4841886f718a418743798c5e0c3a1b4c6490d690d9e1a4841c863f015457f8950863b15640d0898d05150c56313830f81961f1a0e6c79100c5047e20d841d039a0d3a078c407023e046c07883a301210c2600984fd05c10b6624f860082df05bc2ca82d9129d0bfe595818f096e0be62e88880843f1f6c41e880f0ea221c20d4c1930b91034606889a682ff05fc45281911645) (q (ReplayFast.packedGroup 6 0xfac36386c90d720174181836101ce04f416d80af0ce504262d48b650212050c4f0410996ca00040848143107d0426000802516ca188c1fb889b0b5200c459b80c311260c442548c0107820ef4072870908321f74232845310a621cc271865b1511039601285c702020fe41f18a5f081e119427180fb0cb62e4a061cb650002224c01287f9022a170c2e3810107f205240aa883f02122d5445081730c46030c1fb8b370bfe300444d83bd0b0a039409484e716b627dc08b81e309e905ce000802516ca04245aa88a102aa20fc08a83f910e6170c3fc888911260e340c6817310a605d457689810de227442af8b28831b00945b28381021105ce000802516ca04245aa88a1022a170c449838d02e605d62c18585113615cc2aa4173804a0d340008155107e1fe45b2810916aa228410085411126012c0b9855f077a16b437889810a0a0d541c1846d070d05ce0128b65165204260008155107e00945b2811502920fe443987f9004e21fc449804b071a22a40b988e7021222844f082010b1605a410e836b0abe0fa4113885282e700044548155107e00945b2811502920fe443987f9004e21fc449804b0bfe1804311855f012605a62c5835682ab050c5b241498822040208acb65022a050e0128141895205d208ac0010ff222245b2802710fe224c0258025107e04540a088a9028617fc30086230abe0424450858b117a0d5c37886ed10e6260448584530e62158c304414380022d94449883f11520aec41482d5054e00943328709114227843ee858b04020dc412f8a72828304545b280011126012c0128b5511421c2454a863b1652239c16683f707820ef444d84190b0a04de220846508a6138c4298873151e13d208acb6509520092085c4d7152504263328b6481cb0804000881111122d94449804b1312184437389810a021a8c37888bd0bea188c4e2882881bb0fe451a402796ca000408988a9004a0fec1c6849f091212d4013862301ba08445588a650e8e19a444d889901ca246c38a86e915ca12fc5bf40dd804a0fec24f838d004e122427080dc820b157c0df8a2e81f7057c57b40f9841e01ba071c27b16ad037e080806308350376012849f17a5035e06582c2815b157c28140a98e1617ca04bc1a701dd00ee050827b08da00ec3958b1301bd0136026807f8b8e0f8a026c7090049012e025804d00fe012c00080938cca228203fc901009b143c49e80248097143c012804b16ca01342338910809b17443f8804d110e1474441404d96ca071407c404b8002229c44a80251116144428a8517052a21543fd846b124d012618086b6806f114c02540018b9617344458025095205d40128037035a01344738a950b9a20dc04988870c6a01fc4048049004a00dc22c87d504c60fe40d6855f0e9604dc44682d70e3e261c38b87150d3a1ba411e80ad0152114c2558747110a10fc1c983910a9607840a480008127009401b8a53035901fe0248025006e06b452985cd106e0134473888701262234316802507f2157c22984ab0e8e015444281d90ed622bc0b440498b9a009401b8459035a01fc0244093812601344734093952a009203fc4b5004a0fe421180fb0da610640408437022a0cc427883750e75012609b847d0b9a20dc01b81ad009219942ff86230b9a202409b847d079612d4012803708b21f5413183f9035a1d2c23c8887009a025c51b84550692106c3ad888300c6024c05181050e8e0154442833b07262a5444688e50976105c38b8173015201fa04bc5cd004a11643ea82630bae212c29289a50df2242c3698a95014622343a382d7143a182a026c02507f20f045fc40498b9a009422c87d5106e098c2eb82a7084a0aec4738887104214ac52b8635051a212c2928b510d5100de0d6813708f217342eb8025006e12d40c78b7314b2199431e8a950c761ffc47382cd08d2035a01bc037057617fc3288037057606b42eb838d004a012454a8b72809319942e68837057617fc3118211004a181402480a107aa09840378469009a170c21081d915660f042bf8a170ab901262e6886b0bae1f5402486090e2e1bf44588b0e809318140f540378b9a175c01b8b730c7a06b4012804907ee2cc46008031110a0f041de8097016702842dd40978b9a221c43587d5004a297c232884b1512220a024c5d7057e00de2e6882110d606b42af874b05b2025c44289e90ada1d1c31185f7110e02cc38b87190d261b2c37980e3006e01241e683c9078e109c2ec85aa806f1734435802506560cb410a8427085e08d411884410bb6176407b80a702b209ec06e82c70fe20d4c01b818c81c717340d6882105b2025c44289e90c4602cc38a868b0e2e1bf42b688870bee1d1c43581370bae00941d780e302420b1c2768143028220dc25587d501ee190c39a8101161e057c29340b3904218344778bb704ce2022024c109026e0e5c36286c10d4e012436382df00f61c5438c86890de602cc14781c3051902ce07682ed0b1e07e429840978cca04dc1c783910726151c30285cd104221ac0d6855f0e9600942058887087e18ac4b887170e2a1a2434586e90476152c14081a5034e11ec17480c502160ad418480b3062a1a0404b807e8217042c0ba815485d321ac3a587d501ee000c29142d98c0a1734435855f0e9604dc01280a101461f5407b87470cd22214443843f0726) (ReplayFast.packedGroup 6 0x225406580c3140a188c13a846f1156134c10780a109ce1d9c0b0814b157e23dc52e8875008a029c1688b150e2e1b2c21780ab17dd030e52380c3019622ac23185371761030e13f859c802f143c00b40878222021a05ec2d50153000417d408d8bee12a408d81db00aa13e41de84ef025a0f0420c83fd011a18f408b408d89de046c02a80d506c5012e2e680f6808f170c20d402f819600a62eb802f008e00a2017c025165a00bc046817f00961fbc43c883503a205b443d836905f100be01482c5011a05fc02587ef10f2175c41a81d10052011c0b6802f10f5023643c814d05f100260048a3a80c30a142ce404b809621e432482f88097082c42d827d08ce17aa01cc58b0b0d008e5298038801301844b789a680030234054888b0046215400482f311a60004025838d004a032c2338a71014a05fc103818901ae00343ab836b0a860b2452584ad07f629040ad89368153023400482f30002234c01180a900960e3401285d10faa212c13c80cb08ce0034538817f01fe2cac06b836b149e21e425a847281771e540e640a588ce2e62044c6f10dda2604485849680e708640ca402380020094004808d0112204c139846b015209b4107893b00e6040429d802307fe02ec19b8b4f044101ce0008009011a0224409802508d6062429b893b041e09b413980a9014a297447b82d1026a02fc1fc891d0f060c94423810b00e50296046800100120224409802508d6062429b82951276188c107888b112a059c0a985c907f60fe44408b2b014a0de2044c025000211ac00480a9011a012c1c685d111a620243e2893b031200b43118537052a022459580bb02020fec43c80bd11ee1a540a5815112b20414190883702d20de205ec025000202a41c6808d0012174440487c5011202ec1fe810108d6062429b82951276188c01e820f04da234c02580bf00d604d41b6824702ce052c0a88245020a104c1c283e9017a06fc1de8a66817b061c38985068177083c13680250b922f3c04c80bb00c605f457740bb817e054c50f4089804a11ac0c485371276083c13687c50ba20fe448e85c9179e22140c3857b145e0264051808906920d341e9801b09fe015443c87831706054c15b8a5d0392185c0bf40898176009423581890a6e28bc2bd85d1030e221449d826d1476032c20189f309be034c0bf88790442007c0e482f7145500260008089011a02f400480a9004a234c01687c5018617443ea884b001a20dc12a8b2b019609dc16b817e81870004012808d001200b43e288d3017a022411c80a90fbe210442a82550196003424d8277165502f611b8000811300240468001004a0904016400980020024046802501121744596883681130094596884080130234000804b0622030c00480d7030e0a544698a2f0dbe2622004c0c3015208e43bf808d0002012c01280db1672234c0b882390efe0c440c180890dce1a8c496823f06ca002459580cf0162164a044c63f11a605c411c8183004a2624284858306aa23a430e813901120824067408987f2115c03c80090876014c16780bd0856022439340db91a605c40bf84af035e2512061c0c3015208e43bf8183011a0004025838d004a234c0b880e30d361a7c34488d7131214242c1835501b615c42b787610146032c0728365062208e4012817f05ae039c2e282150aba0d040d08349051601e415680ce81cf03941b280250f22039c1538077051606842ae85c31601039e3938235029e2acc2ae40e584221d04535872681b70c4411c80250aaa15642e284fb09fa06845598063046a1d9c15380e502fe0b5c14583650372055c183829101b6178c2f285bc81cb0a9c2ac863f063a1874148836481c705c4468894505a2165c0bf40c3815208e43bf808d00020a544698171082e0de2057c211037614ea054c08d0002012c00bc02508de09fc050859d015e0c9c080841b083a0efc00b82c10186227a00bc025014202bc193846f0aee040420d841d077e1edc29d821106ca083c249827f0b3a14e435f862309a6032c57f800d02fe010c07182ff059206dc126811f002e02a2061c11906ed02be012846f0d7e02bc3298294815f009413f859d08de02842d4854300b219fc11981d70157024c57f8420812709fc2ce834d06fe13a2046c001004f009423386490d7e0c8a000c00116ca024c01385a901862d940008893009600942548a950c762ca40a188e7059a0fdc1e083bd113603942c28709026e1062013c1090b52030c5b28001004e21fc449804b004a22a42c584a9028620fc046836f06d614fc43983f9147a114c55a841909561f7401f80af0c0208a411680ab0336079419440af8782239c02a81630ebe0754408819904aa059c20b408d80022d940a1883f004a12a444988a90b1604240618889004e21fc3ac804b071a214c232803b0fba039c2af811511ce03d41a480af10e60fe451e819100c607040b1875f0aea073c0a388111166226c046860b16ba0e4c1c8838f10521c541b080ef0d121aec15489ce815f162c25b86f70e2e1c6438d8981015e1cc207ac025146e108407a841910e6028c2e18101014a01540b381cf02b9045601284a900761f74232883f00a20f041de857314ae297c20c889b10e617dc080800502be1c5c3b5869d153a2042073c4a916ee0d3417740af865a0f24379858b0b5a077c2d581ff075a)))) (q (q (ReplayFast.packedGroup 6 0x2f6a085c04916110426232831e80af1ecc02b41058b860cf207fc21703a503f623289dc81ef03dc01c40f58962295a063c63b0251000e00180c681e7000c29440f180062782077c0030a4903ae00187ce81cf000c3a140df800622ca06dc00316e5035e0018ac081a3000c5ee40cf80060baa065c00314a103060018286815f000c3fc40a580061d6204ec003107d025e001889a8127000c408408980062282042c00310a5020e001887280f3000c3ee40778006224a021c0030a7d00e60018888805b000c2a04029800622c200dc00304ba204448a883e802f000c5b2400d85a216cc5d2855f041a173403b400980061c1c41f4003804a2cb40014007822600ba001c0030196005c2f885d3001a188c00380d7106209040e2846710721f9c41785eb04a209fc136802905122344375869f0012235c25389ab06aa01e200ac35b00350036012800306ca005c065817f08ce003432982410bce17ac12880a504fe00a4144802d002a1a7438b89cb096a02742e8818e802b000c1b2802913520b743e4837c801b010c00a80170be21f140068b2a802b010c23380030f8a00541fd8a41092a173c4f5401580060d9400b85f1019605fc021824d0f8a23340178083089200542e880391105020e16a807b0e2e1b2c2f888cd13fe2f42021c0171702010c042800306ca005c065808302fd0216042846704a22d8a042c467002e17c40018085049a088c129825f005225ac10784e700de028458381d701261082042c0170be2032c0bf824d00060d9414a8083855a0b5411185d10402220c18b80ff1419010e57e8016805b194c49782410862005c2f882390086129c231807906aa234c2f8800306ca174401688cd09ca20da02dc1a3012d010e22b83f9083628ec06880088007005c00182371701000e00180078196005c314817e8007001c0a68002800f175c00380cb01c5001e021800700b604ba003c00700520b5c302805b00ef221446d80a880071744001405b80b60092030c3550035016e02d8061020206cc1fd89550222003c0938077019e119c2788a6b077a0ecc537406180b612040308085010602244ec8afe8113120403080850352020c233804680c3018402d808881370f941ec84f0811302140c9855103510216108879080c308440304065878610ca030c05b0afa1e44030846701bd018603081b515fd018602d857d00c208443c8808305490186030806507860edc2ac406580b60184150806480c3016c2be810100c2106a032c05b13b2015202dc00700ca016c065834680c3107c23582f080b70194003806105360a643c8805b020203f404180f30262022429d8293010a156456f8b0b00a902161d2864f076e107a032c0610532016c3c8808305262eaa02dc48100b60fec03082fd05321a5a02dc061053612041fd82990f2213f417e805105c204c40038089060a016c1a3872500ca160203bc1bb00ee084a032c63705790186108879100c20abc5d585b9010a1232030c061000e01942e18101015e16e453582b905c607f4044812b0136084c53783b308ce13c204dc3c3077a062c278406584221e440038481132a1234048813500ca022404d81b505221c9a04dc2e50ab22b7c535408988021ab2032c55305ca29ac1db83b5083d0186003811307f603c42408061061a07b41728a6b073a28ca030c3fb00ca2c841d0849d0942124415881b501360a8c2e28728800f085c012800707f601843c8815b09060602030c26d000e07c4012806108d617b429b89f480c30094003821707f6172423389eb05ea17b2003c0cb000e010e0a68002800f009400385d108ce17c40bf802f042e20dc44180a5031218a407f88870a1e010c3f8806102d225d459583f9011224744424061804a157c097891d0b86040405780db018201842d34043814a221c441817f04e6010c1ea800d0faa1364595406185ee018200dc01b00f503961b2882881c705fc45440db89fa2aba06ac0a1079d033e4aa81b30266044400740c382020e2406f409b83ea04e41f2801e80cb0b9c204402f805e019443f4087820224d406f4061842e07bc0f9821b053a021c12740458ab6155c3ce83df158d00ce4048bcb00532f1c00b40278c462cc200dc9050b81005e0138003804a005c001846b0a6e249200bc00310aa00a422b89250a722154014800303ba1fec00d8813112a05c400b87df04b221540148009019622ac4208945094e1a7c03c88d707c100a600d8813112a005c3ef8875005213543fd40298482000a00dc0a50007032c0018b2d0585000e596801b002e032c001836f0065000e02287fb0196222c4558895003621040b788a3040200a42888207002e1f7c3ae809b15b205ac030887505fe22fc10e816906be0d7438e83b100060fac363805d062a03ac09e8124813722ac44a816f11460804288820711ae260438c86f10a1616dc4e885b100ba15ac500406187f2032c45588cd08d6005c02287fb1082228c1008bb1007a222c44a8511040e0d544d184b50c121c6437989d10b6228bc1f4809a808b1f1400d8017019600ce00684da8037032c4558033119a27ac3e280450af6006c0c285af04da2ec2022c033119a27ac1a482ab07f61232019c3fb1116228c44a85110196081c00b87df06de003401989eb10ea28e4224894d1335005e022801700c102ae54185c8808b) (q (ReplayFast.packedGroup 6 0xd4071810f05aa05b4057409182be1daa02dca9501c6019c06c809700b600e454a80e300ce025c044843d002202bc5ac816d0dde0b4437482031325004654a820f04d204d43b5815f0462054c57581290022039a02dc0bd01c9010e19a873a8007027400a803900060fdc0218089095218ec07180df00b602842348709009a037421085c7022e02bc0798083068601ec10087170e3a1b743358317054e18040568aac80b7000c1fb863b01be038c2548093013a01e402d8465018601fc16582cd0212244c08b870f153901fe00982150016028c11a80718462057c060405b80f2000c1fb863b01be038c25480430126021402d80a300161d1c15d88e7044a08b402f8083019602c406681170232053a02fc3f908a610640438a3909fa1554141879d028a026a02dc0850c76038c2548a3d0106032c05880cd022e231420f84e1147204da021c5bf0007024c00a809701b2000c071800716aa12a45948a95005618ec2bc843d054e239c1d583c1077a02cc01dc09d05a6029403c8a5f08a6119404180850ea21a6c000899d0d121ba42a6835900b60a32001c093013a0b5c001401b869a0a7a00ac01500361c242e6822b106d006e00a801b04c61c1a00dc0150b9a1f5200ac01b041e094404e8015004201e412f80af026a017c128801b013a0054010807904be02bc039813500a20424038803b00fe2d54063804303d20ca203fc01500fb199407840718952188c3018a950cd203c201dc4a90c4608b4534841e804312a427380f908d201c404388e6802b006c10782510042029c00a84e701f2075c01d8aa5049500ee00a80a1003603e427381d70f320b34473806f018a0084053820f047209440c1803b00e6057c132841f0d4a0d2c341807d012202d40918103000e051a00ac09d0036083c128807904be02bc09a801500bf239c02a80a304610056128801b013a01e412f80af00e604d43cc820f00be08c403f841f05760f040728b290029017e02882510036027403c825f015e01cc09a8799041e017c117815f010e042400d809d00f2097c05781350f32002c04b807700720944042851501322a54071814901cd026603c80e5152a005202fc01b013a01e412f80af026a1e6401080a7041e094402f8099082a1cf4043405f845a094400d809d00f2097c0578073004204d410789bd00a2029c124805f0212010e01f8043033d026600d809d00f2097c05781350f32094403984190042029c1078099049617ec0bb8063067e13ac1e2409984a2006c04e807904be02bc10780730b91005604e825f015e038c16a8015010602a405c401581c602140108077019200540a34021813a006c0108099015e097c03c84e7014203e423681d711ce1e64476409984a2006c01081350f32083c039807f0146042203fc231178a107a010c01b041e026404f80af07aa006c04c809f015e04d43cc8b55000e0274128803f0042034402180a31416015422980868043027c0578b5501de021404180eb00fe059c010807680ff094400d803f041e2d545a08043033901ce1fc810100fe05dc039409f813a006c12f807909ce028407c81d711ce1e642dd83c11651026604e801b041e094404f808307f202a42e480b9015e026412f80b700f102e609683f90036083c1288ab5007e056c15d88e70256107c07d8a39069602e409b824b02f2046a095c20f045a053c087812b00c5056e1fc801b041e1724128823102a60cdc5fc40a987f2006c04e820f04a2034405180a100f200fc12f80af026a1e6405482bb0dfe1e0c117800b02a6183c0948010826b0b2c3af40a9813a038c07282d50036034405181350016000e04b80d9000602a209ac09d00360344050807904be02bc1fc825111ce08b409a8bf8821f05dc0878aaa826b083c20a834b010e072c0bb810f8496065c09a81e7061503461fc820f04a22e8411881d70576239c166879901ba106c20f80790696097c05780fb039602e420681030121027e0718039013a006c10782510846051c25b809f088203ac25483d509ce028403780f908421d9c0578ab301ca239c51c8a310782199438c81bf01121bcc068806716b1027e1078523019a0b4416a80e505762504118822f021e027c0058002828f038c01c809d04a204b408b81470146028403c825f015e199404480e701ca053c16a838d0672025c005811911cd039e0518117025a0aec57380e70bfe054c02a83b906962d3c09b4147822e04b400d820f04a208c420d841f11ce28e41e0813709c217ea00dc01b009a051c12d809c82af000c5768076827f04fc0fd4155822e106c20f84e1076a04da0a9c215166a018a093c127026d0526220845306e6020a08fc12709e1039e08f8ab081b300942af80e701b20522094c06913de015a08dc1290236007a0a7c137177a00ba0a6c9c1137e2f5c098406f842e0aec0374149812e02242b08038811701cc045824a828f095c0498253015d050e1fc826e811b023459441158a3a045201bca91006d003e23c800e802311e4008410788f2041a09cc4790751040e23c8102805f123c0174137891200ba098c48b005d04be1cf802e825b127c017412b873600ba094c4d1005d049e25f802e824b12f4017411f893200ba08dc4cf005d04661ce802e822f0fec017408d811a2a5208ac62f02d1044e317835681ef03dc321411181e2) (ReplayFast.packedGroup 6 0x447380ef07560a9c001801501d6177437c87030e0a242c342866b00320044009801f00460074421807b1065007618b801d0631008e2ee86f912160f4406d401f8fa601ec3f0401d827a04fa009c8a500f621c2008c01317ea036a006c00d16aa001c00088e709620eac16682bb054e000c00a863b006a0fdc2af83bd001e15e452f803301de110422985dd0df61c0437c86db0d121ba446b88c7003a020c3a4828b051a1f2c0d181a501da03a419782b500ba16242a4400d801a000415d88e7059a0b2c0018013002203d40848b25005a036a008c001001a004c2df88e70ae612c416682bb000600540778011147a08b4112805e80230a2407585dd0df2242c4638083002201ec28c886c8023210c3f080111029004e47384b10576045c08c814f00150036000800f0cca0032008c82d0ea221da007c8e709620b34165834d08ca04241f88087022e297c00985f7078a04e41ee806b028a03f2006c00105760a2447384b1054e000c00a80ef001a0fe422984190776036c01c8bf5096a1c74278866b02760c64004400d81de03ac02785dc8017045c258841f02aa0f0459b4001952a12a4017800b00b2028406a800108da000c3958601138e045c2af856d0019002e2548a950002002c05186010ada157c017800308ca231406189c7022e003c07d800d8b9a20dc44688870fe204544414001952a00bc001800101f2016406a80db0a42019a000c02f00020032007c5c7020201c4159400d89521194061841b08422c9c1a6866512d10006051802f002203d402a845507f2000c2548023146e030c1a48161042a08bc2d08029001e000404080d3003e05ec0d5860103aa07dc121800d08710006011800309520834144889900021734442809505f5003e0d8833b00ae003a014c4a9146e03d402a845507f20494014803f067604dc52d811d137d00460178003002a12a423280c3002200a4025803d0cca024407985dd0df2242c00280da809f1be448585cd11c900f601784a908ca000c0088029041a033c016c4b70b9a03da014c117029e053420c4011805e12a423280c3002608540518ab1038e00a4008803d007e15fc1e083bd005a0e2a01fc1b10676015c07f810d001e0fb408f4029802a000c2548ab10096071c01784650186028c014857f02120f041de8117164a00fc2ee850f0d86036c004838305ae018201fc6f9121601cc06d40298026085402981b10676015c465800f00da045c1d38137005212d4025820d0bba24344d7402f89522a5401786010ada03bc00580a300a2000c00a8a3d008603ac2ee87010cce00fc10782350462056413487e300262c0408b8b25085a17343ea884b111a1364443403f805e18041fb856d0086002c0518a3d009e0144001801500fe040420d841f160213b42708a831472048409b899501de03ac2ee86f91216041c03481bd05e2160c2e688c0805f2a54017403981ae00e438b86fd00c900e65188a190c11001603a8004805f00fc1078601005e0fe40558038805f036c0018015007e03e4075866501de177437c890b005e018c002c83b1066001441e4063807e00bc001801501f203ac33280ef0bba1be448587010de6018c03ac07510de21c43e0881c80eb12dc03d8a31104a001441340638c02199421e855f0022226437b886f10e221b403a87ec805f000c00a80f901d6180433280ef0bba1be448586fb0dd210f42af85ff022e01dc017873b083e2d3c0a7806302620ee448c806b074d00be03c8137005e04cc55d4079871a22645fa8549104901de08b86010cca10f42ff80770e762d3c09b874d13260b445fa4077822e1804332843d0bfe004c307807701fe0a5c0e7813709c2081203bc12f024d01be07785dd0df2242c039806e807f00fc0048003002a1804332843d008601dc06d4043814211a43848043084101de07780eb0bba1be448588c700de01cc08b806f135e12d403981370e9a01dc14480790107087c413407780de08444cf807700f30fd440640778fb62a744074073896e26ba037c86f100e21c416b83f480cf173431840658bba17343ea8451109500fe001845907f2114c20c86010e760cc40a1403987f22fe2001c00300720fdc01f82bb11ce17e42fb80650ad2239c1fb85f9003603d41a682bb0bee0b34165820f0b7e119408484210b860414114808b144a011200dc0a1003501962b483f701c616fc02d806509ce02842348421008e28e4047406581060224042807900ca045c26c807680cb01dc26c8119029e055202dc20f07f202ec51e403f8072000c04e803f095216fc2b484650c02002c04480e3018612ac2af80a301f6045c1fc80af0106045403b403f800603e403c8039041e027404285bf011212a42b486010016038c2ba8573014628f411a82310106056413480af02ca14d400986911602242c08b88bf00ed00e62548003007e028403780f908d2037407288e70072108400d83c10cca021401a8064807f0364001809d0cca022402d88e705960b3401f846501ea0d3408484210106045c114808d00e6038c05780f300ce044a01fc09d000601e4332805b00720aec07282cd11ce022404b8085007e020c032863b16520ef452f84e309ea12d4544807680cb020c04e80e300ce268438b898102ad00fe01f8039057603944738089041e02741fc8a3d08a608b4114808700ca))) (q (ReplayFast.packedGroup 3 0x6c05082bb054e00542348709009a002c02180870842271c02385c711fa010451c801109ce09ac0a5808f01c2091c106813b05a21acc0024011851200442aa858304e2044404d89cd02761aca008c20d00de111c5a2400d800200340088013841e239c25882cd0c7600d406383c1077a00dc52f84e309ea132c266804902162b1c3c58aef017e25f420f4011801a083c00088e709620b34165801101ea0d342328109001e021c21085c30f2219942b982290116054402240118cca000415d800300260d4400840138002239c25880ef001a0b3415d8003002a0fe4229805b083202041dd8145041a13c425a80388023) (q (ReplayFast.packedGroup 2 0x4c54a4003800212a431183f7000603c454a8c010036003a002c0010952188c1fb80150016001c5aa8a950056001401a8c0100620a9c2bc855f077a0eac01980090076025a004c0090c6a237a005c07d0001000e01380018002239c258800d0036000c002c0430069000e004800111ce12c4001800d08b2) (ReplayFast.packedGroup 0 0x2e00940a080250002000c00280210016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195390 : (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) p2195390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h90 h112 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1181,(R u121 Z2102 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4138,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1419,(R (R Z2299 u41 41) u61 61),Z3415⟩,⟨(R Z628 u69 69),Z1578,(R u58 Z2559 58),Z3862⟩,⟨(R Z950 u115 115),Z1842,(R Z2805 u114 114),Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4083 u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 Z1296 90),(R Z2169 u122 122),(R Z3261 u125 125)⟩,⟨⟨(R u90 Z463 90),Z4162,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1478 u125 125),Z2362,Z3578⟩,⟨Z682,Z1617,Z2656,Z3897⟩,⟨Z1004,Z1892,(R Z2853 u115 115),Z3980⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,(R Z1347 u59 59),Z2223,(R u112 Z3296 112)⟩,⟨Z525,(R u90 Z1518 90),(R u112 Z2411 112),Z3661⟩,⟨(R u112 Z769 112),Z1687,(R (R Z2695 u114 114) u115 115),Z3917⟩,⟨Z1057,(R u70 Z1950 70),Z2910,Z4010⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4118,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1393,Z2257,Z3321⟩,⟨Z579,Z1550,(R u112 Z2467 112),Z3787⟩,⟨(R u90 Z876 90),Z1768,Z2754,Z3937⟩,⟨(R u7 Z1122 7),(R u71 Z2002 71),Z3096,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4070 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1210,(R u121 Z2109 121),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u65 Z408 65),(R Z4150 u114 114),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1428,(R Z2323 u125 125),Z3465⟩,⟨Z633,Z1583,(R (R Z2618 u49 49) u59 59),Z3868⟩,⟨Z975,Z1850,Z2809,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z1307 90),(R (R Z2193 u41 41) u59 59),Z3268⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,Z1483,(R u112 Z2367 112),Z3593⟩,⟨(R u71 Z717 71),Z1639,Z2660,Z3902⟩,⟨(R Z1025 u5 5),(R Z1904 u69 69),Z2859,Z3991⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4104,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1371 u123 123),Z2232,(R u112 Z3302 112)⟩,⟨Z537,Z1523,(R u112 Z2415 112),Z3690⟩,⟨(R u1 Z804 1),Z1721,(R (R Z2721 u49 49) u61 61),Z3922⟩,⟨(R u70 Z1086 70),(R u7 Z1971 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4122,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u90 Z1403 90),(R u112 Z2262 112),Z3337⟩,⟨Z590,Z1563,(R u112 Z2477 112),Z3803⟩,⟨Z900,(R Z1795 u115 115),Z2764,Z3945⟩,⟨(R u71 Z1146 71),Z2011,(R (R Z3100 u122 122) u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u90 Z1249 90) 121),Z2150,(R Z3236 u59 59)⟩,⟨⟨Z417,(R Z4154 u115 115),Z417,Z417⟩,Z1456,(R Z2328 u125 125),Z3508⟩,⟨(R u70 Z667 70),Z1587,Z2648,Z3880⟩,⟨Z990,Z1866,Z2817,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u90 Z1318 90) u122 122),Z2197,Z3275⟩,⟨Z484,Z1509,Z2372,Z3616⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2664,Z3906⟩,⟨Z1035,(R u6 Z1921 6),Z2884,Z3997⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4109,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1375,Z2243,(R u112 Z3306 112)⟩,⟨Z556,Z1534,Z2421,Z3722⟩,⟨(R u65 Z830 65),(R Z1743 u114 114),Z2739,(R Z3928 u115 115)⟩,⟨(R u70 Z1095 70),(R u7 Z1978 7),(R u58 (R u57 Z2951 57) 58),Z4021⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4128,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1409,(R u112 Z2266 112),Z3373⟩,⟨Z610,Z1567,(R u112 Z2483 112),Z3828⟩,⟨Z907,Z1820,Z2783,Z3951⟩,⟨(R u71 Z1153 71),(R u112 Z2048 112),Z3158,(R Z4041 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4078,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1257 121),(R Z2164 u122 122),Z3257⟩,⟨⟨Z451,Z4158,Z451,Z451⟩,Z1466,(R u112 Z2358 112),Z3572⟩,⟨(R u70 Z674 70),Z1610,Z2652,Z3884⟩,⟨Z1000,Z1880,Z2840,Z3976⟩⟩,⟨⟨⟨Z161,(R Z4096 u115 115),Z161,Z161⟩,Z1322,(R Z2219 u123 123),Z3292⟩,⟨Z516,(R u90 Z1513 90),Z2396,Z3642⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),Z2691,Z3913⟩,⟨Z1045,(R u70 Z1941 70),Z2902,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4113,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1383,Z2253,Z3317⟩,⟨Z566,Z1543,Z2427,Z3763⟩,⟨Z845,Z1748,(R Z2750 u125 125),Z3933⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),(R u58 Z3066 58),Z4027⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4133 u114 114),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1414 90),Z2276,Z3384⟩,⟨Z619,Z1572,(R u112 Z2487 112),Z3858⟩,⟨Z929,Z1831,Z2794,Z3956⟩,⟨Z1167,(R u121 Z2093 121),Z3200,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1200,(R u121 Z2104 121),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z399 65),(R (R Z4147 u114 114) u115 115),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1420,(R (R Z2302 u41 41) u61 61),Z3422⟩,⟨(R Z630 u69 69),Z1579,(R Z2564 u49 49),Z3863⟩,⟨Z951,Z1846,Z2806,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4084 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u90 Z1298 90),Z2170,Z3264⟩,⟨⟨(R u90 Z466 90),Z4163,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1479 u125 125),Z2363,Z3579⟩,⟨Z686,Z1625,Z2657,Z3898⟩,⟨Z1013,Z1895,(R Z2854 u115 115),Z3981⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4101,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1354,Z2225,Z3297⟩,⟨Z526,(R u90 Z1519 90),(R u112 Z2412 112),Z3663⟩,⟨(R u112 Z778 112),Z1693,(R (R Z2696 u114 114) u115 115),Z3918⟩,⟨(R u6 Z1065 6),(R u70 Z1951 70),(R u121 Z2942 121),Z4011⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4119,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1394,Z2259,Z3328⟩,⟨Z580,Z1553,(R u112 Z2468 112),Z3789⟩,⟨(R u90 Z882 90),Z1774,Z2755,Z3938⟩,⟨(R u71 Z1139 71),(R u71 Z2003 71),Z3097,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4071 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1213,Z2117,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u65 Z409 65),(R Z4151 u114 114),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1450 u25 25) u61 61),(R Z2325 u125 125),Z3467⟩,⟨(R u6 Z653 6),Z1584,(R Z2619 u59 59),Z3873⟩,⟨Z976,Z1851,Z2811,(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z1309 90),(R (R Z2194 u41 41) u59 59),Z3269⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,Z1484,(R u112 Z2368 112),Z3596⟩,⟨(R u71 Z720 71),Z1640,Z2661,Z3903⟩,⟨Z1031,Z1905,Z2880,Z3993⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4106 u114 114),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1372 u123 123),Z2233,Z3303⟩,⟨Z545,(R u90 Z1525 90),(R u112 Z2416 112),Z3716⟩,⟨(R u65 Z821 65),Z1724,(R (R Z2722 u49 49) u61 61),(R Z3925 u114 114)⟩,⟨(R u70 Z1089 70),(R u7 Z1973 7),(R u58 (R u57 Z2947 57) 58),Z4017⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4125 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u90 Z1404 90),Z2263,Z3339⟩,⟨Z593,Z1564,(R u112 Z2478 112),Z3806⟩,⟨Z902,(R Z1797 u115 115),Z2765,Z3946⟩,⟨(R u71 Z1148 71),(R Z2033 u48 48),(R (R Z3101 u122 122) u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1251 90) 121),Z2152,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z421,(R Z4155 u115 115),Z421,Z421⟩,Z1457,Z2329,Z3510⟩,⟨(R u70 Z668 70),Z1595,Z2649,Z3881⟩,⟨Z993,Z1869,Z2823,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u90 Z1319 90) u122 122),Z2203,Z3279⟩,⟨Z487,Z1510,Z2374,Z3619⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2665,Z3909⟩,⟨Z1037,(R u70 Z1935 70),Z2886,Z3998⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4110,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1380,(R u112 Z2250 112),(R u112 Z3307 112)⟩,⟨Z559,Z1535,Z2422,Z3724⟩,⟨(R u65 Z834 65),(R Z1744 u114 114),Z2745,Z3929⟩,⟨(R u70 Z1097 70),(R u71 Z1988 71),(R u58 (R u57 Z2952 57) 58),Z4022⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4129,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1410,(R u112 Z2267 112),Z3375⟩,⟨Z612,Z1569,(R u112 Z2484 112),Z3829⟩,⟨Z913,Z1823,Z2787,Z3952⟩,⟨(R u71 Z1155 71),(R u112 Z2051 112),(R Z3182 u61 61),(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4079,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1258 121),(R Z2166 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u90 Z457 90),Z4159,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1468,(R u112 Z2359 112),Z3574⟩,⟨(R u70 Z676 70),Z1612,Z2653,Z3885⟩,⟨Z1001,Z1883,Z2841,Z3977⟩⟩,⟨⟨⟨Z187,Z4097,Z187,Z187⟩,(R (R Z1344 u25 25) u59 59),(R Z2220 u123 123),(R u112 Z3293 112)⟩,⟨Z519,(R u90 Z1514 90),Z2398,Z3644⟩,⟨Z739,(R u65 Z1682 65),Z2692,Z3914⟩,⟨Z1048,(R u70 Z1944 70),Z2903,Z4005⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4114,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1384,(R u112 Z2254 112),Z3318⟩,⟨Z568,Z1544,Z2434,Z3776⟩,⟨(R Z870 u26 26),Z1754,(R Z2751 u125 125),Z3934⟩,⟨(R u70 Z1103 70),(R u71 Z1997 71),(R u58 Z3068 58),Z4028⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4135,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1415 90),Z2285,Z3385⟩,⟨Z622,Z1573,(R u121 Z2531 121),Z3859⟩,⟨Z935,Z1837,(R Z2800 u114 114),Z3958⟩,⟨Z1172,(R u121 Z2096 121),(R (R Z3205 u122 122) u125 125),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1204,(R u121 Z2106 121),Z3211⟩,⟨⟨(R u65 Z403 65),(R Z4148 u114 114),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1421,Z2306,Z3437⟩,⟨(R Z631 u69 69),Z1581,(R (R Z2615 u49 49) u59 59),Z3864⟩,⟨Z973,Z1847,Z2807,(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4085,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u90 Z1301 90),Z2177,Z3265⟩,⟨⟨Z469,Z4164,Z469,Z469⟩,(R Z1480 u125 125),Z2365,Z3581⟩,⟨Z709,Z1626,Z2658,Z3900⟩,⟨Z1019,(R Z1900 u69 69),(R Z2855 u115 115),Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4102,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1356,Z2227,(R u112 Z3298 112)⟩,⟨Z527,(R u90 Z1520 90),(R u112 Z2413 112),Z3670⟩,⟨Z786,Z1695,(R (R Z2697 u114 114) u115 115),Z3919⟩,⟨(R u6 Z1069 6),Z1952,(R u121 Z2943 121),Z4012⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4120,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1399 u26 26),(R u112 Z2260 112),Z3333⟩,⟨Z583,Z1561,(R u112 Z2471 112),Z3791⟩,⟨(R Z894 u114 114),Z1777,Z2757,Z3942⟩,⟨(R u71 Z1142 71),(R u71 Z2004 71),Z3098,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1214,Z2145,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u65 Z411 65),(R Z4152 u114 114),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1451 u25 25) u61 61),(R Z2326 u125 125),Z3488⟩,⟨(R u70 Z661 70),Z1585,(R (R Z2620 u49 49) u59 59),Z3874⟩,⟨Z977,Z1852,Z2813,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z1312 90),(R Z2195 u59 59),Z3271⟩,⟨Z480,Z1485,(R u112 Z2369 112),Z3613⟩,⟨(R u71 Z721 71),(R u1 Z1653 1),Z2662,Z3904⟩,⟨Z1032,(R u6 Z1909 6),Z2881,Z3994⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4107 u115 115),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1373 u123 123),Z2238,(R u112 Z3304 112)⟩,⟨Z551,(R u90 Z1526 90),(R u112 Z2418 112),Z3719⟩,⟨(R u65 Z824 65),Z1730,(R (R Z2725 u49 49) u61 61),(R Z3926 u114 114)⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),(R u58 (R u57 Z2948 57) 58),Z4019⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4126 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1405 90),Z2264,Z3341⟩,⟨Z596,Z1565,(R u112 Z2480 112),Z3826⟩,⟨Z903,(R Z1798 u115 115),Z2781,Z3949⟩,⟨(R u71 Z1150 71),(R u112 Z2042 112),(R (R Z3102 u122 122) u123 123),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4076,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u90 Z1252 90) 121),Z2158,Z3246⟩,⟨⟨Z425,(R Z4156 u115 115),Z425,Z425⟩,Z1460,(R u112 Z2356 112),Z3512⟩,⟨(R u70 Z670 70),Z1608,Z2650,Z3882⟩,⟨Z995,(R Z1874 u5 5),Z2824,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u90 Z1320 90) u122 122),Z2214,Z3282⟩,⟨Z495,Z1511,Z2382,Z3620⟩,⟨(R u71 Z729 71),(R u65 Z1675 65),Z2666,Z3910⟩,⟨Z1039,(R u70 Z1938 70),Z2891,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1381,Z2251,Z3308⟩,⟨Z564,Z1538,Z2424,Z3735⟩,⟨(R u65 Z837 65),Z1746,(R Z2747 u125 125),Z3931⟩,⟨(R u70 Z1099 70),(R u71 Z1991 71),(R u58 (R u57 Z2954 57) 58),(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4130,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1411,(R u112 Z2268 112),Z3380⟩,⟨Z616,Z1570,(R u112 Z2485 112),Z3830⟩,⟨Z916,Z1826,Z2788,Z3953⟩,⟨(R u71 Z1156 71),(R u112 Z2054 112),Z3198,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4080,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1260 121),(R Z2167 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u90 Z459 90),Z4160,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1476 u125 125),Z2360,Z3575⟩,⟨(R u70 Z677 70),Z1614,Z2654,Z3886⟩,⟨Z1002,Z1886,Z2846,Z3978⟩⟩,⟨⟨⟨Z188,Z4098,Z188,Z188⟩,(R (R Z1345 u25 25) u59 59),(R Z2221 u123 123),Z3294⟩,⟨Z521,Z1516,(R u112 Z2409 112),Z3652⟩,⟨Z745,(R u65 Z1684 65),Z2693,Z3915⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2907,Z4007⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4116 u114 114),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1385,(R u112 Z2255 112),Z3319⟩,⟨Z575,Z1547,(R u112 Z2463 112),Z3778⟩,⟨Z872,Z1760,(R Z2752 u125 125),Z3935⟩,⟨Z1105,(R u71 Z1999 71),(R Z3077 u59 59),Z4029⟩⟩,⟨⟨⟨Z368,Z4136,Z368,Z368⟩,(R u90 Z1416 90),Z2291,Z3390⟩,⟨Z625,Z1575,(R u121 Z2532 121),Z3860⟩,⟨(R Z947 u115 115),Z1839,(R Z2801 u114 114),Z3959⟩,⟨Z1174,(R u121 Z2098 121),(R (R Z3206 u122 122) u125 125),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1207,(R u121 Z2107 121),Z3220⟩,⟨⟨(R u65 Z405 65),(R Z4149 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1426,Z2317,Z3439⟩,⟨(R Z632 u69 69),Z1582,(R (R Z2616 u49 49) u59 59),Z3866⟩,⟨Z974,Z1848,Z2808,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4086,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u90 Z1306 90),(R (R Z2191 u41 41) u59 59),Z3266⟩,⟨⟨Z474,Z4165,Z474,Z474⟩,Z1481,(R u112 Z2366 112),Z3591⟩,⟨(R u71 Z714 71),Z1635,Z2659,Z3901⟩,⟨Z1022,(R Z1901 u69 69),(R Z2857 u115 115),Z3989⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1370 u123 123),Z2231,Z3301⟩,⟨Z534,Z1522,(R u112 Z2414 112),Z3689⟩,⟨Z792,Z1707,Z2700,Z3920⟩,⟨(R u6 Z1074 6),(R u7 Z1962 7),(R u121 Z2944 121),Z4013⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4121,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u90 Z1402 90),(R u112 Z2261 112),Z3335⟩,⟨Z584,Z1562,(R u112 Z2474 112),Z3792⟩,⟨Z898,Z1783,Z2758,Z3944⟩,⟨(R u71 Z1144 71),Z2005,(R (R Z3099 u122 122) u123 123),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1246 90) 121),Z2147,(R Z3235 u61 61)⟩,⟨⟨(R u65 Z412 65),(R Z4153 u115 115),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1454 u25 25) u61 61),(R Z2327 u125 125),Z3489⟩,⟨(R u70 Z664 70),Z1586,Z2647,Z3875⟩,⟨Z981,Z1860,Z2815,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u90 Z1317 90) u122 122),(R (R Z2196 u41 41) u59 59),Z3273⟩,⟨Z481,(R u90 Z1508 90),(R u112 Z2371 112),Z3614⟩,⟨(R u71 Z723 71),(R (R Z1661 u41 41) u49 49),Z2663,Z3905⟩,⟨Z1034,(R u6 Z1914 6),Z2883,Z3995⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4108,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1374 u123 123),Z2239,Z3305⟩,⟨Z552,Z1531,Z2419,Z3721⟩,⟨(R u65 Z828 65),(R Z1742 u114 114),Z2736,(R Z3927 u115 115)⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),(R u58 (R u57 Z2949 57) 58),Z4020⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4127,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1408,Z2265,Z3372⟩,⟨Z599,Z1566,(R u112 Z2482 112),Z3827⟩,⟨Z905,Z1799,Z2782,Z3950⟩,⟨(R u71 Z1152 71),(R u112 Z2045 112),(R Z3104 u122 122),Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R u121 Z1255 121),Z2161,Z3247⟩,⟨⟨(R Z447 u26 26),(R Z4157 u115 115),(R Z447 u26 26),(R Z447 u26 26)⟩,Z1462,(R u112 Z2357 112),Z3525⟩,⟨(R u70 Z673 70),Z1609,Z2651,Z3883⟩,⟨Z998,(R Z1875 u5 5),Z2834,Z3975⟩⟩,⟨⟨⟨Z141,(R Z4095 u114 114),Z141,Z141⟩,(R (R u90 Z1321 90) u122 122),(R Z2217 u123 123),Z3291⟩,⟨Z510,(R u90 Z1512 90),Z2394,Z3623⟩,⟨(R u71 Z730 71),(R u65 Z1676 65),Z2690,Z3912⟩,⟨Z1041,(R u70 Z1940 70),Z2896,(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1382,Z2252,(R u112 Z3309 112)⟩,⟨Z565,Z1541,Z2425,Z3737⟩,⟨Z840,Z1747,(R Z2748 u125 125),Z3932⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),Z3052,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4131,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1412 90),Z2269,Z3382⟩,⟨Z618,Z1571,(R u112 Z2486 112),Z3854⟩,⟨Z926,Z1828,Z2793,Z3954⟩,⟨Z1158,Z2060,Z3199,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4081,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1261 121),(R Z2168 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,(R Z1477 u125 125),Z2361,Z3577⟩,⟨(R u70 Z679 70),Z1616,Z2655,Z3896⟩,⟨Z1003,Z1889,Z2847,Z3979⟩⟩,⟨⟨⟨Z189,Z4099,Z189,Z189⟩,(R (R Z1346 u25 25) u59 59),(R Z2222 u123 123),Z3295⟩,⟨Z522,Z1517,(R u112 Z2410 112),Z3658⟩,⟨Z751,(R u65 Z1685 65),(R (R Z2694 u114 114) u115 115),Z3916⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2909,Z4009⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4117 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1392,(R u112 Z2256 112),Z3320⟩,⟨Z577,Z1549,(R u112 Z2464 112),Z3784⟩,⟨(R u90 Z873 90),Z1763,Z2753,Z3936⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),Z3095,Z4030⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4137,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u90 Z1417 90),(R (R Z2297 u41 41) u61 61),Z3405⟩,⟨(R Z627 u69 69),Z1576,(R (R Z2537 u114 114) u115 115),Z3861⟩,⟨(R Z949 u115 115),Z1841,(R Z2802 u114 114),Z3960⟩,⟨Z1178,(R u121 Z2100 121),(R (R Z3207 u122 122) u125 125),Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
