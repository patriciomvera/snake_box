import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358985919) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 1558296054712582170)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 53332690001951)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 125356808634426) (lf 103916265447603) (lf 103916265447603)) (lf 120410416439491) (lf 15235342503)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 138554169589866) (lf 136901614182553) (lf 136901614182553)) (lf 981901281160872082) (lf 140203773485263))) (node (node (node (lf 303109) (lf 70927023841377) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 15033171975) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 9224362949183415074970)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 7969822190145161576596) (lf 3457353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957927) (lf 139650862661696) (lf 101717107957927) (lf 101717107957927)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 53330676293661) (lf 3408255) (lf 53330676293661) (lf 53330676293661)) (lf 102816351084699) (lf 990910679573217476) (lf 2056403))) (node (node (node (lf 79790579942186610048679940) (lf 70926620958785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 11274616849) (lf 792726454291169416) (lf 792726454291169416)) (lf 96718788228421268288241696) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 102266661453876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 927851487757353094) (lf 123709890961617)) (node (node (lf 120407194820755) (lf 3473751) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 7584178221)) (node (node (lf 11476967587) (lf 12214902838) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 53332287348761) (lf 17181909208))) (node (node (node (lf 1679493) (lf 141304224686273) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 7822230220957885309060) (lf 3522857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (lf 972891882211819716) (lf 1925347)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719541) (lf 136354072559706) (lf 106115288719541) (lf 106115288719541)) (lf 123709085573321) (lf 69826572574827)) (node (node (lf 55528894341157) (lf 15301910628) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 123709622493337) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 140204578824415) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 12482723847) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 138003676373211)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 105563317338136) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 18143619751945) (lf 3440961) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (lf 981897982156300482) (lf 15168225446)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 9372026984762365821102))) (node (node (node (lf 1351813) (lf 70927023808577) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 15704342535) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 53332555817037)) (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 109962437656616) (lf 12819226791) (lf 12819226791)) (lf 7822338331541218279556) (lf 106390194929471084095537232)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 123158724870216) (lf 105015642841255) (lf 105015642841255)) (lf 14832738501) (lf 131407411962027)) (node (node (lf 123705863954589) (lf 1089543) (lf 123705863954589) (lf 123705863954589)) (lf 9224227824150619963546) (lf 990909030104334484) (lf 1728691))) (node (node (node (lf 6198790635083801870468) (lf 141304359002337) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 3391779) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607919) (lf 12080300084) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877828) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3440987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 14630469718) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 8389484621)) (node (node (lf 12013854883) (lf 12885991488) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 53332287332425) (lf 140754200232120))) (node (node (node (lf 918828892453732484) (lf 141303956119745) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 30238650343447) (lf 3375413) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (lf 972891882211819656) (lf 15772442787)) (node (node (lf 14832378013) (lf 3342701) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719529) (lf 128657893703776) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 16175194347)) (node (node (lf 99517413499043) (lf 16107217008) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 136904298930377) (lf 141304224768221)))) (node (node (node (node (lf 1597575) (lf 1153061709118554334) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 13422362631) (lf 11745435815) (lf 11745435815)) (lf 96114251522628260181950494) (lf 121510733373595)) (node (node (lf 663569) (lf 3227913) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163571364) (lf 12885606464) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448843) (lf 62129454227529)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 1414163272302936090) (lf 119311307530437) (lf 111225898279995991730552880))) (node (node (node (lf 319495) (lf 70926889590897) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 16643981319) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 68725718605909)) (node (node (lf 14161240211) (lf 3277079) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 8412670172896167501956) (lf 106390194929471083827036192)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828762948696850582) (lf 136352864600136) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465223) (lf 1126030764498763946)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 12617996333166656798742) (lf 991287))) (node (node (node (lf 368657) (lf 141304358969537) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 128654940913716) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 16107044950) (lf 66524816023605) (lf 66524816023605)) (lf 62127843434569) (lf 7584129069)) (node (node (lf 1351717) (lf 14228168788) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 48933972287513) (lf 16980598971))) (node (node (node (lf 385055) (lf 9482761497348356702400) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 9298167940976408625308)) (node (node (lf 84023517546408279781031942) (lf 3506485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 125909316706469)) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297257) (lf 139653010145376) (lf 136901614297257) (lf 136901614297257)) (lf 8855446076609906966672) (lf 17114734831)) (node (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 1008925627771322520) (lf 1153060609606779068)))) (node (node (node (node (lf 873787397950718084) (lf 1148555359906676926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282290339) (lf 704519) (lf 12282290339) (lf 12282290339)) (lf 106115691372719) (lf 9224371956933029675210)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 1144037465621479630)) (node (node (lf 119307280507017) (lf 3211591) (lf 119307280507017) (lf 119307280507017)) (node (lf 846777897163456660) (lf 128655746220096) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 35736342749209) (lf 3506557) (lf 35736342749209) (lf 35736342749209)) (lf 103916399648939) (lf 121510599237829) (lf 1153054011731607728))) (node (node (node (lf 1368199) (lf 70926889525313) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 17046683655) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 68725987057749)) (node (node (lf 46730922074131) (lf 3473689) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605737) (lf 136350717116456) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 3539285) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 119860995244116) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 9224444022773874507946)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 66526426882133) (lf 2039929))) (node (node (node (lf 1417361) (lf 141304224751857) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497287824) (lf 139650057355316) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013063) (lf 1876195)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 123159932829786) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192781) (lf 8389435437)) (node (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 66526963769369) (lf 16846250203))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 401453) (lf 16912449553) (lf 401453) (lf 401453)) (lf 14161600707) (lf 69825498701915)) (node (node (lf 711652314142883974) (lf 3391803) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1387141674337476628) (lf 116560715481146) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206509478091) (lf 125909249589412)) (node (node (lf 4228112411) (lf 3539313) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 138553766936676) (lf 136901614280857) (lf 136901614280857)) (lf 14295916739) (lf 140203907735727)) (node (node (lf 8412490009117514285188) (lf 10200743943) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 52233044189211) (lf 8658083935))))) (node (node (node (node (node (lf 548883) (lf 141304358887647) (lf 548883) (lf 548883)) (node (lf 25841275035683) (lf 12080701492) (lf 25841275035683) (lf 25841275035683)) (lf 35738356211759) (lf 1558297154224209946)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 128655343566906) (lf 101716973740197) (lf 101716973740197)) (lf 129206509461699) (lf 16040648871)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (node (lf 7084382990303170461848) (lf 139653681234026) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1744981) (lf 140203773485231))) (node (node (node (lf 565253) (lf 70927023841345) (lf 565253) (lf 565253)) (node (lf 57727649128485) (lf 15033491552) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309487) (lf 9224371956382669815962)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 100066832859176) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3490121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 1925227)) (node (node (lf 53330676293657) (lf 3441023) (lf 53330676293657) (lf 53330676293657)) (lf 7010609527555859234970) (lf 8117540287063797563540) (lf 2056371))) (node (node (node (lf 79791760533807327459983364) (lf 70926084087873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 11275477032) (lf 828755251310133384) (lf 828755251310133384)) (lf 96718788228421268019740704) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3408159) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 105565196386356) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 141302345474265)) (node (node (lf 120409073901723) (lf 3539287) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558553) (lf 136353669906516) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 8389484645)) (node (node (lf 12013838499) (lf 12482723845) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 66526426882121) (lf 17181909176))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 12214517814) (lf 12550856883) (lf 12550856883)) (lf 7969930299079227113608) (lf 1859779)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974313) (lf 138553095848026) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595529) (lf 62129856929871)) (node (node (lf 88255274378863047984037892) (lf 15704342533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472885) (lf 136903762026697) (lf 8658067549)))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 12483354682) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 122610379350171)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 109961363914776) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 48930482233365) (lf 3473729) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (lf 1053955576194228418) (lf 15973531814)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 138555109113976) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456747122708) (lf 1974385))) (node (node (node (lf 1613957) (lf 70927023743073) (lf 1613957) (lf 1613957)) (node (lf 89464347790445215167578120) (lf 15704580202) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 12013723795) (lf 3277077) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 106389051217826615441096736)) (node (node (lf 50031738740763) (lf 3244369) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 125357748158536) (lf 105015642742935) (lf 105015642742935)) (lf 990906280989769924) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 1106053) (lf 106113677910169) (lf 106113677910169)) (lf 9224218816401005428890) (lf 990910679573102740) (lf 137454121795762))) (node (node (node (lf 7379382255801213173892) (lf 141304359002305) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 12215001142) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 3424547) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 119858847760436) (lf 106114751766697) (lf 106114751766697)) (lf 99135164195684672269221896) (lf 141302345441441)) (node (node (lf 981886983952629915) (lf 3490139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136281) (lf 15033172054) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 8389484589)) (node (node (lf 12013887651) (lf 13422362629) (lf 12013887651) (lf 12013887651)) (lf 95509714816837451367415836) (lf 66526963769429) (lf 17114833147))) (node (node (node (lf 253969) (lf 141303419248833) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 128655075131446) (lf 12550824083) (lf 12550824083)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 136904298930329) (lf 141304224522429)))) (node (node (node (node (lf 1335443) (lf 1153061709118554302) (lf 1335443) (lf 1335443)) (node (lf 12282306727) (lf 13422878792) (lf 12282306727) (lf 12282306727)) (lf 106115691405495) (lf 122610245066907)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 84628054252200188107194376) (lf 3178821) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163571348) (lf 119859653066816) (lf 846777897163571348) (lf 846777897163571348)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 121510330785989) (lf 140753663541456))) (node (node (node (lf 581639) (lf 70926889590881) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 16644104312) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 3375385) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 125355600674856) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 106390194929469984315408416)) (node (node (lf 87421711769747) (lf 3424597) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552431766) (lf 138551887888456) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 8265006124671624773776) (lf 10200743941) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311931) (lf 1777753) (lf 1040471))) (node (node (node (lf 630801) (lf 141304358904033) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 12886089792) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3309861) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 131953475846196) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614661) (lf 9445746397716005126304)) (node (node (lf 6241361947) (lf 3408225) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 16643981398) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192783) (lf 8389533773)) (node (node (lf 29139809902627) (lf 704517) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 66526426865689) (lf 17114816747))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 1826911)) (node (node (lf 100615582834835) (lf 3522869) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661720085) (lf 139650191573046) (lf 33538661720085) (lf 33538661720085)) (lf 58829979607107) (lf 15369781444)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 128658162139236) (lf 136901614297241) (lf 136901614297241)) (lf 8855446076609906933904) (lf 16175194319)) (node (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 1117015867454554264) (lf 139104999932092)))) (node (node (node (node (lf 1089541) (lf 2105473) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1106006) (lf 12282355879) (lf 12282355879)) (lf 106115691372703) (lf 8191345281055680184474)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 1008928926708908190)) (node (node (lf 119307817394325) (lf 3375433) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (lf 630853) (lf 66528037642313)) (node (node (lf 53328528793625) (lf 3539325) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 121510599237781) (lf 1153054011731607728))) (node (node (node (lf 1630343) (lf 70926889394241) (lf 1630343) (lf 1630343)) (node (lf 101716168335497) (lf 17046757502) (lf 101716168335497) (lf 101716168335497)) (lf 70922862583857) (lf 53332555767837)) (node (node (lf 46732801122323) (lf 3490073) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (lf 13490512067) (lf 141302345490649)) (node (node (lf 120407060603027) (lf 3359063) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 123159530176596) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 7584178277)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 48934106603545) (lf 8121032793))) (node (node (node (lf 1679505) (lf 141304224751841) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 139103322218709)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 102266795671606) (lf 12282405043) (lf 12282405043)) (lf 114912455614601) (lf 15772459235)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 125358956118106) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192777) (lf 13429734147099646853164)) (node (node (lf 29140078370853) (lf 15033171973) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 66526426767385) (lf 16846250171))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 819738705199775878) (lf 3440955) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387139475112755220) (lf 12482953274) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 120410282221763) (lf 15369535652)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 139653278580836) (lf 106115288604825) (lf 106115288604825)) (lf 14295916691) (lf 17114718443)) (node (node (lf 8412526037914533249156) (lf 10201653272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244535) (lf 51133398212635) (lf 14093889002892771967038))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358887615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211743) (lf 122610379350227)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 31338296188951) (lf 3375425) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995733) (lf 131953878499386) (lf 103915996995733) (lf 103915996995733)) (lf 129207314800843) (lf 15973761222)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433594024) (lf 136355548954736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 51133264076869) (lf 17114718415))) (node (node (node (lf 1122437) (lf 70927023808625) (lf 1122437) (lf 1122437)) (node (lf 57727649128457) (lf 15301640199) (lf 57727649128457) (lf 57727649128457)) (lf 105015911309471) (lf 1810525)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 70925010329693)) (node (node (lf 7969822190145161560200) (lf 3539273) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091735) (lf 13422477384) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 7449960523)) (node (node (lf 87045020344130017658339344) (lf 3506559) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9224227824150620029098) (lf 990910679573217428) (lf 1859795))) (node (node (node (lf 79791760605864921497911300) (lf 141304359002361) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828759099802173576) (lf 12080021521) (lf 828759099802173576) (lf 828759099802173576)) (lf 96718788228420168508112928) (lf 105180088500219139439820828)) (node (node (lf 83418980732527781374738436) (lf 3211553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 109963242962996) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453701) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3359067) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 7181475917)) (node (node (lf 15235063971) (lf 12483338298) (lf 15235063971) (lf 15235063971)) (lf 68723839311917) (lf 48934106505241) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 141303956250849) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 15033171985) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3309867) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (lf 936859236700815496) (lf 1859747)) (node (node (lf 10805813397) (lf 3506533) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974297) (lf 139652607492186) (lf 101717107974297) (lf 101717107974297)) (lf 132506252353743) (lf 62129856929839)) (node (node (lf 99517145063587) (lf 15704563818) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 119311307448473) (lf 8389369917)))) (node (node (node (node (lf 1204359) (lf 140204578693311) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 12885426183) (lf 11342766243) (lf 11342766243)) (lf 69823216705591) (lf 121510733439179)) (node (node (lf 270353) (lf 3178761) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 116558433779736) (lf 846773498580123812) (lf 846773498580123812)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 84628054252200188107210772) (lf 3506497) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101716973625493) (lf 109964048269376) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173263995074) (lf 130857051930790)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371881812010) (lf 139654620758136) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1531272257522401300) (lf 7584161841))) (node (node (node (lf 73735) (lf 70927023743041) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 16107044871) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 53332555816989)) (node (node (lf 14161207443) (lf 3211543) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 11274993704) (lf 16040583343) (lf 16040583343)) (lf 8412670170696942895236) (lf 106390194929471084095537184)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 128656283091016) (lf 855785096552530086) (lf 855785096552530086)) (lf 1695823) (lf 129207851638955)) (node (node (lf 123705863954585) (lf 1187845) (lf 123705863954585) (lf 123705863954585)) (lf 9224227823600260169882) (lf 5973401623) (lf 1040505))) (node (node (node (lf 7379454313395251101828) (lf 141304358969585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 12482723857) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 3457315) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 123157382692916) (lf 132503030833321) (lf 132503030833321)) (lf 99135754527523827993837576) (lf 141302345375905)) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542185) (lf 15301640278) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 8389533797)) (node (node (lf 15235113123) (lf 13422862408) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 53332287332377) (lf 16980599019))) (node (node (node (lf 385041) (lf 9482770506746634698944) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 15704342545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 131953610063926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1663051) (lf 6778560549)) (node (node (lf 14832345237) (lf 3375473) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 136903761928345) (lf 140754468946140)))) (node (node (node (node (lf 1597587) (lf 1153061709118423230) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 125354526933016) (lf 4228243499) (lf 4228243499)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 119307280507029) (lf 3195205) (lf 119307280507029) (lf 119307280507029)) (node (lf 828761849185206420) (lf 123158187999296) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 66527500738633)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 121510330785941) (lf 140753663541424))) (node (node (node (lf 1122439) (lf 70926889590849) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 16912449543) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588483047582) (lf 68725718605853)) (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 128654135607336) (lf 62125695688745) (lf 62125695688745)) (lf 47834058006599) (lf 123710025212121)) (node (node (lf 102815008792731) (lf 3473749) (lf 102815008792731) (lf 102815008792731)) (node (lf 855784546461073558) (lf 139651399532616) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989323) (lf 1126030764498567338)) (node (node (lf 8265006124671624741008) (lf 10201636888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504365) (lf 53332287348821) (lf 1040439))) (node (node (node (lf 9887797121271134814212) (lf 141304358904001) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 117110136316053) (lf 3162407) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 136351522422836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 3440993) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 16912449622) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 8389533741)) (node (node (lf 55528088969251) (lf 1089622) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 66526963769417) (lf 17114816731))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 368683) (lf 16643981329) (lf 368683) (lf 368683)) (lf 15235326147) (lf 53332690034775)) (node (node (lf 100615985504407) (lf 3424567) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 105565599039546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 15369781412)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 131956697071716) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609772716176) (lf 16175194287)) (node (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 1117015867454455960) (lf 140754468700348)))) (node (node (node (node (lf 73733) (lf 70927023841401) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 14630469639) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117047) (lf 9224371956933029675162)) (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 1144037465621479582)) (node (node (lf 6789122479188201341064) (lf 3408201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 136352327729216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 761933) (lf 66528037642281)) (node (node (lf 53330676293663) (lf 3359103) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 119311307415701) (lf 140753663295664))) (node (node (node (lf 1122313) (lf 70926621089889) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 10200743953) (lf 101716705222821) (lf 101716705222821)) (lf 96716463925156082222497824) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 3522841) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 139649252048936) (lf 62126769446957) (lf 62126769446957)) (lf 13893181639) (lf 123710025179297)) (node (node (lf 120409073885339) (lf 3408215) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 125358553464916) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 8389533803)) (node (node (lf 1306066984232058915) (lf 12080685108) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860061) (lf 53332287348809) (lf 13872528070709319761976))) (node (node (node (lf 1286277) (lf 141304224751809) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 704529) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 7822230218758660702340) (lf 3457321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 105565330604086) (lf 12550840499) (lf 12550840499)) (lf 119310502125705) (lf 15369789635)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023577) (lf 128657491050586) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 13429788190295175299116)) (node (node (lf 55528357437477) (lf 15033475168) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 123709622493385) (lf 16846119099))) (node (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 368677) (lf 17046683665) (lf 368677) (lf 368677)) (lf 14161633475) (lf 53332690001999)) (node (node (lf 819742003801809030) (lf 3522875) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1387141674136010772) (lf 119859250413626) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129206375243971) (lf 16040878279)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 131957099724906) (lf 136902151184553) (lf 136902151184553)) (lf 14698569923) (lf 16040943823)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244527) (lf 1558297154291458122) (lf 141304358985967))))) (node (node (node (node (node (lf 1204357) (lf 141304358756543) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 12214919222) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956087) (lf 122610379350219)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 48930482233367) (lf 3408193) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (lf 129207314768067) (lf 15973761190)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405299277976) (lf 138554572243056) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531274456747122756) (lf 17114718383))) (node (node (node (lf 1220741) (lf 70927023808609) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 15301927012) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 53332555817045)) (node (node (lf 14161191059) (lf 3490067) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 105564391079976) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 53332690018337)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 7449960491)) (node (node (lf 87046200935750735069642768) (lf 1105925) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224227824150620029082) (lf 972894631594852500) (lf 1859763))) (node (node (node (lf 110512261243017) (lf 141304359002353) (lf 110512261243017) (lf 110512261243017)) (node (lf 828759099802157192) (lf 12080783412) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421881) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 3277089) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (lf 48933166964805) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 7181475885)) (node (node (lf 11476983971) (lf 12885426181) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 66526426882073) (lf 16711876792))) (node (node (node (lf 1679533) (lf 141303956250817) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 15033573472) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (lf 972888033719779464) (lf 15772442819)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297269) (lf 125359358771296) (lf 136901614297269) (lf 136901614297269)) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 125905424130211) (lf 16107044869) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 136903762026649) (lf 1711438235534327868)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 12886007872) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 121510733439131)) (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 10201251864) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 84628054252196339615170568) (lf 3522881) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398212802) (lf 66528037642341)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881811994) (lf 139654889193596) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 121510599237843) (lf 7583965233))) (node (node (node (lf 188423) (lf 70927023611969) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 16107233392) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3227927) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 106390194929471084095471648)) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552530070) (lf 131954818023496) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436465227) (lf 1126030764498763978)) (node (node (lf 123708011454617) (lf 1089553) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 52232641372183) (lf 991319))) (node (node (node (lf 237585) (lf 141304358969569) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 12483436602) (lf 58827026554915) (lf 58827026554915)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3178789) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 125356405981236) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 15704342614) (lf 35737953542169) (lf 35737953542169)) (lf 53331750412361) (lf 7584129101)) (node (node (lf 8338730055520019054755) (lf 14227767301) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 66526426865737) (lf 16980599003))) (node (node (node (lf 647185) (lf 9482770504547611443392) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 84022336846697872777953286) (lf 3473717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 1603338648727093284)) (node (node (lf 14832607389) (lf 3408241) (lf 14832607389) (lf 14832607389)) (node (lf 101717107875993) (lf 138553498501216) (lf 101717107875993) (lf 101717107875993)) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 1117015867454554312) (lf 140754468946108)))) (node (node (node (node (lf 1597603) (lf 1153061708313116862) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 14228185172) (lf 11745419427) (lf 11745419427)) (lf 140200686117051) (lf 120410684874907)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 128653061865496) (lf 4228243495) (lf 4228243495)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 846776247694688404) (lf 125357211287616) (lf 846776247694688404) (lf 846776247694688404)) (lf 663629) (lf 66527500738601)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 117112149942421) (lf 132507124760752))) (node (node (node (lf 1237127) (lf 70926889525345) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 16912539772) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 53332555767885)) (node (node (lf 29138736029715) (lf 3424537) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 131952670539816) (lf 62126769446959) (lf 62126769446959)) (lf 12027628456416746422278) (lf 141302345490653)) (node (node (lf 120407194837147) (lf 3490133) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 14227783764) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 1126029114627145898)) (node (node (lf 8265006124671490523280) (lf 11274616837) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504349) (lf 48934106603593) (lf 712759))) (node (node (node (lf 1286289) (lf 141304358772929) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 138550545711156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 6241394717) (lf 3473761) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 17046683734) (lf 66524279119897) (lf 66524279119897)) (lf 62127843418185) (lf 8389435469)) (node (node (lf 29140078338083) (lf 14630469637) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665309) (lf 53332287234073) (lf 17114816699))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387141674337476644) (lf 109963645616186) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410416455883) (lf 125909249589412)) (node (node (lf 4228128799) (lf 3506545) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 136354743648356) (lf 136901614280873) (lf 136901614280873)) (lf 14698586323) (lf 140203907735759)) (node (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808193998979228) (lf 1794139) (lf 2089087)))) (node (node (node (node (lf 172037) (lf 70927023841393) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 9224371956933029609626)) (node (node (lf 1234000593027235859) (lf 3162383) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 1144037465621381278)) (node (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091763) (lf 138551351017536) (lf 105015777091763) (lf 105015777091763)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 121510330671253) (lf 2056419))) (node (node (node (lf 40134926082057) (lf 70926621089857) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 10201735192) (lf 828759099802173604) (lf 828759099802173604)) (lf 96718788228421268288241712) (lf 68725987057693)) (node (node (lf 46731190542357) (lf 3162395) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446953) (lf 100067638165556) (lf 62126769446953) (lf 62126769446953)) (lf 13893165251) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3424599) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 7584178253)) (node (node (lf 11208532131) (lf 12214255621) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 66526963769431) (lf 141303956054201))) (node (node (node (lf 1417349) (lf 141304224686305) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 1187926) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 7822230220957683957892) (lf 3506473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 109963377180726) (lf 12148170915) (lf 12148170915)) (lf 119311039013061) (lf 15369789603)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 131956025983066) (lf 66524279021593) (lf 66524279021593)) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 55528894308389) (lf 15301640197) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 136904298930389) (lf 9372081034554964132026))) (node (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 499757) (lf 17046839422) (lf 499757) (lf 499757)) (lf 15235375299) (lf 69825498701911)) (node (node (lf 819742003734659206) (lf 3277117) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608667668) (lf 123157785346106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 16040878247)) (node (node (lf 86441664369572614550798358) (lf 3408249) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 14698569875) (lf 16040943791)) (node (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244511) (lf 1558297154291458074) (lf 141304358985951))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c07689bf020e33743e08cc90042007c44581a313b6177c4e78c8b1376317449b888711e20bd41d783c3076227bc60f89c29117008c00f801d022622cc45a888b110225144988c8b137632ec66f83af076227bc4e187d10fe218942c489cf0bbe19444ed89d70cea17fa66eccdd11b9337e1e18cba99bb26fc66e87bf19be330c00e801f022622dc441890919c231fc19789bb05c632ec1d889c299c3206c1fc84410f6627cc422842713de0ecc4e14cdd99ba337e0d18cc299bb330c4df8ccd137632ec1e18c1593de211460a4cb39966162266dc9311326254a66cc3370f8d335e3e787ec986f30dc4784cd58fb21eaa2d6c5ad13a5334e0a283ac99a3262411688e19112238246dc98311b5333e1548432999b0d9c3e342ff85fe33165d587e6820f274c0838c00993701a425386f89903107462a4107820e274c2d680ed137e038c64d83f918fe26ec64089c706da321c19989c3071632ec1a989ac97572eac4764c8187f2049c1a78cbb075e0e2c1e189c313de0b8c6404c9b93a603b44df81070b5a038c64d8337198a27cc3e18c9b10a2271c4dbc34f06b226ec4db821317ed32be31c8caf18b9332e5d58932998b1ecc4e94c9b803e007408988b71106242464d8c8b137632ec3d989f3198a332660b89c6990f104c6434cc784261c1a662c127075e269c4e183b1191626ea4d3c2e3084e269a64dcc9b1987271c4288c149937206c09384410f6627cc42289ef19360ecc21389c299831bbc4af88d8997f151c3cd4cbd8772308261cc213187132ee010801f003a044c17a8cb9994a22d265bc2a9011132d619b87c2996724cc3598cb191062552657c9370fce221c4cc4cad86ce1f12655cca5120d32a662e89ce994f0dd43e24ca5932623aa4afc99312bd22ee4ad88ba994716cc3e04ca1894a1bda64fc883130122fe4c588be993b26044c1890899370ebc1e183b31376270c60dc2dd134f1f5c1d3410781c6041408389d301da269c60d4c7585c60f4c1d34c1b938e26fc63a8c911835326663589b69837276c4e389bf024e008400f87af13d60db463f832f13761e8c3d482e31836270c64b89ef07720bec4768883132a1f0c40d88670fce279c312862b0e7a275c4f185070c41325e42e87c2992b0b8c3eb832f1927116c1d34c75938e26fc0cb8c751923107460a4c75938e26fc010801f0f5e27ac1b6886918fe118c4dd83af18ea0bd2647c3090de932361ec83a6990f0b8c1974c73861e1be24d3cc730346276c4e980ed137e041c0828021003e321c4f589a713de237464589bb18ea0f0c17a4c8b86ce1f0a46ecc8b13b5221646e843f110a242a645c84f1829269e4d38c14935b084c4db49a790b626b44d3842d085e1f2c044869119131e144084c878f5e274a642c7a10fd9320e253806898e7274c0718105020e03b44df81a313b631cc60a4c818fa20e9a63fc2db06ce0cba63ec3b30fcd31ee44288dc98f3196c63bc7cb10921fb2639c0210f5e27ac4278c730f461f2c3eb832f13de270c1b389bb17de31d64788887126e317460e89ce98e7213c4d689a7102a204c34886930f0e0222638c7d107a61fba637c7cb18db212c3f74c6b86fa1f0a634c3690665319e3b8881298cb198c3f64c6392fe31864c9899098bf21a43e04c5d8046007c2c64c5b909e1f0262cc3750f85315e3e7861c98ab0b6c1b0832e98a70da4628c41d0665313e1ec87ee989b1b64625c1f30de931263af8706987f1f2c61f4c458aee3112623c85d0fdd3116323861c91e722244794c4386fa0b441224c4187ba1fca61fc771102130f61f280689877264c47582fa98730b6c1b18330986f163461ac887126d30ce42e87c4986316344b1c96312ea24d2617c2fb185b24dc615c95b11e130a64c98930984f0ddc3e34c25979223ba4cec99f1339308e4c0898312e1308631587e6983f1f443f74c1d8bbe1f0260dc9a700360b9c17280189833217460bc36d0f8530563d989f291ef222c47b4c138ee21c2a608c84b0fd9303e010801f05f530361b687c4981712942754c0991be248e4438922980f1f343f74c058bc61f02601c7cb0fd930063d789ea97ff0dd45fec8670f852fee36c8b9897f31dc43cd4bf785b60d9c1984bf590ca1f025f9c7cb10962fc61f187ee97df0ee417b4bed8a5201a25f5c4910ddd2fa60b7866d0a461cda5f3c84f0bd61f125f2c5230fd92f762a38bdc97c71e1c2a3808897c3099c39c4bdf8ed21ce25eec2ad01112f6e426881097b31b9400c4bd78f520e6c30e4bd58dbe1eaa5e9c777108e20425e8ca9301822b325e7c0b50b152f360b783a69797051430e4bc9910a258a5e3c72910252f1637087aa977300140f08bb8978715fc2be80189783195403448a185d20bac00c4895914221e602a887911292efe39d8b6890e721cc0024bbd8dce141c39b4bbb800a2ee602a88731316224a5dbc5050d2a18625dac7a717492ece2488b28897312e45d8c50109012ebe4508074975b1d345b54bab910626525d4c47508e21cba5d3c20d0e112e9610987089747074437c4ba1893e1be25cfc1ed05c20c1c00c849f0b4d2e760f283149737172c5ccc4a50de52e5e1a88adc972b2e545a585d516492e562df85c316512e4e5c88add06a22afa5c8c33f068a2b0a2e5cb910b962cdc2df8b3a8b97172c2dc8b4a97232d0c5a985b516d9) (q (ReplayFast.packedGroup 6 0x370e1d78d1d1b7629ec31287e69b83214404b8095083a0db42334dbf87721f9a6a5cd4b14bd36f63db8a5e9a3b297c691881b1b7629ec3028099012e36e42ef8a67106e34726ddc60500f601dc328865b0d3536e640d87c08d43181403d80770d3e191c3504db7933623cc17b4db585ba0e9a6d9c0d5024936c639e8a6e9b5f1d345354dad878636ae3568da98fce369e63089529b4b1f043e3836d10d9368e1f687ee8bab20f42ad85d50d51368646d89549b3f033c18b4d9d8b9a366e0d186ac9b27030417d4d8f8b9236262ad86a891eb260c47a4cb183be0bdc6128bea910f1b84397460594be35ec02d80570c0a19c4346866e8c0b32c452f8d930c0a348c31288871a4f21143e1488794be366c52d8a5f147e17c46c783371a4e030449b888711e21edc17c8a4b06da0b8c6c446058c0a36743d58a5f178a1b646a78a6a97b327dc4d886e317b132c652f86b51961367603d807700b6015c304866f0f961a826c9ca5f1963364c6914981996226026c9cd851b25366e1b98d4c9b3300fc0ef8c009b2f077c3774d95857e08ba6c9c07b00ee016c02b869f0ce2364642287c09b0b1adc3e0460580f601dc02d80570f42181433786a10cd221246c287ee9b13294c1d88a4e9b0b181402d80570cd21ad4337807700f61a844248a5b14be18946c28a3f1b120ebc6c38d8f948e36363d787b714ee0d9c5254d878b7603042c58c2d1b0d362e03b8057016205226c4c7c51a45361e19b82f89b0b297c04a809300ee27dc6c38d85023e049405680ff06e6348a6c3ca5f183e348a6c2c0571362029c06f4d83884e353268ac7d300f601e402c881310221fbc3f68d83072a09a40e581cd1a2a1cba6c1c07b00b61cd4398860708fe14226c0c68d0da535fe24885869afb0dc461e4d7b8f6629fa6bcc57f028d35de1b883309aeb179c6b9cd1f14ed35c61bb87c29adf08643864d6d84321c224d6c1a3135935ae42c8d698f5a29da6b3c50b0c4535963e588470fdd243e3e588470fd92226444890e9ac71f5c4094d61812e02543db87b3149629fc20e885108cd357e1b382db062135763e786a09ab718ec2c54d598c4a120c2d44d57816a16326aaca6f0e861cec53d8d4914e5354e42c87c29aa30c143f94d4f94de1cec6a58a729a9b1edc5254d4b8f6634bc53f4d498132025c42c879c9a8f1f2c6a2c8450fd9350e32887ec90ef263443b4d418346111244ac89500e909ee13d8277088934fe060858c9a7b0ec42204d3b86a20ec417b4d359a6a29ba449c89300a934e604c80970f3934de3d88a4a9a6b1cec5394d338fce265444188ed05f134c639e8a729a5f026404b8d2d8ee21e5a695c41d1a53084c6814d179a2e29ba693c5b30bda28fc692c0c10b15348e3d78a7690eb0fe41d2487390ea21ca690c7ad14fd347e3d78a5e9a3b1e745394d1b878620d43f34d1981820be268bc74314d534563d5847d19fe18343f64d13849a094c2ff85fd025204b427984ef1775344641684010ff5343e06081df06a60bea493c98b124d0fc62388521095d0fbe1f8806307dd34360df83270629342e2bb861c98cb21843f78c6507cd30f6109824487cf0f9c61e4d098a4a1bca683c7751a0b085c3834d0386d20cb2680cd010cbe1fb2680c7ed0fde198461e4cff97ca142267ec811102a10845ee4cfb8a5212a267ccb250bd22d2a67bc529095d339e6738cf715521c4c5954cf78e3e1c445594cf58eea1e6a679cb350e322dea673cce716e933c6014802b139a1c644f08cef8db21bda676c3e70fe133ae3f687ef07ca2f02674c353007e044a673cb2f0e322ada5e0c657178133963bb85630f35338e20e87cb102933861f1831299bf12f43824cdd8f4a169a66cc7710e0933263b887929987126437b4cbb8f3a0a843c94caf83ce32a636f86f499331e9437a492192ea2482648c6d90de5305633a86ac93df127c37949cf83da1bd24e3c7710e0d24c6614897e8b5f0a2c03442ff84021c1a082c9eb05fe041465a45ad84020cc2082c2ff13d616b440d8337020a26cc2d789c710d22174428886713b627bc4f989e713a619fc49887c68b5f206c19b81051366274c3e385b30bce17ac4e789db182a0f0c65745ad93d60bfc19b89bb0f8e16cc2d742ff93d60bfc2d64c5d875e1fba2d6c105136616b44dd89d318ba04144d98021003e1f2461785b30bce32a246ec76b17b50bfe4f589d311ba0bfc66149318b6624c217fc81b0b5a26ec08289b31922179c4e782ff182932463e38105136631761b987b7137d0bfe1e186390042007c17f493f930624fa5f3c3790f8524ee4cf893a9263179c2f689cf1396317431c855b126632c435445ad820a26cc1bc87c30b5a16be4e9881b020a26cc1bc8023003a1ecc4f98be7108a21344ed89ef13ce1f1c2f385ed139e272c62e86390ab624c4440891d12a6132c2d786a8983f0de43e24c01857e08c2480c8a512d62402082c9d3020a30024dbc6db0de9222e32d87ec820f0b741e68310820b274c07689bf0b5a038c0838105111626dc4e38c1f13760d4c64c4c1f81c6274c07689bf020e26dc4e38c9118fd23ae1dc838e91170cdc010801f1036336444589bb069e271c434885d10a2219c64389db13de27cc4f389c30cfe0ee465782fd139e23ac2f188811396254c4d6c55b0d61222e5fb8cc306b226b2083c5ad01c6) (ReplayFast.packedGroup 6 0x19c1f64e09832610ca703c84d0f8138162da85869c070c54188816b01b5380620d80f5065d37fe3ea87dd161537f65b287d715f937ee58183b3163137e601586f69bef20ec6564df583ce1bd265bc039196d37ce3bc8df18852204a6f7c0270056169a6f6c5c91afd37ae0ef89638922258a6f4c42f1029379e14f87949bcb0a7c3cc4de3946602223f4c015002e1fa26f0c61d0c3e11f4285489f9316227a6efc4710a1537765b085e3164d376e013802b0b51376602b8d72916301d407788a512d622c24b1c58712c61bba6ebc427066937561cf81469ba721145cf4937861a1bda02bc66f126e1f642c780571a6221146d84d319af6297a350c2670e6d015e69889370dc219bc3ec8a5f0b1e015c02d86710aee1eac6ea8dd30bc61f1c3508d7a9ba71b844fb807b0982374c3824dd58fb2141c31183a11b8d374e3bd8d7a8d4319bc49b87d90dc2015c02d8d310ce215dc3d5858f00f201dc3bd881110321a84428831f0861302e2f18c0a9a6324dc33787d914be163c6988d7a9ba3332c2c34933930624ca6a7c5070e5d34c64278db0926f24dc52f87c11a62353a6c6c2e30f55353e53789371b1a297c6c587c0926f24dc36c8a6b1a9e297a49bca5f1ba224dc698c84d1af524de49b8a7b1a6229ba6e8c93714de34e46c6ca730e7a29ea4b0c98312c124de6a48a5f1b16297c3e18d8d0cde1f3c69a8a6b0f8616cc52387ef066e19bc3288a5b0c4a0ebc37986f5090607442c3893712b623c417b48b7930622da6e6c8670f81247e4c1891e9b971b6c379472d8e5a0eb26e3c07700ae370e05781469b771b646d74db18ef620426d7c2db0f5535a66b48a7e8cdf19bc6b94c3f908e30fa3f4c2ed0f5519be3f4866f0f811fa652f87e91b1721146bd4d898b7a36223f4ca7b0fd229ac6c1c74d14e6026404b87430f2e1da45374d75841a1c1a6b5c7db04d21cca6a6c6db0fb61eaa6a5c5db0f791fa62c780990cde025402b805b0fd219b436a8d3794be1ebc3d98a77109e29fa656c3c30fcd1fa63f48d72981702640498c0a973f1f2c40848a192ea25ca3f4c8a10cde016402b89b113ee016c3e387c10fd2216c3348c910b261b6438386f50f5608d40e48b9f03ed13262ad84c898570b743d548a18cde01e402c8057136227dc03d805b18561b6468f8a771a6e1f3437986f50f8232b442d8669093e164c28487ab0e6e22841344d3780f201ec6c88788926324c42c34d1d90921b52671c2e10f5532b603d805b002e070428487369857026404b87710f3a35ac53f466f8cde297a5ecc6d903e61bda5e3c58b178724dc61582f89323120c2c349598ee21dec69a466f9af61ebc53b8d4d12b21b0c02d80570f5e29dc2ef866f0f96163c40a85eb147e296c4c88d83149d160600980170b01264652987cb0b1e20542d9807900ee18941c484311322162c49b895b11e2322c523834f07620be24c8c0c11303322c52348a3914601d24acca6300ae016c334866d1aea299c2c78625147e347c53b8a5f0cea35ec3e58845102220543b88a731a4e297c4ac8d4d14a5256619b85e314ae156c1fc8a5f0b66068c42186ab0f6e2564525895b084e0d9c4868a4f1a7a291a441c7b314bd22060d188410d5a26043de472b9096338a35bc95b12b11a8635b84271496016c02b872b0cda213c350472b94f61adc40287d71102214c539872b14f627dc4d888830c1a2f0c5f08db09107163c4fb89b10f5622841cf86230a0e36c2440ca7b0d6e109c525841714a60fe43eb881b0b1e18944fb805b00ae26c453386710aee2f1c3d588a105ba0e7c523862307860ce423887e7132226544408883120e23b422082f9034602d451f85a70bce1a825e3c6b7084e292c40287d70b1e2f1c5ed86a0978f29ec539872b9b5e36c2394c015028a359a35bc7d70b1e016c02b86b70e562114426884f14f629cc40c866d0ce236c42bb858f13ee26c43948bc707491ca64fb89b10e521eac5e3c3a111411cae35b87d70b1e01e403b805900ae206439583a5074e2f1c0a48d8b002637443d54bc78c1e05145ec87aa8e5729dc1718d3687431ea4283862307422ef235bc7d70b1e27dc02d805900ae26c43f58a7b0d6e1e9c3d488a105ba0e6c1fb885510ae29cc336862308e21d343798a6a8d6f1adc4278d728d6f1fac3eb858f00f6016c02b86710cda15dc40c87ab17b200540a28623075a1cac28546a18f6229da302c77110e1163e312807713ee19cc3028a5f0d4234746a58a731a3e29dc6e38a531b7a292c5e3836705b6373451f858f0d6e201c5338c7f0b82372c07c8953019e220418989911b85163e6de8a4b178e0b6c68f8a7706ce371c35086051b7601ec03c807700b2015c65685df0b36163c34d8313062a1f5430583f30f56109c6b181c5075a3746394826a978f36f45258dc70d4236ec03b805b00b2015c1fb8dd1149e269c17184270c1605246c5866d00261adc3eb807900b21eac1d28bc704d537466dd8a7b1b8e294c6de8a4b1a3e29dc3028d4b14e6347452f86730c4a31f44c8888112a6374453385df1b0937466e886a90d5a156c0d18a57147e178c6e74dd18b66170451f8dcf86e61f1a6e6c09501260de42f38db29b97025404986a90d5a156c0d18a57147e178c1bc8db29b931e9c3974daf8db636ba6e3ca5f0d42347c53b8d4d9b8235326e2c6d90de9))) (q (ReplayFast.packedGroup 6 0x15142744ed184ce38ca767c5590aa62252766c4df0f2d3b2e488874312b53b2606b83e106253b1e575874315d13b160c681489d870d7c01f82309d832dc43158b649d7f0a9c15581ce9d7b085c3864ebb84ce1cc275cc5410e5d3ade38b88809d6b14ec2b94eb396d218ac5ae4eb18802103456e4eaf97061d0c5bd4ead8f6a2b6a74bce9716fa1d0c5ba4df9805237e2755c0830d3d3aa6014802706293a9e374869d85be1eaa34cc69d010a1a62752c08100fa1a7a751c5790dce1eaa750c19101f13a7e25084e29d3b125c2714a2b98ea28aa74dc6e30e09024e389871d16ed0136049804c9d333a64551834315013a661ac834115093a5e39e874d16e53a56003800905d93a4e3a68b769d232a440768ae49d1f18ac5a54c7598ea2d2c2e38a929d13169c0b685a09a030b842bd87aa991b0a043984c758b7e17645474a3b92f616fc4ec4a3791f218ac4bd4a1780260b8450b4a339b7e28be3a68ace94572db45a985c11535289e01480270631288e01d80390e1927de0e089f6943f077c5f74a1b8c0e1cba50bc0cf14270c54189828b03f1283e1a68a0b83be0bda503c3fb068210fa501c507090127fe2f187c693f7068c1ac844493ef0a0c0fb486390c63402394c7dd0e5127c63e78e88803327a400c49d993aa27da4cfc9d1133d264e4e48992931727044c5498393e2260a4bdc9dd12f525d64f6897492d727d44b5495b93ca256a4a5c9cd1295251e4de8946928b26d44a2491193c22442481c9b9120523f64e288fc91f3276447c49b18fa232324d5c41318e902264d8808891c726c44714035804a00d2026c0250099012601280488097009402540438116010a020c08b008101160458044808700b40214041805a0102022c02d008902264d5808880230044044400f801e0222006c00d01110066517801893ef286c00c499f942e00624c9ca0f0031262e5038018930728dc00c497b944600624baca33003125ae51d801892b728ac00c494b942600624a3ca03003125164fd80189223289c00c490393fe006247eca0b003123e650f801891c727dc00c407f80fe006203ec07d003100ee01d8018807300e400c4035806a0062040c081003100de01b801880ab240c02a40059206001203ac96b00e921fe4b5887e90fb25ac43e487b92f621ea468c97b11a122be4bd88ae915325ec454489192f6224246ac98b11c523364c588d49133260c44c489d93262272465c993128d23264c988f89187267c4a248bd922223f2453c9111179027e4ad809e914b256c4a541bd92ea23340de489d919206f244cc8cb037905fe461817e813f229c04f4075914a01d202ac89d00a9225e44b805490ff226402a400590fe001243ec87d000921ee43d800497c31ba43ed8be099631c646584e8d8dc627ba350c7db0d413a2e37186f29c2700ec70947298afe1ca267ec03b19f93a264308cea9cbb1b6c72e43a18fb20e82686c2e51a1934564228d14992b109c64a4e878fa21fc2742c3811c95384601d8e109c2b0b9470a4e0186d63802646c2dd1919341e3728d0698eb1f4463a4be380762f8a160c08f05812f7e3708bde834b02340d241a7811a069a062c01f0189078e01081e281e300bc07840ef805e03ba103c031040d12de01984b6892b008c24a4bd38f962f4a5dbc7d9176d3a0e3728ba6808700740214041803a01022afc0910abd1576048855c808b00740224bd78f462f5a740c7d3178931c642e8c709cff0dd408348dd8fa6237267dc02b19f533de0158cf68ae702642b944c180761302256c02b0959013601a804c8aeb02642ba456d813215b22b8c0990ae115be04c856e81b3009c06c40dd804e037206dc02701b50b5604b82d485a7025c16942d9812e0b620dac0950369012601a8048836f02540db404b806a012a0d8c09503612f7601d8bdc81f300dc07c40fd806e03f207dc03701f5087601c821c81ff00dc07f44a9805612a2070c02701c10b5e04b82d683ff00a40ff41b3812a06ca5dec7d9177912be01584ae895700ac25544b1805612c20fec02903f907e601481f883f700a40fd41f7805207da06fc02701bd377e2908dde9bfb37fc6fe43f180560fc273ec1a3069e110273dc16f0ce239e603383f69cef14143974e758a9239ce29d879a9ce31e5429e879c9cdf1414370877d0e5d39b6370870c9cd711bc3844e69808e0492733c20109661c22732c1f1048d398e2518cee9cc30bdc476c98311d9397e0ae84629cbb1cbc72dc5210de539660c683a69caf097c1d2489f913e01d272ac691102d394e31f83c90fcd253e0e083a4913701544a7889a9ca318ac59c4e4f8f6e2cda364c6c90f3925ce4b9897512ad2406480807490ef21dc002498d816a0be248ac929131a2452726c7b715c1392e2f687c881bf028c0af80de9c93011c08e4e478392071c1d24e4589aa1bca721c743167d39062b3879c9c7f099c1d24e3d89321bca71dc2e31c5538e616887949c6f1cf459f4e2f968238bc5a24e3589461bca719c7db0e6138c637087309c5f1d3459e4e2d8fb21cc2715c213065938a6206838e9c4f3884712c7b51c471edc5ab4e2195c6387e3d98af29c3b2b6c70dc7b715f538663d78e178f622b8a70ac219066935b63728d6c9c27130429c85470f2d38462128bdc9c1f0a9c1354e0d8cca198c03446618cbe19840344e0b80ca) (q (ReplayFast.packedGroup 6 0x20646ea8622a0ef1dec3b88e96a0cf27744ea87a90f4e00ac0058009000e00a46ed89d10b6a419c4c1907520fe264c83b836d0012001c00587c310ce42063a68018a0ff0b8c4e28009000e002c16d894713a218e441d8c7d132a24cc2c38f3f136a0dcc83d89e109223f444a54c2d985a161a83ec49309162eea83dc7a71bf141e63a689e0a0ef1be44f0507593aa41ce3db89c0a0e30dd4513506f8f662752833c9d520ce41b63d989f4a0d71df46e450698a821882833c7a31a890c0674a83011a4d41960c58430a0c719a43f650619086362282fc37920bb0354189505b87d20fac0344bed8fde1fb41f483eb17d916be3f787ed0dea05bc2d750598b7634fa82bc5bb01822f0c2c650558ad613a2829c3a7050a0eb2828c2bf0e3a1e42827c36706ca28aa826c7d7084e0e924bdca67001e00344bd4bb983b22ee27a8c6e11ea1412e1b3832ca0930ee43188bc6a08f1b8c372895a82fb05f45d7504584260dc41215043816e0be2820c867182d320e2d285a702de320a6e4c7a31b9140fe0078011006d40f60d78124a0771da4383503983a22fba81bc027005616aa81ac5db0b8a2d4a819c5df181940c614386f4a05f129c379502d8122022c2688a54a05706bc1b58124a0530b3c3cc4273837609cc12a4f898e1e2aca4d9cf2317dd041600f801d020a303c7c489b2a04f21a4606502585120b52811c73d16fd22f645e899aa0430d3c68c501f8e762aca80ec5770c8e169280dc73b169d406629f84c0a02f1f3444550158bd21f02809c091011e1e42808cf7103be29a236ac64b19ad163e2c786d4a01f009c01589d10cb616aa2c7c0950132163c36b46d5812a026436a492d80aa24b2806c6030bfa04b4094862f1775402e3e68862a0131cec5bb50078c5e161a802c355069a2c72801c5dd0c8e15dc7c2500186b23e8a79dc7551e761d4c4494f3b8c7e0ef43f3419b8ab6175c7a08f3b0d6218fc0cd4fff8db62e627fec3590346110a7e0c6e10f9a3f043984ffb88e23fe629084aa9fef3ea42d44ff58e9a2dea7c8cf911b7d33762f184a519ba1bda7f9c891112d3fc62418cee9fdf11147f6c88912b93fae0d0815b0d593fa632887f29fcf15dc32885a49fcb1f343f94fe38e9a2d9a7f0cbab1b7d3f7e1a98d189fbb15dc76c4fdb8e9a2a527ecc62b1faf36fc7eacda70d513b3e0488ece9fa71d345954f77869e3dda7e8c5ed0f8d3f3e17382e513253f3646189509f971004790c3b11e41066e0cd88949f9314e42b84fc78bc63e127d6cfad0c313f1637c8fc393ee1cda7e0c9f70de93efe2bf82e70f553ef60e88dc49f6318b47d84fbb8e762dfa7dcc4011f6f0ec473e4fb585ca3ece37487aa9f6304a42ff4faf831a02ca7d6c18d0c4101d60d28075118d3eae10d870c9f53057c05180d89f4f23244834f09806600b47848a108a9f153c1c64fa5916e25522a7c2491c590eee43089e884eb0eec13a838c896b153c25a84ce9f4710047ce4fa1819a05c27cfc51f0ad93e761d981a30881291e523800d0022003c4a34e518c723942788c5b31e213e6e2a784b509953e66322887f12993e5e00789029f2b02740624f93801e25d27c8c9990d6e1ab279dc63d1e753e3e2a786b09f1b179c5474f8b8f4e1c1a7c4c8f11176043a7c3c6e10e0d3e1625285a09f07074c5dd4f81893e16827bfc5390f2521de05d858a8913227c5d78893091221da7becb6b0ec22da27bdc4830ded228e44f8baf114621ec4498f4b09113de60e382689eef0ec47b44f7596420fec5794f7385ca0b9c4b54f718116023c11844898912161a7b7cb750ec22dca7b6c4910b1133b63e7865719d93dae2f687c09ed3030473e8cab05f13d9e374825d1c593d961d8819d08813d8e1db8f6181860be27afc7cf19d53d76008800d00713d6e4fb87309eb31b6c37c4f57807e13427aac7d90e5d350e3e78d429ea715046ef4f518ed21c127a7c4830b193d362418ba29e9718ec31b88789e930d5479a4f47892224cc2c34f45818230bc79f4f438e322faa7a0c55b0bae1aa279fc5cd1a4922be0608a8081e3044445188af01e13cf639d8b5e898f068c08844c5898e13143544f3b8aaa1aa279cc4830de53cde684856c9e6b0ed4799c1db05ed3cc615f89fa9e5f1f347978e0d0fd93cbe36d87cd0fde0a2c14286f90e621cdc24f854319fd252666d858691f723ec4a48d1307193cb624181d119dd3cae0b786689e530874793c1bf0de93c967928b3b0b6e2ca2792c5b50b7a2c8a791c1d10de93c8615f834d087d3c7e2a384c09e3b1edc5764f1b8db21c1278cc5390ad93c5e15a87909e2b1e9c1974f1393da29dc7828b7e9e231f141b6837315113c3e2f38f0d86e61f12785c12d17753c262ad84ce9e0f024404686b09e0b1f34775866307ce1fba781cb67169a19d45ad4a6394c60044006800f11f1001624a8005122d3c061bf87c49dff1cec5c34efd968e3bee3d98b369df31ecc5a44ef796f63bd63d98b4c9de70dcc3e14ef197ca120429487ec9ddf18943f64eed834a21fc4634eeb8f9a1fb2774c7cb16a93b9e565867515913b9659d8b390cea2cda771c77b169d3b86354854d0f253b7e76f834906aa2afa76fcaa1067e2a8a76ec3b1141d3b6676c8edb16b21a1c5a54edb8cf219fc5a44ed996e22d5c33a8b649daf096439a4ed596da18ac5b04ed38a76) (ReplayFast.packedGroup 6 0x274408b89dd0012001c0059113128e0f0c6d1d0fd13c243343e441178012001c0059113128e41d487e89e121f2274401380250d4641bc4fa911f136a44542f6811713aa273408e849101ea368c4c186391c0a24cc4ca874d1b7e27a447e884d211a44aa6d1d11300be017442287cb1b46211483a842720c5447e83789f50012001c0059113128e41d487c89d1139242441808101223e0cbc8538983108a1f2c7508814a23f41d41fc84271eee271288ac05d004e009483b431f863e260a87cd11f0016001c00491270d8e251488989471392425487c8d27130543e64ee89d520ea43f44f0800b0012001c3f083c3146e43642f189cd222a43e46df874313d223f44ad884d0ed644ae2138d62a22b068c4cc899b0d6e222473e86ad0d660fe42ad9115109a27a284ac5df109e1f12044d0fd13c241d4217842d0fa6022484a878110221d3442989e8a253102c44a51278016001c004909ea24b1f2c4238814a247424487e89e120ea0c043de87171c5626e208bd0750602017408b81b3030a0cba68dcd1b1305448683a8c0d10ba4362363d07500ba009c0128f0f0bce0494091903703061b1c86c885d03654246848911fa0de27d2848c009000e002c19b909113da444c4a3911f13920d3488889b8a23f0cdc84889ed223b21443e1511b8a92022288cc6390b0d41ce4269072a22f1e7c38251158016002400386730cea20543ea88f8a2270c047545111a0ea00940149044a21f41d418087ad13ea1074715510d8c321524397510b853e0b5a884c42d085e0222883c81b20ea0c040058009000e20fc412883d132627d44ee87cb0e56107484a869310260aac196833506d603e2882c00b0012001c2d99105007e252c2f485e313ba27440d180c10219441608781110182068c86589dca2071f2c4095101a0ea0c04013802921ff0d9c18a507390a241ca87ec02b005233ba87dcc61120d157e42a841d10250a5e14b855e837306e417b455f852210fa298c5310abd1e3e3c784449bf337e400c50f9801600240038df98e7a1d346fc895b0db6278284ac691212943de31887e6a1eb21643e050f38c62162a878c2bf0ab61e42831c7d71ac6205485c87d700ba018434b90629e670efc7994277877e0bdc13b843ea1df1f2c42287eea1db20ec31c8dbea1d709941d64ff39fe60102874c7c113d9439e4838c61195943961568434a1c7099421483ac8dab216c36a50e18786208c21f4f8383b63e0a7b0c3c11ec134f619c83fb1a79426e01580252135429e1e180c10c7217345e34a3793ba002c0048007214e28da33ec67d1f1d437e15383ac978703042dd8bc31a49437666b88f89edb17447b650db90b61f0286cc05d0056009c03085a7206e15dc33650d790ce1f227a1c1df1e85435604e812ea1a700ac01390d18ca2433e2bb85a891ff21fc47f500f800e002c004899f0bc2403a866c00b0012001c2f585e913aa25144e6849120ad432e0058009000e267c2ef900ea07b009c012903ca19317ac81e50a7801600240038639214e15dc4cf50c78e7a0062862c7a11021430e2da89d4a1830dfc3e150bf8d26205285ec0c1209142ee003800b00121f4c4f287cb13061e7c01580290df21d0c4f050b98f0e1e1404450b7882e0f4c1d250b585420b527b2c3ff1ec942ce33a8d88a16321245cf4399873209a2857c68d1029418633a9060a15b0efc17b50ab8a0a0222854c2650e61429e0058009000e189431c8ddb133d42964ba87af13b1428e10d8706a1431eb44fa4301800e002c0048301213f42444ba509d883a319a84dc56b09d542663488bd2a12f1de43bb90958d260222849c7af12e942463d789d4a11f1eb44ba508d8ef21ddc044508790d2329a83dc70520f31c243ba821ca0e7017c01280290486091c14e82d693830e043e24393857e08a218fc00b0012001c43290808603002c004800713aa0c0418f89831382421c4e89073128e41e44a285bb018241ec4f0908d13d221943e087c30bd2273424890570b1a0f0c49c899311e60df41c982faa11b0024003800b063e1d344c15079860217ac3e08009000e002c18f898306021e9c43280191bf337e483c507393aa0b6c839508b857e281a843c7a9144f177c6f749c1800e0024005831f0602017c02e8337210e26f416e82db144e27041f98869194e17ac4a283471ae226e2843c3370602421c4da90898bd61f1a843c0070012002c180833d069e262c4c9908590d2305a18fc3010f46216c3f6830113aa216c84287c10d6a1e8c0058009000e1edc3d9898b13ea0c7c40a50858602420e42d87c2a0ef04940918183036541c639d801886032754180906c9f9300ac012806109ce3f2427550678b6a37560d18d2519b61ab21c9c1df12050c064ea907720ce001c004800b1baa260c18088450f461ea402e80610726204c2a4878701121a5c3348def0bc6130483887c30f4e3a5619087088727001c004800b1baa260c180880f1d2a064c3d38393010e151421883290e190e4e3d3808905521c1a180c8450f46374c40a82ad07261e14044842f06010e4e3d18845102a0e4c3f750718f462114180c3010fdd3a5620b841d1d2a0c04838507f882e214440a4dd5a0ce017403087e10cda1ea43388def0bc641ec4ea8dd520d941de17190729bab1e8c3d487a700ba002c00390770e0a130404286950a7e)))) (q (q (ReplayFast.packedGroup 6 0x123c1a7834d136a26e42f58240891f0024003800b0036260c18f89c9106a27b48898947103620ec4ee882313ea0f0c84a8da313a10eee2f490d6863f001c004800b0602424c00d881b182e41d2180c00b0012001c4ec42bb869a32c2120c01b103641d41b887c8822f002c004800713b2002c0048007057625d408b89b5003616e451d899f201e260c41a8831132609044f442bb822e26d42d9801b10363c3483a41178b66006c40d90e9000e002400585c713b1017643490328037006c0058009000e017408b89750b72276208bc05d0036430c4ee801b0b66045c87e89e10016002400387c510b60c7a08bc05d003641d40058009000e0dcc4a285bb13b1017600d8007001600244cf811700ba260c2d990fd13c21d344f4909b139a2fd44ba85c313b1090608b907500160024003886b206625d42e389b506d6178208bc05d0b66436202ec5b3206e002c00480070cb628ec4ea811700ba27b20c0cfe117dd045e2d9800b0012001c51d912113d901762d9907513ba17044da8373222900ae3ed86e10efe42a200dc0070016002483a8117003626d41b9909e804f1dec4094025908e204a00dc00b0012001c08b9075003626f41b3909e803743f44f0800b0012001c51b899f0036009401389c900561d1c4f24027a1fa27840f09075022e42440058009000e0db41b4897512061c5c3de897f130a329463d8f4911fa009c3ac8982804f41d4209830100ba001c86983d3135605240c48181066a080411482b105760eec2324025822e424487e89e120ea002c0048007193e00944c9836d06d225d448187170f79009647690fd13c2006c0f090912159006e003800b001228dc4cf9091187631b44c1802512c222dc46d891f214a001c0058009133e43f44f091112196240c4ee801b00321c4c6cc894b0bc63f2200dc1a321fa27840058009000e444448181df13aa26bc4d4801b21ea178c88289cd19e203ac01f8ce91b2e12d41168231017a123c1488894804b001c0058009146e267c61d8c6d1306434c47c90fd13c2255401589e50e7627a401290cb10b227544ee81a30cea1ab43128c851a350096015800b0012001c01383af0762009447e402b9212001c0058009146e267c636898320ea0c044ea8241120200ac19a83f91cfa277486590928057001c004800b020228dc4cf8c6d130610e4177811720ea017c109821b070e0b4c01589e90ed221643ca4901800e002c0048a37133e040463689830f9a1b844ea90d300c203e404285090f5e27b401589e90ed21cba120c0070016002451b899f18da260c4ea8955075e09048494875831203e2120c007001600244cf87cd13aa434c47c81172196277433a81a30d5a189481b87bf0fe1009600380090016040451b899f18da260c3e889951212434c21c82ef20ea045c180805d12ea0e1c109890113ba068c01287ef10de109c4d38335005306240a44025a0ea084c848830100be0094004802904820ac4163844304d621d2480c9010fe500ae0058009000e444486589031e622772013c9951212001c0058009146e267c0808c6d130610e41779075022e42440158027004a00a44ba838704260904158844503462774480885f190a16a2636c43918d93aa638787bc98db1f8487e89e120ea002c00480070e9a1d0c4f4895b0ed21b8466386e10ed241d402f800b1ea21c1c10d82d30f2e384c26c856b21b130ee003800b001243f44f09075022e42444c9836d06d225d4481871703be1ef44bf8ca505ee0ebc0058009000e045c83a899306da25d461d8983214242ec6364c3ba122002c0048007022e41d41b6897521fa27841b489030e2e1ef44bf88cb194a287c47e8413000e002c00490fd13c2287c47e83af06021f943a687431d5227a44ad83a7074a1da4370812704ca1cbc276860111f2050c8554a37a1fa278408b909120ea002c0048007146e264c1b6836912ea240c38b87bd12fe32946874a37818243f44f0909120de077c61780c1146e1632618c49118623d0a51bd0fd13c241bc21c811705de040410f8387001600240038491129634943128c3b0bd21efc4ee8a370c4e43744c14c3b818243f44f0909120de077c21c811705de040410f83870016001c0048491129630ec4b788d900560094275854d211e27a42b589dd214e43d44c1508fa1fa27840ef90910016002400382bf0e261cec3c8822912b61d7c1008f86a0e7216c80a506f9372002c004800720ea045c1b890a49a3700ac01386250b5124060058009000e189432d8d1a882324042084ea9a1fa27840058009000e287c3a188fd0fb6256a4e2c3c9017a0bd208bc117212243f44f090750602002c0048007211e41bc4fa841d065e41cc481911d12ea448c4bf8ca521f242e43eb8ea9138a287c4a350b9902620540c890b8a1f343f44f0800b0012001c42a9080a0e7045c83789f521f227b48398c6aa1f3443c08b508f822e002c0048007130640f44fa8c97211d40f683a8301083a1cac81e8191065d40f683a8301083a1cac42587cb065a204c155911a8bc3178481e50cd8562384a6cbd0fd1b2e2782243c4870ddd42368849074822f002c004800713b2002c0048007022e424a2d6c0e30b59418e2b287929bf3068c086411780160024003811713ba37e484189829bf3045c4ee8009000e002c83188651bf1418e84889c921f2) (q (ReplayFast.packedGroup 6 0x1eaa84bc1c9043931261008c48a127219c7804883910635ca848c4771b9123fe0e081f8879723fc1e54d838bca169269acca505ed16fe04a8a670b7e297a697c76b0fa621544acc4171025220e4418a7f1a5e256268ac7d5102125664ac8d35110629fc6c18d1514f52566441895914fd423e00b84c0a11b10746815075875e0c4a825c5d9107a3aa26dec36d149736f45254f8f8f7e0cba376c719007e0d640d182bf0ab61ac44aa88db123e08c43768f569ebf179c3e3427984f209fc2224dc18d063e3a69bc34f214d349616d904a97f306fc0fc4a4f8f561b1e2bf857d11c519be1b887c6812b34dc04a458f8026051a04ac09514b6163c2ef8d72891b0f1c32187e6857b19042468586812b34dc04a42b7856e0af204ac0950b1e297c2f58d22812b02543378a7b0d8e29dc40d88311a7229ca4c0c41d10291b1e04a8a5f0cde29ec698881b0132025c3db8a4b1b82294c41c8bf914e5025652f8a3f0cde29ec04c809500f201dc03d8d37110629fc3d787b714ee292c02b8dc10da61b1c52986731ebe298c4c0892f1266230c4ca85ff21ee31f409383af134e293a4c0c5bb1a4a2602837c0e318fd41b65fb8434a0d315f43d5505b81820bd281fc57f028a1f7430e503d8e3e300601f8359180140de3ed872ea067268c499900f9e72161a805ccad1ff3332c8794dc79a2e18743d582dd1b8d35a60e8822c878b0f1421f466f8cde216c4248d689e93141c30c4dd9857e11126aec4730f5519be04c80950cde1b4c03b807b0fda31dc6ae466f8c9619ba6aac3d90fe5345e6aa8a771a2e29ec6ec8f4914e6243c690478f8f1e1ac27f0c3150142240a7e4c1450755345e37086d91a2d24b6496855c9ebf01e403b807b0c7218c4533868d14c503862f685e301c13d7687d84409aab1b6453586e11aa93d2636c8a6b0e761b845374f2f828a1882782c6b71b1d3b1623a84aa9d4b391c10e4e0d85ba0b6c56e83b315b5380e1b887c29bdf0f6416e83a4804f1f4c0134ddb97523fe26d1c01501b5281e1fd8a071b333e9c1c64d9785ba0c441ebc3d507ae01a24c5c2e905d6262a6c0c37706f2012268dc5bb1a4933c61d681611d8933ae3a68ae899cb0b7482e4c9b990a1f4433083db0fdd32163e887ec990715ac2ee86ce98db08443834c6595d61cf45764c3b88422052618c84b0f962fb63c3841f10252f064288c6a9777292c007800d0022262a430c86105a21e7251dc70714761c125dcc7691ea21c1c51dc4bb043200ea51bc05512d21d6a513c57720d2342a4fac5b5018627d466d858a944702b47504945947e003c008800d128927d60d0863b0d5927c63d4832d0662063c07c40dd814e03724f6c16b01b127a65a88afb16962c444218f2093cb2054750833493c30c540538902857b0af444a4007800e2fb24eec00720b52756003903e93a3001c78245af800e16ba4e6c007190527260038f5c937b001c64d49b9800e3cba03fc00700fd26d60038ea480fb001c03e4037800e00da040c007010100e600380388077001c01d49af800e288a4d4c0071c1919860038660928f001c7af4903800e380a480c00718c923f60038cea90c7001c43143e7800e0f9a47cc00713e11d1e0038bc080d3001c03446c7813202546c045e182de058c1d445c38bca0362299c5e5023d123e290850887330a141cc444f800e1e9c01c803b0e1110de0b08146863f0a0c134430187c6113c0b481650fe209063d1831283bb35943f787d1086d07560b1814882fb14cc0be411786260c5c1bb81f88113001c80540618cfe1aa202fc49309162ee200dc1dd03aa2eea005c369082638ea004c0ed0219001e180906d0112006c40d90750016002400387cb022e277402f8975220e21044f4909d1325017e08b89dd01121f2c83a80610036206c02f9111182e272442189e90ee2204c846842d05a6339208bc0610036206c08b901513d9045e04487cb20ea006c40d800b0012001c883848f13d2264c395841d063d018600d82411392022408b848f13da432c4ee884313d220bc4fa8061187e170c29d856c8b87022400d82411392045c24789ed2196277441789f50f96210c4f490751036017c888877110261e6c21682d28483001c0058009060241d4120836d21250906003800b0012045c4cf80890b86403c36389dd048225d22e1c009000e002c2f085c312e9178600d85c790361f0a2e1c00b000e00240448117133e006c40d87b90b861e84120888b13b9170e04480070016002408b899f1bde376c32d85f4822f2734180800b0012001c08b9092891f006c044910713d2206c414884113ea27743e59099211a449418fd09710250906044801b001600240038841104e090208bc01b103641d408b8ef3136909064c9903d13e9045e0048007001644044a390fd13c2045c06091111862240a044c01b001600240038983063e272441a883b13da277404485df0bd2274412089cc811343f44f08009000e002c00d8983063e272441a89ed1076277441189f5107227a440d848f139a09044cf8a270f421d0c4ad876b0112204a120c00b0012001c83a801b13060c7c4e4883513da09041b8890306ce251c1b98945022e43f44f085b9818230c2247c01b000e00240058983063e272441d89dd1072426c4f442418036001c004800b13060c7c4e4883b13ba20d44f69113128e) (ReplayFast.packedGroup 6 0x360a02bc0571b01365e02b8d969937015c64d408980ae0222003c057000d277602b89dc93ab015c4ea49d180ae27422d7c0570b5d273602b89cc937b015c4de49b980ae26e2007c057001d003602b800c8023015c00849a980ae26a2708c0571c21198602b8660928f015c4a3490180ae240247ec05711f9218e02b886299fb015c67e43e780ae0f9a47cc05711f11d1e02b874697c7015c5f1404980ae0122025c05700952f7602b8bdc80d3015c034516787560e940eac18b03a9459617b82fb0dde056428d8896a2c71dcc8b0c4bd0e15457e3d98b8ea2bb015c03d800d0022003c01d870aa2b71dc44e38705097a02528acc7cd0e69455e02b86530c9e01a28aac7a90af215ec18a81e5006d454e06a816702d241743d485a4a2a31f2c3e78b64a29f0a2c0fe4f9380ae00447c94de380ae1a5434b8de2a29b19cc40a514b9a8a21e21ebc05707ad3fae0b783f2925b1aa47f5892ca293015c27284e10bda01228a3c0570afa01a43a384fb0c313e5e02b80111f2d39be02b83310e1239bc383514582c641428a1d143106220cc5b5514396da20dc5c25141906220d458d4e598326396289fc7a70e123a6c89ec2ab0439196602b86590cba01a289dc2e700262fdc1b380a1142544e63278620a26f1cdc39782a704d144d607d8194a2631cbc8988734a2671cbc39a881322631ba4897c2a504d144b61be90d69f5f1e9c3d281911f5d449e29f84770a11140e00b850304d5448e02b84ff00d2193409b861ca243079c75f511f802a03e288dc787103141460c49050a22b064c0c58c56a20b097c39848cf95a6441456748cd919a233a889c73b159d435639e8ad082f718042fe817b21a944463bb8810a21f015c3ca8793059e15a433083e70fe93e7e0c780b28a6f14dc7cf510985020b4a883c20d048544163a68ad6a2030a2c1d250fd8f6e2afa87cc5050a0e1302874c74315a1438e291850aa1bb16d433a86a8a1b31d3458b50d39602077c55250cb831e10c2861c6230c32058c0a350b780c619c2854cb05213f1d3458050518152051a826c057102a39bc408504786860fec6b044c98e2212442e484c8a003015c00689d49ca3394459d863116b13ee626b84db0a553e8e29b851f0ae13e761f886230c32058c29486709bab17346ea4f9b841e0cb26fcc0c1069e37e27bcc16b07ed3cee15287309e6706446f74ec3885a3ae275ec78110213ae63c188129d6f015c0078011001a260a743c72f1d2d39be0c78bdc9cd7077c7a24df3969a1d345a84a4b94962ba26f7c2ab00f5371e56e8d37150901ee02b807a9b7b1d0c3a68b4f0ed62d42521ca4316f135ee1ad8d7a91031764440466b80ae057c03446678cce0194335478f90861e3a6c5c8371e75006e010801a80bf008402f4d7b8bb23ada6b9c82f200135ae41d8fa29ac320ec7ce4075811a01d2440c35d1101352641c909e8cfb16f433e4d45869a3cca698c83f20a1347e4178fb8896b16f425a4d178b7a3e6a65bc5491d71302e3908ec29437182450d4bb98dc22ee253fc7d7216d29ee3ed90e282fb02440be4a77904632b2539c6e51d7929ae3eb8df294cf1f446f746a18dd21a8252fc7d91cdd296e3bd8e6c94af0b8c826439985463de20e5c1cb07310c7e0e0831e94a71b848234a4b8e9a2bb2517ca2f15a5264e02b800f001a00444c94a439dfe2e0251fccdf1261272602b878517c602543844875815221d2498c057001a004400789ae9107084c55c45bf86e60dbc55687af1571025602b8cb680f7003c4e4407992621ef203bcb8f0f662d5202cc1f70df1015e529807b00f201dc2df8a471496015c1a8834f14ee34c451f405794be35ec68f8a7714fe29ec42287cb012a299c529888314d629fc53d8d1f14ee3524539884300f601e403b85bf148e016452b8c0b14b6292c6988a3f0182015c68b87c30fe20dc41d78a4305ea34e615f8ca51a71345e4418a6b1a2e3c8a69cc90713f52ea6453893894ff292c53f8a5b175228fc6b98d3180b2295c696c3731fa12ea6529807b00f201dc2df8a47012a34dc5334a539a3e29dc5298dbd1751348e1e98e869753294c68f8ba914ed348631c8f448b7f16fc5298d7306ea2ea66b08a5e8d8f18e470245bf94961b1c2d985bf199a29da53fc88314d6016452b84a51b8d1b1e52f8d2305b6220c535805914ae0254533805718160d9c52d87c31fa2206c52f8a3f0346293c3638955126629fc6c58a7a94ff220c535809514ce345c531c6391e723812527c01303da240a363c09514ce345c03c807700f61b1c35686390c4e29ec53187cf149d1b1e04a8a670cfe1b1c53f45ad916e236c08885ad045929be1e188e386720bda04cc21d0e11025e73584a880b3025c53b80591a722134698409780b2026404b8d2d1a41016602c8d3080b70ba43d540599a8a29bc3e990a90986345c03c805900f6016c3bd8ba90e5e1cc425485090aee238c7404d4594e61cf453d8d730f96015c6a248e38396238c1758268975311c400b8d1700f201646b58ba8a177214462c50b98cf218ac35450ad8e922252855c03f06b208c2854c88314d6371e68b86f28d8f0254533807900ee01ec339867514c61f543638dc6a14f0b8c213832c98231f2c60850a58b021eaa850c0c1067a0be284fc3b3211536de1e18db6974f13045d3509d8bce0e043e3509b8fae))) (q (ReplayFast.packedGroup 6 0x1ea43a6873d169a2d3c0838b4b0c5630846df83af15920d840f68310820f1e8442b87f1102a3b0c2a4810692fb1ec44be8ae293cb15ec2bc89d90e1e1c745a68aad03ce32824bec57b0af2276410c897d13ca214c5a8810916aa1e843d2873d0e9a2d3c7718b4d0e5e39b45fd901893cb25f408487b90af615e44ec87a510e226f670c8219138d25f60848b55005215ec2bc89d90aee1e843d2897d16922c4441a8afb07662d2c610898f118623dc31589bd102a20441568785001e10bc70c49bd96222bec5a489bd0d36021c3c2854510261c3410c8430937b19cc52e8a1913a606440c988131c2a3b8c5718d1307f60e324bec10916aa15ec2bc89d912fa2d3c3d0873d16a2279440a8811055a1ddc4de800e93cb1a44349800f0ef2204c2168e1892fb1e844be87830f02003c3498815137b10bc70b497d8f421e9486287310d221a4c480c263001d0426084916b16ae1e844de8b5112022c44420897c937b04248b58b57107a25f663c8b4a8fe31e84862881303261a4420f800e821304245888c4116a23a3c5a687ad16ae212c4e8901a821345d482e8e8f169a31045a8870f00522bec3dc857b0af227644be8ac9137a386410c81090f7a279406a859513e20c2c3f849e58f52463c18a89a918ee413a084c97f131223244448108937b1ea48c4410995f61ea43d089bd075e04224dec57b0af227643d287a9039e09243d0838d07f20fec571832d06c60d945568a8f13ca0afc42489fb169525f64ec87a90f4a26f40e7824906a21c3c1d889bd0f721ea43d087a51c3234ec0ef8aad23060be405a919d120a25f43de85b322f60fe4152842f0882003c0cb810b0f0a2a3c38685bf1cd2151429c8d1d1729467647b838d07f20cb470a85bf1d4220648cac73b1dc5460e70c87b911d2329447b897f071a1ef41fc917b865a16fc4f28849145534ee70c824907621e843d28d3b11d223dc1c6873b07f22d3c77191731c2a098c40c8191126141767478b4d18822d442bd857913b21e843d281c10f5a460c5ab47f18f521e843f888491456413c82e4c418af615e44ec87a90f4a45ec4d487ad16ae3594142828b1881463e3d481e907d20c5a8c4c33706ba0c5406a8a8e9d1f15ec2bc89d91b8a07ac4d48e8f16a245ee48791749d1f15ec2bc89d91b8a07b456481e7155a0d540e887a103d626a43f983af05ee32944bf871d0f5a1ef45ab8bfb18ee2e52678c787102531060e789bd8432386232dc65b07d20fac8c7465b8f521e84084c3170b2a1fca014c029103604245a8883d107e20c45a58b1116aa196c6914109a2d62d5c40d857b0af227643d0810923122d52084c81b14d620cc41a8b4b1622105c6b188150eee041e349800e805345d4083917b169a33c44bf88cb0af615e44ec857716921ea43d08029137a04240348c41074a0e9c130812702c604d48bc800f16aa1ddc40c86730d223a3c2ff49bd937a31062138e18937b45ec5a680290af615e44ec87a90f421e944de8161075a070437a49bd93b2164e03483d183d63712014c57b0af227642bb87a90f421e940328067137a06fc0e087b115c6109c19a802907590426031825b074a0eac2158148820f1e843d485770af615e44ec810719e225fc6308ca5130a31ec4c4888922f62d345a891750b262d5408487a50df2129c1e88a7f8e7a2d3a1e8c2670e621a843c0850882ef0f441e7806882132d2452e89d303a206fc0e081e703da2ab4564871d02122c4420b83a5075a0f440a487b103120cd457141098eaa0afc1e18cad0ea608c421f844505ea18ac31a887f02ee042446381a68b2745d45a8917b169a33c44c4888912fe3294083857b0af227642bb87a90f42310453f8b11232a2d2c2c981d1037e079c0f581ed155a26a456482bf0fe60ebc1ee843f13f6238c1fc8a8f15c60eb419a80f50291164e3d087a50df2129c2c9919b8fe646661ee919787b601a28cac7a11092222a620c57b0af227643d081c104b626a46204ca18f4a1c6c6505193894a2c92620cc41231d46462778894a31f1e944de517ba2f645d28c6c74d16a946063d28730a2f71e848c08b5522f6462e4239189a2f2461e3f7918587b626a28bdd17b0f421e945a891838e762d3c7718730a30345ec6de87a10f4a1d0c3988b4ea2ff214c5a5517b8af615e44ec8267169e45ec8bec74316a945ee3d68b570af615e44ec8267169e096c4d4917122f3211c6425177908e45c639d8b509c231d0c5a74c9b90be326a678ccf11c3132866508b2499e315ec2bc89d90f4a08646b687071c2233c48b891758f5a2d5a8b8c57b0af227643d487a10f4a385410c8d6d0e0e45cc260877117c62d440c4870f075a2d340e08ca099e3041c3dc857b0af227642bb87a90f421ef43d68e1916ae109c70a821919e245cc80080f522e145ce3d087a50f0a20642a2870c99e3109c130911b19e2295a8b8c42714562794750884910a620645aa916f96a245b639e8ee2868b0dac515885713c9041e0838ae3067e0d145644107866e15ec2bc89d90f52041c564835506a22ab4588820b22ab104c1964107866e15ec2bc89d90f52041c198832d13e2104c06a8b1122aa0d6c5564107866e06fc1058107155a0d6c5884345866e0d141a58b11151e0f34672516b8f422074412882916aa2d444808b10a2d30524034818b07b6096c1d24d818192) (q (ReplayFast.packedGroup 6 0x14b43c286950a8a2a3c4e98a5d14322c445568a2b16962d240d19117102646ac3f0884716a2057438e82bf0f7a22044c289890c5a18a463d88890452111413d83cb10f20ffc1fe8baea3572d2c5888b550c5635ee4408d7b0bb246a636c8b4ca34f0b6c193832f06c60cdc19a8c8102961ebc3dc821b00f61e1482788190f3e1f2c3ea8afb16922ab42ec8b5514561ef464f8b4b132a30841d98b108bb31c8451f8b2482bb176438e815d067d46961d98d61120e318461051a382da036a298c4cd0a62134216bc24504860a1c16b519f8fa61e0440c518380d2129c2d051718dca1b8c01b516b9206036c83ac06303f133463a18b2c86570d7c01f8cd10f790c9e3d790c5064e302c592832b169a1b64670c707043628fa195cc0b164a0b6c38b870f155a2d441b1821322c645d48004327865619cc0a580f9015a02a405087af151e0b6c6708b11064e10b4403880d20021a445a5888122e218943f68b54864f052c3d78a8f19c22c4419580f9015a02a405090c505b641d4193916b16aa45c45a5919f102636ec4298df2a2e319cc44086250c5618e45a48b370faa1a5431085a91d02377a8b5c2db0f963a044098dbb169e211c8b88b4ca0eb19cc05682db22ea38ac80086910d2a2d2c5a488810c56189c5aa8b370f9636ec50b4ce18656052c07c80a10f5e431454782db0f721074694836119c22ab48ba8b5506be4004348869514562d2c5a48ee90c561ef44bf8c6120ea1f9a6b4c28705a90cae0a580f901421ebc86282db1ad20cac588841d06c233848c188189ad343146058b25234245ac25e900098171c543908b4d189a2ab2195c14b01f20054605832b0a7e468c260432b8f5e43148ce814b151e0d7407c80a105b645ac5928d4b130a31ec195870d04020c9c1098aad007e35a418a51a38f5e12f4800821b085a446c3cf87cb0fa6271c8bfd17b16a9302e3d78c0b164a43148bf84bd2002468610d842d2236467e3cf8706a2ff1ebc6058b2522d743148b5832b147d302e862814b01f200542618c0b206a1c14195c79f10320cac385516b843610b488d879f0e1940d629c84c09817052c3d78a8f218a46741ae8d4b130e22ec3dc903501f202b405080e305b63a045a78c0b062a0d8c1928aad1032205c01f87cb02222d540d190bf8e7a2d2c4298b5098171ebc0a580f9015a0b6c7408b4f151e43148ce835d1a96261c45d898518f625fc4af84c30872028400a81d1181645d41899001051645ac2a58b37217e2fac5aa8b4d0f9636ea605c7b9206a0d740718363064a2ab440b8c0b007e0afc0888b51034645fa8b5c7af029603e405682db1d022d3c86284c30872028400a87b905160c248ba90010a9642fc5aa8b9f0fd621242fa85a4a17f1d0c39e8b4d16a207cc4eac2d31c25052e16d83652246052c85f80f5218a45d44ea916b010208643728706a33b206c41a918f973e2d528c4c1ed062945ae85f80f502960b6c1b2912322ea275425f916aa307205c3e98b5510aa45ee4f28b4ea2eb086c216832ca2d7448c85f80f51d3643163c2878720013ba640d88331dd2204a85fc14b22460d9416d8331065e0864217803920ba025268ac4bf0f0a1c1264ec871102117be0fa86f882bb32743de414b86ca0b6c0798331065e448c2178095085a031c85f87af0f72084c3c2814b0f4a00a451f804d02ba048c08e90c50d7a17ba0aec04d0246047436585ee82970d9416d80f306620cbc21780950f0a084c64080c7002602cc0a5815d1a2a12f4026414b885e203434a8dbb0296018c0b081f90631345606380f305b60d94198832f085e02543c282130026445c16d8dbb14250576091811d02ba06cc0a586cb1a29448e3d687af16ad42fe3d687af217e2d5a03cc62700f142fe1b282db084e429c19780f501e6086c10c807b006e417625f87851d35413e21387d71031406634791229d1f0b8416f896a9cdb0a7416a4e698842204a466c21306611806318860087c30f841ef80688443088430e42778aee342c110c619027a13fc034420787860a5c21f82f704ee088410388cd03c5395e21f8e1799560bda6dec37306e2012269dc7db07b6395a68ec5e30cdd344e2f18e06997b20ec65e4d0d8fde1fb433189dc9943189c248894921b931063e887aa93cb1cf45a849bd8f4e0b9c17289310e1a12fc4ec497d885a086c88d87a306591fc60d6842f01ea065219fc843067d0d2e42e89d0868b2d3c1c682490e610cfe15f8ffc84171c1c78f870882131d0c5a64029805245d2083c74d169900a60848b550af615e44ec87a90f4225f419f8029132a327c1a58b5113ca0d1419b810715c61074196832f04162ab41aa835f15922a3c06a8d0c868b1ee43de8e19083a08641a2832c869715ec2bc89d90f4a26f219fc83310622d2c3f88b50820f0cdc2bd857913b21ea419f834b06922b245478aad01aa2e72014c97d02122d542bb8b4900522bec2bd857913b21e843d2810716a21fc45a5862b1b7e2b24620841d1c31310642a88131b7a273c5a647f190aa1e843f887790eee003c21090be820f25f42bd857913b2041c20f8421001e31045a588570f0a1fc2620c10916aa15dc5a4802915f615ec2bc89d90f521e946204107820e3862620c62b184236fc3a683af15922d340f686f90b2e0c5a083c97d02122d542bb8b49005215ec2bc89d915f6) (ReplayFast.packedGroup 6 0x2cc192823ea2ef448c8c787af066a4314409874322ee2d52721d1230b7e1ebc59b80291c8545b65d28a5b209b406c5a64ea9a24616fc3d78b3700521b94721cc5316aa084c4e38b5122da331a629c7cb0f5518a639d8b4c8ba7390c59e45cf817e1ebc56445bf817e1ebc56491230f5e16fc19b835106ae084c5888a8f083a314c68191bb0f4e46f22dfd1230f5e084c2e791610b7e1e1c8d9842f0ba60cd470a82e7176a12ec4ec45d3a2461ebc2e7821322c216fc3c391b3085e1dc45a88ee3137a038c0c880f501ee2a3c8b88709097627641728d0316221cf45aa85d30f9641322e9c0c10ba61ebc4248b4b1bf23aa445a8b4d1852079c7bd858c8b7f448c10985cf22c21ebc4de821f0e161c1c25d879f0f4e1b9437086d913b22d3c5a6918f236610b48ba8d03066a204c2df8b1101c62a3c7548b4b10a621243144ea98ba637e469b88bb16aa261c4238ea916a1463e21780f7066945863c291608b9f448c3d785cf137b206c4de842d083a10bc58891a7236620d43c28691231d26f640d8213137a2d443b889c70f3e204a4dec81b042620c441f883d16aa2c445a587cb0e56314c40986932189173e10991230f5e2c942e791b5162226f48df842f066a062407a80f7151e45c406089c7238946fe3d78b25137a46d458885cf0426087c89191bf066a0cb486285bf151e03e406080150152470c8e2cb510e361ef44bf8ca505f20ebc1d889a715f5470e4e3870b0f3e13048e0c545103146fe3d785cf0426448c21691b30f0a1c1c37086d9169e2d3438a84910f7a25fc614873b0b0e1d0c5a88625121e2d524dec7af236a2c442e7821322461e9c17382e505c6276457d83b1138e2d4438d87bd12fe329417c80c1151e0dbc8dd91bf085a26f43c28010a37f084c19991bda18a1c1a8ddc42f237303d419951b78a0e3d528dac21322461ebc20e8c531a5202ac8b887070ee23b8c8628b51032246c639591af8e7a2d528d6cb51231b46345a64f3d9e7a2d728d4c0c115ea412458f519d922245be838895aa01b121480650bf8f4a1c2274fc3c308813a766f78708974b1b645d24d7b8e7a2e3a631cb7b18371d345c74c0b88260e9a4a6c4831921220625383e70fe91eee1f387ee8c8b26a43fa40bf8f5a1ebc05f8b5687970f2c5c4456189da1202286c00d002225aa1efcbdd0e0d0f2e5c1828f8e762dea112c7730eea40020c1cb21107e2e220aec56913ba1fd20a5c73d156903c64298771102d02fe147842f02e6052c16d87af0f722a3c4e98a19064e012455680f116aa1f2c0c18b11017e0cd410082250ce606343498697136228ac5a591a716922bec0ae8b5104f71dc4012415d83460d7c38e82bf02ba22043de83fd04f508963e58a8f06be1ee461f881510322d4440d88490ebe1bfc381871d14562d2c3d587bd005226142f988a11a6215342ad84e9164902fe0c18b110f962a3c2178327155a0d7c50c89d302e60b6c3dc80e30322062407b8c3f102a20644d8917116a2206c424875f15f61eac38e8a2b169600a43de81a302ba2cdc4c2898713120ff445088bb111234c40868279017e3b3a0c1c42f18aa064439540f1851e10bc3d7832702960b6c0788b1118aa0d840c880f703060cb48b88219006e08941d783df079a117c5a888310795117e3b88855102d0f2e3d78a8f155a0d7c3dc8b511cda1c74233885714562d2c3de897f18c21cf46108b4f16921f4c1aec507226d0896231845f10aa39b4143831081e31ebc147842f02962a3c3dc8835044a03c4339818d0d261a5c5158b4b1692068c31586ad12a6318463e87e715f60ebc60d42258f5e1dc48b740f1906a052c3d78a8f06ba0a3c2178327155a286452e81730f62205c40c904f0f3e1f543e98afb16922d3c1d983cb07fa14343dd871d18162d44592885314762d2c04d81a3184218ac4ca8999133622dc35b88890d5a111433b822501e114363d78afb151e0d7441a83b30f721cf45a8885314562d2c3de8c6318410f2e57d91a5217d0c9e16d83631c550a3e0a582db0f5e0c9c64083cb07f2109c2168d7b151e274c52e8a1916222bec8d98c3906ba14b43c2869100922ab48ce90b116aa0ecc14791ad087e241c63088c918fa09d41c7851d02a621fc4a6850d097a2c946058d4a8a1b1e14286871723521c12286c6910f0a1a8c3de8d4b0b66174c5928b370c8a158474e8e9f005217dc2a58e810a1946b63c282b1057e2d4442985650f350a3e1d9897f13123184464888918fa09d41c6843f0882055c28e828f03322252863d0c712b535ee1e5842d084e0fe41938c8102961ebc8d38a8f16222d2c1ae8c39155a05745a891ad0ee246bc339880d23622d546868b3723661a545a486271af546ce008800d001e27628d8c35d15f646945a4869522b946be57d8b9f10222d543ea91a5169146b61ae87af15f60fe44028807100230fc5aa83b31ac246944838b4918c2232463e838f0c4a18e4093915d144e2cda8d5c8411325469e588884116950f2e19382db0f5e0cd41e591a7043601ec3c28ee91695469e40d8e55843601ec3c28e5487970b6c19383350f5e0f2c10d807b0f0a1a4440b919f1092214c8bf462993ca2d521e5c2db064e0cbc1b18337066a32040a582ef0f5e0f2c8d3427b930a261c4c4862d18f61adc44482290d6209ec76743cb8ce608043dc821b00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e679182f680531ebc05f9123047e2b244e98a5d155a0d54404880d00f21e2c3b882630ce6157c588829905f6204c423885316aa2d2c1e18029169a1c1c382821b0a8a46cc34b8b490c5632b44ca898f133223b464f88c30d6e351417c85fd17361ef435487210a2214bc49640298f5e02fc5649123101201e43b8855f162208fc556880d04c60a6417d8813108e2d541e1885306aa1ee438b81df141e23bc65288ed0e862f244bf8995169e1bbc3de87e7090616cc5ca8c750b9618945dc80290192168a17dc771085a10bc8d985450e090a663d780bf159208fc55686d9169a077c3708b4f04c6448c03c8771101220341aa874316aa211c6b28813075e0fe4216842f1cae46cc1588e7284c7448c03c87af187e2d5413186e10db204260848b4e84c71ebc11f8aad224601e43b88809103210b421791b30bb202fc564904f15f630fc5aa83b91022215458883f910a620341aa8a3f0e0a2e5425f87bd13122224866843e80f31ebc8918809101a08fc55680bf15920d545a8871d0dfe0d1403c8819209e0fe4216841d085e2bec4f48b110762242415f8e57193e077c3de8b4d172a055e36c8a3e80f30d1437f87af16a2202411f9123017e1ee403c8b4d0e9a1cec5aa8b4f0dc21cc4397854102ae1a6c8d98507043610b4618826300fe0b9c19a832d01e60e1a0abc7af16a201e45a6873b169e1b8437f88090e5e1d345aa80bf159208fc55681df0e3a0d54891842f0d2e06444098b491c2a212c58882bf02ae08a4100870d066a11dc17389ae82af1ebc5a88079169a1cec5a786e10dfe202439784ed0ea202fc564823f155a077c339834516961c74891880d06aa29744e988d918f6257c65288cb130a1bbc17d82f722ca17f430187bd209616140ac88a91f2901e633987af068a2d2c37f8b512246202440680bf15921ee436c807916aa1cf45a7872f09da150472a821b00f610bc34b8191031a204c5a488710c5632542fe8afb114a26646df40798db21bac1a286ff0f5e08fc5568b510e3a055c383821b043201e451f41578fc219cc3d78345169608fc5568b510e3a448c404880d017e2b241aa8a1914ba274c5928b950ab61ef44bf89871312329435b88890baa1ac431281570a3a30443f98b11075e0afc5158d45033a10fc4498055053225a444f87630eb93b8e17382e5089d0d1637f87af047e2ab45a891231012203405f8ac91a620d1434891b3043610b4409884916aa395639e8f87169d0d164088819209e42c442b83f915f62d545888f210e9a0ee44838b4d11921b6439e83449a6310bc34988188dff1ebc5a8880922461e143c38ee3236610bc37f88151a6221248d74d318f5e2d4437f91231dc646c440491230f5e1e1c3c291b3085e2d44771875f047e2ab438e880d017e2b241aa87b9162228ac39d8b4d00f2308e17282191c2a0cb407a838680f31b6440487af00f21bcc5a484991f7e01f203cc6d900f11bfe89187af0f0e1e148d98ee30ebe08fc556871d1012203405f8ac906aa1a5c3498b490e7a2d5437f8b110e762d3436c807914572d2c38e8b25172a156c3de8c231a6127960c682e3075a3964142826a8dff448c3d787870f0a46cc3498697169219cc771823f155a1c74404880d017e2b244f28a2b0e761bfc5a680798f5e2d2c8918809101a08fc55680bf15920d543dc86f30906129459b85cb00f128ae5a5871d06aa2c945ca87bd130e1adc84685d493cb448c3d787870f0a46cc21781911c2a1a4c5a5869716923b8c11f8aad0e3a202440680bf15920d543dc833506661ea4173836b00fa2a3c51587bd12fe30a439d8f41169a2cdc24f85bf17f617d2406c81b101a1e143c3877123662d44217883d102a1a4c5a5480d9036204c408842d083a10bc8d386912365202689187af0f3e1f2c5aa89e5101a1ffc40491931dd220c45a58b510d2639544e35193a2462794404879f0e0e1c1410d854512621a4c8c949e58f5e448c3e98b4f0f962d548de877113c946f68de9123102e206c89187af2326214c8df8b50a3271ebc05f8ac922461f5c57d87cb16aa0ee43ea8b490f3e08fc5568355169618ac6108181132a077c4998c9f169a1bcc24191c30f7a161c3909193166d470e3cf8b9b8f722e6c5ca51bf8f5e448c3e58b550fa629fa8dec7af22461f2c5aa87d3169e1e7c216842f101620048d987050a721e4c4f251b58c6232b28c7cb030e7a2c128bbc039066945b6172807ca11b18946084f418c4e3cfa012c7cb0ef20092754c0b505f232e40864d4b841e0cd24dec42d085e00422dfc5a71d12036211fd123042608fc3d38ea90b7e2f8c38345cf8b5204542d045bf847e0b9489185bf0b9e1ebc17389d91d5211bc10987a7138e2d447218b250e361e8c59b8029137a1ee42178351151e0d5c6a589870d6e423440c86730d262d2c2fa8f410c4a1682846c7af1dc61cec7468b4c9d53448c3d78213047e1e9c4e3916d16a1390e25d8bb486a30dbc8dd423f8f5e448c2e789bd04263aa48468b1106a2390c3cf86e10dc61b645a789d9169a463c8bb842d236608fc8b08b250e2a1ef42ed8a8f06de03cc46643258d2242c211fc5cf224616fc3d78213211a2c444de8b371c861e7c3708b4f1d521b8c4ec86d9169a45dc2138afb07620fe41a8802912fe262465288c911120bdc17c838f087e074405a81270562) (q (ReplayFast.packedGroup 6 0x49745858ac114ee2bd2969c7e724ba2bfc5608df715e94af692e92bd15814b4607a90009bf71f9c6fd873d160a31f458d52718faa0b6c6d7857f24e14b3e77187aaa59b01ec8008332842b15fc10a52cb815200da964c92312ed3dd67ba8b0aa58b064496250cda19a2e32963c7b322f54b160c4861aa21b1f64282910ca5871f5430e86210d2a377a960c4370c414afe3db8b4e842b1ea419a807b042a00e21c8ca8d15563cc4587438f96762b3469f8a92852b0e441c7829504a94466563911915994af61e18af49cbf058472f42158f52085419a52bb90663ada75fc7a91d7e481295ccf0714c94ade5a58639166d47ce8f98ab2a56b24c453989aea567028401b52b18f6e2bba90ad2151605175657485d515d516162c28ae8a55f1cbc1538736a55b1ed457452ab8f063b5a954c783120201fa953cb051b7e2b4a952c78304b238b28b6c2e722d928ae75b800f14554a8e5d68b66a5432bd42038ada92031ba44808e2c8f7b1ba43de529f826e050494f8068a533186494c8620a53f3d9c03e529d8f520cd4196836514454a6e3d98b4ea53306348e9529784360cd2708ce1116a94a563da8af0a5273fec25585290c314a465848401163d4a3e0ef8ad69d971a5434b8ecaa51b00340a3528b802607e2944c21b1c314a1e92c87e70e8637ea942c37506254a0e3288ddaa503097c39b527fa4fe2dbc5c58841163d49fe93f8b1d10762db293fc833106a2c52927c2dd249d49f63ec9251196e064c00848bda4ba22f293dc851194d49e65838dbf15a949462be87d9002a141c9285277a4ee49e45b5882d162949e6415882f163549de5b88b8910862c8293acabd15b23f7c54f527396e22d1c56c8b211baa2a7a8fec829104a2c6a326c64d00d1463e939918ea2cb45948fe52739b7e39ca938c31706220d9406d526f82da05bc18b526d86c64882935cdc30c4523f63ea884b11f949a65b68b8510862c72933cb411676210c5875141a4ce45045c288391639499e58f8b8b107e2e1a932c3652441498e39e895aa4c342a4584525b801e496a45ecdbf117a0e3292fcea700f949761dc83b31585496e75b800d145549665808c7d162d495e1568de4a4ab49545b7882f163d49564118821162940a643390289d973adc008800f001a3b2a928d2510c45494e42e8c0ca4a3058c0c58146a49f0f5c18b524d812a296a925c18b00fa15fc30e51b38f6646ca924c00d248f00ec52d52458022431c75b52438fba25a49118618a48300342a08f2f8fba15fc7974d9f85c2367a913d227171d48fe9148b8ea47b1e244985235a46a2d1a91dc52108e212a291ccbbb0f6e46ca91bc0cf019a0fbc1468068a2cb45948f58839164148d659a85b716ad48ce39e8b84a463032c059522f96321cf458d522d87620e3a915c029240d48a65c192278e7a2e22912c0870861488e6ef84710101488616d8314a1a7434c560521f8aee186c8e985a4a3eb02148fa521d88de13027c3cf87163620ec5b5521b83f60a3290cc00d0031485e2e48b4a979741c44884b97801a2f2a5c8cb9115de0ce458e4b9197222e5a90ac73b1609484e34a8619242315f42bf8080a41f00347658eb6a41b1d0c488520b8052482c5c651d38146474a905c7b316a548265c38b1f10862dba903d023171548162be857f00fd480e8c98b8f170e20ac5b7520180ca019c1f951ff85d2469a8fecb8f170e20b458f51fb962e0f0c56751f995da47de3db8b50a3eb064c0c58d0b0c361f646ef51f3857e2c5a8f8c80d00521ed457751ef84c2073a8f6c4290856003a8f5c81f22c93eee5c28fbb16ed47a61568f3aa3cf2e3c8f2d1df16f5478e3a18b82a3c32e3c8efc74d1711477601491c2a3b7222419f51d98326062c30dc61b0f42187a8ebc42f085a003a8eac7431605474e0af8146972b2e545988b530b7a2db28e8c0291715473e39e8b18a39b29fc5aa51cb8e7a2e2a8e4cb0516362b4c5b58f771531471e39e8b68993b107464e51c590ba376a840d0811679470e5bf8b770e862e2a757ceaf171d46fe1bb8310a37b2e3c5aa867f16dd46c63a6908da11a2d328d7cb8916a219fc5b551a78dca1eaa8c9d193171220845b55193903e20dc5b851659712208c58d50d5a1aa2d5a891c5770f55444e10c8e26a20f1edc5785023a0462e1286acb710d8e2d1a866cb530cfe2db2846c67f16cd420631c8b66977f2efc5b3504b967a2cfc39d8b409fe72d347cad01b16a13e1e41c883716293d267a48f87151a170459d4f878b6a16ec5494f4996962cdc2e68a8e9e172bc4774c7b716a93b1e56b8e73a1aa2b4a72ad143170e2e2c41e8b6e9c3300a457787b716a5376e74b8a429ba31cec5bc4cd995a6444c56843dd87ba01a264fc4df18eb14942544bcb80523e4a5cdc73d1d6d28ae840891093d301a44c4c4ff0e5d261e0c78189075926160c480a901fd1cd63cf8cd88e671cd43cf873292ff1f642be8f4892d315fc5e5450d801e143236bc5250a521b5a496c3e90fdd22962bb8a271bbe1882406c029171920266ed872e83cb079488347bd84ba1cda2d1c77b0b451d763d582df05c200ea37fc48317b1180e0d081a31fe5176640b88190f9621c22eac73b15d9168e3e988188b0b2bb43a68af0868b1b6438342fb82523c2a014c0291c310a66154821c84c70fc4272423f9d8e2bc205fc4911ba1) (ReplayFast.packedGroup 6 0x32ca786c5ed1e1937ae56c8b351bd62af2894c7cf22524d8a9f7d1d90c3d4fb67568b0aa7d71ed457353e9925a1d1c3f6506f87f241ba9f3c33b06a62a12964d2c9099d4a465848b45171e2dbc54e8b1f15ae4a447bb5397a72e2a729f2cb5116822f0c54c469d8dbe1a72271c03b0102138a9f1c2db0faa1eac280847f137a451463f53e18aee191c2ef85a0a7bf1cf45964a4f85be293a9eed2b314254f6e2488b34a7b30a1c1448316a7af2cec41b8b409223003448853d590a226029e9c1d1016a48829e8c74316f94f3e1a99056a79b17ac7864d579852355a9e5c1bf00714f263d98aaca73f1e049cf4841907e21045b55321a6422c529e3c6550fd94f1619d8ad4a28b18648a28622a78703d419a53c18e8e18343de53bf87f63dda9c0c0c3270117661fc85d8a77b107c2108f92a77707ac37c45ef8bde1d1a9dcc5430a1531ce8678c730fe54ede3f986f905160fb29dac0650a154ece5b481a3152d49b60f9926ca763194497d5225810a4892280c085002a14040a38622a75f0a2c0b08068a75b2b9c5708abf1e7e2a129d5c98926c54ea658d83b115a54e9e2a38543090202029d2c85718754e8e4bf90b706b94e861418bbca73f1b6c7aac5051ea94e768ab8f59050638b264ecc9d10314e2e40a82ad2715496692c87e721521d341d98b1aa737107c2108eb6a73313fc94f5397968a2d5468d8ad6a2231f5488853958faa10ac03e848d8afe12329c9c5230c45474e68590cf0316474a97dd3931a1546de6f1877908521f548db92fb05d64cf22a7c3b31192153a9c9d1d3219d2446007801112214cf6305933ca7230054285538fa19e284c18a81e922ad4ba69748b809acf4a340088d66a71b10b4409538b885e3ada9c4ced100fd4436373850722194d2e031934a940715f4501538796aa4b6c5888c7d15f54e163ea869724954e0e58a8c7d15fd360e0698d82a70302ec02f537f84be3f229bed1990fdd4dee0a28080a6f31cec58153778bca16829bac50700fd360e2bb8d8289c715c4271416582ca059c1895373950e2a2463e8a9c9af30ba41d542a5854a0e9a30fc6191af2187a9b8c257074925ee008897a9daf1dbc76b536f8aee16829b6c091011a1aca9b5c97512031ba49a08901001d0d763ec80170dce0d72480c76f12013e7e3738d4e84ef1f6413b496985d625a47cf800ca6d3050c8299352a36f3b444ba86e7236d3b463748ed0891b0bac4b444098812123213bd15704ed4d8616e83d726c14d9e27f85670942193c2955365811a023c2214f97801a3e5a1eed3611a760f729b1c9dd0fe54d863ec83a7074a04f49b04a038dce280a9b0c25f00d144a627f852a878b0ae41e248ff850623fa246c48d2251320e3238c82a39f473c58f535f819e433a9aed35d03ea1d1c7f2535d85161b6c0f689dd09fe44da9adc0850d1e37829acc0f3006d2e8e6528ba317dd3fde9a991571fed4d2e2bb80d726954d5e1dc838ca6ab0d541af8a8298170b8c6055353a2ae342a888c69522214d461cf85010c454d3e2128423001d3f261758fc8a69b35540fa8746a697455c2d453498afa187430c813d09f601a24b4c14512d2414c1d3862322ae19340b785230ce112e625c8080a66f27dc99b81f69f2700347c953478afa15fc03e53458f520eb29a1c5e10ce1262e171898a8c9b19243265101a20207da9a0c5050eda3d5299fc5a10b5203542fa533da0a6455a99dc501002142de03390b6a6730a2c1fb533785160ea299ac6dd0dbe00da999c57d0022050c3115331963a0f0c56a532f8cfe2cda758ceb11ee94cb63ee87a90c1e414a995cb3b0ab62c8a537c8ed14dd4c6698c8b66a6532d2c566905715254c9e55b8b8716ea2c145698a9903be0d4c0c0532582ee0ea2991c73b1679251e42e8946a61f1a5434b930ea64320f458d531f8f0e3eaa98ec37325c54c6e0a391d3086e018c08b53198e862da298bc5490f114c56345868f00214c4e5b3883716e94c466c68e26a61f33c40084cd199a22caa986cae70c722b82974d2e916d14c2e3ec910ca4ab49545c78b7110762c82984c5b70b762a2a983cb2b167a174454a51fd870e0cba414cb1716321cec58d418383062e345c2882d1639060e8fe8182904f209c5c68b1d105e2db2413d3071052209c58a530796e221045904fbb80523eea982c2a3054e1c328cbcac703be2aaa24dc7f30936465a157c20f055d42063a19080a6071ed4575510d8afa3eb488692af00214c0641b8018a5ff213453550e9a57e2baa0e6c1cd0f551cb68748ace8c2b1e9c3ee86150e5938fe1748e3ea5fb0e7439b52ed85d24bb297dc69705d6051453d9240a5f3050c1d652f78a8a152438651ef85d21b948f78217001d4bd63d592f385d24bc2947d28f15754bc603f808100fa48f296cd2d9168108263d487a504114bbe5be8b191bb22ad2976c26707592f2e5e58a52a5d72c5c3a18b188413003c10491eea5d318e459f52e78c260eb28f7d1ef001d4b9639d8b00a5c74b1407c4eab810e3aaa96ac7a325a94b8610d832c97f32fe49008310a5bf2bb45518f2115b94b762bb9299114a377c04291d2838b0b6c1b392210f56071450952099f0e482290bcf25164a485c59b52dba56e2d5296ccb870c722daa96bc31706220de406d52d58f5218847d68dc2a15f1f5442790aea4e30fa4938525d8fce))) (q (ReplayFast.packedGroup 6 0x50c45b854c795fe2cec58a8a93159a0ec481054c597ee025463f54c380f60b5aa60c6b711e152fe8e78b1aa97b09ac1d450e38c46438c30e54bb8f6a17522bac6190a9619542ba54b996d22df45968a970dda2ad27cdc2e308463e6aa5bc7f30a56466265cccb91bf152d63f984fb233152ce37987f3093a4662a58c747295f07c437a54ad88de1bca9fcd3f9164152ae1508244a95300dc01c8330a94f2af47358a9ea94b1f04a51c37f0be152868e38b6ea93f24cc68d549d86fe3f42a4dc1f3237d521e3ee9486a76721346b852ef96324ecc9775483884a03dc63f537f94f6003c8f69482a0db23fc0fc828b1f9134ee16e83d929364dfc69d803900fe01f401b906ca52b4a545c7549b8e8e35529cac697272952660fa86f4a92f3cbc4b5534d86f2365e16e83d71b2e0c4c0fa80d100d1375e3ee86db269a1bd2308c61107512eee90b8d2d1e91262e03d801120022eec4c58dd6a92b414c13553f9a7f22e3aa49c3c31e615246171832ca91f2bc46968b32a91b2cd46968af2a9172234449804303b608c2a44c7b3153d521e34b842b1029067e0cf86aca90b0b8c6bb547f8fba51fa9c4c42b290529ee9c482eb028a29eaa41c14325da020c34b93952903141c99953898fba1e0c13293890dce141c39c547f990a19549be547d85d639648298f79016541a63739068a7034e0417b547b8fba020c0a1861d0c46148c73d90b70ce20eac0b6896928f6142c00b826aa8f7141c133807ca8f317a43e354778db6312a531cc2914c5514642a87d528ee44446f193bd28a151de3ea8855102a44449de54758a9a1aaaa39c8670f2551c63db8aeaa8df1d34584546d8f6e2ba2a35ce0306e21f1c40392cd0bda083c199832d05ce03e26d3cda71b1d51a61be87c8a8cf216c3f6546596ae207c5a846c986fa1b2489654639642408454f4cbb90ca15ac65d5461962e408454a545f8f662c2aa2ecb030e7a2c2275cc41f1d71435e1bf85ed21ad516e68d8a9ea8b31edc579545786da10749665455883e514a4cfc00d0022267aa29c84d28a31de4409494b801a0044007894aa89f0d3c542499f801e267aa26ccab1db950aea158b56a8970ec48108edd15011e661448798a8932164a0654478bda381aa22c015002e0bb2a1fca9310762a229d5cb0f10762cea468c893112e21cc46880bb05f20bf41a681e29ab70ffc9164ca18186356a639c0c30b151026411840892d31f744b449f58b6a328245ec2ef11790536009814c8ddb175c376488b90b6222a2f7c5ef18e51c8617589f48bb702342ed432b8e420caa4f2c19313c93f2e4168fcaa6931f749a4539d8fba12328d0c78723414c2e283930a9d871f4c76149b99a8626e2938c85f23d324b433087eca34b1dec3e9884f10221b843488813032647a4498419b906e066a435c06324e11b2643586c892d305144b45169907646927b4c34f1ed1138e01a84e2871f3d241c7414da2d20532376c8430dd94bce2da943ea4b71f349d54c738f9e31ca24dc7d1093527d63d392f28c07004492d45db803a180a195c5db0655279604189e48c7718ec4fa533d8db64e72304c60926794d763ec935c8973484425c53338fba4cca987c7d5261d4b762cf92dca497064c925527d8dce49f210ac57d042950662e885b893d31f644f442218fb6088280cc7d9203137e62e68df8a27f005c89f50b9904242e286ec62721b9443e435910e9b07194c6c153898f064e229d2c69327494dfe3ed937ea7831f349e0530b8dce4c2a940c7db2501484e3ea9212a483490481f5251a4a225fa955c7d325551fc634987f09b0315ec6c04d6f8dca35ba890c6df224144e62bb9138a28f1f3c8a344558f9a1cc2180c45506013ac61c48eb0a77710e4a0c536f8dbe4eea858c68d21614c86328936e908321049904fc98fba3f2271fc7db1c7d4bb63ed92ec97230bbc5c84ebf8f4a3afa8f5c7f723d5510e2a284c0a3130b7c8c44503810e140a6aac7d11aa940be36c902e891f11c42475441811a023c222543f818618ec5e346818d0250f60ce86aca87710bc6b35439813a0a52a1bc7cf0db64d7437a543588024f92a19d3fd18ad472620091c8a8632a7c56c8f77164150be4178dd4a85b1e74738856ca8572c444178b4aa7cb4f9456453c7a78e16baa14cc6515e135ae63e90fb1ad54fee9fd8b46a84f471c5b553fb96422b649fd8b8ea84b21a462c4ca983da32a2a11c5290de550866df8ccb1a35507e6ef86f29e9b17ac4e04c1f8bd6307a69fc0c10b7624cc4768d3f1e9a0bd2a0ec5eb1b9d506e4768f2311c55066a0083431505505e36d9410a82b3bcc2f8541391c225e2a08c6f50de648ec957d2af281f0c7c39b540d87021f0aa05c3791fa150269128818a80f488c379540587023f42a01ce4d166d453e4348f018bd63c02364c2d1048a091c0df914f0d9211a2a00c339067a2a226ecc3b1066e068c7bb80c107f60be45788ca506e2241c6ec8abaa75f4ff4189831524024eba9ffc28b00d127c616d857f0afa27c49e58902a7fb028c0af80da979f2f3c18953fb96e24fe669b8a9ea7ef149c3ce40df81be04729f2cafb166e2d2c58893f7151d4ea655b8b0515a62c6c9d4834d27c947268e48b40a7ef210c7bb53f5802a15fc9dc8622a7e722241c853f1962e2c045678b7b167a2d9c54a84011eed32ce2ad80c10346) (q (ReplayFast.packedGroup 6 0x1c2438280390eea37bc2be826b028630ac73d83a884131f741048c71273a2f2c1108a2b1c764cb277fc4bd22913afe5e5921125e23e745d8c4bf176138ee04390b7280e38ec37a86f3037e14a413593429c771df47688f1b097e26ba5e5c6d9179528ae515820918e21f749ce8221129f376c37a86f329de11bc2948721007605dc4a74a2b841231c474e43cf90ba31aa110c209079a088451583cf1c753a9677f8b789c770f746ed43cfa80e542ca5943cd8db23df2110c209207e1f7411087a90afa38ec978933b1d4a53bc97c87030f120a8475f82a7268a0e9430b83cd02ee0f3c7dc81ff06fa0912752ce3b267608842be903f0ae61304752533b844215f481f8e3b25e21ea43ee8dd71cb64be409e87891d7e07ac97ace3500d1437e8508a929c77088410483dd207e539ca7d857d0971088681f87dd0c32088497a857588ee53ba110c209207e25fc11083cf1c7e12e601c803b0e110f7642e8d2284131f741ee82090f4e1b8c3728081028a123481f90530e8d08261ee8087010a08243ee8575097a28fc29e90df1c764e7425c80171d0633dc8a444b9a4223e7425c4e3ba1be0f7404394071c76541286fc3dd010e02142ba8a3f0efa12f43ee903f2a12437a996ca5f1bb515d61ee820927fe297c6ed8a5f010e02143ee86550e8e12c499687ab05d20bac39093a7097e4cec2ba53ff87ba1f74a8493ff04120f745158ddaaa13021c042857d267618629ffc3dd04121f7425693ff206a14fca5b53ff87ba40fc51590df8e42020486f8e26a63b2d1c59a8ad9157a2a7ca0c8b7aa1bf08646b78e15065a150c98e4a2ba07e1df44bf8ed101010f7610483dd273a2f2c1ee939d0fba4ffc5158e9d29de12ec39092f10f564be430790df0f113a769ce94e700560044007803b1d3928ae10483dd1bb64e7410494e70056004451554ef8e121c141558788a7ff0f7410495091bb53a963ee872125e212b43d58ea50f124d14a778ebf027a185c1d2852b27fd54269ce94e712fe3a7401d94fb9da21dfc0074e9d9d3a4ad2515c4c1256a1dfc51543dd84120f7497ec6e11efa19543948bca9efb40fc5e543dd87ba1f74a7d4bd79efa2dc21eece3b04121f7481f83dd17ae1ea42be92f125f21e24a778ebf074a0f6c53381fea5f31f743838217038e4be48ae4ea58fba1c3495a81c725f138ee71d8e2689bb1f1c26e824497af1f743d5861918ae3a9439043dd8fba2f5c3d483dd09fe1fcc97e861a97af1f743d58bd70fe538ee1b88e3a97971b943718bcaa9f71d1c99693109d4b11dc0a186118e1237bc382421589823a0ca7e42098db21844436939d0412021ca03950b042a3c9ca7d42158f861f043ee85f129660de4a068ef31cf63a92104c61110da1f0c9ce86d90fba541c7b58209042a0e0c16e87ab0afa448471a9360a2431b6437a81ed25e108569ce86d9042a28ec04194e70f110826308886d0fba4e74a8386d91c0635c41048e7b22421bd437981e709324bc2890d39d29ce38fc91c807f097612645014209a73a1b643ee91211cb6050c91c82090422016c30c870908ee01fa890d39d29ce25fc91c912100fd541e3e086d90be250347798dd70afa1bcc3d5849d2a11375e36c84c12a0e1bd2308c6d90c22501ca8580870db2375ca8294b2aa17150c29f8704aa0b1f7432a874723324cb46c68ea4a9671f7481f86190afa4f2c64c54078e0e151c3844dd78db21f7465794b1242240fc30c8505280d184636c94b32a1a54146eb8610aa0b1b64a8287470de64cb424c8721188154163ee86f32a0a1fca308c7dd28fe26dca8587eb13ee184439b550d8db21f74a58950b1cb6050c91e82090de6016c921550b9fca1bcca82c4a3233152cea8294b30db21f7432a8747265a363462086f32a1312a490e913ea9671b643ee903f0dea1bcca59921d2a0f4f2c3844e5b8c36396c6f055058db21f7465794b1207e52cca7ec4c100721c22a27d3bb289d43963118145073e53f43d54585a1ca16128d6cf9b2359521643a832ea35b4004a424f4d90ca3d327cdc3711f3543963db91ac99a71f746694de5a1ca379421a42098106021c90281e70411431e00690c6aa071b7436f807eaa032c44a7fc7b715b9448617491211da153f636e86df010153ee25c8499010153e634794e699a70bac66954f784ca1b6c719499f8d161a3c4cf46c990ca1b247a6804aa9eb21943ca4deb853a1e52523cdeb16f5267e4a28f971222252c4cf9419148d53ce169828105120e92a78c64d26914d163ee94ef268a18729adc5690d824d6aa77d03f04c2095c9a4807e842b1f749ce917701f20852a48c869204e104c1b686bd08ce524414e92cca90b0b8c1b89485012a0cbaa76c04b048d53ae7ed8a98a2ef016c1718d8d0dba4cd48bb54e9867234caa73d4e502864e74976807ca9cb020c0429480a9c7216ca3f547b94f6376a953c08528f528ce51992a69453251c6ed49e393c628a45368894a9c3277c5128a691129537e19e8d92a9bb0df45fe54db8fba0214041814300fa4ccc13585232649083e163820f0489016e36f805a854b0a941d554d98a4e535e3ce879305420b4aa6ac85928fd534e3f39081a1024ba27d9c2e91f65534654b87431529533e42c8e02a99b533459185cd151553362e485d71519532ea56803aa99313a427385250ae150c65858f75168e) (ReplayFast.packedGroup 6 0x3c6c2439b81be0e6c0a1819308ca4bb49a38fb88d7b336c6c444b18a5212c2232c0df0736064c0a180830fba1af483187a908c91af604180850f120ba497c446581be0e6c3ee80830326050c831872105d60e7c638808529de11dc4a78fac87bb23fc1d5439b81be0e6c1ee81b70d3d0f7634583df0c2253ec34587391b090e6e06f87dd036e48f41ef845107361ea4973439b8fba47fc06f81b707be48f42288cd30d7e18441cf803b0d3e11dc434839b08ca1af43e0439b873e1f740bb86490c420e6c3d5439f81be0e7c0db83dd1a0e003c0c981910c27385471343dd81be0e7c0db94d50fba3e7461583dd0ed23d4488289e9027a184c89082088c270f7c39c915c87bb1f7406f839f07ba279471343dd836e0f7c1ee84b9001a114466943dd836e004434f87750d7e53d21cfc0df0fba0f741cf82e9234e184c74e808303264bb43c492f8873f280c1cf80df1f7215f4a7189b49f731f749884e7b97122dec3888b3494070f7406f87dd14061ea43098e7b1d3a020c0c983ad25da071c3c487069d3b003c13083df075939ee7ce8a038fba47fc1ee87dd1f7221b473d87ab05d612e4a8384bb0932280ca774e7b9f720f7406f869f1bb63ee43ee8c2b01be050c0c991210972141c7d68e7b1d3a0e9a890c191032651f2831d49507593ee61ee80df0d1e18441ef8d850e7211446ed8cd329951ce63ee877f04ca1ce46698507007536163479315001a12e235fc2a1053a1c1a35ac6b90d7e1f02228c2a3054e1c1a223c6b51b090f7606f81b78a8a152438240ff87ba376a06fc0df036e111ca7186e10db21b9437187a51f7203fc22c4447836e1b8436c8450836f037c0db84471f7321943b990629efb51b45a64e3ba8b22d5a223ce3b01be06dc22394e3280e06fc37a8dda9edf2dd454c8ab728322cba71dc0df0fba06dc9088087280e542c30c86230c9219340a28081097e1204382853d1c76363410e4e3b9c7652bc2584e7fa612161a71dc5e909d208ec3e34d4f968e516c5ab4729a8c22cf2223c77d1ea906de06f87dd036e21943948d4f0026005c1748d07001e050c3e187c10bd217ac9ad821509821c246b681c707560eb4223818507061b4c32483d69a9f037c0db87291f3a03fc25c94f11c7639fc99984771a9d39fe43282c3148e33d26a7cd4f0fba18440a18e7f1d3b0b8c7134e7f872e0e9a6a7c1b71f3a037c39480ff1c7612e4a78886505121e74523c6c10f811ca643287dd0ed23d4488294f11a9d06de06f81b70e52005c523886929de353e3e085e90981291e39482e9036e1f745238d4f23de020c0a187890756071c3834d4f85d206fc0e087070aea0e92523c0df0e52005c0db94ef0982538c6ed80df0bd2005c00994e322421bd437981eb2672134c32681670da11ca60db8f9d29de03fc01d846f0de6114606f94e31bb511267b78b7a8413353c4d741b781be538c71381b707be3a720dbc42529f1037e3ee820929aa037c3d286e50dc2240c0a2903f01fe188c85b808709ee3df207fc7dd028a1ca481f40df841206dc3ee8fb90026005c1748d07148e02143b99407147e1c141068219037e071c81a804d086a03fc73f88670f36114422684490f920eac06f85f09f933f245a24de19cf6378473cc0651cf13f265b785b516a93ee610487dd1f3a291c3b9950b0e0a188c25f937a948f06dc1ef8397884a389a104c7dd0412021c1cb87a50dc61b943708081028a40fc3118523148e3e5685b8f7d8ce209ac0b78fc8948f08243ee83970f4a1b943718081028a188c29f85431f461b6481f8cf70a46189437087a7010e02140db874723323f241418c710c1e10d24c1c7b31fe5183e385832304260c443e39149209616cc6738a47079b1ecc7ca8ef6872f08241e683970c1e0f74a0381bf1932376a1eec50507b9183e1e682e90fba469a1eec77d17c10e5e1e682e918820e5c1ee860f13050e5e0db83cd05d231041048087010a1f7421a8bcb1d7e0e5c30787f29d7f260c30d4bcb8a8614fc6b7498385d21f7432a8747233225a612d83aa879b0824a8581b7041248441e68a5f0fba186431190b7027a051403480811d7e127425f8480879b48443ee839f18824d4404042098fba08243d286e117960f340a28729a7261ca2104c1b7130606dc104841507bd082610481b707be25a4a778f7d1f3b15f42bf84b89efb050c3ee8c2b254e188c23b872092d3050ca72807d0afe25a21efc611012a0f7a4b4c7dd185618743118e7b0a46141c33884b902da0bac15289688413082436c92fc841306dc1048983a69e389a2bac2ad0f110826104839f8afe0bac62042098fba12e42be8c41073e188c1d08574836f0824a6a939d0fba240c0db8085010e1dcca038a3f0e0a12fc29c808105d20834a3994f31c25240e37186e50db21166529920d130506dea6a939d0fba06dc433890305d2341c0078143074e305c3e1837f08b244d2481c86729aa4e7474e84b90afa38ec85b94db00220b2616482218eea1e520dbd4d5273a1f74110801705d2341c97c800f0ed2050c07dd053074e0eb40e081c70e12130407d806502de378207dc3f71a4a240c1bc80fb036e0652481cfd112050886a6a939d0fba3a7425c857d1c76088423b93330c461dd409e87070ce20a7429387969c771f7430c861d02861844515c47700750886a6a90b70fba)))) (q (q (ReplayFast.packedGroup 6 0x47fc7fd86950d2e48749668f2f0f82184440186e300721c2a966c64f1d8a1842927c7d5128a1efc6f094871a8637c4720c7711bb50b661378d851c820b6442687710b7d48de108870a8b7f37843ea881110261a5c21882a90b7e0f7a720c7d505b221348888771290e37c216cc2d9128a1efc720519da61e46726f8cdf122b9486e16e924f07aa0a0c1d549458aee1f5490d89450db21f1c24f87ab0b32229405784b90392501c90e8708a43732444a252138faa20640c590e30c463fde23b8e9a928b252c4a24f9789821c127c5c78528113a5637184c0929721343e14945873e39022dfc70b0dc6510a173c77117b50b669908dda84df15dc3ea931504de1b843bd8e811f7e26bc2838dc884df1f542bb931524263e2c2bb87d504de3fec16c82e70d2a1a5c90e85bf00ca193c89c916b251a1efc99645bf89563b1498f92a685cf1f5492292930dc63a543d542d99ff61f542bb9315063636343718ec52526193c34a86971e5e01fc4c5426f86ce0dc41b987d50aee4c546c293e1243609bc3df8de1265a0b643398697254e00344a2899312f63e5c4a5891113d24ce216cc7d5265a37842bb8ff7102a019c031943a84df1f542bb931503f64c842d085a70b7e193c7d482e7014209bc34a8697001a10b494b426f802a36142bb87d521c64fd40438bdb04de0b6491b521b86ce0dcc18d87d5084e0b8c90d87bf1bc2521c996898aa43715dc99085a10b7e18249ce4f8b8faa15dc98a8f8b24271b647df89ef93de12e27c5c7d50aee3d7c98a8f8b1ff61f1c2cc88a50c323eb49098875243a1f0c30888071e293e2e3ea85771ebe4bf4025921b0d2a1a5c3e1880710064b3410d8f8b25c14ce63768018a65b10b4678521b8faa15dc98a8d8512fa1f0c422884d26120b6490d82db2696285c9f194a8a4370fbc90d8ff6a62b0b948d3521b84de486a984c21305ad4bf62138d8d05c61b94197917510ea418a97cc34d15013fde2bb8ff6a5cf02d469952a78d2a1a5c0085247878653a2922c46f252548f62bb87d50d2a1e042828e770c461b9c9bd520d802a005c1768ea2a3df530c6f794aaa2d715dc8b551ed8bce46b61bc87c6a2d74a642d25135969644863db8ae6a1b32c6c86c8b1ea1cb1d347be50c7909a376a83fc5e3184d180e34a86970c0541b67fd87329f73179c4e04b9b9a862e6a7cac7d517b6204c34b84309d3b1edc5a64e598aee16a494c80d908fe4ed2720cd431bb537964f683a89b0b1f544288c3b17da3784008800d00f6003c9238d849bc31f5434a8c889b0b1f544288bed1bc2361461d800d001e49126f0c8511a85361661d88510faa4444a2a89e8987721443ea8697187531b63bf8c6c9a0f13043084c998dea1bcc0fb8067095130ae10983711cde38aa539caf7160a1c7c5524a53aa1611dc3084a29a2d6284a501c7c30d761f1a07dc6f31bb5037e3ee803501be021434b842b0286521c83f85a3215e21142468a03002e1b9417480fa9407050c2158697010602143ee939520c615f416e861d1bc242dca5e40df806a037c42692ff222227a63b8915c933f52e458c468b963e2aec5998b6f0dda2a72307c017001e13043c38a72873f21146ed40df806a037c34a87dd09c20e7c006842914f633c4669884508a21b646ed44dd86ee1372270c6e505d2003c8f6878725f10e7e01a80df0d2a0e7c36c84b9295a18421cfc03501be1a543ee84e1108a0e7c27bc42919e1138601a80df0d2a51ec1cfc0111222006425c873b14a503fe3c3807f09763a6a06fc0df006a1f74164839f01fd11960b281b2873f1f7401a82c9002615fc0a2903f001a188c3c2850509ee374c7ca42c98852446a07fc2c90dca00d43ee800f0f0a501ca858819037e03fc64c90e481ff0b2400780350f0a374c07f439b96760e445a042c9806a1f7416486e30db2294c00c807f01021cec48842c9897234541ef911b0021037e01a87dd234a213c34690af1912538c21491ed1d6e004486340358fba037c1cd86e30dca1b8401a81430326253a01ac39f0592410401a82c9073e53541cd86e50dc6037c34f8eab136a151429d854924821c2c85b8213088f0b4c3cb403585920e7c1cd86d90dc6037c3458865292250748d68c8b006a267c260877504361c2a164c39f07361b9406f82c9088e219ca6e87c30f820dfc34f8eab0be208748b1444785920e7ca6a839b0dc21b943d380df0fba240c0a28eab088d0b261cf839b0db2037c43287c10bd217ac23294dd17fe0b244cf446581be0e7c35a88650d163794232800d19a60a6c67a4465873e0e6c36c94d50dca1b8c22c439f873e0e6c36c86e11451111e21a9062873f037c223839f0a8a1a7a1cfc44707361b6437086e50dc61e9c06f87dd073e021c29d854901021c2c0a2924120c6189467b843504260c8c83687c310da1fac307444787361b8437286e301be1a2c01a84c1073f0e7c04a85750e150e7e1cf915d0e1601fc1518cd2873f4c5c1538cd300fd00d606f839b0d6a111c34586d90dc21b9437187a70fba17a43e087c710b600d437e803b22ba051479782a51ea6142c27580571cf100d627484e1006a0fc4797439b81be1f741cf839b10ce11943478fb90f521f043e18e5906fe115c0bb8e410be1253e041807d05d6418a39cd4a30f851c86683800e88cb0e7c1cd886701be06dc34f81b70592) (q (ReplayFast.packedGroup 6 0x12947dd478f8012082410a87d51cee17ba327c53f08ee438a305c06509f601f40a345ef8aee4ddc98743d58b860f52271c42926e10f566ed83d50ca235521eac009041208543ea83d5094a39dc27145c397f60822271c5770c3a40fc09e85c287ab4a0c0048ddb0faa082481f931f2335002610a8ba700522dfc5c2800907aa19448e543d5842a2dfc2718b84801308540148009174e0f54328920687ab085410484a50d2a15dc3ea90cf25320f5400a850b1a2a481a1eac7d504121a5472c4009842a00a45c28b7f04122e9c252800907aa138e2f791ca801308540148de308522e9c004860905d648e2004c21500522b546f1842916da2e145bf8209174e12942bb87d51f0a433c66985b30bca02d47d482a31536138c17580a1054a0ebc8e5821516a619cc47e8b1d069e068c19a8aef001222dc48489550f1d138e3ea8209042a378c2148de487ab182c327915704121f5416e921b1a460f54152859b0d2e1a54953800f09c548e6104950317311ec63d8898aa1371b6484d45ef841215dc7c285e5094a4d7c75086970d2a350c2f788070f4e1b7c36e950300720cd491c4e598aee12947c285e51cb22e626f2c4a519a60984745807e93db27b43f94cd399a615dc2d090cf0bca3ea46f25333a59a34126a8c7b70ba914666a88c528a2b146428a86a8890312ec2404d158faa3454992ce0b0fe54c7e03284a10b8517d600785f4a59b1b8c372807e8b8715dc2d085c3219d48f64bf92cc97c31e042828be124794c3e2bb861d1f52433a966c6192732187295dc7d51d7149a67fd84ab0e6614949344b9b97361cca934c29b0f2d493e1b2832ea49b05ac8e9439d9006201c32886970aee1f5453d92411f664a9c2278c530c2a1ccc1ce8620a4672dfc5c59451246539961658e64859b0b340f78246a427013408e51d380d21fcc765c28b0de90e761ce87f29bbf378c6e1d2bb12f534564258d42974f08547dd4841908249a25cdc2810f2d095e0a090e2841315dc3ea8b9b0412191c3468c45176e25fc2d1818b09824932104cb9b0ef61b841048ecb04ae4cf43079341243a1c1212bcb9b04ae3b2c2d192510ef61b842bb8bb71f2d08265cd877b0dc2095c2bb87d50412168c9289293174e4d047cb4ba78b461f548e9860f8faa1dec40885a30dc208543288f55249e21c4210893084131a5434b860f17361b843bd87d50c22130400a82089737095c2bb87d51736345436c87ab1b862e9c323928d0c31370e3ea877110222064909870710aa0ca49874ba79bbe1f5468a86d90aee1eac5cd8257042a493c94686190c46194c0578dc30de6021424f921d22da2e9c84b8708a51b1b64a85941e9bbf345436c8b9b04ae08542bb87d50ca223f430c928d2a16377a38dc71b1655345696686511a294c3e40c8f8b261e1b8c1ef530f903210c47c582a909821c2a909c08524254b365cd82570aee1f5430c8ffb259a474c7208818a60b1c445bb4ba7a5fa2e9c03e52fd8dc61b9403e52cd842a30fc7dd528d8aee187499f92fb026e4eda927c7872236204420f8870a48b376c4248d4297373b2c5cd516f842a45ba907c85517d946760148de2973708545cd916fa3ba45164238d4297373b2c9418b9aa27f1e1c74ac2110e0e3a543854ecb8db2324424f924497371a5434b860f1d961b8c89f86970d2a457400680191736256a89fc2150d2a3b2c37184c10f0e4a243855051961a2b7c8458aa89d971a5c34a82570aee1f54922861114a611bc94c90d11bb539de328922a97371a5434b88031735095e3ea82570dc21dec53d8df11cee168c21589309be31a5434b89309a47033c90d4bb18dc62ec400844598dca116268ac21523b91386174844e84af15dc3ea8257101e138468a480f8db2127c02d880f0f5534563ea82c925263fec68a44e184ae1f5434a86971ea6138490e86110dc61b649668f2f00fe457440187ed1d95095e10a82571a4638626c2c2cd0f2d348e3ea82c90636413c21382e30f0a4da44c5480f85d612e22fad16f1221095e10a87d50d2a1a5c64882570ee237c442391dc85b308441a2425785b2095c6ed884b1a45095e20b86950d2e13843ea91570c9e182c30493250f4e0bac12b92a729f90b662fa82d9264117d610a86950d2e138434687d510e237c43c392a7241d0b6610a868d0bea376c32886950d2e138434685770faa16a406482d91be2203c8ce42d99d6a200c8ae807f0dc6294ca5b4215842a178c3e088450aee2fec4ff8d1305b21b843bd8e810e0e0c842c242d9842a178c5fd87c1108a344c6ed426fa28a142c871806520a108566c287d504de0854370877b05b2493c34a8697227e24c490e93050e61493e3bd86e10faa168c7c592511f2d44fe10a82d90aee3a043bd86e10faa1a5434b8a1b0c1e24c42d49299014a4dd216cc5771d021dec37087d51f6629ec175923d135e4a9ca40421584de36142bb87d505b21b643d5913f0de6127c9228f8b21c6487468380af0e12020c10a9096a48b1a5434b8d06a27f1f542bb89ef8db21eac8ff894585d627ba16cd24f05b2251413785770faa4a349229293002a005c37187ab227e0ddc176528d928a0b649278ffb04de36143ea86950d2e487430892cd1d8a22948b580650f7e4a343c385bea49f0b647fd85770faa493c16492931a2b1b8c68a9332a49f0b6492787d50aee) (ReplayFast.packedGroup 6 0x1e238dc2db0e351c5e3b28f1684db1f545d288b10a8e1c5c5f141cf9c321b641ea871501561f546dd857d039e484403e8b96839f0b6c36c8009043207b40e7886b04d90d465d2821311620d445f148b184260d1238dc0f5249d1c5e36c94b11cb604dc99291d28e2b01ec61f80ab0faa386418d904f084e0b8c3c2898b0286269c1d69063233207043728ebf0a421be47dd470f83462a2a338c0291709024e0498b850e2e2dd2049c0931f122ae2308c73b1659135e26b8b8516ea1c5459744d789ae4c1459845f5966212445bb45e596762ecc5b344db802217d2055c07b04b202ac3c3807b0faa446c15483451ba62f6c6ed44d78e1e1c6a131cfa304c502ae03d87d5223610b470c407b8d2e1a54055800f254e00ee006803b073e244403d8a5b12b627a4838439f8db21842104c00d001e498a055c7d501561e0c3708208870b00bc45842c38dc231b2104c4510e6102ae3ea80ab041221445f6420981561f549078c3122fe02ac61887d5241e1ebc90340ab8faa02ac3bc820928a621346f3428d8c724b4a104c0ab0ef20a34104421789b61e5a104c0ab1c3210b401291dc81ff00a458340ab858602ac3ea838516a21edc1cf8aec815700243c386970d2a1f5436c8f1b04120f7c3838cf10436084410b88450de6481490e84d709aa1eac07f84a30f8e02ac05780a507064b0c08f81690ce10e161c280090586037c34b86950faa26bc5a78b1916e629ec2f285ef28e117965818b1915a2286c2f28ab494f72dcc00480df16061a543ea913f156a286c5688ddb108a4fa250dc2bf0762077c1a6874d1cae2e041fc884519e126be16187d502420e7e1cf932c8bcb51aca8094050bca0fec47ec7b727c91796a028ae7157e17946e3884515e117967428cf1150a0fe47bb43858012179459f42098f0e1a5c34a87d50db20e1410445ef86ce0b6c8ba45e5966e1e1c99186d90e0e086c72645339fda110a1c2c6d9068a085c308920509761d72161c78700522dfc5c2873b16ee0a369448344842b4cac5a042098e0a051e90e86f282431cec7be40a38b162cea004c2090012028c34688531905028e00487d501461dac090881b058623f440841218012028c3b5838522ae048442a828c82430e148ab800901461dac7b387d51f3e051c10493670aee04844d7807d253e0b8406780b3031e2062090c38522ae0024051876b1ece1f547cf86250586051c10a8209228a17bc4d7807d005220641fc8185085e432c29985e5019204824d7c0a3042a082400482c3070a1dac8ab8b970ac614145cd46078dc228fa2f7c0090ed645145f0938922b90e162bb80a3176e085416187d5028e00243b5923d172d0b0e0a380a304b3020c04385a30dc20f7a0a3c2150146051c12c919c851b0b3c3ca42598012215495d4147842a467405180090faa0a342bb81470412028c3ea8ea704b2125c2f7807e84b315dc3ea8ea704124d7c07f4147814600243ea8259028e0a368ab86071dad096610a919c828f00248a289af07de08240a384970d2e028c10a8259051a06d40148b5305862e9c9b542c38412002424b828d042a4d9c3b5857700d2240476692a500fe16943d380a1070a4ac2146cd8114f509669b382c3120201a403f8d83036a2e9a0a3c2150012028c3ea814722ae181c76b919c828f08548ce81470012028c3b587d51bce1dac4094147842a46744038009228a26bc1f786970412028c9b3876b042a1f5450d8b9300d2240412c92a5051a1b6c0fd81471c312e9e09d8fa09727028c4d78697001215dc3ea85a9253203342838a7b920201fa50dc57705862404886806900fe03342d449af842a00240518029236d23f634b86950012451410a8dde84af005412b464f9b8651422eec2870f2d170e2b1879284af095c6b3453396da2b545838b8b163a2a6c93c90fb1f6d146610991608943062c1cec64f0c45028e2e180a2870b10b41ce4121824214cc0238384873b14648fe42af948a40445204147858e0aba051d16f00131f540a3868d041231142ee800901464072004c0090faa051c3468c450aee191c5db897f073a08545cb818b0b450e7604192a8828f051c1ce84a08e2f1c5c55b439d80120e742f781468f63427c58445ef8d2a1a5c0068783041215dc3708e81143602942f785a48c1f2dd45b38a95156647cc4fd8b168c072bfc5438d4115e917be26a8704873b051c1ce84a1801215dc30785a30dc22edc8fa83de873b08240048147092e1b843bd8df1266626ba0a3c009073a183c0a343d58faa3efa0a3c39d001215dc3ea8bb712fe18741ea934b26be051c250925f25f5128610a81430f623e4a0a3c08314f6051a1eac7d5073a17bc104439d80120f542508607073a1f5436d933d1eb21e0ca07439d873a1284303915700124aac301478f97222e4c56a4519885a352a250c0090dc21dec6f883d500121dec37085770faa433c7409299014a141c03f81c90e0d0f561ce86970d2a002453d937f254e01ec924439d8d2e1a5400485770faa1944868839d2532141c1ea4481814a113a1eace810dc21dec052844f1a0a24c21cec39d28fd0026004820920064912004c209001212943c787d50942376c328936280131e3c00482090aee1f5494686d90d3a120468084b88013376c3c783d500121f542bb865121a24d7c9d892fd0a311e3e10482150f1e))) (q (q (ReplayFast.packedGroup 6 0xf8c62348d190b647a23eac7c70ebb0dc471d410d821a038c56c8b0b128e2c841d88a9f0d462d1ca318ca5120e354c93b943116420d3c0d186a3171249dc7b4844507f20afc19982131579043656c8b0b128e2c841d88a9f069e068c3e7875d168e350c3288577103621645c487d51f8e2cd42eb855b16ae516446885a9261e02d4339810d1f4a1ac2468c49f1ee6073a3eac94716ae2b645858b2107622a7c1a781a30b823aa4590945915b22c2c1d8875d168e15dc32887cf0faa3f9c8688e0b0bc63b147fd8fbf1f5a4b023eacad916161f3c59083b10eba3fa45a3475d96422a7c65c94628d2f0f0c15f883921ce10fa346c83b078610e41778c2124ba19260048afc8c170d3c1e1863117850f5636d86f903ea07b489b852300d10d763e792dc84134e841ae41cf8db21eaa055cb4727b62dea00ccb09160a20e457a400980121f5405580190d1a213c4088de1071e0b9c8d286d5215e19241ea938b0412073a004c7d501560064346884f102200246f0838f234a037c61d8cfd0c1637bc85f4649803202ac85787d50d1a213c004838f01be41946f091a50daa0b9c6ed87c10db24a3472d85e90c4619242be84a90de502ae00c868d0faa02ac01486970f0242c45c5881110a62e149cf8e928d2f0064055868d04da38621c8cc8d0f2909b62d1842d04d902ae1c880ab1bc10e4601483911f2602ac1ea8e188d2b2a1c8508ac08c17006434687d50022003c305464f884e20522dfc3b11ec623421c8c0190d1a1f54055838f8f0e2042055c01910a6212491540798db21d7200cc07910361f5400c80ab1bc20e3c1c8869718760b9c9044391801a0044007897b13d24c0475b438f90362fb46788787053e1e5490440ab803201e440d87d51caa49fc70c83d5073a4444327401980f2206c3ea838f07aa02ac6f0932d13d20034008800f12f600644219457132502ae1c780ab07221caa055c07910360f543ea884122220e7405543d58faa1a5c6f4439d8ef24e321c7ce19128e01e440d8e191bc20e3c3ea839d21ea0b9c3b885bf0d2e3e544098095053e33d426c870a873b01e489a91f9108654021c8c6970d2a01e461892a71f260034007897b107a23e400c438f8012037c70c40ab9f2646ac4bd407b8722087203cc00900f2037c055807b071e168c3ea877b102221441ce83d508624944370870712ea0e449c24975a16e0e6471643d594be09b21c8c1c70e610e3e0048079073a25d43ea807b05ce4a3436c80df0156286c53793d5177634b41ea8a3b0f0a2e5c5c9842f0f523e746158e1504324b14692832d0c4a4ea43798483239e29ec9698995133624cc4448587071e44641e1839094f72d145b78b09153a376456b4a6f801201e41ce87d500f60b9c53792e925b21cf47854a6f801201e41ce87d500f60b9c4ba8a1b015629ec5cb8b930db23e7461d80df0dea07440f694bf1e1631949698e7314de26525cbc6d9147e2f8c1cf4a1b92ea01ec03c8a1b0db24174a038a7b0dea0f549e54a1b92ea1b640558a1b172615f42bf8dd6972700241ce8975251a1b6403d87d50c32188c85b8137284601a253dc00901be1f546f088511f15286e0088d0692eb0e7403d87d512ea390440849bd89761b8c6159148935f49bc96b498b88ee130218ec3fb06720c724bac39d218e01e2305c00d21c6430c006860b0a150e7603c87d5108a0e7436c93c6873b01e403d8dd30ef61f544228815073a10bc61f89319aa23fca26dc7b715bd0e761ce807900f6374c3bd87d5108a322461f80ab001a0e7c26d439d80f201ec6e9877b0faa2114644881517c6062c3e0839d0afa130426a8c9100f201ec3ea8845102a374c3bd8be3085e30fc2ea8e9d126247da4adc7b7162124c63db919491470304699486b919248b238ac14321c501e603c8a5f00f201ec055826d1c311a066148ca52702161a338c6e11ea918160e3821c84db168c3bd86e1085e24c203cc02904da01e49194209802208222ecc77110aa2042136c07b015600242e5807900522db458e8b8b168618e43ea86050bb209b45838c7d132a24cc2c58587016a120c70c842f1f261e1464e86810bea19c419191628d031b6438a467185b610bc2fa85190ce2456a2ecc7d500f601e430283f90012172c0148b5316da2c745a18b8b0c7202ac2ec89530d022dfc53a8a3113d62b546568995131e24cc47b8ca110ee09b45838e19085e4d5c7c9825104a6093429688a28c0b2064302881484db01ec1368771209e38622eccb8b00122d0c31c8c2918c2162c65687e718fa02d456a83af23862c1c16e83170bb207b47c9921121351c563ea8daf0dee07b490846718dca284a2ecc7d5028610ac1d3426d8faa01e4438807b191202aca438b9680f301ec3ea8079109620546448029277901e603d8c3f00f219c20e7c42f23ae26f490c40799c321c5403d8c3f001202ac0148b6d16862d4c5bf8b1d160e40240e78ad504da0ec455c900525e6244403c8f930f0a17640ab8f211662241c485871f119222841c6872721e101e656a8ab9200a1b641ea8b1d0faa10bc40c875f184601e438f886b166124461d883fd04a23664790486b9c7a25d203cc173057e0ec451889eb00f2242448588ed11423cd4767879080f305cc15f86d9146227ac22289fb032e2a6c07a8e15032a25d409b914704e23b3c3c8897111da) (ReplayFast.packedGroup 6 0x21943e085e9086202662609035013110c64328d711916378c2188e270ee24bfc10e870a886321946458d711bc641ec3cf8bff1b5e1dc45ed88130e161a4c15484309bc71b9438287711b5d375e7ba8eb1254136be4328c8b1c4d366e5ad8b6319eb1d0c5ae4bbb9d222d224ead0f30b1a2526599849116f11196232831707d227742b494d688cb0c2c06d816d0fe90fce572840716250036654800c81331dcc3c9400d8db2003404c94ad1e35026604c88651bae003204cc00d0db2322c6b894ad013106d65478b4b1b362c42006c6d91896003464587c101320fcc2f185e903690fce81a84c101fa0874a0341b58db2312c0068c8b01321f045f38e450be103f635f8cf481331b6483c8f1a801b1b6425c82e1189652645ff885910ca03f43d58d01014e02b400680690de6128c29281b51b5e1dcc3ba84c1013106d61708ccd06ce17c4189846529060fca006c86510b21b6425c80fd1a020b843d5857f1906213476c80ad1036312c5ff8065001a3c6c3848de31bd21d7c3ba821d0de6520c63f8bbb09520fe4a0581b50ff6269435b86ad20662c3c0d18a8c836b2e3c5908b6513aa2af2006c86510b21b6425c80fd1a020b843d5857f109a02c405680a718962ffc4a4800d0e0611940da83151b8f0d9c713446586f2502c2329212836b199c36c81b502e20c243e385f1147e086c7134949810a252426049d5953e2c2c1ac916892931b6437984d51b8d05064a486ac81fb213436c84b90f4203f40a08de701ee389a0a0c0fd010602143d0884d10b21b6425c8c4b293201a437984a30a4213047a88709043a520c0a087de81fb1b6425c8c4b29322ffc6f4800d01fa01a437984a313aa4872006c707280e1dd40064de99e361dcc1cf40fd8db212e406580650f42213442c82e118961c0c6f4836706f2087407e808708a202cc09c813b0a121ccc3ef4de98e06032c3d086d905c2312ca4c8bff062605840598de9281628fc07e82a925c137a626089d5810e27526f3c2e1026648c26f2c7b516e1377e5d481129baf1b6437987750ee6312ca4c846f093212740088709009a01a410e8ccd06ce0b6c0b28dd701ea377a6f1cf1b0ee237866ec8b709bbf034408e4dd98f662d2a6ebce8d093217c20a0c2db01ee050463f80b323b2032c29480689b8f33346e1ce071c4d36be38387970d7e08726ccd0531ef20e9a685c7dd1a1525a698187b515da2b7456d87611a2125865738abf150a2b7468f8ada80830ba44b4403d901a130c0558b4716f624cc6d7803d00822dc44b081df1b3125864998b7b168e130c0558daf007a01045b8896117d633cc6cccabd0b1a161c0608639153e51245c74041807a130c1778d9916421b248a7931c807b36bc26180ab16f62e2473d803d16e2370c60d403d92c22d1c39d8b83123e156c2688beb007a07440ef81e1157a411457988ed126629f44f9874d171e161c3e686251e961fcc44783af214201026e1cb4716f61cec5c187cd1b5e130c055893310b63bbc2c34daf898648d26cccd8109862d1c5bd843912c236647a68abd03be33cc5f54d9991da518a6c1c0c10ba216326c0c3c307622e3c64d8b0a9acf1e8459087c706e6359c4b5c6250b4a168406480d3094e127c2c9c59312d5359e57983c30f3e37dca0d89949a2b34543788b570f4630aca2c4d15894a129c68a8cd303ed35463d084a700d2345456c81d1094a2cd424f85df0cb216943e087c7016a03344348865066e25ac5908b8903ce0f0c55e82f51a971c7c15f88ef1a8331ec8554d238bbe436a68ac0d71a0b07d40344cfd8f3e21644bd942d0fea1f0c143823d08ae0b4a669c79f002e32e60df820a89c30bac27046f7894a178c7e385ab0f4a02d437b81d105e932364769021168d0ae667482b9017a21e2316c5270f4a3f1a0cfc62d033d320e7288b6316de189c5a24c47a99a2ca42e88a9298771f4442d87ef0fda0f6c3304c238dc230aa60ac84517cd2f863e38213119a046416b4bdda7a616325dbd50b0a152ece0c8869a8597091412182cb03f92e9e36c8cc7174a106c5ee4b97897612642724b93968a2d545b186271829273e5ad874d16bd1a6e34d80090d3d0b164e7858a842308441628244947708cc38449cf9ca2189c5b146458f461e7c71582131cdd0f5e15983fd1ff9035e06b83d70bc6129466e8e8903da297a1ebc0d700c62cd451d8a9f17262c8453d83d7199a2bcc1a189cf062e526c0f68abd007e2e5c312865922ae058c5b886450bae068c52f8e89093e25ac05980e3022222dc4aa8b9b9db21ab252fc57914bd2e5e2d585a5093e297e2bd896a939f0f5c06b8063139a1e942bc857b139e25aa1ebca7b17262c8451d8a9f166a035c03285b30bbe2dc40d186451c462bcc9368367157a0c4c52f8359007e27741eb8b651db22e3c585862b0d5a25544ae88b7111204448378d608c8b018c032881b24aa27743224a5f94f62e5c2ef8b930f86297c4364b9781ae01946a189dd0f7e0c4a5c9c3751d9229ee16d8e2694df0dd47644a5f81ae1b6437986f5093e07b4747896b0af6389c36c8c4b17fe018c1b3831302c202cc07b8d07044a021c4ea8f1a947742740268a1b81ae0de42f3915302490a6e169829b053e0e924bdc9930de6021c150897b0f25264e3798e710f3a25ee26f8f3692eb24d4614892112a613442ed86b291f3)) (q (ReplayFast.packedGroup 6 0x1aa44a988cb0fce0ebc2fe85ff09da049c21b928705ba1f5c1d58281053510de3e988868863381c2d989990d6e06d2185c26f017e0de401c830b153e213470387710b6610c44cc86b71dc110c605f837904de2a7c3b88e07109a003454a87e100722ffc3a19373152e0b7446e8f511d021e4c26c847928850c2e05f836717fe53fc2e0826f017e0d9c01c830303461ab44a98c6118fa1edc5798adb109a1dc43eb8e411ac509be05f83671b5d0456031866c817f0c0c4a584371db20c0c4a58115086e378405f932f168d02fe4a587211aa60c0c21b91bd17fe003401c81151bc21f0c40d826f281610c433f80be84df354c4a58303086e46f45ff80390f8e04543908de10f86206c2f8826f0cfe2c845858c7d132a24cc185426f86061f1c08a85f11aa6252c21b91bd17fe00e43908de10ce61f0c40d8b5716222bec5478d6b06860d645718aad05b627c461582130c8a233437086e322c609ba185cbff060600e43e3894b1aa6045421b87211bc219cc3e1881b0b6619fc363858b16422a7c24180b503461edc57982db061648844f893af06261acc900828b1fd6153472d861b0c3a26f477f87d90a151c8621b811512960c0c25cc0df1db110de08a8437166e10dc18184b9169505060d1814089732ffc1818d530f86206c08a84370e4224cc4ca938717fe003418180390f8e354c3e1881b086e2d5449989950fce0ebc2d982dd09720c4a481d1270e5d12e66148953169a06d48be80c7169e240c25c472197fe003418180390f8e354c3e1881b022a10dc5aa85b3169a1c8416e80df0b0e0b1424880b5164a0c4ca0583af1b5206d2390d38713321adc05f940b036916b67a38954886f354c4a5843722bd116639285fc886f10dca05800d1aa604544a5803906062ffc22c87b3168e02ac2188e0501be24bc5b288c30bfa13b46658eae89733d443b487db1da228ac397443792960c0c21b84598f662dc221bcbff129611644a58e270072252c6a987c70b661f0c40d915f06161ab40d1948886170b6c18187c7022a17c400687c3103616cc4a5803912aa254c4998c6118fa1ecc5bd8b4716161d0c2c58b83016a1b843b48bb90fb644149108c2b251504564a58e27022a354c4a5800d05b630ac3708cd2822b252c1818de117fe003418180390f8e252c3e1881b1ebe27fc08a8e2705b63b642d98437169a2c445568f8d164a06d41ac803f03461c64185443797fe252c21b84598f662c8221bc00d060600e43e3894b0f86206c7af89ff022a389c76c85b30f660b6c55e8cf3153e2cd41ac81a3007e1ab4185c955116e16b49e98112822b1f1c7af8d5312960c0c006811506161dcc3ba8437002e004453d8a171426166c5fc8e26886f285c22c89ff142e12e4889820a861715dc50b89ff06160b34383870509724f2ca2184c105be469c1888085062a1f7421b859b0c350c2e2bb80170dc63a6c383846f097e4d2c185869b0e421e8c16e926a8e4315dc50b938f0f56166c3ee931b0c350c2e50b8083043a0b6c5fc859b271d04560068a1713fe04547fb82cd2a163e5a166c6e525fa4b34040915c822b00346a9894b0ed2334a01cc00d06160d9c16d894b1aa604541668a1700724bf439085770f561f64669ceaf1dee1ecc7084bf9a5c6476463f472186160d9c6a9894b060614943d986999d822e3a292cb4b16aa18ac5a4403986160d9c0068115059a285c7af82db01f253141988773043200e425f8e9a859b0c2c1b381151ebe27fc0258d5312960b6c312830317fe0c9c61588cd041e0b340f2818f22e210cc920869900ee14943d98ec08a4b14945a5411586160d9c6a9894b05b61894181800d17fe320c390940b1452045461588cd1cb602a48b84a298f4a15f47ce82190415045664180df05b60d9c6668bf9022a0cc463f8a290436062c2194bf9a8160b6c1b381c52442334c5094a29a5b6320c06f82db06ce18941988c7f0436382430e87d92102457a390c30306160d9c6a98c8301be252c16d8625001a2ffc9d789f11cb639dc181862506160d9c16d8d531906037c5ff93af13e2396c006861d0c361e7c3ec950b0e420cc410c8a29002a2edc0338bf88e430b6c1b3800d01421c8410c818f1a49028650980a1145139de16d83671d5638246928c7f04324f7400a8ea09cb71914466861d0c4239662a08bb286170c2c9d98e269bcf1e942be857f0972083410549d9a61a2bc2292c62516aa18ac5a49349207e2762185c6250606379c1858e271e16149489a4e4d8f6e2d2a720cbdb0f2610ac29d869a8a4b002429249b58aee488c4da807d2486487a292c62b1be10c2e5ff8d5310b21fb43d08e4107d20c2c4ee94d70a4a16a2720c8590fe937c657287b71691379e1818e270c4a00244878c829bc71ed45724ccb8dc21da481b407ba7061d0c5b486e10ed21f6c015807b0e0d313e3e88c4e817f485c5aa8b4d256e2cdc59280bf270d11963d98eae886349540558b21161643546658c7c86072ffc4328c1f1ae21f043e185df086200541818de324e21e8c2324de390ca322c6b88431002e1b8c6f387691bc5379e4328c8b1ae210c400b86e31be200346f38eae9be321943b88707043a0aa407e86b5102d379e4328c8b1b5d378e383821d0d7e1e526d7c7f71c4d0c0e2188865191635c400b87c3001a0c0c18681f927b21e543b88e268863) (ReplayFast.packedGroup 6 0x18947ca8e851c062a145768add157e2b8c421906689cb1edc5a88ac91622210c6ea423b81be199c3e887c30f820e042f88e251f4a08ec6b1881519e21e1434d818d09ca3eee1748ef18b02469a272c6670fa2253c83186e309761ea4778937c847710ac214800f0f0a458464485450a76417478d823b19ee13927d2c77b1b620b0c3708027032628fa7d0cacb16262d646ea8a909f2f10ac214800e9f2b1f0c3e083810be13e4e7019402897319cc06f86670fa212e45cf8815055a10ac7c5c785001d3e26421855b19a53e1606f8c710ccd3de62ef86590b4a3e04066807c9eeb25fc81f807c82cb05940d84d798fb6099c6bc4f739c5a449c39942d785ae020c8f74f698db23d8a32cc65923053d8e37a86f303ea129c0344f59953e3d563d98a8e93c31ea44f04415882a0e927a5c707280e1e227a3c57f0afa01f2797cae50c4e2b9a792c6e1001e294c8354f178f4e0b7c17092f09ddf217462c4ea98ed2019c3cb851f1d5104de3ec81370c413b5e3ec923c9d533aa476b87328ad315a43c94ee18ed21e5276bc3991d793b4e1098ebc984b077c19d8d93184a3d0a766c33b19613b162f58bf49d7f1dd43b9800e9d7b1b8481d4eb7951e2ab45928b3728322d32754c6e1206d3a9e4288c169d432d542928a8f15922ab46fb90fb2925399e5bc8713157536b65af8b5115a62a645b58b870b8219d40d1862b1b59367e3e38dbd1da5365e4ca893f0b61357642b8bec9aab49fc3e588269a7706fc10e4ce5964200245894519885a10bc28c800e99c71f4c00487310e5e44bc033912698831b646208c2a99b718647d686bb0d3d31063d38fcf0de611bc5d24937801e1a4475e46c58e3e31ec4908d951cce133202bc9ff094a301402b84eb0d8a3f1c2d587a5126d025e37a86f3046a16642948096979f1b6c3e68a678fda1bcc523c5290b5d268e217800e8e530bbc1d882f70e52512c8cb459596262abc76e8b5a87bb216c523425ba44a204c2a48814822f0dd46194081810e10d203fc0d10102313c42c884510ba216c40d807f05ba0f643e8811716a2096c5a683dd1a021b8480d43dd96922d2c76c8f49166e189c0da89551266162c05a8e27054b0d9c189425b80fe2a3c627885d162203445a4885916a2216c5a588451db2020440d82dd07b21f44a4d825b0db22ab47a48b3719c6189c05881b51b6a25741fc91da84b7020462782dd07b215ec0678d9f062607d43df89a90b49045e627885b108a034476c8081103601fc16e83d91d421ecc5b88b65153e068c2e08117168e189c3db86ad15e625541b38933179d045e067831306ce5162068c081002a004c627884510ba00d4068903f1e5e4d7c69d8f5281033554627884500fe0b741ec87d101a2459c04089a90506096c18b807d0b2a1b8c6204081935e0704141807d022e020436e81d59aba1bca08bc07d01b601a408b85291d15034632880348103018c0b6811680ff0f643e887ef108a0344713407d810201fc03e800e81a32164422885b10360b741ec83790626031c0688ce501be0c4453381c1050652a403481d516ae2d1c5b88b6517120a941ee88fe854b526ca028b7b166a156c4fa41d585ba0f641bc831301a20c4467280df018e299c1418069038252a442d88451db2206c3e882a5134623fc7cd826b0dce3f9427e872f0ebe07546da83f90ff507560ea871b0291299e16e83d90fa2299c1d584250291268e16e83d906f20c4c06389a306210a961bc83d905ba0c4418980c7054a268e6cb81ed29520f7636e849d0de50a9642d837907b2339406f884505ba0c441898ed9016a1f441528ea71696037c5ac89a11196268c49980a30bfe3c94093940507b90a964d1893306f20f6467280df10b60b7418988451db202d475382a516722d242da858a934b336c6c742a5934a1adc4d088cb134624cc16e83d906f20c4c06880b50622216442d881b0fa217fc09383ab054a23fc0e0828304d63f9403485290a4e3adc3548ebf0bda3aa275fc58b04293ade2d992171d53011c2754ea78c4a3552750c85d108a3a767488b209d273b4ca644e918f662c4266dccdb1bd93a3e10584790e1139ee3e688f899a7068c2eb86b28c23184459549898a2a161a468c6db1f8921ae3e689888d13189c7a241998f521e84669417f8db21c2205bc7cb11a1027e3e688d0807704ac0cc83ff0d1203ac435817e802304b407380b72086027c478400f801e46cc286400f8022003c01d4e418bc63732708c5e920a936a6427901499a7105c1d34ccb84be11521d4c377017d0e8e1d487a3074531565a38639171d2fe64a4858686171e54185879284431afc1104bb98cf2375253dc2db06ea349462a8219014128ae3a68b62942f1b6478d89bda27a1c22390c8690bd251a2300c37f1ebd15b688694968a6b00245728b1316be2d743b5855e886329840048a7c8007000c04e86010bfe14d427a42818cfe19d4579800915c909be2ef901c80f702fc1bc837706ce00e4181800d17fe09bc1408b6716e22b9c03d8e07086226642d986730d6e1edc0da4281850219cc14d8431817e0ddc1b3830317fe2134703877105ce205c3cf87350fae48941ef80830f2613643ca830b8ada019c169429b9b8e02fa140c0bf06ce389c185800916922ffc0068303007202fc1bc830b0862381c2d98771109a0ddc3ca87930a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216460b94dd221e40543ba8d3b03590f7636c86f51d8a216480a83031aa60e0c0d6821903ee0a2c14387f507ba1e72246c691091934562fc8f8899ab1b6437987c307063dac50b8cbf993212fc90e4c458b02016a52fc201035925ae38f90f0928b0de484449018f96218a468c5490d35221640f871f06b20afc1d98401110a300229ec77b1b9111c65cb84bb0ae214f478d42dd8f460b74170913708e201f23f2c46308d20a7c16a46f18f9a1b6c60387ed02de3b2c03446938d261b6c3e680df233214247f28543008a3d6a349c6db0f9a1cdc95789f7233201147f2463d8f9a1fb45f2852911a1164e00b847d226d1236349800e86af130481a8cbe858f15140c8800e844b084c71588cd031e39bc11291710dca1c2c07982c7206a012c6c281fd04850b1e109870b22c6003c1638217041d0bd69058ed3299e3aba13cc36f2371081e00b86e5041503662ef8bf4819b533c5c780cd16f63b4c8f140cd9c0621944338b21299e0dc43e38b570b66040468e804b041e206c066904516e2068c5c783c31a3a2cd40f881e701b218fc31e820681b32dc43f38995133223b435b86ad1db2455c06c420794be2dc40d18b8f078629f451c89f30c4a3b0406c88f1194a1adc483867d1cfa11141fc8293040e2c2c7b2889f04f2224a103c7dd05c645dc2468d4d13ca490206cc1d10aee2fbc17a8b0b1bfe02d46c686f10b5103361ab833d069e2e345798b2110ce380a052c0cd0db60bbc37984a7014a2e3c3e6876d0ca23f9c9268fe4814b1b6c37a81d1019a2af43e0881b12022c2c2c180a5153e081c590834d12d60602052cb0b07721f8436d86f503a2033455e87c1103624047ff8b3506a60bdc0c088ef0c4a31ec2d280d900c6164c052816919aa1a620b4c86510d22e2481e8b2081b31b6c37a86f305de07dc3f28d5101b21db2066c7c11036240458586db0b0619bc57986f30dea129c24f81d103e2079c034807d019a16943128665171e06040b4833d153d240636d8a5f1bea15dc3d082ef0edb1b6c37986f5255e27dc347c48f0a861cc2335cb7b0b2e15dc52f865984ce1b6c3798f95091e1a822cbc7db0db63ecc4a28d4c835b501c0a38708829f1db43b7800e81b3005c00985970b3a18942fb8659029e019c03183d1095603645bd874d171224042b581ad0d1e1b420a7c59d0b2e17dc32c87d90c4a053c5bd874d1712240480c8fac829f16742cb85f70cb21f64351851d002618942c18a7d13e6129c2c9866b029e31147cc868f0eaa24045c446598d4614743f0858314fa27cc5c18eaf0e960f447cc814f0cb11f963f286250fc21a646bc879f0fb23abc1e886f51a2a20326bccb710b2e167405a87e11fa61ba47b38fcf02be05ac0698d79153e0be4652890700522e343d58fb503862bcc37a904716f62c843a68dcd17113d9e3f08fd30b2e167419b8fe10c423d9c0698a9f06ae1f1c5c64f6789fe004c2cb859d0b2601a45bd8f670e9a1da45c44fe18fc23f4c00985970b3a057c2c98b7b0e9a2e24480818d0ed23b5a7e9ceaf114a129c1e8866a9f9f004c2cb859d0b262dec3a68b8912023eb427f80690ed23d9a6bccb0b1bfe35e44524fc590b64f327d2c85d182e389a39cc7390f813e6e2f4886c810302140404f958f421e9439885430e6d3e4e408881314d6064c0074d678786416a47ac7db084643aa18ec2bf0e2608a2103c601168d05a65a385e702d205b61bf87c682d3179c06b8ad90f82206c74484a515e619745b8816902da1bac5908d6707860ce46568995133623b447a888911c6427455e804d03a6047c071880f1616375c103831c8b2716847c084a70b2530ce1bf8c329f0b1e2c3518b2124ee43c27b0c36713e236ec03f81c51cee50ca742cabd15b201fc5858a9f0b061a8c71d836705b62ed43e789f10f5636ec8d381c50dc61b8473b80a127fa438c63f8be1810a021c2194bb596420afc0d185cd0f161a8c93b8b651db21ab44a9895d119622242ff89fb07160cfa26ec62716c904360868b471a3a389a086c75d0b0613748398b71176a00d47e8810c976b41cc76c8bb5192e2c8226ec3770f86137483f8b4689bb0ddc2c1885d09b92ed621c85830f863f4440d885b16e21374939862716ca00d408644dd80fe38ec156c0bf28160b6c61c832704263f840c781ef0866442c15684dd0e1528ae5da88cc92eb1d345ad492b965e3f4c599489194562d6a3a7c74f12e912e65978ded16e9011606f8667008a211440d8f8500fe189476c84b924e6223621a8efd1db237643d98b110a23375454744358f662b220c5c3ab074a062c21a44b981be199c02288591f0a12e41718f9b07022f8225cc0df0cce0114074c8451c4d03962919126808b037c333823b299e44d47c980df0c4a199c03f8f85097208eca67878b043e3e547a4950101ca2b9455f8a851d0a4eb4060944f0346381c4978939185217c446188a712a6130c7d281130d5601142888aea81cb189406f866700fe54047a4838927761edc5a48ac9151e3d0406081a31baa24bc49c942b1186229c4798e071bf2044c7b085f101ca03a42618045111a22fc09785fe8a23224449585fd0a2213c42ae4fa58fa21dac3f787930ace46627cac0df0cce512411d4e85957e2a14a178af29c4b2cbc4218b0c847708ec7128e0315cd389611d8f9309723e1406f866700fe) (q (ReplayFast.packedGroup 6 0xbae2b98eb5010a187a166c00901063aac30f40db8076034400480350f9e1fcc4a3813d00ca13ec70580db00fa3c5c166837717390b3601d800901a204f43e794670fe600d44a38e0b1ec2389a09ec13d1fee0b345db413d8a861e249dc8083259a294a068c7cf0ca21fcc09e93210bce19442bb80d10f9e434494c8d4310ba0bac9af9363060a13ec8d3807c85d719442bb87cf25323ea44f68e0b144e4e420e4c16b05160c3c1f6413d81a219443e7835d114a3f9c2f1813d0ca21f3c2bb80d106ba3f9c2f18ffb0c32350c42d8fad0d3621740048be10ce622942f388750f7e049c01d81b70f4e0cbc3f983af03924c0c5c141c9801238ec4b489a111923df439d8b051c522bb209ec6510aee1f3c24f84a70db2082c8e987ab039204ec22740d18f9e406c42d80d10ca204f42f3849b21a227b432887cf00260baa24dc7cf203604f42f1885b0ca215dc01d8009114a05140a1869f1ff61864755869b262e15148ff8e9b00f904f63e786510aee1684452813d2036216c0a2800923fe126c4da469f894e466a175c57700120514175903f144e3aac34f911520c5406e6a180dea0332054644838f202310ac007500b908a1b645334c85a30e32124b1c1df0b92258a804c73d16b937965b587c1109a3792600c71f1e463002801ce5120153fae5b88b4716ca1a2454f4fe995f22a1c57b8aa528322c027f0cb5f165e2a645698b050ba242f27e9c9071f953f3e3d487a518553f0e7e18a8925f22a0a7e1cfc306a60d3c5534fc395860d645504fb795ae2aeca0c8b789f5f3edc7908a80808b01143f64e83961e2c5479f8a889ce32c7c54e8af115ae2dbc5a293bf161139ae5878a89158646a45894dc78f021e0c0074d8387061f0a26ec4dd168d32de36d86f3136e1f34a0b923b00fe3f0a64fd3bb28022b0a42ccafd15f22a1c7a08ac0851b2c7c5878b1524aa0a32278c4f1232120be37080271b62064c65b869a8e8b2a1c2eb8afe8cc32a042488d82896b1fbc7058a3a82bb2afc5518ae1150a506456f40e1993e2b9201dc85901c200ec7018daf02b900ee07087cb10b21f0c6e380e110b21f2c3e18661007505763e58e3a8077216407087c1105e179c2ef85e30b6605743e887cb1dee00ec3d98afb16962a3c5648b1114162ab201dc7cd0fa21f2c8a88b3513e628e453e8ad916e22d5c5c18b0b153e2c8455e8719007600fc0d18edd03be23bc478874518f6248445d90ab096a0acc6f0c2b9175d20be42c80e10f861f2c4178d8186e6389a64fcb5b164e2abc5658a91184a2ce2505cedd1956347a417c82f10b203843e183370f821f2c0ae85f11416327c56c8b57153e2d1c055931d20ae31ac6c08b20993f038442c87cb12c2282c417815d173f1ecc523ceb7159116e65608af916022a942dc8af6941720bc42c87c1060617c2417c0e10f960a6c0708859202a1f0c19b87cf0f9605744b0882f22a22b645bd8b71153e2af41ce8b4692c3380c713482f866e1fdc77b84350fee4f2477e87b303be2d245a58689151d0e760ef8688804b4264012839d13451e765448ac328322c3a059c0b300f91b064b08af28d2b1edc5644025804a1234892445795b61a5457c43dd9026064c5cf40f795122a9ca0c8b0c806f03dc01b42ed9bc23bf41ee82ed0f662b247358a8e87bb529c56c42ed954e2a845528a81155610044178f7684af484c2f8423d957e2ba45058aa281c3038442c87ed0fde05bc3e187c1047a01a44ee83e723320a243ce86c1285a17b42f184d914761c2412b82ed0f563e747418d6d07050bb619081c905d9095e0048fbf1c4d038642c87ed0fde05bc3d287c1047a01a44ee919905121e743ca8e710d8250b42f180e109b228ec7a88ebf0eea4bf47d78256847b21643e1816f00ce4fdc32f86630a4e115ca6b80451ae20fb20aec85907ba05743cf87c30fda1fbc0b7828908ae01a429485270df608f4a6b415d90b21bcc4c9815d0f81264e52387ec82bb05741ee86f510b21f2c3e1823d12f619861b68e2682bb0f7437a82870de621642ef86610fea05743e1823d08ae07dca6b8017193d137e87e8ac887bb1b6442c879d0de605743e084df1326177c36083dc9bd70aac6f5497b932625ec37a49598fae21444ac4f99902a3d9e210800e9eb7318446587e70bfe0ebc09383a29e572ad43a18ab29dcf2344409469193024e9434849bd937a1c1216ec2df05b93b2e830897312d537fe830845992a6232c22c46918d22003a6facac91dce19fc0048ad88de308d437a463d8c7a1bc26e4c1c91de1354624180fa8e1f1c3c58641d581e64cd40ea807c99fb4abca85848e8d3b160434e4c9b8f9a505a51dc7ed1e561fba430c6d91b8a32443e0901509aa264c3848a3b050e3c9c0fb43dd90c2326c42c87c30f821e7c37986f50fa21fd47058cfd09520f74237817f846a05fa64dc8591aa21ce2430c8590fda1fbc64d83e707ca14a429386fb0de621846c2c6df03ed326e42c87ef0fda361464d83db23320114a6c4d8590b21fb40b78e0b07da16bc14586dd19f61bea4bdc97b050e0b4a0aecc4b17fe21643e0949902ba264c4bd82d29af30b7c170807c9aa735e41f48d529af31f2c42487ee82bb217c330815d29ad354e3308c76989f0024424866887ab313c3e68eeb180e001c0b783d48197032c03e4c7589a631d26a8c6d90dea) (ReplayFast.packedGroup 6 0x1f6067807c827304e403e4133826601f209fc13f00f90326064807c818f031c03e4145828a01f2058c0b100f9029e053807c829315ec03e40ad815a01f204dc09b00f9005600a81488027004c0a440f9802603e2195cabb06562cca1c9c35907253b3621780949d733fe487b4eb595322a245408f21150d3aae313943c9d331f4c42b86919d861a4274acb6515e62d1c59086310672187a73bcb6316de19d45aa4e5b81e63352714c81b18d64822704c4e11a9936de33a855b21661ac43158cda9b5b19ac0524d8181e62a62623d4cd188e2cea64ccc9908e61bca680d3d7168933b63e988511d72204440a87811ecd336e5b78b1f03462a7266bc851181933569048dad163524de3e98ec3085e24da32ec65d1ef1333e1fd9168998b3a645448aa7068e2b72659d05115ed327e42787d3102a204c3c1848c98af2d1459c8af9151a2c3c8b48b3a8da73404751807c8da31b443df86d2936b11a44da846297c331545b84bb78fb23efc7da807c975718e479f43f18f8e0fc43e04a238012288c5cecf6b14a752744364a238012482a16bd40705ad1d163a28af6941f032c18940a5814a2b624f6c00f0efa28fa4d0c6a30cea26848d749b5853e35a24d7c4a70cc614aa329c0d30ca616923dec5790f42198c4d487bd04ba3e5428449a180122d7a4b4c0d524c91e6e3ed8d8c8f134a048ab47758256225232ac3410ca91c563e88c0707b626a43f6469f814219447f240f381e6184a32bc7cb234a20ba262cef309731f04a0686d91ed6179c5f38cd5058b3c9c0d640f381e647e212bc5e70f8903ce779825723f20dcc3eb90a705c6109c10d832f01e603d4862900122e24704382425780122d7c4228b87109e2dac3158b510cea214458d881b160a195c2d985ed0f7e179c5978b4118fa26544cc8933127e1adc2c382c509721ab426280b5032e47e42d8835101c6095a32bc7c706e647e232ac1df0c3d192e66282f68c3f36dc656461389422e222bfc86d0f85142e0c983de8a030f0c6fb8bab141d13ee5fd8dda89431ecc5a8449b83a24112229c0d520ed10ce01a85df17ea04f21f8c37d10d902be05080af05c10c6661e8453064d0b2e10382ca85c300d484e82e10bc6012c27d820703d2113a0fec1fd00ce50b20f4c37103d10c1664f8a85157e0d3c56e428195ce0a0457142ed8fba1c52170c00901a31f1c1b88e26806b03441c08fd103de03441c08009006a0bb4182844f05c2331c21987a71c550c160438e9485db07bc0688009006a04f43ba8ebf1c4e0b861c0800904263f3c32280f504f228ac70484a083df0284a6e8dda81a304f4a6e80d083d341140f78c3c81a3034400481e90096389c1b88213208a30f410381ef850e07f20f4c009014207a440d901524a907a605080d103d204f4004803503de0b362f48bf484c71c1c11b879a83df4fc49488743253507a600487d50bd24fea09ec0a11bb5034605080af8752376a050c0d101421d1c16680af05da0fa409e81ef06ee46fc18c82e1234504f6166804901a202843a380af05da0fa40f489470c9600ec00480350f9e04f43d58305089e07146668e7722764ff42f8870104c6188a1e6ce8516e104f616d844e815f028432a864b0cae1d1c01d80d1001200d43e786d90de60f4409e8f9d0f560f347ce8009015e11bc28094ee815f3e745db807d015e188a1e6ceab036e003c98b94ef0e0e11bc8b6821c85db251c16680a10c96189406882ed079a00ec0048035066249dc3ea8b4716422dc454f810d166a2b6405585b319650f364a380a10c960b34004803b24ee034401a93f106624de41f889470142192c1668009007649dc068803527e20cc41e6873b16d22a5c59f8f7715a10fc601d894710510f362008828866349dc58d8b8923922c12176c9470142192c1668009007649dc068803527e218947e182ec83d31ea42be857f135e07a403e42cd81420b3432b803b01a2002401a87cf089e0cc436c86f3145233ec23794ef036e1402198c3cd079504f636c94b0814304f406880a1059a113c1b9803b001200d43e787a50f5215f42bf807d04320cc419680f507e22f2c5f092f710ba33b49f743f1898215d495a413d889e02840688009006a1f3c98a83f10f560b6c09e43f186e61f3c00487a70dc60c14079832f0662492c1548c97086504f622787cf01a202841b98009006a3efc64b87c30f8e04f430c81b719b504f601d932502790d764158bbe859b002409dcd811fa1036e3d98afa81531cec94d40a18f9e034401d80db128e335c42d835d0276002400a8f17014252ec1e540a18afe00540098009006a0d9c16680a10152396a166c00918fe2fdc9258cce82770d7466b885b128e036c2bf80150076034400480350f9e0fc43108fad0c3202bc054813b089e0b3425682eb0d3617c4337849a859b0024166869b1c123e3c6cf43f1928e335c42d800901a200d41ae80db002a00ec3e783f11f464c949dc850b0a7e126c38584fb8426113a24dceff173e4c72227c0091c4d0d7606d857f0f9e1b643d580af0c42315c7a986f2861f2b345b38b291d9a2b9a0aec7b502ba2ba206dc94701a2036c00480350f9e1fb442d830f0fe6058430d8621144615f4755807d1c12184a187c00901a200d43e787ed10b60c1406d92d50f564b8c166857d00fa389c70a91d908650c1637186e500f9))) (q (ReplayFast.packedGroup 6 0x2bfc34689990d6e0b8436c816d150e3e245cc8af685c31544170865f8bbe316c33793ec85c315c4091865f161215445608af500362bfc2ae868d05c2347470e42e196122c0417090a88cbf154457d87b715b60dc422ecafb08ba1f0a2a8c5511c3916e63708bb68aa3048c869816d154a2b045808a870ae22bd41a785b90aa223cc4b48b09257a0bda2a8c219019e2c044cd895d14e600ec582873b0cbe2c0c37087cd0f560c842a887c48b7316e44cd895d14e600ec582873b16061f34445803b160a15c457a816d150e006c57f8f890d89197e2b88af502da2a1c00d85df0bc6197c57f4a738ae22bd40918ac100362c24a378a770d1a2c145858aff0bbe381a2dcc969161251bc2dc8b0492d323840b68a870ae22bd401d8b05207a1b1657b8c05108a146a2b8c57110ba305c70e45718ae22f0428d45719612190458286c50f622bfc41b86d902da2a1c091801b154a01242738af714e638743a2803f0ab63a9c5858afb00c22554379891f09061342273c5e3094a139c27584bd0ae11ec62ef8c5e8d8b1ec45828641a08238722dccebd23a9166e20e802682db179c6e7816c8aa32c045828afb28de1176422945e83f302d432581d119b905b62f38db90bce05b484e8aa502462b0456d833b00362bd40fc8b090caa4af43258fbd160107e62f38ead1b222c2a0d9c6d90dea3d8c0fa81ed0cb9048e70e855102461674666412386ce27fc091804b150e154405f82db00360c4c910828b199a16cc2ef846b036635c41938c3d0632442a0d9caf7160a2bfc2ad81d10516120c5528a7303f23d5c253892512420f8447089571ec22bd2091c36713fe0b6c84e85e71e1e03544b4905f009a048c1458a1b1b6603d4034845d0366216c90045518aa2179c666455186ce02fc58282db199a2bec2a8846b019e16a403e879f0f662c2c7408c5328b9155e1b382db065a2fdc0c7911e88d70d9c16d821908d515461b380bf05b6166c189922102de0a2c4d48b091ed242a203ec2db262a1eac371807c88d70cb45fb818f01f1006e57d801b15f211ac2ef8c5b28bd11ae28d8aff0c4a002457e862b1a8e2c22204c7d9176e25fc28381b71f5a1a6a0f2c1bf03ed006e00d86271b09056e0a48c2281cf3b8c611401b95fe16e400d85e9199a316c9f6401b95fe006c4348c590b71006e57f85b90606189400d8c2706ee35c42f586bb10b6012c6268b0903ca18c457e813d0fb23d1c370897f1af21eaa00dcaf715f616dc57a8aff0b720c0c5828aa514e6006c36c894519522a1c05c8935129a163405a8c0106062c145528945150e02e44cb890b06b200fc15f89c3149a282446f89231eae13342a885570966285c1b382db19160c4c40d885b109e0ebc5848b0b081210fa05cc359007e1b6463d86c51e5a40f200dcaf515fe16e4181801b10b6498200dcb0109222bfc2dc8303160a2a9415f8afb0b6e307c543803f06b2006c07180ed15b60d9c16d8bf7040208641178a131aae236200dc5b901ce2bec2db849115fe307c543803f06b202e41818b05175202d40ad801b198240f200dca4d1412074400d846b1af243fc70e40e78c4a19043178b0915fa3bac05040b981ce02e45d4c58d1752043a2dccaff15f640042f58a871f462bdc2db85831ff22c2442d87c30b720dc470e45b990b616e431e80ff28bd400686d8b091ff318c457e800928bd10263aa84089f4717a486d8b090c62361657e8c778012146a001c5c90c4e363c4aa89531266318446580028df70744a6f4571894a15c45cc86fb00ce3612316c4eb09ce14e42b8862d173130ce625926d1952245636e807c8e4b2134701465f9f122bda2aec83b10861572324d0d329bd0bae2d985ed05d516be2f68c328abb3e8c584451b81b62c2a0e4c5e70ca60e043e780a10d3e19449908fe722d607241f68289136e091c0238ffa85c32bdc4ca8029160e24cc35186eb05c22bf4315851b1bda1d1484e8af885c300241708b0b1da63ab228dc99500522c1c4cc86b7126618ac6f68af9213a0bae54381a30d5a09fe33a8afa82eb06bc1b5846681ff03fc63b884902ea2c043e5865f0db216ba0bcc6eb25c905d601d921482b31924585412f8f9a4d8c894806509fe0baa001c9c30c4e162c3f381590b0e146c526827f1126249c45f85ff0bfa0274236812f000605e40ba873d0e4a1ab45828951133a1fec58580ff0b0617dc2ae884d257a430442c455d807601ec5844073892a24542ae40038bfe17f4001812f00e613d232dc65b03da033a012c7cb00493f9610c80369a532e9c6944fd1892241627dfc849126e3b0c7d7c48d10293e8e01d8b049f3b009c3e992250a1636c27cac6e30dca4aca7c7c06907a20322099c037026602ca7c0d0950d353de642291029eef033c3d54ddf9bbe162a7b3cb6f0ab62e1a7b0d03d1f122ac2156cd1d05591ca621c87289933033c64c4f2790863eba765c8431d9515b6004856c8ce31da4338476f8ede49a21cdd267073535ae4108d6a9e2f033c7bc4697869a1a5a714cd7927b9359e7148e548cbb033c32e48878ef6221a651c34f1acd2ec600487d48c0f1dec303496b9946172a4a7c13f129d1ef6421896a8ca715dc329457b8af61ef22bec57d176127c62bb89f087430e8427048f585c623d221bc77b086d390e2bc8f808af74f047a341499c863b8a067c5790291) (q (ReplayFast.packedGroup 6 0x26543d98df71d5e05e497542eb841e012474b87e10ad60bac01491c3197617a443280d9001e13ac0c386d7095d0bae74b820f00921f848ee856b0bd2219406c84eb19ee1b3a14fce9b042f1dc4232420f8fc23a5c107837123b9083e1099163029238ac466818f001e3afc14f820f042e48da12bc25725d6154417786a30aaa0baa2aec639114515563f0810908ca09f61bf911c84af1f842a882571e560ee4351883b0aaa366c3158c210c9626544c7802104fa077c0e988ed11862dcc5128a690e9215742e985bf09e63c0c2fe455d8ae23a5c2f38e070ab915c6351855105de0baea6882eb0ab915563f080090aa915763f085548aa31f842a885559d5e1ecc08445518fc23a5c08487b70e4a08fa175ce97109a4c643f080091b3618ac39683b904ae0bac3b887930f2a1c14383829d0a7204245e187b70ba608fc689851ba0820c2a175c03b04ae146c5bc8abb16de4a3c2a882eb1ebe179c1b98dc285d7146c01d879f0aaa21344a58c6709360bac1c14555807611945aa455180762d5456b8b79168a154454e868916c6002423245518076154415c8b1e8aa300ec5a28ad7076232c459994470275146e08486d90f3e00ec3db823f08ca126e426932d0ee20b9c6338793085e14ec4f4445d86ce02fa20dc7b51d5d0d7e1b68c8686b71d2c3a194e084af477412b8337017e376a12bc2571e560d6c19b8ddb0e5a0d545fe91c284af0d6c1af83371bb62de455d841b15ae4a3c1aa91c321ae219c0268b3304ae1c645a2894917d6259461a8b45066e2d542db85870b1a02d48648c830f6600245c7441b866e376c05f91dc8833106420d800e86b70cdc6ed849b15762c7c1ad834d08b9126e19b8ddb1e56146c24d8b168a373cac19b8ddb0e862c6424dc35b069a470c05f872c86bf126c79594d106b24bac24d94d11e560d7c8e1833717fa376a24dc3371bb62aec54e835306be117656b80bf2385102e246881685d7376c9cd88550ee21e4c29d8539222e17620bcc8550ee2105c6b1410b8ee2371442a83451bd634ea00ac0150312004a00ad2cb0312005206dc85f202d006e737832c80333af41c883988007048c00c9261000641cc6c28aff08ba042c57c8e1b15b6000c6968a870bee006419b836706e22b048698859018230ba00cc0db0006386c56d812302162be400d86d91a5a2a1c00c8179108a216c42e8b0b15fe102c57a8ac118ee2ee457e41798032000c70d8adb1a5a2a1c60b8bcf15f62bd4050849b15f9036e0018e1b15b6206c80a8c1715fe157457a40199c362b6c09180db1036305c00c40db8006036c5858da90006386c56d80db16163a9c57a800915fa2c246968a8702162be457f85cd02f23334560827f8182400a0bcc0031c362b6c06d8b0b1d4e2bd40048afd16121b640858af900360bac57d80ff94c6254a001c51b15ee386c56d8123160a042c57c801b0006213c8d28b0301fe2c249e68a870ba205e45808e031d4e2a9457a80191bf602e44cb400380122bf457b8123160a042c57c8aff0aa22c2441b827f0005154670d8adb02162114a0a87c08937386c56d810b15f2006c645901515822bfc2ae867520cd11c651484578b72082437a440b9a5a526416d836718964bd4654804900ca0fac2388a0e85cb30ac0ad941d05ca0b6c02581e882fb1b6453141598bd6436a030ca6312a60182091c1590c822bd45fa8e0702462c2c54387b502b2373c56d415982fa042c0ac801b0bda2a1c2f48aff15f2048c57a8bff15823cfc49c88f3208253743248ada82fb05642f68a870bd2048c57a8bff10ce21820acc10b15ee05642f58afb02fa2c0417084c5109a517a170c8670e7105f657f803b1612042c57c84910d8e24cc4ca817d05730dfc5fe417d95fe00ec584801b15ea157403d92d282b300ec584810b15f2006c543804b02b20c0c5608afb1a3624e4479817d1fd21b2457a92bd1946126c22b417d82b20c0c560801b150e042c57c8afb1a3624e4479803b1612190457a816d9f7a328a0acca8715ee16cc0918af502162be45ff8ac10182219c01d8b0902da24d449c8bc911e60564580874316061da471c8f43154905665ff8ac102162be436c904102b21bd20b6c10b15f2006c2c48f6d0906324458041598df62b6a091caff00762c240858af90aba01ec69b8ac08217006c4e18a4d1412048c560816d150e15c457a834f02b22a94085803b16124af406c8aff0aba068c34689951332266c45b86b71112180c73e82b305c216cc2f186b30d5a2bdc2aa82b902f90b862b88af502b22a940b68a8702462b041a7810b01b22bfc2ae803b16124af400d868d1336222430182b31cfa266435b8995116e068c17089c3149a28247038b0b08162fec57b874519a637042aa8de082170b845fd8159154a15c457a8b05057e0b842a88aff1a4600640b68a8702462b041a78b09257a006c2ef8c5b161629dc4cd8889088a2654476899715ee02e408582f88aa32c140b6815900922a94170857115ea2a1c091801b0d46139c57b874505af3e2405c895682b30b8436c857102da056401d8afb0f6e2b6c68e821311620dc402582d682b315c457a816d150e048c560801b16124af432f8aff0aba068c346899913361adc4448e7d0aa22c1436285b30d5a2bec33f867502b11b163378e071bad1546584801b0ae22bd40918ac10cbe) (ReplayFast.packedGroup 6 0x2c8462a886d05ae131454f4a7390a2529488e41218ec204845e0837d192e48fa090c12114e61b641b6875f0e0e3c6c379921d010e3ca2543c5451ba529ce3b08c97223a48fa090c1211832376a090c1211385289e36b800287971d841e54a1b8e7a2a72507c4cf181236524f4c86d0f81278639e89c38ec22e244f0875f1386002404b80f316a233547538f1c93c31d845c4800916be025c5b5875f16fa270c5c3862b1b0242ec42a8b1b034647e466685b316a219d422c86ac938721147bc8dd30f861f2c1ee80970d3647e44dac54506461c2a4cfcb410c4e4ea24b4c81b18b247aa3b0c4a10ec24a6a0bec17d12a5257e43487c29263257c6148bdd0ddd245639d899e919b18445974121824243a2224c73b089122de2ef908690c72c4c3158b1e88a70de42f38a1b08a501f603e81c48c2b1f6417190690aee1f643cd8fb51eea051447a8621144e003c925861490c302d41d782a490bf40e46e243198ed21cc216ac3710c8a3f3c98a87c3042621b4108831903d21b642048f4a835f1ea42d04175883a0dac0d7817508c60a2473682d5216a0cb43d1938c90b30f8c4da831090ab1cb48a0484f9f5236623e2cb5f0012184a3b9c73d25dd182e18a81f5139a169c189849f1af10c5630583148e8b19d433f8ce48e5b1f848b280971f0d0006062800128711b463ee912301bd1b1622891090f2d197e58a800916262c6c2ad85d7154e00fc0808f1b0966133c49089571b6e2c42320c4e1213518f61008f2304590a9616d82a48bf71b745d0431793520fa44d481f50bf60c5c305c7a7174235e22fdc9a903ea167c37c936f122917665518adf0f7a2b7202cc06700b1174e3eb83ac8b871f741d6422184420c2a20dc48d083515c65af8d811e822b4a2b7d00916bd15ae40f8b7489ef025c94a8ceb0f6a3fd20afc15f002903f6408938d0919025e04b8c5a816f1cec5ae4097812e02dc07e91a5012e0c0c6ed42df8f56284c4f080a720ea368a0a3c2df1de103f604b84f701fa17a442787c30db20d9c1ba8641244a051a04bc0fd109e025c216842f091a003c3c28c890f3e1f0c1918706812f17ac04b83df950a1edc547409787be252c19b803b012e13dc00185df0bd217ac2d9884f001215ac5708adf157e174ca0c8ae88ad70f7c01d91a51dd21edc2b843df812e469449840e18f96376a04bd1a509ee03f42ef85e90bd6213c00487c30db2025c1ef9225070608d4785856b01c2182a11ac6d90ee2271c78d8235243a33ba1efc6d9083e31ac37d40978db2213c3e184f701fa17a42f587cb0076218c912838307be142c0c2856f012e1b422b7cd090add093650c89d314ba2b2406083b1204223a447888f7118630d4916838d0b1616342fc85fb049a094c80643d587aa18f22dfca7f0c9247e207ec4f70cbe176407e85c3193e177c2f485eb109e16fc3cf86c501c21f0a1a3d3e715060d1c55f40e18fc2000c2d98009066e03843db85d281c3002410f86b901c20e7e37d808701060e7a070c21f01c24c8c3a18acf217a2a5237dcf2903591b1632f85d901fa000c64f85df0bd616cc00486c506e21b5e39e86b88d9f428c20546c5909e1f0a35ccb5d167e2a5c5688ab50d1b0d4c85e465f8b86327c42787b70cbe322c575465f8bb21cf407e46498e7a51c22ecc0fd0b86177c2f485eb109e16fc3e58b330bb2441a320cd71195226f22ecc7c3153a2d1400185b300120cdc1b8836706da17647db8ad71cd603041d880b911de0be21cfc147073d16fe427858881fb177c2f485eb109e002407e860b0b7e2e1a305cb410f860cdc7f08c8b23f103f6427877118ce102c40b879f0d7203f2301ca9101822ce22ecc33706ce0db41b88e6b15422aec5578aab0c162a022e9caf1150a2b945708aa3217a35c455f45c3993e213c2b88b550b7f1f2c2c4ccf11f5d15c6084856b89ee000c2f58a8f0bbe2cdc0048b490bd22c942d9884f0f860cdc85e8ac9060635c41ba836716a22ab45888ae30172242c6a444f7909e1f5c80c84f70919158e25087f700ee1d3477a45559a4a357c14283988aa31b84171879b0fb600ac06786a104ce2f2c9a7800f130e3852257c7770837404440a423f9eba1f9a107c7210d9104263f0820f047e3a5c0848771083504263f0820f047e042420d42578bce1f02084ce970fc200a48e18009109a366c3c981092632146c09182570e5a252c5f384af29a1146e42687d7203214ec7c944af866e3a5c3f080292386083c11f82570e5a2ffc66792ea82133a5c3f08029238621340048d9b01b20c0c23285d30e5a0424091863107723b143e18d8729a1119642987d714d60bae2468810841f1f84084820f08c9085e2a2853f0c31083e10787e11d2e085c216842f001e477424d884d1efe1cd2107c217041e130c74b82eb095e126c42687350f261e543cf85450d6a1afc663851a85d71f8410b8e97102e21348ee429f84261c2a10bc1090fc2085c74b420f895e3a5c14f877319a2158c25e85c3041e11742a888671a5a1cb498c92eb29a2012469b84e90bc6174a14fccd102123a5c3f082eb09760a7a2a8ce110aaa012204acebf012a1c2a175ccd10aa20baa1d1c13f074515564328f0c8aa334b4257c7e123b90bae66887e129a20bac8ee810926323a5c3f0845d0e5a12bc6898464895f095c0018e970fc2174c31c8bab1266)))) (q (q (ReplayFast.packedGroup 6 0x389a16fc36705b611ac16f44698bd2150c23487c08a870b345c48b7b0bd2436c60d44698bd211a456c84e5999a389a234c86916420b3400886e10bd2436c5c784691a5a2a7c6488b990dea120c5a381d1194623c461a905916ad11a62f490db171e21a459083c30f8e0cdc55e82cd17120afc40d80110dc211a46eb8f231cad11a616680110dc217a486d8b8f202a206c43491e70dd619ac06f84239e463a52194c7310e6e150c2844301874a1094211800e83f317b45fa90d70bda381c590803b24aa0ca470383c306722dc401d81f918aa3ef432541f983f2189434c85771f8d07e61e1833903f2491a150c86918d506c66028a53051d00460088b470362177c86d923e836300445c18b89036235ea147cc0513fe21b41ba837d0092139a0d8c28f168d061642e837507c611842348185060206c2147cb8302961394147810d213a012c5ab87b715e60dc45528c3d05424c22147cb7117122af47138af500920a3c3d28579019e11ac10c820b0e76139c5bd428f95ea2a7c35c8b3517f60a3a35ccb210e3e3e1428ccaf712ed13ee57b890c89cb217412dcc171c7500465c1801115a2489c12d8fa524ed096e5c18b890e762dec12d8b3516e217242c184dd16ca2d5c859844992aa0f3649983cb929a161a12dcb890b062dc426e825b1f4a04ec1c2cb7109ba3b64939425b821a0bbc777940b07990046914825b171e2d9461d80031f4a41cc5ab8b351642216c5c487c302b20cdc7138a9f14fa27cc51c8c8b1c062b6455e83b1178600449e782bf0e3e49d4319862f090a23bc7c18d4082971d844e18121012e2e0c39e87610242025c3af8b8f02b2216c691907300963e940a58af319162a9498e86d91e3606b43798219197d052e3b08121012e388a090c7610ebe04840a58b57169600245a4838516aa374c3e58d91108a26d47b5867307ba178c5718a8f0d362cdc04381b722c2189c372821d178235c42724385829627845a7414b870a04840a583cb047714641b881491c55052e11d812102961f844e187610ebe48a439e8ddb16323c6c648885109aa1f020e2c36d22923bfc25d84191dc64b84196832f1fca003a0a5c23b1386052c0e283cb847619244e142c98fae021c041869b05910e1611d87612451071621c823b0fc204843b081c5001221b460287c1191617b49fd41c58476270c41c84390fc204843b081c51db23b044368c050f82322c2f69272838b08ec3f081210ebe0714216842f02ae376a0e2c1210ebe34b411d87e1038a1e7c3eb87050e0e428c51f84bb043200dc63f84fb0476000c4e18f490dad0716090875f1a5a012411d89c3102620641c287a50f4e1b6437283cb1f2a2ecc0e28d9f0b66178c043823b10ea270c8318a2687971e9c19a8f150e021efc74943858ce634b418d883908721d7c3828707214628fc25984bb058e08640b98ee3013631fc4f287ab00064af40678e511e924b4c35c89951332266c3b2876311da24fc35b8889298e16c47838f31070908ee09089c30ec21d7c12d823b079626d45c08ea7136a2c7c9048d2d19b60fc44ff8d1d06ce36f42738dd087e32dbc6968a9d0b8239dc5a28c831726419c4aa895d15ae24cc444858b016a0a941d78f311576146419343cb8ec2096c11d812113862f5c5c78ed9021a30646968b2124ee2a7c1e58b4709ba419c74243cb8ec204840868d2d138601245c189ff06ce139c224425b801202845c7423b8ebe048488383cb1ba61f2c6c88f79108a178c0c9869b010e06dc8b086e5043a2f0412d823b0fd90f2e1e581210ebe1b6478d84bd02fa389a194d40b15b105f66e9850b1ef10486090875f13860fc40be8329239a270c09083f102fa1d7c1949107138605f432443299ba61f2c6c88f79108a19cc1fc81930d36021c2a281b704b61c2c78d86e500fe0874a069135209a16cc1948a1a95831edc5724a1b8f6e2a12194d0fd065225743db8add15be210c4d6432991121edc56e884318ba39f20bec3f10ebe26d4090832907e200244e19209294205f48e7465f8cde331c1098aa50be21e9c08c8d7682fb320c32f8a1b167e2d745c08b4f0e9a42cc0be8b729437320c39e8b5516c639dc6ff432987e2270c3af89b50652197e596873d16650ca63af83f1136a270ca5081210ebe0fc44da8af500962a944e1865f0652286c54b465f8242482454489c302422a9c38f83f10ebe197c6ed49b59ba63de4422842d03261f0c4da800e8653270c3af8af500962a945608ab506521b6480f43298e0e0864067873d15763de41948c529583270c42185d70ab61d7c15f803f06b22b0450787a515ee24347fe8ddb07f23de257bc359007e1c7c0d185d70ab622ec49186b702263d5c7c480b51ab1283e38f8a0f0e092b0638f86d91e36283e507870687e304843b08b21166a2f5c1f88ac1157a389c57a8a9f007e0d644e18761166a2af438f8b570b7a156c5c1875f0e762dec36c8f1b035a283e2598201141d2bd61b98f5e95a3028491f4ac187e21d84090875f213a012c71d8aa5a08a331c1098371187a1e9c196828722150fc63b08b3517ae2d5c4e1855b024249dc3af8b47154a0fc40508b6513ea2dec4588e2687e32a94090876123ce0fc443684c50be12a965eb8761166a048493b8b8313862af456080a1154a479a560cb3516ae2d9476c84dd08b242ca552cb570b7a) (q (ReplayFast.packedGroup 6 0x2ffc8f0412381ae502c0528e3b06ce117464589ff002221b437087cd05bd03aea79879681af03ac56c80a50576048c06b8375017e04bc2f885431036329a097c375017e00445c48b7b0696306a06bc3750db21f1c06b85f0824703ac56c82bb153e029459a8abd1642048c097800d0db22e2406b826e825f02940919255171e03ac56c8b7b00f6477a091cb2101d62b6415d8a9f014a2dc459a8b57157a00ec03f8b8900221f340918b7b0dda3b6409794590dc20b7a097cb35157a2dc45c48b2116f61bb433987cd1fba194430c8ffb025d048e01d801101d62b6403f86db01da035e06b8f6281db00ec64d801081d72af459a82bb153e00fc0528b7116ae16f4177835301d62d1c98e80c101da2c840d18ddf09ba2f8406f8c9b014103b67d282e12406150a075c1b9002200ec5c7810901da06e4008803b171e2e0c55e82bb153e0d4c59a803f014a2dc45ab85bd14fa27cc51c88d911be31ec63088bb0d6e242c7139041164249540d183c3024a394c33e8e9f13f61d243a580eb05262252076c1b9002200ec5c78b83157a0aec54f835305de2cd401f80a516e22d5c53e89f3147203b44cd89250db240bc64881ad1b8a120c24f8201037e074468b81f7044e09c4143942d1c26206c4338de91ca62c840b982b3215903b60dc801100762e3c55e82bb153e2cd40528b7116ae29f451c88a711e62224713904116424954091835303463a7c1e189fb052600fc2de86d91922104424182231a2e2fbc0764123923a23cc0dc801100762e3c55e82bb153e0d4c17780a50db232440d68dc5093e06fc0e889f7193207dc5f782870246384c270880f1bd2285c3688dfd084a3b6434c8f5a83732af415d8a9f06a60bbc59a803f014a2dc45ab85bd03720a445c7803b06962e2459092770582068c49288a711c22224089903d05e63cc2148c1b90db62af415d8a9f06a60bbc59a803f058224744928ca511c20a445c4871f082318f40d642c185762a7c0528b71166a2d5c2de8abd05822e2438f855b129a3d5a160c6db136e372c4fb84a70ed23dcc7a8429183721b6c55e82bb153e0d4c17789b71b9607444fb849f094e2fbc09187db065215dc3cd8e3a83732af415d8a9f06a62cd401f80a514fa27cc51c8b7b19e6077c2088b8f23c21e2c267896511be23c42438231045a271414887570eb2225c44d88e705820f0c82181b910f5133e59a8b57157a029415d8a9f16f633cc0ef841123c215fc01f8b710b7a248c267854d16ae1edc57986e10ed241047a8879721461b1416980671ee515fe2598f5088232dc401d834b17122c8481e86ed11be3f7457b40ed8786049473e80eb01da104215dc2bb1c4d155643684b923cd150e5a38b57166a2dc45c480111f4a2e3c5f091e70db6298c4a98d8f1db211c606f87d928210aee0528af50576150c15c8b4716ae2cd45b88b8900221b847d28b8f17c2479c53189531b1e3b6406f84708a870aec40d90c08577029415d84ad8a86495215dc0a516e22bd4590866b00220dcc2bf8b8f0f9a32dc5bd85550c4a137406f910d095a1f345a38b35157a1fcc09783af05762b622aacaf5164219ac0088abd014a2dc459a8b5706e615fc5c787cd0dc22e242ad8b4716f602ac4fa8e0516ca24d449c80df1142248447980030f7a132476e875f09662b643988d6f1f56496c16d88ff0aaa284c93e80c68aff1f842bf466b814a00ec5c78be108ba2b641e1866b132a1f9a335cad9166a0294499803d129a4352305c0d50c15150e01d927689cb032c942446980060b161dc8d3284df2dc42eb8b8f17c21d3416b8b7a84b743dc43090f282db02d415241699b7e2b62092c1a306b20442052c0a5171203640528b8910ca1f0455e8469166a17ac54f803f16ae16cc5a380a5171200ec5c7829b15b24c7406083530db204943798939090623cc5d480ed15e641040b68b20814b11a459a8abd0f1600442a18b7b0db60f545c7825b10d22c8405285b30bbe17ac3df86bb0d862d1c54f80b9126a049452786f3090648ec2c3863116ca1f647a38618824b2d5c56c8f3920b10296052878b0022150c5bd86db08d20b1208fcdad16f50296272825b10d22c8455e8ad9069a0afc3c580110a862dec1ea8b8f0db602940b4866b023e1ae45b280df024a09ba08fc78b0022150c5bd86db07aa096c55e886916420afc56c834d014a19ac3ed8469171e0f0c40d804d25ce047a092c7db01be191c88680c8823f0f0c1a682bf10361a5c65683f9133622242228197024a047c1b98985266e1bd2335cb8f10d22c8456c83c3103619ac37a46b98c4a18c45a380cf093e03242d2466b83a2395ca0e8dd682d3150c6488b7a814b1e2c008854316f60f545c7825b10d22c8456c83c3157a0d3436d8469166a2a7c05286f903a205a469a88d8814b2a7c3c580110a862dec1ea8b8f04b621a45908ad90786206c2348b35014a19ac067849f1c1119ae5a380df0182174475c8b64814b120c3c580110a862dec1ea8b8f04b621a45908ad907862af41a680a5168e415c5ab40a58f1600442a180a516f5096e60e84690cd6150c5bd825b1642389c5ab8b35168e2a7c2e8878b00221b6c55e8c8b01722b64379893509064162335d3cd1c4d0f5642d83d48a871e2c0088469166a2af43a68b8f1876022404f800316422b640ef8edd11de31ec81e8a9f1f8a) (ReplayFast.packedGroup 6 0x318453886770d1f1a3c5244693906e207c346468f8f6e2972346ca7d012e299233bc3b900ba299441b8c210fce1cf4530874d0c4a29b42bb87d914d21b6c98592ce8cd70cdc5fe46558f66297231ec83318410b961728617805229d2172cc6105ca36fc614861714ca2eac41d8821147a294413e8a7c8c2f3184172809714fa29dc5288c29229e28f468d8a5c85cb329431c863114ca2984004802914ea0b940608a3d0c1b5074713457d9e9a1d3407942e587720be419b82e50963422451e42e587720d4c8108a4105422942147c6e105c909e60048a1c82d300247138009014a05a417a8169027a0a3c3ec8009014a0dc40b480df17621b8463682131f9e056c3e186c3259e12c42be927d04f217c2147c16900122e245bd8651183505a631280090c7a0a3c3068b8f0c2e02941b88e030cde1b0c0b480110db6312c37985990d1905a6004865516160294701881b06e22e3c820800d15b205a40c0866b132a07447af89331fe24352335ca9f014a0bbc06693fa8cab002405280df05c615dc57a8c331a9a2a7c56c80cd00210dee0a283aa851f0024147880d0db20024052866b0012029436c94b1171e0dec31286770eba1a321bdc009014a1b64a58837b1ae20034436428f80121954147437b8db25264326428f80120a3c13791f0851f00241bd868f0d2619448ab880d051e02941be804b1cc91a4e0048ad906f62a7c347863d0c4a2d1c0608693128e2032349c009171e203490180df08d11a3e0048029171a0a84052437b80120dec05291f086f71b641bd8677a95e455a335d4af0c990dee30b837b0012453ca4e87c329ba206c2a1463d801219ac56c8677066e189436c86f503e21d1c3269157171e1a3431e8b8c8d1b002437980df0f86120c40d8169132a24cc86a4677814a2af41aa8b8c8cd7002432ac63d171a3134052463d8f72185e004880c8c1b1b6400494b1014a20322d7c5530cee1aa21b0c2db06c227c45e2457f9f5a1a6c30c45118cf63aaa272c8d303c505ee43f8897118221ec236817a899f1a643f38b8e826f3d1c0b7816b026e141c05944878fae009c4f2864e88234b84968832e82d305a458543ef802e1ba419443858db61f6437a82090aee4b3c22742b38aee00243d581c309023f9c4f441c5838a0aca0b2c3e310b20c440b280831ad107161ba87c70bda0e1416f81c50efa389c20c8a7a838b1b841ba87c70e0a135426c81c51c4d0fae3da8280870b0b7c7778dda866317a484342df824607ac0d442dd90d24052160c57116d507ae0f5812300ed07ae06e81f50db602940f580df293a000c37a8c9103a2120c3d98e271dfa2b245568a8f182e0ee41a988691a424ca20f5c0dd03d607d636d8ca90dea1bcc0fa84a309320b741f084e500d107ae06e80a5293a389c60b88691e920b0400187b31dfa2b245568a8f0d1a2d2206ec12301ba06a605292c700ed04ee3d98a7e81bb389c15d813b02461b6c16f80df0fb2115c1f786f5192203747a389f703d64abc2518d6d1c5a01a430b860d09aa1dfc0b88da5035227b216fc2bb0246029416f800300ee128474884010f663bf45648b49155a18c434b42df85760b063ed81b98db61bd40dc86f28577048c159ce2703f3322c7cd8ccc837327dc25184990651048e0528123037241cc0fc84ad027622346ec8efd0c4e3be2149c6db136e27dc37982718d1e1cda111c511159107e66388fa50246000c09d9073014a07b619887b3286a3a420dcc123014a251c36a80df0006128474884010f66389c69693e482471b6437a8e3d293207b497a83eb01960a9471340d78db61f344db92af0de6123c2518499010e0c7c19440a5957a02945b880d7024607e45c480110db63ffc5a386f504e22f3c42e81b9281601fc9ae8a9f000613745da41b9957a07e45c480d7024600441388bcf10ba2c8415f881b0db61bd40e886f30932128c0528fff15b21a4c11180030762395c6eb8d2d037109c609180d703f2004436d86f503a21bcc24c84a3014a3ffc55e8b8f24062f841388ad913ee0a4c54f83530302000c06f87db06510a4e0088fff171e480c36d86f503a234b4511949d1d2909c606b940b04e10a463ec8f470f5509c605280d7024607e40088fff168e2dc454f85cd0db61bcc24c84a30dea07d403481ed01962e3c5f092030906161c49989950fce0ebc1528e3a83f3048c0fc800d15b107e60fc8b2104df410471d41f980762e3c09180d7098602945b883c317f62f846fb8995191a2a7c0fc948c84470d341a98b210b5e2a7a097c1df069a187a091cabd16f6048c56c80a516e204bc590822300762e3c1378be10a0109be111803b1d5e02940978223007649545c78b2102462b645bd8abd1d7a09bc2bb80cf0d32086432a8af284df035c1118f5109761b84052812f007649545c7812315b22af4590834d16f6077c13780030302389c2dc869884df1f6c27087aa8447088c008812f014a49dc5c48b2101ae048c56c8b7b16e22af47138d2d153e154400183b11a723b72111c12f014a048c55e80d7027606e693b8b8916422b645b88a9f070a037c00183b1191a2424798412f81ae2dec09790d70b5e4782097cabd16f6048c56c81df01ae02945b88a9f06a604bc01d8e41171e34845a3412f957a048c56c8a9f06a62dec0ef80a50022479c1a589471fd5048e5bd81231dde))) (q (q (ReplayFast.packedGroup 6 0x6ec12a809704ea2d6414e8dbf1bee206c41b8b1318d6042c5af429d84ea06ec57283b90002031412a80970fc21edc2924295804e33b4146c1b70a1509d61dc8001018a095404b81bb013a18ac89a409d994a31846df881b013909a65a88837169509566308c290fc202945b2820f099e464ca6e9254841f177c2f58b470c62353a0ddc0c5000231841dc87e1037602945b28e031036133c87b85df168d06ee0628c6107721f8404b81bb0f163a9c39687e70e7a320c75987d30db607be37981d9893e164496741bb9d4e025c6528c6101ce213404ec09d0f8504c6652885e81cf2c6c5b58cbd16bd031665287c7013b0cdc42f4001818a00043d881ba80e30bbc1a38aa3067a2a02000c0e7013a000404d8b14800300047de80e7000231841dc88210fce189461080c5013a329417b82fd016a04c43da807082630bbc2bb85a50bce026c7e18c410609026e3fb90411c4d01c6589904115c9000663083b910421f9c28e8e5301ce1e2c04e82e5119204243918001162e277c4338a3704ea103460b8ae88003318441081090e460ee43f3851d1ca6308407380c5013a0b943ac807113ae2c4c44d887f10ce2394455800103a2077c3628aae8003160c4648ca507720bdc17e8001067a0d4c5728e03155d01c6630882102120ee43f3862501ce031465283890aee4c2c3ec807105fa02d42d485a50bc612ac7fd876f25260194033857f22723eb42a4858f04d241b2038c7d918c220841dc87e70c4a4c2c06285770eb21c8c28e8e531842027417288c903a200840ef81d9113621fc47288c1052a1ed40f78fb5013604c4038840f04aa4d5a0f7cadd0d8a2a8a073c7f718c20ee43f0920301ce1d345b58c210f89039e63087e10fee480c1dc87e7018a02741c480e7162a2c6c58b88630e7a0e1458c41b18db62eda073cc6107721f843fb92030fce189406280e7184206c45ad8e970aee4c2c2dc92ac83631f843fb80c50362180402584a1018a0ee465286d918c21f843fb92030dea074417b83370f8e0bf400f81b10fce18fc1c48c210c4a14742c182e511921cf43aa8d8b10fe2354455800106a60cf40f78eb318ca0b5455a41ef9922127c36c820b0b221fdc71386d90426115c55740e7994a0ee45b38b6b0db21bd4648873d0c02074424f8b6915260bdc1a9833d1562039c57340c5994a31841dc82ef07120314146820f1df607bc17c8b67053a1b645b5873d16d21f6464886f503a24abc17e923b293a2f4217cc639104236fa14ec86720821f0c573837f21bd07be107828d0fee31843a682f910ce31843fb820f0e9a0be4375828d194a0ee43f081ef0dc20a7441094d285f31f8496c92031b7d07be0628efb18c21bac107828d0032208417c8ab103de0b4477042f9994a30a41dc8a1f1fbe0cdc54987c921ae16cc59487e31afd0a763e194dd066e287c558401987721f841c494d30ed21f6400c8e2c841f0a34434829d041e2cf416e8c6b0db2305c1cf420f853a0a3465282ef0dd61d345a0914f041e09ce546827306a62aaa14ec28d194a257c1dc833706fa0dfc5f782f904e607440608dc515290a36062809d0fee32946308c2907721f841778389051a2c3c14e874d1636219418c87c9066e0be450f80c1154e15f454443198bd217ac5868b111fa22a2214ecb0f194a0ee41c48b170db20a7458d873d1632324437a87d903a24abc17b923b066e51e214ec8650f863b1419b8d191511031606281bb813a3a42062cc610fc203146418dbf10423762062cca5077206ec8a7895f066e0df45f781d104e63714062427387720be45f782ef143e22bc8cb40c598c22cf487b80c50ad506ee4348ca5229e0ee43018cb505f103166528c2905de0314574836d07762cac3648ab3009a3f7c54a85eb20562d3405a85b721e503168508a9506fe435c7a6804d1566432419d898c813b2324630840114ee4d5c124809d018a1bac0dd810883c71f1c2d28337131906ee20084390fc21b843b48ebd1ea21ccc2a784771ee6542c0338ea90a3e0a743c982d310ca08dc64189ff0981054e3ec86e10631031604e878b18c229dc464840111d6054c28e827505ca32940628c0f17de226c0e889670eb61c8c0d4cdc50211031604e8c6114ee10e41778337069a03140d48aab1ebe3f0a0d4cc6114ee0274062834f06720cdc0dd81a91ebe2b820d4d4051ebe06a459e41bb950a2a3433787b31f1903161a7833918c21f842c190ed018a06ec5428a9310ca380a0ddcf4d16ce276469681a9974a22c4648846f1e3d03161a6843905de3f0c7628ab0813b318453b88c9080223ac0a9851d26ae09d43fb82e5194a0ee4272801f013a226c44988d311ca22fc06282730e9a06a417b834d069e1ecc55692b71c4e2a3c2f5866e835306ec0d481e284e72d048108d80835329dc0a984011046128439e8f2104e624140388767133a04c42fc8d10818b318453b851d11921004475815304ea0b941dc8ca526ae139400f88971152226c469809d0fee1f842c180c5069e2fbc0e881bb0d72087c76e81a9136e3bd235cc1e30e9a184a272c2f905fa0d341a780210376360444d874d09c90b96630802914ea0b94528865514fa10c404b8cbd14c90b960148a75194a0b9433586b917dd1b16896837d05a2179c2f194ec8d730744a6e8a4103be1a666e28a6885cb00a453a82e514b2) (ReplayFast.packedGroup 6 0x29e2052c7ad14f900f640680118022029401e875d28f1004601e80a50156079c43280110db604346258ad8821b02ac01e81e710ca004436d8869021a029440d8169171e07c454f85eb283a2ec421141f1807a079c4348b21015605a45c783c3021a2d5c5a3834f129a415a0f3c961014905a601e885b00762f3c00840ab814a1d74052810d01562d1c01e9083171e318c5c488651e9a35c417a8a9f15b21b24579833d16422d5c1e19056823f1bcc37a84a703ce07c432e8068821b00f40b4885b171e04340088b890bbe0294613874d023d05a660e803c821b036401e40ed81da2dec052803d0c8e04342ef89b717ea0042086c1e703e23c5a076c03d27c2191c2ef80a50dd610cc7fd87d922d61a842b640c58ab637b43a8874e807b00f43ea80a4807b029401e85e716ae2a7c0868ad9018a02943ae80a500220b0c01e85e30bce03b402593091c4d043607680a5007a178c2f3804b06ee0ea400882c3261238ea076c0a506fa325c5c7826f17123fd4076803d04de004437080a50bc6324437a849f0466082a076c03d014a0df42f185e7009630f4713403d96e202945a3803d0bda043407693f915b2059e14d886d1ae103b6052803d021a2e3c0768b7b04de477a076c0a5007a04345c7816715b22ffca3b8010807b03b401e82b9014a150c40d8c6a81db00f405283cf0096029401e8b8f01da059c6268ad881db2e3c0528b7b23be0df443382d1188635c412381bf03f900f62f8803d059e255449980a515b22d1c2d98b7105aa09d426e8587189a02aa01ec4ad164200f44aa899501da2e3c5f08cac81db2d5c2568b35168e2dc4052803b171200442ad86e121ba2d940b48de70812389a01ecb35168e16cc5b880a5126600f40b38b8f01da037c26e83ca859f2b6416782d585b6029414d8c2300210b3e56c84ad166a2dc42f8810116ae09d45b284dd21660a6c6c04275814a05a414d80110aaa379c37087cd18da1eac6bc85071f5a3c920b3c16704ea16cc5b887e1168e2f841608af3059e2c841e18df70672265432586d9126607447bd8586859f09bc2a142c186e21b645d286451f9e0a76967846f1d1509d65b887e10bc617b45a38be116ae2a7ca1093f91a9e2c2c497893301be230c4ca8b651db217fc2679459024e0ebc8208c0b0fb648a20b3c81b12c103f6066920b00520a7463083b901fa1f84066816722821f9c28e89eb00122d8431a82e5170a1d5443c8b1d04ea0ffc51883fd175e14b43a68b77240e1b6c5d1848f086d0a760668167163a09d41fd8aef01fa2e143a68b77200a0d3c55c8351153509d607e87e1019a059c0048b850e9a2ddc90386db0fa62c7407388c926ae23ac12481270e621cdc3c08783091e003c5d1834f17221fc454d4167819a03f40148b850e7a00a40738857019a2dfc3e9869102cd09563e988570ef604a207ec77101f9085e37a810881fb059c07e879f01ce214c3c987070d9e1594766420fa11e087207ec0e710a603f2094c129102503f607e8167819a3862094c41f05d5039e0668217019a083c3f0927f2286206c07382ef10662ddc13a812916fe1f4c36d876b0e6238e44fb412984ea0a7419b80cd041e20cc3f0927f2286206c17783890e921d2c09493bd18ce1e8c12a846708c2059c14583f484ab0cdc17782d1059e2ae40fb833b037e0cb4577412981ce03345bb8009041e09548a1881b0a5a1ddc09483f9102e151478d4129819a27ac51882e511924d5c475825102521dd214ecca517de074413ac0cd041e039c4198dc516ed09565b0883316b106ee0148b6081cf00240dd86eb041e206c0738108842f00a45b6420f8012033463083b90fce00a476a41bb819a31841dc87e11caa1f9c3a68ed516d618f45af40e791921dac10740cd819a025c0dd809d1192318408481e301ce2144066809d0212025c464877b041d039e073874d162e2d9c65e8b5a841f1f4c107881083c71f4c04b884d042d033603881bb013a000463083b90fc22dec0668db9099e1d3406c8b8880e306ec0008c61077201c40f180a516ca2d1c87b881b0eba1f220f1c071037602744648ca518c230a43f082ef012e320c6df810910361f4c0f1825511ba1dac40983f903264d5c12487310e661b9c2a0800f0a12147c92b4255a6261d3416041e38fa6025c9eb93ab167a1dac896855f15562b8419d8a1e80e306ec04e800118c230a43f0838903c6025c6418dbf0212206c3e9807127ae4eac46e876b1cd2204c34d853b0a8240a4898407187720b94000809d185206ec0f187e1012e320c6308dbf021201c43e9881b0b66232417785870bca20dc2b8821791ba1dac107c81307f2064c9ab869b0492150439940719036025c2d98c2905de17b42c58bd1018220dca1f8a9913f22a543b586811d4e38e403841e38b662d945a3820f0c622dc479f8587153e17b405541bb813a000465283b90012029405781bb17622d1c8f28ebd03c608347a341e38012029405787d9058605a417a87691ea22bcc10b90a10a1a2a7c7d68ed70bda141ca2141bb800200240b48ca5077215dc0f180cd813a00045bd91df0bce2a7c5ab80a5018b0334a2c409d8376002400080c5013a32941dc87e10db209542ef85e30bce012c54f827515e60cf44d94275801202940b480cd05a909560528b4717c217ac1509462837703140008c610772)) (q (ReplayFast.packedGroup 6 0x407f4227801a291419b834d0f86219c52840ff8db2023c0458a5f044d00065328a7d007629e446c88df18c2000435b8a4d01fe1b446e68a6114a218ac53b4247801a291401d8a7903fa1b64047808b011a02443fb80970ee2252c703843114ca1c1c19b85b30c56080416786b283fb091c0fe8a5084eb02ac15d82751e360acc52e42758db2074410f808f01160244538827514ea3c6c38482ab04022fec69d8a5905be3a9c69687f7012e29745288a3d086229941ac884321ba0b3e6d0822684eb29c436c871d04ea023c04587090e0a08043af822b2826404a15dc21f05762fec30b8a5914ba023404882df0fee025c2188a650c4e19d42da84490d5509d6418883f104a20f413a8a788577297425d80ab0db2087c0148a75001a2fec15987070de606fc63a85dd03ed0ace3b887b314f902ae0558616855f01bc036806b00a6013c028873b29c109d65288a7d12022992055c05100de014c036804f00d600f44f1827114f200ec055427180a201bc029806d009e01ac01e81f513c5091e3498a710cd61a4c538811314ca208453e81ff9d4e1a3a089c08b011a453c16680d9147a295452c80c10ba2044c45a8c2905ca43cc52680df14c107f641d88230d1907d6037806d00d6014c0278dc506b507ae41688430d19079e01d830317fe29e4532883b14a105de03d8a78813f0144037805300da013c035809f13c502ae538809f8e761a62032c3170fe9015e39e8a70807b027c53c803d0156015c032861706ea42ec03d94250f8e29c42d980ff12aa247c3a68a6903ea32440b4c483205903fe2d98a6514fa4ae433f8a5c80cb015c01e806514ea50940b440658f5e297202bc617013e00f40558a7900de01b40358053009e014403d8a7102ee015c0b4809f14f200f4055807b14e2299452886e1043e03fc52a804d03ce07ac52c8f6308a6019451e835905ae091ca2093650c560ecc1fc8a6126c229320f5c09f14f200f4055805701fe29540f38a650dc218e49b681cb92a6298c52e40ff94ca1b8407f4169813e29e401e80ab00f629c453286e10e261c7c5348a5501ff502c51e8a5d0b822fec52c863901fe4db202bc03d14a2087c04b830314e2072c0b487130e3e29a452a82bb0bd2015a0e5c33706b212c20b4c03d060629c404b8a7d14a2027c0558a790dc2091ca209365075e0ecc1fc8407149a38fc5248e0d0fb61b4c152941d27fa36d2055ca790156294442a8835107629d41818a648157206c62c8a75106620740b4403d813e29e4037806d00d6014c0278051015629c401e81778e9a538201ec03d136d02ae01e869902ee07ac5228769013e29e4370821f1d7a114410081c7043a02ac0fe8a510786072a0fec09f14f23af410080ab11b20b9452682e30fb61b842098c0b005229d4368836d10ce321c0fdce5f0029072e46c82e5149a31ec485808f011a0d34a20843d1036208c1fc8d6314f905de0f5803d148a1b84037806d00d6014c02780511b8a53840bb8451039505de14283af0dc2087c047808d1d7a11441008399038e087405587db072a31ec485817714fa34bc6338a5110360d342224177813e29e41d78ebd040202ac46c8c610ed21b840148a750da229840fd881b1042208c5328a510ad205da0fdd0f70aa229620f5c05100a601ac036806f009e06c4a708769148a027c53c86e11d7a080405588d905ca38cc52640ab83be023c045822704560d341aa83530e32294453a8a3d21ae295201ec6e1043e01bc036806b00a6013c02889f7007a53840fd81ff037e019c0558a710ed23dcc38540ab813e02aa01ec21f13ee074404f8a79148a023c046803d14a20f0c1a681b110aa385c22241b183e2372a01eca45043e27dc6e581d1013e29e40f88a71005229d4349809f14f207c40148a750dc2087c048803d14c207f419b83530f8e1f0c88e8a3d0b6621a40088f5f14ca297452c8a6312a642e201ec0090fb200f45de8737036215dc0f5923a836306c4137c7b5149107f63708a6104e229c43e987db002229345f781810f6a23b43188a49132a19dc52c41f18dc21da471687330a4202968938f50813f027c5348bcf03e2294442e884b014a29d20f8c439043e027c534861701cb2f3c4db87cd0dc200ec1ea884503e20a4c4fb80e5177a0acc06e8cb683e31b8437989b70f9a01fca1b8cfc81cb26dc3e686e1052627dc3988bbd0efe03940df8d3b1e8e06c2072c6e10de61c2426a81ac813f07f4538809f01ca294441f8843105a1a3453a40e5813e07f4538826f14ea20f44128168813f1f34370821f005229d41378a51013e0cdc1a683590682420c3e38a45147a29242f682db14aa01343d58a2903e1027e0148a7504de29440fe8a710e261f34047808d01ca01fc04f8a4d14ca091c221944108020ebc13a8430848f1b84047808b1212242c46d88a1048d09d603f8a4d011a02443f987ef0c4a2114008867908021abc7f6936481cb00a453a826f14a207f453887130dd61f34370821f148a0abc46c8c7b11b6329448589711dba51048098a4d075e1d7c66587f30e0a1cbc3a380e484df325c1a58089128e3bbc19b837f14b229945308a45073a28f2123d013189208ba0fec03b0c2d07c6532809114c239ec5288359147a114c52c89f514b9079e53285c90bae29648f68a3c82d329f412a8a64821b1ed453e40ab8e9a) (ReplayFast.packedGroup 6 0xd3c263411180622864016802f006628b401d80d9146a28842de806114720024426894b143a095c19b818b13f216c449e8943114e04440d18a0d06ea05e450080cd141101863d98a18806328641138a15006228942488a190b6e00bc0198061145a00ec51a86c7125e24ec0ffc5b10f66062c0ff4061892216dc01780330ab6132448e891b045630a449d85870d4a16c2018c03113f2286450a85b7048e28341bf8bfd192e44748a78a2d240628842ad8060848f00c44fc8a19087213141238a2d109a00e2123c03113f2091c51080970c19091e01889f90872131440d8a19142a16dc01680330ab608ac4a684ca845724844ab87b321ba07fe13c8a3880c31b6450a8a19192e447451a8a390c720182018c4c3020200c419b81ff0f8e1f0c2f88869141a0d641a789fd189a28020ffc031066e130c080804b144a07fc500834f06a60cf450689fd140a084c16541ff942a12440188337143216dc0168033017e08aa018ca19142a16dc261802d005e00cc0188a0d03fe28942488ba9018228041ba8bfd045728b438884cd123a1edc4988a0483ff040450a81ff14020dd4a1285f10f8d00c650c8a150b6e00b40178031144a07fc500800d189a28b44fe80b911720494113c1fd144107fe016802f0182043c5d488b50906329467781d11b2500c60808a19142a16dc261802d005e12445d480c1140200c44fe8c270be207f604b80398f6628e2018ca15092228642db84c3006200b40198719099a24744928c2911c239fc6ca8039145907d657b88de83d700b4019800d145a1c7c2ad89fd0dfe132a0e5c0291461062e34386750022025c51041358e9a2892083cb370c4e2d2a07fc2db04260c9c1b18c391cde3e5418940ab9bea2b32048c26704be04fc09a84fd00d101b604180850602062a035cb5f00762d82029c06b00a604043bd8381129636043708cc700a2002438287d300da39748938436811b42cc26d406d9e1601b48c6406f8e9a3c0a036c7b719d501ae370877b00a2331c5e08097103648247ce87c30a36098a029c6e10ef601446638f0b0ef61b8466380091be2014c04b877b17821b84663806b05022b745738ae30c56068c2e086ad12a6232c2fe84ed086d01ae5e0895b012e393402980970ef62f0437087050e0e0b0c10687d30c561edc035806d036a19cc2d182e716a23e2459289ed0856338a036c62b0f6e254c6308cad15920ea45a88c4b020d01ae0d183430e0e083438285b30bae3d246138b251eee2b2425d83c3047e13841fd800280a71dec3708cc707bd01463828a8702f9013e0338398807b0b8c61140018caa0004520802914ea29f401e8a79108a1f0c1b8868e807b07ac5288a7d015600a453a809714ca10c4315803d1296013a01ec02914ea0004520833706ee291401e90fb1bed013e0148a7514fa0004520804f14aa08ec347404f886200a453a8a7d012e29943158a71009e014452c80ab011a02443a685c914d21acc36c81ca80a307ac0148a750002290484e89ff009629743db8aa51491013e037806d00d6014c02780510ef603fa0f5ca7d005207fc53a40ab805229d404b8a65000229040558bc114a102ae0148a7503d620ec05541e78f0a0c920d7c7a51d1d05de3eb885308ca29ac3bb841a82d307cc18887a7198635e209cc13900d1044e3d18bf0821b4244771409f829234a2047c7cd1f7d022e7718497035d015e1719154807b0f0ca20400180de01b40358053009e014401e89e302d2015c522808b14a200a453a8001007629e40fe83c3288207d448481d11cc1000601e802914ea015c00087a30f4e0144037805300da013c03589e3043e29c439d808f14d2070c37981f700ce018c0868a790142264c8e9809f10b619a453e849f1dc609ba086c03d00a201bc029806d009e01ac07fc73d13c5027e4228992811f00f404f8a708117185c00087a30f4e0144037805300da013c035803d13c6022c0868a70811700f401d88672082022c53c810900021e9c10f81ad1bd6425a045c16900ae291401d8a79022629940458a3d1c8209c452c81d11a41022e01e837f293a29545fe8a7102961c7c0b480010f4e0144037805300da013c035803d13c6023c04582af01fe297c117410d8456089a02bc00105b629240bb805714f2185c422810c80af05dc40d805100de014c036804f00d600f44f1861700f6015a0bbc617048e29c401d81e702ed091e00087a30f4e0144037805300da013c035803d13c6089e39d873d14d2299c53c41698002089c52282db14920d04528816914ea0cdc05f8a71007a0144037805300da013c03589e30f8608ae42e873d14f1089e000816914ea0144037805300da013c035803d13c60d34528822710ba219c02b8a78844f00040b48cb514e905a61aa8349148a0b6c52440018c2e00f4028805300d601b4037804f00025384028806f00a601b4027806b13c61d0c53c803b0e7629c2055ca79007629c2000c0ab03a200f4047808b01221b6413a8a55005229d40008a7102961c7c07f8f7104560cdc10087c30f8e1c2440d85b309664b2480940ff8db2023c04888df11b6248c4b8879110361f0437985b302d100060148a750db200ec0068a79148a07f4113800102263b1406c8a51147a296452e83c31a7e2424a204001805229d411380ab03a2091c0068a45007629e40fe82750db2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d242048a63081a04945938ef90022025c5ac80e71596502c5488b39017a2114641839d155e21345af881b120e254c19f8d9d07f219cc2d1440d9df2004405e8845109a1032204cef9002202f4422884d16be2d8c36d9008873b039c1ce41f59b8a32a40e880cf03ea40f2092cef90022025c5ac80e71596102406a8a910bae02f44268b5f0ab61b646268aaf007e0d6405c8a0f1172201409280e318fe2eea204c0bd1df200444268b5f108a130c5b1873d16ba1b6c379923b086d0ffe7f786b28777165c32c80ce81cf37c45a483bb16723244252849f01ce2bd454840e79dc602f477c8011109a2d7c04b86d9035e30ac96780e7155d0eee05e8ef9002221145b1809716b2206c31c8cad132a24cc4a68e048747127c36c8bfb035e4b3c0068dc513ee06c43ef83bb001a37144fb81f705160a1c1ff842507450ffe7098de887af27dc880439d989a2b2a168c6d9007630ac6638ba504260b8c2a38333193615d205ec0bd03b32d24098c7b30021042e36c897a817b2d240858b1307fe00ec5b181d90836025c5ac840f1522068c3e183371076381c2d9840916ba1ee44eb87b715ca380c1ce8aaf159634dc0988b39116a241c4a98ddd19d23d941eb867d017a07f4168441b8fee000c6fe92ff095e2042207c10b09890ffe5af840916ba103c3e583fe881f076440a8c89028637c20eccdf10f860cdc36c81b7051a1f0404b810b1626380c6458ef3155e2b2c548840f16be039c40988d116922ecc70a84870de6000c24181d90762415c59c40e796b2210c3fb87cb1bfa2d8c07389072925103e70187c10db2025c63387710e6a428c37984d5061510362b78b6288131b6c203c7d3081236c21ffc73d16c5042e1ff8c6b0db23a9c2038b63052a042c2b7440b9d4e1b646358bed0df510261468026880f0ffc3e5900a87ff00443da8c1715c90fd658983b110862abc69c859486531fb43f7816f1c160fb451d8285241a0ca2043c08701061a6a1eac541110d0f46291913287771b6465c86f4833f3ec47e6819e873b2134645439786e219121c7c84d17b60c2c1c4c53b0f250df60a18805100e152a06ac5e706f203521b1c0870eee111a08ac06702290d6e4ab835591421ef206ac0d50c164624067434980fa11ac067434395262a244218d8085f70bec5734341a2ca025c9044339810e020c683433193422d4218cc0870f56425ca034315951e2c444d68b2485fb07a468e804a85f72ba456e8aed150a2a8c14086ed15bd0bd60d792ce85db1b646be86bf26110bae34d838f001d0b9600184011a3e3ad20d7c0cf043206ba16ac207019d0aee592871f16a108d65948ab10e3e2daa106c6d9129621343b882351e3614e41314207841a081a13cd0310f2d07360f98c2706ee2f642ce8314828710b44d1413785763042059c19d04f1021604285770fba02cc32894b51f5902ce3ee8085002e04dc0a1800913ca02cc084929482871f740a18009010a15dc311847f262104de04285770fba141c37387891f5902160a180850fba4d4c00484e1072e414a042c08509c215dc3ee81930322182409b8fac810b13840a180850aee1f7417681930b8607344a740b38aee1f740598e8d05a904de3ee8143074e414c27f92ed026e01a216ac05b1c12253a0c7c5770fba127c70488a4816715dc0c982e505aa1f740a1819326a6063c2bb849f09c20f4405942e58286064c68585770b3e0b5604286f31b961b7417642d18e961d240e542cf96da2d4c866867500122d82165cedf15724f1457742bb8cc61eea0ffc1ff03950ade0fe81ca82f72adc40f8aba80030004776402d805a00040bd42b3800200b427842af805a000483e4005805a0012155c001291509e60168001056d09d6016800105f509c6000914a80bf00b4000805e833700b4000819a80eb00b403a426f805a00042444247805a3b3a115c02d10f9089e000802d11f507fe016887283fb0004016889e80ab000402a41eb800221e20e5c001112507263af87fa83172c543a28b10826b000c4a38eb1006200ec55f86c103924b7a08fc74316f22d144a486ee81f31dac7618937081501867128b2880731f4c084403397ee349421780f880632b9c56e884310762bb401d8af0805f0f8c42c87e50f4624b2016c1cb005e00cc50c802d127600c45108039142a16d40ff403980622884016893b143200bc01980611472002450e818b0b6217043db89f915ea2812018c1fd143100b60188a11143200b401788b3023e283401c8721066217a43d8914f13fa28048138a1513f24f9c06085bb021d00e608f8a0d125e00c45088a210072002485d8851143a28046028a151e8227e41bf8e4a807300e450c411f9432047c3db8a04823f00c4508811f03d6025c2f490db0cde28d416682df026a28b20f5c11f142a10e4459803114222864016802f144216d40f58a0128160d9c4fc812513fa08ec0b3807f055907ae08f8a15116600c4508802f1bf234b44fc411f916600c45088a19005a00bc68e85e315ea27f466689f91402047c51085c10249047e0188a1113fe0cdc474898f012e0b348398a39145a28d43a683c314ee289431286f680632864018803882231b6408f4031822200c42618a19005a00bc0198009012e2874510818b0b7a16c44a089431242229c78487110e3e28944fe81eb213a2f0450089f9141a) (q (ReplayFast.packedGroup 6 0x324436c849f16aa082c10991068157130c774948e813712fc78d4083810e2062037c7d7010610ac831401980320fd4055806f013601bc433867304860042055c73d04dd0066037867319da3b6400887d9003215dc06689b70db60d5c10492cf1c4d0066339806f19da3b643ec8011029a037c3708003053a219c14d87691ea23af40558391073206c45ef908d0032141c2828995098223b486b94dd081209cc3d98d0f151d0a76339806f19da3b6406f86e10fb2004414e86f50de64abc91d82df013e0faa14ec06f0ce633b400891b104dd062e7e785b8819b42340c587f71db21f64037814d0aee0334370807b29ba39047a89041241a0c64260418b8fee3b64037867301be1d348d788671c820dea066c74d04dd01be0668ed90316042c03742778ea607aa085c6db0fa61dec78d8e5d120501be0668ed902162134037826e8317042c0668ed9109a062c137c33116d5094e0b0801483171cf41fa415f82be0a920bfc3af07660a94001815f884e269c0af8c7e82ab21341b891a1042619bc11d93090096179c08c865f100a0cca066c0091c4e062c004801102fe000c200810b0fc221b40a6867304a6102406683f508ba19c43b486e11d7a02ac8518219001e3d1c76b87b30c4a2d2c45e8501049206c484640cd84a610240c58009002205fc001840102161f84436845d01560554066834d15ea241c3d98b4b1ac22a3a129c00902161f844368fcf072e3b4c10980af04a60a7438442538db202ba0bfc10b0fc2002443680df02fe113c2bb87dd1b1a094636c810882ff19cc13b825f02a5042e339817f02160fd446e8ed904a2000c06f87c10bc60dea128c10b07ea05fc33988dd0316389c33988dd0022100464580ab019a241c7018409069a104c870410b87421c8c0bf87c10216042211fc7d70c9d0556204818b029a002406f801100064af420087b31dfa274c5a58ac9256e0be43428683019a0d34234823f117a265448383c502aa02ec353825104a624cc13743a19c06113c0bf86731db2108c1d080028847380c140806b03160fec3e18337070244d420f9169151d1026558841f15590fd65b4841f169d05fe339840916d61cf43a68b6916ce1b6c3e187c10dea1bcc1fa86db084600243ec8385255e48ec06e84d502fd108e33984248813062c33983310e7a1d3420f8b4f169a102436d87c30dea1bcc19b8423084b3b643e98811255e1e04247442380061b6c3f080090fb20e1400892af256e48ec5ce8d6b151d107e33f86750022002403544098ce62d3c5a683f58fb60d5c76c8815102210ac3c082ea86af037c2bb835687431f5c40a881108561ddc175437b810a15dc3ee82771f66053c12f8f9f07421ccc1bd85370f310d5e1d08d4c848b1f5c80c414d829a09140c5883b169619cc3f0925510aa206c3b882e71296205c3cf870706461edc0184245829a09143fc8010848b053440d8673048a09a4121c45f04860b9a122c2450ce6117c0a6800900d619d46769426848b10743db828084871e7c20f8421001e1cd48ad8bfd20ba11341ab414d80520b3a020c663135219443e89199029a01020f1c7d3105d076640d927f1aaa1fba0ddc56709d502f61218287048902de0dd806b817a2d6c0f18b5f00d602da092cf0f069101ae0f18b5f00d62abc2048b13057e076404b8b59108604945b187cb108a02f45ad84231a1a1c546038acb00060ebc0ef834d07ea395c54883fb1e1e2b92211c1d9012e04945b187cb083721142118a3a881307640928b630f962114204841b07ce108e5f284368837076409290ef16c5102605e8b5b03c63cf2092c1e302490f5667688510fa60dd4013842107aa3e020f1c0bd0076366c0358aaf08362b2c2048b13084602f45ad803b16c60764426876b11ba078c00183891f25078e1a68a1f11d223dc0f1440983b21e2c21c8b49084610243db8534881302f45ad803b0811108e01d8b6303b202f45ad87d319e9106e01d8b6303b2025c5ac90bb00f620ec589441385623b820fdc36d190e104c0fd8c0a88131d0c5b1439d8022219c2b1406b8f721024035839d0c4a0764422841a83d34c540f4441b817a2d6c3a68c0316c50fce3da801085fb0dc47e78645262a0bf21cec39d0f862d241b88ac0873b106c565839d1672206c211803b10ce21344328b63162600445ac83c314ee26644cd86b71112427454881a31cfa0fcc33785b31735108e0928b63108a076220dc3a9169235c40928b63081b2114098439d873a102677c8011017a014c6cd439d88122d641ce8a91017a2d6c3dc806b280a2c9c2e48491081a206c4228b490b0e3b6435e440d873a50345484409873a2a442f5840910b62702204c39d15223d345af80bd11210e761ce8acb06ee10345b1840921062d62204c39d159610345b1807f0f7201ac2048377017a2d6c6b88eef108a2c4c008841b164e0ab46f1441b8b5a3e22207c053021110361ce8acb081a0ea45af440d817a25d2204c5b3184d0e761ce85bb16910e761ce8b63079e0e745b182ef02022d243db8ae51c06211442d8ed910363e821cec0c10b1624e449988f3132a0494a6e8b1314ee0f0c00890a10e4a2b92092c9cf017b02f40928b1310a20762092c0bd0f723be40088097109a039c5658125164e502c1ce804908123774252862c88133be4008809716b22ce405e884516c6) (ReplayFast.packedGroup 6 0xc10983f908322e9ca038a330dc2263c0a5899d0ff503fe71387e102a235c40b38327089603fa0a8c5830fc2071490b801900aa184c073c01110421f8431c87b3231a2c942248d8e81471b64238405580aa00449f5838f01ce0dec2c1805505be1f84701809f10d9015602a8acd06f6039c2c187e1001201ac72880a3178250146b38b1515262f4413f92470b6619bc57340a380aa039c1c7837b16d6471c00487d3037101561bd8b6b00aa028c0fa91c681470e3c073837b0b061f840e28d7103e60ddc0b4886d1cc60f8202ac38f01ce0dec2c187e100aa071404f81f880ab160c073838f003233342d9837b07261bac5b584c313b6002485d806b1ca22c540bf90f7132a263c49988c30b0e028c2fe85ff08da144c0a88495122e1d5402a438f86f64a8a0fac05303e90dee0738dd916e221343e0837b09b233221bdc84d0ee2252c39a8c1310260c8c89a430f801204c2073c0e7061e09f41e2430f861e2b340738dd921762dc2187c37b0022039c187904127d50dee187858307410c3e54980c105de160c62380e7078a00241bd806b21e624e4479830f000644d402bc95910a20db411f8057190e1524799430f8fc20ee47ef8d6715610a6e2f8866e81cf160c3f08b1505362b340738a93188e2f441879255074e037ca6388f1186a0e3c2f2858c874f160c801806a861f0d3c1e18583001239445e340e7871e0a6c56680e716d60f144268b1507863bcca06830f15610e3e14d80e716d60e3c1d383c59bb200421d3c84d09890e3e14d80e716d6160c623838f074317c4703438f95262b3458a85830fc249541c780df04fe01aa1c7cbd10b06531c4788c351e9e324214dcb151652160c3f0829b001a313436c8b6b15620e3c035800901be0044436800317ce2a4c37a81d111090a6e2c1829b001201ac1c78b6b109a252c3e083790be10a6e5b3829b1759039e7f18acd162a1e2c2c187e10742039c00480df002221b400187c301fa241c7e58ab106e24faa1d0cb15071e2b343c587e1068246d44ca8fe3126618c436c8583242e403a1c7cfe3071e37645b886310b06485c1d083cd13290e863c587e106821cf49c18b690fae4d343bd8e5c871f1e2c3f083411bb20e3c5b843938fc2206c60b8854871f160c1bd85f116961edc6668ae686f700245ac8583188e2a4c566827f0be22c547268851181a2b9a19cc8a102961ef2147c437021107a67e7839703d102a603b80a9051e0cc604b82c3886a0042147c85b049b322c14e420980221ecc8264159812e04c2054c331058601dc10480a9012e004436a8ef900060bbc0ac8d231936436c2d984010f663bf45a78b25049a2a3a054c097002201dc1048339051e222c3e680a91ded0a3e04b828f1dea0042147c28f012e02a4008428f812e00440ac829d051e1ecc75b43578cc22aa219cc077012e00ec3094331987601da18cc7d120360f4c0fd42c385860a7217cc2a1073d0b0e03b826f10b6305a14ec0971c4d09be04b8e9c841341cc03b413f827e0e9a0c5c493200d00d606f8371006a062c10987c31da6308c370828f05864e8c792886d03220a3463440cd84be051439988f50a0a003a055c5571c51022e19c86fa80ef01dc06680ab011507d6370877b0fa61c1c398812185461812045c0cd011604842f18ccd1e15048604b80cd03ea21345aa885119b62c7c5c3812100120fc4785408b812e00245aa82090c4a320c13786e10ef6022a137c097001208246418b55220e03344ff81f5109a025c11d8dbd09ce290a045c0cd0bc607d44268bfb0e0e1edc578808b0432290c12ec0cf1d01082604b8b6f153a2d542e080091cee07d44288cdb163e21345c38121019a1ab4785895504760fc446d8abb0092139c5bc8a431cce4a3c370877b05fe0e4a0fac121019a025c5b78009180a320c5a28e7716aa082454e87b715e2322c56b906703e908267b580cc8243206c7748af11916033404b8009180a320c78693971852254c75380970012206c0668e77180a3f246418b6f0682336ca3a8cc8819b082409080cd1e16090e753879f109a025c3b8873521460c2c04cc4bf013108265aa820901990486066812116aa082639291068243033442681210486319c4a5939b089a39d2090c0cd01a7025c3b882e7010e0e3a066c0d3019a04846ed80d3019a2de45c380970012014c73b868a824321447528b810ef61f4c09041b1a04a118a090c813083a3c2a069c0d304fa2c7a069cb87024206c42f38b790e762e04370877b0fa6202421b873101a61f4c3bd86e1012e0024291866d12063a2438681c7019d034e37085a10b56033c2bc80d3038e0974034870d09f21302090cb33012e2dbc5a285c90012320c5c3806b024241845aa412192aa24cc2c3894d17f10336066812115ad033654e80cd15760d4c04b8b6f001201ac36c81b1029a2d120d8c0cd15762ccc5c3871f012e3d9c0908ad70db22dbc5aa81ad0b7a0804379848303622a7401f83531eae249447087b71b2a2bc40facea7163d06c636c80cd035a1bcc24f833915ea3ca2090c0cd15762ccc04b8b6f2176003458f8b87024203540fa8a9c824300345c390bb163e033455d8b33012e2dbc004806b19062d54765810b024105367918688819b2d5404b800900d603345a28b3316de320c36c820d00a62e1c6b390b312aa24cc6a88e04819b))) (q (ReplayFast.packedGroup 6 0x3d5431880c12a0246d49238995293e2b8a039c07302071f84005809701cd02360ac800a80e70b3400540558e9a266c444860e809b20ec63e400b80aa040c2c1804d0016042400487d30ef61b8404681670e0d015600580090216002c08e90bb0fc2003442a80730b063d2400c804d00aa18e40af84830b0e30a44a981b50c9206e20afc7e10db203ea08ec6d9009a002c02a8583023a21443e0873902be20dc8fc87711c8a1c120afc11d0b06002c428873900e6040c0248f4900320134004806b00aa18e426f815f125e30a449988c312a626542ff86a921ee36fc093854d075e000c5cb81990c81057e2c18f490c720f2a08ec6eb020601cc2c18f4900320134005800900d6015426f83832a020f0c4a581c523f1040e03985831e920134005800900d601540818bc1189a540441d84df04fe0f7a081c40f0015023600480830e0e087484b90a480e7002c03985ed1c0e03cc02681f50b7d01ce039800b0b060234079884d0ee202d4a068a73102e1e7c0db80870615023600581030fae1f4c02a88370f160134004806b0c721f8413e8dfb239a266435b808c8207002c039804d0206014c3bd86e10b461c1438381b70106083a081c11d00aa20dc31c816d003209440848c4d0206298c4a9815e82db01cc0b6804d0016020c08486d91e521c1a0b6c00b0f0e013408486d90df504763c58073009a002c0138813281a20544688187023a12e4084411d86fe119c2318289216902d64268c6680e7013400580090b0601cc4008805016a50140fa811d02cf372414c40b5801601cc42680f310360134004806b00aa18e405a805304a24394626810314c6254c04641038032002c4288b11164a2b241e181f2816b002c0398807100a200402680b50206047612887068207002c039804d1002201440380b5055234ec0d440b58dc209643838299212e469c0e3918080e7160c7b5873900aa002c0268f6b281a01cc05a80f3106e091431c81031332266c35b888917ce4af465980191b1d02d6122877105ce0ae43cf9225044101ce7b585830e72064c026800b00e610a400784b90a820a3a039c193244a1a6a026c00b00e60dcc02680b5100e1f0a05ac07300160474426804d0ffe02d41b9816705c6429c208832f043215142a093591e361b8c743416780e634b4026800b023a1ffc428884d10360064004806b00aa18e42c1816702da4964969869d05b6075463f416d8ffe263c46185fd09da221a0b3c0730016213407988511036006402a86391bf6266435b815f9b1e4f7a08ecef300e502d64018ef2809b01cc00c83730016002403580550c72160c4be804d0ee21dec3c280f30286104400788370f460b6c1718173237634b49ea8815231e4af40018213242e26544c781f31b5623b446189cb161a2aa45968ac5034217f46a289110565013603983730f86002c0af841d209e01cc1b9897d0032002403580550c72206c4268155020626544c789991266230c35b85fd09da059c40d8073001621340798055003218e46c78801085e050c20e83f906e600242c18a3f242e01345868aa90b161ab43548697016a065c2a68ac5023a0df416d87ab028e12fc056415f8016413c039801906e6002403580550c72160c40b881910362134428879f0f421e8c0818d2d08220cbc1968995131e485c10c89331186161c9ac85fd090612fc2b04103801237ec085925880e7002c004806b00aa18e42c18ea700e6040c87b83af02da07e42f78d5f02be0c7c6fd87d304231dec71841f980aa18e400585831d4e01cc081816d001201ac87b83af0fc2396c0fc92d30e9a0dc452b91fb13ee37120b6c07b09361f5c96941039d4e3d2400487e1103620ec1a0877108ba252c19b8cc90a3639aa039c58300163a9c02a86390fc22654499807310760d04741845d158501ce4cc86b70b06002c7538f490032002403580550c721f840da8073098636dc2f88e07037101ce2c1800b1d4e040c37580550c72266435b8f4900320024035898f118617f4354852f132a24cc2c3846d0a2601cc3c5816c8207015431c85831e9200644cc86b70d521534005810303722134664410380aa18e44cc86b70b063d2400c81b50d521534356800b132a24cc2c58587090624fc2ad8fdb0346040c58685b1096608ec8a4416d82da07120fcd0f725a60ebc1718427290a269a0f9c00b001201ac02a86391036213487b8da701e5071631c883721ee26544c789991266230c35b85870bfa16bc28a8d8f08da125448989270e7a13d20b6c3af0fc2215400c800b001201ac02a86390372363c0b68f4107862a246968b0c82db07142e68d9d0b1605b456141c5838a16d42c580b5054a2b146968a82838b2a3c6968b24837336046ce8b1a82d31b843cd400b801606e40b480550c72004471390410f6620842c180191d3a2b245568a771baa14044ca8a8f1dee24cc6968c91242e26420dcce2700163b4c160810882d3389c22e800a81ff1c644b140e78ac60042005c58300aa18e400888211c4e006407f800b0fc2039c43687c11de617c416f856282cf1b8412840e79c4e1f842c180550022208407f86390032002c60b80e705be0e720a8c7b31be5039e713858300aa00641b687c70b6617c407380f2801700443f083710f8e084c3e1886d0016340c19987a70292501c14d80f502320844007400b8016) (q (ReplayFast.packedGroup 6 0x1ac44aa895d126622240a28ae10be2309c6c893ad02221b020a2cae302ba2bc40a288451c3d05160ae8af1028a073436c84c305aa1f0c7138c530f963214a2286f1041505160ae8af1079e03240b68d711a8605120b6c15d01d22bc20aec78b1c4e014c632414f8192206c63580308223037c79740c98152002c57080d915da33ac054800b02222b8201ac0c90bce00d43e3414595d21cec57587150f9a1b84194413595ba00c4054809710462bca064cae100162bc406488451c4103263e18ae100162bc471088451ed6057456f403587022a8c1bf8add06f22afc2f387c1103604d45788145001200d443680c90c4a05b40a78ae882db0de455f8577066e054c00187dd13dd054e7de8180806b0024579886515da1d34574805b006a000a0a2c1450bce316c713414587020de455f837f15ba04d4578815315da1d345748ae50786179c3e0881b15ce21b431587e7132e22845fd8aed0bb2052c3e983bb0ed904d62f38d911c4d03262f387c106fe00242bb86530b4a16840648af110da04d472184a71f1d04d61c081448193179c2bb85a500120e041bc83370f9e028434f83af261603247d98135070a32ac11e415d87022a8c1bf8add00762bb43f080a915ce156c0ae87c10bce2b84571844f15ca3cbc4fa8ecb15d22f3c0a5415d90364304018415380762bc40058ae1213a2a8c2f38ae521263d7c3e08add066e0de440d8865157e2b9c315861f1f7a077c574414f80762bc40058ae10bce424c56e8f5f06f22afc1e187c110ca2b9c40d8337213a2a8c0ef814f15ca18ac325414f80762bc40058ae1213a1bac0a2c1091d7a04840a9412f85b62f12085cee71301040e066841d1c31033640d927f1082209c6aa80cd03b21fb463389a90512040c0858143021f39d45e9410ba44a042c0078193187d042e3bc8794820746148bc40f7885610a40078777084e2f4c2a08733072a0772066c82710362104004927f121e35940b786690a4e3322010cc3f0ee2319c14f85450285007600e80210461028e5778a9b160e2d0c5b08ad5067a42f204ec7a302510236277862f0bf9021642785a50b4e14a43368163179901ce17180850fba15dc7d9814f0c2a3a8c066915680e31f6c1338e3f1cf20fba02dc09d1fa500d62ef864727c21f742bb818f1c86016c0a2400b80e204240058097002200d44118e9d00e6047400540718b0601cc03880a30016025c00880351046206c3f087c30f820cdc2d985eb011a047473591eb01ee3b4ca8040f78db60e0c0d682e31a9a086464c408d806a002c04b8011060625a2038c00b012e004401a881f00e20c0c3094071811a01c401a881b00e6002c04b80110b061f242f58b9e81a3542c4c5408d80e2002c04b8011006a207c03987e1011a0dfc1b680d115a62a645978b7515da30940bd40d1811a01c401a881b00161da437085690e0a0db475e81211ee50236038800b012e004401a882300e6160c8f58b0d162e2a9c04683730f390236762838280e3002c04b8011006a206c63580d123d500d601a86e102121b6401ac035001650940468071020502360b680350016251401a836701ee1f842c18071189a002c35187c71b8a280c2d986c303a2043c035810b11b202345a88b1119f22a3c81e8aac821f0d9c52782db01be0a449d7928d0c35042e01a8c2918c2096a07bc00b049a00d2038c0350606002a01ac0730016025c00885830fc201c4085815d006a2194701819700d618c40cc80f716562a549838ab3007e03041a9904913aa000c49c8933114e26540878a7701c60d7c58b40f78332065c0358631006a042c00588651c06057403880730b0603dc4ca893306ae04bc5458d1b148d04bea0c8d7f025e3c4207bc06b0c6201cc0058097002204246df8a7721ee000c1d787db03f603da0ccc19700d618c401a810b00162194701878b02ba01c403986a313762b3c5628a831542124438c85d1007e161c49a8933124226547ab810921ee145c3ac83af0a6224a40f583bd078e000c56187db03f5065e01a800b10ca01c40398583032d00d601a815d00e201cc0058097145e3dbc3a68ef6806b01cc0ae810b00e2002c04b80110b061f8401a806b29d624ac4678631018217444ea8109126626546df8a7721ee000c86c83af0fb621a40fd415d8016042c9e6886500e2054604b81510021042e005810b10d23c0403887e10b0a01cc03885830016025c008810b0d9205720cbc0df02121f6437087691d7a3d441c8839921f22f7a085c0730016025c0088197033221940d4810b00d61f6437087c30ed23d441c1839104c6193435a897f206906a60058ec5033301c400580970c261f8427b800a832f0424038c07102db0a74005407180164214a0e8071012e00440cb816d1d220d3c7aa41978662002a0b6c06b0c62002c04b80110f663a7454783c31145057e36c839e823b1b6484282f880e3002c04b8e270016025c00887b3023a160c36c80df283a421495e807117ea16cc5648a8f155a1bcc0608fdf090630da038c58300e6028c06f800b012e004408e84a1000601c448381598f663a745648fcb155904762c180730146002c6f380d1251a04740ac866f072e1b0c35d861882b3002c04b80110f6a319208ec09712c1034604b886512c101c62c187e100e23b1a039c5830016025c2f4807317ea034416f410b886a) (ReplayFast.packedGroup 6 0x253c46841b9816a049c094417f8fae071c72382530ba504a605a87d700ee109c70a86e5043247fc8b981290382085a093c427012e1f5c01e88451ef2076438a878511a22ecc70a89e48247427417e40b5816a01dc01d8127024600f2093c0b500ee1f4401e82e3024e1b647bb413b955a2c943de8b50824f02d403b87d1007a005c09386df17f60bd2093c03d016a01dc01d81238aa2082430940b582461f8401e82e3016a2fec36c81af18563534093813b07461bca09dc7e1002221b4645813b1cb5049e171803d17f606bc6a6801106da2ff49634123816a00f406c801117f606bc2cb813b0c2502d601e8551021100f6091807700163bf406f812300ee025c641800b00ae2c3c9d5803d001632b43f3817f158d00f60918077012e00640058b3701be06e43ed80b51682015c5878b3b190602dc01e898f1332266c46186b7111217fc83081271646269c69683af073502d621380b48373048c03b800b03721f5c21381c5016a2d020e2c00b1c6d06e609181b580ee002c77e4123836a00ec3f080a90fa2037c17181b9209631140ee8122837306d43f080a90fa2037c17181b9038a077642284271ac6076403788d0838b071400841d9908a08fa0dcc0df1f7506d60ee80df0fc202a40dc807f016e014400881b51db207e469687b31eb22d2c58881d9166d0146370877b00a107e63f080a901be00ec05b87f7036a07d676c87b303e72d445a58b4d166e041c4d28b2483bb1f4403f803d01be0a4a091c0df024500f61b880df007a084c85380110f66071459b41d99592041c6ea41c58b06002c03b8123001601dc01d898282470b8c3e8807f00761b643d58c2b0246311464c41b990ba0c620dac7e10152206c18c84ac83531f44642419b80062c1a0ccc3fb1a7a3e9c916419780222e320c7c4f309de07fa0bec5a9094e4d8a0bdc6e91d7503de3b5884701ee204a0b6c4170b4505763e5884b186232247cc414f8e7e072a0a6c7cb109604da048c0910e5d010633280408027058400941458ef63b42037c18d00dd04e63e5841d109631440c8810a826b1e946ba80ce82530b8c18080dd84a60eb2048c26504be024400784f90a0604e2064c8571aba4e947c58128813b215c3d1809d1aba4e947c540a3891a21c2046c22b118d01ae00480b680731b6462586d90072272421584210ee20fe4046806b17f6386400688fd23f100e662682d902ae1b6438284bd17f600e4046d4051c3100e601c817d1c3100e6210842b00120fe401c806b812e386201cc30518ae00e4005807680733d2493f8e710052028a01ac45104d500c63708406801b05740648035050200c4006878b1c4e002401c8add00d62bc4422808d15c230140a782fa811b2b9457380c9154600d45428f2f1baa367455f895312ba01fc465888915b617fc19f838b1e6100e6713800915ca003401a8a8515ce0a0406e80c9154626fc2108851004e2bac01c8ae100163cbc5788c7115b63bbc55f8347275a24bc34488c303b6074c2fe85ff011a13cc13a40398f16214406e8421004e50a43f0817a801b00c4576803b15e201ec713803b15e203740648035109a252c3b883831cd2003401c403195ce04d4576803b15e220840188af302121dc40064135826a206c57380dd01921e2c0b6882b15e22bcc3e58421102a061c0a28375005d0516573882b15e603740b68af10f9604d440d8e690ef62bac4a38ae501922a8c01a8a85157e0d1c39d8ae90db2102c602814d15c103760a28aed01ba206c0b68af101522b9c4158af30f960bac3c28c890a8215144438f1b0ba905b640f883715e6025c57340dd82da2b840058af101ba063c7778abe831f2b8c0b68ae1001602a41408035150a2b9c06e8af1128e3cbc42e814515da03245518d1b127230a447989531b1e2b7c6878ae90db2048c3e582eb0f0a01420b6c0dd028a00d4064804902da0b744ff8c0506ea217442884e701cd05b606e814515da05ec675814515da2b7c0b680dd023a2b9c2ad8035150a175c36c817b01922a8c1a3871f007e26fc14081ad04021bcc241849f09a2341c49289210a5a23844ab8755045e0ad40cd417b95da2bc442e89d115d61cec57486d90f821bcc2cc888082db037485d8e2681bb03740aecae3012e387a06ec0dd028a01ac57880c9006a0bec0a285d50dc227b43bf845108a903760a2806b15e22b9c56e8aed006a03245518a850db20394050814f15c2173479782d715be037402888450f961e14175414f95da2fec56e8035150a2b9c0d180c915462b7c2eb855b0172255c14086b080d72b9c0648035198a2b745768aa3150a002c5708a4b0db22e6456f803f0bae156c16b8a0f0c561d7c03585d90aee14620a2c0c9006a00ec75f8af100162b8406c800d02121b8475e8f51024200c403d8111070627fc068873282231b8443382951c4d00c63708ae7103600c4410829515e5003601d8af100162b8406c80c9001a1b645fd902f1e360d1478c827903ca3712064c035150a0324573814f05022b8c2e0811115da00ec1d494dd15e22afc56e83c3034636ac315806b0012387a088c15d15e2044456f814501d230120a2c15d15e2051455f80e91ae10516570815d15e20f3c56e8ae301920a040a78ae7006a2a14833844f1e5d04460648ae7006a2a140ae8af1079e2b740d18ae30b820a040a784c30ab6)))) (q (q (ReplayFast.packedGroup 6 0x1fdc03e804d00a600ec5a88b110066016c01e8003281647b4057896d133a02d464d80a102963b6468840b5806601340298b1100fa36bc057896f2816016c8f69217166e00ec55682bb164a0d9c5a68491126102be01d940b007a47b409d875f02961b843e68c9b0e6204bc47f80e11abe051c43589dc80fb014c01e83771ae22114008807d055a015a03ec04d00fa014c6b88845162200cc01d8b511086016c62680b503e602bc05b40b59ae221140088edb015f379c05c8e2680fb014c6b888450022309c2d9803b009a00cc8f6907f039a081c03e86731db602bc3e786510dc21b4c4bf8d7880fb012c588803316a2210c01e8003062a25444ce87b51a2200343af8aa480a70134019805b007a000c03b800b00fa2c9459b8b11003247b4029883b07662a3c5a885d7062a2574444874d1e622d340e68aac80fb502c03b800b009a00cc02d803d00062cdc5888a8f13fe3014029833706ce21b40068009199e02da026c03300b600f4001807d061e02dc0be80771906002c05a8b0f1682499c1d9804d1332266c35b888921662c8ca05813107360554a01417d8f721ecc0cb884519160212071c6110c4e156c76589f5156503867e787a10f4a0b6ca058379007a32dc50980c708fa164c95783e91abd034e4f880b981421f3c097407d861e021403e91ed05b611ac0678e81026101f605b803d23da00cc20f87b90f661edc0cb800d06ce117423580cf00fa36ec3e387c30f9616cc40d87fd100201dc78d8c7f0c5637ec25980e31b2d01f68f6846b019e11740aa80e100f901ee36c865b062e1eac0be8d79060e17ea029c03b00f620ec03b40338066014c1b3805b2269014e02d8b4b026200f4001805b162a2b341d8803300a6071408083831696034c5b58ab106b201240e781f90db207642738b29035a06bc2e280b90642242c62980771d0206ca0fcc03d00062b341d882bf16ce077c39d874d1cae2da403b83f9108a009a0e7c05b01a6206c1a087cb039e20bc5b441cf81a6206c02d8b1500a62ac45b5803d00062b341d881c502020d6439d8b67039e30140eccb3b129a4ca20e7c0d306821f2c40d805b00a600cc0e28101070606b43e086d9064208647bb85f080f700ec03d807681a7016c01980d306ce44d2069c05b007601dc0058b3b169604c4689803300a6071408083830157090c069403380b60f1405581c500b62c540298ab106b2040401e80031696252c4ff8b6b046a2ca401f80330402365446c8ca52242086406781cf0f86211403b80fd159a36ec3e991c6839f2ac401e800316ce1d3476e8077159a1f2c1a4403380b602ac4ff8b2912962dac5a58053156207140808b15007a000c3db800d035a2d9c0198acd1dba077c6a541ad8db206b2055c05b1676002c693807680672fdc01980aa838f1d3403b405380b62d2c0e2810103b2014c01d81552241014e02d81d900a61c9489a405380b601dc0ec8053284d055602d837104761f0c025815510062a920e2c1c5038e073c0ec81dd801207020ecc05b0789073e02d83c500b6071460a8a92838f016c54985e7038a071c00681c51b220fca0e3cf0f081a2d2a0e2c05b15262c5403b800b1676179c0e381c5120e073c6e7800c839f2ac40058b3b0bce00f40018d491bc9071e02d8a9300ee002c84e8b3a838b016c549800b1676179c01e800301fa46b456641c18f9621140dcc05b007a12d20d9c05b0ee506a677d801080b7020c06c805b012e00442ef866f00ad04a6008812300ad016e04b80110f6606a404b8613155a00f400180a904de025c008812900b62b220d4c1b30251054674880108253054405440d59b0200f400180fd1ce61cf45b980d5152d03fe5fd8c910117127c36c808a81d3095c6c140df86ba47e203fcf63021101ce4a980458d521ab42ad870e807b00f402281b91c4d0116022807700e600f400687b722f501be3eb89ee808b00f407481a90252002c03b80a90fa201bc422804500de04a40058077108a02a46388073007601fc06f80b7007a00340e08d8301e63dac4668bbf0c4e1edc5648b4d01fe2ab20e0c4c51b0506e63b8884d0a361e4a01cc7d70072126427083a4816b01ec18193aa8107025c00880a900163bea039c083016a01dc0058073025300f4093ce4f0019045602b8010816b01cc06f87db083601ba042c7b7001901ce039877b00dd020e01e829c80e701cc27087a70fb63fdc39740739da21f6c3708f7680e32b0c56287bd154101be008803d00af1ed4006403d85c600f402b80090aee004403786151a9a1944039856280df015c0378057007a0b8c3ee8577039d01be050810900ed015e05a84270fae00f417180710106015c4228f7903b226a438a854900de0f6c271800e80af00f404180cf00e202d42138057012e1f5c1718115024e05bc0428d2518fe00542e982a3178a418a093c4270fae0b8c52b89a702c6005419a82a3178a09aa041c071016a1f5c2138097007a0b8c0208083025102160b783f6810738fc374826717d101c605a842700ae1f5c17181270106021476882671b8e261c63f8070810b00f405a82e304ba020e05a87d7084e025c01e82e303723ddc04280cf01064b2c43a84750b9d020e3eb85d320a6418c7078082810b02d43eb803d05c63ddc0678127084e015c04b8c7f065e0dcc42780850b521efc23a864f1026) (q (ReplayFast.packedGroup 6 0x3d145e3892f03a6076c1db88c30bfa034c2ff408b80663a9c042407d80663a9c09340738016393a030c0551c4e00cc1b68c970369016e03b800b1c5d01560298055002200cc7208bfb180a21742b14055806621446024053964a0214026c13100973a9c019404580660b6c1b68ec91ed100ce022800d12b6012c3dc8073032e0184019810100fa01dc005909d166d00ce03080330156013401e8003008a016c3dc8073032e00248fc8843016e01541d8800d07f62a3c9f28e7d0346241c486819901fa1adc03b8845180a014c5928d15062901f6547804d0012012c42287cb1f7206e2039c04500ad0156022800d009a1a52025c0451c4e012c02280ff00a901c604586f280ab02ac02291f900aa2c5c3a6873b00ee014458c40558156013402291f900aa2b3c3a68077108a195c66c4055815600f4001804523f200cc421800d076201548458aad00c301140424055807a000c055804523f2012c0198907121a03f435b8077108a1f2c32b8c051fe61fb420f86251b122332025c055009601da02ac0550012018405b404b80aa0024025406180162c3c022800d007a000c1fd80ab009a00cc005862b16822b1c34b8aaa80ab011408a404b809a0702022c0b3008a02ac02d87b900aa012c5a0926700c217c477d819700e61f02030c033008a012c59b841f00aa02ac02d92671682085490b80b300e201842628b3d0e76078c59f4071808a3bf4025c04500b60154055804d007a002c03b807d06e603cc2e380a1002201c4109866f0cbe02d40f4811900960ccc37e854709820a342ba925103ea02da05ac66f04260dcc05586d905a2501c08c80f523dd01c600880ab009a00cc01e80031d221ecc0ac8aad164a01c448580e50671028605580f3001601dc019805b001202dc42287cb105e5034262814b1fe6038c414407d80aa011402d85f1001601dc6c880ab009a016c01e800303da004202ac0451a5a01f405b800900223bec00580770142056c072805480fb17dc022805b0f7201f43128c83020e1ecc6a3819680fb011402d8d2d1e9217dc05980ab006600f400187b900fa2d049338b0f166e3b9454683b103461ecc356819712ba08ec9f9407d9a5a011403e807700b617dc0268033016a206c42280111db205443d98222816b34b4022807d00ee016c7a485f7007a000c059804d1c063f0c06a80b9016a12b206aca8f162203041d88bc6817300f4001805b1e921ee40268fc3020a00cc055899f00fa01dc20f80b915122a9c7418e91033e2f0c344892f032e0ed40e988c300a217fc2fe8b1901a704b40c740b98066107c01e80030f7201347e181050156375431d80b9121225541728f271eca43740cb83fd00a2091c3a08a9681730ec449988ed0b0e1ca479682f6816701140268ac7001601dc0ee80b2816b1f2c0dc40b3809a0b0a025c37114550116025804480e700cc029805b007a000c00480b7108a01dc00c862b01fa01ca025cd1d213a012c1b880ab009a0bb40914061807a000c00480b7108a3f6403b404581560134019805b007a011400884ad00c22bd40d7813115922a3c5928b11155a2d4427d82e480e32b245888aad169a51347e54055807a0134008803300aa000a030c04500220134019803d000634b45fd805582622b245478b11155a282c5a6404581560134019805b007a000c00480b7008a34b46028bfb1036211403b8e5b257a18ac02a8a3280a701c405a8a8e808b0024055804d0066016c57a81af00a6206c42280771cb60184022922f1d4201c62de80b280c31b843bd8e810e0a034429e405395ea06bc00480b7015600c43e085b3008a1f2c4da87850286453405c87ed0c4a20a4055814b009a00cc02d803d000601c4030805301a62adca268b7480c300f400183b10156339c019805b00c20d0c42189e716fa2adc5ba8edd03be23bc4768c7b044e10ec85540d3807a000c1d880ab029600cc02d860f00a6360455b81a31dba530435640b98db207ba038caa1158a2a0c569851900e10116055814b001202dc026803300b600f400180771cb60d0495e80190c5648bc02980450dd6254c4ae80d501fa22247988aa0815702e4055803b00ee002c09380b9129600ec03b8033001202dc315837300f902ae68980d30e4a02aa069c03b00ee02e44268d1300620134074820d021102e601d807700163bf400887b5001a02e401d8077009a00cc01e800315ea1ecc74e8ac9155a2a3c07e89071ae502e6008803b00ee002c02687b30f6a003459b82c1024502d62eb8b248167170454540af807a035a03ec05b00164eac01e8003161e31f44cc86b700662a340d18f4900321ab203dc1a10165014e02989730089014e67386110ab61e4448a91f2809b014c01d804d0066016c01e80030f722c445a8807d155a02bc0cb88450f9620bc0a580b523da301403d8125151e04ec006897907f6476a05ac05300761ee4057819700b621143e5882f009a2d3c5a880b5098a18a205ac7b9015e065c00480b7009a016c0838053108a25ac59b803b007a1f2c4178b4f00fa2ab4588803316a2000c5478c8b001a0fec19f89091266161c241873b19222d32057c04d00fa2ab4588803300a600ec5a8884300b600f400187f7080236bc1b382db015e2a3c23580d3067e02dc76c8905121a267435b8d1102961b843e68f77166e041c6ce40af9b5e) (ReplayFast.packedGroup 6 0x40e32880b681ff15dc05b40f98f9e02da016cc870fae302c22d84171356009c009401f803e00b200ec01d055503de423810e81eb107408540f386560172017c7db005d00863e5802081db3b8c099406d882a01b2075c85702e9008e01182ae800b008c00240e98c4e37b2073c7d7231503963b8834480830ba402040e38af6033a012c847004902f60148082808f011c1098149187a02f48858e2a81c3084c14f8345198e11ec3d382248007000c08140cd8006033206fc0030f1d037600182ca8127000c04940d980060b3a06bc0030305035600184d681a7000c2fa40d180062102063c003193902fe00193308173000c8a040b58006209a059c003172102be001920a8157000c90340a9800649e2052c0031c31028e0018e548143000c5ca40978006220a048c0032009022e0018f12810b000c1c3408380062ae203fc00316d901f600189ea80f3000c58e4077800621ba038c00316fd01960018aee80c3000c5c2405d80062e2a02dc00310e101560018b3080a7000c5a940518006172a025c003168500c60018ad48057000c54d401580062dda004c76b0dc210dc02b800300aa00ac3b587d302f610dc370805308720144025800919be271c382860709763e5c247912709c200c440c8ea91cf2147c00a82c7030e08e411b86d3037617cc0638e4880af03443824055886e1dac3e986e10e62002402a839900ce029202ac6e1138d014e0018029163a1f4c3b5855f1c3101463b587d301ee211c7758d6500a20f941e883e680a3211c77580510fa603dc3b5800902de0fb41448285021e11543738cff22b1014642387d301ee1dac49687ef1dd60f444ee404b8006012a026c7d30dc236c479d848c8097386442980f8808b000c8e140338212002a00ac7d702f203aa009c00323ba000c9158427002600cc70a80148067004c1718427252d00563eb87711e36413c2a289e522b9004e21382e30fae002400980dd0749004e00487d705c6109c0098015054e413c0228086802b418c13580630029004e21382e30fae002400982610065004e4c38012806700cc022c177007f000c915403d805200ee001902280670b8c213800902fe429c019904f047e000c3eb8771218a21c40c48c928067064416388d11add004e1d28013075900c6270813e805f02443984019a09e44ac74c8e59192900460018d6301462062006c003004e028c2d1400ba3a2000e3dc80330006002c008800d07aa065a006c0570066002c008834b00ee000c0068045009a37ca008c003003235c400c8011001a376c001800b23da003401988b706ea061408981648033004400691c50065004600c8003001600f401981cd00221b640228077217632a44de87df019e00bc03c40198066251c03b800b000600ec16d801914de00c403f403b80a2002c261800900ae03b2018c00d0db204f2017c00b1d1a042200cc003001647b401987d906c100460058003006621741f18064801b00cc5ff8002801700cc0018375017e00cc006801100ee002c00c8851035100660198c5900050046019800306ea217408b83e3079e00bc47c811b04810036001803300aa020c0018051098600cc3dc8efb032e17c493d40038022020c006803300063e92006c003002206d2001c019002200cc01e800300122f04025800d006201dc641800b158e3404555833b02a6016a018c04b001a00cc5e0801900a2130c0af808b0f9600cc0ae804b1782214400480110dc21dec01383dd02ce4bdc17540198032004402884c305c200ca00cc051098600cc08e8011007601dc0058033229e2a340288019155600fc5638353007a000c07e88d909862cf48cb82730e3208b4477820117923af408f8b3e80330a8401940118032206c029805d007601dc0088031021100460199041001a00ec03b80d9003200444108e4c80bb00cc00c8061012e02a402e808528c90186029801900e202ac03e8b7527a2018203ec019014201f2055c81b00660d2c2cd9202814320dc030c06100ed01c60298033003202841a5807101be0042038c0330142006440d80708143003400c80770f6e09a200cc053006600645e081288033006401d807700a600cc82081110211006602980330f720064250819710a201c43dc803d0942065c04b8b6b001202dc07980770c564c9a039c1b108cd018660c80328033014c028803d00061ee403085b30bbe01cc03b85630032065c00480b71fc6156c3158fd5146501f60298bbe80e700cc42e805300fa01cc5a6407d806621741a5873b169e01ce09880718f9604da030c03300c201c41a59253001a1cec95f4071838e0186029803300c22dcc1a580e719ae3df2030c73d00a600cc03b92531ef9014e019805310a2004402884c3023a376401986d900a2130c08e80531036217403b885100221ed4006836d0f8e16cc0d7801910ce00f4001806115922d442ad8fd70a4a115c53f40618066014c428813080a700cc02884c30db231ac60b807080a30144029405580163bbc03b405180c20144025800c80a30154030807d00e601dc01d805101171edc7f9405180e6014403b407d806601840048055293a3a9c85d800d00e601dc057808b00fa1a52045c0330ce6057203ec033223a0cdc753803d012e3d243dc810500fa00340398077182218945e08009016e000c726808b151e2ab45a780c11e82))) (q (q (ReplayFast.packedGroup 6 0x1b8452d81350091013e464803d015e045401480790072066c1d8806507f60e3412487cb0422003201cc0af0072033c0a28024807302bc01480e700c2005405281690071012608687aa808f0dbc023404581fe05ac0b085a9016e3d4c082403d805200f4006804507b202bc047804e808b00f400687cd0fe6038c097403d818e019201cc73b00e100de01486d9001a00d63bd8057086d00ce02e803103360ee403580ab1842095403f40258052003200bcc79015d003600b800d00760174052800b015e1f2c0a1803c802f003401d805d0016079c057400d815e002c006856510a61ddc3c9400d801a029400580af004a12343b8804504360d12006c00b001a065c052814301e1002e00580150db2021c0cb80b1002e371407287710de63c6c0198539016500ce13c87970466079200bc0b10016005404381970076017400b801b9922007c3e586d900d61bd44c9801b1dc6070c24f849d006607da00dc84b0f961b6403587ab006a06fc6b6801b0e0e2f8c0428805278500d60fb80cf00ce00ce031811323a5007e36c8caf1162084c5d286f30f0a11bc5f181431dc600dc19a4017810e065c01d805d0f96018405880310016005436c806b00fe01c40328017195e026437a86f3006a07442418993109601e406f801f03360ec4019803917f6012c02882f70c4e30b201cccaf00621b643e586f31326212c03c819b07f6206c24186f503a2026410f873f0e82015401c82d51352314c3f98481139a16cc2ad83b11cae0bdc3c688ef194a248448384d10bb6110201cc4a919f64c92019c4730fd1007e36c87cb0de6264c40d86f503a20264035801f00aa00cc3f989a919f614a404d80691f2e1782019c07f075e4664253804b05ee189c06c8f0511e1007e25191990071005e0328087032e00ec02e87cb016200c400580150db201ac03f801717f6324402580510dea120c4c9862703a2161c425893900f223cc47183af07621fcc053819a802f02c406e808300ca021c0cb803b00ba1f2c03080310016005436c807100d601fc02a801f029a01e406680cb033600cc3f9919907b6129c37c805903ca005c02487850e1a14fc29c852a809315cc08389ae80670104067806e803f020c3e5806100621b64035804b00a2007c6088c6f07ce14a437c80590386043c5ea401f80fe189c2ad873f0e8201f403c80cd057e032c00f8405080600cc3b1835b0b5d00ce39f8741006607f41ff83c10091007e15f86270e3e156c00f87bd0e2e1d8c01985330d65007e15f862712e225bc4bb89791266232c35b8889194221dc2c3858b0a2216bc21f81cb003e0bcc0fe8205049e2262065c2bf07f60ec47908a0712161c9c1aa40c78f6e014a059c4d31e6d02c60438197015b0bbc00180a4814f1f4437a86f313ee264c29487eb0226018c0b181f703860eaa04cc6d9295d021e3fb80ae809b1b643e881af1b1901263a0814e807f0d4c01540338342067415b400f80620cdc059809101c2020a005c00b032e00363d9805280171bac022803f108e1f2c61f827b0ee2021c0c98389001d001e005800700520052003c74d0099000e08a80030f3e001c00687a10f9600a402e804500761dc40728f1b21460864379949908de00cc260800f1c6a01a406580ec8067151429c845f0161001e00187cb001a050c2168801101610bc014805d008a00ec0ab80991e35000e08a800d0066001c014841d028610b4024807100060182024c021108e03dc49682d28007107403c81430f0a0c9403f8003085e10b4035873b002a36ec62681570cb6020c02a804b00a603643138d8f08b23b2a003c033001a001c13d8029007f01c4030873b002900f64248588800f045416d803300d636ec32d810f000e0d940ea832e800f00cc08a80071096206c6a98dbb0cb6014401e8c910946120c9b18625005201e4015804b01b2050403f403d806604546dd865b00d6043c36c865b05b61bcc2398cfb015a1fcc647832e800f1b6400386f28067003401e803318ce00fa019c1430f0a32242a28f1b006500f60068115007a2014024842f085a050c20e8013006636ec0ab870508f214e405880a7041502c6626949906c5029e23c82db0646086406780a701f612a49008312807b003401e80498db200ca01ec115001a01ac063821b043200f43b88853103201246e2803280930b6c38281b7058e003c197818d030e0c3418487ab019e11e4088800b098205c40848e351a0900f606382190436376c6dd803d091a016c64080ad20ba2eca01ec81b018e08646ed8dbb04020c9c40c87850e0637bc07d86f50e3611cc0e88049006e02c4640819500b61b2c36684e9007a03cc54e40c780160424072803c801b0454370877b214610dc3bd86e100121f4c006804f2256109c01789b1018d013e37087d30ef61cc421b800905b601ac0f180c70f5611f408b814304da042c027929c822f1b843e9877b0e6210dc16d8541233e13e45e5912f26c61b4c0318c4e818f016c0638e591901003637087d30ef61cc421b800905b603240138d31091a0034007904f0a7e2f2c897831f0e1a0a141918310809b00a403040278ef621240268026822b00a4018401b8dca086400d402f9da200ba010c8470041026e3c2809a822717dc33441118bee199a087c5f70b01042e2fb8508820f17dc28740b78c4202da082c61d016d) (ReplayFast.packedGroup 5 0x3e444ca895303b6000449980368017002c01940138016004a008c00b0021007600580b88037002c051401780160172007c00b00b5001e0058009000d00361e48643018634ca004c0af00120092005c00b003e02ba005c0af0016003c480801b0149002e014800d0056002c00e800f015e1f2c4258901186202941b5841d01ea06ac039400d805200340258015015e00a40058061001e212c39d808a801b00a4018801d010600540ef800d002e00a4018801d01060d4c03f868900d602ba00ec00f014a02bc3e580c90039007e5f9800e803b003c1b4872b042604e200bc089001f0294012800f007a02bc3bd801f1f81003e007802700a202bc00780290096009c03f80cd00f200f408a8017014a02441a780bd0056008402380410019005e05780270052003c01e81150f96005c005c0af00520024013800a802f01ac03f804b0c4e033400a807900c2005c46c890712a6029402980d90c7642cc833801d00aa00ac0238092803b01fc0308627019a16bc03c851100fa014c06c90b320ce437435680550056156403d80470106077c118801d0452010c0fe8297111e0efc0f5401780c201ac03f8627019a005403c807d1852329400b818b1e8203a443b85870056015402f848b00460c6c023808301260afc138888f115a2464021805301b208c446b88df12761adc28885af01de12dc2d84023802a017c6528065008a008c006877b0dc21cc412482ff1139009e0578027004901160f083bf11c50106004806100d6189c00a805501a60354062403d815a02ba01cc6db0ef631343988121068900de31b8988802f18cc639400f801e009400b800918f2034200bc025001e035c06d80b4801f00e45fd8039006e00e45fd8029032e005c03f803d007200944dc80770082066c02286790db61f340cb803100f21da46e2800f0e5e074429b804c808b010400b8039004a26e402280768083005c01280391372010403b404d88020ec417b8e5711d20ac44ce81c90f2d00d636d8034808300e47468dc5205e2fec01e87d1009a466427087f31352010404c828705060f5c0368e1301020252022ce8d1922371481786d917f603e408180ff0fe6474c145804502c207c43b4810528860e6438540498256356a01cc03d015e04540148079007202941a68062807302bc01480390012003201cc017005200f4057811500f200e40cd804f120e236400a87cb00c20294006877b0dc2015c02c80831e420c741fc82010b46296c97b8bb300921ea419a405783be020c04b805680c7020c00680598ef61b84663404f807a02bc08a802900f200e40cd80150f96329476e8083009e025c00680578ef6)) (q (ReplayFast.packedGroup 4 0x241c007804b21ee18c40068995131e0b1447688f701820124015835101060afc79a844500161a8c0d382771189003e01480170012008c01d400b8052021c0cb80170002002400781e30075001621380130ef61f4c000800929ee0042000c0090052007c0528001015e0274695808301d60082000c01f014a00a40188009000e1b640578005013e0004013400581b201fc00b806b0c56006c03080550142156c01d8fd7086e1dec0cd802f0031000605780a50002004c16482e31c02181a000c439005200c400480610036001c37580af00d604042618bfb00a2012c00f80a506a2020c02980d900fe005c315807d0336002c7eb8f91132a265c4c785590aa624cc46186c7194243cc43b85ff0bfa11b4178812b000a01d40008203049606f2013c0210105007e0148017001202bc00f82550075007e0048029002e00ec00386d9015e007c0b681b7014a2ecc34d818d0059007e01480170012006c018802300960034057877b000e1b64035807f0c56018403e84390336002c07e83b903020b144ca89530aba02ec499802700aa0d1405280d900a2338404b8173003d009e315855b0b92363c15e86b30b0e19ec00081a5090a075c0464023815e001c5fd8034802b1d3400a4021a6aa00fc018401f802e18ac018807d033602a407e8181217a) (ReplayFast.packedGroup 2 0x25000e02bc00180010fa600e2001c00305de00060148001006200140488083014a01e41a7802b0012018400b80af06a20052002c0a50052021c0cb8007000a001c0148087032e01ac0048061002e000405f8079006201f400e819b01fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h54 h59 h107 h115 h116 h122
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3241,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3947,Z898,Z898⟩,Z1538,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,Z2389⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,⟨Z1296,Z4083,Z1296,Z1296⟩,Z1889,(R u115 Z2636 115)⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4160,Z1421,Z1421⟩,(R Z2112 u107 107),Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3267,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3963,Z952,Z952⟩,Z1570,Z2327⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,(R Z2434 u107 107)⟩,⟨⟨Z576,Z3656,Z576,Z576⟩,⟨Z1350,Z4101,Z1350,Z1350⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨Z755,Z3882,Z755,Z755⟩,Z1471,(R Z2164 u122 122),(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z162,Z3283,Z162,Z162⟩,⟨(R Z1000 u116 116),Z3981,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1610,Z2346⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨Z1187,Z4049,Z1187,Z1187⟩,(R Z1794 u107 107),Z2472⟩,⟨⟨Z619,Z3721,Z619,Z619⟩,⟨Z1380,Z4119,Z1380,Z1380⟩,(R u71 Z1999 71),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z824 65),Z3910,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2230,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3305,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1635,Z2371⟩,⟨⟨Z473,Z3515,Z473,Z473⟩,⟨(R u121 Z1252 121),Z4066,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1846 u116 116),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1402,Z4137,Z1402,Z1402⟩,Z2042,Z2808⟩,⟨⟨Z863,Z3926,Z863,Z863⟩,Z1519,Z2262,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3251,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3951,Z925,Z925⟩,Z1543,Z2305⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4019,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2395⟩,⟨⟨Z538,Z3616,Z538,Z538⟩,⟨Z1306,Z4088,Z1306,Z1306⟩,(R Z1900 u69 69),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,(R Z2139 u41 41),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3271,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,Z3969,Z973,Z973⟩,Z1575,Z2331⟩,⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4036,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1741,Z2456⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,⟨Z1359,Z4105,Z1359,Z1359⟩,(R u70 Z1949 70),Z2739⟩,⟨⟨Z769,Z3897,Z769,Z769⟩,Z1478,(R Z2168 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z188,Z3293,Z188,Z188⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,Z1615,Z2357⟩,⟨⟨Z451,Z3479,Z451,Z451⟩,⟨Z1198,(R Z4053 u107 107),Z1198,Z1198⟩,Z1820,Z2479⟩,⟨⟨(R Z628 u69 69),Z3737,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,(R Z4123 u107 107),Z1384,Z1384⟩,(R u71 Z2004 71),(R u54 Z2761 54)⟩,⟨⟨(R u65 Z832 65),Z3914,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2234,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3309,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,Z2377⟩,⟨⟨Z480,Z3563,Z480,Z480⟩,⟨(R u121 Z1260 121),Z4070,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1850 u116 116),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3817,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1406,Z4142,Z1406,Z1406⟩,Z2051,(R u115 Z2833 115)⟩,⟨⟨Z876,Z3932,Z876,Z876⟩,Z1525,Z2266,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z931 115),Z3955,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1560,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3353,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2416⟩,⟨⟨Z552,Z3620,Z552,Z552⟩,⟨(R Z1317 u122 122),(R Z4092 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1909 6),Z2659⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u25 25) u61 61),Z2145,Z2884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3275,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3973,Z977,Z977⟩,Z1581,Z2335⟩,⟨⟨(R u65 Z412 65),Z3427,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1745,Z2460⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1372 u123 123),Z4110,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1965 7),(R Z2748 u118 118)⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,Z1482,(R Z2192 u41 41),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3297,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3989,Z1019,Z1019⟩,Z1621,Z2361⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨Z1207,Z4058,Z1207,Z1207⟩,Z1825,Z2483⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,(R Z4128 u107 107),Z1388,Z1388⟩,Z2017,(R u54 Z2766 54)⟩,⟨⟨Z845,Z3918,Z845,Z845⟩,Z1510,Z2238,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3316,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,(R u65 Z1673 65),Z2381⟩,⟨⟨Z500,Z3569,Z500,Z500⟩,⟨Z1283,Z4075,Z1283,Z1283⟩,Z1866,Z2577⟩,⟨⟨Z682,Z3828,Z682,Z682⟩,⟨Z1410,Z4146,Z1410,Z1410⟩,Z2061,(R u115 Z2837 115)⟩,⟨⟨Z884,Z3936,Z884,Z884⟩,Z1530,(R Z2271 u107 107),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3263 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u115 Z939 115),(R Z3959 u107 107),(R u115 Z939 115),(R u115 Z939 115)⟩,Z1565,Z2323⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,(R Z2429 u107 107)⟩,⟨⟨Z562,Z3644,Z562,Z562⟩,⟨(R Z1321 u122 122),Z4097,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2663⟩,⟨⟨Z745,Z3878,Z745,Z745⟩,Z1459,Z2154,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3279,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z3977,Z983,Z983⟩,Z1587,Z2341⟩,⟨⟨Z425,Z3436,Z425,Z425⟩,⟨Z1174,Z4045,Z1174,Z1174⟩,Z1773,Z2466⟩,⟨⟨Z612,Z3715,Z612,Z612⟩,⟨Z1376,Z4114,Z1376,Z1376⟩,(R u71 Z1991 71),Z2752⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2226,Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3301,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,Z1625,Z2366⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨Z1214,Z4062,Z1214,Z1214⟩,Z1830,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,Z4132,Z1392,Z1392⟩,Z2025,(R u54 Z2771 54)⟩,⟨⟨Z854,Z3922,Z854,Z854⟩,Z1514,Z2242,(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4011,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1681 65),Z2385⟩,⟨⟨(R Z522 u107 107),Z3591,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4079,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1881,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3832,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z4151,Z1417,Z1417⟩,(R u121 Z2098 121),Z2841⟩,⟨⟨Z894,Z3943,Z894,Z894⟩,Z1534,Z2280,(R u59 Z3217 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3245,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z3948,Z899,Z899⟩,Z1539,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2390⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨Z1297,Z4085,Z1297,Z1297⟩,Z1890,(R u115 Z2639 115)⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1422,Z4161,Z1422,Z1422⟩,Z2117,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3268,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z964,Z3964,Z964,Z964⟩,Z1571,Z2328⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4033,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2435⟩,⟨⟨Z577,Z3658,Z577,Z577⟩,⟨Z1353,Z4102,Z1353,Z1353⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨Z758,Z3883,Z758,Z758⟩,Z1475,Z2165,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z163,Z3284,Z163,Z163⟩,⟨(R Z1001 u116 116),Z3982,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1612,Z2348⟩,⟨⟨Z440,Z3462,Z440,Z440⟩,⟨Z1193,Z4050,Z1193,Z1193⟩,Z1799,Z2473⟩,⟨⟨Z622,Z3724,Z622,Z622⟩,⟨Z1381,Z4120,Z1381,Z1381⟩,(R u71 Z2000 71),(R u54 Z2758 54)⟩,⟨⟨(R u65 Z826 65),Z3911,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,Z2231,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,Z1636,Z2372⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨(R u121 Z1255 121),(R Z4067 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1847,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1403,Z4138,Z1403,Z1403⟩,Z2043,Z2809⟩,⟨⟨Z868,Z3929,Z868,Z868⟩,Z1520,Z2263,(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3952,Z926,Z926⟩,Z1544,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4020,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,Z2410⟩,⟨⟨Z540,Z3617,Z540,Z540⟩,⟨Z1307,Z4089,Z1307,Z1307⟩,(R Z1901 u69 69),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1431,Z4165,Z1431,Z1431⟩,(R (R Z2140 u41 41) u58 58),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3272,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z3970,Z974,Z974⟩,Z1576,Z2332⟩,⟨⟨(R u65 Z408 65),Z3417,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,Z2457⟩,⟨⟨Z596,Z3691,Z596,Z596⟩,⟨Z1365,Z4106,Z1365,Z1365⟩,(R Z1952 u118 118),Z2742⟩,⟨⟨Z771,Z3898,Z771,Z771⟩,Z1479,(R Z2169 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3294,Z189,Z189⟩,⟨Z1009,Z3986,Z1009,Z1009⟩,Z1617,Z2358⟩,⟨⟨Z453,Z3481,Z453,Z453⟩,⟨Z1200,Z4054,Z1200,Z1200⟩,Z1821,Z2480⟩,⟨⟨(R Z630 u69 69),Z3739,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1385,(R Z4124 u107 107),Z1385,Z1385⟩,Z2005,(R u54 Z2762 54)⟩,⟨⟨(R u65 Z835 65),Z3915,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1506,Z2235,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3310,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2378⟩,⟨⟨Z481,Z3564,Z481,Z481⟩,⟨(R u121 Z1261 121),Z4072,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1407,Z4143,Z1407,Z1407⟩,Z2054,Z2834⟩,⟨⟨Z878,Z3933,Z878,Z878⟩,Z1526,Z2268,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3259 u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z933 115),Z3956,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1561,Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2418⟩,⟨⟨Z553,Z3632,Z553,Z553⟩,⟨(R Z1318 u122 122),Z4093,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2148,(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3276,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3974,Z978,Z978⟩,Z1584,Z2336⟩,⟨⟨Z417,Z3432,Z417,Z417⟩,⟨Z1168,Z4041,Z1168,Z1168⟩,Z1746,Z2461⟩,⟨⟨Z607,Z3710,Z607,Z607⟩,⟨(R Z1373 u123 123),Z4111,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),(R Z2749 u118 118)⟩,⟨⟨Z789,Z3903,Z789,Z789⟩,Z1485,Z2223,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3298,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3990,Z1022,Z1022⟩,Z1622,Z2362⟩,⟨⟨Z460,Z3495,Z460,Z460⟩,⟨Z1210,Z4059,Z1210,Z1210⟩,Z1826,Z2485⟩,⟨⟨(R u6 Z642 6),Z3759,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,(R Z4129 u107 107),Z1389,Z1389⟩,Z2019,(R u54 Z2767 54)⟩,⟨⟨Z847,(R Z3919 u107 107),Z847,Z847⟩,Z1511,Z2239,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),Z2382⟩,⟨⟨Z503,Z3570,Z503,Z503⟩,⟨Z1286,Z4076,Z1286,Z1286⟩,Z1869,(R (R (R Z2588 u116 116) u118 118) u122 122)⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,⟨Z1411,Z4148,Z1411,Z1411⟩,Z2062,(R u115 Z2838 115)⟩,⟨⟨Z886,Z3937,Z886,Z886⟩,Z1531,(R Z2272 u107 107),(R (R Z3209 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3264,Z35,Z35⟩,⟨(R u115 Z942 115),(R Z3960 u107 107),(R u115 Z942 115),(R u115 Z942 115)⟩,Z1566,Z2324⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R Z2430 u107 107)⟩,⟨⟨Z566,Z3652,Z566,Z566⟩,⟨Z1322,Z4098,Z1322,Z1322⟩,(R u54 (R u6 Z1924 6) 54),Z2664⟩,⟨⟨Z746,Z3879,Z746,Z746⟩,Z1460,Z2156,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3280,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,Z3978,Z985,Z985⟩,Z1596,Z2342⟩,⟨⟨Z431,Z3437,Z431,Z431⟩,⟨Z1176,Z4046,Z1176,Z1176⟩,(R u115 Z1775 115),Z2467⟩,⟨⟨Z613,Z3716,Z613,Z613⟩,⟨Z1377,Z4115,Z1377,Z1377⟩,(R u71 Z1993 71),(R u54 Z2754 54)⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2227,(R u59 Z3060 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3302,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1626,Z2367⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨(R u121 Z1246 121),Z4063,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1832,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,Z4133,Z1393,Z1393⟩,Z2028,(R u54 Z2776 54)⟩,⟨⟨Z856,Z3923,Z856,Z856⟩,Z1516,Z2243,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨(R Z524 u107 107),Z3593,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4080 u107 107),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1883,(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z4152,Z1418,Z1418⟩,(R u121 Z2100 121),(R u115 Z2843 115)⟩,⟨⟨Z895,Z3944,Z895,Z895⟩,Z1535,Z2285,(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3246,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3949,Z900,Z900⟩,Z1540,Z2303⟩,⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,Z2392⟩,⟨⟨Z533,Z3614,Z533,Z533⟩,⟨Z1301,Z4086,Z1301,Z1301⟩,Z1892,(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1423,Z4162,Z1423,Z1423⟩,Z2128,(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3269,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z970,Z3965,Z970,Z970⟩,Z1572,Z2329⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2438⟩,⟨⟨Z579,Z3660,Z579,Z579⟩,⟨Z1354,(R Z4103 u107 107),Z1354,Z1354⟩,(R u70 Z1944 70),(R u54 Z2703 54)⟩,⟨⟨Z760,Z3885,Z760,Z760⟩,Z1476,(R Z2166 u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z164,Z3291,Z164,Z164⟩,⟨(R Z1002 u116 116),Z3983,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1613,Z2351⟩,⟨⟨Z443,Z3470,Z443,Z443⟩,⟨Z1194,Z4051,Z1194,Z1194⟩,Z1800,Z2475⟩,⟨⟨Z625,Z3733,Z625,Z625⟩,⟨Z1382,Z4121,Z1382,Z1382⟩,(R u71 Z2002 71),(R u54 Z2759 54)⟩,⟨⟨(R u65 Z828 65),Z3912,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1496,Z2232,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3307,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3999,Z1045,Z1045⟩,Z1637,Z2374⟩,⟨⟨Z477,Z3524,Z477,Z477⟩,⟨(R u121 Z1257 121),Z4068,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1848 u116 116),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u70 Z670 70),Z3782,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1404,Z4139,Z1404,Z1404⟩,Z2045,Z2810⟩,⟨⟨Z873,Z3930,Z873,Z873⟩,Z1522,Z2264,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3253,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z928 115),Z3953,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1547,Z2307⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3351,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),Z4021,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1704,Z2411⟩,⟨⟨Z550,Z3618,Z550,Z550⟩,⟨Z1309,Z4090,Z1309,Z1309⟩,(R Z1903 u69 69),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4166,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R Z2141 u41 41) u58 58),(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3273,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z3971,Z975,Z975⟩,Z1578,Z2333⟩,⟨⟨(R u65 Z409 65),Z3424,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1156 71),(R Z4038 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1743,Z2458⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,⟨(R Z1370 u123 123),Z4108,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1958,Z2745⟩,⟨⟨Z772,Z3900,Z772,Z772⟩,Z1480,(R u59 Z2180 59),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨Z190,Z3295,Z190,Z190⟩,⟨Z1013,Z3987,Z1013,Z1013⟩,Z1618,Z2359⟩,⟨⟨Z454,Z3483,Z454,Z454⟩,⟨Z1202,Z4055,Z1202,Z1202⟩,Z1823,Z2481⟩,⟨⟨(R Z631 u69 69),Z3746,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1386,(R Z4125 u107 107),Z1386,Z1386⟩,Z2011,(R u54 Z2764 54)⟩,⟨⟨(R u65 Z837 65),Z3916,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1508,Z2236,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3314,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4005,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,⟨Z1263,Z4073,Z1263,Z1263⟩,Z1852,(R u54 Z2560 54)⟩,⟨⟨(R u70 Z677 70),Z3826,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,Z2059,Z2835⟩,⟨⟨Z880,Z3934,Z880,Z880⟩,Z1528,Z2269,(R (R Z3205 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3260 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3957,Z935,Z935⟩,Z1563,Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4025,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1716,Z2422⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,⟨(R Z1319 u122 122),Z4094,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2661⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,Z1456,Z2150,(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3277,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3975,Z979,Z979⟩,Z1585,Z2339⟩,⟨⟨Z421,Z3433,Z421,Z421⟩,⟨Z1170,Z4043,Z1170,Z1170⟩,Z1751,Z2462⟩,⟨⟨Z609,Z3712,Z609,Z609⟩,⟨(R Z1374 u123 123),Z4112,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1973 7),(R Z2750 u118 118)⟩,⟨⟨Z790,Z3904,Z790,Z790⟩,Z1486,Z2224,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3299,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1623,Z2363⟩,⟨⟨Z463,Z3498,Z463,Z463⟩,⟨Z1212,Z4060,Z1212,Z1212⟩,Z1827,Z2486⟩,⟨⟨(R u6 Z644 6),Z3760,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,(R Z4130 u107 107),Z1390,Z1390⟩,Z2022,(R u54 Z2768 54)⟩,⟨⟨Z849,(R Z3920 u107 107),Z849,Z849⟩,Z1512,Z2240,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4009,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1676 65),Z2383⟩,⟨⟨Z506,Z3575,Z506,Z506⟩,⟨(R Z1290 u25 25),Z4077,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z1875 u5 5),(R (R (R Z2589 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1414,Z4149,Z1414,Z1414⟩,Z2063,(R u115 Z2839 115)⟩,⟨⟨Z889,Z3938,Z889,Z889⟩,Z1532,(R Z2274 u107 107),(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3265,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3961,Z945,Z945⟩,Z1567,Z2325⟩,⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,(R Z2431 u107 107)⟩,⟨⟨Z574,Z3653,Z574,Z574⟩,⟨(R Z1343 u25 25),Z4099,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u54 (R u6 Z1925 6) 54),Z2665⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,Z1462,Z2158,(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨⟨Z141,Z3281,Z141,Z141⟩,⟨Z988,Z3979,Z988,Z988⟩,Z1608,Z2343⟩,⟨⟨Z433,Z3439,Z433,Z433⟩,⟨Z1178,Z4047,Z1178,Z1178⟩,(R u115 Z1778 115),Z2468⟩,⟨⟨Z616,Z3718,Z616,Z616⟩,⟨Z1378,Z4116,Z1378,Z1378⟩,(R u71 Z1994 71),(R u54 Z2755 54)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3908,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1491,Z2228,(R Z3078 u58 58)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3303,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,(R Z3995 u107 107),Z1037,Z1037⟩,Z1629,Z2368⟩,⟨⟨Z471,Z3512,Z471,Z471⟩,⟨(R u121 Z1249 121),Z4064,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1834,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1394,Z4135,Z1394,Z1394⟩,Z2034,(R u54 Z2778 54)⟩,⟨⟨Z858,Z3924,Z858,Z858⟩,Z1517,Z2260,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4013,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1684 65),Z2387⟩,⟨⟨(R Z525 u107 107),Z3596,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4081,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1884,(R u115 Z2632 115)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,Z4158,Z1419,Z1419⟩,(R u121 Z2107 121),(R u115 Z2844 115)⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1536,(R (R Z2297 u41 41) u61 61),Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z921 u51 51),Z3950,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1541,Z2304⟩,⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2394⟩,⟨⟨Z534,Z3615,Z534,Z534⟩,⟨Z1303,Z4087,Z1303,Z1303⟩,Z1895,(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1427,Z4163,Z1427,Z1427⟩,(R (R Z2138 u41 41) u58 58),(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3270,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3966,Z972,Z972⟩,Z1573,Z2330⟩,⟨⟨(R u65 Z403 65),Z3408,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),Z4035,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2442⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,⟨Z1356,Z4104,Z1356,Z1356⟩,(R u70 Z1946 70),(R u54 Z2704 54)⟩,⟨⟨Z761,Z3896,Z761,Z761⟩,Z1477,(R Z2167 u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z187,Z3292,Z187,Z187⟩,⟨(R Z1003 u116 116),Z3984,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1614,Z2356⟩,⟨⟨Z450,Z3472,Z450,Z450⟩,⟨Z1196,Z4052,Z1196,Z1196⟩,Z1801,Z2477⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R u71 Z2003 71),(R u54 Z2760 54)⟩,⟨⟨(R u65 Z830 65),Z3913,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,Z2233,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3308,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4000,Z1048,Z1048⟩,Z1638,Z2376⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R u121 Z1258 121),Z4069,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1849 u116 116),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1405,Z4140,Z1405,Z1405⟩,Z2049,Z2815⟩,⟨⟨Z875,Z3931,Z875,Z875⟩,Z1523,Z2265,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3954,Z929,Z929⟩,Z1550,Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4022 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,Z2412⟩,⟨⟨Z551,Z3619,Z551,Z551⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,(R Z1904 u69 69),Z2658⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4167,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2144,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3972,Z976,Z976⟩,Z1579,Z2334⟩,⟨⟨(R u65 Z411 65),Z3425,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,Z1744,Z2459⟩,⟨⟨(R Z601 u5 5),Z3707,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1371 u123 123),Z4109,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1962 7),(R Z2747 u118 118)⟩,⟨⟨Z784,Z3901,Z784,Z784⟩,Z1481,Z2188,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3296,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,Z3988,Z1017,Z1017⟩,Z1619,Z2360⟩,⟨⟨Z457,Z3488,Z457,Z457⟩,⟨Z1204,Z4056,Z1204,Z1204⟩,Z1824,Z2482⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,⟨Z1387,(R Z4127 u107 107),Z1387,Z1387⟩,Z2016,(R u54 Z2765 54)⟩,⟨⟨Z840,Z3917,Z840,Z840⟩,Z1509,Z2237,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3315,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z495,Z3568,Z495,Z495⟩,⟨Z1269,Z4074,Z1269,Z1269⟩,Z1860,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3827,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1409,Z4145,Z1409,Z1409⟩,Z2060,Z2836⟩,⟨⟨Z882,Z3935,Z882,Z882⟩,Z1529,(R Z2270 u107 107),(R (R Z3206 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3262 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z937 115),Z3958,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1564,Z2320⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4027,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1721,Z2424⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R Z1320 u122 122),Z4095,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u54 (R u6 Z1921 6) 54),Z2662⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,Z1457,Z2152,(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3278,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z3976,Z982,Z982⟩,Z1586,Z2340⟩,⟨⟨Z424,Z3434,Z424,Z424⟩,⟨Z1172,Z4044,Z1172,Z1172⟩,(R Z1769 u51 51),Z2464⟩,⟨⟨Z610,Z3713,Z610,Z610⟩,⟨Z1375,(R Z4113 u107 107),Z1375,Z1375⟩,(R u71 Z1988 71),(R Z2751 u118 118)⟩,⟨⟨Z791,Z3905,Z791,Z791⟩,Z1487,Z2225,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3300,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1624,Z2365⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨Z1213,Z4061,Z1213,Z1213⟩,Z1829,Z2487⟩,⟨⟨(R u6 Z648 6),Z3761,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,(R Z4131 u107 107),Z1391,Z1391⟩,Z2023,(R u54 Z2770 54)⟩,⟨⟨Z850,Z3921,Z850,Z850⟩,Z1513,Z2241,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,⟨(R (R Z1291 u25 25) u58 58),Z4078,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1880,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3831,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,Z4150,Z1416,Z1416⟩,(R u121 Z2096 121),Z2840⟩,⟨⟨Z892,Z3942,Z892,Z892⟩,Z1533,Z2276,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3266,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3962,Z951,Z951⟩,Z1569,Z2326⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3382,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,(R Z2433 u107 107)⟩,⟨⟨Z575,Z3654,Z575,Z575⟩,⟨Z1349,Z4100,Z1349,Z1349⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,Z1466,Z2161,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z161,Z3282,Z161,Z161⟩,⟨(R Z999 u116 116),Z3980,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1609,Z2345⟩,⟨⟨Z434,Z3441,Z434,Z434⟩,⟨Z1181,Z4048,Z1181,Z1181⟩,(R u115 Z1784 115),Z2469⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,(R u71 Z1997 71),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z821 65),Z3909,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2229,Z3097⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3304,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,(R Z3996 u107 107),Z1039,Z1039⟩,Z1634,Z2369⟩,⟨⟨Z472,Z3514,Z472,Z472⟩,⟨(R u121 Z1251 121),Z4065,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1836,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1395,Z4136,Z1395,Z1395⟩,Z2035,Z2806⟩,⟨⟨Z860,Z3925,Z860,Z860⟩,Z1518,Z2261,Z3155⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4014,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u65 Z1685 65),Z2388⟩,⟨⟨(R Z526 u107 107),Z3602,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1295 u58 58),Z4082,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,(R u115 Z2633 115)⟩,⟨⟨Z709,Z3859,Z709,Z709⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,(R u121 Z2109 121),(R u115 Z2845 115)⟩,⟨⟨Z897,Z3946,Z897,Z897⟩,Z1537,(R (R Z2299 u41 41) u61 61),Z3240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
