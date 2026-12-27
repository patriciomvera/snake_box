import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2172506 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11275378728) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 127007486189767) (lf 1941709)) (node (node (lf 1433735) (lf 10200743953) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 5302214727) (lf 17248788669)) (node (node (lf 119307817394327) (lf 819252) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 1810525) (lf 3244303)) (node (node (lf 106113677910169) (lf 128657491050586) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268288241712) (lf 141302345474265) (lf 3457353))) (node (node (node (lf 303109) (lf 14630821978) (lf 303109) (lf 303109)) (lf 25841543503907) (lf 12101532530700077006856) (lf 17114718415)) (node (node (lf 1543675923) (lf 14362001425) (lf 1543675923) (lf 1543675923)) (lf 1387139475112755220) (lf 53331750395977) (lf 141304358756543)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 1826911) (lf 3162395)) (node (node (lf 11476967587) (lf 139653681234026) (lf 11476967587) (lf 11476967587)) (lf 141300197695665) (lf 1612349146718330918) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 10200743943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 120410416455883) (lf 16040927409)) (node (node (lf 85772108734596) (lf 92369177608216) (lf 85772108734596) (lf 85772108734596)) (lf 855785096552431766) (lf 52232641372183) (lf 17249067233)) (node (node (lf 14832345243) (lf 123158187999296) (lf 14832345243) (lf 14832345243)) (lf 69823350956079) (lf 123710025162959) (lf 3162411)) (node (lf 94569074278532) (lf 1613893) (lf 57731273498665) (lf 3195245))) (node (node (node (lf 1679493) (lf 14362001415) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 7315497029) (lf 206716776947816)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119913) (lf 123159866687640) (lf 3482023)) (node (node (lf 10671579287) (lf 15033172052) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 9371954918370892693662) (lf 3277117)) (node (lf 127004935774371) (lf 1630279) (lf 130307900137643) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (lf 89464347826477860678565896) (lf 127008023044291) (lf 61030076833871)) (node (node (lf 1695919) (lf 426001) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 14027448523) (lf 15906611389)) (node (node (lf 6789122479188201341064) (lf 17046683700) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844155546) (lf 53332555767885) (lf 3391763)) (node (node (lf 123705863938201) (lf 126458870415456) (lf 123705863938201) (lf 123705863938201)) (lf 96718788228420168508112928) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 1351813) (lf 1089636) (lf 1351813) (lf 1351813)) (lf 129204361732267) (lf 128107668906183) (lf 131407411994799)) (node (node (lf 10403111059) (lf 15033171985) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 14027448521) (lf 140754602934462)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 12685107357) (lf 69825498701911) (lf 3244321)) (node (lf 29139809902627) (lf 9445602264933595545760) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 425991) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365933) (lf 129207314784459) (lf 15906709713)) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 1540282755446259734) (lf 2105537)) (node (node (lf 14832607389) (lf 12885884992) (lf 14832607389) (lf 14832607389)) (lf 69823216672815) (lf 140202833862815) (lf 3375413)) (node (lf 56627600613411) (lf 55530505150531) (lf 66527500738601) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 15033171975) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 14832738507) (lf 1693423836756508728)) (node (node (lf 6715326495144419672198) (lf 126455112319016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 6376104027) (lf 3178761)) (node (node (lf 14966579351) (lf 983124) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 70925010329693) (lf 3440961)) (node (lf 100617059360931) (lf 56630151028807) (lf 1071986469458493610) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 12885991488) (lf 1597575) (lf 1597575)) (lf 128105521160357) (lf 8486466157489772093574) (lf 13503516619794991923246)) (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 11879686313) (lf 13893198023) (lf 70927023726687)) (node (node (lf 7969822190145161560200) (lf 12214501430) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026805) (lf 123709890977997) (lf 3162391)) (node (node (lf 8264866511433774596240) (lf 15435874404) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691389105) (lf 9445746396616225063072) (lf 3539285))) (node (node (node (lf 188423) (lf 15704563818) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 128107668971721) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 15435874321) (lf 46731190509587) (lf 46731190509587)) (lf 11437260579666835849238) (lf 15101206729) (lf 2105473)) (node (node (lf 2214830101) (lf 126456320278586) (lf 2214830101) (lf 2214830101)) (lf 1564735) (lf 69825364451415) (lf 3195173)) (node (lf 29140078370853) (lf 1597507) (lf 130857454854310) (lf 3506533))) (node (node (node (lf 630801) (lf 12482723847) (lf 630801) (lf 630801)) (lf 15906218155) (lf 129207314768067) (lf 17248886961)) (node (node (lf 47832446984211) (lf 128653061865496) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 118761685827734) (lf 3187075)) (node (node (lf 4228128799) (lf 123158724870216) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 140202699612367) (lf 3522869)) (node (lf 30239724199971) (lf 55531042054213) (lf 15638257833) (lf 3375481))) (node (node (node (lf 385055) (lf 15435874311) (lf 385055) (lf 385055)) (lf 12819243183) (lf 15906513101) (lf 876635)) (node (node (lf 18143619768341) (lf 12214255668) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 121510733373595) (lf 3178765)) (node (node (lf 53330676293663) (lf 14362116182) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588483047582) (lf 12987084341976450695200) (lf 3342661)) (node (lf 6715398561535624495238) (lf 56630687883331) (lf 59930565189709) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 1089620) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 12101532530700077023300) (lf 16040943791)) (node (node (lf 1319057) (lf 13422362641) (lf 1319057) (lf 1319057)) (lf 31339638464533) (lf 16040714439) (lf 69826438225983)) (node (node (lf 102815008792731) (lf 12214632502) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977645) (lf 14832853149) (lf 3375385)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (lf 106115557171377) (lf 13134568226422339960868) (lf 3490135))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 16040960209)) (node (node (lf 46732801155093) (lf 983057) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 186923151433748) (lf 70926620958785)) (node (node (lf 6241624093) (lf 109964048269376) (lf 6241624093) (lf 6241624093)) (lf 69823350956091) (lf 123710025195735) (lf 3227943)) (node (lf 88253503491431971867082756) (lf 13356277955) (lf 130857387475110) (lf 3457383))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 5436448837) (lf 1071986469257216176)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542185) (lf 123709622509721) (lf 3326211)) (node (node (lf 10805829787) (lf 13422755912) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 9371954918371161194702) (lf 3473719)) (node (lf 88858040197222780681601030) (lf 918844288368394372) (lf 1925227) (lf 3473785))) (node (node (node (lf 1302673) (lf 983047) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 8707854109071898132676) (lf 2105581)) (node (node (lf 10330428896601853558792) (lf 688180) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105565532782744) (lf 122060556427418) (lf 3293453)) (node (node (lf 87045020344130017658339344) (lf 139652339056726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356260897) (lf 123710025212121) (lf 3260743)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 15906726093) (lf 1187973))))) (node (node (node (node (node (lf 548899) (lf 425989) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 127008023060679) (lf 1941677)) (node (node (lf 1695879) (lf 10201735192) (lf 1695879) (lf 1695879)) (lf 35737416605737) (lf 6375989319) (lf 1941725)) (node (node (lf 119309428007063) (lf 15435874356) (lf 119309428007063) (lf 119309428007063)) (lf 105015911211163) (lf 53332555817045) (lf 3260687)) (node (node (lf 123705863954585) (lf 14630715482) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228421268288241696) (lf 123709890961569) (lf 3178833))) (node (node (node (lf 565253) (lf 15033171973) (lf 565253) (lf 565253)) (lf 58827831861283) (lf 128106595147973) (lf 17114718383)) (node (node (lf 1234000593027235859) (lf 14362484822) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674136010772) (lf 12396576851988690042896) (lf 140203773386943)) (node (node (lf 102815008776339) (lf 105565599039546) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 53332690034775) (lf 3195163)) (node (node (lf 11476983971) (lf 17046683768) (lf 11476983971) (lf 11476983971)) (lf 141300197630113) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 10201653272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 129206509478091) (lf 17248936145)) (node (node (lf 1237015) (lf 10200973336) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 188022797295686) (lf 17249067201)) (node (node (lf 10805813397) (lf 12885721152) (lf 10805813397) (lf 10805813397)) (lf 69823350956063) (lf 140202833862871) (lf 3211569)) (node (lf 94569275629700) (lf 46734143692867) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 1417373) (lf 14362402902) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 7315628109) (lf 1693423836756508728)) (node (node (lf 118208171532435) (lf 119858042454056) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 119311374549144) (lf 3514795)) (node (node (lf 12819095707) (lf 819284) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 9371950412022486253726) (lf 3309885)) (node (lf 100617059377319) (lf 47833655337027) (lf 131407411765419) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 12482723845) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 127008023109831) (lf 61030076833839)) (node (node (lf 927837191354318982) (lf 1187892) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 14027448519) (lf 140753327849660)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 53332555767837) (lf 3522835)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421881) (lf 9445746397716005191840) (lf 3391829))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 128107132035269) (lf 140203773485263)) (node (node (lf 84672462880915) (lf 15033573472) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973103861798) (lf 15101206735) (lf 1153061708313116862)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953559213) (lf 53332690001951) (lf 3277089)) (node (lf 55528088969251) (lf 9445602264933595480224) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 7379454313395251101828) (lf 1105972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 120410416439491) (lf 15906709681)) (node (node (lf 47832447000599) (lf 10201235480) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 122609976533143) (lf 17248821441)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 122610245099727) (lf 3391797)) (node (lf 30239724216359) (lf 55531042021443) (lf 57731139051561) (lf 3309935))) (node (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (lf 7449600047) (lf 15906480331) (lf 1040491)) (node (node (lf 7895918115861830975622) (lf 128654135607336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 6241869851) (lf 3211529)) (node (node (lf 14966841503) (lf 17046683732) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 53332690051105) (lf 3522881)) (node (lf 127005338427555) (lf 56630687899719) (lf 129758144315562) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 13422362629) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 8486466157489704943750) (lf 16040943847)) (node (node (lf 401425) (lf 12483436602) (lf 401425) (lf 401425)) (lf 12953460909) (lf 14966972619) (lf 8523735135)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 15101305051) (lf 3211543)) (node (node (lf 8265006124671624773776) (lf 15704342628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744825) (lf 1603340847951945796) (lf 3359063))) (node (node (node (lf 319495) (lf 983045) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 8560262142083443769540) (lf 9372022478413690945710)) (node (node (lf 46732801122323) (lf 15436226662) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091751) (lf 8265082710607389065360) (lf 70927023808609)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 35738356244535) (lf 52232909938719) (lf 3227941)) (node (lf 55528357437477) (lf 4765294659) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 630829) (lf 12483354682) (lf 630829) (lf 630829)) (lf 12685025453) (lf 981897982156300482) (lf 15638077617)) (node (node (lf 47832447049751) (lf 10201530392) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 999917878962077846) (lf 3195139)) (node (node (lf 4228112407) (lf 13422592072) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 140202699612319) (lf 3359031)) (node (lf 56628003266595) (lf 55531042086981) (lf 128108608430249) (lf 3408249))) (node (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (lf 16040468655) (lf 14832738501) (lf 876603)) (node (node (lf 13745439023113) (lf 12482723892) (lf 13745439023113) (lf 13745439023113)) (lf 105565532897448) (lf 122610245001371) (lf 3195149)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 9371806279240076607646) (lf 106390194929471084095471648) (lf 3162439)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 59930565189677) (lf 1106053)))) (node (node (node (node (lf 1089541) (lf 14362001413) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 12101424440460528091144) (lf 17114718439)) (node (node (lf 1450129) (lf 13422960712) (lf 1450129) (lf 1450129)) (lf 33538661720085) (lf 16040845519) (lf 14093889002892771967038)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 15101305037) (lf 3408153)) (node (node (lf 2886000675) (lf 15436021862) (lf 2886000675) (lf 2886000675)) (lf 106115557171361) (lf 1892455) (lf 3539287))) (node (node (node (lf 1368199) (lf 1187847) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 16040960177)) (node (node (lf 46732801187861) (lf 1187960) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168998) (lf 186922681532436) (lf 2105599)) (node (node (lf 10805813403) (lf 12885590080) (lf 10805813403) (lf 10805813403)) (lf 35738356211759) (lf 123710025195727) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 13624713411) (lf 1908841) (lf 3539303))) (node (node (node (lf 1679505) (lf 13422878792) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 6241787981) (lf 1153052362329948336)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 119311441666201) (lf 3350935)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3506487)) (node (lf 88859811084653856798556166) (lf 109964384813188) (lf 7449976939) (lf 3506553))) (node (node (node (lf 1433745) (lf 1106040) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 1695823) (lf 2105565)) (node (node (lf 10330428900450345598984) (lf 14362001460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1531963) (lf 999920078253801626) (lf 3326221)) (node (node (lf 87046200935750735069642768) (lf 123159932829786) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 70922862583869) (lf 141302345490653) (lf 3342663)) (node (lf 26940786663461) (lf 118210990497987) (lf 15906726061) (lf 10200743941))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1089588) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582308) (lf 118211393151171) (lf 1957999)) (node (node (lf 1433759) (lf 11274616849) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 7449731143) (lf 1941693)) (node (node (lf 119309428007061) (lf 15704342580) (lf 119309428007061) (lf 119309428007061)) (lf 104466222637226) (lf 51133398294605) (lf 3293455)) (node (node (lf 123708011454623) (lf 139652607492186) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228421268288176160) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 1122437) (lf 15033475168) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 119311039013063) (lf 140203773485287)) (node (node (lf 10134659219) (lf 14630469649) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 12396644407632502292496) (lf 140754603065566)) (node (node (lf 120407194820755) (lf 109963645616186) (lf 120407194820755) (lf 120407194820755)) (lf 12953559227) (lf 69825498701915) (lf 3178785)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 11274616839) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 120410282221763) (lf 17248936113)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 188022797295638) (lf 141304358772929)) (node (node (lf 12684894365) (lf 126456722931776) (lf 12684894365) (lf 12684894365)) (lf 34638576148527) (lf 123710025162911) (lf 3260721)) (node (lf 1368103) (lf 55530236715075) (lf 66527500754985) (lf 3342701))) (node (node (node (lf 1679517) (lf 14630469639) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 14027432139) (lf 206716776947768)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 123159866572952) (lf 3547567)) (node (node (lf 14966579355) (lf 15435874388) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 1843297) (lf 3350935)) (node (lf 127005338443943) (lf 56629748359235) (lf 130857723322570) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 12483338298) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 7896134315035445444742) (lf 69826438291535)) (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 12953460911) (lf 14966989007) (lf 2089087)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466155389082) (lf 12839366271999406604316) (lf 3195157)) (node (node (lf 123708011454617) (lf 15033368672) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421873) (lf 9445746397716005126304) (lf 3473749))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 128107668906181) (lf 140203773485231)) (node (node (lf 1220629) (lf 819217) (lf 1220629) (lf 1220629)) (lf 1396149973103861782) (lf 14027432137) (lf 1153061708313116862)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953559197) (lf 69825498701903) (lf 3359011)) (node (lf 29140078338083) (lf 9445602264933327044768) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 237585) (lf 12214255623) (lf 237585) (lf 237585)) (lf 11611234469) (lf 129206509461699) (lf 15906513073)) (node (node (lf 30238650327059) (lf 117657945423896) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 122060287959238) (lf 17248821441)) (node (node (lf 1302559) (lf 13422461000) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 140202699612375) (lf 3473717)) (node (lf 56628003282983) (lf 46734412161093) (lf 66527500509225) (lf 3482023))) (node (node (node (lf 385041) (lf 819207) (lf 385041) (lf 385041)) (lf 11879702699) (lf 14027432133) (lf 1040475)) (node (node (lf 7896026205551422750854) (lf 11275272232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 122610379350219) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084410014100092207262) (lf 53332555735073) (lf 3547567)) (node (lf 127005875298467) (lf 47834057990211) (lf 130857655943338) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 13422862408) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 1646665) (lf 17114718443)) (node (node (lf 663569) (lf 12885426193) (lf 663569) (lf 663569)) (lf 12953460905) (lf 16040714443) (lf 8523735103)) (node (node (lf 10404369013426501156891) (lf 119858981978166) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504365) (lf 123709890977949) (lf 3227927)) (node (node (lf 8265006124671624741008) (lf 983140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691323553) (lf 1603340847951945764) (lf 3408215))) (node (node (node (lf 581639) (lf 1089656) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 7969930299079227113608) (lf 16040960233)) (node (node (lf 29139004497941) (lf 15704342545) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091735) (lf 51132995510293) (lf 70927023808577)) (node (node (lf 4093878293) (lf 12483231802) (lf 4093878293) (lf 4093878293)) (lf 35738356244527) (lf 69825364418639) (lf 3162407)) (node (lf 55528894308389) (lf 5033746499) (lf 127558852591782) (lf 3359079))) (node (node (node (lf 9887797121271134814212) (lf 12885426183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 1053955576194228418) (lf 1153052362330144976)) (node (node (lf 84022336846697872777953286) (lf 139648178307096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 122060220711062) (lf 3219847)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 140202699579599) (lf 3408183)) (node (lf 56628540137507) (lf 97926090784102505085681668) (lf 15638012073) (lf 3424633))) (node (node (node (lf 647215) (lf 15704342535) (lf 647215) (lf 647215)) (lf 11745452199) (lf 15906480325) (lf 745531)) (node (node (lf 18143619768329) (lf 12885426228) (lf 18143619768329) (lf 18143619768329)) (lf 105565532897432) (lf 122060556427466) (lf 3244301)) (node (node (lf 53330676293661) (lf 128657222615126) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 12987084341976450596896) (lf 3211591)) (node (lf 8486322024707362447494) (lf 98530627489893313900199942) (lf 1639370194860736556) (lf 1187845)))) (node (node (node (node (lf 73733) (lf 14362386518) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 12101532526851584983048) (lf 16040911055)) (node (node (lf 1712273) (lf 688145) (lf 1712273) (lf 1712273)) (lf 1387141674337476644) (lf 8781650092566125297862) (lf 141304358887647)) (node (node (lf 102814874558611) (lf 128655075131446) (lf 102814874558611) (lf 102814874558611)) (lf 11658630518499585654812) (lf 15101304989) (lf 3490073)) (node (node (lf 1306066984232058915) (lf 139653412798566) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557105825) (lf 61029808136231) (lf 3277149))) (node (node (node (lf 1630343) (lf 1105937) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 8560262142083443753096) (lf 17248936169)) (node (node (lf 83417800140907063963435012) (lf 17046683665) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465954168982) (lf 1531274456545656852) (lf 17249067233)) (node (node (lf 10537361557) (lf 117660629778496) (lf 10537361557) (lf 10537361557)) (lf 35738356211743) (lf 140202833862875) (lf 3457321)) (node (lf 95119098552483) (lf 13624729795) (lf 66527500755045) (lf 3391851))) (node (node (node (lf 1286277) (lf 688135) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 7315529805) (lf 1153052362061512880)) (node (node (lf 118208171548823) (lf 105564391079976) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023605) (lf 123709622395033) (lf 3416479)) (node (node (lf 12819112095) (lf 14362001492) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 9371954918371161194654) (lf 3522871)) (node (lf 96218610196643) (lf 112163408068740) (lf 13355938164705535279146) (lf 3539321))) (node (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 5436465223) (lf 2105533)) (node (node (lf 10330428900450345582600) (lf 14630469684) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105016045559979) (lf 120960977551514) (lf 3162383)) (node (node (lf 87046201075363972919820304) (lf 14630551642) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221944865) (lf 123710025179297) (lf 3375433)) (node (lf 57727112241189) (lf 127007083520195) (lf 15906726093) (lf 10201636888))))) (node (node (node (node (node (lf 1204357) (lf 12214255621) (lf 1204357) (lf 1204357)) (lf 89464347826474012186542088) (lf 127007486173379) (lf 69826438324327)) (node (node (lf 1695903) (lf 11275477032) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 7449862223) (lf 1810621)) (node (node (lf 119309428072601) (lf 983092) (lf 119309428072601) (lf 119309428072601)) (lf 104466222637210) (lf 51133398294557) (lf 3326223)) (node (node (lf 106113677893785) (lf 15033204832) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228421268019740704) (lf 9445746397716005191888) (lf 3342673))) (node (node (node (lf 1220741) (lf 819205) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 114912455614601) (lf 131407411994831)) (node (node (lf 10403094675) (lf 14630920282) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 123709085573321) (lf 140754603065534)) (node (node (lf 120409073901723) (lf 12482936890) (lf 120409073901723) (lf 120409073901723)) (lf 12685107373) (lf 53332690001999) (lf 3211553)) (node (lf 1351717) (lf 9445602264933595545776) (lf 1612349146650951718) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 129206375243971) (lf 17248919785)) (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558581) (lf 188022327394326) (lf 2105569)) (node (node (lf 14832378013) (lf 128655746220096) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 140202833862863) (lf 3309873)) (node (lf 30239321546787) (lf 46734412128323) (lf 66527500738633) (lf 3211631))) (node (node (node (lf 1679533) (lf 14630838362) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 13758980293) (lf 206716307046456)) (node (node (lf 118209782210711) (lf 11275108392) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 1794139) (lf 3383707)) (node (node (lf 12819095703) (lf 15704342612) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 53332690051153) (lf 3375425)) (node (lf 127005875314855) (lf 47834058006599) (lf 130857723322538) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 12885426181) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 8486430125394151096454) (lf 69826438291503)) (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 106114751766697) (lf 16040730831) (lf 8658083951)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 12839352759550854397980) (lf 3227925)) (node (node (lf 7084274890716363292816) (lf 139653010145376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421857) (lf 9445746397715736690848) (lf 3490133))) (node (node (node (lf 73735) (lf 15704342533) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 128106595131529) (lf 140203773452495)) (node (node (lf 29138736029715) (lf 1187940) (lf 29138736029715) (lf 29138736029715)) (lf 1396146674501730326) (lf 15101206733) (lf 140203706269886)) (node (node (lf 1286173) (lf 12483067962) (lf 1286173) (lf 1286173)) (lf 864795044787617948) (lf 69825498701855) (lf 3391779)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 130857454854342) (lf 3457381))) (node (node (node (lf 368657) (lf 12214919222) (lf 368657) (lf 368657)) (lf 12684992683) (lf 129207314800843) (lf 17248886993)) (node (node (lf 47830836371475) (lf 119856968712216) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 122060287959190) (lf 3162371)) (node (node (lf 2214846487) (lf 119860189937736) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 122610245099679) (lf 3506485)) (node (lf 56628540153895) (lf 55530505183301) (lf 15638257865) (lf 3252619))) (node (node (node (lf 647185) (lf 1106020) (lf 647185) (lf 647185)) (lf 11879702695) (lf 14832771277) (lf 1040443)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 122610379350171) (lf 3260681)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 12987084341976450695248) (lf 3391811)) (node (lf 127005875364007) (lf 56630151012419) (lf 1941613) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 688133) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 44535120437257) (lf 16040943823)) (node (node (lf 1187977) (lf 12886089792) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 14966972615) (lf 8523604031)) (node (node (lf 87421711769747) (lf 123157516910646) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 14832853197) (lf 3277079)) (node (node (lf 1335331) (lf 17046683748) (lf 1335331) (lf 1335331)) (lf 141300197744817) (lf 1603338648727093284) (lf 3473751))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 8560226109437932765320) (lf 17248936173)) (node (node (lf 46731190542357) (lf 15704662122) (lf 46731190542357) (lf 46731190542357)) (lf 101717107859607) (lf 186923151433796) (lf 70927023611969)) (node (node (lf 6241361941) (lf 139650460008506) (lf 6241361941) (lf 6241361941)) (lf 35738356244511) (lf 69825364418591) (lf 3211559)) (node (lf 55528894341157) (lf 1450199766641705027) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 1286289) (lf 12886007872) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 1679437) (lf 1153052362330144944)) (node (node (lf 84023517438318590189256710) (lf 11274715176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136281) (lf 123709622509769) (lf 3227907)) (node (node (lf 6375858207) (lf 128656283091016) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 140202699579551) (lf 3424567)) (node (lf 56628540203047) (lf 112713432342723) (lf 128108541313192) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 15704580202) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 15906611405) (lf 1702429935492874298)) (node (node (lf 10330428900450345598996) (lf 13422362676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717040758936) (lf 999920078253801626) (lf 3260685)) (node (node (lf 53330676293657) (lf 14362280022) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260913) (lf 12987084341976316379168) (lf 3227975)) (node (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 1941739) (lf 1089553)))) (node (node (node (node (lf 172037) (lf 14630469637) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 12101532530700077023240) (lf 16040911023)) (node (node (lf 1204243) (lf 1187924) (lf 1204243) (lf 1204243)) (lf 1387141674337476628) (lf 1712209) (lf 141304358887615)) (node (node (lf 120407060603027) (lf 12214796342) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 1008927827197264028) (lf 3522841)) (node (node (lf 11208532131) (lf 15704457322) (lf 11208532131) (lf 11208532131)) (lf 141300197728433) (lf 1612349146718330950) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 1187975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 1663051) (lf 16040927441)) (node (node (lf 85771907383428) (lf 17046839422) (lf 85771907383428) (lf 85771907383428)) (lf 101167352037526) (lf 1761367) (lf 17249067201)) (node (node (lf 12684861595) (lf 119859653066816) (lf 12684861595) (lf 12684861595)) (lf 69823350956087) (lf 123710025195679) (lf 3522857)) (node (lf 92370051022980) (lf 111063963566275) (lf 57731273498697) (lf 3178861))) (node (node (node (lf 1417349) (lf 1106004) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 6241755205) (lf 1153051262549885104)) (node (node (lf 118209782161559) (lf 11274977320) (lf 118209782161559) (lf 118209782161559)) (lf 31339638497305) (lf 123159866687688) (lf 3449251)) (node (node (lf 14966595743) (lf 14630469716) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 9371954918371161129118) (lf 3178813)) (node (lf 100616656707747) (lf 112163609419908) (lf 131407546245323) (lf 3162491))) (node (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 6376005711) (lf 17248919773)) (node (node (lf 101715631349911) (lf 15033172020) (lf 101715631349911) (lf 101715631349911)) (lf 105016045559963) (lf 122060489179290) (lf 3211535)) (node (node (lf 106113677910173) (lf 126458467762266) (lf 106113677910173) (lf 106113677910173)) (lf 96716463925156082222497824) (lf 123710025113761) (lf 3408201)) (node (lf 26940786663433) (lf 118211393167559) (lf 15906726061) (lf 11274616837))))))
set_option maxRecDepth 524288 in
private def p2172506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c00d810f021a050c40b80bf14da029c3c786e30e9e2b64407818d13d52b66010801f05ba0a824f5c83315b2203c51a82cd13d6201a56dca070cc12b6641188330d7220cc16e8ace9517008400f82c515152b5e35c8ace95ab1e2c5364ad385c2200a566c83310062b3416e86c9101d286641980c30fea1fbc2dd85c31056079c2d882c106ae2862370c5c30046007437047818f9a1e02370c41d0f021b843ec8660935f0d544d782c0959b1ac44198021003e2b344014ad18c3a16ba567c021003e2b3652d866495970f842dc4a2b804600742e18a2a959329b4563ca530fa52b1652984bc9587071415f4ac18dce2afe3c984c2957b1b9c3da85a2957712c4309865494b3008400f8a5895731fac3c94ab190662ac455a4ab7954a209a55ac021003e200c545c2a10e9e1b8c3c78a8a955f008400f880305421d2c36e87d30cca1ad4557880e95670fac2cf4ab185c6200a557c6b10cde19b433586b31016207c4178823064a2ab62fb85130d152aae37287dc8e0f1b743c58a8a8db701dc36d870695531ed43f5877c8f471e2c3f387a2954f0f8426a473f8dca1cfa552c0230042165a551c1c505852a86300865e937f18044df4a9f87d6168a54ec34d05792a6e0f385b0953318bc3524a97880616ba54ac27b01152a4e36f87a48ebf1d7c18e4a918fce1d2a547c4d7099d2a362e18666951729b440b4a898a72133a543c7e70f592a163ed8a838f521c723b3c7530fd61d9a540c6df0fa91c863f0872094ff1f543eb876894fb05ac1b84a7b8a861aa2391c7e30e45297e3fa87ef0d4e1aa42ab855514bd27ae4f58359069a20dc337880a93d71fd43f78a77101619bc3398675106e20bc40f86bf0d4e1aa431689ea94f3151c505473d8dc21cf253bc325060d29d630d86a694e70a541d64a71905629be0f382be94db008c00f84ba94d70d6415e4a6993821d22533c6b50cc9299630285b094c71b943a84a618c361a9252fc62301152976195806894b71f4c3f38a598e960a8252bc6e30f1d1ebe25d878d8f5e1f343c64a558f521d3a529c7e70f151d364f9874c94a319bc41b4a4f8fd61fa2526c59f149728743e84a49804600842cb8a47940e199a522c54d09a9290e1f4859e94831e043e687d8947f0cc41614a3d8fd21b9c3e886648e731f3c39c4a3b86b20b0a51cc5cf146f186c2db4a358042007c1504a3387e6130c243859e9463100c2da4a2f8e0228b63e7877694570fac20e4a298f021b843ec8666944f1b9c3e88666944b186c32e4a238cce2886502874a943f0b240e782a10b461d2450ec7eb0f69286e1e8859693a312644e84a1984fe285e30e808a9427184c2f649d184fe022a4dbc9d1131619ac4c789b7140227444c5867112f619ac4c7886b115627ac1b289fd136f27444c5866b131e26dc43588ab0ce225ec31189ea936f26dc4e8898b0cd6263c338897b115621ac5098a11142b125427a4a1393a2262c3358a0d131d28461b383650115283635d86a8936f27444c5867112f6145c45588250a3201a4193886b141a0c141838227024e26dc0454a0f87c20f041df4a0d93a2262c338897b115619ac4c7886b06ce0d9404589eb0cd6263c505c6bb141318843524a078f5a28163f387d29407034c06889d293ff1d644ebc7cd0f71274e0ea81d7136b26d400249d193a227fc4c749d193a2275c11a8237045e22ac43588250cda274c4bd8451089e112400c808b00d204a428c89fa93ff275c4e885e3046a22ac43589ff06ce022c2498a018d761a924ffc9d713a2178c4fec6bb0d4d27ee18389f982d613e24fbc12909f127d61a8830693e71b843d749f187a212da4f2c1cf0555278e26284b913c327943c949d193ae08d411788ab10d620944e889e1131e19b44bd81270242022c2fe80690bca145c24d84f493c327444eb830313cd27464f188ab10d6278427f897b0cda263c183836713a21a9433c85e493c3278c4eb822f13c225ec336898f13da27be2fb85e493db1a8c18349e19156209427e89e10a3201a24f5c5530aa2022a4f1c9e3131e275c17e89e693d31b743a5829e93cf1aec30a86a693cb1b9c3c449c7800a06dc4e349e393ae0c0411788ab104a19b44bd832900d2278628b84fc93b3145c03449d793ae0c2c43588ab13b2263c4f089d10bce20944ef49e193b2263c4eb83670619277e19485fc93b3275c455882513b20c2c4e9c32913a527662f585fd06520c2a4ebc8ab10d620944ec813f13ae049c23589d1131e274c2fe85ea88d7179c2f6825908d601a24ebc9d9027e22ac41285fd13ad276618289d913bb17dc2f349db84f606924ecc163115621ac412827f011618ac24a898f0bd619b44bd81210bf9275e4bd866d131e275630a85e693a722ac412866d12f60c9c224806893a318b4315808a8dff1bfc36ac0550daa1bca4e7c6d1016627363678004939711442f549c9800a271e02a86cf0fc21bc24e2c2ab13871f444e0c7eb0ea526f64de86fc937f180c03449bd8fc21e0a2fec5ff0bfa01a24ddc55109e926e620184cc936f19ac338898f12f615444db849509fe13d4181867b0d5126de35286af0cf60c0c27c49b580ee1b4c3f186fe93671bfc03b49b1877617924d7c1e30116025c04c888305de043a4d6c0df09a126ae20181e70b6926a616e890c934f269448682dd11e1269616682d311e9) (ReplayFast.packedGroup 6 0x25c2bd888b117613144f18793015a02e437388830f121f4408884b7058a0f0433386650b7610f444d85cd0b86221c45982f10cba225c30d86b5117d2d2633388870b76173421e889a968f199c5a2c4c516872ae43e84b418b9a199a59fc0cb09892cf621d889a8e931d2414f4b3b813a026c30a85f70cb52ce6187829c966f18142cf474995721d22573c09b012e0b1416b8ae6966b2b6c2ca4b33940e1652598c1ed0b712cbe0f685b4965b115427a476b8136025c2dd85c9043e221a372c6e50ed52cae303859e965316f43304b2786620d1c1d5832511252c9630385a096470b143324b2183da06921e2c3c507c6107258fc0cb163b0ccc1564b1b839e168a58cc9c3055917c62f883d30b25080e10180fc962f1d4c3f5871895af027404d8ad6962b0b141574b1382e602d407b4b11800a1cdc369c7e30da52c3e04e80970ba6100c21b4b0b82ea1bfe37f8076960f032c2634aff848a08fc1c44afb82e20cf41c34af58136026416e82cd15a6225a568c0b909751ed618883828f5b22ec44588af15a2225c16e8afb15fe22cc2de86670fa21f4c37386dd0f6a1d2c3d68b05117e2c1c57a8886961307142d04b078b7a027404d807900ae06d42ca85ef0d76196c34586050b4207140e7888f1602224c1b183070d520b0c05484ef02592c0616e831105392bd658288bf111622ec568889705ba22bc57d8aff116616f433387d30dba1eb444f809d01362c0430286bb0cb619742f785d515e92c065838b05117e222c45d8ad1112e0b744578afb15fe22cc2de86670fa61b743d6878b0fa21b9c3da889f0136025c2d0859f038a0f8458481a7043208545858b0f16022c32587c09b038a025c457889f15a2225c57d8aff116622ec2de888b05ba199c3e986dd0f5a0f8458481a70432135445183eb161b175444d4b0b82060ad417a4b09813a025c2cb8a1b0782226c2ea8436960f2c1445f888b11762b4444b82dd115e2bec57f88b30b7a199c3e986dd0f5a1e2c3e886e70f6a227c04e809b012e2c1c2d0859f038a1aec58482190cbe069c2f785949613175435d889b16021aa2583c60513f92c1633588b695ff22dc57f85bb144a2c0e33588be944b027404d86bb14492bfe457889f111622ec16e809b012e199c3e887d30dce1b743a987930f5a2bfc0d381b5110e2c0c2e88218960701ec02c81c503c2079c11d888f05560cc4199830511252bfe04e809b012e286c2ca8597113617bc1e08af90cbe10dc35d86c707c2100c45f88ab114614a42614afb911622ec5688897115e227c04e809b0cfa1a145788afb0fa61b743d68aff15f2197a57fc67d0d0a2bfc04e809b00fa01ec319865a95ff22ec4458ad1112e0b74187805900ae0cbc33e868515e22bec3e986dd0e961f4437387b50f261d4c34388b710761fd4046883f0ff22bfc4598b0306620bf417f8363111e0ab4155829f053a19c406181c5015a069c45380ab034a13e400c854d0762228c5198a0296072bfc45988bb111622bc44f8ad1112e0b74187867d0d0a2bc457d87d30dba1d2c3c587d10dce1ed404e809b0d521a9c30285a10b3e197c0e28b011136175444381b5039e0a9444780b905760b0c081888296030f441f588a30a9a150c45388ab0a0612da57fc8bb111622bc568889705ba0c3c02c8057065e19f43428af115f61f4c36e874b0d0e22dc03e805b053a19c40da88a7110e29d417f84f909fa1a8c29e854d08aa137c1de8afd8ba616ba57dc2dd0ccd2b4645b8ad1064a19cc44946f18de20152578c09d013616ec32f4ad1916e2b445784af98b76173c2e8889b110e2bde0da8a1a95a319ac3398ad1117d2bd6571889a95e7027404d85ef0cbe186c2dd859f11652bc604d809915df1b241d54aed8136026416282cd15d70e941a6888e95d30b8c3324ae7843a079c4474ae5817212e2571c5c707a2164a4e6c33106091b4636889cc95c30fac2614ad395a6223a56acad50fb52b5e2f7865e95ab295c25c46df8dbe1f543324ad386b20eb2568c35311252b3605c829e95930eec23383dc956b0bac558c1e7043929761968a5c95570bac15d4a8b88162b42538c47714bf14740344a5b88e60f7252cc61f0cb92946267842509a928d60ad81670755276628c89d894571254244865c8d5b0d6c31186ac94331884254865c940b0d6435442a390660a8c3ff8ad3156927ae20085ae935f28d440147fb8ff6205a411ca050ccd204e52d8668901f187c50b470788061342370c5cf0b610a8e41980c30546204c370881b135e0b1440182cd100e29c44198a2b0e0e1dfa3fdcac90ccd1b861518813159a20cc55887fb0dc2136440b882313d626bc40182dd059a203c4038a1915aa1b743e98a510cc126be41982a31026200c52c86dd0fa6199c2e388268dc320cc55880c30fea1fbc370880314be2ad416e82cd101e201c26884cf092e15144d7808a8ea31d44555866294bf2a2c40146e18546204c56688330186208c4f58803156a0b74166880f100e13441f08a6f10561b84528c6b3106e0d6452f49eb90662ac43fd82c505e2200c56b880e8547008400f880310662ac43fd89eb102e29b43c786e30e9e030c5668a8b09ba208c3c586dd0fa62b744078a35059a201c54e880b05460c3c5288adf852a0e9a528c35914a12b7616e8ad98d7219924f5c803151620cc55887fb008a)) (q (ReplayFast.packedGroup 6 0x22bc35c8b290faa1f5c3d287d30fce1cbc1f883f301de14a4262856f0ae202840b88175082a20ec04687f50baa128c44387830f0a1f843f186cf0dfa1bcc386800500ee015405e81c9035e08840ce45a98b02040c25f85130a0215e445d88ab143e1384457859b113e026404b8b75117e1acc2948b29098a1f4c06187e70f1612e4056810905da16a44474b758d7e2d9659d87ac957f1afc5bb4a1f915e16f444f809b0132025c03c80570ff2016c55f88bf16ca1ac435c889716ea220c5c08a1f16a60f74564801509fe04ac1a983250755287e50f80c3098d2e063ca87930fce1fac3c587d109722e043334a1f8132025c085810f015a0bb4178888f1116287c4434b658b7a166c25f883b013a025c046807900ae20fc3fa807d16522dfc3ec87d107820f441e587cd0fd62d4c44d87b90f2610d451985a3098e104c0e280c3140600541de888f09fe04ac5b1c36305852afe2de86b30a522ca45bf87d107821fac5a98abe93ff27fc1554b53813a025c1f083eb16c92d2630985ae964f18943524103820622ea50fc1b5143d2c662e086e694ab0cc45b14a4d8c0e2d522d4c8bf0b02144c45586b3113e2d4c33287d50fae1fb43ec87cd0f721f4c3f3878b116620ec04687f50a021b245938b49170a2e4c2dd869b0a5e14b42cf85a1097212dc1d980a113a5040e4518a4d14aa22fc2c0851311561acc44785790b52133426a80c302062c625c9c8bf0b02144c45586b3169216ec33087d10fd61d4c1568b53859a222a58cc67b172a22bc44588b316520b3458c475d8eda1d722d4c5810a2622ac52a88bf0d660f842d48b52949b228c2bc8a4d09aa133c5c9867b172b027404d86830f5a184c32d4b9387c2295445f85810a2622ac3598b53916619ec5c28b490b762dba526c8a314aa22fc06f888316a60f842d488b30cf61a0c5c28b6d15e2293433345a9813a026c33d86830cb616a432f4b539146037c2c085130af213342728b530b9e2dec33f4b53914629545a985bb0cf62d225a9c5010b02228c52a88bf113e144c45586b301be220c5a9866094ab16042bc85130d762cec3a78b8d11561a94459860514aa225c35c86610fb21f343dc859f07c21eb42664a558d4a18143548359111e2ddc33387d90fa21f343f587b90ea6167c52a83e1018613525c7c88301be223a081c331111e026c04c8347067e224c44b8325074a040c5c74b9185e20e925c7c079107e03a4054830694ab1afc3548b7706620ab22c0c579013a026402b805b0b02295428f4b8d8d7629825c5c3eb1713130c2cf8b8793ae1e5a5c2c09d01361814303865b0bee22da5a4c09d013601ec03e867f1692197a593c09b01322c9a5c1c10b11052e0605682c502212dfe3308b7d958e12da52ac6c70b1d1e3e3c78a55053d208e25b88230f152dee30987ac8dbb032c1688b3f067e1b741564b79855a280c1554b77858a2bd444547018e0201da5bacb6d15aa222a5b9c3eb098d2dc61f58b6f949a19822c0c8a70b0219b445f4b6d85c6222a2c0cb6d114e16042bc86a50c2a19c445b4b6d80ae016c28f4b6b8bee1eb23a7c09d01361d3a513ca270ea52b9e1748ae7110d2da635f8a0496cf270c33247a78f521e9a5b2c43511352d8e06182ac8bc7178c22a4b61818613225aec3630d4d2d6e2dd866096a30c3c1d24b3786620aaa581c3e1166d1fa630286a68d1306d42ca457980b6015c2bc86890a86153428f46898a42016c02b88bf16a222ac28f84ed09de2c0c5ad8b610d111b9e0da85968d13026c04e85f70cb618145ae85bb0d0e1a243f488bb0dce1f443304b6196ba2d7e2fb863d0bc92d762fb809d013619fc30286130cbe22cc358868111761a243f486e70fa22ca445746898d3619bc198868896072c0c45b4b5b8d6622ea33fc09d0136197433f865896b317bc2c94a2f945e01da5abc0b905412d560e785a08eaf1f5c3ab47b78fda1f5c3db4b51917e15e429c8b4f8cda229a5a6c5f70c2617925a4c5f70c652cf606f82ed021d2b5605c8ad50ccd278e06f810e8dc70b9c332457980fa01e42bc8b4d0ac11a2618388928af315e434487ad0cf62cea36ec7990f521d6a2bdc3eb07a2130c4f084b68af3227c2808099012e15e42bd8b490dc622ec44b8ad313c61f4c36e878b097202b40858b511105278e33286b513c622fa569c099012e0b14173810f1105278e04e809b0cce1d3e2dd865d0c3622cc2de88ae8dc71a245a7889f114622ec5a485210a02026c04c8b3d11062d54569888b0172278c25c80cb0f1e223c37183590e9e0eac187829e96ab01f403c8b4d8a26158a344cb4f113e228c45d8b490a42140403e8079115615845a68897167a220c569868916a71f4c36e878b09722d4605c888a95a7026c04c82c505ae2b4a344c09d0136026433385bb0cba197c351868907552cf604e8099012e043c08582f1058a02b444384b90f121e2c37386dd0f261f4c261866707c216ec2e68b3c969b026404b86b916992d3e44f88bb169214842808099012e01f403c86b10af622ac2b086bf112e2d365498883021e042c16280ad16972b543324a9385ce05dc332857115261f525a4c89f0a4214045a588ab1176228c061809d0132025c4f184c5015a1e4c373888b0f121f4405c84b715ba220c1e0889702220bc41628b489697030c44f88a30a42140404e809b0132) (ReplayFast.packedGroup 6 0xd3c1a8808b0c0a181c4b3866d0bee257c22785e4978b061c1d74bc18936123432e4bad8cae123c32f4ba3889e189c2f24b9d808a10ea534c44f093905f626a895c816b02d40be861b0c26285c4b540b592ca02d45ce896882fb02d40be894d12d2171c4b1417d852a29a4190889f10320c8c03486c9016a16ec0be4a69852a1b2405a85bb14d117862f084fc973f049c18347bd8fce1ef257ec48b0b5d29a61d382f1113e2ea45d64a1982b20c1a38ec165060d02d605a86c9113e20645cf82f1052a0c941d58bad03161c7450bc66b12cd232e257858c8f27186430b808a8e3b17f43458a5f0dfb08bc18245a98b5201da05ac6c9143224444b4896b0dfa258453d895d016a0b141788bc1119502d64b480b5129a1b244b586fd12c229ec4ae8a191222217c44f8819052a0e9c1d6830f031a23e44658049059a199c0658a690fd21f642e887cd12ca1ee455946fd8d92227c2b28295064a0e9c1788bac8df3094411d46f38b3a0aaa135c26b04d20aaa238c0550f421be21a5c531098505f632b84710cb902d650c891106ea07e444e881710ba10545cf82c505e225a446588f90d921bcc4b58a170196199c3e887db0fd61ea43a987930e3a0ab41a4834b167e14a429a80770e061bf43e487e10e561ba402180f901f602d40be4a17973e0bc43648afd12ca174c14a885f113e0c941d58bcb09622ea40c28a59142d2bf64ae8afd143224445cf82c512d20bc446586c90de625ac44f8819052a17545e286b312c22f245d14bc591961bcc4b583251796135c5e24bcb913e2eb25e4c325137e2f1e0c583aa978b198c3ec87cd0f72167c1f0866d12be14e42664afd943224445cf82c512d20bc446586c90de625ac3028bc512ca100c57e4bc58c0a181c4b382950baa2f0e2fb86568de71bcc5e0c6670fa21fac3c98bc08da71b4c0024bad975a0eaa5e0c6a90a422cfa379c85f113e1bcc4ae4bbf87c2134a5dec1c50b692eee130825f05552ee611a8304827b0c3c056829e814f029c09e80be976f06840e04bb583460c12534c21f043a069c0e2829d14d20aba5d9c6050d5d2ec65a28660975f07542d04b9f8d922e7a5d6cba1060d26f64de8076974f08dc1824ba38962197a379c6a70d52155431186f29743056409d8190953f2a7c2d14b9b950a03ea54fca4b0cc128664b482eb174228644ae82eb0576079c4b281c5173625342e186610fb21f343dc8ba305d60aec0e281e712ca2a74073885f113e078c0458a9f12d6168442f881905d60aec0ef8a9d01ca006444f81e301ce022c0f389650c0e259c22689ee97370bac15d81e712ca2e7417582bb03ce259450c895d038a19843ec87cd0f721684302885f113e0bac15d81e3153a039c04582950baa12a4364865c953f15545d34a1985d60aec0f18a9d10be227c54f896b14321ac435386a9093605a40454a19953e25ac17582bb03ce25940e28a9d018628644a685c307d62e4c33085210fb21abc3e686050f72169250cca9f12d60bac15d81e3153a217c44f8b9b0b761b0c14a83ad1432056c0454b9b953e25ac17582bb03ce25940e28a9d018619843ec87d10f9a1fac3dc879317352eae36186a897372e6c5d3c6af174718142d04b9b8a42131254fc2eb0576079c4b2889f10322e845cd86050c0e259c47c8a9f0b8625345d18ba715d2232a54fc2eb17420aec0f38965038a19843ec87cd0f722e9c54f894c974f0bac54e8ba11736181414a80c30baa2ea45d3896097531b34258865c974f1f443f58793174b14a42624ba38baa0bac15d81df052a011410f8b99045e07025d0c6b1173f0a5419283a697370bac15d81e712ca2e6c5cec5bd12c52e6e15d81c50cc21f643e687b90b412e661868305027e11aa3b9c7e10ee52e5e0f382ba972b07b41614b938b860fac3308b4309912e161b089d097031994510829c94bf146c52f4b778a4e15d423e84c296eb0194033832e96cb16f43318b059496168a54ac35701b60af250fc47109652846167878b86660aaa3bbc03b15291d2e31183650d4d1c3614586230cb91bce0458a110aae1aa2110c1b504421a2233fc87b011516a63f086fc84431d3414e417987761152081c8af0af2088445981030b762e3433f88bf0c262c12081c5791176160428988ab116616a4081889f097e027404b850116fe05e41e083d109c2226c2e7843c8b531acc5c688be82f322cc0818581113e144c45588bb0a0219845bf87d30faa1f441e083d307a20f2c3f387d70fd61e2c3a587a50f2612e40bc85290b5222fa0bcc0ad113603bc459883b013a026404b808d0fea130c262856f0ae20f8406180a108fa053c098843702120fdc2e982c50eea1ddc44387e30f9e1bcc386872900aa02f40bc8a0383621e0e18c829c8b5315e45c642218206160444f84bf0a2622ac45d88af0af220ec04687f50a0216f450f84e101de08842d48b2916fe1f4c3ec87d107961f9c3e687eb0f161ee43c984b90b3e28cc2d184c7098609a450180a10a561cbe03b80d50e061f2438b45a98b5222ea110c5810206144c2808579117622ac50f88af0b7a08843c987eb0fa219842d4c6b90d66225c5ba88be8443040c1f08581097e144c2808579117622ac50f84df09c222bc2de889f013a025c2d488970d722ca45bf87d307820f4c3f384370f1612e411088bf0d9f1aec5b242219176))) (q (q (ReplayFast.packedGroup 6 0x165a612c00f0f31201e00787e287f30fe44034c2381421312610c0b30971307e24284c297eb2fd43378908816316a44d98be9169612dc1e983cb0de202c43694c1d87a2107260dc5cf152d30661e88b7e982f181c4c54c1597d22b92607c1a304712fd65fa866f181e268a609c0bb01661bc437a86d10dda0724608c01d040d303e33788ef05c219943e98a91062a0c5c54388bd106e19cc4cb8a77036a16542cb83d30f8930364a5833312411e3e3c784b89817037c383c4db0e0d30260f6840b17e1301e1e884ba980b023c049820884c7098c1348204980319943e98a531801300e2d489b30de22fa41e984bc980316a438089b30de22fa41e386d717ff02cc5a543c7878e12da240c2ad04d6120406b4bfd845a179a5fdc31117f305c41c14317862e2fde05d829e97eb19bc4b54bf382be0eaa5f8c011001a00ea5f7c1b50b921d463a8829c8b3306d42cc4bed892605e25e8c50517a12fae22c857697d3142c28486d497cf0b8418a4bdd8a122f722e5c5cb14352f9628189f08f8b17d402a87c497c722c443886fe97c3037c2674bdf839a07244da4bdd894215ba5edc2dd0cc92f6606f82bc862b0c540d8829c95832b043e84bd78172140c25c4bd5893210323e5c7cb0c21229e04a80910ae91dee4538011001a003c3b747158cde19d44c244818e2a1c02002c03509020f54002877a97a714245e8c3d3096d2f3e47e852311f52f365e682e505ba235a5e6c8dd05c223d246cc8d905aa0b8447848d991ae0b3446c48478622211a5e5c66f0cda24aa5dbcbb7179225ec298896e97931494294896c976f263c4bc852313092e862aa855700212e16246849708752cee11b8b98959305940964a77932e17244774a4982be064243fc27904fa06920f5c1eb0b7121ee2fe85e490ef173c2d74873807a00e4268486f892e104a435c339068e2432433c16502551576477899d163624822acc55d010e1562431c08300fe158242fc16901d5216e0b480ec8097025c0254857919e032c48a48538496179a427c0650255212e01e803b0b71211e16c8843836a0a72128c5e504a217b241fc1b30b2908862e08220904316f45244019903a00623f7c8190fdd1fae40887ea8fcf20243f347e5904a1f923f1c8350fc51f8641c87e08fbf20c43ef47cf902a1f3a3e4c8050f911f063fe87c08f5320b43d447a190521e823ccc8010f311de640687788edf20843b7483d869a29da045c7f901151db63fc876c8ecb1fdc3b24037804a00da016c7f100591d1600d87448fe700a4564404b804a012a023c025008d01260128048803b023c00e403f811e00fa021c08f00850076017801c807f00bc01f4043805e010a045c7f301150046008808a801f003c045400d801a022a00cc86300311fbe42f80188fd7215c00c47e7909e00623f2c86b00311f8e43d80188fc321fc00c47df90ee00623e7c85b00311f2642580188f83210c00c47a990e600623d0c86f00311e6642380188ef3214c00c476f90ce00623b6c83f00311d9641e80188103020400c407f80fe006201ec03d003100ee01d8018806f00dc00c402d805a00623a2c7ef0031020e0418018807300e400c40558eca0152002c765000901de3d080768def1f2437b46d98f921b623a0c7c90ef11cd63e487448ddf1f2437746d78f9e1b5a399c7cf0e651c563e787148e1f1f3c38746ed8f9e1bb2398c7e30f811cb63f187308cef1f8433b471f8fc21d02388c7e10e691c2e3f08710876f1f9c1db40a38fce028a0cec7eb03391bee3b686fa8e131db438f47058f521e6233bc7df0ced1c0e3f28676876f1dbc1db419d8e5a0672051c70901451bee38580a280ef1c1403b46f78e0601da02ac6fb00a91bd637a80548db31bdc02a40058db2001236bc6d700092bce3028af293a700cc4e94ad585c62b52549c6b915252c4e16d8b1295fb00f45c24a9585da2a5257ac5c10d111d3e35d874e8d5b1b0c3564acf858a2bd21fcc2cd159d035e01880d6850b024c142417b812205ea0dcc021037106ee01081ba81ab00c406a41db8066076a0ecc03303b10fd601a83f487ef00d41fc43d5806a0fda020c02307a9007600e8040807f007401f44a5812a1292251c0950945010e00e8042817b007c05e4ac9849a2eda50fc09d143d296e35d8b3a93a300ac52d4413807a104a206c03d0819104601e8410881f00f420743db80560f6a025c037009512ce04e84b2817f009c05f429781360a5a0c7c099031d065604c8194808f00dc0234049806e01220c8c0990321203e01e89d081d300e407440eb807203aa0fac03b03e907c601d81f081db00e407640c1804e03020e1c0290385064e04c819283ef00ec0fb41f3807607ca1eec02b07b90f6601583d887bf00ac1ef41c1805207020dfc029037d1f5e04c8ba0814f009c053417988ce05e23eac02b15911f360bb82db070505f6022810e816b02d442f889f069e0d4404586c902fa0a5440785d115fa19723dcc40b0b711e4e2c68587031a138a0bec6c9016a0d4c4b5885f113e0d3c1a8808b052a05f44b486b312c212ac3c985f7142d1e4e42f889f0cb61e4c50b475383160eba0bec965016a0d34488835312d60cc44b1896911f216f416686630fb21f543e887cd0fae1fac3dc87ed0ea60ab40618bc90b3e1a6c1f084c10a4205f25e4c965016a0d4c4b5885f113e) (ReplayFast.packedGroup 6 0x294c54381f901ea1fdc3f8801b06f620541e889f115c612ec23180bb01661bd437686d7007e0f121bdc02b004a175465741ff804e0094003810d0222056c07641fd98fa1b4a07accd110222024163800b0012001c3f181ff104a07f4280837b1062206405c86e30fb62a0c07a8331067e0de441c80f70d7a032c53d801881eb20a440488190172334440882c70016002400387e303fe20940fe850106f61b8c3e98a91054206d440081af0fba1b943e889c10fb21e04529883106360c6407782f50fee1fc4012801b00520ab415580c3019603140e28019043608542dd8281070e03d4596876f0a0a324425d4b2d8a722a2426a84d707c2307440a4831801600240038c670fdd0dee408805f00ba1ac435a883906f60cbc38dca790e96022c1b38cd486f7002c00480070bc61a2c3b785f70ce220c20fec00b0012001c3f1880919a203bc17a8811058e0094014881901722b545a584b90b761e243c889c114c60a7c150837b055607140fe821b1001178e29e85130016018434586a50bee1884596448f891e022a0ffc00b0012001c3f1880919a203bc17a8811058e009401486b902ee2ba43e887db0fba270454186e50bc60aac1c381c5050208543cc81ff19fa03f22f1c0070012002c3f1880919a22044198833f1072178c54987198a4228322f1c0070012002c4048cd110220ccc3bc833f10720cf419d83310fc61ae416387f70fe2006c030850110321c6463385030a12142c00c830f06321dbc36a854d060a26cc27a86af08f6178a38cc809019633444088177058e1fdc00d80b901ee1c6c38c8a531522270455c8ae5053e0ab463f84c5098e14242858c8186323202675c0f702de162a668ccd110692c5e07c8b17055d172e0da85ca99a32014675880919a234020d8c1b10da934060058009000e1e6441482fb059a06d42e486670fa62a1c5488d01054233fc14e4d01836a2a1c2ca4cff826a0dd43fb801b04920c743b1847108c2165a67ec0b90fdd33e6182827504750f3e1e7845b083133be01580250962135c21e4cd190120b346758cd11072002c0048007064a33bc3e086c9103202e467c8cfd0a02144c41286b31695105e07e8417094533f634585f719f719ac4184cf9801600240038cf78cda1dba67ac0b90fee006c56a84bb0272117c679c31d19e31b643b04cef85e233ac1928025001200a414a8c9d15be08542e8834f03ed2b7e3648ade99db294c25d4c75804e009463a4ceb99a233a664d883899cf32744004ce58d861a9a66dc28d075533466688cdb0d7e002c00480070d4e0d4c1ad835d101a022c2a88ce38cea1dba670ca2d07a9327e35f8c9e99bf16dc4164cdb99a2336a66ec0d30989336e36186a499a320140058009000e32641ae8cd10032155c5d54cd98aa62eaa66bc04301f133464048cd1193133562a486a899a3002c00480070fc60b341ae805d004e00940308cd10ffa060436186a90a92154c0b4810905e21e64414851f0b9206d433387d3150e2a442ca829d0bde334e187868a99a3002c00480070fc60d745d582cd001600240038521167e1c143ed86670c361ea4667c5bd10513336192830497f70cdc5fd4ca38186037c6514ccb8a0212e2664c6bd0d49331e22c845b096d04ce6628383026604c425c4cc5827204d425c4a4985e22922661c631011533060f1835505811e0e0db8782997f08d42f34cbd867e0aaa65dc4b5054132e63098c1a996f19943f14cb586b229d2511ca23053932ce1708cb1836a291c2ca4c9d804a00a464e4caf896210f2599c5c9036a2ccc3314cad804e00940c18167021132ae35386a91953188c31085490115329e0618ca582de0422651c4c5103932663118c98994314845b48838993f1a9c2ab855506b6022a64ec295043d1d2605c8749167d326e337880c993318840454c97984206dc0d78c958176324e1e98c9187962722647cb3f13c22b92646c027004a060406d81089917057c0c94c89836e16525c3c4c7170e168a4dac3f107e626d24f4c3b90825099615689e90ea90896183824f0619066e132819b0449321e4db8675125932164db892c8fcb22ac007800d0fc9320e27c84ff029211a403449c7835e271a640c0350daa3202074c16101d132062418157136531fe1568267055d31f61f184c698f702bc14f4c798b92198a63bc00f002200e263ac18d022131ce1f384c298e30b845f74c6f8c2616c2636c095011e108444c4c6b895e164262bc6cd18ad31a6149865a98cf02e45748c6594420a7a542ca8501ed318e2628b430cc9318605c80f898bf02cc36b43d988460ee41ec4c078172301a62ec02f006621b40da820698b730140da88ac98af063417683a88af3315c04c809d0af2164262cc18d09b22cf262bc099013a163a62ac0350062131a629c5130a72162a628c0550f0d273e18a83170542273c3784c4f85c20b644a449b989ae26e2626c177070d312e0e485a098931bb437a4c4787c6130a622c175026e15c2621c0a101ad0b7e16f8acc988304340878143032530f661e84f48f9b0c443e64c3f855a270c3314acb838a2b2a61ec16509f91cae37b872a987715d422d8570987307bc2dc4c319862199261bc6c9121930d62e281cf186727143314c318fb61e9c4534c2f88ca12ca616c3cd084130ae445800d0022003c3e44c2982ae149c4d94c278b82)) (q (ReplayFast.packedGroup 6 0x5bc3da41b19012002c004800719a220440d6882503622064282816302ca0564093876f0a060fdc19f8a0d10710fde0058009000e03d43fe84a10fc633440d681b101ba20644048811058e209435c8bff004e009408482f303f219943e98a9110621f7437287db0f4e1f444e087d90f02294c26d8815029a12fc15683f705551416668881110120b1c07a87fd035a06c406e88190016002400384a10fc6209435c86650fa62a4441887dd0dca1f6c3d387d113821f643c08a5309b620540a684bf004e0094282833102d60d9c0ae82ad055620e408482f30cda07e43b784f90a022ffc1fbc72906320fda282c1b119a220444048307061e141419f88390aae2832282ccd101ea06b40d8881910222024163800b0012001c3f188250d7219943e98a91053e02cc14e87dd0dca1f444e0814d097e1fdc00d837b055a0e040b780d7047e1ca45f4871286f733444088809058e002c00480070706178c187837a8943334407a87fd035a06c406e805d004a009c0858c8b099d06c60058009000e1fbc6688811101206c441c833f035a209435b805d032612fc07a87fd058e009c012800b0012001c3f186650fa61f643e887db0fba2a1c5298a910f0227043d386e510620ab415580c30216042426d82f3102a07e441483d10b8e286c25d829b036e02cc1c1817107ed106e18c8be8840308d418641b199a220440d68825037606c42aa808b00ba064c35d8c990e961a9c406833106221ed20ddc6b9106906c62828cd1035a01740c987f9061e06c441a8cd110220c6c18c80f50ffa20640d6882510120b1c3fb8027004a006c0dd86650fb21f443c089c1055a0aac06182010216042426d82f3102a07e426a83e110520f4420c841d0942312401f41bb897e06b441280f50ffa20246688811058e1fdc0138025003619943e987d90fa21f6c3ee8a5315221e044e087a70dca0ab41558387018605c4085810909b60bcc40a81f907ee00040598bff09760a8428483d10dea1ccc0dd43f78fee1fc400d80d70e261c5c5f486d50dde1d042508bdd079a0f1c01f86d30836075424183f68ff333440d6805d03261ed41988a0c8f6b12fc0d6882501ea20246688811058e1fdc00580090036001c3da82ad0fc6206433287d30fba2a44372829d053e0e0c1c08729047e02840b88be90e26035a3dac00b0012001c396c75d0fba32da394c1ad104a33444088809058e0e0c0b88381097e03d43fe8027004a002c00480070186042c08484db05e61f8c40a881903f219945ff87d30fa2035c54889c10e260a74155872d047e06641008c19037514163588c990d49123e3178cc283633344408880900be002c004800706620ccc3bc83050a0a1aba0d6c1b11072001c0058009035a0064247853919ed123e6688811101206c441c833f000e002c00482c7091e030c156875d0fba299c3f1471b84ea179a247c0f50ffa001c0058009035a00641f3c4d9099d0f3e35a883483ff09fc1b841b181ea1ff4003800b001206b400c84d90a861af435286a904fe06c40ff80ff01ba123c2c741ff89b21fe401380250216134c0c1880e836303d43fe8cad193106b640c8809097e159407a87fd19a22044163800b0012001c3f181ff09ba20541e788390f6a199c3e987d10fba2a444e086e510620f0c0d6833b17760f9c0bd87270e521bb40d843e780160024003838706fe1ac4188871b0ef10f0e163833d01a60ab20d6ccd11022202416388190016002400387e3097e03d43fe81ff09ba0f3c41c87b50cce1f4455c87d90f0220543fb87f1035a26cc1f384c308fe10641e88828835b33444088809058e20640058009000e1f8c25f80f50ffa07fc26e83cf10721ed433387d3152220c43e88ab90fb21e0440a87f70fe2006c0d886e90dda16a41f384c3098e11fc0688419079a0f0c37a86d3063206b414e483186362fda0d8c6670fa6294c54387f7003606c418c86d5079a12ec14d859710511ed640a800b0b76170c416861b0b5e1034395c547199106c633387d30fb22a443c0829f053a02cc3fb87f1003606c436981a9035a00fc3da41b18fee006c1e183e3096e106420e845b036200fa0fec7f100360aa40cc81fc84030a040e28025005216ec100821910011c963328a7f07050f3e07a87fd03fe137440a88190016002400387e3101215946688811058e1fdc3f886b5067e19943e987d10fba294c4e08ab90dca0ab409980d30a6a0f3c1c1838102f62eec39543cf9012334440882c70d6a19943e88ab90a6a1f4c4e08a53067e1f743728133055a034c54387f70fe2006c18c83cf13661b541e684bb053620a42e38a1a8a6b14d463943cf99a2204418c8809058e1ad433287d30fa2293c4e08a53067e1f743728133055a034c06882ab0fb21e0407a87f70fe2006c5dd826b03a20e1c34d817b09821c9439386d10daa20a41e385c7079d1ed636a8cc718591b8e0b7810a8bc70b1c19987b48a0b09e4045862b04750f1640484bf19a22044163800b0012001c06180ed02c20ab40b3833306f70c1c3bc41ff9052334407a87fd097e07fc179800b0012001c3f1881100be0174282837b0d621ad441c871b101a0cbc2f18ce286f720644048cd110220b1c33287d3150e0f142cb837b07a22052282c00b0012001c2e3837b0f9d0f164048cd110220b1c40c86650fa606bc0db87d90f02) (ReplayFast.packedGroup 6 0x31f657b882898eb1cb4414805f0cd22ca42e4882d172e20025f7cbef0f31312629184c4985b017c02e81010326057415e472d8e5a20d2614c83917ef017c5d9c34d1935123e41485bf00be0af415d80c301be071440e83eb170d0dee004848f06f52cb624d808a9013113c3fcc6170bc91cb63fc82c51052017c0128029165220b439688290b9219823fcc8090ff22042404c7d115720b1402f800b0012001c40487c905c2200456f8b1186b20d34674480990121ff41628a93864a203402f866f10722da41ac82bd0a42328a404c2e310091fe616e88048e83037c26c84d0870b017c013802506620ae465283848e5b20042e881e704351ca626e8c748e4713d437dc49b0bc91bbe357863d0d511b8e17680df1539141606f84d9151112861b4836b0115106e13d81f2879b05dc1e2c0b901ed0dee13e81f2865f1b0c1ac86a684cf02e43e0425f84ce097c1c0405f80be2012109c7d303fb294c4f841b182ee2a4c0d6c57708fe128a07ac463096d017e109880919a220440fe8839067e017c0d688250d6e0f143b48a810941017e109805f036220740d6882503fa20e42948cd11022202419f86b701ea1ff402e8027004a1d6c3ab87050ed21314061832f0215084e0d6882519a2204410984a100be3344408880903fa20e419f81ad104a1adc07a87fd058e017401380250fa21f744e086e5055a030c084832f82de0dec0c94213836220740d6882503fa20e42948cd11022202419f86b7058e002c004800708361f8c17986650fa2293c4e08ab90d360aac30284c3079a0f842ce832f105a084c2d9441b835a20940fe883919a22044404833f058e0714155875d0fba128202fccd1102220240fe8839067e06b441286b7058e002c004800700be071439682aa80bf14140ae80f50ffa00940138167021202146688811035a06c440e880903fa20e419f88250a521adc163805f00160024003841b052e084c3f186650fa2293c4e08ab90d360aac26186050b3a0f8466f441b8a0a057407a87fd004a009c0b3810b08360422282ccd1035a06c40fe80f50ffa01740138025000e064c076837102160424138827b08370cbc1e6c1b1035a137a197c1b1103a06b441281fd107214a4668881110120cfc35b82c7004a002c004800700521f8c179866504321f442e98a4f13822ae43d4869b0556167426141fd800e002c00487ef000e002c004832f19a220440d688250fc61ae440481b1103a0b1c33287d113821f743728729078a1b8c55c87d31522294c3fb87f1003620c428282af098a131c37d8c2908361bbc05984b703fa0f34640829c8a0b06c440e800700160024197877919a220440d688250fc61ae440482c70cca1f444e087dd0dca1ca41e283310dc60f0c3ed87a715721f4c54880f50ffa1fdc3f8805d004e009400d80c30552042c391816f032605645bb8571060e26cc187850517d10f1640481ad01ea1ff46688811058e01740138025055a030c1e2810a8dc7202407a87fd19a220441638027004a0cec5dd8c7f070e030c3714729901206c440e81ad104a002c00480070fc6334440886b9058e19943ed87a70fa22ae44e080f50ffa206439481f905e61d043fc833b03960aaa3fcccd11022202416381b1103a06b441286b90cca1f4c5488a0310621f444e083c30fb61e9c52980070016002419787790fee1fc400d89b318022fa436a81c7198e0aac15787230add1d0601380250a4e2ddc65384c48e5306c40d684df1032202440e88250016002400387e319a2204435c82c70cca1f6c3d387d115722704400874106760aac0eb87288e832004668881110120b1c0d8881d035a20940058009000e1f8c35c86650fa62a4440c883109be1f444e083c30fba1b943ed87a715721d0415682ab01a21ed43fc81d50e5320b4394852117191ca626183e10e511fe633287d115721fdc3f8801b1802149c26189b507da2c440ed47b586320a7411fc23f07011d060d881ad09be1054668881110120b1c40e88250016002400387e30d72199440c87d113820f0c3ed87a715721f644eb832f0ef21fdc3f8801b06621bec06882a90e46130c1f087290f5226d435d86a70c0a333c5d74729904a00ac012800b0012001c2e98437093e15bc281876f171a154c2a8848f011616de0f285b68e470cc435c86650fb2275c02f800b0012001c290852309821dbc391882d0d5e123c3188625024e08ec18647239766169a37dccd11022202416381b1103a06b441286b90cca1f4c54888310fa227041e187dd0dca2ae452987f70fe2006c15784c5098e148c61485270e461c0408a8a2d07ee1bbc25b83b313a60f52377c7f7003615ac5f483190a0b2bfc14e441b8fee006c14f841b09710fde05986fa878b05bc0c9815d06f705641bd432f8016002400387ef07ee20d4668805f00ba0bec19788110622202419981b1103a06b441280f50ffa0b1c01380250d72199439287d102de27041e2810a87ef334440881ad104a0fdc250cadd10690fde668881110120b1c18887d315220a740d8881d06661f444e082ab033207141e188310fba1b9455c81ad104a1fdc3f880250016002400d800700521f8c26f86b907020a0411f8bbb03f6300440085270432130c2e983f30f5106c60d6882519a2204440482c70016002400387e30d7219943ee86e50362203419983110bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c54882a1106206bc67683d307a20f2c36a87cf018e1bac2e980190086100c07e843902ee135c41240c9800e002c004805f041a2a4c3e4837b10221f8c17787c1103220a439681f916521f4c3ed8a83152202e45d58c6706221de441880c900322d2c676805f10521fdc00d83d307a21b5436c86eb0f3a010c07e8177104a143433688390a860d8c35e86a8819320a4396837b10220024003800b00be083454987c90fc62ca43e98a9105de1f0440c80b917561f7437287db15061f4455c87d913ae294c2de81f90fee1fc400d8a3309760f4c1e883cb054206bc063831b02662c4c0b98c7b0712032436982611365031e3fb87f100361bc436a86d10dd6031c66b4bab863206dc1524b518a46130a564c40f09a90a0e14181b304091ca601580250e512a4e41a88290016002400387990f9206d42e0837b10221cb45948b330fa61f645438a910e7a20646138c7d08c2304a406c7d3150e286a394c4b108690886188822086f720a4106872d00be002c004800706ea0bb417587e30f921f043cc85bd165206d459987d30fb22a1c5298a9113ae0dec00c880d0e5220e240ec0e70585203602f8359175620a40da8c2708c220a40da8c2700be1fdc3f8805d0036001c5b48c9f1592181441e859f1896203440c83b3139d0dee414800b0012001c106805f0fc61f2439682eb0f322ccc0da8b290fa62a1c54885bd05da12fc40e883906f61dbc33a8b8119fe0a821bdc05f06b2336402f8359000e03ac161837b19c92076414800b0012001c106805f0fc62ca41ba87c905da1f042de82eb0f3206d43968b330fa6294c394c72d00160024003866f1702092467a87ee8e37175464e43858e3607ca106c385165a0834394880d193a2fd2394c00b0012001c1c287e30e5a2cb441c86650fa22ae439487db15061f4c02f834d153a20f4192816115261f5c5a8420d906a16ec1c28b2d10722074396805f0cd21f4455c8729176620945f7820d069a20342ea8bf4841b01740c88b2d0016001c00487c10f92017c15d8bf7101a08343f74bf7864a2d4636483a8841b2fd4633820d16a12fbe1c28b2d1072017c1ab82bd0186039c6564b2d80be0d645b48b2d02d20af25d9c3850d961cb42dd86690fa22ae439487db15061f4c4148009000e002c3e4805f15260d5c0c282bb07520eb4187820d17dd2a4e0038a53070a207402f8a9309ae03ac54e8c9a95270e14365800b000e00243e087c9103a1cb402f8a9317ee0af406188190172332c6754a9380be2ecc02f802b004a001c15e82bb01d6132c2a08435011615fc13783ac8e5320741c2805f191a2cb43948a92965b017c1ac8b690d7e0aec353827d16592a4e412838500be20e461482bd0186037c656481d870a1cb402f8027004a002c0048007102a30b42dd87e30cd21f4455c881918ea2074549882509be32043fe810d0186328c5d28ca095272064414881507a2002c00480070fc61cb461685bb0cd21f4c5298c75103a12dc28087d115720e1402f8027004a330c0c681090186328c2908b69107232bc3b78a9300be323402e800718ae333e09584f898af017c1a68c5699872064414881507a2002c00480070fc61cb461685bb0cd21f4c52984bb0f8202e44024c75902a206461685bb0016002400387e300be31d415e80df0f82320664088048e3709f438d4c8190520f44396866915a31f4c5298ad098eb0e14588805e975715345d54c2d906a0e146738805102a1cb441485c70cd21f4c5438c2d000e002c0048829102a0f443f74c2d8dce20a2561c49f050219621e3c49f086d0e16616880d10220024003800b0f920c443f1882910321cb402f83850f9e2b0c1e38c75057a0aec3e98a91108e0a7c40080b903c632043fe43c7901a2044004800700161f2418883c70fc620a4396802500520cc43328c710fba2004372821f194f0a041c044a18942017a561c3c70016002400387e30e5a00ac01284a9086e0f841ff8401103a1ea43328b43158530b61e3802b004a002c00480070f9230b400c83850f9e33bc4128ca7091e12a41ff8436994f002c00480070fc62064408872d00be31d415e87db1506329a247c05f06c20d7c0454385878e002c00480070fc62064408872d1052017c01280290b8e0f4433487d30fba2a1c3728c7d1002086c0f3821f0f520a0450d8ced01720a6c3fe8385091d30b60048007001600a43e483c70fc620a440c872d00be009433287d30fa22a1c55c8c2d102a171c63e88010436079c3d483eb158530b60058009000e1f8c39686650fa22ae41e3805f185a0f842638ac3018620b415e82bf03de10041b0808a985b12fc02f802b004e009421b8439096212a42708c2d104a042406180db19462e9404585211072188c1af86ae95871cb4414805f098e2d940618ac2996f071410d4caf8a621312656cba51039329e02f800b0012001c06180df079a1f02648c17701ed320606d808a878f2014396800b0012001c3f185bb0cd21f643c0873d0fa62a445298a871052206440887f10036320440085d50ba220543d483d10b26286c12381af19da02cc05c80bb1922117423183c708421b44652c6e9007d32463fb87f100361b5437886eb19171b4401f83e5083932062dd88290016002400381b518fa1f3c2e787a9184e0f4c609c3cb105206d43fb87f100360a8450180b91825) (ReplayFast.packedGroup 6 0x79c443805d040d2a4e04c8097097602b405c8b828b9b026404b8a9281db2b1c44d8a711166297425f809b0132025c03c8af71626198433285cd058a2b9c4438883043a044408781e701d92c4e03d807900fa2d1429885290b121dec28988aa9623044408780ed814a03b257bc5bb14ba040c2c48bb0958f29c445985cf013a025c02d843b087a0ee41ee4ac1958219922c4c09d01321484294858911552a4e162810f15ce220a542cab915c129c60818a85115614a45388a858d8e15e2538ca5d115e2ca43e88ab90fa6294c34684bf00f201f4455856100f601e403e889f09862d4c1e087d5096e140c52fc4f50ef527a621d89e90879297635886b30af222aa374c2950cad06ae3e889c1055e034406582ab02a61f644eb873d0b420fac13589b50b5206ac3748c1088370afc20d82bc93b708dc2f545df8bbe095c4ed872c93bf11dc0a4806893b317444e4c1e50b61271e1ae86a8937f1afc43dc63110e70d6c3534863911e003c00680110fcd217e36482950cbd1e8e05d88350f4612e2425c883001e004400687c090730b1c155483582ea142c2b8482d8766130a003c007190520a60038c76904b001c6044819800e2fc240ac0071675020600380809023001c4314805800e21ea03fc00700fd00e600380388107001c041403b800e00ea400c00710e500f6003803c8ffb001c4254751800e297a396c00717311ca60038a708e37001c4df46df800e2972344c00713b101a6003806888d7001c23545fd800e17f2250c00713bd010e05c8177175603f460a86eb0085123e64b84b8879f04fc09542b38fda0b4c36f4267828e0642131c2cd0ea108361e983cb138d06ee003803b007a16ec2de87a90117184c2d9402b80ba00ac02f808a82e7131c24184c48057165441f802a81172f7c4d9820504861b5202fc1cd04c6168202ec1b3005706ac4e44027836a0a82012c2eb069a2e5a00dc1af0541002e1ac800985d60b02003c0070012002c02f801b004e022c41c87e30d6a1fac01282eb0e35009600480070016022c41c801b0fc61f2401386b3104a20a401287a90b7a01743cc82e10cce1f643e889d7157200ac39483e10b3e1a44261402b8012001c005808b1072006c3f187c9105200943d485bd05c2199c3e981b515221acc412802709ba20645ab87c0804b20d40458839004e173c012861319f5009600480070016022c41c801b0d6a1fac3e486b3104a009c012802b096210f426e87c105c620a43588ba90caa0a542f7879901931724658408b80361ac402f800b0012001c04580c9104a1f8c35c8cb50fd5022e04580c9906a017c00d86b10016002400381730fd62da41ac80c88117017c02e84bf00361ac40058009000e20943f186b901161fac17682eb16d20d6442f86a70586188c0f940278016002400387ef102a20a40058009000e1f8c2e383d100be009c16286670fa6294c25d81730fd60bb413387c882e7006c35886b50d7220e40b98824804f006c0058009000e1f8c358808b104a009c40886b5107205ce53c84a11955032665486a6804f002c00480070fc6022c41485c707a21f2401387c105c602e43338029958e12ea013c009000e002c3e488250fc620a42e38027004a063408480290f320b8452380c88053006c358805f004a00a414a821505720eb2064c8290016002400387e30b8e2bda045c01b0016002400386b90d661fac596883880c302e40b9405d800e002c004801900ba209400d806103762042030c0070016002400c805d104a006c02f87e30d6620e45b485571932327a02ec05f00160024003805d0fd62c44004800b000e01743f5805f00c22004175829500361ac41d6816f057a030c01287e3193a16ec62c87c10f922064171866701722a12030c00b000e002402e87e30016001c004802500be1fac62c87c105d220a42e486670fa61f2440c8a91036a2d5a02ec01b00ba0f3c41c405d80361ac453d8a790941006e402883919f6001c00580091052017c106801b0ffa1f241778799036a0bb440887e30e5a172433487d315222c043bc80c9105a0174159848f0c4e16e424889ee80bb001c00580091052017c106801b0ffa1f241778799036a0bb440887e30e5a172433487d315222c043bc8a87019220b402e80610bde2e8c40986890115204e3148cbe8d13017c00d87fd0016001c004872d041a0bb440887e310520bbc3cc85c90cd21f4c54887c9036a2c043bc8127060e0c3c5c0406190521724344405d800e002c004882900be083400d87fd0f920bbc3cc81b505da20443f1872d0b9219a43e98a9116021de4064882d00ba01844098307025a021c2298b4c9027001c005800900be083400d87fd0fc61cb441482ef0f32172433487d315221f240da8b38900b001c00580091052017c106801b0ffa1f241778799036a0bb440887e30e5a172433487d315222c043bc80c9105a0d8c3fbc6bb14e91fc63e98a8715c5006e40280070016002400d87ee8f5f058407545cb8c7216321bdc5d11535006e414820d0e5a017c0058009000e02e400d87eb05d61f8c3cc80c78b9206d4409401b817220a4396801b17562a443e980c680370dd4077820d003607e417c417387a21ebc2e5401b819220b439680c70fa61f6c541801a818f002c00480070fc61cb4332401b900202e441487f70056009400580090036)) (q (ReplayFast.packedGroup 6 0xe1c1c187470de20a1409a8202816f0aa445586b71176017445985bd0cc21f7437283cd11060b9c0bb87d3150e06c42ca8aff016e1f6c3d380570c1a02343fa857504861b543c284a3082a1392121c05d11660aa445586b7117616f433087d3150e06c42c983cd11060b9c3ed87a71506015c307860d1076023412189bd02ee15d4622841684870aa445586b71176017445985bd0cc21f6c3d3876c83630aa445586b71176017445985bd0cc21f6c3d383cd110605dc17387dd0dca015c307860d0c0e20ec0468a3d048617d40d887bf0b521db62978835113d02de15488ab0d6e22ec02e88b30b7a19843ed87a7079a220c0bb82e70fba1b9454180570c1e1834303876d018603dc05b8a3d15a6090e121824907112b4e15488ab0d6e20ec04685f503621efc622852f0b5128f6231845d0aed06c604687f50f8902de17382a9115605dc2de86610fba1b943ed87a70fa62a1c04687f50b2a164c57f889f07a212d405b83d318a206c23b6c2a911561adc45d805d11660f3444182e7147a015c30388b70c0a0dd426883e116ca07142fb8b6b00fa17945c185d505f20afa1e6c05700ba22cc30388bb147a0aa445586b701be1db456983cc8edb28f406f88bb00ba22cc2de84db165a226a1e6c5bd0cc21f4c5488a870132025c046807b00f21fd403e810b021e02b41778c2b1756221c0da8b33184e0a941e2c46106361f1202ec05d114622ec3b68a3d00ae18141e282a911561adc33087db15062b4c44f807b00f201f461583cd09a2100c44d8af916422d124d5c24105091db602e88a3117628f402b8605078a1db444d89ab1106037c596c89f16430f4415488ab0d6e19843e98a5309760f4415488ab0d6e28f404c809700f601e403e80ad02120bbc6158887161f06d452f4af987a20aa445586b7005300a433049ab80ba228c3b682a901de13923b6c0570c0a306a02ec8bb00ba0aa425f80570c0a1db42e784de8edb2dac3d643c58b76172459d4057947a015c0cbc5bb032e228c45d85c90b7a017444388b316f62a6a0cbc19711750ce65c781c0832f16ec2e485bd0b8e221c45989ab1135015e51e82a911561adc346883b011a01ec03c87f500fa0f14198833906860d0444988bb0cc21f4c3e88a9115722be425f85291762158433680c30cd61dec08184c3116e13e427a812908a21db402b8197172a0c14459830f185626d416e80a1053d2be615488ab0d6e28f41e28331117619843ec89d70fb62a0c1ba807b00f201f4451889f18560b741e682c3057a07142d088b303ce221c17c81b518162cb21e6c2a91156030c06f83cd11050f1645d8af9116628f415488ab0d6e01ec03c807d0cc21f643e887db13ae293c541859f0d360f8429085291146135406180df1106227c615817705ce0f1257cca3d055222ac35b807b00f201f40818af9110e079c45d86610fa2293c335869b0cde22dc33685210a52224c3bd88a309f213d40948451113e1f5402b876d161e069444d81a716252be615488ab0d6e28f40fc8af90fda2a0445d8b0985ca31e257cc103055222ac35b807b00f2016403e866b0d3619bc45b866d0a42224c3bd84f909ea04a422881c30eda015c5904a3d855222ac35b888f147a221c1678af9117631e43e88a4f16111eee16785c1039e16843dd875d19792be65d988b30c0a22ec4478a3d110e0b3c15488ab0d6e172433187d3150e027404d807b00f201f46158b330bde196457c889e97670aa4455888f147a221c167833f0d6e073c45d89c50cc92e664e082aa947b28f445d4b8f8136025c10f819f04392d3e0cf81c0947b0aa4455888f0d6e28f430282d30cca1f444e087d315222d3c4598607116e01e403d807d111e19b43bd833f0d1a0dd41b885f70bca179c22880570cde0ab444980c3046e1db461580ab027a0c1a02bc07900ae2e3c009823702552e3e03d80590eda04a411c4b83877a103a5b5c09d013617dc32c4b4f813a026c2e8865d0cf2196251ec88f055222ac35b88bb05a628f4584c88f05a60cfc03d868d00f20dd41b882a911561adc03e869b0cd619bc3368521116e224c3bd81030bee13d427c845102521db411b85e7060a30ac309830f116616f433182630fb2069c4eb8b09034914c62988ae0814b026404b80570222043c05280be95e30b4c1584ac783460c32367c0b9054916061758b96890f121c60f42a98d8e0aa22bcc45109e90aa61548b6b0af10aa645d85810d161b3c15488bf0d6a225c192866f11251b3e3678578855322fc2c0809d01321634290857901362bc433087d90fa2275c5278ab9169e14e445187ad098a030c32d86050c261a6c45983310b4207141548ac6969f2d3c45f4b538cda1dea5a2c0b911051606289858096772a6c4434ad385a62b4c1738b8e965b226c589c5c707a2297a57bc2e318cd2b1e161888e9527090c1c04a7182720a7a107c2c3041e0af252fc661140e165a52ec1290615030608280c08b9b04c42c4cc510945081e3c284a281e714842918a5e81db04a427e405d80ba16ec0768ac71136297445786610fa6294c44f80c307a22a4c445405d958e226c52e8a71116603b406185cd0cca1f4455c87d90f021cf43e98a53115e040c2e38589113e030c41d8099012e02343fa83d1098612dc25d83e107c602b409b8c230216220c06580f3111e108422d85b5038a) (ReplayFast.packedGroup 6 0x126c3118615185624142a9867111f92b3e55f890906ba0d4c1ad88f31856282c2a8867511f92b361ae835b18552afe35889070d661ad447f88f5152f295454b4aad85260eba54bc66b0cda241455688fc94cb184c52dc66b1209295619288be948f015c3418c690ea1289602b86570caa0a4c25787510dbe1a2a071c0e300fd280e2448c2e93d705a40b582bc93b3092c14b49bd83c62aaa4dac16b0b6216bc24b831e8bbf015c0948121024e113c2248451185601a43e482330bbe179c13f887f04aa0c122efc05708a21124090812900d2177c04048bf8cde23ca45dc53b185522de30387ba916711a422a48af8a4615ba455c2c71639228e49781b511b5227e27f84f5028204aa44dc0a90255225e02b86a90ffa1a92414c057001a20a2449c1e30575223e05c82db192106560c9819502860114086472d80ae08d4396488b86d218b2443c5550c5718ac352462d8c5a1a9a441c55507fe133241dc3f116f1206621c843b08da0f723fec167101d1fd6022821e8fd7011410e47af84fa0aa602b82a88f5b015c2ab8ba1001e0034431803b00720b0a3c8c5f319110836010820c8eef00d44da476d8d1a2fd23b5c5c317151d3e1708b328e930b2c3a442d990562f8a110c2d904411b9e16c8a02876b170441f4005876a0012370c61f13b11b3e1758cc089c309d4607443d89222e0a074c0a901d1105e02b800f001a00443d4441380ae003c00680110fd50ff64f5833887d3100443b43cd81521eba19cc057001a004400787fc863f015c3bb42a9801e206202bc057115d0a0e384879084070d1c1554103858e0a72079c171161502961b182ba813b0054095409b8832159c5704097867e20e202dc1c514c9015e02b88bf0d76016a046ccf1063d01f611b85e680b722ec02b88bf0e9e016c45d407b83be0aea03cc013017d016e02b88bf013a026c03d807900fa016c4598a250c36174432d88870bde32cc615405b86721f4c3ec87d1150e275c55c808d1136166c02b88bf14b6040c04e809b012e01ec03c807d00b61eb461580a507c203cc1fd859f07ba181421e865b0baa17bc14140a5813a025c21d84350baa0f043738886811b0ce43ee86e50fb2275c3e98a53150e015c45f8a5b0206080c44182a9115620ec04e809b011a01ec03c87f500fa1eb444f8c2b014a2b8c50d81b5159e06dc0d785ef110e1a2c32d82f105de0c3c3028af3112e223c2d083e90d72097c0588171067a0e0a19cc057117e0aa445586670cc22afc35c889684070ce44f987d9040622cc45d85bd16da199a130c3830712098414243938c2a1b0c1a986a68673040c44f8057117e080c45988bb16da16f433387d31522296c04e80970672226c1c985930f5a0f0421e85d5110e2bd4445439380ae22fc35d807b00f201f42f78ad70d1617541878887185606d43674339913e015c45f86bb040622cc45d8b6d0b7a199c3e98a9100f601e403e8ae30bde1a2c1878acd18550a0e57a888681e70f8415488ab00f601e403e88a30826130c1de80f28407080c44d85cf0406226c02b88bf01de186c154809d012e016c2d78a9707fa13841ee843c8407015c45f86bb00ae22fc45d861b0406027404d865d0cb617442f7888705d2291c571889e8407171c45d41978332165209ec359155502de2e8821c80b3186c370405780f601e403e88bb1856080c3e98a9100ae16ec2de80591166220c57383cd00ae01644418197111e22ec2e3889b0b7a22cc2e488870b76080c3e889c1013a026c04b81a70ed608640e28b150196228c54b84030c261eb421d4057917601f403d80791856015c141888681330c9405b40578cde224c03e807b00f230ac45d813d11060b8c10187d113821f4c5488057112e026c04c83250672223c20b8aef04061f444e0807d00f601e461588bb05c6040c3e98a91150e015c44b809b012e0cc41c982ab0d1607142f7889f16ae069c5718b0d0431105e03e807b00f230ac1928339111e026c04c8097074a0cc415581c5042a069c1e6cb57113d0ce604d809905d60d341d2413d80ae225c04d80990cde224c1928339110e0bc409e8aea867301f403d8079185622ec141c66f1126015c44b832515da227c10187d315220aa445586b3011a1fd40da8b33053a0a8452f82490176090e2308cf2827b22ec03e807b00f230ac1668057112e080c3e889c10fa62a4415488ab0d66026c04c80970486069c0da8887042a071415582af0662030c1d2813d0211098e0618a6e8487026c04c809704c60a8418780ad074a2954084420380fa01ec03c8c2b11760aa445586b315d2220c33080599176015c44b80590b76172444382f106721daa05bc6c90d150176075841a80af0aa445580b7114614a435b88bb00ba22cc2de86610fb61e9c02b860d0c1e181430388b716d61f6439e87d11572080c14185750ae202343fa84c315c2167444d84a30baa1e1444f888704862fa2141c5bd055222ac41d808d0fea05d40b885a90de2130c2ce83eb11361754443824385ca0a0a101c5bd055222ac44f850903630f4c5bf40b7855222ac35b88bb00ba22cc2de86610fb61e9c3e98a87079a220c0bb81b10b2602dc22f8bea816f0aa445586b71176017445985bd0cc21f7437283cd11060b9c0bb87d3150e06c42ca8aff0fb62a0c02b860f0c1a20ec04687f5016e14bc34c80770b52))) (q (q (ReplayFast.packedGroup 6 0x3942aa85570c361a9c1b4833881cb03942028a6081cb004c072869f06d20dac62c469f81ca1abc2d6889a880b10143578c25172a323426a440586d20dac34f8c5718b20ce40418405057216e2651c127082d328606f84d909a629ec352836b101d327e31189fc993b078c1614ba186d20dac008462f86c62832202c011080a2e82200c62f080122ee0f388ba9937132c1614c9986d6036c1604c9788a21792646c409007930960738c24903b2074161889b184a323401c481d86d62072648c40b15fa0d7c1b08338991f039c1ab82c2991b10242dc4c89869a0c1a640c1e705d617446404c838dbe1a2a640c3770b0131f62e885b498f709c432d4c77801a00443f040e581ca135263ac61d0c3e20a2399c7330de9319e2288b4698b31024205800d0079315e0f6800f0c5e1ee2628c011001a003c00c4c4d8d72104a617c6210f5d30b62e885b29853174c2d94c258c5e18c4414410d8096137c0864ba1974213524eec53f13b9307e64780cb16ae1d242858509111e06dc6794c158b7a0b343334a9d85da2a72609c5d110bd30461ae86a6981f181c3b546478ca2191c12d4c098a062d2a5fbc4f909ea0484224806884a3094427046fd864e1bf2486c90d11920b4c462490d85ce0b5c4864bd58ce619c449544358b622f542da4047808e10d25f8c2d30cc908ce119800e86470e3c351858c86430c8c190806897df0ca4193806895270d3415d42cf84922a4a11fc245047d071e16781c719792fae30b861900192f8e2f285eb04f2185c2e049df93be239c2e2899093bf16f42e488e880af015c4ef400780ae001a412c0571049205602b8814900b015c402400f80ae003a006c0570019004602b80109743015c5d04afd80ae2bf23a8c0570ea11ca602b87288e37015c38d46df80ae1b7a344c0570d11011e02b80468093015c024480f80ae203a034c05700d111ae02b846a8bfb015c2fe44a180ae12825efc057060a0c1c117812100d12ece14e82a10b2e04d423086f4976316f40db8595171f092414e4b838b9e1874200c4010b652dee30d80590b5e100418f4a638b7a164a4f1c2ef13c5201e12a81c08ffb0bbc5ec47b38d8229ea3d5c0570022201a33fc0570aa2154c33f475f8dce1b5239fc6a70f5e0b0a2c4c56f188a162238ec0570bfa179a31bc05700d21a2422284f489f7015c194832705fe01a4344844909f5172e31b85ca8b83015c0088c2486ef015c15f85b50ffa16c2120c16b0e39081616481cf0b8206d42cb87ab0f6628744e0873f14c616842d182ab055e017c102829d054212140a9824106ee04d42d4875e96f3005400983dd00ce07023dbc69b0f6e16825b6c98316d719b44d14b478bd6179413c8238968b015c007800d00221de259dc33305a62de2599c27704712cb64a386b5133d2c864918b158d6a24d2569c491077a114a518c017089a08ea4eec057089201a428a811b09f122ee2e98a3091370394161483b82c2226a3fcc66b1211177e2ef87f91076242433688fd089e296a3fcc8bb0bbe20ec484866b0ff2241245dc83b121222ec02b86831076242427e866f0cd623cc48281210bf922ee33688fc8bbf177c47b88f913ba1f4c529890113e22c542f78ad311f220ec48485010a0622ec47e4ad395a62c5647c85df11ee27743e98a87120e2b8c4804ad395a623f447f883b121217bc28988bb95de30ac13f827711752b4e41d8acd8cda242254dc5c707a2106245dc5e714b5177e54d88fb159a177c47f883b121219b447e827f185622ec0b1851309f12b3654d88fb0bbe23fc41d89090cda23f42898acd0cd624142f38277185622ec56949f98d8e19522f6c1210615177e4ee87d1149e20ec4848331157e19b447e85290d3619bc335860511e6241458689f90bce17b434285df061527e613b830313f230aa586c0570d061a2457fc22f0bcd2a6e57f8b0d09b6230c57f84d713ba1f644eb8907185605ac0b384d514a20f84201842912062a6c302859f0b7a240254dc907153623fc55f883b12122774198866b120a1f7437285f70caa19643648281189a23d257fcb0d185605ac57f4b0d84ee09fc41d89090cd6241456685e6961716f44814aff82ce133a57cc5d508752bce30389048fd717543f54a9b85ce0b5c47a835711e1299616b88f093bb2a6c4ee8903107629944844aef82d62b4e0b184f8917705ac45d4a9b95362b3641d89090bee296a4eecabf13ba241a54dc907157e198433285bb15a62b3448385b10b5e09ec2458c2b15de0d5c54d8bcc95df20ec484890711e226941a888be95db1b343744ad3920e2afc33286610b76195432c8397134a2f344788a9b159b240c4eecb29120120ee41d89dd0aa223f456b883b13ba124c35189ee93bb20ec0b58c2b04ee1a8c56689dd12092b3641d816b18560d94576483b920e282c56988f1159a26945008907171a240c48085bd157e198c3e88ab913821f644eb8a0b15a623c4198888910062124302827f0b3e30ac1f0816709aa23ec519883a95a70dac1b48c2a959f151c5044abf957e24243588ad3159e1a9413f861514162414615836715db19cc4794acf95a62b3c4838abf12122b4c0b586b111ea1ae447f8a790a7a30ac47e874b0cea23ca569cabf12121ac45694aeb8baa197a573c2bb05860b140618b4695af19c44824287850e196a569c6a90d4e) (ReplayFast.packedGroup 6 0x1ccc0dc4137805204dc5bf4c6598ca198a36eccbf134625dc48f89490dba234a65fccbf0fa233d265fcab9197e19bc4bc8d3192422cfc46a4cbf997e242a697c5e504f217aa462c2cd05c62312696c66f125d34ae337893081d7078c15d82c305de03aa694c63103ca16e2693c6af09ea12540bc48678baa0f6a323c9d10c8e0f743ea806509ea13f461e85e517d6219a692c923067e242a691c2330bcd340e11685ea824b046c0928d0300d1101616182bb080a00e2681cbfd00fd33f6492892915c224c2323c6471a0d295e33789348d4724bc45185968c8f01744e886ef193e1f542a985511a0513de006812a89a720a4161430386ca1544008409d92320b34480405d9a460eec351809d0d12017415ac22f0bd50176351809d0d120c9c28c851308e60f7c2ea85cf085e10b467f8d2307720eec00b83c109ee01741a78d170022126c0df84ff0606191a02ec32714ae16ec67e84d306e2005c00a8361032602fc15a82f900b933f613b827106be31ec12d86b1034e33f44ca89a3133e23b44cd891f116e252267eccfd19ed191e323825b18f6190424ec49d0021295e1b2836700221544310849c89ef05ac52b44d389ee0dc40b3816b09a513de1b084cd0a96003c27b4d2393a20272690c30309fd347e0b388289a3b0b5461a4d1b97ea24da28ac51500d134560438d149a332fd45bf892698f709fc63d4d1581120dca52bc08702c605e427f46a3813a1f5467f89d1002a345427f86a302d61a2452b801106de126c68bc2931a01295e13f82710cf6196a4f9c96316fe26523d8c7b113e6295c3ec8661096e25a2351c16b0d421a8c2a88c7b002134560a081630255275611789d4814f0b4c331409d813a029c3ea85eb060613f2689c27f0bc92bce4fb8af309e93446006849301d933c63f080190fbe1f3c60787a8997f24a459f88c6856b042c15a8110995f19ac4a34b9381120db2579c1790776020a451c8a311e5204657989028ca32484166890889ef152c008842b801a2002075c0a901d507d6215846d0965029e04e87d509ea332c35086b10a4232fc27b81f50d9218f432886c706e220441d8801109fa152c18182ff0242029c0c985df17260f5c2ea8069037e096a5c9c42306620f042dd83df09be115c6788b931a1a1f443308caf133e343e4ac89770c0e2e2a686cab91a1719ac668c95719a226625c9c8371296268c4bc899d12b60b746368b9299e316ec2e885b900960ae408587b70cd6255c4758967132633b603088d090231f541ed842d09fa04a44008810999733b43454cbf813a1f5427b842303ea0cc4044827f04f60d3c1b2835f09fa13d409482ff01020ec434585df0b7226a4151c6b10a42108c1e085bb0d8e158442780c30546134421683df08ae3364636c6630fa61f643e887db150e2a443c08a4f0f4e31b44dd8cf10d3619ac65f8967128e164c0db8c3f90621f124ddc031132e25ac4d0898f1296297c3c88835035e1bc436880a1005126a64d4891f058e25224d4c9a51351213e427866b133e30fc48e484f934630fc490409d8faa13dc67f809d13760dbc665884f09ea126c684c6c91a020e3434549bb8faa13dc4dd8d0389fa213e008800d109e0f72680c6c90cb5027604287d509fa13d404e8d0104e209fc67f83c11a05341e683866f0cd624ca683c9371a0b19cc4d04d038b76196c2ea86b10bbe2fd449789351146297a04ec08506b61a843458b75027e02741ee4d0187b60f7c00a884e99ff10ac23683de99fb297c659442388460ee41ed4cfb8966196a67bca5f132d337e11881a499af0d941b3800e83eb335c0fa801707ba1f541ed806709ea05ac0078231063e337c0d24cf5921a198a678c7d30fa22a1c5278597197e1a6a677c2ff0d1533b617f84fc99d723bc584894a99d324d44938af7118d339e13f82770bcd335e00b8cd707b9338e366865a99bf17540e14cd99982268a66bc06508ce335c27bc16b02c613da66bc013025613f266ac36b06d2003a668cae112e907d60fa80870026005c1ee80650256332e3ea84fc998706d44754cc18cd6267a65fc9930c0e2642658cbcd0cd132be330899a83eb005c1e085bb07ba1f541ed806708da173c2ea81f48f6f32bc48441f593b6022427e84f5060614842a8849b03ea070c0d241f5866207140fa834d052e196c35885df195e32c43db8cb38cd6264a3dbc7b70c0e23ac587899e9963266c4748b0f132132be4d188ef161e265a656c9770a522632655c32900d132a616282cd057e218a4e9c9d3055532360348c7788922012635c5bd0b42292c3314a8d85c62a3262bc1cd0c161682614c00f18ed29863668c6a945f0a243bfc355075902de14a80b688331a2c03389a312b6265c1e885c71212140424f84b3091a122c0fe877f0fa610645308667145e2672530c5c70cce30541f582e3124225e446a80df09a928be34582c5134629844778a2f184b252c16e890894c3268c1708908945f11bc14a85d1075e2eb42c284b283571a2419585190a2620f41a68127074e0eac176819082a7073c3ec89d70b4212143e889c103560abc155826b07ea054c517489b8aaa155c431481d899a133c20580dd10511a762018c288997155c2aa82a8880b036417c41eb82ca0c34120824f047503960728555080a1a8434e87ad03de0b0c40e84cb03d51a7e1b4873e880b)) (q (ReplayFast.packedGroup 6 0x1dc625884d70b0d010602a882d0ee201023eacaef063d1f0633789268f63036401c442989aa10a426747ab91ee0b3448747a991f20b344884799834e288a252c6db0f0e12923b5c2e105d2230a252c41d083e116425243479336267c4768907123e24d41648a4d039e0d1c4ff46478c8e268a3a4c55114111cfe18384ef0ddd1c8e310865a8df7339c0b5851487f70fec1df46dd889610c62c684310b1519063308585950a1f4228ac00d0f5512762258bf688e70b0c3f3446799ce2ee2225c5110a290f7e67383de885b10f426a43df8c321cb21ecc01110522b220d4c34f19b506760d481c90339089e225801083eb1f9c3d487e31a3a1e62085c011024e13fa00cc01908e601742e783de80bb07d402e86ef0faa006423983dd03ea13fc00a8519044e04ac0ac80850a260f641ef842d099a20ec34480170a0201741e085bb0baa341c5af89b11396190412783ab0216123468c8d32844f1f5400c847307ba07d427f81270d120ad419382fb0a260f7c67f83d90a0201741e085bb0baa089c182824b093a06ac1d382c508ce2afc10285851a8e2672102c8791172266c476820513291616359882312c1119e3d8846713e62dfc1d88596893b12343db87b10e7e119a1ddc66b0775119e4cd88ed132a2c6448342278c7a089c182442f90d630321ebc58507550f3e4cf8b7f12cd089e113849c877714a44ba41bf864208bc5d381bf05260c8412d430986420c22143c6df075629241d341f583ea006434483cf09de01741eb41f58032144c34483bb0aa2154c35d81f50022188c14343d7844a341a102c205123d0f3e1dd8017002a0064276852108e601744d889cb0df634bc15183b90022154c0b4815f079e2d1c127824b02172d1c03185bb16be184c1d583df017e1234216842f0baa042c0f982c30db90f3e11786888777274400c422b84560c321dcc54b0a9e0042151c53b0a7e0042089c30504da0e9a075c95711d624146768966803300641dd84f500320eec00a80eb09fa30f410883cf0d161aec68340eb80320ee41dd805d09fa30f4090821119fe03ac358868b064e0c9403483d70226123423385d10545119e24685bb08ce175a246c46d1346252435b898c88db11b435a86b3128111b64c786b91295119e35885210a7614e4008828b0cb61814233899b12b22e2c4bb44678ed62cb435a8939127a303c4a240eb80320eec61e805d01d6044e2a88c9f002103ae00c872300ce0eec67f8211187a0ee400b805d01d6174408984670c3e16e4137867d0cb5119e192867d08cd0ec647c81b511bd0a8e363848c82271a2c31e8cf90b7103ae00c83bb09fa084461e83b100ba0f042dd872308ae11b41eb85d702260c3c19282a3002203ac2b08cd90f8232743fe80c30cc21f6c541874912d6242457b88d48f8314844d386630fa61f6c54387a70f8222f441b887d134225ac4cb89091296263c67b88350f2206bc37a8c5f18c91f064d3866b120a20bc4a3891d067e31b442740eb8516148436385390cb603ac3028cd9134e198c3e88ab919a219ac3b5c95b133a1dac4bc42a38a42152c29d82a3133e268c687899a85471f044ad899d0136263a089c0190e460f5c22b80670776084427e8113187a005c02e868b060a08ec0448cd90d8e158436485d70b760a8c10787fd018619843ed8a830e9225ac484894b131e223c46a47498cd624144b389471316223c46842a38d8e1b2429083b1078216ec4d386630fa61f6c3ee8a870f4e0a8c33588bd106e21f44b589971212252c4c78cf7137620d43c881af0dea0fdc36b42a38d9224144d08947123a0cfc151472380320eec10883c10b760f7c2ea87488c8f247c19f8948891b119c30f865b04de16e2233c011052e0f6e246849b0cb5084661e87231a5e004200cc2110c8e00640bc846717dd084600c868b07ba119c5af417989fa0c042f540198c8e00640bc86b104222fb461e868b064e0c941ed8cff0baa070c6a0808909360a5c32d417990ce05e23e0c6611a1a1f420bcc179078216ec3a4c7b719821cfe3358993120a2c3c47542118c8e006402e8d5104560c9c18241df83be0aec10881a482f3191c0bc81270032017439f8551193e003a39fc05d1a4d00663238af317da03b43ef80190cd61f8200cc64700ba2bcc5f680ed0f9213f40908083006e00e461e85210a9a14f400c86bb0d161cfc187832507b61fbc05f87e70e92064c21687c09aa313d427c8467024201a26a7c91d067e251a6a6c03900760b1416682c10fcd352e24b849b0b7135263a487e69a8f22f443e899711de242410289209a8b1f8c3e487a1161e1e623c9c6cd0f25350e4a2833f12351f0608587c09a83003c66f887f04de196a0f4c00f03d2337a45bc96511be24ec4b388b71221337e66f800e9a7f267c4a3891d067e1c9269ec851112224bc46d8931040a242a69dc1ef057528460e78a10813725ac33087d115721f643c0897916fe0fac04d4d3994962aca678c00f001a33c269bc2a910520b023c4c99d12d6256c4bc84bb150a1e2269ac0a90071303660689369a6732b44d1414b829601a2391c44f0e45002601c803b00111bee22786fa99eb113c29d84f482f313e427e855102f11d7e3af89b2929b25944ae8ae11299047e031811f010208e2674c0b90051229e45388a8997f0e9c1d582f10fad1cce67488f28373) (q (ReplayFast.packedGroup 6 0x175428986c70a221a2c40481bd09f204fc034824f08d618fc30c858d02b213da581c5210cc21f4c5298a870bb22a940de866f124a249c44883d1162627c4571813715ff118c102c2470f8906f62fb810b13a20c9c148822f037a081452e87ee883f025404788a107d6107a058c8f705ba1eac49c834d01610ede1f283b68a2312bc2884a69845e29740de87e2949b112c4c6c58d027613e21dfc809077e003a46ec01718cd0efe30c8d22845b11441df8b03100906f60de822d04b51eee01f84208eb70bc40c683ae8eab11244ed410b88a220241ef810a8dcf0194646420584b629740d381bd16261f3a02fc05f040a17dc6604647824213e2102c05f040a33022f4c3250d16173634482930355162641a856f0daa11f43c2857287f7144c36384b10b1a1a2c2c3814509ba13e4093818e840b175c00c8b1900be081436486df0d162024344876d1499081602f8a570bae017c1fd80191632105417d89070b1217344c68205149205ac1af88090a29173629f853b11b9162602f85d700322c6448382fb07f61054218898d040a17a4524420591da313c4ca81b5129225a44cd88b91066247c3238205039e1eec41c83d30c1a1d543ad8a910f4e0a8437384b50b110fee29084311a66173400c8b1907f61b2436f868b17ea1a24526c1bf12690fee29084311a6600641fd8a3d17ea24d251ec9d1064e08bc52e87e3174e2ff42f4830b024e07fa516c815192e1f8a2f4c36106be145422786171a4217a246ec3df0a2906fe40b81be90d718341f9859e902f0d3c1a885148b9b185c25483ff14d115ce4d984a302e215ca1fdc45107f50a8e479874f11b502c61908bde811b0244049838680bf21ac2ec85bb00be22c441588e91322259404689890cc21f4c5298a9117a6240c0da82e10e9e2e041248866811b17dc28986c70d16240c1878c7080bf02c443585d7082a16ec2fb80191632017c41388ad12c60a8c4c3866f125e02341e2cbef0bee1a2c31e8bdf10122d7c23389ff15de348c2288d110f41023633087db0f4e1f644eb87d314a614045bf856f08b2173404642a38bee006458c85130d8e12c4218868b0a7e14ec36f8a2d0c322fac151800f0f41017e2fb8019163216ec51e805f11be239433087d314a619bc5e988db11ae0f1446e86df17be202423383510fff00342e043c58cc21f6c3d387d315222a1c44288450ffe17dc2ec883505ba2ec423887c30bea298c2ca820d013e02cc5ff829f0a020c3c5ef880908ce2bbc2e0405f947a17dc00c8b190bb210542dd866f00be227440b892711f20ec40e682e112761b7c5ef8331069a30d448841cd8e9e0b9458487d3150e2a4414e86e7078a309a02fcb470bee176433087d30fb21f6c5438a531522275c3d38aa517a6229c02f81cd0a0202342b785cd8c1a11f42cf41cd95fe2a945e688f5176206d4433874e811b140434484b90ae215bc11e85cc80bf19843ec89d7039a2a143e98a5317a62a1c55287db0f4e19bc2ec82e500be20d4046833114992c662fb8449095a145c23c4aff8d92320a526c8f314932f7c37e8caa947b17dc2dd85130d8e12c4218868b0a2214fc29d86df19621f643e889d7149e28b4302861917d61ebc34d85a10546003c2e08331039e10143f34a2d8cb6179c1368253052d1efe0a98b1a8e63019463b408d8fa2293c33787dd0dca1a6c4bb860d011902c643585d70a422924058873117ea24c2398c5f713a208bc193880908ce328c18540b18a4202c43988bf511b51cc62fb89d1045e0c9c52e880908ce0c2c09385c0816316ec39880b10cc51cc629082e10bbe2fd43df88f2816316ec3ec89d7039a2a143e98a870a4210c42ec80b1113a2584296852f13661cc45fa88f90762249c3a78c2713a2118411e85f48f7f1bf44e841b38fb61e9c3e98a8702ee28f42bb845914c502c63ec873d0b7629342dd87d913ae073454287d3150e14842188415016208f40d98c2707961efc294852d0a5e1c0451683f516311efe5fa89d1125902c62dd87d913ae2a143e98a87154a148421885f7082a02c45fa88ff125a1efc4e8860515fd2d1e3378c848a2317e400c85109363128c2bb40b18fb2275c0e68a850fa62a1c5528a530a5214b429780b113621c020e6c1cd0c1e168258cc6930b3d25de3ee86e50fa62a1c4bb4af388c6164a36ec06903161b72564c22f00d114462fc84490a2211e2542c0350066168a526c88905c2316a524c52110d627fc5fa892e93ff17dc4e8822f064e272c52e87a1174e20241ef830b02c6003a4e8c68917ed10c62fb85130d8e12c434584310b0e051426e84f909ea056422486df031d26ee2248478936328b40e4405d8b760f045ac805c811b1b540468bf9136525de16783b4816314bc05841c9800607241fa85a290d716ec33588b510ea20bc4c98999120a23ac3a781b505c217bc33187d3150e2a442cb846112ce017c4a386c910ce08f45f3868912660c94345486785c217d43e1847101760a823dfc1b505c2198c3e98a870b2e0f2c3ec89d715221d3c6258bb110cd017e0da82e10cc61f4c54385970e9e11843ec89d70e7a017c3ee86e5152221ac30687bf06860b3c61f47bf85c216a43df8bb10be921ae0da82e10cc61f4c543859707961f644eb8a910e9e312c37388679766317c15042a581760c6c152484f89ba20b60ac813b031d) (ReplayFast.packedGroup 6 0xa405984f50da210fc1db41fd9212265c47787b7036a32ea0e4c9a3134216ec33187d3150e265c2f889090f221f6c3d387d913ae1cf45488a5310fa20dc45e81fd184207220bcc6c702f1084e02389a11296265c4ce89a310fa20dc45e85bb0a021a24289896b047a263c24686610fa61f643ed8a8715221cf44eb87a70be224246128bff03fa07264ad85d511de1edc0da8c570796042c15286f10daa00ac3b986d10f0a15cc29581c8821718242cf84830b1102c62fb80b102161a2402f84f10252340c3f041a58b76242461286630fa6294c54889f1053a256c0da85d511dd02c64fb85790fc208dc5d3830b02c604842fe83be80bf08bc1854047808e017c0d280b104261ac4246853b0a7e145452b82158a262fbc34284af003231ec23c84f3061a09e4136865a834b02c402381a504270c9452b41a58162011c02f848d034a295a0eec431042506964ca89070a26252418785bb064e2fbc19489f70d0a18dc00384f512d20fec3f1830105fe049c22085d712b2003c0ee81df034a0f4448f81a70b2e1d3408140b1808e017c3588215016209dc0608cc084ef16ec28b86890a32144c27684ef0d060a4c1ed827705ee138c28a839b068e175414384b318f5138e0b58bf2873714541aa83ab074e0bb413342f79a5e1bec5f9851484ef205c18340b1808e02c452b41bf8d16191c38d40b1808e017c3588215198217dc060880913a202c428b81be82f3144c345864902f21c6a10ac6b1091a144c34585f70f85063e13b830682f3144c4c6404780be1acc0238b46818317dc40487310d1613f461e81791a5e0cb427b40478dce14840c7805f0d6216ec29c853b0a7e18fc3f28abf0a221e4c18786df065a1a14257801908f2111402385d719e20a5463d865b0f5e2aac060818d0736012446287990429030614a8a61075a0bc427140478a7212bc00c8479088a21bc279830f0a7e14ec29085bb0baa070c02380c112c6237c1d882e11445030653084dd0baa12bc00c8479088a0c3c2dd857d0cb6193c1d680c10f5e0bdc57389708afb0c3c146838d07320034007884b18a234dc6a440c1895e006423c84450b76196c327863310fe030404040478afa063402340c194c20eb416280c10cce02ac3e987d101862a4455c84c5108623823c9c05f0d62063c31f85110dce14e4345864b0c921c6c0c58591075e0eac3c982f70bae1d6c27142f78baa137417b4793869a341a288c5110bee320a31fc18f00be1f0c58d863e8dcf017c35986e7168d1cc62fb844919051b9e0c7805f0d621b9c36ec4f909ea1f9436e8731087a1a2c19286df065a20ec25784d50f251b763f282130dba180434583251a0d1f96301832b0d151b9e0c7805f0d621b9c10987c38cd62cb2398c649149a1c6a109c5110bee01a4109868a8dcf1ac4301868b064e18fe3378b208863180c345832700c613e441d824f0af210c440485e7081e18fc30c84d50b1a161c27b818309c5193e257801908f2338c63d84410c65084e09f84f8831f017c359818e837b00443f2418f8a262d1a080c213182902a654680b9158a1f4a02fc0a9198202a402f8101196617542dd86610a421f440de87db0f4e2ae43e98a870cd62a9445a896719a22c4c5718539048e063a080c0a9196602a40808d068beb19ac4cc43c599d200fa0c7c98b17ba17d40fe87c30a1611c2080c5bb00be1754054864f0baa16ec0de81010cc219ac3e98a87154a22d44c5896716262b8c12383c50a1614243e241018d8e191c38d84f90d16049c187832517de0bfc257858d0b0e05bc0c78101041e269c3358d3e8c9f14043308cb3078b1f4c52981bd0cd627c44b343b98dd61eea0dec66b12ad02a605481bd14ae17dc00c822d077211244dd80ed0c9e18fc6658a2c877317dc5f78bdf10121bea0dec05f0152295c058ca6913a102a6054805f037a02c469685f7003208b41e2806500ce26ec31f8c8c845b1a2427682b4816317542dd89ff01622554695882b116217642dd8b1b131219843e987db150e294c3d3896517ba2d62058c5d90baa07e42dd80b10cde202c4488925124e19841e88b130fa604dc5bf8a8715fe2b8a058c5bb13fe17dc00c8b1b0cc21f4c3ec87d10fb61f745438a531522275c5278ab90f4e1b9454288a7016225342a783bf045a1b9c30c8beb07721fba116c065089208b407687ee8dcf179422887ef1a2208d45f78a5c81632c6c5a385bb154a17dc2ec8bd316b202c434d83310dce18f4345817908922922058c6050c1a183c39885f7149217940b5844f08a20efc2598d0901612d664f88ae31436142c10240b182d623dc05887cf12722ec44188d110daa0d7c3a189b3121e0a1457d46e794921bf43734b1b8bee1b1c2888b0397de1a2a4ffc5f70a021a2427686610fa6294c15a8b02837b02a402f89ff0b7617542ec8b090cc21f4c3ed8a870f4e2a94453866f168e06f4492892707a22b8c5898bdd163506f62ea81bc960719bc51ec92513e2249a054c5f70a422c0c0548cad0a261b1c28885790d161b7c51e8a5681532c0c29085f700be17545ac857909f213d4224843d16be18f409283bf0fc602a426a4b5f89ea112427c85790bee1a2c36f813f09aa28f441d4b598a421a2452b8a69852217dc085832714d12c0e02f8b030a4227fe4ff8d2c960716ec2ea8b02963704dc1024b098bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc1b38749050e1a92111c9931332262c4b3895712ea33441f583d11536159c1e741bf8a9a06fc11142278be60ed20d5c01508a9009e00c800703be009c29e8513044d009e003801904ee10542ea823d0a4215342dd86610fa62a4414c8bcd0cc21f6c3d388a70fa22ae43ec89d70fa62a44543892f101621444988933124624b449489270356236c47986a3106a17c451985f318ae009c25a821285330a643398992853319cc482894711d606d4580423d800e077c5058277037e00641138689047a17542dd86610fa62a4435286ef0c0a188c19882990ce624144a388eb108e264a14ccbcd0cc21f7437287d115721f644eb87d314a6202c4288931112224cc491892d12522d1449388db11e604cc0a68a3318ae312c60041bf837e10a43a486ef0c46347a13bc00703be16ec33087d11572006411182770a4233443398cfc850f18143118417001e00340088c5115661f3a13bc00703be16ec33087d314a60064113850104ed089e3a486a50dde18d4311868b16ea13d4577822708a909de13b86731326259c4f8895684ef28f449742238a9a06fc3a486ef0c46088c1ec424f8c4608ce1b486a6844715340b3816309fe10a421640198bee006210ac18b0b19077617883ac83570a8c4974019835600642ea80070c2a077c0ee87490d4a1a9c2a983bf042a1a2c2f3824f166508563448517052233ea0eec0070a7a144c0ee42118c2a1a920fec4510421077e35d8006835700642ea800713ce1aec30a85bb06ca0d9c1df86610fa22ae40e44019800e175c00c81fd0c2a1b0c0d583bf042a237419787490d4e0cc41ad81de842b185436181ab077e31a4254832f0d4e0cc41ad801103bd07f61c980068033001c30a85bb19621f4c54881fd00321a244f385e715de0efc59940198b7632c43e98a9103fa175c00c80070d762c643448b0283fb001c30a806317fa07f435d87490d4a1a9c2a9821509da1a2c127846a842b344c6158011082600345a28be3108e1e820fec9d5000d077e00681f483930d9c0df86a50e921484181800d18a2105c57087ce837f153435241ab86ba154c35541a586ce335c008800d0fdd0676059820c830f053c0bd40a98bfa146425080a8824b16541068592823f23cc17188c6820309d40d181f6815304842f085ec8137251416e890280bb01543cf850c808f0b3415640078b76011c4ce89a3132e001c290805d0baa256c04d82950d9225ac48481010a72152c2a78c29020624dc08f87d30cce2a3416280a90ca1047e4c7895b106e22f45438ae30bde047c22b85f10966268430c8d00823f2a1c529867316b1040e192834f197e0c1a080c95b12d60f444ce89790f122b843ca8705150e1f6c50d82990ccd026e023894b00ba17544ad81f9000e14844cb899d134621f441b88bd0b7625ac1e8809b131e123458986610fa61f643ed8a870f021e9c571883517ba091c37886f50dda24240d78029016602e4645409b8a4214e461289790b0a199a02ec047132e26744d1887d106e22f42dd85d711de105402e86c912d6047c484405d808e268c00385d70136123468d80471296268c00385d70136263c47782e50b761234331896b132e26743e98a8700ba2a4441b88bd12121edc0da874f08c2040c2ec810110ce0cc44bb4103934623bc2dd82e50cc61f4c54881fd0391040658c8a48813710544778521132e26742dd86c70a7214ec29f84b1121225e461482e10cce1f4c543810115ea252c2f7828d19c631ec4b587af15ce026a080c53b0a7e30a448486c70a262a1c5488af5108e17bc49b82150d1502a61aa8bd911a9001e0238997133a268c00386c912d6040c09285d5052a256c1e881010152030468341538d921a2c1d781870e3502a6484895b052a25ac36485010d121a1c34180a90832235468b82f115be0ebc63d81811852185c6834101921225ac3648325037e14040d581011241049602389a3000e25ac48486c9132e267443e8837117a16ec2eb88ef082a047e0da82e10cce1f4c3e88a8715222bd42cb85ef07a60f2c04d85e9126e0c544e788670446067204dc99711de06d44ce87d3150e165c1e587d913ae21f441b88bd0135040e00386c90a261b72058c3d10151026e49081530ab9001e0238997000e02c404d86b1091a0774683409b808e265c04d8007061e268c4848c7111de16ec61286630fa617544ad8a53150e20dc45e896b1a0e1764584898f034a14245ac40b193461404289848d0349001e04d830f008e252c4d1899d0b760c9c5f783290d1218dc3008909184a27dc00c87e101621ac424684af07f6001c23c85d706020bfc093844103be35043338921034e1f4c548810281632fbc3008329064e18dc34489f70fc21d5400c89a3184a252c4cb896b04ee263c19483270c6e1a244fb87e117de180436384af07f6001c23c895b024e110458981a71a81026e023894b132e268c4ce85bb02f2263c24680b1050e13e427a896b184a346c13b85d50bee15e4404844912b610f434583d1013618f426a85e7024a20ec119811e850f011c2468997134614040d242138de21b542d4878502e226c20d2c96b126e252c4848311034902c60bc848d008e263c4a589a3133a02c41098c2504ef24242dd89971342268c33187d3150e1e44548887d106e22f44b585f10392142c37881fd0baa256c1e88b13035e) (ReplayFast.packedGroup 6 0x6ae07580190c46154435d863d04e2327a0a3c967028719cc49340eb8aa603ac27b8c9e821b19cc4a340eb91ba088c0758369193d03ae46f890d05e6043433980ea821b012c2a684df0aa6154458881930276050c0328147021a13f40d5885a921b24d449788e7924a228c58948df92d224ec493896311f2237c1888c7091bb174431848b397d21b54457ccc70add16de2e985b6912703ec440426784ce0eaa200c1e70801124624884fe911f011410c487f85de01143a64873808a27a217ac2f5042d21be4d489a7120d210e4628a651185124624883bd0e1105f6178817c82570194222807f025520ae4b785a1130d209e4eb85a28c83170c32048258b7a170c4a9481b9652281c53148178522087c12b86588463003c1188cd7060920465208420874b2434332420b851e0e94105825a8c6318c44e447fb83022e423fac17507051f962a8855300211f8e2a88a9886ef0ddc5cb424b849608ea3f0c497093616ba112c225061909ce139826f0b6118de31b896a8f9f08bc2fd85e68f6f1e8c18f880f0b611eb6008800f00711e8e2da87af0b5d1e6624a84910b5d1e260ff878906e103ae07589928f27095c0e0478984e219723c2c3530d511bbe14683550ddd1d7e4178875116a1bfa3aac82710da22b437f4039807a00e426a474d8516078c10e418f831e0c2a39fc65f0caa09cc14b4731838a069c10c472592760b1c47c470989fe22cc27c46fb86be224a163c2c705591a0605c8b16838709540e140ed8d022fbc22480ec807700e401d82be8ddf0eb41d3814503210b2e59f87950f362a4438482ca8dcf09041b846dd855220a45b18862844b089411d46ab87e2167a351c55306ce1aa2343c1710ae90e6e1b28cd706ce00441cd464f86ca0d9c20941a586ca0692324c19d053910b64e08ab9078620e426181d50eed072649a81c9085a19fc339899f0c8f084c64f463f926618b45a2463d8cba287c32b462d86b618b231bcae511a9183e00680110c1d18d60068011001e1f3a307c00f0fdd17b661081248bd313740c1858a8bc313742588b9c895b12b455045c1817612e20e4c935085a06fc0e441b38d7206ca2c4c8290b1116fe3658a9683d705ac0f545a18b7e2aca16dc2ad01a603444e9404385b6010a165c2cb183d123e011848e866f1ae419b41038512040a2c4c2a91951044e1a7811283d702140f545858d9a291a2bec5550f5915ce28587a28abb146432345118a0622ba286c6cd144913de2e78b7a81831b2406042278a92089a277c2eb145d12862de866688d7150c650445f83de2092217c2fb085d116636487e4888314f46644259811228c202bc25900ad10fe17887f4866f0cdc0b88724886702ec28584b887130244049838887f70fec5d88001019e3002218c3410c1e1a6a216c66f134510a62de8bd3176228cc37885a90833182c0eb85a087f716f45e983d997621f1409243c787c20f1a1e7c65f175a12ca168c2d1163d0efe1f0849f08650ede0d38cb685330034008889f053201942348cce876b19ac4c543b192ea2e944c5439b801a1e821a3c27b03ed0ca61e8895a8217003408543239022242218ac92d0d72248a181c00f001a00445a286730fbd0c06505851485ef1ae44a242c98592241a0cec0bb0339099606880b304c90a9633988ea854724b449388f31246223c4634299892a1152143c94705a6247213bc087172508f622f8af282f71c9c0bd42278d8a271a0fac15d02ce043a013c28f07490066003801903ea009c33f822386ca327a013c6bb0d520d941b3802683eb006400381f50dde327c33f41f58032001c49a81f50cfe0724109c5f719cd07d600381bf126a0726339899e837f1aec10841798bfa2022013c7490a2900660038019004e05e44c986c30ce607244974179800e009c0df853d0d8605e428986df19921bbc2578322837f001c01386c3037e07261a983250e7e1a9c31a868a837f001c01386c3037e00643a481c903ea154c02081de83eb1ab4377835d03bf19cc5a241cd8ce624a20e4c5bb0cc21f4455c87d90f021f4c5488a53116a20bc4b3898b044624cc48285d517a623ac3a781b517ce219a020c6c30057188c4394027800e077c0df8027003216ec0fa85210aa2154c29e86610fa61f643e887db1522275c55c87a7114e072420a85d5039a00ac4c888e71286261c4b8890118ae131451980410a021d2c688810b801e00443d0404192c620d4436882713e615c42b7814f08b21d7a015c53d0a4207345e686610fa62a442a98551005614043a58d111856003c00885c1036a1fbc65d8d4480572f3433087db0f4e229c3e88ab90fb2275c3e98a8702161fec0158871120625944a28989082e1e442f8825d0b12130a015cbcd0ff619843ed87a7114e1f4455c87d913ae1cf43e98a53150e2a1402085f1098a12e45bf8a3318460f2c4db85710ade04c40a784a300561e1446b87910da9010649d896111f20ec446f85710ade1e44613817508b20102085c97312ba25bc40d8861127a23842f8883518ae089c0858212839b19843ed87a7114e264c4cc8905105e251c47581b5039907262dd800703be07d433087d115721f644eb85530aa206fc01382870e961a9c00781c883eb009c0ef823d0baa001c377833106ca0d8c1b38749001a003c00881f4847b001c0ef81bf004e16ec33087d913ae)) (q (ReplayFast.packedGroup 6 0xaa410e8219058a0bc40d38c2b16ae212a2adc3590581154e3368c288aa30cc441c4039807231420ddc011001e00343d0841310c614543f78019185214841698ad90fa2293c33581dd138232f43e98a5317a60cfc34d826b0fb61e9c41a87dd0dca2a44543800f002200343b28745005a06ec61587b50de21b543e287110e86164c59a81970e9e076c142819d0c1a2bec60143a1864a0e84345454d867e0ab434d80c30a422efc075453d85a62b6227dc4cd0fc21e8c0b484d089ef1c1c60d80dd18e913b600c8915127e260430a832e8947229400c88bc8923248400c891488ab2e0c41441ff86160c140b181fe885f30342178d248883215c4b64429895e1cfa212c915067e24fa1fac42f055509ce1398a5887670a0c07e42898cd619b44c0425787660fd2105c79908a907060b4839a817f12ec4b540b7808a0bc41448295016e10fc15481810382018c12b824d04aa082c1d781f502ce042405f8b79085216b42128816885310dc32188768383011414a82f1016e10fc0f081c0878f0a543f542a585e20a921cdc55b00321582194c019000d0a260f2828904390c0e29187d30fa21f6c5298ab90f4e12dc5a8856f07820f1a118c20d0975088e0ed87370e761b4c03b852707da130a108ccc5053d05462518978829f05440a782ac83bf2a0456c414392d60ca44cb412b8bf6214c32b4019803214f40958143042102a605484fb0d150776008800d001e1f7a095c14303be077400c853d044629e4008800f0255088e0ef80190a7a1aa428982230022157438d8cef0e11088e00c853d0a26285422041df803214f4354851315dd077600c853d0286188c35241bf94f609fc35241438d820062075c59f1496029a00cc14301d600640df85510aa618bc2fb80c10c2a13b42f241cd859a30543e987d1150e294c5488ab9176210cc5e983f309461bfa0a1c64701d7006435880eb0a9a1a94354827f09221d2426f410d83020772075c0eb00321ac408681430d5a077a0a1c10d01d615442a980410605043600c80eb03920c540a186b90219050e27b898a81d70e6c0a181cd064a15442a980eb04621f9408585150dba183c00681bd18a2105c3b28745005a1f7c3e482cd182a1f4c3ec87d1150e294c54889d7157210cc25184288287006435882230d461d240a186a8844700642a88553044618be28a8c4d03790e6e00c86b10fc61a8c1cd857386a629d21cdc6b10c361a9c0a1c3650c9e145435c81bc82570034384889f001a04ac22a40198286006450543358e4a24420a1c019037e050c00c833509be0e6c248c16702c6124452244df801a1eb21cdc01914190c065298a910c9212da0a1c019037e050a152c7eb087e067c0fb41738dea1bc436b817301a231fa14cc69f128d050e19a801902861afc0e681df8d4a1aa41ae8a0b0531073635f87848287050c19a8019039a2834505836b19aa2e8400687de839b050c00c8a0b00320cd43178a0d06d6077a0d2c24d0475050e19a80190286072435d86a30601050e15280190286259c4178875116a262c4ba8947123a0a1c4cc8665120a1f4c3e88a8714a62a444e08ab908660fcc0d289330f1622ac4c981d707f506964b389050cca1f4c529843315222a1c4cc88b5105e1a3427382fb07362f4c5d886770de1050e19a80190286073435d86a3141631420a1c2a5034a050c339890a8287050c27b84df134e19943e987d90fa22a1c5298a9113ae2ae45368731094619cc44888f30d3e20c4214892e834b0cd400c81a50d761a8c5058862834b269c00c8335054a06940a189b70cca1f4455c87310ae616f41cdca0d14160e6a2b9c6650fa22ae41f984a30fa6294c53687d913ae2a1c20c872f112a26cc47a857312851cbe33287d115720fcc3e98a5314da1f7437289c10fb2275c39786ab141a0cc404682da8e5f181450041a58d761a8c5058416828700640a18a0d141606921f9c3f30e5d1e365e9878d0be11cc601a8031098e21820b9c5a90da203440b9472f8a4e130a33fc3d1005115ce2f8879108661b52251c52b19b910b62198428866b00643118a00854b2e3400cc0190aa2154c15284170cfe003c3f2800d0eca1d1401681bd10520aa42a68c510c1e148421682a70dba2d1461583351476104a19ac57315ba0b7418887d30fa21f6c3ee833715ee294c5488ab90f4e1b9414f84c5098602cc1f9872f01aa0cd438987b5116510b62a885530c1e1534628800f0fca00343b28745005a14844318c2b059a19943e987d90fa22a1c5298a9113ae2ae421984c501a2034c08585bd17a610a41ec42a58032154c2a881ab8c360ce20a3c0310e5d00663238041003103ae35f835b064a0c1413c86a68033153407580190356088c0e4814712ba24a449e89730c461aec11988fb134e244c188866506662bdc3e987d11a3a233454889c1054a0114580883905161cc20a3c0eb04460724311825d0a421aec11989a70cca1f440a38ab9105e22d44a389991266241448e84c50666034421641478a4203ac11181c90d76051c0d584150aa615443e987d10fb61e9c45384df09ee128c34fc6731245128e55c84c307e20fcc26280c318aa294c53689c1150e097425188f316761a7c47844a3906a19cc251892e89ef19cc49644df8ce624c2251c5bd0be21e4402a86d50f0e26cc251868685e720944aa85c71321) (ReplayFast.packedGroup 6 0x195219cc3390522174430985f70ea2179c2f286550d1613842328bee867317443098bc285fb0c841a883aa85eb1ac44d186130ba217dc2f385e50caa04ac374846508da1d443458bef09c231ba0bec18d09ba05f216ac1e70ba231ba13bc9790c6e278469842518c3e187400342498d961b7c1d442438c3a1b0c59383930926352c1288a12845b223c17a42198c36306a0eec4dd008a08620dfc66f0cea06f64a58019127d06ee1b4836b0802001a0cac04517c2037c4f1815f032906ae2e386608077226c2ab85550075052e0188033055e213209ac2f114e5042e3168107800e151c31540cb9116221c3d980a986d6001a045c277006f1a9c24d86a8805b150c0df4007802230a400381ab082d0046335800b03b9003e150829d026a0924679400d9702165452f82a1026a0924121400b800e105c309800b000f0044006800f00761f9c15480070662134a003c011001a003c01d87e70a2a00dc3ff803908260b942e2802d18521ad433487d1149e166c414866b03ba19b4337876f0ef2001c628841b09be2004290869b0c0a17dc11685e5089213cc17c8bef0616041c082822f0295001e28a80370ffe00e420982e50b8a00b461486b50cd21f4455c87d913ae001c57086931565001e0078011001a12fc01b87ff0a2a17140168c290072104c17286b50cd219bc3bc866d0ede1f44527866b03ba18d400381bd073614a434d86050f9e2742003c59b005a00340078011185219b43b780070cde1de401b80390cd6077428985f70d8e12c434583270e7d00ee28a80370ffe00e420982e50b8a00b461486b50cd21f444e081cf197900e60168c29006e1ffc28a85c518560b8433387d90fa2275c4e0803910c62d5434a89e4807300340078011005a30a441482a90cde1de41a682c2805b00dc3ff85150b8a00e4333802d0fa500e601b87ff0a2a20a4008800f055200341728039082500b65438011001e00343d0851500321dec01b87ff0b8a1d943a2802d0fde30ac1708667036a1f646138a1b0cea275c1e587790f7e1b7201cc2c505aa156c3f340378022003400780390ef200dc61480190cea1dea01cc037185200643bd80110ce2077400c86bb0bee185435385e70bca0bf422984690d1500de0dd803b0fa2293c01c81bd00121a344148011001e0aa400686c70672022c08586050c6619bc01b80cb0ef21484336876f0a2602a2085c039037a00ec3ee86e50a2a002420986b50d1a022c33581dd0bee30ac16e810a837700ec3ee86e50fa2293c01c81bd0a2a002420986b50d1a0a9c169833f06e2022c33581dd0bee032c302810b96a61b1c28980070d16195c1878ca681970044007800d0cde00dc3bc85210cda1dbc37e849c8117003c008800d007a0aa4045866b03b900ee28a800908261ad406540398a2a002420986b501961f444e0810b0d2a0024209851500760b4c15582a70cd60774006800f002219b43b783dd15721ad401e82a90116105c2ce81bb098600e201dc66b03ba003400780110cda1dbc08586950a2a1a3400484130d6a0f743ee86e50fb61e9c302803d05521f9c2dc80070bee00ec16282ef109605dc1c38ac30ae90ce651f87e6821700241ee851508261ad401b87ed1502032e5f885150012104c35a88290022003c154800d0fce0afc5918514806f145420986b51052004400782a9001a1a6c198833f08e5002e19c841680131454008800f001a30ac00582cd00121f9a005c011001a003c0058c29019619bc3bc876f007a0aa4085842b03ba022c01b81bd0a2a002c61486b30cca1f4452787d315220044007800d000e14c434d852113a20a3c264453186622924060c517018113262b087ee8857002c3358c2887bb148429484df18a1042e0058c29001e0044006803d0552181408581dd0c0e30b420b410b801630a4008800d001e032c33787790ede181458680c08013002c6148011001e0034004834d0cde1de2065c553001700dc28a800f0022003401e82a900160f7420b85bd0215002e41482a90016218c28a80cb0cce0b3461540cb855200dc0078011001a00f4065841707bb0a5451c86c30ba2186c31e40cb806e10ac42580cb0c6a17541ee442b8fa6294c00c877b037a003c008800d0fde2f5c61543dd8b3620a4154800b052a0a92065c7d314a600643bd8037037a003c008800d0fde140c25b83d1021500de08580cb18a216b420b80370c6a1454008800f001a0f7426c884b0fde0f4410e8c2a87bb032c6288011001e10aa10ecad1151900de0078011001a00f401b84d7043312c457c40cb9856032c2e884170022003c00685150baa18d41f585bb052a0f7461480190ef620a4154800b10c61b1416686670fa22ae433a8b070ef2212c192875a81970a541ee8c2910520aa400588630d8a14540078011001a00f401b821d04320bc4615884b019614c431a84c9146e105a298c4b10f26197a264cb7316862a321eec5150022003c006803705520f7431a85ad082e170c1f582950a62087416282eb05e2199c615886310961f643e880cb13ae270455c80470b3e1a64264453187ba18d428a85ad082e170c194877b0a621c143ed86670b1216fa2d6c00f0022003401e82a918f90f760078011001a00f401b82950d9a12c42ea843707ba197a23ac2950baa2ea21eec47507b9022e2e8808a8ac30044007800d006e))) (q (q (ReplayFast.packedGroup 6 0x2dfc180820d061e2cd42f786c70d1506c611e81b08ac316ec2de85c71262249436385f71575084605d821087f719bc49783fb09ae136449288c70b8e0f4467443fb9796144c27c83fb107604ec363858a87f72a245e5437183ce0b0a004c2950962175423a865f0c061c6c39482150316126c27183ab04fe0022197c6150e5614c431f41f98a9e2d12005c92d1216249c497893511e6002c46d88a30b920b8433387d314a62f4c21981f90d620c5435989370032093c1ac8a050afa15820fcc2e10b92199c3e98b351522202c4488b8f0f8a17645ea813d8032341a005c927125a24d4479892f001624dc00c86bb1256140c09e81f912460c5456c8b4b0fa602e452988c713e2249430f85d5008a0c0c49441f9849e0cbc1758359140a188415e8169001104f6479811f05ba248c1978a95185e04f2005c92d126a23cc49786b303f2047c16e8923052a32044988b290cda1f444958ab90652002c1b887fd125107e649a892d0d6619943e88ab903f20bac3648295190219b44958329001624a41b887fd057a0e9c1d680e7065a06421b8c6c906aa0d5c3358007126617dc5d6400b8cda24ac1758ba50cd6030c49986cf057a17dc1ab8809001507e649a8927125a1acc33287db15061f4c5488a5303f223cc497880b1122248c1b8892907f60bbc4638c0700850fee49a89270d6619943e88ab9174a030c29487d314a623cc4978433149e1f644eb8a91150e22444288a6f126216f4519866b08620fea1b8c7d314a624d449686b30d1a249c479892f0c3e171c1e884b719d2140428188c712560bbc06f87fd057e0dc43ea461f92461f6c54187d31522294c0fc892d101622444928043118e184617784db032915f62be84f28bf702cc15041078d7a041c44585eb82ba1aa2045cb8d0ba229d404585fa879316542c981af0791153626c8be087670ecc25c43fb90420fea1fac6b50a9904b615383f481cb0a9c072411d8c262012032c11d00c9048e0918064825304a4032409f813e019200ac0150259004e009812c8a6714cc66e44538bd623c2083c88b06d6041a225c44b08a5183e5be86648693189429883fc80e70d24135869a80e301c403986108bf705ac3db45f99312305c4c745ed84a216ca2f5c8f5067e24222e6c0db14dd16fe20485ae8b6b251c335894a8b5b1fe4482436786ce001a2cec289134219c44c245838aaa28222b0c92b124e231c5eb88f28a8f29e405485468abb160c264455b8a361b7a2abc28d1a01154e03380630a3e11622a8c087010a18ca2a4ca790a8e093c05440ab815601922a3cc9f02ba2832298c6a702d61a9226fc35d075512760a08306880f2f54499867513010926354835d000d07f60c686cd075d07ce04286ee83db0a341ad83ac81b30d745678006814b0b1446b88d9179a0b8c460824911ca029424e86b301be23bc2ad8b690082132a052c1fd11c6029433a88da814b2f3446c834d199a092447288d9179a0d3416288d705c623045ec88e103fa238c06c80a51a762a5454e82bb000e094406181ed1892353438284070fb62d6c2d740a583fa238c0f980a5046e137a052c8d903fa0b1405241f3846a137a052c8e303e6029429841fd91ae0b8c4608bcd11b20b1400c8bf511b60d340fe80d981b20af20fec01911b22f3446b8bf511b60d342a385491912048438d81fd11d6006433588ee873f19641cf86548a9300645e68bf5064a236a2a3c01911b22f345fa88db0d9217320fecba703fa3532279c6bf16d22a5411286a68493235c1718bcd11b20b1436688c1031a0924264c4f30ea109260c684c90492001c255858d0a76151c47185318cda23ba279c32b1559137e33888ea89a71a2c1c683da849306341ab82490a3612bc4f5858c89930a343bf449d91ca1acc4778b6906b20cbc31081c1057912560c6847389ba164221ac6cb0d150dde47d8bcf0a520064484422b82d60e6a0aec54702b9089624d839a82bb152400340e182d2001a00bc5d105aa079c00b8909044a0b1417583770586030c4d1894b0b6a16c41f0825102ba039c0b0816901c225e421a80651a0a24dc26387050fb62b74332898f0d6212c42c6822b0ea10dde16a81e70ba216d42d88afd1a0d08960f385d106ed005e2e881e70b6a16c412886e1002e0b544d082250ce624da112cafd05860584112446d8c2e1864003445393ba30f20aec15d02b60b0a1e4c6d307921b52215c5d50459106e2f384950bd5105e31387b8882705ac003420186be08021b8c08701120dba0b1c30b060a058c1b84401950e294c2f643bd8aae001a19cc57913ee019217ac23706150856366821480730d741ad8038851f07142a841178fc21e8a076c3510609020e1a88006810301a428f828f0eb501fe26a84cf08061392032c07f01060204003403d8bee184c2e8803d0cae0a2c14886550bce1794232848900d2001c63785af09c22b4c5f782410ab900f619c898f05aa24842e8861313461b242fb894b0bce17943708c6f0b5e1e640e281e1077a00f4003806500ce1384091867d05a60c1c56c8331138901962e885f70c26179c2f28c6f0b5e07843708799000e01940e282d51242268c364894b05a60bd403487cf126e2d9c3c54065877a00f40328063022e2b4c270851901da27ea1eec6130bf2196423285e486731b1c30985d1067216c21c9c5f9095e) (ReplayFast.packedGroup 6 0x1f4c5298c2116fe10cc649458b82520c2a2c4c24102d9085e0f382168afb12d414f45738c32179c1148c8c8ac71d9c3c543bf896e0f042b783bf098507fe18281ff02c609ec2d84561860a0d841af80068a830224042856289df1a9c4da86a489d729dc2de803d133913a6274818f09f213f4249800689d3049c4fd44df8ba62ac226bc6c510f617aa0dec5230a5206f2268c3eb127112f60ae8366894f188c0ae446384fe347a22dc8cf0172257a1b3c3670d5109a62d182690b3d112e26d804510fe2cf40c08be1170a001a1dec5550779109e3668295080f12c457543fd8d821d2c0ae86a487f70d445cf43f58952001a1f4c5410a8a001a1ecc5d103ce16ca1e4c61d07d10ee61b085ec82cf079c5c185cf172e29bc0b3800704a209c43a685b7084e19621d9c6c30e450e8e2a7854b000d0db632b8bad0c650d2605c83b2862b0bbc18a411789a2133406e8116865f11bc259431581be29ba150cce5044a2812141c35506ae001a102c5cf095219520fcc6c30ae5005600a81610025005669a8161002904460c284de81e70a4457540538ade15c422e80f2801724d40058925124e24bc2e383d103f22dfc1028053126e0064088892a840b002c4928935124e23cc49781f9036e2c4a029c8511122202c0058925126a249c14188f3125e171c1e881f90cc21f4c54387d90f022dfc67480290166014c571866b0f89014e029846308b60f242cc83b883f324d410281f9126d0816493800b124a24bc1e889350b8e23cc00c820512560b3433387d314a612dc088c50302210a0e47989350016249414185c7125d0a0e49789350016249449383d1040a02ec16686670fa6294c5488a71097908b636186150d4e1a942f28493007108ae17681fc80b7184c637812b09c100ee2e882950dd219643668a02801700ec2dd8415126a202c448885111e624bc493805b126200b400582a7045630542ea8d3d0fb2236c1e589d70f7d016e2e7803b807624dc00c892b00b624c449a880b1122214410288f3125e249c11585bd0cce1f4c5438a53152219c45d8802d042224b42818bd30f8a100201dc03b126a07e63598111805a24b2004c685001100ee01d892900b624c449a880b112221440168283125a002c479892f124e24ac11581cd0cca00643e88937149e270429480728077016c498893510162244428803b126e00b4496800b0d6608ac0fc8375125e16f433187d3150e294c54888f3124e2ec40d8800d086611c40d388a30ec60c74399829f09b610fc1788045015a02cc1808111024a14041d1839d0bde1a2a0fcc05b126200ec016800b054e10bc4918935126e24b43598415125e07e426d8927118e24d42de80a70fb62a0c3e98a9114a6202c44888f31a3a010a0fcc93500b624c401d8937005a002c491892d0d6624bc2de80a70fa2293c33589330cda24ac4e082a7085e08ac1fa86050bee23cc2f388091072011c68e87f3038a030c46d822d099e09b40fc4135831a1b3409a42458bee27e201dc2450076150c26684cf0d82225a01dc24511060064495803b0507002c49689351016224442888f3125e249c1668c150b7a140c3e98b7f16962ffc5438a910ce20f4c05d83d88077002c15389350d6200ec18a4245803224ac49a84d709b6249c496800b118e0a9c12286b1062a160c01dc041007200ec3544245926a0b5c2818b4b017223ca02dc05b1972032a02dc02d00b508ae1158934846312e425b8c211929016e02d8937040a24a449a892d0d6614a411887d11572130c1f08b49019508c649a866504570b34479405b840a016c36189bf0c3630441fe405b925224d402d802d0629016e153893512460b4c33287d1149e270455c80cb005a24b41158937085e32f4294805b0d3508ae00c8625125616bc1f08b50840b00b4005417d892608aa09ec52f0d0d03e625d828301f104e65e58936823f063417683ac820f1754386402d805a032e09e8406805b032c01689370d7a028a016c6c70bee2f2c28989350196248c58a889110a21a2c479830f125e0b74493856118ca198c01683010fa5032e2fb86cb019624dc5e5851319ea1a2c36f832b0892112c6978b4481971b2c2ec832e8147152430a85f713ce339c298836c805b1584280880b112221442b28205020e05f449483d1096a249433087d314a62a44479802d118e1ccc08f8b5702720914118805d0cda13ac49b80a30d7a032c062890a805b0a845e589370d7a150c01688870bd22d12150c8f3003214e41fd8936840b158456d823c82fb15842ec880b112205f45898661026e1f4c54382050b2505f608389290a022494479856119d2231c36384d702fa24dc5e5853918a62a2427c8189107505f626b85430f6633242f4880f0999041e2b0880b112221442b286610fa61f445438ab9020e04dc01485970b26091c02e86f10cda13a449b84c318461af41f088f3114606bc3688c4707e224944988d290ba60d22083c50107a212d449288f3020e0b8416682dd023e236c485892309ba0634365817d0b1616442778169094e1622083c5610cc21f4c5488a53112221442be8211054219b42748231126e318c0688107121515f633287d314a62a441088a87101622442b2892b0032341c4978561036215f402e81b71976297a2bec6650fa600646838a910a2624bc2b08a530422224442884b917fe)) (q (ReplayFast.packedGroup 6 0x226425880590c3e22142de88b103c207942dd80fb0d8e002444a80650caa17dc30086f9012a022c27781fe8117013c028806b00da01bc026875500ae1b1c30f88850b8e226400488950b7a22c402c81c501f622341d9889101161e2c45e87570d6a1da4049409580b2071407d888d07660c3c5f780a680cb013c028806b00da01bc026875500ae16f4458861b0c26025202bc065009e0144035806d00de01343aa8057112a1ae445480fd08ed029e448856306fd015e027805100d601b4037804d0eaa016430f8885052a029c45e84a30032015c454889d0aa61664281888911322b542ea8881169e10fa02bc0a7117a0194358805900ae09ec06c40578c3e221403286b1014e22f402b8899009e0144035806d00de013402c81c514ea29ec1f582d8814f0194053889100b2071407d888d0766289c10140a7809e0144035806d00de01343aa80a7117a18dc23b40a78d62016407d81f906a604043548ce5061a126c0b287ae80cb013c028806b00da01bc02680650ebe19ac1d986630fa2270403280cb0fba1b9445e817f112a029c19881f70c3604420fbc05907660e2418780fb02020c120bfc8bd009e0144035806d00de01343aa8059038a0ecc36181f906a60b643f48c6a80cb0ecc027805100d601b4037804d0eaa198c3e889c100b2071407d888d00ca0b64635860502fe22540fb889104060aac11388bc83ef0ecc02c81c501f6198c3e889c1111a2cdc027805100d601b4037804d0eaa0ecc02c81c500ca0b64635860501f6205439681f682ff0ecc02c81c500ca03ec08086630fba1b943e889c1111a1e2c1c480a711220c3c4e640658766198c3ee86e50fa227043098065112a024c08888bc80cb01640e280fb111a0ecc032889104060aac45e833101c71b0c53a40658c3e22142e8829507ba2d24309805903c207943e7832100d20bf4454808d114216fc62c806506a205fc071858885fb1b340c5865d05fa0d22088c0590c3e22140f281c501f622341d98b3700b21a9c35786bd09960444454441f895e304a1a4c4ab000d077e379869a812703ec44683b30126024419f8386812b02543af4059915a016423b411191420236312863480b3013c037805100da0134035861f110a023445885d318de1d7c02c80958cd622f2046c08d012a22a407ec637117a1ac430f888500de01b40358051009a013c1fe8891097a015e2ea84b10e1a057423a8427052a188400381850222015c2c640958c6e128c1d9861f110a1ae444a83c706922222046c62b01fa225431f88a9011a128c3ed87a7113a024404a841e811b03ec44683b3067e02340ef87688c7f225407d888d0c7e22f419f80a70b7a22b231fc6c700de01b40358051009a013c1fe8891097b028c339875e87fb1b041fe874b0c4212f207ec3b30c3e22140478091078e220444e86650fb62a0c07e80b9111118de358861f110a1acc35a88a9112a002600484268c5f180436f40a781f622341d980a714fe02321e3c2f1078d06ee032806881f70ecc049809101f6225431b86650fb61f7454186e5070e0cc40dd861f110a023c04882bb05860bbc2bb41bb80d601b4027806f009a014430f888503ce0b640e283b30c6e19943ec89d703761b1c2a488bd113a1d542de8c6b164a181445a862f048b175425882448c6f06ec07d88950d621ad42a488bc837722a407d88950d7222241d9861f110a024c04780910cca18d43ed87dd0c4a2a0c37288a1070e0cc43fe81ba86930d244404635876630c2317c599113103ee027805100d601b4037804d0eaa03ec45486cb0c3e221417582950c5e180438d86df0ea518be30f8885084e11de44c8599113906ee317888081f7187c44283b301f6199c33284a10b76171c35886b31162226445e81bb14e903ee1d9808f012202543e887db15722a0c3d38477018603ec44080df1142312425186b30a5215d223bc61f110a0bac23b8a6b117911de3ed86b30f4e024404a8635110211dc2ba4635950622241d9808f012218be07e80b9113918ae1d986648c4b148c29484a28b330ecc047809507a2171c408866689bf171c33343b38766225416e888887670ecc454861f110a0a5444482e3059a220444686c909be1acc45e8a0506b20104353810d077a089226fc3b3115222241718881059a223423b861f110a0a54162806f00da01ac0288091009a025402785750f4a2a042cc8899008a137c16c8b29115916660d588ac88ef01bc036806b00a2013404a804f0a422da445e86b30a52228444e80df17c2135426d875507c2226454d8a4103550ece2cc888d059a22220f6c4af0d9a07b41ae815d000e163423b83b28b33166444082e31111166644482dd112a187c44286cd026a16641a688bd0cde22422bbc0c311250d260478091113a140c1a4441f8a0615da1f5c8a1083e0fac55e877c8c471404345461f911222e4170804f00de0144036804d00d61d540da85c9180a1cf43ec826d8b92199a095c6130bee179c2f286570caa04ac136848908ca0a5c00386df00d21a2c0a089f500b50dfe049809106660dfa0d6c1ad0ae117ae3a38284842f0bac10b45cb831a07f42558bad0cba2f0402b85ca823f0a54366811e8bd31a9c352835b02b9042e360810a844f0cc4672410b844e042a2d8c5d10dd1166617082cd05c622144468881052a0d6408f45918cc2) (q (ReplayFast.packedGroup 6 0x1002006c04d00190786017804d19250736017804d0445003e026800e837301340dc4173805e01340b941cb809a00bc18041c9805e01340e641bd809a0b2a0cec04d05b5051e0268146832b01343e2417f805e01342164179809a00bc0ce405d809a0172092c04d005e0492021c04d0085059e026886682c7013401784a4829700bc026820c82570134017848e822f01343bb4111809a2fa2080c02f009a300207ec04d005e300a07dc02f009a120207cc02f0dad03be01786d081cb00bc02689b281bb00bc026870081b3013401785a8818300bc02686da814f00bc02686f680ef00bc0268076812b013436c4093809a11c202ac04d00a9023602686f480f3013436a406f809a1bc2027c941037a24f2020c65b18f60a5a01cc98905ee266a018c6c30b0600c201ac66f001500ce0e581d711d100c63568006805f21e442e803310fa00d4420802f10aa0b9c35a86650fb62a0c0188848805f013c43c8035108200bc5748848805f00e44388041108a21b401a884110ba21e43ec87d10f02270455c802f0e622164201806f109a0b5c0a5406f852a174410b82eb02ce2cbc3c9404f90ba21e401a884100822114019887d007221c435886b310d2174414a800910b2012455a884d05ae21b42e38a29005d00d60208845006621f443c803910e200d402786b10d661ad44348855052a1d6c36f8601083d00d642e87d90f0200e44388041108a1f4455c873101222164436802f90f200bc01a806e809f21e4027885901261982027c03910e2010442285d110f20114332807910aa0a544248ab50119010602088790b9221b2020c87900820b84424404190f2199c3ec873d18ba2122018c02f00623182019c84900662114020886110f200e443882e1009e03940a5404f8066211443c82e10082218401c88710eba1f745a0821910b100ce020886110ba21e401c8871006600bc0188849009e216445d8091109a21044628680809f013c43c80938b8e21b2027c04f10d2217400c88650a0621e4424804110c200e44388ad510820c5442682cd0cce270c0a5404f807221c42e8885d00822184424803910e2150c4dc885910f2013c42082e30125013e26c8631009d024e0178031017203e41e8886c8123174c20184db022d010643c8041109a024c25f88790e621c143ed879b0eba00e443880330062199415886b1011f0cc453a4041897e21e439887050fb6010433286b1011e1524434408f8d6221e401c887115b232d442a4041897e21e4047809100822152048c359007221c443c8581108a0ba42798840811f00e4438807910aa0d6426b4079808221e2037c5c7183901b635386a519ce0ef201cc87900da21f401c806f10c201e40458875003219c4432403990f2215401c804185ba212201cc8550072210443c804110d22b643ec89d7011e213404888450b8a2a12048c06f10c2184442c85c31509023e3e889c10121010642a8039108221e4037886100da21f403c8033006200d42a1846b07fa2134428833315e21d644eb8040807321e4047803910aa029c04a8868814f00bc01886b902ee2e6c332409580de218443c806d10fa1ecc43c806d10fa01bc4308331012a21341b58369077a282c003409590f200e442a808f01de00cc01882a705621d743ee809510d21ae41d24095806221e4036887d011e00cc158875913ae01bc43080350a86010666486050b4d00e6037886100da21f401c809500820ef204ac06d141a21f201cc06f10c201b443e80390aaa282a045c6150115023e17188488117221c01c86a680db022c426806d011e1d640488093859a2122048c03100660aba047c033006a209a045c09110b2170c0198035011621a43598a9e811701bc430808b011d02460378861011e0244045c50501150246047806f10c2136c4d683ff0122211417787fd05060652048c08f00de218404882c505ca2f641418854811f2104047884505d202462e28033006a2c14333408f908221240478079006600d435986b510d2215400488590b862c14546408f85c600cc01a8b6510d901e643c86b1011e275c3ec8078811f21e40368a84811b0b34426408b8cda219203ccb2910d901be43c8033006200d45c3806d8b7a21b2035c5cf04e501861bb88fe80af08dc11781230232111c034404b810a021c2b08162807700ec4cd85f7045a2db436485f700d61a2c28c81790ae6001c1fd81c880771b242fb80570c261794025868b08d200ec5d186890a2612cc634403b8bee184c2f286c900961a2c2348057007623b42f38959132a241c4b48ad30b7201840d1827511a607c454a8515089a12243d88c69153a1382025c0570c2617dc2f2803b009623b42f38959132a1b244838969064a1b7c195832d09c2111c22184650cb616e41468399073a01842068239000e234c03c80dd0211015e309805680d71b7c19289350182019633a898280b3175437440578d92173c2fb86e90255014631e848b0cb9013e1de881c809b22e430f888500de01b40358051009a013c02c875500ae16ec2e385bd113222c403288a901161ac431b86b9117a225430d8b8d14ea0a542988bc1063d022e03288a9009e0144035806d00de01343aa80570b7a22c42e388990766023c048808d1142100c33286350fb6148454184cd09aa136c2bb4065809e0144035806d00de01343aa80570b8e) (ReplayFast.packedGroup 6 0x37400888fd014224ac396866b1301037607082710022020449f811f0d420d94495897d01ba253c258810700d6196c471897f0bde088447e40dd93060044070811f0d42150c4b6897d06ca24ac1b48915010224fc169827104ba0cc4290881f082a171c33387d30fa22a1c4e08ab9163a034c06880dd027e238c2e881fe827f020449f892b0fa62a4442388fc81bb311c32b85ef033203e463980dc823f03844c282130511045e337892a81c305ac008815d0ef62614249866b13de2602058c9830b9216f447183d912fd004624d80b1023e00444718081127e260c17286b50c0a148440f80e112fa31e43ec87d10512275c52786130c3211b447e869b12be25fc1f4814d018e0d04625859f12da02cc08b40e191c6260c2e4897c80232f2c00889150a421814040893f13061ad421282b30d350046040893f13061ad424d860503da0a2409f80e112fa00444bf8c6b02d22a8a0f6c081127e062e4c180c985ba23f2058c27f0825020606480b10101047e2538984816318e431d86cd0c021c6c36f851d03160eac2c6827f02d6126c0034081930623f4040894f084e238c17084b10d9a02c43458495061e233c4af82df15221f4c136897c8163260c47e8081129e109c47182e109621b34280875112be0cac149865f0b76173c4bf866711fa260c06486050fb2275c56a8b55119e08ac48a408191fa260c4be85c7023e020447181b503f6257a040c11f12fa0ccc4bf89830d9a23f4040868b061e02c409a88cf151a1f4c548845b053d02c6366897d066625fc040868b064a08e414a80c904fe0cf41a78259071607b40b58372810323f44c185010102257c05888ce869f032413f818508da001c310859c867b1b342a4834d1796261208fc6cd11fa260c16682e105c6245447188cf023e0634040828309a60962199c0c90c26186c2ce42598d9a232c11c423183761792064c97d04620964366833d01920ccc2bf864d0755032619e86cd0462260c47e85850d1617bc38d818b07520eac16282950192238a19ec6cd130623f418786df095e18041cf865b0b760a5447182e1036a288a12cc6cd04b21b7c28d84af0c0216341ce865a84b31b3412c83330e3619345e34333895e1b3428682390ca60f5a12cc6cd0b0a1a2c10a871a837708d41178057000e110c12c81ba8463260c47e8231059a0b84171891511c6233c199828281031b2c28e87510a360cac04043338d960a542558ce30c5e0b3a118c33d04620d3c1998ce2869f0d3c25786de869f257c36589830962253c16c850d0d1616ec28086670fa6294c4f8897c81070d3c041433d8d8a17a2118c2310ca619342864231846209c40ae838d072e161434583338bee1672118c39507220e5c2c7855d0b1907ee406826c839b0cf40724199832e0aaa09fc27904fa0804182813f0585038624d81e70c52038416140a185f604e417d898305ba0284290819912f6150c1bf896c81430c4417d898305ba0e241b5891506660e643e987d10fba08c40a78a9113821b94580829f0f162c743da838104be07ec05080f103990e665ed89828713260c16e86650fba1b942f1836b12290dfe332823192561f4c3ee86e50fa22704548831113060b741c4852102720dac5c6837f122a25fc4bd8333029e0ba468e85270f6a08c41c0437f92561b1c1ba80a306fd0e264958375033219bc4bd89850d8e07e605180ca833324ac0fc81990cde0bf44c241f993061ae416e84bf03f2199219bc09112fd07e64c186b912560c4416e87d30fa21f7454889c10dca2c0414f866f17f6261417e891506661e2c58e87b507021f340fd825f0142073606b82850e6a1c5a0ccc9830d720c4448a833305a60dd440f896d15ba0cdc3e987d10fba2a444e08ab90dca2c0414f878b0702069c61181c5033207ec12f828111c6073421581f885fb1aec17e86a70c2a032a17ec8fd01520cc44c186bb0a9225ec35c892b05ba0c4456e87dd0dca0e0414082fd0bee0dfe339898086d7283450580a883d70d8c4fe83630aca28340e0c3630c4208940e0816503d50d9e1b187188693260c2e485bd11c60b544bf43218cca260a18fc99d003225fa186c97d0032265a0abc0d3055a055c6314301846a001a17ec3db1415019624686b100ca0bf417bc2b705ed07ae0f58ac705850bf64cf80190ce2260a17bc5f70c2a05f43524065926a123400c806485d3075c19d82aa829f1f7437287d113820cf40a7838285b7199c2e3897c85b317bc4be85c70fe2199a0bdc07902f50b5e1788bc4859f0a543ad423f8b7a0b3c11f8b34859719ac475406780ce10a2164c5e713b2196a087c18301b6043a15bc74b0b060ef41b3413f827e0052077c0b3017603ba028c2950ba201442d742b186ba04320cec9c103390a364a8882b131104e638a813884f724e435a895a818f0b84063427582b20584087415f970a07041cd815f021d09563588983127e1ad42a4898482fb1a9c0be85e4849b037439c81d884731b7c21a415b82b60af2118c0770bd508b615b80aa81530da4054422789161352111c8bf121108664cf8905059a247210bc9a3132e31ac4ce420d849a272c12a85610b16113c681420391b223b4164891e83ff25fc0fccae1129d07de18d87f481df03bc037404d81b201ba017c02f009a1642029c02f009a014a0f8c04d005e08c20f2c02f009a))))) (q (q (q (ReplayFast.packedGroup 6 0x207c1f081eb122a0f0c0bf897f0fee0a3c51c406b80f2081a029c56f098611f4029405781be2f8426a840919222f641618b95020a08b4091845e8067260c00a893f05ba004456c897a803b27c40d6801d06fa0822018c6b9106a0492012c6bb05ed005600a897f002225ec4c180250d621acc01889850192022c53a835d0736090c0654025802a25fc012803312da011c4c188fd002225f436480570abe094403588e305c231e42e481b50e9e1f4c2f78a87040a165c040894e80d70a542e88bc080af1b2400a897f004a00cc4b68047130a015c14a84e3064a045a02bc01512fe0094019896d008e2fd449583250481011e4df83bc8067009400a897f002212fc2ac86bf011e260c47e8011002a25fc01284bf0ab201ac48a82cd0cca1f444e082ab038a00cc1ae8d4b073500ce008801512fe009425f80e30ab1009600a897f130623f40648985008e00cc170802511c500ce4c1801512fe00cc4b680c900ae2b041f0859d008e00544bf80c905aa184c2fb89ef17ea2cc42f3892b037620f2023c03312da00544bf80c9130a015c4c188fd122a0b34337866512561f444e0804706620d4456082ab04a22b2a023c01512fe03244c2866f12560c94666830705122e9c0dd8b4c806700544bf80c9130a011c48a866f125600cc2ce4047930623f400a897f0192261401288e317ea24ac3718046804b00544bf80251795015e00a897f002225ec4c1852101922614359801512fe148406480570b39032635f89bf1532092202bc521002a25fc008805701c22eda02bc521002a25fc070898501ba015c48a892b01921db2070c6bf164d0376290898500662f2a064c1e7082e0a0c2c04057802a25fc008897b1792148447e89830066245401286e311c6011e22d80c712f900ce192801512fe260c47e82cd0066015c2058409008d015e16684d5018619943e889c1055e071430985b8808f2e9c1838305024608d43bd40338662020c313840b082e16bc0e285bb186500564c188fd002225ec40f803312be015c018801506620d4c1a68083130a245423d82cd1a3a199447187d30fa22a1c5298a91149e270433580470556260406181d503ae0324297843302022ec44be40c981060cc434d86050d920a542fb8d0107b6089a00ac01500ae00c44c18b2912f9005602b803300562614364832513061f644eb866b130217dc5d3868b12fa0c1c18281410b7a06ec00a85e50c0a11b42cf8241154d015e02b8983002225ec019808b130a1acc5db896d11fa207c198834d0106245423d82cd0cca2b043e883f10339015e008803301160c9402b8307060a16745d3846d037627ba02bc033064a0c1c02b80110066022c2a986c9064a056408c83ab07521c6c03483a108d217942ce4057930600444bd8033011626143598bb70d9225b44af83250b3618142a885f7174e1a2c4be8307060a14042de805702462dfc5078b8881170c9435f83530f0a1a9c112816513d900ce4af801112f6260c4be85bd11fa24ac1ba80330cc2305435989850ce613b2019c97d00660f44008897b130616f447e881f0fa62a1c50d81b70192022c375811116fd03263e88ab90fa6294c008897b006225b425b856915c1022e2de87d3150e286c0da83d1078a16f43e98a87143606bc0db8ae30fb21e0452983d10842107422e83e501de12ea019c98311fa24ac4be801112f6257c0458bcb130a1afc4b68bd51302253c2cd8375103e13b42fb8615059a072460a8059068a00cc4e2408b97aa260409c86bf011500c6008897b13061acc4c2802b8d8600c401583bc80631b0c4e3803081030f444af406b80d624fc1ac80e280d71fdc1b182fc80530f0401440118102004448a825512be24fc2b28983103e1b1c2a4898503da01ac3e982890cd623f44be834901632a444188a53150e06c405880c9097204ac0e58b3506320652064c4b517560172058cb7f0b2e06dc02e406b8022245404082550641004647e8983010224fc00886b10d6a26141fe81f88023260c040893f05a6257c2b2881f014224ac363897d07fa261419f8011129e0b642e383d114ce1f4c3ee8a910dca1ed4035862316fd0046040893f014224ac1fe8985067e25f4363898305a60a9c4af8011103e12c433287d30fa21f745298a9113821b9416387b501862a3c22084dd0b0e14043a8868303e203cc0e388e2812f0364652816280d71f444e082c70fba1b943e98a91061e2fbc1c1829f029e115c078813102f50046040893f1306032408f8915010224fc4c1806b130a1ad4070896d01ba004429081070fa22ae44be895f11fa2b041f080b1027e253c0ff83d1012e2c3c471413f810201ac4c286c701c2150400884b10cd626042fb82450591047e0358985010224fc19f898305a61ad4070896d0022148408387d1149e270455c84c305560f840ef81c50b7225fa083c081127e260c0358a67130901ae040893f1306047c48a82d300d6253c16d87d1157203844b6806b0d8203742908a7503fd01ae08f89151306020449f82d30d820574258810700d6238c4bf81cf029a1f444e0878b027d05364c1815d0d8212c4035897f020e238c2e28081127e047c48a82d30ccd04fe1fe892a823f1b040ae80110465025e0c589830cca2b0463187d107c2030c4e085af0b72083c0e2809712290386040893f1306150c4c286b507d2) (ReplayFast.packedGroup 6 0x7c077404b81da012a0afc5d50895057636584c8816f174c05b402380460782010c0210371056667589a2829f0d544de414d87fa022a004c6cb001105165578832827f08dc0dd413d87f220ca09dc27b12b104e627589a282631aec2a4403d80da00f204dc09b133504ae143899e82471eac4ac409d813a2652084c7a912d1036e32889a2815330944d140a594ee268a01bc8211065009605288ec80332f344378019058a21bc5e688f505c61734464401984a20dea00ac86f179a048c16e8015128a0b541bd861b0b69005609182dd0032048c16e8015004a24f409182dd05c623245e6886f027a041a012c03702460b7401286411271005609182dd004a166c17188c9179a21bc162843d002a125c208804f0df61ff409f8106810f093c1de401582460b745e6886f06d6309400a804f837e248a00ac66b128e17dc4ed866d00220ce4344820d002900de012859b0a42048c16e804f10de0b8c46480df179a135421e83e1128224e42e186610fb2275c1b58c25165614944a380110bee0ca427a86890a2e0a4433d83ce806713d40084025979a17545e6886f02460b7417188c90c2204c40f180250186036c41482b900661ac401b848c806704ac38289430fb62ca2012c0a902462f34437802509520b7417188c90c2224f402282c5010e24ec02781390fa61f445298ab9037e130c49183e1086e0f0425b84bb0a0200cc05680110212064c09d814509d104e65948942804b048c16e8019891a0064012806d0ce2251a054c131179a21bc0f182a9179a21bc09182dd05c602a4464413182460b7417188c9058a21bc5e682bf10fe011410d81a70c22030c06d8829095204ac3ca8705150e1f6c4a185bd16521654358848d0bde188432a412b809e131449e4123979a21bc16288f505ce230c0a688fb025604c409c88f7008a048c2e98a6f0e9a115209cc14d027223ea0a6cbcd10de23d417388c30bbe1ff209fc16b092e0aa209ecbcd10de078c06f84d509960e8c612866d002104e647f88f50d7212fc0308641120604e43e881ab120104e65e6886f058a2ae413184c4825723d447f86b9097e01845e6886f03ce026c095864111ed04ae5e6886f03ce04ac47a413190de0b7417388c301b60b1464c82c105ba21bc1b0822282570b9c09188c2821f13fc00840f18baa21fc022812b021e2504308848d127a057c027894316521f443ed8ab90f4e03c424f84a90aea001c0b780db03ea09d40b640f1808a1754078843b010e0f845b08c40821f175443f8045021e12c42f086c70272001a091c86f179a175443f804501360b140918131021e12c42f086c7185604e624c84970caa205c3948586826323d4162886f179a026c091812b184a1ad402285d511fe18441bb88fb02be04143e987d10fb6294c55c87a70cd6241447c866d09860efc00883e10a0215e440c412b8baa21fc02285470c22057c1b5412391ea2f3402285d509ba136c47f88fb11f21ae409189090032009428183030209048e52d84db11f623d426e88ff0d7201844378bcd0baa21fc16288bf020a19b43e880111572131406185f71012001c1b082bc823f15341f481e3020d045e26a848b14a2103a083c0df05de0afa082c66516520b7448041018a7a246a036c5f70d76028c30a8a0100da05f2079c5c71831028e08586c107fa028a078c5d510e5032611885e68153021c06480a906c2038e4a5866f1245032617782bc808f011c06440a180320092047c1a1034900ce49d850312810056193822f011d00464be8983002a24fc47e80330fa62a440708a53002225ec0508bd312bd038616e8782814302844a7801112f6005449f89830d7223f416e80330fa62a443ed87a70fba1b94012898501ba19ac54187d11572294c40f819500de024c02a874f0e8e1e1c3cf88e301c203cc46780e301e20d0c212837901b218445bb896c81e705dc021850f035903c6008897b002a24fc4c186b911fa0b7401987d315221f6c3d387dd0dca00944c280dd103e01bc4a780e301e201ac09e80d881e300944c288fd00661f4455c8a4f130600444bd8015127e1ae4296869b090e183419b896c81c700942ce898511fa00cc3e88a4f130600444bd8015127e1ae4071891505aa18444bf8bb70861038e012898511fa00cc3e889c1149e260c00a893f05ba00444bd86b900e60ba419b8bb681c3238c2ea88fd00661f7437287d113821f4c5488983002a24fc16e801112f61ae414e8261034e05dc467804501c20e041408285043e2eec177891481c3005449f801112f605dc4678171004a16744c288fd00661f644eb842506820b541a4861101b225fc435896c81bb0c6c0fb829f0d2e3112050c025002a24fc4c1801112f61ae447e881f00661f4c5438a53130a19ac040895e811f0a4412d408188662f4c5718b13048e0652012c8fd00661f4c5298a87002a24fc4c1801112f61ae4050892b103e25f435d802512be0adc4c0896d17a6023c040894f0b8e0f4458983e30f2212ec0d780ee811f005449f8983002225ec35c88fd014224ac35d82b712da257c012898112fa00cc3e88ab90fb2275c3e98a9114a62a1c16e881f098e130c0aa852106ce2e3448a817f12fd020600a893f130600444bd86b911fa028449586bb056e25b44af8025130225f401987d1157227043ec89d70fa62a445298a8705ba)) (q (ReplayFast.packedGroup 6 0x8b433287d1157227043ec89d70fa62a445298a87046208d441b894b12d6265c4bc8921133a242409c853305d206c451982111762013211ac0b1046719b4118c5f70d8e05f40088b02845b02c404e822b0cca1f4c548802d129600f44cb89371212211c477422b8c2617dc36388130f9e1d443458bef095e0e4c2e882c8816308ac0588abf013a08b441b894b12d6265c4bc8921134226742de84a10fa61f643e88a871522275c4e08ab9176217c44188a3308320f0c026422d8f8602c2115c0cb026f04dc2e784b10d8e0f2413980070276089e33681c18ce22682058c137016220dc4a5896b132e25e449089a105a619943e987d90fa22a1c5298a9113ae270455c80cb0382267448485bd14660f0c2f884190f22084402641c18b9e12c436383c904e6001c338813a8163032c2da8227013a199433687d3150e04dc2b281c113be32cc55b88b70cd602c42d641c18baa12c4363817d02761e24114818b000e0a2c256865d17de0702114c5870b1a213c0db4227805a073e09b85cf09621b1c1e48273000e19b409dc17d039d04de2b28137013a04ec1138837129625ac4cb8143134224242e388230cce1f4c5438a910f2217c44188228844f1ad42da4137813a159433287d3150e089c41b896b12b6265c0a189a1121203cc2e387910be204dc114c67100b9089e2da809d0447159433287d3152219b433585ad135e255c4b389930b8e02c2110cad511a906e60bf84cc825306e42ff8128830f0e1c4d58382826711f423f8ac0817b24dc4a58837085e248409982d101a201e404687270e1e19d40c3805d0bc602f425c40f588c203d210fc18b000d04a60be80c5037205fc0db80db02da0c9c1178127000e04a4182827f1a4507b638580d9067603520dcc75102fe03140db816b024201a2016c66f0059034e29b80d318c5055e2fe81b881ef055c135821a818b05fc0f6406580ca250c35c8986815f02bc06280f6843701dc3e540958ae230ec04a401182d60324008421985ba006210ac6750059084e23688050e3a11341148006841f148c2928978841b17e4146420b92960b9447741cd8676073204ac50f012a1e7206dc17b0065027604e80a101b5027604e886f007619c410c40db90de027401d80da840705b42f2414986a21fea09ac5d1052a04d4576814904a2118c2a283e681b7080c06d4207840e04d2104c6c9071e34541b9868b065e31ea0d2c41b045e0ad404181a5061108162858509063a02543b041b983721792101c66b043107f62f287cf037305ac03440c9824e11b406440b7816e01620cfc6cb02fa1a2a04ec203013a0b3443782c5033e177c56f419f813a0b34078890914aa21ba091c2950e361b2419682d6813b081448f8843040621bc1628295013a248436182b105ae0e9c1ad80070c4202840fe81530e36340423781b8813b247c42182c5040a21bc1018295013a054a084c16b0065027604e891f033e048c42182c5040a21bc101829503fa245c35981ab0fa6294c280819f024627c408442078d9a1b7c19683250e36156c2578d1518f6104c12c420590de0c9448586750cde12420cfc86f0406247c42182c50baa0f1c0228295043e067c4038793040902de1e385d5052a09f4152861d016d08161e38045052a175410f819f06ea30dc56f83af00b20d1c0c0825083ff048400841fb85c200920fcc083060d07d65f7830683db05f401941eb825206da07fc6c7096231ec0f584070cb609f407f41eb8d8e12c463d828b04de03fe25886c705860aec17c80ff08e505860b082c283c7001c1288c3883c3326c61c4089811212ac30e865b0caa094c2e8829683bb12ac10a41cf824e064c0db41cb821e06dc234820a838f05bc0db41c184f20c12042c1a70109044e35d836b03822d72047c34d060a2a4c08983a7176a092a042c19d00d1012e042808f009506fe364829502060db20ddc6e106be07bc17c82ba83071b24192818318261a2c30e832e83131394266416f833205bc00341838d9216c20aac17502e201320a3c671133d04c64a386b91315021e35d808706d5047e3048a4281e302840368ad6812f171c33f401991ea00544378bcd05c6232400c811f1279006600a886f179a00644a288f505c623241628097127213740784097802a21bc098801511ea0b8c464886f134a313c00c8945179a06ec0df894b012e0d2c0e38796812f005443789a511ea313c1718019128a2f3446481bb037e252c35885c30aca0b140be893b038e1e5c5708b730a6a14840aa86910186025c12e81470306163424f89430b422aa454d414782fa001c255858d03121c6c34581b7057a0bfc1b74097812e051c3be8001143a09342d241c79296275c4a1868f0b4106fe2e186610fb21f444eb8ab9037e252c2e18ae116e614d40aa85a304d209340008146837f01b41fe829883770f843a081dd09a224f2064c07d01910536015814c8373139c28f401389ce004a008c4fd002106de27c8010825304a400841a78a3200420d2c4f10021046e08d8010824304840084127824e00420d0c4450021067628b80108333153c00841938a7e00420c5c53b002105fe29c801082fb144c008417b889e00420b7c54b002105b6228801082d711240084037806e05fa06ec6b701b905a60e5878e82c70d6415041498d9a172a077c149093903b62de8b34803f) (ReplayFast.packedGroup 6 0x1234026899d0b7a17c433980150b5a10cc3c8809b012601e400e87470dd623bc030895b0086235402a89790c22248420c828515f60364304848301d501563e98a870b7a294c219809b0e421e442f8808d0fb2275c3ee852b00aa0454305826918d61aac26081d307ee03e202ac7db0f4e1f4455c852b07e6030407281550f0e04440d6404d8fa62a1c0188997134200644c7896b129620dc2468057002e029410588ef009a242400ec7d314a62f4c3ed87a70fb21cf421980c7036a015404680b914be2e043c386ed0039015e018896b0032263c4cb87d314a62f4c3ed87a70fb21cf4548894b106e123449082d300ae16b421980e100aa02343c386ed019e172406381b50172297c5c0801d896a0072067c7db15061f4c5488a53106e0184033c95b008613dc46a40618fb21e043e98a530b8e0f444f88ce90ace1eea02bc03112962484169896b0032263c4cb87d314a62f4c3ee86e50fa22ae44e08a91106e12344bc81510a4e018421980e100de01e406c81cd177620e41c381d10ad607c2026c5f3107d00c63368caf00ae00642468067196600640268057142e12341da87db0f4e20d454187d31522294c54380f50cd620bc4cc85bd006206c4482808101c2255c0ca8af50596010c30888d08063006424687d1149e013402b8a17076a19ac4cc84310b7a20bc3ed87a7106a2ae43e98a9114a62a1c4ba83b107e62f4c48280e1032a1d7c067803081eb285c24680f5020a040429e891881eb1f4c3e887db0fba294c52789c10f4e1b9406589b70cd620d441789930256353c48e899917a61a6c11f80730c1a3474049810880af16d465980f5003204ec02680f5142e03dc00c866f027a19ac4998057033205bc12881ef06be078209ec04d003212343ed87a7106a1f4455c87d31522294c5438a6d0cd625d406583b10986030c5e983e1120a02040708957032a173c3a788eb03ce0ee41b840f78032123407b813d035614f41d284f7121d04f607b8019091a1f4c3e887db150e294c5488a4f13821e9c41a866b105e04ac6a7891d0d3618144828bd301c232f40408195038a255c3a7869d11d503de2cd8019091a03dc09dc01515b103de3e88a4f13822ae433589750256353c48e84c30d36121407b4105930e26242468b28809b16d46598019091a03d40828015142e2b643ee86e50fb61e9c3e985290d2619ac4178905133216f4026413780ee04260aa8747030d04065948100820b16d4659810501ea148400c848d002a285c56c87d30fa21f6c5438a5313822a0c3378109008219ac4828d4f123a0ab404080c312ae13dc03f410980ae042418a8c0b11cd042603f80c30545015e02b807f0376039c12880071836102c0c4409b8be2026a082c3bb01e903fe335897481eb00645a340dd833a0422054c74f03b101365b78a9114a62a1c29681b1010203745d88079032a1dd412b8a62808304f440140198032268c0168019134608cc66c8019803201044cb8139121202a44b5894b106e17dc2ec86c70cce1f4c5298a9101fe24dc18b80e1009a03d40ca40ff8032010405489970272199c3e98a9114a624244b5894b106e17dc2ec86c704622f44044804d00bb03840ca404d95222a1c2ca859303ca05e42808cd3053d01060588019819600644cb8041133a16f44d0896b0152242425087d3150e294c54885f10f2219c448480a912d6252c41b804d0aca03fc0a184b710620172020c019132e252c0268017014a082c47786670fa62a440208937108e2422020c04d003226843388040817b199c41187d30a022a4459c868a803319b400c409b8f2201ba044c5070b81006602686c702fa00640bf81b70a9a20b42c684af019605f4363805b1605006600c80ca80cf1994082809a803305f4044804d0d8e016c3458bef01fe019c05e89471286251400c893d1272181c2de8d390941019e2eb806681ff05f4363805b0d162fbc257813b0452062c07f8006817b1ad425781a1026e086404d88fb064602f45b888f68343175420382290caa0a2c0c58632826f1ad41114089809a032c33680418d8e05f409d825106f6016c345832717de02240e184af00ce07a40f180410b56108c20281a108f1016e09d817d0e361a14090818f043e06da026c04d1346016c058c2330059016e66c804d809a04dc04e805b0162073c4a58921133a0844115c675126d08464cb89090b7a25ac41b85f70bb21b1c1ef83e90422030c33387d30fa22a1c54889c1176220c416383310dfa1d443b8868b12b62fbc5718457032908464b58a8f099e256c0a184d9043a23520e7c04d0372016e09b809d0bee01343638613045632e42f3800b00b61744016899711de252c484895b108e288426f4137819601340e789a1026e19c405841cf809a073c0dcc66d016102f6585890081631b1c0be817f018a06dc3b8843d0372135426c80e8809b02c404e85d9009a10bc05e8837129625ac4cb8979124224dc48483110272099433387d3150e2a440b4883101c2049411e8194817b00b4026c0bd016202741158231157e19b441b894b12d6265c4bc8921133a04e425087d30fb21f445438a531522275c4e08ab917622f444188a3307860ba402640bd816202742b286650fa61f443ee8a8714a62a444e086e5042210bc016894b12d6265c4bc892112121ed41638139036202f2108c0b1013a))) (q (q (ReplayFast.packedGroup 6 0x27043e98a53003e29b464386710042251c48e899312ea0ba40e440038cca000c03240238002008c00cc0190195008e2cd801b002a000407880a1003e008664386710a0620bc4a38131132625d40798b4b0c1e2ffc56c852301760f4c1e5814b0fb62b045c087a706321444046813319c1007e338896680370004036800107fa032a00cc6bb056d0046120839a8007128401c400180022dac00c80010006004400a848d0cca1f4c529896b131e242428184b7181202244a58837152217644cb813917a205e402e8b34802319b4000c0030002268c008801714ad004600089a314ae000c2fb8011000617dc064801b03ea339c53e401b8bee03245f7805f000900060018001002e038c0018001002e176400c848d003620dc4b5898f132e24dc09c86610fa62a1c5298a91002a2424070883106220a7c059812517a6065200dc003000200d400bc5f70192005c008c19d0021005e1008bef060e0c2c1b0822f000e01a40bd81a703fd001606e81b7034e01a2000c0030bb200642468001106e252c4b5898f132e248409c82d30a7a1f4c3e887dd150e294c54889c10dca00144ce8017085e24dc11f812d1422075400f801b062206c40b4857d032a206a00dcbd30035007e0ba83130705006e010819501d9005e29e87d31522294c54382d3027220dc2ec82fb121210cc5d887030362024a002c0030032123401e80231a35000600185d9003212340148001085e1f0402780150cca1f7437287d11572270452787d314a62a1c0208b470cde242c49788f31262001415582ad13ca16f411f8bd308660ba40ea801b032a00bc34d8a63024a12d430680cd01f900060148019091a005433287d31522294c54380410006176417d8001127625044a188f5128a16f45d8800d036210cc0d78195005e298c102857c800300a400c848d002a19943ed87a70fa62a445298a870082000c2ec89b700021a5434b8d4306820cfc2298911123210cc5d880170b7a31ac03c8195032e1cdc0544001803226dc00185f7019200a424680150cca1f7437287d31522294c54380410bb2007c0008031123223c42de8bd3047e10cc0ca8a6303ca15f4280830f07be06dc53e83068063000c2fb80c90032123433287dd0dca1f4455c89c1149e176400289e5055a0ba4061801b0d361814101807d015602b45a5850103d600445f78307031e1b9a00dc52d0a5e029c03b87170e8e061c0bb856b18862d2a000c6650fba1b943e88ab91382293c3e98a9114a601044c8891b12062f4c00282ab055a10cc3da8079032a1c4c39b87c70e9e006c018869b00e601c400081da8063148429781b7188614045a5401f803226dc00185f7019200a424680150cca1f7437287db0f4e1f4455c89c1149e01044b1891112ca23e419a89e5047e0ba40fb801f012a077c34d817102ee130c302860d01f6080c03e809e803f16f43ee86e50fa62a1c290852d0a5214bc00f80a708ae08f40d9871717de035c08782f502da027a014c019091a005433287d11572270452787d314a62a1c00180230f8210bc02085d9168e19bc485892f11e60014040892919722492011c0030bee184c2f2816b04060324409807d03fa2fbc1838a7d034e07aa00fc52d0a5e04da00ec30b034e067456440178a1222ba002c52901a61a6c560848704d6077c10d40018002035a001ccd900321234018894b131e265c00181590a7a2ca40024003806226843388002800b248400b899c80071f6c3d387d3150e00c44b58019131e265c4d0894b106e12340268835002a2424001899d0b7a17c43c8809300f21d1c002801d11de006c46a801f12421844083895b038a2b8c2ed8216803f23bc3ee86e50fb2275c20c828515f60394304811f16de2ebc4ad83e107de175426d8045003e00a421c401b8fb62a0c3e98a9114a602e404b8042800b25ac3e98a87106e1f6c3d388350b7a026c38585f10f221f4455c87d913ae2a44529897918c62b841f9895b00d615d40b8817702aa007401b88d50c1623bc49080d5008a31ac2ea82ef076e17ea001c0311212006400a896b1296263c3ed87a7091a013441a8a830fa62a445298997106e000c00285c70b92019a002c96b132e1f4c5298bd3106e2a4407080790dd6024c3a387dd0dca1f643c0801d11de005c490800511aa00fc048895b028627c4589809708420a6c2b68260800b1f6c54187d3152205dc0578b57029633a2001c59b0062242400c801512d6252c4c787db0f4e1234026883515061f4455c89c10fa62a445298997134220dc4bc8bd30ce6318c560893707c203840378773003616ec05285c70b92005c4ad8043124205440028003035e0f545c08b7706f22ef441c400581a21f4c54880e100de1c7c03c83e10fa219cc2cd8019002a1f743728ab913821ef4529848d02e607c400283ed0a0203940f68bbb04d620e41c081c503360c3c2f685b30bba012c2f7842b0c8a1a2a00dc96b132e1f4c5298bd30fb61e9c41a8837152225e4070806f0ee62b04631859b0fa22ae4543801d11de005c4908151167e008c00181af0036297c50d8b35096a0f5403a8052804725e406888370fa62a44070807900de1f7437287d115722704529896b02e6008c1f680bf14be03940f6829b04be20e2026c7dd0dca1f6c54187d913ae1f4c5488a53150e00c44b58019131e265c4d0894b106e) (ReplayFast.packedGroup 6 0xd3441e8015007e0bb41e687d7058606a41d581a3052608ea012c0cb002f0004002806d0bee005c0108325069a20f400a8099174e04fc0a089ef023a11b41c28160804319b411540178bee01b400085d900121b24002801700162fd455f81fb0cde265c41b898f12d623bc05281b504da02f43e983d3150e294c548843317ce06542ca400980021b2401d899f0042268c043800916d1006600086c9064a0d3441e803f0242049c176871b032202641d58293010900260b1867302ca20f449a400580520004002802b004a002401681c080130004004803b021600f400c8030804b00140018011805e032a002c02b000200440028979000f053403680ca800b00ac0128005000e0004013802d829a032a013c025005600140e0800780021b24008806d007a17dc4b58909132e263c4ce8503041e09dc2bd80b712b50016012802b00020a5436480a1061a268c41b898f12420274484896b000a26840658103000e009c019899c804f07242de8c1514961062002c0a112d624244c78837134600f40028139063e24dc33381c90fa2075c1a28b98804b00ac0168027004a032a013c001052a1b2401d806d004e25ac4848997131e11b4281813906ae0434110402d804a032c00082eb052a1b24013846d06ae27ac1d380dd0dbd00ae015802d0cda00be000832500b6067a016c02d0195006600086c9003100ae015802d00020a5436480110196040c0178973000e00ce30e83c900a1001e00083250072020c50c8006805f00040108029005a1a3401580cb016a0c9417d809d052a17d42e889b70cd616b40a285290d66264c48e8ac1037a0f8446885af02920942015c66d005a166c010801100521a3404e802b0fb21f444eb8ab9019600cc2ea802f01fd00ce0008325052a1b240df871b0d0607fc0908a2b03f100be2cd868d041a14a4685402b80561992016c0b10059006e00d80990956185c2c24003800217dc0be819f08b2000c196846d02ad00b63368005006900ae25086b3130d00a601280cb00020bac14a86c9004e11b41ab815b0759009e01785f700020a54364865b00b2280c4f7402580020bac192834d15bd0086000803b198100660c68207059d0046014802700021b2400881230042009400c89a312d6050c17980331346000404e86670fa6294c25b85010132032a00cc021142e006400086c90022048c012802b0052008401680338dc6032a016cb4719661acc179809d0cce1f4c5438ab714a6009c33585ad0102255a015c021198100960af80b68043004400c8029004e000401d802505e60084015898f132e256c4b58be514a61f4c333809d0dc608aa015c029003200443368021804a00041788123004e0a543648005004205bc06e86df02a60b5c1d78adf010a0604104821308da037c08b8d0080230064014802700020dd40088025005617bc38d812f005a26844c789a3106e24244cb896b11aa267417180b90b7a12843e98a87152207943c8829f0ce60812016c02700520064008802500561c6c30180010d9219b404280350002048408181c68057000414a85d50d9212b436f805906da1a2c2a8827f04cd009600082950baa1b2425686df0bee016442f846d146a138c52840118052009c00880311345004600c84e5005200ac336801100021b24175802503e605bc26784cd087a00cc08781a710750046014801900021b24008816f0206032a015c01909ca00a4336802102de133c266801101ce10f423689ee804317dc00086191a5e280c2ab4019803200040c6812305e213640ae8a610471006600080090052009c00c80310041009e01580008043009c4d14019803200040048029052a1b2401b82eb004200b4336817d018a06dc21e84d5029e00fc41d81dd000d00fe0008325011d00de01481b88033000400480290076042c00c80319212256c4b5814311aa08744ce402f800217dc14a86c905d6053c016846d000e12ac680402d830a0d5c1d64029805a174400082950d9200a40488403095a1b7c01782510cba16dc1fa402f946a138c03f4029805a0004014802f0246060c065402f80020a542e880310052011c27282270052174437084fb02de102403f80e9039500b60008047005e25ac05a802c805f0004023802f006e265a017c001001200fc01782950ba200c404e8047006e24244ad814311aa2b4426f403f8002048c1788134806f17443708a8b07d2001c3368036807300041928083075500de000818502fa06dc12c811b0e3500c6175831500922ac2017c001008e268c660802980021b2430985f70b61009e05080a3028d009600082eb064a0d3441e86fb00f633343eb80270475008e443862d077a092200ac001069a3332006caa500020dd433585ad19860032002c001064a008c00a8467004a05bc1208225000a1f3c0ab402581b606dc093800680231334267843d01d2043a002c001064a018c09081ff000a05ec00840158046000433c85fd020600540ff817b000d008e00081a7033a17f4034822f03490086000814f07d1007e3b580248037000436580830dfa33343a880150601006633681290059000e0018000802b000419283510d160c1c08c85fc8007064c06e81b70472046c2fe400180020284001806d028d000e00d8003000201b404381130195000e000806d0046006c00080f10142006400a80030fa2)) (q (ReplayFast.packedGroup 3 0x1c0508009013a00140008375002600344cb8837121223bc052896b1342199c0da86730f1a1f4c5438a91001d00360048005000e028400986b317ea32cc002800d0b920b2a006c09d0d6619943e98a91150e00140064015800e0284009cb47131d001e0008007190e0004004809d000a0dd43368997106e242447780a512d609b40da85030fa6208c0108a8715220f4c17d800f801e1652004c0010d9200140048027010e005c0128325069a20f400a86e300321f5c3f9801f03520eac149823b176a323c66f801301de02642f7864b1516277c33387d3150e2b34336899711de2bd44ce402780021b2400b8025064a) (q (ReplayFast.packedGroup 2 0x19c44d0814d042900160028001000e028435f80090046022c33a8934801302840028146800f0014000803b19b2001600086c9001202740028007014200342ec85f7002a003c0058bf5157e1acc4cb883711de02944b5826d0fa62a445f38a87036a02f41e981670b29003e2fb8001064a032400e8098801b) (ReplayFast.packedGroup 0 0xe00140018215000217dc00d4007800a004433680050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172506 : (runProg 6 (evenMask 217) (s2172506,get4 s2172506 0) p2172506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h61 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172506 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,Z1778,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u71 Z309 71),Z3979,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u7 Z1971 7),(R u126 Z3200 126)⟩,⟨⟨Z560,(R (R Z4056 u90 90) u114 114),Z560,Z560⟩,Z1462,Z2329,Z3385⟩,⟨⟨Z771,Z4135,Z771,Z771⟩,Z1609,Z2473,Z3656⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3922,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1005,(R Z1825 u44 44),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z370 1),Z3995,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1293 u25 25) u58 58),Z2022,Z3247⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1509,Z2382,Z3441⟩,⟨⟨(R u65 Z824 65),Z4161,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1631,(R (R Z2616 u49 49) u59 59),Z3756⟩⟩,⟨⟨⟨Z163,Z3943,Z163,Z163⟩,(R u6 Z1071 6),Z1880,(R u120 Z2892 120)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4015,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1373 u123 123),Z2188,(R u120 Z3298 120)⟩,⟨⟨(R u70 Z668 70),Z4094,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1543,Z2413,Z3517⟩,⟨(R (R Z896 u90 90) u114 114),Z1693,Z2651,Z3811⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3959,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R u6 Z1924 6),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1390,(R (R Z2272 u106 106) u124 124),Z3335⟩,⟨⟨(R u71 Z723 71),(R Z4115 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2433,Z3602⟩,⟨Z928,Z1746,Z2736,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z977,Z1786,Z2818⟩,⟨⟨(R u71 Z313 71),(R Z3983 u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,(R u71 Z1988 71),(R u126 Z3204 126)⟩,⟨⟨Z574,(R Z4062 u90 90),Z574,Z574⟩,(R Z1478 u125 125),Z2340,Z3403⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,Z1613,Z2483,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3926 u114 114),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1034,Z1833,Z2845⟩,⟨⟨(R u65 Z405 65),Z3999,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,(R u120 Z2043 120),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,(R u126 Z1517 126),Z2388,Z3471⟩,⟨Z847,Z1636,Z2626,Z3763⟩⟩,⟨⟨⟨Z189,(R Z3947 u90 90),Z189,Z189⟩,(R u6 Z1077 6),Z1886,(R u120 Z2897 120)⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,Z1377,(R (R Z2195 u44 44) u59 59),(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u70 Z679 70),(R Z4099 u124 124),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1552,Z2418,Z3563⟩,⟨Z902,Z1699,Z2662,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3963,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u70 Z1940 70),(R (R Z3078 u44 44) u58 58)⟩,⟨⟨Z521,Z4042,Z521,Z521⟩,Z1395,(R u61 Z2279 61),Z3351⟩,⟨⟨(R u71 Z730 71),(R (R Z4120 u106 106) u124 124),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2438,Z3616⟩,⟨Z935,Z1752,(R Z2750 u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,Z1797,(R Z2829 u56 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1202 120),(R u71 Z1997 71),Z3219⟩,⟨⟨Z579,(R Z4066 u106 106),Z579,Z579⟩,Z1482,Z2357,Z3422⟩,⟨⟨Z787,(R Z4147 u114 114),Z787,Z787⟩,Z1618,Z2487,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1842,Z2850⟩,⟨⟨Z428,Z4003,Z428,Z428⟩,(R Z1347 u59 59),(R u120 Z2054 120),Z3264⟩,⟨⟨(R u6 Z644 6),Z4084,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1534,Z2394,Z3489⟩,⟨Z856,Z1640,(R (R Z2642 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3951,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),Z1895,(R u120 Z2903 120)⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,Z1381,(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨⟨(R u7 Z694 7),Z4105,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1563,Z2422,Z3570⟩,⟨Z909,Z1707,(R u120 Z2680 120),Z3858⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3967,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z528,(R Z4048 u90 90),Z528,Z528⟩,Z1418,Z2311,Z3372⟩,⟨⟨Z749,(R Z4125 u114 114),Z749,Z749⟩,Z1585,(R Z2458 u44 44),Z3641⟩,⟨Z945,Z1760,Z2759,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3918 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,(R Z1820 u44 44),(R u120 Z2836 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3991,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1283,(R u71 Z2003 71),Z3231⟩,⟨⟨Z609,(R Z4070 u114 114),Z609,Z609⟩,Z1492,(R u126 Z2365 126),Z3432⟩,⟨⟨(R u1 Z795 1),Z4153,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1624,(R Z2567 u58 58),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),Z1849,(R u120 Z2888 120)⟩,⟨⟨Z437,(R Z4009 u124 124),Z437,Z437⟩,Z1365,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3283⟩,⟨⟨(R u6 Z653 6),Z4090,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1538,Z2409,Z3501⟩,⟨Z866,(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3789⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),(R u6 Z1918 6),(R u120 Z2908 120)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,Z1386,Z2256,Z3327⟩,⟨⟨(R u71 Z714 71),(R Z4110 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1567,Z2429,Z3577⟩,⟨Z919,(R Z1742 u114 114),Z2700,Z3862⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3973 u124 124),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),Z1952,(R u126 (R u122 Z3195 122) 126)⟩,⟨⟨(R Z551 u44 44),(R (R Z4052 u90 90) u106 106),(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1427 u90 90) u124 124),(R (R Z2325 u105 105) u125 125),Z3378⟩,⟨⟨Z760,Z4131,Z760,Z760⟩,Z1590,Z2462,Z3647⟩,⟨Z951,Z1772,(R u120 Z2782 120),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3907 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,Z963,Z1780,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u71 Z310 71),Z3980,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1174,(R u7 Z1976 7),(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨Z563,(R Z4057 u90 90),Z563,Z563⟩,Z1468,Z2330,Z3386⟩,⟨⟨Z772,(R Z4137 u124 124),Z772,Z772⟩,Z1610,Z2474,Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3923,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1022,Z1828,(R u120 Z2841 120)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3996,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1294 u25 25) u58 58),(R Z2034 u56 56),Z3257⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1510,Z2383,Z3443⟩,⟨⟨(R u65 Z830 65),(R Z4166 u124 124),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1633,(R (R Z2618 u49 49) u59 59),Z3759⟩⟩,⟨⟨⟨Z164,Z3944,Z164,Z164⟩,(R u6 Z1073 6),Z1881,(R u120 Z2893 120)⟩,⟨⟨Z474,(R Z4016 u90 90),Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z3299 120)⟩,⟨⟨(R u70 Z670 70),(R Z4095 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1544,Z2414,Z3546⟩,⟨(R (R Z897 u90 90) u114 114),Z1695,Z2655,Z3816⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3960,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u6 Z1925 6),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z513,Z4039,Z513,Z513⟩,Z1391,(R (R Z2273 u106 106) u124 124),Z3337⟩,⟨⟨(R u71 Z726 71),(R (R Z4116 u106 106) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2434,Z3603⟩,⟨Z929,Z1748,Z2742,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,Z1789,Z2819⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3984 u90 90),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 Z1196 120),(R u71 Z1991 71),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,(R (R Z1479 u89 89) u125 125),Z2342,Z3410⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,Z1614,Z2484,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1035,Z1837,Z2846⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4000,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1344 u25 25) u59 59),(R u120 Z2045 120),(R Z3261 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u126 Z1522 126),Z2389,Z3472⟩,⟨Z849,Z1637,Z2630,Z3775⟩⟩,⟨⟨⟨Z190,(R Z3948 u90 90),Z190,Z190⟩,(R u70 Z1086 70),Z1889,(R u120 Z2898 120)⟩,⟨⟨Z484,(R Z4021 u106 106),Z484,Z484⟩,Z1378,Z2214,(R u126 Z3306 126)⟩,⟨⟨Z682,Z4101,Z682,Z682⟩,Z1553,Z2419,Z3564⟩,⟨Z903,Z1701,Z2663,Z3824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3964,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,Z1406,(R u61 Z2286 61),Z3352⟩,⟨⟨(R u71 Z732 71),(R Z4122 u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2439,Z3619⟩,⟨Z937,Z1754,(R (R Z2751 u113 113) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,Z1798,(R u120 Z2833 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3988,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 Z1204 120),(R u71 Z1999 71),(R u61 Z3225 61)⟩,⟨⟨Z580,Z4067,Z580,Z580⟩,Z1484,(R u126 Z2358 126),Z3424⟩,⟨⟨Z789,(R Z4148 u114 114),Z789,Z789⟩,Z1620,(R (R Z2562 u49 49) u58 58),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3933 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1846,Z2858⟩,⟨⟨Z431,Z4004,Z431,Z431⟩,Z1353,Z2059,Z3270⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1535,Z2395,Z3491⟩,⟨Z858,(R u1 Z1644 1),(R Z2643 u113 113),Z3783⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3952,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R u120 Z2904 120)⟩,⟨⟨Z493,(R Z4029 u124 124),Z493,Z493⟩,Z1382,(R Z2221 u123 123),Z3319⟩,⟨⟨(R u7 Z703 7),(R Z4106 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1564,Z2424,Z3572⟩,⟨Z911,Z1710,Z2683,Z3859⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3968,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R u70 Z1949 70),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z529,(R Z4049 u90 90),Z529,Z529⟩,(R (R Z1423 u90 90) u124 124),Z2317,Z3373⟩,⟨⟨Z751,Z4126,Z751,Z751⟩,Z1586,Z2459,Z3642⟩,⟨Z947,Z1763,Z2760,Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,Z1001,(R Z1821 u44 44),(R u120 Z2837 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3992,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1286,(R u71 Z2004 71),(R Z3236 u59 59)⟩,⟨⟨Z610,Z4071,Z610,Z610⟩,Z1493,(R u126 Z2369 126),Z3433⟩,⟨⟨(R u1 Z804 1),(R Z4155 u124 124),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1625,Z2594,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1850,(R u120 Z2889 120)⟩,⟨⟨Z440,(R Z4010 u124 124),Z440,Z440⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u70 Z661 70),(R Z4091 u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1539,Z2410,Z3505⟩,⟨Z868,(R u65 Z1673 65),Z2647,Z3792⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3956,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u6 Z1920 6),(R u120 Z2909 120)⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,Z1387,Z2258,Z3328⟩,⟨⟨(R u71 Z717 71),Z4112,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1569,Z2430,Z3578⟩,⟨Z921,(R (R Z1743 u106 106) u114 114),(R u61 Z2702 61),Z3863⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3974 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),Z1958,(R u126 (R u122 Z3196 122) 126)⟩,⟨⟨(R Z552 u44 44),(R Z4053 u90 90),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1428,(R Z2326 u125 125),Z3380⟩,⟨⟨Z761,Z4132,Z761,Z761⟩,Z1591,Z2464,Z3651⟩,⟨Z952,Z1774,(R u120 Z2783 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3908 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,Z1783,Z2806⟩,⟨⟨(R u71 Z311 71),Z3981,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1186 u56 56),(R u7 Z1977 7),(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨Z569,(R Z4058 u90 90),Z569,Z569⟩,(R (R Z1476 u89 89) u125 125),Z2334,Z3388⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,Z1611,Z2476,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3924,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),Z1830,Z2843⟩,⟨⟨(R u65 Z396 65),Z3997,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),(R Z2035 u56 56),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,(R u126 Z1511 126),Z2385,Z3469⟩,⟨(R (R Z840 u89 89) u113 113),Z1634,(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,(R u6 Z1074 6),Z1883,(R u120 Z2894 120)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,Z1375,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3300⟩,⟨⟨(R u70 Z673 70),Z4096,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1545,Z2415,Z3548⟩,⟨Z898,Z1696,Z2656,Z3817⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3961,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u70 Z1935 70),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1393,(R (R Z2275 u106 106) u124 124),Z3339⟩,⟨⟨(R u71 Z727 71),(R Z4117 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2435,Z3613⟩,⟨Z931,Z1749,(R (R Z2747 u113 113) u125 125),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,Z1794,Z2823⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,(R u120 Z1198 120),(R u71 Z1993 71),Z3211⟩,⟨⟨Z577,Z4064,Z577,Z577⟩,(R (R Z1480 u89 89) u125 125),(R Z2353 u62 62),Z3413⟩,⟨⟨Z784,(R Z4144 u124 124),Z784,Z784⟩,Z1615,Z2485,Z3712⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z1037,Z1839,Z2847⟩,⟨⟨Z421,(R Z4001 u114 114),Z421,Z421⟩,(R (R Z1345 u25 25) u59 59),(R u120 Z2049 120),(R Z3262 u123 123)⟩,⟨⟨(R Z628 u69 69),Z4082,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u126 Z1523 126),Z2390,Z3477⟩,⟨Z850,Z1638,Z2639,Z3776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3949,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),Z1890,(R u120 Z2901 120)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,Z1379,(R (R Z2217 u105 105) u123 123),(R u120 Z3310 120)⟩,⟨⟨Z686,(R Z4102 u106 106),Z686,Z686⟩,Z1561,Z2420,Z3568⟩,⟨Z905,Z1704,Z2667,Z3830⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3965 u114 114),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z526,(R Z4045 u124 124),Z526,Z526⟩,Z1407,Z2304,Z3353⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1581,Z2450,Z3620⟩,⟨Z939,Z1757,(R (R Z2752 u113 113) u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1799,(R u120 Z2834 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3989,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1207 120),(R u71 Z2000 71),(R u61 Z3226 61)⟩,⟨⟨(R Z604 u5 5),Z4068,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1486,Z2359,Z3425⟩,⟨⟨Z790,(R (R Z4150 u114 114) u124 124),Z790,Z790⟩,Z1621,(R (R Z2563 u49 49) u58 58),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3934 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1847,(R u120 Z2886 120)⟩,⟨⟨Z433,Z4005,Z433,Z433⟩,Z1354,Z2135,Z3271⟩,⟨⟨(R u6 Z650 6),(R Z4087 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1536,Z2399,Z3498⟩,⟨Z860,(R u1 Z1653 1),(R (R Z2644 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3953,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R Z1901 u69 69),(R u120 Z2906 120)⟩,⟨⟨Z495,Z4031,Z495,Z495⟩,Z1384,(R (R Z2222 u105 105) u123 123),Z3320⟩,⟨⟨(R u7 Z704 7),Z4107,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1565,Z2425,Z3574⟩,⟨Z913,Z1715,(R u120 Z2692 120),Z3860⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3969,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z532,(R Z4050 u90 90),Z532,Z532⟩,(R (R Z1424 u90 90) u124 124),(R (R Z2323 u105 105) u125 125),Z3375⟩,⟨⟨Z755,Z4127,Z755,Z755⟩,Z1587,(R Z2460 u44 44),Z3644⟩,⟨Z949,Z1768,(R (R Z2777 u56 56) u62 62),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3920,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,(R Z1823 u44 44),(R u120 Z2838 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3993 u106 106),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2005,Z3245⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,(R Z1505 u62 62),(R u126 Z2371 126),Z3437⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4157,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1627,Z2613,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1851,(R u120 Z2890 120)⟩,⟨⟨Z442,Z4013,Z442,Z442⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),(R u126 Z3293 126)⟩,⟨⟨(R u70 Z664 70),Z4092,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1540,Z2411,Z3512⟩,⟨Z872,(R u65 Z1679 65),Z2649,Z3803⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3957 u106 106),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,(R u6 Z1921 6),(R u120 Z2910 120)⟩,⟨⟨Z507,Z4035,Z507,Z507⟩,Z1388,Z2267,Z3331⟩,⟨⟨(R u71 Z720 71),(R Z4113 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1570,Z2431,Z3579⟩,⟨Z925,(R (R Z1744 u106 106) u114 114),(R Z2723 u49 49),Z3864⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3977,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u7 Z1965 7),(R u126 (R u122 Z3197 122) 126)⟩,⟨⟨(R Z553 u44 44),(R Z4054 u90 90),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1456,(R (R Z2327 u105 105) u125 125),Z3382⟩,⟨⟨Z763,(R Z4133 u114 114),Z763,Z763⟩,Z1601,Z2468,Z3652⟩,⟨Z955,Z1775,(R u126 Z2787 126),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z975,Z1784,Z2817⟩,⟨⟨(R u71 Z312 71),Z3982,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1193 120),(R u7 Z1978 7),(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨Z572,(R (R Z4060 u90 90) u124 124),Z572,Z572⟩,(R (R Z1477 u89 89) u125 125),Z2336,Z3390⟩,⟨⟨Z777,(R Z4140 u114 114),Z777,Z777⟩,Z1612,Z2482,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3925 u114 114),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,Z1832,Z2844⟩,⟨⟨(R u65 Z399 65),Z3998,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2042,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z622,(R Z4079 u106 106),Z622,Z622⟩,(R u126 Z1516 126),Z2387,Z3470⟩,⟨Z845,Z1635,(R (R Z2620 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨Z188,Z3946,Z188,Z188⟩,(R u6 Z1076 6),Z1884,(R u120 Z2896 120)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1376,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u70 Z674 70),Z4097,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1547,Z2416,Z3550⟩,⟨Z900,Z1698,Z2661,Z3820⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3962,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z519,(R Z4041 u114 114),Z519,Z519⟩,Z1394,Z2276,Z3341⟩,⟨⟨(R u71 Z729 71),(R Z4118 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2437,Z3614⟩,⟨Z933,Z1751,(R (R Z2748 u113 113) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,Z1795,Z2824⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1200,(R u71 Z1994 71),(R u61 Z3213 61)⟩,⟨⟨Z578,Z4065,Z578,Z578⟩,Z1481,(R Z2354 u62 62),Z3415⟩,⟨⟨Z786,Z4146,Z786,Z786⟩,Z1616,Z2486,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1841,Z2849⟩,⟨⟨Z424,(R Z4002 u114 114),Z424,Z424⟩,(R (R Z1346 u25 25) u59 59),(R u120 Z2051 120),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z633,(R Z4083 u114 114),Z633,Z633⟩,(R Z1528 u90 90),Z2392,Z3479⟩,⟨Z854,Z1639,(R (R Z2641 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3950,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),Z1892,(R u120 Z2902 120)⟩,⟨⟨Z487,Z4023,Z487,Z487⟩,Z1380,(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨⟨(R u7 Z691 7),Z4104,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1562,Z2421,Z3569⟩,⟨Z907,Z1705,(R u120 Z2679 120),Z3854⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3966 u114 114),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z527,Z4047,Z527,Z527⟩,Z1409,Z2306,Z3355⟩,⟨⟨Z739,Z4124,Z739,Z739⟩,Z1584,(R Z2456 u44 44),Z3623⟩,⟨Z942,Z1758,Z2753,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3917 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1812,(R u120 Z2835 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3990,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1210,(R u71 Z2002 71),(R u61 Z3227 61)⟩,⟨⟨Z607,Z4069,Z607,Z607⟩,Z1487,(R u126 Z2363 126),Z3427⟩,⟨⟨Z792,(R Z4152 u114 114),Z792,Z792⟩,Z1622,(R (R Z2565 u49 49) u58 58),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1848,(R u120 Z2887 120)⟩,⟨⟨Z434,Z4006,Z434,Z434⟩,Z1356,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3274⟩,⟨⟨(R u6 Z651 6),Z4089,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1537,Z2401,Z3500⟩,⟨Z863,(R (R Z1661 u41 41) u49 49),(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3954,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),Z1905,(R u120 Z2907 120)⟩,⟨⟨Z496,(R Z4032 u90 90),Z496,Z496⟩,Z1385,Z2254,Z3321⟩,⟨⟨(R u7 Z706 7),Z4108,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1566,Z2427,Z3575⟩,⟨Z916,Z1720,(R (R Z2697 u114 114) u124 124),Z3861⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3970,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u70 Z1951 70),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R Z550 u44 44),(R Z4051 u90 90),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1425 u90 90) u124 124),(R Z2324 u105 105),Z3376⟩,⟨⟨Z758,(R Z4129 u124 124),Z758,Z758⟩,Z1589,(R Z2461 u44 44),Z3645⟩,⟨Z950,Z1769,(R u126 (R u120 Z2781 120) 126),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3921,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,(R Z1824 u44 44),(R u120 Z2839 120)⟩,⟨⟨Z368,(R Z3994 u106 106),Z368,Z368⟩,(R (R Z1292 u25 25) u58 58),Z2011,Z3246⟩,⟨⟨Z613,(R Z4074 u124 124),Z613,Z613⟩,(R Z1506 u62 62),(R Z2377 u106 106),Z3439⟩,⟨⟨(R u65 Z821 65),(R Z4159 u124 124),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1628,(R (R Z2615 u49 49) u59 59),Z3749⟩⟩,⟨⟨⟨Z162,Z3942,Z162,Z162⟩,(R u6 Z1069 6),Z1852,(R u120 Z2891 120)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4014,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R (R Z1372 u89 89) u123 123),Z2170,(R u126 Z3294 126)⟩,⟨⟨(R u70 Z667 70),Z4093,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1541,Z2412,Z3515⟩,⟨(R (R Z895 u90 90) u114 114),(R (R Z1687 u105 105) u113 113),Z2650,Z3810⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3958 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R u6 Z1923 6),(R u120 Z2911 120)⟩,⟨⟨Z510,(R Z4037 u106 106),Z510,Z510⟩,Z1389,(R (R Z2270 u106 106) u124 124),Z3333⟩,⟨⟨(R u71 Z721 71),(R Z4114 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2432,Z3598⟩,⟨Z926,(R (R Z1745 u106 106) u114 114),Z2729,Z3865⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3978,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u7 Z1967 7),(R u126 Z3198 126)⟩,⟨⟨Z559,(R Z4055 u90 90),Z559,Z559⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3384⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,Z1608,Z2470,Z3653⟩,⟨Z957,Z1777,(R u126 Z2788 126),Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172506 ok2172506)
