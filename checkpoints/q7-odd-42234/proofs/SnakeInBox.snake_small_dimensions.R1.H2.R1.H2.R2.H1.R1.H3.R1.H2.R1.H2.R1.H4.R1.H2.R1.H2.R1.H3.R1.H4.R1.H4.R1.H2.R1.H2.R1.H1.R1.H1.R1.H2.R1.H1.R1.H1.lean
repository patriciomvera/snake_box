import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1851744 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 15033573472) (lf 548899) (lf 548899)) (lf 15906218155) (lf 8560262142083443769480) (lf 132507057823949)) (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (lf 105015777091735) (lf 119311307530437) (lf 1153058409375531192)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 139103053766869) (lf 3408159)) (node (lf 55528894341157) (lf 9445602264933595545760) (lf 130307497681093) (lf 3219847))) (node (node (node (lf 1122437) (lf 125354526933016) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 7315628109) (lf 132507192090831)) (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719541) (lf 53332287348809) (lf 2089087)) (node (node (lf 14832607389) (lf 139654083887216) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 69825498701915) (lf 3391803)) (node (lf 8412526040113757855876) (lf 1613893) (lf 57731273498697) (lf 13422862408))) (node (node (node (lf 7379454313395251101828) (lf 11275124776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 14027448519) (lf 132507192107185)) (node (node (lf 819742003801809030) (lf 138551887888456) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614182553) (lf 1117015867454455960) (lf 141304358969537)) (node (lf 35736342749209) (lf 106115691372719) (lf 1144037465621381278) (lf 3178833)) (node (lf 128104447402149) (lf 117111747322053) (lf 136905372803241) (lf 10201653272))) (node (node (node (lf 1695879) (lf 131953475846196) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 114912858317001) (lf 991287)) (node (node (lf 7969822190145161560200) (lf 16107044950) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 53332555817045) (lf 3482023)) (node (lf 11208532131) (lf 1581121) (lf 9445746397715736690848) (lf 3539297)) (node (lf 129204227498147) (lf 113263121064070) (lf 1071985919098699946) (lf 1106022)))) (node (node (node (node (lf 1597573) (lf 16643981329) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 12013756563) (lf 12482953274) (lf 12013756563) (lf 12013756563)) (lf 855785096552431766) (lf 121510599237781) (lf 208915598770268)) (node (node (lf 1946378261) (lf 138553766936676) (lf 1946378261) (lf 1946378261)) (lf 106115557187741) (lf 139103322218701) (lf 3424553)) (node (lf 99517145063587) (lf 4765294659) (lf 128108474179749) (lf 3441021))) (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 16040583343) (lf 15906480331) (lf 140203773485231)) (node (node (lf 6641530511650192507012) (lf 15705047104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184567) (lf 48933972287513) (lf 140203773386943)) (node (lf 10805829787) (lf 9298023808194401697948) (lf 53332690001951) (lf 3440961)) (node (lf 96218610196643) (lf 46734412161093) (lf 57731273269289) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 139649252048936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497320592) (lf 14966972619) (lf 141303419314353)) (node (node (lf 84628054252200188107210760) (lf 123159530176596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405299277976) (lf 1558297154291458074) (lf 141304224751857)) (node (lf 53330676293657) (lf 140200686117023) (lf 12986944728738600517712) (lf 3424597)) (node (lf 128104984289445) (lf 7822338331541218279556) (lf 1080992018976014504) (lf 12483354682))) (node (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608667668) (lf 8855446076609906966672) (lf 843863)) (node (node (lf 50031738707987) (lf 123159932829786) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 68725718605901) (lf 3227913)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 15772442819) (lf 3506533)) (node (lf 129205167055019) (lf 99135754527523827993837576) (lf 68727060930637) (lf 16644104312)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 129206509461699) (lf 8855504637150434525356)) (node (node (lf 29138736029715) (lf 12483084346) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 990910679573217428) (lf 1711436585126035516)) (node (node (lf 10537361557) (lf 16643981414) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 9298167940976811344076) (lf 3457325)) (node (lf 125906229436579) (lf 14161584323) (lf 1044961022799544484) (lf 3383707))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 62126769446959) (lf 14832738501) (lf 1144046262788145326)) (node (node (lf 7822230220957885309060) (lf 116561655005256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288703145) (lf 123709622493337) (lf 1153061708313116862)) (node (lf 10671579287) (lf 1564735) (lf 123710025195727) (lf 3547567)) (node (lf 783718705347707014) (lf 97926681079912863791333380) (lf 62129453998121) (lf 835589))) (node (node (node (lf 918828892453732484) (lf 109963242962996) (lf 918828892453732484) (lf 918828892453732484)) (lf 12148170915) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 119307817394327) (lf 131955623329876) (lf 119307817394327) (lf 119307817394327)) (lf 1414163272302936090) (lf 121510733373595) (lf 141303956250849)) (node (lf 7084274890716363292816) (lf 140200551866543) (lf 12986944727638820388896) (lf 3391835)) (node (lf 8560118005452542083208) (lf 8412670172896167501956) (lf 131407411962059) (lf 13422878792))) (node (node (node (lf 1187977) (lf 119858981978166) (lf 1187977) (lf 1187977)) (lf 103916265447573) (lf 14295916691) (lf 141303956185305)) (node (node (lf 120407060603027) (lf 131956025983066) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 68725987057741) (lf 3293453)) (node (lf 15235113123) (lf 106115691421881) (lf 59930162274341) (lf 3441009)) (node (lf 1053944579064430763) (lf 119311039013061) (lf 132507057873101) (lf 12080783412)))) (node (node (node (node (lf 73733) (lf 116558433779736) (lf 73733) (lf 73733)) (lf 11879702695) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 46732801187861) (lf 139650460008506) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542185) (lf 1777753) (lf 140754468831452)) (node (node (lf 12684894365) (lf 16644915320) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3473717)) (node (lf 125906229502117) (lf 15235342531) (lf 61029808136231) (lf 12214902838))) (node (node (node (lf 79790579942186610048679940) (lf 11274993704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318524526761) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280857) (lf 136904298930377) (lf 141304359002337)) (node (lf 14966579351) (lf 69823350956091) (lf 140202833862815) (lf 3424585)) (node (lf 89464347826477860678582308) (lf 125907571876035) (lf 136904835899593) (lf 16107217008))) (node (node (node (lf 9961593105864873607174) (lf 123157382692916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 62128917192783) (lf 1728691)) (node (node (lf 6789122479188201341064) (lf 15033172054) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648923) (lf 999920078253801626) (lf 3195139)) (node (lf 8265006124671490523280) (lf 7084410014100092207262) (lf 9445746397716005191888) (lf 3440993)) (node (lf 1342097980676988962) (lf 56630687899719) (lf 1071986469458690250) (lf 14630469639))) (node (node (node (lf 1543675923) (lf 15704965174) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 1744981) (lf 140754200363224)) (node (node (lf 120409073901723) (lf 15033221216) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 123709890977997) (lf 3293455)) (node (lf 55528894275619) (lf 141300197744801) (lf 13134568226422339960868) (lf 3162487)) (node (lf 90673421238059478307651620) (lf 8560262142083443769540) (lf 130307900350637) (lf 704529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 835601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 8560262142083443753096) (lf 132507057823917)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 855785096552530086) (lf 121510330785989) (lf 1153058409375531192)) (node (node (lf 981886983952621714) (lf 15301656676) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 121510733455517) (lf 3522847)) (node (lf 88253503491431971867082756) (lf 9445602264933595480224) (lf 125909316706469) (lf 3375485))) (node (node (node (lf 1220741) (lf 10201382936) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 14027432139) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974313) (lf 53332287348761) (lf 141304358887647)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 53332690034719) (lf 3440955)) (node (lf 1368103) (lf 46734143692867) (lf 57731273498665) (lf 14228168788))) (node (node (node (lf 237585) (lf 15704850472) (lf 237585) (lf 237585)) (lf 132504104607917) (lf 14966989007) (lf 141303419363561)) (node (node (lf 819742003734659206) (lf 139651399532616) (lf 819742003734659206) (lf 819742003734659206)) (lf 7084382990303170461848) (lf 1794139) (lf 141304358904033)) (node (lf 53330676293663) (lf 106115691372703) (lf 1843297) (lf 3211601)) (node (lf 128104984289447) (lf 125907840344261) (lf 132506789159081) (lf 11275395112))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 1387141674337476644) (lf 132506252353737) (lf 1040487)) (node (node (lf 1269787) (lf 16643981398) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 68725987057755) (lf 3514795)) (node (lf 11476967587) (lf 35738356228129) (lf 15772459235) (lf 3391845)) (node (lf 129205167038635) (lf 113263053914246) (lf 1941613) (lf 1916935)))) (node (node (node (node (lf 1204359) (lf 17046683665) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 120410282221763) (lf 139104127590573)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 855784546461073558) (lf 119311307415701) (lf 208915598770236)) (node (node (lf 4093911069) (lf 139653278580836) (lf 4093911069) (lf 4093911069)) (lf 139101174472891) (lf 139103322218653) (lf 3457321)) (node (lf 125905424130211) (lf 5033730115) (lf 130307497435301) (lf 3473789))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 14027432133) (lf 1144046262788374734)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107875993) (lf 53332287234073) (lf 140754603065566)) (node (lf 10805829783) (lf 9298023808194401632412) (lf 52232909938767) (lf 3473729)) (node (lf 100616656707747) (lf 55530505183301) (lf 62129454227529) (lf 15033171973))) (node (node (node (lf 1417373) (lf 100067638165556) (lf 1417373) (lf 1417373)) (lf 8855301943827497287824) (lf 16040714443) (lf 9445818464107210014928)) (node (node (lf 84628054252200188107194376) (lf 125358553464916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 122610379350227) (lf 141304224751841)) (node (lf 106113677910169) (lf 105015911309487) (lf 12986944728738600517664) (lf 3473749)) (node (lf 128105521160357) (lf 8412634141899923931268) (lf 1117020815994978472) (lf 12885426183))) (node (node (node (lf 139273) (lf 109963377180726) (lf 139273) (lf 139273)) (lf 101716973740197) (lf 8855446076609772716176) (lf 843831)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846779546229620890) (lf 68725718605853) (lf 3178765)) (node (lf 12013854883) (lf 11806208975238779502624) (lf 15772442787) (lf 3539301)) (node (lf 129205167022243) (lf 99135754527527676485877768) (lf 68727060930605) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 129207314800843) (lf 9298240007368015970476)) (node (node (lf 46732801122323) (lf 15704997946) (lf 46732801122323) (lf 46732801122323)) (lf 31339772813337) (lf 972894631594852500) (lf 1711436585126035516)) (node (node (lf 12684861595) (lf 16912449638) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 8265136760400524181660) (lf 3375413)) (node (lf 99517413531813) (lf 15235326147) (lf 1062975421309026468) (lf 10201636888))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 35737416605737) (lf 15906480325) (lf 1974385)) (node (node (lf 47830836387863) (lf 13422477384) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 136903762026697) (lf 140203706269886)) (node (lf 12819095707) (lf 35738356244535) (lf 140202833862875) (lf 3178821)) (node (lf 819750800968704134) (lf 97926681115943859833552900) (lf 136905372803301) (lf 1089638))) (node (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (lf 12148170899) (lf 8781650092566125297862) (lf 9445818463007429755056)) (node (node (lf 119307817394325) (lf 138552693194836) (lf 119307817394325) (lf 119307817394325)) (lf 105016045559987) (lf 122610245001371) (lf 141303956250817)) (node (lf 8264866511433774596240) (lf 140200551866527) (lf 141302345490649) (lf 3318163)) (node (lf 8560118009301034123400) (lf 56629748359235) (lf 131407411962027) (lf 14228185172))) (node (node (node (lf 1319057) (lf 123157516910646) (lf 1319057) (lf 1319057)) (lf 846777897163571364) (lf 14698569923) (lf 141303956185273)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 68725987057693) (lf 3162383)) (node (lf 8338730055520019054755) (lf 141300197744829) (lf 1603340847951945796) (lf 3457393)) (node (lf 1053944579064422562) (lf 128107132035269) (lf 132507057873069) (lf 12215001142)))) (node (node (node (node (lf 172037) (lf 10201251864) (lf 172037) (lf 172037)) (lf 12819243183) (lf 5167996997) (lf 62129856897103)) (node (node (lf 117108257235091) (lf 109964048269376) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542169) (lf 53332287348821) (lf 140754468831420)) (node (node (lf 14832378013) (lf 16913350780) (lf 14832378013) (lf 14832378013)) (lf 139101174472885) (lf 1826911) (lf 3506485)) (node (lf 6641602578041397330052) (lf 14161633475) (lf 13208364209916567142438) (lf 12482723845))) (node (node (node (lf 110512261243017) (lf 119858042454056) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 100615985488019) (lf 13422608456) (lf 100615985488019) (lf 100615985488019)) (lf 106115288604825) (lf 136904298930329) (lf 141304359002305)) (node (lf 14966841503) (lf 35738356211759) (lf 140202699612367) (lf 3457353)) (node (lf 89464347826474012186542088) (lf 117111747289283) (lf 136904835899561) (lf 16644087928))) (node (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 62128917192781) (lf 15168323762)) (node (node (lf 7969714099905612644488) (lf 15301640278) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 990912328639266970) (lf 3219847)) (node (lf 1335331) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 3473761)) (node (lf 102816082665643) (lf 98530627489893313900199942) (lf 1071986469458690218) (lf 15033491552))) (node (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 1531274456747122756) (lf 140754200363192)) (node (node (lf 120409073868947) (lf 15705309280) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977645) (lf 139103322218715) (lf 3424537)) (node (lf 29140078370853) (lf 106115557171377) (lf 130307766132963) (lf 3252619)) (node (lf 11879686315) (lf 7969930299079227113608) (lf 139104127639757) (lf 1187926))))) (node (node (node (node (node (lf 1204357) (lf 1187942) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 1663051) (lf 139104396091597)) (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 855785096552530070) (lf 117112149942421) (lf 2072701)) (node (node (lf 1286173) (lf 15705342052) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 139103053766861) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 9445602264933327044768) (lf 130307766132933) (lf 3391869))) (node (node (node (lf 1351813) (lf 15704719384) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 13758980293) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 53332287332425) (lf 141304358887615)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3522875)) (node (lf 56627600613411) (lf 55530236715075) (lf 62129454243913) (lf 704517))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 7084346957107568115856) (lf 16040730831) (lf 141303419347177)) (node (node (lf 1253401) (lf 14227783764) (lf 1253401) (lf 1253401)) (lf 9150449853405433594024) (lf 52233044189211) (lf 141304358904001)) (node (lf 53328528777241) (lf 140200686117047) (lf 53332690018337) (lf 3375445)) (node (lf 128105521160359) (lf 125908377215173) (lf 136904835670185) (lf 12080701492))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 1387141674337476628) (lf 8265082710607389065360) (lf 1040471)) (node (node (lf 50031738724379) (lf 16912449622) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 53332555816989) (lf 3547567)) (node (lf 12013838499) (lf 35737953509409) (lf 15369789635) (lf 3424613)) (node (lf 102816082649251) (lf 1646665) (lf 68727060930661) (lf 1917063)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 129207314784459) (lf 9298240007368016167116)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515577) (lf 121510330671253) (lf 208915598639164)) (node (node (lf 6241361941) (lf 1917030) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 139103053717709) (lf 3244331)) (node (lf 99517413499043) (lf 13356277955) (lf 1062977070778040516) (lf 3506557))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 1450033) (lf 14832771277) (lf 1144046262788374702)) (node (node (lf 7822230218758660702340) (lf 138551351017536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614297257) (lf 123709622493385) (lf 140754603065534)) (node (lf 12819112095) (lf 9298010295745849426076) (lf 69825364451415) (lf 3506497)) (node (lf 100617059377319) (lf 55531042054213) (lf 62129454227497) (lf 15033475168))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 12282405043) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 101715094462613) (lf 14227914836) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371881812010) (lf 122610379350219) (lf 141304224751809)) (node (lf 106113677893785) (lf 105015911309471) (lf 12986944728738600452128) (lf 3490133)) (node (lf 128104447385737) (lf 8412670170696942895236) (lf 131407546245323) (lf 12886007872))) (node (node (node (lf 270353) (lf 116560447045686) (lf 270353) (lf 270353)) (lf 103915996995733) (lf 14698586323) (lf 712759)) (node (node (lf 102815008792731) (lf 14630568026) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 68725987057749) (lf 3195149)) (node (lf 15235080355) (lf 11806208975238511067168) (lf 1053967672365564066) (lf 3424615)) (node (lf 837765199746654370) (lf 99135754527527676485861384) (lf 132507057873125) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 105563317338136) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 129207314768067) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558569) (lf 990909030104334484) (lf 141304224653533)) (node (node (lf 14832345243) (lf 17046683750) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 9298167940976811344028) (lf 3391797)) (node (lf 125905692598437) (lf 13624729795) (lf 1062977070777794724) (lf 11275378728))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 15906611405) (lf 13577312605488510992464)) (node (node (lf 47832447000599) (lf 119860189937736) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 119311307448473) (lf 141304359002361)) (node (lf 14966579355) (lf 35738356244527) (lf 123710025195679) (lf 3227975)) (node (lf 819750800901554310) (lf 112713432342723) (lf 132506789388489) (lf 1916933))) (node (node (node (lf 385041) (lf 12080300084) (lf 385041) (lf 385041)) (lf 12550856883) (lf 53331750412361) (lf 1859795)) (node (node (lf 101715094446217) (lf 139652204838996) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559963) (lf 999920078253867210) (lf 141303956119745)) (node (lf 8265006124671624773776) (lf 140200551833775) (lf 123709890961617) (lf 3375457)) (node (lf 8560118009301034107016) (lf 47834058006599) (lf 131407411765419) (lf 704519))) (node (node (node (lf 1450129) (lf 125356540198966) (lf 1450129) (lf 1450129)) (lf 846777897163571348) (lf 14698569875) (lf 141303956054201)) (node (node (lf 102815008776339) (lf 139652607492186) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 68725718556749) (lf 3211535)) (node (lf 1351717) (lf 106115691389105) (lf 1603340847951945764) (lf 3482023)) (node (lf 1417261) (lf 128107668906181) (lf 139104127639781) (lf 12482723857)))) (node (node (node (node (lf 303109) (lf 119856968712216) (lf 303109) (lf 303109)) (lf 16040468655) (lf 5436448837) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 31339638497305) (lf 48934106603593) (lf 140754468700348)) (node (node (lf 12684861589) (lf 17047568510) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 53332690034775) (lf 3522869)) (node (lf 8412490009117514285188) (lf 15235375299) (lf 1908841) (lf 12483338298))) (node (node (node (lf 6198790635083801870468) (lf 123156577386536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 7449862223) (lf 13577312604388730732592)) (node (node (lf 711652314142883974) (lf 15705112648) (lf 711652314142883974) (lf 711652314142883974)) (lf 136902151184553) (lf 136903761928345) (lf 141304358969585)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 140202699612319) (lf 3490121)) (node (lf 89464347826477860678582280) (lf 125907840311491) (lf 128108474212521) (lf 16912523388))) (node (node (node (lf 1302663) (lf 12080431156) (lf 1302663) (lf 1302663)) (lf 12550824083) (lf 62128917192777) (lf 991335)) (node (node (lf 7969822186296669536392) (lf 835670) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276715) (lf 999919527894007962) (lf 3416479)) (node (lf 2617548835) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 3490145)) (node (lf 129204361732267) (lf 113812943986883) (lf 1071986469458493610) (lf 15301927012))) (node (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 1531274456747122708) (lf 140754200232120)) (node (node (lf 837756402579759250) (lf 131956428636256) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 123709890977949) (lf 3490073)) (node (lf 55528357437477) (lf 141300197728433) (lf 128108474425541) (lf 3449251)) (node (lf 11611234469) (lf 8560226109437932765320) (lf 139104127639725) (lf 14630469649))))) (node (node (node (node (node (lf 1335429) (lf 1916945) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 1486230763086635074) (lf 139104396091565)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 121510599237829) (lf 68726792364093)) (node (node (lf 2214830107) (lf 131956697071716) (lf 2214830107) (lf 2214830107)) (lf 106115557187757) (lf 139103053766813) (lf 3227943)) (node (lf 95119098552483) (lf 9445602263833815416992) (lf 130307766132901) (lf 3416479))) (node (node (node (lf 1613957) (lf 131951596797976) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 14832738507) (lf 140203773485263)) (node (node (lf 117110136348821) (lf 12885737536) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 53332287332377) (lf 141304358756543)) (node (lf 86441664369572614550798358) (lf 9298023808194401697964) (lf 69825498701911) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 55531042021443) (lf 62129454243881) (lf 1089622))) (node (node (node (lf 630801) (lf 138549740404776) (lf 630801) (lf 630801)) (lf 8855234388183685070992) (lf 13893198023) (lf 132507057856721)) (node (node (lf 84628054252200188107210772) (lf 119860995244116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433495704) (lf 1558297154291458122) (lf 141304358772929)) (node (lf 53330676293661) (lf 140200686117039) (lf 53332689952801) (lf 3391829)) (node (lf 101716705222821) (lf 125908377247941) (lf 1117024664621449416) (lf 12214919222))) (node (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 1387139475112755220) (lf 8855378520966094717072) (lf 1040439)) (node (node (lf 50031738740763) (lf 17046683734) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 68725718605909) (lf 3383707)) (node (lf 15235063971) (lf 11806208975238779568176) (lf 15369789603) (lf 3457381)) (node (lf 129204361715875) (lf 99135754527527676485877828) (lf 62129722662989) (lf 16107233392)))) (node (node (node (node (lf 1597575) (lf 98966247473176) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 120410416439491) (lf 9298240007368016167084)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 990910679573217476) (lf 1711436585126035516)) (node (node (lf 10805813403) (lf 16107044966) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 139103053717661) (lf 3309867)) (node (lf 125905692565667) (lf 13624713411) (lf 1062977070778040484) (lf 3539325))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 15906513101) (lf 1080995317913600174)) (node (node (lf 7822230220957683957892) (lf 139650862661696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297241) (lf 136904298930389) (lf 140754602934462)) (node (lf 14966595743) (lf 9298023808193998979228) (lf 52232909938719) (lf 3522881)) (node (lf 100617059360931) (lf 55531042086981) (lf 57731139051561) (lf 15301910628))) (node (node (node (lf 1679533) (lf 105565196386356) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 119307280507029) (lf 15705210964) (lf 119307280507029) (lf 119307280507029)) (lf 1414164371881811994) (lf 122610379350171) (lf 141304224686273)) (node (lf 123708011454621) (lf 140200551866551) (lf 12986944728738332016672) (lf 3359067)) (node (lf 6789194545579406164104) (lf 8412670172895966150788) (lf 130307900334283) (lf 13422362631))) (node (node (node (lf 663569) (lf 12214517814) (lf 663569) (lf 663569)) (lf 99517816152213) (lf 14295916739) (lf 13798732086665336766518)) (node (node (lf 120407194837147) (lf 15705260122) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 53332555767837) (lf 3244301)) (node (lf 12013887651) (lf 11806208974138999439392) (lf 1876069) (lf 3408241)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 139104396091627) (lf 10201735192)))) (node (node (node (node (lf 873787397950718084) (lf 109961363914776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 981897982156300482) (lf 9298240007367613317292)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558553) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 10805813397) (lf 16108044400) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 9298167940976811278492) (lf 3424565)) (node (lf 125906229469349) (lf 14161600707) (lf 7449927751) (lf 12080685108))) (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280873) (lf 136903762026649) (lf 141304359002353)) (node (lf 12819095703) (lf 35738356244511) (lf 140202833862863) (lf 3408201)) (node (lf 1384489) (lf 117111478853827) (lf 132506789388457) (lf 1917061))) (node (node (node (lf 647185) (lf 119858847760436) (lf 647185) (lf 647185)) (lf 12282388643) (lf 62127843434569) (lf 1859763)) (node (node (lf 119307280490633) (lf 14630469718) (lf 119307280490633) (lf 119307280490633)) (lf 103916399648939) (lf 999920078253867162) (lf 3162371)) (node (lf 8265006124671624741008) (lf 140200551833759) (lf 123709890961569) (lf 3408225)) (node (lf 1400875) (lf 56630151028807) (lf 129207851638955) (lf 1106006))) (node (node (node (lf 1712273) (lf 12214648886) (lf 1712273) (lf 1712273)) (lf 828761849185206420) (lf 981901281160872082) (lf 136904835801273)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504349) (lf 123709890978005) (lf 3244303)) (node (lf 29139809902627) (lf 106115691323553) (lf 1603338648727093284) (lf 3539313)) (node (lf 3020251173) (lf 128106595131529) (lf 130307900350669) (lf 12885426193)))) (node (node (node (node (lf 565253) (lf 123155503644696) (lf 565253) (lf 565253)) (lf 11745452199) (lf 6241755205) (lf 140203907735787)) (node (node (lf 117110136283283) (lf 12885606464) (lf 117110136283283) (lf 117110136283283)) (lf 35737953443865) (lf 48934106603545) (lf 139104060407996)) (node (node (lf 14832345237) (lf 138554572243056) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 53332690034767) (lf 3359035)) (node (lf 8412526037914533249156) (lf 8338874188302428700867) (lf 62129454243941) (lf 12885991488))) (node (node (node (lf 7379382255801213173892) (lf 125355600674856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 14027448523) (lf 132507192107241)) (node (node (lf 819738705199775878) (lf 131954818023496) (lf 819738705199775878) (lf 819738705199775878)) (lf 136902151184537) (lf 1008925627771322520) (lf 141304358969569)) (node (lf 1318945) (lf 140200686117051) (lf 1008928926708908190) (lf 3162443)) (node (lf 89464347826477860678565896) (lf 125908377182403) (lf 136905372803273) (lf 17046741118))) (node (node (node (lf 1433735) (lf 15704948788) (lf 1433735) (lf 1433735)) (lf 6863008549520194945170) (lf 101553310987325458780586000) (lf 991319)) (node (node (lf 7969822190145161576584) (lf 1917014) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276699) (lf 1810525) (lf 3449251)) (node (lf 2885984291) (lf 9371806279240076607646) (lf 9445746397716005126304) (lf 3514795)) (node (lf 102815948431523) (lf 109964519030918) (lf 1062978719843958954) (lf 835591))) (node (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 105015777091763) (lf 1531272257522401300) (lf 136904768684216)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 121510733455565) (lf 3195163)) (node (lf 55528894308389) (lf 9445602264933595545776) (lf 128108474425509) (lf 3187075)) (node (lf 12684992683) (lf 8560262138234951729288) (lf 139104396091621) (lf 15033171985))))))
set_option maxRecDepth 524288 in
private def p1851744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf454e477d84c61c5e3be8716955f043c1c045f18be217cc0284aad8bfa1a6a379c6f300b12aae10081ee821b043413246f180921d4c3784aa989c6231a546ca8d0c6926f64de82e4954f0c2c34d46818b8a12f4340416b82d605a41724aa589c61a22551c4bd0cfd2a860fe82e4953f07ac1724a9d8b7619ea54dc8d50cc6233254cc5e5151d2a5e0e18384952b19a44624a938b8a1a02548c5c50cfd2a3e31b8a8d8d16183e4c5876e8c070bb417281131275180630186008c1b1834027860e9443022c5104a118b5a2842545ca8b0cce19b44734a8b90de19944404a8990ce19b444446618cbe19844374a87922a2a1633288dc950701340258610950311b4280869d13ca29fe26a820d022625440284a7d844607ba53dc50f0a1a014253cc04d009e0c9253bc49b08f529d613b8273023a02aa539c89305e622a24aac955004e1642538c5c1140d29be31283510d5929b6466866b10d929ae2528a0e94d316cc2ca4a6182fe298450f4a6789ae13641cd841894cb044c26d4a638cd22432379c77f0de529864b9826294bf0e3c20c4a5d804604744d04a5b8046009c24a4a5988f61d9c2bb4a57869e0a2a52ac6b50d55294e35e86788c7b08dc31e4a518b3e15ca527c5e5075a1a24526c9ab08f51d263be874894970b8c32d46dd8c6a1b743b74a498ece15ca3b2c77d0ec91bee3be86fa948f1b0433e4a358f121df451a47398efa1ce2522c5d705d9290e04480fc9483093432d49ef8bca27ba51fc2550cb528f612f865a942f128450b4a3b86620a0a51cc63b0ee71dd43b94a3787b211741f3497d84a6196a3a6c47d0e7f1d344be826488ef004400a84768def1bdc02c44078efe1cfc203475f8d76273a3aec75f0eb91b7e36f808f146b1c5c1324a3382ea15d2518c2a9070928be17c868c8f0b05d44fd46dd8dba1e14344471d8f1e1c741314a2d814a0382515c2fd1453152c3468a2793161d5a512c3310d591b8637085e30ee627da511c3310c6e0b1e30c86ac858b0b1405282c69443273432d4a1f82fe15d250ec5e30ae5286e2538a129433129450bc45d0a911db63be876c942b05fc131897312c1273600880130ad91d1e4e68746837b08dc0de4a138292152a402c7fb0cd22012508c2370c6d283e1d6847a941b14cc2af4a0b82ce196a504c47501f9281e15b867a940b13ec34e49bf829226fa501c41909b9280635b869a93ff1adc34c472f8ada196a372c6e50e5d27f6276847d13561a42496c92d0ec927ee153824d04e527e622e863493ef117431e49f58d6a1a62376c6ed00b127ce04b847e8dd71bac02449f1812e11f24f7c3ad0ae527b617e868c93d7025c13249e9875a15cc3b3847a93cf25cc2ba4329871e10941e743278652012c19349e588da135a4c6c6cf13c62604302898c93c71a7434d850f1341260618f898093c3254420b46158d561abc1a4844e8a1710d4028850b0c29277e21883c893bb22cc25c88d893b710c41e749d393a6276c41a85ad1171276e2d885ab107d274e4e9890693af0c74304860b13ad276618e86070c0a275e49f805113ab0c7c34e431d8d321a6c18e893e81970a7401b80ca93a722fc2d7884493a3274445d85af108127462d085a3106924fe283893e939f0d1435749cd8dba1d5c2a5473b8eea1cea4e5c5e30b19272615c867a938f187c4a9426992e609a24e2c2b90cf9270e2b1865a860b093c182827293830be416749bf88ba153a4dec6570bb526ee3a387870ead26e6153867e936f0c4434f46018c0201424dac31b0d391c263be8708936726b434649b1803e00742bb49af878a16324d0c6051341261e1a28986935b24b438b49ab925a1d224ccc33d133126a612a834f05cd25c617c8970934f0a9c33e49a58e2a1c9a4d1c2b30cf91c563c387148ec71e1c3b149a18c0e014237ec75f0df9267e2df867892ef17144bb4781849e0b9a37fc7810dfd26762f2859f0ae9266e18882e6933309541424997878e01424cac24d054e0a124c9c2f30d191c2e370870a9323104c26e498f8c1601424c6c50d0d31262e3c3878493130acc33d4987849a0a841424985868a0a224c1c46d09ee135a38ec6e50e39260618e80508dc71b8c3a6497f88fe1d9e3b387750e9525f63af871a92f71cdc4bcc7870e8d25de15b867e92eb15dc4b9c6d70e3125c6271868c8e0f1dec383496f8d9a1c7e154867a8dcf1b9c38f4267803a006c133496d855219f239ec6e30e7925ae2fa869a92d312cc33c47358ef61cd24b3c24d054e0a1a4b2c2f904c5258e218805092c30eb42bb495f8242145c21384350bbd257635f84bb0cf9256e18b805092a3109c4a849598b22163c219860300a125562c8858f08660f22227c44f12a9255e0f585e092ab08a403449538d7a1aaa4a8c4290d31253e32c82d909ad25362b3865a9297188c35b86aa9293207c04b8858928f05d42c94945810a196a4a1c12105cd250607d84d68daf1b843b340038006060436b493f8a0a014249ec3150bf924ee2ed85e1041a10a402846f58d6a1aba376c6f50db7012436d86ec927315a420a85de926f000c36bc0490dae1dfc37545fd8bfa17ec0284935882614ec26a49338bca24c617e868a8db3000c02c86d90f021bd2497c6f500b124b636f878892570e4c1c785d89253062413b4927814a124a02dc02300fa044407e805b00a1) (ReplayFast.packedGroup 6 0x2c007800d0e492aa64c58a2e8b4713b455442138b4615da0ecc21303b12c8e006806896431c6439d83e6963f00343a94b1d8f1a1d742a541f782be07dc0ec4b1b925a1a2a58cc4550a9d2c5e25b881a962b0f1424742f584c60bd40bb893696270efc2474b11812611f2587c69d0d36182c49f4b0d8292203a585c5630b1d2c260b481ec960f27542fe831c960b0bc457d4b0384ae09643a84b0181c6135a57fc3a10b25275628389d495fb16cc33d4afb812e2af44d2826495f315ac0f085da95ef0bc40a183689503003c005803294ff158c2fc859287db00dc1f645e78bce116c31a4a658d3a1a6453f84d694b7140434e8699041a11b452d8a8114ca17d430480510226047426d849515eb112452f4a658a021a7434c820d08da296c5408a65023a01444a884db00fa27f2532c20d08da140452d8491092a12cc21983cb00a20e3c53249618b5e2582579c45d09561522578c4a713e12bbe40187df0dd9066e2c8858d0416066a576c23706cd0bd617a8aeb82f6098a574c2370f3927862fa89e114f61a6256bcae708ba2b5c43d4ae791360aa44354ae5922e117445e49e18c16158c34d820903fe164c2ed85df077e112c4f04ae38b662b6422e890e95c326ec23d4adf8ac617d434c869b0b1a10c456ec1210a2522de56e88c9093a22da56ec49b094222c256dc23705320d9a56cc5b911752b4e15f86828ff71fec3d38ad295af0aa44554ad588de0efc1cf4ad39592237a568c4b7159f0abc33e4acd896e2b32564cac90a1e14342fe89810d351cce47b88db0a3a23aa1d8c3b1080f101c3994acd857e19f2565c2af0cf52b2634c869d063e17f2480c25703611ede42b851d10a91bfe37f892e8a5b0bc43db452192021484474852d11b11486290852711ad240648088e70a3a23d2563c1dd0bb91136221844d0801180e0f58602958b029c18c82749587240427188f48c03180402883c70b252afe111822702e52a9e2f885d894c3019c2248a218bc21e7c0f64a15889a0f8a477c8fb09c623ba333c6670cc621da4fec13501f91f9e3f3891680b700242b187bf00b527be22e803707d527a6031863093bf15ac4edc2510cb52766030805d0a81266e23785690cb51fb609c80bc8fd704e4061407184ea09ec128819c807f01c401f47e98fd220bc14b880c8fd30a7c14a88108fcf1794482405b88da158c1df8415092a17643cf84db0bee016a3f2c8f709c623aa3f0c8750f82212a3eec7db0a2e123a3edc493023e123a3ebc25308e2196a3dfc80509fe1efa3e9c38f07761f0a3dec01104a61ef23e8ca2f0d12179442d47cd85f217943e087c9935a1a2a3e3c25f006200cc14447c5809a03f23e1c5d90f3e185a3ccc1630f311f060bf89648f7f1334281879f00a11ef604f87bb84ee09d4104819c8f7311b420a840d099a0f2c24747b7853205fc13147b386660a541b347af90d6095c12c87308f5b10541cf47a389661e862dc867e8f3f176410085e08f3b052414f836e8f3307f40cd479782fa15d23cac5a314c11e4e24d89fc802f1ee400b47918f4e1f1a3c3c7a30f891dfe3cf87c28ef71e643e047798f7a1e423bac7ad0f0d1d4e3dd877e8ea31efc3bd474f8f6e1de2398c7a10ee91c963cb87528e431e4c3a840758f661d3a035c7af0e6101a63ca8724805f1e743904021804200ba020c21700e900fe0108040807b008401e4029804200fa00cc06b00520062007c00f00d1003600680688017002c03440178fce005a3e3c7d7002d1f163e980168f871f3400b47c18f8e005a3c8c7eb002d1e1e3ed80168eff1fa400b477b8fda005a3bcc7e5002d1dd63e880168ea71f1400b47518f82005a3a7c7e1002d1cc63ee80168e4b1f0c00b47218f92005a02fc05f002d017602e8016806b00d400b40338066005a017c02f002d01860308016806300c400b40598ea60162382c77b0e091ba63bd86e88cdf1dfc33747118f0e1d42381c7870e411c063c8874e824f1cc409346f98e621c920fcc77503f119be3bc866e83f31c440fc41278e06049a377c701024d016637c805880931bbc02449578ad6255a367c5af142916862d089e88d03022451046158b4a27ba235c0350c2911a636789d888bf0b0434043db849e266a0d3c5a3143d060e00e8182830b00740c2402b8056069a016c02d07b50ec600f83b08767007c1d9403980de117a00cc0190071119e3668aa6860b0acc182407580ea2afa013c02713bd119601389da87c700d41f143df806a0f7a1f0c03507c10f3601383cc808300bc020407780ee11aa227c07708c9092e03b8468815301dc2334023804602a2056c023015902ae01180aa815f008c057424780ea091a122c0750489054603a824a80e701cc0a8415780e6055a01ec02f007905660398158807f00bc01f415380e6054a1e4c035089d02f601880bc818300c406040bf806202fa0d9c0330365030e01880c28493009c1e440b1804602c20d0c0750491009601281a082ab01cc0aa41b5806606d20d8c03303610f3e01383ce8797009c1e543d1804e0f420cec0250339067e012819e833700940cd4a5f884a297a194c02706512b062dd867e957f07ec1244abd82920a6c1b44abb809e0cba55cc41309a92ade20985de956b104c2ec465188a2110c328464d8c9a11143294ab38826114a01dc03b01c11c7638e868a9563)) (q (ReplayFast.packedGroup 6 0x1ab2626c0111899313e2f28688989b058453a4c4b875a13b4613415d82ba15d2624c5af006e0a7c0a4823708ba153c3ac875b0e121ce43b981bf07da15c44fb4b1985362c62623c24d16c131162f78698928f178c4a347d3877e1f4a621c6310bb513d627a83a908f53106157867e8ddb08c43764c3f8bd608d431b4901850a2404144494188ea25024e5c3a113952ea64f689ab175130f6179868a987710dc21e86349873105426a4a2394460d9a61bc23706dd30d614e847e98670d944fb4c3184ee01ec53a439987320f8a0e2c28b038a0a12617c0fb05d5309e2f28c270ae530b61c983ce985703ec26d4c2989da12942d04c278dae1e2c3444c2587260f2a611c2910f292fa61c98be8928b021c4a24c2188da196a589c46f1625307e07080df00f6030a60ec0a50921279e2d7817f13ce14b260dc5c118330ab433d4b5392562d4a60bc6e506cd30561438bb70509304e0f585de981b09dc139811d181930461278273061f0c341878050981f09442b3827704e6163c2c8811d0866303610680509817096c12e877a9813159c2c94c0788ea11cc3bd4c05886a04840284c038d3a1a6418a89a0980317f4191869c97ff0d2435747f38fe60034005800f0ef52ff600f801d0af12df62368b7d13c92fe624d809917f226ec23e4bfb810e1fb23f7c7ef001a003c005872097f3051c277854a96eb19641418287026e02f2056c40316ea0ffa040c08101592fde08e802297eb23844448adb113d2fce3368bee97e32174335884a97df19ac46e496387ea009a376c2350dd90016002896292b700144ad4b73800a2dca5aec00516b9263e002898e96f700145bd4aad800a2ab2564c0051591265e002899694cb00145324b0f800a2c3a583c005160d0c76002831c950300145404601800a18024f0c00513c1180e002860280bf001402f49d9800a2762553c005154d1efe00287be80bb001402e4031800a00c23e3c0050f8d01860028060806700140194035800a00d253dc00514f517c600285f094eb001453a49e3800a278a285c0050a15268600289a0931b00144c649d7800a275a4c0c005130111a60028468927f001449f4959800a2562028c00500a124ee002893a8bfb00142fe493d800a24f25f6c121022a0ba25f5c6630ea12fa621983ca97cf12d406d4b8197021e425f2c425082d2f8e10281a097c3044c07e41f383e6083a5efc1fd03d92f7618d811b0d392f6e08a80fe97b32e3c3bd4bd784ea09e415b819c874f1ae434c40c785fa1a4a001c3af074e000a05ac0b5018d2f562df8b7692c3025c4b04b4b969625925e9c6b70d5925fe09880bc92c30eb44bf896096ef12e433c412781ce0cdc093446388c62dda5e8c77314212f3e1788794979b06c410f82ec9797089c3564ba38362089c5d143a5874a15da5e4c4bf0cf92f1e25786bf0cf92f1635b86ae97871b0433d4bc189da11ea5dfc4d5177b11442ec4bbb8c4e14ec35946438d66190c3574bb9869e1aca5dbc22503612ed611381b0976708dc17e8a8e976308dc1b3868b175f262c3934bad8d8a0d143564bab89ce1a325d4c4e708f92e9e11b8aeb88ba18ea17dc2fb15d5012602480748ea707a417640498cba1d4a00cc04900312e96393898b13d92e8e10f85da974307a41a882ec973f04ac0614b1985fa025c27684a70e9927c62928b188e7f025c24f873f13e12d662f2869292c305fc4b0430386062d625cec46d09292e6e04b8b5e973308741234af7866e2bda085c36d02160d9a5cbc6b90d552e5629986ae9727147450b4b918a6e252a39ec6d513451cb639e872c971f19ac03a4b8d858219f25c5c55f0ce2156a3e4c7c904c91ece11b87b29713198c03a4b8781c203745c2c12b02a92e0e24d874782921d1c4f847a782920bf42a88a270d25002619f86c10d5d001600287a6800f179400b40058012001c0028b818cd201d25bfc65902aa04a409784d696fb112426d412f825e05525bdc5f90bee01425bcc0a504e92dde2df840296eb0e5c22083e296e70c84191805092c71a6c34c83210646258a5b8c4e115e111fe24f80970e7e11fa1c6c38d07c52dbe24f89f096db0b9c0ff82ec95571e04175822115552dae0cb858e96d305fc5b347638ec61dba3cbc0390f2e1d0a5b3c7650ae92d961a782e490032004006800b0ee9000e0bc800296c70d5c05e4b61854e0a0a5afc2f909ce1d32048c09104c91df617e829b0ef9265e24884930242265a4adcac512b5288632b8a2096bb0034007803092e725cc10942438486193a37cc6f90f1d27ae14d89ea96b70fbc1c683ca931f18244c74aed85e22bb2596c25716592d662f5868a96af0a7c0a4836c96ab0e3c5a9c42507951e5e3cb86da963b2cac24a46e9963a28ba024c6e900912bfe0ba8afe96a311b42808490969f12f43d04b4d8b1e164c2dc8248969726b45174b498b7e19fa5a3c59d0cfd2d162718b43945e289c2a44b0585362c125a0c0bb05092cfe12c82570efd1d56380875495b70bc456d4b3d89662c52597cb2f09a92cee2c987990bbd2ce623a82590cb5039627280e4966f0bc455e4b3584ae2cce2b5865a9663095c4a640e581ca13221f4c03707d12cbe09a84da965b06bc1414b2b822201f401142f78e061c9a086c2f702192ca60eb85da88ab11541ea83ea964f108c2274b2585e605241b447f18fe2) (q (ReplayFast.packedGroup 6 0x23dc4518a110ec6084a6a7c90711a223f42768a589a9b2fcc437866910ed33b66a6840919d9353626c82d50d3d352e00a8249084a10ac1ef84529a930d3c43e4d478ae624126a2c9310d1222746a1c4ed114521f632f887d0cda238a6a0c4d508da0f3c1e6842b07de114a68ec4130cbb246432e890c8a2b08a468e855b0ab204b4352800d0a2a104c5f44b1f8cbe2c7a65ec30f197934fe09b813105d934f6026804f065934ee0708ac1007d06ee0bf8299037530e62398c389a730c84303869a924711b45be8a5f09b516de32f8922842f14042368b0f0d3217d44c78113023a2df426d8a5f092907ee327864b042e07ec2db82449a6f195c13b4d358316255200cc147029200624f7c829123e27bc47f4d3389ce27b2698c033051534be12b805c97a718945e94d2d8052073a695c35506ae003a694c4930fb6008a067c495019e123a693cb05104534961ab80bb0515348e1ab80b905112d7e04b888316be22b2690c00f0e9d347e68e8d1e87470e841d14d1f82761144114800b001e1d4268ec451027608a40064d1b882a332a68cc237151d2c06007800b001a1e42101c4df160106860e981d10406068268bc6270d65345612682a31935344e53a80ab00960672674c203048d197e32f8ce89a23064413b4d0f833230342c94d0d857a0dfc1c0824102360142324ca6f0d5a188c65146458d2e09d405089a08633019c032805101fe104c18c81510c1a083a18cc6490c8a083a18bc319062e0142684cd0909ad342e23689e51a131354079840d00a1341e32a85e10f3e2c2262bc47308ea01d24e4c9c918ae27124d2c367134a098a682c2af055a00f2681c5c509660ab433f4d0196ea06ac019460593c6181465a4cff896616fc5294cfd85de0bc44d48890996b1a6c34c850d16e52b8627083ad15c232d267dc1ff03e133e60c5859095931b345644b57846e2d5a67bc69d0d3218163028b728ff7239436687fa99eb18a446f4cf3807a0fea0f3c1e7001933c6100869a99df14fc359430991ba198c473430786120c1c0284ced8d3e33ae18a831300a133a632e88dc99cf0cf41414ce581fe0144099831319c7077c1724c0585c23312402c805180930364028c0c982320146084c03900a300a607c805181d0016402800492b720144ad4b73900a2dca5aec80516b9263e402898e96f720145bd4aad900a2ab2564c8051591265e402899694cb20145324b0f900a2c3a52dc80514b52c1e4028b06863b201418e4601900a18024f0c80513c1180e4028602801b2014006400b900a002a007c805001d29ee4028a7a8be320142f84a5d900a29724f1c80513c5142e402850a934320144d0498d900a26324ebc80513ad11ae402846a930320144c04469900a11a249fc805127d25664028958807b201401e4029900a00a21e4c8050791014640280509277201449d45fd900a17f249ec80512792f6e17582e502662f6a670c231042a18e266fc8050a0613fc0284cdd814a046408d8b790cb21242048c29b0121336e4028b730d36082c13c4b1f900a003c58f4cd98d5a32141454cd7900a29ec3094561900a065c5b58591086630322aec55d0ac210b4054430f900a0c3a66ac20919a704841954cd1841a082c13d4b23900a003c5914a0d89ce13b441d8a0d1079333e649890c994f04546534ccd89fe136a665c5df0bb2088c0f64cc9900a0034005800f005d331e2ec8cc70bb92a9e402861f154e17743568cc78ad6331611081ec99872014282850716e62ab2600c80518021a62660c11f04e92c5640286cd160d111e40283c5162a16342c887db086a082c0284395888e0e5420b4cbf802602f2653c131194d32f607982ea99770d5c1aa87f09973188c3554cb7893a293a65ac49b0a3a1522417c88f02fe20c23f0c7e1105d32ce1478299105d32c609b8358995f137426a811501f932b60258518995722542f2888e9953025c3e44ca7810603f2652c29706662c92651c80500162d72650c8cd193f217447c88a71632208a2d1c5a31192139c4744423887e108c1254c9d8652137426a8115086214623a3c4a70e8d326e0d68282993304741974c97855a0bb40b481b0992b04e46424aed8a5a26945764c9386aa323a648c6270d55323e31486ac991b08a43174c8b900a0034007800b0ef132260ba899c990f189c46f479591b6227c470883905fa179414c8794990b089c5404c4b9632206a540c805150118b6314890c8c57201408880508a2b18ac033862c8a23144402685148f2f01bc3cb4c138b56312a001c01d00051f4e1c987d295df1ec45774bcf85322f3a4f8c4a113e10bee14c82fa88ab128422a4a6188a229825f4c56b18252d9612a8b6495ab159456a4b09843e2c222c0c58117d12f7e0b18bde99070ffc2208402990331f463fc627121931f6402800d0016003c03a4c7b85321f3263cc805001a002c007877e92ff020c4bf4a81801a2a0263bc2af169d31d61508345050531ce2768a7698e300440c88a7498df0bf4636c28f04c531ae12d865a837f00dc14f81be98d30e6c20b4c6784aa0d3c1414c31849a29d4618801118290e8e0ba859085eb13d41d182f48f930be43e44c6585e61eca631c5bb18b9318615a827698bf0be43454c5d896e316e160867e95a71b4c5694c598d822b3262bc4bd0b9131560b1819c98a706ac1414c51867e) (ReplayFast.packedGroup 6 0x19a458047e796a61f9c1e54cc788da135426b8b55141619823e2c3290b6a0dcc3e28d6b09aa29842288c2d0fcf013c66347c586521f1400784db079e19541dec04f19950dce1148ac7198d0b26109837305920ef41df892301f61d3a1dec21306e6162416483bd1a4215f46a485b90a6230ac3f38a8b04aa35cc32d47e798561f9a6a4cd4905912af64a0855309a90ef603382210436357c52f8c2b09b6017c16a80f3077a2af26a4cd490b6d360e0058449185536063a78c2b88ea30aa4adc24d0542256c13943e9917a210c48688df07d220926bfc68d1afb13b446742c9859210fa6bdc66318f935c60058b1e8a6310941c7824885930b241b98213068e15f46b8853097df2fbc43745319a4214c429d8d66957b083c02842c9859210fa1f4c3d907d10b2669083730afa084c19882c9077e11b449180e3141614c4353853b0a66085c32d808901fa017c3bf8779004200c40178775021e0d641798a4104fe0b3c65d80d90e061fbc3938abc85930dcc2c4857d04260b2429d8a5f0d8635c432d84db011227f40268b4d1a5635da6bcc8890cd222426bbcbf310f135c62398d5b88ea1d3a690c06514be16d2610c2f1059d0a0606d828101c12d46492866312250b2610982c916a211cc23a8d5f00ba0d625a8c4d709aa04cc52f866780ce0d62164c3730b1215f410983570a6219642398475006600840188553050e136450580fd009a044c0878249169a09e41fa85bd01b60b22298c65b09ae1354044855286e70dcc298833f0a2914c6333846d06e6084c49180fb0aa6135416f8d530a622d441ae805f072630825a8c3510fcf35b4690453186960d3c3f385311a411f9e236865b072627622a9ca5f071e01821b9c6671aa611b43f3869f12461a64505837316a20fd45aa84d50d4e154c6ad835a9adf093413b482f905e21326b1c46d1ac613626b4c6d312d9358e50584908fcf1f9c21f4beb810602f23f3c6670426248c0998beb0a761aa435385331a96359c1d0859d04360d1c327891b120a1f9c2b986d70f1629cc6ae4d4b87e610ac2274beb8cce248c0998a0b08da1354212838f1a95199e6b78d69042635c43338d7104aa2fac2398d62894b129446c4beb8ada28fc23a8beb18ad35d60188c1497132e243a84d7388e61d3a6b8c3290b6a35b46b34d6f99da35a61098d61065216d421f83291ada1f146b44d6d8a7613546b5c47308ea01826b4c2c51acd1f16007800b0f8a0f3a6b3c00f1acb002c3a74a0b80fa282a6b0cd61087d358e1c9865a9ac30d546a64d5f88e611d402f4d5d8fce1a2a6adc0670a813566026804f0655355e45282fd10b50bde5f882f70cd621e217bc89111c60bdc4e04d5590f619b44704d53827604cc4f24d51846e22926a5c6610795351e1a88353001935063f3891a99db0d4421f4a0d845208842ed42138426283421f46678cce2472506c4531a9916d609d813309b1114e1ab83550019084e10984530b6a0fd4032846d00222df42488a0b822203f22dac2130b6a114c5068a0a83e3012c0f84a0d88da01940338b3106bd282e032821308a6005400883cb009a03f45be45b588a611b41098065002214ec49a84d516fa102422580fd022216d4330c3f5092116d623680150796159c24885b50ce21aaa2dac65b04ae1982229c0150b6a159c2c48453081225365a686c29233210444888a715b6217206fc0dd01be045c05748e391f22244453885d166e208a361c65f0d86238a229c453087d244618b82a104e5114e2da85890ace084c0328015002214ec16280fd009a2d3412483ef07e6114c313865c8d87197c334891086330c6446545b5842601941948011002a0f3c02680fd058a013c26c8451198e1452162c53b09b1084e12d85b508da25341098015058a16fc1e58425060a10fa2e1c9050aee156642f817f108510fe5068308858b16d421f844917d2084c1628514887f084c2da82c508da13542098514858b2df4079846d00ca005429d8305081210fc1e583f507ee170c16286c30ab10b161a78051067e055424882c5183e2cac0c68c108b6b084c00a85b50b7e16cc1e645b5842624642db85b50a76188c6a54919802a084c194830519d916de68e85b6860b14ec3118d408427096c6a3846d129a084c182844919d90c1612d89191a8e11b45be82d501e60b8400a801109aa10241e5805107ea0fdc2e2849114160c121bbc92111c2149c47e430580ce0194107815106ea0ddc19e8305183e008a6a3c919042600546a385b9049210946764d4f836605ca6a3c213065233b268ec663150d33b65f4851497a31d946a3487f91ca19b443f4a0d8cd22a1a48ccd1d17d21972330c6611231145646f866512390c6627688f68427096c0338015069e14ec6a482130ace16e42c485bb0cb606cc236817304920b8421284d8842714ec6768d49067e096c008821316fa11b417082d501e6135432d84090896059c61286ab0b8a0c62109c0150a7633b46a4833f069e096c033806506620e842ce83cf06520f34026804f08562fa426a84d91a820fd42e2865505c21a9428a81b302aa05cc0ba80251392246c109876b8ed6283440c84a31191283624d849f103d1dae46c88c5094e206a109c7e70c32353c109889d1196206446488370ae61d8e5ab86e50ed5084e486821308f61d2c454884317a22412109c4ed141a)))) (q (q (ReplayFast.packedGroup 6 0x16741e7846d091a140466f8d410e5e10fc1a7833f10fe2df442f80c711511cbe12787c5031a1cba581c24f1605365e2d985bf07950b7e2398d9705bd33b626e81150a3124ae1c9838f08e6177c506892b05c2137409d8cec9b2f0d4429d800e9b2b078c2ef42df89ba0b7c32d40c18182196a6c9c35d1a3f04ec68f4d8f8afa196a581c25b033d2ace29d862715651f1612787c485a70b4c2db494d83be1d3a16eca0d03c6176c2ef84130c610b4e58f808481830b74169820e810b084c21880c10afa16240428a0d129a364c6c78b4d151611b432d8d1d1605364e00a81f314c204ec0074963890e258a6c7c94d0b6d35c601081ce929b0214060857d141a1624109843109be25340f986c30b6616ec5a6846d0a06121c2808cdf0cb635c41408d8f06922adc1b84d8f86620c9c0a8820f03ae2fc4544887f09a33644268428185020d646c2c6c1134535c61988357068a29046c2825704b22cfc6648c8b1b221c9400b806915b634865d7868c929b133435485d88ea309cc13d825301550dc612f8a431322002a0f9c47303e50a0632d89df04a601720f9c013082a3482042c085087d04be27e8050810b02143a88280810b10fc109894d19be121c246850301820f1427b82810276132c2c4857d0d4e14ec36185bb0cfa00fc042834706e20dd400681f2810b196c13f813b025e02141ac4ab980be35c2140c2130502004c2398ab89b1b047c090827885030a0428a4d8b854635ba140c213129a0304236857d050235326b9c85f145e224a140c3550501253606085890afa25341094911849a24426a5c17300bd2536218894c93af1aec4eb4af9854a35ba140cd731b0a196a060c2130502030409d84cd06e62be44958ced88a2003a57cc28104260304266837302762be466f8ab708620e842ce83cb19da10fc280813b09be14ec6c54ced8b7e1b0a57cc43108ca30b400a8a61001d0306060843e956f0784006856b156d030610982810592352c1db8cdf0a0212341f983f707ea10c45ad84df0742167467680c106920d1c6c68627001a362a060ccdf0a0211b46c7887d0b8a030411486a506b232c433e812d0266036c16184dd13be17443eb805c8183337c280850309ee11b426f833115f21aac33980c1026e04cc02e808d0f7a195c2ed81d710fe2fc454482f909a328bc37c82cc818305541ac80e1141a0dcc02f80c10cae13440464d9185f20bcc4274d8f89be16741ab83551b1a189c2298d8a9b1b2acc57c8d8b9916002c00b8c2700d5352e1948465002611cc6904ced8502187c4a986c286bf223c4c988a4859310c41e88b55079611b428184dd00260b22140c51504260d7c280848709ee11b421884df07421674140813b0d4e1aa429d8d4b19da362c007800b191600341e5806b0b7e309c00b4d8b8cfa086c1aa83470c9e362c0098015076e0e4c32d825f056e17226c5c3a10b3a0f2c2e2887f1b13350434486610f121c9c3b28573111e21d4452890718ca20fa042c65b1b121f5c0428d869b13017c06182511b0f036c1614ced8a7604ec676800f001a3592676c35510f90a061af846d04260a040098ab9871e3482140c35f08da347c1098cdf0a02121c246850309ee10c41e583f719da35cc36185bf0b8a0a0436086ab08962ae2140c35902aa05441408d850cb615b44e6816d02e2059c05e820f12ce0c9a6c2c25704b20182330cd410cc135ee4e68d209ae7347c52f800b1a430ef426e4d1f80ca04cc52f84dc99db084c1af850308da019c0318a5f1573137434080fc86bf084c218832908ca30b41e8801308e60fd41de8ab909f6137409d8ced1a3e1504033835b06be1b344b64d1f8b6e33b6239801500261a9c29d8d2b0d362f465b98a3c9573084c21883d108ca0ca41d08ab909be16745e885b694e729cc3464bd18b7e246c6a0868916fb2f443c44ab980260ef423984dd0ea314ec6958d4c8cc3262c344891a877b0454164c13301f9084e10982c9077a1d442be8a0d0cc20efc2368d5316fa2ae46c180611ae216cc3188ced0bb52df62368ab90d52176c16e865a957311b44f282df138519863a88d210cc216e42db46618cc204ec1de82c90ea215f45068d210a622df42288ab91ae1198669082c90ea215f42c483bd187219842068b4d0b6d33b616e89c28f8b0c3c13c47519ae61f146a983bd0ea233b46c182c90426347c1db8b889a3f354c5aa8b7d08a235ec68f4d738f8a354c1de875119da0d3c29d87f31ac319ac63e4ced99da0ef23a8c3bd0592084c61c89410f22348433287509a430ef458fc34f1a991f161de82c904260ca42da8c2b0cc21f145be86a908a2003c1e68061163e16fc3184b7d8bb2177432a82e109b51f16114892b00bd198626a84d90caa0b842ef43bd877a354c16486610afa283410983bf0f8a298400587e68f8b11b450687c4957316cc31847c58f8a135420987e78f2219a463e43bd859219842be8a0d04260ef409d8a61001e09242dc813b1ae10ef616486610afa28341098c39049216e41de80490f8b11d455c800a877b04cc02e847509ad092629883bd049119866b0821305921f146a9846d198e3484009800b16fa114450586610fcd34866b0821305921f146a98d2108da35cc1db80611af61d426b9cb5509b603f4026804b1a9330946654d2184260b243e28d531ac211b449a8b5398fa) (q (ReplayFast.packedGroup 6 0x19dc5908de3155e136a358c589078e1b0410980850d5a1abc29d853d0a363164236857d0cb616e42d98b9512da092426f8cdf099a21ac43c86b11aa921e656c88f911ba217457184a1168521ae6d78d9f0016097a358c85f145e1e343ae88fb117a19a4579881a849311b42488d9d00fe1ac412f86290019084e4d182b3062e122c13d40f18d86034c236857d0cb616e42dd85b30b1202145ca8249064e03c426f850319be17541098d788e9719a444442138426378443f42139a7a1d2c1098bf1145e1e3c372887904be022426e853d0a76002c697886a90f3367c435c8791afe19b45fa8838842709f412b825912561ebc39287911486117425082131685175626686b31b4a18a42ea82f782a2083a078c6c301a611b42be85b30b76196c0428b95049216e41d0859d10d619c425b867716421abc3568de309b62cbc29d80e301e22fac64287c7051205bc2ef891b05ee35fe4498879066622a2435c46d0922023c43588851062225c4468891112a2134444888307b2117425082fd1afd21ae03f886b0ef2095c43f486b90d634f64878cb38cd22382435cd9100fe023c4358841114e01d442e829904ae099443b87150e4e1eca590c6710cee1abc35686b10a7a14ec3148ddb0016003412f486b9b22023c3a58d8917e221ac335886e90d721ac41a883307b211742508cb31a7921ae435889b10d20f6422e84a1052234f2435c66b053221ac13283d908ba12845904d8980fe023c13e8b3f04ae1ebc03487250f220f6422e84a11aff0a6469ecb2104c91d2e47c8de904ae09643ba424994821f5c1288bd881a702143618b95074216741248465079e0f34194804d009e0fd42df85c501a61b044d186af0d5a34f429e8b9906fe0e0c15f815281a72e543a580d3033b0674447882f111a221c6dd8888833b067446588d3184e23420cec19d1afe242442388e510c605fc6dd4d7f9bbe1e243a48a7711b628de61388e0833b35fc47e40d38e9635640268de3009e28dc5ca804f0cb611d40698175033a058c0b085df16c223ec6c4890911ca234c6ddc49b14b11d2e5ca8dd70e9636ec46588d3119a23446f6c837113a214c6e3c5e5179d36ee6f38d7f09da25d64848847115a218c0bf89750a5935fe47f88f7107a216463d88a28e9735640268de3009e1d2c51bc6551b3a09e40b38bd68e972e546eb804f0cb611d40698175033a058c2ef874b1196234c464889d0aee0bcc4968d7e8e9723ec276891a84931b0c042857d0b1216cc2dc8b4d004e14c40268de30cb61d2c36086af0d5a14f429d8dbb049218ba3a5c59d074202143618b950b6616e42be80270a6216245a6804d1bc6196c2dd847501a637b43a548b7894a221444b888d1122221c44a8dc711111d2e252874b08f636f2252c8b711661294462474b8e961d2439d87891bbe28da6f6c6c3010a2e546dc86691bd736c44664db99b7223926f4c66b10e5379e48f84ed11f936c66d8891281a7013c0268de51ab21b0415989a30d5a09dc53a80d317320e126f2c27904e60ae40554de38cb2136c5978a42972b1afc5ca4de184ae09643bc4ddf8d1a364442689ed110528de48988e5123e23fc51b88c09b8736446e1884c9bbb29cc48d40cd8506033414544b1896230726edca8119460a226ecc0830061375e44b888d09da221a6a5c1390262136229ac5351a9613620fdc1fb0bb5352e094855e977f104c5df41e783ce352a5dec41317790a8e12682a304e5352e2ed8c851a9618c26eacc850511374e26b84db0a76297a6e8c66d11b9373e3598da509b1373640c883715d222724f9c8c910b227cc40f42d1914e30dc42041d985a207641674dcb9072238461b889e9b9317540f084d901de01426e3c45d07b22f044bd83e69b8b018c032862f0d65370e17e8882955f044c5574c0798fa0a2c3358c069b83246c47d8bc1119d36fe32c81af051536f654a88cc9b77196455f8d5e9b73236427688c4849314c41248daf00192ae629d8ab88d63297c6d2853b0d6136de6bf88fa9b6736cc4364d519aa220fa6dac07b006136ce199889c9b6313b447c4daf8bb2088c2ef4ac78c522b1a0c3c18702e536b644a8a2f10c134be31481dd0bb503de07b805c9257096469742ab855624aa6d5c573125a317a155c1ad05060a2c1558bea9b531acc6d284d49b4f064c1394b5b98be2162169c2d312462d6c2484da58896297a6d1c2f905a136862b581e70bb5367e2b581e10bbd367626a8b5b09b5366e4728be78cd2244a5cfc65905160a0c1528bfa96bb0a141418031035e328a5adc135141507062e582a31b160704144492b80162d74540828a8f7b03843de8b9f01b9156e26c855b0252358a3b1cb55079610c426a472f82fe218a16fc23f0c9d0b7600580fc85a71354663806514bd030644b88ff115a218c59b8828810b02140608473071e0e4c4958d1f147e0b7c54542138a361372060c2d3010a084c2188d970e5e1d8c2be85890b762d342368cdf01820b723b1c72f042610c41698d97010a0e842ce8b5b079e0f2c27b8503091a140466f83f707e6171421f833106a20cfc1a98ab302aa2adc00588011946322c63c8b23002e01ac5f385e50ae61d8c3f7472f842610c41698d97010a1cbc2be85890b762d342368cdf0182366651f8a8a81830d4419f815101811cbe109843105a6365c04284df0742) (ReplayFast.packedGroup 6 0x136c16c80f3165e30ac3618027010a0f04260853b001a134c6c7865b02ce05b411d83cf079a013c1fa832f0d8225b46bb423b84760fd42488bf7019a35da11dc3cb0b92013c1978c5904760af469644d38d7a29ba260c0230a290b5e51f8d4e83cf008c01280f1010a079c55e848b04b6338a0f3caf51b02096c17281710cb5008e361802501e2021401182d71282135426b8d09129e03e410481e704d21aca0f3c4251b2e104c5c4856b03cd0b5e04280f10b96134c01182d709822e0216bc08501e2172c2ea808501e2172c01284490b8e0b5c32d44d380461b0c01280f10b6616fc5aa84db05b6177430f860080471b0c01280f1004e02142e1862b0d3e134c4a084d71a121c9402f805d004201843bc80f303c60b944de82550c622e5400486af0eea1dfc5bf86710ce6307c011872109221b1658c878689a7021407885c3004a1b142608075006600c426984db0e5e195c145866b0ef5134e26982e7135219ac60546c5810a03c42e186c50ba91cbe52585de8d8b134c173825d171118ae04280f10b861b0c30086bd0c3e1ab2300c6c30b6603c42df8b550bab30ac5c445cb97d2134c02445c78cae134c52245c384b62a7a16bc25d05ae017c621404984b60122260c53d04ba03ec5d08d82839706ac14181cb02e50b7e31286c505bd122e26a84d7084a03cc02843c195ea3602182c25d0cb5009607880850caa1964236847509160ca40128be91b5e00cc018806100ba301a012c43f0d8611b424583cd0b8a16fc1fb83f5079e013c02680f1004e02141d0897313ea2e54012846d08ea02bc32c86550b3a35044a683c10ce61b0448281550ae603843b4876b0609122e23686c308ea03c42dc853109162fa44968c5689171b0c24586990d6a1452258c6631239122e32a86c308da16245a6804d01e2009c0428d5b087e11b423a80af0b7216ec2d985890cb219541d0859d172a25cc1e086710ce61b040aa8d3b07d312941f4897b1b810f0635786ad0a762afc31743058dc63702138c72f108d08f66f388d08353245c4548c37108501260f582ec804f03c4042824f004e0124218848d19be0c3c55087c48093009c23680f1049e012411e81a907ea122c33b8b5504ee196c6158b2f02ce017c0e0c0610fcd06a602480f1004e11b411e8085092206a43b18b55087e11b4248809f049e14ec3e08d4c8353029c11e824f07820c3c02882e50cb6077c0f1856c809303c401381a907ea122c1388b551856070412785cb060a062402443058b96318426041c1804e11b40d483f501e2122c1388b55185602142588443038221f2138c589078e1f1211ec24f1b1d06a6013846d0922027c02480f1004e11b40428c1d0922029c04f82710b8610941e080290b962cbc11e81a9060a16da2e1c24f0ba909c611e824f0afa16241e38601061e170a11ec24f0c56171c1e08049061e338c02841a9849e062400681e5035208f41728271039d18ae12783c70bab0c3c02885c38baa0b92013c0f1010a170c2188465004e0c3c3c080fb0c5525d66a089050ae61b5c3c58d5d123525ce07c853d1b9d25363c3806b002e1de43ba87910bca126c5248bc08b8703c404285c3129a258e53188de929b30ac5f48b80925b19a43c847c1932a0a9c6a58b5c8c57162412783c3061e1f1417287810c5617560f1894c8b87093c2128329061e162417287810f8a03ec31581e303be154a221cd4b01790b4e2368d9d092109266da8c14842721244328dc7115d05962368d9d1246297c0328a0a815302a403284431ac503c621f80d381a61b0c35a8a5b0d321a6c2188465127e08242be8b4c81a7021436183a10b3a034c078896304260fd42e28165148e1b0414682b305521abc356853d0a76092426f8cdf099a21fc54482d3120e2114430817f16950b4e3e887890eca1c5c2e186291b3e002c3f8806b0f8201a2124c6af0a7614f4356846d05a612441248d9d04d3174432d421388da2d541e58763009a10c4666853d0a7636744fe82dd09221a0431486710d59059607880850d86034c4b18213074216742e2816512ea225a0b2c6c30b8a021406980f112c6084c193846d074209a426f8cdf02ca1754447882f11222254655884d1106267449680c68bab0c9c6ef87890eca1c5c43585d5120e2114455852d10c121ae4818841114e14b442e45d58b3a21ac2e18ac71b3e05440d8819f041e175459f825900d601a429687248bab196c14185d30ce61ab20b2c4cd0baa1acc0cf8da50ba2059432d42698b8a0fd44b1821308da0e841698491011e36744b9888f106220bc4488895109a220c4ce82fd053209a24b9c973121e240c42088a718f621724b9ca43120e2114455886102fe25cc2964a438b3a290c5f886b10bca36aa557c92d0ae5290e521807f04ae01ac3e380690e4a0a343e64a438cb617442b586ad1b6a19cc60a496388da16fc6cb86bd0c862d540268ccd0d5a14f429d862505b9084e236821316aa0f2c2e4804d0862356415b8de31b3a09d243cc66911c9084e2e2846d042612341f78d4c90d7309c358c66b10e90fbe12682a71ade196c0b387ba84270fcc1f783f508da0b4c2488ab313be027c6da805f00ba01d44ca866b0fe503c636180d308da02142be8589078e196c07886c10d5e1ab429e853b042621e44b6824919be1334435891b0d62224a43cc6c112c6))) (q (ReplayFast.packedGroup 6 0x287429d844e881b0134027840c943b187c35542f780960bda206c40d00a112b623984ac941323946dc889f13262222206c40d154d27f63538c0509b927d6049800293b317f428389bd927a1a724becb2b092125ee211824b088a1762488c0fb00c121f628286988563082410281ce844b0ac418d8505127e064c120887d122209cc12881b5044a087c1bf8695041d1d46158831b0a0224fc28381930ea125d612583fa928f330c60046f98f3e1be23bdccd119bd18862368947014a18843bd8cde861b0c3466f497388e611d4680494f822e046413a494d8c9e2c9c2ee4923924619824a3c4b518391dee66880228c8f191c3bd89a09283135450484d8925b076c17249278a02278c62286991342297408989231739241e007880090fb0ac40c981ce860b273418240eb85e230841b5814701d51fae0718c2080db01bc03685508f8b095c629430d861a064c12782728f8300542b48d1a8f5b00bc51787248f0322444c988a68ef704642af47698f0e13b43ba474f849e32f4028472f8ad6096c301412f84ba04ba37cccdf1a151bd60058b22895b15a43d642d988da12b416c46e38b3a0e8450e8022821f07f462a4073821e01ca365c04f1a1d198604f8b9c8cbb245c47d8ae50c6918c626e811516f518ae1798d188c4312d42db4601816e00c2124c24d0b2609dc2b28567049117562c385f71819172e050827a8b6f11b4493457d8e2a262c62f894712c915ce1fa8cdf1639132e62b897d00e90bde23680a705ed130617c82cc884b161401143f599be27921f4c53b19710f46189893e879f09746174329936e066449f42f799be1252097c0fb12822db417384dd19be04bc09084270a310ba612a8c0a825f13e409742e3882618842ec423384662bba16cc4f7091d078e5b68cde81e3013c65640d38f020bac11081ee810b15942b38030804b11cc00780f909b9008e01280850046078c3614023804610c406980f1079e11cc01280850d8610fc5ca8c9c81e3009404286c301e2078e37a843e81e31b0c0f180f1071e11cc0698025004610c4042843f172a33b2066c0cd0361078e2c4857d01a600940118431010a078c36185b9169a2e54357853108e61ad4676425f80be18ba11dc8c908ba22c20f1c5890afa034c01184310b6e2d342398d9881a7009401184df010a0e842ce846d0a06123466f85010d8610fc35786430d6619cc36081e30476034c009838f09ba038c07e806500c618bc49c81d703fe07f413d8d9b05b2097c3348a3684bf243c453885d11220bf412f8b5885b3216c447835f04bf1be46d1423b8d860094011843103c610fc04286af0d8219cc32184f719be1234281848708da08ec1fb83b70b8a097c07d80f902aa03845f582d9050a353216ccb0304b60b64171805f05ed097e212855916d908ee6128a3f1a99078e23683bf1b1e03c412a8d4c833b064c13b40db83fe177a038c845123e241c44a8861104e05fc14e8b4a804b08ec0f180230996146c21884df010a0e842ce843f172a009449f8501063a1ad4002869b0d5a0c4c0ff861901a624e4009801507262f4403883d107ea1714567876b119e130448240718b7216742dd8a6311c2231446c88b31072227c50c845d046e28e43ad4025887e14f429d808503c62e5411d8023099e133421884df0742167417485190096047c08d8121004a30b41e883cf0b8a003c1948daf120a35042b987690dae1b8c3c580db033a01c453982b911a61dac23d40db85ce093c12a897510fe217c17e88a8804b008c218808503c610fc5ca82e90a32048408f853d0a7608ec26684cb074216742be85890b7616e46c78b4d002600540078daf01b6009412f827b05720fa206dc59d007e046c08f8bed04aa088c3f586ad0ce2036c1f445c791b619b443a42e9847610fc2e3802319be123424381e30a7a14ec0428b95099e1334265843109be0e842ce82e901a6004c00a8393076e003c32d85c9158e175415b81930b9609ea2eacd410a36097c33082ad0eae291c6ee87890eca15cc46f88b911ee285c48342e996da0954212825d0cae365417483b717b10ba61d0859d0796003c0ed82e90b970bbc6a0891b120a2abc34945c78046337c04284cf0996363c1df80f1084a156612e8b80863b1b3418e44c18ab2296211dc1e3004610c40428d97087e1af411d40cd843e03320f1c1e30cb9122e5b4878883c7078c01184cd072636bc5de800f0a7a16da0f1c023010a03c40f184310996122c1e78d8f04ba096c2db805d1571122e2678cdf084a2db412e874e884b096c0ef82ec83c7008c04280f103c6095443e41e3899e132c1768d8f03c6337c23243298d820e0c5cc86ac804b29042ce88b7094a246c42f82f9065236da011c023071e0e4c0128962879b21cc276886c878335f447d43298f121d246e042d7920a22f442188df10be233c41281e712c108ee29d853d0d5a189400741e7893a127c40b40cd8432083a013c66911bd00962398b2f177e36bc00740238d8600940788027010a0e842ce802303ce0bbc11d894109aa135c55e848b129e109452f82db062608246cb806707821d8c1948d4107ea171424882d717ee05b4066887f16fa35721e0c57d0b760b5a11dc1e700461b0c01280f1010a2bd461584db05b208ec34c86b50ce61b2c32d89d902da0a0c545423b81e2079c012802315ea) (q (ReplayFast.packedGroup 6 0xcc4385872717761abc35981b90f3a19cc31481a31052348c64542d99a9a13e407e86df087e1b0c5e886ca825313dc16c83f31716260c094840c8dbf21e450189e91a990b2617e846d0d561acc3388a4309be0b245ac84930dbe1e22521cd53081927a659785e50d86277c21f89e908da03f42ce8bd10cd2222445988d9148611743c4878b0eca1dcc371863511be186435586b30ce20d541ab84931602282c4c84b2f89f232ca4f4c46d09ee2fd42068b55165d277e6a6843f0d8603f427c8bd10886276e5ca86bf12431aac1ab8355124125d6005806a924319a444ccc871601110e22188790d971714330c6690aff1e5442a448991a237b4443444397d621e2109c66316a2248444c82131215102e03289e8877710d430b4373819a0dcc14543438ace276a158c1991a6e33442c940fd81fa3532140c46d0685001e361846d13be0adc5e385c509f2167417b819d031a01743bc806100be005c01987310eea008450e800708ba137c66f86dd03260ac430c8da704f61acc32b848905010d0e5aa8763004613541dd8617091a33420cec66104a6027c0ce8cde831b12b40e583e082cf1abc3558667191900d601a806112e903f60c6846d0d860a9c1268167084a16ec17b857b0d96337c0288661091e19c425b80fd065609cc0c88c150062102c22140fd88da093415386cb19be123c25b866105ee01441a181910b2610a407e4343849a0a9c1a1457b8afe15ec1244167849a1b0c153818d08da13e421f865b180a18344e6802305ee301c2b6816d02ce259c5b08d6f06ae029405e4c07849a196c0e5839d1a562df44ca4c05849a11b44ef895b133617143b18bf70ce2124c04f8db50066259a5fbc6af0d56324c3138b5c8687305405e824d00c60d0c0d88b6097eb11b427b84af091d155e2dd82a70aad06360c68d4c92e71b0c35586730ac61b0c2dc84250d561acc5908671141a0f842ea84ad0cb2094c128805f05010636361818d0b760a9c0138557849a10942b185d51482092423a8473096306446ba440984a231c2120cdb50f7506360c684f917ea183401184b1029f1b0c5ca86bf0d561eb464683c9081211142258bf7056e257433e89730cce0c5c0a78051128209042ab838692e709344b9865b1af613525fbc5c9139212e467944b189622fd60c686c3087e2e5435f86ab0c52189c6a68b5d86ae32146518966831b063443c4a49849a0a9c229899516c22d740b080b9186106360c6890509f21b0c21f818d1a8216745f88a490f121d942ba81751a9a2efe153824d1ade09cc04782ef17ea233c47d8bbf11bd2fd647088d10f2623f25f8cbd11a99063627c86c3031a17145f5cbd914052a7e0058a9e97b319a43e1c8e111b222cc46285e5185106360c6874a8d63189c664418d89f2198c36187c31216232c47b831911b6126c35882a7049a256c5e8865508ea11cc1af806b0f121d2423e808f1ade09d40b0818d1ab22d8430b87c108a51f0e6a686c309f210fc2ce82a712b62f4423984750caa093433488e11072282444f87910bca1e2431587650c322674359817508a609cc6ac87c2977f13b424d8ac70f121d943a4899d177e11f25e8c6c1139d2efe0ba808f1add26ae23d89ab0f0113e636184f9138e10fa3dec0a5057212dc3de4bbd9072227c42a8b9985321b3a5cbc1610065256e15389df049a0fbc32d8c150ad236d207ecad112b613fc26c844301fa04cc4ca44f9921a2e5c258440980ca013427c840912812e5e36186bd0d56189435783e91a9a2e261ab8b5296ff0d5c2298d2b1ac921f6304887c96fb135465384dc830f06ac0c38cfb19e12ca623e89f5813227d2593c2310c3a2a6248cc60b031e164a199c33312312c8e2258418947b23ec0a488248d7300542b28a3c8d3f1ae427d8b970f5a2c8c23a8a050d5e2f8434f8c8c964713ec35c8a648d3f112c26c425f88ea11cc6b5825e816b22344418867111202d4409466780ca199a155c3550d65072e0328013081e03f426e41c58412044c02840ef8c4e07142fe85cd09b203bc08982ab0d4a1a720e2c6290c4e1a6434f86a514f2071465180311b92072a55ac87310da212c57888108407262c3818d73040627023d6c06500c618ba363c6c717fd13f65bd85cd09fa1eb207bc4dd1b3e03da3e0c62715691eb607784d88c6330e4078863083fb11b431885f914fe07f449c4631882a30e431887c08ed3003400587690f592c862b1806708261e7c2f085d903da17dc00a807707be2aca3cfc4130f3d292e357822914952c7631387c388261f0a581c93b03fe0caa57ac35f158f1a243468cab0bca0bcc455400780160034003806a946f243c4818deb189d10366638a1c85c7013421a894085bf0d4c02e812f88ea04ba121c56305c507ee2b1861f0bda103451b85db1b4207ec12182df03d92afe089832a957b1fc417c8cc8947327945ce81331415287651c89e4941b158c50685db17be164a37cc4130df11ade35b8a1c95730be46114aa785e6262c3818c3d059a178c5944aa184aa0d3c3248cd8953f0034007806a899f18645dc41e3899e078a1e0c3c1123529be4818a038cd2236a16ec2dd001e280a52fc6ab0c7e27fa52ec3550d59292e1ab8c8a94930f0453940b5829202d20a7c53309fa053c2af42bb85760e12522c3510e5e017a521cd910d1528e65058b9c946f) (ReplayFast.packedGroup 6 0xab400386b50d5e0d5c2e08a550452141449f81f3191a0a0422583bd09ba195432c818704bd07ce49f85070452189c0f985fd155a2adc540800b17c608246b8428f8d8602642e0843f0b8a129400386b50d5e295418e8b070bc6323422580a909be243448288cf0b4222f204cc0991a9903de35a8a550d32173426c40af81ee19542ef4099887e001c36186b50d5e026452a807f015e172407e81cb191a112c054850505020ef4013828f10ba33f4453428f800e1b0c21f8a550d6a01fc04c80af0b9203f40e586af0662233c013884110ba23e4453882305222bea140c68101ad072e357835704520cc416c8627197634ac2298801001631e43f78b050f0d02be04c85c9087e001c36186b50d5e295418e846b13aa2c1c1a48c8d08961114054893f0d2e081c0578677057e00f41fd80d988ca11cc0e540af8cfa0e1c25e8152813301fc00386c3087e295435a86af045216fc35b84690c7e252c01f8a5f1402141428382ef01320d64658812d0266035c05780d90cee361a06cc67d01b212fa06bc01308ea2c8c26e409999760d5c695845305ba328c00587870cb23054035873100d20a34367407f887e001c36186b50d5e295404c8947191a112c054850505022dcc03f80d70546059a03fc0070d8610fc35a8099128e29543578c8d089602a414089c900fe059c1538c3081531ad43578699150602a2140c505127e2dcc105869a84932c3c43e8b72825316ec21282a7049a04a423a84731aea09340c88c711a220924050898e844b281427d89d51302254421785351281063e47c8d27114d053e19c8b0481fb12f456740df85e22e6206bc2b7063a1b344da8751044a24fc4e280d719a102a62da894080ff026418e86cd0566275418d89b5127e27241058cd100fe09ca04cc6c91a7224fc67b40078d8613e406f890f122602640c78007084a16ec054890d10822174148889105f211b42b1865b0afa1c9c0a7887701fa1ecc453414f97a209c2054c00701be026421280a9121904a62dd82a70af62902054c46d068607f42b184ca800f063c361809901be244c27c890f1122167448180a90bca23e4003885d18be1e243c5878d0e2e1dcc3ae83710b8a22ec22e88dd0c6a128430c86ab0d661b0452188a709be0b246198550800f037c48684f90132063c36180df1122244c05488f90252171415b8281180a001a094c90f120617942ce85c9108212cc6c288a70c5630f430c878f0d561acc372867306622d5c3108822815313dc2578bf502522d5401184330152156a04cc0df1226224427c890f0d8610fc0a7885d05f20a3c21285bb15b2210446e829101322e5435f83310d5608a448685630c4e31f427e86c70b26229c0ba823713490266466849d12260be440187df0f6223e46f58a2f0e9a1e2404980990e921c5c17a8a7685230a4414c887717a2229a147c0df1122244c0a7885d05f210fc36188cd09f2240c1f98b950d7e1aac28185c511760eb446e8c7f0d7e1aac1148c7d06ae1b1c0968877114e157414784bb08fe208a281c43f0d860fcc5ca86bf0d5608a430c80df122613e448789030bca053c42e859d10822ecc45386c719010fce06f8903029e217421f8913112213e448786c31bd628bc3c4871706e2171445d83f311b90dc6481885d108221ac3e68bd1052221da0a7c43f0d86037c0a784250b72140c5ca86bf0d5608a41b8890c80ff01fc05543718ac6189c63e83e109fa0dc2281c0df121a1b0c06f814f15b213e448788f908ba244c6f5843f0b7210942ce85570ac625cc30c86270dba0f842f18371895a164c0c884ca829f1b0c21f80df09f2243c48188dd06e2171445d83f30d7e140c3068023029d140e5fb8d4c87e723344898deb196d0dc606f891309f2243c48185e5087e1b0c448859d0b9221041b886bf09721aac4d186190c56229a1b8c0df087e13e4361890d1bd6233446e891311f2126c48789030bca1a243c4874908fa023c6a682a7049a2f444ad87bb04ea195423a84731492356458e41b98eca287c420418f950e037e06f8d4c81fb11b436086af0d5628e41a383490c4e140c006837081bf1b0c0dc842501be2fd423684f90b7210fc2dd80fd0b3a2f441f988971182211c472886311fe22b41ec84a105e21ac425b848f0926337c04d891b03fa29fc0c7877887e71b0c0dc842501be13e421f8bd10b7603f4138889310be245c42182f90d8611b41f983310d5e19c4247849309be023c6ef87890e2e099414c88a887e7080c3938adb115109c6236856303fa196c12b825912562cfc034802f0e4a287414c84df19be2d2c0ba8a7e81bf1b0c21f80df13b6353206fcd4d04e2246c2ce84f90d8606e42dc843f094a2f4413888c10b76211c45688e507b203f4431889705e21ac406f83f28d63247c11b88ff105227bc206c72d0f390fce3558627149509c627c86c3087e2f440dc85bb01fa19a4470888910aa20e446288d9113e009c58c827101be206a16cc6af0d56324c1ab86b081bf1b0c33885bb055e037c31486a50c4e240405c8dda81bf1b0c15785bb0b7200fc3598b2106aa0d5c651800b01bd09c65e886af0d56324c19883570c4e31e456d8d2b175e1da20dcc6c313be03f427c86df0b8a04a421f82d9112e2424423886304e221fc47f8909123e16745e888ad0a5a0a645e7823705e2269438c87151a82))))) (q (q (q (ReplayFast.packedGroup 6 0x220c4268885112a0f6422e85a5116e224c1d083a90ac616342f180c70f121e2c3c687390ee61d741f589f700321542013c02705c719a446c42dd812e0a6c23f89cb0f91009e04e81f11a9a2a5416e8563004d0b7627684a5000e009c334889f10aa0b7423a847305221e444aa8299031620e216ec65b0c62095c12c8790803318f400c423594a61af456584be803308d400c42c9913e19b443442c59b5e0afe5ef85de85030b0433d41f183e210fa0c7c18f09ad097e15c8b4e83e31d2c0c3809d000e35340558d91152a31dc0f8865508ea11cc12f8281172e2dd468281cb0cea02b41e1858b12f61f041f1840085031dac2c8858f0742178c140868b09da1e243a489f284bf001c6db87890e92097c1d085910b1a082c3098429086a0b8c2da8dc484bf1dac5e089f283e307c42b186310cb62cfc12b82590eea1c9458c872083e336446db87890e921c5c1e0885f1b2207c441240ab854e09345a78c710156097c13582938ac629020e5c1cb0d550a465a583a3050329346ef426b89ae137407884270a32334c309811f04ea195c12985530b19084e03287ad0d6604cc68f84d709ba03c42138613083215942c641f196de27ac44f41b385822d3a0c3c00712a6294c35e86250c4612f43578187111233241ab866d10cd061e35e86af12a6188c3128007030e08f42298d2b06ae32ec4008c790fde002c36241878d7a1abc04e80070cf6294c24c89530c4618944e38359025a04cc536818702e71af435780070cf6254c3118625138e29c40d982130caa196423a847300ba06444ac81f102e5084e0998d1f09ae137421384190aca196c1358590830f0c9c6c882c301ae195423a8473010201740c589590b1e164409185e30742137c526869081af135c26e84270832035c35c409d9b3602740c386d5000e1c7c6a6418794de35e46de818704260a0448788a7117617942d583ad155e30f2140c09d1a9a0a0421f809d12422e5211ec2a70cf5084e04e84b9030e001c109890f114e23742f282f30d161e2438b866d10ee08f4140c6bf087d08f634189a7055a21aa109c09d0972061c0038d4d047a1afc33f82ad054e084a11ec0070cf1061e0c3823d055235320f3c8dd03ce2174420882312c222ea11ec09d030e36f436880071a9a0a9c15682af047a223c444884d1062204c24f896116ee221211ec1871a9a341415782ad054e02746de8d91047a240c46e885d1082208c24f8961186a22ec1d084b908c508f6501809d0da2001c33c81871a9a0a9c6c882ad013a36f42a18669177a27720e2c9c71219061e04e80070da219ea04ec43f013a2f4443f843f013a2f441498187051a0acc15e82bf15120a040e2823d1bd60c6427683cd0bca216455c883c838b2a240e287d10f121c5c1b8866b0fc10a06465885311a21f3441b4187887e02743608290813b366c0c38297030e0a4c003867f013a240c14084bd17d50a0618c835f0f1e1b943c4874911ee2294465888f0cfe12644108ca510ea0934055825f058a11f204ec0070cfe0a4c04e88c9111a23e447e88a30bca30f43c487650c2a19a44ee409d800e19fc149809d097a36f42768bd9121e237465b88ba813b061c149809d0502224448788a7146e208c2f282f30f1e1b946528877049a02ac46e825f0f260b1626b808f01e20b12140c09d09da061c003867f09320a4c56387890eca1d2423e808f05010b166698274850319a46a688e1191235ba0c7c4dd01e2109c6698cc10a3102760c38293110e233444e88d110320bcc2f2868b0f121e3c3b286e5133a37340ba818f049a0a8c6c58a751ab2027423a85190501063e44e8db3031e21b20c3c293058a0b240c3833905ba208445288f71632216a16ec33905260b141648187051a0bd444682dd11f90ce6162831d855e353217ac293058a0b240c384ed1bbe1e243a4866b0cd22ad4156857e85bb216440f85e519510b261468891121e240c42e8ca10f9a0b044204187910e232c464889d10a623442448933055a0b043c78db3030e2062162c293000e19fc24c82c5121e23344818deb11f2229c42e8a4f163222ec25e8822858b19a446d88c511b2227c42a87c31546312a149c43f17e210fc35e83e912a60a4c5258d4c852710fc35e80070cf60a4c14bc2a71a990a4e21f86bd0d5e0fa44a98625000e19ec1498d4d055e3282149cd4d0cd20d5c5804291800e19ea0e2c86110f6209c6d682f90526025c51a40ab815609d413b8d5903890a3e10480508503093426b865b015634dc13a83ef03262afa12fc24d08ea11cc5ba8b9714e902ae03e81110155063e14b8b2480ff10d42168652800f1b0c003807f08da296c2808671092227942478111004617f40b2407f800e1b0c21f807f0b66097c27d818e84bf1ad443e8b0f0d5e2954532869908e617d44c78b23191a044c162418f8d8601fc2d9843f000e1ad458782490b76275c21286af0662295449f8697041229fc6048593191a059c12f865708962df460a82af01de0a04448818f11990a0633482259112231446c889f160a206a077c85d013319a442a407f8d86001c21f86b500fe026427d8a05074e08343238225064a1a7c08980f6813301fc21f8099051e03bc6a641f39ba221da0c3c6e5166d03be36185c1000e1ad452a818714ca1a6434e86550cb211d42398a79041a03bc30841878d86) (q (ReplayFast.packedGroup 6 0x6e216fccb30bca0bec3c48d44804b018c29e802505bd0bee2f287650e92267452882fb113e228c3e587f7093613b459442fb85c617943b281a7163219a43e1883910360b8625e85c518b5009620a802483e318a40f481f10ad210542f040f18a762eec209862712ae35ac6b684dd01e20eec17085dc848709541428c97051507460e8843e843312f45a441d18076134c35e83e903a2084629e8b5283a31af426986af138e351c1a98d66836b16ec5b5403b80761b0a04cc19700ea07540e88219036900ee01d82430032026421f853b0a7a1b041088c7c8133026421f80190a7614f46a686c105660d146238bcb1bb50b4635a8c00848700ec121843f05f6243c46e88cd11f2126c42e88a71122006428d853b0a7a31f46a682a7049a0d5468a8b2d188e210462b8227046e1ab435a8db112260bcc16887890f1a1e3c3a4875d0dca11f450b879d011e22ec4118c770f750bee42e801905f610fa121c2430e950d0e29d853d05b23322121c03b152a10fc12186b50cd221544a388de8487006429e853b1a9a090c4318c8b054e0d545968d151abe0c6448d42438032146c1a1853b0a7a3534334885511b2227c6dc8b0111c2282415382f306aa2cb43c4878d0f1e34546af87650eba1b9441c8a19046e22cc3ce881b18ee236c12185e5133a05d45df43198526256a168c2f305a2264c6db85e505260c621a1c43f0132006417dc53b0a7a353416c8ca31502259a16cc35506f10b4661e8d430d11090e68a895a80771b0c16c803b0a6610fa068c2bd152500ee16c80d1087e14ec29e8c7d00761b04108c3470c5a1ab201dc43f114e224446e88cd0a3614ec29e8c7d042235341aa8379121e0b44157803b0d6a333a01dc8f90486126c6d8891313262d0c374878908b6116422e813f02861d2438b8aef117611f417d84bd011e00ec42042d19122229c17888cd11f20984650882312260a6c0a489eb0d6a1c541a1872705a1034616c8365087e14ec29e86c11a9a19a4154834512da2c043568c85043a0a0c144838504b203443f6436396020d1c1b143a3868e323a1becb6f10550dc61a3837886cb0b6428d8261087e3534334853b0a7a222444f8b0105e20d541bc836506fa1ad41b8437d855e236447088c51b7228243c6875d143222cc25e8c77088619fa1b2c8d9113e231440d829b163205244f588e50e2a1ad41b243798d7a189435643719926237a1b2c3430e4e372a1b1ccf50d590d7e3f78c9310490d0e1568bc90673171460c433391660bc45de42818d92170414042f58b7e12f452942dd801a095c2298dbf0cb50b6600c86c2858310f421b8638857f126c57042b180220ac2150c4ab1891085e12c8d2483f7085c4f040af97fa1e5a054c0a903f502ae15080aa806b24e40574021804200d2158cce502010a8e2cf8b2681a7093c0694291969e34ea135c04f19b5090e2778bf8846b093c555422984522d720b2c48d02c9089625489608427278456f41f18c5229120e5c5390d8d071621a8cd683570de45ee418f8cbe19ba0c3c567123105ce1288d1082cf1a8468e40f7871e2f92075c20d100903662fa8b0a81af1f140d58355034102de30d892e815317b41214019803210fa013c6530c9a113a00cc019000e1ad433d80b7004e251c15982a702cd009e00c8a550d6a1abc11480071a9a1d7c5658357004e072c31384fb140a002c5f080f6804f006435a86af14aa35341ab83c9000e19ec6828acb0ebe19e405b83310d3e323425f844507fa0e840548b0f05de035c35a867b051a233c013885e8153295422580a90a0e036206bc22510a902de00c8a550d6a1abc11486b707d22dfc00c86b71aed02ae0cb82a306fa075204ec09d0b521694422409d917e169c41a40758322303a00cc019000e3534039c71f0d8210fa013c47f104900666cd809d0032009c21f8007172a1afc355823d045201d40b98358804f10fc0138019013a2e5435f86ab045201d41ab807318f2189c454407380321afc04e80070cf6009c03a8679172a1aac114835709760a340558073113102ae16c889280e70d5c3558229000e364403985630c4e2ce465d8d2b0fde114c16e878680e7364464684450896233c412807309be1cfc42f40738abe01cc26c4075800e1afc33c84b9172a1aac114816706b2158c27e858d0b1e14c415f40278032027421f86d1000e2e544e3895314a619ec1f48625097212ec5bf8359058604cc06b865508ea11cc69a805c8033366c04e8007098600644668deb11f2229c46e849b13561e041d087890f1a1d243ae847d011e02ac45d8187121e286422e85250a5215440a4882300ea0ae41588d4d049a009c13a8d110caa158c195811304d501d647c88a711ba126c3c0878d0eba15440a488230f121d2423e808f0f1e1b943c186e70f161dcc4d583a11122200c3ef885d1622353415780750b1a0a442f1836306ca13440758ce10dfd01d632a86570aca159c03a80b7050a023419887ea830f00640e2843e815700646f587810f1e1b9421f88dd013a001c0c3890f031e02ac3368876831f229c4488ca1169e31dc160833310ed006621f81f1013a001c6a6823500320a9c126867f097e009c32a85630426063c5058af904ea066455f4027849a29042b0847508e612c44aa4019800e02740f88d4d046a2a5425280270f361fd44468dd71112) (ReplayFast.packedGroup 6 0x14ec29e800e874f06c41138bb7182a1fb4359435f854e09344b38b630505009623681f1079e0094645846d06bd0d963b2899c86bf14ec31384130df213742b4891082ab055408b811b09210096032802485d30094174435988ba1d5c3b789f10a9e15444fb852906c908e62b18446845711b41fa8cdf12f906e6359800703722eec22584dd0d0232ba0dcc35d190a06e20eec1dd047208aa1a1c09b09250c6625b846d183a029415c877b096e0ae42db80230cfd09a646c866d10e5092e23684b3167a0f1422384ff0732092c1fc4211896625da054c963015209a46a68c93055a19ec003853b042109a64b1846d079e07c41d382690d56189c174800b001e2e3a134c53b087908862f28a8c83e7220c3e4884e8153258c6a6827d192602a41d3834f17760ba2054c46d12c635346498ad10152002452d81f30d5e2eec10841f38632324c1ab81f30d56001c313867b001609fc1348cae83e70d5c198853b0a661aa46648c8b18f2002c48386f5001e1fc422987ef166e005c14f87270f9a2a9c2b18a9e815302a405acc1b1a9902a64b189c70a7a0fa40548aa11a9902a64b1861f0d5a0cc44e385330a7a33fc1f48927001211b405480b506aa256c568834306be322c63c89070dea2a7c65d829b164a05fc3be8728816b258c4e385330a7a33fc054861f0d5a0cc41f48927001211b41ac8221043625342f185f30be2337c23982f7091e125424c808f096e0fbc6cd81f30b8e02d461e874a816b1e2405a8765101a069c407447396aa16042f0440f896e2e321acc9530d5a14f41ac40b58fd21e243c786fb0dca02d45928de8838321ac4484089877e066c33b8d2880c311b46e98b9c80131b04004853b139e3532004c00908e61b0400583a312c500362dc8968801311cc360846d001a14ec0048060801b3164006847f1aed003600684730d8215ac2b483a303810186355844b195d0036360847300c20034236865b04ae35da006c3a3001a14ec648406188da1b0423980610cb602242078b391aed103e1d1800b0a762642030c47308da122429d8061081e0024657448988e63164360847f1aee0e8c00787e688ff11cc3608bd1068a0aa435687ed1ba911d61a282a9120111ce360853d17fd11ae68987ba882b11cc20a8cae88d3183c31e4465915a211c35888c088c710b4125444f80c6017412e83c885d7043c17543c987920bb21bec8d506fa239a026c04d1575077e0ef82ea888b186432e444391aa230c43288491056089448544378572257200cc03b087e14cc21b8018887b35841744437963e2e520e9c2ad03a510ae2b2856700bd106614583f392fe0bb21f7c8a70cd2227a11fc255147e02142b280fb047e30aa0f3c66903ce240a11fc41916da08fa042c3db04aa28fc2b280851a610d062c8820b0b1908fe026832e83a308fc1a081d087c7089c2f043db8ace31aa10ec6530c96087412243cf84b62cca1e6c6c918350d8e20083ff0856092a04cc5bb056e02621aeca8103410ca61568a90813b027448788410b6222ea058c11f016107961568a9c83b723ec51e8ae50aa1074e12a834b193506e610e81d281e7083419740f1806200cc143403b807603cc07881b90d820cfc35783a70a760d8a0e8c38506fe04640a941b981e20c2207cca350d1903c607980f10da600ec0dc843e81e3298c1f780f300762c5421f86c101e207c407c41b986e20fa407cc3a703c903ce01d81b903a210fc07988df065207c40ed80f101f20094580432989a61af41f483a7160103ce0e8803b087e06e407983cc861f1af453841a98f1e1b944548a3d035107460e88a6284930d3c3e241d18076074421f81f10d7a271c1f4853d03c907460e8803b037210fc0f881db01e203e401281e58cda0ba207cc1f1001a351c07c41db8d6a251a0e8c1b9007610fc53180f30cd20f8a050c2b9014104a62dd82b70ac10286127830f182209d40cc80a100a103ce1278249062207441f9812901e61a542828507127e0ca46f28c1108ea03ec1e7867307b6076c6c9859481e70c444db898f0c12182c079874f07b608d40f2835d02760194533412987e60c4412782a7025201d41398329131e03cc11a43f38ac617d419485930046163a0dcc03b03720fcc21f81d1079b237c2b181f1086e0d4c580853b0f82104c31386ab0bf20f3221bc1f1177603e458044338b4a2baa217c4a518ee1daa1f9c1b907df00ec334843f03a224341f1c56303e20f8c1a98c7d0a76189c3cf84130d5617844ab8c5713f90f8e0f88bbb01f231f21e8cc7710450ba6540800f19461fcc1748a56879b255c2f08d6b13f90f265b681ee87830bf45744231867608c41b643a988ba0ea21dec25505050ea6376863a874f14f41a986ae86f319a4466436589e613c437641d18d6a2c3c43e8cea837306e421f4145828a152a0dcc1b900761ad40e889d912c50d1e4e68b3885f718f442142df846218da0e8c69907a21a6a0dcc1d1007606e442e866310ca217c0f880f105be1fc20dcc43f03a200ec0dc891b01e207c464582df86a603e20dcc1d1007606e448280f105be03e454f81f183e2097407d8ba081f303e4024802485bf0d446a38353001e25d20dcc1d11b7a0b7c3ef880311ba23e44538deb121e126c17e85e50d261e243a4871718e6327c23e83ad13ea22ec63684bd10ee0abc33f859d0b8a))) (q (ReplayFast.packedGroup 6 0xa12010c021076e0fdc02f809b01c10086236848f092613fc3df809b0ad20082019c4b30f4216e41e28d051906092a012cd4d002e340c25980a90d7a1ad4004846d1a82009415782a700660e841db803502ca124426f807100b6017648988ad108e242444b8bcf10c5016e4828d73184e1e242cf8717038100d61a78a3f04aa15b40b8816d083100be4bf828a804b02a435e86b50c1a353400b8d0309660024236867f0046123c00386a7004a00cc017891a806735341a38017096611b41868d28805f12cc33f8d0308da1834011848f09be29cc44987890e2e0c6406b402584aa078a003c007177228fc633816d1769005e6a680a90d7a1ad435f800908da005c489891f115a23fc47288c107b212842d2802f004a2cd444b80330526158c1af886316720bc43bc8465077e07f415682888067005c05486b5005e009444b86bf11fe239446084a112260f646a686bd001211b407d8033055a0a2402e4033923e244c46085a5115a256c23282f110c500be05486b51236005e6a6827d01521af435a86bf001211b40308085166a00d4149856306be196c59c802f055a19cc13f809d0112066c5dd805f12562cfc3d7801700d21c843ba879107422af4250845d046e10341f6402f806a0d7c0148d4d00c2158c59c846d0cb60a4c59a80a90d6a0214019802f0d4e1a8c02d87c6805f02a435e809d08da158c32d8d4d16720a4c59a86b5010a09f435f8009000e09c433f83a1077e126459f87c70f5e005c0348721005e1dd419886a508ba0fb455387368067353405486bd001216ec1448195077e017c01981a0806b11b46a68061166a02a435a80850d7a1afc00480fb00ee0a341568675054e02740cf8327006a146c29d853d0d461ee416984df19be13fc3df80710cae15a4612806b0926002c047807b06e6178c0f9815110b2216c4078851054220b20a8c7c9018e223c2458830806b02a435a8d4d054e11b459a82ad033e1af404e8675051a03ec042827d0d7e002411580cd07421d8c5aa80130fa630e426e84150c32137c0718071025e00d444188a315ae22946c88220825f309c42d403583ea0bf434687890f061d9438b86e704c620bc4358c211b460cd40eb815f03ee00d438685e30e0a2ecc5288184819b08ac004846d01521ad46a68085064e1af42498d2916562ce426e85d10b9e175c359820f06aa054203bc06101f611b46a68b3501521ad404286bd0d7e0024097867f00ee146c29d86a70d460a241f0895b019a2d5424387d309b601ac4bf825918290336193819f095a01ac12c8c15050601ec5ce84df19be01c406685e30d121e243c6875d031a22344428af31025063638b80d78cc221aa03bc0a90d7a353423686b500c2021407d812f0cfe2cd435f800901ae01744ad823f009e012c03b818d07be2acc0358259167230545be80bb0ba20aac651406b802e01a403587210e4a00bc3bf829f0f99017605486bd1a9a11b435a808501f604bc33f80d7166a0174126819d133603c206bc46d0ec6121c61c405d8012353405486bd08da1ad404280fb025e00a406b86bf047e013c0258077031a0f7c55981a9037224ac5a0805c83530d5c1aa835c825f1724144800681f711b405486b51a9a021435e84b7055e19fc2e480070a7614f435386a30f72376c16981ad03ba337a042c27d069e07c41e78bbb05d101866a680a90d6a00242368305010a2cc4030824d054e29042b280f1013e35bc13a81990b060bdc195406188da35341828b31015202141af86bd0d7e00240d4853b0a7a1a9c07d86710cea0a246ed80611672066c1df805e80c302a435e8d4d060a0d7c0d480090d7e021407d8675051214ec29e86a71bb612642368b311152195c2158c1512fe01ec0ed806081f722a442f82fd08da04bc17e846d158219fc21280fb0536080e14c880c8353002405486bf0d7a22a42368d4d060a2cc4042835f0052001c0d484990cea080c11f81950682195c60a897f09ae076e26f8d730f1a1d740ed4203801202a435f86bd1a9a0c141af80850352126442f88a908da0e842438da906620e7447e8895104e080c3938b36873b217c48688fb1126237c45e8ae504060f642d2873707cd065611f819503aa081c2ca423f88da15ca0d4c0071152217c17e846d0cfe04be14682ad01f6059424884df035235ca07dc48f0926137c04780f8810b353405486b5001211b41a78255010a03ec09789a90a76078c491823e86bf3534054846d096e0abc33f8425091e124c04d8085000e14ec29e86a7099a0f846ed8ad5165a017a042c34f01090c1600480a90d7e1af44548d4d0d6a11b46a0860d060a12dc18c82af0cfe217c2ce85c90046123c24984df0136031c3c5877306be001c2228bb886bf14ec29e86a7099a0f846ed87c5035a017c1418657073d0c1600480a90d7a22a46a686b508da0c3442f835f055a0a241ce8bb9069e095418287ad017a0a121cec0a91a9a002435f86b50d7a22a4186885f06be0ab41448d411262262c003867f09320e743d887df1006243c47c88dd1176240c41185ab02920d621cec9311316245c3da87e3100e23ec46f88bd147a16941ac42898a7614f43538ddb035a0a2414182590fd90d7e6a08905126202743c48b6910850c366a6846d049a0a9c32d89cd06be05b4019839d074e06b41c982f707d2301c18684d487d3) (q (ReplayFast.packedGroup 6 0x194c33c86990d36155403f8121004e01441f8820914d1005e11b863310a216c400b43db8d8231420e8c06303a10cce0958332839703340e543d9876a1ab20e5c9cf03960f621c7c251071d0ad615a85ca868f29045cf80fa831b1a740c6869a86470c8c1a343d98a6e2d4a1cfc8550f6e149c003886484ff0e7c13f407780ee226a1ebc5bb140d046634c8add0d35034e12882531701001606985f5180225ac002812102310e7629b839c87a711dc1ed43cf8b622e9a1e6c6b507831abc35687ad076b11440ca423d8b6608f21c7c24f04a6332c1c78b80874f0e041c3821b048d09fe2b185f512d61a640908051041209fc5a6439f8bf61a644a8843101cd0e7629c8b52872b2a941c6ca2717250e16259823886e703dc22585da86d307ac2b1858d06be03dc5f4425d8ac60f3c4e1819b04ba0d8e1df8b8086bf19542ed844b0bbd0d761a58752867f33ac364850d1805037625b82b9014a0372152c2370b6218f42f182a4861719a447642c9921e22ec169890285030064288819f05010afe33488a68503006428882bf079a09a46de801909be144403e830b067e0afc1e6828105920d7426f80190a2201f4164866d10aa1d1c40d42818032144414082be86bb212c3a38810857f0afc03443518cd223e215fcbf31b7a0cfc18580190a2201f426f82bf08be0ce4408886910962e0c43742bf97e636f400c835111da243c46e88bb10ee117415f81e514dd0d465f98dbd067e137c1a883598cd222ca1a8c66910de0d443ac81e50e9229ac46d4351943223821a3ca830d350cfe28d833f01e235321a1c861101e2164427833d10a10cfe00c8520867b1174149430b8032144418584670d9a10d4686833d067e2a2a0b8c749094a01a40b88dbc86830a9c03a8197066e093405e8c14866f09341538c1500c604dc0d88c468667253c0a9405d88e211bc5c08655078a0172196c97f017a04ac091420b8416185a0e4c1c9070d0c663668988862f001c46b4225903620e445988c5044a236a188c6c10e3d0c36472820f1036215441c89ed175e0f02183c8f111c2218441388fd123e128c28e814909c628aa182c67f1a0a113217bc8af000e2282175c00705d6176c2ec8cc5009e0e52175c0070bee17e41ca8cc50bc10ba62dd8bc285c7117427186dc84d72d4c29b8c90846b199c35684510d5d080608181570245047e153827480fb067c03e40a99046243c47c89bf117501f6188869d00fa02a4280801880fb0c4434d869d086a034c1278011023e2ab4028823500fa09aa08fc04b023e2f5a054c3110d361a7421a80d3049e2f6c1008a7b00a202a408f816317ad0b4e50c89bb14d5034e12783110d361a744b5898f0c1604546c6819101a50aee4c785870b950aae2f28aa4854b06fc57f83ec85270524255855082830c8434d40e78bea158c59d408981ce050419b852f0166022437741b9896606e2144c2ad1581036e07581210ad2036a13fc0eb024215a42c980db88620e3c06d805084e311bc1df849501d6164a125c7fd000e202a11fc5270a3a22040038870837b08dc2d2845d006e05242a887590eb61c2439c8773037a0fac2cc84328457012c28b422195862492107c8d911ca138c46b407b8f7601ec235420d849e1b2460183110d3626846c6811505d507f640d88d91426227a0f9cb6d19320b9a0efc25b03bd07c6446888515e622520f7c4b708e20d0a070c4b701c2037424b811b1709078e095815683bb05fc2d685e516cd076e1e983d70db106e6369899e828b13940a241ad8b4623cc47f84e111a506a60758cb4834319a4487419f8d6a10fa0cecb0907c5061609c8194801f0ed400783dd0309065629f80070a81063621a851282e305c423e418588c20ff20b8c5a309c223ca0b7c5e5163626720b6c2b31589059605382b9096e3374070415586361b3434d415185fa08dc5d28366827b222c62f885682671a8c352813c825f001c2f0816f14423314033806319dd04662b18b7b0b2606640c88ccb084e014207dc629055503c61a786ae81af052c15d40cd8c4a2972003c00700321b0a05cc8d3110e21b4468883705e631945d7868e815336346f240898e063082042c5470c75002e1ab8d2b001603c2012c24d0172009203bc149102d01c61bf8385060e0c5c1068119065901ae199885480d30b8c47c406183de2d9202fc355035e095c145405d8b7a33e2019c7ad0065016e1a8892c806b107c20e8548806704cc3594025854a0a12003c0070d8500865ad888c802f216443089f710a100264c58358800f353405486bd0d6a1afc004846d002e12cc6818033004a02144ad8007051a0abc3398d0500420e8401189351776104c26f833100e2016c29d84dd01c600d202dc8ad108e242444b8aed10c500d602d8035110622943e6883280b7217442d859f025d00d617e868d0f061e3c37386e513820da444681491025008e1c68362804335340038d05015219cc15786bf0d7a005c0198d0308da00944ad8b35033e12cc69480cd07fe004c50a400781521ad435f86bd1a9a005c019846d1a0600944ad8b35010a12cc004867f000e14ec29e86a70d4605546ed8021006a0edc011805f0bc62ce42e782d309be01c402e83a10b3a04bc02d8c271149016e01185e305fa031c3c4878f0eca1b9437188f71aa220843ce883e806b124c694825900f6) (ReplayFast.packedGroup 6 0x28e6a68b7b0ac6028c32d8b350fb609641b140a38bda08a42fa8d4d01da08fc03a81bb16f6178c2b1865908e211bc5c080a30b0a120c242867f055e08bc0f88be7003a03041a7860281830c9c19680c106ae0802060c6590d660a2c683844901ed028e6a680ed047e00fc1148b7b0182028c15780e0818311bc23886591a9a03b42f68229047e01d40dd8b7b0bea178c060810281db1b044b640c188de11c45c08659045e2f9c0f8801d00de02f402f80c1069e0cc46e1868b0f1e1b9433488e281831ab4339890080df018c1ab86ad0d6619cc01d401d813a041430c86290c4e114c5a9812501da03046e180cb013a0bd4546871d151e01bc22e845b08b200743e786ed113503b6076804883e30c1c4554103970217b4114807503762dec2fb85f50bc6158c18886790b22032c117817502c2058c5f380bb0c52189c3528b53051634fc6e1871d05e9030647e8859107a2ecc45140bb8bc2105c032844902ae1acc5dc8331064e040c05d84df0246023c06084e310b21f2444640c190ae1f2444540bb81761d5c3b0898b0dca08cc06040bb81760d0c5a5888b1026223428e81f0847f31dc2dc84b3078a00f405683848467370c34740bf928a02fa117c8e111b20c3444f42298d7e06746a6821d99260d5c13541338c52189c0998b52817302e444e407580ea09346a6419d8d7e1abc3568629073902863eb899b170101d66a68563087e196c09485f90bee0a9c2ea8c0d00ea0cdc60a808706822e04050839b043a0d540ce8346843b07b45a986270bc107be1c381ef0701086e1938122841b096c2ac40dd8a86147406e837683df086c67440dd800e23c2061c0a5057212dc01f8165145a037409581ef01861ef412983c716f20a3c13b41ef81ba0ae425b8a2d025607bc0614205800e1afc47884e311f9042626484c702120e2c49b420383ce0c4c49e8a7b0d31079e34e850f1559077625b867c83971ad433c41c79366098a0dfc0a5170d06ee003843e834b2c6c2bc417f90e608fc437414f856e24a2075c0070a29020e12a834f01e21ab422887ad0c5e33641118b6505da0c5404180fe81bf24cc0ee8788819b168c5d440cb81922054101880e8193032414e829b10650326427829f1059025644e8815113612a404a40bb923e22b441488ff067a230204ac89d102a213c5af88a08113189c3148b5280f3229c41188ed121e233447c88bb00d613844dd833c80d7208c47688f916e22172013c3d507cd0096013898d004a36f2013c025004e03ac6de40279af200946de814f034e08a403586c91a9a2b4401385c10b3a071c21f80cd017603bc537843f011219a444f87a50ff21f5441c881b043a236414f80370a5a05fc2f184ab02921c6438d89ff0dae1c2c37e8a7b0aee0e940dd80cb019207d41d581a500f2025449b40899082208c45388dd10d623e401b817f01121c64389851d0dae1c2c39d87010aee06fc22a80e5075608bc11940bb97222e2405d406b8d921812012c025087d00ee14282830fda00440d84025804a009c2e086c906e235345e88bad039611d43118184804b353421f80270d920334012864312962e22012c43f0d9203340358025045211e401385bf0b82071c1ce84bf134e037c334803a80d7009423c80270b7e17040e3820d03ce00ea012c43f0d9200941028d4c804b08a401385bf0b82071c01280df0cd2236c035888882331a6c53c81188017114c00540df90ba240c453884101be2242012c43f08f200946a64229804e16fc112c359117500963648d3919ee0ae421b814f004e170412680cd0c8a091408c842d0c9e188c10482290049081607882af04aa0d3c14281390c91069e18588d680d701ac44f414f8d92249c00c40eb8d920cfc4f1403b844a2152013c6c9004e268401d8c0319ee1a7418f8679040a0b0c5ea84bd01d61a8454d866510aa222446c881b029e227a075c0eb0d9200ec67b802713421a7418f8679058612f45ea8205180617bc2f181c7123a001c0d342c3840a1b2433c867b01d6009c4d0803b0d3a0c7c67b82d7063a071c36482c3097e110c5c880bb019a2e2216bc6c90cf61a8416b82af15150b5e364803b19ee03ac01385ef038e0b5c102c0eb0d9200ec33d802713421a7418f867909660a342f181c714de08141bac839064b19a4420420599ee081407742f58cd22172102c69d05de300c0bf8d7904c6081438c889b0dae16bc2ba4205979e279c45d408d811a2e02075c6c9016902ee5e9839d178900ee01386070bde071c364850b14f600ec320843f0d5a1aac05d867b06ea086c0ca82450502306c11a403b80761b2433d82ad1a9902ee356813b0d5500ee01d86c90cf6071c01385ef0c0e142c21f80bb040a0bd4075820996a60654312895281d7181c53d85ef1342046c08a893f0a1603ac2f18209058626a40d3c90d14060c944438325109a20c4446888b1026069c3b38b70864b19a410ec85510722f3c44f420986920e0a102c6c90cf219ec013860714f6071c2f7850b063a12fa05dc651129501fe09d86ac806302ec018403b8d920a5c33d40278d921a6434d81210cf201fc02882050ca6155401384b30076046203fc6c90cf60484027807f0a121434216837b043a0a045388324838f1b242d985ff041219ec34c869b024208141bd8051086210b453481c7043908262ff85b30d92)))) (q (q (ReplayFast.packedGroup 6 0x23d40e88bab095e2352086c00b13160be43428261024a043462f868d0bc606b447784b70ac603d42be858d0b76032a07ac3bf090203d2086c98b05520ba41a286c1024a1a34477801d192601e635684750c4e0612005c98b087e001c09282170b66002c028c8fd12e223c2005cd4d13160be421f80ed0d1a137c0928685000e06b4589807918be10842f182cb04c20c9c10087030e2a0c0c477856301ea0204010815b00160a34157826704ca04342be808f0de20f1c38781ab03b2075c0b481e101c60b3402883310246078c145400b8102158c03c800704360d7c0d5800b078e0a0c0b085928437075c0b48a3b0599085e21f8125000e1c544c582f90cfe0a3462f868d12ca178c0ba8b0b11dd08064c5865f10120804405824b024a25c43ff42018cca1fe20f9c99b013507c622c851f0a9107b601684390876131a06dc4910926036c1e541e7937a1a620e8c2210d1a249200ac0150ad606aa0dfc323031903662b180d90bea1e642c683730bbd03de2b180d90bea0b142c680f707860ee40338bdf035506f615583650f11054605281508367023c08f4087810e12420d4ca3f04aa266c04081eb03560d7c0d441ab8bb6177c225841683530134172834d06962d4a096c6cd05660c6c1bf8387025a06ac0a9419d9166206c4df889e833723bc4f6412785662f0a059c0b3024d061e257873c82cb0ae425b8165037d00ee255803a82c72e4c46e4157965607ca0a8c1310332265c2498275077e034a098c277026209ea0a7c51d0a4e0bda08fc24d023d04c632b827101a5040e53d83210a1e29ec4c78199020609e432b80d3077e164a081ca7b0332143c4c7848d0b26061c0814111822201c205bc61d016d04966a681310d7e049446f41318d7e35340928a62800b001413f41098da60aa40e8847517a22eb4228818481871b4c56881090b82030a038c07102620042038cdd9026201c209bc2a7049a0a0c4b38137197d04f609b806c825f16e44d74125843a0672084c4b715a5040e2b2809a82031af460d40ff83ce06a460040fb896e19fa07ac0790cb503ae35a86ac81c3020432d401b80360422041c0070105031e01283cc81830a640a84033826a00ca05ec0d30481022e045844e817709440a740a384aa0d7204fcb1501d50206237808080f3095c03c409b813e2e02045c0f51701021e04d8b80810311c45c0407984b22e02039c0871701004e009810080e3004c07f4011802203fa036c011017900ee14f81bc8043019c031819501f5005e2f185ed0bea2dec08281bb00ea005c00480210d7e07946a640219b7a008469e81ad007601c434487890f161e343a487730eba01cc0d983ef094a11f400d808106a201b4294851d0a4a23b43ec80791169020646b88dd0ff21f5446c88b30a46147c03cc5a509ea1bb44fb40738ed611f44a4839f15e2206c1cf8af10a3a2072038c8f311fe1474472403b835a00ec3448d9a8077008469e81ad0f1a1d746a6842f007631dc0348a19044901ae33488ba80771e343ae87890e9201ac33481fc80430af4174843e8013005c6318017001212bc03c4009802e16ec6a68073002e353414484990102158c51f80710b7601d40dd85f50bda178c0f88b310cb609645c083bf0b2205d4004885911fe228c40f888d00420a6c4d689648013022c00480a300762304428881711362214271829b1695028e3ab898b1b36138c11940098f521ff447988ed0fb222d4450881d027a16940a480088117239442a820f1166206c44f845d0f4d00ee28e845d1726153c271803a8103005c2dd856308e211bc5c0818b0b22120403cc2891a9901c62dd805d0709005e00b843e80df21dc42088a70f662242011c8dd0b4e20e200bc0171a99007636083a30d561abc313834916a5005e2fa81bb04520074288807516f6158c011801718ee16e418880a303360ee45c082590cb602040458087182a19d464981b10516085c1a781570435005e011801d045201d40dd85f90bee17d42f685e30ac6028c25f82af002e1b041d18345048e01c200bcd3d013a005c03788e4802f34f404e83ef00d206b45f3807909322a943c4878b0f1e1d243b986e506ea36f400b8237053211ec17e8a23074219c40cd40238bea06ec114801d00ea17b42f180ed085e008c1578c771b36027469e80bb00df236446b88391166227c552823700dd02ee04e867f1a7a06b41f780bb0cd21a244208ae308d102ee4748859107a232434482fd019a08dc14c878f011e1b94148813f06dd01e641d8857116a08dc063806f8c1e27da011c229003a17b42fa80ed037601d401e822f004619a403c402383760074051806f0045028e23b8b30804716e411480750bf217b42b1819b0046019c3138a6103da1acc2f082eb08461002037c5b9003a08a403a81bb0bda158c1a783d30336008c1828d16807723fc4568149105100766a6822900ea06ec5bd85f50bda178c2b1823f014612dc060865908e211bc2408b81003a00ec338867700de1aac3568b75017a0b74224834f1a0d00ee5c0822900ea06ec5bd85f70bea17b42f1856306221644065822f02ea058c05d8be6803b18a4313845300760c4411781f1003a2f9a01dc6710cee00ec35740c18146353411f822900ea17e42b18a3f0cb62cd412c8b81077e066c33880c10c4e17341f08ad4818304bc35684111a55) (q (ReplayFast.packedGroup 6 0x8dc690879d1036097c45983cf0c1e1a32055c6850376083c29082450d7a00b40008257029e146c35983310182011405580b704b605fa055c2450376148435e802d029e000412b8685041e093c28d86b30662030402288d900721d2411b8d2116ae0d9c1b5881b052a151406e817f118a2ee423d83a100ea283201cc1bb0a42053c0008257048a1af401682370a361ccc06f85e50b5a011405586890f161e3c3b986e5142218f430c86b3066200e446c854706d60db405b829502fd00e60dd85210a36000412b82450d7a00b439985e5029e02ac344878b0ee6284430c86b3066208dc3c786e50f061b9c05780390602042c1b58295020e05fc5dc82cf1af102be0008257048a06ec29086bd005a1ccc2f2814f01561a243c587730b5a18f420e8c26807306ec0d3852f0a3a053c12285210d7a00b439985e50002095c2d680ab0d121e2c3b9863d046e0b04508876517fa02bc0868cb700721d043a181bf0356085417f817d03f102be0dd81a70a3a148428d800104ae091435e802d0e6617940a780ab0d121e2c3b98a110c321acc19885ad0c7a08dc16080df008a1d9407a80af02360f9414f803f02ca0802055c00104ae06ec12285210d7a00b40a7873301be0114342851b09be168c10780ab0c321acc19880f502360a3414f8201014a03ec0b284b70b920fdc24b40f58376148402c814e815706ec342820f0002095c12285210d7a00b40a780df008a16b411b8a9900b302dc128402d815623f2000c1bb0a42000439985bb00b201140cb802c80b309140dd85210d7a069c088851d11fa1eac295852f00021ccc0a780590e461e240cd8d33060627b408684c509d213ac00481671af206fc19a89c080b3053c17e81bb00021ccc2dd85210e921c5c07a817f00b231b207ac1bb0a42044400087330b760a2407a824e82bb044c03840f58932158c00b858d074203d42d1847b021904460dd80010e6616ec290814f0d0a083c088824f0ac6005c5b5858d008a0e844f687890e921c5c637817f051203d424c847b118904460dd852100021ccc2dd805982ea00b6127802b8ac6005c2c7400184b206dc0dd81a7048a148435e814f000234f402285e50b3e24cc17e87890f161e0c15187650eda1dcc3738a51133a30ec0bc866911b2148c0e88735005a19ac02c870f04b2146c0bf802b0b3618640fb825c805b0e24016859705c5000612c81bb034e091429086bd029e00040ba825b02fe02dc088851d02de23f2088c8d9037a238205bc2ef05e6047c6bc834f135204444ca400184b219a413082590ade06dc0dd81a7048a148435e814f0d0a146c46c88e1041e148c28f812d0bca167c0de87890f161e0c3b2876d0ee61b9c38080b703a21c1439a825b02fe27ec6c582ef023a07d40c1800102ba057c12e861905c607b42cd425d97721acc6bc8331059907d634281f5187e133c195425b8cd6096647c824b11b9095e41e824b1071094e335817e84a319b40bf424f91f6237c125c51d048f10fc00381a6848b10fc0348007034e147428d8bef041b065446f40d78692035a0efc50d14f6140467582b103bd04b647288db11c20c24155831680a7256c23b8052824703f42e48aca80f704940aa812d00f6048a08dc5e5176101ee01286cd05660c6c03d8c01023606320c5c125087d00262b185bb0012163c2c6818b077e0834070424184ba02040048368847f16e4259821c847b0d3c356845105b22a8409c81350485065607889c7032901e61d18125068a01e2119c125004a0d141e0419599261aac0b986ae80ab07ec02a406780ce018c0ca402b83a21c1c015414581ca1d540a2422f857a0ba2115c6bd0479080640e851d103d078e1c5841b080e078a0b9c1730c4e080209ec257027908a61f989948443026c19b8cbe843b0f141ff840308820e6405684468437093c0f580e081bb12dc15c80dc84271864103c0eb087d05ce205835a825b1b34566812c80bb0f143d18b3d0b7202b424b805d0425054632a89ae809f013c115412d825a26d41038a7a805f0d3c01789a881bb02940a88173010102ae06e88e08133318c15e87a300522ac40558098842f22cc2d488dc8427035401e420186aa2e220ecc563058a164a0a1c14303b1078e20d83b2816f187416f4055842616ec002404380aa010c05b401b80aa010c00d41db80aa010c0ed41e180aa010c1d441d980aa010c37641d7808601544fa400380aa010c00141d180aa010c37b41bf80860154379405980aa010c02c41ab80861b6a0b3c0430dd5053e451814f113d04f6143813d050505064b38c4706ae01b2091c00706361aec0df407b86360e9c03d8140821b231c28e88c880af034c32c84b500ad01ee1c38207074d015e052810c80ab1f7c33487d480a70a9c32c807b1829011e46284e111b101161cf88588087014c02a804500ae010c023812315dd056e12a8ce68277093463a41238cd21fe2086c3b70925002e00586c280a317740eb8a250599002e21f800b1316317c4b181bb024a1c0c2f1810d00a2179447b897111d5043609286bd138e187c3568331027613040eb85dd08920822005c1bb131628bc0ad810d10e20be40b3800b02460494342866d041d056e17c81670016048c092810d1552138c1344123931625e434288f503a212bc25d88d509ce0df2086c00b02ce262c17c8685021a) (ReplayFast.packedGroup 6 0x57417640c185ca0bb418a807081470954111822701460b940ae828a816f245400388ec80df0f644e7405d802e049447c800711da2334270800304b2244c16486b501fa353200bc125000e005c466800312261ad402a8962802f229c02e882300de049447c800711da244c271801680bb0174037c6b503f6258a02ec8a701ba2174487812511f2001c476891309c627b43c6875d00ba058c45d405d914e049447c800711da244c27180dd10ba27b43c786e505fa318c48785b918ee01740374017824a23e448980170946237200bc12511f2052400b80958046152a00bc90f000623343ac87570eb61c2439c898b0ee627b442e890d024a23e42b18017025e06d445d884108ba0a9203fc1570922124c2188517022a250a028c1eb0b86013400a40038316000a00fc85511b620e406f889e80371af411a807f0411000e6a680030932008c21f8007034e01a4276801b14de007c04a84bd044a283c60987450e9234f437387010f121af404984c70d2235e420285e312c6187c0284095803e10fc0018499004601a42768479097e00d41f78a290292018e4118669103500d615486c117860ce42df8062803f10fc00f803501de0bf406083ee806b0bbc003824d054e02dc1f783450d820e041998986803f000c25e8225000612f4177801b14de10fc24c806909da0eb46098d3d012604046bc89d105f229643c280ee803710fc00184990046001c0d3806909da11e4342856f006a006c1778095097e031400f8a190eb21d5c0b88711011e132408f80e301de26a417c8d78812b01a421f8007034e008c00184990ade00d400d84ed07ca16e400f831107de02dc3a380ee806b10fc0018499000e069c23c8035097e0f942dc8d3d003e0c441158093020203bc0648b9b1af100d61578d3d0d7a2bf200dc4ed17561e243c1878d0e921c043ae847b098e07c401a8a1907160ec2001c023087e001c0d3806909da006c07680cb17561e343ae8d3d1432000c00f80c5094e286c15f81fc803f025433483d11175000e03484ed003610fc00381a701962eac69e87890eca29bc2f280e501de000c07a81c6800703940658a6f00061a1421f80ed064e0d3c00381a7004601a4276801b17561e0c38084c901c609545b6832f020a03bc3c487650e9234f406683af003e179413e86a108f206040eb816702e21e4c0c783290f29039600d843f01da1a1400381a701962eac69e8a6f0bca1e243b28479054e26e44d3859d0aea05d46b7808f02e20ca44b1802100b1000e03484ed0046006c21f8007034e032c5d58d3d0bca1e0c38084c901c61e243a48765135235e407280e9000603bc4dc89fb0b3a28ca001c4ed0bca03340018b4b01eb15d41468b46819b17946398a5111b9032e21f80ed0036008c00381a700d213b417780cb019a370c6ab89a901c613243808d3d0f060aaa066c2ef000e069c05b89fb02ea0332065c2ef087e03b40118007034e01a427680f50eae34f40658a190e8a1c0426480e3135235e46e182f3054e1e8444d40f585de001c0d3898b0e221a2426384c90bc6101407189a91b8629cc4dc89fb0b120762065c2ef004610fc00381a700d213b469e8a1901962dc417e881518ee226a065c0cb094e286c23e81b3109d032e04a849b08fa023c08f885118ee203a04ac81b18ee22ca00dcd69087e024c21f86bd134e370c0118007034e01a423c86850202294c56780cb0b7e1dac00d8094819b22ac45281bd114d006e276801b161a28a2049c6bd047a03c200dc4ed08f234cc17e8747019a1e243c181c7101a205c04987490e0205ec0bb84f5003611ea06ac21f0361030617c8d79017b0f6c36082a901e2056c4cc8451192902be25f8d848157045c0ac4085826e02f202ecb4f04be12f40928007078a087402e824101aa013c24981c502a10176259805c80f312f4620406380c6007603c801c80c70d14360812507810166003824d12b601644fd8277008a04741a78c67132a06c4038804880b3256c32a810f00b2311c35285e10bb610a4105405982c206c2022c655049a001c4fd8277023a3564581832b181a189c0ff8c690bbd010e1a7872e8073019c359402d80c60d4c1e44023849e000428d801d087d0006342814f048a06ec29086bd0002095c01680390f12008c10780430e66037c2f280590089010e02181bb034e008c27187ab0d0a083c295852f0b4613ac27480390f121ca40a7800104ae091429086bd005a08dc02282fd0532066c181893106ce158c0b385e3037e0cec19a817f035235e2021c1bb00461a1410780390f12053c290804300b3016434540438002095c0a781bb0d0a008c10785a301ba080414f81a709c61eac295852f09d613a401c8729048a148435e802d046e17ac343824f02ce0d9c2b181bf06620cec19a817f1af2093410d8228804700e43c487710e52053c0008257048a06ec29086bd005a08dc0d389ed008a02ac12585230a3e1e94344868d0bd617a418080b702ce06ac0bf8259004606fc14a8043010a08c2055c1bb0a4200e43c4814f13da011446c80590d1900e601c866904b100e60a7800104ae09140dd85210d7a00b411b868511b2083c0558619004600e402282fd053227b43c5878f0ee61b9431d854706dd00e612281bb0a421af401680010156237430c88d90d0a083c01c814f04ae02bc05b8252815f))) (q (ReplayFast.packedGroup 6 0xfc024818b002a10fc00d8bc90d6a366c0018af5113a206446888b104761e343ae82928037137c16881ac802b09341538009007e158c204812901c60cdc4e18cbf00e5004e0048019007e004c00a801b033e0ce200dc01900a5005600085b901ed004e0c580119b3606b40c58003000235e444e89930f1a1d74024881902921dac04a4009807e00040048211096600f411f8d4d054e269c4dc8011008616fc32a813d02c205a40d78d6f13f6029c49d8173132a01b420586b500b1004600480110422256a008c4b30b7208e2004c009033e03fa004c009007e000421f80110026006c153822b12b6010c02081610089004e0088d9b000e069c0c58023002a004c4d38d4c802b012445388411176243c0198822802701242718669113e22cc58b88e1007620e2008cd9b0092001c0d384e30316008c00082b707ae0c3c33e84990025002621f82970d7a062c0048011000219fc00a85c903260624040802b092612445aa843107763522015c26f03e50056003800100ea158c0c88589058a0204046848e80231af400381a7007e1264338801100ea158c0c881990b1a0e3c05040119b36062c011804909c6000457a878d0eba004469e40099b36012400381a709c61af4000803f0316002424c8671004600ac009caf50f1a1d7400881a103f9002635e8007007e062c000804d0156029c00a89fb04e6195c32c80d3017e004c09987d300110056053800700023564136832b133630340ff801501350136098827704f61964028403f8316000415c843f009a059407d84b7014a03740ee86b5009e00fc0e680bb04f60204028cd5901b5013e05284b7057203ec0c581650002015c1fb8b7904ee335424b404d887e001c0d382b90092062c000804d04322d3c1708d3d13921ad402e8d9b035a000c46585e5037a02e40ba804512b5013621f80f50d6a013428d81951a99013621f80f50d6a062c0038055004a069c02e866900f9012e0a381428093062c0344043849a1eec1108c148083259c0a080848073062c0348031800e069c0c580011af200c412c884111ba22ec42e882309420524019890f004a366c27186e8806718cc1508017120500c6003818b000235e4334883910aa22cc40d821705e212ac0a4803111c20c3411b803b15d21ad426f872b0dc21a62018c007031600046bc80250d7a366c10782450dd100be0c580010231006e0928001138e187c00d402d839207ba010c757002315242a5845d00ed003e46d8b931171002624787dd086a109c2ec40019a9a06ec12a843f069e004415681d304920a1400083c900e2012c08980608003069c0108d9b087e024c05e834f04aa00441568285001e09240408d03024a266c0048dd90c0200c46da800105da26a4014808900820bbc356802f092a12441d084990ce207540ba802d09c608143f288f90bca167c0d2402f85de137c09085170862124c24c802d8d1a1e343ae81fd07de19a40544021887e003c35a82030105004621f834f001e09540108011005e1ad4075806514f6080c228802d0626016c5a9402f8022008421f834f017a049412a804f005e04840218c47132a01c45e6402f869e09545b289a9022a01c406a828a8023008421f8093069e02f4092800f04aa037c027802f0072010c4d48033022a0042021c121065d00e621f834f04aa311c0518994805f170c2b581eb12bd008621f834f017a095408280390042010c2e1804903d602240898d3f132a03cc0284021801e10fc12a8039133604141a780bd024a020407080871386256c0ab807f092a12cc0108c25036201340174039887e0d3c092800f04aa017c070808b010200e46ec897f0726033a01cc2ed16da0f2453e8038811710fc007825501c20204082834f017a04944ca8285055e055c03f84950cea0e4c07886ad01160ed202fc43f01260d3c12a80ad0516017c0b58243022600cc00840ad887e024c1a782550146319c157806d0f5a04e45dc40a382d203240b54087810212dc043408d884e1f7203cc12b02a5003e07a800f01d1019635a80f0801f003c0868206801f006403c8065031600940838255011a06c4007810d05160ef406082af0ba612fc32d81cb00e6102c65f400f8032003c046c34b0145003e083801900f206c40868255001e0a2a03cc4771669003e00c80a3020e019403c803d004a09544bf80c100920b9c2e980e719d6196c0398bfb0722003c056840b0cea03c203ec8e111b2236c462804705a622ca032c19f021a079c0c58019020e019432a856b0ad201f406c8025024602c404682550182174c356843e811b079c12a808d022a17f4556851305aa0b6c4a8828b0bba028c0d84065820e006412a865b08ee019460a867303ce042c086c34f087d042e12a828b174606c42fe81e917d9019600c8477004a036408385c9031601cc1cb83910216039c15786771a0a19cc65f83fb03ce0194231410b803211dc03980d9004a041c1a6819f024632fa073c1070032095406083bd03d206c206cc18b00fa041c00c825507a6015406c89c30ac617d43398ba3050e01cc1cd839101cd041e07a818b050210fc082c6b503ce020a07acd9b000636f2074c43f0107009435a808281cb167433d8679055a12cc4e940e3849a0a1c6268c1481bf143c0ef402d826a00b2066c3450d76261409c806e8197115c30d86348193) (q (ReplayFast.packedGroup 5 0x366c23c8009087e08bc3668005002b08cc6a6400d887e0054459866d001a005445880031b360024366818b06c23534573834512de1d7c0758451002e01bc0c28067019a052c54b8900802f002400680151162000c6cd836115ce1b340c58bc8802b10fc6a680350011003e00482a9050a01e4518400d801e005418484b3001206e40008d790d82361452380d1001a0a3442a88e11072236c3e687fa802b22cc007c0091a9a01ac25980ed087d00266a6800f1b7a00ac00b8d3d055e003c00c81a7002a0024024818b000235e400184e11b3610fc1f7805d0d6a0bc4334867b01fa00bc2ce84a51166178c22e85a114de079402a8839018e0bec11b82990662305c3bb401787de003c0c5876b0032069c00a80011af2007c40d88c5008e0a6c00b401f801e01241258379001e005400c81a7009213843a38062802f206c44f809705e21d3200ac00901dd003e00480ef002e00ac659843f002a007c62e859d18c6103c00b8d030092062c0008d79000e069c35a8d9b0046138c1f7800b145e1d5c3b78789001e1d9433489b10bca309c45989f701960eac22e804b0a99007e0008d79002e005468182ad005601240148013087e007c33d81e50b3a0084334881b113e1e940ce88b311b60a6c17881490eb21d5c3b087170eda262c372809104c604b459b8af706de05d40bc8331066a08b40e7821303b6068c2cd40218092146c125820c803f0124009818b000235e400381a70d6a366c01184e30016008200bc02b0012243c42e80011af20054681802b001201240c580310026229c3d8825911ba22ec41180a9150a0bc422e829b02921d643ad8761087e02dc05987170e721dcc3728017003e0514471890301ca0cc4163826313f2179c2b8802703c100c6024818b081e096446e88bb08ba128421f801f800235e400381a70d6a2d146cd4015805600240008d79002a12dc5688d3d07de10fc00381a70d6a366c00f885d1082005c14c87cd1205007e0248d9b09c600240008dc31af200ac69e82af13261e3c372866910aa20e400f823705320dbc07c813f011e0a4200ac3ef001203bc00a843f064a0054004803d005600e411f80631a7a01240008d7905e2002457487290e2e19a40e04015807a00ac0048049000235e442a881b113e20e447082f1087e2ba401c8729047e1c5c29688da8027004c00a881a80271284009402b887e006c67f86bd005612dc05a8009009200c41f7402b8d7a006c67f8a530b823534004804907de2b44018401b804a03d200ac4ab1165002600489628027128c40b401183160962004cd4d0012006401f818b00260094008401380260a9c00080090032) (ReplayFast.packedGroup 4 0xd86091c00480030016005c005800712062374002890f00120004001818711f20034271838d0555001e00588dd00120004001818711f200342508005121e1174008847907ca15bc06e8007001e208c04e88411b3600dc2718b930eb21d5c39c871107da11540f184c680230044005c669001606dc004843f0d82353400e88de801f000c00080090d9a0c6c081869c8017002c21f80090002000c6c28669162d002e06280090002000c0c38669087e1b040938d4d107204ec1268345038605b400740078b760262002c43f00120004001800d07ca030c3698a71030e04246a64003803610fc004800100060c6c18c86cd013e002c002818b056601ec0c6814d005a0ad2001c00b1a7a062c0068d9b0006232446585e5118a10fc00381a7035a0e52005c00501ea002400082b306320c6c15d8154800b062c000800d07ca0024057843e800306ec0028dbd001210fc360800115920052000c1a70092366c2718543004600341f28009087e316400980011af2353400f800b196611743348018803f0024080810880332d0c42a400b834e0124271800d000235e442e88dd121e002c3ab8b92802f366c564890c800b10fc00280031b3600243668025031611e400683e51a9a0aa41a2896f0ebe2f24066806f0b92070c06b40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1851744 : (runProg 6 (evenMask 217) (s1851744,get4 s1851744 0) p1851744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h64 h107 h115 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1851744 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4000,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z1850,Z2791⟩,⟨⟨(R u65 Z403 65),Z4076,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1354,Z2145,(R Z3103 u123 123)⟩,⟨⟨(R Z631 u69 69),Z4146,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1497,Z2361,Z3462⟩,⟨Z863,Z1636,Z2573,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4025,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2835⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1402,Z2228,Z3211⟩,⟨⟨(R u70 Z679 70),Z4164,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2385,Z3591⟩,⟨Z897,Z1693,Z2650,Z3916⟩⟩,⟨⟨⟨Z190,(R Z4042 u115 115),Z190,Z190⟩,Z1200,(R u71 Z1991 71),Z2889⟩,⟨⟨(R Z525 u107 107),Z4111,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1421,(R Z2274 u107 107),Z3297⟩,⟨Z745,Z1565,(R Z2433 u107 107),Z3689⟩,⟨Z981,Z1730,Z2691,Z3944⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4059,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,Z2038,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z579,(R Z4128 u107 107),Z579,Z579⟩,Z1468,Z2330,Z3335⟩,⟨(R u65 Z821 65),Z1587,Z2486,Z3764⟩,⟨Z1037,(R (R Z1797 u107 107) u115 115),(R Z2752 u125 125),(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1100 70),Z1880,Z2796⟩,⟨⟨(R u65 Z411 65),(R Z4080 u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1373 u123 123),Z2156,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4151,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1510,Z2369,Z3510⟩,⟨Z873,(R u1 Z1644 1),Z2583,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2847⟩,⟨⟨Z468,(R Z4097 u53 53),Z468,Z468⟩,Z1408,Z2238,Z3257⟩,⟨(R u71 Z714 71),Z1530,Z2389,Z3616⟩,⟨Z925,Z1704,Z2657,Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4047,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1213,(R u71 Z1999 71),Z2903⟩,⟨⟨Z552,Z4115,Z552,Z552⟩,Z1427,(R (R Z2299 u41 41) u61 61),Z3301⟩,⟨Z758,Z1570,(R Z2456 u64 64),Z3710⟩,⟨Z990,Z1741,(R Z2696 u115 115),Z3952⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4064,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1295 u58 58),Z2061,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R Z1478 u125 125),Z2337,Z3353⟩,⟨(R u65 Z830 65),(R Z1610 u64 64),(R u121 Z2531 121),Z3782⟩,⟨Z1045,Z1823,Z2767,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,Z1890,Z2802⟩,⟨⟨Z424,(R Z4084 u115 115),Z424,Z424⟩,Z1377,(R Z2166 u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z664 70),(R Z4155 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2376,Z3531⟩,⟨Z880,(R u65 Z1675 65),(R Z2591 u122 122),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4034,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1172,(R u70 Z1949 70),(R Z2857 u115 115)⟩,⟨⟨Z473,Z4102,Z473,Z473⟩,Z1412,Z2262,(R Z3262 u123 123)⟩,⟨(R u71 Z723 71),Z1534,Z2410,Z3620⟩,⟨(R Z947 u115 115),Z1716,Z2666,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4051,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1251 121),(R u71 Z2004 71),Z2910⟩,⟨⟨Z560,Z4119,Z560,Z560⟩,(R (R Z1453 u25 25) u61 61),Z2311,Z3307⟩,⟨Z786,Z1575,(R Z2461 u64 64),Z3735⟩,⟨Z1001,Z1745,Z2738,Z3956⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4068,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1307,(R u121 Z2100 121),Z3095⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1482,Z2343,Z3378⟩,⟨(R u65 Z837 65),Z1614,Z2560,Z3828⟩,⟨(R Z1054 u69 69),Z1836,Z2782,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4021,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2806⟩,⟨⟨Z440,Z4089,Z440,Z440⟩,Z1386,Z2223,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4159 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,Z2381,Z3568⟩,⟨Z889,(R u65 Z1682 65),Z2613,Z3910⟩⟩,⟨⟨⟨Z162,(R Z4038 u107 107),Z162,Z162⟩,Z1190,(R u7 Z1971 7),(R Z2883 u64 64)⟩,⟨⟨Z506,Z4106,Z506,Z506⟩,Z1417,Z2266,Z3293⟩,⟨(R u71 Z730 71),Z1538,Z2418,Z3654⟩,⟨Z973,Z1722,Z2687,Z3932⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4055,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1258 121),Z2019,(R u121 Z2944 121)⟩,⟨⟨Z574,(R Z4124 u107 107),Z574,Z574⟩,Z1460,(R Z2326 u125 125),Z3319⟩,⟨Z791,Z1581,Z2482,Z3760⟩,⟨(R (R Z1027 u5 5) u53 53),Z1754,(R Z2747 u125 125),Z3961⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4072 u53 53),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1320 u122 122),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z622,(R Z4141 u115 115),Z622,Z622⟩,Z1488,Z2357,Z3388⟩,⟨Z854,Z1623,(R Z2567 u58 58),Z3850⟩,⟨Z1079,Z1846,Z2786,(R Z3995 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4003 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),Z1851,Z2792⟩,⟨⟨(R u65 Z405 65),Z4077,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1370 u123 123),Z2148,(R Z3104 u122 122)⟩,⟨⟨(R Z632 u69 69),(R Z4147 u115 115),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1499,Z2362,Z3467⟩,⟨Z866,Z1637,Z2577,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4026 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2840⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,Z1403,Z2230,Z3245⟩,⟨⟨Z682,Z4166,Z682,Z682⟩,Z1526,Z2386,Z3593⟩,⟨Z898,Z1695,Z2651,Z3918⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4043 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1204,(R u71 Z1993 71),Z2890⟩,⟨⟨(R Z526 u107 107),Z4112,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1422,Z2276,Z3298⟩,⟨Z749,Z1566,Z2435,Z3690⟩,⟨Z984,Z1731,Z2692,Z3946⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1291 u25 25) u58 58),Z2054,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z580,(R Z4129 u107 107),Z580,Z580⟩,Z1471,Z2332,Z3337⟩,⟨(R u65 Z824 65),Z1593,(R u121 Z2519 121),Z3776⟩,⟨Z1039,(R (R Z1798 u107 107) u115 115),Z2753,(R Z3969 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),Z1883,Z2797⟩,⟨⟨(R u65 Z412 65),Z4081,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1374 u123 123),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4152,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1511,Z2371,Z3512⟩,⟨Z875,(R u1 Z1647 1),Z2586,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1158,(R u70 Z1944 70),(R Z2853 u115 115)⟩,⟨⟨Z469,Z4098,Z469,Z469⟩,Z1409,Z2241,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1531,Z2393,Z3617⟩,⟨Z926,Z1705,Z2659,Z3923⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4048,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1214,(R u71 Z2000 71),Z2906⟩,⟨⟨Z553,Z4116,Z553,Z553⟩,Z1428,Z2303,Z3302⟩,⟨Z771,Z1571,(R Z2458 u64 64),Z3712⟩,⟨Z992,Z1742,(R Z2697 u115 115),Z3953⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4065,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1297,Z2063,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1479 u125 125),Z2339,Z3372⟩,⟨(R u65 Z832 65),(R Z1611 u64 64),(R u121 Z2532 121),Z3783⟩,⟨Z1048,Z1824,Z2768,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),Z1892,Z2803⟩,⟨⟨Z431,(R Z4085 u53 53),Z431,Z431⟩,Z1378,(R Z2167 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4156 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2377,Z3563⟩,⟨Z882,(R u65 Z1676 65),(R Z2592 u122 122),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4035,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1174,(R u70 Z1950 70),Z2859⟩,⟨⟨Z481,(R Z4103 u107 107),Z481,Z481⟩,Z1414,Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1535,Z2411,Z3632⟩,⟨(R Z949 u115 115),Z1718,Z2684,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4052,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1252 121),Z2005,Z2911⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,Z1455,Z2317,Z3308⟩,⟨Z787,Z1576,Z2467,Z3756⟩,⟨Z1002,Z1749,Z2739,Z3958⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4069,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z3096⟩,⟨⟨Z616,Z4138,Z616,Z616⟩,Z1485,Z2345,Z3382⟩,⟨Z840,Z1617,(R (R Z2562 u49 49) u58 58),Z3829⟩,⟨(R Z1056 u69 69),Z1837,Z2783,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4022 u107 107),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u6 Z1912 6),Z2812⟩,⟨⟨Z451,Z4090,Z451,Z451⟩,Z1387,Z2224,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4160 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1520,Z2382,Z3569⟩,⟨Z892,(R u65 Z1684 65),(R Z2617 u49 49),Z3911⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,Z1194,(R u7 Z1976 7),(R Z2884 u64 64)⟩,⟨⟨Z512,(R Z4107 u115 115),Z512,Z512⟩,Z1418,Z2268,Z3294⟩,⟨(R u71 Z732 71),Z1539,Z2422,Z3656⟩,⟨Z975,Z1724,Z2688,Z3934⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4056,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1260 121),Z2025,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z575,(R Z4125 u107 107),Z575,Z575⟩,Z1462,(R Z2327 u125 125),Z3320⟩,⟨Z792,Z1584,Z2483,Z3761⟩,⟨Z1032,Z1768,(R Z2748 u125 125),Z3964⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4073,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R (R Z2138 u41 41) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z625,(R Z4142 u53 53),Z625,Z625⟩,Z1492,Z2358,Z3434⟩,⟨Z856,Z1624,Z2568,Z3854⟩,⟨(R u70 Z1086 70),Z1847,Z2787,(R Z3996 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),Z1852,Z2793⟩,⟨⟨(R u65 Z408 65),Z4078,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1371 u123 123),Z2152,Z3158⟩,⟨⟨Z633,(R Z4148 u53 53),Z633,Z633⟩,Z1508,Z2363,Z3491⟩,⟨Z868,Z1638,Z2579,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4027 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2841⟩,⟨⟨Z463,Z4095,Z463,Z463⟩,Z1404,Z2234,Z3246⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,Z1528,Z2387,Z3596⟩,⟨Z902,Z1696,Z2653,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1210,(R u71 Z1994 71),Z2896⟩,⟨⟨Z527,(R Z4113 u107 107),Z527,Z527⟩,Z1423,Z2280,Z3299⟩,⟨Z752,Z1567,Z2442,Z3707⟩,⟨Z986,Z1733,Z2693,Z3948⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1292 u25 25) u58 58),Z2059,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z590,(R Z4130 u107 107),Z590,Z590⟩,(R Z1476 u125 125),Z2333,Z3339⟩,⟨(R u65 Z826 65),Z1604,(R u121 Z2522 121),Z3778⟩,⟨Z1041,Z1799,Z2764,(R Z3970 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),Z1886,Z2800⟩,⟨⟨Z417,Z4082,Z417,Z417⟩,Z1375,Z2161,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z651 6),(R (R Z4153 u53 53) u115 115),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2372,Z3521⟩,⟨Z876,(R u65 Z1670 65),(R Z2588 u122 122),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R u70 Z1946 70),(R Z2854 u115 115)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,Z1410,Z2260,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1532,Z2394,Z3618⟩,⟨Z929,Z1707,Z2660,Z3924⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1246 121),(R u71 Z2002 71),Z2907⟩,⟨⟨Z556,(R Z4117 u115 115),Z556,Z556⟩,(R (R Z1450 u25 25) u61 61),Z2304,Z3303⟩,⟨Z777,Z1572,(R Z2459 u64 64),Z3713⟩,⟨Z993,Z1743,Z2729,Z3954⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4066,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1301,(R u121 Z2096 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z609,(R Z4134 u115 115),Z609,Z609⟩,(R Z1480 u125 125),Z2341,Z3373⟩,⟨(R u65 Z834 65),(R Z1612 u64 64),(R Z2537 u115 115),Z3787⟩,⟨(R Z1051 u69 69),Z1825,Z2780,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),Z1895,Z2804⟩,⟨⟨Z433,Z4086,Z433,Z433⟩,Z1380,(R Z2168 u122 122),Z3198⟩,⟨⟨(R u70 Z668 70),(R Z4157 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,Z2378,Z3564⟩,⟨Z884,(R u65 Z1679 65),(R Z2593 u122 122),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1178,(R u70 Z1951 70),(R Z2880 u64 64)⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,Z1415,Z2264,Z3291⟩,⟨(R u71 Z727 71),Z1536,Z2412,Z3645⟩,⟨(R Z950 u115 115),Z1720,Z2685,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4053 u107 107),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1255 121),Z2016,(R u121 Z2942 121)⟩,⟨⟨Z567,Z4122,Z567,Z567⟩,Z1457,(R Z2323 u125 125),Z3309⟩,⟨Z789,Z1578,Z2472,Z3758⟩,⟨Z1003,Z1751,Z2742,(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4070,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z3097⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1486,Z2346,Z3384⟩,⟨Z845,Z1618,(R (R Z2563 u49 49) u58 58),Z3830⟩,⟨Z1057,Z1839,Z2784,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4023,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2813⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,Z1389,Z2225,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z4161 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,Z2383,Z3570⟩,⟨Z894,(R u65 Z1685 65),Z2647,Z3912⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,Z1196,(R u7 Z1978 7),(R Z2885 u64 64)⟩,⟨⟨(R Z522 u107 107),(R Z4108 u53 53),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1419,Z2269,Z3295⟩,⟨Z735,Z1561,Z2424,Z3658⟩,⟨Z976,Z1725,Z2689,Z3936⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4057 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1261 121),Z2028,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z577,(R (R Z4126 u107 107) u115 115),Z577,Z577⟩,Z1465,(R Z2328 u125 125),Z3331⟩,⟨(R u1 Z795 1),Z1585,Z2484,Z3762⟩,⟨Z1034,Z1773,(R Z2750 u125 125),Z3966⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4074,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R (R Z2140 u41 41) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4143,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,Z2359,Z3437⟩,⟨Z858,Z1628,Z2570,Z3861⟩,⟨(R u70 Z1089 70),Z1848,Z2788,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4005 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1099 70),(R (R Z1875 u5 5) u53 53),Z2794⟩,⟨⟨(R u65 Z409 65),Z4079,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1372 u123 123),Z2154,Z3178⟩,⟨⟨(R u6 Z635 6),Z4149,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1509,Z2365,Z3501⟩,⟨Z872,Z1639,Z2580,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4028,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2846⟩,⟨⟨Z466,(R Z4096 u115 115),Z466,Z466⟩,Z1405,Z2236,Z3247⟩,⟨Z709,Z1529,Z2388,Z3615⟩,⟨Z919,Z1701,Z2654,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4046,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1212,(R u71 Z1997 71),Z2897⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,Z1426,(R (R Z2297 u41 41) u61 61),Z3300⟩,⟨Z755,Z1569,Z2444,Z3708⟩,⟨Z988,Z1736,(R Z2694 u115 115),Z3950⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4063,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1293 u25 25) u58 58),Z2060,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z596,(R Z4131 u107 107),Z596,Z596⟩,(R Z1477 u125 125),Z2335,Z3341⟩,⟨(R u65 Z828 65),(R Z1609 u64 64),(R u121 Z2523 121),Z3780⟩,⟨Z1043,Z1820,Z2765,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1105,Z1889,Z2801⟩,⟨⟨Z421,Z4083,Z421,Z421⟩,Z1376,(R Z2164 u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4154 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,Z2374,Z3524⟩,⟨Z878,(R u65 Z1673 65),(R Z2589 u122 122),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4033,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1168,(R u70 Z1947 70),(R Z2855 u115 115)⟩,⟨⟨Z472,Z4101,Z472,Z472⟩,Z1411,Z2261,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z721 71),Z1533,Z2395,Z3619⟩,⟨Z935,Z1710,Z2663,Z3926⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4050,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),(R u71 Z2003 71),Z2909⟩,⟨⟨Z557,(R Z4118 u53 53),Z557,Z557⟩,(R (R Z1451 u25 25) u61 61),Z2306,Z3305⟩,⟨Z781,Z1573,(R Z2460 u64 64),Z3733⟩,⟨Z998,Z1744,Z2732,Z3955⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4067 u107 107),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1303,(R u121 Z2098 121),(R u59 Z3024 59)⟩,⟨⟨Z610,(R Z4135 u53 53),Z610,Z610⟩,Z1481,Z2342,Z3375⟩,⟨(R u65 Z835 65),(R Z1613 u64 64),Z2541,Z3827⟩,⟨(R Z1053 u69 69),Z1828,Z2781,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2805⟩,⟨⟨Z437,Z4088,Z437,Z437⟩,Z1381,(R Z2169 u122 122),Z3204⟩,⟨⟨(R u70 Z670 70),(R Z4158 u53 53),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2379,Z3566⟩,⟨Z886,(R u65 Z1681 65),(R u59 Z2611 59),Z3908⟩⟩,⟨⟨⟨Z161,Z4037,Z161,Z161⟩,Z1181,(R u7 Z1967 7),(R Z2881 u64 64)⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,Z1416,Z2265,Z3292⟩,⟨(R u71 Z729 71),Z1537,Z2416,Z3653⟩,⟨Z951,Z1721,Z2686,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4054,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1257 121),Z2017,(R u121 Z2943 121)⟩,⟨⟨Z568,(R Z4123 u107 107),Z568,Z568⟩,Z1459,(R Z2325 u125 125),Z3317⟩,⟨Z790,Z1579,Z2474,Z3759⟩,⟨Z1004,Z1752,Z2745,(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4071 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1319 u122 122),(R Z2112 u107 107),Z3098⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,Z1487,Z2356,Z3385⟩,⟨Z847,Z1621,(R (R Z2565 u49 49) u58 58),Z3832⟩,⟨(R u6 Z1063 6),Z1841,Z2785,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4024,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u6 Z1923 6),Z2834⟩,⟨⟨Z457,(R Z4092 u107 107),Z457,Z457⟩,Z1392,Z2227,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4163,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,Z2384,Z3589⟩,⟨Z895,Z1687,Z2648,Z3914⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,Z1198,(R u71 Z1988 71),Z2886⟩,⟨⟨(R Z524 u107 107),Z4109,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1420,(R Z2271 u107 107),Z3296⟩,⟨Z739,Z1564,(R Z2430 u107 107),Z3661⟩,⟨Z977,Z1727,Z2690,Z3938⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4058 u53 53),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1263,Z2033,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z578,(R (R Z4127 u53 53) u107 107),Z578,Z578⟩,Z1466,Z2329,Z3333⟩,⟨(R u1 Z798 1),Z1586,Z2485,Z3763⟩,⟨Z1035,(R (R Z1796 u107 107) u115 115),(R Z2751 u125 125),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4075,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1349,(R (R Z2141 u41 41) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,Z2360,Z3443⟩,⟨Z860,Z1635,Z2571,Z3866⟩,⟨(R u70 Z1091 70),Z1849,Z2790,Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1851744 ok1851744)
