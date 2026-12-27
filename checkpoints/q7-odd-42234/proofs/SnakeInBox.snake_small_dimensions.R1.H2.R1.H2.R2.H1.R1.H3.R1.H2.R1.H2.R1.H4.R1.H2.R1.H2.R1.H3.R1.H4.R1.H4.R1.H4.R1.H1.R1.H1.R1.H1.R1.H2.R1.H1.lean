import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2189536 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17114710238) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 136352864600136) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 15369789635)) (node (node (lf 1712273) (lf 1187973) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 14027432133) (lf 66527500738633)) (node (node (lf 101715094462601) (lf 16912539772) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 990910679573217428) (lf 139104127639725)) (node (node (lf 15235063971) (lf 138549740404776) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 4501428942933745877018) (lf 974947))) (node (node (node (lf 1220741) (lf 8389599329) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 128108474425541)) (node (node (lf 46731190542357) (lf 14630821978) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 16040714443) (lf 136904835915945)) (node (node (lf 87421711769747) (lf 14228267092) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 122610110881943) (lf 69826572574827)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 68725987057755) (lf 8121131093))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 15704342624) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 4353927054535982596134)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973625493) (lf 6107603027) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 17046839422) (lf 10537361557) (lf 10537361557)) (lf 4501284810151336230954) (lf 53332287348761) (lf 140203773485287)) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (lf 13624713411) (lf 1135028616360984732) (lf 7986798647))) (node (node (node (lf 1433745) (lf 3260721) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 14362402902) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 51132995510293) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 136903762043081) (lf 132507192107241)) (node (node (lf 8486285992611741450374) (lf 786496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 140202699579599) (lf 8523833435)))) (node (node (node (node (lf 1204359) (lf 140203706269886) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 119860995244116) (lf 128105521160359) (lf 128105521160359)) (lf 98531217785703672605851654) (lf 15504007331)) (node (node (lf 12013707411) (lf 11275378728) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 15906480325) (lf 66528037642281)) (node (node (lf 119309428007061) (lf 10201735192) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 1761367) (lf 139104396091597)) (node (node (lf 12013887651) (lf 12080119860) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 121510733439179) (lf 1007699))) (node (node (node (lf 188423) (lf 8389402689) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 125909316706469)) (node (node (lf 99516071190675) (lf 15436128358) (lf 99516071190675) (lf 99516071190675)) (lf 4279914871868140961812) (lf 8781650092566125297862) (lf 132506789388457)) (node (node (lf 102815008776339) (lf 786449) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 999917878962176198) (lf 69826438324327)) (node (node (lf 125906229436579) (lf 116560447045686) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 53332555767837) (lf 8389566517))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 17046683744) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769540) (lf 4353927053985891008550)) (node (node (lf 30238650343447) (lf 12080701492) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 5839151171) (lf 131407546245323)) (node (node (lf 12684894365) (lf 102264782405656) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 53332287332425) (lf 140203773485231)) (node (node (lf 56628540137507) (lf 12483035194) (lf 56628540137507) (lf 56628540137507)) (lf 14161600707) (lf 53332690001999) (lf 136904835801273))) (node (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 7895918115861830975622) (lf 1106016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841239) (lf 4280040988602572242964) (lf 68727060930667)) (node (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 119311307448473) (lf 1085498367919587536)) (node (node (lf 26940786663461) (lf 16107044928) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 1144036915530088606) (lf 8255135803)))) (node (node (node (node (lf 1597587) (lf 8523849793) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 128657088397396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 1876069)) (node (node (lf 14161207443) (lf 524293) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 5302214727) (lf 132506789404901)) (node (node (lf 7969822186296669536392) (lf 12214255633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 4353854988144777773078) (lf 9298240007368016167116)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211759) (lf 122610245001371) (lf 679987))) (node (node (node (lf 1237127) (lf 7584096321) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 3837319128084159971336) (lf 130307497435301)) (node (node (lf 117110136283283) (lf 16643981317) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 114912858317001) (lf 136905372803273)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 999917328870719638) (lf 140203907735787)) (node (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 139103053766861) (lf 8523817079))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 15906349229) (lf 136354743648356) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769480) (lf 131407277777095)) (node (node (lf 47832447049751) (lf 12483354682) (lf 47832447049751) (lf 47832447049751)) (lf 2287648496959042666518) (lf 14295916691) (lf 130307900137643)) (node (node (lf 14832607389) (lf 117657945423896) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 48933972287513) (lf 9372026984762366017710)) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 8338874188302428700867) (lf 69825364451415) (lf 136904768684216))) (node (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494649641645491191824) (lf 139654620758136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053955576194228418) (lf 62129454243913)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 121510330785989) (lf 132507057873125)) (node (node (lf 88521357631641) (lf 117659019165736) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810925) (lf 977398781112287384) (lf 1085498367650955440)) (node (node (lf 57727112224777) (lf 116561655005256) (lf 57727112224777) (lf 57727112224777)) (lf 125907840344261) (lf 1859683) (lf 16980476124)))) (node (node (node (node (lf 172037) (lf 8523751521) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 4280113054993776934948)) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 14966989007) (lf 136905372803303)) (node (node (lf 50031738724379) (lf 1187904) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 122610110882003) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 128654940913716) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 990912328639266970) (lf 1728691))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 138553095848026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013063) (lf 1062975421309026468)) (node (node (lf 117110136348821) (lf 17046741118) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 1080978823360118928) (lf 9150666052579048063176)) (node (node (lf 981886983952621714) (lf 16643981329) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116994424628740248) (lf 66526426882133) (lf 132507192058063)) (node (node (lf 8412526040113556504708) (lf 136351656640566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 1135028616763703500) (lf 8523800679))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 13422878792) (lf 100615985504407) (lf 100615985504407)) (lf 4353710855362368028694) (lf 14698569923) (lf 129207851638955)) (node (node (lf 6375596055) (lf 126454038577176) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 66526963769369) (lf 9372022478413690945710)) (node (node (lf 127005338427555) (lf 13422362688) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 140202699612375) (lf 8389615723))) (node (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 797232803100295312) (lf 14027432139) (lf 57731273269289)) (node (node (lf 3246879176145877778440) (lf 16107233392) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1515577) (lf 121510599237781) (lf 139104127639781)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 1794139) (lf 958563)) (node (node (lf 3837174995301750308872) (lf 125357748158536) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 8412634141899923931268) (lf 6913024067) (lf 139104060407996))))) (node (node (node (node (node (lf 1204357) (lf 17114710206) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 138551887888456) (lf 101716705222823) (lf 101716705222823)) (lf 56630687899719) (lf 15369789603)) (node (node (lf 1204243) (lf 10200743941) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 14832771277) (lf 66527500738601)) (node (node (lf 119309428007063) (lf 17046683655) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 972894631594852500) (lf 139104396091621)) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 122610379350227) (lf 974931))) (node (node (node (lf 1351813) (lf 8389599297) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 128657222615126) (lf 129204361732267) (lf 129204361732267)) (lf 8486466154191170060422) (lf 128108474425509)) (node (node (lf 46732801155093) (lf 786437) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14966972615) (lf 128108608430249)) (node (node (lf 102814874558611) (lf 14362001425) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 122609976631495) (lf 62129856929839)) (node (node (lf 125905424130211) (lf 102266795671606) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 68725718605909) (lf 8121131061))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 16107044960) (lf 12684992683) (lf 12684992683)) (lf 119310502109321) (lf 4058752127208773959718)) (node (node (lf 7822230220957885309060) (lf 11274616839) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 5704933443) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 92369177608216) (lf 12684861595) (lf 12684861595)) (lf 4501284810151336230938) (lf 66526426882121) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 116560715481146) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 1826911) (lf 7986667575))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 1071983720075411622)) (node (node (lf 118209782145171) (lf 14630469639) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 4280059004650550607940) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 8486322024707362447494) (lf 15301640256) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 112713432342723) (lf 140202699579551) (lf 8523833403)))) (node (node (node (node (lf 1335431) (lf 8523849849) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 14227865684) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 15772442819)) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 15906611405) (lf 62129453998121)) (node (node (lf 6789122479188201341064) (lf 11274616849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 52232641470535) (lf 139104396091565)) (node (node (lf 15235113123) (lf 109963242962996) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 121510733373595) (lf 1007667))) (node (node (node (lf 319495) (lf 8121098337) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 57729259987013) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 4279896855820162596884) (lf 53331750395977) (lf 136904835899593)) (node (node (lf 120407194820755) (lf 1187936) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297241) (lf 999917878962176150) (lf 61030076833871)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 121510733455565) (lf 7852564565))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 126459138850916) (lf 15906250925) (lf 15906250925)) (lf 7969930299079227113608) (lf 131407277777123)) (node (node (lf 47830836387863) (lf 12214255623) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 14430150867) (lf 131407546245291)) (node (node (lf 14832378013) (lf 10201071640) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 66526963769429) (lf 140203773452495)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (lf 15235342531) (lf 69825498701911) (lf 16712007896))) (node (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 7896026202252887867526) (lf 15301640199) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617327796375) (lf 4280059004650550493204) (lf 68726792478821)) (node (node (lf 14966841503) (lf 11274813480) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 136903762026649) (lf 1085498367919587504)) (node (node (lf 22542605918217) (lf 16643981376) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 1144036915530023070) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 8523817073) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 131955623329876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 4280131071041755430980)) (node (node (lf 12013756563) (lf 1089600) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 7449862223) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 12215001142) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 4353827965996922093590) (lf 9298240007368016167084)) (node (node (lf 55528088969251) (lf 12080382004) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211743) (lf 999920078253867210) (lf 4501537042519412064306))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 3837319128084159954952) (lf 1062977070778040516)) (node (node (lf 99516339658901) (lf 16644087928) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740197) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 981871590655615122) (lf 15704662122) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 1777753) (lf 132507192090831)) (node (node (lf 6641602578041397330052) (lf 126456051843126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019320927797406) (lf 139103053766813) (lf 8121147495))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443753096) (lf 131407277777063)) (node (node (lf 84022336846697872777953286) (lf 524295) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710855362368127014) (lf 14698602707) (lf 131407411962059)) (node (node (lf 8117414157133615939732) (lf 119856968712216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 66526426865689) (lf 8855513644349823500462)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 69825364418591) (lf 136904768684216))) (node (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398221003) (lf 62129454243881)) (node (node (lf 3246771085906328846344) (lf 15704342535) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 828762948696850582) (lf 121510330785941) (lf 139104396091627)) (node (node (lf 88521290514576) (lf 119858042454056) (lf 88521290514576) (lf 88521290514576)) (lf 103916399665325) (lf 1117012018962530456) (lf 1085497268139327664)) (node (node (lf 3837174995301750325284) (lf 117661166649416) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125908377215173) (lf 6913040483) (lf 16980476092)))) (node (node (node (node (lf 303109) (lf 8523751489) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 119861129461846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 4280131069392286416932)) (node (node (lf 29138736029715) (lf 14228168788) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 16040730831) (lf 132506789404873)) (node (node (lf 50031738740763) (lf 13422362641) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 119311441748167) (lf 9298240007367613317292)) (node (node (lf 55528894308389) (lf 131953475846196) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 999919527894007962) (lf 15168323762))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 6641530511650192507012) (lf 1187847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517816152213) (lf 1080978823225868432) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 16644186232) (lf 1286173) (lf 1286173)) (lf 1116994424628641944) (lf 48934106603545) (lf 132507192058031)) (node (node (lf 8412526040113757855876) (lf 138550679928886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4765294659) (lf 995415378645057692) (lf 8523800663))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 1071984270166999238)) (node (node (lf 118208171548823) (lf 14227767303) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091763) (lf 14698569875) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 128653061865496) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 119311441764553) (lf 1974385)) (node (node (lf 127005875298467) (lf 14227767360) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 122610245099679) (lf 8389615707))) (node (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (lf 1080961229026328720) (lf 13758980293) (lf 66528037642341)) (node (node (lf 3246879176145877762056) (lf 16643981319) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953558581) (lf 119311307415701) (lf 130307900350669)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 52233044189267) (lf 958547)) (node (node (lf 97318121824421) (lf 126457259802696) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 6913024035) (lf 2089087))))) (node (node (node (node (node (lf 1335429) (lf 17114579134) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 139651399532616) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 15906513101) (lf 57731139051561)) (node (node (lf 101715094446217) (lf 17046757502) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 990909030104334484) (lf 132507057823949)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913244) (lf 122610379350219) (lf 974899))) (node (node (node (lf 1613957) (lf 8389533793) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 131955757547606) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489772093574) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 1089632) (lf 46732801187861) (lf 46732801187861)) (lf 2213861519564692815892) (lf 16040714439) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 14362484822) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 122609976631447) (lf 69826572574823)) (node (node (lf 99517413499043) (lf 12214337590) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 53332555767885) (lf 8389566565))) (node (node (node (lf 7379454313395251101828) (lf 3260681) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 16643981408) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 4353900032388126785574)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 5704933395) (lf 1925227)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 48934106505241) (lf 131407411994799)) (node (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (lf 15235326147) (lf 53332690034775) (lf 2039929))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 1908841)) (node (node (lf 118209782210711) (lf 14630838362) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 3394597273064513765396) (lf 1941613)) (node (node (lf 14966579355) (lf 98967321215016) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 136903762043033) (lf 132507192107185)) (node (node (lf 8486322024707295297670) (lf 15435874368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 1144036915530088654) (lf 8255266907)))) (node (node (node (node (lf 1597575) (lf 8523849841) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 118210990497987) (lf 15772442787)) (node (node (lf 10403111059) (lf 12214902838) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 8707854109071898132676) (lf 66527500509225)) (node (node (lf 7969714099905612644488) (lf 11275477032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 4353854988144777773126) (lf 139104127590605)) (node (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 122610245066955) (lf 811091))) (node (node (node (lf 581639) (lf 8121098305) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 14630518874) (lf 129204361715875) (lf 129204361715875)) (lf 3837319128084159971396) (lf 130307766132901)) (node (node (lf 99516339626131) (lf 16107044869) (lf 99516339626131) (lf 99516339626131)) (lf 4279914870218672078868) (lf 62128917192777) (lf 136904835899561)) (node (node (lf 120409073901723) (lf 15302008932) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 972895731106496662) (lf 61030076833839)) (node (node (lf 125905692598437) (lf 119858981978166) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196298414) (lf 139103053766869) (lf 7852564533))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 128108608643271)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 14698586323) (lf 130307900334283)) (node (node (lf 12684861589) (lf 109961363914776) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 53332287332377) (lf 140203773452463)) (node (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 14161633475) (lf 53332690001951) (lf 16712007864))) (node (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 7896026205551489900678) (lf 15301927012) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 119311307530437) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 136903761928345) (lf 8892402629997261095088)) (node (node (lf 57727112241189) (lf 16912449600) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 1144036915261587614) (lf 4612235521360850026556)))) (node (node (node (node (lf 873787397950718084) (lf 8523817057) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 4280131071041755430948)) (node (node (lf 14161240211) (lf 13422362629) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14027448523) (lf 128108608659657)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 4353854988144777674774) (lf 8855504637150434525356)) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956087) (lf 999920078253867162) (lf 1859795))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 131956025983066) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125765) (lf 1062977070778040484)) (node (node (lf 117108525703317) (lf 16912449541) (lf 117108525703317) (lf 117108525703317)) (lf 101716973740181) (lf 132505178579145) (lf 132506789159081)) (node (node (lf 981886983952629915) (lf 16107044881) (lf 981886983952629915) (lf 981886983952629915)) (lf 833265998702641304) (lf 53332287348821) (lf 132507192090799)) (node (node (lf 8412490009117514285188) (lf 128655075131446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371806279240076607646) (lf 139103053717709) (lf 8121147479))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 1105984) (lf 100615582834835) (lf 100615582834835)) (lf 4353710855362368126998) (lf 14430134467) (lf 131407411962027)) (node (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 66526963769417) (lf 9372026984762365821102)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692867) (lf 105785658228184424664121374) (lf 136904768684216))) (node (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 5436448837) (lf 66527500755017)) (node (node (lf 3246879176145877778452) (lf 15704580202) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 855785096552431766) (lf 117112149942421) (lf 132507057873101)) (node (node (lf 88521290481808) (lf 11275075624) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665309) (lf 1117012018962432152) (lf 974965)) (node (node (lf 3837174991453258285064) (lf 119860189937736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 125908377247941) (lf 7181475939) (lf 16980345020)))) (node (node (node (node (lf 565253) (lf 8523620417) (lf 565253) (lf 565253)) (node (lf 58827831877675) (lf 14362083414) (lf 58827831877675) (lf 58827831877675)) (lf 127008023109831) (lf 4280131071041755185188)) (node (node (lf 46730922074131) (lf 14362001413) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 13893198023) (lf 132506789404841)) (node (node (lf 50031738707987) (lf 13422960712) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 119311441748119) (lf 1957999)) (node (node (lf 55528894341157) (lf 136351522422836) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 1810525) (lf 8389599349))) (node (node (node (lf 79791760605864921497911300) (lf 3326211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 15301640288) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 1187975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447589) (lf 1728595) (lf 8855486620552901755048)) (node (node (lf 4093878293) (lf 16912449553) (lf 4093878293) (lf 4093878293)) (lf 1116994424494424216) (lf 53332287348809) (lf 140203907735759)) (node (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 1135028616763703452) (lf 8523800631))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 118209782161559) (lf 14228185172) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957927) (lf 8043744303020015894674) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 136903762043093) (lf 7584211053)) (node (node (lf 127005875364007) (lf 14362001472) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 140202699612367) (lf 8389615675))) (node (node (node (lf 1319057) (lf 1106053) (lf 1319057) (lf 1319057)) (lf 1080961229026295952) (lf 14832738507) (lf 62129454227529)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 121510330671253) (lf 130307900350637)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 52232909840411) (lf 958515)) (node (node (lf 101716168335525) (lf 128656283091016) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172895966150788) (lf 15504023779) (lf 4686022498755334094910))))) (node (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 117661971955796) (lf 101716168335497) (lf 101716168335497)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 14832738501) (lf 66528037642313)) (node (node (lf 119307280490633) (lf 10200743953) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 990910679573102740) (lf 132507057823917)) (node (node (lf 15235080355) (lf 102266661453876) (lf 15235080355) (lf 15235080355)) (lf 1135011022429847708) (lf 122610379350171) (lf 1007715))) (node (node (node (lf 73735) (lf 8389533761) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489704943750) (lf 130307497681061)) (node (node (lf 83418980732527781374738436) (lf 15301910628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4279914871868140961828) (lf 16040845519) (lf 132506789388489)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 122609976533143) (lf 62129856897071)) (node (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 68725987057749) (lf 8389566549))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 16912449632) (lf 11879686309) (lf 11879686309)) (lf 119311039013001) (lf 4353927054535982366758)) (node (node (lf 47830433718291) (lf 12080021511) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 6107619411) (lf 131407546245347)) (node (node (lf 10805813397) (lf 100065759117336) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 66526426882073) (lf 140203773485263)) (node (node (lf 56628003266595) (lf 119859250413626) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 69825498701915) (lf 4464643554372395663416))) (node (node (node (lf 1433735) (lf 3293509) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 62129454243941)) (node (node (lf 6715326495144419672198) (lf 786439) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 4280059004650550607892) (lf 62129722712165)) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 136903762026697) (lf 132507057856721)) (node (node (lf 1384489) (lf 15704342592) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 1004422578034032798) (lf 8255266875)))) (node (node (node (node (lf 1335443) (lf 8523849825) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 126458065109076) (lf 101716705222793) (lf 101716705222793)) (lf 127007083520195) (lf 8634112179769926238370)) (node (node (lf 12013723795) (lf 12483338298) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 1695823) (lf 108807751488355205353373736)) (node (node (lf 7969822190145161576596) (lf 12080783412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 3468384250458863616022) (lf 139104127590573)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 122610245066907) (lf 811059))) (node (node (node (lf 1122439) (lf 8120967233) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 3837319124235667931144) (lf 128108474179749)) (node (node (lf 117108525670547) (lf 16107217008) (lf 117108525670547) (lf 117108525670547)) (lf 4279914871868140847124) (lf 101553901350691461298487312) (lf 128108474212521)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 999917878962077846) (lf 132507192090855)) (node (node (lf 125906229469349) (lf 12214599734) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196298398) (lf 121510733455517) (lf 7852433461))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 128108608643239)) (node (node (lf 47832446984211) (lf 12482723847) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 14295916739) (lf 130307900334251)) (node (node (lf 14832345237) (lf 116558433779736) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 66526426865737) (lf 9372026984762366017742)) (node (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 52232909938767) (lf 16711876792))) (node (node (node (lf 1695919) (lf 3162463) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 7896026205551422750854) (lf 15435874311) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530086) (lf 119311307530389) (lf 62129722662957)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 1117012018962530504) (lf 1085498367919390896)) (node (node (lf 26940786647049) (lf 17046683712) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 3579091739248066953248) (lf 139104127525053)))) (node (node (node (node (lf 73733) (lf 8523817025) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 3984965149814424109092)) (node (node (lf 7748434236364146507923) (lf 13422862408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 14027448519) (lf 128108608659625)) (node (node (lf 1269787) (lf 524305) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 4353854987594686316566) (lf 9298240007368015970476)) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 999920078253801626) (lf 1859763))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 136354072559706) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995749) (lf 941365585509941392) (lf 136904835670185)) (node (node (lf 981886983818403986) (lf 16107315312) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116994424628740264) (lf 48934106603593) (lf 140203907735783)) (node (node (lf 8412526037914533249156) (lf 131953610063926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 2398355985748246003744) (lf 139103053717661) (lf 8121147447))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 131407143526599)) (node (node (lf 118207768879251) (lf 13422362631) (lf 118207768879251) (lf 118207768879251)) (lf 4353683833214512447510) (lf 14430134419) (lf 131407411765419)) (node (node (lf 6375612447) (lf 125354526933016) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 53332287234073) (lf 9372026984762097385646)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 55530236715075) (lf 122610245099727) (lf 8523849851))) (node (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 7315497029) (lf 66527500754985)) (node (node (lf 3246879172297385738248) (lf 16107044871) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 855784546461073558) (lf 121510599237829) (lf 132507057873069)) (node (node (lf 88521156264080) (lf 125355600674856) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021045) (lf 1117012018828214424) (lf 1007733)) (node (node (lf 3837174995301750325256) (lf 13422559304) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7822338331541218279556) (lf 7181492323) (lf 139104060407996)))) (node (node (node (node (lf 1122437) (lf 8389599345) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 125358687682646) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 130307766132963)) (node (node (lf 46732801122323) (lf 14362386518) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 14966972619) (lf 136904835915977)) (node (node (lf 10404224882845128286226) (lf 14227767313) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 122610110881991) (lf 62129856929895)) (node (node (lf 95119098552483) (lf 138550545711156) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 53332555817045) (lf 8121131109))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 15435874400) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 4353927054535982596166)) (node (node (lf 7822230218758660702340) (lf 10200743943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103916265447573) (lf 5839167571) (lf 9150634525732254580904)) (node (node (lf 10805813403) (lf 16912621692) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 66526963769431) (lf 140203907735727)) (node (node (lf 56627600613411) (lf 12482773050) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 1135028616763637916) (lf 7986798679))) (node (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 1044962122311188646)) (node (node (lf 100615985488019) (lf 14362001415) (lf 100615985488019) (lf 100615985488019)) (lf 101717107957911) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 119311441764505) (lf 7584210993)) (node (node (lf 6715398561535624495238) (lf 14630469696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926090784102505085681668) (lf 140202699612319) (lf 8523833451))) (node (node (node (lf 1450129) (lf 1187845) (lf 1450129) (lf 1450129)) (lf 1466419) (lf 15906480331) (lf 62129454227497)) (node (node (lf 119307280507029) (lf 16912449543) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 990910679573217476) (lf 139104127639757)) (node (node (lf 12013838499) (lf 136350717116456) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 4501428942933745877066) (lf 1007735)) (node (node (lf 92919941079177) (lf 131954818023496) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172896167501956) (lf 15772459235) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2189536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b419784e715cb2554051899295bf1e2c3bf82d295bb07240e58a97952e0002563c09909cd117e22f8adf14912afe047879a90a313443cd445f958e291c428845f045e08c4114892b11d222943f08abf145a11b4235846515760054038805b025e0a7c2d98adc95bf117c42886d7045e24ac4748adf074a01c4570c49f10012b7e22f88510dae200a563c85108be08bc1188229125623a445287d70fb62924516846d08d6119455d801500e2016c563812f053e0e940a8835a95bb0d6c0b58594958f214422f822f046224ac47488a50fae1f6c5248a2d08da2b6c00a8abd825e1652428c45f045e08c411487870eee24ac47488a5158e21443ca8799151e2aec51687e10fb629245238abd0db61b9455386f90de628f45218add06b60e941d08071135e27845758015011613445058adf13ee0f6c33e861295bf1f8452486e5141628f450e88010b86128c5708adf147a1e1c3bb88a515ca1adc30a8975036a066c165899295d728743cc87950f0e1ddc26783c914161fd4400814f0b862b7c5708ae50c2618541ed818f13ee0b2c35b8993033625d2574c0cd05a92b9e0e282d295cb1f2c29987890f0e1dfc3bb861307b627dc2b6895515c703342884ae18cca199c32d8a3e95bf1dfc3bb8a4514ee19ec18387c695bb2294474845f0462214455d8a2d157a1f84524835510052af645288e908be08c44288abb145a1f6c5238ac715c1214622f822f045224ac47488a5157a214452487d70fc2291c516812d025e049c0388ab5154e016c36d85b1094e164a428cabd08be08bc114892b11d2229456e8a470fb628b4096812f024e2b6c4288ab500b6164c24586da95bb117c55e8357158e2b7455e892b114a05145538ac70fe52af656f8abd0b3628b43f0880114912b7e22f8ac7157a166c51687db15c2291a56ec7f70d9e1e6a55ecac708be08bc1188229157a28b43f087db1492291c56f8add15c31b2c3f94adf8d9e1fca56ec803159b0d443cd4abd925623a4452859915b629243eb8a47157a16cc02d4ac788be08bc118892b11d222941a78ac714922b3452387db145a2aec2cd8adb8bbe17740384acd958e292422f834706960d8c1188229125622941bd8377159e016c4f08acd0f362b6636a880295af18143cd4ad58e62200a566c993125623a44528795151e1b6c50e88510e62290c3f888050b3a16d4243816914162b545668ad3905a2912566c993114a2b4451e8ad3159a27da56ac2f905f60bc44d74ad38f121ddc1ed853709c52b4631c86330d5a06ca566c78b0eee0a9c154818f014618e44aa8a3d0ada066c3e7833312e92abe000819d155d2b1e22f834f046208a449588e9114a1f5c3f08a47145a0dec02d8abd8b62166455dc4db09b2005222fc92b114a2aec55e87950f2e0d7c22f8ac714921f5c3f08a47145a0dec1bc8599159316c402d4ac788be2aec55e879706be0d843ca892b11d222941d283a310a201c436f8acf148e1f6c51685dd0b35117e55d8abd0f2e0d7c1b0892b11d2229455f8a49074a0e8c038845f08d62b2255ecabb125623a44528abd14922b4442886e3159a0d7c1ae829d053e2b1c00a4acd91d224ac55e8a4915a2214437186dd157622945678acd148e1f6c516846b00e20e8c560836095a32af45248abb125623a445283a506ba0d843cc829d053e005456686e1159e291c3ed8a2d0bbe166a567c37b154d2b3649588a508da118c564ca2d0fb6291c1bd837900b52af655d892b11d222943eb87e1148e28b455e846d157e0d7c560c29d053e005255fc7d7148e0dec5604abd8dc22a9c1bd85b306be1e642cc4abb925623a44528abd02862aec096812f156a2b0c4288a490fae2b045238aa7157d2b0e36e86e304a211fc02d4abb957a050c49588a5145a2b0c3ed8aba957b24ac4528abd025e048c51687db148e2b1655387f2957b22944748ab5158a0a741a98015157a28b456487e102ca2b2e4028a48957b24ac47488a5025a049c55b846d154e1b8c52387d715792b1645288e9156a24ac1ac8163158a1b74371847f158e0054564812708d6016c038824f04ce0632564ca2d02661f6c0a287f5148d2b1e49588e908da11a451680710fc20e8c5244ac582c624ac47488a504d601c43a384a114922afc3eb87e1148e28b40938aa6958728b43ed8a47157e24ac452814306f2016c23e8a2d0fb61fc45234ac1925622943eb87e1148e28b41bc846500b52afe49588e9114a1b8436f860b0c1a00540978129145a1f8455eca4910a31d243a380709093214441cc0471072212255dcaa7148d2ae638f8640906720cc0004ab78c1611b43704ab58c16183400a4ab3905a2782558c001155f011c4198879108d2ab62ee8aab8b262aa62508800954f1c0437f805a954b11ac2ee859295471e8c1534aa18f2e2a2254fc4150a512a761ed89f695371efc31f4a99858a264a54bc05d106e21ec4284a9585121e4a549c3c507821b6a548c4010c892a3e26a84d700292a360e7865e951703742964a8983aa197a543c3ed0a052a1618889a495072694540c31b12cd29fe53f8a1d0aaa27ca53fc53f0a8627da53ec301134a0c444c2430186020c1c4c44a7b94f6294452d866714d129ee53d8a4b0cde293a53dc6690cf6296253bca7714f2281c29f8a0a94f3152c29c8a1c94ef28545138535148929d6098800300b5) (q (ReplayFast.packedGroup 6 0xb241dc8bf385260a5400a48bb8d321f3243fc38d15d10286040807f0dca1b9c5f9409d8f86244a039c8bb10fe01cc04e80a11561307e0c381e0983b1eec3df89411262306e34c8c0698331f9c54a487b8ac2157448e83db124120de43d8836982f020403d86a3082a1132424c84900b9305620085129827033416b4c1180fe01ec3cf87ad1276243c359832f0435303e188891896a7028c5a94c0d8f661f1a605c1bd0c813026188828306ca2a8a603c08100fe2c6a602c4c11807167c2714847908e011a600c5f5010201fc37286e7126e1dcc39b86650c7e24c25ffc5330ac215b44928bfd92122fee25f8bf98146139a5fbc68117d520d61e9844c906720d44194bf5880614325f9c773126d2fc605182a897df1bac5f54bed889a24725f5c3db0c252fa63cd83cd17aa16243f84be78f0a1dd4051819b06260aaa5f2c6eb0c250e161e0847b07f90e0e1c2805507052f8e266859497c31fd43f985b716f52f7e04780e697bb075410c4bdb890a12043194bd98e76076432e4bd794a21d6c33e8a7b082a28025eacaf908dd2ebe20e8bae97a7121c1fb4bd1890e0ff25e0cbc1179e25b433f89f8979f1a2c33e8976979b1cec3b84bcb806200d429888e09793012c02680810e321dca5e0cbc1149d2f1e49b881912812f163328023004a225c33c86851152229c5e1c5fd0c6d2f064ff868512f92efe5df89fb0d0a25e25dfc66b0cda25b25dec4d30b36164c298808d0b6604c2564c5b315912eee25084950ee12ee639e84b30ee12ede209865a976b1e542814b458abe2d125d9c69b0cb92d8e0a5848b16c52ec60e682f2975f1ce432d4bad83b60bca5d5c7370cb92ea60de82d2974f093402d4ba586621f325d1c1bd05e52e862b287d0973f0e541694b9d8e6220025cdc3310f9d2e663858b9786fa1fca5c8c37f06fa2e42337c7b50bee19bc5cac4030c7d2e4e2ff879a97231c2402d486f90f221ba42ac01d00322d8241fc05d107e2152589c7a916252e3e3cb86dc971b0be43e74b8b877e10825c4c3250fa12e1e1bb87f6970b04bc1b04b838e0a016a5c0c6f10ed92dfe1f9863296fb1c0c3f94b7b8e122d8a30ec5f30c7d185e30b87790c392de614b83a106b52dde13781f896eb12943b84b738bc22dc63a5880096df105432d4b3d90062cf44024b6d84ce01c25b5c6990f952da6200863e96cf1ebc5854b65864a1f3a5b1c70b00b52d862d384e496bf1ac43e54b5d85120b4a5adc6b7166913ae26985d90b291396272877b09d52d661bb835a96af007400c8b5296ab0fd402d4b53897e13a25a8c28f064a0bc25a7c70f00b52d3639b8802969715743e84b498aba1f3a5a3c55d168b132c2964b438ac21f2a5a0c28105552cfe3d182aa967b178c39f80709677170c3fe4b39851e0c841794b37803600641554b35865e1f42599c401085d2cc63cf87c6965f17642984b2d85360a6400a42af8f5e0aaa152c2a50efa0aba595c41516392ca61f98452964f1a4c3e54b258df21fca591c5670f95124e203850d092618fa590c4010a192c7e20a865e8b9f1efc26385cf080e143258ec4cb0ab614b258dc7370ee12c66147832505e52c5e20a869f0ac2197c3ca852c962b1e8c3e34b1385060da41534b11890e016a587c7ab07b61862586c5f30c292c2e3f284c10f252be623e8af89613132c2ae852a960f18dc31a84890e0e016a582c6370c6a12241fb4a99894a2a62581c74d094a01c2580c2310dc52bf60e786a10cbd2bae39786e2953309ac038477f8c12005222fc45f14821f645238a990fea2bac3bf8a9908be29043ef8a490fb2291c3f28a2d125623a4452837b06f2016c57e859708ba2bd44044afd88be2904575877f0fbe29241a4880895f708ac1b04aeb88be29043ef8a4912561f94516877f11d22b6c565c3a310051e2e38f8a3e8eff2a6422f8a410fb2291c3f28a2d125622943fa837b06f2016c3f8847f0efe1e641a685988eff117c52087df149223a449587e5145a2b2c56d874d147e1cfc52187d9148e2a643ff82650fea0dec452837900b61fc43868a3d0cce12243728377132627841b185d904d2177c38e8361025e163c57d8a4515fa26bc17d877f12ea1e2c3c387770552184c04c850514161384575477f8cce1e1c3bf8aff838a190257ec2f705de0cac0744afb88be29043ef8a4915961f9451688e912562b6c39f8ab39566290a565ca9908be29043ef8a490fb2291c3f28a2d125623a45658af50942165c1a487f495f311fc3f84acb88be29043ef8aca9533117c52087df14921f6452387e5145a24ac47488a50b6216cc02d837915322bd44028adb0b0e2bde110835c95eb0e941d1807095332a6414f88e9114a0a7400a879908be29043f28a2d0fbe29242ee84670b360d4c4024a9988be29043ec8a470fca28b42d8892b114a16cc02d837915320d64579c2450fe52a6622f8a410fb2291c3f28a2d0b6224ac45285b300b60de43ef8a4911d20e941d083a313c201c44d78adb15312bc6304879a95df180c3cd4adf8e7a200254cc38b0fb2291c3f28a2d0b6224ac45285b300b616b4505859d0fbe2924400874b0e7a28fc54c8a4295a71b9c3094a998fe61b94387824f147a199c54c8adf15a52a6617c82fb15312b7e56f81c515d625d2576c0d1019e2b72575c7890f0e1ddc30983db13ee1adc3e587cd0a66) (ReplayFast.packedGroup 6 0x318629d8c6098cb026460b4c638092220404580c098c31ebc5fd4c5f80c60184025880310021fcc3f88c5f068e08cc0c4818b17d21b6a62fc063009a1b7c36e8585079e11ba62ec06100be0ddc5b283aa98b7020403f87310de61dba62cc3db09c5311649980a100e6311262bc363054d31563758614814301cc49985f50c2a1b9c49b86b101422472625c4bf09c52d060c0879a885701cc49985f508562d0462a86b1189531565a08073126631162fa8c4498a701fc03d8c5186522f725a0c665185a01cc6288937180e1f3449882f90cda2434194832f12262d044874c518a6610ac2b3892112561844026804b0eb61c5460b859d0b4e31363f8893e985b250443fc87f1255304626d813088572474495842b0cca19f4616487f903a2462215c91d0856131c4938783097a14cc43f89211822313449b4c11923a07ac308893300be013402580491102304438c85ad0a0a1fd41fc83c1078a00442cc879b069a04c2608c5f5010201fc3b9876f0d321c746084c4f8b5a24fa626c93300e630062fa8c00885724cc03985f508560284625c93718031b9c30a40a180e624cc2fa8c010c2a24cc040807f00c6018437280a10d321d643b74c01988e30740398933010201fc3e686991262100c58686e50ede1c746004c498e3a2002623c073126617d43e48c4581421852215c9330a6601cc49585f50cca19f433589371262307460389410b96028430d842b0a19303e19482f283d714cc04c81eb1212303c49087ab17ee0ede2b2856d076e2492621c93b188320bc48c4c0f8a6615ac2af80b70ad224ec492890f123a1ed43408c0f162907ae0f581e898770cbc3e64c17897e139a608cb95126107ae30880f103d6304460b804d0096012444087f30fea1c5427c80c3017a003c008808b052a30ec3cd4c3f851230f625f87929877183c603869b0aed305e026804b009222043f987f50e2a13e406180bd001e004404582950f36306c3074c1183d6305c60887f49873076c3314c3183b6197a5f6c08100f619943428bec982301340248c10982f24cc2fa807301e207ac618806300be013402488810fea13e449080bd0f560044045808708e2166c2f68c17127621ec30d4c378982167c2734c178f3e1f1461880f100e624cc2fa808100f6018c02f804d0c2a186c33286830cd21a041e9890d1262247460b844d0ae617b420784f909de11c42c94c3588e2166a618c1eb0dca24cc37587f3127d304627c85ba83d707ac5fbcc27127507be3cf8bf683d703c43088933010201fc024888103d207ac37286e7126e1dcc3f8869909f2030c05e82b9001e004404581ed8c1e1e6a0f5c92b03d202640f587ad0f56243c49082c309f224640b787ab1242159c48e853303de07b448641ef8c2201340258c110e2a1fc20f5c0f100e624cc2fa81eb0cca18520f5c049110207ac03989330bea07bc30a4c2f86c6026417c82bf054a243a0f7c1ef185b19ac49b8931180e2d9e48c881d128107be3328049110219f40f5c91d0ace030c15f87cc83d324fc0ccc92b10522462039c9330bea14cc0c78c27127601cc48c81eb033224340cd890f03d20a4416482c501320d8c1bb8b67127e24946168909063230c406280cd03de244a616c7a50a6615ac2b68921076f21fc48e41e98bea063c0cc890d0336243c48c8533122a07a404c8b67124a0edc484856b0ada248448e87ab10ff12fc1ed84e8876f2464486891503d202645b38925031e14cc18c8c3110fe031406682c512260d8c0f7c2f1071630bc18c80fb03de0eda5b3c5330ac21594495891d121205bc0f6c039063203ea0f4c18f00fa01ec16482cd04fe0a3c1b1891306060e3416a82d3018a07a408583b7185e24220f5c91900e6309c49d818f0a6624cc17c87c916ce243c1978325066224344898909185a24541c6828905aa0b4c06681bd03da07a40f581c5124a24c42b0887b12562474217816f08020edc07d865f06c602643cb82ca985b309c49d893300e624645b3890f0662242419289130f920be40c7861100fe0a446168925019a30c404c82cb06ee24fc619cbc9185530c629980f5185f05bc4954c2d9266309c49d807312322d9c487829106622424197890d0f920be40c786110a6601fc2b0887b125624740b78685007210cc07d84ad013224dc165837717912d9e3e482f9031e17d403f807b033624341948333042a244c48481bd05020b5c16980cd07160e5449289410aba248440285d916ce249a615c4ab126d30a614482d489572094495419980fe01ec108821b037a199435986a1126e2ae44984073923201cc04ec09d126d064e192828f05890276418892a80e70274613893b031e14cc60e89250ac215942ae887b12562474484892102de12ac35987c9121a066c0cc819300720c64487843300e603ea255cc27127630744928565121224ac0b7855d1242158448e887b013a063c2998c29122630ac486819b0332064c01c8319121e10cc07d832500e712ac0394c2b80fe01ec194821a98531f043de8931180e250204ecc271276063c03f807b0cca027449b8c1d124a158448e86850cd62434498821b180e0ca44a087bd12250276332807f00f619fc33e890d123a086c2b08329013a2492613c919105e24aa612c7290c81308e37587ec90ff09fc147887f122530861c682d480e722f4440809900e6))) (q (q (ReplayFast.packedGroup 6 0x1ec5944ce3810201fc6714cfd97d214e4679892b19f720045e34cf98a7a33d62018c99895a10b2621c2910f352fa62f7853900c2012c0248881117a018c0268c4319f2326449d8cfd19f62fa43ab86930c6618d467a85bb07da13c4237879b0dc233fe560823297d3012c02480630fe6201462e8381068e0d145f486e099f701840318cfa99fb018403186f919f72c9c3a94cf980c2018c2ff85fd0ea532666218c9899ef0a543cd4cf580c60134009817d08de1b82679c703010201fc35287729887310c4954cf1899614a2621c703010201fc3b986a5188533be2fe81af0d2e18da676c7ab18b133ae007801309b933a61b187f299cf0b5457682d290a7214c02e4c658806144a623c6910c652fd618e89188bdf249c024804d125616ec2df85ef0ad6310a2f7c92b0a7216744848c271276159c2ae891d124a131c2e285ef178e311c4a087bb0a662fd44984c478b8a131c299808100fe323c34c872f0f9a1dcc381892d18ca1a646298325121a243c34287ad188d17be2ae89250ace2474299880119ce24dc48c8567123a12b4299816f0bdd339e39b8c7912613396263851099c71c0c3b74ce180be22f41748bde99bf0e2c16a4cdd905624da66dc7c30a21336626385c50a21335e417893a99ab132c54f4cd3802204bc61a4cd1917a220436a86cb0f3633345604ccf8e622022666c79908da2adc1ab859a999701f403d83310ad632da664c18f0c29331e2638ae2998b13343cd4cc392661cc43b74cc1927620844954cbf8e6e1cc449885f7126530be37287ec8a7307a4617853900c6017c2d685e69967066c0fa4c2f985e25046598cbd927e203c4954cbb807207d265cc29106b532de05b8114996b0cac0894cb38a72018c02f85ad0bd532c6350890c995f1c7c656c5f70c7d32ae1c582d299531b9464d4ca785020a9a64fcc9f126d30be6178ca5926e328e64f892a99430e2c38e8802993f20c448c4c99926e20ac4954c41866e02dc19d4c2f809201342ec85bf0a7224ac6178c9f188224ec2ae87cf099615743e587610d621a64401893119321f044894c9f98b61764265808100fe018402f804b00921fcc3b9876f0ffe1cdc49887c10f66244c49d855d0d4a2d941c082970f3631cc6514c2f809201342ec85bf18b624cc29c892b09962464417893b0aba1f3c3e586650d621acc34c86a5121a24c449685f7193e1d843f98ca1121e1eb40cd8c2e994704cc1b0818b046930be30c8c2f07a6140a650c04d11020ac415f879b0a060f141fc4c9f92661f2c34c89310bee1acc48686b10cca1f3c17c88030716326448981c5152214b406282d8993b31cc3cd4c9b8f5a066c5864a91952224c264cc063117a0b8c16d852d0f360f2c2104539809a012429c8c2d0bb216ea64bc19b0c3132562b28b9a99271bcc040807f0ee53246040807f0ee1323e040807f0d321dc2646c6930ead322e040807b082a1a7c2b08450991315843e84c8781460aaa642c55107b61392641c2810f2532063d58c7f83360a9a63bc3db0c2d31ae0cd861698d317cc3c94bff8de61d6229cc06300be17b402f80630bce1614495853918d6170c6348c43124224ac2ce807d00f6017c45e8049110231d463b800f05260a64060890f01de1ebc0858bff0ae131de3e68797124a14d425f859d117a220463f892d0f5602846408741126231b448e843b08820f4463b801499031e5c030804b10061b8c1a8823298ff249434986ab1262247463cc7bf17e931d63cb8921124a24ac29a84bf0f9231d42b68ba50666247448787af18f231ec4968c7d98e218da63dc4bf18b131e6025888102fe06ca63ac921124a24ac29a84bf121215c463a890f051e319263bc295121e31d63d78bfe98d32484492892b0a6a14e463584bf0b8622f4440879b18d21e843d787ab1276243c49686010c06005463a8331064a31944844c758f9a1aac311857101520b22634cc6b00be018c2f385870a72170c2ce8c6882130424081809698e7003c008860e98d31e6c492892100be22f448c8c27127631a456b85fd0efe24b40f5842b012e02843e68103121203b40518325121d028633280a098d32484492892b0a6a12fc03188bd12621efc6348601084e31cc5fa891c98e7020403d86ab089a31c61e984e298d324c449089250a6a31b448e8c690d6231be418893698db1efc25f8bf498d3020403d8c6907960f142264c69810201ec03188bd009a220421383fd0899319e33286670cda1f3449b890d18b60ccc197842b1212028c487477f917a2204303877e8a732fdc29c87ce98cb244c571c7c315c52ff613781f68a7314e44908925097e170c2ce892b0a6a2ff44878b6518ce0cc44898ae312112ff6490853500fa01ec3d78c6517f71ebc29a8bfa8a73249449085c30b3a24ac29a8c69127614e44878c6d0f5e2ff2634c9250a6a03146344c6d921e01f403d8049110231b406a832b01820452636c0c5124a01f403d805f117a244c07787c30502003c042808d011e045417c8333121a2464030804b05ae0b540e2838b072a0e344988941122a200c1b08741046914e603e807b00be22f4636853912762d940768331022914e60628539124931b6062892500be22f404280ef16ca24ec29cc53918d312fc6344c6b809a01242c185ba98d31ed42884c65921231940864c678f6a1f0c49d83251225) (ReplayFast.packedGroup 6 0x1fd45f98bff099630ac5bd8c2d804200942824c2b899605341bf85010aba26725ffc89f1722263a5f9c98d11362e425f6ca1f14a6294445387f10fea1d845bd87cb06fe15744ca87af14192f1e39b8936970302745fb4b6785060a9a575c3a105ed2ade3df850c813b027448c45ef838a191a050c66716cd027604e85ef03d216b449080a112621b34679892d0f562bac62d8ab71653319c6224aeb8bde07a42d689210d9a24ac29a80a1126225045ff85cb0d6231b448e4ab78bde07a42d6892119e624b43d586cd097e24ac29a859d0f961ac455b4abb85022ba23bfc6670c2512ae14b82f68143028429c8d1701421dfc49584ab19262f1a55bcc5912391dfe3bf892b0956028430285ef0d9a14e4024804d127e1704266879b156e2c8c3028509117a018c20f865b0e5e209449b4ab78c0a012c026846d0b36348c1ab8ccd15d61c6a3bfc4ab014218142f78539009201345c08abb0efe24fc2e087a9099a243c3cd8bf3052211b4691859a8eff18142f7853900c2012c44088bd009a16b437c86330c6a0fdc3bf801309b22adc668823295772e0425580a10c0a17bc0248881117a013459489210b821ebc37c890f0c6618d40d483e715762fca5c0c0a1095624ac30285ef0d9a16745c0893f0b5a1be44908633097e14d4638477f8c0a19743bf8cfe970302842558c2b010201fc3978b809653159c5944bbd86ae1e6a255c92b0d3224dc2558825127d12ae34f891d0d2624b436685ef0b3a16b449589210a7a12fc67640a18bde24cc05086650d261a6434f892d126e24742fa86e7095616b4560c921156b1eac5f544ab895624fa050c0a10f952a4614b879a8eff05ec55d40a18d9a14242f7808100f622040268ab50c0e17f449680a10efe16b449083fd0f561f345488c91188a11345f68d090ae11dfe0508ab50bfa24fc03f8c3281432ad42fe892d0d9a17bc3bf80a112421e946274ab58d9a2ad449f8ac10d2624b43d280a095832ad4560804d00962ad438b8937127e1b3402485c109ee159c319891d125a1e9433e8c449583020403f87710e6e32f44a04ab58d9a14242f78881117a01342ce85ad125624843bf8ca519e6301c4968c1d0f9a25043d58c450b9631d43cd84d915760ff455a8bed15fa243255ac5ef12561b342e585ad124212fc2998b2095231f3449b89330c221eac039842b0dce2a4448780a3121215b4199891d178231da548c32f121a19fc622477f8d2624b43d580a08d9b17bc29c805f110222f449284d3184e24ec0f48a910aca2b0429886cd0f362f7c1758bbd0efe24c432f86991a391dfe2f781e90b5a24844928c2712762a442b284d30d9a1e6c45e8539158214c402f8bdf051e243c3d78881177a24cc2fb8ab5125a01cc3bf4ab5917a220402f85390bde24940f48c271276134c366879b158214c4548856517be2ef431e8ce1125601840318cf30ea620245e3477f8ac2247443d866b0c311b364928539184e24ec2f784d3158214c45488561123a07a42d689210be21dfc49886cd197e180461646cd8a7217bc49284d303d2309c49d8ac10a621dfc49887970be203145488561123a159448485ad1242220445e8ab50bfe038c0468085125a244c2cd866b1a4e1f0436986cd161e063c67d890f05020bfc16a4cfb8a72309c49d8a911256020403f82c90f921dcc67d4cbf89a614c43bf89310be2158448e85651242017c45e8063009a34ac0738d2d185b24b43d5887b0cd601cc30c477f80c601343bf86051a552b064928c2712762a442b0891d0a6607a449588bd00c6100461683cb08422b042fe8937125a12b46994c2d8bde249426985390f3632fc2cd8d2306a634946164cbf8bde249426981e9184e24ec2008a910ac22474299892b00c2012c44088bd00c601341e3847108422b0449b84ad197e33fc37c892d1a6721ec33e842c997f158445e8063078e108402684710e822f1a548c5390bde2494613893b152224aa5b3c3db08592a465b387cb0cca1f3c26985290a56201440082e30ca2244c49887c1123220c449b86b3197e24340e28a909a6317cc3368c9699ab156c66a4d2f81620b1a67fc79b0db61b74236818919fd2b062f784d30a7201840258881117a018c026841b19221e6c5608d230b3611c4379872f0dba06241194c918c9a195c6484d2d910222f400a8b2d15dd34ae008808d1869338e3348675125a24742ad8ce29a531b641b04d279a4e25041ca89189a4f0e2c692c5391009348e02f80491a43024c0984b2d910222f45964d1f85060d946404bbd89a614c4071829705322ef423680149a3b0184031879b05d60ba433188050ea9346e2fe8d149a33004420d80e70a61345e3a088009a2b0a3c3cd4d138be61bb45f54bf3910222f45f9879a9a231cdc4004d0f810201ec45e806308a2114c1f284269a1b108400880130796341e150879a97d30ddc1d545ef97ee341c4958be9125a17bc29c804b009221fc4a088050f9e1f2c40082f9193e1acc3b0890d0fe60d8c62e8381121e0e843d6819b194e244a5ffc08100fe01840318c9117fe1dca685c4c718d13426199890c9a0f012402685be9a0b332c4874d03810201fc37286eb0eda1cbc4994be9809201345f485be99c7199433a8ce29a030a445c94cfd8d261972594c6ab1651338e594891c97d333f449d8be91256338c66e4b298102)) (q (ReplayFast.packedGroup 6 0x186c5b587cb0cca1acc3b08801100617642f085e31a7e34dc647807111b2239447688e919fe2372647cd37074e34e46478d27997e349a69fc4cb17c234d601080250a05349e65e8c5c99ff15242608c58991f34dc4e589e306ca0a0c64748798ac22d7a275cd2b0e7e1cf4398861b0a1221e427585d909a616c44028bcb00e2058c0b3859b0a6230161e3847089d721e43f7815109d6186c695873d0e7e34b41b18c0500b201441268cff001a2d1c47686a517da1f2c27b8bd299ff01c42f1880502ce2c242dd4b47806200d45a388d4980b21e40a882a307012fb6352863a97230bf464048798c3634ac39e873f1a5a1fac3e287f104a21c0c3848761172221e43e687cb05f214cc2b28bed1a6a33fc60288ed1a4d34ee1d488049a6b176426988050b2a058c0a18a7489d7186c695873d0e7e34b415186b30f9a1f2c17c8329066615742b086cd1a7609443f78703070234dc0a184eb19fd34b613f8283050234b267fc7c50fd621e429987310e6e2fb469f8c05149628bc69a8a4c980b1cdc1ed8cff1462301451f4d3f8f8a1fac43c8737136233fc4d94d3b8fe21dcc0a8824907011b363b186cc9a57186c40088030bc2178c69587cd0f9614cc2ae85650ac234ec19483ab04ba34f63b587710e1212da69dc2f905460cd41d3807111aa236447488c511ba230401c816f014603ea695c61b100620042f085e30bb20d8c33286990d4a1ac435987671a760b3c1d38d2b00e20a0c018803511aa23b45a3c8c5061a32045a388dc9a770d8c1d5825d0ede1b943f786f317e621ec69b8c8f1a730a0c14089a29a6f1ebc3d68a0c991f323c5258a4d141a26c45178d358f8217dc5854c8f98ba323c18682fd1349317662e8966991f326c6408a0e98bb32fc4bc897312f625bc60fc7c1161521ee265855d0a011d9e3b386cd896e120c3f8461b8a1201fc04086cd19e6316c3f8892d0dca34d430d88011006323c3b889310cca1acc486887b1936243a43dc5090d9a1fd4030805f117a31741d587c90a42146414782f3183e1e6a30dc6e5126617d43b087cb0aba21ec03989210f56186a69ac5090d9a1fd43f886e519e624b462d89330bea0ddc48787ad1a6a1d843e5887b00e6186a69accf3125a020403f8c8f0ee234ce49886650d66326c4864d2d9a563474018803315d6233268ec07115ea3472695c8d11346349e0388d23875234762f1880499ff1fc43b087cd05f21b9439b8731197e1ebc5f6866b17d52fb63d7836317e2253243ccb910e7e1cf439b8bed10f233fc3f8876117e634743e5855d14421cdc39e873f10f22e445f68cff0fe22fcc68e87610f96157444f8b7b06f627142b389f30e62288c3e686e5197e348c3358c9b12e20ca44d58c198f82306268ec8fd144e01c426585011a3a1412691c87917222fb467f87f117e61b9439b8731197e1cfc39e84bd0a021414691855d1a3a349647e80709a470f4c513856713e619ac3094d1d80ca156c2f18b8b1a1b2014684c1670a6133fe39b8731197e0a8c39f873d140e285450888dd1136283c03887f10bc61d845bd88050f960dec1d481670ac2270c4d487c1183212f467dcd0d0a612b6e00880131a0d21e639b873117da32fc5c8873f0e7a21e450888dd1136283c3df87f10e122dec1bd814313860a0c3f38adb14123386263879295b72b6c649c5950b2e0f3423848798e6e1cc465f873d10f2324c3f84cbf8be617d452b4c9397e61c242668505004a313c5bd8c678286166243cc71d0e6e1cc439e8b910fe2324c5f987610dca21e42838c6714b622a452b87cd0ace2dec1bd89cd199a26cc1948bbf197d33363e18c18997f25e465ec19b0c29319e2998c670ace32f444b88a51922228265ec5670f7e14cc5bd837b197a28cc4e387e7197d32f63df8cd108062adc2e28a41199a2722633c7bf1166298c51b8b7b0fca0dec65f89d290f31c7439b87310e7a2e443f88c930e121d84372802516f60dec65e87bf18ce33ec3e58a6319c228da427c879109d33ee6198cd10ace298c670cccd13a533464fe89c1199b1f9465fc2830f2532f601283d30546296c3e587cd0ace13b41fc801100260f143cd82a106522efc3094c9397e61c2425e8783098e14140128b7b189e14040a18599186628c4633c4030cd618fa627c3c108e130ce51b856713e92fce010814d16f52fb65c8873f0e621cdc52888ed114e292c5268a0d0bee1fc43b08b7b0f960dec0a1855d1396287c3f382830f7e1e4c25e84c7145e2b6c2ca4b918e6e1dd43bd8c330fe21fd43b08b910f5e1eb452888a714962fb450687cb16f6159c299814313f228f4201850d0b8617145f18a2e97231fd43f8877b18ce2e443d58bff189e2fca5c8c8a717222652633c8b317222672627c7f10ec21fd439b87cb0f9a14cc2b38c4f1116265c4c5899316f6100c0a18ab70b8617145f18990989f0afc1bf8b7b004a22a444b88a50a0a100c2668ab70b8a2282619c77b0e7e1cf439b871d120229bc52e8a5300e21eac3d68a171866267c63384cd1472313c29985671406291c648c40318eb171455b4c678f5a267c62787ab142e1dec29985671406291c2018ab70b86171451c859502c62012627c7790eea1f3c3e58b65065e19944dd8aff130130ce39f873d0e6e2ffc4808a29142e29bc03884cb0aba178c29484ff0f9610dc5c54bff8fe2) (ReplayFast.packedGroup 6 0x16a427c22906b10176427805c9aeb091411a4cad880632b26b9c5d11ae3131c2864d6f8b4228226b4c2810f8603346b448718d5a1f4241bc8370001219e4388866971f2e3c1ac4d6d8d6e1f326b5c6b71ac535a617f82d69acf00fc2b681129acb03344a74d638ada1f426b0c24106b1357e11883589abb10342964d5b831e2a8a6acc40d0a51355e2ec88089aab134c3cd4c9d993a18fa6a9c6b30f99354635687cc9a9f1adc64447d38d6e1f4a6a6c4c7141132763c6851297070fc4319471386c20d640a18ac28e0f1c1c5c147118e2201643894095812a32726a5c1d505dd35266a487bd0f8628aa6a4c9ab0f7626f26a0ca5f0f76288269fc1db05ed34f602b80550e29347626685ad0fea2f8c664c59304a2050c57c805a99571dec3ba8c8e875f059c0b58b08875b0ebc03583ac986318246184c8f819a15142894c5d8b6e16d402d4c2b80ae01641c04c1f86561f3a5ffc53518952f2e16482c5029a02f25a3c7c10bee1e4a582cb050d9b009431b461b890a12da275c5f317d512ae30d8c8f095613ac366803100660194033887d11922c643b38b4717d21fd43f98be10de61c2c5bd814f0e06237443e800b11da06d43d582cb04fe307a5a3cc8f0d9a23c401880330956232458c88cd0ece23140e2887911b219e43e088030e3a1cc447a8b3d8bee190257ac289151f0e3416947678d6630ea366cd470c362cf46a388790c361b3439f825d1a7a1acc366825d0e7e186c6a388791a7a1d9c3b786f30dca19941d38af5071612ac6478a8f197e2d1c454899713f62dec1bf8be1156a283a5a3c61b10f2351c64784ab07162bd4366873f04ba0e9c69e8a8f0ece1dbc3798cbf0dca19945a387750f82261444689a716f60dfc5f08beb13512d1e30d88791a8e323c25584eb07162bd4366873f04ba0e9c69e8a8f0ece1dbc3798cbf0cca2d1c4c2888d136a26b45bd837f0fea2f844d487ab161609fc62e4b478c3621e46a38c8f095613ac1c58af50d9a1cfc12e83a71a7a2a3c3b3876f0de619945e5888f130e25a45bd8b4706fe09fc3fa8be118ba270a5e5c61b10f2351c64784ab09d60e2c57a86cd0e7e09741d38d3d151e1d9c3b787c505122d1c379888917962dec5f0815118552d1e5a382f906060c243e7856512952d1e0e28caa951f1a944f189b11496272c4bb828906063062366c61b1a8e2bd41c584ab191e21e403885e30752059c40086cd168e1354210852f0aca2ffc69f8a8f0d4a278c4d88a4b1396255c68e8976951f323c2558d3f03c61e643ca8d470c3601c42f18b9d10f21f3417c833519921c0c38588a71362292c4fc895712ee08dc54781c5007219e40c6818f03e934fe3ca86b30f9a0cbc4458995151e1c0c0d1863497ff351c30d807102ce178c43c8c8f168e1354210852f0a6612f458484eb09562ffc35987cd065e262c4c88993131a34b61ed859f1a571eac2714bff9a8e186c03885e3191e059c43c8b4709aa108429785650a662c241d48af507162ffc4e189db141e26a44a7896f1a3b0c6467dc28918331f045734bff8a12186c43c8c8f095613ac6a380710bc620045ce8bff197e12f43d584e307b627ec4fe89c11832269a664c7f30ee60df413c4c5d8f5632fc37287ef0e1216ec0a78cc905952ffe3e2859d0fe21fd45ff87610f9a0cd41bf8b7b114a167c4504b478bc6200438e816716122e741d4861b1a8e2bd42758c8f10f233ec29585310a6615942008b8b08420f2c3cd8c5d0fe60adc1588bed0f9a19943598b470fe2167465f8d1d1a5630144b34d2b9a5634fc6968c05135134fe60289a69a5b0f6c01c842e9a5730144a34d1d941e28c44fd8cd1898233b262ec71d0dca1c0c3b087cd065e2d1c65f8bbf18ba30145078ab513f531764d48ab5134d30163e0863e979725bc3d58c5c968f26c452589f9149a25dc3e085f70cf218fa275cd470c3614242ec84d3100a20045ce8bcb0e7e01c40b181670b2a166c29885b1180912ae6478d4710f2186c28482a309561764269880510022f2c57a873f00e20ea40b38cfa89570a8c6478879168e12ac668800b001a21f447686a50e061f343e587f10fe615740a88bd309d60de42dd8bed090606cc105877299a3351c30d8b3d191e2d1c2558d4710f2186c57a8d4109d614cc2ae85650fea1fcc2ce8703145e34dc506895709822fe2647cd470c361cdc6888b6b0d32200c2f1851f0cc22db60198b6c968f351c30d86f30e621fcc4018d2b068e2bd436f800d17a912ae6a3861b095615743e58d3f1a821acc1b18d271a5a2d1c68e44ab9a8e186c6478d271a3a33440188033074212aa693c73f159533463d68d2d183e3472647c7ad1a8e21e430d8d4109d6323c29987f50fe61acc2ce848b0f9a12dc1948d2719a1351e2f08ade99a334e460f8cbf054601c42f1880502ce33ec25e8d4718b233426a3cd391386282450789a91a8b1fa46a1c7c10f2533464fd89f5134e13043e08cd0983f32fc47888e511ea237460f88cc9a4f09d439f8770991f35042b2855d10f213ac3f987030de61b9430d8c8f0e6e344434c88030a3e1f3432d86610c1200cc13382e103bd323e69b8cbf177e323c6a2880515be34b46a18bbf0752349a647c73f191e200a6a2c5e30bc232fc6968d4380e2239446288f511ba23045f38b0a9a8321e427587f30e061bcc37287f50b3a)))) (q (q (ReplayFast.packedGroup 6 0x38fe0a885ba9c7b004c0bd8b049c7712fc2864e399c72282c29b89f69c7314d429e89f09c6f1a9431a4e358d561f2a719c39905a938c6252841e9c5f17f4349865a9c5b1c0c3194e2b899e0fb41e84e298bfa18ca713c7cf0656252a712c56b183d047608e8ab090b320dc42c80d29c4712b42184e218ace387e34f87ca9c3b17d43c94e1b947a287c2e28a2e924f249c00680090016218270cc01d000221a270bca190f76281a70ac32b0f99212e425885290d72be41e884890923121c3f843e1805a12441f0800110d5384e4c885c5131d38465058a090b8a281a707ce0f06360c444b24e0f92d60c544c44d6b86ca35aa706c7e30fc2271a705ce0b1c1a28b42e88a1c9c1b171c2e58a1a9c17292451585c51475382611186de9c0f17842f1800c9c0b126425184509c0737a41e5852c8e2708c43894e01904623526ffc0cd0a2937f60b281329bf70fd431c4df984ca09a40c64df783b2198a6facd770db537ce037849f1be31b8c68982329bdf1a6c32d4ded8fba1f644e74deb80ca01a42f34de9806a00c42964de782d203b26f2c4a3084d378e3ed87d9146530962fb87b918490e3e1c783991349377e6ef8a670dd629526f0c1650261377e5338dd914a937760f5892c97cb32fc5f24ddb918a21dc6ecc5f50c251ba63748a610dd6293a366c0230d99375e25680390861375601180210591374e30685e985261e6a2f2c5e900da17926e8c06900ca17b26e7c4cf0c161e6a6dac16901d11e263c485108a8f151c6da4dcd82d203ba6e5c6070cb51e2e3c58a408d1319fc3448a50808b01ec0224dc99b8e259c18289429b8f0c6418189468dd31ba43768a4c9b8b000c00282a09b73254c06689ac8a8f36e450e854712a9370e009818908de1b8a6e0c60b0c1a00526dfcda10b7e13fa6d0c503029e13fa428c29510a114e629c85ab1b4136f607182f09b7708fc36e4db98a7e15644a84db791b214fc4704dab87820fa46d54d9f801e0a546cf4db5948a289c2a0895e9b67264c4c7853f133936c602b81309b5f008c01082cc9b5b00d401986629b571b6c689871a9b5326e4468818305dd24160be89049b4f066c5894da58cce25e26d1c9b10656255a6d0c5850b5e344c02d4d9f8162367616482c7049a06d26bec69f0fa135ae141830d18fd359e2b38d198d561f42689c6db048a1b8a585c7c11201241612081b292030a241c6830315cd23f62a08ae291f31eac58548f58f56359a478c7a71a2523b626a8d1891d314dc63648e5813a1fc200ac8af0029238644f88e091bb226c46e48d591262352466c88d119922de45b88ec91b3229447448d191662392464c8b911b1231645588d09183225c46448bd91162312450c885118121f645488bc90ef229c43b4875911221d2431c88f10c52186450886080e32204038485b9102216a017c01f005d011600f80448083007c0204043803e010a00bc075002d00f603a803c802f009c00b403d804e00f2038c87d00e1003600680708017002c0384009801201c200ac8f900292386470801491bb237400a48d591aa0052466c8cd002923b6480801491d323a400a48e591fa005246cc9050029234647a80149193236400a48c591920052460c8c1002922f6478801490ef23b400a4875918a0052431c8d100292186472801490b722f400a406780ce0052032c065002900d601a8014806700cc00a402f805e0052034c069002900c601880148003218c000483d90ea20f2426c87510c1211643a8844907721dc41d484b90ee216a421c8771085011e4258046907b21340234001907a000241dc83b00012c063068b0099cf1f046734b0b8bea2c2a64ec7bf1939359e33584ea89271efc2494aed80522bb256ec02b15b92d8e03e8b62812b024c04a4d138ce2344a68cc00d1a31334e26d8cd29a7f17fc6be4c9b8f86323a5e4c07f179119be38f866e97b30ccc6b54b59853234fa581c3331acd2bf61488b58881319b464d42718c122f62053c035160501de03b82708033006405340d38052034a1f0c02d0811007600e83e087bf00741ef403b8c122bf200bc017007512be03c84ae807b005c01e4c898d56322230dc0810c352e2e01a8b8a97a700945e94c538d42314a5e8c02517a12f7e0188bde884f00d4213441f806a107a211c0350845109601a8424884300d421043fb804a0fea022c02f008912ee04084ba896f020425b44b9810212e205dc021017502fe01080be817b008405e40c18042030213cc07f04f109f603f827c82eb01f40ba4041805e01020bbc07d02ed010e0178042953300d454c40e78062039a074c03101d103b601880ec81d700c407541e38066078a0efc03303bd03be01880ee87ef00941fb40c38042030a13dc07f04f506ee01181ba82e701f40b941e5806607920f0c03303c10ff601283fc87f300941fc43ff804a0ffa0dcc023037106d601181b4836f008c0db41b3804606ca627c47b189d0e1601283849b370b6416a81bd0f2230543304d99852e352a6cbc5ff0df618d26cac1510b82364e02c83889b2311ac2c94d8f88d61b826c6c41d0cc5362e20185d1098e2ada6c4c4a709321dc26c3c76b09361dca6c2c46b0c0a1d0c36d4d8395c6253a6c0c46b095135fe0ff844c9ab7356c31d4d7d8df61b6c23d86329af705141ad4d7982ca0d6a5b1c7f316c61fd26bbc6f50dee) (q (ReplayFast.packedGroup 6 0x29d47d0c4a10b353e6e402880104d63e6c3cc83ab056201b40b187f30ea61b242cd4f9f8cd63e762f98a9b88062a6a7ccc799000e014c2e185cb1172200440287410e961d347cc4f9b8f32001c0298801173a201439f873d1f3311c40388f9782c6166a7cac4031bad3e4e41488d4985b000c0028007185a3e4645b8f8f914a20a44494f8d800e001400186b3190221d2558c3dd07b22ac27c5c82500293e2629a8f87897e2b8a7c2c8b91f033e044524c2d914a30b47c1c8b91f0320744494f7f98f221f27bec49f0b3130b6028804f0fea30b41478297070130b63fa8363113e22943cc8c2d113614d425f804f000e0014001888d11263df41588291068a22f440282fb1b9a3dac7bf8ae311413dfe3d7827f0f2e008400f8007000a000c086810b0f920ccc366887518fe229a158c04f000e00140018dc505623da47bb88a09efb1fd43cc8007000a000c2e185c510022014430834504d616547bdc16307553de63cc855d1a693dde447888d04fe001c002800311260e341828f6f11c22294003800500063dd62558f73906200527b8c3051edf1f0c5744f6d82ba20127b4c7cf0042007c0018f690aca37340858f6b82be05ca63dc3311ece0dfc2ce85ad0b6202743f7805b0046001c6ea889b0f2e3bf43e788a70a6615b42b287ab112e31ec44f4f699002201413583ab02ce05740854f679b5e1fd404e8ac89ecb1c7c54d4f638dfa1bec02d4f61816e0b1a38cc05700aa1c627abc7bf1ead3d7e2018c9a9ebb0f2424b84269eb710142038a969eb30df41bf805a96231fcc3f8837d06fe2c425d3c7f30fe218d40a88ba69eaf100c7aac6790c893d4e2018caa9ea30de41bd8c5d00b612243f84f4f98ce16b43fa87f106f20dec244805a9e9b12fc29d8f129e9705141af4f4986b6090c1b04d7599720d7c1318d749e8f06bc31a4f298be21e5479486129e8b19fc6ec4f438f5a30027a0c6150f1e0a9a79fc3a106b13cf622f87e913913cee495800b00122362557c195155d39b63028e6c9e730c941774f378f5e0da41544f3582c2039a799c1d50652085a798c09b050e0aa25aac5010a0605445aa4f2f8d5e00fc2274ab98bee2ae26f8c7971be13cb6005800d00613cae29684a317153afe0cd83db1d7d3ca61e984fe9e4f031473e4f2587ea311a791c4c10b013c8633d89769e3f028c07b4f1d861e2fc278dc25107013c6621b83bf07f130060cd8c009e2f02642744b4f804e00ac65988ea84af1c345a741f9805a00a4289407783f207d412b80769e2b17d45694ecf8bfa3b3a789c0a309d13b5629e84030c7e1e34286423d85323b520fbc1f703ea08f403b4f11838a2d720dfc5fb037e1902787c3c11e1b11ec1fc4f0b9da614125dac5670d560fcc5da86369e1313042714f078996156c27f4f058abe1402781c4cd0b5a1402780c56d1a313bfe23d85989dfb18d431c86ab07ed3bee1898bf09df326dc4ae8a351d5e2892264c4c90a1935f62b68d7c996b03742b28cb49def0a6c14c88d4953f158454f4ef5892e12e2219c4ad08653bce2ab8039095a1a2c2184ef19bc21662777c5671d653b6676c85929ddb1bc43194eeb8c723ba648286e09dcf136c14d879a9dcb1a442fe87030c693b8e53185f514a13b8606282d49dbf0a6476ec60d0f353b6e0b280969db305942cc4ed783ba198a76ac1d705dd3b4e0a0808701753b4601680271c46235a767c69516dd3b3637c87f69d9710042184ec986ca0d0a763c6f90c7138ce1448e3288f311e425b4ec5921e0024006800b117935be2d38d6e9d87132c2814ec18296045275fc5f30cda186275ec00d00123aee00588749d73002c4684eb78dda2c3275ac3f30c753ace1f984fe9d630fb427f4eaf89a6159472b44c5898a027c2734ead8c0a198a755c5f513313aa64cd8725132d3a9e3fa87f30e1e2b22733c3db085d20de2fe85ff147e1ca4520472194861c8452044c39cce2fe426184c5106d3a961e986369d4717fc31a4ea18bfa38bc20d8b049d3f060c1194843908606fc00b81f49c6b15b471a4e9d897e28aa74dc9ef071a26f274cc565183d3a5e2e58e7c9d2b076c20e8e769d271e345874e91897e152462c4e8f8ac2387a746c72513c93a2e527872114993a262fa8a229d0f252c2b28e269d0b15b470f4e838ac2114a740c6a50f9939fe30682270db939f625f85109cf703344a14e79814a0aa273bc00d001200ca73ac5ff0dfa18e2219c039086539ce2fe86910c69347620d857499931fd43f88cc90b29319e2d687f50fe209442668c2d1a3a319c37c870d00b6050c0a685990a0a39c624f8c4e98cf16b43fa87f104a213346168d1d18ce053402d8af90b32021c6f04c6784a213342d68c2d0a0214142b3848907f2016c1e08c669cdf1fcc12681b29cdb1cbc32d4e6b93c22c2c4d74e698d261a9451f87251485399e2d485a5107139962cf84c117f1398e4f1869313c92fe62a68bf89cc3224c48c89e70fe61fd42db8aa69cbf15743e5468d8d1a27e272ec5571cb700e472cc16f01f1395e06e852a9cab070c0df8a969ca718dc319824f0365394638187689c9f2f6c25b4e4d81ba0bc2723c6f91c8e31743f84e4b838a3092724c9bd161627ba723c70f0bfe1fcc12682430c721b7437083ed09422f52722c7f315f238fa721c3d3031e2f0a720c5ff0df21fc43f98633090e) (ReplayFast.packedGroup 6 0x1f0445988a906663edc2fe8875114e2b2c6b5888e9bfb000c00380051fde176445285e100e2013c6fe888d0546224c15880511fee218c1d1835b1fe20e227fbc28118430bec6104ff5845e0d827f9c021003e1464292810c9fe320c441788af095622ca7f7c8a5112620c440084e5115d3ede3a58fb69fdb098436e4feb84d60eca7f4c26500e13f9e11783a306c139e611a835e87271f0c14082fb0726034416a436d8f5e0db473c4fe58042007c0018111022a3f8e0ad80ee9fc31a843e84f75914a001c00280031eea3f7e468882f11253f761b787a917e13dd64498003000a001c7ba8fdb916e20a44524f75914a224c003800500063f6c4708f811eea22e27edc8a5111a001c00280030f8615040668fdb11ba3f2c66c88609fb722340668541112605bc17d80a301e93f6635983349faf1f3c3e586ad06693f5605182ae9fa715344524d69838a35a25a1c6ab16853f462e58f889f9f1ac43ea4fcd83be198a216c4e108593f2e01280211f9316b47e3c4cd0a0934d62658d349ccb1ebc7324fc5914e2c9c4544fc381a214427e0c7b70f8d3efe33f8f429f7b028c79b4fbb8f82071416982b105f20bf46ea888a9077065441d4fb9869608ca7dbc74d00e13ed611786dc9f5f05ac0b2835c8563001c002800305623de64688f6d912636be41788a4978b3dac7b681729103013c010801f14e91b3641788d089cb1cfc39e807085632204272888b05220a3c447888d05621b341c583991172200c402873f0e7a178c03846cd85621b34272888b051e2234148888f1102001c00280030f9a1f3c3b386990aca21d443e88a116670c2467d42b1800e001400188d509ca222c14786cd1b5e0a440278051070e0ac445c8007000a000c40d80148d9b001c0028003112622947b988811f5e158444b8f7911361e5c3e486cd114e0f6c003800500061394445832f10ea0cc44508039178a14cc147888d0522223c449838d05f233ec4548b330f2e3ece32d8fb18cbe1cec0ef4faf89ca222c147888d0522223c449838d000e0014001832f10ea0be43e58fab115e1a6467d887c9f5b1f045ae4fab914a3ea641888929f4f13046954fa3809e008400f81150222036c0b94f8d842e086c12d827a89cb22940038003000a224c7b98881000e000c00284e5116e224c45284ab103a22e2157c19b055d3ade0e287c10c8131fe003800500061a64359887d1a6221d2478c56511130ccc3e744e591023de444d87af000e001400184e50cca222446086ab0d6e1a7c35888a710ea21f400a819b1d6d22260038005000622241b788d4911322047bc889b18fe229c1ed888909ca199413f8007000a000c7c680150dda23c43508c6b10e923c60038005000600544408f79113631fc47888a698ff22940038005000613943528f8a911322045c685611112225a5b0c80d0029222617c84e511023de444d8007000a000c2b288a1062622246a886b30d423e8a478c8f110f913964408f7911361e5c003800500061b3445384e505f21f4429985610aca225c45088a507b6028c5b044e58f2e1b3445388811ef2226c3d7827f000e001400184e50ac21f447d380a318fe22127d3c8811ef2226c3d7827f11260dbc15444e5912e1e5c36688a711023de444d87af04fe001c002800309ca028c44285650fa231fe199889310ea0dbc63f44e58f2e1b3445388811ef2226c1ed88a50b4e15242724fa58d4a3e344534fa3914e21f447880149f43028c7ccc7af05513e3e2018f658bee3d927bbc4bf1ecf14ec5714c2d833619fc7a04c058ba22b8a53ac1150222056c0b9488191023e12455c44f1dea114a440c89f114a000c00280071f1e22dc53a8c2d009e008400f8053110222ac14b888d1b9a301444d85bb1f1217742ef888500e20e8c7b58803021a1d342b6887d11d2225a602c89f11560a5c4468c2d000600140038f8f116e229453a87990b5a34d42b588610a6630126e2c4c718f1301666388a09157227c6168003000a001c7c788b711021e640278053180a200c25388ab0e9a01c42ef81690b7634d42b3856b083e22847bb8c7b0f9a194c17a4c7b8f2e0b743e4865e9157000c00280071f1e22dc44f8c2d1102229453a8799009e014c43e88ab0bbe3e62455c89f000e000c002887d0f7e30b47c788b71102301440184a7111e09fc03885e70e9216b4455889b0fce17dc25f8c7b051e22f43d7879298f7223c13f8051000e0014001888d1b8a0ac463d8f6711420be44498f9b871a3dba602c89f185a000c00280071f1e22dc44088a514ea09fc028838b0ffe05ac602887d1f3601c42f383a7111a37141588c7b1ece228417c8f6e9f371e640278007000a014c00185dd1f3130160b58797180a01bc25183ab05cf0b9c3314c058f2e001c03882670cba198c34f841e91031e5c028802500a6008c400880504d6301444087410e961cdc03883a905621fcc38a86930c6d220660288a514ea1e640278007000a014c001887d11023e6643085bb098e34d42b3853318f2225a602c805100209ac38e879700a20094003800500a6000c0118297074a0d1444680710fe61d2c39e874710fa22ac38a85f70c6e1aac33288970806301253ac799000e001400185c30b96171445c8861100220147cc826b11020e941a98fa100e12206400880504d61e644408051009e014c7cd83a900e2))) (q (q (ReplayFast.packedGroup 6 0x225e00a889b11b1139646c84e511360052440c0030f322202449c47b08dd222e1218fb8910b092413d48818aba37a2272c4e50fe121860a1813089cb000c42d8be111b22354272881d1191139600180690b6a16b4237879710b6317412186e1118a3d641bc82a110c622f446c88d509ca12ac36644e5800621843f488d904fe23846f584c7100a344416d887d0bee1efc3c9882f0f5a2344740887685631ffc2984195848208ca07ac145026501c640988c880a718143a0866280a30b1c165832f0369013e1ee83d9155d00961f8844c804720b446a401f800600cc018827f05020a0c4668aeb10c5001e0ca82850555001606680f48007001c002800311aa3fbc00380050006229400f8021914e234200fc8a5003e222c440805100461a7c4498831115e1cdc4018071074e09e45dc401f800e001400188a51fbe229400380050006007c0108fa9002900864458881113e14246fe82b1000e001400186b10e6213943e5860f0752159c3cd88050bbe137200fcf910042222c440889f0a1201440278025003e001c02988011006379403883a1093217741c0844b0fea159c2dd48819f22227c4408007000a000c44b888511ba3f2c43084c7114a17147bf8893114a20c4457881d1172014c68888b3093212da459c8931b5e22cc452881d117220c4457888b00a21a64011873710061dc41d38278910b225c0038005000622147bc48a7905e2352442cdfd114e0f6c3d5888b000e00140018021117a3c4c4428e15114a3ea463f4f13800a000c0038021117a37f445383db113e12fc3d588811e253e46003800500063e4269ac0a3055d227e00380050006229444f8f93116d227e0018007000a23844528893103a3fc445c489b90622352440c007000a000c7bc8881110a14cc60f888a910322047e9889a910314cc0038005000634d46db889f116614cc44588a50a82221419588809fdb1d044014fe982c203a2157c685055d3f961b5819d05493f6e21085309f8b031417b4fbb96d214c27dbc7ad1ad53eae07282f69f4b07841348fec9f47131c7d142af83360abc3c78b0e80e301c44454fa38ba214427c2c16f01e931fe63f88ae9f07169c5ff4f818b4e3f743c88bf89eeb0e844014c75898e31d27b6c5a718953a5e3dd8e968047222c00f80231e671a847994f698b26129c36d4ec78e8e17744044e019c0222da6fec007000a000c6fe8f7880e30e9c1d480709bfb001c00280031bfa3eac00a4dfd804a001c002800300462fb444987031fb5366e13381e0978b154478f48a984d20782010c88b0562008401183250591223e2c6846e911b17fc763488b800e00140018f791126001c00280031116005441888a491173e141588893111a014400380050006222c1c5838d10c6200c693880509ca1cc411a816506c1222e0038003000a224c4458dfd11c1222e0038003000a2f1443e888d0f82223c44582b10042008c164832f10ea071445483311142033416c4bc5911a22a45e2853305620084011888f11160b243e487371ed2227c0038003000a0cc445080cd1eda1f0c6cd4f6d87162d327b4c007000600144498dfd89563f6a5e2c88f1116224c4468007000a000c5e2828910c63f6c1588021004637561bb82ca978b223c4458893111a0ac40108007000a000c0118bc5071a218c45282cb06ee3e8a5e2c88f1116224c44682b10042001c002800300460b247b688b3065e21d46ea88b7104e22bc5b58bc49bab001c001800505620084011888f11160b247b688b306622284449888d114a207441888b9115e12ac7b8889e978b3eec43e48a9911e222c15882f91ba9223e4528f830006001c0028f6910c63e945e2888f113e3dd4442888d0502224c17d82b10042007c7c0810d021614cc2b5856d0f920ccc44d889710ea3f1445488b706de37f4401880506b60d6425381651fd137f63e18281004a008c6fe48a98f86013c0298fb70fea0e2c1d183a50b760b4c03885dd038a20043a588a89f8b0a8c0018007000a3da44318fa5178a00847ba8885003e3e04085810d0ada0ccc43a88970ad6226c3e48533111a224c447889f0f860a0417d8051009e0094011836307123edc6fec38b1bfa0b4a7dbc89b097e001c0028003100620142e18fc51f6e3dfa7e2c2b100a2013c002805300d6177c0b285bb06c21fc436582349f03000c4478f80978b013c5e2419786d6065c1534fa5914a001c00280031fbd3da64528f75110a224c003800500063da446e8fa50ad61b327d2c88f1eea22140278021003e000c5e2810d1f0303bc6e6816710093da644988a5000e00140018fa3000e00140018f75110a223c7b48fe50f5e3db4459833310ea0a8c028804f067e0e044498365111a0a0417d87f30f961b947d28015161630b47e24f699eea2214447889f1126229441788b306ca22341c6833f0f860a0417d804f004a001c002800300462d747b487c9066621d46fec1c511522f0c64088a6911f22947ba88851126001c00280031bfa3dd4442888f01b6013c010801f021a3dac0ae8f81100a22e2761c55f1d853fce34e865c911f224c4478fef917220744524fa3905222da447cf75110a000c0038005114a224c4478dfd8aca1b32447c2b11eea221402781731fde3fcc3cd85e100e2000c0038005111a224c0128021003e3e8c0868503018a226c3d78dfd0f6e) (ReplayFast.packedGroup 6 0x340c62f893e996324ac82e891d095a06f40cc8d6b0cc6100432e8557086220ac01c8cb1127535ae43f89410c222e04025804d0e6e1d0449b871518df24ac4128c4c984f24ac43f89411232309c39b8c6e984f417448e8c271276314c48680390d0a24ac2ab81bd0332198c32e84010d32388a48ac06100be018c14782971d8a35ac48a505d837a416e0cc887f12822ecc6525059880210542898924a0af0c1448c4c1592420664645869f124a197c25f8c14a0ab1f0c3db8925191624ea5d9c7371765414e06280cd16562492828c5070a02133c1fc4e239c4624da827c0110175413622883bf07f9412e2f98640a09306ec0c64f81861e3e0279cc28f1e71340e37689370d32340a74bc5351d2d411e0bd81b4a08b1ef42f9866d15fd34163d587ad1a0a2482821c3c70841410626b879aa07f1bcc3f8503d8d420794108503b86de0a041544dab87da36aa81cc403193940de3ab86dca06b1e9c625503386c61fb2818c6930f9940be0c18360a05b13643cd4ae9860a0a04574502b81460a922e9c0cb0ba6144255ec4db157940a63458b7780720c645bb4ae9872a2ba2813c46d0b252a2634b8a88a04b0b240428ac887970f2c21050238796109a104c2f704120bc2783cf07084d4086097835ea03f0f6c48e45438a8631e280ec6e511e9406e2b6856701854066376861297cb1e945f25017878a0ff25f5c7ab0cfa2faa809c12f0b31330e040807f0dca1bac6614c1d878a0fe20cccc1d033224fc613893b013a1fc43798ca4983b32940cc893f184e24ec04e87f10f2a33cc43f8941183a1d843e58ddd165224842b390150a092ca660d893109562494679892d0f562ca260ec199127e309c49d887f1282306c4988cf30956249460e809d0fe21e54040807f10021dc42e186b1123a100c809892b0a7a405427f8e3b124140561e28c90a027309c49d8199127e21fc4a084ab124a306c498807f01021dc4358891d0806199440085c319e630744968533188a1dec2865011905224aa55fc091157d403e04880eea01b0454089808501dd402e05b8500a0131acc803c3290f9940161bb829106b13c365498f0c9b370bcc6cd82f0a007004405e500184621b827fcc2c9058a05347fc4fff85220b147fec37306ea016a7fdc2930c060b2416286350c6e05342448ff984a2016a7f8c29d053e23327f7c6a116693f96197833100813f7e2fa87ab0f253f4e2a28c7897d71b9c5f54fb989963ee27e5c6030c713ee62ae84fe9f53136c26c88cc9f27122c0a8805a9f230a447b04f7f86f21fca7bec7f50fe20dec5534f7991020dfc3fa4f6383a619727aec8bb13653d66489800b001200344664f518c02180c4664f4f9016208c4f74f2d899a3df45f14db5812236d2789c9090016003400488a09ddf0a043e187ad18d13a9e14082fb05a53a563cc82ef05e6059c0744e7788a63d7422740bf811602fa723c14d0175380e4c58c79131d2fa638f89989623223c3e182d305aa07140668958958325944cb898513122c2c4c3488f944233ec4e244dd88822f4a264c201037a1ab449686a112621adc48e86b30f92199404e804b009a1c6c38a87f509920274359804b009a1ab438a871b0fea080449686a1126217cc35b891d0f92199403080631002200c26e86c703ca004c0c2860d03061b8c447879a8d8f012c02483a107011376372806100be012c1bb8be9039a0a3c11982c909ba182c42d80b115811376371879b079a022c277858d0a321372264c5f30e3a1b1c264890f0c821f043df8913124a3a64147855d0f36190e164808b159113262f9804b00920a8c1c086430c82100c3e0892512260e8414b88050a321e6a1ddc3bb0991000e0018b109bfb000c7a74df580063d426f5c0031eb137a60018f2c84af000c12b4dd180063d8a562c00315892e9e0018ba696ab000c5aa4cc9800633226d7c0031d4d36b60018e949aef000c73b4c7f8006391a389c0030e25019e001806698bb000c6f54be1800637425e5c0031be914e6001853880cb000c0324031800600c2034c00300d100ce001803296f7000c6f44035800600d25b1c0031b592d160018e02960f000c5b14ad180063172383c0030e0d2b3e0018d769593000c5e54ac380062f82553c00316f522e60018ac8914b000c583489f80062b4202dc00300b5226e0018ac29103000c55344c380062b3a003c0a302de001c7f280fb0986210401e466f86c60ab2272c151028a0d72010c8b909ca159c01088d889cb226c3fa80030f32226c2728881192214144608033006a1e5c44f865f10fa22e4018885b18fe053415c8015154e02ec4628b450ad6238433788d0913f22e4440889b09ca1e6445285670ad6324444f87f4914b000c45c8881113613943cc885b0fea36bc220850517e6053455388a49b5f226c3fa888109ca216c63f8aaf955e236244fc505029a227a648c48907f131fe3cc870917e60fe42824aaf91a220ac00a48b98006220444d84e50f32216c27f848907f222e45bd8aa7114a1fd245cc799113622bc28048a7898e3242440c00311361e6445388d11dde230444088e109ca1be44628703002a216c12b8797006600d445785050c56197c43e88b38ce23e3a457c14d0fe9229e27287030047008c00a48a584a21e6438a8d3d07de13fc2828569113f0ae405d489b8006139442d87ef17c2)) (q (ReplayFast.packedGroup 6 0xbac486866d188a307c807810c83d72fdc43f8941076e12ac62d809d0fe201240cc879b00be018c0f58c630f9613343b08780876f2fdc04e87f506c601240cc879b00fe07bc039890900c2017c031893701023b141db893f0f9e0be41998c2d12190ede031806100be24dc0408ec517ee02743fa836300fe07bc175890d033619fc1db82f91e810ede04082eb009621fc4a08bf7013a1fc402686110e2a01240cc879b0fea01cc484807d00f6017c3e787cd021615942b680910d7a03bc3638fec85d721fc4a08bf7013a1fc402481990f361fd4039890900fa01ec02f83330f9e1f3408585650992024407786c705dd02060248bf700fe01cc484833119962e945cd89210cca15b448e80810592063c63b408197ee01cc4848b9b0ada2474665892107b614cc02481990f3612f40f78f1680ff2fdc04e86e501023132024c04917ee01cc4848b9b009201fc04c807312122fdc665892103de14cc1db407f80e624245fb804906620a54175807d00f6017c08581150aca03ba024c1e917ee027443f89410fea1fc4372806300c2017c76282eb0c22012c024804d07020a741a281b900fe2434204893118363fb438a407f97ee01cc484807f00f60184199903d04350bae5fb81ef00e62424308807f00f6012c195828f05320a6c48c81b9165a0bac108891512192cb65fb8073121201f403d80490226042c2b580c0963714fc66c493f89de318a49dc17d036924ce2b48500921f08c436e48e589a62cba15fc38d185107be03989090f3e341449d408190fe25043768cc3126d01ce48c8073202224fa039c8e5194624dc0f789310be621fc4a086111256018402f80631702316c3f887f50dca020448e866b163601cc15f861307a6309c25e84cb12650afe308804d0f3e1eb449d890f20a20afc3e74b1b83de24c4651893711ca020448e866b10fe25043088b810fe21b9462d85f31256018402f80630c2a185c3bd879f07a624ec61384ab126713344928927122717147e9408190fe25045c087f10dca316c498808100e6159c49d879f0cd22c32040c91317021fc437289310be6020403d87cb08a6343c49d83d319c61e7c30949138c222e0443f894118b632c43f886e5126217cc040807b00c61994358893b0f3e2c34309807307a63c1c22548e5925624842a68ca3126e24cc0f789310be6239449d8bf50cd21eac60648e590fe250462d87ab11ca2ca437289130f9524ce49087ab194624dc0f789310be621fc4a0893f1982330c42d89138cca1ac480f861290b721fc4a08611010201fc3b88731179110ae007891283df24ac0f7891d085624ec596885a922705ec564485b885624ec42d81ef123a21fc4a080f10c2224ac58d873719b910ae2158c15178e314c82b8912885707bc48e885b10fe2504600874108560264499890f0c2209fc62f8c5d0cb2416a62ec69f0332020403d8061009a197c22683fd002631740ef4c5f9266243c0f7891d0d3e30ea5e3c1ef123a322c4928bc7182a314c4899055182530560f7891d10b621fc4a08c010e8210ac04c8933121e184460a905b03b60a3c62ec3251b39305660081ef123a322c492869f1256216c490854d0c22020403d8061009a244c82a80cd182a19640ef844d00260ff2600c85b124207bc48e8c8b124a12fc34f8933121e24ac2a681990cb6300434f8c07864a1f32600c91320aa033482c493383de24745e38c011276322c4928933121a314c489905520ae033464f493390fe25044998741180224ec60d893718be216c49087ab0626066c33f8c870f1e1852600c87f128224cc3a0885b125607bc48e80f10c221f1458d8b2d8d36337258dc199010201ec026865b16de103c2b983fd08a524ce42d8921014607bc48e887f128224ac499842b12762c6c48686a3180e3372215c9210f561844040807b009a322c34f8925085641342294b1b90b624843d581ef123a1a0c600485b83de24745c0806100be018c62e893b0f3e2cb44998b1b20b6076c0ea890d0d06216c7628c01833617d443f8941010201fc6008615126e1b9439b869b0ed9216e30881991962214442d4cb1899e0f946134b1b98ba24ec489887f1282415c0f7891d20aa24ac2ac879f010201fc41587c7126e199458d4c9f85020b5a596c87f12821d040f7891d170203c40cc806100922cb40088013099e0f942078dcf0a0a196c75680bb0d460a3c0ef4b2d90fe25043a081ef123a2f1c02f8063165a2b5c26584cd0f012cb613f8b2d1226415482b905305ad31760f78e21123907be49581ef193d309e27f8ddd0a0907be43f8941183624ec3cf8737184e24ac2ab8199010201fc3b8876f0d3a243418f8d030cc607bc7e089128f03179c40041ef80fe020443f89410e6e1dc434e890d0ede1b9460d893b0f3e309c0ed87810c2a184c0f7819b07a62484487828f1962132c26684d1099e3174400478190fe250460d893b0f3e1e043e34d0380720c7c613892b0aae10046818913085e1b943cf8c2707a60f6c4908b310f021ed449284cb08362cb430a8cb1970232c427f4d03863e1e7c613892b0aae3f02658cad700e5309e43f89410d0219f449d8c1b126d2f1e43f8941033206f482e891d184e199433e8bc70cb9309e613891320ae24ac82e891d0aae06f40cc8d6b0cba32c434c893b0f3e3f02658ccb1126d317e43f89410dca) (ReplayFast.packedGroup 6 0x95c6fd50b99efa2b0c85bc37915a142d61628c41059542ce099805b02c60de41128358a1631e943d48994926702ac4994f93948a167c51b404980923e4a7f2c0491fc93fe60248ff89fff01247ff4f7d80923df27fdc0491ff5000e02480029bfb01246fe4df5809237d26f5c0491bd537a60248de884af012412b4dd180923742562c04915892e9e0248ba696ab01245aa4cc9809233226d7c0491b5d319e0248c669b5b01246d64c7f809231fa389c0490e252f2e0248bca80170124005400980920022006c0490019381e0248e0695a30124568470780921c1a567c049159d2fce0248bf2958701245614aa780922a9a45cc0491171029e02480a6914b0124452404180920102021c04900852a660248a9880b7012402d489b8092226a440c0491101130e02484c281eb0d7c1ac816301e9104e2098660a15f012449b8009001a002c01a8660a15b1cdc5d9865b082624fa855c6f30dbd42a602485af0b56016a853c799099e134416481a10061429605b814902963d843cc850098ab17d462a50a3828604ca798c30f1e614286300860311a1427e0248deb0fe6427612782ca9d7301240068eb8a1371ea404d82a89a4b01242ee85df1a49425602490950bc6178400450998b86201284bc6eb11e9425602485e30bc2002c70388d0a127200c66082f6a12301245688716a11f1e54244848b0a09423602481af1e8e18dc2448ff8a11726bc0e28a3ea113135c0734ffd80923ff2843c151070d4216128824f0599420e024869f089a11242b680409d7b0124401880116e605ac1d38ebca103012444086dc9d7701240068eba99970124179865f1996197283fc4a109a6166c47285931e6b051479a507da0f629144128a68a0f7207c41189e8a0f302140734d7982d635e264bc66d0be61eb464b50778f2e197c6e5907584d2077a839c53d18f141c62d58598a0df20c44df506d8dc21b6c1328232a0d701240058009001a218a833c6db20ce1b7a834c0490e622f2c36f880320cf1834832c2630465418e02485b10b6637ac5624f7980923de43f8506180921c0c5c18ba6a0bf01241f98eb30c6618dc6d0848b049e016a82ec80f133d3d560e28f549db71e5c3ca81691db5416e24e83c708dd2c7e3518b1ea0b3038c17b5057834637e282ac01101d1414e3a688089e6b058479a504d8d221972821c6950cb940f6093835ea03f0ea41d38ec4a02b09cc3b750119bb22662807c167012d083e024820f0081400624a84789fd323d44c54fdd88022ada7eac3db0d0a184a7e0c7290c393ef639490448a6f14dc63c4fa388da107a7c2c4030c393e064c3828913093d6e23e84709e9b272c0cd89689e8b0bec18689669e83059c1d54f3f8b36164c0a281309e6f01542e04f35811a04c2792c049100a332c4004f1790522622783c66b0cce27fa77dc049001237a276ac19b03d13ab62f98eac97d3266c5f489969d5b18fc336866712f935be6b78a0b0b4628b2750c8f513fd3a7e6578a649cab199c20183db19310f661ec8ce683a307441774e2b81460c3c7c24e2382e605d40a3803f022137fe0a683889bef0ca41b0818303c137ce57189609bbb1fa47774dc38be630f26dec7e90f2535ae1d38d6a9b5717846bbc747100135ae3a488029a6714d46364d0f84d61d4a682c7e70f252aee17d8aba9a070bfc7b74cf39f6e2602671c0490016003400488b699bb113c228848107f9335e41389da9997059c54c4cc38b3e2fe2660c269126f012449b4cb197ce2572653c6ed081132961898fd499471b9c7a24c5d8f5e3e025f2c69318b91b163628be48ea30bfc55d474f853636f22dec74f00de1d422dcc5b900ae16f2027c7a52031006e00d804e99171efc76a4c87805a3d6a63bc2831e6d31be0158e5498c70a0c7de4c5f8f5e3d3262ececf1d41316e1e28daa8f131f0c3c44c538f2e370a2e9c7bb0ba52e7e3de8b9e95771f0c55d4c4d861e3f720cbc30d032d31163828f2497f31ebc5fc43e18f5e3bea1dec3bd07c130b62538df298531f0c6ff4b458f2a2d125f5c5f517d5309e3dd8fa2898b1ebc2624c1b8c1237da60ac60d2001300614b8f3e97ef18047154bf584c23a7a5e4c49d20852f1e312901491170624445419582fa06525dbc08d1e692e06024800b0012003443e4b6d8092002c004800d11a92cbe5db8b28965b02347f44b2980920024006800b16c52506195832712e21ed44bf493f80922db249bc00b1aed24c650b8a731d2e28a2496c1b30c7124ae1958f00924b0f4c31d492187e6141248ec16f000924660de8b5c922b003c0d48ac8921b1ea41b781e985f6329a024c1e9194a2464024892d125633cc66b4909872a0714753487f8786132c1fb485b853a1e6a3c0c1c50bee3d5a363c4cb0f35132628d87ca876f1f2c175cba50ae107be1e6846e83d70a5c1d082ee8333172c28a409d851e037419182f281031ebc643407f851e2b24812800f1b3501f6675879a80f71ab40304073816e018e19682c880c315ac02fc3330fa101360c281de80971a943e5404980fe2fdc43f894100c2017c031804901023b140258c1b1a66216a025c049126e2fdc04e86110096013438d8c6e809321fc4a08bf700e624241db8c5b0092332c5cd8b29124101265fb887f12820edc2558925183624c462d804903321e6c0f78073121201f403d805f03d6))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc23d84810b2e12a41aa84230caa0632555c4cd155541f683e8a6b14de20ac523518f804626e43e18a26a31b164c26683fd07f6120421b84a8a31710f424083f6a3132b74169518780b611945e5503d85221b7437a8acf1ffa40f28c2c6a716fd409e26c9026a3071e542fe852d0a56128c1e541c383861cb4320514d801645326eac2911ba946063d58612a2ff1e7c606517d899a3cb46278598a2f716b42668daf0fe21be412b8143029a3cb42cc8c4f0a0945e63b7876904b208fc35482789e9f3d3c4f5881114e145de62584e30982286a8bac741101145ce3cd8293052a00d28b8c797059145b62fe865b0cc61a5c0ef516b89ae038429851578bfa455a8b1c1ab0599445e05b8ec28f6f17f434b865c823b046408e4023a22e008c3db89a4a22f1edc01187b4a183178c2f089368f6b20bc4d740238f6a008c8674de98bfa4302010c29b053200826c6c5fd0d2a417a3d8c165052e0d846bc82430469008e88b80230f6237a46c65161900e459417b90cd1b59457e2f185e11d7a07748af87970532459c331515f83ba0bdc8af852718353af614d800903ba41626c6d1610bc2178c6c680e3053600241d390929b1b45842f085e322c6200c75e83a1074e407c88c906b1b1a2ca45b685fd1f6e21da8b1d1610bc2178c3a687371c0e36348b5516196e620144009119074e0ea439b8d8d001245aa889c29900c91ece39f880280471ecc01189e50f66008c8895119874e0ea400642b18a06368405d402385621ec43da8023219d2a86351840f154125063518412804707544a08fab004618246c683a70e9a2d643318527100d008e0ea89411f56457c1d3913b22c6446433186610c0e1a740115119874e44ec8b1874b22ca1ffc0068531099623724a0c1d50f2e0a6c14c91670cc61d3414c829b0f2e0754331874b22ca446446a8065105b20bc79d42b18f6237a43d987b50f8a137c4a0898f132e0ac40ea916d105a18248b0915e905b1ec46f489410f66265c0ea882d131145b66f489410f621ecc4cb898903aa1e5c416cff3105a266a4a0c941222d105e0068417223125063d887b503aa45b435182b1082625043a69139075245c417b8b5905362a8420788e0a2e31ec43da916d05620754351841312821d3489c80c501b225444ee85530f6a38ac50e49418f6207548b686a308261ed415881e70cc2197420787970c1223848b79139074e447417b894113ba03144a88a1d0aa638aa8b7c3a901be0bda209c74b08250ac635181d5082a2c7c6188aa10cc21e548af9165056145b626f87b10f6a1f14867916d100607543a6916505ee2d6417a879905360c9c4028e070aee2dea8b6c1d50f8a0e9c1d48d8d2276458c8b08ff30cc61d2c006916b96da20b400a516187520e9c6c6913b22c61e5c8b051698752036417a4ff38e6e3fca63bc0a3137e31dc4f65167883600d28b2c0e52235458e8a485e100114586303879503aa44a45bd82f3064e15da8afcfab05ee416488d912922b600c27d5c3a91f55453e8a5914ea2bb330432f4a898bfa2a228adc41b0cc545660719128a2af1a5c8aac1a31609454e40f8a6ca2a3050c3fa514f82d6129c135914d80120034464514b894e05ac135800aa293038c26b8530a28f038c8a34de99bd21ec63d89142a28f44a43cd51458e8a1d0c77d514393de20bc52451418ee21da41258278a19b178c07283a900d62d6432c91190a62135c0324de99bd2348c866476d8e0e1db289fc46d20d944f614783211a9544ee20d841d001200d26c6c1db0c12002c3a58d8c9bd31ecc88a87b51bd2433a89cc00d0012002c4705135905228a2886c28f064244026f4cde9221a0e9c89a880115321d2c39b9119226f3cec0048b6d00163dca89ad10d074e17847038f3b226720bc5b6510d9bd20a3c3d982f7221a44526d6c1dd1b5a14c26f4c7b31bd24452898c82f13c944be4148a5ca25b053c05e427b8432085c123827aa2570a3c19081d09bd34334071911b1bd244a4331841d0a4e3bec1d38806a253182430380309bd3446c86680e305da07746f485e1100d449e56480bd224b01540da5123892e107a890c4a31001447e0d482c8a23b07741d382eea2371d2c3a68efaa19b1ed44ee87b52199446670384d50a61445e3d9911593ca444e4178a3ea22301142b78110a21f0d9c1a1510d83ba24dc3a58802a21712fc3dd8792a2131b7c36d818b0465441e69388030e7a3bea881c7ef2205441605982c6a2070b1c0598aa6a203075417950ff90f63ee40a6848900b543ee87d8594a1fb13345f190fb8b26049c232805aa1f3136426d887ca1ef2e945cd856d0d7943d626388fca1e70cac1948040a1e31574678484f86f2213a877c6b70ace0ca43e850ed944e257c51b89b9148a43ae2e288fca1d31f9c3f289c6a1cf3a540e68032a1a72b0c86990e2a1cb159c5af50e38fe61fc4870c5b51bd5437e4ee8829143943761218236a1b70e9c82950d9834618da86bc1a1058943563fa87f121a71c246f54e318cba38c432f422d845a002a868c4cb219f2774866c82f1439432e3cc81a506fa0b2a864c74d1005431e0ed81cd0d8137ee863837d06fe37ea863c7990596430c27982570fed43161af81630265430e3cc80b90595430634a8b2ea17f1fdc85ec37b06f2016a85dc7f50fe20dec12b484988ae21226fdc79500b6) (q (ReplayFast.packedGroup 6 0x18bc1f983f50dba06348fb8c4f05260a648be85930a86050c3fb9203183647fc35286ad0ad615748d98ac1233e29644be89b712ba35a451251ffa402002a8a9c80b22a51e768ff879d0f522672901c51f083d480612e826b096e47ea8ffca6f0f46267a8fec16b02c62f8a171c2e30f9d47ee3b7907ca3ef133400791f6a3f31eb430c51f78a022ab48be51f18dd247c452951f584ba09ac3b751d9a3b247ce30691eea3b301ac35d84cd0026003c8be8131155a015c651d1df07f11aee1da80130d76328c301862f1bbe4124005812d02d6165c627846504620fdc36e86950d4e1d5a824c29d04ce3bc6115818c9bbf0e8c1d2800a99471aec14e83b500260f4c33283fd070a0fec02c8c15086e3bc40b5800b127e08ac1d191d90d6e1ac46518b8723da4122651d19b1bbe46c45298a651302328c53551b1901a46c28f8ca650dce29aa8ecc16b00160e8c7a785ed09a647628f6c79523b31fdc1a48598a32317d430c4ef1982a19948c88597025a002c13583a3183632fc7a786b12379377e6ef8a728d77004c00786bb0f2a18841fe838500ae3bc42c946bb876a47b435d86ab23b147be13582630db91aee1da91ed087e10dc00983d307fa0e148f080570a860164007800b026209ac2cb86db0d76166426985eca32f1ee43de89b28d77003c09885970016097413585d90b321dbc60d84bd0fe21aec0dd8ad38d6e41f235dd19b197e19940d086bb21ee46648cb8ad2a337466c52987ab142d2b4e5298a6b15a629928f6c01307f60fdc301862f00ae11ec2a1c54323c305ac0b185968a87003c005893f0262098c2cc8799031911761d483a700150ed62a1845d076a110403684cd001e3cb42808aad828204c21dac543155a11741da91e0a3d7015411b51e9a3b6266a8f3ca7f1402289c29e8a44876b1334036806f076a478e30191e2a3cb1a947a751e385321e6a8f0c06d0a861174009800f07f2015c0988f2c9f8347148588ddf1f82203c51e4aad88ba133455651df888214028eeca61149e29ac4be86eb18d5476e4cb898f133222cc4c551ab8cc619560c2879a88bb004c32a86030c5e46ac22e8efd07ee476635391a699af284c66b8a16a3af0444089814701812bbe0118aef144d475650984bf1449474e50885f7141d47468458974a39f284c4cd8b5312b947362698528a3971a948dc91b2a357150c036806f23560ec28dbc9c5097e270a8d6c441086e14a28d5c6550c5e180c2a1806d0026003c2de813100ae050c3fb8efd23270fdc5a0c6a720f92bbe01187bf14b519562a1806f00da004c00783fd070a015c09883b10b7b17742cb4543853a150c2668aef0a8616f400986550d620fe402c847b09022d028c6ca6714e61b1452a4b41899a164c25386b316813f0665f90b10c321b144cc819b12f535068588dde98ab46b46a08a2a8cab150c79683490fee16f432a8f4e98831e743cf8a5295571e9462a46559e5a049c266806d002617748c6845d093a0fe422084450d6a14a41d0805b02e61404620900d1da606947ff45438b7a004c2a186b10d4a0fea2a1c5bd2396180c35386910caa464c2e185d70fe20a743cd84bd236e2aac7e08a6f1406150c51451938b7a472c8c986558d4e177439e91ab0ca9472e2de801307fa0fec02c84810d6a472c2538b4180de2d028e5c0130b7a0e148c69193a3263d3a8e3cfc1238d3d3e7a791c994de291c41789eca31b177439e918ca38f29bc40a8a46a36f2924538882114e53f06405880f14892d0613c876e955728fc40a8a5a8b7b0a742de84cd15de0a748d385bd099a2bc479683490fee049c1aa8aab236e175c24f8c151f821adc1f78b4100b53f063328fc12365435e19790d6a367280c8e38a6a9f8346cc5368a5914c2293c51291bf1a823f028dbc29d234e16f42668f2d0692049c1aa80130b2611741fc805b0d6e2d065a091b6a38b294c52e8981192e267a8e0ca731452172c52351bb94da28942e58a42a36f01bc13e82528b7b469c55580132376180c35583f70b7a11ec2eb8c1510b612f43f885c30d561a4c8e091b70a66470c8e28a03238f28a453288b314b9471635586932366470e5128a59237e2ada8e0d1b9140628a452e8fd312c146fe52c840313fd46ee8d38aab00260f4c332838507f6305434f8cbf23721fc48dd4d418f72350265fccbf149a17dc52551bda37246ee5358a6514a6285c3739180a37346c48d9c80d236546de037806d183e0eca8daca7314ca309452e51b3904a29228d8ca6d102227a28d7c9bb1eee25828d6c7bf1a8116f68d5862f0c062aac14e801307ee195423d8c150b2e16f41aa8653031946ae301829d1aa946a651385cb1489469e3f8907ca34b31344ab51a3830e1e6a8d0c60910b52aae14e806f00260e842ee919320fa2aac30186ab0c5e1a4c356879b03c613340c683f706aa11ec2cb4aab8bba2aac00985dd232641f41d0829d00de0f4c33283fd070a0fec02c8c150b26165c34f86b70f2a12f4269835503c606340dd90f7234229ac52e8a6514a6285c37385f7230146868cc9197a32e467e413919d904a27828cdc7a50f4e28328ccd1992336253c2a08a0aa33714d429d8954a3332874503854d12a1465e5278a131486169c6955195a32a1f0c3e08a20a32b26ac3df89b2a327464422e90bea323165c1a487f68cab18bc301829d0026) (ReplayFast.packedGroup 6 0x497e26685930b2a3c3c55691de95a70ed435c8db1099a09ac3748a931e1a11940338441087e2b4c28052538f461e7c4ca4ad381620974131826b0fe21dbc9298ad3036d36c61c291e10dd236c49078593185a129c80b925180b2419a6d8c3851b6200342cc83fd0f2a490602c906c8dd309ac70490668d731fc435c86e90c424904266921d22f949061da86b90c5e1ba492892410cca497c35286930d5a1aac92b9267236148168cb88cd118a005443a920510f9499e80983a124223d640068b811d76231400a92658f82481292fc3b50dd2497c7a75263957a48ec2c9525180de098c12e91f3189e404c2cc80670692049c1f59250a4c3002424f901389b6404a92fd2410746497c2ee8d2516da208c671525f8746490455e923b24222db467188231d71470e8ea91c2a4bb497450b87af133d49763d487a71319496e29885290aca2eda25dc4bb0951454e8a98a7314de204c5355259886e473292bc47b07820fda447c9ab111e25c292aca43147e29044d7920512e9493675c910f90423cea81ac5350b4e40d2374d2410d7218841da86e9075a0ec403791f3189e443c92687f70b32050c098829b1aaa17b2929c0b1015e0e0c928c25300b5493637486b9247e1ba47a7524b815a025a923c28f204a0bca887d2410dd20ec40378c4f076a47cc2c946e98d7218841da838b0dd20fb4266917d022e45ec3cd8ded04fe024c46a88b7221e218a374d2410d7218bc31083b507161ba42ee87ff0bb21fc4627893f245637b433192470d4a1aac925879b0b3209fc0498117155a378402b81431dfa446415082cd066246cc92691b7138a268c4e089cd1ebe2522927ca11140e27c450788b314254936887919da33a27a2925c4d909b648a445b52478dd21ae431087ff2482177490b8c4f0fe20ed4923879b0b32024c92582a1074e44646718f3b10423492925c6211a2a0eac8fdc25d23f549264ee89d913ca22cc4f4524789b2136c922c8d5116e490e41488d8a48301b462791e09d930a0c764523f8d4a46c2374c3b50dd248fc26c84db23e601941d5523f8b2a164c0b18c4f247b01bc1d546e98d7218bc31083b507521ba43cc84d909b600cc017803124760bcc2cb8aad0262015c0a1813f07ee3bf416584410d5e043419e46e98f3616542c9809324751b1640788d88d731b1426686b9076a45f4097923b0b260d243fb835323fa0f4c91e86e90766019c1e28cc49eaf07147ab46e98cca0e8c908800d0dd148f61d084cd1e9e1e6c1e28be10aba2dea91dcc4f078201a235cc7f10d7148e614782c8a46742c491952378ea2258291ac7290ff948ce52987ad133d48c62eb800d00122dea917c5011632402c05880e8a45710dc91646b98d8a47f435c83b10d7248ac8d8522d877e107a915c25d04d601bc6514cf394ca1ca452e4ca3a42e1dba35cc6c5099a0ed41e9866522fa058c65185dd0ffe176449f92170d72003400486e999c6231443b86eb0f4a376235cc163155a0f4c332825d074e1dbc6798011077e0f941f483c50262198c0a186b920a21e6c3e482a123660b340c786e8a453467c8eec9e91052290a374c6e9197e477491387a50c25489e4fc8a4d149622cc50f51dd94c22aac5274cf387a61994033809320fa140404a87c90d4236748ee89d514a627b4679899ea3bb489c8cf91dca44f266c4138988a44b0cb41635217887e120425b4ca38d8a45f40b18aad099a164c23d83c119451b163f886c4a1af2dec5f046c5a1ae0ed490b86c523613f363508fcca447002400a52218a92287290fc0311b35486e45b8b6111911b161da86c521ae486c1c286b107f613641e28599243b0d4c3cd521ba42e3d3a90cc80b1d71485e8cd838523c20f4c3329211001a00246719213918a21dc3758ddaa40b071455c50d78d8a0e141da91f30b3204bc1a9920500cd2a1654289b905f627aa542c30115091b161da90d70fe21b12824ca6d149220ac53846c5870a47842a186650d8a484c8248f4f242b1ac48d85213870a16642cb84d909a6136c5f046c5870a48441e98db10d8948462ee8593241f136426d80688d8b16f42cc8597001a002449f8ce30f2a1ffc46288770cc61b126d8c00d001236c41fe520d93ee482e51f920991d2287286bc7f121ad481e3d587a114a147de8fb87e30fbe273a8fbc9d70fce299a86bc385076a47cc2cc859321ae47dc8d84aad810e2ab2902c3c50f3547de6f6806b209247cc33283a70bb241f434f91f6a40329ac4f68831148d37b66f689d50fce29928fbd19b23ee27545328a1714ba26ec514828923ff12fc5a351f7997e0f4c374809523ee0f1403351f7a32a1e6c13f8613143e30f450651f389b2136c03351b1a37246c28ecc7850f72283c4bc8a4b132e32944ac5153a2a629c44068a68a1af09ac12e8d410edd41261fd83ff002236c26a0c43f09020ffa35dc05700b20e1a2a1c437077e0fea1dac3b50d7647f40058543209247cc6a050498c0618bc8244d418a860ed435d91fd00160e8c8be83490fee1334093829d04ba098c135801307a619948ec90d723ee35048d8ca7314d6206c4f64d41a36235028cbd197137a1f0452f50d795e2004c8fb90d70d7a0fbc02d81a504a547de358876f09020fe28ecc5430d7645f41a487f7076a47f400583a31e9d150e1da86bb23fa002c131826b127e133400991d90c06))) (q (q (ReplayFast.packedGroup 6 0x2632918ca7707a6486690a9219245f2914534883113d548668f690cea42b284c8fdcd91141547b63d08c4a9b2320c44ed46cd904e27aa2a1c289168d11161da8543088a05ac2c286e90d9a2a4c662c4a700191b362a183b5088a1614374816b0d9a42a46c785ad090e0f4c33283f9198a46c42d6816b0ffe177429c800919c617c48fd8876998b1ac47a7816b0bba36441d546cd890e2f4480b8013185a0032222c3b5198a48542d684450d9a46c26c7c227001618346c746cd8b5a1ac47a74445876a150c662921507ca13f421f84450882121c78c83d323da42a42d684cd0d9a39fc35b880104d60eac7a087cf02ba058c08683350b36374c369885100c939fe2d6907c86d30da41b389889933025c03246cd8cca0ea41d386cd0d3e32643a3845d009d32666c08e7f009f338c0048b81002a21dc2f9804e8d9b0e9c1d488010d9a1d1c3698c98a42b0e145e8801109b232328f6cb9d0a8536461d483a719c600249264cc5890e48641ff45439b2248540b58b61076a36442a185ad23620ed42438f190a86133427b91ed0a5a36443588c1d05d2331290acd91076a150c2d691ed242a0ed424385432433133478783f900223232909d1fd148e20744f651fd9022203c4f051ed876a150c6c8914f8b5a3d3a6c8c3b50a8616b427b84cd090e0f4c3328d9102d61ffc2ec85dd245624fc90b907b229e47b4006800919c6002c1fc88770d6247ee0278014a3db1f3c12e83a70ede47b4008801307ca0f143cd866305420cbc35e51ed87f21adc34f922923bf27548dec9bb13da29745858980a3731e6c8dc8851011e454a8dcc06701de0a4c8a9c10d0669453e2ee87ff02d631048fd910f99c600340058009242541ee2f88663197d36462a184cd076a36440088eff878232326c8c543099a2a941da85af090e0fe435c8d911dfe1a7c40084a10b3602540984f2d85320a6c0344f0d948e14fc5144eff87561b34400874b094231cc6464c41988229443d28a6e9b232a946278c99801232362c6859a954b01b40b18c4f0b351b363cd829905363bdc36688d88d7309ac4004543876a121c1c2854317a2405c1ff801109b211042c686b9154a166a5b0c5ed00de0ec2174c2e907592a96552816b09b20ec40b5806f0bda0eb4566cd5505d214b2552c4d9002600442ee911912671f5c3f9481f897e34aa3ebcdeb1a0d1ae61e983b5090e0e142a18d4117a2405c1ff86b90cca1f5c358869f197e46f23ebcf4f0d73466c008858d09b219942cd816b0ffe177449f800d0cc6097465f876f23e248a43098a528b1b05140b18130876b0ed435c881f0fae18848f789330b1a0fb426691fd159a2a9493080691e9e1a94349875716c21b72566c4cd154a1ffc56686dc954b13345f18353172524ce766837906f60d1c02d847b0dc116363eb858d12661aac7a749339266207c35c87d70c4247bc2c692571b22129c6468f4e9267163435c87d70c4218bc40f9027154a119492b8efd0d4e454a2c6c7d70c42207c35c89330ffe364436e858d16c30d445c94933903e0e9435c87d70c4247bc31783b5204e2af45528069116e119492b8efd0d4e41ec75c480d9ffa0b2a3ebc81f1e1a13343eb87f706f20dec1a48eff00b51f5e64c8f0d23fa207c406893324c21ae41da87d707ca232445b8f4f0d622d823ebd1fd0b8613341c58f0f1b22166438e84a7229e0d5467187d70dc218145c087b90ff9326678691fd101a24cc35c87ff0bba2db454987f11e7620a46714933901a3c348fe84cd103e1ae41da806f04d60e8c1ce8c991b223c3c22084371266140483c8b1d0bd9203678691fd099a207c35c83b5204e2af45f1859300ce21dc03483491e1e1fdc6718f2d1192203400a86b1221e3ae2796c3b50d72207c55e902700ce01a48fe8be306921fdc67190fd045213342c986651e5a1b4c4004f2da04e019c8fe8069006600d40298b810be61e941e986dd0e62406400a4f0d903e1ae41da838523c2404c5528c991b221ffc8a784a7001a3c348f686e1068e1fda786c3fb00d222dc90c8db18d621a7c3ab4d918db61b7c3ca83550b3132661358a9300cd2a962c985970f2a0d54370481f8fe22a9440f83ed076a0fcc8fe86b90c4247bc1e98d91185a002445b8c991e9e1a948dc4c99903e47f435c8aa50c4247bc1da83d307da0fcc6c88c2d0012230401a893f0cca1ffc2ec80530dba238490b8f3b170208cc201853d047e1dbc64c80149b2313348f7866517c6364455681310a02015429990650dba36c41d84c8d8d4a32326d8cd91118200c401980350b2611ac47280530e6223845c080150806326479d481f8d722a9431091ef076a36c40b58c2d001a002456986ab0d4e005440f87f119c5207e0b58009103e3ae26d8c6b9154a18848f783b5204e2b4c35586a71e1a36443f88db09b23136c6c880089e1b058c03284db0b2936c645b88d1103e0052569d25724820fda552c7f115a60ed435c8db123fa133492f8aa50022002479684a7155a477c7864aa595a60ed435c8db123fa2a94266922f08820f949188be0a45f3c3c2cc813100ae015460e906c954b2b4c1da86b91b6247f42668aa519c60ed435c8db123fa2b4c2668aa5001a002443b893f006a3bec472906b24be1ffc7868441221e234435b87cf10ea0be46d38ec5245e0eaa887c00d221d3c36786925107f1) (ReplayFast.packedGroup 6 0x27847b689dc989f16542cc85dd189d4a5651f8b9513ed4a4e021833904214a463f891c8a51f2b8c4ad528d8f320bdc49b928500654a2e5058a1d13262d4c4aa52898bbe013c402528786de26fa447c9c5135627741c6888ea50b1e640eb82f6a507283c5038a0b20e627c28f9c7991bf247ca569d25715a649cc0055277a4ee26a2940c289137149fe5948c1b16c549f63d682a8a4f7021401852798f3e283293bc38d13b549d619d8d9ca4e71b6c13286e0a03317cc80c52719452285c4cf8b5312c1067e0cf818ca4df01ac3ab42238e92088c36e526782560192889c29b2225497e404925f0b253f8e1498af084fb09f48be8fe30a01497e2508c4ea4b329443d6899ca49f26fc1ca89a2a4571cc47a7422d8c1a08b436e521d8c1a089c3705045a08a3d6290cc52d0f36038c3068030a40b164c7f18598a39f28a452e8c7914053e0669c8f80a38b0bc4177803103ae3bea887c39913513f8e0b28aac9e2f10142864ef7948a257c2a68a1486030c0454289849b0304546cf8fe30221331678783f9090e164a222d1c9087f1fc41dac5ad17a10d162ee85df1882443a16dc009026109f62c9925f00da313a129c60f0f66002a0f6c38d13c506de78b8992809f0ed416d8445009e13641e083c5198a2a940db862f0d4a2a440f6827d24b20eca0dbc2db009e331426c8aa5078a0f041da82530b5a06dc0f691b0836f0b6c222804f09b20f141da8253152242a46628aa5077e0f0421f83b30d6609743cd81b7068910fe1d192672456200424d800c84a70b6c0278cc509b22a941e283c1088a0ed424383ff0d621adc26c81ed04fa01542e08a9106f20ecc12981b70f3509f645c91b083db1364915921c809f111416d83b5090e39fc0f6804f0c4218bc34986ad1dfa1334854827d1ded013e0f683b5090e111473f82db07a6199478c83fd07f216b4854843f0d3e46c41d183a51b02363c02741ed876a121c2228e7f05b619940f686210c5e1a4c3568efd099a42a413e8a910f360a7c14e920484fb0e8c13e924e83db0ed424384451cfe0b6c1e983fd07f2133427e85ad21521adc34f81ed245247120f6c291101a06940f641b7852206da73fc6a50d620fe2222c2db076a111436091c884a7098c12e82529cf3473c5124d41873a0a5c73c4445876a350473f8444998b0f141e084d90dc247bc54983550b3605ac6624445876a121c1ff84411a8211141df859d07a64864824526b9efe22e290ccf2d14ee4862915c3a30bba003290ed21d0b3535061da922b088a0f141e082db076a49ac45c8d4124db08a43704d4185b6350422283c5077e0f0426c8aa524ce13648fa8a91076549ae16d844507820efc6a08f4f24cf0e8c1d2800d0bba1cf4254525984ba493e1a2879a954b05ac5524e899d12287a91bc6210f3506de14e81b699331e5c3068c98888b0ed4222922b8b5a47268e591c8a39b48dc4dd4d818bba1d1c6c051cb904227ac4148a44904320848a7c82313c13cb62ec91cc901b0a444064445876a2f445e986a7088a412277bd1ef04521b74370846b0ead328e0b38efa8d8322e41bc8dae888b0ed45e882e997a61a9c1749258868b0d441a2825285d3176417442db876a121c22286210c5e0b6c8f786c11dee328c35292671df935a64d18969130e27344e28d6912913bde0098c8d185a05ac00644dd89ee1372651c6c1088a0ed48a78ca29b0b00bc1084ca397a61a9c82446c185b6111431091ef0c5e0ed4243882d191a1b0435286ad0d563bf402284cd09fa13dc2d6879b194636141d58f4102ba04347eb4d85a49e0eaa651c3a91e5a48a4671482d8b0a1ffc36d46c1876a0b6c64691cb088a18848f7926b099a0fcc2d690a9105a361436086a920f91b0616d84450c421b0439886db0dba11ac11f8ca29b0b18846c2869715ae1d04915804d0cc520b68f783a90f363cb414d8ef7105a3ae2646c4d9191949ae8e58445076a2f4c35392598b3a48c2927c79b1ba60a5403251cb85b6111431091ef076a134c3cd8c8d05d213dc854852b02ce023c6c78030991b00442368c8c85d32f4c26e925885b7111417482db23731a94824cb611dfe290c40d89e09dff206440e89e896c32924566ca6d106227ba554c9a117f2258a16dc2e9155205ac5b082e905b62aa40b585d7001a485c8fa8813a092204c53488191489204e40b881313d10ba622282db07da0f9c1df801300222aa40b583b50b0618bc31084870b3a0f4c2ec87ff0bba1e6c88c893f001a485c150866323ea000c2e0814f02a20b3483e8331249e46648d987a7189628744128a2485b72aa41da8583088a188456683f309ee16b416d8eff0d26472c2eb879b08420ba42964eff85b60ed48a78acc85b70ed456685ad09ee13f42d7844507e62aa42c186210bb2177490b8eff0d5a1f3c022879b05b605ac7b591b907553bfe83e816b23ea002479d91331d712b3655483b50b0611143178621090e16745e984dd1dfa10dc3538eff075a2b34918526985260a545bd4eff8b3a17649184aa9876a2aa400884d91dfd493650a8c4b144d47960a7815105952aa61da924d15524794933c5ad236149461909238a3cb2aa41da924d0b5a47942224aa9876a49342d78445099a1884552879b1a42166c5548c4ea49b11143178621076a121c2ce8bd309ba3bf421b86a7239a48c2920c7a30f42)) (q (ReplayFast.packedGroup 6 0x5445e88b710162ef42cc85910f2e2b641ac4bbd90ee3c3c35b8ca710e9202e1e986650d5633e4460458f870a013c119888b0b1e1b5e809921a8b232ef4370458f8b220d6c14f921a870b013c119888b0fee08b603886a504661ac4787901310ee1acc43a869910fa0f4c12992331a6222f2038d1a700e2013c116858f199e3d3a116c04f046610fc03886d7045a0e142cc834f0dbe1fc49154385870a37d48e4422d809e08cc03886d70fe208b47a746d791161fe436b8abd11a222dc4058ccf11911b5e44586d720264afa36bc59106ba1b5c4018f4e985330542c8826c955f1e5c2c88d2891170a746af4437853e0d2c033903684e7053404b422d887e18847b482330e62177c11586dd045a019c4458b9284db0a7421b422b8bbe0a7c0978fe724c101c63f88f4f234e08cc21f8071155e094c027866518521fc46278127053a0f4c1a2873f04560d641c48273234609b2614c43f009e497a557c43f0466188442d8071887e08cc9318e71202601c44688f7d1c0101c6119843f24c639c480988d100e210fc1198c4f025e2aba5f0c12d06c101c603880148b1f10fc119858f21f52d0614f879a8c97013c7f6461d85fa304a2f7c4a3094e198a2c7c3790fed10fe119825307a6133426d843f0b1e17bc1fd83850d6e187460a864a8c3b1fc430e4afb850226dc7df89668ddb29544c18c971341192e45e887721f2325c43a461d899a10fc2f783fb0d6246c421f84cd0bde0fec35b86b107fa01642c78253009e0f4c3f881bb099a136c26987990f2a192c7c145ef899a10fc2c784db09a61e643ca8233009e199435686ab24ae187460a86db0066230401890f911c221d438e82f708061efc2f78fa88c3b1fc421f84cd0b1e1aac352804f0cca187437691b0919b0a045a346ed8d4a18bc3cc87950c97201440185dd1bf21d4a30ec4db09a6230487c88e1002a3e3c462458f8d261a7c1fd443f8fe2013c119861d20fa3d3c26683fd00b2015c26d87990f2a0f4c3328805087e4afc2c78afb068918763f884db257e1fc483e8f4f099a18741fb84810c5e1e643ca8233009e4a2440285dd1bc1187611983f1217e2d0221bc23106c1094e119804f052210dc129848709fa42a47fe8d611019094e21b84cd04660a4402786650c9648c4129844109f615743e48f0f07f23314164879b20263b6402c8181036a2304033887700d223845f086a11702183e3df880308061c7430e4253846610dc266864b24622e1c14883d30cca140405882530d321e6c57880150c0a21dc45b86ed0f4a376a129c437099a1404058900b0466192c9188291009e183c78783f9198a41c41298c29119a2f82614c5d708423bc45db852c919b192c1e98233086e2e1c2669231009e14043078cc51e1e094c60a866524264632129c5c3099a3b6428080b120160a446ab85dd0f363bc412988c111b221f445088e1119a155c2018c2884a72e1c3328c1504a646cc8f892270f4a3ca2913d227149d183e05c923105220fbc7fe805b06b21e6c11282290c1d48c61489236a38b278c37589e6886f08cc148804f238a167424384dd17a22f4c7fe862f086e1aac3538cb905960b148f2812f0b0e02f407e852f246147161198b87238a0fec958864a9f07466c46e88b711b23e0c4704de1801637846fc825b0edd4afe70088d0a537283c4b78a111f7a26a28e2c233170e4acc3254c6594ba28a46328a029de32d44192929b238939ae4d487a713753786778800a8c9708cc5c391c8887f1cc48c342338c9610fc1194445939625a464b89cc85d339ac4e44233888a0ba46f08232a56b259c4d889851f7e26d26f0c699236108ce17492bf099a192c22292b50d6239fc787805700b2121c964855d0b26166476c8de10bda003c04a806f0e6608ca964c4cd240a1402119c2330dbd07760ee82eea58f49ec6cd52bf85d2192c1fd86b1256b11148d8523f8d760b12325c64b22f648fa610c1c5184225aa91fc64b05d21aac5e987f095ff259457f89849c93279c4da8a57161625ea569c9d714be39244c1464b85d248fc222c2e9009e4ad456986930d3e3c3c1fc83fb00ae121c26684450f36192c40152b585d2319c3f887f3090e2f4445c824d0c423bf2569c2e9009e2b4c95a92bea58b292c4bc89e51f6e265a95fd2bf24414b0e527897d258327a47db899aa57f13343588e7f100a3c3c02b90711006177c2ee873f05b54af648089baa57725f44f48901136d4ae64bb89e3161626c295bc28f064a48e43cd81811b394ad617492b38d4a4882569c2e915a60fec958c6b124414abe25f85351a554ab652391f3904e2782569c2e9009e188431786a50d563bf45e9925700ae11143cd88051006177c2ee91f315a61d4a910d229240138e671c89f32442281a955c96f13b64aa658589a89cd739ac4ba529194d6169c5214d2185960b1419880bc888b1e642cc8ed91a410ba62229291239216b45e986a72092111494891c90b5a0ba2953c69120f94a9648089b8a54727dc50e8a3f195a29026abcf2d1aae12942104cf594ba28a45358a4719ea280a943c369250e261a950c0d91df50086010879a85eb24dc77d82f4a53f128c210529d811a00c274dce9b13ad4a6e0b4929aa35346a4538529b82c2165a74ece9d14314a668bc86dc9ed311ac7b44e8d9d1a27a294bc28f06420b127b6c9db13da) (ReplayFast.packedGroup 6 0x3c9429552899002201439f92798752338a936c5d902ce058c2cd843b1e5149a61d1871300cd497e5ce85dd096d119602b805908c911d602a8474a4931764400446588ca016a918c3a51bbe003400488dca0d3035c018446588ca41a2915c09f0035489e2d684cd0fea1fc41bb8deb091211fc9028fc68ab317cc2ac521b910216cc873c4c30fe91566586801b0c25154e2ac85531415435e0978068a0c716c43f8486f88da019a420c8810fed20e626990e68bab418c7bc41579a26435a01ec847107221bc42085d5007a055a873c4d909b6439a90bc2310319481e0a38149058d35666ac926888f31dbc23c86dea3e315a4805500f8dea403a8f6c29d06bd470e61e8a26a34f098c1ad51a38b3a1fb2608c5931822165a110c22106b1464e2d68ac3207e1fc45538bf3028645f47e3518d8e161fc2704c00d1e752d0656787351c11248e6398b4088630de4114926d0f2e0d7a03cc9c90506264a03ac07900ea248c2018430a287133427f513f8026182c89f50fd87b6276a807c46518293e0e14f8f83201e002287dcdeb0fe91c4e306829d0e2543e614f8f82a1af42a487e4ebb80123aea85fcdeb0fed24ee016802b0c8921a6120893a87bf21a41ef502181c6103401a4ecda04206c445c8ecca06f321c31f5021849a1be42ff81a91bd61194836501992f626d448089e6a02b166c0a28dd081ab03540184f8f851e18e416486010c064b1a785c5f90c7d10ee298843b0a5521b680a90a91e1520fe18482d6895f17fc68a4475899a02e47c7442f907e21b4217415782b2055c07c442f885e10c423a84ae8c5718ac0275015a1522f8a808ce0f0f8d3fc62ee8ade9fb7280c2018a289f830e7c1ce800a9f6b22e43f84fa9853e40827c7d0a90a093e0e0978abd1e920d6c2cd90a902a211f42e04eb980123ae27b4c2971fe13cde39a8fb49e532f242984ef1801a3bec7ed4ed988d61ccc36d4ed7a29237d2405c0591e6d10fe405854b087d37d62c38530997332e41af82630469161e3008603006108ce26c800d025a166a038c2430fe5013e119804f100a01c42c38ed7090e37d276bc233009e20143624e01940e2e544f84de1871e3a6a6edc9711442288c4d581c51679357e033875299f3008c52d87c113712ef65058a4123fe26ba3ebc96f038a26a2317cb3d0c8e100c4fe45878466013c4028dda869b1cc4549423380e2121c1198bbd0b0638042ec834c8b071a4c34f83fe869b01c42438233177a37842c385830b3a013c1e98e010bba177c401862f202e0ffc1fe84410d6e0044009800d24421d2445c80030fe61f3c1a692150fae0cac6af8ed719f220c44a58c5f131118be70085dd0bbe013c038823310061c742438bbd1bc2170c33286210c5e1aac77e8e39001a1d248e18e7f1db220c44ee89d9195a279276cca1d13ee32b451f4ed7943a264c62f89549cff290441889e69c0301c42438233177a37d68248de18d4a1ac41ff4bbd80e216b41198487009e376c9108bbd1cfd376e03885ad155d36c612186e09ac329ac3d28a4e9abf288c5128a1f12e228844c78d578dce1022694c96f142228347df898c99f3284c52792af148532b63df8cac985334dc4c687ab1329304e4e0896d13f6269c48089d895ef09941308662846708cc43048e18bba177c864800c90c348bc360cab3105e20ac4f444dd8e9a3b5a119c2330d890d361bc8af6846701c48e488b9046617742ef9217001a1cfc80a4345a40e49e450a423380e2013c119834d068a1b041da4345890e0d148c983fc868b161c26e8583215223847a4829f07a61994430834491c30a741128360868b019c1a290d690c348dc14e92be869b01c4027823309ba16142c1859d07a630a41a68797053e1b844688b7b0452238485488dd14ee47b21a6c5870b060d8491b822921522f42038c071002213641e083c5069a304c2c9434d8fee166476c879b069a2182667c4a70ea9304e6099220994f49244f34c6b936e3ddc4ae4c4fa0223764635897a98271fc4038804f155e2ef62ee85df10061cfc0064aafa42629cc524882913dd2a0e2ee8d270019232647489d8902f28348858a1e902b1bac204480b93e2155450546d79352304c4a741ed83da272a362c5910c9729c44f5860f903a29122c8d143102e20544f0458f931a066c4b7454f83362aaa21fc54f13ed10de5418253860e0c2c4b5422d83be17ba115c499094e1dba038c04f087e01c43f8822b0b2611ec73f8805236108ae11980710fe210fc027822b1ce2404c76c82530bba1764116800b1a4e48821fdca43144a284c4db8f8912b908b645b88d911c22094116801484a71fc48d88233087e01c41e982530fe208ac738901307f60a7457886650d4a1acc7e043fb916e1b144644385936a288c7bb895a845b199435286b10d3221dc460860f10f908ae0278233185208b41c2807104a60f4c33283fb0c96176411588d910fa238400a88bd116e202c3d4901910ed0fee027823318521b5c1fd804f046630a4038843f093e2abc787869f086e1e6a1fdc04f046630a4038843f0c421a4c7b48437172508b603886a50d620fec6fe822c870b01c421f8233009e222c1c287f70b1e2af42c990fb00ce01a41148b8f100a164256ccc4d11b916463ab8db10d263c3a2c7c385009e08cc4458071087e094c2c7864b0bb208ac46c887d11c2)))) (q (q (ReplayFast.packedGroup 6 0x1fcc1b1935b1f024d349b6936526df26844c18ca512c54db64ba899313c2371c6405365903a25ac4c48ca5129513ae1ec84eb26c71acc82444eb87b23abc9a284eb26314c4e4fb8f9d143932166428ef98eb64122743c56d183d32169a283d91d0e1adc3598a13149e266c52c85f30f56274453687e3050627fc1ec82cf0b5e15e4989850909a63be40518cc90b3a3212989ca6d22162892743d34526320f649b28e871d5f1ac48244e8787b23abc26993450b5e1af466485b3154e1fcc1b1935b269a4d8c74389a11306258c14193129d0f4da47438975132627844aa936b86323202743c81d12d626246528e86a6d301e41419367903a26229b2d34507b213ac35892c313a133a64be8fb713d113ae2d786bd268a19949ad8ce90fe21b94275536393ae4d264e4881d137d13ae9a6934909d64d864b6935f8812262a674d35b0b3a16cc9a78aa719d14d7620185cb156d4d6e52a935993c64d5e40e8a3ca69f38e49a4934d26aa4d3c8db8ced13814d565028e9d19d94d3e9a7935393ee4d4640e89d8a69f0f6c6259314a69b28649a5ca0b103a276a9a4c7ad0f562632608d1e118214d162d79347209142161279085268a0b129a3cb99117243529a2c0890179376e8ca8ddaa687259c3a88942a6831d444aa526d89a649b299fc98f081225c299ec40912dd2f2626985950b262f2492d4ea194263a84527533b84ce0792937c06d24dd4ce6245871aa66f4b7c4b05335943228ac6308962a66728945098c6112b94c369868dda8bd3180c2f45331802a209446c532f900a200491e8d0e9f1f4ae44e5461f8c46187c7c7532d8ace2d92995c71f172948fe192828f1b3606a47e5923f1ff14ca658589baa447002c911521f8352487a993c293122949b64028f35100249b46d5826b1de14c967928528a64749ec6ce532187b6281298fc24704920b2a98ec3a919823bec58c501193ba40444d2531b9416209450952cd80124b322d7c5af24414c6696289cc8b5f16bc5ce8aae9b0302dc198856b1b014c5e7c08792a62b25c44ee898f061a0a0c640531386263202988c17b00652fbe2698bef0a552cce1928dd3051e4adc3cd8d9b0c1649ea2d7c5af155d0e661cc8b32a61f172c474530b901e2862984c9db2612270a944c01101cd443e88789c297df14a45e48af297c727f43948a048b5f0f6435986a50d62199440292bf1fe2200438e873f0ec2013c5f784cd17c616ac2d78c350752465498292891bb54c1651f8a5d257b20a44f25289997e4c32921c9d513024af44f65097905227625f7c3d910021cfc4028ff1257e1acc35286b10cca2fbc94493050752117488c800924852fbe38e930f17de46548cd8cbf1bda4c2c98889cf138627544e0909713954c4614489b11f0a269a5f7d19b197e295c5f78a5ca61f465438e8ddaa61746543c984bf261646da986cb9518254c2e4ed9309935224044b743d98d8a0f6488acb9d245e2e7436050118512370a7cbcb9d0d890f6643091c925ba1b147cb86a7068a0f648e492dd1f2e1a9c1a286c5257e29dc57791150cca4b1c45c8b9920214c1e4e4882f137d3e5e36291c925ba445435f862b1b5e1c0c83187f115be16cc45c84b7049209343b786390e7e1e543008f9710094b7626685ad1991445688a86b510c1445688a88609e6b200479a8804a0c71c348315115a3921b143548345222a0f6652883d91009445636286a9068a10fc96e930722294b7696e930515be201441783a922323cea983c6c52392199496388b917320c046064bef9496283c5f789faa60b4b744028ff126070ea45b64f35a0fe343a579c5931e6a166a41fc95f019a20fa0cfc1cd033e4374579458991721624380921ca4570294915530189c20aa297fcaef23854bf638781a70c714bee4ed89890102252a97cc4a108e14bde95d8a58a033406452b52f594463dbc4ad52f3835e4942978c0130c02341a6afc4db09b2483c6af52ef9486284c4f4899b1c56257291ec06d2479119e036801108ce04c42cd52ed849a050c02d51518fe2220436491510b2d4bae4d789a9130a2fe44a352e9932a17cc4cb52e796da0e347ac49119222006a972c9e906ca266a971c4a509420f44034526780da01ac3a9513f8b364874933507f894a41fa80ac46d204e405489f443b8876201293cc80504d649e221dc26b09a649b421d8a9920fe3bea5b4c66516d1082617a80d9051e0822970c89b04860e1a96fca17145231844cf52d5a5aa200a92fd25f14b54b761d38804a4bf33e495250f9874a019426d90f89db317fc76c44658bfe1cc4378846524be4a627cbcc3508e23e5a96dc47d0b354b664e187d716ba26a27e3ca0f0fae1b5a5f1cbe31f8e058c556524d91721c2c7bf415788d6055a249c2632156161481f43d98d8a4b544dc838b257e464c33292c70b3a22e45cc899d150a29dc52d85f3144e285425f89d3051224e447d88b1249a124c1ec52d7952a26e296ac3a9074e3fc475c52d3852e4b4a03ac92f00ea246a969c3a1220e424a966c00b001a21da95fc5d9259a4afa968d2cb13f14b3e0088470923b27b452389bb145224744b052cd89a6492421d8ff1100a1cfc65152cb949628346368a1e986b0b6c0068c34a58f20043b087f0a57f134c2ec92491fe2201439f926d1de14a267f89288a55f0e9c4014f2d8a6629dc79684d30bb2) (q (ReplayFast.packedGroup 6 0xf561c682fb050614d463685c917fe0f54673491586d22c1242cc9d5133e0d9492e8a29173a20043e5873f0e7a49e440287cd19c626ec1c582f902c62aec5b392f112c2063c3ca84d90ada2c122fcd2bd147d02fe05f8aae834f0a3c68a908d09b6136490f8b04817f00dc48a81a7017d056620184bf0f7e1e4c1568c6d0a2617e42fd809f02b221620d3c7cb1c2a15c205fcc3f034e488401b8ba5017d069e0d38c3f987e27221b4c18f03d1069e9bc87a7122a308c9c3922106d21f7401b8b9d10021cfc39e88050f9a0eac199816325e21e5426d84d91c9e019458281a704f21dcc37287052346324a9c3c915184615c47eb538583522c1280ac1af211a3d1c58287990dfa40529c1d257270349cc0ca86e09f7b0ccc3e64915922a2aba56cc3311e01245656c9220895f0c941478f01122a3ef474a84af24754b1e96388009d4b063c752537fa47a202291dc5950b36202c23e85c1210e1c5c0a782c70f2e0a5491d8632a3d73dc44aa4ded86663c0256ccc23006e20043e5873f0e7a15b4402838b017e27144df906b12920ea455289a31576261a05fc80510021cf439f8037017e301c22e91190752407c5b68f1300120a0c56c40bf900a308c01b87cd10021cf439f8b9d075605740b19379154a1e9c05f4aa5900a00dc3e688010e7a1cfc5ce876703c62a943ca879909b6136403281a9114a47ac0c64aa582c62a942ca859b08fa11c4300879b056618da05fcded07060da419a92f10f2a136c26c80bf00ca068c452863502a61b948d152f18b2a166c23e8471268a4bc29bcd1511415370e3df8dc2a61f0a0c78e5301932e25644fd89791a6b0c4c69a52ed9e3a255a647c403191d3dc61c68f70a5170bec17f894aa4db276c4a792771352281c7b8c2891ee12fc64f689d517e22584199832b23bd2fc61b2828305f22fc28a8c82913b53ca66268948876b0ed44ee4c3f905226fa611d221155e20147f888010e7e00dc3e58ef1173a32fc6f6919b1846275450b92791452465461f89ba98472abc4028ff110021cfc01b87cb1de21f345ce8c23064a0cbc8ca8f29139228fc808d15113c13ca695e91951bda466c41489bf13c640444ed4c23955e20147f888010e7e00dc3e58ef10a661f3417c8b9d1bda466c6118a3d1416272451f8a4100f2264c1b486eb081225d4199928b26021fb2611caaf173a308a778c4d30ac23bc40b181671e52166a611cded233620a44ed85a7137e278c4f38369184545464d7890112e93fa64dd890113013ef675782c705921aec9764f85849a016a74ac28f09b6136474a931115913abe043814101792aae3368aaa9d2323a45014e758732252a6afc9bd134e4c3c4d54af3947a29244ba8a411f7a26ba3f7c48b09061dca315cc81130516f650585af9966264a275c5710f950f6633c8976833f47048e7403787b216bc63385af07b213ac01b86a5033e16368318daf100a200466487f109b21be412b92f91a1e050c2de419f87b200dc35586a509d649b42d78daf17921ab4315880510021c74332859d11721fbc1268e751f9618e4687932f1abe17c43cb84a115e6366c1959363033e4ddc70087bf0b1938063b08a1c8b1b3804748858d14393a462c68761906227722c6cc61172a25320cfc997131e2a6c4c540379d5e16bc1ec84eb10022014135871d0cca00dc35b86b324da067c99783ab02c64df42ce858d1a6e1d845078a4b147e288474889fa8ec3465471c8761242a363e6c78e5593c620c451e4d8fa62620c46c2c9d91caa27723b0ca2513fe3e14527458d9c72265c4cd898d132a263c4c58e551325067e1ec86b30b5e20040cf87f10fea30ac12891510e29067e1ec83290b5e20141d486b3100209ac2d888b90ec2343c04a84a10b1a166c3ca8799033e357a3b0c8b90b6609ac3a38c8d11022b146c78937001222141268d848877265c4c68fe9132900de75785af07b213ac400880504d61d8435e843b26f2465499783ab02c64dec9be859d006e2b042b6842710624854659ca1d18c22552213c9dd13b60ed64f08bfb129500de2d783d909d61d849bc932f100a200413583ab02c64df464683b50d7a10ec91e84270b6212e4757919526f619943e782f926da4ddc2258037196620c451e89c91f6e25d29bec8010fe21b242cb513fa27e1e543704cb393c626944b581c519654dee97b89d0a6f313ac2d783d910021d8435e843b1d5e201474392c71a1e1284608859d26c6355e73f936d1aae4dde51f9375906227926abd373106228f46ab8974a6e7278c9b8cfbf12d54db64c4883113254d8e999899a812b02549a252c7900a0ea413587472232117479dcf3b001246e67b98b6ca2a72f4426c84668ec33abc2d783d909d62004402826b0d6212ac5ce876115be011496387f30b6216cc1b191b907563d040ae8163268a03049b187c922a54d8e3e7810b0ae14d1600884db25f2166a8dcd01f0752446422e8c351df641ac00488dd0f32366c141887710ea0be46404eaf89d616bc4028801268e175468784a1182216c46428deb1d5e4a5c9974eaf8b5e0f6427593470baa20044028d0f0942304464290f7265e0c9403f4c11900a1fc469e8c10990b16c445c8deb049e1fca275c3d9237213aa5f7c0e31b352f266d790631bd513ae1ec936307b23abc1ec84eb190a4d142d786bd17922fbc2d98565154e) (ReplayFast.packedGroup 6 0x1f047aa4e2b8a9a38aa7cbc01320ed3cd6143909a9de31a6c8564e4198fe39026acc7991ab12d0602a8b409db31d249344ed78f2a3b5a6fac7951be93b369308abc991b32348134ea584a243fa61cc60918713a8e2fe90429d3f19a48bf4e33891642426f0c60320ad229e29e88a69b8713348384db58f7a38ca6c2c02316291f1e01187c699cf0cfc6f04cb38c064bf2625c5ad22852a161518a84988b128c9014c0d8526447a604c5fd18892ffe2928db491270f04449404984a20122492c6f91d4506b60d68095245d0c064188a68838f071c32041ad812a3e5c04a81ad260e274a0d6cce7012a29dc01b8cb3035a291451f8a1d13c2264c3d08311181a3024334818f147a1c0c3f8863b0b3a0f4c62541ad812a29dc01b8d8513d627944ee87a10d8a2b7c0d68c0d06022004402873f260506b63d086690cee278c4b587030fe2167445c8bff035a24926c7c3a9186936164178095133a1ebc52d8a630bee1f9c57782832385340e38187f0996702546594ce7812a4722664c6f11db132ce50a8c23941620bc4ed4c118bfe1be431993830c692fc62ff86f91d9a18d205fc0bf14852eee23f87148cab158429590210a5116261ed8c12876b293c4cd895d194a25f2107d36f14a902fe5098a2512ba26dc8dd8f88812b02548248095017e00dc9a3820f207e16745798879088e38541da4447a07e2bcc369903f0de61fcc45c934715e609243b587350ee609343e687cb066a111c10a81e50b12183432a420f817e00dc3e5838f041e134c43c8af319910e3e6d787031aca1fc430088b9049a09245f6918b0ee5083e04a80bf006e0e3c70a9347041e16741dad34d09364cd4659881d07690e3e05f8037071e2eec3698af297771fc466487f5154e1c2426c81430f9a165c649833325f201bc24a914095e716c42d988b9154e1fcc3acc249084d1b4e2b687ca8b1b2bcc51f438f817e4d1c01b838f09a621e43e68cc9066a16c42d988b904ee2a9c213c7731b0e12da1c7c0bf268e3e0404a8037084e37841c78daf0e061fc445c87cb049209342b88773087a2fb21c7d347041e16742d988b9154e1fcc124824d071e1dac6c3875904d2084c17c84ae87fb277440e8a1c841f1fc466487f5154e1c2426c81430f9a1f2c1fe8597192615c45dd849d092a083c2264427938627244e291b713ae25244d185cb1ecd0e3e24d8427071e4cd224dc993131220744d04427884e3d142574095817e00dc3e6809509361754192932e8937025436992c7017e201440086d307522a6401b87cd21e638543e580951846343c2b8849b089a0f4c5f8858d0b3a4d8c70087cb0a6648546c184bf0f5e138a5f8c801094230442d991528da702fc01b87cb012a308c29987cd10022014135838b0e3a46545f883ab02c64df42ce85b10b6622e46468ac51102090c89f86d3174e340c199856d26f6339c5e08d8f26ed34164f18d8513c1340e7c092151b064ccc7008d0318c2251a681cd031a0a252a6c1d36d133534169998d03106225525f8d32f012b02fc400880504d600dc9a38ff1012a1f3417c8e15203e44641d4845d1e2600245b6906b003e237405183651f31025605f9347173a12ac01b87cb0f9a0be4400880504d60e2c7c083ab02c602543ca84bd1aca34145f884af9852465425789a9134a26144a383651e3912be61484af1b86360c4ee87511295370e4c78f6f1289360e65f8d8306ca3c744a84d839a06256c3f38c3c895f281c257898c9a0b30a417c83330ada339c68289cd1396261c4b48c9707b627026b2d0630e062e9a682cf8119ce34144f289e313ba279c3f38dc29a0b32fc7c091951aca34144cc4d65997e3e048ca83651a0a33d65268c8112f5339e8ca9309141d2fc64e289bf130e252455d89a29267359450340959fe22e74664859b25e216c42d9809508e22a9c00983cf126502fe05f80370f962fc45578c2390023cd44028dab0e923bc25f8c037017e1f2c5578b95900220147f8873f1de12d4e5a986790ce225f25a9c9ff0ce625b245aca5d055a3fa242cc47f0c65212e50391991b051e1e0d48ffa8e4f121c31944af8ea2253a216c95b168e25621eaca0307aa26ea156c1af065e3fec10d821704ea0792152c0a30a762d4c75282a4834f17fc37886330c6a495c774415985fe3e82069d28b060a251205fcaaf017e308c069815914d629745148a47142e14d401b82ad140619c42168325034e1e542ff86010c0648ec67a88b7010e02341e99171035e48fa216c0bf14ba308c069815914d600dc51487bf055a280c338840313763a7c216833123be17fc80a442d9406285c51484bf07ab3d7c4b042ad93da28a44ea84af13763dc456c896082b3200439f873d24f22a9467140d3955e02fc4f689d5133e0d94141925d142e28a452e87bf148e14d449e88ff116a308c01b885914d62fc43e883d5059e24544b0856d1406100c25686711d3e17fc069859d204e2c140c7842d0559034e48a8535006e31b42e485cd02b21e1c3388403097e1efc2628513172a034c393884a82b317fc48a8365050614d40ac8ea517fd24561b2930e87ab308c01b925d017e285c4cf8a5d148e27b442c8bf10fa229ac4ea8a290f7e24f447f88b513760e3455d89610ada280c20186711d3e0f542ff8a290f7e49744ea899f1406100c3388e9f0b3a409c4dd83651229))) (q (q (ReplayFast.packedGroup 6 0x1eca692c7ab232a1e247da90df11d243fa3c4c6d323321e2486f90110fba20a469289a49f6b410c5144789945226ec4b08289019a1e2482b4d258512415a1c2c993131220a44cf4301835a26349bc8a17268e4852111c269100506b61c28a5b060217dc53185f314a217c40d686c51a4a472437c82231f690c061c28a15148a289c4e989eb035a1b144148a6f0602349414187af0e7e4b544dc90570fce298c84fc4930f65017e359805e9f1723a44e0482d93de3c744b143e193c63c744ab4385835a0f841c28a3f1f1627948af882d20dd3e2e9828385870a41241c285f3155e0e3c9ad4c3d9f16338a1c2c5df0bba17dc2f985f10b8645fc1c290b3213e30f44e589cf235641aa84fca1f144646ac89c4c3d8be217cc2fb91a5213e30f28d2d1af1c11427e2fb85f30be2469484f91df2356487e73f8a60a3bf17cc65f8d6b13622c2c4bb8bd911d227e28d2c009001a002c43b8e351f9d30f62fb85f30be2469461e909ea35f28f48d58a40a13f279c8d589e2987b17dc2f985f1187a46ac84f895aa3571be43a491ef100546965b6909f1e2542ce9108385a2fe177c2ee85c3105a17dc2f9878f0be20e14859873f0f6609748d58a53234a28f28d5c6a51c6a186e3b8861b0ed546962f9882913c542ce004800d001623148598876905b17c41c78cbf0e6240fc379882d10050e1662687b3074e0e148d78a28870b1ecc1d38385200e46944f14c4d96da3c4c6268ce2a2ff177c2ee85f30be2474c506866f242a401e8d587b287c306b41f08a3f13ca401c8afc81d14bd401e51085df0bba2e044e689e506ca0a0c51f8829200e41be9bb8a58a00f297450787b307160e9c4d98abb05f625641c78fbd149632044bc4fcf9a66468a6abc56d1f9d2c364aa88c99eee26ba337c009001a19ba1f0c1ad07c231548ca87bf0bba177c50e89dd22720e9c3d98445906228921f0c44507c2274483789c887c311140d685c3242a41242ee85df07c2355c7009049097e2c3471a8e39119220c463c89f6961b2c344f091df16d92c364188a3d161a45fa6abca2522162f64743937a87c3111490a90071c0206b42e18445242a488482490070bbe17741418d571b5e0d8c1f082831062457a6abc2a3243e252c5b68f771aae269290fc831213e25526abcd6b095e355a803c2a313d24b9480352039a6627628efcd3313b215b47438bd90f9e26944b5937305f207144f3874910060e2c5ae51c3936e2c2c4be51a38012003400588c0a2ff23a44fb51538fce415a885c8e913fd0f864a58f77134a12bc1f0896aa00f0a0c78e895c989f4dcc4f34c3da13e255a3f1c3331aa119be00588dc8b531c7c50844af8652111c2b887ce888f1adc8034445835a30f422389c513aa270c4df838f088a272440e89d6888b272c2ee85df20d61ecc1c583a713462aec4a486d31f7a27041ed8444888f06b42e1828322a61ebc2578aaf071e0ff433786d3088e27bc3f1910a888f12fc1c787af0506313c3599009088e16a2627c36505464d6c627859d269d19be1fe91990cdd0ff61fe8a2a8cdf2abc3d78283097e45fc4f088d3122e252c4f180a30a22029462f8c61018e167400d866f0fe945fe14183651e3a3a464aa881d12c512be0d69153187a170c15185dd0bbe3a441c784af0da63ef48d185df0bba1ebc14185c3097e45fc5b6873f0f66124c3c987e713cd45fe71c838f22fd12be0d685c3187a0a0c8a985dd0bbe3a4425789dd12a2455e1b28f1c895f0e3c2ef85dd0506170c151915716da1cfc3d9838b074e124c4d2928b095d455e8cc838f22ae1acc358917ea2af0a0c151915706ca0e3c3d7828322de4bb28abc7cd05f20e3c8049157095e0e2c3d992e69d2327b45148ce30e7e200c1c583a713762aec4b086d31d2146ae37891eea347277450f918986ca4c528bfd2d111d23edc4b64c4f977e1ebc15187f1207e1b949b083db189d3a467488a28a2df0d941418f1d1f6e250a8afcf1d12a9455e81f86f30e6222e413b876aa2a730f44ed8a17071e28348a989db071e28347db896f201249b21c7c6a5071e1f2a8a9d1531f7b1acc7de46d38d621b4a8a9cfb712dd450e0088013054144fe24284b8987f002c14c845d250a1e6a61ecc3d187d447e3f58aaea1ff425c4fb50b39c6a119261ec7dd05061ea49bc8c3d21bd42b64aa882912952c367db8bd912e91bbe41489dc8b5347dc3c940a58f5e02942d484e6833b1bbc0ce8b0c835b0a8c0d640078f5e001a84fc7af122909f6266827c98430a0c6104209a256082280fc6f1203d04de00781369d2b134c74a4bef801e2fba30fc6210c3d40561d390148f6305ac3d850618d4e4182218c7010861426e33992649933182c64c5091853645ba752c0491d49416614d905898ff45ec63f50778e8249243028fed16e620042f18b2904c61b8c8f7847f127e416c33150718f7e0b5406880cf2311001e1878006a0af1f0c61e4f9d8cfa3e72152c7af054915663d6855884fb09f427f50438f7e490a7c1c12f1f0530863e08c20a04f1ebc60b4209865a0822810d25d24e1407e2ff9298826f42cc09b4bef85362fba30fc5fd0c3d18be3df862e99730a4465c50158e9a457a7fdc60923551ec603587b09fd3016484f4ae98f862ba26bac2911ae93c763d78f1c9f4309ac98e4c998f2a32627ccc01322ad070e2fb81c29eab) (ReplayFast.packedGroup 6 0x40d426283d311b224d44be891d136e0a5c1d0892b06560bc48df80c5193924763df81bf038a0e4c3238ea70722321a46cc6a50f961b4c7f887cd107217c43ca87970c02180c54d88c1113304bc08448398c6e18cc72989050e0e377c14e812706c10a963e280bd000a1dfc92e80bf0ab246645ab88391486255452386a51a4e0c3c1b78ff11e3a0a94704827f0f2a40b241cc77f107229ac4b08d2701460c3c7158ff1123a031467183a1025a37da41cc7bf0b4e317481a84c512ba241c4a183d30d4a349c0df83011fe2256c78985f70386055481b40bf800a2ae405f82559326266c4d0838f20b902fe55c80050ab202fc12a8a4914860e3c4088a4684ab1ebc3df84bf0a6a2d5c12a85d3871e24d453691bb20e614344ff803d880e1014495803d136d09563d7853516ae1efc25f8829033f24f453991c1033e14344958407080a00f44dd40bf8ab21ebc55c80050d5a1efc25f87c5017a46645ab80bf071e20e44948a47149225541b785d3061e2ba46308f351e3a0a944d7859d0f1e0a1430086030c7e190464388d9037a095476680df00e920e66078cde817f466405f92ef107203142f8889899bf46643568a6b1262258481080c5019a0f4c4dd830100ea06f48da4c0f98ba20444b14ab98ab200143e280bd0efe2444541c99b1a4e3fc4762892f8bbe247e1d2880492231f8c92e9199123e0dbc4888a4312aa3c748048281135d247e535896101460c3c804891c92231ab43df84bf0b4e317481a895d07a60c04804895b25d617dc3ec8c828ab300143e28559017922ce4b7830d13521f5c1408b9e9133302c03a455993b6282c418855890732a4419488388eff36bc83190bc8ab3282c50984e114320e3c4078a1689c3349c7f8915f0cde06762ef8804800b2a0c002904880eb0a5c607403d85020e5417d9070800b2a0c002801b93c6001e51e8831149d00165418d8324061f1405e809b24361b945418579000a001c4ee89e913ce4dc44f289e913ce1c7c7cf89d90f7e1adc2238bd90f9a26944a582f9050203347bb85c319be2012003c005197e1fec6148007147e2874521878b1482199c7ce931300363efc4ba401b943a199c3df89291146079c35b844717b21f344d7895523320be414080cd0c2632bc1ee8407033a0db401e8e7c800f11140028c290a6a32fc5ab8899003623bc4978a571f7e2fac4bc89fb000e2f644ac401b8a6a12fc0528b570f7e10243bf866703f20f6c30a801b0b3a13843fa836300ea246c4fe896d0ab2001c55c8287129a06f4154833305f607ac4d3407587b6102403a890b0ab2001c143894305523a1c7a240758d6e111c3e682f905520a1c140891080373184262801b00ea242c5ec8906913314d425f80a516ae296447b8935081225f4459859d0fea0d8c48f866b1e0e001c44c491f881225f449a88f70c2615641ed8f31113227fa459cc611d4222665ec895c800b283c50986670009026e93587f0800b281c3df89db1416247c44c8a1111663d9455c89f11a52101c202844717b226a44a7919925160e4c56e816f01360012901ca83244146964058fe719c60e948ef4fe7a34a0a7c0978fe6a3bf04b413691af80d6177c11990f8a3570e8c1d28b6c846711b411951a58e9208bc76c860b22ff11b4371480b8bba3b1c23587471602483c908859b10164ce41aa86dea2bf0e8c91850df936e24d491581e8a05b177c2e04a838f8a02f45418f83a49a3df2541ca83155d37de14b82f11bee0bda626c60b20592a0e3e280bd1a4e3fc47c185c30bbe2a0c7628009170219bc0059139003e23a462686d323453e0e6938805074a437c6714d9593ba204451445c180d604b42ca859b08fa365440585c106be053c7c1912b08e2004c11a512b88da08c4032510b93b643fe40e8a18a1bf349c40283a520872db4803c8291c113f3e1818b9e9ddb1ab47a34c73835e1e1c249c21b042e096c0f24385a4be25fa0d6cf7112bd02f605e81ad133a0e145379347245d0e1605e91ca860317fc77640bd835a0e140d68301017a06b42498d83244217545e48cbe8927124c6398e95a68e2aba639caaf071e4ba2249c5f7012a170c2ee85df0926410c5dec7670bee17c42578bbd1446401c89c4bbd8d4a1f2c5d285330f1a17c45de9007251e26d25decf5915c63c4a257c5f32571124e2f892e91332401c76240bd835a02f41c2d06f132e279451f9347225d02f60d680bd0603261c4e489bf060220c44e84301939226fc9a3882913a902f60d68301070a02f4824420992d6426c4d240bd870a02542e185dd0bbe124c5de80bd0412360a05ec98f227202f41d3912a841317545e480bd088e08244fb910b0f163e7451e40bd97921754147832521ee01fc74a8c850f364adc3fa8c73029a02f2104cc07088e12bc10483a71f9d2ef66c185d517922ef46b6ca1d1a4b11144ee4bbd9a4a2ef44d74d25897e465429a8d25116a43dc95d8831134a2b8c4a54d25a21620c49014bbd8512290451e87e70f562ef245ac32f1ad91e264ab8ae31361124e9108385870a2abc9a3849a870b02542ee85df070a4d1c1c7898f1d8a30a43d9873f2022124c7c0898522a626621c2c0950bbe17742e183850ece410c8ca8d2521be1b4c35880410f121e9c8cd88b513d9437e3b383b70d4a4ae2859c9ed26522602821d0111df624dc58c5011874e)) (q (ReplayFast.packedGroup 6 0x11442278481097124c61988ba0923b272450589e112aa455c4c9491186662e8246cc6ad065e31ca460ca3d148627dc5f58a40914b24dc13d4899881225a23e9c3290fa522464eb8a19134221f6141820e90e72d4c52c89790d1627ea433c14f018521961948d5090ab166c7ad859490733efc4d048378652353a405cd2914250f1622783c519b91f667df89788e6b20c453041d1852e0e740e8473385f60c0c4b2468f93ca19264b58e4b13cd18be2b085fb8d6e1f2a2eac25f0431174e12883888b8303745d843ff89120ffa04dd21b0135138649f82f2824f00c401982f2800b1f1405e8005143a277409384450727349c7f8892f2271049e00283fc807b4de450b4005800a00f49a387c5017a049c693819d1fe224bc1c8d00719c5049e0028e95007b00f409387c5017a0014910829106ee1fcc3fa8d3d117232141228fa91a4104b61c88a5e824f1f1405e80050522049c3ad812d0b823f9c2708b9d189a12fc7f885c30bbe07e40048e09170214d44748ae311821b4c0d3412d852218341188393207a1ccc005812d06be403c7fe45c1800a3a5409343b7873e037c5a843938e6a08bc81e4127807a1f1405e800520923f9c2ea91a510160e4c8d78127001238244128dc087273f9c0058ddf23bd049e82480050f8a02f4148879b09b600f42ea91a5189a4cc201ec7c5017a00141488bc901f600f43ad86a509c21f2c693819d076e14cc7f88c07174a1d9c6e49195034e170409386010c06174c00483928ba7177c87c43938c0618047a8887d10ea03347c381c50b8620141c582d8824f0a443cd839b09b2174c1c9805b08e206a400591e5024e177c2cb45d38e0a2e0a2e0c6a50f96313415287312316407a2d2c32f1aa1156602b80550e2d0e6e02a81b111490e4e7fe805b024e32e21c8ca6d14ce26f484d898284e70cc413943018d5a0cbc846427385223ff47ff82c7036202cc02d42558662358a00ec639009e18d2002c7c5017a001400e8a1d13ba1dfc89a41f19c7224ac8cc401d800a1f1405e801d147e27943bf912e81a324ac4ac401d800a1f1405e801d0e3a1dfc06881f114924ab45218d2710023fc42ef8e0883e31c743928e690e5220dc5218a410de2332431a8f370db61b747048241025a44ac8c384db053e17046bc816904e503463e280bd000a00743bf855904aa27b4068819d03e227a438f89e681a327bc3948e8d13ce034415242558f8a02f4002801d0efe1c7441480fb2442200c69383a51fe2338a0fcc937001a3bec7ac8f6915d506766938ff1235606745b641f183e246ac2ee8d7683e33f9c76391df16d906fe7a48234833f0cd43e640fb955e0e3c82440d187a640d203ac29705dd00763df8559097e00143e280bd003a26244f087af0a6a01d4068896b0ce619e44f489d9071e27b47b685a707a63184152894b13ce24ac2fb87d919062692068c66501a210a43e587e30ae103464c489d91bda27844a58c610b4e1dfc4f6407593c214d448b88d3112226243df84bf0c2202fc0cf89ef0b963a5c839850d13b2100403a896b037e03ec4a5892b134a0a0417e80d1038a033c169839b190d03ee6308c5f018e18ba03ac9d90d5603144f085350f5e184403a894b01f615b41c78f2f07a63db203ac0c5017e234c44887bf18c2317c06680c70b4a269470c80750bf6302a0cfc9e10a6a26243d7877f13da3db42d383d318c2252c0cf88d92441067e05f8535122e22443df8ded0666276420188e92072191c2e481bd15da07ac4d241918f1e2e7a07dc333007e15b45818f2f08a2388c1f8806d097102fe3df84051e15007600e875b000a00f63e280bd0efe488200ec005032209540c880bf000a0e4c88f8391000a156418086790f5e1efc25f853516ae00740cf838f126a29b48dd8b53007a143200ec4bf0a6a07e43d78b57061a184407d838f12ba39e497791bb014605bc63080c70776007207dc4bf0a6a07e43d78b57061a24c48e08961266e408406383bb014605bc00ec5a5003a03ec43281f110660a140404393832202fc2ac800503ce447c180c3010723290c1c78a4686031ebc3df84bf0a6a2d5c18085350f5e1efc25f86110f8a0e4c1c7895d1cf246ec1c88c60872714d43df84bf23824cdc8108391a0e60eec2d2868f003a219c4394191817e156400287c5017a1dfc92e8a8312220e440c88a431a4e3fc44978e088723199453589811a4e19e47f887cd1406338c36985df066a49e440041918a6a2d5c54186650f7e12fc1b78c5d0b4e40d426283d3034e174c49a897d16a624ac4db839303d207140c781911d4e18dc1c885f1190e19222e9c6650f960a943698ff10f9a20e42f887950f2e180430185d30fb21e4c44c801e8ba727f433c897a834f25746938ff1125e3c4a05fc005034e09540d38005017e290c1c78aae817f15643d781a70f7e12fc002853516ae02fc41483018ba6067e3df819e854b1a9418040bf8ab212fc3df853503f21ebc5ab81a7017e00143088c0f054a0e3c4ae8e7925de46ec4be8c61018e41cc1dd81bf0c5f169470c42a58f7e24f453589312382258481089810d4a032c063850d07760f4c2038c6f060246d20d3c7c5017a2a0c3e280bd000a1dfc05f8559054a2ae442a8a430d4a1b4c70a81a723a218ba42ac53510aa247255cca6b0d4a1b4c0d38a03195a299248ec5350b4e) (ReplayFast.packedGroup 6 0xb520cec1a70e62200c1c58b9d0bbe2a948728ff1099a0e4469392d3072606740fc91a317023aec8ca81c508ca3a9c76244659d760a443cd85f11ead0e460d3873110062e742ef8ff1232611941d3839088cb069c87284650e62200c5528ff123262e14131825d08f22b3c54184751a0e449c7da4d0793ca26fc257905c95073c3c5e386e2834f069c2ee8ff104f9248e2b5888884fb4b7491041a784fa069c3a988010bbe20560069136834f09f4266875b23262a940d3856b11122e6c3e586a51a0e24bc5418923170200340058ce31d764b3440a88c49a0f2a940d3856b0f961a943328b9b11123894872827d170a1c7481e4aa5a57e397a0d3d19304fa069c55288050bbe0e42552c3a907230e445b641a7a1ca1d6c13e9195154a24bc0fc8393034e06745c0800d0012002c8d18545019a0c1446284030bee3d5c75d87671506007c16a838b100a170c28a4aa584fa13345c28aa50ece1acc7c087cd05f22ef440285df16da3c4c89c8f591f3641aa5dec3ab0ffe058c2cd88550022004c1e78d06954b09f45c290e522561a943e68335154a20142e185df170241ac5de90b2954b0eac3ff8aa4a25709f45c2871d232646548728cbf07b24c3498250b39702468c89c8f591eae3aea5c2c8011006177c1d5427d970a464c8728d270e7e40443d9924904ba186c35286b31f6a42cc2b58b9b04fa16ac25b91f50dca4c64893896b13c610244c45127905228f44ba89c921f33edc4c950b3970a464c8728d2720221cfc92487b304ba186c35986a5197e3ed482e909b105226bc4ba8b0b1391426e4ac8a21139a3dc44d9505d93ca27744ec896b1eae2692829c82913493ed67da8a5ca07b32fc8ca930d26312e165c28803074640e25c2cb850ad648846fe8c4a9c8f0fb472987c905612e161358265170a488426685ad244e1fd46fe8e470a092e165c290388bf7159c2fd503998ce488281bc5dd16e140d63558b229f2b3d5c201878d19353db62a086731f293d8e34c8f6c8e8b1d147b1502d883e337a810cb051ca606cc02c83f69a9707541948ccb1a95160e0028583009d3ea68938d9c972b2e544ed44678b36164c0a2846697c3303c4978c0f000a2f8434c8d271fe23db639b90ae97c3303c0028f6d0bb217745f0869f1f52407e009800b083e1d3460d4ec79d8e26525f0cc0f1eda17740028be11f533ea4807cfff0011401e1988d7c97c3182414e800b1bbe1d345f04fa9981e3db42ee80051f523ffe1d190c89edb303c0028f871eda2dc40054f8ba40e05ca7b6cf8b000a303c7c38f6d1f5300347ced1b91c113e2e0028c0f1f0e2dc40044f878746414a7b6c00516e2303a44bc607112d3da624184b89ecb1d2c20c865a878b18243039244820317f43ca84150ac20f1429687d102020102586cb0d14393d6e7bb89549ea301ac032829f037d3cde434835e9e6b128c253865a9e6329b452a867d1409160e2448582837f06fc1b04f2f84be096c32e4f0b94aa2fac5024edd932a287c4d8875112ad3b364cd8a13149e25744be8d3513fd1b5e36b8a069d8f283473e83e09d1708a437b86dc99a73a2c52a4abd825e334c55e4d9380ae364a756c22506bd334e96d8cd29d43136426d80329d2f337c49f8a990cb900ce01980350cbd1636006800b0b193a3630386090b1939f64ca82811361337650c8a0519ba268273cc65f0cb609a43aa4e238d42074c32f4e19a2ba49fa6f6c40f1f2d36664c98d9914811c863908a489b8325ac4c489e313d23efc4f34be18cba07640c18be1215d36664ba8fbf147935e64c78d7797f225426aec9db13ba27844f789a51fa2252a67ac3291b31337e32f8cc10cb5324e350841f0076337a42cc65d094a197a2cbc597192611ec42c4cdf883e00cc32f4cdd94aa260c69a896297c72f8c4fd41d1865207425cac9dd172a26925c2c29f17092efe4e289cd1f16270a1eccbbf07b227e2664ca1f13f2292c4d88f5712ed0f661ec8a4a995b22cc4c64ca594324d5452a4c9d8026394a5cacf7712952d0635e87ca95e731b4575d301149521f602c847f113d056614081588e3718dc127863287ab28a41ea8a5c8c570ccc43840958f823ab2002c00501f6176404a92bf172a1f2a04ac00501f6176404a92210bb2200404d8805125e0e846878a9909422baa2ebc05700aa1c6a2c6c035006214c217fc2ff0101138606e832b09c2393217ac3b105e9161685989d481f7412474a8005181e02542eb904901f63e04557838f0b0a21e45a085b315e62a9c33286b30fe64d6c2c6887d06c615943e782f9269a126c67a862b103a27944d28e4b12d52d0626987f50fe230ac55381430b3211c40088013079e0a846aa45db8d6624422c2c005181e02542ed85d7209240fc45c8585168231be5b68e09103a453207dc0fb181e412400290091d3221f69a6849b18de21f44eb4c6f89364d349ad8c6f139227844aa897500f20d949b54c6fa6ca20749b489be98bf4a6c506485b8c06216a62ed1a706bd31360e28b9e981f41247c18aae9817120c5d8c7730ed2097c13c464993ca19244d24ba1941e28444b789a913e21ca42fb86791d6d2d5e4d2894b12d6278c4c4828119492d4e50b8961133e294c4c08d3514052c0e0728efa95db2dec0738d5c95d7134c92d859a95d30a7476e4ab9957227c42a6894c957315242ab894e88a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c2e44897851e225a888c1d50f6d225e06c8896a1b326e4790c38d123117262e48e3a83db07b44d84abb8c12073c42c4711944e27ac4dc899d1576257a344c6891e4225fa340c67b14d2293c34089fe8cf719ec3888a00a16728041ed8a50953b282c54e8a3ca153270c2a589c8a09b17f48264687939226bc1c689e08cf719ec3434fc393b22fac4f145cd8b9a3f0a540c3071501427e3f38e1ca13b1a4c2fe8cdea137181435087449f47005400286050e92177c2ee85d904ce098c74b80530dc61a7c7d150398e92427a80fc8e914b140365b586610c3610e45e64dcd94ee46dc28689c48adf46244c7413f808a176400a856f0bbe17748068173027e051c02b814b222216649678dcca027250c5718966a01f074c5e04fff8f8626da7fdc7ab1486289429a89ff07b6138c309859d25221b943f84f158f563c52666c4bf19993f9e4c28fb712cd3f365d486609ee74dcc4c44f65802a00142ef85dd0d2617f474b90c89d4f1f0c75341d38d42074a79dd18f25ad3c961b589c89e370e347534c4586c607a261ac6a3188920f63fa883d0fe1230651f8a0b241227da2cdc8c1141504ae008812b1869104e0ea8412878f0f1c2cd4e47807e08526fec7370d3619826e1c7072309075e1d381d705320bda6cfd2b91495363e49f8e971e32198a662d09b13c93236024909c950b0ce410946af950a29f44ce449d8d5e43620d6c9b9035a289a230c6950bfa1c6a1e3c49d078e2152098c05708c201940984bbb83523f2a110c3a304412d8e704853f22712ca62fe879a95ef3dc44f54acb83161e6a55ec40f07a12a0e303860900cd24be50e8f9f147923563bd8c78912f0c8c178486f808a042a436c6690cea27e2235c25700b61fdc1268634802b11ac00a483d9a7a3c6a3bfc2511775005600a8860825704ac42a46878d0e27e2388c67d14a116ae303860900c914e63a6880088d7464c00a91c883a71d340e9865d11aa19821b5c9af15ea278216dc5dd0bbe2ca20fcc5fd07da216c0fc879a8467181c7b241f9853e00ca0abc6810d0625b205dc1d30f6d026e1b5883c802b00542b38e1f0135005600a85d9009f2c2479290f0802b026c26681f9002a18143a0804f02ae17742ef80bb165248b457b8e2f15061b720abc7410c0a45d455e8c8d083e014c32d8ffb04ce3f3205dc015009e026c2668ad70e8218142ee85df0a72407c5948505240a0224437404f8136133456b87410c0a2ba47f3829f02ae2d8c8598232802b07e404d84cd002a013c2fe86930f3602ec16d83ed08d62af442a922d205a024c32f806b19260132235c5dd0bbe40b216dc4cd0e3618dc85482b302fe141413ec089054102ee266809b0bfa1e6c34991a10efe310c14f803307da1c6c31b86331ca642a40fe807b0a0a3fcc2ac80ba809f07e404d87111b1e1c4413e801503f2026c266804f05b611ac66280110026181c3cd8f97065e0a8216dc27d009e1c4478781f9013617742ef922d19be16ac60e917d2592015c16d874d08cd1c4604d886d16d609f4027886d0f95013e0278dfd0e2116ae2d585ad183a1c440278cde90db133404d91a104fa3c3c00a87c909ee40dc497901324c62b2c3a68737112d09f60fc809b04fa21b46c7c6990e6e119c3e54c4583a61982436c27d2071119e81b88011006177c1d5826710da3a5a13ec09b04fa3fc434c8737125e2b2a13ec27d002a119c2ef85dd099a026c8d087c915961d3479d4acb959642ba00ac09b1176005255ec74b26fd2356303841e914347745354015a072026c818809b002a17742ef88a11a4e3d8a450c0150bbe177404d900f099a026c8d08fff112f177c2ee90b31f3921b633086071889005604d8d1110da133404d91a1002a310c6cf8896802b026c7c384cd206e24bc4028ddf157a4b340068ebb1d8a23147df801490db026c26ec6a10f99119e625922083f3026c266912b03f218143a08ad71dce2a445b1846d1ad637c20fcc4cd013644ac450832b06520c940fc85fd0d263b9c723803283f3228404d84cd10da3c3c0fc84670bba177c91684dd00ae370c86d82da89bb0fe460e84dd2165119e7878cc508ce446440241f99e1e133404d912b059e2a443038c1d198a16ac2ee85df2026019c0fc486d864a0cac266809b2256235481b90db10da177c859800916da38247b18f7290db026c86d9037099a21b4402805900aa363a46ac2cf013640dc49790db03f1228604d9031099a026c71288d5225622843e685df0bba1a6486d8f3ba1663cea86dc3a72191228604d90db11421f32895c29915e144760ea827a9143026c3509037100a319c400911908ba0ea47d092790012228246ac3a115220a5c30482f1223a2cb40df48bd965a0bda450c87510ee228445e886311aa0c646d350d7861a250a436c4cd10d942ce2ee85df001911ae1df8cc482af13342ee874708d6055c2cd860b21ad41ae1c58ea6a07b05cc0a3814b0a013ed62f98f549f3717fc82f4d07a5ce41aa452c01100260a846e745d5914a33042ea4aa58156140a23ac38d068111964d791eb13910e4e3d28a1e834f010c46c419d8ace2d6a04dc1a70726026c0ce92208727067481c43919e1e2a0c36f419d834e3fc48728aa50e622e7440185df071606743b386b320121f2c3e6861b232a15ac17c82751e2644e4006800900163b147ac80cd003e) (q (ReplayFast.packedGroup 6 0x1db625f8d4c81c303842fe8699180e30ec3b683bf081e106431987031c9e2ebc8a08737155d38b66738b5c81c317f434c8033052a0c040708c070f961db484e8567086a38b47d8509da246107c5d781df10b13ec634c85fd00660a541808c070eda1f2c5d280e10ae210e45d781df17662aba5d7cf2f17991db62fe8fb122e90e6e8ba87392139038634c85fd00662ebc86f80e119be002466084151e5e186a16cc7bd072a0b62070c4d70d3217f45d7829506020e6c03580e104f2436c88a8ecf1c9e1db286fc6990bfa00cc26b865d0cbe1cec89d80e1222a1c1c86f5115852a048492550df8bfa1a6420a8baf052a0c041cd8e4f1761436e070865903be45ac0b58b509e931acc59a4dff9e9237fc1ad50b3935e171c4d6500f899614b42948169201d42965c59078a0ff41fc4d7509f98ba0eca83fc81d134940de2ae8fff206e3caa831c7df0fc228ca756c29d1d593cae2ae84cb1e5540e62ae84cb0bf6397c3e789230d5a1a8419783291ffe40dc795cf2b161140de2ae84cb201e2e2e0368169171643c2807d07901ce140400885b507f140363598e5e9fff132c28182b1010a00447fdcb09253e14b27f8c0cd0f86150466c4aa58ad613445524fdf8ad61f3a7e1c0a30aa213a27d1c0dd23ad3e0e0bd8e309ef7031416b4f739f2628527b2cd6f1472291c2cf8a169e8f2ae44fb855112a93cee4ca8a2f1cca28f2796cb9b0a123742778c6a11a9537462bc85330ada15ac4ff8a1307b61eac2cf91769b9b05a42f34b8393ae427c53345ed881e0f9c22644b180b6095c5c143d18f2e1e641e843e387c6003420584b08bcf179c00a85ec9b773cec4e94d658fe634ee24585ba9a4312fc69084e6897f130425f8a1a896312c42264d219ade167c51c4ccd8be21862649cdeb190b2b443fa411581720cc42b590a5022931ae13c825904ba0d6212fcc830c6601bc12f8c6b0ed1320e3198d870ee631ae21e8e4e98c3130451d4c538652314c60789ef065e26844de828114320ccc4b1915713ad314e1978333187b28ec52489a112c6399450c4bbd9342275c4f78365050620b64168a18970b27bc9a3883114d923867058ae2918b1e6475848158b4631823f3c5290a5a17842f1808f00623bec3a48c528eff17fc6e88639036206a4836847d00b519de8b385308bbf005436245dd94324c8452a45d9a16628522d9c9a512960a248c445b18dee36ec3b54597836218d22c6c00d24450f1e34b8f4685b70e844024037801a002400588c4802b005401b83c7000a3fb43a0860510023e8c16d43c7878e00dc88a85dd0bbe44ca1e3d1c9006e445481c8860806f005401b84d30bb22004402826b078e163483f8ff117c2218201bc015006e165c00290370b6216cc2ef8d11244116ce004800d001638247b18c3c8b6343243a6826704ba488434c900c8b2f00dc8e444678cee1f1a0e9c5f7190502f633287c6806f005401b80bd03a6001481b90db1ec620520e9c037017a21847f89011226502f62ef8d3a806f005401b8005206e3e0c05e869916d6344439b84670bbe2e14401893f04ba2f3409fc4390cc102f600a8037000a40dc7c19215017a2014400874d07563dec2cb877f0b3a22e42d985b1027e4d1447081d3190a0df4690827f177a39fc41889dd137e278c25f87e6977b47544e88a61149e1f9e3f38fde83a700540029215027e1d341d585ab103e40dc6c18c29177a12f426c81d291c329f441888e094fb3ffc51241d383a6279c4f48f7319262f64388cbf91295074e4188a2513a223dc52792e5204e437c27140bd802a00dc002881f206e3e0c2e185df017a0eac7b2871103a523864ee87c31349207e2998e1f1c711c4690a871113ba279c4d289e9097e2b8c4a590071f851c4690a881f106228948ea8a61136e293c57185f512ba401c388481f9392461c803859a83a7485441e859d027e207c73f883113ba26947bb894b1ee63a140e9481f944a47545308a4f18d617d47428711a01e3fea09fc9c9103e3a148c340bd8bbe40dc86488e1226d00de00a8f2d1f0621849a3813f1a2202f401b8a7d066e35941a2c73f10010cde19b882f13ca3a7c4f1413f90c24d1c00a8f2d1f0617742ef91330e7e04fc3d980bd04ba0d14831870323ea1dac35384b6868b49049838a7d219e3e0465f8337105e276c4f3915313490cde51f8e9f147904fe43085dd0bbe44cc39f8f81231e00548648267209a0d1409f89db13ba279c4df833713c504fe00a88610bba177c899873f2192099c8268345027e17c4388882f142a298c51389b9199a274a388c3451f02463c5058a1d1392290451e8337897e427a09fc8610bba177c899873f2192099c1c585c3231e00543318ef11fe6100420f83371b9a136409f8711105e461a7c1c01517c23e0c43051339d7244cc7044f299e52261a79fc6a1187536be8898aa1081e420a42ad1e51a4104c600488551e7e002409884708b2f1a4c2fe8daf20c6165c0248ba6903f38e450e8a3d153a207a3bfc7f10fea1dfc8f051899ede27728c3ca1d135e47ac4f051758bfa1a4432d45538aa6253c2a5895491cb073c7f942e985d228fa1e3c4d302ce058c1e388e4a2bf0a4c6aa458d801216328aec0a925e544d63048d9ca25f06bc31d466f9426201456f83a90cdd446612082349acb2b7c9a38d650f2a20145de88008b93) (ReplayFast.packedGroup 6 0x4c626087ab05ea316201bc4c1006d00d601a82ad124d00d6005800d0012007c7ac8035126e00540028c0f229a1984736865f1a0e47dc3de871d0f2a2cec09842ad801a002c004802f10ee23743d583db05ea130415740378f560f6c17a85a309c500be005800d001210a400f8f59006a00bc1cd86a5170219d476282ad12260a9401b85f71d7619e42148f8b0e3a3ada489c00b001a002446e80350736001449386751d8a1a94017801f055a244c67185a30f4e130417a8c7092271a9438188d107ee120402c8bb091a318ec3e682bd0fe519d6005800d001200d41cd8005124e237433a859d0b46340c45b46758016003400488dd006a0e6c00289270982007c7ac86a516da0bd482188b70b1b1c0c3d784e307a618ec0c78c450fe50f162e28f88855f300c704401f8012002c006801f024e44e42c68f131c1231bc00a8f6321ca249c5c091a3098e244a093c55d11a1007e005800d0012237400f812706523bec49b8b191d8a163478980a316da0c3c1e291390cea001443c800b001a002446e8ebb1df624dc58c8ec5006a468c15792cd0d4a40842f58df48ceb3aec7628f130016003400488dd014600d477d893707362c5c43b82af23450f16005800d0012237400f858d1e263bec49b8b191d8a00d433a86991c321e5c70483c505ee0ec45fd859d1ef919d6005800d0012237433a80a30f5e0bd460b4675800a249c005800d001223742cf8e08803f3bec49b8b191d8a2db42c68f13001a002c00492d3003e455c431458d801a002c004832b024e00547b186d3124e2e047128e992346382446e91390aab171447442f58012002c00685330aaa2dec468913905ea3c4c33a858d006a00bc6db833106663b1475d8e090a7a468c358844f07a60fcc43b86750b1a15542998c9716d62e0217ac009001600342998b7b11a23ae2093c00d00160024093829705e92d163d482fb207519d633a91a316f614cc006800b001223445a24675a08a14cc2aa8b7b1c3e2e04006800b001240d443b85f30bf63aec77d8035163a44e433a8e090bce15044008f130e3a3a1c75b8f58a08b14cc5bd85551c3e2e042fd8ebb001a002c004903510ee3bec01a8b1d227245343928e090a823c4c74390449d7338242a0913896f7002c006800911ba2dec89c85351c112dee5bd858d0aaa38242a48b8d90f2468a5bdcb8d001a14cc004800b0aaa2dec3cc8675006a00bc77d89370eb636dc70485490a9a468c7898451162e2f6435584e106622e0475d887716da3d6476281c504de066c0f94db78a661f3c2aa4b8d8a662e342aa48d189962dea2aaceb911a2468c2aa8e0891a33ae4005800d001200d477d8e091b6e152c58e88dc8ceb14cc005800d001200d4017866511a22e048dc8eb90cd219d48db51b98a662d8e33287ca968b44e429e8e0891a31994299800b001a00245a287cb11a12d16004893700163bec00680350a6619945b18b450cbd46de96691a3089e0fcc46e854b1c11462e19788ba94e729cc52351598a06121c43d508d851e42327c5c61b2316450274ac52702d2337a69dc83113c5334669e8d3a9033334440c8a5499a3167c3d584c1192a3a3c55c8c591d1e20645024cb591763a541928cd082bb0cc41478cb51c9a05747c54d4b8d420a3c88691591a9541d62fe8e2f1bc341d432f4b038082114a019ca890836075434b85fd10b2444482c803305322d646f08b02a36b26f45158a191ece258a868d0d10a0146be19488709b6301240a8860b0c72121c1e08db100b546ae26783ed0a0a012431c48c5899621442f4879b18862dec1f6877f1189469e2638fd2a34b38bc20d8ecf0bfa1a4c5f2817b03fa40828c5c4b700b209e28c4c0550b7d461e40e89e28a2b1eec28a515395c62692232c46513c142be30485ab150601a48574e959d2a445619288baa1ff36740428fa89d2b1d9c2ce86991d2a435488a801511761f2c17c83311cbe14cc89d90ff135e25545168a1d098e2b8c2e18d10a1ff14cc00a87c50b4243fa89dc961148e26ec51c91379fe228a288ac59d21aa2aba7d9c6071f65442e4d6895313be0c148854fb3877e3eca885c53321ff30cc50d895313be25cc6dc8e5a9d2b3a547d38aaf268e442c2cf8a3b21b720744ef4fa78b3a005486a8f649d2b038474a801511763d9419884ab1d363a7274ac0e1147a282c4d7859d155e29249a38e9b207e1ef451689c914820a2447c4cd19d2a2abc5b585610a6603849a38699126233447d38a0b147a28b43d584c11e6d33464f189db13be33444ec4fa7a1fe207452a8a3b0bba3e9a539c9ed103a29ca79bca0b153a3d1c2714e9581c23a545578e9b85223df41bb87f3154e47940a28f369d2b3a5474d900723322abc9a388bb1c160be484e85b3143a2b8c4d745b3a13a382c8cc8ce70b66436a86fca1f0f56281a86dc9c515c6268a2d9d1990b66382c1fe8ae3103a26f284ec96312aa3ec640e894a9d3b461c4e44e959d2a12fa74dc699174a1a642754e89943e25c44f98e8904e1393e74e8015097d2ebe1ed91768edb107c891806f175d12fe3b684bf140d339e74d8ce7249d35366a687fc9b2b280c1ed8a529a9b17446ca43018bea09c61ed86852301038613891750e6e03840d48e730e062aba138c5fd0d3203840d4863705260c0413880130f9610d45828e5f2246107c5d7c7392281))) (q (q (ReplayFast.packedGroup 6 0x26145fd89aa846741bc71c8be1097e074c6908c791a49081e90a81d317c216e407a859d040e08cc5ec88f11c7248344418997131634cc4c7488397b223c49068333110634864ff8cb990622762441c7af1aa22ebc50f8d33149508ce90a8be10b7203d42ce82330c5e12247464405945a264c2608d208467081c90a81d317c216e407a859d097e46642d78233197225144a8894b103a34cc99a894d0d6e2f842dc80f5128a0a04483888312a2167425f85af0466466416791950f9a0be4202838b074a0e8c017848f15bb3c5c83844078fca47fa202cbe10b72241c441895d12a203d44a2859d097e16bc1199199059e46544028803094e1c742f3815524ce2db44ab8667156e101c2029027013e2b748254cb995c632e2119c9591f122882103c2cf17c21a8426e87cb06663bdc2b890491df608cc401880521921d2c2f38165040e21ae14e8ceb15e1081e2dc8f51037e181c20787990cbe21ac10385bb217a12e42f689419a7a1fca119c3a5074600bc3a58abb12822dc42518499046645b41038bd108993bee35087411a2e426c3028fed02d62cba77bd0491dd72dcc7628ed9874a0e8c0174ec596e6201486485e3005d3aee4188a0a83a72f842dc81d313b6282c50485c70b8a286450384ab1cd320c450941d38b862f842dc80f50b3a39a440082db100a09ac1d2802f0e962b7c3a38ebb097e46547628a2d1e7a264c4d78a3f14821ebc0e94ec5897e384c3d78bf91d8a254c2e289509d8b12fc5ec87e31c72386c27183db13ea17144f94ebb8c5e12244788e8d9d1a3ae626089df1d2b28b44188a349d1b360c6908bf9129620c44ae4e6997c216e407a8e0b1cd228ec52489a111e239944b14215842a1d9432e4e798f2a1e5c04b8e8c9cd32f842dc8e0b091218bc07a859d05fe13042e389931a431ebc27384e301462a743f18954891318bc29988891e8d0bfe86d8a2c815f02bc03242b185020bfa137cb09235a140c042c085056107ce25f8e391182348494141e3851e0c946cd806b02ce078479c40ff8f0e0a3c91c81e31b3603fc042927b204a161c1f6863683c717f45e1863509123fe20c8c68b03ce1a4c0c887c90aca15744aa803913c20c645bb8bfd031e01fc8e8419183c629247348693147e1a2c0f389e116ca26bc8e8830303223ada0f1c6930d161d6c4f0826f03c62d944d741e393c228fc0f382cf0f82071418182e924aa07cc14885ff1726063c26a84d71db201940f192169c9b08c48f64e47831a0d640de906a8bab09ec03585d49c33134426780650f2a12761f9849c9c1b056c0a941d98c1207646fc865c9c1314b474a85289c0b14046468e329beb18d431981b11b6f0fd402d45538aa63bda116c22d005d337e12781b4970f3cd466f46438f32190a029c6050e822e1c0294d078c0a11fc82d8d069aeb295451e85c7145d080632d82010cc534de8b3865b25c639e2684d1670cc6019c49f44d994e2289c6138a3680d3136c26c806480cf05ac684406580ca01a4033802e9a0f1b2432d48c98a0e141426585748e731cec39c802e8b6734dc70684bf0ff634e48cc8e0b0f120ff49a685b320fe23244f285f320ad23263fd8f771d2116ce3fd8e0b097e22ec17c85b311924272671c95112e227cc5038d35143d32e65fc898e986b17842f18415186a00ba542ce471509327e1918e4c98e300441584c6f8d4e417a622c17b03bd305e4ed854b13c12fd624381510b7d2e364f7801513bd104e1d383a9082600ba5c3cbf50dc500ce888803303aa2a2454c816705e6106c88946fd802a1bf436e86db20ca016482d46fd802a1bec37e905b20ca1b8a5c0c5e30bc200ba5bdc0290056327c4654b6d8bfe1be45afc7f10c66121c5d34b3b93fe25745ec897c962f0ea4017493787c2244c4b543e1854630a41b282a707c245bc2c7492793be25cc7db8a2e92270a8c4f1819b25f50f861f08a0c8b5316a450947898f12287a46ed23d1006129c40248b795a213cc8654877891213fa1d9c06f076521d61ed894c90c70a441bb835f1972015402c82450b762e1a3afc95b146643d44da40f58ebe03d442ac015181d1d7e1bb87f30fea122c17a8291001e1a5c562805b1aea021c7f4469780aa053c02840f586ee1fcc3fa848b05ea0a4407a824515a2016c42a814f02fa0142054c29106ee0cc47c882c5058e2f8405980a90cea090402d87f309161fd233ac29106ee4314802454f8aba105434f8cd5078b381422842f585220ddc3f987f5164a095c387814523ca06a465c42af9c620f2432f42ad93e625344f88f67134d04c64fc86e713f9049e341854e806b1be42ff8eea801b1a5c006402f801244ca00fc4c117f100362fe865e801707cc3af904a8013002c00680091f3a049c00f802f21ca468a00fc01f1eb244e4005800d001200bc8d18e0911ba04c42b680351e2504c60178b5f2345049e0178b8c806b3f448a68015078a249a017cc6f002a249c004800b001a00bc0939139098e007c7ac82f5006a4b3435287cb0ad6382478980378b8a2b8a01ac015124e3d8c5c080090016003401781272272100c263801f1eb217cc01a88751246326c78940359ec62e04004800b001a00bc09391390806007c7aa8f58805f002c006800911ba00d434c8005124e00bc43b8b81003e3d643e086b31d762db401b88b7026216747be890110c5) (ReplayFast.packedGroup 6 0x365c2b84b778bfa394c3e683351d0a41d48108419245921fe2fe8b8509aa4e142b08ecf082a1d2c22846d795c626a2012ca15004a48521a6c8051006499c04dc4a70bcd0096012809b0096466a04dc02501360a965b282a48137009404d82a5809630a204dc9db069a25bc4d48303141e1f5c3be877501ea2a3c4e14025854a009436b866e804b0a941a6896f141e00944f88679013628444d48e4b143212ac01e42a5800a28245038a0f004a0a944f8466fa4ba466c258c6a5180d00963ad834d000a283c2b685610d6201042588c0718524974381934b14321fc4808866f0fe641840a886010b76379425a80248963253c79e896e869b0d342588c28876f382c3fe434d90ca0d3490a8bd910f226a40028a09129e281c3bd8a0b233200da1a6d215141e0d343f1925d076e281c36bc4ab26990ede4a789f11ea626a21a6c6ad065e31cc1a6832f0d5a31cc4d480051a9e281c01f894f14123fc4505434d8d5a010c4988a0713e200145048a0f054b229c505409b9b6249748cd85a51b62497450b919b0136038498d409b92de36c492e83b7069a276c7fe89c3141e026c14792a88137283c4b78db1233617fc04d879b0dae36c492e83b7069a276c7fe89c3233621fc5c281a91f963fe458583251cd5026e4b78a0f000a36c492e83b7069a276c7fe89c3233617fc5858e6b064a34546758d9b012201941e182a501351b5e6d8919b0d561f346d8925d069a466c15e8e3719ad0fde345818f16ed0d366d8919b142e0edc5058ee90de20a9436b83f7069a4c2a36bcdb124ba0edc8cd8efd0362016c2ff81a91dd21bc41528f3b1e46038450781af07ce019405682c705f20c943eb88790dad3cf63eb89a906121b5e3be87750dad3cee148829520da0f040324f238662441277ecdb123363ba471bc5ff0de238da774ccd71b630edc6228c291bd61fcc37992149b2f282c3bd869f1d1e207c7428c07140e253c01b89a8988b17fc37c8b250fe2054402d824d1b623bf25b6c6050d26304449286f901ea42f431987f724ae007c77443b7988a0edc6148b6d006b1bfc3f88af9090e00d25b6c6ad16d90ede1db896f0963282c4ed87671cd10ede25889a9188a276c07a89c3076e2c2c50744b1988a1bfc07a84b1076e016402b8d97269a000c6b587f115f2301c884877f0e621af26cbd009242912c61db84b10f2a17fc6148d97116a2cca6cbcc45096217fc61480f513860edc50789a913b62c2c4b7832f1a9e2f6493644b1988a015c02c84b118521bfc07a8f23188a015c02c84b1185222d41db8c4500ae01642588c291b2e276c07a89c3141e25bc9548325171215b403f4d9781ea270c50786b72556365c07a86ff1e472be49c04d978d6e0c94743807e89631aac2584c45a3361bec2ff8c4507e21aac3194c45a336285c6228d970d4a4c6a622d19b24ba06a44f885ff0df63bb44b783b7141e1de4622871d1f4a1b6c2318065052a1e6c5c28091140e2c642018f55135134fe3bc8a9a988b466c92e81a9076e283c2ff86fb1dda25bc4f886790ef234fc2318065052a31143cd4d3f8352283c2ff8eed12de19e43bc9381188631165c28a9b140d0ede3028f2324ba466c37d86931dda18cc31a83f108f60fac0d480651a7e4e0493984050e8600bc71883b718893c8e57c86ff0c0a1b6c3a0934c9e2f0a7c0324b75883e448c5ba4f13802618247184c9d83f2394a558c8590cbe38c49168c9c90871eac30c40478cda011c4218ab09df72e1459443b380da0eca542c6b515093bde148835e9d771cc43798aae9b73131c2608a291cbe285a629c7950dba12843704c0f8f2a1354269847f8dba1b8c23f846e977b34d45054b8589ae13540324b379002200c693816b005d28ae7a388792331241e28685130b8a36e2470c4870a0521761ce8ff48fab42f42da8f7c8b7315ac19880b7022116be72791b5170a382a2c6c58d0bf628622c6c4df18a6137c2c685af000a303c6be8bbc8b5f137c6a7858d1342292451d859f17b24cd22c6c6b7065e353c51584dd17b2111c3ea8963137a14cc2b38e4f000a2382262cced141512268428b96880b0a7c82041d39a9e010a0e8cbf912b9047e4ff8cff149d026e75d8a12803f2f842dc80f50b3a074c0e88207080a007c2d7833317b21374460401f880a2f842ce85b901ea074c0e882070d664024244801f17c216e407a884b0136286c4c78e6512a1026e5f085b901ea026c052c9451fe2264204dc7c317c216e407a80d3233212fc2ce833f0f5e0a047c48b3712a6241c45f881d266a1f2c2b88ef712b616344ab84c50b9a1f943d784e307ba139c0528f232456047c153809b10b93bde37987310fe61da425a90bc909727744d28f89129512267de81d0880b2f842ce85b901ea074c0e88207097e40244d4884b06662f6426e9282840f12ac9a686b30f9614cc25588f10c5e101410382339312277c732894a840f126c748881d1cca28ea0e8cbe10b7203d42ce9215040e08cc478848903a20ca400fc9ad130a007c4a341d1891208cc103904903a23a364db8883906226920e8c1d1110534ce79d895691070b6c86081ea89132f842dc8233242a122431780f50b3a1012119c207242a074c11989af143a111c19489f709ba23a451f4233840e48545f085b901ea167444182330d4213743e583330ae1220e5ec8447128e)) (q (ReplayFast.packedGroup 6 0x42f412487730ed6361c2138567203610e4605801501f639b439c873b0b563b6c095487582a201642da84831762007c3b38380887b1a94381843d0f9a1fc43f981510492016c243848317da082c5d846d78dae281a3d7c9a1128a26444c78c05130910f638186a50ee61f2c3f887f30fde0544213805b087a09345f6425f9906097c31a46758ac21a7c20a8a9f094e38220a0c29106ee37541af8087028219d23d5c97d0f4325d4418896a8cef01940178de907ce4b8a316c975105e25aa279c875129d095601284f30fed04b66f0865a804b00940968254878f106c8b9412d8eb62182012c12d004a1eac1e346239aca1fd22d7ce1b0f11165e1bf8940878f278c1e38a3c88a336ac6b584339a4600ba1e3c83104a904b601287af025a4db412a42b7931e384c2e58015134100d601a8c448497262440e8992825b04b412a875b244106462fe832f035e0f1c10d824b086504b609682b7192a0642059c0b31d810ade603812d12620adc3e64433835e3e321e2c3c508a214a4297806d21110ade19780f504aa1dfc21985fd056d10ce09681910f96158415c8b8508660acc3cd4433825a06443e58561057214cc19780f504aa1d6c582863707a60efc83a887305d220c4690894b086625aa1c7c77f01ea0e3c40042b98026180c9c241918322180c14981a91b2e0dfc12b80030c71064634986ad01ea09540c883250efe0ade73f937705720ba20c8c12d0d261ab43558255056e17fc30f8e7f26ee0ae44fb819112e90ae64188208856f04b45c2879b052a019414a82b70b2e0ae489687f48b2f0b342cb837f04ae1fc215bc62d056e1fca2cbc2cd1bd601241f58638825b04b43fd8ef904a904b60968a1d0ec20952096c12d0d26301c0968693174a3cfc40f8bc901ea07c483a840108ca1dd43bd890683e333ac2f4412d81ea09543ad81f10efe04b41a688dd0b27343c40082a582d6179a096ca49025a1f8c2d741f190ca07c41478325000a09543ba877f180e1994355861f1a2a33ac6cd80c5054a165c66c85931465165e3bc87750f164a522c9c7790eea33649958a30854b1dd44fb8cd913e9095612a82a5148515365b2937a854b00943d3825514d61eac52787af13361e8453482a50b2628d42e2854d192a28922c9c5c301ea005400291bb0bfa1a4c6aa84d322be165c5f88295153e22e469b92570b2515362e180f50b8e17145368a2510021dfc2d2838f900a09ac020838f064a23747a087530bfa1a4c43f85e919ee19da1c7c26b264e1f345c2869324ce19bc1d542a5854a00943d58255149e1ebc4cd87a114d21e9c535838f0d26153499386ab0d5a296407a89d10f9e15c45c286230cdf187c68a46238eea4aea2a6c6ad0d26296407a89d10eea0c9495d438f804a09543d38a6b0f5e266c3d08a6901ea27443ba838f14b21f34192832f25750e3e01282550f4229a43e680250f56095452785fd0f4229a4152838f008625742a687af13361dec192832f136e2b8c512862310fe17a467b916720e9188e77f8a6c871f095401287a114d21ebc4cd82a512ba15343bd87cb180e15844db8ae314490a9601287af04aa266c3d08a6906621eac5278c951e0228944ff8ba50d26407a12ac0250f561e841c78a51233630a451e82a50d6221e486f862304aa255a311c7ab0f42294460389b1268e3fc451742a5804a1eac8cd87a114a228f415284ab230e2952152c0250f561e84528919b18520a9451e89f90a924d1c2b88e1b066222ec96542a5804a1eac8cd8c290f4229441528b6b149603d44e5876725710e3e1c7866f1cd600943d38a470c4649743d08a6f01c2001451c86d310f2223689b89608cdf00943d3925d0f4212c45374623804a1e9c501925d0f4229bc0708a5d0d4a1df43bc87750cde39ac5d28961008623644c08f57061228a4539858515ce349c1c5853b970220121c7c0250f421ebc311899d071e38d4446438f804a1e843d7899d071e2f4c43c8c472012261401287af128a263c29d877b1326384c5714c478e0600943d087af133a1a946238bed0c66180c7374c4797a60fc401287af0f4226741c7870318171fc471f87f297a700943d787a1111a2672468c6030365223638187f30fe21a944468379217a007c605488d8e061fc40a886a518560e045d3824d0c022f4c5f6425f84be091c13c46238e06188c352800311a1188e38180250f4237943118a5b0bfa311a311c88d03621c0c636862319ad31b631e80250f4222340d481af12fe37944f58a450e0618cc2ef86a7146e280417a89d324be152468a8b85144e17146364de58e06000a446c703000622326d8c293052a0192446c7031ce600943d08bed0c76223431c8a5b0cca1aa43538a630c0642844bf8a011b6229c43948d3f184a289c0de81c5137202740718577230536c64bf8a5b13d61c0c3f887f305ea2e5c6f589d309062c2c4dc901103c209e4848876f0e7a00ba6cbc7f30fea095c31691e4964b02cc5924cd78fe61fc46f58487090618ec0d78bb098e73adc4b74b2586460b1a547c77d0eea2a3a3bfc2f50df23de4592800302a21dfa056c0ad00c9165e3878596804b308c50a802523f6284c639925d01c2466a639c02523f6284c50a88bb16d61a646398c290bfa1c0c641825f0c6a091c105827898e7285401291fb14262dac34c8767174a4d1c65a8a090956) (ReplayFast.packedGroup 6 0x3e0409587f517e61c24379843d002a12ac46e89cf068a040c0c490e50e6e32fc8ca820f097a081c2d74649930e27144e58eef139916be8ca8985136209fe3d68792841f14146488c1d15b5081e4e78f810f2604243d685ae8213263c4c98e1315c62512081c7fb0956393c06fc01511ba10f41a281890e6e32fc8ca8f81139e21d203ec12b0e162b4406f876500fa12ac4018801031209742f38279003e402446e407d82561c2c56888b9087a081c081801f20121f2c03e8fbd0a6611ca081c43d02561bcc38588b9040e2b4406f80490212040c03e820f18aa32fc25f827f1476299c3f2887484ff32fc25f906310e9083e13f8c6b1f01040e081810982561c2c45c820715a212fc06f8765154e053c0a2859d11762dac65a881f04f2096c79786610f2a1e5c30390af0802025c08480c51552144c10745b39d562652107c98f140e35dc50e420780fa04ac3858ad11172167410387cb0aca01f43e680df02561c2c13c833500de01ac12e81031d7a2a0c79740df82561c2c56888b9087a16743e687cb0a6601f406f8fbd003e0ca4107820708e5162621e802505fe171c5058a9d1e1111ce25f8e0b0f5e16cc8da420f82561bcc38588b915a210f406f801f139e01f43e683291f0200943fd84ab05ca393c1a281890e6e32fc8ca87928313200c0b5880081bf01f43e585330f9a10f409580df041e12ac17281890da611cc1a2c02f0bce0d12239c70b15a21fec37982f9154e051402486e5066a2de41d488051006170c3b1931908760a7e4ca829f139510ee1ec8899130d0f660208e4f004a4cfc14f899912ca19b455b8401106a376214fc283126d062610782e50956037c03e87cb0a661f34095870b15a21bcc0248aa70dca15c4195861b0e7e00bc255843d15a210ec45c8189141e4cf45064189a32a1fec72780250b3a062440283a5053e138c2c48e1a8313170c0b58189053d0b966c48ade853f46547448c1311d24c620c4c14509ca0d6c0c48234841f04ac379843d01be01f43e585330e162b4445c859d0dca040c8cb820f07b2067c2b284bf1c16329421d8c5f20c60b94140829f072a1922172c9b31abe26ba14fccbf004a1ff440b84e307b62f8a107c7cb0f9a15b419a410382561bcc21e807d0f961c2c5688aa7028a22e4024859d0dca38540818561093604fc107840912e2250c4ba8bfb12dd083e5078a3f12b22fec51041038206476466e410382061e44539813f041e2f4c239935f13f5083e5208a2d11f2282a081ccdd02060a5c1ad838b027e083c4c9897513ee2ef44aa420f853e171c107429f946227d447a8a08841f083c50787df1421083e24d881d129625ac69a89d8827f34cc506410396ea4d6c24d829f2699037e03e87cb0f9a04ac55381450e162b4421e86f30092040c70a8bc9041e01e406f8561095633749ad935117a6126c14189c31a6a252206fc20f0f0a09fc09586f30e1622e40248aa7028a1f340818bc9139e385403e843d03761f2c0a7814b15a21c242b88bb91c16179421a813f05ca103c21c8771179a1ce432c8657046e037c0b6413f8ae20e2c170813f0e3a1ff221ac9d705062682107c12b0de61c2c0248aa7028a1f340818bc91c2a01f43e5814f02962b4445c843d0b3a1c241078571086a2ee680887371a222ee40178b8382d6200a21ac571097e273c0dd8e0b0bca4d6c5548b8305ca103c21c84350ee22f3439c86570cb208dc0b68daf01bf0634018c0df00610b9663d8bed1bde19846e58795215e0b9404b4bed8ec61ce4841816d202e0b9432f4b83804a0e2c170813f0e3a2e0a554caa914921eec50e4aa99c2e2aa43dd8d7897071ff45c1413f827e1dc2107c70b15a210f4379859d0dca12ac1074bc9852e0d6c1cf835f1a820b8439c818b0cb9083e2b0820f16ea4d448c38473841e2f4c2398bc897a720744b54bc99792126a239c78d0bea11cc5084bc98d0a009465e4b75932625d451e89e110df3edc4e4410380fa1f340958aa7029605143858ad1117210f4379859d02060cd2239c29f13322594180898a853f0a7c5fc8942853f2fe44ad83011299083e1078a1882071f2c29987cd0aca3a14081886f0f2e1e6423991a1053e04b403284190c361c7439b87391c1635242f2816d0716329483187fc90df21bc00986070f360f24096486f96ea21bc3ca860902120192437c79b19d604b2239c79722862dd4718865b04d2013203ec7cb0a661f3417c812b0e162b4445c843d0de601242ce8aa70e121b9419280f50ece2e9443787fb09562374727857100fa11cc3cb879905260a540328bc91f662af24e7d0e9139e1fa45194bc9a32a09fc01282e9111e3f1c8bb890707a610041e8486f996a47dc65f886f0ac22f244a0827f23ca063c5e989d7051226f25e9c3d9197e009430a9358979329cc62f84c105fd29ce6308a189283465c65f91f710eb00943c9486fa32e009425f807d0d2f09fc3c9407da3ca1a5c0c0807c8fbf1f7c91a4773903a28fa39dc9e7103a290226dc86f0ae10a8651085d1146104ae4a087f10fe605443e687cb10ea016c6f590bd04921dcc3b58d870e3a109c2b0856d0ace10e4605801501f639b439d865f02560a843cd8ea1007630c419a42a185ba0614150412b802a47dc0078ee709b604ac0ef8ce71a92170c3fe858c92831fc43f981510f2a1f2c43a805b1bd6)))) (q (q (ReplayFast.packedGroup 6 0x15745b28fff1e5603141e987cf05f212ac359843d08e228144f7898312c6397452444718ef6126c238881d13c625ac69889e488e325d451e8d31147d10ee86990b9029201f4359843d0496131c51789731322271c7db89de87fb42e425e814900fa1ac435980450d3210f41fe843507b23604263809f145e27d44b989ad1462142c7da44358ad601f421e8c950f9e027c2e18b0919e203f428085030b6a3c621fec07d0d621a6421e86b32172052417283d921a640da1eec5290a5a403c0b490790a050f664ee89ab12e2288458589c485cb1e3426389f512e626b47ab8a30832f443c50c409f80fa1a64359843d013e12ac8cb8197132a25dc4d889e31496242452a419780fa1a6404f84ab032e08564f28a5f00fa1a643b9419780fa1acc34c86b1013e12ac10a91970936065c4b589a5038a0bf471689bf192e42e487e4197813e12ac24d807d0d661a64358821505ca26f40cb807d0d6605244d68f7d217226bc2ce88b3073313041b6c3db0a9234aa172c07d0d663d1434c809f0956465c358843d05ca2b4c85c85dd0dd90b96140839515ce01f4359881d12e908564c5896d13b2269c4fd8a0502130a0417e8c4c813f01f435886990d66465404f90b91826027c85c807d0d321acc21e829f013e42e403e86b3042a027c85c807d0d321acc21e9319013e42e403e86b30212065e4d2898512ce3edc4d1410980fa1acc0a4809f2172100c2f98f5512e625a44b284c71bb9027e03e869902921ac425f928300fa1ac40a48025021203c434c86b3087a0b9446b889513f2262c4b6891b13b2269c4fd828105fa011e64b83dd0336065c1b682ab013e011a172c07d0d6238e434c843d25a20b947be859d00fa1ac471c8149004a2eba172c07d0d321ac4359843d177e040c107829f263223a42b789dc853f367c4e5424b842a287a107c47313f1040e0818a0c829301f434c91930009042603e86b3066a1f3c03e86b10ae201f429986b10d321acc332843d0f8a42e410788dd068a062438e8731021230cc50d897312a626b47ca8a30821332fc19a81091eba26ac54d89a6821332fc82e89cf029204244e284c70c9104266ed84c720263edc084420f8a66083c6b48149053e0b944f789e104962772172cd69053e0ff42638ae31d210a7e7f389a48497131c5718fb0841f442c5164149943e26c44ab8cc7145d04ae65a812b19ce05244eb89bd130633ec52f4149a0fe4d242608289128104ae51d897312a6271c4d683991461040e4c689db041e25ba07dc9910982263206fcce3131d01f621e807d1efa43543fa836301f61f343e582f90206037c2b6812b02921fec9ad824b130e270c7a6902b1291092e24d916f269905264c4896b137e0a0c489412b81f601f486a87cd02561fd43e580df0ada0cd42b081030a660be41b18f7d0e161bcc372843d02920054808827905ca2ee41a2818907521d8c40285c3053e092c4a589e11312276c73289de8497092c21d89cc8497092c1ec89968293268421a882c81bf040c3e587cd01f604ac03e90d51efa1bcc21e814908e215941958e4f01be14864d08a5513ae27bc7db898288e315c421e84ab1121052603e90d501f604ac379843d02061fec7be86e526b611c40a48473931627044b68fb713b111c62fa873a829300940a48fd52695092e14183e0841f3edc4e141038f9a03ec03e87f506c643547be843d041e040a10ac98f042a25c2081c0fb00fa43543e6812b0f9615ac19a82cf0ace15748c982f90e161bcc372843d020628bc70d8a1f14aa368c4fc84c7202209e41728f8b0e6e3f4c5254103a326092c081894312e625d44c1896d12e21714263901104f20b947c587371fa625e2081d19321aa040c4d08991131e264c709894513164044263827905ca3e2c39b8fd3132d040e3fa83631efa1eb40cd8b6702061852125c5f1197e17d453390110e6e344479a8f8a841f0be40a4824b041e4d6210ac9c51f6e2772107c19b0f5a083c5b389be841f2074437414997a625d2081c9690d0a270207dd009025601f43fa8bf321aa3df4384843d029212f407d85fb041d03ee0a484bd02562a9c03e87f51efa402408186f30f9614cc7de90d502861c2421e80fb08e629cc43c82150b1215ec17f4215842a01f47be90d502562a9c3fa90091f7a1f3417c810319ce05243798709028612f407d8a7320fe10f43e5853308e61e0c8fb8f8117e60b5416980c5037a1ff4238871d1cf2197210acfbd087a1f2c299807d1efa04ac55387f52012435408186f30e12050c0a484bd01f611cc43c80430f9a0be46738a7320fe1e0c8fb8f8117e61c2c2e1851f0a420854238ca730f061ff439d8729269a13045184215807606e410a87970c0e025e04b8064875b3b6c2d542159752085207dc0fb0b32165424f84710c0e2b6a0a4c07d1efa40240818fbd0f9643547c081490ac2159c2c68d5d103a24720a4c12b00fa1fd47be900902061bcc8fb8fbd21aa3e041b1843d029216bc83f87bd075a16cc76385f513ce256c78e8a108b5f20b44d043ad804a4c5a103d07f137905260958aa700fa1fd47be900902060eb437991f70f9614cc7de90d51f0205240a18bf30e1210f48c9900d041e1ebc70585e50f2a133c268878900ca03ac3d6816d0b5e32fc10345af957640b2103cd490f25040e3e585331f7a01f486a8f7d2012) (q (ReplayFast.packedGroup 6 0x1acc21e81030aba132c3e78fff1e560b7c21d41979f6e27820a4c109095604ac85c934c821304ac0a4807d0d621a6408490b9141627c45048a0f114e281a084c14900fa1a640848197138e27344e288a71391065e04f812b00fa1ac4359843d032e040c5b2857105fe4d320cbc14900fa1acc21e90d3032e249c4c84197a1a601f434c86b3087a4b1421e807d0d660ff408490d30496027c7128197042a0d1456f85c318f214cc2a2820e842b100c1d488050b862adc7e9853d12a9065e21e807d0d660424869824b013e38940cb8520841f255c4a18e271f6e25120cbcd8b0a7a15144aa4109825601f435886b3087a27c4869820e813f01f435886b3008a10f40cb829f21720a846c0820f053e01f4359843d217208547c7829f00fa1acc21e86b1008a065c1508d81013e170c34c90b9042a05241ec8f9f0e3a200429085d102110a7e10a8197025601f435886b3087a28344f8896f1352276c2f98f57140e12ac64a8cad14310856095807d0d32283c85c86b113f610f40cb86b3008a0a846c08215053d0a860cb84cb08690856095807d0d32283c0cb81490d621acc022843d1b020a8404f4197832e01f434c82150256434c5074197842a434c0cb427f8aba0f720cbc21501ea04ac03e86b10d6610f450689f112de26a44a789c30fae17cc3e083091eae2d7450384ab032d0856095807d0d621a643598665042a09fc85c89f112de283c4a7898d0b1e1f5c1898cba84ff04ac0a4807d0d621a6421e827f13f6283c81b809f05420a7e2628a5e84ff3e0410a812b07fa05242f9827f004a28244d48d45138509fe10a85f31f020ff40a4807d0d621a6421e9037232a0a7c4d689a3130a1fa413f429f80fa1a64358843d206e46541fe86b3053e25b44b88c8f12850a7e03e86990d6210f481b91951f02071414f89f3131618744a6429f80fa1ac434c843d206e08542f9829f1eae263a14fc07d0d321ac421e9037042a17cc359866503360bf414f89491f6e417214fc1c519750856095807d0d621a64359843d12ee27e45258a0d1362255c81b8f95143d04fe54d8a1c8257137c01283fd00fa1a64359843d025604fc10a82ad08e613147d38a2b053d11ce095901108e6201456f8b1688e704ac10a813f0956137c1fe807d0d621a64359843d0b8615c45b2847301bd0ab610a813f025612ac26f807d0d621a64359843d1d3628ac2b880df0f9e0cd416d85c315e5085609584ab00fa1acc21e82ad1d36085404f85c30a6f201456f83a506890ab609f812b0956137c1fe807d0d321acc21e82ad0b1214da2c6c7f31856302a29bc537049516260a4807d0d3210f42f88cbf207e1bcc3988e450db514de2bd85890e3a20042e185368b13199454d457b932e292c4f28979139a0c3468f44c5895601f434c86b30cca10f404f85c310022e7438e8cbf04962a6c98c42ad827e04ac25584df004a0ff403e86b10d321acc21e8fa705fe38e414fcc59053d04fe09584ab09be01f435886990d6610f44b689d913f627cc3df813f055a270410782ff1202269a17fcb9921aa0cc4255814900fa1acc1479011220609e460584830ede1cf41a28fa1112d0ab603e86b1095627cc0a489f50d6610f474d89f70b8a027c10ac2db06560a5c1d082f102d2441a09fc07d0d6210f409584ab029227d435984df129a04fc74d89f71cca262a09fc07d0d6227cc0a489f507fa1acc21e820f13ee15c42e28b65055904ae03e86b102564d4c502412b829204ac17f8a3a8257137c09f807d0d321acc21e85890af604ac1928b65051e01fc5f78fa9030205ec58c851d0f3504ae09f80f519ce162403e86990d6604ac4f7898314be275c4de8dc919f504ae2c4813f01ea01f434c86b3025625ac4d289e51cea26fa095c13f01ea052426f8589145601f410a83fd0d6610f46e4812b1ef2167440e84c48af708540a4807d0d3215ea2c4c13f042a052403e8699192a15ee705920b0937137c0128588842b10f44f18a55087a4d5a09fc4df029210f410a857b1d3204fc10a857b1d32052403e86990d66163424d8973132234d44a9458d932e25e469a8958893701f41fe86b309be08542bd8e9907b6009424d89651f86250a24dc4df004a126c4c985898b3e33fa2bdc4df029201f435886990d66199421e85890af6268452a898314be17740cd85f31085162626f8025145e25cc5188ebf132115ee03e869909be0ff40a486b1087a15ec7be8e391c16167496584df1c72009462c457b80fa1a641fe86b3087a092c2e8935b0a6e265c4f289791f6e2732239c53715d5085603e8699042a01f4359843d08e6278c4b5898909370f6c64b4473887a01f435986990292042404f8d75029211cc85989bc88e711cc4d085c7132511ce03e86b307b610f423989830b8e25d2239c2810e6607145cf86ec821325cc4d68a311476277c084899087fb052403e86990d661e441fe84bf095629cc239856f093615ec26089ad038a3f3c4ef449b80fa1a640a483fd0d62142c21e849b0d6612fc25586651d32162407d832500fe063c749934c8b1305241fe807d0d62142c21e849b0d6611cc3c6866503362c3c2bdc14907fa12fc255934b14e515be51884c1141d142e4fa84c113e1126e51784c1141911ce4b984c112dd11c64a784c112a510ee561879b185630721fec43b00fa1a6435883fd1c4a) (ReplayFast.packedGroup 6 0x178c0178d6b105229ac0468fb713a10bfe0118a6905fe159c33a42ff804629a434f80151426195c53e86750ada290c60382fe8ceb008c70f8a688c93008c53487bd0c921f4c4db4657804629a42b087cb0c5e1aac4be8a4f1426008c5348657144a29f43df8a590d3e301c4cd8be712ba19661958d628caf008c53485611d1e29643e087cf136e0c941958cb1133519260118a690f721eec3de8a59144a26dc34f8641882a04046188b850b65187608a856b0bf702dc53a45dd8ace1f3a1c9c393145117562ae8f488ba31e5c697855483731a8419481b881a7034c4a38985061e26922e3c56b0b830ccc7f045b38cea2dba123c6a10652353c895804303733ccc5ee8247037116be32e82030ee116ae29c8595802a46c2244c37d0f921222095c2930255163e50c8a671e1629b22c4c3291fc115ee4c98a3d172226ba2b7c07d20911556303860900c914e603e80152091148642a8c66886b10d400a885523ed13ce41889de88bf0ccc26e443588be10d2269c80516e214e4255c3a5005d10d66f1843514c9117e03e84ab08be39fa264c5551445117e4e787e513be01f422f44c5a1762b443878f7e811b0a5c1d082db1006129c933875321260994600836106f6023409944738f8201f44f4899b12fa29843998281038a392c2fb8a6d15ce328432042e393120a04189414982922e143cc832b05c61704022445980fa290a189cb4713cd00d63e580350d790b8e2b284cb09ae0cac7d142a1904e2dac52142238d5a088a0a4c2a102924122150c149049701f45574233957200945fc84e309e6255a10cc36121460d62106c7990f2a3bc2103c2071296435c4a24207840e0c4c187896a840f262418c896482932e1426984cb041a116403e820708ba0e8422885e10b1a200425282190496052490a8d83054208ca125c2e30a5d08ce4f08955139201e48ab421999a220f2103c4cb0496134c22c807d043212f45c2820d242a360c10380810466377c00f8dab0fe21b942628cbf1a4211cc418894b1986277a239ca4f1e0e2ad2119c07d242a08642c686e5098a34841198831149e3c1c23944c593ee290c51e867108e717cc55a420788b201f46c184cb0496134c10c84bd041a0cd43e787cd0a321af4400823d08e6052438e923d040e117e22f88310955081e01283fd106226dc1408206895728d43f28a6088e701f4125820d047a3f5c6878519100108ce11989e088b312f45c284d3099608349108d4708ba377c23986b30f9a0be41c78f65007a3e0422c8961133e2fe45234459a15a20a422c8f2888e73e0419a87cd0d4a2d4c9bc90ad16ae3ca46e4882908b3318c4c9443d8af6283a21dc7cb1fb21f3a21ac7e5147110164ed871113c1083610685e1100908361068804871f276c4a58c77131108361c78b850f321e5428c85e3005e200c3e587cf1bf2083419a43fd935e2334520438f89ae135440285e30bc22ffc94642b18e8e1d24017424b84963b12156c45d083a30e2125cb8516e6117401d83350f9e146401d83350f9a1a4c83b8eeb1a222dd4269803b09960cd43e686931f02202c1da824b04f720f4668858c849720945a9403b970a1a84264803a840f21cc125827b0bee081a13dc7c11d6e2bfc4a18e6512e5029e0538a0e849700945088a0f168e26a211ec08118fe08563bf803481031ab448882150102135400980111a9e158420683290a5214b40b48aec810340e403e921500fa40e404780051d721ab4488903900fa023c00282150c02010c11e838f20721ab4488808f042a1804021823d1e8e1354012895513c2264c051830f09d20f4c31b818f13260ac404089af152201e211ec6ad11b20cbc8464219941e15bc053421584320852111c60322a908661568218842b023c43281d30432085481c80050d5a2444317823d0f9a07f4582860303ca4cec111423d943228ec4b18a731986268210cc8650d5a40e4047891103a6083c11e4215a072023c3568911042a08640e9824b047b3e0448e4219922201f41948d4f0086086413d825d047a4164032424b8d5a244404781d3049640e403e8005071d034e069928b13110e3e119883105ff28d44ae82df9cca266a156c07d1dfd074e356891111b20cbc0e9424ba07201f490a4215a072083e00f90ba840f256c5198e651331029e4ac8a31147e330c4cb408fa07217f40478405014e01947cc81cf163d029e0478eeb01ea40e4356801f0bfa244403e801309aa106c6e586751522197c71180a70bfa2db437c83eb17b621f424640a7841e1d5403688ec811f17f43568911207201f4053865f1c5e388c544803b037a2e1433a80431822064410a820f1f0214c456d806522d6023c88d8d55040d029e12586ad083a17f467e8911082a010c03e85d5065240e420d8b05035e3e0448e807d20721ab448884150bfa106c58281af049633f490a90491b061f2c00a80a70bc60524150c831053f28d4732895c8497105481c85fd0d5a106c58281fd09b9081e10380d3173e30f210ac07d041e14a403e81492091083e8608cce829327842b2894b0aba276c00a89df029239944c4414980fa15942d2838e82570a3c14a91670259042622c8848820718147f687411a2e05ac2f388dd185a128c61c409f928a3f4c4c7407d813e04ac08484ab00fa2d942ae934c80fb052404f81091d3204ac03e86b10d32))) (q (q (ReplayFast.packedGroup 6 0x28f43758a408617386c63c416186160a52008c01102c2003a008d29d02c20042476cccb05dd23461958d7c848f352c1234033865200ca081d0770205233624f82a49173171c80380ee91670c9414782ef1632059c82a4899864a0a3c0ed8898915b0a3c895879b0c0e019244cc2ef1632059c06048979ba60192448c70704bd21f60bd81b290df36c43cd44e989be009427440cb8386032a388c5650e2121460718f2a89730fcc89f84b916fe18ec02c88d08ceb423497987870b9f180403245138cea43847bc442f937e21444e440cb8a8a100c26387bf0a26173c065842e90a320a4418885113a921766d882ca878b15845ad80410d3e10545c483c490ab37ec0d4813290a301f44e841218c0e182493d40318062048404b48358aba179a327c64f03b6207e099879a90331f0456e409f813e265a388c4e10e211f9e26f88188f1b1eb465e408d802a02320f9c02503e51d3e00a87e68017199c00546778f520a9a32ac07d069914562e585148bd3009479b45cd816248622e4c4df1455161e03c891c8aef36c499144d789aa1e32029c74100a5088e009822289a314d42e4445d8f86173220bc81f14ed0b160948f50853701a49314219851e2c920ebcb850ca9073614b885c82e70a3c64f415d899e3ac209ccaa1016104ce267813881630a64099406581620192091c12300c904860908064825304a403240e381c60192055c0ab00c904be09780648127024c032408981120192045c08b00c904e62688064810f021c032413385360192048c09100c9020e04180648023004409940e9802204e2007c00f0265039e007813881cb003c07340c1801e03a204ec28f018202742f185e1127e0bc43a785871a290276147809d02ba0bc40728cc1100d05761d4893e813b0274993828f018201b4037815d08223b5c8a48677159206bc0f0415d80de0274993828f0182057481282ed035e45840f0415d813a01b4993828f018214ac6d68d9b1aa215da04ec28f0182327c06e809d07520e9c20b90c11b5a17a40f0915d00c903063ca87990996135c5c284d504320bcc17881d7039a4c4422e90c10182190c087804502ba21ba087c4110ac614ba060cb850f32086417982f108ba0b141d484d7039a132c41a80c102e62144085810f0ac60112428c01510a228dc50a899d148a39944af48519a8e1b02162c79904320bc426b82f3170a075c860845d09aa4c4442a82c510a121be5828d47218d21563cc821905e62e140eb90c105e2117426b84d526220534164885195be218441acc890291086610c80dd17fe20145c2883508b921264c48843905e264a41acadf0d81086628e8b8509960374993883501ca009426a84d70f32257c50a899d0432274c48a89ea8433005416783a11b52086241acd19029120b651c8a470b8a28a240bc4ed0f951f7e3388c8a8fa700d44ae47af93be13044ed479195723d1c505478d9c0e14a23c4cb81123e0022075cabf01d51e1605a856b02191e0e6e4894b12d60c244d2477f935e25545718a1c8ee72c2c4ee47658df21bc4910475590a2373c0324745937637cc514473b829e042a22cc74508b1049609280648e532e4c239c29d1e2d11660178743165d056e28485c502b646ea14ac0230d062cc2029c6051a26014a0c3c79705e6061c6cd40478b6e095a01ac45914b2011c4ff8295000a28d401a85330aca1ca201ac8a1052a11640238a590f96307c4448b9b0cca26dc01a84728e5328942018c7514851c4606e832b008a2fbc0ae91d68b73229c51242959c4a11642b58047124648844db8a590f824dec2628b4082b7005451a411586623f7a077c0b7066215ac0228115196e16e40ad8711192a03bc6c0829507ea3d847c282c88e2316e4198856b196e056c552911701dd15362b587d081533c3c62d8c910db5011e9148a6b13d210a422c8a5901e224d447b88ad0152266c388802514262f6459d8e871e8a26dc1408e35008e293a054c459015209bc2b68bd90a991c467128e35149e0a8c137842908b2296407889b717b22cec9bd866d08e61c2e33a837909862b443f846758fea16dc56241e983361eb40f4445993d21164536881d1485116633a922914d6117c74280450e121c2c52789e912fa005451a87110dca1fcc1b18459136e3b544cd8b9b1ba2290a22cd22914d61fcc33a8709149e005451a8a250656389470a845918163cb461581eb0742194c4014711a45229ac33a8709149e005451a8711183e374422c47118cea117c74280450e121c2c5e08a4f13fe25f41168a610bea32f44cd8d811faa284a116c6050e823fb468b810303120e8c11685e7093e2c02385ca4f004a1eb47128d8113351c263498e15164e1f8c34985fd1c6a15ac5d286ed96ee38f455846758c921a844be8693149e15948248eeb17364b044e846498aca1f2a06bc0d7225115562aa864d01ae14b2270c32b01ba13843cc8bad1709138619585651cae2a2c20e864902d619d43cb84e08c931d3c32446758aca2a2c20e8e5702d6138454c82990536342232bc3191cb119268b3852716b10bfe0b58e9684df008c534826f14da1ee43dd87bd14b228944db869f0ac210543248b1d0996038c2aa85b284df0bfc52c87bf144a195c17f8a590f7e2894265802314d21f044db85610fa625f400a8a431cbe389481a8b6504de293c4cd89e90bc2) (ReplayFast.packedGroup 6 0xb5616a89a3197e2c3a08fc59f023d0b5652a89fe832f1a7c0cb827f93fe32e44fb4197a4421c74533880105aa2e0434f8693000e065c64a82e718362e1413f83db08bb278c4f489e717d6276a1edd2210e3a299c401880105aa2e044e580070312065c17386430c0e1e5c60d8b850d2614e42cb81350d4232543c1869f1d2a0f6c04c8d9d012e1f2406283dd0f2211743e9897d1cb6290a22ec8310b350f6e38e8a671006200416a8b811396001c0c4819705ce190c30387970d26306c3508c950d3e19941ed913500ca1e4422e883109910f6e910871d14ce200c40082d51702001c0cb82e718362e14133869320f6325434f86650f920f741ed445d804a290c61b8a1287b732543c892150982117452783db09d11176418875d14ca3952173c41b0a4619344374197a4421c74533880310020b544e585e10d421a4c00381891f0220f417383d7099615742da87cf05f20cd42aa8d8f0a0602649b6842f08ba25d40cb8a3c88bb34ec3d6927d05560d940cd896a87af14e413d42e7806a0ed419a8a13106a1f3a16ac69f0d261a8400392210e3a299c0c488010a7219942f382e702620b54180c7d3146a290c5128ff1136d04c64ff89fd12da27e409885b913150b56533871d2442062440085e7000e0b9c33292210d421a4c29c82d5146625cc5178f4313210b5600386a10d264ad4533871d1006062440080070d421a4c34f85e71ada10d418084a3008a0e2c3e183d712ee39f44ca82fd08ba0bf43e184c705aa0b4c06281bd0cc61e5430386090f2600942b5903d0156043222ec6930e3a1c8a1ebc66514ce1c74401818910021a8434985e7091e35b43e184c70f16128c1c583d712f6266417e828108ba1c8e5d4907a88bb1eb43e18007086a26f21ebc7c3098e14f438e88010b861c8c37385f50f1a221c48588c312ca1eb430983d708ba144430a8853019e20ea3c6c5f50dce1e349b6478b92ea290451e8f43132516e62fa878c86034884533871d0312200400386a10d26179c6b682e71b321c74401838b0b720c0476e45b9933225ec4da82fd05024bd2180c71d10060e2c180934312c90c0629c8fbf132225147f8898485cf03d446e40078e3a299c91081891006200429c92af07422e04017842f0946001c74380350656389472784890d2630e41738301146627d45178beb14110c063328e3909121a8434984c9004a0c044b689f913b227c47db859f13162b1c6ce44c9948228f45058a9d1e290c0624486930d4239fc3ae8831242a278c180896a8913488429c8a550f164ddc38f85a9099228ca003c71d24424abc4008b810b8614e400384470d420ca43e78533091229549bb871f14663714511448993fe296451a8dc51449001e910871d10024abc5c08539091229340038a7313fe296451a85b9148529ce52a878b26ea1c7c4bd8a231eda256a003c63d0d26001c7314a4d8d3e1aac4d1ca4b149a1c7c5274489a4421c7440183a1085e20049578b8103121844539869f13460c945b285970ace122403f81b5208e030458c49a397d2487c674871f134529ce308880103124abc01784a310060e842178b810d7a30e45398133115a487c3d592c114fa3efc4c44a7d906243e2539c5390ae22d9413d4a67959a1c8241cc983107215742658a05095a260c64a896307ba00e42ab8eca94cb2a748c04a5f9ede287230ec3310c3929564fd871f13f928ee2e786218c42140a456c8ad256d28ae24f86e28b071a4c714446d8c0a35546d8812b08da106c2c183d0848f00cc12341b1939e06c45aa8503058e0fb46d849cf8592273c16649ef8b8a172c5c644b987e61aac2b38453089e125c25c487f8d26132c43f49d788e62ca200ec1510092275c31c801d1b6d275e4eb89eb104227b24ebc5fd13ca1e542f889cf05920be45da832f064a25ac4d281c50f82275c7fe89bf051241742ae8f7b2305275e0248059090e2d543e4863a803b06c402c8151009200742df49cf8f2e46ac6d8437d95a20df44e749d58b9e18e416187f88b9f180c2e749cf8b6e2b4412b81b1139e0b2c3cb8db113a30fb431c49cf95a206c42db825709fa18e465985ce939b1dd43d189b913d63c6c4e9492d80b21c3449649cb9002200c1d18b808bbb1774424899c8bbb0cd42ee88bb1b0517764c989890bba0cd44188e81133517762ee800501f626444c68025128a26544e5898b0aa20f6c601899293970cd44e5898f0ac21f3a4e5c5dd000a03ec4c88985128a43ac4c945dd866a17744c28965066a265c4a2898b1f2a2d244c742df946a0b7c3e949c7a0f24a241fc8502938b05341ae49c3961610ba4e0cfb7085d26f63c98afb050226d24d6c26b1945268e4f289a19f6e25e2321d23d075624fc3a6866281171e6c6ce86430116449480141fd8bfa1a4c39b8ff31c5e07f49168bc2930f3cfc15c812c92d3240447a495d838a2bd2255c4ab1009032e01c80ca8bf70cb42fd4953890e30724a4c3231ec11e266938d470f1125062ae832b064a3ffa480c9010dd5168e2d1839881e703140794937866a22ea493c4d309322cda3ddc7bb1ae5247e29e8d70923b30e407182ed0c0e198a48dc69d03aa1982173c79705cd1ce639c8915927e1982489c42500de1cf424b9140921315ac5b549019052471206bc9010a5a14a406d80d7170d24063ca8a8d170923e620d80b08dd7)) (q (ReplayFast.packedGroup 6 0x22fc01988c30d2617f41f888d7004e00a42ab8656811f0284477819911fe01f404788f71186239c7478b2711ae14cc3458ed08333232c0cc82f903a6231c10589030f7a2dea105c8cb03a6066405088ef0d2617f410587371cbe0f5a105c8e7104a23da0e9c19905f20284477802b005203847f288d303a6240c27482d1119d074e0cc88d305f200ac01482d88333028481888ee8143145c0cc88df01422d0c46b820b0f82232c43288c311ce3a6445f8557004e00a40e940a18a2e082c3e088cb11d60284461866d04be0be41928b4f118d097e28b820b0f72240c473801511c6066446f8b490f9e236c2b0859f0732235a050c5170416239c0cc88df0f82232c74c802d20120ca441b88f716921e4446b84ad0142236a105c5170332237c105825f11d619ac33688d70c5e230a12fc19911be145c10586651cbe236c013802916861f343e588d705f214cc2b28679117e230c2d28f1f118d082e0cc88df0a2e00ac016893b0be217dc2f988f311d61d94323871d1506240c39288f70d4a38dc3b587cd0f96082c12f4a83900620048f78b808a2f23ec28b88d294fb2ff447b4517905e239a0e9c65711a50276356891103a60cbc0d789c7013a491a0ccc19911c6131c3df8029005a145c539c5c511cd06663df8029005a00544818a6d11f6239c29f819894db00544384a678f2a2996301860112c5295e34d8bcd04ba2d321fec3fd1325022e19287990f2a022c87f8d9a94ab0a3c0ea913d064244346658121058d293615b8992946728d403e8a36927b18dc1df8b0492731a8414fc6050e820a7a32dcff113b90a7e32d9121053d24d6402880124520e9439e8344855f1e54157485d86fa14141fa83ed1bd62172494ce191d651cbe2e7863680e701cc0d081328b6316c449489388b631cbc49e807d0b6224d248bc56b16ca03ba397c72f122d288e1f284fe9253245c41789288e5f20a449445b1922e20c449442598c0a1cbc37986dd0ed616c412c827894330f942814a058c0a198c8a282f2938f1ab433a49bd91f622c454b49b5815e141217fcf3505fd268e1f684ed0b6526863df89e48c431e5431049998502306214dc12f06bd01a6034829b1ce216624c1ccd5165605a4072497ba1ce1fc20eec1dd25420bc24b1c0ab0a05254e009860d0941251e2d687f6922b47a43d491b28ffb09340a6805a8b6702c43cd4125824a02bc8be8fc887e316cc20a8c3117090f9e7058d490ff906562ff89250df24e04319889307e20f9c03781950941242e239879a91430a3c6f68db091370fb43944883816e06c2438c56f155d03f607e8f2a8cef063c1b782810ced214e1258b60907b1574593483b89961574878852d02d2271a41cc0ab0a01022e192828f1132022a41ac2430dbd003e0b1800e8eab0a443aa823111363932250c6dd0dc2128423747d993ca1ebc17143fd87fa28fa3c6c32f10e11d7635583f3169604147614751874a0b12391ca2f12ae3fc44d846b780de01ac2f38f868c87373417b45a9882644f214fc80105fe200a0cbc5671b1a0fcc099817b1785040638e8197053e16a408090490c8648844008803071605ac2f3806f09463cd446e86610c1203d40de81df08be1ada390ca1f0f5a263a35bc65d0ec21adc4a589471d4e251235bd36d0ea2220a32eca1d135e4d044c94643a09216a40cb871d1002200c1d3816b0f9a00bc17084a30cc1189e195854c8b1f18dc0bd8e5289131e5c304860700ca44d2080c19702021f321ebd1a50cb90406080922085ab132c2ae887b12a6140a168c38d05120b42080c6b70c8616a414f82d5032e1c7408083d7064a0cbc24489630e4228143918bcf19a620e42c744898f962004401818916e6147c48a43d7832e16a429c871d09121f2c40088031dd615742c68b7305fe0f5c3138be489131c740cb82d50b521adc0808643053e258c39087230eba334a080c62f16de1224080475d8dce17d45028f311cbe2ad450c472381023b3c7178983140a100477946b7832e1922321ce7f053d16a614f85a90e3e39fa2d4d377053f0b54536871d032e0a7c450454f8aba173c2818629059513a6148887f16510a7e400880303121f2c3e682f9053e03d4603832f13d210bc1d588dd136e25f413385e70a3e198452c84c98f82257214fc7cb100620043e681891486005451a8035053e28942f3830109460b843308a590992159c45389fe8993284c2cf9362853f266c5218015006a397c14f8a12891301042a743db8ad61f2a173c6070c1201920cbc19705ab1fec77f872084df34f43114197a4421c745338801100606241c58007032e09bc2f382d514b2295c51089b3247a03d45f4875112b20b9c24486b70fb22932173c0f517d2295c52c84c512461f644d142d5832e0b54533871d24420624400826f0bce065c0038803071614e491e80f517d20c0438f89b505020bec97a8c1912f61adc491848884df065c00392210e3a299c4e5842f05aa09bc04082e70992470a173c19720dd09be0cb8a670e3a0b544e5842f000e268c137803511e232545f482e713410b564f489e70e3e2792137c19714ce1c744e5842f000e0b5435b83db099209bc9bd44c98e3e25ec58589b487b729644188a3e85cf1c7c72442d5a4421c74533880310022e0412e82671396065c33280430d7a40e41eb832f0422063c16a85a9141d) (ReplayFast.packedGroup 6 0x173c1d440318cca16c453787cb0b6229bc0188a5d004a159c2ae856b140628a47ed89610cf219c44c08a6b201232ac4dd46758cea2362018c5b114de0094018923314a62d8c2b38a030d0a19f44c0918b1ac100c62d88a6f0cca00c42d88a6f0b5f2c9c01285670aba488455781fd8bfa22ec39b81fd22ea125c2d7439b839e3c4a018c6a70bfa1994012877b13022c9c29985670aba15ac5018ab10d16163c53583ed09f613b43948e2f0e6e470401881db0e8900c61cd85fd20ea02c401888908e5300942b3855d0ed91a9e332802501c229ac34689810d16280c331c5670cc51a360d78fef065e33bc27d89ce8ceb1aa419086748b6316c4335c7c5239112b61d38b168637280c18d8a2882770fd41f6805b010604ec2564663804a0fcc2e085030b9e417a2e0c0250f2a04cc0d486368b631704012837d0b621e8c4c945b18b8216943d1882f13111696012837d8b6200941be85a50ff1195e3538eb48b6337ac1fa870d0b61169612b802510aa02e42d245ef816a054a2e0c5ef0b81191e0b48bde8c4f278c4178a3c8bdf009486992528b831e7c2e0402b805648922e0ca4f105628f22d8c02510aa0df44ea85048b4b1694318850480d304bc03445a5a18602e442e45979c3224822b1c28d0a72177a146c015155d0a2e42d87290589032e146828b019515465228a272352171400a8a368a4b263c26389908a4701f43f58a590be6146a274ce410d5a0852256c4e90959146e527807d14a514665148b45131d032e2d889bc804f009c2d880ca821316c401381088a2f16c440c45158b6241c208ec0270b620472287c5b1190d0006013800089d3009c419405d8b62009c02e44ad8b62211a224c9e113de277220fc6a507531c1c6fa431b8cf22a6a14ac53314ee402c2a3415782ae1a344bb4253a29606620f5cc1508fa254a0ccc76f23ea09e20c0c31b0529039e0b180e6807b0bcc01e82ee803706040bd825310e2006c1d4922103d606642fc43a98036094c03e906f0526094c43881810f3612f403e8015035206840c783a90d3e09fc2248ceb242a32543d590770f22117420f8a35148634b4527444984a601f4438829303021e6c1d4869f04fe068402284bd002a06940c786c70c3a2b4444c87f507e20af43e785330892278422cc9df0cb6252a224c3f110e20054224803714691126418841f12e900de3e98a25006e290a20fc831205225521d4c015030205ec009865f0f96216428d841f1c4233aa0f5c871244229740ccc6991755006e129887102f6006c0cc832503d50666129801b01ea4884149887103021e6c25e863d002a06a40be81a1031e004c3c48ceb21ca03bc1ea89350396452c05081988397200c1b081650135006e149825310e206043cd84bd0c7a06940bd81a90342063c00d86c70396488487280450c3a0b4446e83d5068a0ea4401873103310ea6438816b173a0662168cb191e7200f61d480c080370a4c129887103021e6c00a817b035205f40d0801319d6006c58c851d16c9006e438842f11ba0b441f8801b07161f0401e401b8c7a32fc2f98c0f0e62006a1f8c9af134a20c441489b700fa26ea168c871002a20144018b810a321ecc3a487cf2442165c15e8622807b32543c18025097a21c400a82d11eca00f491085c910f20fc44d7905313750fc631e8b5d09c647440e28d9507af20a44b542d1992a1e0c02080250c7a21c400a818f00fa48540e082bd0fea1fcc3118bd10dca44fc69e8c0f0e3a0b445e082d916ba071430a897685b326c44b38271134d0b462b08e8316d2112a129c18102f605f40d0829310c2472436290d3002a435410582d104be1e6c16c8ceb0e7a1cfc5c0802f100a3eac1c5825285b30a4c0bd818110c2472436282d104be05f4869801521aa082c0d0879b100206244018ceb0a4a0e2c6a38c3f04a733e412989d313d64a944bf4253a60e094c540882f135e474457a4253934a25ac1298f1085a32d34688873702d617bc3cd86630a46179a12fca3f2262296a105c3771e96188a0e9d28113a5072e03e8ad10fea0af43e687cf0ace1af20e0c7cd0f9e158435e419981f220a44ba8a3d14822aac51f40f993ca278c4b58aab13cd035e35a844881431b8c24f847e811f1a8c3028458807707040e58978806728242e28a0a805736c43cc8569005500b66d88799005702dc50c402791a6239c013882f11f500a635184150ac6035a013c8d3005a235c01988df014223bc01580290076232c3e188e7004e22fc80388c705020bec16b4027804e00a40b783050a8203e201dc03b11b60284477802d11ae00cc46f80270052239c29a808f118e401c45f86571e7e230a047c03b11b600b446b80a111de00a471588d1117d00ee05088ef005a235c34f803311be009c01490ef0c4e230c45f88e70a82195a016c03311be00a401688e70a7a00ec481801511c6131c539850e807700cc46f88e70a7a00a40168514806702844778027005a00cc4758e8f11ae066445f803b11861a140e9808f11b5074e4698199117e00ec4618319014223bc74788d7006623ac342802b004e15745b58a7c8077066445f80a111de3a3c46b802700523cfc350803b048e231c72f80d3178a236a0ccc0a111de3a3c46b803311d613842b28c951196231c2e088c305fa1a145a7408f8aa2399a019c8e7011e234c05088ef09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x115c10e41a78b6204ec92c802507ea17f40d3879c83570094319871b0c6e095c568817f1369069e2db8257174d04ee0e7813b0c12009430380650f2e069c2d2811701aa06ac0d6c1ad028300940328deb02820b2a0d6c795004a16d40d641ab804a069c2d2813b01aa073c304860700ca1e549288a55035637ac56881ad8a0a14041f7857481ab181c3048797064603548808488822f16c44f58609004a181c03287970b4a1dec3bb81ad0aa207644e983771baa48944348cdf06be0a6c3fb8117052907662d880250aa226e4304860700ca1e5c2d2877b0eee076408b821f0596489466f87f7128e0a562ce8581146d087e2d889b9071a1df43bb8363068507662d880250f2a154451386090c0e01943cb877b0eea025c06281d91bd616d414a851083b3031401287750ba20be415f41ad8b6226e44f58a270c0a1824012860700ca1e5c3ca895f035a025c0768167058a1eaa0d6c5b113d61824012860700ca06b44e98377024637542e8833b03562b4402d908f0fed06b62d881ac839f04ec30480250c0e01943ca81a7039e1414280855b178e438a0e7c0250c12181c032879703633fa456841419fd206d209dc1a70b62009409d81a1028206c4513812b0356324a0d8c5090b62069c09d828f034215440a08db1004a1dec3ba90fb15a206ac4508f9723ce2c820d0cdb10f32115401285b507d2141427f83d1157a02dc68e4141827636c40a0865f0802103c20d85b1144e1dec3ba855123ce14320a0c1a71bd60504166813b0b6206f44f582f9051e26e41488a8f13a505062d8813b051e26e414889d31b6211540d385a5004a02dc4af814115ee289a0a0c799004a106c1e883e509f60f7209dc1a7004a1e6c099813b028237ac16590c304aa016c122818d039e076c85a4141827606c42d880250f36132c51384cd0266069c3be87750b6a06840de81cf0306076c4bf81411372274c0ec8507016e20fa0ecc5b1137200943ba84ef059227ac17c8af483430164012879b026604ec0ec81b10996133426785b1034e063471890e30dfe068411b84ef1ba9068601285b50a0e02dc32f840100b2289c3bd87750dfe121411b845306ee010494b8a450a8e241a09dc1b1004a1e6c26584cf0266069c0d0817b034a197c7188ad10276141c05b80b90586010402d8255090a114a09dc401004a16c42658a270ef61dd409d41b18b6200943cd84cb099e04cc0d385a514a200ac1e984f10362063c0bd8e3107de42fc37286168363009427a85b10266132c0d387750596375416489eb1bd6274c17c83ef0ff2436478941a78b6200943ba8c410bfa27ac0d3879b0266132c2e084f503521e1c1f983f5101a0be43fc8f1321b2274a0d3c5b10bfa1154012877b0eea1e646d88bf707da106c51384010c6e0acc15d81b1027714cc2a8850c824b009431a863303520fb4099886e807b438c012403194c616dc1dc845b024a28da015c02b043e00c412b80250b6e0d042d881a70e0629a437c8a630e1e0df4458866522f642ec51b89d308b6115c01e83f307da18c450086710d16296c4bf860f073604cc09d90bb13a600943be87770fea00841b189b908ea27aa1cdc025039e1fd4409839b0f6e132c3a68501004222142af92928c1f00942db88ae807b00ac0188025043e095c2db88af0056087c0188257004a16dc1a086650c6e16c40d3917b0e0629a41be877b0a0e14143cc81330996068c0bd897f0d1628042b4860f21da0cf401e8a70868300943ca86010c0618944da421f834e00ac01886650b62009410f8ac30fe216d4568824d04923ad4213421f8cca29a45af8665004a17f43f887f314b62b44338824d1d6a280210ec3410277087410f813a86fb00ac2d28030834f00ac018802506fa00ac0129035034d16a62fe8c511e5e44720d3c871006200ac0d385a9004a40e4332807d0eea005463f87cd10ca131417c88dd060219f403581890ea617f4394879b228638c40de88311e4919f62f3802f0d7220122d4c02500f640e43bd894b13c2277422489d90aae21948a941a7804a00c4332807d0056069c02084b910e640c403e85fd004a010425c83350ff21f2c2ae8ab105ba1e6a0d3c0250cca0f6a090c5070a062b446598132811f1d7425c402b806216c40159259011e1fac72a851a811f0094332807d0f5a266c33e8b23131500ae01886650b6200940d3808f144e0484538801521a628dc534868114f61a2401585a9137219ec2d88a271057257c40ccff1148919ee05b832d0ad200fc8f890a7022100ae01285b51bd6291452a802b13723fc44af460f8ff61b12090c5b10062069c4f585b10c1d00ae01280b70055023e01881a7004a16c404790d314d1023e01284cb034e19943ad868917ae19ec53d855b19aa2cac0b48b870242023c3cb85031c0a000a33fc8190cfe369240cc97d0cda29620d3c665004a01f45b1856718762f02018c031034e203e3d289e3105228f23fcc1330996076c15747bd88362fda3dcc55115c51eae7b889d28e530e6c09941a7834e472c01841a7804a1ca403d87ab0d1a0cbc0ce89c7034d1eae01887a9036d1db640788528e5300945b1856700621ea491487291052264c4ba80e10d091d164ac8a311fe226ca394c9d9131225ac33c80e113c91a1634289f68d4f27dc4ba868b14851a1633c8a3e875300942e085031b42) (q (ReplayFast.packedGroup 6 0x14e01e80310042310434a8574807b00c401080250ad600f49538c40807b00842d88031004a15ac2b484550b4a00f4034869d016e192c06a80730f320a446d881a10a0a0efc6f590bf00a6063438a4073804a01cc3cd40d58b4a0094018855f0ad6035408b4069834a009201ec5a5004a02dc2da8ad11bd60892018c021004a00c414a85a500d202dc01e900b0b6a2b446f580e7005a08960c681a5a1a61b0a0c6c32d22c5039e14a8069007a008401885a501ce1e6c2aa8116807b0a542d28069004a02dc09984cf21962b44283803d07de43ea01ecc910079039e01280b701aa0c8c14789490f3637ac1bf80730b6a141c1f7804514e901a601880210b6200940348a27099603a429680e7051e451a073c021006216c40348a27004a132c07482950b4a039c1ee40e98c9a0f1a073c025052a00842d280310b6201a4513898319aa2cac351816920f22f7c93a4069806214242a380e70a120a5401880210b620094074829106ee0634327806909b20e8445e8b78831b16c401889b90a12257c3bd87b8828316c44dc8a3712be16c440c40e98b6200c422a829501d228dc073877519b2291209ac13300ca1402074c0250b5a4b22073c5b10062257c14a85a50042009406280cd13720a3c327910d05ee0bcc4f58225046e03a40b180e7155a3c0a074c02501d21e54099818d057a069464240e9804a1e6c304860700ca025a073c16301ce04d40748057028108de2d88031052a0e84538823921a60092034c025099a16b46258a9115ae18243038068844b0a542d2802510d2098c11b83771baa08946424239903629a2112c377004a0914112825500ca181c54842378b4a21a4147802505360b2c05c823700b6091412a8ad70f36182411c4237804a01642da8841046d0a6e28990dc852b16c4018802118821a4453486cd14dd06c605b8883181a04ca018c0310f9d06164568899026500c601086990d3e1a4c0128325066200c407a9227009a132c1ee81b1078d01362d8877b009a09fc0498185148627a42ab80d2830b3a744188184812725544a588310fa5013674689ae8063008434c9220804300843e580210062013404987cd004a15ac2ae8325101e2abc00a913a8127013401080250bfa024c10f879b1b620fb431b82b32061087e01284ed0b810876012879b1b620ad454341cf8cc600920cbca470f52264a026c031246617f40108025043a087c0e7821f004200c410e92330bfa00940cb858f07da0a4c14d804d052a077a14dc0250ff216ca14ac81715e10a4e037806b2059087e0128e5f0041087601892330b5e00820ecc9810f5225920e7d035156104ee53587a9133500c60108031039e04ec0ec80a483f3266c3d6851a833f25dc3d68964814b00940d38e5f0e42067c03e85ab0149076601283db004104ee010802502760cc42a6413b8042009471081d9027600c40d8879b025604ec010803103b206c43cd8db1039e0a4c09683bf004a07e428282b50f9907e609d8021006206c43cd802503f20ad427c87d083f30094010813b0a7200c40ec81b10f3636c40e78293025a0efc20085030a6601f401585b10ef609fc1f881f90efe034c4a589e91bae25aa069c07d01a507e622481f91062056a0fcca1d195625520adc15b144906c601287970c12181c03281b1004a141464887f083b330ec01041cf827600c40108025039e30ec45641cf804200c40d5c07d0356360a0dcc1b921de010a0d5c7ad0fd6146c69d81a682770094010813b1c421fe20d3ca3d0f5a264a0cfc9b10f5a2612052c7230f5a029209dc0250996008404985670e5215ac0cf80250996008404985670e5215ac15781bd0a66133403e85b10ef61dd407a842f02763a340d180d39062034a0d1c0250996133422c41858cb6277a09dc78306d5034e01b8a3281271f2c01040318042009401888170042024c1ed8024812700940188021012613dc3e54093804a17f401883f307da024c2d2802101a640e419a8b4a81a7169401285fd00620fcc1f6809301a60fd4235802103f210bc3cd85390ef638c40de8185015e140429983f103461dfc547813b12963fc44ef41a38eea2bd4224413b81a6277454789aa806300842fe80250c661c6c31b870d15a23ee401881cf0a0900c62fe8133099e05ec7108e30804316c422a802502761e7492c85fd006218cc38d825715a206ac0d180210a0a069c6d041a3835616c409d92590f3a17f40188633004a1c6c568870d0c6e1e6409987f90346076c0ec85070ad20cf447641ab8b6204ec92c879d0bfa00c431980250e362b443868637137206ac09984cf099a132c0bd8a37144e38c40ec85070ad220aa0ecc02515a2073e3fe87f48357009409d879d0b6249642fe80310e362b44319825708aa1e6c2828da10356069e05a8abd0f7a15d2018c5b1027649642fe879d004a0fcc1f6803101271fe401040318b6204ec92c802507ea17f43ce83f313d626743ba89b900621e6409984cb055e06f40c1817b139a42f472340318b62069c09d92590bfa1e743cd803102fe3b9443040318b6226e44f5813b24b200940fc89d3071a26741b285fd0f360fd43ce846b00aa0fb445884550efa1ddc0498599146e073c4928030839f16c44dc89eb13a60e3409d899d06ca496401283f50bfa1e742358055116211543be87770c6241b4018ca630062) (ReplayFast.packedGroup 6 0x262c15b809e81631dec52e8a03145220b463c4085804a00840188069024a06b4099803d08aa02143008bf707da34543cd8a91084a394c03784a50d4a37c448a408580d200940108031024a06b40588d9b018a04cc2d98085038e187c60341c78a66049401e80210ef6065c0e387a9132e0adc70141c7824a00f4010877b0eea3192042c02502661f440e380b10b6648dc6cd8a3b010a18820e3c0250c020fb468a8c70835b04cc2ae80e9235e06b430083ed1a2a3ffa0d6c0b101c6366a092c031004a40d4018801d007a04944dd80250ace2d949194125804a00c42b3801d007a1e94092923316ca26c20d1c06503c64152092d035004903961f9844f08a6125c8118e7720bd00ae5c58f2a803b06ac00e8069007a00c40108025005603943528125032e046c4b08a5d0f9628a42b38fdb1956280a08dc77b0f52251408d898e824b03943528025039e010c33a897912d625c44ba896d103a214c453801512e503969198767017100ae00e803d006200942ae802b24663d2405cc9810f4a25da015c031004a1574025401d859e01a401e8031004200943bc81e7005606ac4f687a50f52278c4c486a513c2073c0d1905d0aba2d2c1d4821d0c521e5c2e7854f003a21ea015c03d244201a41678dc7007a00c4010802b004a02e409290e5034a071416781e7038e00943bd87790eea3adc322871d08022004401816b01ca0f543d28cc881cb132c2ae883b0f1214b402c86bb01ca41e45ef8050824b06940e2877d173e214a05cc031004a1a9472f8031004200f403482cf03ce071c35281cf035a371c3be80b90c02180c0928853173e0b3c40e908a824b079c0928d27044a1cf43a88344844b20047c58499228104961678dc70efa10bc1c68b10817300c4010803d00d20b3c0f381c70d4a073c0128455024a107c38280b9046e08940258913043e2fdc4374237804a0a4440681a9103d08960188853072a008416780691b8e1df458841c7804a1dec91983350bba1a946b38b4b0f520f520d6c1e7006211540d581ad0bfe1d943528e370dc2049448241ad835601a41678dc7007a00c4010877d035a06920d8c29116023ff402841ad838a30645cf838b15aa214a0d5c03d2441069652587a514b906860808eb680d3009401e803100d215ac0c6d2b30f9505e608a80ab0c02227a08ac56b066206c2034c025022a48ca023c06913c500f6012803d0a26011a0a0c71d0e4a200c4294047808e06ac018411d906a419a08dc2b711f9042693783b0807b00840188109023a046402386550a7201f43f580250ef600f407a923d16ca14cc2b3814102f2290c3e98a2502b6046c52c4179804a00c42b38533020200847008179031a3e7c51885c5147d06364fa85c513ed05e69bb88d504fd05065258a1f1c3623544fc411d808e00c408e81aa827f42dc3f8411d804a00c4010903900fa1574080802b01ea2d9421782e9023a20c43ba92f6823b1de44d289e51d6e25aa08bc19d00fa43da023c047021315bc018408f9f5e17aa027d03900fa12e40478040808f00c40108025206a131463f804713ee013c81c8b4905d203a608483ed1281013e0188021147e01f4080802b0ef204fa023c031008e01f40128c7f020240d429c8021009e3a9408b815b01d228c42e28a20822f00c408080210ef6045c07487d3144a046e7e989fe81d309fc07487608233195403e8592809f00c403e8021009e045e4f2883114b101ce03e906e809f00840188025206a131402387f115a2093403e85a500e640e42ae804f1e56460c31c404f804a00c40278b4905f210bc81a802108aa03142938bf702122b04746877d0eea308416b4109899625048f1885080e7045c01080310a72009463f84c5085e16740398ad1047616943bb898f13ba195444e8a1b071604242be8ec882131dec3bb8108822f00c429c8025206a31fc262842f0b3a01cc568823b00fa04043bd877701d227d444a85c5021304242c040e9805634fa039c9e700fa1cd2023c0250fe6011c3fa40318b6201cc92c879d006228dc0108a5b116200943bd8777098a31fc4e98a6301d21fc42ce8ad1047604242c080250d8a21842d8802114b600ac3bc87750b86154484c8adf099620044d6871d1f75042622b845b00561de43ba811b023a0464084872d038d03a62d8807324b21e74381886081ab16d43ac8ad080e701cc62080d50049039e45b813281ab434c43040c789963c12039c5a52391013602c9188806300c42d88015238e29c2018c5b1004a00c49139258806345ec0124021809a16c4018925900421a4491740698f5a2622029c831131101360108693006242c434c803d83f2069c9b687ad1a7500c6012805300421a4c350803d006215740c286990d3e013407a9220809b00942ae9221004a489c02640538062008422a802500a6132c07480691b622fdc1e88c4109ee0fa487d4069804a014c2658fe30062156c010803d16521e6c173806924ea1a744304069804a132c3cd8607165231047f180e3221a0692029c5b1007a257c45880310a6618f40128a2700a604cc0bc8575085215443bd87750a22143406383bc80a700f40188455004a014c27d82e70f3636c455e857480a7014c2d2803d00d20a3c3cd86090c0e06b401e803100421a8c2ba4069807a00c42ba85b1144e00f40298031004200942208fc90281))) (q (q (ReplayFast.packedGroup 6 0x24bc51f4019a0b6108425286da802f494c92c40018d8202cc3e2802d1b66433c29f853314fe29dc2a38083003228f40cd8683002e0ee43d188a3085229e4073878f0002185423b91f881cf29fc867853f0f8a00b46d980b3002e14cc53b85470106006451e84cf07ca140c04c819b062a2cfa000c78f050a0a1c8fc800107bd020e3e28a77002e133c53f83e50a66368405987c5005a36cc867853f0e0e2b3c5538a3d1482049c78640178f8a29dc0738017239201de2db8aa6802f039c3e2802d219e14fc53b801700f219ac2da90bd016d01c62da8ad10b5a42f409b8eac80330fcc5339184802f02cc3e2802d1b66433c29f8a7f14ee14cc10d801714820c543e280190a061e548c28a3d03362a8c1b180b680331e8c1e983f3147a1a0c0cd9190802f039c05987c5005a36cc3d190cf0a7e151c53b8a7f0a66005c2da8ad10b5a087c099896307a60fcc51e86830336333403884a0802f039c05987c5005a36cc867853f0a8e29e453b8a7f0a663c341118133002e28f41f98a6518dd005e041875b01e210a40cd8683062a1e8c1558aa3027a0dc41b7801910ae2134422801700ed088e18a860d230a28f40cd8aa31b4e0d8c4e48e4d111630540a2858b001d086e3e2802d1b6602cc18a90cf0a7e151c53b8a7f013202d4055821b147a066c59f421f8b6a2b442d6822712a5039e3e2802d1b6602cc18a90cf0a7e151c53b8a7f01ce026405a80ab043628f40cd8b3f00f23df48e4421b8c06370a073c7c50166079c867853f14ee29fc299850707e628f407385f30bea28fc520869b04b24722073c0b30f8a00b46d990cf0a7e29dc53f85330a0e0fcc51e819b0d060f4c3d18618816f2b0c8e440b38b2214cc3e28a77219e14fc4ba80b30a8e02dc53f821b07de016c05a821d01ce24a451e8a4107a600b46d98ab30bea1e8c280813311ca28fc33486130dca1bac3f88f0c843b1e54280421ba19e14fc2998a7f0f8a29dc4ba80b3016e151c01f8507016a016c55986b5096a114a073d0cf0a7e20847868975016640fc55940b7a19e14fc4ba80e70f8a02cc8c6886081671f1401690cf0a7e151c53b8a7f004602dc17c8327135e02cc02c80e710c22b0c13b824d217a2a144e486871231039e867853f13c2208c78640bf817e145205bca7f0f8a151c01f90cf0a7e278405986c1016e093c12688230fe63c3205bc6b504ee086a059c7c514ee2b448e4402da19e14fc3e2854714ee29fc299802d12ea00fc19680b30cf500b63e28a770a8e02dc2998a7f219e14fc016850707de453c87d8f0c805b1f142a38a77016e14cc016850301ce19aa016d0cf0a7e1f142a38a7f13c229dc05b8533005a0f4c1f983ef07ca28f43cf868310463c346f58f0315a20b2c6468241031e18642f885f509422902059c0b30bf5079634d873714ae45020e3ca2d038e13cc51a41e39d0e1af470a41d9871605020e7c26f0fe5071e516807d147220a44ef40859f72021443d41b9841a44ac0dc41ad899615747dc8da10b7d06ae2e18c48820f1c6c3198453020e2f6c38b41078c66114c22786fb1de9018e3568223065e06bc3c6818d0086041c0319171059a36c4776863704a20fac3b28716831b06bc356832f042e086c12d8191110a064c249418790fe04ac3cd41838742200c253901125a605a40b28df682132e74084416f9006233436d41099ad620040848804827731fc274406f80de01ac2f3412599d6374a07fcf790d8a218439886f30fe62e646f5837701ef11f4833880280e701cc12f40f3829e0dfc16340c18bfa3e0c31a40b99036214a058c7a5114e28ba04fc7fb10e102168528f2a80d3280c3d289f8807b291c3d28a3c806301b4035842100260792010c6b30f9500760128021006200f4034801d024a0214919809f064a0a3c06089611406291c2ab81ab0162132c2ea879b13da02e495b818700720c6404c80c501ed02c65018961148e155c0d2877b072602c48e08c788163280c4b08a470aae005405840c1807a021400e809f0062008409280690f4a27e40608a3d104a3582060c7a512ae48cc1478325034a00940608853147a155c07f8393099617543cd92b713c602e40c3809902de00e407940ff8ef64d72060c95724660c940d280250ef6005451e8b490aae0c2c1c9409f93621e944dd4085803a00c41f88069007a00c40108455004a021430191e30532132c04f8765182a487436d92730dc24e040c18e370c720fd427a84f100b603fc1c1810905ee2cb470680c0821304243a384ac81ff0c94606409f804a00c404291e3099613340928069007a00840d680ff013e04ec1928c0d09de1f3a09dc1d9027503fe0128329138e073a04fc0310d4a009404291e309960494034803d0042063404f8325171206a407f418d80621a94012808523c6132c025821f038d021601e8031010a06320ecc7a923b506b63bd896114ba280c514882d1fa5027e0cb877b013e1ea44b08a5d140628a48e08fd2810b00c4034808508aa00840928025026606b40f1803d06520c940ec8779032e071c429809f0f522974679831a813f1dec04f41c7807a065c092806900421dec00a81c7007a14cc09280210161078e01285ff0eca16cc36d8bf7094a1092042c025004200c40348125035a00f404286ad235e271c0e785ff0eca268c31941cfa01224520e3c7a9013f) (ReplayFast.packedGroup 6 0x71c3ed823b8512350a0fac6a5024e090464a85c9055a10bc3b38245002a071c260805f0b4e1e9c11981f5031e31f20fac78307ae425c33c81c503ea00e40e8cb0b1295049e0db827704760744123922900961a942b282330502090400a81c70fb6130402f85a70f4e137c3c98e65080a24342fb818f024e256a11dc21b00be4af43e08233848a414c02f41d1851a08cc1208015038e130402f85a7104a00d40e842338482091c156821b051a1e9c02f85a7002a071c14d824505560a6443c84c109be08ec11987c10bb610f2156cd271a8e2e0425542ab8f1234e214dc015038e1f6c2f88cbf0e62272c5419287185d0a661208015038e1f6c26087a70f250a361238241002a071c260805f0b4e2654412899b10f20db44c5424780be1bbc1238277843617e2123c05f048e090400a81c7114e017c14380350da6425a123c245004e0a3210dc24500be091c13b802704350a56122828d8436017a13bc24101b648a2123c45f1d0a090412386990f9615940d6424784ee017a122c245048e0cac02f88bb04ef209401a4247848a09041238259851a09dc12c8806851b40545c042778e961d348b284ad005e2d648668b851f5623e42984259895a0ab420e8b85123a14c2123c2450482017c26f87eb1052488439b8699222a1f2c45d8571088e0be40f28927071d0916122832505f2090413b84df00be1fac1239228848b096413b84df048a15c43e686b124510a1e412805e84ef09142b68277212e017a13bc2450ada14cc12c802700be137c143882504ee4b42143c241002a071c2d1805e850b26844ee427786563a0401a4245848a48a2068c26f0f7e03444fd426f92a224ac4f942458482060c5b2805f09be1fac8048c1f0489096e00d90fe848b081c1224259848248a412ad01104a3351c219424f904e1f4a123c183048b20a41c7418383060b6a106c20d09c2091a120c76d00bd08ee4d383991361086e414884a80bf017c8f98a4280bf017c43c84df043600140e38027143a017c35886d30f9a25545868325102a264a10dc4df043635bc02f91fd14922dac742823b087207943b385bc84771cdc74288bb1bfa37bc401860907160b84133865d116a077a10dc7eb051903863f5859480bf1fac4f080e1132647cc521805f12aa2b94557830f06de1e9c63182a9085e0a041f8811b85b60e845a6818280bf47cc52184df223e017c10d811b0475086e26f80e1132647cc521911f00be27841b789f7048a28fc34c8e1508be264c4ba89af050215ea02fc0db0aca017c388824e823747cc52187eb02362abc06d8708823747cc52184df223e036c2b8804a81c327844fb84df0fd6090412880e102361a4c2fe8a4312ea2e9410d895507ee24f2128c24109be467c52186a5223e12c43b3804b174a15c4127c78905d1090626f8241000a28fc0e38d6f13ee091426084df192a17a2122ca1d004e23a2120c4df0482467c52188bb01b62dac19885708483278440888528477009c460423989be1e44418882900c601f42cf84c113fe00dc040823799da293a113c81d10a5088e4c9898b131a126c4ca40fb8f22088c4c9898b131a03ec69689948447088c112c791129a253c4ab84711a5a2552111c365067e3e0478e9214843f051c0bb421b980e261a0f7c32909b90536459857680c72abc0a68063002a07bc4dd8c070f9638542b0856712c23d9496f41ef802a071c0a68063148e1f2c2b0856d111906be2f98eb6829b4ac403140a38f2a0a3c00a81930592053435d92e1070e3fe43a3824303de1b82031ca471406018c514853d002a071c263882d239e48040518767133e018c5148b4d0716402422f91cc8147028c5238a0300c628a429e8015038e131c4169201239e06b639b8d1100de0892051ca471406018c514853d002a071c263882d24021a648e74063a402036c0d6873d0e7e00bc5c0880524f20e9421780630d6646f2031c42f2402036c52e89ed002a071c72f8db90f961f340128f65142e14cc2b28961014626040318d9509c5028e17c84e70146267c19284c9137506b690080db14ba20046a3880313962e04256825d0c361acc2c240db8d321cdc5b58b4d1002351c2f1851f0e7102763a68e5f17021944878402b80560b54305860d015500ae04e80a900560ac204ec015035a3ee402c847d26721b6c9398747170200bc06d8b0880c7086c04e81af133e038403141af8d5a06bc4888961002a071c10d8a171cca291a04ec6ad035e24444b0821b142e005452381c7013a39944cf41af802a071c10d8a170982280c5238549105a06bc8e7421b802a071c10d8a29098e20b45238a030d5a01844b08557239e06bc10dc6ad1cbd06be35681fd2441064603583a5037d056e3828726828746842fe8693193904f60ad8a42826f050c00841278bfe1d9431a411b835e1a8459a819117861a34221806281671fac08d8196810725d44b880338b9617144298015038d009e3f585c3239611249148aaf1052209c5ce8015126a28b450e8a41010617e43df80b30cca1ac435986a513ee01144ba8e1b12d2449c019861d004e42b2059c8290fd62abc2e19229173a290404185f90f7e0054516842f104e1f3417c80b301ce402470a8975215a161c87289f70d0a009a073c2e906661192059c8290f7e30ec603897512ba0fc2041c7eb155e3444914402d93ee)) (q (ReplayFast.packedGroup 6 0x38641f986950bfa2dfc08281b10e1a0104455410589de386434a83f30bfa041c02081051e0241f20d4c3f3026606a45e1420b8c0612720fac13309fe14041f780af00b504764d783f1137220bc4d240ff91ba0462065cb4b099615747ff850305821cba037c403123d01863598060803b1a4417f401793d6472443086c5002a28dc06590d3016e26743ea89d3185600743f88d03207e2fcc5288ee301fe047400b8d1102d601bc1d5823f1f6e25fa08ec4cb1a8e140428284ad0ab60fe460e91430d8d03fe8698015146e2d3400b87b30a75005e4ce801705061fa45138aef19c10076869899d0faa274c1418015146e1fa4615859d00ee2b44124824d01fe2d3484c8a5b15aa298c2fb816f023a40444029095144e2bbc2638dbd003a15fa08ec9eb13720e3486986af169a296c4ce811d0e3a1cfc0fa8a01084e199454d853b144d07d667c86af137227ac92f897f1e422a1208ec76b0ede12dc35a899912fd03fe568824d0486092403b85b721a61f546158015038648f407f8731023a42041e78bd4838712b40b7c22b15bd03fe531807713a627ac357923d01fe00bc7a0816b1a2205bc0e180170cae109c35483848387296c2fb8cf9133a274c14180151b7a28da0b7c015146e12f42638a270a6214ac2af855b09ee0ce42138043079600c431c82110d7d03fe4dc838b133a1cfc8fa876b096e1ad434d897f1332296a065c6c5002a21848e48f7301960ab453b816f07160e841d283a3005e074c07f820b21a903fe00a8a3714c6463c4dc8a15098200944ce86af0502070c6888499094603fc27185d905a606f46fe41d3874a0e8c017873d0de62b7c24f86df068e1fca0e1ca5b144e2854012840682df032c43086c5055a472440188050e621cf404d8dcd02ca2bf40b78297036b1ec481782f682df2674401873114c6005451b87e513720a040da40cb8d8a21848e480cb038648f40b7823314c607d40e985f714b508ce00a86f30e620624541802f0c162f5437441d390c21b1406589d303a6005451b87e9142a130401281f519f21e4a0fac1f5142905be50a816f004a005451b89d30fd228542608dba82df17c40b78a630bee07d452d416f8de61cc40b788008387274c06581d30d8a005451b87e910c206d65a68a5b13722854012880510061ecc5c08731144e47fc53140cb8d8a218480882510d8a218480880152392032c52887031a061fcc0a885bb00b230ac241828f03e203fc0da873d095a00bc402816905e20bdc19081e0836b1c0c4018e510d52066207fc7370d223942065c6c5002a28dc50a84c11ee6218452280cb1a222d3411f84ad093207941b68a00819729dc2a88a2713a61b144309011002a28dc3f48a1509823dcc01291c913d6291452d8aef046623a42f9897f140219b47db899d01fe43545cc81b514c609e46f58049096a1e4c3b784e309a2070c39e83bb01960554017423f9a221cdc5a6891b094612b2119c9d314ee2854513855110c2296c57788e90be6280435a86c5002a28dc3f48f73142a00942638861239229143c984e719b20a0c04c80c5133a2ce486a81b524a237ac0fd87ee836b0a3c86a8b990fe6188c38180f323ca0c8400d81b484170ddc1488623041647940a2817d10c5086e86a801505ea0ddc14887f30c46440c10591e5065a21a20facb4d0e6e062468880151f2628dc52288dd127e179c8268a5103e60e6450041f3882a37f20e5c07d260905d63a48b8082bf057c7b5817500ae051c0a5856b20a106c612b80b50241062e01785eb0a5641e45db85010a062fd462e418380aa276c8ce90e500971fac0258aae81f327744ec89e5114e2782025c05513b6012c2ae89dd13b227944f08015114e071a025d19d0f52062c4b5911f002a012c0e389e30fb6066c07c87cf05f2012c4f189e50e62200c1c5818308a226644d2418393ca17cc00a81c713ba0a142638eef0f2626941418183085d062e010919c80330fd41f683f3099600543b285ff0f3600643a741278bfa1a4c376405580aa0a1c8ee40ad934e27ec2a189fc80ab015443c80270da60a5202fc8dd17060d1202ac12709be07d402a804b0d4a0baa02ac1f5048a086c8ca8241024e1d9c00a81c7015a32fc48082d900be0154217405f8fb613043d38a9480ab02b40fa8241024e005426f82910a6e349c02a81cb1006026c0b281bf19d62b2a02ac1f5048214dc09382910ece0054056890109be071c3ed805f0b4e1e9c3f587ff166e12640d88ceb0f36062c02a82530e32003c819835e80ab01541b9800f1d5906c60fa82410a6e1ffc59b8499024e0a443b38015038e017c0d8805903e60264406931f19be1dba0f9c4df1c7213042d387a709cd06c60fa8241015a009c10d801509be1fac0f98127052209044808015038e1f6c02f85a70f4e40cc02840ad83ea009c12081270436091400a84df0fd62e74398880302d60d1424f82330dee2b3c37a80ad024a30b40d881f3813207ca056c60d0c1602b40d8923c84672e7424c849f0e62200c3b386df045608fc0cc41f58482049c3b3821b048a017c1568c95085e07d4398878310060e2c11983d719f64af20fac12704820ab421787670436091400a81c70fb613043d381f5197e240416c82891a86292c4bc827113f507d610d805f257a090412282ad085e00540e384c10f4e07d42f883f1002a) (ReplayFast.packedGroup 6 0x2c4099890b08e600441d9811b08622b440a0802f02ce3264057888110820d1c36f414184c6317426186de823700441d9813312161814239806b00d20e2c031811b028215741d7818a8283214c32e93671052060a08dc473026600440558121012e01340b38137213d02c6099890b0c0a004403883a5049649ba04ec133011a03b42b588e1024102362ae915880d701a40d480f500c61f6c1c5801100d61e5409984cb1c9a0dd43aa871d00e20e944298d491a9901ae1488dcf00222ba46218d01112e025c0b3806b00e20234114834700a1023677b86df211e3ff2038c2b11fd501ae36c8ef71ffa11f423d850480d300543858aae802329b4008811a807b00f41c981a5016201a2008c8710742004467a806b0e160232008c871074201ac14b809d00e2004440182db15a21c2c253816506f20884004401180d601c4099809d10e20e8414b804d0282054409b8f3916a200441b0826103c22b5c0df414187420a5c6008b79028a004417b826103c22b5c11a4071813a01ac14b8071023504de0a88388813b21c404e811b90e2046c910409d874201ac40182db04561c2c04e874b013637345ac87b0824304cc2b5883881c7171c0dc40df80c601f433f851b149619cc4bb40bba426214a053d1fd10a501d62008d7080d7086403a825100ea01ac14b809110e20e8440182db02ca026a048cbe110d501d603a81b5100621c203acbe100d6037c05d80a7048a038c0f08091036a01d419584ea81232f8404880e3873a0482048c24500d62f8406f80bb03c206d414b809105ed037e6758ede81232f840908245014e196402080bb00d601f414b8b2d026e09b41ad86d5217a1e6c0488bff07c60b6c93740bb814e0a7c43840a781762f8403580f500fa09140d48297014e2b5c302869f19d601144bd80df065606441cf839d074200bc42985e50e86038c0a0862302961cea0c8c97b0c0a0a5c17781490ca6050206fc06b0176029c14b897b0d3e38e43028be101ea09140d480df036a3fb442981490282194c7e28c26829335ec3114141a17a130c57c86da81c738e4302829701220f241e680e301b228148a282ed0db6077437f84ba81c7031461380de814f0524305860d0f2a01f405d824501ea2f8414b81e312f6219c0c8929d036a0d6c1bd897b17c216ec241824502921e54306860b01ea02ec03e81e310ce06440628bd1008201ac8cc85f10d7a199425f8297026e038c36a87c91006112c62a840100fa029c97781410c7d06464bd8297012e05144408ac50b760d241a78af905ee1b7c09081e0829309145f0806b052e1e6c675814912f606440dac3a110e1064614b82f71f4a0784440822f09c905265f0806b19d601f405d82450d7a02441e483c30292038c19587c921e64154225897b00da3da20a4cbe100d633ac04880bb00fa09141cf81e320a9038e1228be1052e04dc03a822f03c102ee5f0813a80d701ac11e824680d7052410582510292158410580f500fa09145f080bb03222a44574860b03ae038c2e68411036a01ac1cf81291bed06d60048d6b0bd5064603e81b5170a08c40878fc103d60484115875681771c0426181bb04a61e545c284d5046202ec4458fc118020bb4208852f03220282129c4c311020a5c5488ae90467182c367812306bd052612382330291091e1238251811a21c20a4c0f502922a44122871117c20a5c56b8ae90c16038c3f98c0b06f62be4061809706920d3c17b88a90dbd08ce07a8149152201f45f08297046601240e786230d9e3d2a119c233048f3bac43842458432007c0f7823390e208ae4bd808c8433018c106c05526f1082e34f820d0c81023603e808c840328f451f865d0cce248c3c541ff885e274a0fdc85314e107d614782f30856366a0b9c6f10bfe1b748c286db200245e2087c60d121d03760b984ad01ba178408741d385220c8c1d0821916f20044178401d8bfa344400e8b4c839b18044e841c78e62074c40141b5970a08c462941b180463a7c33482f917462cf2038c5b700e106a60e38a37145a20bc4ef4191894e49bc2f5416582ca064209cc133144607d209ac133144604d209bc35906c20dec0084121852e099413481cd06b204dc17b4107900a2b7c256410587420a5c39e809b1b9a05940da40bb853a485a006c6950bfa2dfc1f98bc3020a417c2b381210416041c37c800d01763d3c3a089d70dfa080205dc6950bfa2dfc08386f9020a417c2b38f4f0d2a17f45bf81070de2041482f85670bbe04841058ad70e82341c05d8de902720a2c6f84107820a041c4eb800d8d2a0fcc09081b11786103c0d481ff001904e6090869507e62f0c20781a903fe1982083c12107e633bc10586950bfa2dfc23081b11c66165c083813904f906c634a85fd16fe0484082905f0ace0fcc3818bc3036210e40fd87371e9d07ee82681fb0ee106c6090869507e62f0c2fe8b7f22ea00343b18d7e82431a542fe8105024222843cd41a9820a0fcc34a85fd16fe17b455e8495227d048634a85fd07e62f0c729817f020f17f43cd810587e6118434a8bc30bfa2dfc70c81a910fa3a8c08281070362048428390351c661d047a741b1820e159c43041079c320fcc2308695178606a443e85fd16fe1c0c7108bb31e9d041670c83f308c21a545e181a910fa3a8c2fe8b7f09de04141f987070ec602d4581410589de)))) (q (q (q (ReplayFast.packedGroup 6 0x13046bc81a909821f0c47e875f128a255c1408e1c810f01ac02d805500c6134c2e18eeb082e024435b800900fa03d45f081a90982009400883f103be01a40e7837b1ed6021c01a8e8517820114098878b0b3e30dc04c8097021a042c3e4808f0f8638ec200812d0cc20eb404d40978b3e170c26080c519b6023e1b68a1e810f3dac19a8de701861f343e7869f09b501ae02d80550ade018a02dc9db1416089c004937900c601f407a80111dd6016c40580698e120cd4818405b80220fc47758a070f86105c5f08e110352117c4998ce480171a6439b8d111a4e2cdc493914111761dc425182030cc10026005806300aa00249bc400b801621c44e5809702ea2012024c9db0b3e2782005c00917c2012407a807d00220fc48248d83027625ec3f9801f06c608b48ca8073001604f402d400b8016395202dc03507f5002e02d896b038a0bf40cd800a80b720c40f489748093012407a807d00122f8400883f10dca130c44086f900d225ec00f814500b61e6c0a4835f097a2e141c586cb060221c440080ab045a170c247936d26ee39542048887050210244ba840912de25c44b5853505f6145a02dc88112f6051437c84c300fa00443cc80870d960d741358097013a01ac03684a7094a016a035c6cb0d9211cc0048be10eae023c035409d80122f840d48087110225ec0a284c30d960d7404b88530fc20e2c38e801107cd025e3a380aa810f220402484c300d221c4401880106a228ac055406b8f32106c54f83ff07a101a63cb823280b714a4298856517bd012602484c3110239340a2897a809300245f0823103d61fc2007c06301c216fa004c0090e1602ec39892208013003c3898133009208a4117806b0f2e11cc004855d00d201c402d8da1077e135c4384071891621da034c6db1526118c6d0805a80130124035835708e61e5c00787130ac608bc1148133002201a436d8a9308c611a402d80091b4215ac07588030bca05b40a581470a0901a6385806b08e6025c1df8049045e021c00483570f2e003c389856302660044038850509fe15ac075821f00d101c60358473012e0efc024822f010e00241ab8797001e1c4c2b1822902660044245807100b615ac0a580eb00d301a40b64097809208bc04380090da201ac1ab834b08e60a443cb800f045200445fb83d107ca0fa402d870b00c602a404b84f7029610ec03080450f0a05a4404911e812f025c0b885ee812f10ec27d815302be0282043c08700d611cc14880490452003c3898133012e102c1df84a3083214144048ad110a6018c40880b0812f0124368806b08e6003c2b183d107ca0fa404b8803014d025e031807d1006179425d4087801e025c02486d100d611cc148800f0e26158c0998011244202643cb81a907e22f2c0a780b5013a021c28c89dc813b0f4427d843a810f10041df84a309fe202429987bb10a501c627f8dbf091611f436d406b801e1c4c40f8605002201c46e78121009208a40438139010a108c099850124f602bc5c984ff183a120403586d90ac608bc40185e502ee12a40b68008810f003c043809780fa200c8244087801e1c4c6e7806b026602740438096813b157400787130022373c038812101da05a40504071801e01ac1ad87130266373c024822902a2016c038809d012e02346e680a1901221c204ec049001e1c4c1148ad100d604cc6e7808680e3003c389804904522b44035835b02a2016c0998dcf002201b40388087912e37fa038c133013a025a035c049001e1c4c40f86050db204cc6e78563045e08a409180870252016c017808d00e2121c24185030ace01aa038c00f0e26207c30281331b9e021c02482290246016c046822f025200bc36c8563043a14142b3848100d7108c254806990061792024c00f0e260124034879722fe11ca034cdcf025e0d82024c00f0e2601240348dcf010e0d82034c0690092003c38981330f2e0a4423986e3078213fc2b5904f1da62712034c049001e13940358069110216fa034c713171e1b747fe90bd0f2e182c0438dfe809301a4024806b891611f436f4049801e01a4272804880d3003c38981330a0214142b3889b0721012600787130266016c024890b21023a2c62d85bf0a090126007805b0e2604cc3cb85ff109e16fc024400f8e16003a024c21d0a0a159c1c8400f802201241aa83531b9e003c099812f010e048c0b1807124422b3c36f806908de224c23e850480d32b841d9400f80920d5457484cd06a6373c306800f00ae12840b1801100e211fc05083b3173a1c2c08d40498716004403481a900922ba411884cb00d6043c629871d1bbe214c6a487e1076d01ae0248e4d098608c4306801300d601a42e98aaf1bbe1d1c0508b9d02371d942eb40498e1601246e783510c16046c37186e11d76488208dc04908d202ac55740b180962622055c3a507460022024c13300d601a4239890b00921b641af80ab0e16018c08d8d9308de127c49a40ab8e16157423981331216012436c835f00d601a408d8d9307462e0482d85288093050438583a5074600bc0588133121611cc03580111396200424c804906be08a436781670156025c076856b1112066491040ab815613e40b24167826604840768097015e016c24684fb02cb10ec910404982821c2c1d280b108e604cc0358011068e1b7c2e98049015e048407680968283) (ReplayFast.packedGroup 6 0x1ab400c80ca805740e403d802a8017002c02d805e80d740e401c405b8f8201ac2ae8009085e0a24167808920721f2c5a4896b0d7a0be41c680970b6e2b4412b87f3049a0734770805a812f157426585011f7203f40424089a44201ae2ae807d0f96018c359896b105225d202fca1d1ada01f4377806280bb002407f4039904a018a005c1e7059e0024217800b0ee6004600484cb0aba00442ff876500321b1c6d085030c7205fc46288a5011100462ae8b41001b00245ce873100be36ac0b98803099615745c0826304ba0e4423c8da1159d002e005806300fa079c08087c1001210bc167901900fa079c43980108017079c167800905d20034414800b0cf22762006c1e7059e00340c1894b01de2622006c0091385002e0e287c1001210bc18488290016276401c89e7001a0714008871f0e56017442f81f6802307143e08b3c801b00242178289072e3062005c28901920b5a004c00d00220294035800b0012279c4f2818300c601f410489e8801b0044052806b0016003400480970892060c4f089db00c6212c03e8bd9194d025e052806b0016025c0c18062812f025c2b3856b00d6003400585390352029e4ee844913ca252c8d389d8812f00441f8806b001600348ca80a700c614e40d489dd089227843e78333012e252a053c0a500d6002c0c140a580d6002c008800d07e2029403e806300aa27744f2898910e2276c3b3801521ca03bc17289d91ebe252a050c17d223101ae03580a1014b488407a8d82814301ac43880150352002c008800d07e201f4031805510524de42fc8a1d13264394263876701de27dc7af895480d721c400a81a900160044006800907e201ac03e81cb00c601544149379143a290487284c713ee100c3c089751936248c856406b854621c400a800d001600240089221069a0e2c180883100d64854262820080d721c400a800d0022002c004834d07160c0441888a3143a48840398119091e04041f882fb0502137c0358a3d0cce02fa04bc5410141020e2b386ab01c901ae02a806301ea004400680150012002c32a838b060204642478101097e00940d4843507e2083c39983fd012e015403180f5002200341f8808312e2259444385350502145a007c74514410036035807d00c60154007800d0016029c507896f141a19b405240a79cbe1994052c06b00fa018c156885310220024007800b00221a3c1f8406b801e0034005800900220fc4080806b244248a45a480f500e6037c19a80351caa06bc3d0406b801e0034005801100d6485402a806301ea0cd40e0406ba44200d4004800f001a03d469480f5006a2f840d480250016002421a801107e213041fe807300af20c4171400f801e40e40318057055a447a02bc00f003f40e49148062801f003c4ed8a0b242a0ab4113400f80aa018c00f80f517c206a4006801107e218bc47887f506c6088c0d481590449003602b8b43001e00340058009002201ac03e82ad00c6214c1208ba080d72f840d4800b001210d400883f10202016407a85dd050221cc012807109820ff4661842c80b3018c02a921480af0034009c0810431003e71a800f00b2018c035870d0921003e006800b00121f14007805704e601ac031805500b226340098183102215643c481fa80d709cc2b2862b001a2f84012800b001210d400883f100d61f64005807d006a00240808be1035210d400883f100e6025e3398097098201c204bc02510620ff2035c07d006a18ac3d0400f801a0094308800b001210d4008806b00fa03d412b800f0f2a12f431983fd010e002421a801107e20b8c7314087906200d2038ca0f23a631ca035c00d00c6015402c801313b61c1c413803480b315943158055002200340058a0f0fae25bc4f8800b00aa283c33c800923a6284400883f103421e2461288528027015400883f10d562b64780863b131a0be433b89da801f1594315800d10b6003c30090691c6a460a007c25701ea2f8444f892d06f216ec3fb400d8996157400680130c020fb40ae8da100d6045403d8e530d4a0164262800e80b3140c02c807102f101ae2ae800d09960fb42818da10c02310c827400d8996216c006405b8aba132c7fd400d8996003493d855d0a0611cc91b8e5e801b1574265800b161214b425190350841002e035808700161b9404b85fd00b61a4c008800d0b060fb405284730d8d02962fe80c115620a4c0ef4097812e002c372800912021fcc03140978012002c04b890100c61b9409f805a812f002c372808700d6016c2fe800d0d26160c31a83f507da1ff412681b3217a030409b887a8017002c349805b001a17f4043806b0286132c15788170b1d002e04b800b10e102860668ce4813b242449b409780d6016c7108bc10012021c6c1809701221e2a04bca61149e16e44be40919062313a043c0f5155e03d4043408f92863fc44b8406b8d4230ec035408d8aba132c046850307f20efc41d408780164882035c06b010e002c5574087a44201ae29c807d00b640e42e380110d4213143e580a50a6601ac6928d8300b6171c00883f10502002429c81a90f86131c7f8843512ae38744ad406b835200441f88a1d12aa1f0c066865d19ca0e2c2e188051c15016e00883f100b60154031806b1dd6134c2e18087041e117c0478f5b1439023e02a806301ea2f840128009086a00441f881a90b3e)) (q (ReplayFast.packedGroup 6 0x2ccc013801b01450046010855d16ca0044438401990a600246738783003100de1988fdf0662008401b8d571e022f6487b403790e200540108007043201f401a8c95027638e48fd802d906234149bb4021804200dc03e802d01021a4c2fe893102560f1441e82b91df500b6010803700fa00b401a80a90996157481c807d078a3f8c456808d07ba106c03240a9805a00dc03e8021006a0f145098025000e14e408f81a8805b008464a802d004200dc03e8007078a02a4057c27f10621172054cf3f005a008423681a9000e41dc3f38d90805b008401b807d005a0f14265855d16922d9405f40799062001a010c02113ba001c01b807d088900de010800700c61bbc91080db10e100860038021006e018c02a9150806f14240108a6d097e06a4003800900fa01e48cc8871020602a42b8827f164e2d9422e83f1106200da054c07d14da0084284800700f2024c8cc84bf00661a7c6038ae307e101e603e8035200e29b40d480210a12001c384827f242a126c72a402194da00b401087c307e20c94818802d0a12226409981ef115900b671288b88043001c0108541005900862848021018a01e444c910d0266346c0c240798042001c1f880cd005b252c0548092804306a466c8007801200b4078802100f22874003832508c9001e43889e1000e25d4004842f132600b40788fb7147a02bc81a8586815f27840038021005a03c419a8079015602bc59385fd05ba076c40f857080f3008401689e1000e25d40788009085e02d44c9833500f23edc51e8b4301d2161a03cc9e100f2290c05c8021000e00b407880b504b20cd205ac079004200b407880070082002443880c31d1e040c05a80c10b35030e004842f00420c941f88687005a27840038975063228fc8e88fac8183132c19280bf811a0ad4173879a816b1a4c2fe818680f3001c03e806300aa282c03c887121ca036c01540998d3206b203cca1d00fa018c02a8a0b001210bc4f08367004200b40038975063203c4232832500f2264c0cb8fb705522c4c51e8099031e1a945da80b50bfa2f0c3fc83ed0b6502d60318055141600b44f0800712ea0c64004842f004203c450e8465064a264c589818f1f6e28f403c8367032e0aa404c8bb501562aba010c02110e102be34985fd1c6222cc5584027851e36740d18d9a804300840138a0b00aa018c03e87cd0f9e02bc2b080b5206241dc2cd40b594160154031807d004a0024217801503521fa4016800701e228fc35e823d1482150c1f8805b0b0d02be01387cf0f9a0024217800712ea00b407889e10ae21aac34f8a3d015e3edc4c9807f051e02c612d81f480c32c64168814c804f1f3c2b38b49143a0024217802d13c2001c4ba80f1004e40c451e8fb7132606142324027800e00b407889e1015602ba010c8710f9e00540d484c7098228742ae8a0a800f21c400a81a90042009c003802d016240e403084c1141502c6010800700c601545a48a0a80c328f407890390c5e282c26e87cd13ee1e4451f86650be62ad431789f72072282c37287f10b3a33b2010c007005a03c4004832f0042018c81c85868043001c02a8a0b0aba00849144027800e0204356806300aa397c5054007800e018450e80090652039a003cd53143a018451f87bf005a03c4004842f015e0ca4438801503521fa4263802700c6219422387cd0f9e28f42b885f3000e01e40d38792800f287451f86650ff61efc28980072545009e50e8055004e282c8778fd313ed02be004842f13c200b41f8830505121a1c52f4061943a00b4078800903de1192016c955015e117c0588061147e00b443840b1815e23c44aa40af80c22554004842f12ea02c40128a0b017e264c05a8015035202243f484c10dca03040618565015e28fc1fe8409027628f2061c0c1001202d403080bf016201f43e98955005a28fc0818e85024e1a9c3c540c180c202d44ba89e1017e264c1868009085e0d9403c80b1141625541958e99005a28fc6409031147902fe438806100fa255405f9007066202c400481032062166a05fc06112aa28fc05a8c95005902d6030807d0fa602e44f040b180c225540588917022a401c08b40b192aa25d44f0800913260c340588a3f1c4a0fc43438998816325542b580af92ea02bc5938a3c815f27844c98009138101864aa89e100c601840578a3f00aa282c2b582a080c32554031805514162784030824e815f2554031863d00aa282c0048e2505d100b64aa863d001201f43e9802d015e0ba2016c9230fc62f6446081ab005902be4ba867300fa28743df863d1d0e38940f1821502024a8a055c00900de287451f897513ee25543df86850156170c0848c49254502ae2a284030f7e00546b881a880df01bc41881cb14b101be03780a9088901be00a81a90b8a1efc418806f13fe02a603e80a59052018a04bc01501f206a203dc5090096002c1f8802b00f50226004858c810b00540d4802b1b063a64049807b1cca485203dcb491cbe03a435e405b864a2d243e78c07038207d428e866e809741bc015c02b0d4a01f40318e5f041900ae03e806300aa4de403e80630a12002443885f91692002c1f88325036e449c0254019801210bc1f88289162236d473d888e8023005400484cb0aba00340089039005602140268019011a4ce40a784fd0b7e3ffc23e8dd3112e182c83640198aba) (ReplayFast.packedGroup 6 0x34015898913b625ac02a80630f963a3c5a180890cca279465489e2805718bc2b08021001e003400387cf004f021c19a4021804e003c0068d8309be00ac00281a9000e008474c8e650125009e010887104b200b40139376805b009c0078a59005721c412c8020804f008400780270056007c509402b804e00ac03c89da805700840358006804f21c401384290c7a00840068085000d009e02880110c7a0084007800d2072009c027807b13b202e44ff402790e2008481c800f001a001c22880270122360a013c00f001a0024961842e8043003c0138035065600840158005000e488490a93771062277414287cd1d0e14d433289d9005a100c09d8caf1cfd009e010802b000a06a425f8027001e001c90a8cc3012500ae0108051004200ac019832b001e00d471c863d000e21c413f8eff10621f3400a81a91c9e01246768e62806700ac010800f001a001c00485710b1221c45938103015e3b32015c02b14da06a2015c021001e001c0258021001e485446880210d3e009c22391990af212fc2028009085e003410383650506009427183e11c860a9a013c00f001a360a010c00f001a001c01090ef004e00ac019898f133629344c5803910a63aa43ef4039800e00344c78a4d002a1494839403380560084013800f001a001c004842f05064884914852110ca06a43f48033106239544ee8285006f011c6854033801210bc3f4800f001a289429181f90f7e3382015c021004e003c8374027a1de171c0218329001e003435085a901c500867128021001e0034004842f0082081c013898912d627a4141818300c621c404b8083008e278c7df819b18ae3982013c00f001a360c02f800d00820084004842f050621c400a81a90156009c3f484c7010625e44bb819f0f7e31a2013c0410042003c004842f0156020c03c8026804321c471080210d26006e0048103001e003400d4021801a1fe4007829f0f9644ac010801b9b82003c006800700360024217800f000e20c44be80279f6e293a010c5fd1346394a00dc05313350046910800f809a003c438869921ca397c00890090131004603e8063001e1a644388e5f1212439414f8007002a06a42d0800d00124a1c21787dd07e2027405981fd0021003e438804d21ca006c2ae800e8037013487287cb0d6600ac007401192021fb2007c00700de025a006c00f0662003403e8d5700c60044106400d801e00840068bd906623c0487b400d801e2e9400880590042006c35e8011000a0094006800f066203c421a8007001210bc01389f10a1602b4147871101a209bc71c803303e23c9c6cd40278022003c01a8021000e48544188073192a277422488e880370084008800f006a001c356803904fe48544188073192a15246824011801e18744918044801f003c00d8037003e003401b80270042004401e89e513b2276c4f389e313d21b9c47a403d806e16ac00381a9007a012e2cf9214807b004401b80270b56001c55c81a9242a130413f8831046d00de3b3800e804f003c197801100861ab43c3818c8037003c0088021000e21c43b380150352488413f8093014e01cc4188a25027a469a00cc0150351003e0088021000e00dc0158871002a009c00780210022006403180370056009c1f88871002a06a4106801b0015009e006801900c600dc43884b1120200840088007002a06a42d08435005600f41068325004e01840bd9033032500de91080198022003421a8021000e0024217853900320fc43c1828910e20174284804b0016009404687af0625006600c828f064a0044010807d180e1af430f88550f35006603e801100422d9402d8570802300443558c07003201f48728218803300440068021244221c45a1805c8023004401089e5000e029401080728023008453681a90022137c00c8325051e111c058807e8033003453681a90022137c01284c1004232fc21a8009085e08ec1f8401180224cb402840118af20044197819d16b6353c4a78533097e384436b4011800e00444b5896f21ca20c44be401187e207143e08009085e0034010801103da49dc872867f0202412a008c783001210bc67d83f0801b0084004842f006e003400883f1051201940458019141e253c93b87c11ede281c2b08b5b25b10066010800d000a06a4260808b00ca004410c8019001210bc1f882890fd2009400388b500e6028c046c7c100fa002421788310119028e3e08c6913c5022e0328037002222d43c1406580ca00dc021800d0042004410c88d904290196010800d000a06a403284c1000e167c01b8ab9002208641f880250f8a023c04580d2811f276467689e281170fc4004842f0982001c14487e90472012c3e0808a811b25744be408b895e1e4a032c00d00a3001c10c807d1cd2276a026c07d043100460088325001a00dc43887cf08a215c2008c021001a001401b8219002200642238005024a022c599401980121aac0ca4011806e00340108325043201f46a7805a801b00342b38b650042003401b819d0022002400c801503520f6400dc3f1000e00242178cc5011e3fc40e84011801a132c00d8011265a003200dc5670d563e6a008c037001a159c0088db11ab210343238b1c802300342b384cb1ba604d46e788970a260044026801501750046004908700a10036289803700420024008887124421d9c00683250962))) (q (q (ReplayFast.packedGroup 6 0x954017803d002e00844f3402f8546018401a4021801a010400c825521aa00844f085f517324044147805f018a013c02588f51d3e06c44ec82f90e3a03cc1788aa700ba070c241802f04f1013e0208255047e003c4b5827113b1005e0208031001a011c12a802121aa00f408385c3051e008c00c882f030225d400b8321009603cc74f8aa700ba0c740018483006a23d44aa89f7007e1ad403a844c807b00346114015851e010400683770742005401e40318c4e011c01880690082008c00c800d004a17d43f28053184613040278a951349013e020882f135e0c1c0b0897500fa3a7c0254031a1aa0ddc1488031154e47940a28064809b26a42a589ae808728442a58a4080630ddc3f9402f8d6a1da2006c073001a01040098005008e002402890b9010600b401785090996156c12a8079023a2e043d9826704ba0e2c0f9804b133200c403886b50c5900c63f88bf321a100be0028047001e013c000402d8c4e0012007cb4d00f6015c25684b303c90036039804100260034002804700120144681807f01021c0c06a86650001003600280730082004c004804700b2012c436800104aa01cc0238051217230ac6a384b7099600343f88ad101aa0934124800f0ede1cfc5c0802f100a01e4033855f006200b4021400d80ee2fcc00680c700da0132000c02300022c5202cc0730082004c023800900b2095411f800102ae361202cc047169a34440b5873700e6014485c8c2b00f623741d584b7127e47d402c807717e60032040c703010101fe2fe870300fd020e6818b7d0e062b4412686568103132c6818b7d1a8e2b442da824d049212dc0e6876f08421cfc5c08d0d005d01fe6048691174d01b660e806c80fb344439b807b0d3a2dcc5c08c3504ea186a03dcb4d1a222374152400d8996003203cd3250a5501ce8698046807700ec21b803680e31cfc03b876a80df1aa489740438422084c35a8042808b05443488e7302b63e1200dc01b004a0112036c3c315b501ae08381051ee9019677b8c5d014100f61bb900515fa3abc16382cb064221a201ac0210c4e000401e80350096001c37287f10fe637ac2418b9706460a3c032806993ce20bc5204065820e170c8088019098e1b9428880c505e60bc40d881c30e3a09e41028768809f19a402540358032131c00086e5000e012c86981070fe21fcc00180350b8637ac2418065105e252c4ed88e913b23a7c18f804f1fba035a032c95513c20c7474f40618dca004c0038061095a0e9c0238063847e05bc5cb827880c32d34023405f80462c6a009c9891086004a01dca8100560c0c01d405d8af216ea02dcab30071005600a81d280b3181c8ad40578d46104a02ad0a903fd014e98381fe8043433c010404f8c5a00ea004ce0f009e2124188800913ca005e020823f008d002642483110f46008c02780070082011c80880150352002c0838b8113ce27743f285f7098e00243c9809b05063dd44df40099c1e013c17c8311062e252c00489e503aa45a40204009809e0c4418b894b01b21e8c036802305f2010400a81a9001212b426389e705e21f942fb8696800b001400b4051800a02da027c0050d5d013600288c88097001412f4049800a154a023c00510c1011600292fe80830014362403d800a2bba01dc00512fd00e60028a44806f00144f54035800a15ca019c00514c500b60028338805700144dc4027800a29a2010c005144d007e0028a768037001450a4013800a2672008c00514b5003e00286be801b1404282855b1921002e00380098de61fcc81f80090de6071c398801502a20e04124824302de42043058bd52155002637981c70e622e643f98f7901ee37aa003d1c9000b002c0048021000a11245ca80050016277400380091296150401083f1019a1f0c00792210a4233640d4400990e20024005800d17b22762006c01500160024006801108be248c3f1808913ca276c80e89e280171f1404f800b03f50026438800500420034004806900360022005c00f000a008400a807906010026004800f000a008400a937706010026007922100420fc43e0863d001210bc00a81a90fd2003c00680051f02002c46e867d02aa0624560871d00261ccc585897112ee221c0198af5019e072401d850f0129004e3e089dd006e278a005c015000a008409d805c800b0014015800b00250016015800b003e18f400281a9004e0034004802107e2003c003842f10e60834031813b020200b416f8a12805b1fa431e802500e2130402b402b803e18f40138021001e003401581c10d7a192419a402b91e2002c00f863d000a06a40138007157200ac4ed87af0092023a015c00d00120084217800b003e18f400281a9004e003c07d401f801e41bc00f85650016003c006800910e2488483b8b27002a09ea00fc01f0016009c006800900423e040078007066a21c490a9077206202bc1da401f90e2002c49c8219002a002c007800d0012020413d400b801e007c438800d0056262400589e5001e27a42ae8b2720ee313a005c0270a1200841f8863d001621c2015c007005620c4007801f12f900ae010800f001a079c03c8035066a2d22013c00d0042003c003862f005638840168027169100ce3e08ff6805b00841f8862f12d600344c482fd001e27a401589e5233a19cc031804f13c626640ec81ae805718bc43880150ac2) (ReplayFast.packedGroup 4 0x34000800f003e0954360400f8006002419b800d008200040018009004a011c12a8737047e3dd400780148003010401080410032003400084c11845000602080030026003400b804d0502006402187e5000232fc0118874802f00040018009066d00060018041002600340008049003e305c21f804d005200f42a58a3d12ea2acc0f482ad06ca0152000c0410002000c004800d004a011c5a68737055a01f46a38189127e07cc00a40018082000403d80468003010400180090046004c0238b4d0e6e34441c58ed90946005c14080010cca3f3200bc7b5134900560ab87c680070014020800d0006005c00a804901ba10fa00bc015000614cc011800d009210fc60b804d060e00b400b8055007a152c15f8af5018a06f48e88ab30d6a0cb401f82170222044c1618b06805b00340018c17060e010421f8023002e0154611854b15662bd40de81f2802f00340018049007a152c02d8041001a086a00ac003001a007a001c02d0082000c12a8046800700540168017051e01040238b99020e4044381800300de2eec13c81e102de070c3214017805a00540238703002d00b600a800d004a011c86a8b9916fa1c0c6f58003090601bc5d8803b0179005602080150043002c0234015802a00b200bc04120222d3403184ac802b01040188015008e)) (q (ReplayFast.packedGroup 3 0x2df46818151000a000c00c800d003e01741568c2a800b000402080030026006400680050012002c5be8d03002a00cc0a8802b0fca0a0402e8c2b003a0ab400885f7003500260028027006e20c401c8005800201040018013003200340128009000a011c5be8d030e060d8c2ce8015001e26944ed89e50502130423384e312d60f4c3548d5a801f011c00a882f001d0056000804116fa340c0a8800b00060064006825500ba01ac615400f935e011c00780010082340c2ce8b7d06c61c0c00180130012006400680251b0a199426084e307a60da431d400f801a282a002c0010bfa011c5be8d030e060112000c0050082) (ReplayFast.packedGroup 0 0x1c0008041008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189536 : (runProg 6 (evenMask 217) (s2189536,get4 s2189536 0) p2189536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  intro h64 h96 h112 h122 h123 h125 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2189536 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4110,Z981,Z981⟩,Z1746,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2661⟩,⟨⟨Z561,Z3976,Z561,Z561⟩,Z1379,(R Z2166 u122 122),Z2788⟩,⟨⟨(R u65 Z828 65),Z4046,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u96 96),(R Z2299 u173 173),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3276 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4126,Z1032,Z1032⟩,Z1795,Z2570⟩,⟨⟨Z434,Z3922,Z434,Z434⟩,Z1263,(R u71 Z2000 71),Z2682⟩,⟨⟨Z607,Z3994,Z607,Z607⟩,Z1403,Z2203,Z2808⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,Z1573,Z2332,(R u57 Z2949 57)⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨(R u70 Z1089 70),(R Z4142 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,(R Z2616 u179 179)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,Z1309,(R u57 Z2070 57),Z2698⟩,⟨⟨(R u70 Z664 70),Z4014,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u157 157),Z2230,Z2843⟩,⟨⟨Z903,Z4078,Z903,Z903⟩,(R u65 Z1673 65),(R Z2381 u112 112),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3548,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1148 71),Z4158,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R Z2645 u123 123)⟩,⟨⟨Z513,Z3960,Z513,Z513⟩,Z1353,Z2135,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2257,Z2886⟩,⟨⟨Z947,(R (R Z4094 u96 96) u112 112),Z947,Z947⟩,Z1716,Z2425,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3263 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4114,Z986,Z986⟩,Z1769,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z402 65),Z3906,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z2665⟩,⟨⟨Z569,Z3980,Z569,Z569⟩,Z1383,Z2170,Z2793⟩,⟨⟨(R u65 Z835 65),(R Z4050 u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),Z2307,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3280 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1799,Z2577⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R Z1292 u154 154),Z2005,Z2686⟩,⟨⟨Z618,(R Z3999 u112 112),Z618,Z618⟩,Z1410,(R Z2217 u123 123),Z2817⟩,⟨⟨Z880,Z4066,Z880,Z880⟩,Z1579,Z2342,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),(R Z4146 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1846,(R Z2620 u179 179)⟩,⟨⟨Z480,Z3948,Z480,Z480⟩,(R Z1319 u122 122),(R u57 Z2078 57),Z2729⟩,⟨⟨(R u70 Z673 70),Z4018,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2234,Z2847⟩,⟨⟨Z913,(R Z4082 u112 112),Z913,Z913⟩,(R u65 Z1681 65),Z2387,Z3098⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),Z4162,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2649⟩,⟨⟨Z522,(R Z3964 u112 112),Z522,Z522⟩,Z1360,(R Z2141 u170 170),Z2755⟩,⟨⟨(R u71 Z730 71),Z4034,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2264,(R Z2906 u128 128)⟩,⟨⟨Z952,(R Z4098 u96 96),Z952,Z952⟩,Z1724,(R Z2431 u112 112),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3268 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4118,Z998,Z998⟩,Z1777,Z2541⟩,⟨⟨(R u65 Z409 65),(R Z3913 u96 96),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1249 121),(R u7 Z1971 7),Z2674⟩,⟨⟨Z577,Z3985,Z577,Z577⟩,Z1388,(R Z2193 u171 171),Z2800⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,Z1539,Z2317,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3284 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,(R Z1824 u164 164),Z2586⟩,⟨⟨Z457,Z3933,Z457,Z457⟩,Z1296,Z2038,Z2690⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,(R Z2222 u123 123),Z2834⟩,⟨⟨Z889,Z4070,Z889,Z889⟩,(R Z1584 u96 96),Z2363,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1103 70),Z4150,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1850,Z2626⟩,⟨⟨Z493,Z3952,Z493,Z493⟩,(R Z1343 u155 155),(R u121 Z2100 121),Z2736⟩,⟨⟨(R u70 Z679 70),Z4022,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2238,Z2854⟩,⟨⟨Z929,Z4086,Z929,Z929⟩,Z1687,Z2394,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1187,Z4166,Z1187,Z1187⟩,(R Z1901 u69 69),Z2653⟩,⟨⟨Z527,Z3968,Z527,Z527⟩,(R Z1371 u123 123),Z2148,Z2780⟩,⟨⟨Z766,Z4038,Z766,Z766⟩,Z1499,(R Z2271 u112 112),(R Z2910 u128 128)⟩,⟨⟨Z967,Z4102,Z967,Z967⟩,Z1731,Z2488,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3272 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4122,Z1002,Z1002⟩,Z1784,(R Z2565 u178 178)⟩,⟨⟨Z421,Z3917,Z421,Z421⟩,(R u121 Z1257 121),(R u71 Z1993 71),Z2678⟩,⟨⟨Z590,(R Z3990 u96 96),Z590,Z590⟩,Z1392,Z2197,Z2804⟩,⟨⟨Z858,Z4058,Z858,Z858⟩,Z1547,(R Z2327 u125 125),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨(R Z1056 u69 69),Z4138,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1830,(R Z2592 u122 122)⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,Z1301,(R Z2061 u112 112),Z2694⟩,⟨⟨(R Z632 u69 69),Z4009,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1424 u96 96),Z2226,Z2838⟩,⟨⟨Z896,Z4074,Z896,Z896⟩,Z1640,(R Z2376 u112 112),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1139 71),Z4154,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2639⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,(R Z1347 u155 155),(R u121 Z2107 121),Z2745⟩,⟨⟨(R u7 Z704 7),Z4026,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2242,Z2858⟩,⟨⟨Z937,(R Z4090 u96 96),Z937,Z937⟩,Z1701,Z2420,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1210 u96 96),(R u70 Z1935 70),Z2657⟩,⟨⟨(R Z552 u140 140),Z3972,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1375,Z2156,Z2784⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1516,Z2276,(R u57 Z2916 57)⟩,⟨⟨(R Z977 u148 148),Z4106,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1742,(R u57 Z2502 57),(R (R Z3210 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4111,Z982,Z982⟩,Z1754,(R u121 Z2523 121)⟩,⟨⟨Z368,Z3903,Z368,Z368⟩,(R u57 Z1223 57),(R u70 Z1946 70),Z2662⟩,⟨⟨Z563,Z3977,Z563,Z563⟩,Z1380,(R Z2167 u122 122),Z2790⟩,⟨⟨(R u65 Z830 65),Z4047,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2303,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3277 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,Z4127,Z1034,Z1034⟩,Z1796,Z2571⟩,⟨⟨Z437,(R Z3923 u112 112),Z437,Z437⟩,Z1269,(R u71 Z2002 71),Z2683⟩,⟨⟨Z612,Z3995,Z612,Z612⟩,Z1404,Z2207,Z2810⟩,⟨⟨Z875,Z4063,Z875,Z875⟩,Z1575,Z2335,(R u57 Z2950 57)⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨(R u70 Z1091 70),(R Z4143 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1840,(R Z2617 u179 179)⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,Z1312,(R u57 Z2072 57),Z2699⟩,⟨⟨(R u70 Z667 70),Z4015,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u157 157),Z2231,Z2844⟩,⟨⟨Z905,Z4079,Z905,Z905⟩,(R u65 Z1675 65),Z2382,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,(R Z2646 u123 123)⟩,⟨⟨Z516,Z3961,Z516,Z516⟩,Z1354,(R Z2138 u170 170),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2258,Z2888⟩,⟨⟨Z949,(R Z4095 u96 96),Z949,Z949⟩,Z1720,Z2427,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3265 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z4115 u112 112),Z988,Z988⟩,Z1773,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z403 65),Z3908,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2666⟩,⟨⟨Z574,Z3981,Z574,Z574⟩,Z1384,Z2181,Z2794⟩,⟨⟨(R u65 Z837 65),Z4051,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2311,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3281 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,Z1802,Z2579⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R Z1293 u154 154),Z2022,Z2687⟩,⟨⟨Z619,(R Z4000 u112 112),Z619,Z619⟩,Z1411,(R Z2219 u123 123),Z2818⟩,⟨⟨Z882,Z4067,Z882,Z882⟩,(R Z1581 u96 96),Z2360,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1099 70),Z4147,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1847,Z2621⟩,⟨⟨Z481,Z3949,Z481,Z481⟩,(R Z1320 u122 122),(R u121 Z2093 121),Z2730⟩,⟨⟨(R u70 Z674 70),(R Z4019 u96 96),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2235,Z2849⟩,⟨⟨Z916,Z4083,Z916,Z916⟩,(R u65 Z1682 65),Z2388,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3651,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2650⟩,⟨⟨Z524,Z3965,Z524,Z524⟩,Z1362,(R Z2143 u170 170),Z2758⟩,⟨⟨(R u71 Z732 71),(R Z4035 u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2265,(R Z2907 u128 128)⟩,⟨⟨Z954,(R Z4099 u96 96),Z954,Z954⟩,Z1725,(R Z2432 u112 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3269 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4119,Z999,Z999⟩,Z1778,(R Z2562 u178 178)⟩,⟨⟨(R u65 Z411 65),(R Z3914 u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u7 Z1978 7),Z2675⟩,⟨⟨Z578,Z3986,Z578,Z578⟩,Z1389,(R Z2194 u171 171),Z2801⟩,⟨⟨Z849,(R Z4055 u112 112),Z849,Z849⟩,Z1540,(R Z2323 u125 125),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1825 u164 164),(R Z2588 u122 122)⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,Z1297,Z2043,Z2691⟩,⟨⟨(R Z628 u69 69),Z4006,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2223,Z2835⟩,⟨⟨Z892,Z4071,Z892,Z892⟩,(R Z1585 u96 96),Z2365,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1851,Z2627⟩,⟨⟨Z495,(R Z3953 u96 96),Z495,Z495⟩,(R Z1344 u155 155),(R u121 Z2102 121),Z2738⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,Z1466,Z2239,Z2855⟩,⟨⟨Z931,Z4087,Z931,Z931⟩,Z1693,Z2401,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z315,Z3799,Z315,Z315⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R Z1902 u69 69),Z2654⟩,⟨⟨(R Z549 u140 140),Z3969,(R Z549 u140 140),(R Z549 u140 140)⟩,(R Z1372 u123 123),Z2150,Z2781⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4039,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1512,(R Z2272 u112 112),(R Z2911 u128 128)⟩,⟨⟨(R Z973 u148 148),Z4103,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1733,(R u57 Z2490 57),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3273 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4123,Z1003,Z1003⟩,Z1786,(R Z2566 u178 178)⟩,⟨⟨Z424,Z3918,Z424,Z424⟩,(R u121 Z1258 121),(R u71 Z1994 71),Z2679⟩,⟨⟨Z596,Z3991,Z596,Z596⟩,Z1393,Z2198,Z2805⟩,⟨⟨Z860,Z4059,Z860,Z860⟩,Z1552,(R Z2328 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z1057,Z4139,Z1057,Z1057⟩,Z1833,(R Z2593 u122 122)⟩,⟨⟨Z468,Z3940,Z468,Z468⟩,Z1303,(R Z2063 u112 112),Z2695⟩,⟨⟨Z633,Z4010,Z633,Z633⟩,(R Z1426 u96 96),Z2227,Z2839⟩,⟨⟨Z897,Z4075,Z897,Z897⟩,(R u1 Z1644 1),(R Z2377 u112 112),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),Z4155,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,(R Z2641 u123 123)⟩,⟨⟨Z507,Z3957,Z507,Z507⟩,Z1349,(R u121 Z2109 121),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4027,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2251,Z2859⟩,⟨⟨Z939,(R Z4091 u96 96),Z939,Z939⟩,Z1707,Z2421,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3868,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1213 u96 96),(R u70 Z1938 70),Z2658⟩,⟨⟨(R Z553 u140 140),Z3973,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1376,Z2158,Z2785⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2277,(R u57 Z2917 57)⟩,⟨⟨Z978,Z4107,Z978,Z978⟩,Z1743,(R u57 Z2503 57),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z4112,Z984,Z984⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2663⟩,⟨⟨Z567,Z3978,Z567,Z567⟩,Z1381,(R Z2168 u122 122),Z2791⟩,⟨⟨(R u65 Z832 65),Z4048,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1530 u96 96),Z2304,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3278 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4128,Z1035,Z1035⟩,Z1797,Z2573⟩,⟨⟨Z440,(R Z3924 u112 112),Z440,Z440⟩,(R Z1290 u154 154),(R u71 Z2003 71),Z2684⟩,⟨⟨Z613,Z3996,Z613,Z613⟩,Z1405,Z2209,Z2811⟩,⟨⟨Z876,(R Z4064 u96 96),Z876,Z876⟩,Z1576,Z2340,(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z190,Z3355,Z190,Z190⟩,⟨(R u70 Z1093 70),(R Z4144 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,(R Z2618 u179 179)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R Z1317 u122 122),(R u57 Z2074 57),Z2700⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2232,Z2845⟩,⟨⟨Z907,Z4080,Z907,Z907⟩,(R u65 Z1676 65),Z2383,Z3052⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2647⟩,⟨⟨Z519,Z3962,Z519,Z519⟩,Z1356,(R Z2139 u170 170),Z2753⟩,⟨⟨(R u71 Z727 71),Z4032,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2259,Z2889⟩,⟨⟨Z950,(R Z4096 u96 96),Z950,Z950⟩,Z1721,(R Z2429 u112 112),(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3266 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1774,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z405 65),Z3910,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),Z1952,Z2667⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,Z1386,(R Z2191 u171 171),Z2796⟩,⟨⟨Z840,Z4052,Z840,Z840⟩,Z1535,Z2313,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3282 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1043,(R Z4132 u112 112),Z1043,Z1043⟩,(R Z1820 u164 164),Z2580⟩,⟨⟨Z453,Z3931,Z453,Z453⟩,(R Z1294 u154 154),Z2028,Z2688⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,Z1415,(R Z2220 u123 123),Z2819⟩,⟨⟨Z884,Z4068,Z884,Z884⟩,(R Z1582 u96 96),Z2361,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1848,Z2623⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,(R Z1321 u122 122),(R u121 Z2096 121),Z2732⟩,⟨⟨(R u70 Z676 70),Z4020,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2236,Z2850⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,(R u65 Z1684 65),Z2389,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,Z4164,Z1158,Z1158⟩,Z1895,Z2651⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,Z1365,Z2145,Z2764⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,Z1493,Z2269,Z2908⟩,⟨⟨Z955,(R Z4100 u96 96),Z955,Z955⟩,Z1727,(R Z2433 u112 112),(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3270 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,Z1780,(R Z2563 u178 178)⟩,⟨⟨(R u65 Z412 65),Z3915,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2676⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1390,(R Z2195 u171 171),Z2802⟩,⟨⟨Z854,Z4056,Z854,Z854⟩,Z1541,(R Z2325 u125 125),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),Z4136,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1827,(R Z2589 u122 122)⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,Z1298,Z2049,Z2692⟩,⟨⟨(R Z630 u69 69),Z4007,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1422 u96 96),Z2224,Z2836⟩,⟨⟨Z894,Z4072,Z894,Z894⟩,Z1586,Z2372,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,Z1852,Z2630⟩,⟨⟨Z503,(R Z3954 u96 96),Z503,Z503⟩,(R Z1345 u155 155),(R u121 Z2104 121),Z2739⟩,⟨⟨Z686,(R Z4024 u112 112),Z686,Z686⟩,Z1468,Z2240,Z2856⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,Z1695,Z2406,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R u6 Z1918 6),Z2655⟩,⟨⟨(R Z550 u140 140),Z3970,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1373 u123 123),Z2152,Z2782⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4040 u112 112),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1513,(R Z2274 u112 112),(R u57 Z2914 57)⟩,⟨⟨(R Z975 u148 148),Z4104,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1736,(R u57 Z2493 57),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3274 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1013,(R Z4124 u112 112),Z1013,Z1013⟩,Z1789,(R Z2567 u178 178)⟩,⟨⟨Z425,Z3919,Z425,Z425⟩,(R u121 Z1260 121),(R u71 Z1997 71),Z2680⟩,⟨⟨Z599,Z3992,Z599,Z599⟩,Z1394,Z2200,Z2806⟩,⟨⟨Z863,Z4060,Z863,Z863⟩,Z1571,Z2329,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z164,Z3327,Z164,Z164⟩,⟨(R u6 Z1069 6),(R Z4140 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2594⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,Z1306,Z2064,Z2696⟩,⟨⟨(R u6 Z650 6),Z4011,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1427 u96 96),Z2228,Z2840⟩,⟨⟨Z898,Z4076,Z898,Z898⟩,(R u1 Z1653 1),(R Z2378 u112 112),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),Z4156,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,(R Z2642 u123 123)⟩,⟨⟨Z510,Z3958,Z510,Z510⟩,Z1350,Z2112,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2252,(R u64 Z2861 64)⟩,⟨⟨Z942,(R Z4092 u96 96),Z942,Z942⟩,Z1710,Z2422,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3898,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1214 u96 96),(R u70 Z1940 70),Z2659⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,Z1377,Z2161,Z2786⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2291,(R u57 Z2918 57)⟩,⟨⟨Z979,Z4108,Z979,Z979⟩,Z1744,(R u121 Z2516 121),(R Z3237 u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3262 u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4113,Z985,Z985⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2664⟩,⟨⟨Z568,Z3979,Z568,Z568⟩,Z1382,(R Z2169 u122 122),Z2792⟩,⟨⟨(R u65 Z834 65),Z4049,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1531 u96 96),Z2306,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3279 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1798,Z2574⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,(R Z1291 u154 154),(R u71 Z2004 71),Z2685⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1409,Z2214,Z2813⟩,⟨⟨Z878,Z4065,Z878,Z878⟩,Z1578,Z2341,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),(R Z4145 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1843,(R Z2619 u179 179)⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,(R Z1318 u122 122),(R u57 Z2076 57),Z2727⟩,⟨⟨(R u70 Z670 70),Z4017,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2233,Z2846⟩,⟨⟨Z911,Z4081,Z911,Z911⟩,(R u65 Z1679 65),Z2385,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3639,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2648⟩,⟨⟨Z521,(R Z3963 u112 112),Z521,Z521⟩,Z1359,(R Z2140 u170 170),Z2754⟩,⟨⟨(R u71 Z729 71),Z4033,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2263,Z2897⟩,⟨⟨Z951,(R Z4097 u96 96),Z951,Z951⟩,Z1722,(R Z2430 u112 112),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3267 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,Z4117,Z994,Z994⟩,Z1775,Z2537⟩,⟨⟨(R u65 Z408 65),Z3912,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1246 121),Z1958,Z2673⟩,⟨⟨Z576,Z3984,Z576,Z576⟩,Z1387,(R Z2192 u171 171),Z2797⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,Z1538,Z2315,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3283 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,(R Z1823 u164 164),Z2583⟩,⟨⟨Z454,Z3932,Z454,Z454⟩,(R Z1295 u154 154),Z2035,Z2689⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,Z1416,(R Z2221 u123 123),Z2833⟩,⟨⟨Z886,(R Z4069 u112 112),Z886,Z886⟩,(R Z1583 u96 96),Z2362,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1849,Z2624⟩,⟨⟨Z490,Z3951,Z490,Z490⟩,Z1322,(R u121 Z2098 121),Z2733⟩,⟨⟨(R u70 Z677 70),Z4021,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2237,Z2853⟩,⟨⟨Z928,Z4085,Z928,Z928⟩,(R u65 Z1685 65),Z2393,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3750,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,(R Z1370 u123 123),Z2147,Z2766⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1494,(R Z2270 u112 112),(R Z2909 u128 128)⟩,⟨⟨Z963,(R Z4101 u96 96),Z963,Z963⟩,Z1730,(R Z2457 u176 176),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3271 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,Z1783,(R Z2564 u178 178)⟩,⟨⟨Z417,Z3916,Z417,Z417⟩,(R u121 Z1255 121),(R u71 Z1991 71),Z2677⟩,⟨⟨Z580,(R Z3989 u96 96),Z580,Z580⟩,Z1391,(R Z2196 u171 171),Z2803⟩,⟨⟨Z856,Z4057,Z856,Z856⟩,Z1545,(R Z2326 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨(R Z1054 u69 69),Z4137,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z463,Z3936,Z463,Z463⟩,Z1300,(R Z2059 u112 112),Z2693⟩,⟨⟨(R Z631 u69 69),Z4008,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1423 u96 96),Z2225,Z2837⟩,⟨⟨Z895,Z4073,Z895,Z895⟩,(R Z1608 u160 160),Z2374,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,Z2632⟩,⟨⟨Z504,Z3955,Z504,Z504⟩,(R Z1346 u155 155),(R u121 Z2106 121),Z2742⟩,⟨⟨(R u7 Z695 7),Z4025,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2241,Z2857⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,Z1696,Z2419,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u6 Z1924 6),Z2656⟩,⟨⟨(R Z551 u140 140),Z3971,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1374 u123 123),Z2154,Z2783⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4041,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1514,(R Z2275 u112 112),(R u57 Z2915 57)⟩,⟨⟨(R Z976 u148 148),(R Z4105 u112 112),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1741,(R u57 Z2499 57),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3275 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z4125,Z1022,Z1022⟩,Z1794,Z2568⟩,⟨⟨Z431,Z3920,Z431,Z431⟩,(R u121 Z1261 121),(R u71 Z1999 71),Z2681⟩,⟨⟨(R Z601 u5 5),Z3993,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2201,Z2807⟩,⟨⟨Z872,Z4061,Z872,Z872⟩,Z1572,Z2330,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z187,Z3328,Z187,Z187⟩,⟨(R u70 Z1086 70),(R Z4141 u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,(R Z2615 u179 179)⟩,⟨⟨Z471,Z3943,Z471,Z471⟩,Z1307,(R u57 Z2067 57),Z2697⟩,⟨⟨(R u70 Z661 70),Z4012,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2229,Z2841⟩,⟨⟨Z902,(R Z4077 u96 96),Z902,Z902⟩,(R u65 Z1670 65),(R Z2379 u112 112),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),Z4157,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,(R Z2644 u123 123)⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,Z1351,Z2117,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2253,(R u64 Z2868 64)⟩,⟨⟨Z945,(R Z4093 u96 96),Z945,Z945⟩,Z1715,Z2424,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3900,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1216,(R u70 Z1941 70),Z2660⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,Z1378,(R Z2164 u122 122),Z2787⟩,⟨⟨(R u65 Z826 65),Z4045,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R Z2297 u173 173),(R u57 Z2919 57)⟩,⟨⟨Z980,Z4109,Z980,Z980⟩,Z1745,(R u121 Z2519 121),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189536 ok2189536)
