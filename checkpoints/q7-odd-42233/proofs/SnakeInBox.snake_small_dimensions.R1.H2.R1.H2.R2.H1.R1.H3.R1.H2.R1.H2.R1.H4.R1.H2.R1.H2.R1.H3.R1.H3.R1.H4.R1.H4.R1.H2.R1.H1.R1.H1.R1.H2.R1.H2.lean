import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1105925) (lf 548883) (lf 548883)) (lf 7449485359) (lf 14430134419) (lf 1957999)) (node (node (lf 1319057) (lf 15301927012) (lf 1319057) (lf 1319057)) (lf 16711606425) (lf 122610379350219) (lf 7986667575)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 140200551833775) (lf 6913024067) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 15435874388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560226109437932765320) (lf 66528037642313) (lf 3342673))) (node (node (node (lf 303109) (lf 13422362629) (lf 303109) (lf 303109)) (lf 1466419) (lf 103366625961301253300994070) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 11275477032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105016045559979) (lf 51133398294557) (lf 114852565098911132447113276)) (node (node (lf 14832378013) (lf 12080382004) (lf 14832378013) (lf 14832378013)) (lf 15235375299) (lf 107598678076773038304280612) (lf 3440927)) (node (node (lf 127005875298467) (lf 125358956118106) (lf 127005875298467) (lf 127005875298467)) (lf 129207314800843) (lf 1049465172316979368) (lf 3490139))) (node (node (node (lf 79791760533807327459983364) (lf 917509) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550824099) (lf 48934106603593) (lf 974931)) (node (node (lf 30238650343447) (lf 15436226662) (lf 30238650343447) (lf 30238650343447)) (lf 68723570860077) (lf 53332690001999) (lf 8523849849)) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (lf 918844288368394372) (lf 1062977070777794724) (lf 3424565)) (node (node (lf 58827026554915) (lf 15301738596) (lf 58827026554915) (lf 58827026554915)) (lf 15906611405) (lf 131407411962059) (lf 3506535))) (node (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 11437512784544503578646) (lf 66526963769369) (lf 8121131061)) (node (node (lf 10330573011789929414664) (lf 10201235480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9298010295745849426076) (lf 1144036915530023070) (lf 3326211)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (lf 127008023060679) (lf 62129454243941) (lf 3350935)) (node (node (lf 4094042157) (lf 138555109113976) (lf 4094042157) (lf 4094042157)) (lf 53331750412361) (lf 62129722662989) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 1089553) (lf 1335429) (lf 1335429)) (lf 11879702699) (lf 46734814781461) (lf 62129856929839)) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (lf 12148088985) (lf 122610245001371) (lf 16712007896)) (node (node (lf 981886983952629915) (lf 126455112319016) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222547104) (lf 15504023779) (lf 3490067)) (node (node (lf 30239321546787) (lf 16912449620) (lf 30239321546787) (lf 30239321546787)) (lf 1663051) (lf 136904835916005) (lf 3473749))) (node (node (node (lf 1351813) (lf 14362001413) (lf 1351813) (lf 1351813)) (lf 3557187603) (lf 103367511432038389123694614) (lf 7584211053)) (node (node (lf 46731190509587) (lf 12482723857) (lf 46731190509587) (lf 46731190509587)) (lf 105015911276699) (lf 105181121531399715726917660) (lf 16980345020)) (node (node (lf 2214846487) (lf 12080513076) (lf 2214846487) (lf 2214846487)) (lf 55530236715075) (lf 107598678076773038304034852) (lf 3424547)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 1053962173398221003) (lf 61030076801099) (lf 3490145))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11363716799950764785700) (lf 66526963769431) (lf 1007667)) (node (node (lf 47832446984211) (lf 1187952) (lf 47832446984211) (lf 47832446984211)) (lf 12685107357) (lf 69825364451415) (lf 8523817057)) (node (node (lf 53328528777241) (lf 139650191573046) (lf 53328528777241) (lf 53328528777241)) (lf 1630279) (lf 108203214782563847118798886) (lf 3359031)) (node (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 6375989319) (lf 1062978719843958954) (lf 3441003))) (node (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 12819292311) (lf 136903761928345) (lf 7852564565)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705591) (lf 53332690018337) (lf 3482023)) (node (node (lf 55528088969251) (lf 13422559304) (lf 55528088969251) (lf 55528088969251)) (lf 8486430125394151096454) (lf 66528037642343) (lf 3342661)) (node (lf 11611234469) (lf 114912791199888) (lf 139104127639781) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 11274616837) (lf 1597575) (lf 1597575)) (lf 16040452267) (lf 102762089264516544363790356) (lf 69826438324327)) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (lf 2039977) (lf 990912328639266970) (lf 8389615675)) (node (node (lf 4093911069) (lf 138549740404776) (lf 4093911069) (lf 4093911069)) (lf 13356277955) (lf 15772475619) (lf 3375385)) (node (node (lf 30239724199971) (lf 125358687682646) (lf 30239724199971) (lf 30239724199971)) (lf 12175256455500821782594) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 188423) (lf 786437) (lf 188423) (lf 188423)) (lf 3959840787) (lf 122609976631447) (lf 111225344864161882050265136)) (node (node (lf 46732801155093) (lf 1187924) (lf 46732801155093) (lf 46732801155093)) (lf 855787295844221082) (lf 121510666272924) (lf 8523604031)) (node (node (lf 6375596059) (lf 102266795671606) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 130307766132933) (lf 3408169)) (node (node (lf 10920940892388331929608) (lf 15435874400) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 6241787981) (lf 109412288176133265261412394) (lf 3424613))) (node (node (node (lf 1286277) (lf 1187847) (lf 1286277) (lf 1286277)) (lf 103915996995749) (lf 53332287332425) (lf 111830139851395718072385586)) (node (node (lf 118209782161559) (lf 16912621692) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021045) (lf 122610245099727) (lf 8389533793)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 47834057990211) (lf 131407277777063) (lf 3506487)) (node (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 14966989007) (lf 68727060930667) (lf 3457393))) (node (node (node (lf 1695919) (lf 1106004) (lf 1695919) (lf 1695919)) (lf 1499317) (lf 136354006106264) (lf 8121147495)) (node (node (lf 50029725442067) (lf 136349643374616) (lf 50029725442067) (lf 50029725442067)) (lf 12819325087) (lf 6510321697) (lf 3178761)) (node (node (lf 55528894308389) (lf 13422690376) (lf 55528894308389) (lf 55528894308389)) (lf 99135754527523827993837576) (lf 66527500754985) (lf 3375433)) (node (lf 15906250925) (lf 5704933443) (lf 139104127639725) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 12214255621) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 102762974726248130400518164) (lf 131407411994831)) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 8255266907)) (node (node (lf 85837127663781805736280084) (lf 109963242962996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13624729795) (lf 15772442787) (lf 3162395)) (node (node (lf 88859811084653856798556166) (lf 136353804124246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 129206375243971) (lf 128108474212521) (lf 3539287))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (lf 12148170899) (lf 999917878962077846) (lf 958547)) (node (node (lf 702645114753925252) (lf 786449) (lf 702645114753925252) (lf 702645114753925252)) (lf 1548349) (lf 53332690034775) (lf 17114710206)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 112713432342723) (lf 1062977070778040516) (lf 3195179)) (node (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (lf 14027432133) (lf 131407546245323) (lf 3359079))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 846776247694688404) (lf 48933972287513) (lf 15168323762)) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16980091053) (lf 140202699612319) (lf 3195139)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3440955)) (node (node (lf 837765199746654370) (lf 139653681234026) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040714443) (lf 59930565189709) (lf 3424627))) (node (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 1499305) (lf 104576584825608357357961242) (lf 8523800663)) (node (node (lf 10404224882845128286226) (lf 100066832859176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114325151) (lf 7181475939) (lf 3244301)) (node (node (lf 99517413499043) (lf 14362001492) (lf 99517413499043) (lf 99517413499043)) (lf 128106595147973) (lf 62129454227497) (lf 3244363)) (node (lf 8707709976289488486564) (lf 6107586627) (lf 1135037413930598572) (lf 3441021))))) (node (node (node (node (node (lf 548899) (lf 1089543) (lf 548899) (lf 548899)) (lf 3154468903) (lf 14698569923) (lf 62129856929895)) (node (node (lf 1450129) (lf 15435874311) (lf 1450129) (lf 1450129)) (lf 1482921) (lf 122610379350171) (lf 2039929)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 140200551833759) (lf 6913024035) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 15704342612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8560262138234951729288) (lf 66528037642281) (lf 3375445))) (node (node (node (lf 565253) (lf 13422862408) (lf 565253) (lf 565253)) (lf 3691421747) (lf 103367511432038939215151126) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 14832345237) (lf 125356405981236) (lf 14832345237) (lf 14832345237)) (lf 8338874188302428700867) (lf 107598382910851810972958756) (lf 3178785)) (node (node (lf 6715398561535624495238) (lf 126458467762266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 129207314768067) (lf 1117020816129196200) (lf 3342685))) (node (node (node (lf 79791760605864921497911300) (lf 1089648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550824083) (lf 66526426882133) (lf 974899)) (node (node (lf 47830836387863) (lf 15704342545) (lf 47830836387863) (lf 47830836387863)) (lf 11658900734477227884572) (lf 69825498701911) (lf 8523849841)) (node (node (lf 14966579351) (lf 12214730806) (lf 14966579351) (lf 14966579351)) (lf 1026930679425286276) (lf 1892455) (lf 3473717)) (node (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 1695823) (lf 1071986469458690250) (lf 3539303))) (node (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 11437512780695877238806) (lf 136903762043081) (lf 8389566565)) (node (node (lf 10330573015638421454856) (lf 117657945423896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1564735) (lf 1144036915261587614) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 13422461000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 127008023044291) (lf 66527500755045) (lf 3547567)) (node (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 62128917192777) (lf 62129722662957) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 1187973) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 1812127763) (lf 917511) (lf 1812127763) (lf 1812127763)) (lf 16711590057) (lf 999920078253867210) (lf 8523849851)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 4765294659) (lf 15772459235) (lf 3522835)) (node (node (lf 56627600613411) (lf 17046683732) (lf 56627600613411) (lf 56627600613411)) (lf 58829979623499) (lf 128108608659657) (lf 3490133))) (node (node (node (lf 1613957) (lf 14362386518) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 122610110882003) (lf 62129856946257)) (node (node (lf 46732801122323) (lf 12483436602) (lf 46732801122323) (lf 46732801122323)) (lf 105015911211163) (lf 139103053766861) (lf 139104060407996)) (node (node (lf 4228128799) (lf 136351522422836) (lf 4228128799) (lf 4228128799)) (lf 46734412128323) (lf 130307766132963) (lf 3522851)) (node (node (lf 22542605918217) (lf 138553095848026) (lf 22542605918217) (lf 22542605918217)) (lf 1679437) (lf 109412288176133265261609034) (lf 3514795))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 11363716799950764785684) (lf 53332287348761) (lf 811091)) (node (node (lf 47832447049751) (lf 16643981329) (lf 47832447049751) (lf 47832447049751)) (lf 16980091067) (lf 52232909938719) (lf 8523751521)) (node (node (lf 10625473221738958618640) (lf 109963645616186) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 56629748359235) (lf 108203214755541699262988326) (lf 3408183)) (node (node (lf 129204361732267) (lf 15435956326) (lf 129204361732267) (lf 129204361732267)) (lf 7449731143) (lf 1071985919098699946) (lf 3457387))) (node (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 105015642841239) (lf 136354006221000) (lf 7852564533)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 11732696719070832476190) (lf 6510338081) (lf 3514795)) (node (node (lf 55528894275619) (lf 125357748158536) (lf 55528894275619) (lf 55528894275619)) (lf 8486466157489704943750) (lf 62129454243913) (lf 3162439)) (node (lf 12684992683) (lf 1728595) (lf 130307900350669) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 102762974726248130400632852) (lf 61030076833871)) (node (node (lf 12013707411) (lf 16912449543) (lf 12013707411) (lf 12013707411)) (lf 2039961) (lf 999919527894007962) (lf 8523833451)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (lf 13624713411) (lf 15504007363) (lf 3408153)) (node (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 12175328513094859710530) (lf 128108608430249) (lf 3424599))) (node (node (node (lf 319495) (lf 1089632) (lf 319495) (lf 319495)) (lf 12282405043) (lf 999917878962176198) (lf 974965)) (node (node (lf 46732801187861) (lf 14362484822) (lf 46732801187861) (lf 46732801187861)) (lf 855787295844155546) (lf 138553297944732) (lf 115457101795695841518534718)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (lf 55531042086981) (lf 130307766132901) (lf 3457321)) (node (node (lf 11342766245) (lf 15704342624) (lf 11342766245) (lf 11342766245)) (lf 13758980293) (lf 109412288167125515646877738) (lf 3457381))) (node (node (node (lf 1417349) (lf 1105937) (lf 1417349) (lf 1417349)) (lf 12685058213) (lf 66526963769429) (lf 1859795)) (node (node (lf 118209782145171) (lf 17046683665) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021037) (lf 140202699612375) (lf 8121098337)) (node (node (lf 87650737709102135901454371) (lf 12483035194) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56630687883331) (lf 131407143297191) (lf 3522871)) (node (node (lf 102816082649251) (lf 15704391786) (lf 102816082649251) (lf 102816082649251)) (lf 16040730831) (lf 62129722712141) (lf 3482023))) (node (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405033) (lf 1794139) (lf 8121147479)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 17114325179) (lf 106389051217826615441096736) (lf 3227913)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485877768) (lf 57731273269289) (lf 3408201)) (node (lf 12684992677) (lf 5704933395) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 12214902838) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 1761367) (lf 140203773485263)) (node (node (lf 14161207443) (lf 10200743953) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 8255266875)) (node (node (lf 10805813403) (lf 12080283700) (lf 10805813403) (lf 10805813403)) (lf 14161600707) (lf 8634112179769926238370) (lf 3244315)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 129207314784459) (lf 136904835670185) (lf 3359067))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 12550856883) (lf 999917328870719638) (lf 958515)) (node (node (lf 810733704834072708) (lf 1187936) (lf 810733704834072708) (lf 810733704834072708)) (lf 33539064504365) (lf 53332690034767) (lf 17114579134)) (node (node (lf 10671579287) (lf 12214599734) (lf 10671579287) (lf 10671579287)) (lf 125907571876035) (lf 1062977070778040484) (lf 3178801)) (node (node (lf 25841543503907) (lf 17046683744) (lf 25841543503907) (lf 25841543503907)) (lf 15906513101) (lf 131407546245291) (lf 3408231))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 66526426865689) (lf 8389599349)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (lf 16980091037) (lf 140202699579599) (lf 3219847)) (node (node (lf 11476983971) (lf 12483166266) (lf 11476983971) (lf 11476983971)) (lf 118210990497987) (lf 1071984270166769830) (lf 3178813)) (node (node (lf 1053937981860438178) (lf 16643981424) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14966972615) (lf 59930565189677) (lf 3473779))) (node (node (node (lf 401425) (lf 786439) (lf 401425) (lf 401425)) (lf 1499289) (lf 104576584816600607743361050) (lf 8523800631)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 6778806339) (lf 3260685)) (node (node (lf 125906229436579) (lf 14630469716) (lf 125906229436579) (lf 125906229436579)) (lf 128107668906183) (lf 66527500738633) (lf 3342667)) (node (lf 1433647) (lf 6107586579) (lf 1067481769849749676) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1106053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14698569875) (lf 69826572574827)) (node (node (lf 1712273) (lf 15436144742) (lf 1712273) (lf 1712273)) (lf 1482905) (lf 121510733439179) (lf 13872496543863466164312)) (node (node (lf 837756402579759250) (lf 11275075624) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371806279240076607646) (lf 7181459523) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 917588) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8560262142083443769480) (lf 62129453998121) (lf 3391829))) (node (node (node (lf 1122437) (lf 688133) (lf 1122437) (lf 1122437)) (lf 3959857203) (lf 103367511405016791359471638) (lf 1144045712696787118)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 103916399583387) (lf 68725987057749) (lf 16980476124)) (node (node (lf 14832607389) (lf 126455917625396) (lf 14832607389) (lf 14832607389)) (lf 1613893) (lf 107598678058756990325784612) (lf 3211553)) (node (node (lf 8486285992611741450374) (lf 128657491050586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 981897982156300482) (lf 1117020815994978472) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 16643981317) (lf 110512261243017) (lf 110512261243017)) (lf 6863008549520194945170) (lf 48934106603545) (lf 1007715)) (node (node (lf 47832447000599) (lf 15704662122) (lf 47832447000599) (lf 47832447000599)) (lf 12685107381) (lf 53332690001951) (lf 8523849825)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 1026932878448541828) (lf 57731273252903) (lf 3506485)) (node (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 5436465223) (lf 1071986469458690218) (lf 3359083))) (node (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 11437512784544503480342) (lf 119311441666201) (lf 8389566549)) (node (node (lf 10330573015638421438472) (lf 119856968712216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638576148527) (lf 6510338141) (lf 3416479)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 57731273498697) (lf 3178821)) (node (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 101553901283135817486237712) (lf 68727060930637) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10200743941) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 64327135043605) (lf 62129856897103)) (node (node (lf 5570224147) (lf 1106032) (lf 5570224147) (lf 5570224147)) (lf 16711590041) (lf 999920078253867162) (lf 8389615723)) (node (node (lf 2214830107) (lf 11275206696) (lf 2214830107) (lf 2214830107)) (lf 5033730115) (lf 15369789635) (lf 3178773)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 58829979639883) (lf 128108608659625) (lf 3539285))) (node (node (node (lf 1105927) (lf 14630469637) (lf 1105927) (lf 1105927)) (lf 3691405347) (lf 119311441748167) (lf 7584210993)) (node (node (lf 29139004497941) (lf 13422960712) (lf 29139004497941) (lf 29139004497941)) (lf 102816351084699) (lf 139103053766813) (lf 2089087)) (node (node (lf 6375612447) (lf 138550545711156) (lf 6375612447) (lf 6375612447)) (lf 55531042021443) (lf 128108474425541) (lf 3227943)) (node (node (lf 10920940892388331929636) (lf 139652607492186) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5167996997) (lf 109412288176133265261609002) (lf 3375461))) (node (node (node (lf 1417361) (lf 17046683653) (lf 1417361) (lf 1417361)) (lf 11363716796102272647188) (lf 66526426882121) (lf 811059)) (node (node (lf 118207768879251) (lf 16644186232) (lf 118207768879251) (lf 118207768879251)) (lf 103916399665325) (lf 69825364451407) (lf 8389599345)) (node (node (lf 725166411895472272) (lf 12482936890) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630151028807) (lf 108203214782563847118569510) (lf 3424567)) (node (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 1941613) (lf 3285391))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 100617327796375) (lf 119311374549144) (lf 7852433461)) (node (node (lf 50029859676187) (lf 128653061865496) (lf 50029859676187) (lf 50029859676187)) (lf 12819325111) (lf 6510321745) (lf 3547567)) (node (node (lf 29140078370853) (lf 126457259802696) (lf 29140078370853) (lf 29140078370853)) (lf 1646665) (lf 62129454243881) (lf 3211591)) (node (lf 15906218155) (lf 5839167571) (lf 130307900350637) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 12080021509) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 102762974708232082422267924) (lf 61030076833839)) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (lf 16711491737) (lf 1810525) (lf 8523833435)) (node (node (lf 6241361941) (lf 100067638165556) (lf 6241361941) (lf 6241361941)) (lf 14161584323) (lf 15504007331) (lf 3490073)) (node (node (lf 56628540137507) (lf 128657222615126) (lf 56628540137507) (lf 56628540137507)) (lf 120410416455883) (lf 136904835899593) (lf 3473751))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (lf 12550840499) (lf 999917878962176150) (lf 1007733)) (node (node (lf 83417800140907063963435012) (lf 14630469649) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846779546229620890) (lf 138553297830044) (lf 140203773386943)) (node (node (lf 86441664369572614550798358) (lf 12214501430) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 97926681079912863791333380) (lf 128108474179749) (lf 3506473)) (node (node (lf 15637749927) (lf 917600) (lf 15637749927) (lf 15637749927)) (lf 14832738507) (lf 109412288176132714901618730) (lf 3506533))) (node (node (node (lf 1679493) (lf 1187975) (lf 1679493) (lf 1679493)) (lf 12685058197) (lf 53332287332377) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 17046839422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021021) (lf 122610245099679) (lf 3162371)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (lf 56630687948871) (lf 1071984270166999238) (lf 3359035)) (node (node (lf 129205167055019) (lf 136355146301546) (lf 129205167055019) (lf 129205167055019)) (lf 13893198023) (lf 62129722712109) (lf 3359091))) (node (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 12282405017) (lf 52232909840411) (lf 8121147447)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 17114325175) (lf 1859683) (lf 3178765)) (node (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 99135754527527676485861384) (lf 66528037642341) (lf 3457353)) (node (lf 15906218149) (lf 6107619411) (lf 139104127590573) (lf 3391869)))) (node (node (node (node (lf 73733) (lf 12482723845) (lf 73733) (lf 73733)) (lf 11879702701) (lf 48934106488855) (lf 140203773485231)) (node (node (lf 12013756563) (lf 10201735192) (lf 12013756563) (lf 12013756563)) (lf 94905178115550791936065562) (lf 51133398294605) (lf 8255135803)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 15235342531) (lf 1876069) (lf 3277083)) (node (node (lf 100617059360931) (lf 139652339056726) (lf 100617059360931) (lf 100617059360931)) (lf 120410416439491) (lf 1117020816129425608) (lf 3391835))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 12282388643) (lf 1777753) (lf 1007735)) (node (node (lf 1237015) (lf 15301640209) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 69825498701915) (lf 140203706269886)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (lf 125907840311491) (lf 1044961022799544484) (lf 3375413)) (node (node (lf 58826892337187) (lf 126459138850916) (lf 58826892337187) (lf 58826892337187)) (lf 14832738501) (lf 130307900334251) (lf 3424615))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 34638307581975) (lf 66526963769417) (lf 8121131109)) (node (node (lf 48930482233367) (lf 102264782405656) (lf 48930482233367) (lf 48930482233367)) (lf 139100905971885) (lf 140202699579551) (lf 3227907)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 127007083520195) (lf 1071983720075411622) (lf 3277117)) (node (node (lf 1053944579064430763) (lf 16912449648) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16040714439) (lf 68726792478765) (lf 3506547))) (node (node (node (lf 663569) (lf 1106016) (lf 663569) (lf 663569)) (lf 2039991) (lf 104576584825607806998102042) (lf 7986798679)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 6778806307) (lf 3326221)) (node (node (lf 125906229469349) (lf 786516) (lf 125906229469349) (lf 125906229469349)) (lf 8560262142083443769540) (lf 66527500738601) (lf 3178833)) (node (lf 3288719403) (lf 14698602707) (lf 1135037413930401964) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 1187845) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 981902380672499858) (lf 62129856929871)) (node (node (lf 1204243) (lf 15704342535) (lf 1204243) (lf 1204243)) (lf 2039989) (lf 121510733439131) (lf 16712016089)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564861) (lf 7181459491) (lf 3326223)) (node (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (lf 8560262142083443753096) (lf 66527500509225) (lf 3424597))) (node (node (node (lf 1220741) (lf 1089620) (lf 1220741) (lf 1220741)) (lf 3557187619) (lf 103367511432038939215052822) (lf 1144045712428351662)) (node (node (lf 46730922074131) (lf 12215001142) (lf 46730922074131) (lf 46730922074131)) (lf 105015911276715) (lf 53332555767837) (lf 16980476092)) (node (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (lf 46734143692867) (lf 107598678076771388835266596) (lf 3277089)) (node (node (lf 8486322024707295297670) (lf 14630649946) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1053955576194228418) (lf 1925227) (lf 3440993))) (node (node (node (lf 6198790635083801870468) (lf 16644087928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482805) (lf 53332287348809) (lf 1007699)) (node (node (lf 47830836371475) (lf 917521) (lf 47830836371475) (lf 47830836371475)) (lf 12685107373) (lf 52232909938767) (lf 8523817073)) (node (node (lf 53328528793625) (lf 138550679928886) (lf 53328528793625) (lf 53328528793625)) (lf 1026932878649892996) (lf 108203214782563847118798918) (lf 3522869)) (node (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5302214727) (lf 1071986469458493610) (lf 3391851))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 12819292327) (lf 136903762043033) (lf 8389566517)) (node (node (lf 10268893321) (lf 10201333784) (lf 10268893321) (lf 10268893321)) (lf 34638576148511) (lf 6510338137) (lf 3449251)) (node (node (lf 29139809902627) (lf 119860189937736) (lf 29139809902627) (lf 29139809902627)) (lf 7896134315035445444742) (lf 57731273498665) (lf 3195205)) (node (lf 7315365933) (lf 101553901350691461298487312) (lf 68727060930605) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 102762974726248130400632900) (lf 62129856897071)) (node (node (lf 82814444134824463330082835) (lf 16643981319) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1384601) (lf 999920078253801626) (lf 8389615707)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 5033746499) (lf 15369789603) (lf 3195157)) (node (node (lf 56628540153895) (lf 14362083414) (lf 56628540153895) (lf 56628540153895)) (lf 58829979607107) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 3959840803) (lf 122610110881991) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 688145) (lf 46731190542357) (lf 46731190542357)) (lf 855787295844221098) (lf 138553297944780) (lf 8523800687)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 130307497681061) (lf 3375401)) (node (node (lf 10920940888539839889416) (lf 15301640288) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 5436448837) (lf 109411845445267746617638954) (lf 3391845))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 12148170917) (lf 48934106505241) (lf 679987)) (node (node (lf 118208171548823) (lf 16912449553) (lf 118208171548823) (lf 118208171548823)) (lf 103916399665309) (lf 69825364451359) (lf 8389599329)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 56630687899719) (lf 108203214782563297027211302) (lf 3473719)) (node (node (lf 129204227498147) (lf 138553901154406) (lf 129204227498147) (lf 129204227498147)) (lf 14027448519) (lf 62129722712165) (lf 3408241))) (node (node (node (lf 1695903) (lf 688135) (lf 1695903) (lf 1695903)) (lf 855784546461073558) (lf 136354006220952) (lf 8523817079)) (node (node (lf 32437539397651) (lf 10201464856) (lf 32437539397651) (lf 32437539397651)) (lf 12819325103) (lf 53332555735073) (lf 3383707)) (node (node (lf 55528357437477) (lf 128656283091016) (lf 55528357437477) (lf 55528357437477)) (lf 99135754527527676485877828) (lf 66527500755017) (lf 3342663)) (node (lf 11879686309) (lf 6107603027) (lf 139104127639757) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 12080685108) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 102762974726246480931749908) (lf 140203773485287)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 53332555817045) (lf 8523833403)) (node (node (lf 6241624093) (lf 102266661453876) (lf 6241624093) (lf 6241624093)) (lf 15235326147) (lf 15772442819) (lf 3522841)) (node (node (lf 56628540203047) (lf 14362214486) (lf 56628540203047) (lf 56628540203047)) (lf 129206509478091) (lf 136904835899561) (lf 3490135))) (node (node (node (lf 1122439) (lf 15301910628) (lf 1122439) (lf 1122439)) (lf 12148170915) (lf 972895731106496662) (lf 958563)) (node (node (lf 99516339626131) (lf 14630920282) (lf 99516339626131) (lf 99516339626131)) (lf 855786745484361882) (lf 1826911) (lf 17114710238)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 97926681115943859833552900) (lf 130307497435301) (lf 3522857)) (node (node (lf 8560081976655523119240) (lf 16643981408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906480331) (lf 131407546245347) (lf 3539301))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 12148056213) (lf 66526426865737) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980091061) (lf 140202699612367) (lf 3187075)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 3391803)) (node (node (lf 129205167022243) (lf 138554169589866) (lf 129205167022243) (lf 129205167022243)) (lf 14966972619) (lf 68726792478821) (lf 3391859))) (node (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 16711606453) (lf 104576584825608357357961290) (lf 8523800679)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 17114325167) (lf 6913040483) (lf 3195149)) (node (node (lf 125905424130211) (lf 139651399532616) (lf 125905424130211) (lf 125905424130211)) (lf 119310502125765) (lf 62129454227529) (lf 3490121)) (node (lf 15906349229) (lf 5839151171) (lf 1135037413930598604) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (lf 797232803100295312) (lf 103367511432038939215151174) (lf 140203773452495)) (node (node (lf 14161240211) (lf 11274616849) (lf 14161240211) (lf 14161240211)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 2072701)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 14161633475) (lf 107598678076773038304280644) (lf 3375389)) (node (node (lf 127005338427555) (lf 14630518874) (lf 127005338427555) (lf 127005338427555)) (lf 129206509461699) (lf 1117020816129425576) (lf 3440987))) (node (node (node (lf 40134926082057) (lf 15704563818) (lf 40134926082057) (lf 40134926082057)) (lf 12282388627) (lf 53332287348821) (lf 974947)) (node (node (lf 30238247673875) (lf 15302008932) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860085) (lf 53332690034719) (lf 140203706269886)) (node (node (lf 14966579355) (lf 126456051843126) (lf 14966579355) (lf 14966579355)) (lf 125907840344261) (lf 1062975421309026468) (lf 3391797)) (node (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 15906480325) (lf 130307900137643) (lf 3457383))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512784544503578662) (lf 53332287234073) (lf 8121131093)) (node (node (lf 10330573015638421454868) (lf 109961363914776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139100905971869) (lf 1004422578034032798) (lf 3260675)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 127007486189767) (lf 1908841) (lf 3277119)) (node (node (lf 1417261) (lf 17046683760) (lf 1417261) (lf 1417261)) (lf 16040845519) (lf 68727060930661) (lf 3539315))) (node (node (node (lf 1187977) (lf 15301640199) (lf 1187977) (lf 1187977)) (lf 16711606441) (lf 122610379350227) (lf 7986798647)) (node (node (lf 102815008776339) (lf 11274977320) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 7181492323) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 15301640276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7969930299079227113608) (lf 57731139051561) (lf 3211601)) (node (lf 4228259887) (lf 14430134467) (lf 1135037413527748780) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f2544c7af0a922a1e37287ba950b08cc32c47478dda1d1a541c2d900b92a0620a8a7f8dd61e2a53ec41514f71ecc3e9878894f3093453bc78b14eb1eac3a24a738ee629c63fb878494df289c3a14a6d89a610ea535c6d3108129a62f48a4c94cf08fc11e80188e5b1f8439647558dde1d5252ac6e514a91cd63bb873494ab1e1452a4a658042007c143881514b60932531c5890d111dde375877694c317a43534a5f86aa107c1e6854694bb107c35987930fd21ffa52dc66d104929662ca868894af19f41fa84c706aa107a52ac4151049294e1f7841494a313c44184a4f850e2052526c2d70d4d292e1b0858f08c615643298436949319843424a47844a0afc1244a458446063c126854b0e7a290e3fd87b8948319a41988524947f13dc2904a3d8d320fbc3284a1d876a287251dc53d0a760efc1a04a3587ba28d251cc1d70b9528de27c85cf0b591f163fd87c4946b085c0394a338a2a0062152c603136103fe07f89b30d1a26e41528a2f85961aa250ec3b70d490a9607f89b30d2626ec34689b90d32267c45d887d106612ac256805d05a60a9451786bb143a120c518c1c9056528be17f82fd00e50a96152824310fa20cc12080190cae03fc4d98699133e1a4c4dd84d7073a124c15486ba854b03fc4d9868d13721a644cf84ab117620cc256805d05a628bc15282ae945f03fc4d9869305e626ea516c61f0d6d28ae28786589453032c06485be93e7239c05889208f7f097c2a4874f8e9e1c063e987be8b7f06540cb839793e60012152c1ed0d4d074612481650a7d03fe1cb89b901fe0a942df81d1117620cc38082d500ba0ed4352470181fe0a942df83970d4e26e21cbc2a501fe07540eb81d1117621f4419868b0d1e26ec4cf83a307420e6c1cb801900e60174380810304860bfc09282b08e030a9407f81d503ae22ec43e88330d161a3c4dd899f0746287400c839982061232152c0ff03ae21f441982a50732195c1cb899f0d2a26ec38082f30561289e37487b2944b03141304a1f831e097a50bc4230826284e50b878e8e0320cc43e80ff03ae0e641cb899f0e021a544dd82ab0d711c06419887d01fe075c1cc8397133e1a3c4dc82a514450e6607f81d503a222ec43e883307321c044dd868b0d2a26e44cf8101020603f40398a0913fe01742e184ab07be122a380c39901fe07540e888bb10fa20cc50989b90d1e267c080810301fa28743808a0900ba122c1e085c294270a943548399117620cc08f89ff054a1a9a1ccca130732124c4cf86950d6e26ea509c0ff054a0e64249899f0d1e288c4dc4399854a03fc0ea81d703a20e644cf86950d1e26ec4dc8a1f1426288e2dd86a6943f16f43534a138d720a9c32c4399917621f44198491143a26ec34589b9073212b402e42a581fe07540eb88bb10fa20cc1528a1313760b2c4dc868f133e0e5c2498a1d89b2135c0394a178dde1e0a502c00502e62812509c0ff054a075c0e888bb10fa20cc34586951372267c16a805d073312ac2488397880a100c00c40ff917620cc07f83990ca6195415a8397142626ec34586951372267c16a82d309222856255805c94270e5c07f83990caa0ad415b8653117621f441982ff05fa1c0403985c7144226e4347899f09ae124a1cbc0ff0732195415a82b7117621f44198a1513760bfc17e8073072e0e8450f439981fe22ec43e8833142626ec51187010b960e6415a82b30482090c50e8018873321f445d8a131376288c38085cb0b8a03fc4198a21073226e4347899f074201cc17e8a17056d288e50989bb01fe22ec43e883305fe0acc15b86570482090c00c83990b9228844dc868f133e13642494a2185aa27fa1ccc8bb10660e8c1cc8a1f933e1a3c4dc82d505a60172509c0ff117621f4419868b0d2a26e44cf8a130746285415a8a178482090c00c4a158d1626e416a8a16942717244ff82d5095a0ad432b849081ff22ec43e8833142a047450981010206282450c870113761a2c50b89b913fe03fa50cc5c50b9607dc1db805c9427285408e88bb1066267c50c868f1425285645d8833142a040c07d899f0d1e26e450dc9ff0d4d2856419887d1412286c12082a9003228544cf8a1f0d2a04fc35d89ba942b22ec43e8833020203f450583a313fe172c4dc868b1429286e419887d141222ec157813d143617142e583b7143a006450f80fd0742017403981f50426058a50fc99f020e1a3c08f86a91371287645d887d07460e7c4cf80730d2a0bf44dd4a1b827a22ec43e8833042e01cc30d83d9137603fc34586951372267c07e89fe9433267c34789b901fe22ec419811d05a601741da899f0d1e1a944dc4a17917620cc34586951372267c169839b00b903fe45d887d106617242e385170a32006408180ff133e1a5450ac9bb0e03187430d80728def1c0436dc0490db61bda509c9ff137128463018548941f1b5c0558a0d8daa0012505c51707461722504c5170a320062503c005140b012436a87f10de9280e3f886d494031fec3a449ff8be217bc02e49fd846a0b1415849fb8cc209224fcc361086527de198896893eb19f42a349f380be1b643f9870093e31c0402f49ef862e0c4c2e149ed81a210da4f5c9eb138627342b089da93d727ac4de8569138127ae2b185751395279e4f389e993d225e4224897c93d3114c221898e93cf261c4cc843f136d) (q (ReplayFast.packedGroup 6 0x1eba139c4230d021eba06cc8b1096e12540308855117609cc466829304fa0362139c8b3087e02f41f6808500fe197c3398a1708461e3c13986ef114a1e0c3f180b1081e2274192828f11422b945244273817a22cc1f6808500fe018442a865f0ce6110c211878f0dde1e0c3f1840f064a09cc06c8289160909ce19288b3088619cc32f808500fe09cc582c68511422b962af8587070e22b250bc3ed0cbe19cc50b447f809e012c23f84b0951720843f148518cda2b6a240c0c508450c863c18681018a1bbc3c78422863f2bfc125416180ca018c02686b90d6e1a9c3528321054207640af8161063e170a190c065009e171c2e2848106420e923c2c331081d1ba642888ba8daf0fb420745278a4e22c445d8075118a13e428e843d009e013457285210f661ba43c486f5092a129436b88d08a4f2b5c2938b050f0a12dc234889d00ea23242bc88a104fe229c06286bb05160b8c4528223049a2a2c1304b058d02229c464857904fe22823c2c78511912bfe410873c8f0b10f429388b108d2227445d851d009e01342bc85fb11420fb43c286ef0f061bd424a84a515e31a944684ad7956a22ea567c4050209214636588c88a4f22b4462843d00ea149c4584807818a229a3dcc6010d6d1ebe13e88a68f0b1e3c21180c504fe229a293c4f907da0cc420a87890dd21ecc57285268deb0fb420946e5874e124a36bc5fb0d491b562bb88c880eb01d458488cc84ab2324043c6d1117501d621e80750dca1f9404388a104aa19d413c88a684ab19745678684812b18442a440878cba05c42be8b0f114901d6584807515fe22840b888a508360a14237407595fe22840b888a5050a2c244668ad70f5e2bfc450817102de05a458488b311622274466857d114a1e14462843d00ca013c025880b0f72028c12a80b9002a021c04a8091074e22ec32e8b0b10a2201c03a8b05065a001436a86d70dea0124253841307de22dc24984d315e12c1627c851f160a173424a86aa8f7323143d78b09119a197457f88a10afa05c40b78169116222744528785087a2c443dc8325160a125439b4b1182e222940b2865716251ee657f88a102e222cc4528737087a2bfc4508171114a2c24466865d0afa2c3c462816509f201940308855009e012c25887b909020e9c18c82d704b208cc04c843a961f1a1433a8b0e8f73233445087e30dde1ee45888b1385ae0962588c8551016195411b82390466006445383230cea0d241b188c1031e152a587c271114d2c361f883f3140d2c2e27c85d90666147a582c4f90a3e104420785d916092c2657f88a102e22c1e14388a4960b0fc458247498e921fec3884b0590a2201c03a80a7015e281a581c69b04561942580c6a50da2234257fcae90522233257ec46315f11b663f986d88def1bdc02f4afb818a098a57cc8ad066222c257bc66911612bd620c836e95e7088c13040ad815a092a578c6c911a92bbe338868495db2ba44664aeb8dea0122574c8c915cf1b4c45d4ae58b9e2322571c2f306112b8645d8adf91a21b444644add887a118c23488b3113a2b6e1f68ad98162104a56bc8d10d9e22ea56ac3310a3d2b4e53e851e941b1b5c5064ad1869e107a566cacd0fd92b3e2ba88c8959b29fc2094acb8162092a564c331158f147c55fca7b081d0c7e32c831f157e12143524ac5837e071423c847701e603dc1c7838b140d2b0e31f863302e22b0c53785209587190c31980b102e20932560c31307660d1204cc09901a92a0e16d8a82957f28741d24abd8d6e1aec17c8a3495770ef41a04ab992d2118c4c74ab7877a0d12535ca6b156e23f42bc896a956f16142bb890694d729ac4e04aaf955217cc2fa8aae956b232436588d49567157c014802b104615cc2bf883b106e2ac6284853c955f285402e8aad85b61aa2554c6a50d4e0b6450a4a9d807e0392535c9710afe2432532c3fd0926122c21d8097095a041250ac4ad1429296e17a86ba94a30d7c2aa47758fa61dd2527c1f300b9292e538841081bb211406e829310191e4e3f487929053284c20f48218ff61e3a3f3ca430f591d7e38287cd0ebd1cfe1a785468e27142c32c470787d610ea06ec0dd14d51b8e02f86e30e0d10663dc87fb0ee1037606e8287102a09f440c82230046007c00e8a65104a1cfc3a286e50dd61c4c3c580e514a2104206ecaa901ba106239bc2d70d511bb6376873681bb20a4143881504fa206411180dd04ba208439886e50e7e296c52740dd887a02f406e8a4b0fce2a72555c4f70a8d14a627b854a8a47148c31b85289553112c4184aa7953e1cc2552c4db14592a8e1b08554952f084c039475b8eb60b0a410c43d10421a24010801d0abe166c54b4a4f8042007c1268a4e94ab1fdc39f4a4b8046007c00e86330c82292c0728a550e252a863b98a9f8fee1eba20cc41910892a76010801d0d120a1c148855f102a204411181af04be2a6e500872e8e2b1eac38a47e788321f9c4224a4b904a115441847e7887a1a243f388219042117c41847e7830e292c54d46e78dce1f9a38cc7f10e312a6e41c859b031e204220cc46110611046208863908312a6611d82cb05612a5e0d78810952b1d0c0d787338dd21cca549c6510e7a1fec3ea4a918bea0172535c84514d620c23fac7f70fe92a3e28485890aa9294e011801f14a52a3623186889517280439e49fd85e6) (ReplayFast.packedGroup 6 0x16fa04fc09d013d2af601e8abc960f1a045a7423d847a2d5255dc567160d291e3348b0a87cf199c523421b80f6086a0a5c07902950666019819886af00d41ab4359806a0d6219ac0230669010600e804080fb01f41f343e580fa0f92021c01d008502d600f80b4956f00ac55d43e980562ada04cc03901310dae01e836a86cf00f41b34369807a0da21a1c02b0685087e04283e88173009c05c40478106087a01bc037008d0536040814c946b00f451a40d58072035206bc03901ad068e01d81a2868300ac1a04185805206120d3c03b034d069601d81a4868b00ac1a2434780560d1a0c0c0290301060e014818282ff00a40bf4137810204da59bc3b3166d2b060158ac097130e84245436586ca15725c3c98b0fa71b144be47cb8fa61f2a3a0c7e90e811f1e3fb87c6970b130c2134b83823e0ac237fc6ff00bd2d9e4be829116cd2e060f681da866f0dcc1ba830b066d2dfe24c897a884f088c34080c504c61e3c2134b7d8fea1e425bdc6d113112de627b897e8db31b640024b7793162dd6365897c96cf2d9c4c347678fe61d9a5b9c2cb0d4d2dc6368897c96df173c4c14b6d8da625f23afc0c511c1183633f81950a061522175c60d0c1e017c3af82ea96d70d6c21b4b6992fa2d9e369898496cb0ff432c4137826e046c0a647f18fe2151a5b1c98b16c325f45afc6cb13092c26225897c94330fd44bd47f18c9610922fcc2b7055e047450c45f78bee016c2fc409f813e2c223b5c7f10ed52d7611582e905352d6e5ad867b0d0226725adc9370cf225225acc9310d02253a5abc9d10cf2264a5aac1a104dd2d4e02c80570bf52d4624581f7023a287402e4b4f818a113c2124b4d887e1b5a51dca3b169700ac29e4ac989ee2b22563c3ef08a22b1a3ebc7d70ca12d265398370952f00ec54b478588a20fbc3c24b47844a088c4984b458cda19ac4bf4a3d866228f428f8a270fb52d0e18184dd0d752cee0b88b3b160d2d064488072960713dc27c89c88dd71a0458186eb01752a9e55381ae8dff1fc437f4b3b94de092259bc313074d2cae2a387e70a3d2c7e32886eb083d2c760498aec94cb08941244a09881e29ec292485585f609ba3d9c67d16751ec659c841e8127012c45888bb087e024c24a8ad70d760b8c143827d114a229c3368b2b09011e1e2b0833106de29cc20746e5844628922e0c5610a3d11fe4148658863b1fa43c3426d94f6147a135c23b0cb1021e04388d084d31fa43d8404b963e024c030880b10aa22cc1fe8ae9119a2b841348467009610ec18e8659013209b423f826b118111fe42a880b00c2024c58f88b315c22ba446683fd063a1964025843b04d2119c04c826d0a862c7445d806300ca188c35f8ab4863b22cc0498ae9119a2c7c1fe804b087609a423188ad08ce227421e88b100c22154032804f092a13d418e88c10b821b943d980d50a1a11fa2e0c093163e22cc1fe804b0876202c42a8a09012e124c2e08b368f670ff421d831d118213d423188ad08ce227421e88b100c22154032804f0dca0354532847f917e19a457e856500ea14943d987d30f121044058827711490c76032804f08fe1444372404b91662ba4466826908c622b421e88b1117621540328349009613d418e83690a22142446488c5117e0f8c3348afd0aee173c1b78aa10a3d012e58f88b307fa024c32c8b430926012c1548b4115ad2d0e04988b315d22334134846311762154032804f06320e9c1b48b3d156909a60498b1f11662ba44668ae111762ad41fe843500c22154032804f0d761adc1348293060e035404c86a70dca16dc32c47538ec61d4a532c80b10aa00645328a2a8dcb005404b86e49683024c35d404b80c2012c533c09d02092996405885514cd09b61fe843b01a608ec11e8a6507460062135c06300ca1964136826b0aba1aec3124b3f8a122a1259ec6170d6d2cee20f854716731c043ca4b37812622ec35b8ab48fa31f4c3e84b35869e2cce1f1836e96631a9c18386ba94eb018c032850b0a12188a3c5c78b14ea092a597c5cf164d2cb60098017080d2cae06286810162088c37a8261165328043c14b2789f21482592c58d0a71097612e854c96470984514825e8e071c0c02f4b21869e109258fc04b009e12c258ec06110aa09ac04c47a98f561ea2505c5cf0a410ab632b83a314160ab42494a03800a280c3914b1b846a0ac258cc6d311992c5e30184ff0a8d2c56171825e96230ae42e686a6961f180435c4b098dde1962583c66b02e228fa049c04f0096024c56b84d309612c162c4862695cb021403f8add86c2163c2318384959b02c41264a87831e1522519c18f0ca2152454387d68e9b1fa43a647bd8fd21ef250bc66902e209245378a4084e7197c22d80b1159a1a12049c8bb012612dc0748495052609ca414c04d101605640bf4273916222cc45d843f113a11b458383ed0cda09cc56e478f8f2e1eac3a840e981d22332377c013002a146a375c7910fee1f5a240c293113911fe42a880b0a2628ca049c09315d903a636988c881b320a437a40bb8d021202049c0d908fe22cc25b8495009e012c45d84b5160e1a24458843f010201fc025880b048e19b4377889d01d20a0414a80a30176024c45388a10dea1964111878b0dd61d14126824b02e20ae445f852b0d4d1bbe336843f07da02c437a82738f061bbc3c78273018a))) (q (ReplayFast.packedGroup 6 0x31561f7840e98a7141436e4c518a12168a0ffc1ff0361313e29d853f0b2a0d02626c3f7083d312e410877098930fb420f4c478eda0d5a4fcc46313f131160568bf90db5310e1e7821e8e4f1c9c2454c418a7e21642e44c3f89462c3261dc405047e196224dc49b187530f64ea84f9138530ee07984788e4f04fc248405f8296017c3934bbb806a00bc5dd886a9873162c5514c378bd21aaa61acbe113e130ce1a48372986317a429f40ad844a0af40564c2f8e0215325e1c22b17852dfe452800d0022003c3ec412b894a2dfa071c1330256038a616c00f0f5530ae00787e098531d1438a80e0984f059c50343f387e602ac2094c258e021c12611c3cb083d0cae37f832b13e1308627c8926983f249c3028928983b125460dc2b90d51306635486a70bea2852195caeb06561b6260bc4c317e513be4da86051365081e3a2871514fe1d0c3ba8a270162115401f8331040e2a742778374982b142c29d4c138a122a3c1b18a3a98231bfc4f887030dba2bac5f0832a981f056c0ec4c0d955a27fc5544a5988d22962605c3ed1339302638487ad0a410fc62328361086d081e198857f081e192c52042018402081c0d6432b87e20cac2074c078662148a602c4631771300e4e08605137d300627c899497ff0a4c13e88da97fb1a9c35282d9142a09f440d4aad895a2ab25fdc0b1101f0a4c4074bf9857605b45324bf788d22ee25fac3f10a0a1c2a5f9c3ed08452fc61f6870a97df089415e80b304952fb609c830897d70044006803a97d300fc1ba4be782e2148a5a8c6a90d4a2d442464be587ae2cda5f1c503072d2f8625384a30db52f561128bd48813093432584090a492c360b3816d16192f7e537824c94f302c453c8ad89407280c0a54ad988aa2b62068c0d108692f762828bdb87f21e5a5ecc18d03160e5a5ebc53d0a7207d40bf4bd5857605b44fd4095831e02525e9c27d12652f4600f802104992f3e3ac879f158a0a625e6c50b0bd21a943538539077a2f2e09284b09793068c00b815514752f1e5e3897d088225a25e3c43f088e258a5e2c34f0f652f0e174826097830f741b34bbf8176250a5dec0f7140d2eee1f183729773163c34448b7916e0044006800f0f392ede19a8005800a1da25dac4f709f2260430b898297671d4c12f4bb18e561f1456285ac825304a4045810d01f12ebe34b869d13592eb635286a905b627fa5d5c18703612e9e27e84fb09ee00d420786f5066202ac5d34ba9806a0f1c5d3c359000a1dba5d2c4a30666103a5d1c91f097224725d0c97d12f612e44bc4b9f863a1e7a5cec6970d2a25425cdcb9b173a267c264898e973b12f4261898c973726ec4ce84b913592e66115825e8397072c2e34b9789b6137400843d187a20f6c1c245f983ae17e25cac6030b592e4e09c814c9723084410a8162971f067c2ae4b8d80e20f5c5c5c5cb10ba07625aac6910d1a25625a7c3db07ae0c8a5a5c03d007210da59dc6d111dd2cae1ed836a95931a3c34689a4812b13fc33b80949533180c2d54a3d827e04122ebcb030bae147a43ec87d13a6175c4e0489980522d2a44ac3e3007e0dca448c06d09c5223628c82370cb12226035806709c51a2e348868b12c1035e0a180d68c93191c32484230f1e098a442c5130aa90a9615289b2910315e42c189c290fb17442ef89be90f3001c004824490eb1a3c348895090e31fa4224880090db01640824869807a00ec2ae485982ae2162432c17107cd21861d1832290bb170c0f685ca90b307a40bf485382de28fa425c6691479210e2b38b2a905f19a4564401990860062400c82b10011fee41387fa8fef206c3fb47f390961fca3f4c8330fd11f8642387e08fbf213c3ef47dd907e1f723edc8230fb51f6640b87d88faf203c3eb47d590761f523e6c8370f991eae40987aa8f43207c3d0479d905e1e72402c2ed153101ce40580728f3720243cd402d900600b23b0c01b0ec100de0128036808301dc020404380ee010a020c02f0081010e017804280e720140394011802201ca007c00f00e5003600680728033223400c480190ea00623fdc87100311fde43280188fe7225400c47e990fa00623f0c89100311f7e44c80188fbb222400c47db90da00623ecc86100311f5e42c80188fab221400c47cd910200623d5c85d00311e8643480188f3b21e400c479b90a60062034c0690031019e0338018807b00f400c403b80760062016c02d00311d86400801880d701ac00c403980720062024c761009100163b0800480bf1f3402f46e18f9a1b8236fc7cd0dbd1b763f086dc8de71f8437947398fe61ce2387c7f30e1d1c2e3f4870a82a71fa40a947978fee1f5a3b1c7f70f391d5e3fb87568e131fec384472b8ff61e6a37ec7630df9023e3b1808e8e2f1d8c38b46fb8f561bea394c7ab0f411c863d587968ca31f7c328471f8fba1942385c7d90ca11c263ea86508e0b1f6c32841538e52054a37ec72b02a504d6390813482331c7c08c408f8e16023a37dc709011d017e382805e80931bf402446f98df20122370c6fb0091001637080048dbf1b7c00246dd8dba001251cc51914712c8e33f8b22958b1a6c56247878cd21e1a51ec4f91479291633f8a4485d7182c17547f18cfa1fc250bc57f142d2cae3358b3a941319a45044b0b89ee2caa564c5651591297e33e8a5e945300c451445bf8066) (q (ReplayFast.packedGroup 6 0x1f94342828f08b61f5a3dfc01b07d619623a2c00b0012001c1f783ed1005014640d8053001201cc1ef83dd07b20f4c30f861b03b6205c028800b0012001c00c87d50e8a20fc00d805300aa2acc58685fd1626009c40f87d90d361efa3a2c02b004a002c00480070abe15ac3a247bf8016001c00487d509fe1aec33f86010016002400382e30f7e204c14887e10cc219443cb87530f761f9413085470d0a02f420e843d087220023dfc67f031e1efa589c2f305960aba013c01b004e00a4589445d88ba20ca586c02b0016002400380290a82081c59887f2840f157c33f800b0012001c34686cd108e0a443d588790cce081a559c00b0012001c1158b0d05e61e82028c051000e2aca5fec5fd0a7d22663ce83f51055205e039861b107e002430f800b000e1f5400c83d907be206c029805100aa20dc2fd8899108e205c559c6bb15660bcc08248178016002400386bb05e6207c115869b17f6198c33587f3149a205a5fdc5610cfe21e42084899801600240038898961b006c0058009000e08ac11187a1102e0b141574ab387d6002c004800709261e741f787fa8037002400580070036292e3f0889980321b4c41948798c0613fc51948278416011a1d8c65f0de90ebe1d783b10dad045e08b81130de9202e2328434901305ac36e48039002134c3ce474587021f6a278c145027e0aca00dc01b040f0a1c40b411182e2081c126401b90f2006c344800b000e002423387d7104e195444c8837087a118c0588ca10fe6208c1988caf0222104614888128223208c11081711566317a00dc00b0012001c40588370b2e1eac00c85890faa32843f986550052015462785e9107e180c27f85cd17f6208c2af88270cda088440488030036203c0588459007e1044193832f022208ec40f869b10660f8c2788a4b0f061e243c687c50eea1c5c3a385ad06e62a7462281c3069a051c4f844f18442125435482b904961d1438a84f11539292e01f8459016219b440488030036104c1f9864114961d0c3a287750e021c541b98549153a0d340a38bd8949719b44048803003609345f78b0c82231164058866d04422024401801b1036325c0c7867f0d52152424a87bb0f8229c452a87150826092c1268a9d02222c32208cbfb1046209c40784590162002c0048007101620dc00c85890faa32843f986550052015462785e9107e180c27f85970f56157c208881b192e063c33f86a90a92125452587ba88232fec4118827101e1164058800b0012001c40588370b2e1eac00c855f0cda08844048803003608ec40f883307c62fa43b98a7114aa1054208824d17de30fa405cbfb1046209c407845901620cc42af80070012002c65087f30cda0884405805100aa32bc62f8171102616443ea84f70a3e173435286a70962325c12d8bfc98bf0cc43368a41049a192c62f4caf8cda08843da87b714fe1d1c1258c1d08212fee0038009001632843f985950b36163c41b87ab0faa05c45fd87b715761734353827d192d2fee413866d04421d1c5fd824c995b1ae426e84db05ee01ca633cc6701c127d627f89f4863f19b41f6844501620c7c05d4a258d02289264cc00b0012001c2af85890b2220dc00c8c5d0f5521e643c884f9932213a621c38318860e1a64cc833001600240038c9a90f321e464c80070012002c65087f3195a014402a84b109ae1364241807305fa1ae41658cab84220aca595c6170d7121e664c8cad00a2015465586b907be21e43108b2b00e521e664c8cad00a2015443c8b2b89b212c243cc82b0016001c00487d50cfa32b45958cab0d720f7c40f8833195e0884015802500aa01cc30e821f107e209c34d84ff07da10fc43c82330fb219b458f834f0fb60e04343837e995f12dc261884f195b1aec655c2f305ea21e6143887899530bcc35d4ca78bbe0062652c333065a281a64cc0070012002c64c8ca38fe63286419800b0012001c64fc6d10031327621f83ed0176284c56c4c9b8d96006264cc27d0d52325e004800705ae0b2c1224c95801600240038681018a09843a8872117e61fea568c67d15a127d630189f4964f05cc59344198cfa109459c854a879f10641b9431b86360f3c1b54c9386a60d541cb4c9185ba0b7c02e4a4f8d4e1a9429d8125149d323e3a98650991b0fb422280b10f161052645c7bb0a91322615881eb056d321e111856109ee2aec0c787ad148628042a4826304be04cc1754a898cfe063c5444c8596360ad41078b8098bb19ac27c8c5d165d320e17d82ae990303fc34e895298ff19a419883ef18fb317428f4c7b8d2231e607f895298ef22ec007800d0fd128160b58a0498eb13f4113879698e719b415f849f14ef092c53b841298e304ec06a420584c208141314c6f8b3201141c14a1189fe28425c5c655171531b60078011007131ae0b283e698d30fbc23c4c2988862fca5e8c575120d037600f801d01ba2f44614880c98cf1c5c3cc4c6594fe1c7a631c3ed11fd31862bc8b2f82e22cba62fca7708293176513870498b700bc019887f02e206ba548c5f315211bee1f78225015603dc37d46f1806a00c421240418de2010262cc4ff0f2d1e06024878088fb11f423b80f701e612745034a0f844a2fe45f7824d141e2baa5f3c3330bc22f9a61cc5091871315e24e840e9897063c5cc418b8a06062c2a446f38de61be21b7cc4b06dd) (ReplayFast.packedGroup 6 0x155c22f8b1d00c601840328591114200fc1b9877314aa2c0459582f3050e22ac5bf866b1969058637488d50b9a2f140b088d09603232428e804d009e2c0265bc6e911aa147458e804d009e185c4648b018bf62c0445d4cb582e221945328c1b11a132c665888a7196722ec464827d163132c665888c9117603144598ae5163132c66578187119222ec658863b0c9a193c11188a500ea2c62212c34906c2109445940758b6e1ba446a88c91176021403f8ae50b1e22cc2ab85590896185c1a488c5084a173c3c88a9f051622842bc80750a3e0c941c34cb1995e061c45d88b108aa2bb4578c8b10cd216dc37488d50a3a2c74026804f15ca163c45985570ab20fb430b8349118a17ec21284f90f221e5c3468af0995f1a0433a88b315ca233254dc263153606ba656c38506220d12611c4f70a91203e21f880e86d30c641b447f1869e1fc21e6c3cd18450e662028398994705ec12c4ca18172096264cc3a30915325e5968a2a9923040c15a4bc58bbe2322505c3ed178901d646280751415321e18b834495ab19a42bb8ad495c7040c2484081810602045714a758cfe321a2dbca7504aa234457488cd01261a942db86a919222b5a53acad7009a013c12a88d115d2233404986a50bf629d464ac6a919230c1c35c4c8b8b9e16aa167c1d70b910b3616682cf00b931ce12082430fed31b623680370701317e1438bff122a2146222885098bb113c5e24ad58b9e2b52626c50f0a7d312e20284030fed31161e0812500b930fe16986a688af0fbc22b8c318f2e1f9452442df91320b7c3544c278c6e18d42e9838b0b5530660e185b4982f2a945fe8beb181b137402a4bfd8c422fee17b86b897631a645d84beb914e003c00680110fed026e04d80d697b322740078011001a1f5a029c2230d0219ac029431b870e0c6c1c14bad8c06249a5a8cb4b0d02097c130818f018a23aa5a5c993129e19fc6254b318d3a1e5a586c30b18992b6e28886170aa9001e0038c909567001c6364a91800e2a4250dc0071435293e0038a4e955f001c5a84aa9800e3062541c007181929f60038aa89497001c5f54a21800e2eb22fcc0070bf101a600380689113001c4444067800e019a01cc007007101ae003806a8077001c01d4a15800e2d2a01ec007007921a60038868940f001c5574a05800e2a0a4ffc00714290176003805c9133001c4ff4871800e2882429c125023e0aca427c3b7074d211e08e810483d307a40ec483f87821a9a1e4c3c9003120ee3cb87e50d090f2614383c8906f04840a64833823e041a1e4c3c90fc120ae288855c904700641e4c6d30fd1080612c828b0301078e00c87df0d961fa2096c333065a2812005c4f70036002c06f812c82d310941e48422801728fc429800a825b2f644f881ad03c61b6a06fc18d04021522061c0c3084604b406f401b82de002e0b48a068013001c01d80390442088c11287f710aa1e82003c00b0012001c525827d0035207e058866b0afe0cc453e830c90370da421d430d82e20c343268a40902f0fd425c84229027129436b480f8cf2305a401c7f30fc21b3400c47bf89160f7c2e1479d8c36135c35f478b8a1630c203ec3c500f91d763468c588e8b111405d472d87de127c20941998e5a0662370c1d505fa0ada2a2c16d184d14ae34c84ff0e3d146e05884450f162b6a190c3ef0cda111456d84c906410446058866d0221109e070874904c510460c78c8a8723063c1a78426861b05c42bf8c5e8587068c2ae4207811203e2039c2c30dc21d72029c4f7163d006e00d884e804f0c341c840258ea6098a00dc01b000e002c0048ca28037206c0128053195a001c0058009004e1f8400d86b905ee0be403984d7080d009e00480070016009c3ec8223195a20ac25b86b905c620cc407844b1929006e40d8053004a006c17186b880370024003800b004e1f643308675044612dc00d86590d7213d417982f705f2207c03984db07b6135c415879d10e21a741fa86510f2e2c7c3a987e504be29240c3855f0a8a156c41d4053804a1ada028c3ef040d00a60658422804b206c0128051005100ae36980188053002c004800714960be4036800b0012001c35d84b709ba20cc41582930fae112c05d87990ea60314340800b0012001c14387d90446098c2088009000e002c14387d90446014c0158029031e20ec30b8019107e076c40b8c99156220dc22ec57918b9081e0588c7280a30094028805585f21aea028c00b0012001c26c84dd1131009640d805104220bdc30e86210416085428d80250016002400386bb0e8a1fea012c83f102e2acc005800700121f5433f801900a6009402a80291026081c2fe852b004e06dc3ec87ab0ada200a103c8171566002c00380090faa19fc00c802b005215042af845d108e0a443d58879040e1fcc01387bf0fb111760058009000e1b343f9802708ba1f62409c00b000e00243ea883f102e2acc00c8053005601540148bfd0cfe00ac0058009000e00a4013853d0fb2157c22e884705221eac401c8790f7f19b43fd445d8abe19fc27f866110f21e5c40987e50b321a1422e88228a37206c02882110c42002c30e883f0012146c3df88171566200a40bc01b00160024003868d0d361fcc58987a0900720dc005800700121f5400c881b0ff6158433f84ff00160024003866917f621e43cb87e11026)))) (q (q (ReplayFast.packedGroup 6 0x4c623d84770262081a57ec6d3124120ee27c883a95f30be417b8b7e95d313dc14888f70af22ba257bc03f16912bc6368892895db1e5c3fe86b295d319f41f6827d05260a4448a88d911ee063c22280bb16721522573c3a306cd1596198834f0aca2c2a572c91704562452570c3b5074d2b7e4ad895511f6255c454893110ce22c256cc4930916047c0824ad7918a10d256ac05709692b3604b8104918b012c35d88c50d6d2b2e2bb833108a22cca561c5650ac225c2559c04b001a2aca553c4f7154d170627b85c0956b24a45d68924954f151c2b38561121904ae095897d093e267a54bcac10926122c08f83bd09692a566128b1694f302ec4794a7586022942536c4db0c361ada528c61d0d710dbe21f83ed0ac20d3c19883e306de2b42525c2170c452356025800f002200343f948d187060e141dc8344919b1b444c248c98da22702462c141146923060b888a6917f0854031c04b00c522ee4e788b393621b444e5447d8d3a11f243cc3ed10f122c62ef8a74861b15b4186431f84460c7a44ec5891139175e2d385d68f5f176c3d744b38cd63182257c4af00b212ca23ec3ef08f921e631b8ba688af19b422b430d8cfe21e2088c57f061900862bf81108037008400d412d804204b2456c0351925229e3368a7880a30894028451b8cda146a452c66d191922863368c9c80bf01e402f489d9872304a324c6810c91175e33185d6905713e464548298cda2b32372c6810dc9201e2bc8be68f5f19ac593472d8cd631d2374c66d15b1126e34e849a8dab19b4565430f861e2ea22fec69917b916de1ef8b8c888713e456a43b188860ec22a9c6650e59149e3398c2887e719b41f944818cda2fba23fc515171d10b634b8b5c859f146416743878c2e20aa1b4c23b19050c561068c0e83d30f541b441b782ae07a20dac09718e1069e025800f001a00443ea40938da224ea040ca5100eb012c0068011001e21a2032c04b152d018e0078a4a80c305fc29f404f8e2e1e32025cae100ca018c030804f16fe2ba4466827d114e088c149889d00ea22fc02588ad1162165404082b9060e2b5c35d8689096e118c18f88b281032ba446680930d51013e1438aec809b090432c404b95ae2bb402585b7036e005400b83150cb209f4049804d009e069c0da85fd0e6e020412241a78126069a0dbc04b06da013c1a041a78d4a2b82025c8bb11922c6445d85b700ea22fc0d38539009a013c0da85fd0a7a06dc02588b300c601941c3862305222ad42db86b70d121aa4215825308fd0e1e0db88b3034e0a1c14885b700ea22fc29e8bd7105205542ac865904ab10b434441b7834e0db420d8aed036e1a24146846c836f0db40d3841b036e23042db8075117e14f4576825502ca018c030806516fe2f5c13f88a704460e1c1a488b1052a0fb4336889d01622c1c57f824c870f16dc0d9855884ab16dc032801702aa0d9c2ac41b78a86069c03a88bf117616dc031804d00ca013c29c81b5119217f431186d3156a23340498c94836b01d445f85e915c1069e464855f00ea22fc57388cd0b2e162445082870f5e23040c7867f00ca018c0308b7f044622ec03a88bf034e095446885e9118a188c30184ff0a922ad43e18753162a1ae20d3c06500c601845bf88b100ea22fc2db853f02ca12040b0c66d007e2a5456640e98c1e30d2040c2cb0101021e0ae81a280eb2bb403a8480810b0b44355407f87fa29b203acaf711762b7c03f8a270fd601d446088bb010a2334230856315dd021658e86a50d520ae42e680751182018c030806505ae0b2c13e8b7f168e210c14888a080ff01fc464408385e61ae203fc08700ea23042b08b1d15ce233435287370b9a01d446084f700c601840328b7f0cd62aec51f851f1142059403f827f010901fe041807f036e166c57c4085914e0c9403a88c109ee16dc042807f00c601940c381a7036a005c0ae86890cb210f457e83eb11660dac062838108320d3c456407595da149c36a88ad0dd223541c38617118a13e44588ae511660fb407488a50cd214743218161154e154c659880700e92a9e2c785b7010a01fc031804f0ab20e041a2801704ee068a293c16119660e1c36a88ad15ca22cc2c788bb1162115428e808500fe018c02788a7195e0314578855303460e04212c01706890e1e45886d5115a2b9445983ed0b1e03a445288bb08aa2c0437488d50b6e155413b88a7195e031421287210ea2098c321858f0b6e15544588ae511660fb445d8455114e031421287990ea61ae4171826482c303a414588a481d322ec45884550daa22b458086e911aa16dc074861715d22334572858f116615541f68161114209fc4538caf018a088c131878f0849058637488d501d2185c2db86d5115a2ba4466858f0aaa0d244648ae511660584458866902e215e4561838704461eba1c3c3ed016222ec22a824d0e7a208420f84b70d6d03a645880b10daa22b445d80e9116219a428e808500fe013c572858f1166149c65683869157088c13146d595d2233446486d516020a44450803f11560a4445086e911aa018c0308065165623141438b7f0cd605c45538b2e91571ba446a82f311562ba446686d516022c74031806100ca0a1c1488b7f114219ac01f8171152a32d2580ccb1115a1b5445d88c91632232445d8cb1115a0f8c0c385b70dd2235465b855d0692) (q (ReplayFast.packedGroup 6 0x2b0466e8059002604142478cdf09220ff42714ce18cee19ec49f4cdf85ee003a331c663138a19a44c44cdb802e0d0c1a0850f0a6a01641d98cdb19bb051409e848e99b7004c0078065020a083c248865702c533664978cbb8d9624a21cac55d02ba196208ec0171976143c29a811d072a313c65b4cd789fe1522666c1a1199a266266ac98507da265a669c98309fe260258acb15120933461fe8432823b047465f41a5997a0692660c94f07da253208eccbb0a6a143c660806f002e004c360810500b204743558ccf989e32ba666c1a10cfa273265dccc100e201bc00b8013068a2b0402c81050d820c1413e8cb68d83135c24743658d820d925abccbb16ae2672360c6c1199a2782360c6c10d9226e21b2c36513c5333636289b69997271444988cf139e24444a3892d01bf088c06f4cc993be265c26189b4998f145432c4cc59676239a661c9cb069e25c2660c2f3197f32f435281a496af19dc5ab41a5834a2772581cb03137e13fc4de4cbd997a277c36289b4997b1b0c36889ba997719f45ab4cb99332130c4db4cb78d4a32ba65ac085195d198e331866512fd2c2665a8cb71612238265bc43f088a239a65ac98f12f211544714cb399661a0433f8992996724dc33e893e9963123c15186aa995f07844ee89e10da626e2656c1a1128a1a044cc4c9d89f231f224fc9cf093e268a170c05900b60b8264cc4031931325617282e713e11b3e00786ce952b13fc54a4c9393fe0b64256880505da0404184827b02992b4e3348ad2991b19745774c8b8dae103c1f7898c99070fd425c8449083d2ef632c8237047200f233ac5090aaa15742c681a282ef05dc51d41a18cea0684339c9430da624ea338c0f3177919be10981a2834319cc6068671034219ba11fc9050b0626d20d0ca5b09b613740d080d3047e00341808b32834306845cbc2f50d71068652d84db09ba18845cb81a100321b4c63b46718ce231d64d886d3139531c635286a905b62a42636c4970dd12e9e30f8ba698c30d8c01e47df871211da367c00d00221f7a1b2c9e50d9e26ea0d0c1a10a2a003c30f8364988b0044006800f100130d663b802b801a003c015407d86e201f41ba41ef83de011a337c66f13761b4c4ef4073914220a418f84a5094e128c0b98072985b158c3424c2b87da19e458f4209878208241848121052601740f68137056508261e081f100ba214c104804698530be435c4b238e9a1c2c2808b229827100c20287d4981f1a6c34c895090cb12cc53788649783155c5e0855885bb137c35f41798cae05e416e8258981b265c5fdc6d3131d0b2616482c700b92fbe16a82d300b92f9e35486a505aa2a425eec38b0ded2f16331866712452eb64db84971351012e0258c449753012c63640078096001a548c04b1521286e0258a1a949f012c5274aaf80962aba554c04b15512a0e0258a8294fb012c53e4a21809628822fcc04b0bf1003e025800e801b012c0064011809600425cbc04b172d281e0258a06957b012c55e4a05809628124ffc04b13fd00de0258036946b012c51a405d8096017244cc04b113121c6025887090670ad4157813d1065079e2b1866102e628fc0f389fa974f0d7c2ad4b9d8096018c0068011001e00f42ad4b8f87ea12e45684b21889a2c823f0c50d0a1e1f825c6c04b000e1a9c0fa825896bb012c0088c2a9683012c26b84d916812ce60258b3909ba136c0064b49896e1aea59cc04b09ba136c0078b970fc12cce35c88bf04dd2c6633f8a43140203bc3268262962b24ec0c789b09603100406a42cd80960b321bec04b0b1e0e041be8469006d2076219843b08ca03523adc04b05aa0b4c151805d13fe0e6c24743e18096004461643cb87b20ff4249807f091604ee08f813a83c3078436686cf136907864db86d113b5044e1a683e106e5037e0c7867f0ace13dc33581710a4a1eb43db8a4314021bb43a38c230a96097c13180df035a092412683cb0266078408986ff0eb518f632a8559110a0b7e10a81a2834b279436589b882eb012c16f8a4d0bd21a8c44c85f1023e048c0ba8235056a09640eb8283030105d60258b1905be2c045ce8961149a2c542f489551132048c35183c10b9a191431e8635034a005c28c8237111a0964596816502ae05d453688fb074a15e42e585210c02187430b87ad165e255c5218b39060615240c78930834b2c6416f8b01173a25840d285bf8c3a2fea0d2c04b16320b7c526889912a62c045ce8961162a17a409185f10d46069435c86b7028a2cbc1eb8b8b04021b4c4ae41a580962c6416f8a4d113225344a98b01173a258458a85e912a2048c35184950c02186c30b8b2f034a30344a741a592aa255c2b081271666207445484b9034a0c0c2df41a592aa255c2b081271666207445486bb028606942dfc9310b7e0a1446e41a5846609bc12c81b3034916fe32286470f660d4c1aa863d0c6a02ec3c8879514e21c042098549014e16fa0ecc5c90b8608440ec4b398d76223426e8b2c9667114c22a895d051a2372597c04b001e003400887a0964f170c2e38519163b083c0ec4b198d3a0b7c5808297162a267c369828713512c564ad869d134d2c0602584ab095a001c50d42df80960b7c3524aff925e24a4566c6cb124103be0c785730a9502a61ea83190749023e36d86d9015203bc047413b82762b32103c58b0aad) (ReplayFast.packedGroup 6 0x9b633187fb0faa1f3400c87f30fd2200427b85df087e09b44094ae5850e2b92162c235058a0a146504ae5996a07665a38ae503b1348e174893a912301c44484b4783b22d1c2ca8ab70d493406680898a95bf23dc543891483b306945a38adf03b234862c4858f06852b7e5a386a50d4e0ef41f489ff03e614b4627439195be245a170c971136a265c49484470721076604e8b4703b20d141a1805900b6166c14386bb0d720b8426c8827061233de149814c83b32d1c04e852d0a6a16546278ab706f2016468e86590d761ae426c84d7187e07643114bc7978e259467b89789a3f277425289b48173096414680b89a3b195c248872714cd2d1e6888b469a3709ec5c98a5a966b273c4cd89dd13722cd44ba419d880a067265cc95f12a612944a64c0b9972278a3dfcc0b131508761d087be83f308740fc4b37891a124426b8b369a2f26c439f896899f3264c05d88ea99c70c3446b419d8cae09bc031819d00752bd657a854c99b724cc568893e833b195c0ce826e987f195c5c88cda8cb7338c32d89e083b30de40ec89ef001d21a6115894488ff01d423f8868971319744bf4b47995e2b961f486a493df170c10885c88c43188435c461186120a1441b41cf8a32073c2e4439b968e2b921b2c2e912690a864db88f108aa261a0e5c1cb0c1618144e441cb939618444e9409d83960a844f7840307360c5c189809d077a0d945c48057187e12d25c4c9ff03490d962018d1b19f10a8604e83bd05420d942968535189d0d961f4809c8543072c04e82a10396345c1b289ef862e0c4c20185c919ca27bc1558493028a2e221b2c09d03960d9454bcc3f13fd0d960e58d1708060e6c54b83651a370bf426b801099f333e4249439b828a0e6a600cc01132133462698cd09a3325042e889429a2f02740e583e9054332bc4ff82d31551072e15081cb1a2b281c0d24c8793b60ece36589b68397321c0e583b29a2713440074d11940e32ba1d9c09d190e005420183b29a1f0a1405c4d0d8246049412c4b0580de2c12667c94f018a2372643c2a10a6a14b4643809c9933198432f891a990f281c1de8cce986f08ac1864b8987be0042582c071060921b60088803801a2354007886c87670c4c08e8492873701bc09e8b3709250a8e10b86b6854329f404e8ac107d2069400a811d0806124c0e5c14509ae0bdc008411d823e04f4082409d813a072c08e852d054630dc16982d5054201741d985c885470474151839b0b2a0d921cdc39b0396027408e852d19ca0a8c1bc8c8707be2c141b2439b8546027408e852d0a6a072c64c88030736313c1b242a385e6072a08ec1cb013a04745608cdd15c6200c5c48c870d6a0f7c0088d0d0546172415086aa9a1b0d0c03583650b1e189a643c5c30b8e194c15584909713085c4f780689007122c2478653055617220e5c09d039614b4672811d100605142db8011001a07642ca801917121a9446a4b89828a00343668b5c900702740e5852d19ca047464c81d90b2a321c5c486a510052e262028b890019321e09e8067080a12320ecc37903b20d02593c011001a21b664f8c768397047404e8ac119ba072c43686c1091616dc1ef8c8700b62c9a436cac110da004424883450ca6076602d81d88397085c0e58b26813b1a9404e4cf98552196204eccf90139342e00683d715c71014571409d8d4a0272684c96113b2262c4ef8913125e27444ce8949044a337a683cd07131219b44964d078cce199448d4ce999d22472682c959198224c44ab88fb061a256a674c929122e2454493891b11ee33a4492409d813a0692681c62500e933fe681898a983f307c497437987660c4c1a0409d86f2047417b82f516aa33fc2968d0501392d2e49b8b4b120134165aa83eb080610143608c4b0fe61f743d087fb0456199465785890b2e00640d3830d07c1027667f8325013a196426b86b509a608845f58011001a235403a8c77188a1a043ee87d50ff610fc25283ed09fe199463286d69a0725dc220899c9a0327644bb89df133a27441a783ed09fe180c3d9465b8cbe196c4c44cff80de2cdc66e409d8cb21234245809d166e0c4c0354bc5978a33fa550caa117d12c2e1a78b0a99ff2714335892c99fb0c441b343798d4a33e41bc42c38b220b0a67dc00d003133e617981a499ef11444c74ceb831e28421bcc11d19d61a941bc4cf58d9226d22ebc9df13761b4c4f14379958233741bc855f034a2b0455f832510da175a55fc4d709161b06201840500d5175e33186c10922123c008800d00ca235432983eb07fa1ad43fd880118ee1f743e6855d087e129455f85d690db0044006886d068933ae3528cea99e719a432f89c299e333c434b869312b133c64b0869b13b133be0d089cd0cee278a676c3ed08b933ae17b81a496ab2d544af869b13ad33a61158cdf87da0c3266dc403080a01a21bcc37906220d0a658cce1129219fc4e84391939624344b8894311de0e444cb45258cba149243ec87d19be271208ec11d002e336c658850f0a6a339c674800f020205142478b370736075c1a085c50b16189a674c2410426074c0b14ce785fa0bfc0074cb199b604745608cb1028a0bbc0074cdf93ae173c4ee42a38ca61aac1518490996332c42478101001e0bf40d24cdb823a336c66f8595196d339610b820f0b89338e32d8665130d337e08e8017068a))) (q (q (ReplayFast.packedGroup 6 0x19f4198844101be2c2c3dd85e30bc20452074c9b9133610fc1f6867d09ee27744678893109225d4198834f07c60dbc59a8787098213143b98771153e290c520851f01be07940744d438d761adc30d8d28882324344a18d0b082134f6466897c9a031aec35b82f705f2186c65bc00d1a0131d64ad86d112a5318e143802697f7296c0d24aef960e031465b879890471c8438f477b82aa00ea077c905131e25f449d834f07da03ba2cecc63120107a61fe81e90869045653881150dad0d961b2894c822b045420a41e9886607a409d4027804e2a0c657459985f2003c00680111045023e11584f707da1c143288c7d0e020ccc19685470a9218341aa81971452023c4f84027995e009c503859e804f337c2af84730b3a166469d8b0302362b5c6668aef108a223c465895d139a27544c389991386276c4db869b07da173c52d894504561c143cb8a9518fa1c043e5879106aa0d4c1998a111532065c514802708461dec26286e295df34ec6a08c751a7e1a6c5818a5b0ce634f45fd8aee9a83256c36989529a7b34fc34d8d3c9a7f274c36989b29a7b2c0c57786d31a792bbe68587e515dd34f611589af12fa0fb438487e3185916766578a070b3934ee35b8d3b0d7512a62f984ab0d49045608a84a899e734b467940ef845630940774d3b8796292a09dc48b0276124a242c2250cda2a520e7c9ff090a17c40e74d3985ee0be45ae4bf1999a2fc44cc4d3787b20e9a69ac995144a23b257ac40508061b0457a439d9326180c4cb410580de00541ce8105092534ce49d8935122a1ba446d4d31924613dc4924d2f87ba0f64191806a9a5b01bc03686229a5713fc65f43cb87ba0f2a54cc4ff1531329e006800f194e1f32685ccd51a16250a694c2f705f2235202cc05907822b3a609c2ff00ce10146094d2796fe0afc5974d2184560afc4214cbf8d3632fa685c22b0f2d340600780110f99334618086b895af10f44f38cd107fa134c56b4cff89a6050409e849304ba2e222fcc2fd0bf201a267ac4d30d6d33ce17c84d90d791fc620187f0819b033401c4cdf8bae0764643412d89ee04b23d1c899095a118643886a8825b28fc096851e88b7118422d897c895301243d184a89997090415a4bed828a2fb204ac2230d2613dc0b8809508121eea65fc2250e112b3e2458acf091d32de3a98264996b0fb449a4ca1802231da204ca9f14aa10243cb4c9f8dde09ba648c953044a248214ec1b9053931e63fd84a50fd117e628c82410bf1304e1218c1287c300341f048618d2e31e23f8c51710c10dee01a80330a95097621d837b086907fe226834f04ba1fc20c6c18d03fd0276298809c858f0b1c0f682ae98e725d41a7899a98a70aa41ce84929897090c6484c1382060e641588493024a0ed425a4b5d801a2d725f2c23b18e52e260f4843a90370044559881a968b1bfc39d821a95ab016c56a4b1b96360ad410781da82c3088c0c78160966f100c008810109252bee4808993132a24dc0c78cd695eb01a43114ae38342273433f8944947b25f41f18962919325f448289b319be24ea169c8ff031e24d206fc4f70e7d027606f83bd05a602743638a3d068e166c4644a3d8d8e027406f82d3077a165c464ca7d119128c64c78921114a239a464c4b500ae048409285348d8f29f40d24343968a246c334892285a729f465742cd89ae1364310801083b31b1c67a418385a628c208dccf31712261a06fc0df08060c4c352848b01be0c4c18b81d9196e100c00a809d0306069459b84d9147a211c02b811b059a0d0c2cd853586120d1641386b886872cdc51e8059068d0b362018015002e0b3413e828704890ce626884d500210b161ef86248307037c1898cb708060274248872701fa069426b8011050e18841488182839323244d74183858a005c0c185a10672072219ec985132e250c18f88ee858b14d419e81c98592072402e421d8176239a0fcc93515f623820e4c1c903f107662018727043a27bc00840df813a1a9406f86bb0349037e0ec8cb70d4a037c14b82c5064a12dc1a28be515c632fc2698af50482331c16683430b3609f41498ccb0faa1b4443d88b91242241449d89b1116226ba3eac929136a265c4c287d512862284477448999fe34021a2c09d03b212240d2834515eb1fa464f87f29583271c36589ae900325044ca831f11d9122616784890a5b0904296434589b2090c08186e11a1509be121865884db0f6c1ef855c81bf076414b82c5013a0c943298657080a32dc690880106862b042cd826d059e27bc3ec803b00721f34016879b00d6019c60980190f5609bc5f588b101bd09b635281a5196e20041a1859b068a016c69082c5013a0c943528185080a0ff432b86530abe32841364801996e348420283fd0cae194c0ec809d064a157c2cb859506f2314c16785c30ff600ec3ed80391826200400c87ab0c021104137834f0cfa1fa462583e3031e2bd2629c6a5196e34842ca82c5013a157c6298cb5034934964ef89131292347e111830c996b14d432b865319431aec35c84d71722188a629cd07080a0ff432b83eb0fb200ec3ed80390fe6304c40080190fba09bc1a7867d0d1a312c1118a94968f088c22e4ae580d201ac0338d029027314c38147d59a3e2612296c1d7056d0b362968658858b076411a809d15ca0ef41f482cd0a6a2c6c68681030589) (ReplayFast.packedGroup 6 0x25143d687830f221eec4f589d5094e297c4fa8a1108220d4c51483f309ca108a253c66d0166129c2094aff8cda2bfc2b786db17c22dc6059841295e708943cb884f8d36213a2b7c5e302e628fa047c669011d0256336809483ff15bc0ff46a38cba1a8a104c20916e5159e2b68af28153185c67a851116562a9435b84dd00ea083c2e58ce5076e0194054855c83cf1a040f3400b8ace002a047c681011d2c8e3408b22941f19b45074b458d322f3a096c66b02591026335840895d30a1c57440958cfe02520ffc68103fd115e0d0845695df1a045774afb99662bea03dc07b16892c6e11a8b1a872b14541ca46a38cfe30b2104c6a304112d5602d8b8c9633063c58c4b4b84fa317a59ac23519092c860088ca6950f19fc5434aff8cd22e92579c67f19d50676201819c903f116440f463d802e18f2567c1a1164109ce0d082729583068457945f98c3a17e2462c543118929260d08c82948b0fbc63642078a12081a2b1c563191928262238b8e93df19ec5e1490783422922342c1a10d0910c63298c3e813710c404d404b83ee012a452ccbf109f2a0c4ea481b8166129c1d847f18bd23052208c66d13b62734465888f13d6270c2e7812c83cf13fc32f8563174a079c52f8aeb0dfe18540cb8cd6804f1044541802686f3142c2f4853906f214ea3dccb0919aa265c4778cc9177d097667c893e823b0edc2fd402784fa104408e8a070822009c55786890d4a1aa40fb840307fa2d4c2fd8a1d077e0eec567806f06d60a4c1488ba8823b10445038293050e125408e802707360a4404e825d0d12118c3c3cb6307220fa636583d3938224a44778971004224321c8c391138d09761a18cf11a12027467486cb130a265c47789431992228204ec343196202744d8411d88222a0c20880270d12097435d86b7149634b45038a7d05220a4c55e830707a60f6402c803708da1aa41c08105023a0fa420184928ebf1d7c4bc441188220694013868904bb1adc69d86bb14da187412e45658aca15cc2b5890c8acb25c42b688fc88230a1c13e839b1a0e10444e789891336251c1f689dd034a350c1488b5513ae0c344884411834a0e6c01386bb0d6e1a241488abd05c60bdc17c829308da159430d84108acb0a4c01b86010736341c5aa862319d20f4c1c0832501be159415f8d0481bf264c4cb89010ada037a2b2c2931a7a0fb44528bff11ae23b4477830d11d51046693801115f23114007800d17b231e428d87fa86ff05ec51d437986f206de4f781b70b9109761fe8463103604f40a08b89092507a64e3891311ea252427b8567148903a627b83310e7d02764d7897d1376248448289b31276159c04a4027804e281c04e4027804e0a4407441159246173c4934105813e07a2074c5a1022a027401386bb0d6e2af45568a8314960f641e980e90d0e0a4c01b837f07d2100c08241e9802a101469b849281d31aec3528b5301d1045604e8a07022904ee4b1866d1231045601381150276166c34381e8827704541fe8027013a168412e8463027610cc18c83d514fa2a0c4274391925e25dc489802111e904563c38c6307360274013855f0722166c2b284110736159408a8ac08acb256c4ef89cb130a270434b84f70cd21ee21c8c7871962318c04e87f10aca272a08ac4f70a3e2d5c34f8473150633c457f88c5022a25844ce89770f7e08941c8411596ea1b2c41888b912d204544c747f195822a0c5bb8cf10fe21b2c4b0892f12261efc4ec822508b91fc664889051242263c67689b28f7325c44da845113be265c6648cc318551e1e13e80268e7f3194207456598c602745ab895b13be26144e08929121a335434b866909ee089438487ad1576173453e45478662282228fc66b0cd2246a208c9d101df1b2c4d840e999ba2b3a04ec09d1175037e6598afb0e9e2d2a04ecc631a0e009c06f8595034a03a42af8bfb073632cc04e89dd131225d44cd83ed069e350c208409d804e037c2ca81a501d22fec04e80ef0a8e1b4435d86b7157a0bdc17c861b0fe231da208cb55152a275a1c8cc250e7d037e01381a501be0ff428f80e987fa1e1a06fcc6317f60e6c0d28bc5004e32cc06f859b01d227744e289891222266c49683ed1a862d5422e89d681d3009c2cd839b07221a4407489c112fe241c49e899107da0c342b240e9804e166c1c88cb30736157c07485df08221adc30085df09ee166c659855f0d221ee448e89011a4224da3dcc3ed0f2e1eec2a486d1162910464a6891b11fe348449a40e989ee256c34887b90821037e6318bc50abe03a45fd8cb318c60e6c0d28bc50abe037c4e0897f12aa25ac4c88691069e0fb454a85659a0226fa06fcbfb196606946318bc50abe1adc30080df0bbe2cd44a7894d0aca252a59ac55f18c606945fd8cb307361a445e286b70c02037c27b8b71166a33ee368898e966b0fb43cb87bb0da2345a06fc4f712b6265c66a897112521a4433e80df044a30922ffc3c10bfd03a64e280e913112c2e4c2890d1382250c4778929148b05c40588a44918b072c30189d881df32cc5aa80270b2e16542af86b70c0223145b886650da2254c4d9896909fe03ba2a3cabd0d761adc3f882f905ee186c0078cfa879f0f3c2a348c592b6274c4c284ff0cca10423c3c6bb1a761adc67f8a6d042e206a28fc46304ba1306462843283cb0cc44bb411587da)) (q (ReplayFast.packedGroup 6 0x134c6548026813b0d2410f4095834a3454039811d08c602543248cf1004e135425b83fd14fa0a1c556829304fa0a4434485cd013e02741cd8b931962157c4ff804b16c607c418482e3067227444ef8913125e27644a489c715761f9c2b343399606072c36586b31252270448687fd02e2102208ec649012a3454143829304fa0e6c14887870139027e35482d9023a027a0f4c83510fe22f437b4039807a00e421d41b58ff61eac3ed87cd0fee1fa43eb83b90fb102560d2829104fa01cc1fe8a83140e08241498c9f05e20bbc04a8463070a344c0da409584fa01cc149829104120bc41fe8a071506327c06a82ef050e1e8c0f483490876134419c800f171a2fac36783e1196e2dfc0d380950fb907a61488287140e09f4541809d094a0a443d18287140e09f4541809d0526317c60a834316161b2c0f4892e84130824517404d8a1e01321dcc22300410e1650a80d516d50e0e1c1896308aa237a1c1c45108be238210fc38507060ee410f47a38aca272c484858512d90aae2498ae1091906d61fe8435055606d406a8431892612340378ae0862f0e0c18b88d0822b04544944427927a25042e78942868f02c421342ab87fa10cc21a8319036a124a0c2c1f3030908761df834683ab1e8c21840738d06023c039898f03aa213c5f041d580e6309207fcc650dd101ce14380ff0d06023c14b834303aa0aac17986bb096e09f4659884f10aa0fb403989b1124221ec45c89af136a26cc4dc893b1162088c482875d052a1e44584821c90ab0a5c4c088af10de2d9c48d897f130a262447f88b1126901ce17986bb096e0a5c14987d50da224b44e28849119e251c03988f2909f0bcc3ceca2f05220822155c1a503aa03fc341808f14fa28bc4ff81f119260aac148809c85570aac252cbfb13090aae341808f145e29f44ff81f11926125407f83ed055624bc4e3894904460a4414983a39226230447a42ab89860a4c365892912862e3c47741d581fe1a0c0478a830c920bcc35d82ab03aa0e8c2fc84b7109e32845c686ef094a2284346c29317b1192654181a480e7088c1f687450f22295403940ff850e03fa2e3c68907430a4c23640ff940e2dec50388bb0d06023c68a83a119e60bcc35d84d704fa0a445038d070c92248407f85c7114919261f68683011e34541d082f30d721aec13e8cb30c0212dc5038d07087e192436889290faa274c4a1822314b213fc3468cc3163d19261f68291125a27744eb891109fe15b4505897514b209f44798947018a088c0c7864906190e865038683011e345417981d50bf21e741d08b2711a903661f680d8874307540078ce707411bbe031801115662fac5f288548dc332240ed45ff869e22522fcc4d905fe1aea2e3c223127512a655484a917dd14b63778c3a88632a5c35243a38556075446a82ff074107560ea824302061b821d0c1010a5a01b426c8c1307462cda0eac61d03aa17e428b83a30b950aae26b879d0742186c51c86c1157e124c56a85ff0556171a0efc6910d2e2792063cc8713c5023e21889e7018e24ac666899912ba344404782711289023e4e689c309ee046c4c383ed136e223c4658845045632bc39b8a8314fa276c4f589ff13aa17340ef869b0c06023c3cb84c501962ea2218c0c7086122964da88c90b7e3282427c4d709b22be45288b7e886310c4143892488630a1c21844e5978a256a218c921125210c4365892e8863009c48e89291236248425b84d715f21ae43008431140e2ba449144318da224b2208c22b104602ea063c431139a229421889e7136e25744c384e5018e278c36589da818f08946668999096e2d046578a07109e27ac4ed89c303f60fb433689cd111e232c422871f0e122c7c53f87210f5a0d542538bf315fe27c406580c7128a104453a89d4886313942188c5f1176317c61f81a498c71e3c3724c3f89ae136461f8c5f940e2a0c5814c3f89fe21b417b86b90c3a30b64eb89d3108f1b444d9443189ca10c44d88847182b274436589ca908f2cec4c0884712ad10c62728431182a30964ce898f0d96265a60ac431182a30764ad89530d96258260acc15086212dc149822507da19b45ab8b09034a2a0c678870b0f2e1ffc3c8827d0f7223145df86b30d96348a60ac43116c52fee365898a886310c459dc27d196510c626c84d71676256c5978293048e2f142188aad02992f164a986d112bd2cee26b84d9178a211e14984d909ae12dc1238b3b15062ab45c984311942188c35c82f517f63112218ca7d1506281c17b86b904160c241488a0505b2012c0c283b70862027e248809f108d2fee5ec8b8f17d52cee5848b3b131e2f864cd86d1132d2cee33683ed1676235469488f30d7218744eb86eb179f09f44a34b3b87da089433682bf0d2219443a38b3b0daa239a59dc2250cda0fb434887090f0612944288b3a978b25345c6822505ee1ae41058b7b140e29f4556897f0b9a33dc184884385220ae442188fe96f725f45bd89849787214447a4bbf91ea02ec4a44b8d801a00445c64ba98f222fca5d2c00d0022003c3ed4b8f863e30744504b8d801e1fea5c4c60313052bce00a80170489297e1dd821e94230fdc1a98b1e93eb1f2c38244e5804e273427288a589ee34444e144e5804e279c4db8999130e0fb4336895d139a3334465884513b61b2c65785d714b622945798a071506) (ReplayFast.packedGroup 6 0xd5a26bcbad130d134e4bf89a1092e26ba268c12b135626e424b8988896b0e0c4b4845911cd115e111857b08ad12a62838796891b25844a7893112a6245c5c288dc874f1bdc1d3414382860b7222dc2f901f90f2e32a865706450b7626f803909c5079e16b873703cb1a9c0ecc3c10961074e1f783ed131906764d389b5102e265a0c1c03905b9057e1f789ac81af00e42e5815f17162c74038806d05b9031e01c80c70072027e0ec85d6811f262c0f289c680ff07c40fb830880eb0bec35d40558022003400787dc807300e402a80271656185c28886b7033a01d202accaf150600e602a83fd09a61adc35d821700fe00e417983ca80ab01540478027096a2ff4246408f995e015602a827d00aa296c26b82f50d72079c311809f140e14b413d80d680ab060c0478027096a0154503829117fa32dc1f08beb165e2e340068011001e311411587dd079200641f686810d3611745bf4179912a265a082c43d17722f1a047ca0708b612a40c1808f023632b456b8cf303a61cdc16b86a713fe07c43088737095627fc5568cf3140e1adc525810507b22b6457a8d0f02f112a625a8bfd0d76166469c445b8306079c04784d9140e046c6568ad708b60bdc0e9873705ae1a9c4ff81f10c21074e6a08d3f0d3619cc58181d30da6270468589cb0fca1a8a22dc4d909ae134461a41e789b2135c5fe845a83a732644d8897d136626bc490861d0fc6158a0c1c10109522b5c65685f919520b2c26b84d90306074c2688cb716ba1bbc5c6800d194231140d3879b0ec200b41e487dd0fb20fb400486a30fca1fac3f18a9f14e229543808821103600a40f345f9820212d42fc8bfd1952116e2688c3516b902e668680b88633116c470845311cd0506067880a80ff0ff40a0813d063201fa01cc00d0071065e307819682b7056c0d148818df22bac36e8881019208120cbc1971845220637f8a0d019205a230ec98f12a626bc1f688028b0718744ac45818b02160c47e43d58eb6276c1ea89c08eb722045e8890e8dc31b844ed89c10af625c2370c75b0dc225ca262c97d13ee26ba00ac015098920764a6895312aa2b2c4a5475b8aea1d6a30ec94b08862552262c35b1039084e4d88569136900a62628028841f16242848786833b009c288861d09b2135c2698213041e03f41c385cb0b1e2b9a04fc183140e0bdc26c84d719a206741058a7d155a346c04f804b0611060e17b82cb03061aa2444c22b11112256340894291131a0458f486d8d021172401c4f9197d124e4d989af124212cc4824483947a26120c1c9ff0906060a040c51101010c6618c849287ab15f448640738b161424039431987aa0c6415546bf9a5a04f435f47db82f631322d8c5090cb116be2d785b08faf275c27c89c48f43144c28a8068855f140450841d38482003c0e98ce7055d16be32285ae8eb716044b546e18aee270a360c5130a2a019a324c6d3194101d626b84d900e917fe18c888489a3135c26c8010896b135c516448d80aa21b218bc00f0022188c5f586b905220bcc18b822b0f41122e3688ca08733112c2b685fe86cf1b44482431787c200440d3862317d600643ee85670d7219fc0c787c305c62eca02ac4d900a90bb61b38786859b28ec5eb817f00b60d02162c94b12b6161447d41e38dee0c643c341cd929a33044a5895512b20cc464e4101807617e401d802705e6213c6548621059a135c401403b804e00ec0e685130a2a14440f18101028a0b12073c5090ca60d842318317086e039c01b41e3804e073401d82ed09a2078c00682ef1129078e28a851303c50bb601381cd0a221454289803b112222240d28a7d05962e0462542c580da019c1218398839b00ec0e6814511290736324803b004e06943ce8a2f05da0bbc2418d03058a07341ed82c308fd121e3df87e688ff0f6c1ef855487331b8415b42ad9246264449e86e511d10aa6494826f930a3354135c9c111de243440f897083f31f5c4c241db83f225e20eac98b178626720e7cc03138d040e4c489b9087e266a01dc027007601c40e786530a261454288806b02060e6424983b503aa2b5425a81db024a312a0eac03b039e194c01385150a2601ac081849307320ed4288807117de312c5c086c6839f06940e782410cb228bc24381cd848212ac4ff8bef039a0ad20e7c89500761b04137865918a601aa01dc03b034903f63c38065146a155a01dc895004e00ec289851505e20bbc65086cf001a326a01dc895004e09bc01d80170482331c5b280fd039e07542c7836705e211fa0eac895004e00ec1208cc701fa073c2ab82f100c9073e10b862481fb09043ad81cf03ae1aac15a80fd113100ee137803b08060754572403b84de00ec32c826b0552124c5418ae506321f6c10b82130ab909be202826e807700ec201865909160aa42568493055a0c6410a403b807600f42ac448b891612340808787063200f21bec35f06f922563ce81a490ab27144ee894712222d1c49640398022003c01c47e99246088c49e47e7931625dc497891311ea207c4e342158ab2155410a862487a70f4c4da47db8c4a0b0a3ebc605130513be27789ba855b226415647878ab222fc2aa46f787b20f542aa44d58aae0f742ac44a589fe16b21dcc3ed0e890e1600b8bd6867332d449b411d93b23494497409584461b52039c53d03ea14e2013c073012a))))) (q (q (q (ReplayFast.packedGroup 6 0x341c0ed8509030e15641bb8ab117ae05640394005930e1224013898112f60a444be800516c2262c19b846308d222dc17a88be866f0a1c3448595068500164c38981004e25ec1488985091202e44be8a3d12c623fc2b6848913062094437863b0c6e18cc149828704fa23841c1851f123624d4169803f079e159c1a587bb0f821f0c3e387770dda1d4c61381af04c60cdc0b380bf000922fe35d86b91a5a22ee1ef82dc916f0b4c0edc93511c218ec319897903b61bde3c7844a89132dec24481f30aa30a1c1a141f38a1617a453086a5024a01740f986f7189d12265bd848906861544456c5ef0d4a28741de802c8aa3165c100448996f617bc52642438486019a1c2c4d50ab22f0467e83848027005c009877b0aa214ea0eac9bb0836281c4d68497087e12e40ea897709120b2c4b082d7125e08943368a07175e26b425c843f092e106c1f78291116a2d5c4e88a090f2229c43b1803d081e11dc4ec8325071200b2244ca07135a12e420d8a61115a25dc1488913116a27442b98488916b0e8453148ad940e26b425c843f092e106c0eaca59050e09f40ea892e80e7162c55880730a120a445038659050e3014596817e912b08ac6478b98906717142e583b70749205e20083ff00cd202e24b89ac8ff710f434447f7933e269c36889aa832f19fc0cb47f3944613c23e6cb2d198d1d16490898f11ce214450987448f672a9431082ff05fa0042310caa50d76188426e80108a57239446d88eb0a5623b23d8c4ff04461a6407f47ab934e250c4e589d30a57088c33f852a8f37267c3c3c6cb134d1cce45088e4858f088c07f42b185620b1c08f805c893f009c4c089a306421254517849e8d9f088c414468d888a319c5f9464983ae332a316c50117b5183e17c82f70021152628a819f1722155a18cc8f50c0a23b2150c3190541122e00881a304d9101e284858b08fe1e1a168c5110c2e0b441c342f185e20042035c55709aa1892034c939092e24ea033c06700d601a400843e18cae195401c83a9169e1ada1e8c0b108b205c4111882914de04421e4c5cd0bbe2dcc4f240e98cd203a20eac5d7133a07545098bbe86df238c480896512f2207c4c84317935e15e44824315929e08ac49b430382aa068a168c3150b95097e26e84db0021091601880331156218a11ac2f30411080628585e903ff1a9429c81b5877a293a0abc303002102e65c489848123024408080b881230b4435386a90782063411a801302ae286c02e8b3501222d520abc0570246080205cc2d10d4e1aa41e0818d046a20cc0f6805d0172048c0ab8200834f0f4410f418d846a0b4435386a914c22a442fa811f1a1a05ec58d41339282110c49e405592d6173c4b7404196de25fa01ec69918b100b62f4850b188100ae3f18a010342063c3f587010ae21524326826304be04cc280854d0316208439981ff018a03244568a0d0082063200cc49707de229a008cca100122d74008802a801f1f94342400d94ae15a41fa81a115a20d3c56784cb0c1d0026008800f001a0064405800f001a00441e48b7f0d1a003c00680110032002418b8055007200f40da82dd179a188c35b40098022003c00687ab0022003c00687cd0cd6006401e81a70ac200240da8c450cfa063c0164055836a311401e81a70cfa003c00680110032157c1e48b7f001209f45f58055174a166c2ca83e10f9a063c335802d82e200b43f981ad153e295455d8b11049106b639887bb035a18b4611402d8022003c00687cd007a069c00c879b005a2c8440b4055807a069c0da8c45069e157c01c88b707ea003c00680110032192412280550c46180c27f86b7096e1eca122c27d079200e445b803d034e06d4622800f001a004400c8ca105ba1fec20384b906de32a465b82450e250f26007800d00220f2218bc48b11a900f63d883170d9e003c008800d050e2dfc01e87ab85221eaa3d8c011001e0034346c27d0fed0c5e0078011001a1a3400c40638cfa1ec42a6403d844606d462286810022003c006803d041e1f3400c806300720e1c45b805507ea22520dac27d17d622d4650846717b2118c0078011001a1fec00c803d0d961b4436787f300720f2445b8b7f07de125c11188a702ca0a4434381b50f7e1fc418b48b5802200340078a1507fa22dc3fd8ca1092e0fac00c8293050e09f43448bd916fe0a445f58a450446229c1f087830f1a05c45218747196e02542c482b9034e159c02a86d114c21fca452c78f1155225634c845c902f3484458480b8d9e1a363658ca08c93003c008800d0ff6192465084550d191926007800d002200643248b5c87ef0fdc28287968c1f0324514854d0a96183c5f147dd8c3a31544d541d98e6e29345a981d88fb30cc42bf845507c62a8422147bf8a122a3c16fc2df0ab11d861c686130b551bde02581250a2e14fc1de831300ba07ac2e446ef8072269a360c8b50072234a351c4c30972252401c893889bf1b2c4a4439989be0e620d9ca8f06c630e42848589113a05540d982cc8533070c14c46938a2a1b043d0806b173919ce4c783ed12f9175e3df803903a7175c0e9897884cb2e6466782648c3b25d419889c48bf30cc456945d783a628622ccc8dd1296253c6608aee809f013c072457b8d261a544d2452d8cd6092a225c0c50d02112c40b44df8ee22084504439786960d341cb44d98616) (q (ReplayFast.packedGroup 6 0x643c48165144e110c4de8687147518ee0f2839b052218ea0c6c929031a248a24fc49f130518ee33f80050f46154431c84ff121623b44d28927148a2ca450f46398cfe1e5c38487bb0f062a1c56f88d7148a240a31bc27d000a0ff41f589b1133e248449d8c81044618e412f85bf0c6d18e613e893b04460ff44cf8c81000a0fac35d860f14da18de4da89b3061a18d614889048a63202c4c542c7982a32c400285310af61b2c477898513a624a416389428c6723b467188ea8aa300144c288ff1306260418689348a6b0a44299ca6903e505de28781768a6300146588949131626b447a815f13b224bc24b87b0858f13fc16344d7934e23bc00c8928893f23b44d28a45124d122647589a3136231b4492440d92a2253446e8a45122d0ece1c68bdc874719ac112871e87230ba444a437f937a25b44928909103e23aa1b9c96707de258a1b7c8e107de23921b2c93707ea24e21a6c36513150cde48a88f9126a236c40f89328637192c60084f904e90c0e1e88171003225a216fc4970e7d0ac61b7891c84eb25044ac878f11d902860508066846709f40028915127a24ec5ff8941046624d212bcc211245094e17c830884a32584112892e84730e8c49741ef83de2bb2119c4f901fd081e4dd83911315008648a893d11f224ec5ff8933004224d20f7c64514ba30020f2cc0f12b21a744d2415f82be262a0edc49f11d506d648a893d11f205c43358248835306d4352418d9232110c48d417b921a2414365891302132ff455281090c41046e35d810985f20042072c3c100960ac2039c8bb0d710016002865f01ca19b44958109047208dc32b8655031a01cc072811b02f614c432d85f51522001432f866d12560b5c090828303ca278c0d48d390a6906a60338b4f1a5e1ada084c0050cbe19b4072892b0212196c08d817b03522a420bdc0e50cb6001432f866d149a24aa039c0e50cb6001432f866d12560b5c35380050cbe1224072811b0cb619b449589b7021205ec16b8a9100e61f8429e833b00ce08dc0d4cd0d031b0394002865f0cda24ac39b865a82f71fc44ea82d712e60dfc1f1845102f62a4403987e100ce14f4188832504e20a0c4878945035216140be89cd0ace1f043bb8be9050a23c20bec2df0aa905ee29d85410a1a2adc355410981ca001432f866d1256196c08d8337021205ec284817d05ae2ff439b86a703de0c0c548853309aa048469c830882f7001432f866d01ca09c4495410981ca001432f89b7066e00e44d48109133212e44f382070cda24ac08d817d121e122431b89cd03b615b45058973031a05ec29785330a6e09d4542803708de0c6a0c6c0050cbe0394336892b05ae196a0bdc0e50d4e196a084c0e50cb60cdc01c818d0236001432f866d125605ec40b825103b608cc54287130fc214bc069825304ae1aac050811f0212137435f41db800a197c072866d1256046c0be890f091227342b68207066e00e426b89a90cb606344ae89b7111e211446586390c6e18d44a28a870f761d8c3e382d714d21a9c4ea85cd1522076c61387610b5a042c36d81c3158a12fc4f8425181ca046c002865f0cda24ac0bd88170cb605f42d88b3f0472019c63082510c79081e072811b000a197c336892b02f61224300834d13aa180c4e685090766103433a82071332205c1b18bbc840f0014072865f136e180408d833709120d344ea8603139a0ecc336892b02fa1034181820712e611441f185090aae157c0bd867506921824303803909ae26a40c6895d121e223c31c86330c6a12e420f87910f2a1e4c3b187750f4e126c23c837309e603d401f805e881b0cdc17a8b0f066d0ece002865f01ca12241a689d50c0627345fe8336869b039432d80050cbe19b44958a6902350cde07280050cbe26dc24486cb13c5079624480e5000a197c1d9418d81ca046c002865f0cda24ac0c6865a8313157c2b6854102fa243a0a4c1e50d5103960728550827729b453a8b4300210396002866d050e341c0c488b70072247c14988d90cc62484148823511ee07cc48b8149066e04ec072827d12290cde0c48463066d05263108aa515f1039601f84890b0a0f8c002866d124e2054451885f0c7618dc3198925156a159c1e787bb0f821f0c1a687c70e2a1ddc3a98c2703b62fa450f840d192a03940a486da8cc70a1c002866d08aa24820c4c2871a0e0a440f980050cda0a1c490891d0526236445b8039123e125c0c4878d0f32112c5a54189916e00143368287124222b46838039123e125c493829111ee247414988d9088a2054451885f091218ec31c86330c6a1d4c13e8235122a245c06280bb144a098c3c882e303121d8c3e386b908ee11e4300838f0716198a45bc0050cda0a1c45b48ad923a2e8c2618039125d1e3e06280bb0f1e27ba0f9c8ad03e51f360ae87cc916f24bc002866d159a122210fc1a7043e10cc21c806f16010dfe00b850f06fd094629982510d4d198e0ed86708a3f051416e4489800a197c4ed866d08b70a1c49443778d4a2f2c353417f8a1e05fa12cc2370472019a0edc6370c6a17540df85ac816f1a9c3548a910a663432002cb69000901ce11c80b704b100164c28b77130e001424481db0a1216240398621154a116a039c005130e01cc45a41db8072198c0ec834280e700e44bd8987000a0a442c78bf7066e09f4143897d0686) (ReplayFast.packedGroup 6 0x12e40f78985000a125c5a68b0d033a032420d8cd500522924657836d01b6222c420805f07560ccc1d783ad140a2704530863908ee1e7c3b187a509e6052c391876b141a0d6411685030e15017e14989db0342112404f8039134e12e40f78985000a125c5a68b0d07620674064841b19aa00a45248caf06da036c463888b1082017c0ca83e509e61e9c3d486e70d0a054c05a828f0e1a24343b5857106b1054e4ed81a10892269c25c8497169a2c340ce80c90052292412d88c71116210411181ed0a860d643b6876f0ece1b6c36c86e3066a05cc0dd819110f2054a0f6c55f03da27aa0cac77d0efe1dac0ca86fe80bf052c02f87230e4a1dac0caca0d0e1e1d9c36d8359045a140c0ca81bb016a0cd40b985630dfa1fba0cec41b101e067401c89de83df0a4c20d846a83db2f343d541e382ee05d40f941dd93a6008427c82df134d07361118171181106d600b83630f7d061e4ef81a113b619ec0c340fd828a03f20c3c27d1285058e24b83310afe2b1a09ec46911de29144c2413792761a8c49b40598072069201dc1a500430a4c02c8495004e00e401d8177140e0a4413e8287073604dc27a813d02c630140c2802102f61b2c0ee897c82c70e6c5ad81cc827b00144c289df136a23bc4a1892907a619ec07f8c0519a904de02c89ff14fa09f414881f503da281c24a8039007600140bb813707362d9432c8b5b07d6100c202823304aa019c0b18187027a274c4ad89c109f20e4209ec1b504a904de02c8293095628144ff8a7d03e209f40138291140e12b401c803b0cae0884579813700fe2c1409e80fd14ce0c142c782ab030a0084448817b16c207761e986cb11ce25a449083d1135d04f65f6813d055504de5c98137086220da02cc29300b107360e685d704a907363658673036b1b2c49089af120a11744d94185931627644ef89bb11ea25dc4e387d91225016602c8405004e00e401d8a0714fa0a442e68b530d521cdc55780370572281450e83bf077612443938d1d01d6196427a827d0736061456e820702f62d841f48921135e285c4b4418584fa12dc14881b516b60a442438a6b04fa0e6c0028177039a13d4148817704fa06120dac37d09c506165358005030a0ce42ce82e9085a1d643ab82690e9a1ff415686b30a4205c460f4185800a1c2c3ac842d066e24f202cc027007200ec0f18251140e29f41488b530d521cdc68e82b916ca19641f580590b1e1f9c13e839b05521b2c4be84c514610166013825103c600e401d8a0714fa2d4c68e86590806019c1f586a9140a2d9416c82910e6e061415c800502ee09f4344854916b60e6c21e81dd02c6061c02c82150692123412a8265047606d4075848f096e07bc58f827509f2073a132c005069a0ba4358893d126e0c6c615425593b224bc4ef89c708ba244a0dac39b05361d643a0874d04ca06d202cc06f08fe0162128c5130a2a019a11dc937180222544a741e383c607de01c86c683c7009c01c83b703c616242fd81f70d51078e0f185ff0d260e9a108c3631109078e1ec86251a6e01b43d081e282ef05dc01c810119e105de0f28177109e025a083c99511da1bdc69a4097959218dc4eb407584760bec03a86b907be34b43118b3304220da415b82d5012e041a0bbc57b13b21a644d6410d91ee0c3449340d588020ffc1f58653021a239c4be8969124203544d88291120a207c4d7858914761dec12a855881ab205c1ff810d136a159406a89bb0cee25f425a892111ce02c4430800507d6069412881770a6a09f4215425192fa001426289af082a13dc3c18ad30e1217345b98c90821b03540028817029e0ff41ff83eb0ca60e0c66c810d131626b447a8977109a225c46989df0a6229143c187890eaa289c3ba81a5025227442b282c702ee271c221882f159615bc2f089d90b9a0f241a586a706ee258412882b9143a2ebc338829d0b910b1e1ff80d5021a194c1f583fd19b204a40d285310fce14d413e82c682530a443f3858904fa28ec0b2852a821b2d7c1fe878707d6205c06a8cd90706053c34a8497097a0a4432281a50d9614d44b888411116231c477890d13a602c4522803f0f061e3439587170e8e11dc23c8a9d01c20e3c1c5810d01161b7c2a28a0f0e3a04a2322c6cb04d505de2cb81768c7b088c453452b9376262c4d688f50a56252231dc9a712e223bc494895b08b2014231cc9a70d32274a31bc699135515962af856b0aca2b0c0bb896a893f127c4d9442b927624144d98d1f136904ce4d789b30b9e26d206ac10904fa0ff440b865707d6194c31b80d5096e10ac26e84db0d1200442af82910b7e0bdc35c860104222e440b281610266260c4768927128214ae111801882c323944d1897b12ce247c49c8161120504ce00286990266249449488f7122a0c34368839b046a24b2099c699026624d4111855082671a6400284970266122469984ff0873088c31c41338f061e3453f872b0e8e14ac634882901d60adc1cd40d58c6e0e0c13e800507fa100432986bb19522af417c82f70736004406a8a6d087218ec4a1893f126a24e446d891512660f8c2b580b1148a1e243c68a270eea1d1c099829111f22fa4126832502ca1a1c29e463b957a100413e86bb05f2035421c82f7002229b435b8ca907360b8c300863707fa0ffc1f586530c7623ac4d189cb130227244b689250912))) (q (ReplayFast.packedGroup 6 0x6c603d8589036213e40e441b1858e06c40ef89708363069403d858910fa18042c481b10106030c2c486d1135e2194157c2871241086e5fe825e836327044d389b502c6261205cc8c513a101ee16281cb056e250c4e5867f058e25c40e589df0072269c4e984ff0abe18040bb8083018608ac03d890d0b2e21f44e08c7f130901ee30081cb13be020c061822b139619fc01c89a713a613fc309861512e2064444582af02ee00fc0c780050436177405c83ef112a1c24173872f00f606c210dc9710c02072c4ef80830186274c4e584ff0322063c01f867f136a0abc01c89a70932184c30a88c7111605dc10d83ef1309086e11588950e161c2417387f90e5e1bfc35081b10e760b0410d42c78c02163c2ca859b03960abc43e82c71382277c48689cb0592250c04180c31a42116a164c2c70b1e072c15bc2b713bd0b1e2c782c5855e1b4415242af939e277430189d6836b16240da400f834215c401e800e80c318043178bab0ab9016e02d85f300c1033e1f88465019e101c21942338e9e08ca156c9a70322291449440df932a0e7406f42ab89ee0cc454083a2833f0e1414d807100da067c176820f06222f5a14dcbc9070906ae1f78272833319fc1118a9301290196032855a82d302c40274151845a12a2071c60f04be1aea061c2ab129a038c061858f129616244aa833112b60014156815118ea257c07d895107de103c3c48a270eea160c4a9881d0d960d244b0808103e607b459583d70a3d054606180e30b1e252c14d894c81870a1c4a6829311ba0abc4a78445199e096c5ac8cc1055a038c2a188a910ce245c1cd80b110a21e0c3c68a0110421c5c3a388ab040a05a407080c30d9e054438181ab03310abe14988dd04b6256c4a680e3180a252c22c8287122e0a4447d83d112aa06d415783e312a50abe07185091476059414988dd129623ec01f82c5129a245c16686cf02aa1d0c2ac877518650ab64a68953092e32e407d8950843f16241bc40e3852623744ad82ad01c6165401389571152219c4a9827d050e0a44498839b081a23ec01b867f0f0615b40c78a431402098c15782330182118c10f82eb06921532071c95b052609f44988957058e2534013895107de0a444a588dd11f600fc4a7834f129a110433e856b1152219c0c78ccf16322c1c2cc87110f2a038c1758c2e858f252c4a989570ad62534013895107de001414986cb12c207cc0f2895909fe180c148828704fa245c21c8930856f18045cb42af929e19f40c78ccf04c50ab660e84e5004e0ab44ac895312b625540ec8917052610343c48a2709660a4447d42ad92a60a1c48b81f303da253c25b82ad05262372156c94d171e0aae13e8930853711444a9416b82d60a6c39641e5855607920a9c95f02a600e443a416f8aee178c0b78c06855700e4678429d845202ac126429b8c8e192c3278408853316bc2d986090c0e204a134c22b0dba1b643818c950531013e027841284cb26e41f189dc84bb1a04440400d889a00320e6c66b039901d601c807484ab1a6c24241ad8ac206b207fc66d01fd094634084108377106c0dd41638cd2058a0c4c5690311090e33e82ae84830a4465740818c2e020211dc4ff0ec108ce33f8a1e842b19a43c240298d0200a200ac3ff0029041608289e683df15842b741978ac2065a07dca830041019e07d806681a7034c03340cb8996032c29341e7935626e425c899a80c70a4403141958da2269a0c8c29311dd035e244898080c706440f7868903ce09f42f4819509a2001435682870bda1734285855f0b2a16fc0f681f3008e0a4c25b80d70bae2f1c3ea82b9060e1ae4300806319f621d40dd8b7d0d41079e0f981e6840f0e0c25a897c83cf17b42f581e683eb264c2b6890083df07bc0f9c5bf03da29b426e800883df07bc1d041e78b7e011c0f341ef887a09f43568287032a17b42f585e90a1616542348463006e175c2df804703ce07b425b80d705720c1c35c861b14be07bc1928bd70702005c1b541ef8faa0e6c268800516f6103c51887830da220844a38a79133507b62df86b70d76186c17c800881af16fc5f68011117616dc1eb8b2d01ae19620f3cca901060b245f688ba83bf1b444b44063939e26ac4a389111372266c4ba834f031e0fd42238062837732cc12e8cdb08462b4406288de833b239c25e88e4832b00e40c8c5e90349054e0ef868b12bd052e120824281b7106c25c86ef1991027e0d0857d0cba20ea040c51110ba0b4202fc05f04f6250a02fc9850526276c04f8039134e125c25c841b19aa001422481a101b6222c4208081033a2924014805f01920f0c52b83c7078a0d444e58bfd002230a430b828513a618e4494847704461e7c3b1870b063a1e9428384a7140613ca040c1ef04b6261414989db013e00e44d38497097232bc20d8cd5000a0db422481a1111621043c8872114e21d8c3f68b4d0d0a157c142892904460fcc0f68bfd0102274c31c85fd08ee1c7c1c5850709f22eda040c6171852020202fc1ef04b6261414989db013e00e44d38497097232bc20d8cd5000a0db422481a1033a2924064834900be1e0c5388a7f0fca1a142af82851252088c0f6854315b61cac4d3884113a618e423b87090a0e0c3a05ac83f0e6d017e1498caf13b6027c01c898500be042c40d81e71251017e14989db0342112404f8039134e) (q (ReplayFast.packedGroup 6 0x69407d827d0a5501f614989771376244c47a845f1316069407d89df007626b429885330b0a0f8c4e3808f042a29cc5f4407b8b8a17241ec83a480cb10ac4d8405583ea2bea01dc98b137600ec0af8531034a09f44a4805505220a1c4978293044608e44e3850900ca01ec45a405582be00144e88291129227644ef817700aa244a03dc1b5025101960ea8c051339015608e8c370122030a028c06500fa018402a8601022e01444ce86b702c60512028c0b9022e019403e860100f613bc01c8083050e267c061810517ee24844be805111cd01ee03d86d101730184081827d0171040e01c802113c902e603280610bae180402a807d00ca045c08180b90d6e051635c814505ba01c423f8ba70a2a0a440d140b98366019403d806102ee27644a48b5b0522073c48984f90b9e15e40e680b88367045c03e806100aa18042848a8f06be06140ea898a830b1adc07e86b88207180403e8065022e0db40bb89d71092224c4a389ab03ce1a040c2851d151e0d2400281031312134420f80d90f2229c43b186d708f211dc1d68089071e16a45db822d163d06164eb806503ce05dc4dc898909a206140d8c287125906164a38681048e228442a829511e5058e35b86b906020514008826707b6156a08bc05500ca171a083c53d02aa2f5a073c3db0d6d02e6143892e80cb01f41498055180a02e414880610c0201940c240b98c02015403e85090aae0a1c0d940658d121adc35c8c29154a10bc032407d80f6018430080b90d6e1ae408b829300f601f430180610172180435c82e3054a00e4143827d020d01f6149806100f602e430082a511d600e44d186b905c61adc143808304fa0bdc148893f0736097c48489930dee2d4203dc06113be180414386b905c600e4494816305ea07a2030c6ad00c206440c381dd13ba008403e827d1286077c03d8997018a13241fa84230f321d4c1438c1f13de1b944ad82e30f3901ee14881cb00aa180403d80e7154501ee356806103ba277402a81cb09de008403e81f907de1804108827d12860a4c03d895b0122052c60f80d50b6206c203dc29304560a1c26b807b07a5077e03081910d5a13bc22a81f883bb1ab465e40618c0a077c010807d0c0a072c35680550c020a1c13e868905220a4c60f8941087a242c18c822303f201844ca8c0509de0c0c00c8c0300f7059444e406187de2504264832104ea1254517405580c2015403d802100fa0fbc0fc407d934e18144d2406180aa07e403e8061052609ac0ee88ec84d7015403e806100f61ab41358c1f0122030c115860504ee250a135c07d00c2089413580c283bb015435681cb0b12073c2c7896f0b22242c03d881f183e0244061822b04ee250203ec6af00a9018602a81f9000a1ab40e58589039e163c2c8807b004205dc149807d13a6221c41e88c3134a242c4b788ed066211640308a9f14e21e5c0b7841509f613f405386dd081e02bc24e86f880c301540e585911216163c4b7829311da00fc22c86ad0b12073c198807b004226944e9855f02ee1cc43b9837506e218ac1a48c7f09ea018203ec05503f2001435681cb0b12073c2c7859100f600842af81770c0a13e442088c70322269c48689710f2e31fc22c803f06621dcc2ed85d903ba1cfc03e84a10f0109ae02a81cb0b1201ec10dc02116e60b2c0fbcb53029106c6149826a80ab015410d82c1132601ec0fb893f036226c430086b905c60a1c55a82c70f321d4c37282c2858f00844d1844b05870a4c47542c1843601540fb807b0c0206c435c82e300420a1c55a81e905860a943018751132a25043908021134a112c16042c3836207dc30189410436265430086b905c61b94160c29311d907a60c889a7136a07a44cb421b8c0206c40b1c6b90d6e045e17b825e80ab18040d886b70436163c2c4859103ee01ec30081b10d720b8c010855f02ee058c02a8117056f06444d389b5132e24a40f4c94318c6112a02ac97112ce25bc47e896b12ca0154499891907ea0b020b1c02103b1045e03d8589004207642af807b03ee16442c4858f056e00840bb8117134a240c4d08939123e173c27c86810bae073208bc1770abe01ec01081f70b2216242c782b7058a045c4a0842711f224f427c81631269045e2af807b0362180435c8c290d6e12dc0fb85910b12163c16e807107860adc1fa817700420b1422383db05c61a0416389bf117a21fc41a87e912461824161884f01860014269897f197e1c7c3858b450e7e1e0c390811705760cbc01481e88587180416142c78abe01ec0d8860118521adc0fb85910b12163c16e807107860adc1fa817700420b141ed82c71216249c16482c389ea0b0c168cb2d07290b26340855f02ee18a40e642c78d020fd422386010d6e12dc30485cf09f20b1c408889f10b623dc33582230e3e1c2463e87210f5a0ca401484230a421c0c0648808858f13e42e7868107ea058c0e6891a858b267c48289b3135e24ec49083f50b9e0b0627c86810399041e49389a51282088c08342b7804225944ca8901131a30044c8898f0b9e058c4bc41f78c022e5c0d8c9d913be02e42c481cf09f2173c2c789770b22244c03d8021135a13bc0b1898a80f701ec0d885890bee07da0d8c1b11859077e42389d6836301ec2c4887d0b220b1c0d889ab138a1f5c48889751372058c4c441b180f616440d883671219) (ReplayFast.packedGroup 6 0x23844bc89630ae60d3c0c780c5089e2c1c20c87990c9a0092052c1cf014a08e203bc18f03761074131402f805e01dc134429980ee00bc14c42d580ee00bc1d942cf80ee00bc2a242c9805e01dc1cb402b805e01dc015400d80ee00bc00642c7805e01dc652425d805e01dc12e42c3805e01dc60842c1805e2eda096c077005e04b2156c077005e3252146c02f00ee19c2140c02f00ee2c8a13fc02f00ee2ec200dc02f00ee006a005c077005e002a13bc02f00ee11f213ac02f00ee22c2135c02f00ee283a133c02f00ee0caa125c02f0dbd091601786d8847300bc36e422d805e283210ac02f00ee27c20fac02f00ee1c0a0ecc077005e1bfa024c0770091073e03b86f8835f01dc36d418180ee2baa0b4c02f00ee2b120a9c9430d9624ea03dc2cf076a01ea088c86912b9031e01c81d8806b05a40a94033884a0602018c6830d0a1d6c48681f51381004e0098558805f21ec017824b111d00be0188035005e21cc063882110f621bc1f6843f0065031e3c180c711060444435887b035e00e4143887710be21bc5228bf710ad06be156802f10e621ec44b84c30cf200d4437843f18921e643a9827d0489044643d81110472225a088c88b06da00bc4398031006a00e443b887b07ea09ac22384210f2a1dd45dd85850522216a019c421101e09ac0e78896805f0a4442d80c71106301443581af10fe15fc0178857050e217c62d8731153e21bc22c80b1022100be0638883180a21ac0d7887f006600bc0188281051a218c42f8223052a216c2bf8c5b02e21cc454d8a9f0c7e290443741af84fa031c44185890a1200cc01782911116216c0da887b180a298c435843d147616140b28bbb0e6a06ba063c267018e19fc13e8862818f085411680c710e6099c10a855f10de00cc017803100fa1a24435843d08ce15cc42b885b04fe0a2c431885f04460d1a10ac0c710e6099c2a18033006a085427a84ff09ee221c43f806304ea153430082770d721adc672825e842b0dec3e186ed04ea0b0410a82c106f61f0c3a9826704fe0912160c85f050e099a13ac26704ea0ab6143885e84eb1f0c3a987c10e2a21bc1228267018e21cc03e886b005e00c4140885701621164070426784ce223a116c87f0ac2222a063c22d10ee0fd433e8031006a09d413584290f321d4c06382ad10b615b444542ad84fe0a2c122885e84eb031c44785691115031e116887707ea19f42a18033006200d4133888f018e224c13584290f221e543b187010a52152c2a6887f09ea13fc300888700c609d213bc8970c16222a13ac68f10f6170c24c87de84d712e443d40c784ce223c116887707ea031c0198031006a09d444384ff04d509d6133888f045a21dc1fa80c7006600c401a820110fe13dc135c7fb0831099e43d824b8da6222a116c039112e08b444786c910f508e6365888a845b00e444b80fb11161b0c44940c7911621ec01a80330abe19f4116887f0a521f0439080c7111e150c0188239085212e4013887684730fd443b80390d96225a116c0c7111e157c33e8033006a1654445886b10f6111c1168771148620842a5864b0de108b643584471775085662d885a818f08e4116885f0cc21a0c063887707ea157c33e8214845b08b411cc44910f508b634180c710ee0fd42af8033006200d420c84ff09ee221c43f8a6911261b3444542158d0a2a2c37842119252043449241d580ca24820c2c979092e263a0b4c8750d3a26aa073c8ad124103962c880438a22185c2aa80e70309007603b801d0de6010a067c81706c2033a03cc0e50d4d01de46381d5117208443608293050e226c451807700f2001445783ef092e11540b4421191721b2c46341f98162116454e41f58cba15f434241d583aa232a0eec6cb0075075636988b880770a4401d41c989ee264209ec1e103a204f43fa8a710d220afc333869f048e13443508d3d0392177c0a2413d827a074634f8058827b04f40cac195133d060e59581ed01fb11fc07e413d8d3e134452a87f50d220afc33386a10b9a07e409e858903a104f60c18cbd03aa09f409e81dc83a331ac29d413d8c961fd415f86910cce1a840e8876314e2091c45984ff0a0614040fa89b513a60a4c09e81f3136a077c06d82e083eb1a442f385e50da2211c43d883103da19c425b847883bf33ec4cb41dd83f207543fa82bf0d22199c35085cd03ba060c65e827d14aa089412381df07ce059429d859503ea07cc0f68cb3096e1e5c17083f519f507e63fa82bf0d22199c350827d044a13d4284850b03eb3464459867f0f2e0fbc69e41df88ce175c659879683ab1a7c120418383ba295415f86670d3e08941238297052200ec01c8689052616541258b7b13e61b4431d406d8612011c413807100da060a0e8c8c70da222e20e7c03910ed072e01c80fb034906ce32b8ca3102d058e32a822103a1057e23086a480f7005c28c807a828b0ab44da41299222277449689d71a3e251a08ec061034902e6285853b0a72216419f833b00f5018605c8a07050e165401d8209145e08040f1827d00fa0b8c24a806103a62e6c5ad86b30ffe0a4c18e87931a661ee408bc6cb02071d144be40b9940e00ec0618a5904fa01f40e98b9b1612023c365893b11ce1e3c4c7408f91de250c3c7899680fb1654546403b80fa023c2ca803b04020692047c29312260a1c49789c702e2)))) (q (q (ReplayFast.packedGroup 6 0x2a414582950e89039607280fc812b301402cc293055e239c0588247040e31ec02c8cbd0072023409585530f061e34395874703ee030c041827d05e632a449d84b7012a1d1423c82b904be03ac65541f7857e089436a40598d3e0fbc02c808c831b01f413e82870152040c49d418b840e237c47088e906de239c24b80e881c309843a480e0822b19ac4ca8997120205c45ef84b2815f11641f780050a3a20544938257022a063442585f90f5a08c405787c50e1216ac2d6822f071e0e2c0df82688253173c259845d0f5a0fd41fc83fb14861f14555818b047604a20f3c4f7146506b627b818f04461e5c0d641b189d607e20adc45915ee105201ac035034904a61228c4681fb00e428886170aae15541af835d1066025e106815a806b2f3c01c80fd006a26e4344846308d2079c04b899a81fb00d42c785950b36273c4e2891113ba09f44a380fd13ae159c3dd8a9f096606c207ec0350b3624442c789cf04fa251c0c7867f137200e404681f313360a1c149892d060a23ca04bc4d1131223cc45081b0806b25d44dc8039011a0a4c47980fd08be2714094803503e621f4268898907de20ba01ac035052603f44e2812909ee27744ba8577137223cc22f8039011a079c4cd8c7307ea31743008b0f01060bd40618947000a222201ac29301fa271409484f713ba25d42bb88f3007200d404b864703e60bcc0f3899b161e31720f8c617010504a64e789dd12ea0a4c07e89c50aee26e4479845f04ca00e400284d113121f7430e8789144e1dd42218be913ae039448840fd836226e44ba88f3052224444ee8039011a03f44e78399133607cc0bb824700720234002898907de09f409440fd8522091c4dc8039011a14242c480fd04fa262445a8ca9036a0e6c51d81650031078609e879083bf08dc65141a981b626d2055c0ab016609a2085c9b10216264a0cac905021624020b0c9b3132a042e26184b9007600e404640a98d3e06940ef84b70d7600140f084b71952030c17a813704561a040f68039011a12e44d983f50d3e02a44d8875d0f7626d42b38241120902a625b82f705f228b4008402b8ae200ac342408d821606544d5899f050e247c0468a2103e607b44bd8495131a12dc13e893905261cca046c1951356023405482b9029b07dc35340a9811a26844d38291032a26ac143891f1206269425987b70e8e02a4061822502e20c64124412d8d8a00ea089c1f303b90236143808d123d03f62c4850901fa162413e82870a120a445fe8621053502363fb8113133e0a4434182eb0119044e085899f0522240c52c807d0b2a00144bd81d311ca2634143827d123e24e41118113134e08040f189a5171e0c3425b89a3145a1aec55e82f9041d044e111897b133e26ac268851b11420afc25b8ca90185042e3cd803a811b26a413e89a9048e269c365803b020e268c08580c3044a00144d281771206259c2c2882d127230dc0c785670cfe08cc3dd87c10f860b9c1728a7114aa1ddc3a98bf904c60a4c04688e5070625ec0b0803f015a059c08982c2820f14242c48bfd04fa04b408381a30352005c2f98340825b14242c483850ab2097c55e410b935202a64d38321133d01fe1e5814a80371a9c354801b17fa26dc08580b9133201fc0548a910bea04844c3812d128a053435a806d05060a3c4958b8f11e1053601c8c2905ba0f6c1688674825b0bd413c806c80ff28b403f410b954a2ce403fcd390d75006e00d89d50d521a9c4ed8039139a01fc17982f512ba2b8c08889b703ee180c27f803913521a6424a85cd108a0014548810b130e0fbc382870b0f961e7c54c84a502d2070c0df84bf05a902a6353801b007207da03fc9d513b6273430184ff007226a44db807f12560a14138828311e22514487856d150e1f04390844b13321ae435d8d2d04be082c308407f936e00e44d489d50d3212541e089db00fe270c0028a910bea04844c3830907de02a413c83448153273427f894515c6088c186833680ff27544ed89cd0c0613fc2e6851d0ac22d4c2fd81f100fe346c4a280a9029a0a3c4878a89157502a66968bed0d79006e35484950d4e17345308a1b0be2270c0858121003624ac05489eb025a0bcc42985bb0d7104b64e684f7007226a44c383ef136e00144ae869d06720bd430782fb14da04b219cc225007226a434e83ef06120ce453a8279008d0ce64e684f7128a2b8c0e6833781fe243c14788f0825b279c3d6878307e604b2054cb3d16560bcc69c83d707b6020200dc0391352261c1f786a91436047c0858a611386125435385cd13b605d413889fd0b7e006c4e685110506185c0548b3d1852122c596888c803704444a28987000a150c27b85610cfe0bec63e87ad0f060cb41998a3f050a0a0c15088f1121e104c053801a8663070c0df82d4865f01243b442338466159a195c967097225a2194c4f109c10c8642781dc8637081416a4087810e196218cc91f0cd6268206dc0db132d01c60388659010e1352187c93d0cd62452182c0c5114a112a151c2dd00220a8c35d430192d224142c289b482af0c040ab43038a7e31442a041b78a1606dc29f42fb82222b8c38440b9936e266460584b9007226a2031c0630171092e125871c85db272c27b89c081df182c07742eb979a165c29942e196f2260216fc595179907260e4899284d308b40c041cf91fe) (q (ReplayFast.packedGroup 6 0x19ac25987ad0f6e1f143a3882b146e2fe412680ad071e0e2c0e280a4822f13dc475401d818a1a0418f88a10162128c15d82bd003a1a32060c00901861a0c34e86970181040635b8cd104bd030604680390361029e27f80fe812303dc0cf4083814e0b02040c34f07ea2c7a03dc039011901c633f88e903ce235a030c08d11d619fc0c540558b5a0cc42d5404d85d600d2010c22b028e030417380f504c61d3409a400980f60a4413e807100c20134659800902ee0084427820900a2023401d8b9b05c607a435987ff0f7a01541fa80050d96019203dc1a5009a0184004807a80e30134030800900e2069403dc2f3117d01c6048884f124207744944067806a014c69e404d809a002410d8291009a018413e8069052e00d40298985130223fc4bf828704ea246a026c29105260404046800500c200240bb827d00a2019c1f78053006a0244165823504122dcc0ea813900fa00ec65882e305de035425e804d0d662e043ff87fd056a0c7411080d7007a127a033cd3d006a08d403340639252274c4cb8179138224341fa84f9039901860318053006a213c0318053006a0244080800904fa0a443ce82cb01020534284858900c222d4038829301a9018e03187b300cf2d8401d406384fa01a45b38063050e246c11189790d0204040e988ff0012260c0bb898508ba25fc08e884f16f5018e143827d00d225e4340810103a62d9c47f8009130605dc48d8223026225fc22e8984801309f40348297001200d40298b6711fe019c031897f050e246c13a898480c7018c03d803a80c709f403480670cfe150c004803500a62d9c080828703e6018c0e98293039d01ee004803500a61f4a033c009006a014c4c081f1170d00265b9807b01220404438889900ce057c24a811f001219640e082b507d6205c2dd8083020209f401d8b9b05c60adc0348293022d002644c815f023e17a4438827d0cae08142dd82b3042e00240ed81fd00de0f7c1ee81d683fb16ec2dc814b0202189c19481fc83b7081444c815f023e21c42dd82b30012085c17182210bd2076c30c808083b704045cd81d3011a00ec34a86010122001413e80690d0632cc313829307862bb43598b09039234c43ff80dd0502076a004c61b0011081644c829100f621c4033814b04120a9c040839f0b9507f632b836313f208741e540678caa019a0ebc4330876119c04c407b80f621c444c8649023e057a03dc10103ae01ec35241f98d8a00d20fbc3f51046108a004c2ff05fa00220f1c03500a62e1a0e8c92112fa24144b4881f11cd07065c18148828b05144c240678a2e16f403382b4837b030c4ae41b18076278a0cfc38f071609a20a9c1650f1504e65f3811f029102f63f18a010fca19840d0822315821e5c05e870682372ff4516811a826f0b2c1798ca90d721fcc45d40e394da16fc07140938bd229845028a1d067e06da00ac015019902364d3899f011a1b4c4d4408185de0bc2036c3cd0c120852034c15300da24fc0408291126a014c4a38533128213fc02881e311f20a4c46d893b08aa009c034893907de001440c8287109e24546998931073602c43c1878d14ee03fc38b82b919661a9c03e85cd126606c413f408180da24fc49e893500a6251c4a1893b0526009c49c80810d96252465984f700d20fbc143884f122a34cc4988a7f0d3a0e8a040c93d126a250c036802700d224e41f7829111f20a4c0408941050e24546998a7b096502064a1893b03e6137a036c19f12860a1c49d86cb1292020404989471852185c4a082f90d7604e4300884f126203ec1b28939026e24dc093829111f20a4c46d8819122a0e6c0de893d0b12142449a80690032146c0b282b90a7617d403641bd8d3a15e427c85cf0cd612cc3d687b7153e1f14395827f0e8e1f3c51b882b093613b45fc863103fa0b52040c29111f220644a18093128e067c07d893b026e0d9449c86cb12920a8c427861f145a0f5c49883db01022a3c4a08051084e24f414384f9122a0c3c0b884b30f5a1edc13f8747092a306c532419f9286305c26f893a82df05bc403828c82a7054c4a4407380e6296a0c7c005130e0fbc01e418d844608120abc38b093a11da098c5090b12067a07ec22313960a4c47789c1121a05c427b8a930d9d01de1c9813080b324cc4b688fd186e25ba029c28700a606340ab827d01fa00e404683ef00b2199414981f3198a291453f86d10f55014e5788058801710fc0054029807202341f788db11d6203446c88d7001623a40c7822304861e5c328870b0e122c7c39f874b0f221e7c3c1834f00ee00a423b83f3094e018c1d682c1059e23b437e81c1037a0b52005c223048613dc02981710f2e1c1432887090e7e0d5439887910f76289c3a38783066600a414e84a70015055e1438157031b02a4149827d00b21a7c36887d482af042407e412d8f9a19ba095c157166503f6096805881f3246405888de81cb022408780f8812b05c431e40598d3e01640d24063807216540314059852600e404683ef025602540c68058812b0a1c02c80950b1e009c04683ef135e26c427b859b120a157c4da85df18f6248413e893b0cfe073204ac9b5135e177c63d8095004e26c404684f70ac20fbc13e893b0cfe0a1c49081cd0c69025634f81a504fa07440958095131e02341f789b500b231ec49d80e501fa0c5c14382c481fb) (ReplayFast.packedGroup 6 0x72c341808d004a009c48d8029006a008425b84bd036207cc00480c3044a0a4447f89811306261413e86bb00d20b8c1194035804e00741b682930705008601280271236008402688cd00690136014898502262614020898112fe0024061822510860532010c025004e246c4c0808d003a0db402688cd006a0a4c14882eb090601443d188e111fe00fc13e80690cfe0f3c47f8983003a0db43d18051130a002406182251302209406080690aa20b4c543823307f600843e182e5059207140b386fc809b00a466981f300760bac0fc40298012030c1128981000a023400e836d0182074c4bc8bc717422b4433e8791007a1e5c09e8983009a0b82013c97d004b023400e836d01820024061805307de00d401289b5124226c4648856b004e2f1c4c7867d069e09544d982eb144226bc24a80e8804f00740298035004a26c40048921000a02341f7836d0182030c149820713e6009c01d8677055626bc148853304fa0192013c9b1000a03040f9827d052210aa012c005011a0fbc00e8027004a272c0a289290f0629fc4108a09132e07cc13e87aa804b014c01a8027003a11440468497000a0fbc1b680c1004a00a43218b3b03e60a4c13e814d00d20ae433f8061124a02c453b402985220094013808d092e00141f7801d06da030400485a104fa1a241498069073611b41bf806103e6043458180fe804b014c01a8027000a02341f780c100120a44299827d00d20e6c1088029009e025445f82e3052601a40298035000a03040048633004a037a027c02900a600d401382910a66001404683ef001209f41cd80c100d20844028801d06da1e8c63883e308a2125c14980d50c66229c05886e901fe059453b878909ea0ae43e8865902921a9c57981210b9a28ec318868704320c2412982f70132097c21a402980a600d41488533000a02341f7800904fa0e6c06080690422014400e8451092e030c31f867f052620e4475890901ae272401f80b10f0629dc02787c505720af40a386a70b9a0152013c08d00a600d401d8029004e0a4429986cb000a02341f780090186272c0a281871252274c6958782805300ec00e8451000a0fbc060800901861b2c4e58191125202c40c382aa804f1b2c4e0401d803a25a44b881dd050e00a40f9801d12c6014c14982070012030c013822b04b600d407d808d12d2125c1b98971000a030448c80f914ee0ae40a68291020e0162014c01d0526237c013896300a600d44b480fb12ca0cac5c782871231009e5e9801d803a09f4034401d850e009c35680710bae01f4041858f0b36001406080090186019c1498b09003a0254014891d11b234c412840299612001435685d7012a04d412d8cb30012030c1158039011a024447388e3092e00a2048c25b1966009404840958012030c11584b703da02ea048c991131e061404a402584b60ee40628b8f0f322c54012401d8012030c4828901032a235c47b801d11fd01c6149802700fa020c0f980510b1e2c0c143859b0abe0024061822b0072023400280c1014a19fc033814d057202441f78211033201c2048c82512fe23fc48d89850252260a041c293151a0024061822b0d5a00142eb8083096e07b414880ba8107020c35685d7050e0024061822b04b600e400280c1161202a401a82910122053415c8307067a1ae4056897912fe23844c18bb50dd502b612d8801015a1a0418f88e908ba235a056c99111c602c408a40918d5a175c14380a9006a0a44584808304b600140218a21196604d424a8745005226444718095120100a612d80c1171e00a408b88e881071ab42eb8287000a030400480c3123a039c48d8921052610fc46c825109ea095c0c18d3080fb009c01c808d0d5a00140608009018614741488a590b2a01f413e82871612175c034839b015200d463882df092a02b405d8091123a205446c89270dd60ee428385050f2229c43b18c8b0826055c04140bb818212dc0d4819502c2046c186810a812309f4004828707362c24002868301ba02b435685d700d202a401a8c71092a0a4401c808d0182030c08180bb11c624044ca80b1148a229c53b878302ce05b415e872b08ee024463440bb850e1ab42eb827d00d202a401a8c71092a040c004839b1612001434180dd015a0a4401c808d01821a045c7819111ae23b4319850901761e4420f83490f7e15640ae8c9681771a040608009018629c452a876307ee05442098bf902ae02aa056c2870d5a175c13e8069015200d4638849500120e6c58482910072023400280c1018625e441288e1174223fc3af891b0aa2260c34080bb023614243c8879908fe0b7452a87630ea6049c0568bf9063611da054cb090012030c02980a912f2238448d81e10175009e01382910239009e13e8026811f0024061822519763242013c0fd004e078c2c780690076002406180fb0526041434481d31736023c3658ab90f1e239a013c06901fa00ec01381d303c60a4c5848b9b026a03bc1768b03050e288424a86cb0e8903be0138b9b03a600ec00480c300d20ba41158b5b000a03043cb8aed0f2203bc3dc4135804e074c00280c10012030c4bc88e105c2094207ec27d180a009c046803b19c201a40028291050e2d8406083ef01fa1b2c4908905135e05c40d689b081fb030407e8928814b01440608009018620e44e589bd11d6249448489c902e2))) (q (q (ReplayFast.packedGroup 6 0x142c2e285c303d6287402e402382e21a641f784f9120e027c3f2822704522a7c53887af0a4a008c04bc3ef09422dc2045c3ef0666315a044c08b025e0a62042c3f5186101ae4ad880313a500ee1c38617033600ec2aa4069936632044d88b95136901564b58991141226f2024c4c1086900761c78699000216b43c183ef011e06f40e281bf02d2007400f84bf0826015427482bd0231005603d80ac80271b2c03840078a122c92001ca9105b6006a000c08301a2013403885d30baa044c04b806b09fe033c0d8807b0d32021404885cd00b2125c040800100d21144001804d00e215ac03d805907de0014041860309fe1a6400d8a4d0596014c13d807d0176037c0048a950f061eec1a584130c1a007a001c07b00b20fbc02684ff0d32024404780510036293415c82cb00a604340de8a4500fa1e0c52d872b01e900060898085019e06c403d80830d32034402684ff00e217542e98081012e01ac2e68001017609ec0288a5b00b201ec0488083011e293403a8053037a29145cf80f480030db406781b10226021403d80830d32034402684ff00e217542e980810836024402c849707de0014301809700d600fc04785cd00121c2438f870b0f761e0c39487c9000210f40608003082e028c00984b7097e12ec00a814f0092037405980530fb6077c19f800680930db41f7860309fe1a6438c876b03b2012423d838f003e0d5c0298b17051215b404a40498d3211d460c80e48027028c03d849707de1a64047847718d203ac044810f033e053c40b8015002603d406680a1029606f2001c083009a01c420d836d00020fbc27f86990e3e1ca424b8603011e139c23b8c69071e0e3419a87650ed21dac024835701da03c42a781d90326041a000c69909fe0fbc38587c90e3e1ca43848783092e180c047873f082602fc25f84bb01aa0004001838f061611ec2da854f021e080c13340d5864a00fc04783350eca1da43b5804906ae02cc58b80d500a502fe1f7869908ee31a41c781308103024402c849707de0014026808f00ce02e405f80a500ca0474121879f0e120204634878306da104c098c335021e0cba040c0b900d2019c5e3808081eb01ec24b83ef0d3212dc12f8c6908ee126c0fd80f505a9047605280650e7d034604b806b022600fc28485cd01a216340ff40d181a2033c0d8809700d6044c01f850900f61734638801b021228141de853f01d3016c0ac81171455034604b806b0b9a2932067c6ad0159004e009804d0a1a0cec1ad80e90a7227b404a855f150e01f200ac81701a210d40a08014802714242c580cf18720d8400940dd8baa174c0c04085827201f4111805301ba173408e80850261047609c807d0446014c2e6811d149a01aa08ec69f023a01ec0d24139826217345b981bd044a09c402941138a3a044a09ac581121a161c4b84131812e01aa089c08300e2173c01f40418082261204bc0830ba201c200bc097034617142e580170bde0f5c089412d92522bf40294129827604dc049407984420e6c1658078804f192c01340ab8d3202aa090c4730961047623984ae822f11cc596411588e60ea2089c473074904464028020804f1934013402f8d3600ba02ac69900a904363368198820719cc081410b86260f82039c2f500e502ae1f78156803f007c055402380460b1a083c023058104166068066816b0b5c05a40fd8cda0a7207dc699047503e633581ee81ef084c04840f3847e0242077c175004103a619d8c6e81a7143428780d2801300240c740e780120f5205cc0090171006e004801a81c3002418140df80120bea06ec0090221035e0048c3c81ab00240c440c380121b82060c009054102fe0048bf08177002457140af801233ba056c00919bd02a60048cac814b002466640958012243a048c009136d023e0048844811b002423740838012275203ec009128901c600489da80d700244f04069801225ca033c0091331019600489e680c3002423840598012261a029c0091255014600488f0809f00242d1404d8012273201fc009138500ee00485a4807300242cf4029801227aa013c4fb09fa0972012c009128a26644ae825111e100860048cae803b0024422895d13aa03dc079819e80130a1c00e836d004e00a4149820701f602340108291004a00ec00280090186023c0bd8b6107de00e410f85890a1209f403481b505d219ec51d82cd029e0554035855903f60d2402684bd099a133c0ce8301106227cc10a803f02b6038419380bf04890136010801d06da009401d8027052203ec04680290526023c5b080390b12142413e81b5059a053c51d816500d219ec00480c305d2087c02883ef02f6081c00280c10d661ffc3fe831d0e821d8c5298145093e055c3658bf504d6248201cc3ef07a61b2c01ac1d1135d00a60108027052203ec012803b000a00741b6800901862f1c5cd81d3116a29ac13e806916b60ba415b8b750d9624844d78905098a20c407d808d003a030400480c3044a05c422e89b3144212542a38c8b09fa13ec3c187890e56289c0b78c68804f0694012c067001209f41cd806900420a4401c808d003a0db406080c30212046c0e98131096e29ac14982a905621a040138051029a009415c80ad124602bc46c40278042046c084827d052200e42888617165630a4096826d0545009648d897f11fe260c43689788043) (ReplayFast.packedGroup 6 0x3400880ad0e6e02d403d8121050a008c04686ad0bae030401b8057023e27f41388005149a173424a81a10bd2005c07780e7006200e43f287e3153e208401582210c9a34340b280331886148402a89ae805729c404680c1000a02cc3cb840f03920c9462181bb09721312011c00d015a1cdc05a807b02420a14091827105ae293407180c70366009c32c802304b20c4419d8061009210dc26e8098804f19542978d0c804702b407181090022003405a807b0cb20964127853d009e0d6c191810b07b20452008c283001b02b403d86ad000a008c6388011005e009c4f485d7006a00f40068841121a272c4cb8943001e00ac4e9860100b900d617a80730d7234b41008129009d0036056812d000a008c008802713d200d43f188210fd61c043f286ad0bae003403d4027815a00bc008802318e2001403d80e3008624344da89cb130a274c22983ef00da003c03a8026808702b40968011004631c4002804305ea296c13d810104be136c26e80c1106e082c01a83090fca0ae4502804b14aa0ef40b1812b01a6026c32c4043815a038c0178011004631c4002807b007a0106369893b120a26c4640897d13660fbc186402f804631c424a812d04f200bc0218943136a265c4c281a911420102021c0ad004609e4356802f0bae27a40088005025a01ec01a87e50fd61f8c3808821001b1b4c006403d8736009e1798078801b29540d0893b106226c4640898f044618b4013800d14c202244b4402f815a008c13c801118e21254096807b0342038c01e802f128626d44e989cb130a088c34c84ff07de03fc020c28f11dd00f614780c0805f02b40718279002204b401a802f157a1aec65482e303ca1b4c49d89b1136613fc05e4035920e1b4c07b402f815a008c13c8c7104be0bdc03c80e30022001403d802f07de2db2017c7e503421b4c013c9b1007a26ca008c0ad004631c424a8005025a01ec35681a10212046c4f485d7096e004413c807300de09ec01b808d004e041436988ef130a02c413980d90abe027409a402781e601da008c0ad0046009c08d84b70d5a04242eb89e90a122ff46388495000a04b403d81a1006a004409382f900f200bc4208943121a274c4cb898500821e443f2841f120e0d242af817d0ab2045c04340418d3206845388a550ec605442fe86f50156007c5ea809e805f02b4084803513d204b401789070da603ca008c07b002222ec24583db022e0e52017c0ad00f604b4002802318e2125408486ad0bae046c25b80270da61f8c41087e513d2068449d8831190226cc4c7897d044605442fe80cb005e027a01ac0ad023612dc011810918e21254096828f006a1b4c4a1899711de22844c24035820624ea013c61700b9008e01a80ad004e008c03a8043000a01ec13d80c100da030403140358086009c01c80ad0046296c17a86b90c0204b4073800500f61ab40d0813b13d2175c13d8031006e02343f58701008a010455380350692069c1374041935e25fc02088e8806b039c022808d006e00e40d08aa70692069c3698034808b26c44c088eb0083125c1394027815a008c52d82f50d720f7c0968043000a01ec0d08bfd02122cac00889e9027e00c408887e3004e27044cb83f500d5009e0568043000a04244f480310fca2a7c01182f51656017a011c0ad025a010c073800500f6011401389c1121a26d44e9898508a6008a013c041004d018e01887e5153e017e3698492808b0104056804301ce038c09b80270736270402f84f713950106056812d0086039c002807b021227a400b80450266010436989c1121a008c4e9404581ce022c4a189d30d32018a00bc11b17fa01ec30b85111852005c1368010808709e4056807b008604b44a18223008a00a44e089cb09ee017c4e98699000a06844da898508a60fbc618405f815a0014096807b0d5a068407185d713d204dc483895b16621f92022c0ad025a010c4a182231382001403d81a10212046c01d89b513d2036c4cb89d307ea1a6427c8797163e07dc3f28349018a241c477855f0186011402f81a68087010c013c6d3005202b4002812d00f606844d7893b106225f44d88c8104460fbc27b802708ae1e5c384870b0836038c3dd87ad0e7a1f2409989b3054a065c2e080f901f601a45238b170c1a13643b68739035e12040e34043815a0014096807b0d5a04242eb86d3004d00ee08d810917fa185c0218511026e30a42c9801107b600ec2db402793d226bc49d883112fa3204042898f0aea169c013408b8da602164f481a1135e24ec4d9898f190215d411184f90109022615c8a0513f60cfc0a9407791ce24840d5897c80db00144c289d31396256c494890d07de0894007402f84560fbc0d087e50fc61fb453887570ec61f1c1fb81511402208404b80cb00ee08b412280dd00da00bc263838d0b5e06fc13b402f845a03741228239045600bc0fa82ad057606340e1829f033e022203bc0c90df5009e34287e31042032c3f28a71012e022c500876314aa2a7c11181a10f2e05ac27d802702e6178c4fd824d01fa148c15d840b0472028438d8779098e01da05fc9f50b59027e538809f07e6092a004c04d00fa02ec1118008816700141708b311299028e4d9893b1362254c115803c814329c41f98a7107de103c196872d0496027e1f78a710ec6104c0728c6880bb17a43528a61024a)) (q (ReplayFast.packedGroup 5 0x144056810904f602a2002c0030342016400181a100a6001c04a803f02e2000c0d080530c86024400c80148007008c0068009000e002c056801d0006020c00b82010126013a001c00d00b202b403d83ef001631c40028053001201f41118007012a1a64038801b00060c3450282d9009a0ef400785090212162c07480e0803b0b2c00d400b801a016400280530122001c04a800900fa023c01f80ad00f6125c1f7801d002e038c09b804d00ce02e40de869d0015007603d800d007e014c004807d0446001c04a80830d321174038400f8a7205fc2a04009804600240078091000e014c056807b18e2006c02c8495140a0b2c1f78a1d077a06f4016869d044a020c009810904f601340538050802731c4007801b140a0ef452d82f50d720f7c00380350286142411e805a8013003c0488007012a039c01f80ad00f600ac1a1805302e2002400080d70a421ed453f827b00a2291402c400980f61ab404880e304f6175c02c813700a2125c0de8225114d001e00e800704f202a2003c01d001e01c403380090a3a033c0d8807b18e2000c015800500360fd413c803d140a0b2c1d583b5077a06f400381b70d3a0134000808309fe180c05f81bf0101002613c800f007e004c014801d00ce00940008083019e06c4007807d0056014c111807b0d320fd4038804d0c0613dc002805900122a54382865118fa1eec1a98a270e8e0ccc30687af003e14b415c801a8057003c16b801a804b003c01f8013009a13dc00e8067019e06c403d813707ea02e40328005037a1a741478024804f1b2c048401384f2003c013808301ae003c03e801d0122019c02c83ed002606c403d8283025a125c34c822301fe0a3c028401380260242013c03b01590076056801d04f2042405d401d803a008e00782d7003602b200ec00f00a601c404880ad00f6001413c810901c601f402680010106088c27f86990c06008c6388059003612541f78a0505961c2c38483ab0f3e1f2400e8a988047003c03880ad0212013407180830c0601ec34c84ff00a609e403e822300020014048803f005201641f78497017e1c2c3848a9518fa06e43cf87c906920c941998a99003a0e2403f8b12802301443c18a44801f0044056800d00f61ab40028271050a030401185d70056009c018802f121a272c00789d28063009c056800d0056031c0088737016a01ec09082850046023435685d7018200dc16b811f13fa09c40028a4d0342088418a80b71a1a14dc62181350d0a1f943f180a3104212e40dd402f800a0102013c00d015a1cdc52680b500f6048401580c7004e048c16b81df04e2015c0088bfd0236011c5f6848a8057) (ReplayFast.packedGroup 2 0x84011800500060684029808f0c8218fc02c8007015e02ec052807b18e2007417a80e30202125404881bd16920004041827b0c0209fc0084007800e00140018109002602a2003c003034201c401381b0800b000c0d0800500a2001c001827b0175001e00181a1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  intro h64 h92 h96 h106 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3896,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1120 7),(R u121 Z2106 121),Z2806⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3966,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u92 Z1411 92),Z2304,(R u57 Z3015 57)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1578,(R u57 Z2502 57),Z3384⟩,⟨⟨Z894,(R Z4117 u106 106),Z894,Z894⟩,Z1848,Z2664,Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3915,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1216,Z2192,Z2850⟩,⟨⟨Z417,Z3982,Z417,Z417⟩,Z1456,Z2336,Z3183⟩,⟨⟨(R u70 Z674 70),(R Z4055 u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1685 65),Z2563,Z3463⟩,⟨⟨Z939,Z4133,Z939,Z939⟩,Z1892,(R Z2696 u120 120),Z3739⟩⟩,⟨⟨⟨Z163,(R Z3931 u120 120),Z163,Z163⟩,(R u121 Z1260 121),Z2225,(R u57 Z2921 57)⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,Z1490,Z2387,(R u64 Z3265 64)⟩,⟨⟨(R u71 Z729 71),Z4072,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1741 u106 106),(R Z2593 u122 122),Z3566⟩,⟨⟨Z1017,(R Z4149 u120 120),Z1017,Z1017⟩,(R u70 Z1951 70),Z2738,Z3791⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1345 u28 28),Z2242,(R u57 Z2950 57)⟩,⟨⟨(R Z551 u28 28),(R Z4021 u106 106),(R Z551 u28 28),(R Z551 u28 28)⟩,Z1532,(R Z2432 u112 112),Z3327⟩,⟨⟨(R u65 Z837 65),Z4089,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1780,Z2648,Z3613⟩,⟨⟨(R u6 Z1071 6),Z4165,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2016,Z2765,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1139 71),Z2126,Z2810⟩,⟨⟨(R u1 Z373 1),Z3970,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u92 Z1415 92),Z2317,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z630 u69 69),Z4042,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u96 Z1637 96) u128 128),(R u121 Z2516 121),Z3408⟩,⟨⟨Z900,(R Z4121 u106 106),Z900,Z900⟩,Z1852,Z2675,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3919,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1226 57),Z2196,(R u64 Z2861 64)⟩,⟨⟨Z428,Z3987,Z428,Z428⟩,Z1466,Z2353,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z691 7),(R Z4059 u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1696,Z2567,Z3481⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,(R Z1902 u69 69),Z2712,Z3762⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1291 u28 28),Z2229,(R u57 Z2925 57)⟩,⟨⟨Z490,(R Z4008 u120 120),Z490,Z490⟩,(R u96 Z1510 96),Z2394,(R u64 Z3270 64)⟩,⟨⟨Z752,Z4076,Z752,Z752⟩,Z1746,Z2616,Z3572⟩,⟨⟨Z1032,Z4153,Z1032,Z1032⟩,(R u7 Z1976 7),(R Z2751 u125 125),Z3805⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3952,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u92 Z1354 92),Z2269,(R u57 Z2954 57)⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,Z1547,Z2442,Z3335⟩,⟨⟨Z849,(R Z4105 u112 112),Z849,Z849⟩,Z1795,Z2652,Z3641⟩,⟨(R u70 Z1089 70),(R (R Z2061 u112 112) u120 120),Z2784,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1152 71),Z2139,Z2817⟩,⟨⟨(R u65 Z399 65),Z3974,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 (R u92 Z1419 92) 96),(R Z2327 u125 125),(R u57 Z3112 57)⟩,⟨⟨(R u6 Z647 6),Z4046,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u65 Z1670 65),(R u121 Z2525 121),Z3432⟩,⟨⟨Z909,Z4125,Z909,Z909⟩,(R Z1874 u5 5),Z2682,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3923 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1235 57),Z2209,Z2882⟩,⟨⟨Z437,(R Z3994 u106 106),Z437,Z437⟩,(R Z1477 u125 125),(R (R Z2377 u106 106) u112 112),(R u64 Z3221 64)⟩,⟨⟨(R u7 Z701 7),Z4063,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1707,Z2579,Z3509⟩,⟨⟨(R Z976 u28 28),(R Z4141 u112 112),(R Z976 u28 28),(R Z976 u28 28)⟩,(R u6 Z1920 6),Z2724,Z3778⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3940,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1300,Z2234,(R u57 Z2929 57)⟩,⟨⟨Z510,Z4012,Z510,Z510⟩,Z1514,Z2419,(R u64 Z3278 64)⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1757,Z2627,Z3578⟩,⟨⟨Z1039,Z4157,Z1039,Z1039⟩,(R u71 Z1993 71),Z2755,Z3829⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3958 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 (R u92 Z1402 92) 96),(R (R Z2275 u106 106) u112 112),(R u57 Z3001 57)⟩,⟨⟨Z587,Z4029,Z587,Z587⟩,(R u96 Z1563 96),(R u64 Z2451 64),Z3351⟩,⟨⟨Z860,(R Z4109 u120 120),Z860,Z860⟩,Z1823,Z2656,Z3652⟩,⟨(R u70 Z1099 70),(R u57 Z2072 57),Z2788,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2143,Z2844⟩,⟨⟨(R u65 Z408 65),Z3978,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1450,Z2332,(R u57 Z3122 57)⟩,⟨⟨Z656,Z4051,Z656,Z656⟩,(R u65 Z1679 65),(R u121 Z2532 121),Z3441⟩,⟨⟨Z921,Z4129,Z921,Z921⟩,Z1884,Z2689,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1252 121),(R Z2221 u123 123),(R u57 Z2917 57)⟩,⟨⟨(R Z469 u106 106),(R Z3999 u112 112),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1481,Z2383,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1720,(R Z2588 u122 122),Z3519⟩,⟨⟨Z1004,(R Z4145 u112 112),Z1004,Z1004⟩,(R u70 Z1944 70),Z2729,Z3784⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1320 u122 122),Z2238,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,(R u96 Z1522 96),Z2424,Z3319⟩,⟨⟨(R u65 Z826 65),Z4085,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1769,(R Z2644 u123 123),Z3593⟩,⟨⟨(R Z1051 u69 69),Z4161,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u71 Z2000 71),Z2759,Z3837⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 (R u92 Z1406 92) 96),Z2299,(R u57 Z3011 57)⟩,⟨⟨(R Z601 u5 5),Z4033,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1570 96),(R u57 Z2493 57),Z3375⟩,⟨⟨Z876,(R Z4113 u106 106),Z876,Z876⟩,Z1828,Z2660,Z3665⟩,⟨Z1105,(R u57 Z2081 57),(R Z2801 u120 120),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3897,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1122 7),(R u121 Z2107 121),Z2807⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3967,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 (R u92 Z1412 92) 96),Z2306,Z3052⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1579,(R u57 Z2503 57),Z3385⟩,⟨⟨Z895,(R Z4118 u106 106),Z895,Z895⟩,Z1849,Z2665,Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3916,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1220 57),Z2193,(R Z2855 u120 120)⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,Z1457,Z2340,Z3204⟩,⟨⟨(R u70 Z677 70),Z4056,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1687,Z2564,Z3469⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,Z1895,(R Z2698 u120 120),Z3749⟩⟩,⟨⟨⟨Z164,(R Z3932 u120 120),Z164,Z164⟩,(R u121 Z1261 121),Z2226,(R u57 Z2922 57)⟩,⟨⟨Z481,Z4005,Z481,Z481⟩,(R Z1505 u32 32),Z2388,(R u64 Z3266 64)⟩,⟨⟨(R u71 Z730 71),(R Z4073 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1743 u106 106),Z2594,Z3568⟩,⟨⟨Z1019,Z4150,Z1019,Z1019⟩,Z1958,(R Z2747 u125 125),Z3792⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1346 u28 28),Z2257,(R u57 Z2951 57)⟩,⟨⟨(R Z552 u28 28),Z4022,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1534,(R Z2433 u112 112),Z3328⟩,⟨⟨Z840,(R Z4102 u106 106),Z840,Z840⟩,Z1786,Z2649,Z3620⟩,⟨⟨(R u6 Z1073 6),Z4166,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2028,Z2766,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1146 71),Z2135,Z2811⟩,⟨⟨(R u1 Z379 1),(R Z3971 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u92 Z1416 92),(R Z2323 u125 125),(R u57 Z3106 57)⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R u1 Z1644 1),(R u121 Z2519 121),Z3410⟩,⟨⟨Z902,(R Z4122 u106 106),Z902,Z902⟩,Z1860,Z2676,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3920,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1229 57),Z2197,Z2862⟩,⟨⟨Z431,Z3988,Z431,Z431⟩,Z1468,Z2363,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4060,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1698,Z2568,Z3486⟩,⟨⟨Z954,Z4138,Z954,Z954⟩,Z1905,Z2721,Z3763⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1292 u28 28),Z2230,(R u57 Z2926 57)⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,(R u96 Z1511 96),Z2395,(R u64 Z3272 64)⟩,⟨⟨(R Z760 u32 32),Z4078,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1749,Z2618,Z3574⟩,⟨⟨Z1034,(R Z4154 u120 120),Z1034,Z1034⟩,(R u7 Z1977 7),(R Z2752 u125 125),Z3806⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1360,(R (R Z2270 u106 106) u112 112),(R u57 Z2955 57)⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,(R Z1558 u32 32),(R u64 Z2445 64),Z3337⟩,⟨⟨Z854,Z4106,Z854,Z854⟩,Z1798,Z2653,Z3642⟩,⟨(R u70 Z1091 70),Z2064,Z2785,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),Z2140,Z2818⟩,⟨⟨(R u65 Z402 65),Z3975,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 (R u92 Z1420 92) 96),(R Z2328 u125 125),(R u57 Z3116 57)⟩,⟨⟨(R u6 Z650 6),Z4047,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1673 65),(R u121 Z2528 121),Z3433⟩,⟨⟨Z911,Z4126,Z911,Z911⟩,(R Z1875 u5 5),Z2683,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3924 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1246 121),(R Z2217 u123 123),(R u57 Z2914 57)⟩,⟨⟨Z440,Z3996,Z440,Z440⟩,(R Z1478 u125 125),(R (R Z2378 u106 106) u112 112),Z3237⟩,⟨⟨(R u7 Z703 7),Z4065,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1710,Z2580,Z3512⟩,⟨⟨(R u92 Z979 92),(R Z4142 u112 112),(R u92 Z979 92),(R u92 Z979 92)⟩,(R u70 Z1938 70),Z2725,Z3780⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3941,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u92 Z1306 92),Z2235,(R u121 Z2942 121)⟩,⟨⟨Z516,Z4013,Z516,Z516⟩,Z1516,Z2420,(R u64 Z3281 64)⟩,⟨⟨Z814,(R Z4082 u112 112),Z814,Z814⟩,Z1760,Z2639,Z3579⟩,⟨⟨Z1041,(R Z4158 u120 120),Z1041,Z1041⟩,(R u71 Z1994 71),Z2756,Z3830⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3959,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u92 Z1403 92),Z2276,(R u57 Z3002 57)⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,(R u96 Z1564 96),Z2457,Z3353⟩,⟨⟨Z863,Z4110,Z863,Z863⟩,Z1824,Z2657,Z3653⟩,⟨(R u70 Z1100 70),(R u57 Z2074 57),Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,(R Z1187 u32 32),Z2170,Z2846⟩,⟨⟨(R u65 Z409 65),Z3979,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1451,Z2333,(R u57 Z3123 57)⟩,⟨⟨(R u70 Z661 70),(R Z4052 u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1681 65),Z2537,Z3445⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1886,Z2693,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1255 121),(R Z2222 u123 123),(R u57 Z2918 57)⟩,⟨⟨(R Z472 u106 106),(R Z4000 u112 112),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1486,Z2384,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z723 71),(R Z4069 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1722,(R Z2589 u122 122),Z3545⟩,⟨⟨Z1005,(R Z4146 u112 112),Z1005,Z1005⟩,(R u70 Z1947 70),Z2730,Z3786⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,Z2239,(R u57 Z2947 57)⟩,⟨⟨Z527,Z4017,Z527,Z527⟩,(R u96 Z1523 96),Z2425,Z3320⟩,⟨⟨(R u65 Z830 65),(R Z4086 u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1774,(R Z2645 u123 123),Z3598⟩,⟨⟨(R Z1053 u69 69),(R Z4162 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u71 Z2002 71),Z2760,Z3839⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3963 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 (R u92 Z1407 92) 96),Z2301,(R u57 Z3012 57)⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,Z1573,(R u57 Z2496 57),Z3376⟩,⟨⟨Z880,(R Z4114 u106 106),Z880,Z880⟩,Z1833,Z2661,Z3670⟩,⟨Z1110,(R u57 Z2083 57),(R Z2802 u120 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R u121 Z2109 121),Z2808⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3968,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 (R u92 Z1413 92) 96),Z2307,(R Z3076 u28 28)⟩,⟨⟨(R Z627 u69 69),(R Z4040 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1586,(R u57 Z2505 57),Z3386⟩,⟨⟨Z897,(R (R Z4119 u106 106) u120 120),Z897,Z897⟩,Z1850,Z2666,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3917 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1223 57),Z2194,(R Z2856 u120 120)⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,Z1462,Z2341,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4057,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1693,Z2565,Z3470⟩,⟨⟨Z947,Z4135,Z947,Z947⟩,(R Z1900 u69 69),(R Z2699 u120 120),Z3759⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,Z1263,Z2227,(R u57 Z2923 57)⟩,⟨⟨Z484,Z4006,Z484,Z484⟩,(R u96 Z1508 96),Z2389,(R u64 Z3267 64)⟩,⟨⟨(R u71 Z732 71),Z4074,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1744 u106 106),Z2604,Z3569⟩,⟨⟨Z1022,Z4151,Z1022,Z1022⟩,(R u7 Z1965 7),(R Z2748 u125 125),Z3801⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1347 u28 28),Z2258,(R u57 Z2952 57)⟩,⟨⟨(R Z553 u28 28),Z4023,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1545,(R u64 Z2438 64),Z3331⟩,⟨⟨Z845,Z4103,Z845,Z845⟩,Z1789,Z2650,Z3632⟩,⟨⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z2034,Z2767,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),Z2137,Z2812⟩,⟨⟨(R u1 Z383 1),(R Z3972 u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u92 Z1417 92),(R Z2325 u125 125),(R u57 Z3110 57)⟩,⟨⟨(R u6 Z635 6),(R Z4044 u120 120),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u1 Z1647 1),(R u121 Z2522 121),Z3412⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1866,Z2677,Z3715⟩⟩,⟨⟨⟨Z88,Z3921,Z88,Z88⟩,(R u57 Z1231 57),Z2198,(R u64 Z2868 64)⟩,⟨⟨Z433,Z3992,Z433,Z433⟩,Z1471,Z2365,Z3211⟩,⟨⟨(R u7 Z695 7),Z4061,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1701,Z2570,Z3501⟩,⟨⟨(R Z973 u28 28),Z4139,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u6 Z1912 6),Z2722,Z3775⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3937,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1293 u28 28),Z2231,(R u57 Z2927 57)⟩,⟨⟨Z504,Z4010,Z504,Z504⟩,Z1512,Z2396,(R u64 Z3275 64)⟩,⟨⟨(R Z787 u112 112),(R Z4079 u106 106),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1752,Z2619,Z3575⟩,⟨⟨Z1035,Z4155,Z1035,Z1035⟩,(R u7 Z1978 7),Z2753,Z3823⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1362,(R (R Z2271 u106 106) u112 112),(R u57 Z2956 57)⟩,⟨⟨Z584,Z4027,Z584,Z584⟩,(R u96 Z1561 96),(R u64 Z2449 64),Z3339⟩,⟨⟨Z856,Z4107,Z856,Z856⟩,Z1799,Z2654,Z3644⟩,⟨(R u70 Z1093 70),(R u57 Z2067 57),Z2786,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),Z2141,Z2819⟩,⟨⟨(R u65 Z403 65),Z3976,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u92 Z1421 92),Z2329,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z651 6),Z4048,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u65 Z1675 65),(R u121 Z2529 121),Z3437⟩,⟨⟨Z913,Z4127,Z913,Z913⟩,Z1880,Z2687,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1249 121),(R Z2219 u123 123),(R u57 Z2915 57)⟩,⟨⟨Z442,Z3997,Z442,Z442⟩,(R Z1479 u125 125),(R (R Z2381 u106 106) u112 112),Z3257⟩,⟨⟨Z709,(R Z4066 u106 106),Z709,Z709⟩,Z1716,Z2583,Z3514⟩,⟨⟨(R u92 Z986 92),(R (R Z4143 u112 112) u120 120),(R u92 Z986 92),(R u92 Z986 92)⟩,(R u70 Z1940 70),Z2726,Z3782⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3942,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u92 Z1307 92),Z2236,(R u121 Z2943 121)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,Z1517,Z2421,Z3317⟩,⟨⟨(R u65 Z821 65),Z4083,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1763,(R Z2641 u123 123),Z3589⟩,⟨⟨Z1045,Z4159,Z1045,Z1045⟩,(R u71 Z1997 71),Z2757,Z3833⟩⟩,⟨⟨⟨Z315,Z3960,Z315,Z315⟩,(R u92 Z1404 92),Z2291,(R u57 Z3003 57)⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,(R u96 Z1567 96),Z2488,Z3372⟩,⟨⟨Z873,Z4111,Z873,Z873⟩,Z1825,Z2658,Z3656⟩,⟨(R u70 Z1102 70),(R u57 Z2076 57),Z2797,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 Z1191 96),Z2179,Z2847⟩,⟨⟨(R u65 Z411 65),Z3980,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1453,Z2334,(R u57 Z3124 57)⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1682 65),Z2541,Z3446⟩,⟨⟨Z935,Z4131,Z935,Z935⟩,Z1889,(R Z2694 u120 120),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1257 121),Z2223,(R u57 Z2919 57)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,Z1487,Z2385,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4070,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1725,(R Z2591 u122 122),Z3563⟩,⟨⟨Z1011,Z4147,Z1011,Z1011⟩,(R u70 Z1949 70),Z2733,Z3787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1339,Z2240,(R u57 Z2948 57)⟩,⟨⟨Z534,Z4018,Z534,Z534⟩,Z1525,Z2427,Z3321⟩,⟨⟨(R u65 Z832 65),Z4087,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1775,(R Z2646 u123 123),Z3602⟩,⟨⟨(R Z1054 u69 69),(R Z4163 u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u71 Z2003 71),Z2762,Z3840⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3964 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 (R u92 Z1408 92) 96),Z2302,(R u57 Z3013 57)⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1575,(R u57 Z2497 57),Z3380⟩,⟨⟨Z886,(R (R Z4115 u106 106) u112 112),Z886,Z886⟩,Z1846,Z2662,Z3689⟩,⟨(R u7 Z1113 7),(R u121 Z2102 121),(R Z2803 u120 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1129 7),(R Z2112 u106 106),Z2809⟩,⟨⟨Z368,Z3969,Z368,Z368⟩,(R u96 (R u92 Z1414 92) 96),Z2309,(R u92 Z3098 92)⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u92 Z1614 92) 96),(R u57 Z2506 57),Z3390⟩,⟨⟨Z898,(R Z4120 u106 106),Z898,Z898⟩,Z1851,Z2667,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3918 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1225 57),Z2195,(R Z2857 u120 120)⟩,⟨⟨Z425,Z3986,Z425,Z425⟩,Z1465,Z2342,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z686,Z4058,Z686,Z686⟩,Z1695,Z2566,Z3472⟩,⟨⟨Z950,(R Z4136 u120 120),Z950,Z950⟩,(R Z1901 u69 69),Z2700,Z3760⟩⟩,⟨⟨⟨Z188,Z3934,Z188,Z188⟩,Z1269,Z2228,(R u57 Z2924 57)⟩,⟨⟨Z487,(R Z4007 u120 120),Z487,Z487⟩,(R u96 Z1509 96),Z2393,(R u64 Z3269 64)⟩,⟨⟨Z746,Z4075,Z746,Z746⟩,(R Z1745 u106 106),Z2615,Z3570⟩,⟨⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u7 Z1971 7),(R Z2750 u125 125),Z3803⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3951,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u92 Z1353 92),Z2259,(R u57 Z2953 57)⟩,⟨⟨(R u92 Z561 92),(R Z4024 u112 112),(R u92 Z561 92),(R u92 Z561 92)⟩,Z1546,(R u64 Z2441 64),Z3333⟩,⟨⟨Z847,Z4104,Z847,Z847⟩,Z1794,Z2651,Z3633⟩,⟨(R u6 Z1077 6),Z2035,Z2768,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1150 71),Z2138,Z2813⟩,⟨⟨Z391,Z3973,Z391,Z391⟩,(R u96 (R u92 Z1418 92) 96),(R Z2326 u125 125),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u1 Z1653 1),(R u121 Z2523 121),Z3413⟩,⟨⟨Z907,(R Z4124 u112 112),Z907,Z907⟩,Z1869,Z2681,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1234 57),Z2201,Z2869⟩,⟨⟨Z434,(R Z3993 u106 106),Z434,Z434⟩,(R Z1476 u125 125),(R (R Z2376 u106 106) u112 112),(R u64 Z3216 64)⟩,⟨⟨(R u7 Z697 7),Z4062,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1704,Z2574,Z3508⟩,⟨⟨(R Z975 u28 28),(R Z4140 u112 112),(R Z975 u28 28),(R Z975 u28 28)⟩,(R u6 Z1918 6),Z2723,Z3776⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u92 Z1297 92),Z2232,(R u57 Z2928 57)⟩,⟨⟨Z507,Z4011,Z507,Z507⟩,Z1513,Z2398,(R u64 Z3276 64)⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,Z1754,Z2620,Z3577⟩,⟨⟨Z1037,Z4156,Z1037,Z1037⟩,(R u71 Z1991 71),Z2754,Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3957 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1374 u123 123),(R (R Z2272 u106 106) u112 112),(R u57 Z3000 57)⟩,⟨⟨Z586,(R Z4028 u120 120),Z586,Z586⟩,(R u96 Z1562 96),Z2450,Z3341⟩,⟨⟨Z858,Z4108,Z858,Z858⟩,Z1820,Z2655,Z3651⟩,⟨(R u70 Z1095 70),(R u57 Z2070 57),Z2787,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3908,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),Z2142,Z2843⟩,⟨⟨(R u65 Z405 65),Z3977,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1428,Z2330,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z653 6),Z4049,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u65 Z1676 65),(R u121 Z2531 121),Z3439⟩,⟨⟨Z916,(R Z4128 u120 120),Z916,Z916⟩,Z1881,Z2688,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1251 121),(R Z2220 u123 123),(R u57 Z2916 57)⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,(R Z1480 u125 125),Z2382,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z714 71),Z4067,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1718,Z2586,Z3515⟩,⟨⟨Z1000,(R Z4144 u112 112),Z1000,Z1000⟩,(R u70 Z1941 70),Z2727,Z3783⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u92 Z1309 92),Z2237,(R u121 Z2944 121)⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,(R u96 Z1520 96),Z2422,Z3318⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1768,(R Z2642 u123 123),Z3591⟩,⟨⟨Z1048,Z4160,Z1048,Z1048⟩,(R u71 Z1999 71),Z2758,Z3835⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u92 Z1405 92),Z2297,(R u57 Z3010 57)⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,(R u96 Z1569 96),(R u57 Z2490 57),Z3373⟩,⟨⟨Z875,Z4112,Z875,Z875⟩,Z1827,Z2659,Z3658⟩,⟨(R u70 Z1103 70),(R u57 Z2078 57),(R Z2800 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3912,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1212 u120 120),Z2191,Z2849⟩,⟨⟨(R u65 Z412 65),Z3981,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1454,Z2335,Z3158⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1684 65),Z2562,Z3451⟩,⟨⟨Z937,(R Z4132 u112 112),Z937,Z937⟩,Z1890,(R Z2695 u120 120),Z3737⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,(R u121 Z1258 121),Z2224,(R u57 Z2920 57)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,Z1488,Z2386,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4071,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1731,(R Z2592 u122 122),Z3564⟩,⟨⟨Z1013,Z4148,Z1013,Z1013⟩,(R u70 Z1950 70),Z2736,Z3789⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1344 u28 28),Z2241,(R u57 Z2949 57)⟩,⟨⟨(R Z550 u28 28),Z4020,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1526,(R Z2430 u112 112),Z3323⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1778,Z2647,Z3610⟩,⟨⟨Z1057,(R Z4164 u120 120),Z1057,Z1057⟩,(R u71 Z2004 71),Z2764,Z3841⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3965,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u92 Z1410 92),Z2303,(R u57 Z3014 57)⟩,⟨⟨Z618,(R Z4037 u106 106),Z618,Z618⟩,Z1576,(R u57 Z2499 57),Z3382⟩,⟨⟨Z892,(R Z4116 u106 106),Z892,Z892⟩,Z1847,Z2663,Z3690⟩,⟨(R u7 Z1118 7),(R u121 Z2104 121),(R Z2805 u120 120),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
