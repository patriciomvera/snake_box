import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 128657088397396) (lf 141841429446674) (lf 141841429446674)) (lf 12550824083) (lf 14966972615) (lf 139104127639757)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 119311441666201) (lf 1720444884026638398)) (node (lf 123705863938201) (lf 96718788228421268288241712) (lf 123710025195679) (lf 3522881)) (node (lf 128104447385737) (lf 1035945575462789314) (lf 1062977070777794724) (lf 102265856147496))) (node (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (lf 1396146674501730326) (lf 119311307415701) (lf 69826438291503)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 1558297154291458122) (lf 70927023611969)) (node (lf 8338730055520019054755) (lf 9445602264933595545760) (lf 9371954918371161129118) (lf 3408225)) (node (lf 129204361715875) (lf 128106595131529) (lf 1071983720075411622) (lf 119858981978166))) (node (node (node (lf 117108525670547) (lf 138553766936676) (lf 117108525670547) (lf 117108525670547)) (lf 31339772715033) (lf 119311441649815) (lf 991333)) (node (lf 981886983818403986) (lf 35738356244535) (lf 68725718605909) (lf 1157563659344150720)) (node (lf 56627600613411) (lf 125907571876035) (lf 9445746397716005191888) (lf 3424633)) (node (lf 12684992677) (lf 129206375243971) (lf 128108474212521) (lf 128655343566906))) (node (node (lf 100615582834835) (lf 12953526425) (lf 48934106505241) (lf 2072701)) (node (lf 12819112095) (lf 140200686117023) (lf 139103322218653) (lf 3490073)) (node (lf 1035923583082487970) (lf 56630151028807) (lf 1876069) (lf 100065759117336)) (node (lf 97318524526761) (lf 14027432133) (lf 130307900334251) (lf 116561655005256)))) (node (node (node (node (lf 13020446866) (lf 139652204838996) (lf 13020446866) (lf 13020446866)) (lf 12013838485) (lf 1712209) (lf 1135037413930598604)) (node (lf 119307280507029) (lf 102816351084699) (lf 123709622493337) (lf 140203773386943)) (node (lf 1008911880453079192) (lf 141300197744829) (lf 140202833862863) (lf 3211601)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 1612349146718330918) (lf 117659019165736))) (node (node (node (lf 1204243) (lf 139652607492186) (lf 1204243) (lf 1204243)) (lf 105015777091751) (lf 120960776315028) (lf 140203773485263)) (node (lf 50031738740763) (lf 16980091067) (lf 121510733373595) (lf 70926620958785)) (node (lf 95119098552483) (lf 1597507) (lf 106390194929471084095537184) (lf 3375461)) (node (lf 1053937981860438178) (lf 8560226109437932765320) (lf 57731273498665) (lf 128655075131446))) (node (node (node (lf 14295441557) (lf 136354877866086) (lf 14295441557) (lf 14295441557)) (lf 66524816023577) (lf 118761685827734) (lf 827477)) (node (lf 14832345243) (lf 69823350956079) (lf 123709890977997) (lf 3227907)) (node (lf 56628540203047) (lf 117111747322053) (lf 9445746397715736690848) (lf 3219847)) (node (lf 1433647) (lf 129207314800843) (lf 1049465172316979368) (lf 139650460008506))) (node (node (lf 118209782161559) (lf 16711622809) (lf 53332287332377) (lf 141304224522429)) (node (lf 14966579355) (lf 140200551866543) (lf 9298167940976811278492) (lf 3457321)) (node (lf 26940786663461) (lf 113812943986883) (lf 128108474425509) (lf 116558433779736)) (node (lf 97318457409704) (lf 15906480325) (lf 1071986469458690250) (lf 125357748158536)))) (node (node (node (node (lf 13423149193) (lf 126458199326806) (lf 13423149193) (lf 13423149193)) (lf 103366442500260) (lf 114912791199944) (lf 9298226494919463764140)) (node (lf 119307817394325) (lf 846779546229620890) (lf 136904298930377) (lf 1153061708313116862)) (node (lf 11476967587) (lf 141300197744801) (lf 122610245099679) (lf 3408215)) (node (lf 58826892337187) (lf 128106595147973) (lf 131407277777095) (lf 128654135607336))) (node (node (node (lf 10403111059) (lf 1835104) (lf 10403111059) (lf 10403111059)) (lf 855785096552530070) (lf 1761367) (lf 1144045712696983758)) (node (lf 120407060603027) (lf 12953559197) (lf 999920078253801626) (lf 141304358969569)) (node (lf 125905692565667) (lf 15235326147) (lf 141302345490653) (lf 3506535)) (node (lf 1417261) (lf 1663051) (lf 136904835916005) (lf 139650191573046))) (node (node (node (lf 30238247673875) (lf 136355146301546) (lf 30238247673875) (lf 30238247673875)) (lf 12416639129) (lf 53332287348821) (lf 141303956185273)) (node (lf 12684861589) (lf 106115691405495) (lf 139103053766869) (lf 3383707)) (node (lf 100617059377319) (lf 954875284611965122) (lf 15369789635) (lf 3359103)) (node (lf 16040468655) (lf 1053962173398221003) (lf 61030211084363) (lf 123158187999296))) (node (node (lf 118209782210711) (lf 9150449853405433495704) (lf 53332287234073) (lf 140754468700348)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 69825498701915) (lf 3473719)) (node (lf 89464347826477860678582280) (lf 127007486189767) (lf 130307766132933) (lf 125354526933016)) (node (lf 1499315) (lf 5302214727) (lf 1071985919098699946) (lf 136352864600136)))) (node (node (node (node (lf 1679517) (lf 138552827412566) (lf 1679517) (lf 1679517)) (lf 103366442385556) (lf 1744981) (lf 61030076833871)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 8265118743802991411352) (lf 70927023841377)) (node (lf 12013854883) (lf 141300197728417) (lf 140202699579551) (lf 3539287)) (node (lf 129204361732267) (lf 128106595147913) (lf 1071984270166999238) (lf 105565330604086))) (node (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 12617996333166656798742) (lf 1144045712428351662)) (node (lf 120409073901723) (lf 16980091053) (lf 53332555817045) (lf 141304224555201)) (node (lf 15369314469) (lf 1017924579749298371) (lf 141302345490593) (lf 3482023)) (node (lf 15906218155) (lf 12175328519692063694914) (lf 136904835915945) (lf 119859250413626))) (node (node (node (lf 47832447000599) (lf 2080894) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 53332287348809) (lf 140754200363192)) (node (lf 2080595991) (lf 106115691372719) (lf 123709890928845) (lf 3162383)) (node (lf 127005338427555) (lf 1026937276964864197) (lf 15504007331) (lf 3473791)) (node (lf 12819226791) (lf 14027432139) (lf 131407546245347) (lf 1572928))) (node (node (lf 963870386419859607) (lf 105016045559987) (lf 136903762043093) (lf 1720445434923434078)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 69825364418591) (lf 3440955)) (node (lf 101716168335497) (lf 127008023044291) (lf 1062977070778040516) (lf 136349643374616)) (node (lf 12550856883) (lf 16040730831) (lf 59930565189677) (lf 119860995244116))))) (node (node (node (node (node (lf 1335443) (lf 1736788) (lf 1335443) (lf 1335443)) (lf 12416606373) (lf 16040714439) (lf 139104127639725)) (node (lf 84628054252196339615170568) (lf 105015911276715) (lf 136903762043033) (lf 141304358887647)) (node (lf 864779649745649816) (lf 96718788228421268288241696) (lf 123710025162959) (lf 3547567)) (node (lf 128105521225897) (lf 1035945575865450695) (lf 1892455) (lf 105564391079976))) (node (node (node (lf 1695903) (lf 1785946) (lf 1695903) (lf 1695903)) (lf 11437260579666835849238) (lf 121510330671253) (lf 140203773485287)) (node (lf 1269787) (lf 139101174472891) (lf 1558297154291458074) (lf 70926889590881)) (node (lf 1351717) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 3440993)) (node (lf 129205167055019) (lf 128107668971721) (lf 1908841) (lf 123157516910646))) (node (node (node (lf 14295408787) (lf 139653278580836) (lf 14295408787) (lf 14295408787)) (lf 66524279136297) (lf 122609976533143) (lf 991317)) (node (lf 10805813403) (lf 35738356244511) (lf 68725987057749) (lf 3162371)) (node (lf 56628003282983) (lf 117111747289283) (lf 8302034753247350751392) (lf 3449251)) (node (lf 15906218149) (lf 129207314784459) (lf 136904835670185) (lf 1523770))) (node (node (lf 118207768879251) (lf 16711688377) (lf 66526426882073) (lf 14020102025498287898684)) (node (lf 14966595743) (lf 105015911309487) (lf 139103053717709) (lf 3522847)) (node (lf 1035927981128999074) (lf 56630687899719) (lf 13134568226422339960868) (lf 102264782405656)) (node (lf 106114751783085) (lf 14832771277) (lf 130307900137643) (lf 117661166649416)))) (node (node (node (node (lf 40134926082057) (lf 119861129461846) (lf 40134926082057) (lf 40134926082057)) (lf 12685090965) (lf 53331750395977) (lf 1135037413930598572)) (node (lf 119307280507017) (lf 855787295844221098) (lf 136903762026697) (lf 140754603065566)) (node (lf 1008911880453062808) (lf 106115691389089) (lf 140202833862815) (lf 3375445)) (node (lf 8560118009301034123400) (lf 48933166964805) (lf 1612345848116068390) (lf 123156577386536))) (node (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 105015642841239) (lf 118761551593620) (lf 140203773485231)) (node (lf 50031738707987) (lf 139100906021037) (lf 122610245001371) (lf 141304359002361)) (node (lf 11342749859) (lf 5033746499) (lf 106390194929471084095471648) (lf 3391845)) (node (lf 1053944579064430763) (lf 8560262138234951729288) (lf 66527500755017) (lf 1490998))) (node (node (node (lf 14295474325) (lf 138553901154406) (lf 14295474325) (lf 14295474325)) (lf 66524279021593) (lf 999917878962077846) (lf 2039929)) (node (lf 10805813397) (lf 69823350956063) (lf 139103322218715) (lf 3449251)) (node (lf 96218610196643) (lf 125907840344261) (lf 9445746396616225063072) (lf 3391869)) (node (lf 11879702699) (lf 129207314768067) (lf 1117020816129196200) (lf 109964048269376))) (node (node (lf 100615985488019) (lf 136902151184553) (lf 66526426865737) (lf 139104127525053)) (node (lf 12819095703) (lf 140200551866527) (lf 9298167940976408625308) (lf 3359031)) (node (lf 26940786663433) (lf 118210990497987) (lf 130307497681093) (lf 117657945423896)) (node (lf 105564995961004) (lf 15906611405) (lf 1071986469458690218) (lf 126457259802696)))) (node (node (node (node (lf 630829) (lf 128657222615126) (lf 630829) (lf 630829)) (lf 103366442500244) (lf 123159329751244) (lf 1135037413527748780)) (node (lf 119307280490633) (lf 855786745484361882) (lf 136904298930329) (lf 140203706269886)) (node (lf 12013838499) (lf 106115557171361) (lf 140202699612367) (lf 3424599)) (node (lf 58827831877675) (lf 110514274869385) (lf 131407277777063) (lf 1376296))) (node (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 828762948696850582) (lf 1540282755513507910) (lf 1144045712696983726)) (node (lf 120409073885339) (lf 16980123837) (lf 120960977551514) (lf 141304358969537)) (node (lf 15369281699) (lf 13624729795) (lf 123710025212065) (lf 3539303)) (node (lf 11879686315) (lf 58829979623499) (lf 128108608659657) (lf 105565599039546))) (node (node (node (lf 47830433718291) (lf 138554169589866) (lf 47830433718291) (lf 47830433718291)) (lf 16711622839) (lf 48934106603593) (lf 141303956054201)) (node (lf 14832345237) (lf 106115691405487) (lf 121510733455517) (lf 3178765)) (node (lf 127005338443943) (lf 1026932878649893058) (lf 15369789603) (lf 3383707)) (node (lf 11745452199) (lf 1679437) (lf 61030211084331) (lf 125357211287616))) (node (node (lf 819742003801809042) (lf 1531963) (lf 66526963769369) (lf 139104060407996)) (node (lf 1318945) (lf 9371810785588751548590) (lf 69825498701911) (lf 3506487)) (node (lf 97318121824421) (lf 127008023060679) (lf 130307766132901) (lf 126454038577176)) (node (lf 1532083) (lf 14027448523) (lf 1941613) (lf 138551887888456)))) (node (node (node (node (lf 1679533) (lf 139652339056726) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 12544200349672429617172) (lf 69826438324303)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 9150593986187843141784) (lf 70927023841345)) (node (lf 15235080355) (lf 141300197695665) (lf 9371954918371161194702) (lf 3391835)) (node (lf 102815948431523) (lf 128107132035269) (lf 1071984270166999206) (lf 109963377180726))) (node (node (node (lf 10268876947) (lf 128658162139236) (lf 10268876947) (lf 10268876947)) (lf 35737953558569) (lf 1540282755446259734) (lf 1859763)) (node (lf 120409073868947) (lf 16980091037) (lf 53332555817037) (lf 141303956119745)) (node (lf 15369347237) (lf 1613893) (lf 141302345474257) (lf 3252619)) (node (lf 11879686309) (lf 120410416455883) (lf 128108608430249) (lf 123157785346106))) (node (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 66526963769431) (lf 140754200232120)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 139103322218709) (lf 3211535)) (node (lf 127005875298467) (lf 1630279) (lf 15772442819) (lf 3506559)) (node (lf 16040452263) (lf 13758980293) (lf 131407546245323) (lf 136352327729216))) (node (node (lf 963870386419851410) (lf 105016045559979) (lf 119311441764505) (lf 1720445434923434046)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 123710025195735) (lf 3375425)) (node (lf 128105521160359) (lf 127008023109831) (lf 1062977070778040484) (lf 138548666662936)) (node (lf 12282388643) (lf 13893198023) (lf 139104127639781) (lf 123159530176596))))) (node (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 12416606357) (lf 16040845519) (lf 139104127590605)) (node (lf 84628054252200188107210760) (lf 105015911276699) (lf 123709622493385) (lf 141304358887615)) (node (lf 1008894837821505688) (lf 96718788228421268019740704) (lf 140202833862871) (lf 3375433)) (node (lf 6789194545579406164104) (lf 1035945575865442498) (lf 61029808136231) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (lf 101717107957927) (lf 120960776315076) (lf 131407411994831)) (node (lf 50031738724379) (lf 12685107373) (lf 122610379350219) (lf 70926889590849)) (node (lf 24741763391523) (lf 9445602264933327044768) (lf 1843297) (lf 3490145)) (node (lf 129205167022243) (lf 8560262142083443769540) (lf 66527500755045) (lf 125356540198966))) (node (node (node (lf 10537345173) (lf 128658296356966) (lf 10537345173) (lf 10537345173)) (lf 66524279136281) (lf 122060287959238) (lf 1024101)) (node (lf 10537361557) (lf 69823350956091) (lf 68725987057741) (lf 3195139)) (node (lf 56628540153895) (lf 125907840311491) (lf 9445746397716005191840) (lf 3506553)) (node (lf 15906349229) (lf 120410416439491) (lf 1117020816129425608) (lf 136351925076026))) (node (node (lf 100615985504407) (lf 12416524441) (lf 53332287332425) (lf 141304224653533)) (node (lf 10671579287) (lf 105015911309471) (lf 139103053717661) (lf 3522851)) (node (lf 1035927981531652258) (lf 56630687883331) (lf 130307766132963) (lf 105563317338136)) (node (lf 106114751783081) (lf 15906513101) (lf 131407411962027) (lf 119860189937736)))) (node (node (node (node (lf 11275534473) (lf 123159664394326) (lf 11275534473) (lf 11275534473)) (lf 12416491669) (lf 1513254010252525640) (lf 1067481769849749676)) (node (lf 119309428007063) (lf 855787295844221082) (lf 119311307448473) (lf 140754603065534)) (node (lf 1306066984232058915) (lf 141300197744825) (lf 122610245099727) (lf 3424597)) (node (lf 8560118009301034107016) (lf 99135754527523827993837576) (lf 128108608643271) (lf 125355600674856))) (node (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 120960574849172) (lf 140203773452495)) (node (lf 120407194837147) (lf 139100906021021) (lf 122060556427466) (lf 141304359002337)) (node (lf 125905424130211) (lf 13356277955) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 1053944578930204834) (lf 8560262142083443769480) (lf 57731273269289) (lf 136351656640566))) (node (node (node (lf 954848893111279762) (lf 139653412798566) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953526455) (lf 122060220711062) (lf 13872528070709319761976)) (node (lf 12684894365) (lf 69823216705591) (lf 123709890977949) (lf 3482023)) (node (lf 100616656707747) (lf 125908377215173) (lf 15504023779) (lf 3416479)) (node (lf 11879702695) (lf 981897982156300482) (lf 1117020815994978472) (lf 116561118134336))) (node (node (lf 118208171532435) (lf 136902151184537) (lf 66526426865689) (lf 140754468831452)) (node (lf 14966579351) (lf 140200551833775) (lf 1826911) (lf 3408183)) (node (lf 57727649128487) (lf 127007083520195) (lf 130307497681061) (lf 119856968712216)) (node (lf 105564995961000) (lf 8707854109071898132676) (lf 1071986469458493610) (lf 128656283091016)))) (node (node (node (node (lf 147339658756124) (lf 1753174) (lf 147339658756124) (lf 147339658756124)) (lf 101167016476820) (lf 123159329751240) (lf 1957999)) (node (lf 119309428007061) (lf 1548349) (lf 136903761928345) (lf 2105473)) (node (lf 15235063971) (lf 141300197728441) (lf 140202699612319) (lf 3473751)) (node (lf 58827831861283) (lf 128107132035271) (lf 128108608413863) (lf 138549740404776))) (node (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 855785096552431766) (lf 1540282755513507862) (lf 1076488969238724782)) (node (lf 102815008776339) (lf 139101174472877) (lf 122060489179290) (lf 141304224751841)) (node (lf 11611218085) (lf 15235342531) (lf 141302345490649) (lf 3391851)) (node (lf 11611234469) (lf 58829979607107) (lf 128108608659625) (lf 116560715481146))) (node (node (node (lf 30238650343447) (lf 2031736) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719529) (lf 66526426882133) (lf 136904835801273)) (node (lf 14832607389) (lf 106115691405471) (lf 139103053766861) (lf 3195149)) (node (lf 127005875314855) (lf 1026937276696404162) (lf 15772475619) (lf 3408255)) (node (lf 12819226795) (lf 5436448843) (lf 1630363545496281162) (lf 126456722931776))) (node (node (lf 963857191877664914) (lf 1414164371881812010) (lf 123709622509781) (lf 1153060608667254972)) (node (lf 53328528793625) (lf 9371810785588751548574) (lf 69825498701855) (lf 3522871)) (node (lf 128104447402149) (lf 118211393151171) (lf 128108474179749) (lf 128653061865496)) (node (lf 1466531) (lf 14027448519) (lf 68726792478821) (lf 139651399532616)))) (node (node (node (node (lf 13691617436) (lf 123159932829786) (lf 13691617436) (lf 13691617436)) (lf 1396149973103861798) (lf 121510599237829) (lf 69826438324271)) (node (lf 7969822186296669536392) (lf 12953559227) (lf 9150593986187708924056) (lf 70927023808609)) (node (lf 12013887651) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3440987)) (node (lf 129205167038635) (lf 128107668906181) (lf 1044962122311188646) (lf 116560447045686))) (node (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558553) (lf 122610110881991) (lf 1851570)) (node (lf 837756402579759250) (lf 9298023808194401632412) (lf 68725987057755) (lf 1157564759124213952)) (node (lf 1026915284316102818) (lf 55531042054213) (lf 141302345474209) (lf 3375481)) (node (lf 12685025453) (lf 129206509478091) (lf 136904835899593) (lf 125356808634426))) (node (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 53332287348761) (lf 136904768684216)) (node (lf 10805829787) (lf 140200686117047) (lf 123709890928797) (lf 3375385)) (node (lf 127005875364007) (lf 47833655337027) (lf 15772442787) (lf 3539327)) (node (lf 16040583343) (lf 14832738507) (lf 131407546245291) (lf 138551351017536))) (node (node (lf 1253401) (lf 105016045559963) (lf 136904298930391) (lf 1720445434923302974)) (node (lf 106113677910173) (lf 1581121) (lf 123710025195727) (lf 3408193)) (node (lf 128104447402121) (lf 963883583378350274) (lf 1044961022799544484) (lf 139648178307096)) (node (lf 12282388627) (lf 14966972619) (lf 130307900350669) (lf 125358553464916))))) (node (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 12685041813) (lf 8781650092566125297862) (lf 139104127590573)) (node (lf 84628054252200188107194376) (lf 105015911211163) (lf 136904298930389) (lf 141304358756543)) (node (lf 1008911880453079196) (lf 106115691421881) (lf 123710025162911) (lf 3195211)) (node (lf 8560118009301034123428) (lf 1646665) (lf 1612349146718330950) (lf 116559507521576))) (node (node (node (lf 13825851550) (lf 138553095848026) (lf 13825851550) (lf 13825851550)) (lf 101717107957911) (lf 990910679573102740) (lf 131407411994799)) (node (lf 50029859659795) (lf 12685107357) (lf 122610379350171) (lf 70926889394241)) (node (lf 55528357437477) (lf 9445602263833815416992) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 837765199746654370) (lf 7969930299079227113608) (lf 57731273498697) (lf 126456051843126))) (node (node (node (lf 117108525703317) (lf 1884262) (lf 117108525703317) (lf 117108525703317)) (lf 35737953443865) (lf 122060287959190) (lf 1024085)) (node (lf 12684861595) (lf 69823350956087) (lf 123709890978005) (lf 3219847)) (node (lf 56628540137507) (lf 125908377182403) (lf 9445746397716005126304) (lf 3187075)) (node (lf 8707709976289488486564) (lf 129206509461699) (lf 1117020816129425576) (lf 138550948364346))) (node (node (lf 118208171548823) (lf 16711622825) (lf 66526963769429) (lf 141304224653501)) (node (lf 12819095707) (lf 140200551866551) (lf 8265136760400524181660) (lf 3424553)) (node (lf 1384489) (lf 56630687948871) (lf 128108474425541) (lf 109961363914776)) (node (lf 106114751766697) (lf 14832738501) (lf 129207851638955) (lf 123158724870216)))) (node (node (node (node (lf 13423018121) (lf 125358687682646) (lf 13423018121) (lf 13423018121)) (lf 12684927125) (lf 123709085573321) (lf 1135037413930401964)) (node (lf 101715631349909) (lf 855787295844155546) (lf 136903762026649) (lf 140754602934462)) (node (lf 11208532131) (lf 141300197744817) (lf 140202699612375) (lf 3359063)) (node (lf 1400875) (lf 119310502125765) (lf 128108608643239) (lf 126455112319016))) (node (node (node (lf 12013707411) (lf 128657893703776) (lf 12013707411) (lf 12013707411)) (lf 855785096552530086) (lf 990910679573102740) (lf 140203773452463)) (node (lf 102814874558611) (lf 12953559213) (lf 122060556427418) (lf 141304359002305)) (node (lf 11611185315) (lf 13624713411) (lf 123710025212121) (lf 3457383)) (node (lf 1053944579064422562) (lf 8560262142083443753096) (lf 57731139051561) (lf 138550679928886))) (node (node (node (lf 1237015) (lf 1917034) (lf 1237015) (lf 1237015)) (lf 12416639145) (lf 1777753) (lf 141303956185305)) (node (lf 14832378013) (lf 69823216672799) (lf 121510733455565) (lf 3547567)) (node (lf 127004935774371) (lf 125908377247941) (lf 15772459235) (lf 3539325)) (node (lf 12819243183) (lf 1053955576194228418) (lf 1925227) (lf 117660629778496))) (node (node (lf 118209782145171) (lf 136901614182553) (lf 66526963769417) (lf 140754468831420)) (node (lf 14966841503) (lf 140200551833759) (lf 53332690034775) (lf 3424567)) (node (lf 89464347826474012186542088) (lf 118211393167559) (lf 125909316706469) (lf 123155503644696)) (node (lf 105564995944616) (lf 5436465227) (lf 1062978719843958954) (lf 1638472)))) (node (node (node (node (lf 1417373) (lf 136353804124246) (lf 1417373) (lf 1417373)) (lf 103366039732372) (lf 123159329734856) (lf 69826438324327)) (node (lf 119307817394313) (lf 35738222026797) (lf 9150593986187843240136) (lf 70927023841401)) (node (lf 11476983971) (lf 141300197728433) (lf 140202699579599) (lf 3490135)) (node (lf 102816082665643) (lf 128107668906183) (lf 131407143297191) (lf 102266795671606))) (node (node (node (lf 801725406134829203) (lf 139653010145376) (lf 801725406134829203) (lf 801725406134829203)) (lf 855784546461073558) (lf 1540279456911376406) (lf 1144045712696787118)) (node (lf 120407194820755) (lf 139101174472861) (lf 1810525) (lf 141304224751809)) (node (lf 125905692598437) (lf 15235375299) (lf 141302345490641) (lf 3457387)) (node (lf 12684992683) (lf 12175328513094859710530) (lf 136904835915977) (lf 117660227125306))) (node (node (node (lf 47830836387863) (lf 2064508) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184567) (lf 48934106603545) (lf 140754200363224)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 139103053766813) (lf 3244301)) (node (lf 100617059360931) (lf 1026937276964839618) (lf 15504007363) (lf 3441023)) (node (lf 16040452267) (lf 6241755211) (lf 13355938164705535279146) (lf 128655746220096))) (node (node (lf 963870386017198226) (lf 1414164371881811994) (lf 119311441764553) (lf 2089087)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 69825364451415) (lf 3391803)) (node (lf 128104984289447) (lf 127007486173379) (lf 130307497435301) (lf 1245208)) (node (lf 1466515) (lf 14966989007) (lf 59930565189709) (lf 117661971955796)))) (node (node (node (node (lf 148439304618014) (lf 125358956118106) (lf 148439304618014) (lf 148439304618014)) (lf 1396149973103861782) (lf 121510599237781) (lf 69826438291535)) (node (lf 7969822190145161576584) (lf 106115557187757) (lf 1794139) (lf 70927023808577)) (node (lf 15235113123) (lf 9445602264933595545776) (lf 9371954918371161194654) (lf 3375457)) (node (lf 102816082649251) (lf 119310502109321) (lf 1071984270166769830) (lf 117659958689846))) (node (node (node (lf 10537312403) (lf 136354743648356) (lf 10537312403) (lf 10537312403)) (lf 66524816023607) (lf 122610110881943) (lf 1024121)) (node (lf 981871590655615122) (lf 1564735) (lf 53332555816989) (lf 1157564758855778496)) (node (lf 1368103) (lf 117111478853827) (lf 141302345441489) (lf 3408249)) (node (lf 15906250925) (lf 120410282221763) (lf 136904835899561) (lf 126456320278586))) (node (node (node (lf 87421443301523) (lf 139654889193596) (lf 87421443301523) (lf 87421443301523)) (lf 12953526441) (lf 66526426882121) (lf 1153058409375531192)) (node (lf 10805829783) (lf 140200686117039) (lf 139103322218701) (lf 3424537)) (node (lf 819750800968704162) (lf 56629748359235) (lf 8634112179769926238370) (lf 92369177608216)) (node (lf 8781505959783715651750) (lf 15906480331) (lf 130307900334283) (lf 139650862661696))) (node (node (lf 84626873552489231146975240) (lf 103916399648923) (lf 136903762043081) (lf 14093889002892771967038)) (node (lf 123708011454623) (lf 70922862567473) (lf 140202833862875) (lf 3440961)) (node (lf 128104984289445) (lf 1035941177416278210) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 12550824099) (lf 16040714443) (lf 130307900350637) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1122515c5c30cb928a61b58444944f143c3494a2581ba030c0824a238b7e1962447c13912a1182e149828b018e223a304c6090036182a510c155045d287e166827690f721ec33d8a1d858a1e6250dc15b046d286600c80170c19285e2688671124b12bc25681c5018e229400e42f581d603bc45a42f385ea0084179470f847a03ec4d68303124a1c3a50ac4f90cf9284e02c8461086d28460eb81a8941f1394271801c89bf137c270801c941b0c54184822e941703bc17b4a09842a0844068804c93c70acc4f14a0784760b0410e48a3828a228a502c2e90d19280e23c84288e8f031c25946d98e8e1b62500c32f079d1f96412848b0fc927fe349868b05ae1b023a1c6ab0d151c363a1870c93fb188c34549fb83f218f236fc7430dbd27e6359865a93ef179c25a49f588ee21e24f9c04304251bd638186f493e3001401889a093df04e42bf49ed8bce0a4a4f5c035017927a6002837900e611324f3c4330b0e27960a4871493c70aa417849e1936619e24efc1f312ad27762b4863c93b707dc31e49d98a9a04e42da857c93af0b1433d49d58a9a18f2439c059047a26b416389b1043d016e10f805b04391d463a888730c99274e32a8324925f24bc29447258e4e1c924e8c005017626824e7c0fb135a2736294895d0e3d272e02480a09393097404f49c78c2a1a324e2c043042d270e4d7863c9383179414949bf890625aa4dec3730b6e11fc1d649bb88fe19724dcc0fb0a5126de0a28588936b1d5c377c7430ddd26ce3ab872d8e861cb24d8c7170e4e1bca4d7c003000a157a4d6c0590869259635089649357134425649a984b608ca4d3c2670cb126960ad85a09347132c33849a1879e12d2478c2c511e11c062af863c8d9f1b3c380499f86c6267630b8586933713cc33c496d84a607c410848898c2e16223a9c0590dd70b0410f46dd9112087a369c6eb0ea61b72362c7490d891b0e30b896c87671b4c00a41938326065425184a1014a02ac1da83b30d85266619783db06ad265e0198072932b05540c548e9856e23a24c9c1590b3926464c8891189be24424c8c90b0cda19bc27088e8931f22941e6498d87ce0d424c5c3e706ad16be2d7883c930f260c3028607130d26262a6857c930f224c00e8985856e19c24c1c66d0cde0ad44494981903611e440445af8fde16bc3c9497f92fe1fac2d7878e92ff169c2d487849127135c449497d85ba1a3a4bdc2b3042525e61b8859892ef0b041814975826a25ce0f3818c92e30b3449b496f838200724b6c2c70cf525ae134865a92d309a432c4967827e08ca368c6d10e1e10ca4b2c4f312c70b1c33e496189e624dc4afc8c908651c4e3a1871292bb1d4c387495b857219ba4acc3630b0d255e2a7863c92ab010c05d803692a7108c10b495183e60a74108494f817612d24a6c32d06fd252e129865c929302ec1494947856619c2373c7430dcd1ca633e88df0e51251607781d905ed250e159821092830d342bc493f85ba23ba49ec3630865245e1688916927705542cd493983f20b9c146493789e619f249ac517126718b4345493186e61662497c8df0e3d24b60ec80269257098c32d492989f6111a395c74d0e551b8639386e08d971d5c36586ef0439249e37589258ea61bea3a0c6cb0e81248e2e188e292430b1c10e491f8a0a1a3a48ec1f30519246e159824d06412466154828c922f07e4118491584a6196a489c20f0afd2446302866c921f0d3c00e46e983e2094c11846cd8d9a1ba2486c50d079212d2485c607003924262dc890784d619623a5c74d0e9524162a685b10b31240e35d8656920311e432e48ff88f2196a47ec47911f716c432e48f98d66235a47bc2d710fd23d62a688f383e218f2478c4f10cf923be0f8824d046123b6288844c91d7131c25748e9856a0072473c1f1049e08ca472c6b70cb5238e133865c91c30d1c21248df8ea61d4246ec63b0421236e287844c91b31adc12b865891af098c32c48d58d5e19b2469c6b711a3095c32d48cf8b62195a466c5fb0cdd232e245865691931c4c3a18756918f185c33d48c588ee1122461c1f104a608ca460c2b30cdd22fe1f3801c917b1ac4249865a9177085c45cc2b1116f0abc00e48a587ba229245ac479088d22ce20188aa916318bc2018026915f06942f848ad829e16e42ce48ab83ba009a454c3df03720072453c3df096522961ef866c80bb154c31e405b80ba016c0a348a3843a22862c4872f8de2052639c872e828f051c0a486db8db6000244fc2eb0a321a4a44ec0bb095d226e02c821e9133051410e48978bc218f244ac5550c79224e26a801c91230ab4442488f8bd617c40e2888d87be007236ac6ab0d1d1b1e00a86c70da9222e2ad83cb0bdd1b0e00080150d861d1c36948898e7a221e3a986ea910b180c300801c91070f24440c513095921fe0f9829d051921f631d886c90f70b3433d487986e611121b4c36910ef0f1419c46db803e1b143a486da90eb1b6c00f48738ea61cf2438c331065e17a2437c14f0b3921b60aa859c90d70d1c21545ab809210aa2d2c7d90f56211c11f864d0b4616942d586430af21fbc1a6880290d3113c4318425069a117e22f880d08de1f8a22fc45b08be1f9a433c2390421219642a85a5907a1694423486390c621943fb845b0ff5219623384551019218e402881708a220ca430c0c50039) (q (ReplayFast.packedGroup 6 0x41a5bfc189031a07340f54b7d84de196a5bdc45710e52de6050809d01be041a5bbc2d70d661a3a5bac62515352dce1fe84b296e3039c1784b6f81c6041a5b6c47508512dae2ff85fd00392da61348b678092084a308c019002e18425b2c295042d2d8e15c82bb003922fe337866d05720aec45f4b618cde19b42bd80d512dd2d7e15582ad141e00741f4866c96bb1d1c26886710cda0aac1568b5b87d200725acc32d07092d5e14681b705252d5648e829103aa290259cc1390af50c4e26d866d0ce2071459c801d07ca15042a5831316a7038c0814b39819a034459c4b5184a6230c117802b05ca01d25a7c2e705152d3609c8b4b8bfe17f4108821501a200725a4c2ef00e92d1e129822e968b09844a84b4381ca01ca5a0c15504b6062259fc4290856035448748b7955222da54dc63b15352cf6224840112992cee24388d096731ad426d842f0a9615141fb83e10cae0e6c2084b3787220cb41a94b35898e10a2599c4e10ce12ad63968958856b2ad427082b49217181448542b5956a285c15a84de966312142638b029613091c5844305848e03ec1824b2f865e2cb61ed835296570b14262435d86ba10ca594c47708492c9e2688428964b125438d4b238af615fc2de835096430d34215474d892a1d324e4c0690906272243cc47f10f12c7e162867c963b13c44114b1b951a12ca58cc48b16052c5e35b87d8961f2c3c2564b1583fa18f2052c4bf01492c4e0fd8b118aba18f2052c0a509452c3e07484b2961b05144234b0b8bf619ca584c2c514770a6c262c0fb0605130e2618a3a881713142054b078072280a582c63b0b352c0e1a684249603120c56f42b789a219b433882b715cd2bfe338866f0c0e224a57ec4f308692bee2a6854f105a185c4174af98a9e15ea57bc117034d2bd6574888513052bce3ef82c10f612bc6286802695df12041b9844895db0dec0134aeb88fe2af2574c4d713092b861368ae095c701643af48a58a9e17fc2bf42b7856e23a445283e909662b8c2164ae78ce22496492866c942f2214337474789a219c433681c5142e1d1c2fd8605003a031c06884b3085a2b961fe8a008e8f1344338866d038a285c3a380d1003a22942598ae3805a2a323a3c1c509a210a4216848b07d20d4c00e832f0e8d2b86241865a8a4f13b402788b4871711e432b438987160e242934adf80d2111a56ec14302821b6a56dc4bb0817102c2934ad980d208c24c7c82309e220c237cc5fb0df2283c336471d828a222237cc6070a9e19bc0e081b70afe17ac2f7834707fe263a0c9c6f90e3a064c13a4ad795ae1fec22987e695af114422c87e095ab232433c4ad386c61fba568c6cf0eb92b3e1b189e6959b0b3410f4acb8eaa19e2564c40306f92b1e4d687aa958b0d1c19c4ac38c7608c2560c48f157f097432d4ab7891e2ada55ec5b70cad2aee55a84e509c62214474866e9573125432d4ab784da196a55ac66d0ce22ace15b888495632ac4405881d09ee2032405c4f109e6202a558c837103613bc4144aaf833217b2556c5170a32009a555c3f708020eb2180c2c105360c02305c1a50c152aa602582b104252a9e02c8438954b2a943bf824b0ec12a9612282430ebd2a8e07181049543075c0ed8120953f05642d04a9d804a0ff454dc5f10e2e069a54cc40107fa0ce254bc0ed00f12a5623089ac952703ec2954a8b88020e1250eca1d15152a4616282cd0f31287633e8a8914392a3e54487aa951b03a405e4a8b8f66258c3cb45f5909e17d441e4a6f8a9e29645374a89859a19f2543c51b080a148401080ed0c7216442244a85880a18e4541c0210a452a062ae851f83ea18f228dc51f0046146a53fc55b0c7929f6076807494f726c41104a7986920e9a52fc33f074d116e22d8a5e94ef155c2cc4a7583ea18f408a821094e729c43bf823d0ebd29c6123823b0ec129be2a78347079610b42f48717096617f44304473905611cc3b84a6d905612f440f4a6b8eda01643d0445b88b62034231876e94d3001c08e83cd0be1299e53284e90849299621580d3084929662678a5894c701bc118445b88b611cc3b54a61865e0d0c52d4a57800607dc52b4a5f9066205c22e877894bb006405e4a5b8bd21c5c3094977847209a412987770f5603ec4bb4a59894a134c38b801c94af010c526c2150426070409e499b87960f0c252835308492646245874d8b6e19723a4c54f068e1cee1e583388e4f122c38dc5bd0cb91c5e2f481b90be11c1e35c89908e071a644cd46f783962932000c73b00011b963a487068dc71d3438d46d78e9a1bda086c7030219036e38180da8d931c9c38b410d8dca043206dc6e301b5005636b801480031b2400048af8aba22ba4e1c035138521a632588688d871a7c36149078b7e241a50dc1fb143524660f98918932715644c948ad8ab222b24ddc5bd137528e635b8a3894ab098c4a8488f84be223a500c3db1401294e2df865c94a304ac09a81a8949f118c4d64a4d836607aa525c1f9144129261e484ac948f0f242aa86250bd11ce61e484068e6f1ce439b45e38bc612ca39ac74d0e6929162398768948703a414646d9833a0a2a00fc6d9003d29060dc81a8947f18fc4034a3d89ee10ca51dc4bd0ff11b16362800094730a8c3374a37892a197a51ac119022e0a2a519c8c9135928c60da828a945f185c33c4a2d86d6) (ReplayFast.packedGroup 6 0x9143cc4b538a962d4c2a04d358cde19b42718b629a670bb465d4cd78b6e2ec24f0ccd70cf1222630b89e1111134c635b8aba9a5f04ac1084d2d890e2e0a564c59b159216720d0c1a1004d34ae28e86929a530ae410b4d278b42166c2d9837c9a4b18bc3464d238522039c05f42a185420a7c00e4d21855a0aac00e4d1f8556283a68ec2d1045d346e3aa86d7143d34660cd828a9a2f08e410a4c61807a318268ac29105162f260738bc89a270dc42cf4d1189a6133c00e4d0f89de24f2686c0491a17033c2144d0996c619bc683c1c3042d34162898d038a2a009a680c68d189208da67fca0f0c1d33f61f483eb085933ee09c8b390afa33e61f48c1299ef216416387d899eb0b1c10f4cf38a8a15241f1841099e3141448f868b05d622cc2224cef838233b606a82bc99d707140e1821899d322142f54ce7888a1134240807299cb0ffc671c4b511b612b4670c0c919351a8e42a86a310611a9635287d899bf00ac0394a4381de290a66ec63b0b3a29dc66dc1db02bd336626c84dd0039335e4d9858899ab133c2594cd38bde17a40eb81a699a317a466885ec80b70b0411f805a99a31574667c1d5034d333626a84d716c6285a5fdcbfb0cd9332e35b8af499930d3458185790afa29941f58cc783860072662c1450b5a162a4f2c9e50871330e1fd8333079933061e1801d099a02b42574cbf8b72166a550c06f046d04b60968aa0997b001403a4cbb8c5e1a4a64dc0e5193532e60778cb781ce12ba65ac0b3052132ce1b78444996303bc2a3405f80be0022657c4110a8132b623f8c509957053c0c44ca988fa1112653c61718a532961e5837c99470f741e74ca181d60bc264fc4b5095a032405e4c9d802e13aa64dc031017932163478c850d1528ee11e82c1147532662d387ee8b53161c261c5a90f25130626187fb098220721f9c19f05150f661f983d90825325e0a8822e992b096c149811702c1324e0768c4899230bb46454c8f8a2e3236314868a991718ac3464c8983ba18d2643c1cf0315321607588b29893076c0134bc780e2111a531c23d189118ce0fe8a628c6318c401286328e1f11743874b5183f22d42584c6a116112cae3508b2a94771a9c51d4a6186622982534c63b14d12a762028a9c953f156454f4b898c462f1a12ac25517112d3e0fc8b4e958b15445624af783a62bda628c3fb18a130be2b58c2e97a304445e84b4380622d0a641c3ab07ea0eba4bcc979004d2ef60188bbc990309745924c7f854619c2504c24d05ba08ba4b3c00302662822373c6df0dce02144b3816e98fb07fc31e4c7b8d6e19b263cc1f905ce08ba63bc459127931d60f8806904a208ca639c1f11412311c0018c1c98e30124637c265042921be1be886e98db04640af4c6b823218f2634c2530cb1319e3598ab698cb044409e4c63855219ca630c48d085105360a6822e98bf0b5c3464c5d8d5e251a62dc2951271316609e821098af07c45a34afd88a22bf262ac10f0279314e11d85a9028a162439986f51241258e35084f112c53146199837e989f13dc49e4a61868e2982626c5b10cb113e602786e880af015c27c8434989709545104c49858e226a5ccc3cb095921b62da886c85930b241658b98988f08540158a0881eb03d42944c45866a0dfa621c335070905ee11b817b0461310605d8290987f00f424d4c3d808610b261dc1490eb21c0a61cc521088d24be07d892e986f0cc41ab4c35817612ca619c039010d30c61988352985f0cc45ed4c2d806618f2615c049085130a61688c27018a21fa613c24d042530962da86129847096c32c4c21855207cc1454b2d90e22cb260fc7970f921c743e04c1d84662eac1184c1b81a62634002804c9827085410880d1182530660f98211182f0a94153801c982b07d42a98215042215ec2be80d107d2304e0e2801c982307fc607c201001130362dc88e29817099c134800c981312641d4c00d0751301e2308ace980b154c2bf4c038a2202dc2574c0188f210925ffc3eb01aa00725fec1f316cd2fee44282bb0ce12fe60a9859a97ef14645fac2e10d1d2fce3578bf18c5e0b7c3464bef8d6624225f6c0ed00e52fae0fa8be983ee00225f3c1f70aaa07d400481f103e62a6c1ef832f066616840af89d90c252f96021804b017d2dce5b984ae97c703ac03a4be197be087410f814500b21dca5efc89910212f7606a80c9051d2f6e1f4835297b313dc33c4bd787b60f325eac1bd03d52f4e06380bc97a306d40d34bcf8566033c3384bcd81960c8a5e5c0cf02092f2606480be978f15542d04bc58426085c133813c97871ab433642b58d720ad2040c05901012f062488abc96771aec59d4bbf8c461a325dec0e500e90b0e05482c301b5259e0278966977713dc21a4bb9890e1ac432d4bb789ee19f25dac4ef08692ece359865897631adc32c4b418b722d025d7c6290a261a4a5d6c1cf03d52eae0ec816096cb0aa410b430396ca0c0a5d4c47b08552e9e0d18292974b077417c4ba383460ba41494ba183520a425cfc0df00f52e762dc865c9737057c2d04b998c36007a5cbc3fb0b410b3e1678055043d2e56268842c972713c433e84a3057e028c1464307842a0c1c10b4b918dea0882185c30b0a892e3e356868a971b185433f4b8b89fe1a3a5c4c15105b208d25c3c0ef01d20a3a5c2c47d17071aec4954b8180ce))) (q (q (ReplayFast.packedGroup 6 0x388c343866d1c57215c32388029c53008c5008dd89c4f191c4044e25804a0bc2711c4c50ace06ac6b74ddd9bda377405e4d6f8c7a12bc256803514b9131626281ab1b2a02ec1428d6e9c43185c3404d6f8c7a0cc40044a5d865e0022262ca5d19720afc2d18dc90ce6365433682951bda031c34a8309164e02f464d844f073a193c01a8b2f095a13b4343853505ee0bcc01281d90a4611ec4738233047235bc33e87570eba1d04367864d0fb620cc26287789adf35bc42e4e1f83e2085270ec24d1499386e03783750011386602180089c2f0e447094e1588f22452709c32d06f9384601880749c1f1f6435388309c0709941094c7b8b722e6a232c4651019297652e8999096609f43398dac94bb26646ec8a5d1b5a380c17b8c7b1b691a7634e88309c1b07c44bd4e03933237646f9c881004d29764cc84b31b5a008452e8db50b6e270c5e98672907f1924321883e9bdb00b46f64a5d86aa0d640028a5c9baf006400d82bc96370e441968354835706ac65c80271be6375c7018b1a9baf154c2ba8e00963737cc0d58b1b1972009c6ca827d016607fc0e781d51bae368c69785c90692007409781c69baf37cc6eb8d949be706ac65c802703aa24b46f985530aea07d4090469790aa215c34b88589c1710f41be4e098c8a215a703c6bd0cb538163948563107937ce6f98e038aba37d26f9c0211636001c0018d95017a37b400c8deb06a52c6e0d58007163637cc2a985751bfe380401380b901de12c450083c3034a0d442f585b30c7138060ff81d9033e04826ffc2e905d6009a6f9cdf3163536de6db88569bfb17d442b4df398c636b26dccdb910ad37c63c6883910761e944638dcd93661c7258dc007000637342b383571332006458d84ac9b9b06ac6f88df30b7a37345008df5004e03bc6fa8cb7004d37ee32688549bf3370433e4df796c619ca6fac1dd03aa17aa6e6cdcd0966031c3398dd19ba2215a6f9c00706ae266400c8dcc9be3001c1a8801907b637366e68dd981de039c2584dcd800602f425941ab9b9a06ac6ec839d0046000c5b98ded085137be0fd8de5009604bc00e4ded818a02f26ecc0231b9a00946ec82fb03f60bdc0d58ded0aea0d3c6f2445f88be1fc440b8459106537b60118dcd000e000c1a98019017a2dca6ecc1ab1b9a008c0018513095a2dcc1ff80bd018a031c3398dd89bd70e742144dd988523784327868a98d731ac2d041ab800e37642a9857503560eec6f4cb231b69379e31f88569bc3215c31f88549a930b746a441ab9bb215d42a98dcd004a008c003800311020bec17b81fb1bc236d45918019003602f425884ed09fa10142f481ab024204fc63d85a310ae36e46dd4de59172378e12682109bc307ec2ba8553004a001c52385b302b60d44090801b0355377e32188009bbb031c10b4dd99b9a0094011800700060d5c4cc835500320e7405e8dd905f60bdc6da88d10d6e36b26edc673061219b26ecc5130961375e13e867310b7216c420c63f108137561308b6690b720fc322885a9ba720ec30b88389ba318fc32388049b9f190c40448418c8221025a2c0250046084410b804d168a094417c4dcd83fe01745b9827d0ce637226e5c145111137266e288569a5f099c6974dc784ce08426e2c6451079370e42f881909e620d26d8cdb1101d370642c881509e620c26dfc8151b7b2164423884f15a6185c4f34dbb90b2211c444884e95a72b4c4234db990b21a644184db790b21a6c3ec4db59006190c42a4db38ce619b415186be9b6313cc4154dad9b5a215a6d7c83d0c8221526d6c6450c8e1ff26d5cdab1b5a1da422e87fa9b5b114422b876e9b5720343fb84690ed536a641e8da78c92200a6d2c5c51b47156431e4da18aa631f26cfc643100d1a8e3518856996b305c65a4d9d81ca00c403d4d9b89a6280a6ccc0a114a60042599c13904be0862383c6b916661c1a6cbc54d0892111c2008c4496cb07cc5b24d9596e628042594d9389a22bfc33685fb1216031c0688b73096628042164cab825632aa6c8c3e71171363e31186929b1b2fac31e4d8b8c760852036c06d089936260fb81f51ae5361e23d8ba9009210a41f38a0f16c6361609a8218975301245d44d838b42167c2a685cc9b0315342da859a9aff20c425e8822996711dc6594d7d820a0c926bdc2ed1af30bbc0134d77885a02242124d758a6a35d243ec5bb06da21f26bac5310849290608f8a409a2718b46894d7386f20022436c54d10d935c616d82d915d935be32585cc9adb192440448ab880a03bc4554d6b80de11326b4c2db05b2009a6b3c6270c4a009a6b2c3cb19a5358e0f8824f144135860f8824f1a79357e069804c9abb009c1768c490d25356e0c58189037607aa6acc1f1049e325a6abc01d069e10926aac5591aa7155c0044d51809a005c09e4d4f837607a26a6c48919b210a26a5c15d05da08ba6a4c6c10d15351e09d8c130afd35161738692998314046604d4383ea0022512c3eb0d6e350c191831f019e09b400e81b9051e0a2c51280dd0402132c05f4d4387d606fc00e8bdd039607a26a0c26b063e0c840f380cf003934fe170868c9a7b05541194b5b940630040688b5a9a7712bc25680b30786007269cc96912d612542e44d3784ba096c006476188f2111236cc2ab0db109262e1848b04b61972122c2450eca08fc3b042458492) (ReplayFast.packedGroup 6 0x393c16c8b3706ae0d4c688839b0b6e067439c84c50c7615744a784a91c71253e2f681dd196e10144a780088e730ba41758739004d04be16c812f0ace39c6608863c95e307fc004470195e21d8213cc2e905ae07b413c412f83560f9c72782d906ae0d4c2118d110b6e07cc455812f0e0139be6d783471ba139b60ea81cf038d2e8617181f9174139ae25a80c909d539a60ce85ee84f309e431e48d385f203bc4694e678c7615747254e4f835636d421182d907ce393c2ba88aa9c9f06ac71f8db48e73144c31487389c77143c22248ab83e622aa596c19b001113166fa819d0bd617bc1e48638850703ac0134279850609e40e342d9835613142b382d91bea38ec0038b2d05e537a625285e9080a18e25f4c6b31255292610882190fe307dc02645318c7a2a045f442f3800a0f2c52442d9898a15d42b381ab07ce0b640778e3b068e393c3f88de91cce13f426685310a5e009c00e81d5039e071c48a88b905e5399e077852311e6169272ec6b7130d37a607784fb1cba224c4798de89ccb21644188e638d421f6272ec4eb01a60354479821904c60bca3f8ce4f098a38ec1a38341000e0b6407781ab0aea0f9c72e8e630fe2224c2658523004a0bdc0d7898711d20c3c0e347f1857e168c34b87f09cc7131416c80ef035615d41f3850d004e07540e78de1112639865b181c68d3f1a7c42c4e5d9c9e131471d832d03560b642ba856707ce397407788f505e6169417d88b90a4607540e781c71cbf133400e4e5d81de1434496802703ba1682727c4c51c760d1c16c8687117e38aa71dc4c51c6f159c6c64de985e60bec4c388e9061e07540e342d9835638dc16c4de58c8e215a58dc0d301aa085a2d2c0231c750c1e1278e1e85b316940d58de5084613142ba856707ce23cc17989c5060e0b640fa8e4e8b4b06ac6f2841d09a613141a6856711a6394458d8de9088a169431e89eb096a28041ff80250d161acc17845a5963606ac68884d1084613141a684c70aea159c1f385cb0b4a396e45c8b328b4b117c35188d3057e0bc401281d5039e28040e384b5052a028c42a85a50e7e18fc36b82770f8d2c6e46981ab1a22134426384c50aea159c2d8863d1cb60b7c58d8933061e0c240e3811d035d396e36082f11cb307743454de998a218f44f584b49bcb13142ba856703560f9c6f4446d83e2379222ac46d08aa1daa72bc6af130d395632188028d4b215435288569ca7094470f4e5199a218f2727ca5d096938760f88e1c9c9b276c0044e4b806e0022724c629004d391e45c82129c8b04d445c82189c8704bc00444c583561314720c4d11b911f463e888350d421f723e8c69b0d321f4271fc4d110b538f635e89149c77009417d4e37800a0cbc5244d9f938602f2668c1fb03fa002258dc8d3004d292616c84b491a7008c0738a01096913160d583e713322c6c4c58c3706b200141ce82d91b5a132c25a80ef098a36d45248523004a0bdc46982fa9493112431e822b132e0bcc35b8ae08d3f1f6434f885490e320fc40144c58d0e2d8c33742d98192039c05e41ab83560b6426288710ace37d45248347197233446cf80089bb3334434485eb050618f2668c4af050a255a524c2d910e2159c6fa84c5035638dc0778d9f14920d040044a499c6e03bc26282d910e2159c6fa8e3319a122ae60b821690e3376465c84c51c6e21c46cf82d9035638c459788ab149121c626282d9035607740ea8df510e2292431d80bb078638e660b82909c6f131416c81ab1c532e646f5c89d0011376626282d9035626646ec8c35095a21c4668ca49080a009a65bc5b70c7129262f68287096521c60ee88710011131616c84c50ace37d40d58a49165b03bc54e802694930b6426285671bea32dc5248026898b13140d582d919a232e46f98e29000a009c5b984051bda37ac5964e2983560b646688cb91c5238c619f80089c532cbc25980bd0032005c711cc3119a52d164418026965b2cb45a283529be712b42578b2f1bda37aa262c1ab05b233440ee84c510e22cb4004839d008610a2668c9991bb2131401384ad153a101461b8b4580363342262c1dd155e334216cc1ab098a0b645a283471bb7365460fc0bb00112d160d584c50aea0b646ed8e29183e35bc6cf8a5d004e12cc13e80b3050a2d126edc02503aa073c5008c350966002413e80b3068a388a6cfc02707fa30d26b7c89d14ba12b260fc2e91a0a0ba4714889d14ba37ca16ccd9f1bb6131416c834f068e367c2ba81ab0012271645c88b783ee2712400c1f1049a22dc10845d38ba609d216cce311b3e13142ba85670356168c16c8dd10b6216fc2de8d6f09da38a417d802514020afc1318c1f061224ac227880109f636fa400cdb910b219f43ab872d1c6e1eac32388010ffe1c743c34e3790a61ebc425871d0f2938d6226844509062d0a60fc2191bda12ca3c0c7bf183e1e0216ccd9f05b213142ba81ab1ba216c42df816104ae230c0f8821118e6387c1848089157d0c2e186830a9c670f6c19783509c37111c70d84449c6338a46cf82df098a159c0d58e3097bf1e7c5ef87889c6335bc717c513004d388e0e3801c9b3f388c6cf84c4947f190c51f4d9f8ace23cc17947f18fe2367c31f87f09c5b07c462382328fe3217442887f1102e2124463836313662672711c4c50ace06ac71183471b2a18f401a80089c47)) (q (ReplayFast.packedGroup 6 0x3b9e28985151a4a009a6dac98710aa20c435487d8869736d41a58ee1068e38fa772c1ff03360a4a770c34b000a0cbc1988ee11da53b8e05e8ded17a6005c5e24ee18ce612cc587863d04fe2f4a769c34b1da638aa76fcb7d04b601ca759ceb31b593b762868511004d3ace00385bf0b6205846dc8c571d653b6e28887009db3101431b4ed789fa14040134ed58b7e3722759c331065a001c63d88591d861d5c6d685a306823aca769c3471b913b4614581cb063d2f361508bcd00393b3e3e8885f106e1a9c3ef446f8fc211bc3fd4d9f9b3e19e2766ce990b993b2e60b828a9d9333dc33e4bcd832e2f32235c46b0fcd39be737834a848708fc1218782996f18e465b85b1165d3b1e14485ee9d8b1a5c27f86a293db18ec25589ec834b07fc0d24ec385b219e2760c4ad095e0f6c059801c9d7f1ea416387d69d4730d40044e9181720a4a73bc2010c79393e15586729c4f07fc6d14d1983360482518c7d5058e1e9a4c5c5390f3d0a7e00e829f1a3106960d282928697068409781f30696262c1f384231a22305c51888aa931b368c004498b8342262c6318dc8931707cc755434b834204bc71383e71316263460b891d01760d2a653c8110f121f3c4098ca70f3d33de67b87aa9c4f06846318e2a965b389c42f43558bd238e431c434b8aea07cc1a58c1711560a2c48e8b2d10c106860d08ea31c6e393c336864f0ce62d8c1ed83551d162c9a1aacea31c6e393c0d0867305762d8c1ed8e790cda19441aa85c30c7a3a2c7488d8a9be3200c3248e771be1335666a8074950700945414ebd8c8a20aa75dce8b0851069e0d385ec9d7305741174eb7965e3a2a75ac83318393ace423872d109e2674758cad310293abe7458d951402008c6f64ead8caa0862755c5670c793aa616687aa9d4738dc6e44e9d83e2094c70f863d1d2304545264ad79c1e215a232cad70fc611943fb4e87842e0844134804c9cf312cc58789ea97171ac45c54a458c86291441841a1834237842688db48e1f281c38786f0940f05145034e119c76289c201837e834306846f086731c2236d2739ca1f0f5538461a78b6296130d3c6fb4853963e1f62417c7c110a620bc3eb879116121dd2244c4891855367e33e8e730c2e367a262c4c50cf53696018800895e72bcc3e44d9f8f7e0b143ea4cd581da33526b3c2c70f65346e072844c99ab03942584c4b818627aa5efca8100112f360f181c6951f07c41278210948f031c4f54a13895e12cc2898a00907f20b44ac87e6900b20444d6877288c720543f787770f562b4c509445588aa205c40284570ef1115622a87f708c61da23fec02701623a7400e47db83de1f0a387c1491989150e3db879f0f9e0b045ef45398f3624f43d343a18ffe1fdc3fd8c770fc10ad60688bcc83df1f6416087aa835b009c54f80088343216c72781a1161e008c50083c31bed068642d8e4f035a07bc0d086730cda37cc29a8b351d1609661e18b62834306b40f7854310b6393c097835706aa26640d08019073a0e8425684b31d16171c4f58c9b09da13f427d866d056a096429c809b0ffa217440b88050f5a1f6c5bd877883df06b442d8e4f025e07bc2e2839d07420e443878e910ce520ce01580088e1f393c1ab8999003212b42598e8b13d6326c2768ea30a26143c013862b1d0e19b433988d50d2a0a54083809b0ffa1f1441988170f5a1f6c3bc82c10e1d1ff641f86410ff907be0d6885b1c9e04bc52381a119aa17346f9839d0722359c7088522835b216c7278e79035a07bc43844c58f560b343e141ef9d0614d433641ad90b6393c73c81ad0b8a0e747418357133200646cf84b2835b216c7278e7909da04bc0d688710ce6253c6ca866d052a031c1ce80a30d2a1afc4f585cd189621643d587c31a362a3a0d6c85b1c9e39e409785130a1e28042598e8b03de19cc593866d018e0e7424d868313d6009c1a985cd1b4a18f40a9801b035a09940ef817f1b1507be70b835706aa009c00c801b0b762fcc31789eb03de2a7c2624e398bd2075c2f745439c7213fc73a84ad095e0e741cd89990a8603746f94ea78fb22c7c3e14ea58f562a243e14ea393160d5c4cc8019003612cc5878c9b151a000c2248a850a4617b401281a69d4318ac55741298252048274fc0210c713a7631581990bd53a6e05b800899ab16ec523855503422cbc1a98e750bd2335431380e9004d38466c78555148e2efc28a8683171217ac0e980269acf155452384450a22009c6b385eb0b42066457b41a18aaa291c4c583571332006c2f78b0f0342334a12cc02702a208bc11b82591c213a6631781530b413a5e09a82109d2b13ec2224e8183ca0c7a4a7c94f1b2a3a042144e9387fe2802748c34916c53a3e3d982c70f2d3a362ae81a10bd53a2e2568e8109653a266f682169d0f266401385ed0966074c64d82369d0b08bc0048157004d3a0e6ca8b271d0303a46f64e7f93661a0273ec7c7059a1eba5cfc0a114ae2e7c04e4e7b873a0e6c2a04e79895a253c4cc492988ea24a273bc7bd058a1f4a73acb2f06a60f9c2564e738f820b143eb4e4f89a2262a71cc4c71315253e2568df30e73008c50044c5835a077c2c7863c85b3211c30b884e84f3098c109412f85b204bc19881ab83e618f2097ce4f05b206ac1f3812f0e72159c2ba85b10b7e2c8c688827909891ce609781ab07ce) (ReplayFast.packedGroup 6 0x1ca41a5431b89aa224c26584d116c604ec57f857f0d7e18ec2a8855311760844004823904c20c6c01681c7035e00941e784b509da29143a88ea489530b64262439190f60e420c7cde1025e12a42f985fb0aca242c30285730c0e0b6405984d7055a2bfc0f98c9d183224645aa8291057e0c34700818f0d7e140401384fd09620ec43ac884910a2231c39b85d68a031404257475985b21d643aa87350bae377a3acceb31d851cde39b87589d6713b425742598afe04ec099889319a60964585434b8ffe1344339842d16c6083c0218e8b077e0d2c2bf47818f0226cc1c84eab891a16aa737c1390a9e2d342bf406180c20022735c44f10c616ac22d4e6183e215fc10a85510aa63ad25a5c5731695397e2b985fd16d622e471bc04504310e5e2268397088d32760258c9c8913131c244412f8ae204ba702c2d90cf536ce68884ae899b13344404d6b8556224a254cd6b0ad2154c2a8863b095238146d9889305562bfc35f800912a202ec1868b569c0b132c6314df185ca0b8c0134d6b8952078c61b857e988308046204c3798c604ec44944a993be12a251fc3cb067217a420183548d2f0f2c00444a990b2078c25488550ad2154c2a88a3f0012010c45584cf085912a634b84a909da3b0c3ab874110aa078c2bf81390b9604ec34b85a3147e2cc4688842d16520124434824a8953078c2bf88550272172c099813b05b21a5c2d18c37057e19ec3ab8741082e12a41258a3f00923276688842c882f07cc05d8417113912a62548bcd895e12b4059801d077e0022254c1f3082e12a468884c9179930de099813b03e6151c51f8d11085a002425784ad077e21825e6c86300120dac19c4547817622745ab828d096a344426480d507ba13aa2a2c55100110da61b480088747151c1d185448993132472f4b2398a211324ccc4c70849092e326863f0f2a092c3bd47c1884a10b4024849a8f7f07cc00180bb113a010c20b84cf0dab04ec45546c39ad60d5a297cb571a2113361e2800888df0f14013446b80363272233c46f08ce11aa20bc4b507ba305c1acc91d052207540d443578aa20d2e2a9800883c73b841f3812f069616c4720852e8343009c05c84b482c71564004412f82c604bc20b86c30daa105c361898302c6068477083e703c60d641ab85c3133212d426584d7000a30dc09785a3099a1efc64d80bd00460d543748df08f7f068477083e703c630dc0d546c38342078c4384417834236b40f1c163025e0d2c76986d51dc23b4c0f18e3702c60d2c26b832f096a0f9c4c185bf000a02f401081ed000e008c44985750ace0d540d78e6087372a4457943918f821f243df87b30d861e5a191c789102226dc3cf41e38342058c77083e7025e078c1a585bd17161a3c71986ab1cd5078e2ba85670342058c77083e703c616f45918e33000a12d40648c1703e63a1a0f1c5750ace06840b18ee107ce04bc737889309ae132c1558aff0d7e2f3420b839107360d04191863103c60d044e88e04882f38cc1a884171cd20cb431884b5080e39f605c802683c7101c25481e29c0b009c05c8ee5001137a667b867a8e531e1c0a2879c8a6704d410a41a19dc239047708d1102c604bc1a381a103c602ec00481ff1d55052e45581f3036a3b2a094c14b02510c8e73484a91dd5078e25a8ee516ae080452e41639dc20f9c1a583230a5e058c28781e28a5f16c42db835883c70c8c6d48163025e078c34a834b0d1a18545c5832309da3aca0b1cee107ce0d2c19181e3025e13342978c3706b20d5c2e181628a5f0d2c0f18ee107ce0c8c266812f0ace15d42df8163164513366dc89831cc9058e0038695094a132c29784cd09fa14cc76b8db7003a0d5431881628647078c770812f09a2131c19186951dce36e2191cee1098e134468884d3083a0d2c0f18695094e0f9c09787290cb62b5c7778c6704d62a8c2e4833f0342391415081b306451ca677084c709a236e40f14227836e17ba0f1c34b1dc2129427683e70b46078c287850d044e37a42de85c30b6e30dc3944de9844e078c286850f06963b8425284ed07ce168c1ac85670b6216fc394c35511e613ee3c988470f5605146dd42279dc2129c0978d11044e0cfc77642279dc213446888423083a0d2c0f185110a1e13ec25384a509da0f9c097833b0b463bbc59b835318623b6c22480050c7a38e46fe8de90b723ba411386510d7a391474e88b90432048c70286450ac6217c73e87289c0b210c3de87a5059a3812722c2a1051d089e32d822704d201ca6f4c5c91bd2194472286bc9bd33b7c32d41e386963b84276812f03c62e2c6f484d10d561a3430a8ee71d6636a2779c64910793ace2de84650b463acc40a49e592b20d8c4f24eb3908e2b4c4f34de99c563bbc6e441e386963b8425383e7025e168c0f18893099613447598a8306623bcc1ac85c30b6e37a448c89830c7a07c46f8cdf110b1260e35b89829de73b840f184cb11263acc198800715060d2c1f385750b6216fc6f48ef3035e39740f68e609de73b840f184a7025e2462778c3230ca20c720f1c1e31b913ace77084a7025e3bb20f1c34b1dc2129427683e7025e159c2d885bd03c62a1454185e91dde3acc1a84eef9dc2129c09783471a223bb60d08eeb9dca303c5ab41e39dc2131c715416383c623441918163036e077a75ecebd10693ba60eb81d30b41)))) (q (q (ReplayFast.packedGroup 6 0x9c1dd8b6280b700a40c184ad0762379c25782590f2e11cc0bb822b00b61a4a194c0c5042d016e2e0812f0b4600a472b886901461f0424b81391b3a0afc65c8ded04ee18ec0fa81f7148e15fc0048cf50be60ca4122864d0e7a221c3e1805b060e1ea202dc73d110e016c06c43079026226c3ba427798de085c1228271852a193439f86d704ee1f0a115cb8f1bda06be09c83068307379c014879708e6395c09788930c0e060c0d782b9027615fc31d85510aa63a3410b8271007600220d7c8930c0e135c72b8b8f1dae1a2c01381ed0cd227bc0d78cd113b9060e4498607025e04dc2bf868b0d2619a473681af03063a320bbc0291cae289c7008177095e12b46f68d910456326c4d08b43018e1b743398c510ae638ec046821882ef00a47008a271cae135426b81770b960e5c64d84b504562684240422b944e3b5c037822b08de017400441778d1619a433284d51126289c72b812f0b8204dc2bf8f051cda18ec2a98efb0d8606bc70d818302ee110411947b389a2351a3cbc4cb0d5a2b9a305cc890d1d11ce12c84731dfe182c6f988708c17182c6f346dd872e326c018801919ce0dac1e744738b8a09646f380290b4621c432084d11be61d643de87711e0e38945c78473048a1f4c40787a50c9a016416086dc80b7205442387d90f56186402d47638f761ecc3cb87b71bbe1d8a783c6af0d153c16449868b144e38043328f049c4b12bc1cb8e0119362a944f8ca190ce526860118e2489030e5c4d0848113e201ca76bc2ed0d2538067008a26971f0bbc34949ef804600141e280bd096909666f389ef0b8e17ec2a7812f04b12c2e58584af0382031c00e49ef9bce2e3c09785fb0a9e27ba5c7cf071bcd0e8e26583a3171e18a43158ed70962176c5e14f0790e213446f984af173202dc5ef4af58d5e2bd2782ce6d05e13c0e4498669026a2a3a780c40307fe0ce40044eff8046008431a4efd838a085a77bc4c71a8d33062638eb48993132466084ac966304bc5988ef70b9533962018ce49df7154462283cf19c53be60da888a9def3bdc6888db3085a12b41e188609def04dc4524e8d8c7615a410847fd9d1a1ff40044e6f84be39ba77ac4d31a222dac45281b50bd53bbe1e487169dc3352434941af914a15fc0d781c69cf7131c4758e7b074603747704eed8d1e077470088b319ca009a775c0e101d6027a773c25f02560862723c25f1c8d26861cb8e3b19360dac4d04df39be6351a772c2e1004d3b8626388eb090a109e6f684269dbf162c39886c912793b6e17584a900113b5e06e80269da704ec68887c09d970f7425a4e898ad23a242574eb5895e10b40738dec835f154c0d7485187922142297c4a70a5d105e23584169d671f4c415880f0f4a377c3b84e7788de0f3a701c2ed0d19380628780eb01ce364425a4ddf81f602026c8c3971645359617484fd0011351e2578ded085927de05d89f71881327600b8c9c9a77081453f4cf584ca33d404e4d1984ca028467ac181043133a6287868a999b31fc15b4029805236ba65ac4d10ce219b41548b6307d20f7c632ce8b08592b7e44284d7112322443384aa5895e0e5c0188bd2952306746204a49912619940f3831e837b07040de8184948b180c37b81e119d217bc1ff86389453097c15984d5112604d40f3872908da08440fa816503b2074c18f8665038d287e1598211043207d415986730c02221430185e3007e266634b8e8a8bc702cc2f1852a930f097c15984d11126135c09a8a48870b0eec1df8384928719cc70180451109231e0f88adf18ea2b642868511125922ee6668bfa90a31c5c244484999d634423f0c5d71a211ed65d487b5067e2faa3dacba90eb236446ea478781960334109478194522faa3acc48d18551d460ff8d188e830754146473b832e0a2a394c25f026a0612384c9af1ced1a7e64d844c8c171344438414d83f605322ebc2a5026a07cc1084547800e156c6b2452b83e632d400e440d8e121032280c0bb0402151c48682930a22068c01344fd8aba07fc30544a98402151a1b3c61f06ce161a206c875081a03dc29544899a2234ea127c1f3182e0a3414580b3049d0e4612681f106de0dac6b486331d090d2e2ad873a849f067400e4243890a266211fc1b518c9063e6b4823082f7006c6a34029805221620a3c147047d00a66f080290d2a261c34f4029825e378401485fb0a9e15fc0c7817b056608fe09d8893161505ee2fd84a9028f07042fd854f02662d8c1e18cd280532154014818f1bc204bc0f8823f028e093c09c8215151e0aec5b1890b09aa15fc2a885531d1620cc1dd817b11ce32e4496423f83e2093415982110ae604ec4498672828f00a40f881470b9637842548b6309aa19b435f8b311ca9051e2b2863c81b31cfc39a85d5109d00a642a818f1bc204bc2d182430b8200a44858607193a3952014c1390afe18ec014825f128500a609c857f0aa6154416c83910eae1d54377872d0e821b5c254829516c6135433686bf0c860d2c2c38589005212242128245089e1932014c6430f6a1f843ce87cd0012287c1af8361047e33d401480d9028d12a63398aff09961afa121c2d9031e378409785a30b96090c4858607193a190c3ce87870ffe12a44d989b6863708e471b8aa484870b6418d866d0ce60acc35f878107222cc454887570dde1eac121821d0c86) (q (ReplayFast.packedGroup 6 0x9a43cb84950cb90d461a88769070a12bc25687cd158e00c41ab88f2958f111c656844c870b1da41a88e2b1b9a1ad402d8ac704a607c432e84af095a23cc59883d91c3e084c09c856f16c60e146044ac78f8622ec7158dcd0d6a1adc34a839b10b237e446ec7570e2620166d588150eee3704563476986a21da425784ad16621f3412981f11d3a387c31e812b066e157a3e6cb4711351da61a8876904a607c425784ad0c7a2cc419b855f022a08523b4ce2b1b9a22ec35b869511ba0b643e1887b0eae1bbc77987688f3b20143d347698fee1f343b487530f3923766b6884286a338ac6e6805b112619a4332835104d236a409d88dd0af50d466e68e2b0cca19a444984d50d6a016c6d4813b0af6160431d85511b8e084410b8351001a194c59884b507b228041fd83ac9ba3120c32e4dcd9c562b9c6d44b7b8b5e204e42c8813108d2c8e2798b7a917738ac02d86ab0cb222ec13182531089096602d86b30cae1a2c12c868f191e18ac5914dbd82722a3c6dac317031936663f785ad0f25364635e8658982b04cc60a4d8b919225c2694c49304d2197a68cc2c50b95345e2bc857b1c6604ec0998cd299eb38e4673cbd10bdd33961348b2499c3153c4794cd593421a4a660c5510af131be1378b24973f080c2be4b91924e1d4e11e8752971f15242a080cf01be040a591c47f004e039c0758b2309692d1e23f8b43088d2cc601680c500992bd6137865c934719243d240bd8b5a1e3202dc05b017a268c3a384d10c9e10a42578425018a078c4428eae9347016c6d489a3017a1aac57349a380b602f46d48af50d6a132c4d1866d1216031c2574af5817a016c6d485bd0fea119c3278ae695d301bc60e47f58b7a04bc2d187f50bf61f6a573caff04ee2d8a552c12f13b928fe44984d709aa096c4c188e903ce292419382db0209249635a84cb124a268a514c26713061adc4a389871452224c4b5809319d527be4c186b704c62ba41598947112634e43f8c1c319d61fc410840bd817a211a4eec5bf04a6159447944f9857e13e244dc4af095a314471a486380463a7a0bdc3eb0c2502f602d8e2b1b9204bc0bd889b02f6372409780bd1c56016c688813b114a218c32882631089218e7158d111b92016c09d84cf0b7a05ec35485bf017a218c489c7c3102a1e4c3f78ad30f561c3c3ec417b9b9238ac0978c9d00b616f435489130b4602f42df881b1b7205ea4b3c5530a3d258609d8d8b19d615fa489c12f16d61f6a44dc4251d6a193c34741bd83ea29d431e811b0379218e4fc88b9083e0862299cc3d03ee010c2998d10908b1a3c34589a11911204e16c881282f7370427d40bd9c56016c12981f11b9204bc2df8c9d0aca05ec688801d180230f4212864f091e02f415e82110266307400483bf19a902f60f8825302f63444212848f187a300464e801d108a04cc2bf83df017921160f88253183a211403a45658ad21594730484b83e218f44f783371af608ac374484583e2008416d8161168d206e26384870849204e42787930f563734262480192ce30723fac465102a37046de47ed83ea259a080c269092601140808d988fb7153c2bf8a3f026639323cbc4650f8620543f787ab10620b342e5473f9066293239ac733048201645c846dd924e281a361c04904d2123c5cf46a988f2119a2e5c36312c117160f88d691d09119e23384468963094c54081f11d3a18f460e855b106502f65608801099e12c466a80bd01ce1ba224bc645103111ce002807288cf1114628822a8747206c30b881286531fb430b87f48637374c421427190721914425405b8052016c34a827106360ca426583a30b8a17ec336432990aa0ca457a87d8863709c402d86950d4637445988e7b0b8909c602d8695005209c41cb831b0f2e36d42e3439789a22b9a18dc31b0b8221c2194c6a910610c6e138805b0d2a00a43cb8db50b89096634582590d1d09de30284d50cd909c602d86a31ba2016c34a80291cf617140978cc11dee3bfc348425999ca3222115c4ad19c212d20c1cb991d3612ba02dc05b10a904de30381310afd02364498665027615fa02dcde7005209643cb84731cae04bc2d1805b0c2a3bfc3d9808d0b9604dc57384af095a1a141d883ff1892060c431822b0ce60ca42f9890b0ae607c418d87c30c9a1cfc39e8735110e17541cb422b9bda028c52380c7193608dc3e181ef04e1060e25684af154a1b740f88328826f00a46f382590f2e11cc097805b1dfe224c26a86070276060a046c0291bce09643cb8473025e016c77f87b30c2a395c2d185c108ce04dc57384af095a1a140518ded07620ffc31a8c4903a2023424b8d59027208ac31d8a47189615fc68c85f3048a0364326422b88ce1f6c13b408d8b8200a42568c51095e364471d8c9b093a023404580c7030a15cc33941378052379c12c879708e604bc02d8eff112613543038137030715fc31d855102ee12d46f68d2882ef0ffc1e7405b9bce00a412c879708e605dc0c1805b04561b0a194c673121615cc19447b7885a327448587a9922619ca361c4af01461e5c4348e570b461a4c15f8cb91bda09c452389eb0ce615cc18d864d0e7a221c240c7c3108e11063ec87ab140e1e4a1cbc8450fae1ea4503879084e3168c31e85691d12345c138422b9bce060c014879708e612b45c78ed708de334431e85650ce6) (ReplayFast.packedGroup 6 0x1b2a1d6c3ad07560f84209430390b22004280830306a213b47328ea50eae3a0e37784809003192c400847f1245359e10f8acd1acd35462e18aa584de3742400c501100236a4473c00f118f16fc13389369003192c241826f14a636a2280c8c70a020c0c1a8864b11ce120c21f8dc903e2094c40048e78a0238f2463c5010d7a328c6e445018c961404552847f118e07c41298c7311ce18f43db8e9d022a3542463c47f118d2a96325830306a214442868aa5087e38b671688c2954b140412988e70b921972473c253154a1972280c64b06060d44288850d0a0210fc4738e2d925a1ba2280c25b0606140432583510a2213b47328edd14a6197432d815110b2168c16c88471d861d5c396858706b6112403780691e0607c4716863d0256157c77183370965140667084b10c960c0c1a88edd02a22a040f888e714fe135e037800886073994325850109ae0c0c23f8dc91d063a240f989670c7a0d5c20b84ed1d1b35ac27d44178c96105c44d4e8989ae372435e8e8584ce288a741c1f90c96135c35e89fb0aa2154c004806f1946094c60e4ca384b6288a517cb430faf12d465184ae8607135c6e48e830a02135c35e8e650c96195c32d85a30b7a16fc11c88591d0a13b4517875d0d9e20c43d587d7058e07cc4b3896b0c7a1ddc2a885691b2e03ec41983029d0b192c32b85bd088a111c62884b512d62d0a741c4d71c7916a642c82d9145e1d5c39685a9108d37962c38846992f07e41718c9689af135c4014dcb98a61e4a26bc4d71de528be5488a31152228bc75f4d9987f612d26b5cd99108d1f5e3ea87831b961f5a4fbc445088e0ccc453cb430969140632581f31502255c31e8a7f0bc6002428080bb13ee24342888df1004e2e940d18c41182e0a941e188a70bd935062228c5109592c060fc8b0104ba2b642868df095bf2b7c6b54a51864e0b545e546cb8d9619ea335ca51047d192e6f28dbd0c95135616b86b3054631fc26a8d410cd53796401864b1cba3792592c26d164939ee322880e9b8f04e46e34e6d85ce0532733c20f052130de324882a8c97192c6d44a9185b219fa4fbc0bb13ee30dc25a406b85ca01ac37445e38552178c54880088bc7224c63186010bc530de1e18c16914f184c0bd88a6946f145476d465f8032005c307464b8c96197c26b8e2a91a707cc60b8c19042604ec022801c8a5716f451b44d783e62b9c1548e1b1cce39b4295866509aa135c4498c371d0e306405d8c410ca224640cb88d30b0114ae1548c631216181430380b30a5624645aa819f05f203bc2574e6d9cce0aa40f98253154a30541088c37121602cc5aa4e678a9e17ec61b8e618afe078c2bd4c8188ca32046d54e5796ae06a21b2c3650b0d389628a82eb0d1d386e3558aff04ee348207cc0f90a5135ae3368d6b0cdd306e01382eb1c192e8e60d820101762e8a706c0b9034a382e01085151bf23b6a700c49515eb170c57a4df98796068260dc62b0346306c2ad83cb0be13766235817a992b07e41188c95046d36f63fa8dac95fb36a47158a298d6a2b9a4f7c7ff0c9220e249bc139182a21ca32fc65f10a921ce0c68189039a0592040c0fb047a1d4c36980808cbf197c71587f59cba28a44f7465f908e1f0c401865f102a0d446ec8a83141639943ec883110b21ba41628937009e1d5c3898afc8cbf197c1a888031bb239942768859088226d4764465f9006376432f8ef304ce0d4454187f5027230540b2818717aa07ac10881bf0c762ce232fcdd906a213b435e88731b7a09a424a865f0b7a36b26eccde50d5637626efc2670b8619626eccae71de5374e4d689b10ea5373667084b09b7b09cc7678647103220d442f85cb0fe521ce6d586471032217c3ee87af10e61dea6c3c13f18ad357605880d688a7114c3f74c8b85be322a611c5c3184534be1f2841298d719dc6fc4ae980e2357251fc4cb147d0c4e35a83128f6f000c57445658ace1592046c08d0f6d28e62688c6a8cd719ac51c4b5b8b4e2562550c55b1ccd09961328d86926b1f345ad439b83fa2a82153c2a707351be66c986f89223188c6748555177e24d434585191a5d1c1e35c8707122223a26b2c6230d621a2c27f85550a121a340778d2f925a168401381d50be237d41ef8cc2929f253c21245e38bc6007268cc6771d91345e2a78dd8849b09346de4a3f8d6e28fa4eec8f513b9172e22c85ca8627121c1894ae983fa2ba22b2c54d0ac9171612685c494931f345244cb787fe32da687c2d31da134260f9835898d73a0c5a34a258ab231aa335c66b144933fe00d8d0896ab07cc5aa4ce38a9e3bd2046c08d15cd052e00d814a99bb108c7574cad800e3372625c50f19c5231e12888c69853114c49e4c1b8c563592394c1e70e51302623a8e9485e70bcc5cc4bff83ea34ba5adc1c516b526962ac89a497af0fac67f412d8aa604b25e7c4591a1d0e6e0f88c2886230c445e7427384e60e6a09bc553026d2d1e268842495f309347064ac78802382a523c423183509fe13f8a4681bb037462548bb865e2f5a3e6c1c517fd1e5e2fd8af8870b153c2fd8d1686a3016c71583511b52051e2a785fb028e15ea1a8c05b06a20e143b4c2691ba10e161a88e2b1b9a1ad435b86951176016c1c2825d0cba113c24a8859108e20c43e188150fb234643f74385908e016c71588bb1b9a1a5435a835110b2))) (q (q (ReplayFast.packedGroup 6 0x18f40f681c6856b123c5be41ed84ce175a0e3c3970c1207b40e381150abe34e400682b50916297a15ac84710ae0ad473d4845825e144c066884500b631a2097c12f0c6a340c345464b90561dc43d287bd0102203a26ac7d50eca1f3c3e587830e6a1e62185cc2f03c504be26a868d19d2244c17682e90c9618f4185848b0cb60814097430b819a274c185464b85d20bb44be87470c9525f606689db135e0c94473830a89ab1354489c48f12d504be32b8b27085604bc2a244d5996a244c31e84d509160c9432b865b0c12078c102842a89ab244c010861503ba075c26a868f0a1e29f4374863d0d1e143c066897d13a732d442b800f118e37124bec1f30615244e010861503ba075c26a8cb50c97215c1ab8dc489ab192c26a89da9197284c21644d5935e0c9400784d51946231a26ac9af064a18ec066868f0a1e13b41858d01009e00ac097844f1ad6211c3f789e5102904be32b812f08550c2e4898846819b1acc066830b078b144c499430b8d6603345f8825997ea009a066cc670d6603342898b7712fa096402d8bb30cae09ac2458815108e0ad63c987770fde1cd43d540cd819a13541858bf518ce1acc01382df19161a340e882b4864b16f446542b591ae010c1e240cd97ea1acc066851316ee274a066c32506162fd463386b3004e033415a80090aa633146bec48b125533162e488d6856b0c943598c6717ea009c16f868f0a1e310c34681d10616033466282b489ab1acc26a82b68617131c24384ff17160c2c5dc49d38d160ffc64f43258a3e276c19243c5878a04bc2a2c60903c50f16216842b1796274a192cbf5064a144c00483c516ee327a192cbf518ce35f41358bb9004e033613586b305be15140f2868f064a03345514d7d97ea319c359802705be00245c5868f0d1a143c0e88cc507060ad646b85c9158a04bc252842d084a0ad432a8d7c998b122c5f4473586c633140a2873497eb1acc28a8bf497f3189c5fc4e8d86fa260a740c6b50cad397e45e83331305395e31385f0843b08743d54e3b800e009c1be862f153d1d36134874c82b315640ff80271bfe18bc0ac4e358c5e00241b68a769c371e1c0834e0d85d232ea705c7431b5937460048dbd0cf632ec0134dbd8c5a0ddc2cc4c9798160eba642c0210012080457e4c41988219e263fc401080a1662620c75716231c4c580c43310292bf672b829295c307440e6859a95bf074c0eb859a94b71cdc0044a5181721f5a525c0090796296a39bc0bb0e6e22724e8c26d0e991cde76589d08cf7260c49688b30b3517562ea87370cf5292603b810b01e128fe25684af0172260c199800890ef0ddc43b49098d6e2422516cd731c6927de2ce859903b618da4bfc97f1b5105662cd8159022e3a44013499984b6292a4c1c59d18921662456c37d115a00224bfc5c5129315340d548bd87fe0fec2cc489b8b36100c2ce488d84d222f23fac4b501760a141ab863c86530ca43f547db84b6325a3dbcb3105211c261df83ec8c9708044a440bd92fe1fa405e88388c672ef41494631913a067c0cb8bcc8b8b2bf412a454584d63a02288c375111a15e2235c551035510fe6d0854513f50dd62be81c30af10d4601080231bf10a8e1378a5284ab192c12a850f06a20a8c23f8e3b088e0dbc1b58c850d560c0c01382e9095200246d08dac862b0b5c34743038046227c1758e0d1dfd0a8e32582550a1e0d4418182a31b590c0e28786ab0e862b7c3478e2505ce322445983ff16210a8e32582550a1e0d4470d8da105460c0c1ba8315082f382c01343758c96095428783511c36105c0d5431592ae2ebc142890c8607386c28782e909520b4e1ab81aa8547368470d850f05ce27ec254854484ab09543188dac84ab0c0c3258375060636f415183150c960d4427683031cba0954169889a84ab0c0c32582a306a21444286825704aa1edc2e283f38aa223ca12ac25714a610fc12a8026862b192c1818ccb062a36b41bac26313750c561818ccb1b5a153c31e83030546098c54081f7062a04bc3ed8b6b0ae60ac410c80d313310c56325830305460d442a7863d062a07dc54082630a1a197421e800907960d2c1aa83450aee22e410c8a471d150c561318dd1025e397c3ed42d384d6294c24188e68547192c3fa85110a1a13b4235847f0c6618c41518375060636e44c18709004e0b4c27d85a30cae197418a826d145a07fc1f9498388fe26ec6d08b250b7a28b432b82010176009c18a87408feb192c235847f0c6218cc1ba83030fea229a235c375054618c4319846b09da226e6dc8e8c88d718c43258375113611ac31983031b9236840d58551001202ec25484b505a60f740d482a11881223e1f5860e8feb2c946d646338c62277c6d646318fea0c0a151c3030c960a8c4478dac89d711fc51542a384d61adc4c182a318fe2b844498a4903ce29421bac64b1602192c1818257122e01c4168863303f22b644fb8c97029a009c00483c506ea12d425680b3147e13ac1f183e7080e0d2c3184e67828a1e0a629c9b514391d063a082908f371e6c3f444178aa6105c1ab479b8fd60ca43c28c530f352c060f9863d1602094c3db8c73022a00242a88e9d047e2cc47334e8980e2009a516c00900e628b2588ce35096928be0ff8b1093ef096c64b8edc914f111422389f706de28ba400c445088e31444534501827e) (ReplayFast.packedGroup 6 0x1f5c00c8c9a860704bc287876106f20dec713854514b5078609780cd03c20c0c2aa86230a8a22b428985150d2e009c7098ee9120a071c2f548ad8c4615546c7858f05e60df45c48599144a076463d46978606151409788950c461554289851514b238ec2168e8b005e1a5a2a2c12f087f22545178ba304021a240048d051bf10c0e0f0812f019a0c0c21f854d0b6218f42a28b9f068e26e42c787d71c263a3401a859d004222b463649b98a2614547464545929204ba21fc43f060607840978a050a8a28dc73a85570c7a099c6564545860610fc50289b9165e078409780cd0a261454709899b1d76194c013862f0a8926e621f8b2f060604bc50289b91c1a39d40d0c5571b7a06824dcc303087e28140978e27165e144c28a8e13133630d44dc4a058ca2078c5ae86089373354c4c1499b899e1344618860903c6260a21fc84913722d1c4cd881b087d26e64cd881b06060784066848f0ca61d1c4be4545878a1a2c346851505e207642a2867a9337266c4dc842b025e389c0d589e58086354a4dcc12f1c1a0c0c32983c5135f3894013499b8606266c21284a71a2210ac10282a50e8234124cdc5150a2604bc32988a7914e18bc01348a7940a009a440c1f311560a940da829090970ccc53b47e18d5625f22c7c62d19a90c0e4248303177210fc3558cb4887f0784066897c860704bc4a4843f025e144c28a858f06051aa64dc87768b1f16e45ce86590d06009c0a98cbf0a8b167c2ab8ac6887f0784424800f087e1514181812e8a8b04bc7068bb9019a16e432c86ab1ab6053c2c780090a8a155c6de84d3147d163e002820101763b6c03c889d083e00da2a2c0090aae374417580b9149110fe0978b9d060706ac0feca571aa90786097853303c215543118895162a27ec00483cb15361c5c6488d110d56298463241e184a604bc47a812f109207840fe8b2f19ba0c0c20e8d95095a2c3c4408bbd087e384c32c89830d0e2b0a181c65d164e15120fec12f1092078400781fd0606144c28a843f0cb21a1c341802702ba2c1475c443f8a2a144c327802705da3492181c12f0a660334699843f0986327452b884b001107f6097865d08560c0c0fe85130a2a29f4716453383f6368a261c1551ab510fe097864f078a35e43474303825e1974532842b03fa07c4425898c83fb07f458a802b0b1e08ca0f0c2e713f607e42ac82311a962ef457e412f83c204bc28788b5060632cc6bd8ae918ad105e2618846860704bc287876108f2078435482e713f60cd4708415196b20eb2097c12f0d6207840a88417049212c4181441789161c6c2de834d1a6e320c4f241df83f214ba0a8c1e1087e33840a8825303c1054621f815103c204bc0ef87e10961077e0f0843f096204bc0f086ab082e05440ef865d114e2c4c0f8853312ab29fc00448a79cea10745cc41df8b921f8402d4151825e1aac0f08417091e097432e85c900b6144c28a86870d06266c0138ebb02a2077c688441785ce2e8c5178baf082d10fe0f0812f0d560334181843f095207c412988f30aa200240218e1f042604ec2b78c9d0579200640a8ad30b1512a60fd805c887f078409786ab05ce07e421f80bb095214bc6ca8c3c8607212418147e18a261454343802702a208d411781fd14f90c0e0f081f104a618f44d783030236002419b880102a20cc464e8d0510961f84256480182c2076c5d58c1d14fa1a4a181c25303e2230c5a4822e83c304bc355885703c204bc35589550a1e11e41818b7710022124453480192aa143c23c884910012dde5d18a2f0d12009a51bc32d1ce90a8e24782a292ab37140f08da1025e1aac0f988490c7a154451b835700f2255255cc6ab1b911a2628986290792214425a855b183d0e0e08380cb1a15078642481e1025e1aac35880cd0d121aa41c188569543153c66443838fb2249c1c14689825e1aac42b80cd0fb204bc358868893a72684178892d190d078642489d283bf06640f081de942700f42154849891e30ac02482691092123c13485ab03c619724f2c48b16320d3466484cf1886104c1d249d3819a04bc35886ab0a1e25f642b86890fb1249e24589228d131ddc3d58831102a1f0c2ebcb9114750e0e3bb87ab10620d2e3e18481124e28ea097c12f0bae0e0c1a58c9104b61964682805a870704bc7128ba313ca1a24097434b92fa175c0978ddf04ce269c32d8a2300b6144c28a838306961d2434645d7825e175c64889d30d1e2ebc68149d399220bbc4e98e490d15274e1778e2e8baf04bc2eb8e251746274c4f2cbaf004d274e09785d70d13254c344868a92a7144c6ff46898c5237fa2ebc5d7090e13fc02d86568baf25f409789530d12175c6058ab9001925f61c5850f1dda1a2a4a9c68f0d1a2ebc28a87498c56009a344c12f15021d1c06689a10bae122c32b805b0a2a1a2417881d50e9210942148a611c311d2668884cf094a296420985ed0c76310c1d387cd0386254a2ebc0cd134204bc54083830bae153c3a48e4c8baf04bc06685c90cae0d2c34582f30c5639d41788ca11d6a14c4073841f15410d2e54080cd0a2a1a2417881d50bae0d2c422cb2f038e17b21a5c34b0feb30f400445d79a22129452c841f0bda18ec0e18efc838f2cbc61785f0825f03340978023004a144c347868b11660fe41ff8701095a12d4688884505ce1fd4142827d050e)) (q (ReplayFast.packedGroup 6 0x363c04882f31cea08a4263892911d611d407584268123188c2aa850f1c1a214444f8026806b02542a6802f0a1e02444a480351a221344066886f06ea08ac20e8446819b00bc04a80911292143c01a84d1013603343518d110c2a15342d1843f0b22312c22283b1089e107c09d89610afe08e42f980d91bf500d62a6863d095a12bc7498113006a351c6b98d1a812302542a6863d005e0334287809b144e33a4048815d09a613441c983830d8216d41708aed0b310576513854d0c7a143c25684af074a3ad40738035004e10fc0bc4091819a143c04d89ff09a2024204ac09502b313440974095805e143c2578095095a2cbc6a380e5180623b41bc80090233355428f4095805e033404a850f0136046431687371aaa38fc2578a3f0172056208cc50f1c1a026c44f89ff004e134408c40cd8a1e24a44758c0901ca0dec1bc88b10d2e37fc5134095813638fc017850f095a12bc5978091012a164468d8df2812b143c13f40918a1e12bc2568e0d113a02e42378200805f024401784c709fe23ac4418b991b1e039c1be892d171100be048815d005e08940488095005e363c17986230aaa220c75a837d087e1662017c091112a188c2aa85130a2a29640668a6f06fa06b421f802f08590576048809502ba363c1798e750453363c75a82258c461a2c6c78555013634442688eef07063b94360415d8a26145471d80910aaa188c52c8d05012a026c112837d02ba00141e58a4b0966006454642259d9a260a0aec37d065a08945a34091812208a40ae858f098e0dc443784ac8b1f17340ae854d0c7a08a4048809501360e0c43784ad096a134c688803513d60dd401183471c2633442c78c6d0b3921be2a688bd140215e432f85108b9b05742a682290122026c26884ad0f8222f4500458f9aaa21bc004439381360e0c3498d49072631b401389eb1b32360a114c09b0606057421f854d0c7a024404a809b095a12bc01a8eb50d26044c004822908bf0dc46f04113800e044c0bb83df0afd10fe2b881e2874b12b401280211402351a1c9c02301ce0bbc3eb84b5000e155c1998b9a82bb026c71f815c870718bc65d868b05be1b020aec09b0122057442d83718d5a0e5a13fceb50d25057604d8091095a2cbc3e04091813609fc0668e3f012103362a680cd068e26e2048c27f013613fc28985151c7602541b8855706fa3414317800902ba167c49681530d1a1b040488cdd0852126c1308a5682bb026c27f80951472126c28983710aae0df413f85151c7618bc0048bf30b3e00f409f892d02a60574465868d00223674058869516de026411c88550f8616bc22f864d0e7a221c0f7821c86e309fc04d84ff0a2a144c4dc8983065a1f0213fc09b04fe0c0e2688de084ff144c28a80270a26145471d84ff012a026c13f85570a9a0c2c4a78009187e10b213fc62f0a26145427f809b060618f4114837d04fe06b2181c0950606026c28985cd0c123a640f1837d06663192181c5130a2a38ec27f8095013628e431e82251d321734114800904ff00bc01a88ca84530d1c3e04225958e0cb41998e8b1729025621f80948343010c440412f8136216a04ac949025e02540d081e3165e26ac30441a1812a026c2e6812f1c1a068426388eb095a227405c846f02c611bc0048e3b029e18b45cb41a1813604bc0d0822909a227fc31687370fae02e41124229825e227410042259c760022100caf1131906860978e0d000e155c43b802705d602e40f98afc825f25242898095013617340978e1706163a64682412f8a2a144c013809b09fe0ba469287c11a22133c26884a7032e39143604095812a080409781a0840315340f0c3471b42303c31e41a19c1a39d459781a0825f0254289851515ca056470989830aae15344cd8ea2823312b444e8178812b025408c8e0d098e04bc4754119812a383408c84d1095e04be256889d017211bc0978179917a1564266412f82b2002208cc09b012a38344ff862d02320b5c73e887e8233026c4ff862d1c1a1b044d740cd89fe026c2a68ed30af90256066811905ae144c28a81590123026c27f8515085a109424d8095012200f468280090aae397c31e8ae1096609fc18e411985ae344426784a71c8a065c68240cd813613fc06684d10f810336289851509fe1b04453409b825e078404d850f13e9026e0f0848b025e16dc32b86ab0d62264406681790402155431188950b32166c1b68371044a0464004802f006610ac214839314b2363c49680e1013508060bc812f03c226442db80cd074a0804316858f1a2608a43494201874a0784097848b0b6e195c35581790d6226440668201067e33743eb8697060602dc01383830c5e34cc65d892d0b3e0e4c04dc09b12f90c0e24585b7060615160fa8da2874b0784097848b0b6e195c0bc86b11322144c3418201067e0e9400485591b4604642cd43a5891616dc4c8820119ba10a4253894b13b618ec01b874d152d08062458425099e104c64b417983c2122c09785b70cae1ac44c88e270a8a080470683a5004618b41b88d1312f2351453b815f0c7637ac0048af502f202ec03c83ab084600da1d2c737060738c421284cf0012104c1b683a4840315140978e2703c2122c2db86570a26145434380271c6a080405d852f1b2a10920f0c12f03c2143c45a876106f60de4181869717d6225234bc22b079e) (ReplayFast.packedGroup 6 0xbc7558081094a04a468885130a1e18ac7508a590f9a070c2aa855b188622dc05b41299a22134c2a78ce316d622943158ce6819b02ec2878081005e03343ac8c9d187a10b474583cb07860f640cb801d06f602de28a8513010200bc04d80b7004e00240cc855d03ea04a2066c081005e0334089cc3d17bd033600283cb019902ee28a851302f20206017809b01021a5465a8ec50d46131c24284ad0a82103c500824281030204048c4ff0136117a040c09b10aa026c01780bb069a0204048834910b6337426884af095a1ce409740bb8122020405d8113005e056402d89670402344409d83750b0215443e680dc82b305642a6896702623932089c09b10b602ee048808109a212bc3d9809509a22e5401c809b005e2ca47358c3d02ba3aac6aa808d0c7a07c4320864b0fa5025677f80e70d25024604080910f7e02540f98d11054a067c122824b004d02560408091005e0d343df81f3095a12bc21680b9012a006c1528245049639da04ac86107be2f340998c048123026c42a8081005e025419f83490122044c6888423110222ac05d8e42822700bc1a4833f013612b41e783ff13fd024601780950692305c19f81f30102026c268815d18c612b43ac8d6f1d82070c1e783ff07f6044c04c88671966289401c845b10ca024204ac09b012a216a122c2e90e75025604d8081049e21940178eab09a205745948b95022609147358094849f07cc04d863d0ab2155c12789ff0c5a296a127c4d10fe9092e017834d06ae31f41b4419f85d602e45ab4081813621540178081069a1454289850f09da026c0cf8d1109a2129c7358eab0276093c31d83570086009c45b80370f9a013c54b858105da35642d1824b0e7a257431f84351031093e479826106e9067e0178081069a143c2768b03085a21a42468c9d187a29f40cf824f1d16094449f826106ae1442130c5a30b82092c39e895d0c7e20643bd8a4f0f5d09461ab88f312f9093e040802f069a30f4169419f805e0d3461e8357011905662d9886e8103026c0408854825f37dc50c860d13d6026208cc2ed1ab21a3470e86c08103056404040cd9aaa04c2040c5150a26009c017809b010207dc61e804306923654058801d10b602666fb8b631a0d020609780990a2a00bc51c8081067e36541ce838f0012264c06c4081813600bc65a81190d0e1d6404c80cd0a1e29f42168e8b010207c411b863d02ae0cdc00441198b46219408c8e3481031d64122803908b619343a286e10ec6020440a419786662a2a040c7ab10621ddc04087d882630db419c40b78b8e0ea204cc5150a26009c04d885b18c60ba4287802f0136182450c875903e63174610891908b62ef40cb819f03a602ec00e8237001218f4122855719fa219404ac039012319343a286e10c823aca017c1310122025412884c7173223ac0178261016e016c04c84c7016e024404a84ad07862e6444188eb1a8e09fc315824e84ff02442638b44849f153c3fe8b6b0aee02c46a18ddc816f024404a84ad0786122412785ff1a2d026626480b70bfe0264004426184a202541b8812e84a30254048802f04fe016c179846704c20c345408023053e0944688841d10820dee09d88a485e700bc04a863f04fe016c048809b05e509fe04a809109122e8c15b827f18350c360488095005e016c540825108ce026c0138c8f110624345d786c109a6107c4f58309061a084a128c4d103060942181c54f06e90bce42b84d1028e2e6473a87c0856f18a41e488af0d110a7e5cc84af06fe039446d427f89a2180c7274261805e02540488ba300b618ac010809b19d2289c16f86c104a313443d98b991cea0d3c585879684571abc55d40958136215404a8de682f32e8c013409589a213fc04d850f012202543e081790453190441e41ff84a208c20bcc43f028d02565d18d048123026c42a8091012a0dc46f34095812a04c604d88548227134425684af0166044c1738c2081bb22dc0044095812a13446f340998aa604c42bd4095812a00bc04884ad18a212bc04d80991a82113423d803101ca009c5a184cd08de0ffc6688ee11a8a017459787b28133025404884af095a026c0bc815d03fe08a466e8b2f1d260f6c77084291b3a126c45c8e5b1baa098400880dd013108a60178091095a12bc04a817903fe08066a38eff04fd07fe16b889d016602e4237800903fe009c1dd829e82f3379c04d8095012212b40bc87c11d26280419783db00461a4c1788cd10c7a30bc6fb41ad9216007433981c10af505e6048809b012a12bc256889d016602e42378af1022605e413e863d0ce630bc3e04179851634841dd802682270a044548672812b00bc04884ad18a212bc01280211402025416f81131a82113423d8a270d1e2d0c62481d71a8e07e45068b4e82bb1abc1cb411381360244256802514021f0204ac025012200bc04d80950d82182c3454095804a02442568a010042351c17486311841024604d83030136378404d850f09fe02443e08d95069e0d1c4b38df7001202c44854091813638fc04a8515005e026c0488d9510b603664e18bd313e22a32066c6af056d025604d8e3f0136216c01789530356341404883310abe067c6104091813613fc28787c0806b2d7c338402f805e00d4048850f012a03342638224819b363c2aa8883095e3ad4073843f0cf5025601a802f0a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x13c441643c5943a0eee3ab872d1bc90e762dc83a90ca2170c2df83a5073a07c41dd8a0f0cd23a5a1ddc47907521aac35b85bf0b8619442dc83a500de01c41dd844503e21ad4501804b078a2d8c1e4ce9700390f161f4834303c6318c0048521029a009450543bb966e0cb44a6800909c60fa4012814d18c60bda1d2c47907490ea623c82670cb50e9659e88b4873b11e41cb8399804603b44a68760872f337c0398429000a138c1a9436780b211745da4365891e284a1b0c4871d010d7e09d801c8593374c3d8414186be0d8436d40f9897e03e2093c4c1104e20d425c880681ef0e6400840a78f9a34d204fc5b90cb100560f8825d16d22b04024848f18e219740ba8181045e28341cb80a080033824000884f03e209742778561002a0e4c4b586950d561adc42c87d9014e1d5c389809f1b4e036e5b480490cd22d8c1a4842e814f19f458f8679057e1f0c30a84fd0db20aa462c4015872638043f7825d0cba25ac5ce85a30d2a1aac4238ad310b203dc38a85cb02920afc6c3858a8003097427784310b9e0e4c32e896b0b46191442b86ab00021e4c7008b9d0fde11646df400181b60e4c4b5869503e20974395865d0b46191442b80a70002158c324833b10062da40248669085d000606d839312d61a540f8825d0cba168c32288570d561adc2b086e30b9e00540918127042200041e98b6281b7036c42c8e090d560e4c55f40db8eaa1c442e784ef0a4a19dc07b80db1b7219f476182bf0e9a1ba43f7804f08b210d207bc1f104ba38043f78bcf08b2211c5da804f1a79036e0f880db056637546d340db8b9e398c1c980da802b12fc277801481b713bc3888755013e1d3476140a784a607c42b085cf1bfa17dc2fc84ef0dc60e4c4b586b70d56000425f8015814a128c3e180a305521d04148866b0421000642c87d904a607c427781670b9e0ecc00a80010e9a027c38987570cfa0b2433c400190b213bc76182d91b76211c3ab875d027e05040a1872d045e08cc1b38365057e013c00f800101ee029c06d409f84a607c429280110fde11645da804f0dd2027c1cbceeb1c350e4e2478da6871f22f41e7438996221d5c33e43838c760ce21bec6af05c20c821b8c51d005e148a1b4c3eb09cd00a60178028861b054c0f2818a860704e443842f3904620c45da881485a722e46c2801c856f19b41f2854a853f0fe42028548852f012c129894b1c3e084c2ba80d5085d09fe1318aa884ef0a8c0088261809609a42478d0d0141096615986b70cdd09460f982131832012c663424f8a9e17ec1c2824f0806164431c8c511c71093e2a785e906663632125c6830d0a03c2121c02f0be2047454d8ccf004a00846954225888a112428b851900660024013862b14d108062a78b6b0afe04ec0998cd307ba00720ffc4d109b61ee427887ba835b3be42a341979ae6113206ec69d10b102360468854816704fc2cf40b1805e143421e89f6811b39540588daf10ae1344159808d0ce615442b6896701b9023626882b3011a19cc1a7834715ca36542bb890b138a002458780b303ea3772094c6b90996333208cc44f1856116a058c8551b5e215c0178643100602c435f8d928163132c6c980b10a6a35d42b58c63147102c60178d9309a21afc29a8d7514720d3c6ca843f016606b2017c02f016213fc08c85c50d622e2c0cb83c51af2080401781190b8a02c435884ff032e25fc6b2892517162dc409485b103fd080608c80b109fe1ac401785c5078a065c12c41ff90de12d20ecc13b0af5067e2da8b3883330b9c34741978c5e1a2a0c1c54d1b1902c601780b11c5505e62dc89a682132c6c74340b1805e04642e281090d561a3c05880e7025216c42a68aff04ee12bc3e68b60816300bc08c85c502121aac49980b1004d05762ac8a4c822707c4089412f82aa3602089c06503fd02c6084802f023217144bf8cbb0c5e07543a1868b022604bc2aa80b11bea17c42d8864f1bb20f7c3098447095e005c64d412f82320424089802f0b8a21e4010862f12fe32ec0ec812f0d160bb416f80250d2e1f5c2238ded0c9e120c329867b001e18ec2a6855913a62932089c025005e04642e2862f021232ec0ec802112fe04bc0898e0a82b30a5c363412f800a155c2d08333193d044e2a68d26821334140848647022504260848119005e17140978bbf0d56215a0abc5550b722fe2097c02f0b8a155431585150a26143c0ec81d50cf62e242f885b71949042608c8109025300bc6d44109805e1714317897f0a2a144c28785b10a9a0424482867b1372384c6928e5f0af20dd4355863d0cbe223c73c411990aa190c089c02f100504262a685b313060db46c640cd8fde0e2458040b7905a1fec3f38c29101902c601080251b1e155433d409b82aa344a048c1a9169d02060e9828a806f0bb40ab81fb046d00be0488081005e026c05b834d069200dc066885b000613440c18108806f00bc05b8349069a020404d850f0a261454066800303ee010c013862b021204640898c61152e00dc25580b1003a2abc0e281c3116d044e68884a501762aba084c043005e13441158df716c631840848d5d11090336040802f016e0cfc5ef40bb8f9a341a05bc081016e02ec11284d11a22026c066805b0606216a066c4d101022e8c15b8c1a817702dc0408b99022502de2898515017603342678413004e) (q (ReplayFast.packedGroup 6 0x273a0c5c05d000a000c4bf82e5113a30d461e85e315c9033602e800303e60aa448c802d02962f1205bcab10d2a07cc0c580b704a6084c0668b50816f36ac05b881d0ede1e8c5198bb6816f02dc3b687f916461e820c5c69503e6010c10982530ca610a425b88310eee1eac07bc45d139d03366d5883103e602dc3b687f910422c8c3d08253045a35841088213047e1eda05bcbb70eb61c9440184b90d51017601d81f30552033463180f700ba02dc109804d1662286444b8290822b2ac46d58831022a1ec4404882907a61df208ac80313462c8c3bb41118ee6044442640b780d2017407b897f019a318c35586b703e60aa41338253016e3a1c00c8017073618f2088c8110ffe1e9c591882c816f07cc15481c3047e04f46108291079e02dc003811501ce006450c82f90be200941e6405d8222033463186070bf60aa40f980f700762cc402e8d08822307cc0668c6316ca15b431e41099ad636fa07bc0cd18c601a415480f712161814025825116ca194c2bb842e81ef03dc0668c6302120444631818b0c1a066e1f4842483170eec442411380962212088c0690d6e1bdc01d81f30552194c327848b042209440078111047e18040d481d30315042603480f7019a318c35586b70d6a1a5401d81f30552308414882bf01ce0424109825117ca18041ef83e9095a30045a384ed1506148c327848b05f23b642008a7500122d4453b813f10b20b6454887570e5a211c41e8c990b1104260f982910ca6109421483e910c103de0668c6300d21aac35b86b50d2a00ec0f982a90036005c30181b90c0e07b41288c21052202dc00682530ca2194c05c8b43168e0be431e8c31004a35540a883ad107a22d41ad84ed0b51033603486ab0d6e1ad434a803b03e60aa433282e51a2a03dc50784e503da138c0ce81b50336003410884a70012094c3288653019a160431e802314862c5c19a855708261d841d3884710b220f405e81bd194e0d8c3cd40f7821204440da8009022603dc2a8863c82270024026801d04262f141f38651198101a61548671022601a4172c4d112fd044e154866f0ce20fac28a81f3000603dc50b801d16aa00b467f40f7802e034c5e24069855219bc33883eb0a2a07cc68a81b9141e007408480d302222f1201dc1f3055209a45fe8211042625fc022803b016e06d400e80690cde0fac338406983e60aa41348213008a2ff44bf803b016e084408881b50d6e1aac03480cd004206a444280090ab6007463183e700460f042f4863901ee193c2bc8393107903de5ce88fb047d03360f980bf0e820be448e40b783e60aa429a40698d5621640f982a904d2084c022821117fa25fc01d80f7036a007408880090d6a1aac35b806915621a5405b80cd047e1f6c0d4855b110a250c1e085e90c2a044c48e82bf0cfd044e5e48113017d03de0f982a918420a4417280be819b07cc1548269042600ec0228bfd12fe08444698dc7026604ec485800918c615441a283dd0af216c460e8065017e24745d082bf171a17a205bc26905522ff44bf86b50d6e07cc1088213007601a43558ab10d2a011401c87570eb61c34389872501ee234c6728133121632040048c630aa20d1425b85790b6202dc1d080cd083503de35a883105521ad435b81f304d208440348bfd12fe208c40a8001107901a63b48483099201a40c080f7089114d66918c208a3b11e41b985b713ea146655583ac8a2b07cc154866f0ce22334485860701922c6c0998d0889231aac131825905662fa462e85150a261c1c24885c88a2b0acc12c82630d5634e448585731c6d144e28983210d1e033c551451385c20b7c5e58327037e07a2225c6b31916323c5fb802682fb1da424184c918ea01a40be80f70895144644286728a1f2eec27b8ad48a1b012404e44ff88560f9c50144cd86b62a9a265c1f119f5110e22180ed13050da662e825914320da2233c2bf1b0d0e760f881f5132e35cc1ce40a188f209a4130804908ce027405086b71701132613481f113922b640708e1a8983153448284ab99b616721cdc63b182e22ac43082910e821784520412d90da0de40aa85b50a9a226c097839b001207ec50d812d1d11129e1f382171636108c27344a58a82152424dc0cf0205125e12d8a52844f1f3406a855b07ce0cbc113801c891b0d1c21687cd0afd121627984ef0f6200bc3d0447b93b6259c0d58009068e08044704475887e206a237cc3b12b1119e247826110922ea461583e709d1117e2438b348533005c27441598532056222dc645086a1dc402c87a4889b0afc48e440f881e259221ec497101d109e3b886450ef5103e3ab86ef14c50fee61b87fa87b3203c32487f687a712e44e743cf85220a2c0738ba484e72bcc1398e8e878b207c32487f88777012c21443a98536198a01ac4db00690e76076844482cb11e40b288e2872f1bec46f86ff0dde28742938d6684cb112422280ed072d07fe1cc8cde82cb09940b241bd85b20eec6f441658b720ea432885c30b461ad435b86ab0d2a11e41ce8c01168e283c334866503da04d474b8a8f0c76059445a844909da2a1c1ad8c510bd2216416c83c482cb0e746008a0f0b7211e42e183a90ca219a474b863b026a2a3c00781bd03da2d1c53285a30d6a1adc3558695132e008407681650ec206141ad8a4510b20b641e281ff10f61d5c39685871042) (ReplayFast.packedGroup 6 0x7d40f981f10412002403b8a1f0a362ac41768dcf026203c415f88dd0cf904c62aa80271cbe2dd2094c895011b023435c86af0d2a2424159804304be03fc094854d19f504a64ec863b03e607c40fb8beb02520d0470989f6825318ec22a8023117a31fc64f8ab105da373c46e8ea481ff28643f8860c811b010c484860510e1010e12f808d01860fa41ef83e507d6276461e8043056608445b3812b0012155c0988339001e0ddc6b98129061a009c07f87c102a71adc46b40ff8d7203fc6588320825316e46d74043811a030c1f483eb187a2764021814f0256156409086090bba32fc42d40438086023406183e913b20f7c004855702620944024820f001e216c12f85b91b6a235a08ccd691ac5010e046825f04260844021812b001202342ab863c8227191422d87a51b161ef2061c25f155222e41e4408d84be07d40fb808d0012071c0618113068e0fa430882d3009208241544113818602340e389d90c11030e04681c703ee07d431d800904be2ec406189d91432046430682d30386012408941198c760f7c1f581310251044e30681e7031a061c007815306da04c42cc88bd0c6e00bc1e840c384be0d1c1f48a190c1a0b4c0e18049055102360f881f304be16ec2dc85b5011a0fa459b8185018628641698cdd0092291c2108c5d128e099434a86b9023208a417640c38226030a0c2c5bb0b6a0fa41a98609184a298406185930092003c394408d8b7216ec0fb81f5011a006c1ef83eb085a0124104800f025206141c18008830b16d4304825f0b2a16440c281e517cd04a60fb81f50c7600244a383390d7235cc3e0408d8b6a16e42dd81f703e207cc0fa825f11720bec3048a190c1a198400482d303ce012400787290b2a164c1c18335067a0f44094808d130e1f0434f84ae867b008c2d2831d063e1ae408243358c7600bc35783d115321a2a17dc5b50b72030c025888510b50bb642e8779104a1eb43e2881709ee28cc54441c7818608240fa804b110a0124021855504be002415481c7003a079c0c6800f06da04c4172c5db0b310aa61f4833f003a003c4b941c78aaa2fe400d83df17ce0ce40988597001e0622061c55501862fe40e38cfd0455094612f82131c8e1f34154422b84be33ac72d8612838f030c12f8ceb0aaa17ec4428ab30c02283c4bd82191dce09440fb800917a210b419f832d038e16743128173189203f406b80e70639030e12f8ceb05ca030c19a822b110a2acc3008a0f15f2086406b825102fe0c7407382fa85cb16d412f8ceb0c4e054c1768ceb0aaa180450785a1166e10b2061c5b505ca097c0138625066a2214559831112f6030c773891d03ee00241e38a9a866b16d412f8ceb05db05ec154861285cb097c67580fd110a0b4c0bd82a987d210b211fc0ad096506ce0d981e8845b07cc74541ed893615020afc10f02bd06f65db88c91775026e17682ef0136009a097caf70be104b6097812d02aa21b445980eb04660de466841b589ee257a0d0cd1118c9066e26d8670830716fc5d94151804e142464641158b7a1c9c1a6832518160ebc29d8b1882131ac432b40cd88fa3a0205bc67109c2285a04cc9a10d1a1014347406b84c62392034ca0f003a066c339405d855207cc03486b50d6e1aac02e8003000a02dc2c18109019a01ac02181b504262f141298c0b0ca2194c00d842b03420d4c05a815100db009417c406b821203340348b17016e160c0c5805d00061aac35b86b50d2a00ec0f982a901322cc401f802b05221d040f681bd003a221463184b707ba0f8c31e85e500d6045417c8023148601b4223847f18890456154803b00d21a5435a86ab00ba062c05b8109162e033415f8099007200ac0018b3103da00fc4428c63096e07cc14881bd003a0f741f185830c7a17940358253118612c4108817511c613ac22783fb10b22c7433e87570eb61c3439288310a52200c07d841b0ee20cf43b3406b83e62ac428d8dab07b204540358e2d080e0d6c21987110e261b8c3ab8831078a2e4c42c41098316017400180690d6a07cc0c1810912ae07b2084c18b030608b403486b5007636ac35580b70b062ac415481f31b8e003402e80af005a242c1098c630ca2194c27383e307ce0ebc4ab8108845b00ec15481f31b8e00340c1818b00ba000c03486b50c7a255c0f680af006200b4485821316ca318c32886530ade139c1f183af1b2d07b60f982a90522342400b81bc816f062c03486ab0d6e1ad434a803b03e60aa431e80b7030615344ab87d50ee621343ff882d10420b6407d8469097213c429487210e3e1b8c46f84a30cfe028c22640b7816e07cc02e863d0316000c03486b500760aa40da8099166200fc14881bd1a1215544f741bd803606e42738c628133062c02e800300d21ad40f982a9178a006c00b84e7013106d6066805d031601a435586b70d6a07cc1548043116e11e40b282f51d3a08fc17c8291004a00c461c40b7816e2052088c253042502de034805d0d6e02dc0c18111036a1f520c1c05d00d207cc1548043116e084c09d8653141e10a2088c2a903e600ec02e80b700060444108821302762cc44ab8d08822300ec03486b50d56017405b800504a6060c08841b58a9a276a05bc0690d6a1aac0c58ab100ba00ec0f982a9162e033415f80b7106e1df44218d6d08ba1a54021821304a6194c3d88429096e))) (q (q (ReplayFast.packedGroup 6 0xdf4742868f03ba03fc1298099194218d42a6896713b6065a07fc1dd0cb216c477f819305e102c6292826305661adc72e882309e2216462e81830a260962054c8030c8e215c321885500ba1f0c324883d01521ddc23480b10b4616c42de85bf108e17143c98823097205c408c86b709220df442c8dbf109e196c07f87ab028a0b34120871d0e5e087208cc0a91006192441e864310aa191c42b877708d202c42d885c5104612e40b885bd0fde16fc3c9800b108e168c02e87c30fb202ac07d824710b21aac1be884f0232064e2b288f282331f643c987ab03de046422041718b7a1fbc2df8793001616c442385a300ba1f0c11c865104c6094c1be87d90f5607bc220884f01f604660a281708163200c054877708d2191c42b864310aa01743e18649107a04643f78385109e02c442385c5104612e40ed823904c6094c13387d90f5607bc3c98d6b088203ec0a2800b02e31bc437986ef0d9a1c940c9817105fe14a20edcbb10cb202ac35588588163200c324883d0c8e215c321885500ba04641c280a90eee11a429287c30a9a076c3f68bb10cba196424c86ab10b202ac25b84b9104602c447984af13b628b20edc8030c9220f42a6864310aa02a43bb84690c8e215c02e87c304c6094c13387d90f56374c40a896713b635cc2604119900602a43bb84690a4a191c42b864310aa01743e18649107a07ac42c811903b6398c3ec8b1f01f61d5c3ad87130e4a14b420482f71816094c4de880485ef15344dd88f31009076e1318cd68233200c32188550c8e215c054877708d207ac42c805d0f86192441e85c5104612e40ed80ab0e260acc35b875718d23aa408c41eb80ba1f0c355865718d2235c23f87ab0fb2374c40a41db8eee149402e87c310b202ac13186b7137631a440240ab9cc61f644978b1e81531494401864710ae190c42a805d0f86192441e80a90d2a1adc35587d910b22c7c3ab86ef0e2602ac3b4881508a210d4219804f19ca0d6c3b4881504d2305435586b700ba2b4c2a688fb120a16740ec81db03d60e144fb802305ee1ba4260819f02720634333833c815716c42de85bf108e1fbc2408c2902fa2052054c8030c86215413485250c8e215c02e87c30c9220f4573837d137e14ac411884f08ca20543f784b9144625a43c985a30b62211c5698c29159e1c4438a86190dc6052425184a10b1602a405583b515b90db61b682b90576242c1c4436d8d5a0db21c4c4df17850df628a85fb17f6233445f80d504010db633786710c0e137a0ecc60703b10be628482f886af1aac1a2c68f0d1a3bfc1a0c40506e10cf604982188673099c52943358406255a18ec1f303ee297466943038b7e24dc529857d073e003a0f4c321064e073c0f442fb89de374a17cc50b004d0bb60038559159105f60f8825d15b231d44a2817c85cb1ad4336406d804601b2169c1f305210ac639789b6855317ac2f883df07990946219843709de29aa105cc17041610a4115c3e7085507961718ba6838f123c134850c830f008c01282f6830b1fc44ad417589ee208a098c4eb001d04b6148828b01ce0be2094c6c91769049e50c866e82331a0441e88cd05b1010624380dd085223840208008811307c41298c1d004203ac0b08c56805730540f88e1f02323074044802b1066311c1ab83470af904662a6898919f215ea07fc4830caa11e42d88c730aea277207ec787020903c622484430889037666c8d5681af15ec2bc813b121d031602584dd085101362a689d513b60e7406240458aaa188c0978b88807f01142aa85b901ae2ffc06e8043035600fa021c55507be330c172403f807e010c02685fd1b59013602280d717fe03742dc88d70d2a1aec359803f0086097c115804d04222d340e18612809b00e409385b90cba113c0ab81f103ee2a6c0268615002e184c4ec833b1006106c38588df098a2cb206ec5b902ae155401f804312fe276c31e800902620f2c58783eb1abe08aa06bc03f00860ac45b58dac808b00fc0228b6b008636b205bc59902ea1682022c019002e0ac40228b330c2500fe48482b3008600fc5998870815b35cc046c5991e0227da01fc03f00862424022890b10e100fe159804304be02b401f406f8b36226c31b403f9212010c037803f0566097c0468ceb04322ccc1098ee70c7607cc4a3800907d6261c26f82d3019e0c9c1908a1903ca05fc0b982bf026216741be835b1562215422a80dd0712373a046c03f0086357c4a3406f8086097c04681551ac2358c57c8d71023201bc0968d55009a16843128a18811b00fc48482b30086097c06b80f10b7616d4046849d016e03fc1f5894681e300fc159804304be251c1f58d5f0432084c77382d30c7635cc067859d02e60c9a06bc2b30086097c056c1f704222424181408d8566097c04680c5042204ac05640c583ea02b66b98448811b0acc12f807301d6037c18e817f073a084201fc909007e16d4046403f8d5e0acc12f803f015a29d4062863b03e207dc5f58d7313ee008c63f89e8818b242402189d510e102b62fd8909011b010c438403f8cca1ae4357869512120acc021825f08aa02342aa888517f200fc10c82131dce2be40f981f7001204c407e80d701ce02b418e8ab105da05cc6e7859d0b360d6c30a8c40807f010c484808d0aaa2fe444286af08aa199435c869504be031401f80cb0252) (ReplayFast.packedGroup 6 0x10b453288d709ba113c23c869515623a943ab87130e5a1e744c5833d028a2002080c0a9071e2dac2fd854f020207c412982971696067e2438d908203040435e832504ee25f423c838b0ae22992080cdb7009613742438115073a04045b684d51d061d5c0cf439d84ce04e4181849314a50c8642f87c70f5e20643ca81190ef5071e19381c706410e3e2ff89df0152153c1c789db07390eb67748e5687432c545898008873b259c004438f87960d1c0d043659822255a01dc4310a4a13bc01d8dc0808b155438b8044839f18ec119811b1839071e0e78d4e800300040544181808e134c21440df84da123c472403b805e208a000c48f009210ac01d800100f60124134848f0cb630ac47183e701be086433488570c8a294c41e40df826a0604130801c80f70124134848f002209844e581c701be0d94050807b0d8607dc1a78b6712de0852050c0a1137d0d960e38269091e272c06f8365175201ea000c48f0b56123c12e865d000215d400ac0491ca50006000803b091e097432e8ac10b92372435a8014870b2cbc5308bdb0bd100ee01d826d092a1c6c4728dc882fb00bc3588d7e807733946e2803a81b731e417386b10d1e1a342858509189100ee3ec800110ae036c40a8d510f2626fc3b4803b0d2a1aac35a817d10b220c43d5823b070a13b4278805b10450e1642c88470f5633dc76489b51131036e42b84310fb21254672803b070a1f0c34a86ab0d6a21646e08b1f0eae1bbc1c780db1b510e3e000884703e238042204385892a25aa031c67109ca285a000c00109260e3c35a8384800320c405482690e9a018c40a848f04de212447d8011104620f400086c2871f09a4054848f0cb50e1613488fb1b91018e031838481e31aac32b40638b6e2bbc07880631aa90e16241896b181a004405480a184d2120c61580a10a7a272a1bec4b7160d0d26077867a81b3059406c42af8b8a197421f84251a220234017865b06921af452986950b460abc09d896d12a2204a1a4c5c508ea02da18bcd11084a10a46ca834910c10c360248b7882e7122c703411390b20b643f7846f108d036623c838b0cba09ac35e40b79b8a023442b406f8152023401785b904de303422784790916121c00789a704ce32ac3048db90d7a0c34164806f031a02dc14e885910ae1914415880f1b62044a05bc0b703ee27ca05bc30f026a3444017800901b205cc216832d095a3b6405b41739a22012c210801d10ee1054384406f805e079c18b8d11061e01bc0b98211116e08645f580d904590c3e31d89f31aa90b264ca830f1ac50ab63d184850f3d09be247826f173903c6078893081c7038c19040d9805e0efc06c418585721954327818483b307d41ce418b864e0c7c0708bca82c7096c5ce408d811a02a206cc0d91096058c1c7417786f229da06cc3ff0c6e05dc0108d551cbd023626880d9172a0764339808d0096242a046c0d9168e122c247800f03161d1c32784d103b219cc5ca8e8b07be18340e18653037e06342d78695005e30f46098a7512da023440941d981b22d1c247848b001e13440c58b951d161d1c329864f18021a540178667041e160461e8df7040e0efc31e80090236368c0c481d916f503660c5874719ba2c9c32980d9069e2d8c2688cdd0ce615dc10c40d983163374593848b09a236545978b0f095a0364268818b19ba2c9c2458b2f095a1d1c35a8a03161e0dc435b802f030e13b46ca848f177a194c32780a30d2a106463f863b185e08c43398295005e113c15682c913010ab668c87550dae39cc3e1408d8012155c0178b95011a0ccc116403183f20b9c0cc868d080a3bfc31a8d0103ae2d3c14982ad006202fa14fc6bb106107b6081829f07f207b20f5c10301c233ca081ccf303d6040a19ac6290e91093e41184f109f5047608e83350a9e01741be86ab0c9e093c4ab88f3088a1124100c1f717d9047619a85fb08f21be44ab86ab023a3004532805d040104762d8854f068e0e94019800903f6047403985ef0bd6008465b43358f2e0e1423c83350cb90e1602e8384826316fc55288c704ce04c21cfc16501510e760f881f71ae6065a1cdc555177e188c4fe80ef06e2026454e840113490c4e24383130cb50e4e7328abb109d0e261b18ede86db08c41178a7d00060582132c445089209940768cdf08550cf63c28789127a1e3a164c7c90efa0b243ef431d8f221e144cf878881670d6c05943058d1a03bc34542ff890e02a2078c47f0b6e0dcc43c840501e10bde3598c5e82b3056443a41eb99e600640678cae83b707c4118891b01be03f20eccc5717c6230a0cfc8590f86208c40a84f7163d065e255859882e30b144788ad10609051e0fa831c824f0aec093411980b209044d689b1159902c62a682670272067c0c681bf02722dfa056c519088902a640186490c8e190c42a883d10ae01743e180a9106228a435a836d10460df442c80ad102a13dc0588d2918d21ddc3d584571ba603fe0a987d8816320542d185b10b7a114c6df40ad86da216435a837d00ba03345c2847d0b4616c42df8915108e120416c879305621eaa054c8030c8e215c324883d0c86215429280a9015a208c27884ef0162216440a86ab137d02b6276805d005e17146e0854d0b6218f428f81d9028e07dc43c8893015a38cc25640b1816213b402e84f109de216440a86ab0e86)) (q (ReplayFast.packedGroup 6 0x6140f685b1137e16dc32a82650151071e2db85b10b720614172861510b20efc35583050e86025c1b886ab012e023402e81c700f60da404c418b941e1f340c541c7804a1aac04b805d024e278c04c8aa30ce219bc0f48263031706fc0c5418590b2000430a82e50d560c147018743155a13b42d181851946308c2dc825b0cb6113c0e3813f0fde0d2c42341c783e226a422980750abe23ca0c2c2e50c2a06140e387430d56380c556809704a6245424c8193052217220e3c5bd1079061617286150e861aac7018aad060a15840e385b704a62454093848b030a31cc09e8c5500ea230a0e3c5610e861aac7018aad0b920a4435580970932245207ec1f103b6071c16d80fc85cb0b94186c5b11b910986134848f04c20c32172c2e51b910d2e1c4881485cb0b9412985bf03250b9612582e50fde0b6442c8097106211c442b802f104612f442386150f560f6456b87d901f60fa440a83e102ce17241a581d70c9e02a41fd81aa86971f643d5834b04950fee15b856708550f8676a879287b30b9442b83d90f2616fc6e243d985b2216442387ef04961cd440a83d188ae02a2172c5bd1b910a462288e9c834f2c4c0d381f903ca29fc0e0cd11183e06741528290834f390458981a714fe156c5cc83cb1cf22a74587822d1b36117c1b841a799a218f40d385df1d763a2c245842d19fa0d4a0d3c1a705ca37220d3c1c1162637241e88e19124e2e540e08b13005e2cbc1a98e750826006c5428a83034d07960fc8a7f13f62c4c7148c1f03ca12cc5b98027197227b219ec47d195211242838472838f0acc0e3821085ff0bfc35241138b5e044a15cc21502762cfc2158213068e2faa10ac2150572086217fc6611b6e025c70742f986c61184553411183e2044215cc63b091a2faa14bc297026f283c15c8136852f0a5c174c90b0577012c15d842d0aee0d1c1ec4297852e2c243d482b78aa6104214bcb09085904de2728a0f121604ec09b82170c762fac1a3857e826f283c09d84e51216108c2bf81370821075e345868d05d22ab2081c00108fa040c1c5865b07c2245413384d90b92075c0f6c58d03d70de46c641d788fa32a422485070213337c23983530855040e35a8dc881b736dc76487570dde088410f82c71cce28c204bc00105fe2e0c1fd82ff021216f435888cf01b60cf414b80970126153c4d08df505f207aa06dc3fb05fe04242de86b1119e036c28281d702060adc77f81ec820714141fd82ff021216f435884831952040c1fa84a483af0bfc3588cf081b71ac417f83fb119e211c3ec83fb05fe04242df8793102a0fec17f81090b7a1fbc1fd82ff021216f42d186b1119e10bc3e180db03ae18542498958885f0d8c17f86b10e1e0a0e48a87aa83bb077414143fb907a2234322885707f602a215bc691134207aa0ebc68d0d160ba417c40db8d620b9c06d81990d1a247c12e850b05f214240eb8484811f3484217808f056d0bc64d082f1125a18bc2d044938e621b24231448583f218cc680431b8b7224ea072c64510720c6c3f4884301ca20aa241c507178d11be1f38c3088cb11e4054445b83c6206a22bc47917d1115660f8e4a874309a41ef4373871602a218cc9b512e1063e0f8818e81cb11bc40740bf817e039400140bf9b4a039405f40ad88fe2bac1b986bb015a00341358b9c838315541d041078d6a0c4a04ec48712050196243820d027615dc66c842e808315ec06b813b0266010200ac253132207c4137848f1582012400a8b69002202740e082611396019400e8319020e1ad46eb445384a607c411788c301d632f2226c25303e2056c226445183e214cc4f2863c889b08bc461844781d601d2221ca811c310f862438b83180203145a983e1078d10fe2458abc88371aec5e044198b7a250204bc097052d104e26b83a4835f132c0d78c150823154470c4409897a0fa21fdc6b106250fe61d2842a87d313bc4e68bce814f018c0538bfa87cb2a0c505836c87bf123c32e43d997d6085a1e9c47f1246003457589bd0b6e0dcc056853719510f46258808c85970b2c50a40f589ea03d21e7cb6b01ad0f261f4860e878f10441fa850308890f165dc847906e10efe355868c872f086c1cb4031805e00c2112c02f0449033e21880ce82e31a840b8409581d202521ddcbeb0e7d01163118044805302dc01443b58d4223c2181c0b5190904860fa812083cb07e40f240c190fa3342057cccb011900260578008816b02d4004403d807a0022019c033001100b60168008800b001406040bf800a02fa001c003017d01ce001807280eb000c03a42ef904e20d42778818849700043bb4243955a11120a8c6b319161a2c34786291dc9040635988d080ef30b403b40cf8f3a14e421a893d00b21d9a04bcc9105de0542049c5ff16d6255c0fa80930152010626e80408127255c0f981f1020217fc5b5854f019e099c46381390606294c6378e850b7e04c404b808b01260864151857d018e38cc12181f78c5618a41258026819f255c0fa81f7001207cc0f881010bfe2dac2fd80a900960d1c215842d091e11e43e680cf12fa07a613186b303d10e7653987650f0609043cc433d8d620a5c17582e902a104860998120852f1ac4347868d0c560be213bc9db12a904064ef838f16d617f4054804b10b2040413f82631172396c0f88727043209dc6b585770ae6) (ReplayFast.packedGroup 6 0x188c2aa859b0446025c406824b00b216641ad813f14f610da07fc24b0b72055c11184bd0156205202bc59900ae03fa021c5550c46166c2cc802f0c7a2a6c0218cc30bd6006c57b42238aaa188c2cc8aad15da363c17a80a88417113c60641ef924e1fba0f4c2b70af9076e0fc8d1c83af07c41598de280ff013c03f41d183e228220e4c33f0849071e1bc833c8387208c51e8814837b07c461341af8b7e06ba0ddca7f1c3106b6211841d0571066e0f88894832b2c3c1b884ac832310a4215822706a5018e0c88d1f00c50646448866c81a30354068823f0796392a0a0c0070aba05020c7c54f1cc206b4298418b90f606163ab86ef0eee1f643d58753102904663c987770f56046440a4177868e0d92024c0490571042623c8761089203b40844159807a10a20a0c5eb0bde0ffc1e641259be20a2a082c3250e4e098c35e40e18d6e098c159831f064e03841888104821b03344ca81d1098501ee3a6807a81830094709409b8136096c0608a2081ff1d0c1a483be81ef058c18d8155019a126431d808b1351036612e83de819b2d0418d815504b6265431d822f03762eb2051c54d1671015e200874280ab09b41ef405388f2280c237842a8067014c42c802f1046025c41886150066213c02a8857097a092c47c82ff0fb203ec02b894b089e033440a84ef0a521c843a586e30942128c2e880a30752198c62d87c2819b00cc02b80b384a6021e48080a880af00cc029885911f21f6430a884f00aa215c17f802f1046025c41884bd04961eac02b87c301562054322883d015207cc48084790c7a082c04340ab89de03da043c479056e10ac2b7821680af1eac3ec81ef053628ec37e874b0dae174c3314055812e1aac3a1830502a60174634809906e60dc2029c0330496015c42b80530f5602ac40a805510060d84418840f01fd015602a80ab102a015c42b808d104613dc12580530f56016421a87190dea00cc05988310d6a196411c8acd010d02ce055881500ae215c12580530f5600cc59180fe8157015c42b8033019a20c404688230166200c25c84f100aa021c1258153015502ce02b8857011a208c33b803305b2033441884f100aa014c3d5884f0c36187412580010716240406c86950d6e08e400687d91a32147402e87570eb61d743f787c30dde1c943678adb12ee0b3c0ac405580ae215c125800105b219dc019844f1d0220c4234847108ba200c3f7881501b2003428e405380ae215c046882305b200cc0a08361106213c446c87d90166213c30d861d049601744a587c3089e11e424582c5076a02ac40a87ef0eae1d7425f84bb037a1c4c02a804f00a60d7400f88751ac2230c36283b30f2604fc0c8812502190506019805710ae236404688230496200c02e8c6912961f0c35a844f106212e427880aa816700cc34a8c6880af02a433086770496000416c80330c2a015c3ec809d106202cc40a8dc108ba098c46b89910cba003c0a0871302ee1eac0f882c9089a09fc6e289050a9a00ac06b813b06b615dc4478439085a013c70c8377031d05de12586771062205422e8dc105b2185402c8aa705e60d6c48280b6828300cc16c80570fb2098c33b809d016637043308db90eae0504752816f853a07cc0aec30f0c7905066e288f505b102ce01980570fb2098c48040578cc2000416c86770066185417e80570cae1af4059881502ee0f4c093cbeb13aa040a059c67705fa00cc02b894b19ee1eac16c865d04721a6c125861500b2049c41184f7176e1d5c3778713044602cc21d41278cee198417e82d90066015c32b86bd0cba117c102808f806a18f202bc67705fa1984125803308f2121c40a88310d7a103c63487aa80ab0b2c4648056806b155c2ac8e188067092c05482e500aa1f64019847900d500ce01982d90b6e1fbc17285b1011a208c05480550fb216e43c980350d6e2adc047825701f9023e40a803305b216dc3f782e50b62023441180a900aa1f642dc8793006a20c423884f10f560464043c05d0f8500d659d8103006a1eac40a87c3010b13dc034c4610231015605482e5011a00cc41182d90b6e1fbc2d885b904961e4c02a86b5090e040c01a88150f8613dc23081190505015601982d90b721e4c12582470b6e1fbc005867705fa02a4172808d104620c473284f108e203ec02a8d190f561d5c3ad840f0dbe1c9440a808706fa14a202ac03305b216e405485b1052100d624386b50cb6136c01a819b011e0c4a019c15d05ca216401987d900a31aac04b808d0922099c742836918ba096415a818a8067216404b861505ca1aac182874300660dc40c283bf05fa01744d04033830a0b9430a8859077e0afc3a186ab012e168c0eb8aad0f86072416f87d900660e7c2de87ef00d20004125884f0f2620c43d5839d001611c407d8a070e1e051437686f10de60d6c36b86cd0dc205bc04280870246013c02a8051007205040ca827508920a54756406982ba211a019c00102ba21641728615077e1d0c55682df0d56075c28b8185060a025c04685a3038e170c23f800d024e02a469a8d2f126a19c403481c3108e1e4c3d58481028a1bc40a4858b06b60e9c4628a5f094e01cc01941c785ca05741cf85c882bb0b9430a8859077e1d0c0e38aad17e61aac0eb8185060a07b417885570c7616c454f85b903b6057470c80a883b70b9442c81c70d56)))) (q (q (ReplayFast.packedGroup 6 0x7f431e414f9c32392a08cc0d1008616c408c8dc880d3216421e87c300d219143bd87f31b86118419040698ee21e343d287e91b6201a208cc1190cb6010c2dc80a90b6207f42db801100d61ad4130816d052201ac02e814f0f8505b605482910c7a36241324119808616e42db85b101521944131825304d2046402e815704ca05b40f541578f8602a4189814f8f56092c418881502fa1f643f784591ba50466186804281b3055c6db4043808603646e4404381a20ec4054854d057604340908011009a053c2278487091e18f40d5896711ea2fac3e1834706ea15f40d08209085a2f5c08c88590c46010c56f85f0823302a415d86770231053e068854d0cba0286054863d17d60814435404d814211e40264121859202a206cc0d101520e84068805d0f86054c06c80a906c20ec4090848b07a610fc078814f0d2a2164558815f830a3462090c12101ae03440b6863d03b2034406b812102da18f45f580d903ea065c196805d0f86054c054815f085a012c10282070cb2144434a86ab0066062c42c415f81a2035c090816d0c7a02a40af8205083e19720afc0a9076203441b0814f01ae04840b6863d17d603640fa8197065a054c215844f00ba057a0bec03b1029057e0af87c282db02a431d85590aae07f470c816d09c6283c1a98cff0ca610aa0b6c0a9085210b43298bdb0cd9053e02e80a909a20234256816d0aaa2a0454e412181a2017406b83b101520594493814f02fa048426880b7095a155454e412181a202a40a9805d01b2269c355869502ca0d84090417d81a2269c3558695015205940a9805d01b20d841d8812102db13440ca412190b21f0c558812081b3035c06880a901b2236402e8291124e269c6b18d61001e1aac0c381dd0199057e3d5882304461f62090c1851439043609080a88083043406b8040826f0dc40138e590d1d04665588118821b03fc02088550b4602a408681650ed216bc1e9812f882e20f2086c5a302a602a41b0883d025e122c2478c990b5e003c13389a70d56216412588310fb22054423840f021a1eaa097c05d0f86168c054836101e21974471894b10b209a440a824b106200ec22e81188083215c0208dc4824315e41a38d8c808303fc020885481a303fc42a40418152010415182bb04ce249c0d788e6818303ec549852907aa0fbc23886c708190196151826b0e4e003c48382bb049a231a020c8570b460ec40548041089e122c243847900ca20c46b580c1102a23e442c8263182a235c05484f30e061d5c3898433086a0d6c0278ac509823864477830903790306054854d0c2a00cc2cd83cf0356005c097406590ae0bfc0548041090e122c42b806510b220c46b587d90a9a00bc054848f08f223cc04ec777102a208c3d584bd0155019602085a30152122c23c8d6b090e19dc35e8c6900ca153405485790af60d1c0998ac9032e03040af40658b4602a42458d6b00ca02a424785a3090e19dc35e8c6908f20d3c2108577115625f2032c0a9090e19dc35e86590a9a26241ba820d040610b44ab8bd68083168c09b817d012e216405485a3013a197411c86570d2a215c07f82cf1ad60d3c1a3854d12962fac020806502da1e0c3bf82c70596034430786cb038a06e409f821702423862165c54d05b202a20b6c0a90b4619742a6804100ca252c04b8859013a08e432b869501fe33dc3ec87ab05961f0c0b680d105b303141e7416d8f561314365875d02da1b3c18042cb815222ac0258e19079e007406885010ea105f62d1865d0cae215c1658d6b129609a413186bd106200bc34a877710461f643d5817d0156013440a42d592c626d449042cf8b4619742d180a91ad62624106842a8597168c09b414f829e0bb2164c48b026d0aee09c8c0d04ce27642108214834b0d7c236413781520d3421582b7199103fe6f3822901af0ec406b40ef826e03fa06bc0a9026e035c07780a881ff03fc33a411f81521abc46a866f09c623a207fc90b057602a206bc0a91bee0d3c0548137084a10b402582b701ae15fc09d8133041e007470c867507da2b141ca853f07ea1052077c13705d1034601988548173008405c80d1000e03fc0f98afd01de12d419b863c81ff03441a883cb0ab62c3c688819d1cd207145c340d1817200bc608811f01a236cc5ab819d05aa0a9407f40d1823e304407780ed0a5e0344587411f9822008c52880ef01720a4c181811f0c79034605c828d16ae0f0c0d280d1003909fe1a383651b2908ce1198231027e09fa15ac367049508fe11f87e284ff0afc13f423b84762262156c7e90c8a1fca141c7eb102220843b9805908c2143a13fce7f0b1109d60a289e082eb05d440a425d90621f6440a840f0eed0966120879284a326cc5ad423f8f96103c3b342278466111c117408584961e4c04288228447092c40a82fb1061082e07483408397196432d847f0b9106ce05f8448825b072c0d940ad8b6e27440564125853a07cc18a8d0f155903fe0108023024a04b202bc057000203fa02bc5b90aaa188c02b8bef02af025c56b40ff8b721554311805702ae2fbc18d8223012e00bc12580ff103220d43ee82ef0f5e11746e981ab0f8503fe01788230496025c2dc862317de155418d859906b6055c111802f01fe0ab43cc87a30f3e12f407d845d0a521c8c389825081ff2fbc3ec824b047a03fc10585b902ae) (q (ReplayFast.packedGroup 6 0x14a0c4c3191599041e2458a2a8103046c040816081470f342f64073821e0582029c07308e60eea01ec0a300a6156c2ae803c8147028c1c281070669028e04b802f0146300400d83dd02f617a471c8629155a009c03388b4830703f4349402180420bac57e417f83e60a740d582b704f1058e2d8805b14aa15a40d54155818e02fa07bc54f012615ea045c5b904b634cc0aa81630136130c007848f011603dc342823482fb31a44be4171802617520b5c38f031d05a60f985b10b6e16e44bf863d061600d40fe865508550546661837f080617a2022c1510d6623e41318be9024a122c2e48bbf05c201141e2412584c61acc04b88f7062a049410582f682431b7451d411188ca38f2015cc010056280a051c47918022994274403f84c626ec35b85bf02722a94007824d031a24dc0f389d9014600fc1e440578a9e16fc02b809303c215e2058c1390b7e099c0c4818d039a02c45ea896d10e503fe2d888f881fb00940108370808b0ff42008044818739bc1a780c281c3090444c40db84d6060a06bc64514da1f4c40f86a701f60fa2068c17d1061028612981d70d6e03840bf80fc80ff19dc02780db09da2e3a015c1ff0749004e009885700563712021c69909e6172c2338388805702843d584a9005501060fd82268057034412980a901a206bc1f9804319a2394460e8833005615bc70f402b81ae02a402180d10242050c6688c1d177a20cc0278e510a9e0e040b48487089e004c02080ff076210b42b2802b0222258463480d51a22007434a83e300fe2164558817102d62bec4068acf105905ae02181210152034406b814302d239442a78cd1183a20cc21689611a22159463483b100260e045de802b0222035400e83e300fe01040b54171889e02a43f183290a1e1f9203fc6b300fe33bc117829303a62bf20b5c0a9090e2ac40ca4169815219740abc3f307f639420a1c47904a6125c1f98cd109ae3072090c0d10026047c6e440899c32022465e410d869a0eac1d783f518863322083c39907490286068810d023e043406880a10436035c0218106821b004c6e44107801e231c3c940a18026215c090810702ce086c06b80d100860ec40548645021a1f4c2a78093083213540d5847908f633d4050804b0429043632281210436035c0688043076202a40868479089620f42a780930bd218f41aa8863132e100c224410d8086211c0a1812102ce034402180410762055c35d86b310b237142a780930bd2185454281ab021a09d402d8ab082af02a46be80a91256235c13185c90a9e024c0d58cf5042a10842bf41438026034402181428243004c06880430242050e06c8695015237241258847064a24ac3f784790e6a2052090c0d10066041c06b81670436004c0218041015204844db87310d9237243ec8d2d04c6047c418846308f20f44157824f10b104860218846820f010c42380410086004c08380d10066372406b821b14e202a40a289b70e621ccc36486f5140e08843e1804f023e118c0f984791b2e18f208fc5bd0241041e0098dc901a2010c02083b10a9e024c2f4861505fa059c10d81ab02d5035e06880131b920124054407f9af61a1434384068093123c13480488027034400080d1015201fc69880d70086010408388310fb2211c02e80a70f861a543558859058a004c0a18793023e1bc40a4858b028a12c43d541438152059449388150b961fba08fc4b10901004e06880a900fe035c05386ab10b2010c42380131a621f6402e87c3058a1a54083824b06b616140528793048e030458f87570dde12c410e40c189da1d846e0401381a202a403f80d7014e1aac42c869500ba1f0c02188471a621f6412581071062173c02089d70eae1d543ad875d0e5a1b8c39285890b0e04fc1f8832b014a1e4c0b48143034e230c411804f131e03ec1618012814b05944938eb0802721d437283b9076e029400983d7018101fe08f804301a201fc0b8813703720d5c3558033008202a402e89a1122a122c418824b102a05f40ab8846823f034403f81b90152068408f417180fe02a406886ab0086059423c803300820174035891502d71f0c0b4c8470f561e4c158844080ff034406b81b9015205a423c806b1cca01743e1816510b2023401980430082211c418824b109e1f644118813131e1e4c07d8171048e22244eb825303e23a740b58757046600e436f807e837302a424386b512d60c4a0b4c0d110b202340198043008202a455881b9037e399476187570dde1cb402e89270f86211c2c48831049620543ec882309021e4c07d817108ba094c0f8824702d205ac37341bf8152122c03541b981a202a40dc86b7037b23040d0c6b7156e06820dcc0d1011a2ac442c8033008601047328ec30eae1cb40b6819584961fbc2388dbe82db20fc4064157980e1fba09bc09706ae1aac09b8c890609046608f890b09ca2612071c14505a901a600d82988087010c1d880a90232065406885b10b6e195432785b9090e11e4148815702da07cc07180691a6a06860708947037e283a071cbeb0caa16c42dc81fd08f2121c3278bf118da038c2d08d3f0d160ddc1e240e397d616443168383026e0d0c17088b901c61a3a0b6c16d0151055e05480d1008616c42dc819502320a4432785b702ae01746e44157815211e40ab8dc8832b02a408c848f01a1062e70c842882db) (ReplayFast.packedGroup 6 0x174023885700063b3c42c84f11a3207ac3aa40478042000c054807b001a017442b81f3005e03644188057008e000c0d040579062017406c802f1046215c0018021015201ec3d583d301a207ac388809d0f9e0d9c3b24047809a18f401a8018804f034454a880c804302a4004800304de16e402e8c0d0576269c42b8479090e01bc34a802110b204943ec809d1d790086054805d181a121c2dc89a704ce19dc0b786bc803311e401b842b06a60cb40844009815200240138021145e00640368365005a02d419a804700ae052c66c405790b2000c3d5805d029603a412e86bd1225011e0138a2f003201b405a833510b200b41b2800900061eac0ac842d0852121c2458353003603a412e4019804e00840484009804e00840018a2f00ae017c00c80090101006623c8a65002e00642ad833f068e0cbc19681091c7211242228181008e35341218067080a148202fc057145e009c010805f003a00dc030809180da020660889c11ce101b60f98a7e80c300b453f855b07823b1a02fc02108f2015c152819d05160a3c31d8c111cd2222c19981b280af009c2ec81aa804f07cc0134029884a299c1f583dd0bd1009e01084fd14fe009c0c5805d0916121c23c844f004213f453f802702b201b431e855512ae00a4030885710fe00c2013c02100da0a3427e863d0aaa255c53f802900c2068c0ce80d5141e336400e885707ce015c01380811c9600dc215805f089e122c018802110fd020601084fd0375015e01084fd00520674036828d01aa007453f80030046110c02b8e4a80db00a401084fd12ae29fc0ce802d05022f12030c1a3033a02e42448d11004e0ff45b98ea3051229fa014c02109fa00a40f98a7f005a0a4a014c0610052018e1f583dd0bd900a6010806117ba00a2030c429085a122c0bb8844805300840a5801c8043000c0108285050e039c53f8a2f183e00b4004895700c600a4048808100c22214271806d014502060108287145e0a1453f802d12ae000c0738063005202440048c1f010201b404b84e9077a33f42f64091885210b424588448103018c0018021050e0a1453f8a2f183e00b400480e7005209f404085ed19fa341c00e4081879a22ec1ee842c80c700841428a2f14fe00b413e827880c31aac0314057806e01e4247822b02b100de23c84fe804307cc53f8021053a110c13c402183e629fc0018a2f0356277c2218e4b01d600840148037033a09ec5e2403785a617b467e8c1680530cd45d240218bce0b4c60b83dd07b610b2001c1f90152000c0108a7f03ca2c4c0e0402184a60084001808d03f202a431e802f00521c9c24589910cba0c5c00d860908b605cc16881db05420202014c1f9000602a431e803712020c2c600805700c2163401440618152000c05c87010ec20b8c0ef40578aa615340a140378152000c0fc863d00ae008401b85530a9a15440e782af1066018420e8dda80c3000c0fc80a90c7a154c2a88c1f085a133c4408d1080af121c40d830b0cb900de01080a90522000c0468857005e008405e80e48043000c046802f0152096c01082d1006e067c32e40378b7e16e401440218fb6096c00181f90c7a053457e8c1f0aa202da001c1f9026e0b9c001825b0fb639b4118802115fa02fc00b80c7012100860108857026e042c17381f90006096c11880a91cda2664124809714fe015c0fa8da500c220cc49c8095006e10a204ac0d509d20f9c2158037889e00c675e8427087a09c406b82ac804304dc1738003133202a435580630061000e09b82e7015207e40018037012a1aac1df8199141e018c2028021055609140134095806e000c09b82e7012e07e4034809501aa315c37480bf0526074c0b0889515f9025617381f9169e24e406480bf046e074c0b08895035100de09b82e703f2315c0aa86e8800707e4001889512ae12c2001c13705ce025c05481f9000618f401b809509ae0cc46004095812a36945de83311aed02561498b5715fa28440c14037826e0b9c3744003826e0b9c0fc815b03fa08dc01b8a35192a031c04a800283fb04dc17381f918ae055608b81551469056e09b82e702b6315a0acc48f02b104de09b81fb80ba215a0f4c3dd14cd04de09b81e883eb07e453f8a2f09ad07a60f486611046216405487d1131e1f6441886bd097a2b043bb80fb03ea205422e85290e461c7c38988df177613e463541f5815207a433086bd1c2907ae37181cd897a07320f0c45908e21daa088c84f0cc2044433088590fa2208c6b5883109e23b0c3ab872d133a146c0f041e99b8a02a4243849704a6252c2b289fa83331aac0cc41e795a606d60da8bb680631aac01841e186b62b4c3b08814827b11dc59041198d5e0462074c29d03e6085c109825f027900860748020839307240c5415582aa0a4a09bc2d111de0a9c05f887e8133026409b41dd920211e4215820d03d1075e00685bd09160d3408683ab06d6363415b8b20839b004c25041c5845a0f2c2aa8b99085a2a7419683ad004d05461a78347069a00bc049854f0c7a054411241bf88c2092a0bac0b7012e21647028ec3058e05d43d58249020506e624384c7103609fc4708da1183d068604e87d8831f091c3c9418d9d4a2162085c2f70d66095c0cc81db122e101464940cb8196042a041c21f0da6020a076c1b910ad02b605686bd15d5014e222844901da))) (q (q (ReplayFast.packedGroup 6 0x2cbc1f3817b1c4501de10481ba80df00bc00180930a9e15d467a81e9084900c60178001009a113c32780310126153c099813b0af2051c13b403190ae0044018402981f6092a002c857005e00040268011000a113c23c864f01ee00c2002c02f00020134008800300de032c025807912da084400b863b17d601dc00281f714c200a203cc04b005e000c6eb8207057a29fc60981b702823862037c2150432375c0c8404d809a01bc03c839f0b6215340ec89d480f301340378001015211e40b283d30a8a0a4400c826506f23862026c04d102901be0268815061a02cc0378267010d01be3b4805d005e208c05489010fb2004e1ce80a910ae019c25e87ab01b2000c3e1829b002625dc00187c30dfe1bf437786e30dd6149c250405d80221af41b9404d81520174026802f10b200447328003002a019c01d84310f8602dc0cd815e80db0f2c58781c480bb01340178003002a10c4008816b0b62023435e817c809b0174008800300da1a540268e6480db01b43d5805d0006005403384310f8601bc05386ab10b206144b8406f80da000c00a8431002225f2036c05d0aaa000c00a843103e2113413b405d8006017400ac01504de01ea02ec06700ba1174125405d80ba013c0368d6100dd01b602e88230862004400187c30f560164111876480bb000c4118067086200445da87130eae01b40bc869500662f6442c805d0fc101b6036806f83e22754148406d9046019c5da87190dea000c3e187ab073a1bac3ec4067802220c202fc1f1149a022460e405d8b72004412d809b013e003c045868301990136488839a807300440268e6500720362026c1f104a635ac00187c30f261f6401e824b0fde03ec238800b009a21641628b2b052a25b409186e70eae3734702404d84a600e471584791202055c2e4403984a61aac634819303950046076866101b20044054402d80061f0c3d58be1159a2b8c2a14011802200b424389270672040c40a402d8022121c0018927067200b459a84c71d6e206a016c0030f86025c42c8487002230343ec89270fde208c0df802b858a079a008c01100061f0c04b88590fb20b1401b802d090e1e4c12587ef007a002c230802b0f56252c2d8847515a606d4411402b8496118404b8859090e000c3e1808500b22cd401c8082802300dc02e80370092000c3e1809710b21f64162802d00221eac1ce8793102a00ac01986cb009a2c3202ec48703e2252c12980578aca18f201ec18f049500b601b8487022900ae0768661012e216423e81030002153c06280dd00360f1c67083cf06f61eac2d883a5005601fc32881ac8013086c0048815002f025c0178003002e0594016802b00d200f400c817b01a613a41ee8a810886156c669403d88f216fc0a881dc805b0594151803c8013002440a8479005a27e41358792805b00b40b28792805b025c017882301b21f644188857097a215c3c9802d043604c46fe402d80061f0c1d4874f0d9e28ec125402180061aac04c400982ce086c0048815002f11e400b854f02a2299423d401788f217240788901007a006469d84428013002442b881502ce35ac01986ab028a086c00187c30716172408c88a10881002600480971061002640a824b00061f0c090847917d21f62001c003001234b4054400980be1f62001c05f0fb201740338057001229540018139005a02dc411400384c601b432e80030042005c068800900ce168c27d406d90ae191c033801700420024036880310622054245811280db215c323817f1005019e00b802100121acc0334057802e0084004869500ae01746dc806785ae0d1202fc2fd00ae02a4033805f0ac2008400b8009006601b40378175102a09440f7406f80be158400480b7002e000c4188001013a07ea036c0090066019c02f80030f5601b404b8dcb10b101b6010805f082e002401980670006005c3d58831102a03443c9824b09f626dc22e8059005e208c094873080cf0084423405f802e205402f8859005e208c04b805d10ae000c3d58831097a02ac1254061891616f4086405f83f6018405480090bea0084024805f124e075a02fc2fd00061eac16380670eae018405480090bea01243968021002e003c46380331ad601b40b6832301a201bc22c805e80df08fc3f3406d8372121c39686ef00061eac1638017004200240248339022a0a0c11d831c80c3000c3d582c700c2019e01080091c09018600187ab058e19dc010801700121d5c377806100fa08f4531830710220e8c0b840618152000c3d582c70042002403081710c2e211a030c83b00921dd202fc713019d015e02e80d8802f07ec00b8dc4806f3714076403582ca3722016c0090066215c02b8858802f02a42358da1005a304423c8009006a20cc2148037002e03541ac4037806a20cc01b86d5003900d60168c11029d00b623c80211b4200b46d2813d07f1008605481f3006a121c0108823011e2cd2010c06100ba02a401a8d2d01b2025c42c80030f56008468c805f0eae1bbc3ec8a630495018602e8857015200d424381151b89008601a809710b202a4001802100f613dc02f83d31029017e40a80a9006a000c010807b038e049a01ac0a903e600d414e826302b9015e418804789e207ac565403580ba000c01080a900f607cc02386bd1062015c41180b902d218f4713838b006a155c03c845480af) (ReplayFast.packedGroup 6 0x3a92013c001004600140548d2d04c62404068824b002216b40b38583004b1c4c55a82f9006637343d54023800a02a413189011029006600881670b0602a40008387000a015402485c88023092c3c9800504c602a40088019102a23fc01f8dc8804316fc0324019800a02a413186b7002f23fc40a401180fa00140548d2d04c6000400187c3086211841b1801110b2005c15f82cd0f5607c462b8231027e013c21b87130eae008406880010032169c1c44021800a02a469680a102a5006642c8583000a02a46968db9107a3b0c0618792802300042308005015234b421885830022215c068893d0e2200bc41186e3039a00140548d2d0b0600443c580db1d79004600288f9002202a200bc005015234b44188677000a02a46968001007631dc2e587130d2a36e41c987571c410036013876e800302a400280010fde122c00b88150032249c696826300d61ed40828db9120200342d18021004a315c374813f00e20e443b080c11b76069c011402583e2249c00287b5001a122c4958d69061232cc1b783f704f2231453c8a5f1bde20ca011c521004a0fdc0398a7908d9008600c884710b2000c3e187ab059a001413189010b46122c0358d2d0f6a1ddc6dc89270f26051407086f10dde05243ab858b031a0d6c0604019800a106c57586b70159005e2458be90009004e23c800504c60ae4025890107f611ec1574007800a13b42788163104500060028001000e34b43f34007800a001c1318990800f122c0028431000e09ac136800d00c200dc4184007800a0a7c32d400180261fbc00084310a4a005c41180050916095c38d810713220404468869503e221643bb805f08ba001c020810f0236045c4b683090462013c03a850f0046218c1548032802f001424582570e36000c083899111a207c432e884900b6017c07e836d0082043c184896c8027004c3f7800501be2c946e44013800a07bc3f7848b00d6122c00287ab17d2149400187c310b236e43bb805904b20622008cd3100a1002600480290ed5002622c802a800b00040048005007200d401c8da8800b0064002804d0042000c42c8009005a367c3ab8713002e004c03380110062208c3f781e1102a313c42340398012099c009800f0b7e3054058403184ce09540d780b6805b004406840218032004c0338011005e208c3ec802110ae034425e81eb0e421ddc07d852908ba00a623887e2804300140048033009a0044009826700ce1aac4d3865b0b46113c24c8815108e00ec05289e6803300240098005009a004434a89a700661fbc12585a3108e20540688c06802f00140268011002e399401080d8802f0014026801710ae00840144017809a0024009800f118e198421e80030f86019c02687ab0012004c00788c70fb219842eb84268013006442b8647000a019c00880030f8600cc06c88030012216435e802d002e11e447f891504721eac13986cb0fb20e5c0a28a3b0ebd005e01680110032002435e804d0006215c32380050026200c00b825303e2044463483e500b500b6026884680130134423801910ae019c0178823097a013432380131006036400482530fb2092c3f78793007a03ec005847107d2205401c847912021bfc2e486df18660ae2015c45d0ecd002600880030f560024218897c8033004c002804d1ad600643d5839d108e1f6400187c300660b0445187928033019c002808d10460064355885909e21a54009804d1ad6000c3e188530eba1b3c01c8194803307c41298013009a31a402b85c88027047c02688470032004c4114019800a01340088003005e095404688591cca249c42b81730bea08e412987ab04e600641cb882f0c2e05c2009c013005602a4245891512961a542d18ab9000a00cc129849f009a019c008800310b213c475387570e5a16242c3813f06b6230c62b818701d614843b0807500bd004e009802b924e02a2009c7930f5601340028013009a000c39986f50901004e019812f136d0016054802b0002004c00c8001000a249c1ce8013009a004400180a70d2a1aac42c8273005a31aa00cc011000625f200bc01101a2399400b4013800a0064009802b800a0064493804d0961006624585bd1541004e00080050916004c5f5878106d608044624013800a122c54081c9002229fc221842b0026006403480bb005e078c02e4019800633b45e240138f5600040028927073a013403380a709a21aac4118859108e1f640718792800b000402680050026059408e8a810b9212c400c89011a763862009c067009a00140098001014e1a5435580290006216413381af03e229fc0158ea70eae1c4c13381af014e1aac42c824b014a20540d3845d038500ae276880b1cea110c5ca402980061f0c42c801104e606146354013800a029c35586950061001606c8013000a00040158857005e208c008804d0006211c014891512f900a622788150fde019c20480290fb100ae0088013000a000c3e18001009a216401882671d0a381c12e87d9102a113c3d5802b034e208a009c00500060004026847911fe0e2c48a82670b921f640b580131045001600880050d7900c600880d1009a00046e6801790b2000c139839d002d00b64da802c802f314c0164005800201340088003000a094c00b897c800b0134008800500de11e4018406f8006197403785c9026a04ac03b842b0852)) (q (ReplayFast.packedGroup 5 0x21645f780ff0089000600987ab000a02a40078d310006001c00a8011001634b400087c30cee0b346dc867d0eae1c4c006801700261eac00280a9001e34c469686771b72002c00187c3059a19f43ab871300120ad4411401780222052009c0050152003c698800711ea3722007c00f0026372405480051a5a06f2007c0270066002441180050d2a1adc359800f10ad004e01380330012208c003800504c600a42d88c4d10ae23e434a800f808e2162004c0a9000a34b44188005015e02a4696802f1b7200041c388590006001c00a800f0022098c3e1824b102a002400980170f56344402c818904821e4c2dc89748013004440a802f049602a40018007002a00041c38009000a02bc6968db910b2002c1318033003219e43ab8713003600842d888f5182a065c26687aa803700140578dc88033001c2a680b6802f02a400180070aaa18f42a2806d17d5004e0cd8007800e211a008c007108e0014054847904c62404001801511fa303414881ed00a5002e054800504c6000c2768027001611e4480876117d22164278882303da016a005c005015234b40684007800a02a46968001070e160c00881670046172400b800b000e20c2005c24b000a02a46968001106211c40548001070e00440b385830046172400180170052001469686771b72098c00584790572012c00c86150066004c38f88df0cfa3a9415f81a518ae006c1a78af700c63002009c001070e00440b385830046172405480190066024c00b861f0c42185401488570016004c41180051a5a20c425e80030cee36e413184790572012c1fd824b081603e429480f501e6007c1d981b1003a0d3c600857f00c6083c0968bd103aa3bc200cc001070e00440b385830046172401488570152002c0098823000a34b441880170cee36e4023400b8016205200bc00b000a02a413188590d66005a005c0010022092c2d68005015234b4218846101a2002c42c86b30e6a24f43d5871503a20b740a4813f138e1622005c005015234b42188001070e00440b385830046172401480d106c6092c230800b003216b413180030cee36e43688705071a0cec01582b7004a1d5c6358ec31d4a0afc04981f1046215fc0998088804b000400881670b0600140548d2d0862034412585ad004900ae000824b08c2004400583630b5a00140548d2d08620e1c0b3858300461724014885701a2009c3688705071a0cec13180030f8625842168d11010a010c3d540298152001435b82b301dd009e00280a91a5a20c2011c005015234b44188001004600140548d2d02a6215c131890101a223e432e844f11ae1a5442c80110b5a000c01387570086) (ReplayFast.packedGroup 0 0x10c7e215c00080a9052e08a2000c855000a02a4003800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h90 h105 h120 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4118,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2787⟩,⟨Z550,Z1462,Z2258,(R (R Z3237 u59 59) u61 61)⟩,⟨Z778,Z1609,Z2412,Z3619⟩,⟨Z993,(R Z1796 u67 67),(R Z2593 u122 122),Z4034⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4134,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u25 25) u59 59),Z2158,Z2824⟩,⟨Z579,Z1510,(R (R Z2297 u41 41) u61 61),Z3274⟩,⟨Z840,Z1636,Z2432,Z3759⟩,⟨Z1043,Z1841,(R Z2646 u123 123),Z4068⟩⟩,⟨⟨⟨Z454,Z4151,Z454,Z454⟩,Z1383,Z2205,(R u58 (R u57 Z2948 57) 58)⟩,⟨(R Z631 u69 69),Z1535,Z2335,(R Z3316 u120 120)⟩,⟨Z902,Z1722,Z2482,Z3860⟩,⟨(R u70 Z1100 70),Z1884,Z2689,Z4085⟩⟩,⟨⟨Z503,(R u90 Z1413 90),Z2232,Z3158⟩,⟨(R u71 Z720 71),Z1570,Z2371,Z3437⟩,⟨(R Z947 u67 67),Z1752,Z2541,Z4017⟩,⟨Z1190,(R u70 Z1944 70),Z2733,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4122,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u90 Z1303 90),Z2011,(R Z2800 u120 120)⟩,⟨Z557,Z1471,Z2262,Z3257⟩,⟨(R Z790 u72 72),Z1617,Z2416,Z3690⟩,⟨Z1001,Z1800,(R (R Z2616 u49 49) u59 59),Z4038⟩⟩,⟨⟨⟨Z368,Z4139,Z368,Z368⟩,Z1353,(R (R Z2166 u105 105) u122 122),Z2846⟩,⟨Z596,(R u90 Z1514 90),Z2311,Z3283⟩,⟨Z872,Z1640,Z2458,Z3775⟩,⟨(R Z1053 u69 69),Z1848,Z2651,Z4072⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4155,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1394,(R (R Z2220 u105 105) u123 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨(R u70 Z668 70),Z1543,Z2357,Z3321⟩,⟨Z916,Z1730,Z2486,Z3868⟩,⟨Z1110,Z1892,(R Z2696 u120 120),Z4089⟩⟩,⟨⟨Z510,(R u90 Z1417 90),Z2236,Z3200⟩,⟨(R u71 Z727 71),Z1575,Z2379,Z3512⟩,⟨Z952,Z1773,Z2571,Z4021⟩,⟨(R (R Z1212 u72 72) u120 120),(R u70 Z1950 70),(R Z2747 u125 125),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4126,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R u90 Z1317 90) u122 122),(R (R Z2060 u72 72) u120 120),Z2804⟩,⟨Z566,(R Z1479 u125 125),Z2266,(R Z3262 u123 123)⟩,⟨(R u65 Z824 65),Z1623,Z2421,Z3718⟩,⟨Z1011,Z1828,Z2626,Z4043⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4143 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1371 u123 123),Z2170,(R Z2853 u120 120)⟩,⟨Z613,(R u90 Z1519 90),(R Z2326 u125 125),Z3296⟩,⟨Z878,(R u65 Z1676 65),Z2464,Z3791⟩,⟨Z1057,Z1852,Z2675,Z4076⟩⟩,⟨⟨⟨Z477,Z4159,Z477,Z477⟩,(R u90 Z1404 90),Z2224,Z3096⟩,⟨(R u70 Z676 70),Z1561,Z2361,Z3341⟩,⟨Z929,(R Z1741 u66 66),(R u121 Z2522 121),Z3880⟩,⟨(R u71 Z1146 71),(R Z1902 u69 69),Z2703,Z4094⟩⟩,⟨⟨Z519,Z1426,Z2241,(R (R Z3207 u122 122) u125 125)⟩,⟨Z735,Z1581,Z2385,Z3577⟩,⟨Z976,Z1778,Z2579,Z4025⟩,⟨(R u121 (R u90 Z1246 90) 121),(R u7 Z1971 7),(R Z2752 u125 125),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4130,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u90 Z1321 90) u122 122),Z2117,Z2818⟩,⟨Z574,Z1484,Z2271,Z3267⟩,⟨(R u65 Z832 65),Z1629,Z2427,Z3724⟩,⟨Z1034,Z1835,(R Z2641 u123 123),Z4064⟩⟩,⟨⟨⟨Z421,Z4147,Z421,Z421⟩,Z1375,(R Z2195 u59 59),(R Z2857 u120 120)⟩,⟨Z622,(R u90 Z1525 90),Z2330,Z3306⟩,⟨(R u90 Z886 90),(R Z1687 u105 105),Z2471,Z3830⟩,⟨(R u70 Z1093 70),(R Z1878 u5 5),Z2682,Z4081⟩⟩,⟨⟨⟨Z484,(R (R Z4164 u56 56) u120 120),Z484,Z484⟩,Z1409,Z2228,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z697 7),Z1565,Z2366,Z3382⟩,⟨Z937,(R Z1745 u66 66),(R u121 Z2529 121),Z3884⟩,⟨(R u71 Z1153 71),(R u70 Z1935 70),Z2727,(R (R Z4098 u56 56) u120 120)⟩⟩,⟨⟨(R Z525 u67 67),Z1455,Z2252,(R (R Z3232 u59 59) u61 61)⟩,⟨Z752,Z1585,Z2401,Z3593⟩,⟨Z985,Z1786,(R Z2588 u122 122),Z4029⟩,⟨(R u121 Z1255 121),(R u71 Z1994 71),Z2760,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4119 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 Z1297 90),(R u71 Z2003 71),Z2788⟩,⟨Z551,Z1465,Z2259,Z3245⟩,⟨(R Z786 u72 72),Z1610,Z2413,Z3620⟩,⟨Z995,(R Z1797 u67 67),Z2594,Z4035⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4136 u56 56) u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1347 u59 59),Z2161,Z2843⟩,⟨Z580,Z1511,(R (R Z2299 u41 41) u61 61),Z3276⟩,⟨Z845,Z1637,Z2433,Z3760⟩,⟨Z1045,Z1842,Z2647,Z4069⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4152,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1384,Z2214,(R u58 (R u57 Z2949 57) 58)⟩,⟨(R u70 Z661 70),Z1537,Z2341,Z3317⟩,⟨Z905,Z1724,Z2483,Z3861⟩,⟨(R u70 Z1102 70),Z1886,Z2693,(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨Z504,(R u90 Z1414 90),Z2233,(R Z3182 u61 61)⟩,⟨(R u71 Z721 71),Z1571,Z2372,Z3467⟩,⟨(R Z948 u67 67),Z1754,(R Z2564 u49 49),Z4018⟩,⟨Z1191,(R u70 Z1946 70),Z2736,Z4103⟩⟩⟩,⟨⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R u90 Z1307 90),Z2022,(R Z2801 u120 120)⟩,⟨Z562,(R Z1476 u125 125),Z2263,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z791 u72 72),Z1619,Z2418,Z3707⟩,⟨Z1002,Z1801,(R (R Z2618 u49 49) u59 59),Z4040⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4140,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1360,(R (R Z2167 u105 105) u122 122),Z2847⟩,⟨Z599,Z1516,Z2317,Z3291⟩,⟨(R u90 Z873 90),(R u1 Z1653 1),Z2459,Z3776⟩,⟨(R Z1054 u69 69),Z1849,Z2655,(R (R Z4073 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4156,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1395,(R Z2221 u123 123),Z3052⟩,⟨(R u70 Z670 70),Z1544,Z2358,Z3333⟩,⟨Z925,Z1731,Z2487,Z3874⟩,⟨(R u71 Z1139 71),Z1895,(R Z2698 u120 120),Z4090⟩⟩,⟨⟨Z512,Z1419,Z2237,Z3204⟩,⟨(R u71 Z729 71),Z1576,Z2381,Z3572⟩,⟨Z957,Z1774,Z2573,Z4022⟩,⟨(R (R Z1213 u72 72) u120 120),(R u70 Z1951 70),(R Z2748 u125 125),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4127,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R u90 Z1318 90) u122 122),(R (R Z2061 u72 72) u120 120),(R Z2805 u120 120)⟩,⟨Z568,(R Z1480 u125 125),Z2268,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z826 65),Z1625,Z2422,Z3719⟩,⟨Z1013,Z1829,Z2627,(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4144,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1372 u123 123),(R (R Z2191 u41 41) u59 59),(R Z2854 u120 120)⟩,⟨Z616,(R u90 Z1520 90),(R (R Z2327 u105 105) u125 125),Z3297⟩,⟨(R u90 Z880 90),(R u65 Z1679 65),Z2465,Z3792⟩,⟨(R u70 Z1086 70),Z1860,Z2676,Z4077⟩⟩,⟨⟨⟨Z478,Z4160,Z478,Z478⟩,(R u90 Z1405 90),Z2225,Z3097⟩,⟨(R u70 Z677 70),Z1562,Z2362,Z3372⟩,⟨Z931,(R Z1742 u66 66),(R u121 Z2523 121),Z3881⟩,⟨(R u71 Z1148 71),Z1905,Z2704,Z4095⟩⟩,⟨⟨(R Z521 u67 67),Z1428,Z2242,(R (R Z3209 u122 122) u125 125)⟩,⟨Z739,Z1582,Z2388,Z3578⟩,⟨Z978,Z1780,Z2580,Z4026⟩,⟨(R u121 (R u90 Z1249 90) 121),(R u71 Z1988 71),Z2753,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4131,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,(R Z2139 u41 41),Z2820⟩,⟨Z575,Z1485,Z2274,Z3268⟩,⟨(R u65 Z834 65),Z1631,Z2429,Z3735⟩,⟨Z1035,Z1837,(R Z2642 u123 123),Z4065⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4148,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1380,(R (R Z2196 u41 41) u59 59),(R u121 Z2943 121)⟩,⟨Z625,(R u90 Z1526 90),Z2331,Z3309⟩,⟨(R u90 Z889 90),Z1693,Z2475,Z3854⟩,⟨(R u70 Z1095 70),Z1880,Z2683,Z4082⟩⟩,⟨⟨⟨Z490,Z4165,Z490,Z490⟩,Z1410,Z2229,(R (R Z3101 u122 122) u123 123)⟩,⟨Z709,Z1566,Z2367,Z3384⟩,⟨Z939,Z1746,(R u121 Z2531 121),Z3885⟩,⟨(R u71 Z1155 71),(R u70 Z1938 70),Z2729,Z4099⟩⟩,⟨⟨(R Z526 u67 67),Z1456,Z2253,(R (R Z3233 u59 59) u61 61)⟩,⟨Z758,Z1586,Z2409,Z3614⟩,⟨Z986,Z1789,(R Z2589 u122 122),Z4030⟩,⟨(R u121 Z1257 121),(R u71 Z1997 71),Z2784,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z1298 90),(R u71 Z2004 71),Z2796⟩,⟨Z552,Z1466,Z2260,Z3246⟩,⟨(R Z787 u72 72),Z1612,Z2414,Z3652⟩,⟨Z998,(R Z1798 u67 67),Z2613,Z4036⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4137,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1350,(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨Z590,(R u90 Z1512 90),Z2304,Z3277⟩,⟨Z846,Z1638,Z2435,Z3762⟩,⟨Z1048,Z1846,Z2649,Z4070⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4153,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1385,(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨(R u70 Z664 70),Z1538,Z2343,Z3319⟩,⟨Z907,Z1725,Z2484,Z3863⟩,⟨(R u70 Z1103 70),Z1889,(R Z2694 u120 120),Z4087⟩⟩,⟨⟨Z506,(R u90 Z1415 90),Z2234,Z3198⟩,⟨(R u71 Z723 71),Z1572,Z2374,Z3486⟩,⟨(R Z950 u67 67),Z1760,Z2568,Z4019⟩,⟨Z1194,(R u70 Z1947 70),Z2739,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4124,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u90 Z1309 90),(R (R Z2034 u8 8) u56 56),(R Z2802 u120 120)⟩,⟨Z563,(R Z1477 u125 125),Z2264,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z814 u25 25) u49 49),Z1620,Z2419,Z3710⟩,⟨Z1003,Z1823,Z2623,Z4041⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4141,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1365,(R (R Z2168 u105 105) u122 122),Z2849⟩,⟨Z610,Z1517,(R (R Z2323 u105 105) u125 125),Z3293⟩,⟨Z875,(R u65 Z1670 65),Z2460,Z3787⟩,⟨(R Z1055 u69 69),Z1850,Z2657,Z4074⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4157,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u90 Z1402 90),(R (R Z2222 u105 105) u123 123),(R Z3077 u59 59)⟩,⟨(R u70 Z673 70),Z1547,Z2359,Z3335⟩,⟨Z926,Z1733,(R u121 Z2516 121),Z3875⟩,⟨(R u71 Z1142 71),(R Z1900 u69 69),(R Z2699 u120 120),Z4091⟩⟩,⟨⟨Z513,Z1420,Z2239,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1578,Z2382,Z3574⟩,⟨Z958,Z1775,Z2574,Z4023⟩,⟨(R (R Z1214 u72 72) u120 120),Z1952,(R Z2750 u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4128 u56 56) u120 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R u90 Z1319 90) u122 122),(R (R Z2062 u72 72) u120 120),Z2806⟩,⟨Z569,Z1481,Z2269,Z3264⟩,⟨(R u65 Z828 65),Z1626,Z2424,Z3721⟩,⟨Z1022,Z1831,Z2630,Z4046⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4145,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1373 u123 123),(R (R Z2193 u41 41) u59 59),(R Z2855 u120 120)⟩,⟨Z618,Z1522,(R (R Z2328 u105 105) u125 125),Z3302⟩,⟨(R u90 Z882 90),(R u65 Z1682 65),Z2467,Z3803⟩,⟨(R u70 Z1089 70),Z1869,Z2677,Z4079⟩⟩,⟨⟨⟨Z480,(R (R Z4162 u56 56) u120 120),Z480,Z480⟩,Z1406,Z2226,Z3098⟩,⟨(R u70 Z679 70),Z1563,Z2363,Z3373⟩,⟨Z933,(R Z1743 u66 66),(R u121 Z2525 121),Z3882⟩,⟨(R u71 Z1150 71),(R u6 Z1909 6),(R (R Z2721 u49 49) u61 61),Z4096⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z1450 u25 25) u61 61),Z2250,(R Z3210 u122 122)⟩,⟨Z746,Z1583,Z2392,Z3579⟩,⟨Z981,Z1783,Z2583,Z4027⟩,⟨(R u121 (R u90 Z1251 90) 121),(R u71 Z1991 71),Z2758,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4132,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1344 u25 25) u59 59),Z2154,Z2821⟩,⟨Z577,(R u90 Z1508 90),Z2275,Z3270⟩,⟨(R u65 Z835 65),Z1634,Z2430,Z3737⟩,⟨Z1039,Z1839,(R Z2644 u123 123),Z4066⟩⟩,⟨⟨⟨Z451,(R (R Z4149 u56 56) u120 120),Z451,Z451⟩,Z1381,Z2201,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z627 u69 69),Z1531,Z2332,(R Z3314 u120 120)⟩,⟨(R Z894 u66 66),Z1707,Z2477,Z3858⟩,⟨(R u70 Z1097 70),Z1881,Z2687,Z4083⟩⟩,⟨⟨⟨Z493,Z4166,Z493,Z493⟩,Z1411,Z2230,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u71 Z714 71),Z1567,Z2368,Z3432⟩,⟨Z942,Z1748,(R u121 Z2532 121),Z3886⟩,⟨(R u71 Z1156 71),(R u70 Z1940 70),Z2730,Z4100⟩⟩,⟨⟨Z527,Z1457,Z2255,(R (R Z3234 u59 59) u61 61)⟩,⟨Z768,Z1587,Z2410,Z3615⟩,⟨Z987,(R Z1794 u67 67),(R Z2591 u122 122),Z4031⟩,⟨(R u121 Z1258 121),(R u71 Z1999 71),Z2785,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z1301 90),Z2005,Z2797⟩,⟨Z553,Z1468,Z2261,Z3247⟩,⟨(R Z789 u72 72),Z1614,Z2415,Z3663⟩,⟨Z999,Z1799,(R (R Z2615 u49 49) u59 59),Z4037⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4138,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1351,(R Z2165 u105 105),Z2845⟩,⟨Z593,(R u90 Z1513 90),Z2306,Z3280⟩,⟨Z858,Z1639,Z2456,Z3763⟩,⟨(R Z1051 u69 69),Z1847,Z2650,Z4071⟩⟩,⟨⟨⟨Z460,(R (R Z4154 u56 56) u120 120),Z460,Z460⟩,Z1392,(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u70 Z667 70),Z1541,Z2356,Z3320⟩,⟨Z913,Z1727,Z2485,Z3866⟩,⟨Z1105,Z1890,(R Z2695 u120 120),Z4088⟩⟩,⟨⟨Z507,(R u90 Z1416 90),Z2235,Z3199⟩,⟨(R u71 Z726 71),Z1573,Z2377,Z3510⟩,⟨Z951,Z1763,Z2570,Z4020⟩,⟨Z1200,(R u70 Z1949 70),Z2745,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4125,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u90 Z1312 90),Z2042,(R Z2803 u120 120)⟩,⟨Z565,(R Z1478 u125 125),Z2265,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z821 65),Z1622,Z2420,Z3716⟩,⟨Z1004,Z1827,Z2624,Z4042⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4142,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1370 u123 123),(R Z2169 u122 122),Z2850⟩,⟨Z612,(R u90 Z1518 90),(R (R Z2325 u105 105) u125 125),Z3294⟩,⟨(R u90 Z876 90),(R u65 Z1673 65),Z2462,Z3789⟩,⟨(R Z1056 u69 69),Z1851,Z2663,Z4075⟩⟩,⟨⟨⟨Z474,(R (R Z4158 u56 56) u120 120),Z474,Z474⟩,(R u90 Z1403 90),Z2223,Z3095⟩,⟨(R u70 Z674 70),Z1553,Z2360,Z3339⟩,⟨Z928,Z1736,(R u121 Z2519 121),Z3879⟩,⟨(R u71 Z1144 71),(R Z1901 u69 69),Z2700,Z4092⟩⟩,⟨⟨Z516,Z1421,Z2240,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1579,Z2383,Z3575⟩,⟨Z975,Z1777,Z2577,Z4024⟩,⟨(R (R Z1215 u72 72) u120 120),(R u7 Z1962 7),(R Z2751 u125 125),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4129,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u90 Z1320 90) u122 122),(R (R Z2063 u72 72) u120 120),Z2817⟩,⟨Z571,Z1483,Z2270,Z3265⟩,⟨(R u65 Z830 65),Z1628,Z2425,Z3722⟩,⟨Z1032,Z1833,Z2639,Z4063⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4146,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1374 u123 123),(R (R Z2194 u41 41) u59 59),(R Z2856 u120 120)⟩,⟨Z619,Z1523,Z2329,Z3303⟩,⟨Z884,(R u65 Z1685 65),Z2469,Z3806⟩,⟨(R u70 Z1091 70),(R Z1875 u5 5),Z2681,Z4080⟩⟩,⟨⟨⟨Z481,(R (R Z4163 u56 56) u120 120),Z481,Z481⟩,Z1408,Z2227,(R (R Z3099 u122 122) u123 123)⟩,⟨Z682,Z1564,Z2365,Z3375⟩,⟨Z935,(R Z1744 u66 66),(R u121 Z2528 121),Z3883⟩,⟨(R u71 Z1152 71),(R u6 Z1914 6),(R Z2724 u61 61),Z4097⟩⟩,⟨⟨(R Z524 u67 67),(R (R Z1451 u25 25) u61 61),Z2251,Z3211⟩,⟨Z749,Z1584,Z2394,Z3591⟩,⟨Z984,Z1784,Z2586,(R (R Z4028 u56 56) u120 120)⟩,⟨(R u121 (R u90 Z1252 90) 121),(R u71 Z1993 71),Z2759,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4133,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1345 u25 25) u59 59),Z2156,Z2823⟩,⟨Z578,Z1509,Z2276,Z3271⟩,⟨(R u65 Z837 65),Z1635,Z2431,Z3758⟩,⟨Z1041,Z1840,(R Z2645 u123 123),Z4067⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4150,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1382,Z2203,(R u58 (R u57 Z2947 57) 58)⟩,⟨(R Z628 u69 69),Z1534,Z2333,(R Z3315 u120 120)⟩,⟨Z898,Z1721,Z2478,Z3859⟩,⟨(R u70 Z1099 70),Z1883,Z2688,Z4084⟩⟩,⟨⟨⟨Z501,Z4167,Z501,Z501⟩,(R u90 Z1412 90),Z2231,(R Z3104 u122 122)⟩,⟨(R u71 Z717 71),Z1569,Z2369,Z3434⟩,⟨(R Z945 u67 67),Z1749,Z2537,Z4015⟩,⟨Z1158,(R u70 Z1941 70),Z2732,Z4101⟩⟩,⟨⟨Z548,Z1460,Z2257,(R Z3236 u59 59)⟩,⟨Z775,Z1602,Z2411,Z3616⟩,⟨Z990,(R Z1795 u67 67),(R Z2592 u122 122),Z4033⟩,⟨(R u121 Z1260 121),(R u71 Z2000 71),Z2786,Z4117⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
