import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980517057) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 14630920282) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 117659958689846) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 62129454227529)) (node (node (lf 119307280507029) (lf 3539297) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136297) (lf 126458467762266) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192781) (lf 139104127639757)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 9150593986187843240088) (lf 2040021))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377215173) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 136354743648356) (lf 106115288719529) (lf 106115288719529)) (lf 186923151433796) (lf 62129856897071)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 53332555817045) (lf 2040025))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 100066832859176) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 7822230220957683957892) (lf 3375433) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 136352327729216) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 13355938164705535279146)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (lf 188022797295638) (lf 140203907735727)) (node (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 139103053766861) (lf 876603))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 109963242962996) (lf 11611234469) (lf 11611234469)) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 118209782161559) (lf 3359063) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (lf 7449731143) (lf 59930565189709)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 123709622509769) (lf 62129722499121)) (node (node (lf 56628540137507) (lf 11275477032) (lf 56628540137507) (lf 56628540137507)) (lf 12953575613) (lf 53332690001999) (lf 17114587327)))) (node (node (node (node (lf 1204357) (lf 16711950529) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 15302008932) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524816023605) (lf 138553095848026) (lf 66524816023605) (lf 66524816023605)) (lf 114912858317001) (lf 132507057823917)) (node (node (lf 53330676293663) (lf 16912449541) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 6376104027) (lf 2072757))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172895966150788) (lf 15101321437)) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 136351925076026) (lf 106114751783081) (lf 106114751783081)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614297257) (lf 131956831289446) (lf 136901614297257) (lf 136901614297257)) (lf 14832836821) (lf 61030076833839)) (node (node (lf 11208532131) (lf 12885426183) (lf 11208532131) (lf 11208532131)) (lf 106115691405495) (lf 51133398294557) (lf 16712016089))) (node (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053937981860438178) (lf 116559507521576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 47830433718291) (lf 3490121) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674136010772) (lf 119860189937736) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 125906229469349) (lf 15704580202) (lf 125906229469349) (lf 125906229469349)) (lf 7084410014100092207262) (lf 139103322218653) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3309863) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 123157382692916) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 1908841)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352037526) (lf 138552693194836) (lf 101167352037526) (lf 101167352037526)) (lf 14966989007) (lf 62129722662957)) (node (node (lf 4228112411) (lf 12483338298) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 119311441666201) (lf 13577312605488242360368)) (node (node (lf 100616656707747) (lf 12215001142) (lf 100616656707747) (lf 100616656707747)) (lf 12953559225) (lf 69825498701855) (lf 17114833121)))) (node (node (node (node (lf 1335431) (lf 1144052860462039232) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 15704662122) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 8265145767599913156766)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 3408231) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 128657893703776) (lf 35737953443865) (lf 35737953443865)) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 123705863954585) (lf 1105937) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 121510733373595) (lf 1135043460841767092))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 10994736881380318609451) (lf 125354526933016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (lf 1053962173398212802) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3506545) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973658265) (lf 131957099724906) (lf 101716973658265) (lf 101716973658265)) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 105181121531399715726917660) (lf 1040509))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 128654135607336) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 1612345848116068390)) (node (node (lf 47832446984211) (lf 3178833) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148056213) (lf 131954818023496) (lf 12148056213) (lf 12148056213)) (lf 15906480325) (lf 129758144315562)) (node (node (lf 10537361557) (lf 3539327) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 122060287959190) (lf 9372026984762366017742)) (node (node (lf 8412526040113556504708) (lf 16644104312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 9298167940976811278492) (lf 16980484317))) (node (node (node (lf 647185) (lf 3457321) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 57731273498665)) (node (node (lf 7896026205551422750854) (lf 3342685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 125358687682646) (lf 35737953558581) (lf 35737953558581)) (lf 16040714443) (lf 110016824868412175078228012)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 123709622493337) (lf 16175177961)) (node (node (lf 127005875314855) (lf 12886089792) (lf 127005875314855) (lf 127005875314855)) (lf 12953526433) (lf 123710025195735) (lf 17114800321)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 16644186232) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 3539303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906933904) (lf 69826572574827)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 999920078253801626) (lf 991288))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 99516339658901) (lf 3457347) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614182553) (lf 136355548954736) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 140203907735783)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 123709890977949) (lf 1040491))) (node (node (node (lf 9887797121271134814212) (lf 3424537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 8486466157489772093574) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 3424597) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396149973103861782) (lf 117661971955796) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436465223) (lf 68727060930667)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 123709622509781) (lf 9372026984762097385646)) (node (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568176) (lf 53332690034775) (lf 8523604031))) (node (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 10330428900450345598984) (lf 3440993) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 138552827412566) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 123709622395033) (lf 16175145137)) (node (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 123710025162959) (lf 16980582641))))) (node (node (node (node (node (lf 548883) (lf 16980385985) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 15033171985) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (lf 128107668971721) (lf 62129454227497)) (node (node (lf 88520954929289) (lf 3375461) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279136281) (lf 128657491050586) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 9150593986187843141784) (lf 2039989))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7822338331541218279556) (lf 1585320401457250336)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 126456320278586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288719513) (lf 138553766936676) (lf 106115288719513) (lf 106115288719513)) (lf 186923151433748) (lf 69826572574799)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 68725987057755) (lf 2039993))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 127007083520195) (lf 15369543845)) (node (node (lf 7822230220957885309060) (lf 3408201) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387141674337476644) (lf 138551351017536) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 13758980293) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3441021) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455803985946) (lf 139654889193596) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 188022327394326) (lf 140203773485287)) (node (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 139103053766813) (lf 745531))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 127558852591782)) (node (node (lf 100615985488019) (lf 3408215) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 128657088397396) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 59930565189677)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 136904298930391) (lf 13577312605488510992464)) (node (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 12953575609) (lf 69825498701911) (lf 140203706269886)))) (node (node (node (node (lf 1335429) (lf 16175079617) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 15435874321) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 66528037642313)) (node (node (lf 119309428007063) (lf 3506533) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 139652607492186) (lf 31339638497305) (lf 31339638497305)) (lf 123709085573321) (lf 9298240007368016167116)) (node (node (lf 53330676293661) (lf 16912523388) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 12765570287955624935450) (lf 1876181))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 15101304993)) (node (node (lf 46732801122323) (lf 3473729) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 14564368581) (lf 69826438291535)) (node (node (lf 11476967587) (lf 12886007872) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 53332555767885) (lf 16712016057))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578930204834) (lf 119858042454056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393151171) (lf 1612349146718330950)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608667668) (lf 125357748158536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 130857723322570)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 9298167940976811344076) (lf 2072813))) (node (node (node (lf 918828892453732484) (lf 3375401) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 125356405981236) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 62129454243941)) (node (node (lf 6715326495144419672198) (lf 3539287) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552431766) (lf 139652204838996) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 4228112407) (lf 12885991488) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 136903762043033) (lf 13577312604388730732592)) (node (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 52232909938719) (lf 17114833089)))) (node (node (node (node (lf 1597575) (lf 1144052859925168320) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 16107044881) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 9371954918371161129118)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 132506789404901)) (node (node (lf 119307280490633) (lf 3424615) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023593) (lf 131956428636256) (lf 66524816023593) (lf 66524816023593)) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 122610245001371) (lf 2039929))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 126454038577176) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 1603340847951945796)) (node (node (lf 99516071190675) (lf 3359043) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (lf 5167996997) (lf 132506789159081)) (node (node (lf 102815008776339) (lf 3539313) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288604825) (lf 136355146301546) (lf 106115288604825) (lf 106115288604825)) (lf 14832803989) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 123709890978005) (lf 1024107))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 3288703013) (lf 131952670539816) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 1612349146650951718)) (node (node (lf 47832447049751) (lf 3342673) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163456660) (lf 136352864600136) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 130857655943338)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 118761685827734) (lf 9372026984762366017710)) (node (node (lf 8412526040113757855876) (lf 16912449543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260913) (lf 9298154428528259072156) (lf 16980484285))) (node (node (node (lf 9961593105864873607174) (lf 3506473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 66528037642343)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 132507057873125)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 119311307448473) (lf 16175177937)) (node (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 12953460897) (lf 123710025195727) (lf 17114734817)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521225897) (lf 16912449553) (lf 128105521225897) (lf 128105521225897)) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 1204243) (lf 3473723) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 117660227125306) (lf 62126769446959) (lf 62126769446959)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 7969822186296669536392) (lf 3391851) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974313) (lf 126459138850916) (lf 101717107974313) (lf 101717107974313)) (lf 8855446076609772716176) (lf 62129856929839)) (node (node (lf 8265006124671624773776) (lf 11275395112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 120960977551514) (lf 8121024568))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 56630687948871) (lf 15906709733)) (node (node (lf 117108525703317) (lf 3490115) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 126456722931776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405433594024) (lf 138554572243056) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 95119098552483) (lf 15033171975) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 121510733455565) (lf 1040475))) (node (node (node (lf 1286289) (lf 3473689) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 118207768879251) (lf 3473749) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396146674501730326) (lf 119860995244116) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5302214727) (lf 62129722712141)) (node (node (lf 14832378013) (lf 1089553) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 119311441764553) (lf 1974385)) (node (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779568160) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 1302663) (lf 3309867) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 10330428900450345582600) (lf 3473761) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 139652339056726) (lf 35737953558553) (lf 35737953558553)) (lf 1712209) (lf 139104127639781)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 136904298930329) (lf 8892402629997261095088)) (node (node (lf 6715398561535624495238) (lf 14362001425) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 140202833862871) (lf 16980582625))))) (node (node (node (node (node (lf 548899) (lf 16712081633) (lf 548899) (lf 548899)) (node (lf 89462576903014139050622984) (lf 15033573472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 140202699612375)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 123157516910646) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 66527500738633)) (node (node (lf 101715631349911) (lf 3391845) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953542185) (lf 131956025983066) (lf 35737953542185) (lf 35737953542185)) (lf 101553310987325458780586000) (lf 139104396091621)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 9150593986187708924056) (lf 2072805))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412634141899923931268) (lf 1585320401323032608)) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 128655343566906) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136902151184567) (lf 139653278580836) (lf 136902151184567) (lf 136902151184567)) (lf 186922681532436) (lf 69826572574767)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 51133398294605) (lf 16712016089))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 105564391079976) (lf 129205167022243) (lf 129205167022243)) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476628) (lf 139650862661696) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738507) (lf 131407546245291)) (node (node (lf 4093911069) (lf 3473789) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 1540282755446259734) (lf 131407411994831)) (node (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 139103322218709) (lf 13946306041454304903226))) (node (node (node (lf 1417373) (lf 3391779) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077023240) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465954168998) (lf 131955623329876) (lf 104465954168998) (lf 104465954168998)) (lf 14027448523) (lf 68727060930661)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 123709622509721) (lf 13577312605488510992432)) (node (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953575601) (lf 53332690001951) (lf 17114833145)))) (node (node (node (node (lf 1597573) (lf 1144052860462170336) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 15436226662) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 140202699579599)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 66528037642281)) (node (node (lf 88520954912905) (lf 3539301) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119913) (lf 125359358771296) (lf 66524279119913) (lf 66524279119913)) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 53330676293657) (lf 17046683653) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697948) (lf 122610379350219) (lf 1876149))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 117657945423896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 139650460008506) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 14564368533) (lf 69826438291503)) (node (node (lf 11476983971) (lf 13422362631) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 68725987057749) (lf 16711884985))) (node (node (node (lf 7379454313395251101828) (lf 3391763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064422562) (lf 125355600674856) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 1612349146718330918)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 126457259802696) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 130857723322538)) (node (node (lf 6241624093) (lf 3441023) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588483047582) (lf 8265136760400524181660) (lf 2072797))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 66527500755045)) (node (node (lf 7895918115861830975622) (lf 3359067) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465886920854) (lf 119861129461846) (lf 104465886920854) (lf 104465886920854)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 95509714830349899919622172) (lf 123709622493385) (lf 16175194345)) (node (node (lf 100617059377319) (lf 12483436602) (lf 100617059377319) (lf 100617059377319)) (lf 12953559217) (lf 69825364418639) (lf 17114800369)))) (node (node (node (node (lf 1335443) (lf 1144050660901912768) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 16107315312) (lf 101716168335497) (lf 101716168335497)) (lf 117111478853827) (lf 9371954918370892693662)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 123705863938201) (lf 10200743943) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244535) (lf 122060556427466) (lf 991336))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 1603340847951945764)) (node (node (lf 117108257235091) (lf 3391811) (lf 117108257235091) (lf 117108257235091)) (node (lf 7084346957107568115856) (lf 119859653066816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448837) (lf 136904835670185)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184553) (lf 138554169589866) (lf 136902151184553) (lf 136902151184553)) (lf 14295802005) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 123709890977997) (lf 1024091))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 136350717116456) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 131407277777095)) (node (node (lf 84022336846697872777953286) (lf 3375445) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 14832345243) (lf 1089543) (lf 14832345243) (lf 14832345243)) (lf 104466155389082) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 35738356228145) (lf 9298167940976408625308) (lf 16980353213))) (node (node (node (lf 1302673) (lf 3522857) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 10330428900450345598996) (lf 3375457) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 128657222615126) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 139104396091627)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 136903762026649) (lf 16175177905)) (node (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 140202833862875) (lf 17114734785)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 16912621692) (lf 128104984289417) (lf 128104984289417)) (lf 117111747322053) (lf 53332555735073)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 7969822190145161576584) (lf 3506539) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974297) (lf 128658162139236) (lf 101717107974297) (lf 101717107974297)) (lf 1744981) (lf 69826572574823)) (node (node (lf 8265006124671624741008) (lf 12080021511) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 122060489179290) (lf 8121024568))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 98531217785703672605851654) (lf 130307766132933)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827363070096) (lf 128655746220096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315497029) (lf 9150666052578913616040)) (node (node (lf 981871590655615122) (lf 3277179) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405433594008) (lf 139654083887216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 188022797295686) (lf 132507192058031)) (node (node (lf 99517145063587) (lf 15033491552) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 139103053766869) (lf 1040443))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 130857454854342)) (node (node (lf 100615985504407) (lf 3490133) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396149973036613654) (lf 123159530176596) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6375989323) (lf 62129722712109)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 136903762043093) (lf 62129856946257)) (node (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 69825498701915) (lf 17114718431))) (node (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 109963377180726) (lf 4228243495) (lf 4228243495)) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023607) (lf 123159932829786) (lf 66524816023607) (lf 66524816023607)) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 136903761928345) (lf 2072825)) (node (node (lf 8486285992611741450374) (lf 14362484822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1450199766641705027) (lf 123710025162911) (lf 16980582593))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16712081601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 15301640209) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 66527500738601)) (node (node (lf 119307817394327) (lf 3424613) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737953542169) (lf 136354072559706) (lf 35737953542169) (lf 35737953542169)) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 53328528793625) (lf 16644087928) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 1794139) (lf 2072789))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670170696942895236) (lf 123710025212121)) (node (node (lf 84672462880915) (lf 3408193) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 10404369013426501156891) (lf 3375473) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101717107875993) (lf 128658296356966) (lf 101717107875993) (lf 101717107875993)) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 1306066984232058915) (lf 12483354682) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96114251527134608856825886) (lf 68725718605909) (lf 16711884985))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 1892455)) (node (node (lf 30238247673875) (lf 3457353) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387139475112755220) (lf 116561655005256) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480331) (lf 130307900137643)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 103916399583387) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 139103322218701) (lf 2072701))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077006856) (lf 130857387475110)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168982) (lf 136353669906516) (lf 104465954168982) (lf 104465954168982)) (lf 14027448519) (lf 62129722662989)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 68723839311917) (lf 136903762043081) (lf 111225344864161882050265136)) (node (node (lf 96218610196643) (lf 12214255633) (lf 96218610196643) (lf 96218610196643)) (lf 12953575585) (lf 69825498701903) (lf 17114833137)))) (node (node (node (node (lf 1204359) (lf 1144052860462170304) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 140202699579551)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 62129453998121)) (node (node (lf 119307817394325) (lf 3359079) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279119897) (lf 126458870415456) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 122610379350171) (lf 1745077))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 1876069)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833321) (lf 109964048269376) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703129) (lf 139653412798566) (lf 106115288703129) (lf 106115288703129)) (lf 14832804037) (lf 110621361574202983892762670)) (node (node (lf 93469629776035) (lf 13422878792) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117051) (lf 53332555767837) (lf 136904835801273))) (node (node (node (lf 237585) (lf 3522835) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 13208364209916567142438)) (node (node (lf 47832447000599) (lf 3342667) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 128656283091016) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 3473791) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 8412526037914533249156) (lf 16643981319) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371806279240076607646) (lf 9298167940976811344028) (lf 2072765))) (node (node (node (lf 385041) (lf 3424553) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 128654940913716) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 7896026205551489900678) (lf 3440987) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 110016824881924623630434348)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 136904298930389) (lf 16175194321)) (node (node (lf 127005338443943) (lf 12885426193) (lf 127005338443943) (lf 127005338443943)) (lf 12953559201) (lf 69825364418591) (lf 17114800353)))) (node (node (node (node (lf 1597587) (lf 1135043461647171776) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 16643981329) (lf 128105521160359) (lf 128105521160359)) (lf 125907571876035) (lf 1843297)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519692063703115) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 3506535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279021593) (lf 138553498501216) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 123708011454617) (lf 10201653272) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 122060556427418) (lf 8121024568))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 1603338648727093284)) (node (node (lf 117108525670547) (lf 3424579) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 123158187999296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 139103322218715) (lf 1024059))) (node (node (node (lf 630829) (lf 3408153) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (lf 8486466154191170060422) (lf 131407277777063)) (node (node (lf 87421443301523) (lf 3391829) (lf 87421443301523) (lf 87421443301523)) (node (lf 1396149973103861798) (lf 139651399532616) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1695823) (lf 62129722712165)) (node (node (lf 10805813397) (lf 1106053) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 30239321546787) (lf 17046683655) (lf 30239321546787) (lf 30239321546787)) (lf 96716463925156082222497824) (lf 1826911) (lf 2089087))) (node (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 62129454243881)) (node (node (lf 10330428896601853558792) (lf 3408225) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 132507057873101)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 136904298930377) (lf 16175145169)) (node (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 123710025195679) (lf 17114603713)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 1585320401457348688)) (node (node (lf 1234000593027235859) (lf 3277117) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614297269) (lf 131956697071716) (lf 136901614297269) (lf 136901614297269)) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 1810525) (lf 2040041))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 15638241477)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 1925227)) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 138555109113976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1540282755446259734) (lf 140203907735759)) (node (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 121510733455517) (lf 876635))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 105565196386356) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 130857454854310)) (node (node (lf 118208171548823) (lf 3539285) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (lf 6375989319) (lf 68726792478821)) (node (node (lf 14832345237) (lf 10201636888) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 119311441764505) (lf 62129856946225)) (node (node (lf 56628003266595) (lf 11274616849) (lf 56628003266595) (lf 56628003266595)) (lf 11806208974138999439392) (lf 53332690034719) (lf 17114718399))) (node (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 66528037642341)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 125358956118106) (lf 31339772715033) (lf 31339772715033)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 9150593986187843240136) (lf 2040037)) (node (node (lf 8486322024707362447494) (lf 14630469649) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13356277955) (lf 140202833862863) (lf 16980517089))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1a62fc73d18bb07d432f4c5b86420b9262cc4cf0845315e267842898a7314c62b8a470d062b2a62bc68f0d022932629cc53163d3156185804101f5314e568868914a531466288acd0d12293a628c66f0ce2291a627c55108de155a5cac5c31729313619981970239312e223865c98931a7432f4c4786121e62622c2270512197a621c1bd1883079c11248c7925e231a61fc6790f2930f60ea8666987710b43334c3983aa0b5a61bc27907b930d60ea865e986720b4470853c9863252c4814bcb979614f2472c93711c930be5cb853c985b252c47048258a062364412861e98570a8410648a19786240a423c84712462282425c4370c95208e03988231095302e605852691af235c4a088f6985318842eb8550984f20944624c2582720d52383c70700d521d6415887498471bcc3bd486f926e21ba2f3c5e70fb530861da8bea96c72d8c4414c1f96c6236260ec71d0c95306e38e866b0c9930661d482e6982f07c432f4c15877e0d3a609c4490cb930464a488f4981f220442b4c0d8522021a605c8d90c4a209641288f898132204453489d913a0db2440c9411101301e2f88550980b230c482c9411209217647f885c98071c9c3294c019116252c4524861927221825ffc18107992ff6302859697f70dd41a74bf98dca19ac31a4bf785ce0fa41a74bf586f60d3a5f9cbad0c9921c6413887097e3180c254859c927f250449f4021804a00842924bef970621fa5f6c3af16e92fae18c82e697d315642fd855097cf12ac2ce4be58b66165a444c82b11112f8e1598226870f0e1c0354be1928222041634bdf86360ba2414c82911b92f762928909921224bc46d4bdb858e2f6646e8bd791fe221a5eac8c317a7250446b4bd18c6e2f3e5d388849293252c4a44bcd8c0a155a433c93510cd225e4168896919320a446444e3887614f4271864a9797239449b894c917f24d445f4bc9885a192a5e3c31f05d12f1643f8bc39296243a5e0c40f0c6d2efe2ae855096e713d45b94bbd8e9e13d40434bbb848a1b4a5bfc7310da52dce14a808696232dfc58887b916321ecc5b94bb9898e166a5dbc2f10cd60a840ee81b70c9a081c487894b10d52ed611a83509767034c0688b68976322445d6c92f12292e461a4859c96ff2dfc5d88b18971f0f0c30787e296ff2eb458b8b8f16fe090c122823d140a26f44ba87bb17222bf425584a90946006c043806b0272170c5d74bb1975a2dce5b98b16975b2e3c5bf8243048a08f450289bd12ea1ec43da8b1915fa12ac25484a30036021c0358bad02720f0c0b0834e975f0d3c0c08596975b2e3c5bf8243048a28144de89750f621ed458c8afd09562e8400d8bab8272165a5d4c3ad069d2e9e4138908974b033c16c4ba3881e14825cfc5410a462e5e5cf88e0971f2dfc121823d140a26f44ba8b97171e2c643d887bb162e2bf409b8131010e2dec03586cb0b8213dc2ca4b8f972e2dfc121823d140a26f44ba8b73162e1ed457e813702622e845c7806b0b2a2e6626986ca972f26f45028b99172e167457e87bb16321ed458b834f07862e3c3e586ca972f2dfc121823d172e2bf43dd8b190fc22e641a74b97940a26f44ba859b17422c643d88b17172e170c0354b9996fe090c50289bd068e2e6458c87cf162e1ed457e859d1743182c3048086973f20b446a4b85800e06e45c24b9996fe0d1c11e8a0512ea1ec43dd8b1715fa0dfc0358b978b82166a5cac5c100d52dfe5bf8353137a28145ca8b1917322e3c36986cd16fe25d45cb8b170f6a2bf4254808717370f041aa4b99972a2c645bf83c306a92e5e1bf8b7a972b2dfc50289750f622c5c5ca835317231ec458b837f17212e563688b7b06fe0d4a5bfca05137a25d45ca815316fe04dc5c68b8f16321ec45c88b1716f61b425c6c6cd0da609c4263806a96ff2e540a98a0512ea2bf45bf87b517192e565028975172e04e40968afd069a1ed45ca8b1716f61b325cbca05137a25d45cc813702620d345ca86cd0da62dec2548b17010e1ec45cb4b9997322c5457e87bb0f6a2c6458b834d172a0efc1d786cd150a2adc37a86fb05fa2c4c5ac8b0c973325d44de8a05069a05e45ca86cd0da6131c5cc801b173604c4254806b010e09bc5cec291035d2e6e57e87bb0f6a2c643f28b16973328144de84ab094e2bf404387bb172f0f0458c4b9582f228144de8975052a021c3a484f116321b443d887bb162e2bf40988b7a96ff2bf43da8b170f762c641ba837b156e29a436687330e862c4c5878b7f17270c245ae4b91940a25d43d887bb162e2bf41be84a300d52e3e3a58749010d210e421883780b2207e40f8836971b2dec58b4b8b8e2e193240cc819000d2e2625586d0970f001c5c2c059103224e441a4b839296222a5c0c26506992dfe3f28b1496fb243c3254b7b8e061c040354b7989522dde304859496eb0dbc1a74b738f1229a43be8b150fd61e641848ab696e310fc5b7c4a508092db62788b6b8f9a16525b4c1e103c62d9e0038073103a24ec4214b65908601ca5b1c82512852d8620086ca96bf03842a94b5d8ce61e5a5adc1f10cc52d6633f879696af0bf43cc4b558ce61e525a9ca6d0ce629c25a8c30914f52d3e53d831314812d36570867315c92d2e5a48a7b0612296a5a4c2f705fa297a5a3cb4516422cac3358b38968b2d1458d8673163d2d16336867f1651) (ReplayFast.packedGroup 6 0x34ee2eb85409a73178c2a0470d90021c263d88ae882a70d541a6815317191c1e38487068e171c2c034870c9a6f1ff43f88d3595d234ce3d88aea9a6307c41724913926e244c3264d2f8d0632d2387c1f705d9172603380650e1d171e2e385c900d513662f0862309b214f21f0c3e907c20b92696c5030e2e19d436c87629a570ecc06e82e69a530be4693c39505ad303601d8c0c9a4b06dc690888a9a472744043484192722102690cbcf0585347e20084ae9143192c45086329a3b176467e4d1b8e72285264ec7e3075e205a2e6cc9d0b9a34663ca8a18993b346451087cd1412173450c805b00be19fc50a87f30baa14bc2948c9c9a331f3465d4d17836a0d841614d158a42242431b4d13877e0bb2688c7e51441343e335840f08be2f565ea85209a1b0a843b54d078cd618ca2e6c05b00be17343be8d069847026404b8731184517362e685b71a12287246cc93711b1241e49b8906980b30143194859926e2162685c7f113e134263f78ce49a0f1e042ea4b9f8ce22e7a462c9371189225645888949937005c0528c9a9a0b1b946364d03881e149a65cc33307e9189e052834e8ba7140c0c686248b9b016c02f8a010c4e17342e987e91971189e3c386269a0306dc1634cff886e33f629e864b19f72eb44734cf98132025c36a86df0ef61cc450846278c4e280267bc7150d9533d6497892c99e710dc678c50308bd2f5e66b8ceb0a79237646e8bd7058933be06782fb196e0e7c66382d899d30b645d982d6908b21140394cb98f76288263ac31718ea278247ec8ff11f9328e00b8139193527b636b86348c4f1ed450e432f8c4e0cbc48ac7811431209e06285448c53239c309c827122a19422e8cceb0c4117163f88a18865f171450a85d113e20cbc4ee809701261e643ca8303062e19a433989e90c262782197c6290ba227c42e28a150c4e025404980bd065e047c2b98ce88c5327942e889f10b8a285404b80930f320bdc18689e913c21e5433486730c27318c50645d18ba2311c4f245d18ba2171450a862719c232f43cc89f513ba15cc17e8315194627a44ee80d9017a32e22e2c5c50c261744313807900ea18a43f087f50c22163c50e805d00b61e3c1c8834f0f6e27b2676c6690f2933ae61688f48b8b1744313807900ea16f42e2861099d333844fa49279296249a673c7590d9533963d88a208ba31744309ca210c2632ee3d88a1c993b026404986690d0a32ea309c62700f201d42de85c50c2517ee35189e08ba3189c2fd805b00be18143c385d098631c5c325488b836e18d2416cc311115189e02f805b0c4e20b42fd86050b9920b6416805f00b618a42e6858d19ca285464e8ce70dea1db43654ce7812e024c6738731141a1fe44008a1913e21e543cc8c950cf60bbc1848a0913c227940e4822899cf026404b87d10ef533964168785105a1df450c8a0919c719fc3ca4ce18d161e5266fc099012611243508567091933760c6862099b702b41634cd983ba193266bc5030c3d223e49b888e99ab2534669c937122533460db82c3179e2f02667c0e106460472666c0e1023920b6313805f00b617542f885d28c4f01e403a8ccd0c2a189c4164ccd80be016c3e685d50bea174a665c7eb13e133260f0864c998f23a447f8892998b10dc2078cc38a7a2e5c2904ca3812a024c1778315023a2772416cca3143220b404a809300f201d402f805b0c5218542ea87eb13e232f44ee811d197f0bbc3cc4cbd862a1e62651c07900ea017c02d86290c2a1f942ea4c2f985e148a615c1b718552e7e0db863691c30a84105482d93f2175c2cf807900ea017c02d86290c2a175465189fd018a026404a8093173e150405488e1197e20b44f288d5015a148462389dd080e27c408f833305de32f265fc0c513fa026404a809300ea264c2a088e1105a23542908407197e03bc08f82ef066232f265fc4071972005c06c89dd197e27d42078cc18f1a282265fc099012601e44c9848f090e19a422d8c710f3532f63cd89e10cd21a4465dc48f13e932e604a809300ea264c07680f1063a047a65bc0cf0a8132be65782c4996b0a843b24cb3812e024c1948c6099631fb450a4caf985a21fa656c7e5143932ae2de859498f7284463d8c798fca31e2654c32905d1329e3428794830f061c3114ca58f66284263ac09701260bbc1818c7499471f9450c4ca183ee199a64fc1f70cc5327663d8a10993712bc2ce48af812e024c334868704522782415c82b115d32662818762992f140c3b54c958cda1e52649c6870f2932460678c8f872a0b62370c6e1082218ca646c2d901f2222c4a58854903b24ec40e4843908601ca645c099012e017c02e87390fce1c443bd425984b2094c1ef4b7d886e140c3b1892712962df21cec39d01a60b62644c189073a0f72643c0ad0a49320e1ac83da98fb31e463e8c8313e13216336879a99071df450c878514122844641867f142a1f9c63d4c838f1227943be8a1919030c243cd4c7f8b42148241ac83500b131f65088c790fd631ee3dc8a2098f328443d98a1c98ef1fd45104c75844e07c44f44c73815a148a638c6a5062e2782637c68518db103c3194c6b861e1e6240dcbdd0c65206640d881898d310dc29e4c67815a0b12632c40f0c66242429048cb9272232a1c6c401098610a21c5c38d00ca0e2a631c32118c307c411343878712)) (q (ReplayFast.packedGroup 6 0x1ecc5524d9389e613bc2024d91807a00e42a94d8f82fe03ba6c6c4e90a31362e279845a9b131ed43d98b029b0f2cdc36f8b249b0b05ec09d4d838c6623a24e4c9c916621b7c58f4d81810218526bfc07f00f618526b3c76d0ee21b2a6b0c7b70f622ab2692c17f01d930762a08bfb998e0b6a4ecc41d090d27560bf80f093a31a0c3468b208097024c02549cd939a290417d8a22939b0c4417c8a2693931b643728b1c934f28bc0678a82865f0cbc2dd89a6938b039c17349c18f6a26f63db8a9c8b4722e42d189389373197c33384750d7926d6033813a936300f401d8666935f1b2c4cd8712839706ac0e549ab8d1a1e5a4d3c58d0b7e266c03549a3860a06dc161499f895610124cdc6cb04ca1b4a4cbc18d06220f7a0e5c2610395264e1ca82f903ba0b5c4c8cc0107b1262e3388d2492e719ac60e401b9306006a4a9c97112a5252e4b7894a928325ac4a0493d92ce24f249dc98b127524e64ba8938926f261c49b4935931e24d2497c981125d248e4b6892291ff259447f48f392be23ca476c97d11d923a64bc88e8919b258446648bb92d222ea45cc973117125761d48bfa810f257404348b792ba22da45ac95b116900de013803691470074451495780563582026c2831acd012e013804c808f009c025402f811600ba021c08b008501160458046805f00bc0224043805e010a023c02f008d021e4ab80868027004c04340118022021a007c00f010d006e4e6801a92a726d400d494b9362006a4a0c9ab003524f64d1801a9277275400d4939937a006a49bc9d1003524d64ec801a925f272400d4923935e006a47fc99f003523ce4cb801a91db271400d48e99382006a466c99b003522ee4d3801a917326e400d48b79326006a45ac991003501f603e801a80f701ec00d403d807a006a01dc03b003500de01b801a9147254c00d407f80fe006a01cc03900350166451805880e723cc039482192462082003c935000d20ce49a8832916724ec4664879927621e243bc93910ed214649c8850909b24dc426484f9282213a0d3c941034d027e4a0809e9133250444c483f929620fa458c94b11d920ee458883a90bf22c442f484991fe2122432c8ff11d10ff649783fc8f8b24f43e243fd91720ff2427c8b507f9213645b83fc909322ec1fe483f91660ff20d3c865034d027e426809e9077213c04f4073909201ca02cc83f00b120e641c8058904320ec02c40079042001a6bec3030f310e9e38e83a699a31a246684d7b8cde31925d9c03117652da60198b689a0b19d46824d79861e1e6a5fbc3bf17ed350619c8d409a570c8c695488b8ce2222a6bbc2f70f312ef601e8bbc81ab00c406a41e58066079221ec035087914160488504808b007c0224043803e010a283c0910a0d011e00f80469ac309846b04d67812e359a611c693184531660168c5899671a8c6594c57805a315a28cc0990a31116e01e845a88a700f42294457807a115a22cc03d08b1115601e8454884f00b4213404d806e013228dc0990a35145604c85148a2f026428b40bf805202fa060c02901810ade04b82b6856b025c15a42bb812e0aea15ec0970579066604a8198833b02540ce404b806e012a5b9c03d16e503ae01c80ea81db00e407640ef807203ba0ffc03b03fd07ee01d81fa81e300e40784423805a108a061c02901850ae604b82b883a700ac0e9419b812a066a100c03b040107f601d81fc885300b42144425805a1092215c02d0855074601581d0839b00ac0e641cf8056073a0e5c02b0395358e0148d629a3f130c68f438d805a0e326b4c1bd038a09226b3c25f057135760c6830707b535660b085d51aab01a41c84d4f809204726a5c4a90b29351e25486d09a6714242434b4d88a2199a496c4a90d951c3649683af15d61c344968b4d1a660ebc4d889f907560eb40438d470d322b945738aeb1aaa111c6708ac69a8f2b7c5a68ae719c62b9269fc4a90e8a1b2a699c92d075e2bac6998adf0f62356269ec049091934de25484f89a672b844968b4d15ce0ea453f8d3315d219b46a54d33925a0ebc6994b4d925a0ebc69f492d9ace357469b8ae71a8e2b9433f8adf125a1e14406492d969a24b43f587431a7a2ba25d0c049023d2d366a38d3715ce359c5a6492d9a8e34dc573892d158e1a2c6b4492d97422bac6a7892c910724dc441492d9aee351c4b789b10cd227e432f81ef125935de5d08aeb1a6e2b9c6a3870d1699246e4a0891a97431fd43f58ae517422ba26bac235052d24b632f865d1ab6111c221892c97431d6c6a38669136227e43f88ae7169a1f8c32f81ef174135ce0bd834e9ae31bdc37c806a9adf08f41a64841908201ca6b6c5d709f6188a6b5c28104fe0b5a496c087125a0d3a41ec05911e620f2496c133003521f62d18ada903f24b449788fa903b207400342a38546016440f887c9ad32b946b3c7f5100234d26b2c243069935763fb8d5c9ac7028c0a880c09ac306ac0e84d5f809204526aec8031a69356e0d6834c9a8301242be811c97432e846a04d598f0a2ba26abc2db036207541104d558f722b8c3a2865c9aa71c543f14d5185160d526a7c3750e11211e3dc8ae2874f1c7c3908073108e0e9a6a6c2450699352e3c48a631a930bdc3cb4d479a6e35163ca8ae69a8718143f14d418f6a2b6a69fc7fd1a6934f63d98ae2924f1d8c487c927121d) (ReplayFast.packedGroup 6 0xbc407a885517060b64748c39f1d2139667578975001a002c0048ee112ce033c43e896b031a0bc44ad801d015a03d442b885517a622045c18c2d18e60b1416c8e590a82150c2d585af06c205b246ec0ad11ba31ca777c00d001600241b28ed18ff624ea757c00900160034757489f8d5e227a743c6e50f9121f6006800b001221f44c38e871dbd1876056861c9d0f3b4474344938af6124a5dfc1b7177d3bb63588eb890fb3b444c7800d0016002443e89651dd71e247564ee983f6199a772c4ed0ccd21f6768898f0f6221f244fc02d004e144c2b0848e90fb259c006800b001224ec43e82f70012002c0068ee512750db61b68821113d3b9e00d8ee596b21e144bc442f885e2d9a771c009001a002c770c78712953b7e3fe893a89270cdc2494e5185b22fbc16244938052009c72843f987f2124a76ec243010d3b6e21d864a9db3034c2a04ed7869a1b341ab86d50f913b46768800d001600243f8893712ca003400580090fea006c3c68ce312f13b4e09b8ed30b393b4676889669dab04dc2cb4ed38d920d52768c00d001600243f88d77126d37a61d7872386ea0d322f3c7f1130d12de1cc8de8829b1c8c2f3414587ba05141ec4147896a12dc2904143829a0f6c0a381430a4505360a681490a453b3e2b485509d9b0aa414b4ecb8bb2335a764c74f010d3b1e0f683b105d53b1645c8ec38f6a24ea760c2430d993afe1cf82d69d7b1e6449b4eb9804e00ac75c4ebb830205ec1a84eb9856608a275bc7410e7e021a75ac7b712753ace3fd89749d633a0c4c74eaf8fde1fec4c78ead8f6224ea755cd6112753aa60308029004e047c08d80df033518760db861d058d3a9e031802700560894114828505713a964ba87ef1d0d3a8e21b8c30995f02b46578cb69ccb06dc34182a11cca22a41ec4ea1823e046c0b8819a9d3f103c6e48cd69d3b06346398e9b91ae188274cc40f1d2f06dc68a4e958fca24ea749c6a108a53a463f2898e9d1f1fc44a04e8d8dca006a745c7bd131d3a26208840b170d3a1e3d8898e972f32dc5cb8c729d0b04543d681169d071ef44b44e8189de166a73fc179079139f608a8e7b82ea066a376c6ed06ce1f2273cc1b90c6939de37f86fd00d518a631485429ceb1abc2474e73887210ec5b34e718262166a737c3ff08b539b61aa826307210e9e1a7826306a909ee335888b13160774481836517862e0c32682db05ae05ac1d341a584f606941164e6b836e3992734cd2f1ccf24144944e65920e18d2731c3bf069939863db8b11153d397e5028011001e24e272ec5970b3a0584262806a970b06cc5c2416d806a20dc0b64e5b8c1a1d343f144df82ee03aa0b6c4df02da2d9272cc2d904fa0b6a72bc1f10652089272ac6ad0092122a729c011002600e2728c197023d382e1868dde84a31cc432f422f8f0e382a0d1c1a304a208ba727c67f1499393642f88ea813b218404e4c67860e319a725c46d07fe1092724c68313db06dc4f64e478122023c3b44e45806a00c42a14e43908220bc0174e4180b2234a71fc6d70c6538f61868305158138b67168e3b8f7a29da71cc6e70ed538de188818d07b938d637487649c67100426184249c5b0d046b087bd16861df47164e31886e117a717c8331071388e711845e9c5b1ef452c8dcf168112f628084bd0ec538ae0c5814b0c4138a63e08b369c4f24fc4464b6396c60b12712c0911b55388e61688c09bdf0c1c6f74e218d42304a70fc885175a25ca70ec6cb0fa216526e2c3591b89385670a85949c3716bc70cc0af0a4535761ac8d5c9c2f10f42a344638082118a70ac17b0b35384e31184b70c4138460fc86669c1f07cc1724e0d82a2028c05f4e0b8f162c8a704c8011519381e33d879a9c0b376c5b2487d9002260a05bc0b702c5059e4f2800f0026004447f41258b5a21f204ec167013a0492701c6710c6d380600888cc9bff004449b4dfd813a15026fdc0ab0a4537de4208df716c937e634e8c129bef20d4204881c9beb11243334ba39bb631ca30ec88710ba20a444288c7015a01042078ba318aa18742334df390822d944228007106a376c2044df1835a091a6f7c3591bd909fe46e852284f309e413f82068a4f21045b288351bb610442934409881214826f6c0ad1aba30241624deb84761b326f4c35903120f6a1afc35f1bcf02bc1624de58026003c01d4de38082119a6f0c6e70a021d8a6efc6870f3518e60db86389b7313bc68f45a58b4a36e26eec7310cb9376e2d785ab106d37660568bdb18e537462d58dd0977f1a245e04921818a2efa377c6ef00b224826ebca0b1386210a6eac55f1ba703842a841d983b607645b34dd189fe187a6e7c30d0f31373615083d89b9703841734dc991ae14826e3c2f905ad3716150830507b1370e34a865c9b831b7441b4dbf812202343114dbd961a2bc42ec8afe94032804009800f002222e24c9c2a1132536ee2d58db9882214826dbcdb706260c2451f4db7948a0c3452f4db59b6a0c041868a5a9b6b28fc17b8a4093470d644d14db3846e1b3a6d8c60d0c1e004a6d7c4e909e612326d6c24502a536ae28084fd108536a63d9892e9b4f369c5208317144d369e1818301144536960bd813c9b472c943438a589b430a3c14981ae9b3f07d43334d9d848a35c43664d9b9ae21b2a6ccc08509de1b4c4cd82469b2f1a7432e4d958f6e))) (q (q (ReplayFast.packedGroup 6 0x24dc456801b05be3aa4186896103e22d544764f058b2a3bee27b86ca9daf1d2c1458ed69dcf1d2430487e285bf0b7c06382e505de3aa6006800b00121dfc75e42df801a002c004877f126e22b400d878d11fe3b9c754896b06120b7c4d588cc85bf018c77c80c7004e00ac75382df04453be614382b89dcf00340058009018e3b9c4a08eb1876a0ea47584ee78cd2003400580090efe24dc3c68c8111fd22b6006800b00121dfc49b88ad0f313ae63b687e29d53003400580090f0a24ec06383b507523582456c00d001600243bf89370f1a23fc184830d128222b44b0456581c215946034e59877e1f8a6e8c2ed064603b26d5c29103f9320e0c680ad01e930de14981fc98531fc47534c1183aa0bb24c0c1fd05d9259e06382e505da038419f48ad818e0c843558eb884fb09f4456494983420b0a456c27707b121f63c4893a8ec31d841ef40c79292031c4b2887d12d6259c17e88ac9293031c4b28799115b1e0c4c3442f8b4e148a063c87d12d6259c608898f073e10bc61480c712a220ac77d40c7885e031c4af80270052259c4c0897110fa25ac1788c11131e0e7c61482d9018a045c0c2839d12923b9c4ba85e312b62554006800b003a00243ed87b11ad63bec49d88a9115a1e1c44188e511fa25bc623898709b2188419c8b65119a345c6ed4c29885e36ac4c089711dce25d4608898f0bc621f44b58967073e031c4af80610052009c449888f10ca22a42a080c51d52045a217c98112e23b9c4ba8c11131e178c43e896b12ce0e7c063895f05e2256c4aa8029004e00746148c47130e15d42be896f12da10bc4468893111e2f4c440886511fa22a44a681430a8239646e882530fb603140698837022a2d940c28c36885f259c77380c712be21f44b58c291822263c6d5839f05e20184014802705b2031408a8185033605bc21789511056320a217c87d1dce01846148029018e257c0138967130225c44b582f11822263c1cf82d9018a04540cd816f030a034416b839d12ea311c4c3857d12da36ac2f1895b12aa0034005801d00121ef43ed88bb1ad60d3c64183571152220c47282c31cb214f40d0842e9d53061477c819a9b573aa40b980c712be009c014817d1b553aa643e8ee71302031c4af80610052009c004819b01e236ae08b811518531eb46144c1193023b9c063895f057e21f40148027001a002c0048ea9117630a46088dab07863c12783c2a11d0b140c3b44dab90fa0afc7738009001a002c75488bb18523044063895f0052009c7428f0701020024006800b1d5222ec4c0887d12d6259c17882bf13aa05dc6d587e29e0f21f415f8ee7001200340058ea9117630a46088981018e257c01480271e0b03c47424f038f5a0452608c06300c2066c0b9816f18213bee4b38ee7018e257c43e896b05e20184014802705b2031477d81169e030f041a6425386c20b0c12983d88ccb07bc332483b815620ea77fc787102d3bf61ab834e9df706140cd81731df305bc6414ef78f0e24ea754c87d12d6311c4c3800d001600243f28eb49303031c4af887d12d6259c178800d0016002475489809bef1ccc40b498190fa031c4af8ee71302037c0308029004e3bda6d5c06300c20034005800906aa0d3c12483910e661d0c3f2801b1bee23b2641c87d12d6259c178800d001600241ed8c8306ae36aa77bc1171cf615424c0c87d12d6259c178800d0016002475e8981131e3bd6006800b00121df47564da58d3e197a608c34f0fca0e424c0c009001a002c60886051172183404380611b4a1f0c45d8b9b13013bce12183549bef2d7449b49818f7e26026e6c54d090d30466e68c111bed3bc671780429d5315ac75e4df78fca261a6e6c87d1dce01840cd80c712be259c4b582bf00c60034005800912760e446fb8dcd0ad63bc26e6c87d12d63b9c063895f12ce00a4013800d001600247548117018a3734778cb57126d373643e896b06ca031c4af896705e2003400580090672233416c888f0fda22a46e6801a9d931d347644df790fa25ac4b38063001a002c0048393072a22ec1a68df70fc53b9e773898f10fa25ac4b38b570fde261a773c00900160034756887d12d6259c004800d00160bc43fd87ff1dce24da770c28b0d993abe14a83cc9737090c5cd4e9184920d4a1cec2f10739379e1b18de69cb317b4219853c99070bc41ca8c829bef0a3c0438749049136ae1a788ba985300340058009126e30464b3887d12d60bc43cc49498052009c004811b023e05c40784901805a00a429b48f58f76263a063c00d001600240638c6b126d031e4b3887d12d60bc4006800b00123abc4ba80c71276032c42ac365015a16b413f414d8fda260a065c7811295031e004800d001639644a980c70ace25b47488eaf12ea1e044b780ad10fa25ac0c6896705e225ac006800b00121fe43d487ad00363a9c46682a118aa0f7442e88ac818f21f44b5896705e23abc4ba8009001a002c72c89530f0225bc7488ded06c60d843f2898f0ff2006c056818d10aa031406580c7182230a44b3887d12d60bc44ad8955003a23e447a890111b2220c447894910560b1c16b814d07ba068414d8df69823256c4aa800d0016007400485a11bb622e42a9855109e6175c303808704ea36ac5b2862318220532748c87d12d63a444b348559d5e25d43c0896f015a21f44b5818d12ce) (ReplayFast.packedGroup 6 0xb7c4bc800d0016002401480c7085e118e18f8c28885f0034004800b11e6021c4b888cd1cae00a401582df12f223fc19f80ad12d2230c23189230aee10ba231c671086e103c231442f8056395c4b5800d0016002446688ff11e602b44b48929118600a419f808712e20b7c4bc8671085e006c150856509f61da43b5871d0dca15be74a898e8acb00b401387ab091d10be01680271c6239d207bc5b3120215bc2b8878f067d021e006800b001200a4063802b1cae10bc043898f0c3a25d42f885651dd60034004800b11e6233416f897911fe0cfc3c0856312de15442a780ad018a10b44b48857122203dc4b980411306227c491461d810e263c063800d001600244668e5712d600a4015802d004e187438e898310fa23fc249898706561e04479896f031a02b44b4885711ee320c62a89230ace15446b68e7490fb003400580091dd51876043898f001a002c0048eeb10fa10bc30e86031d4a395c16f8979001a002c00480290056031c4c0896d865630a230ec87d018e0b7c4bc800d001600244668671005200ac6088ea505c2155c222896d0f3a261c18f832b0f0223fc479861d12dd3046043898f018e003400580091cae191c014802b182202140fe82ed01c230da608c647010e263c006800b0012395c014802b182230de77589809823031c00680e11ba6155c2b484549303002c004800d11fe031c16f8979119a19c44b588f3067e1e044b780ad12d2215c4888c83182219324b4c2df12f206dc5f04087885e21f406382df12f200340058009119a19c472b896b0c8e00ac03183bf0c0a26043f187151d6e30dc00d82ed01c223cc66889751aa225a41ab8e63051e021c77382489aa300ac16f8979001a002c00488ab19ea1e7469789870dca3a52668c2df12f2003400580090fde30a243ec00d0016002401480c7119a10bc43e8965063e124c49b4969801a002c00488cd031a265c1ed82a10726260c4c08eb70fc521f64b4802b05be25e43388e5712d6268c3ce8987001a0024005887d0f0225bc66889230ace00a44428bad1d16031c302854f0aa210b41708d530c9521f61ac887d12c910be006800b001222e421787c312d121f6006800b00120d7443e48f586b2262a217c009001a002c45c80c7085e0efc47a49679dde0b2a217c00900c2191c4c0813d001a002c45c82df12f2233433880290056031c6a888ff12ce221c414879d130e0cac3c088f312de02b42178523127616847594d518012003400588b90f123b0a4b3c00d00160024466802900560b7c4bc80c7057e06dc4b3832b0f0223cc4b780ad1dfa0b2a4b3ce570c8e002c4b38d5103f92606063800b010203a44c04ead81d20bb272bc2df12f2003400580090052031c192893700560c844564c29992a24da014c029018e003400580091cae263c1da87f11851395e3d88e569d533aa40fe4e57801a002c004893b001a002c00480290ffa395a754c2931dc1321e5e98c869d4f2d6400d4c29985224da752c0c7077a0eec0434ea18d0a1e72718c2df12f213ec289896d081e38c2014c02b001a002c00480291d79320e063800d0016002406280e1190623ca747c18d01e90536334879c805300340058009005225d47688ea50053002c004800d0f0623fc16f89791d0625bc4b586171dea263c747895f005215f44b6840f0fca24ec1b285ad0a4223644a18e8702993a3e77a898f00160024006878311fe3a0c4b7896b0056215474a402980c200a40138ea09d071e0400680090016395e49b802b0f3130a601582df12f2031c3ce8c950d0e25f46988960915b377c46645e78bb21502249c2df192a25e2015c00d00160024015894b0f0224dc3c788ff09260c244b54493801a002c004802b12961e0449b82df12f2124c64a88ec89270bbc006800b001200ac4a58781126e1e3c47f830d12c2031c7588d3080570bbc16f8979018e00340058009115a261c3c188ff185224442f3898f005623cc185830712c2250472b8eed11da006c60d81d505ca1ef41d488ba8057179c4c78c291222238c4568987018e124c01583a91d0500ae0058009001a0bbc3c188ff018e0184014802712d60c144b08edf0055124e0058009001a0bbc3c188ff018e0b7c4bc82e705ca031407081d512e234e44ba849312d60c144b08e5711da3c2c60d86b11305179e0058009001a0bbc45689870f0623fc2f3896b060a0c1c4b0895f1cae23b47538f091d1e1ad44914ea7818e01840148027078e00ac17181151d5a046a015c063004e00ac10f82250d623be2747c2df12f219bc06382e705ca031407081d512e210dc31445e7915a179a614c00b0012003445689871d4e263c6148e8e986f002c7648c369853002c004800d05de1e0c47f830512c23aa46144f0f8b5a148276fc2e3022a046c0b98ead8af6066a753c00b0012003445689870f0623fc75388cd060a3b7c4a04ea7915a261c177800d001600247548ead1d4e3b7e3d88ede9e1b12a439a86ca9e1700b4013800d0016002469c854312ea10b421b89230aee122a784c2ef18531fb46144ead801a002c00487f91d593aa616f8979001a00240058e5711da241435886b5003625b4682877d1275395e063802700561a8c72b48ad85de0b7c4bc80c7004e00ac64a897d115a25840f88ced044922b616f8c9312f10b7e063800d001600243c6877f11fe)) (q (ReplayFast.packedGroup 6 0x27743ca8c831a12286463e89f10c5e0174334868713c20ccc72088ae9a1331f44f88ce58f621ff450e4cbb8d120104188818d0542140c31188f911f621bc4628cf5041a378c3188c96982303b460844bf897e12e43124c7d99ca32ec3348d0914321a1c336867f13c2283450a8c170e6231f2684cce5197639d465989e10d06342273accbb141a19ac6844e419c82074272ec30710a932ee72e8cba99f31b9450a869b19f1399e1898dde9cbb1df468c4e578dd220d2729c2f90ce207743268919112a3afa720c097012608a40d482269b5708a411381a903a13646201845499cb27a46728b57143133966728d099b222852672c75b012a0f443eb8ce5102927963c189e499cb1ec43be8a1c98e331c463a40959b5628746848ce480b70254049805b023e047405080c092db0a6c4b64d098fde28643fb89f10fe6285468487950cd219cc3468a0d13c22d5c66889e89c631b543654e03815204522f7c86f0419033606685ef0a8137961908d309a1336ac50e8de51a1228626f2c9dd0f320c544f88dab143a1fdc6724dab8ff628643ff8daa9b5b12ac2ca4b5b8d322d6a6d5cdab0f0a28226d5cce314291d863b08622842f0bb410b82e69b3b04e41a94d9b9c82141a6c8c7f919752efe3408bbe9aff04e42cd4d718a06103c3b18e670c6535b62d68d7a9aa324144714cd1812e024c0f88327044d1c963c28a1c874b0e9439287da99071ec43c48a1c98db047c08e80a101e130f62468e6f091d30de37e841b0d9613d42024c35875230d40a88b74986b1e3403283a906320b4c172834d069e06b40a781cd041e0fd2614c3890f5d30461748dab05cd2f8612286d0924b0ddc1bc806a9047208c4924b9d8d8609bc5ce815297bb0f043a587e297b70dcc0988162977f1b5c6364ba38f622a4a5cac4d302c201aa5c6c14f02792e1634f8b7b83de197a4d8c4430cc5263e4f48011001e004c49e498795862aac6938a909307110c01e49818e2a30f24bece810b2d235e057897511ae148a479c9dd0022004c00788f292f30bc416b41db8a0216ac0ed4975831616bc310497182ba02fa4b7ca3f14da296c5388a5f132629724b6c29f108500260048e5c92d700247294969801239da4b3c0091bc925960048d9c92c300246d6407d801201f24afc0091afd256e0048d9a865f0024197407b801201ea01cc009007101fe004807e8077002401d49558012364201ec0090079240600489b08e0f002438345c78012171a0a9c00902a522b60048d70870f00241c3489f80122e52035c00900d521f60048b8c8f5f00245bd461d815a063416580fb174620c402245eb82c205541a8427b85e609ea2b7c4d1084915962b981168a77093413944938d1a19fc46681c911d1118e1308246885f178c67743a38f7a22ea16fc7b9125d09e62f783a30fb5076e2f1861e818f0d943e440618822102c5c2402b83b609e4326402986420ea4698402783660b1a00ec32105d50036056802680171d1c76040098012003400582df12f2031c014801d12be0c9c466832b126e00ac6ef401d8056003400580090052031c00e8965063e24dc16f8979063622b2016c17701d900760168009001a002c00e894b1dee003400580090f66018449740638d0639aa030c06300c20afc1e887c70722031c006800b00121ec43da87b7131e22e445d83bf182a398c77381371db9032634f8c16805b0024006800b05be25e40638029005600b200ec2df12f200a401580c7001a002c004801d005b25041928321115a24da00ec0ad05be25e401580c9036e2f6c056801d0a49009e2078bdd177d007606483d100520afc0798203067e1eb405682df12f200ac06481b7003a25f41e88029057e03cc101833f001a0024005840f12461a845f0892910da00b4013848f09f6118c4c1851312ea2154217446385be25e40db801d12fa00ac15086830ed2081c38a8c34885f1fe449d40c992c200340058009018e032401442cb86c206e416540f7886e176429e40c9864e23cc72b896b065232f449b408788aa155a00ec2df12f200340058009018e00a400e832918510076006800b00120b7c4bc8c29010e25c421780f712ea00340058009119a395c4b580290056031c18f832b11fe23cc056818d12d2215c47188f718aa248c00e80c90b5a178c2b740c9805200b4013853d0c4610b427d84870f5e122200ec08712e20034004800b018e00a419588f3085e0c7c47f80ad005603dc4ba8e5712d60634466896910ae03d406480cd05be25e4338891111c6138c0db895b12aa007474e8d150a76102c0ec8650885f003400580091d06252a07bc00d0016002407b88b9085e3b8c761442f85be25e4006800b001223343388e5712d600a401580c708c610bc48688890f3a261c18f832b11fe23cc0db80ad12cd118e16f89790ce200a401580c7001a002c004886d0f3a261c18f832b11fe23cc0568968885f0b7c4bc800d001600244668029018e10bc0db846312c910be0068009001610bc47982df12f2021c4b888cd0ce2395c4b580290056031c4ad8955003a380c5e0840b1246124c4c3831f0aee23fc2b280ad09f6144c4b4801b11c6244449482a109c617ac103876903b2192406485428bd703342f58540885f0b7c4bc800d00160024014896d018d03de16f8979001a002c0048e570052031c07b896f12da) (q (ReplayFast.packedGroup 6 0x8f456cc15d07212ace27984e909de12144d784d10d9528ce3358437081e140c7118c68945b0a543aa4a218c1a2876222854e9433016c0088013001e24ea50ac2f11436274c06780ad12f61f0c65b835706c62aac47188eb069e2f4c44081210a4a336c41dc83b00c1284622d8a0d89161234264842894131b5436589c8940b05f45b949fd80b60f1c1e280770022004c007895512d61e9c17449f9809208a24fac049044d27c6149807493db27b42a880e901be296c5428a7f14f6397451349ed95022b645328aef15660b9c06e8e5d145901d602d807493d3016c3078db10022003c4c7803b00720bb23a9ca331cba2aea13dc6e504f51d4617a8ba48dc71b8c73c45cf8ea202143a945cb8b96019c2e749e58d0235c24f0c3051cc90186011806093bb00d473941d98066076224cc499186d25ee17a8cae92cf25ec6eb48f5860a23d24acc3051a2d250627b8d98926719d475149278e7a2e1248ac7430ccd22de1908ec6915f0a2c6f8446389da36420d5c1ab08c5137e05284de90bb122c273848e90ab016c008800f002623b2411c7b715311c9602d8011001e004c4a0440d9896025a016c0a50059025e02d800f00260044480409395221df4547407994aa07c4595407780b6303203ac01112cd01765a18d3915f1016e03c807500ee016c504840d02ce01743bf8c471431018e42f88de80bb017450c89f100c6339451040639a1201764f8805b1412208c4f0872500b6282402e89f50d5a01e403b8075081a059c04b80930f320bbc17b822713d207c45068b5500c5208e03c807700ea10346e781668bf70c344d545cd85e20b0a02ec05b14121e143bf8a1d143217343458679142a0174506406380c628522e6c05b14121dfc68c45c58a0619d438b89271d4515d61df82e4881b016c660430b81c20c7417440958e423812031c7b118ed01766118ca480b70c2c3c0830b0f0622bc510830b0fca287404a8a0513f216b43f68a150aea1fc44f8840d00ba277403b807500f2059c02d80c70672250c03189e08aeb1034185805d13ba025450285750afa27e44fa85ad0d023192206c30b115e28843f28a1d0dca32c20e6c1ab03990c5e12286cc861728643ca8a1900ba27744578a210cd219b433f8687141a28544f08cd10fea27a45ab89f084172f4c290409983d20b92044c3310ae602f45d0405d80ba22bc510862f01121f9c3f28b471a31022602e8a0d115e288404a8a0500ee01d403c8a1d192a28643f889f10f06059c18388551d05017e3ef86cc80bb082c50c805d13ea017c35289e1062e026202fc20b1432022402e89f5115e2884079862f18ea017c39c8c828417279402e89f50bf622bc510820b0e86103450c8cdf0d4227f432e830b13c232cc4f48e75019e0b6c6638e76861722bc510840d143202244fc830b036e02545028dd90b5a32b2206c8af1442082c3a1808900ba27d4079862f0f260c3c02f80998d3a320a02fc0950132024c02f865d1826110c2c08429091d082e02e89f5115e28843178c7b14320c3c10589e10d4a322c641420b8616377a044c05d13ea22bc5108781143202244998c7103e2377c4f040898f0228644f488af19f2288202ec5fb0c5e17344578a2100ba017c22e882313da285448a8a190b8a27c404489e10d46082c50e8713194a01dc02e807900be1d0c36686cb0cbe197420181eb1be2114c45b84ad02722ff2105c915143222bc6884089812a28140c68503011225641888041054232ec105887310e221bc42e88c9115624ac07d8de308ca265c71b876b0ed20524206825d050205b22e2c8af1442171448ac8af1442284466588231229284604a89ed0f26205c317879308ba27b450886bd115e288463c89e919f339d43cc4c79876a3792508c82318ea1e724f6c823115e28843f68a190fea27c448ac3150f39208e4578a210d0a1a046588a188bf722bc51081d513da27d42fd86690d02346c32f45fb915e288463c89e91cea075448a865f0bf61a6c3cd8a188bf722bc5108c7913d239d450a85fb1c811cbe411872e8bf728542fd892b13da245450888af144233e46564a11915e28840ea865f0d46278404a8a0513ea140c6868d0a8bf7025450289ed13ea140c0ea88af14422454333842d0cbe31e44f48e75118a11945ac80410bf6286248ac8af144231e44f48e7513da27d404a8a050e2a1ce43a18a151422140c36b87631256241c5df8b59122a27e263cc095140a27b44fa88af144231e450c87f1196627c44f086891d021c5439c8743142a284428182a10ed224ac4838bbf1d071e044fc4e8193da27d463c8a19196627840208689115e28843f889f1012a28140ea86670cbe10b434d8a150a06119446287e5125628743728d0c98b70ed462d4c79915e288463889ed1d4227d2638c2ef062e0c544f089f1076a34c24f6c1d518f227a4499c933143231c44578a21189228547208933915e28846248a15012a281403b807500f21fc465986a113e2278432f82a10d061c543a18a110dae1d944958933120e20ac71b839305ca0c7c4f6816698f322bc5108e7518f139de21684490a8627f273ac2fb060634262e289f098f3075463c8d09143131e64578a210d42197c3a18c789c832d6450c4d09915e28846248c8396b22852624c739189131f60f882e8915f01e403b80751906059c6848a1918d6) (ReplayFast.packedGroup 6 0xe442cb834d0963029409d409b8f02009c2d3854f085a1dfc3be87830fe225144a184b10136282427a86c4896315442a784ed080612c4256806700d2131c1c88afd0fbe1b241a689c095fb1f8c366817d051a2eda4a2cafd0ea61b944a247538f6a2c12362c551004e1dfc4e48b9f176e037c36a878116261b943a98ae481371e0401381d90b4e15443d1879f0fe210b43bf877d0f062bf44a18907118a334c04d870b16262e7c3628bb709ea28843698957009a2ff46068ae1161e2ca45668c2b8d02103c6784c0d91163034611c66f0cd62b42606c6330ca207541108a47081e29225feca7114c629b46828a608d8b15440be81770fc61b141aa89c0976f016c007896a973f1d2c3f18b87851a1b4a589c77f1289026e01381d90efe026c4a2c7b515fd026e3c180270fe207643c085a715fa250c66987a30f3e10b404d8445128a2b84572866b0c9630c438a86cb15c52bf63da8a67018e2ad24a2c05b004e15443a980df01b62bf44b5475399a6009c3f88783128a1d4c335864b0e2a1b2c6c44afd9b122f744e0475394da1d4c587494594e22c4c55f8e5d146d20fe5878b0d162619ac32545a7824a2b742d38afc84a7016c4b5895504a603aa1fbc0db0182047a129c9fd1c1d076602d85510f3e1fc401387810efe1df43c180f50eba16742ca8177014a05542cf8d590baa04ec26981d904a6123c2228441170e25aa129c05b0f461e7c3f8842d004e1e043bf878301361ecc58e86cb17c22f7427a801311d1026e04d8b2916262b946b68ad083b3016c4e48a0917c22f7427a801312a9026e372809b14da2b845878abb159a031c2818681081e250c462845e81371b94335809b03b2298c56e8ab1018e250c4a2890719a639ac67a8bf90ca2292464b81b103aa0a6411041d98dca35b4730409b94c22abc063894319a630c43258cf7159d009e3c0877f0efa1e0c5918b2d15d229d44c489d314361fbc58b87f10fda1e7c3d08ac3167619ac013809b1612076456a840f0a06094c57c854f085a118c22f85951186167c10541d98efa1e043f787ed165a009c58b879f0f421fc45618b3b01362c243ae877f01ea2c8c3c18485091e0764276840308b615445cf859702ee029450c803707ee019c034813b072220fa1fbc17714320294257874b0fc60fdc1e0871300ca04ea5cfc7a10aa21df43f88ac30fda2c5c3c18a750f022ba43bf8793098a175425780650e260fdc3ef874b0d9217ac50c8aab01d2037c1ac809314760bc41ca8dec87ef1f8c366817d051a28620ecc42d165a19ac5618b1714ea2ba42ce85950b3e35640aa85d509a60fdc27a8a210d962be459a87170dae30c4450891108162f4c0ec43f787ee15442208177014a286409d8b87806e20fe1e08761847e0d321fbc42d165a19ac57c845b07ee076446a8bc31862192c67b8b3483b300fc3358a1b13a6262463985230a4237ec51d80af00c2012452b82a1060a08344358bc3185a194429e84e30bca07623aec5470b3a16540aa85ef899617522a3c4e50982145a129c66b086e103c281845f1a1e230c460859f0b5e16ac4828bd30b2a18dc2928491036606e4055883f170d03d61c6859d0b2a055426785d481371dfc3be8b230cd61e0c53a878115d2168404d854f15f217646628e9d15aa28ec07a88d511b62f4c6168ba711ee179c310861f018a061427d8d41090a295c2038b9e81eb3a7451d88d71436274c2908dfb080e01842458485007e012427d8a570c3e0a8418285ef11f1026e2d0866b1436274c216809b152203d457c85d911ae33f429e88e311ca24145e988f90a4237ec30f80610eba18d207ac5a10aa2374c06280f4813710b42d0866b13a6262417887bf166a026c3f183930a8e1d842ec85df15f2154406287c305b22aac4468891111e0f044408bad115228646f3864b04a628843908e251a1e2b523b0c54707260bc42d08a1b13a626243b08af90aa203143e182d91556224c1e088fd1432335c5108ad48ec316843358cfd0a7a1c7c47188eb17a62254290840b19d1151e1e187c31555026e21685a10e2a13d43a5864b1432244448b8bd310ca31cc51d809b0bb22be406f85508137026c2a8853d15f1026e06280df0a8e2be2013c77d0fda1fc43d087a30f3e1f843ee80270c1a18143078a1901362c2207aca3b18e6018c50a409b8f862aac57787bf1669009e2eb877f0efa2c8c59d866b15862c5c3c18a750f022ba457c8a3315aa03d4062817f0a82238c47388eb11ca24145e9888110e2217c41588f912ea285451d8bb7004e026c0c2819b02b218840a7834f0a3e2aac31983590ec12ede17883051522295c172804903da36bc50c409b804e02a45d0811f14ae00fc615402782fe286c4e989890a46149401382cb0b4216ac2058b091a0220d43048a571032286404d80f1174b07b41724a15815a0c1c74740f58efa1dfc591878115d22c5c59d85d714662b54561878314ea1e4c173809305e2285459a87170f7e2edc5848a570c162e146a08a3b019e02b40c68cb71c9a03d25c2c19b033a055c024811a942b1dfc3be8b230f022ba43c18a75162e2b0c59d85d70f260b9c0498a3315aa2acc50a8a1915de2aac1ac83951bde264c51d8a571a8201240cd815702352bbe02d824302a5285602d85d7158629d40ba860b02f62c2450a87c314762aac08c8153069e))))) (q (q (q (ReplayFast.packedGroup 6 0x256e02d895a8023016c008400f80b6003a009c05b002536c602d8db08e0f016c38345c780b6171a0a9c05b02a522b602d88ac870f016c1c3489f80b6227a5dec05b1779011e02d804696e7016c5b9406b80b601aa43ec05b10f91ebe02d87ae9ceb39cc591877d164139ce3c2877f167d399602d834d069e08f4098806a9c9b1a7439d8661888e1982720c05b00ea003c0098011007a198271ac66d0c6533361938ccc9c63016c2df85bb00d538ae13681d09bff016c0098dfe9a47016c304860b1a45388e4ac8836924b016c4924e2184e209bc1694d9b8c3e38ac6cd4e0580b61a8424484850afa011a700c05b0f5e1b326f8c54f0aae15a40754d7380b6004c7004a0580b60ba43318a050cbd227627884e18b3a2f342ca825582aa12c20b5ca89151e2d545464149830235ca015c2f303ba19c40db8637120624345e18b8310ea2224326865105ae0b6c015820705860b1c270816b04aa0f4c0a488411139251600b8015085201a40e8463b83020e4c59d8b430f7a2aac3dc8b351ae2295c2eb83a907762b0c50c82a109de13cc31d8667165a1c7433b87db129e33d471887648c772eec1dd81fd1a7e1b4c32e83490c7625142cd4cd58fb633543264dd7873e1f6a6ccc93b1b231ec449a4d719ae22d0c3da8b0a9ae31ec43dd8b089aaf2cec3d88b3c9a371b44365828f048d346614f8e349a2f016c008800f002622ea688c28d048d342e48b88650bc631a2684c4ed080612b2253c019094e0922680c05b094601ac2dc812b0b2d33e607382ec99ef1d3c3f144b182ee12c2678c7b914ed332e0c08cca99d31a4c32f4ce58f7629da66fc5290b2d334634b865e999705e42cb4c7182620d4a606cc0d14ee1e1c6384cc18d6627d2321c30314b5065607c8a730f2a06543218a6d01f229cc6068a77198229d43c28a6b0cfe29c43988cd0832b065407c8a73181a29dc3ca8ccb198229d437a8cd18f7229ba660cc0d1949190e6068a7701f23304539419581f229cc6068a770f2a1e646658669032a190c5368cc1992a3302321c0f914e6197c32e829109ce059c32183b3182e36da321cc0d14ee03e45398a5b16920eb4532419580b603e45398c0d0f320bbc3ca86690ef60f9452f8b491b6e0c5452d82af144a305c5368c950cf229ac5308785009220442bc848f083e190c0358225032a0b8c08e4ccb981a29dc07c8a7314e219fc660ca6b0f0a31c2641c4e319d13036362878514d603e453987e719c629c2362c6c5077e2e7c52e46c58d8a296a5cfc7b714e91b163ef80f914e61b145388b9f14da30345ab8a5e981b03e453983b9076e059c3ca86690d1619742238a60973f03e45aa8a728d8b1f7c53a8b9f14ea1b140b38a75190629ac6068cb38f6629ba606c6f30d9612a46064c8394ea03e4317879100b61ecc53787b514ce12a45bc85bf12b531d60be80a681f31e0c3be8a7501f229c43f68ca495670ce45d0409b8fde1e8404d4a658f7a297207cc75b0f06320c537877d14ea1dfc3db87b10f6a297453b8a6701f20f0c1e081670e922de425486cb128b134c4d740f98f061df453a87b514ce1ec453b87b714ba03e46418a6f0fc63b4c773894502cd258e06b807a81f31e0c3be8a75190629bc07c894509ee059c3d88a770c1630324a2c74b19491bb60bf818105cd0ad612f82b481f31e0c3be8a75194a1fb43c187ef14d231d42eb878114c61dfc5358a7101f23a7c53040f98f061df453a80f903021bb43048c0c8ddb1e0c3be8a7502ce1b161e086c481f31e0c3be8a750fde1fc43cf87a114be251407c8605181903e63bf878314d629c4536866b0efa320c5378ab314d231d42eb8a7512c61e04531899d14ca03e436589af099a1344242842d19fa14f439088e311ca24fc47c86ed0c3e18844ba81891c4925163be877f0f06320c537879f0f422acc3f88c750bae29d4710865f0cba2994216853d11c624fc3db894514ba182c76b81669963159c2314caf83d60892656c0e5026a029a652c7b114ed323e2b1854e991707e432f4c758f061df453a878114c616b463a4c838f061df43d98a7498eb31d45344c7b83523b340e94c7980b612ac2518131027201ac5ce807c98eb1e0c63a87ef14ed31de3938e5298eb1e0c3be8c718f6229d2632c1f5035d312e20784370cde228261bc4c5095d30363da8a6697fb176430f4b9f87861b1257ec2f1191d29065538aa114862a8c4f58a79134a09ea4fecaa1036e290a4b7c2f1060a29021aeca5f14ba0d744b7425382fa0f220ecc59d0b2a055409d40f9871a151c242840308b5026e3c0877f0efa1e0c2a785510f3e026c07a875d03b213b42318403091e03e43f1817d00ee27f45db828d050e094c06d804912aa06bc0e9806904de2bf4257425380b6153c20184ed0aa21e8c3cf87810efe1df43c18253008e137c00a82210b2e07442628a0980ca1752362c7b714b903e602d877d0efe1e042a78551013603d43cf875d03b2118c247803f080613b43d187f1018a10b429c80270f061c543ef86c5010203a406f81770eaa011c2cb84a30d92167c2ea835500ca0ae407c877f13db1edc41fcaa70dca2a8207cc0f912861edc52e80c7152903e642c8cd3107e27b452f8a5b144a063417d80f893db27b45048b138f6e2a52504c88f11060d941788d570b991b165db874b051e12bc0338069098a) (ReplayFast.packedGroup 6 0x1ef45554fa1852a0a343664d2d94b22d0453b830d14b22cbc7038b408d8b0064214838d00ce1b1466ac18102f21662362c0150d8925f61e383c5002107fe0ff8cd51a5a3e8423f846d084225f425486cb1e1216524bec083010a0f3c1e580150cd225f409d8fa3029e1e3c3c081951f4e180c7d24fa7802a153c7d2cf8b1f323e940f48321174203b41744fa58f7a290c7058aa09f47054409d4fa18c7e020c0ff8019002a1094033813b12f934b666a81ff16f21e1c3c086691b2a3e42499c933121e34b266ac63f19a93e7e6ca8aab0f822cd27cecaa91f271f045994157823604740ab80c09edf0ed440b4f6d9ac23dc266ac1ff01060e3400a80190852019c362c13b0b3518ee304859883ff18fc66a878119aa1e1c36284ef17c219a431d81ff1f253d9e6da87969d9b1ec47b746c58c7633544be83450f0e07fc0988349003200543348595093612a4212806b0d3a1acc362880b1d9a07047b68f871edd1b163c38341080e3e2c3c7881107521ec47ba41ff92fa04c40428083003219a41df860916ee126c276842508fe120434e86b30a9e07fc3f98015077e03c400c8425075e0d241c9840703361e3c29a86c5035e15940d88f671f1a241431b8b21149a36d47034cd58c76006466a86af0d4e109a66ac63f19a91e766db879c99ab18ec00c866908520e3421380690d3a1acc66a4f9b8f2a3e663dc8b329f2f1e545904f958f622cb266acbe10b3616541a485d70c1233540d781d30f123e4e7c38f918f2a2cfa66ac39303aa3e2c7c68cd50e4e3e3e3ca8b329f1b1e545954f8b8f2a2d027b6cb4114b22c947058a768c773db43c0863a9eeb2c8c4e98a1b165a295c548802b14e93dce5a18af90bc62c5a7b2cf7515e109ee50f89d714b22c945978a7704f62a4a31dcf6d0efe3db47b2801908520e342138069099211b435086b50c763dca7c4c7b9163918ee5f0859b069218ec3c181d28c7702142e781af03fe1df431d8f878f623e163d98b369edb18fc7b64f7397c2173c27c4f6d9eda3dcc25487871f0719a47c0c7951ec53dfe5918a751c16295a7becaf70bc62c527bdca53163e2ce47058a709ef30ab41394f739eda1e1c7b28be11ee53db67b28019080e10a41c6842700ce11fc2408f6c9eef338c5914f758bc62c327b6cbe1002a0e4c33485950c0617cc4238f730f1203040ca881507ce0f8c1d4811f190f3db46438f669ee73dc433487950f622d027b8cb431edf1ee459a4847908e2baa7b6ca350f7228f27b2c0190c123db47b2877f003218247b68f650f0218241c685949edb165424d8f5e9ecb18fc7b24f6b996629d27b4c7b316653d967b2834512f93d9e4468795151e28e43a88af694b7296c5394f658c120ebc1df80830032005440b8595093613b4272838d084a25f42b6854f0f1e14d42408349026218b4078806b0332046c19d821b043209ca52dca5b14e229ac5a48b589ec72ccc7b0c7b3167d3d7e3c38f5d8c7e10a27adc37f00d53d6626484229eaf0bbc17b82e9131d3d56098815d06a522ee3db88ba96d32da416b4f538f623c2a7a8cf0b1e9f1ec450c4f4d80d6128c4ad4f4b924a31c27a4c17d02ee0d527a3c29107993d160bb80a501e13c2e0088f0a9e870acc34f82269e8325f468f859a9e7f104c2448f3d89821012657c1bd195d3cee3a187e29e3307ac78c4f398cba199c34c81fa9e6f07141694ef1831606347784f298d32197a78ac29103f53bf61c684889ddb392436b8e68969b2d3430687e10fba27a40fc82ed1e2a15346cf4b4d969a005477e8f29078a0f1c7764f299dfa1f8c32d8cf8969b2d343f18f1f0e1e3c842ab4b4d878a0f1c3ef8b4d1dda025c03f8f291e6b0b8c3334f338b4231ca191c32305d53cc62ad8a1c9e5f07b41764f2d83da0baa795c2a9043d3ca6009844b1b6119863a686609e4f0f1c792c0dd05d5369639c8da49e4712ac3654f21889e00f278fc0e91dad3c5675682ed19f23b5c78a80389d5b0f1c75643db86ca0f6a78ec3270096045a788cf091e213c6e4f886629e331a643314f178cce1cec39e80109e2b113c3334f1387520d3a788c18109ee0a54785c00f002624d2784c4f703020a540084efd81ce155a77bc3b300ee0c641d88bb705d13bd630780e90cb6155a777c4ab1a350c6e18d8d309ddb113c228800f00792d360fb80110e9a2d32775c013001e00444a94ee3863631f2770c227044a099c15c4edf86362e9276ec1f9078a0b9276bc74d0e9e2eda6d8cdb10aad3b4622285549a0317dc680436d972e033c66d897b0b5a16bc2d58a1503720db2766c085010601ac09e84a907060aec385827287071de43b8827287030e0c1c0806a9d93165c2ca8131094601aa604c3d918120b0a763c55d0a9d35be1be8d6e94f729ec51582fd144d29ee18a830314f53b0e3e087bf15393b062d0840f1b922ff2644cc891c4938de1508e36848309040084ebd8d4a114a75bc6670cbe1a5c2294eb386e60dc40354eb18d2e1032752c37f06fa01aa751c7b515d93a861df85750fc60bb41938d249d1f08e41a64cf199e229ba745c3491a213a0e39a8737001d3a062c389c0949f293c526867b1635293e3368687149d39de591868714ad30a658a85a1160d016e02d8c28973b016c5ce4b9580b62e52004c05b001125ae02d896a92d3016c4b4496580b625924b0c05b12c1)) (q (ReplayFast.packedGroup 6 0x405c44f82e1182308f436842e1a02e07fc02f85c30b6e133c21586b30d3a120423f8f6d201a0ffc2008f11100240543348c7720220f3400c8017077a066c3c480c105c20cfc6084c7787761e545908b41166629545958a8f18ee2b0280bc1ff201a10041ff8f6d202a405c2ce834917123dc280bc1ff201a10041ff8f6d202a06047b88fa116c21cd4009501587820f0c00986090e7e13e2809c6ab0d661092788c1811e21404680883cd02fa06042aa5011877a153c3018fcb80223f2a806c05f0a5e4032807c6050a9d403602f900b8c7e315a804cfa1047a3ffe36686d109521d620ffc63f03fd2b762c686cb09ee1d623cdc01709561e6a563cac715ba335c5724ff796322bac53b8ac51d3a28f26c8c5b900d5351e3ca8fe89a6f06bc03e494189ee004a0ffcd9100be07fc2c68ff7030214bc4a049938c1240024a0cc570032250400941ff80be40240ff85bd1ff111ee11d8d47002107fe02f8d9103fe40242de847b099e392c7ff899307720edc69b49938b7a402c80686b50d4216f43c7835d86ba2aac5618a7506b2264a1aec35d0f6e2902806c5bd0b66205a805c3c7078a34de69b8749200134de69b9000a0130e3462b80170f353ffe02f8d9103fe11ec240847f099e392c3998b61085214c42de8d370fea1fb434e86b30cd23ffc7d083c904a605cc08b878f139a402470349cd9b6e273456050098f2e401a703cb2d167e381c52b50078f6e2aa2801c7b715413ffe1e383c5200107fe267842b1c6610942df859d002e07fa4c9caab15222b0c5968b3b1326295a7dcc7951a4536466c8805f0b7a3e7a3cdc79b0b393c4604181791a3e16726c8c05f071a315c00b879b1f72167266ac90b10521e542908ae68f3705540ffc1790275017e31f90030f0e36448018ccb19aa017c7ff8ff50f3607fc78884151b313c466658e330d9613dc7a78f109b231f8402f427b84f62cf202fd003199633543cd81ff1b5a2eac03e807f0f0e28646c8879b19aa3b2411e805ea00b0bf43cb500399aa1e6c1c686d10692166a7dec6af0d421d6266ac63f19a93ad60078eb51a2d3aae3db8d169a97352c0074cd58f3607fc66a87871ffe07fc3cd8ccb20063ef47558941001d3ef61e783cb0b2a12a47de4eab83fe1e6c66a8ccb2006401420a8eaaa00b38cc2cd813b00ca346a801cfff0f36332c5bc90019a2e1edc50c4fff9f421e6a7fecb411ff71ec459f4ff99f4a3fb266ac38d19aa3fdc7fc89410b293fe61c689b50b353fde14a86ca8f3718fc3cd42df85be24d27edcbab1fb616527fac00f09de35fa7f9caa91fe31edc59f4fef8aae153c2b584de9fdb2ab43db8b429f0b3e145a14feb8eae025a7f4caa91fcf1ef45a04fe595563f8e3de8b428db32cdc36c8b3c9fc31e5449b42e1822e0b8408f4fd9810a0f223cdc79b1fb207fc7a081391fb61e1c6658f7107822ddc7efc0131fbb36a450c4fdb9a3e100403f4fd98f363f5e3c38f9e93fb27f452e4fd59c5a211a7e9ca9305ee29da7e8c43711413f2e3018013001e25527e2c44b00793eee2368d829f1b1edc5534d8387fe114a643c0a501d9211e5508aa916b22a9a3cdc79f1f760e346c185950fc21e243cd8cd503fe0e4c20386691f1a211c7e283a907c6200c1f381950b3604e46b18fcb0026180c7a28c87023211fc2bf4fcb884e257c23f89549f8b16543f08cd5102a17cc7e28f8a9f1b3eec1c68d830b2a1f842eb87890f3633540ff88010eda1de43ff83cd1f96004c2cd860306920d140988d63033606547c684130d6601ac7e7c1cf04e53e3610c86690afe3f3c7e887951f1a2ccc5698af70e4e33fa7e8cb41165e30fc56b4fcf8cd21a7c333804b05c6045c7c587b9159e29445718b1d1f9b003451a4fcb871a109c23f859b02723f264aa895e9b071e6c7dd81ff1b063dc2774c6a31dd13f1e007801a9f8b004c00782de9b070e3466a84070cd20efc5bb898f0026003c50c8427125e23a436f8d8312062f0c3ca8dff0d5e1a8435a801b1ae621547e1c1dd17151e6e7dd83ab07820eec7b887890efa06547e086690f353f065a88a8f05e22b025a8cb4916a11e6e7df87b90f362cca7dfc79b168126d6009800f136a10a27dec077176e0f8c1744fbb871a16547dcc7e11c5338a47dbc7bd0f722a92714ce2915593e8e0518fa29b0f2c945758ad716862cbc6c38d6d16313ed65558a751586268c52b4fb3884e10ac00b89b49edb11ec264842a843311b41ff842683ff07fc66580111f420862211cb2514ee2a4c52c8b2f158a361c17983651315086621181ff0432332c00883c119df1e1c7b8442383fe332c21180108d8b2b5461f8b2c88473e8410c84230f0e3db2354c9c919de2c8a211cfa103fe347c3f08594843307fc00c86c5043219047d48faf002204dc0c085991a3e128c12284230d9a1a5c35487589f5f0a447d6c23f035d3ea61e083c30021086636281ff003210a41c6842700ce01a45f0847f090216540c0801100ee08fc1e082190d6a3ea2677cb350dae2cea10cc18100220eec1e083ab047e01dc2eb80150cd23eb43c480c1035e074c10c86b31f5e03c408d8fab1f622b0457b8a8f19de28e27d8ca7b0f2d3ebe2f888149f573eac5a04fad97c23dc27d5cb25158a2cf454982fd16b13ea60d781d30f123dc27d3c7b916613dc67c38f708d8b18fc3624fa59ac2) (q (ReplayFast.packedGroup 6 0x8fc0f382ab052d3e066f482bd1f5618fc16f88f500be19a47c087e720ca04c41a084071f721d0411f834d0fea0e44153829703e63dd44a0c7b312813e0602f903a9bd30af48328131026e3eac00a863f05be23d402f86690d721adc23f848108da403c81d85d70c1217d4008823f069a0d5c7c0837d1bd201ac0cd841d018225ac7eacf4514b640dc08b879715ce2a3c7ea8af69f570af47ed8db91afe24bc84682bd1fb636e46bf807d0cd23ee2643c03900760bbc17b82eb12790b7e15e805f05be34fc0058c87048a00446adc13706a9321e31f82bd0cd2321c7f090211afd321e16f8c870c7e0af400586691ab6366409c8d7f1fea0e340bf8535014d356e5d58fe0990f34fc02f8c870e8611b46a184528caf35fc6cc42df8c7e0b7c34e84270f0e18fc15e82df0d3a109432b8f7092832ccc47fca6f1a922a2a32bc69d1c6635fc3348b770e7218147dd89411f710b7e31f82bd11ea017c16f8f41026e04e4677903b0c0a18247dd865700221d3c4e646578c1223fa16fc63f057a23d402f8429084e0e3410c806700d211fc24086a51afe38542ca80c103a6195c16f908f0be613dc7b886671942356c1ba819b0676047c52d8fab166631ac51a4fab8f723eaa847cfad03ea0042846c7b91269195e30488ff1f5a195c4e648ff926e23fc01d803900fa4234474421384260a5a846c01b1eae2d62703ce0714ad422e03e807f00f63faa747c06b06e23a3a805c24506a923d63c7900b0f0623d2748ce911645422600881f31f5923d615e878911ea35fc3348fe117c23e022ccc1370bee16627d6cfad0021421e09b906d80223f7274bc7331e9936065f0807f19cf1b2c82c875891eb18fc1c642bd857a1df447a4bd1810a3602524c1f905c923d647a8ff8948341647828ce691eb0af452088f50d2a1a843c0842694831f9415e49fd9482297247ac2bd0f020af420386690c7e109c35786b50fe223d43c18a49154227f468a8a98949341b43db8b2314ae3a5c53a48f58fde41f43c18bd115be2ba45708ae514922ac453186e511e92f4684385ad1646295c5618a75036e2f444d1505f95c2417c59650878f6e2c5a15ec63f057934a60ee8d2899e72cb457c8b3b162e33cc56a508581ba2eda841c2e501fe0bb2840c075176e0baa83fc0a5007141f65558a9f0b5a2a6283bc17f20ed41ee7be8b40a0f305dc2ab507782ee166283ac7bd0f622aaa782c4a91e0941ce12081ae803b00e401d801c9df712a477d507194ee0c24562506f953241b63db8ae8a08b020c82286070b2d41ae83485f7208a165a834c4a90be6165269bc6cd13e234dc3ac5067954e1f0459850658b2e166c3048d1ea0c71f0454d50618686225c4604913922622a212bc76904ae1d8a828c7b71535408e007812f20a922ee45d893a939b025c4a0cd9f12010af68168941057a408470a42bd857a40b43c389cc9d07028401c49cd92820e348288594857b40b44a09023057a17d471442bda05a25048118e8300be19a415e86b90f0e0e342cd8e290c1218144b587890fd627327eac97b1471273681b9060857b40b43c382bd205a25048118e8300be10a4213838d0432019c23f86a50b3604ec25880150aa6185404284f70cce1e240fd82e705de3f5215ed02d1282408c741805f0c12181468f859b204a1e1c7dd86690852109c4da806700d211fc24086a50fd61d3c25882bd0336367c08b824b052e07e43c489cd20c3211c3ca8f92a0bf16b4587505d8cd2416e3ca8ffca0b31b2c14786d0944f0bdc1878a26a0af1ef45505055a08601aa826c7bd154d08de11b904d00f9414e12386cca0a3315c214838d00ce01a42cd8d85002a346a827c74b1b6541360f381aea09740d403e5049837606ba823c56502360ccc0cd504581021d6481749ed93da1f22821c74b046e1b32820c13500f540fe3db8aa2990f3cec69f860b0fba2454366828b012d25ae4b581ed05ca0bb41938c86a07b1d3c0f78666a0771f8c8148594a07317c42a750379f82296a814c4f11a3d226644c83429d0740b44a090290f0e10a41c680670b2a166c70a86cb1d06361281ac2410d9940ce70a84a3205e40cc2cb502f825604d4817806aa06717dc40850258b2a40942cd50319c1623a2817cdeb00f540b6334902b8f2a3fca814c2e11c51409e17382e5007207cc5db502582f63e8a811c59520431e1c1c6501f8f7a2aa280dc1f905d925ae007896b00ea0bb2806c559180d3c4609a800e884b38cc21284cf0b29381e0db8a74928316f462b4727801e04ea38ccb3f14ae2a441808e0685c31f9c7cf405f8c7e017a0ffc1ff0e3a1c6459341ff96521c9c598405f80be14bc0ff900d12823c4420082e100be133c21586af0d6a406c80ec77d1ee1406e00c83c1075e31dc15d859d02aa0d241a2806b04e61e0c0e75019877a0eec7a84e918f662c72170c63f05c1146e1dd8e9085c307fc80689411e220ffc200805f099e0b8480d85b30b7a105428d86b720323dc24a0c4010da23e845b083490b3a06044a0501b80be0b842cf84070cd238fe66a8f970f2a2ccc71f8b38a0330f0400986090e9a13e280bcb3b202b1ecc59850118d5233543198f9698ef0f04304801285c3403420081ff00be0b847188c1118ed3db654382f714d531de02f82e10b7a07fc806840107fe3dc43bb901485c3403420081ff00be) (ReplayFast.packedGroup 6 0x293466c8a86a173039c85bc441007942d63db8ac2a16717dc2cb41c38f0a070a858c59d02aa25a27ffc0d900713c4e7548f1303e63ffa857c55708ea1542848ca6105ee29f2531ca6305ee29fa0e1c1c321223fb2856c7b71559429e0978596a123070c7d24f13835a3aa25e2cbc505893aee7598f128387070c7b889690dfe1bf48538131101e3acc8488ec90b361b1c2548fb31d7642ae1d58f50a1530dc45c050a78ee2070a47ac8f5168142967188596a14712bc6bf50a182620e4284fc40500f93fd67fa8baaa13b40143924a0994122dda808cad5086e2be20e1c78503853f6e1de83bb002134b61aa8297026e00420e1c05f1a5a3dc40e18ced20223bec7ed90659f4206046ff41c397c2091484c84a309521b340e1806b0eb204c47d0900aa023426c80889369fb73bec67384ab0b1a128c7ed9064a02304e48468bab0b3a40247d084a3095201ac808800ea13712ac20286cb09ea339a84ccbe1048a06bc25486cd05261d6231fc1390c7e2eaa84bc441080942562cb85950262127c03550919b222032846c13917560e9c1a7859d1c6236440b084c50ba940861d38009069d2dc65b8807e9a5b1aac7fd878d1a593fee6768ffaa02305f48084dff801e37fa808c15f014d3f566c88ec89acb3e846b24d918b6a36427c8cfa118b13e06231855698b31cdc577408780262edc043432387520c8a504c4a500fd1a9e25280128c8301a4504463f8b3a1314492853b869e0d4c146824885bf09b41c842bd9e763e7a02fc6a700be0b7c267852f1fa9017e35382bd05be167c02f84070cd218fc79d8eb91f0216f471f863f057a017c3538f810fd60b7c3ea85bd113e3cec3f190290e9a3ae467b86410d2e1a6462c82bb0032351c29d4f8180be1a9c15e863f1e761f8c814874d19ee0b7c7cf84cf0cd2328c2ce81372119351e00981370b3918fe6a382df1f0216f444f86a7099e167c20386690c7e0e342158c110d3a38fa7c0cd4721223e027c2c90711f13e0631f82df099e0af4334838d01ea3e442dc806b18221ec47c246a785be1f34353402b939e285c5958a5500562c82353d0910c7e0af47c086a70fde03d2353d02121220b7c267863f1f021a9c2148017071a0af407a859d0b7242527c0c66920560b7c26790910c7e0af407a8f810b7201ac1c6859f080e19a460887f320213e0616f84cf212218fc21482bd01ea16e41c6859d002e408409d80831f02359c673502185be133c848863f057a03d42dc806b071a408284ac13b0106339c714509382aa16726a3c6691a8d424629782dea11b1e546ff50339f66205a810cc111ee1403e01e80390aa93f5634a86a108551a9e35386af08553f3613186d09f7f3e3459d4fb39d660d427aec7b315790af63cf82bc9bd30a2c33342bd85be37a47ae82bd0b3e101c334863f1c7d2ed61be8bb49ebb3efc16f8f5d113e0af42c7805f1f653efe3f38f5c805700ac5474fb3874e38a27aec2bd1f0537a615e82df0b7a3e7c02f8b5105bd0af615e801905be163402f866917123bec82c89b50026182c0ba8de91a36098c12f8d670cd220541fa82ef1f7e1e5480f4de98c1608f444f905a857b0b7c02f82bd099e3d745a8c58f074e38c2567c23906a9296e3018607002526d62f985f700250b7e3cf82de89032b3c5288a6f1f9a2b8a16fc2df080212042ca4847867e0b9a240c2df07fe100400b805f0cd2175c5a88de90b36385421390251b0a053c3c3863f0f123ecc23f8481201e38a430486050fd61f744da8a5b0cce07e44234a5b8cd21ae44b588479faa40dc52d88470f2a0d64560500f8fce38a26f4c2df16a210042138f9e96a30b7c200859b026237a43c480170f0e030431f8e150bae0ffc00c805f0cd2403c30486050bea004c3f390210e9e1fac81e86671cf61af40e7828b050a07e423f848108263f545a8806aa0431f9c35b86b9082601ac1be82a50fba084a809c24905160a3c333500f85be10042138f809f5740f435e4de985be10042138f8296a30d5c13948f5951e0e7c560476d83da0a5a109c235042609ca32bc2fd06022912213ce151e0a416400943479a16212a16fc79f1bd20af402f866916a20b7c80784c31d4a3d7c7ed8bdd1fc10b7e16f83471bd22d44782842719ce1f74365442780be0af48108b50868f0af46f484270cae404c261859b068e1db43674657884e017c15e8de916a23d7c47a86690cad3d7e5f085932015195e80784c31d4a195c3998bdd0d9a3eac11e837300d5195e807859306aa08f412186c900d60dcc7d590331fe9109e31f8de9057a017c6a6865720261acc03380690986109c6bf8e150f0e01f449d807f1d2e3d4a32bcb511bd20af447a805f0cd2195c7af84c31acd195e32b8bdd0fea3eaa32bc657098639927edd00f0b26402c1aa823d048601ac0ae8d991fb63fd2832cce72043164c1a7500f8b360d1c3684fdb82fe029a5eec60b02722e6c7fa4b519bd20b7c15e88f500be16542cb8ec9098612a411e863f084a392c23f8fdb20260d3411e813717560dc41368d37026e2f7480780111bfe21540b3896b00362d445ae4fdb91ea37a415e8ec9047a165c09b85950952017c334834d17560dc41368fab12c236840084fab8f3a24da7cdc1e7052d37a66f48f818cd23e6c7c54de99f5618fc15e805f20ca04dc6f48f810d6638cc5bb80110e82)))) (q (q (ReplayFast.packedGroup 6 0x134c2ca50df95d231cc53a4d299a522caa85fc3c3211a01ea849c16f029e1c9a82ec4c50b39414e01587e719da00ac829905d1a463d8c3b88f909ce3348c3a083c11ce22d445ee505d8056417475c506b895241448498b789e5712a4795505d805633b482983c1078637fc59f87711e1a3da211cc3770471414e01587e7205941464568f0c9a5334a454750458f662be2818c011002623a27c0c60502fa05e42ce90af1f01407e1e0896100f935ce0078167206235ca45dc00f002622ea213c4ab084d3e663f387909efb1edc53c4f5b94ba311c54a4ebb8f921edc83e4e8ba0a22be26e6cbad170630b42058c828fa7366c56a47018fc23a2c2ce42cb8c0a15a480780db215d09de5d68cf50e42193413b8764805700ac87841df83be19320e1c23d07122e2449a415181560182015c1c3005633b4590402b99da3e64676802b20ba054416587af0e06205402d901f0b86439c76442cb99da070c01586b920ba43ec02f82cb0fa61c0480f4bdb8c6a018431947019b9a12ac6e684a30e011f4e676805f005641740e186b90596411480f42cba1ee05466768b2b00562ce487d8a7302a241743e9870317b61e1c57b87af02821b5430b8a39142e273c4c287c70cd2161c57382cb10062b02165c0ad1036104438e82cb11c6244449480cd18361d9413b829f106a141c42042cb860e02b45e9888118e60b2c2d84bdb8be2430480f47d3a0ba16dc676802b03861adc02f90f921363c148358dff1f423d6c80f47019e0a0e1c73283ad070e39946b283e300ee40240088ff5006e414a241c5470a2e13ac3654389847a36720a8cced02a23e620b4c28b035a08020a8cced165600ac59c871d21f629cc50b89cf130a070c35b905d0fa6200c58a86690b0e05447be8af707121b5438087af0282170c0c984830ae62b9c67e87bd087210ec554813117b63aec0548a8f103605a447189110a822ecc60d416988221ef448286350372018441080d1013e218c69c812711ca05a44a687da89071f4c82e8ced165605441c487af0326170c38186d515ee070c01586b90d6e200c7be8b390e3a0ccc0248669023e047405480bb0f7a2b9c67e8aa9103610b47648407090e13a40bf86148713070c01586b90d6e417440180490cd2017c1c484830f7a2aa41ba9045217e373473284a921bd41161ba889f055a426c874438995ee3df45958b390e3a0e2467e842d090e151c80f8dcd9afe2f8484d893687132bdc7be8b390e3a170444f8cfd085a121c2a3851709d61b3c3de823d155105460e1802b0d721adc82e87d310060ccc024856902a2070c01586b70ad233b435c905d0fa60ccc024805f1b9a0e2401581c30d721adc82e87d319da017c6e690d914823c14251904521fd373686c85c1113e0e1c15690e9203d054638087af0b86064c08f811d017605445f88dcc87130dd41c383890946166c81284b10235414e0e8821f05520f943ac8f5b20a5373628b859b0b2e0e346e65101827201fa449c4d50a12339a3e9c7d311252e4e55e8b9314dd1f4e82e81c300561adc6769101102a1f4c2db805f21f23a9480f5101805633b440a905d0b6e44043d78703203e04c476485f30bee37fc1218352a20341742db802b03861adc02f90f9213641a483590ff9bfe359480f4dd78bc6375a87ecabb061229b287dc78920b943e628790bea1ef00ac40a50f58a2e121a795c99b21b523c60f38f2a8b63016447885b0a1e7255c10f43838f622be211cc23903820e0a015c02b21e333b45a050ef847a0d4a876c637179e1732873c1310b3613bc86f834ea0cb31c40988ffb851a0d3a791c2350699397e0098e5e9b6722b439b8db2865b0cb40e2821e805700ac449cced1f3100ae7fd8ced0056407c37a805f1e46439c37a8ea51cca3c34832402b805633b47fd901f11264302791c89f0b1a3042449c2af0dea224c1be90e89ce3258479189370df222b42558e311ce1439e25190e6a1d73acc73250e9847a36747a58936a1cf1ddc26a50e59e1a43940084eef80323bba872c7372069433e3db8a9e9e9706ec11d82729ca712ac4cd4d9b8f6e2a5a63ac4a317c12e46251815f00d523d68468c75001d224e2558f0d1f22351a35dc1310b390b1e7a5806a80571dc46768f991ff61e1c7fd880119da407c0e186bb19da3fec872805f219e1f1c22e875b06821e2453982c70ffe2c540158f5b03020eec7868dfe858f33b47fd81c30d76017c867878914e60d0487287c708ba1d6c3ff8b1500562e447ad402b94aa38f459081b715822b9c5958a17130a2a3c47a802b03ba394c4bc84110e562234449888111fa0b1c4ac851f1b35439640085d70ffe41ec02f90d9203e43041be823d1b3a24dc6a68deb17220d4c09b8eaea1c704dc1d390a49e472584791893697230ef41dd8dff09521cd45c886cea1c304e48468bf106aa181c121800e9db72f846a684a31d65061e02c883711a6061a283c72b1db5061e5b28507030d437e1d583ad1bfd43761de83bb1bfd436e7188ec8a1b312ac84b50d7805e083286ac6f70946144420e85bb09a9434e046808f07b943460078d72a19f1bd425185110b8213527adce651ade3d6a866c7b11435432e3de8a42a19335bc44f50c78f62295a862c80b13dd430e01a80330ca1430644f8ec8a17f128c26a41cd84c2073226ec4dd07f142f61868796a177) (ReplayFast.packedGroup 6 0x1b5c5ed4f5b84b6205a5cfc25b173e3d6a396c3a10e5a1f6a5cfc25b173e1f9c7f390fb0f7a2b1287dcc471c751ca639490f583c6193286fc7b9158942e612d8f92973f096c5cf8f5b9eb62aa25cfc25b173e42d2857c6f31e192e7e5cf8c471fe1096e3be825a996315446588556a083159c2a890b90a9d2ace5758ab31679357655b8abd0ea22aba559cb2515f62cbc58c8bef15ad1d4636b89e489b335746008750873315f4559439786b2063405683071bde319c13f8399072e21fc4438881185a23f445384d907be2d9414f8ddaa06341640d586d084b71dfc12d5003891a123c73784f51fb33f643f1425b84b63f943f7900284b7096c8014c9185f63242801cff90fe2400c0138ff8a0071e0c730903f2006001c3db8aa715322a8441f907d152a297433580c71ada39744a18a97145239ac3ae8a42a0071fb47fc4f8d801e004c0ec911500ce131409d85968ebb15f402480f50eba123a7c0cb170f622c62721ce61162d33565a18c89958a28f472e8a7699073dcc5618e9d147519f633e8a4c97df10dc2818d0e93fb005c88a859c9323103c68a49878f7a2cba04acad715d6279458c4007800e1df404a489b9912343204ac09521d1208e1508c08812b001c3bf809486bb26444bc40e7976e003c0ab4095800e1e04641889b000e3fe4073809519aa1ad43f8835c812b320c0738ff91136001c04a86b510462aac5918a57152229d417981dd0fe22b0c4c38bef1345208e00386b50f6e27f204acff9000e226c334882316462ba43f780949047226c7fc80070fde208a073cff9000e320c44d87f101ce1fbc7214e0f801e23a2073c00719aa42bc2b380e701d2153c2228441176e403c3d583c51c1d390e3348f8108ba1ad47c68aab13a6286c59d8b2314ae2c5c57c8a751c0e2b0c4d1830505420d64442887f110230244388bad185a229c1cc8397041a138c4cb8e429f1b400c35a86691f1a1b943db907d14862a5452e8e6b1286031a7c0c6691f02208e80188231f1a1b943db8a9f1ada2a5a813c5970b2a118c7f742559312286c59d8b2315aa2be47e882549fdb0a441004fd196761c745a14fc7a1be28ea7d2c4d30e253e06591809515d1394601e807f21e937360ff8717166d335666a800699e700447e34cd58f520d7a641c783000d0956207884b1fa2244437486e704a9096e3f78d60812b2c5c57c8b3b1436274c4c48ad5081e10dc2818a3319e6343c2f085e5118623044828bc3178218cc425825b01292fce00790309137001c3f6889b1fd9244e0d4803a9137001c3f68fa4912f3bdc813435f86be154212acbd30a420954292435f8a9e118c10b4255829616c2127c2f314e5085e2ca82550b3905960e38272800f001c3c2902c800f001c01587eb205902766ed8dfa800f33b47ce902d0f12244c8168ced013a00ac3a587491bfe2b045958b2120a61ae45548b3914e6225c57b87cd158229cc1ac874b0e9237fc0b28715142e273c4c286690b2e16546658afd025605dc251819f042e01ac5478fc1049e1e1c1ca889b15ce0b2c4ee88a10c96102c2088911000e22041af8838922740b43c4891295fb36b48208596922740b4676809d00561d2c3a48dff15822cac82986b9167229cc44b8af715522b04539835916421b9c374874b0e9237fc0b28715142e273c4c286690f9a36b42cb8595199604d40bb8491126e067c10b8a8f1f820e543c38ae70596226c4ee864b122222042e6835f0c6220e4427800691370a6c0f1891307b1225e82986b719da2aa401590fb215e037c3f485bd01d228e458a8ae7151e1d7e1ca8dee813b33b404e8f9c8a3f1f0455443fd8a460d0e0578150813b00ac81687eb01390b2e06880ab1ca102768168ced0056225c6d68b790b2e16542518789068633b4015889716f240b42cb87af025637fc13a86d515822aa482987e915fa2a3c1ca8595092204846d6878715ce2c5435f8b2b16421adc59c8a17139e2614334858714e63f041ac8def14720b2c57b8359072a0ff428f881b21da02ac0dc809c8a3f102c28f82c5110a320c43f43fd84fe02ac88c4343a05e408c6ff42cb8cd23e0485782cb206a031425886d505b205044468905110218cc31a8151058902761ca809d223216bc2d5883517b6240c5e18b83185a138c1ce8840834733545ed409d872a1b9c04e85af107220d443b875f21da06cc0d18007068610e41fe889a8ebf147c2058061058a001c604888503c21d7c5f9409d872a09fc6e680af00c220d404e887703452bf688791111bfd225e3e6902c813b0d641ca8cd50a4218cc46a86e71706225c41a8afd013a0d0a88cc27f015e2f6c66a80611b9b173468a88851b9a21fa641cbad170630b464151178f822af288ac4f1095d444e55e82fd15153f660418fd8a2230f143f14f819f02350a887c3c70fc544360418017094a04ec2ce510b863a03b2884c4f509e2101403f5107810602043aa50b1a20a36442ca492d8e9224b2680cd911a02165244ec4f51139326e0528c9b0b3a13142cb4eef8c8212ac6d690b11ddd408e81a902300f94416254899a9edf3dbc3f15103895226ba84ed09d131d0e3e84080dd042d098e43e8263071d43fe0b9817d023943ee2cb8177215d3a3600780111d1a23a25ccc4a3173143e60bc87e2a1ef0ab41fa4f779eee2cea878cfa30a6d43a681f8b2ca1cf)) (q (ReplayFast.packedGroup 6 0x22cc05788d71c36206c25988d50d822f0c0d28b8a973f0f0c56c492d925a04e45cd4ad9826e402c56c4ae387823ea41e180131c1d2b66040860b128e42fa4e4c3c107861c924a3c4ab1a8d24b63a58243173e12ac36943fd8c123b9c254874916ee16743208fa506921b3a160c17b0f260b0457c8b17165a2ba4561898913a6286c0138e751fa22cec5a18f730cd6235c67e843b08720ff444188e519a6017460d80c503aa2ecc04982e905de0cac1948a3b1c0e336a1fec66b19fa10ec47c892b129a076c39682791082346441a42c182f6204c0bd8ae3058224b44e48e610f6616b45988b27157a2c744e38a0f018e250c48388d917f20ff468342c195c605ec3c981511cc21ecc56c8bd1128e2f6c1608b1d19062fca5edcaf519063baa4a3cabd19061c92160cad90b5a0d9472e89470582250a5e8cb27190621524a3ce870f922cc46418db285830d942d6890711b2220c4728f0f1c36148c6fd8e45058228dc5988cc519060efc1958bd105cd0b061b286e50cd63a1c5fc8bdb128e0b044158496998b2a3450983430b992b8e0bd879302a21ecc5718c83198a24b65bc892d1a2b19047d24cc595b239e2641c3c10e962bba5e8cbb715b3182c84946af82920e9c56c80a68ce30d0c161417b8efa03e43f68bd102f613a42798cc509de1e4c0a88f7120a23c3409886d50b36167c3d88b17165a2ba473a8c831af62b54357857d2072121452b8e07080e19c2662c5d7165e2bac57d8b19164a2d0c2d68cc51fee2b5c2be86af2072121452c8407036e19c63388d1497a31df43f6817b0f2605447b886bb89521aec828417b8fda1df43c98151217218545e8814902f605fc0c08d5906aa0e9c2cd839100ce0574053906aa1731df43f6879302a2424c886909321723c2a886cf4f21733dc44c5cf910df222b47648d5920c905660cd815920c9108e5628a9305e20d945928b2f14b2108c4c586d51f21424e04081370b2e16742628d590c8217541a9815f11ea41ae83584af00320922835c4ab048a01ea827c7b1152115ee2bd8c6c9fcf1fac7f84f2d84520894142820082a33cb40a88fe71551407e2c6889f0fa2413a7f3ca730f123fc27f1c8d90a453d6e7008e289e5b054407c4bef996e331c64841a38f6e3d6a0a8c151107e2aa40d185f51fcd068e41f8aa917de20fc55487b71ce6068a4c3c3271e59068e41f8ae7162a2aa456081510b0e3f9c3db8b3f0fce175c46b8d230f82068c1778305119629541e28ba4907f054441f85f5130e2ab43fd9074930f20fc3fd8151107e17d47f1497b86b225ea41fc83f1546261c55187b70fca2cb241fc83f0fe2407c55687fd20e9407e3f887fd1fc71edc7f14e79801e004c73c483f82a220fc80f90478efa2aaa80fc151107e407c3be8fe2a07315f402486b51b5e18540bf81751a81407e0a8883f004d3f0e38b87509f83003c009801112453d6e3f28ae89cf300444a549ed8de63e8241fce790f6e2a643e3907d153e175c54a88d706ca1dfc55389eb134a20fc55089ed0cd6250c48388d91eaf37ec5ed4f1d899a145a73cc7ed1ac1376e15681c70ca105460a88ddb04b62aa43f48fe69a7b15e42898d3c9bb7096c7f9415184b62aa40a88bef8f6e2cfc3f58fe6978336ec1cb88371bb638621cbc6e91cf1054612d8aa90f6e096c5958af715520afc1cb8ad3086e161c5608b1515ce273c50b8985167e3c7459c90b90cea1afc73a840f18562fbc461890517a62f0429280ab02960b040a84f1d84b62aa43f38fe69d1b01247464ef1860a377a198cedf066137365db8dcc98f731ec0e84ebb862626aa63cc08d18f1212e337884a9b7f19dc7e14b958eb62e5261ac37918692da616c80d301a22da230ec3070c39061e6df818686db0bd41b648f5827223d2746c573208d37b61838dec86bb0bc41ae4e518f8e3aea1c7c0371ca10cc6198838e9b9b01d47ab4c7b92ae31ea44bc319112d09de335827698f3007c77846c78d8e31e24f4c60d13d12e761228b9c91af16bc46b4db380263a3263bc60920d5303678e811897fb16845fe44e18c0a13825eec0651b652e7e3a5901e865b0ab41964b958c8e37325c6cbdd175527e62ac90388f371e6c6d644dd830231da259c4b309b9232e15f8fc0894f021425348878f1e30321fcc4b307f121360b78b8c909309c45ca41df906e20d45b281df1031194619989f88a4f13f430f4497811a023c1ef4397973e3d6c12d8007130a273c50b8ae7162a2bdc5398ac11fce2ce41ac8397147242e429384970c6302bc2d7827e8a4f29cc1778e3d1f82295402485270c62036417383c7078a1f346a54631926e36b425585c3113e167410b87af0182443482190931abd149e04c81e9078a3b82271c5e5096f062431041df8e42077a24bc6bf0b0e1e140d1cb3906b22b9c57b8b2b142e273c4c28b471642054405582c5110a21fc4438881174e2eb46168829114e138c29284b7092e18d437481a30a4d125e0dc863104ee149a0a8c35902a2221443f888711022e9c5d68c2d1052229c5ed84e31b7612dc37488351082068e390827d0c9905461ac82c5058606e40d98151092e1b9c2d581a2892f0d6441a88371196206421c884d115212dc24b89170ca2192c13e871f8e3e2d9224bc865109214f42f08496909b10e44728cd3109a138c24b50fb9672285c4e78b471642) (q (ReplayFast.packedGroup 6 0x12ac5c486d3012b1b5438a827b0f622cf404a8b2484f72c8c59d89e515a9021e02e80f502f603948138d15213636648708139075a0eac5f8808682f703941d487fd00ba0c9460c80e905ca05ec301908113e22bbc7b8417b82f603941d487fd064a0b947b890eb00d2128c76484d317c23aa20bdc05d01ca0c9460c80e907522714172854b1512026403a801d094a112c2ce859502621ff42ea84cb099e13e44cf88070b9d0566070832b04f6372a08fc2ab01cf07b411340e582f61fe47fc817b00ba03943be80f90f061dfc0ac80e70c06181c1d2811f1ee10e961d28b42823f1afc1a0875b0f622b0c4b7811e81cf1df43c1805d01ce159c0bd866f1ee105663be878302f6039c02e85671ee20564639866e873f3fec1a9411f95d22cb44c48a751586295c50d8a911eea2c8c0ee84111d7e223448288811116379c4ac86ee81cf03940bd805d0efa03e43c1877f073e3dc41a080e71036180c303811f074b108c785411f8682047a1cfc77d02f63dc43c1877d00ba206c301860702b231cc52d8011001e1e9c0e641598776316208fc7b101cf2ba45918ad5081e3dd2072c17b00ba13fc3c180e515d62c6408f877d030e2d0c1cf8c890c06181c073411f81ca2c64575805d02f613fc3c1877d09663352073c5670f060ce402480e7055605646608d41023e0a2c06d8f5501810e7e3be85670f060e9450e854f0aa20ce4849844101b62edc4aa82ab03ce3302072cd3b00ba05ec27f85670f0611743bf82030efa03e40c384b317a219bc30387090f6228ec5618a9101ca0e7c12290e51bda22b41ab8c708cdf262c50e855121262eda259c77d0ace1e0c19c80490966262c50e909301cd12ce02486030c0e039c62c82ab00ee33020c3c5670652152c6588a89143a03a45db40e58eb62ba45968989147629d45918ac31522286c4e9839f096637b447c894d06ae0d841b180e50bae1cb43ed872b030d03962a88ab3201e03948708e5d051a367227fc78302f61fe427f8b4316322bac3bf8b25165e2b5c6b686d51b0e017440d8f911e1a181c78544ff8f063b843bf817b0ff23dc435887f900ba1e4c35f80f91036180c30387091f2a19bc19c84ff17a119be3d88e7515862a4456a8a190cde103c62c824305563e4403b88ad044231c40d8835721d9206e4c58d6889ff1ec43ad8989147629d45918ac315222b5450d84ff015a0e7c337840f0b5616bc6f683610dde206a605c1d11e5913fe4c48a3b14ea2c8c5618a9115aa286c056840f031a0e7c3378d03181637b446d84ff06c20d8c5d386ef0c653b8602e817b06522a243fc87830a9635a47b84cb18a960ca4654855719620b9c0f4859d077a01dc09c8fc48a970ca4544854b18e535a635d9093010d152e1948a890a95326e2a785511566111464d4d5d85160a441a64d3b90c605ea697c48d0916132428b4cff80ea3b8264dc4df186f167461b8596874b154450e8c9b074933ee36b8fc31a5e291a2a5c6030c0e152c03a8ca898e7180c3038fca95130eec5d24a7d95162a1c5448a85151a3f0c53e4c1f957e357455c4c0f838e19125cbcc0f14292ace2a785510806137c2ce4a41a132359413681d2946734542cb8595026e12a43638086931b09bc0e9485f8a9e118c2ca43a58aa2287484980ea87070a24113436d84e20e421b5c27115b90da6268842a853b09b46b2427b80ee0ba20e6c03900760ba20bdc77d102501760bd87f100ba05ec57d87fd0705034e6b481cc80bb05ec403878302f61fc414e817b0fe205ec3fe877f0f2605441a08f811a6a01742d680f90f622cbc592898d13ae287c59e8ab30cd61b94069827b15260e941b440d3967a1dfc59286e5165e05ec3fe8f811a6a16b43c9815107520c9460c82e521d6031403484a31482034c52c8f1311163e944818595185a34ea1b4ca3d015a0bd45cb8c73103609fc2f085e511b610441b5836904ee210a069cc190752026400e80d90c4e28f41ab8c73183e1f2202ec77f1a6a3e040bd879302a20d045968a75164626245a18f731436274c59d8fd114662b5402e904f06da28ec0698a57074b1ad481c875c86db32dc47188eb1102217c1b6405d96860ea41928c1905ca03140ea805d19f6306a179c4a90b350a760bd81db8ffa3dc2069c2f303ba19dc60e864d19fe33f406780d31222245c48c8bad08762f4c47e8875129e386c0ed83a5108206d414e88349d0b411457a4e698f622cba36cc6d9165d397609c83cd001e3fd41a788491e192b6649680111f522b625dccb9900d52b763898fa5177129062558a410e263e942688dad1c2a364c30a4a418956290484d905915ba03d2722ca910f662a2a6dfcb27172b1ecc596453b924a01ac098853a921f35fc49a46d9958a2d0c59e8b371526296436c8b950cee36fc4878cb482f71e0c0bd4e138cea3a12707c92d1dce2b6442a4d1380ea2edc689898e8e031c043694db3874e092268cd04f152520be281882e90c71fe47b8412790c6049a417c96d0ed106d64178835005e06d41064cc58872192a5edc13106a92f463d88b1682f71dfc3be817a978325b441583dc916724145e98bc0830f0634709818690f339a44454629873e0bc45b444b391b22164441861c858300d401880330c5105ee0bd879302a20b0453a87b114ee32cc49683fd173e059a0d2c4fd0e2e19ac5b28e2510f2) (ReplayFast.packedGroup 6 0x128c04a8e6505be423a1aec2a106b9173e2e7877f00ba1df43ab880990123dc23abc77d0ead202669f90c91a291d5e02e85cf0d631ac47b84709810a020c35385948d632eac3a28dad12c201fa2e7c77f00ba1df43c1908d21261ac435085cf1a2a3564377834d1fd618ac11f89828d631df43bf85cf1a2a1ac47b845cf8efa173c7b846efa11a108c00586d98026004401e85988d63423402e8423001619be009854a8c57198c32e82930ead173e846805d084636b42a586a10b3200f42dac9610e8e00422cccf1b1399152e22989cd0e8e3d42252c65f03ea06b46ad8e4088af178c5e58dd684b72bc45928f650a7907fe33189f10cb9061e27884ed0cb9026e32f84f50cc5017604d87ef00b9026e02e879301f2026c41f85f104b5026e02e880900ba201404d805d0ac617c42a58a1d0aa215dc5db81870efe1e0c3be84571e8e3abc14384a5193607fc35a833913e9129612a8fd5201226bc032836d0949115e2f884568aef04dc0be9020830f1e0c3be9041030e03a47ed9089039625641a6454b80ba201402e809b0be2323c231859d026e158c42f8d910efa152c5b9899b1ee1152e3be85f10f06115e22b8f7081370174404805d100a026a27fc54b176e1bba04dc77d00ba026c27f8f708a970ca454444ff8efe17dc3be85f31ea21e0c27f82430aee166452d8eaf0a9515de1a683550262163c2c9836d1565026e3be809b1ee1112e276848481371dfc3c1877d00ba026c12a84570896296c14a854b8e2609c44d784a58d8e0e7a22bc255204242340988e650b9e0db416f90991b31095603485b51d91026e02e82550aee1df43bf8d3501f2026c25284572032142c83484a90b3e16d46c889af20121c545b986d50a961ec45978b3d158a21e4592454b8d6a123402487b1158a28f41b2830711b9115e02e877d013609543c190210262358c22b854b20d212a42da8d911cca0db4608454b9ea2090c577834d13e225da252c05d0efa026c12a85770efe1e0c5968fd1094a406428590690952167c2da8d91135e40245b986d5141e1ad4242848d080e01244f244a58efa2cb47e8805d013609543bf87832042358c22b8a0f0daa3c4c17684a505c9115e194896b05ce41a43158399005909563be877f1a6a017430b858704aa115c2eb870889ff0eec577824313e2309417682e50656349222bc77d1ee2161c02e86170efa1dfc69a82550f061ac42a5845708b213fc6d6454b8db2152c2cc844b14b610ac121871304de09c44cf8faf1b3a36622a5d08d12fe152c3378d4d12c213fc4f8896e8db31b642cc844b14b610ac121871304de09c44cf8d9d046d1b66846897f0a9619bc12289611b2213fc4f890488d63161c02e86170efa1dfc69a82550f06026c33785b91b2208f427f90190d6242341b682df0b9e34da27fcd91047a16e42da84ff09521ac41b686d083ff07fc36c4b719a5a0d341aa8269214116662da84a30b323abc5c383cc956735fc2138d808cef19dc65a444b879a17dc09b8ed50896340252dcfa120120f346c885f71d91290624f84d49467004c008800f1b5107fe35481ff0f62283a43cc87914b1283e5968b2316762b0c53a887914ad27965968b2316763f1c4c5c9091a0d26265b8841700fd25fe2fb842292ef423404285cf00fa25be7d6895983962f6c16f467d98a219f4565448189022c7233ec67d1635251e5748b2315aa29d452b800d1475222e47990d117e63f0473c800d02cd210e13781d090373c8c03547c984ca0db41a947a78de63e423aecbab047e08d484a807c8af70cdc0cb857a8e5708f44b486d08e131ec45978afb15ae2cf45928c691aa23412377c329195201dc17344ff9a6a402427f91028d6336441c48d4d0a9519be5d5859520d23b242a58011173a359413690988b9f12ac6d68d91109230422a5cd99095636b42da842b135e267c884845889ff1b5438a87b1165e2bec56b8c4b164912ce3fd8f70894b0cac016444ba01208f4424835284ab2cb45918c2304aa2cb2211c3a5026e4234805807a874b02040418946813704dc1de83a71b2242ca02ec05d010e1fb4302809a81cb020c849408781ca1ff40438ff8866b019c032871284f725fc4e38a0f108505ee4bb89bf140e210a043c27b010e3dc204ac03d0072155a043c0e5100e0174043856704f605ec07283350c06181c04a87830efe3d441d5824315de43ac4f880690946074c3688fad09a243647e443358ace153c2a8844508820cd41228f490f061dfc7a883ab14822bbc85481d31b410cd68078e8321c20eac47a408781ca201c04340958c0e180c87083ab001d021e13d877f01ca017469a8095010e09ee3fe80e482f71e0c07287fd1ee2017421186070c061dfc07287fd066a1c340bd879304f6159c35a88071f023d441d582a904862bbc1a690eb06aa27c41ab83ef0946358c110839919ce06c426f86d50aa610b41d285ad0f92250c4838e690f622cf45fc8b24874b2cb45a18e751676387c1d2427b80ba108c3bf80e50ffa1c3440380958c0e180c7c08f5104f60eac57780951ebd108e07287fd0896108c7b8444b8efe017407287fd02f6159c35a8a1d100e15443ae84df20420eb4855442381ca1ff440380878efe039402e8087146609145f08edb0d9a12a41d58758874b29d45488a3b05ea336a13dcf811ea20eac12190e11b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc0ed900b00ba1ff40bf80810bae197433181fb0e1a152403d8c25014e1b240548e150b3e16d43d88b19167a15ec56b45b596762b5458b857b904a148a2a4c4ab080a0e9470a436b81260c8c30381c1030204dc0ed900b00ba1ff45ba85f702fe175c1b5807b014e052487580a902ba128c0618e152072167c62b84cb1c0a10b42a487b115d630bc57d454995d230bc57c44b3864a1bb219bc04b0d621ec45748af9128e30bc19b8e0288571c3435887b116762c8c56a8b171856309c66b43a5899e10aa1b5c1db0956024c191805d0382060470a8443080a133c875432380ba024c0e081db0ffa0c8c3cf87a511ba07fc30a844f0a9243844aa877f06d60042191c05d0f061ff42f885f3074a1a8c34a86a106d6012c03a8bb711160c8c2bd43a58be623740ff85b50be612cc1d241db83b6070224fc593093e3eca0e0c09300ba070434d87f90f4a1abc62f86f900211abe02e809303821a6c3d287f90f0620143988ddd04aa3d3409888130bee1abc41f84ab1c2a35640a4481391ba12cc720480590c607023d2c4f309ee19720e0c77d03811ac657d8b19167a2f5c56b41c181261ac40e086f9826e06048058f708383017404981c10d621dfc008836b1ee11ac602e87830382024c35886950df23dc41b58f51026e1abc03d84ab1c2a3454365805f0caa267a37cc05d0d621a540e080931ee21be41b5c00b0e8e090c369859306d60e7a37cc5f71ea11ac635888128d5f05fc0c086ae8ddf36cc1aa46b180ba070404985f703fe23741d28f7109671d1c12186d3184a12ac01e43a58bee26d4007883e85130a24142865e858f0a2c147865e83831df402e86b100ba1e0c04984f309ee370c32e84ef0be6021404187a5038234fc4d78d1509a23fd43378fc88383180c2f9808501061c2c02f866f12be3fd43208d5904923672072c1c1058d00365388ae5163e28dc529800d15a1024e07287fb00ba024c7b884a90e8a42c2049c0e5100a024a12ac23d0df21b32049c09309660392049c79f04aa091407287fb00ba1e4c7ea878301f21dfc1d2839311ba0ef41d6813706a60d5c13681af03d6024a1d2c4230dde09bc84742558f3e09521c4c901095626ba12ac0e50ff6017412a8fd50f0601944118081074a25fc03d88f502fa0eb406183890ad6301a411c8dd211a1bbc41f86ff0956004c3a389ae8713017407287fb04aa1e0c7ea806510f21e4c04083a512fe01ec66588f5072605f40b983890b3e02a4061835701f21dfc4ac866308a63504049c0930f622cf45628a59164a1b944f040939cea2cec0498a571586381c178882292b31dfc07c879303aa25643d88b3d158a2a4c59286e512f2389c063495995d2024c56182f104fd21e643c88dd0dde0db47324879877a25fa2a5c1390a962eaa262c65b0ef5039607287f9098a3dc22e7c0671aa9131643c80e50ff2017434d85cf0e62091428d865f0d9a23740f586f3075a131243cc0e50ff2173c7b887f900ba1a6c35d805d11ba0eb443c441b8c82175412481611b390396072841b0efa0174358cf710a3712a43a28bba8837039404285cf00ba146c1d4841b09e2061c2768ee88837039402e877d12b216542ce8641026204e4035807f0d62106c226840492b301743bf89588a3701742e780e50efa1e0c0428083079a1dfc4ac86b102722eac3208d590a35256669f84a91a2a16522a5d05d194503962e780e50a960eb41d580108a971df47b8805d0a961a5435180e50efa131602e8783098a0044847898d0015152e2e7877d00ba23741d68812898b1e0c84940e58b9e017407283ad075623742628fea81cb1df40728f71098b017435086950efa173c262813702720d242a58dad1a2a2e22262c05d0d421a543be85cf0b3a165c26284ab1a2a17547d0815f11ea01ec2a5c0950a9503963be85cf00ba23743c180e490f304dc43c48dd83fe01dc5b9865e90f301743c185970b3a356426284ab0baa20fc315c15f073e23d22e7c5cf0ff2423402e869b0c561cec32e844d00fe25847b8462b900e017434d862b18be00443b0c137204118ae3fc908d00ba1a6c3b0883f101218ac2018d470b3a1cf4098865f0baa0a1426984cb0ef520fe01d803d0cc520262ca8597026e07fc201803c8ec342343778731115a24040988be68c571fe4320805d0d36198c32e873d13e2092409b87830bd735641a845cf80ba173c3fe908d0bd618ac04184510a9e155c2b580eb064a0b943bf87a503ee03d4884865c8c57173c3fe85eb0efe3dc4846805d107e34542ca8dad0d86258404a45eb80ba173c3fe85eb0c561dfc40446b180ba422c07a866f889a2dba315c5cf0ffa3dc42f5805d0b9e1ff484684230c563454377800b0d4219ba315c7fd0d2a1bbc37e90ea8bd7173c02e87fd0d62173c3fe8f710b2e04dc2e787fd175601746d68ec906e2353401d803d120201f43318fbd0a95173e02e877f0b9e18ac3be908d1a2a03d43b0808308a234fc2a785570bd615ac07587a5193d1d8602e85cf0efa42343bf80f50c56345441f85eb0f06424c6ac87611fd517ae320908b1e42101426285d5202617aa41fd08d0846002c3abc01300220252315cbab0b2a165c31584510e1213c47f78ca1012918ae5d585970f061df409881370eae3fac3ae834d05be423c790854f0f4a18aa3abc597026204dc2ca8bab1b5a) (ReplayFast.packedGroup 6 0x155a1c4c6050b2e16543c08549175604dc35380950f0e00443a68c9c842719bc10985b30bea2f945bc8dad1e7605e422980771229084e3c5866f0e86084c1c48f3b0f36160c63b8453122a197403b82910d3e1dc40bc83c70d9a429411d81fa8b07160c603c7431e761e0471885bd220a2d8c40b8c018772025a2c1cf3b0e862de42cb85b502f2025a1c4c66f0e86084c3c086090c1615bc19783890fea249c2c18bdb8e86359c2558453122a0a2c3b886cc8713182430584810cde1d0c197856f04261e045ed84530f0e005c25583890b36019c6c24bdb9f5607fa53dca7b0f312f5e3458aca97972f2c3cc4ba58b2a061c5d24bd18d022c825e5d0910d0a3db2139cb3b0cfe2c8a108c2ad07ea08441394ba58b2e05e446e4b9d94aa2b047768a72970f16f440b463d8c7a017a126c015071609325b1ccf716330edc40b4a098b2e16543f18179079207c477280968b6b1e0467b83b71dfd160e2f5804b002e16d432e865f204a166c1ff81f90a6e04ec7a2878f0676160c0a781148ef322046ca8fb516451dde3db8a951542290c7788a5c8cb3005c20186590b360a5c09d806504951abe3a78b7a8cdf3f5c109c2130e8624b42b78f2b1e760f0c04b456f8c12182c04b42359522352453a4213842608d43578eb9075e1e043f3869f0cd21e3c3ce8f6286d719bc00942358d5e084c304860b09020dac71885bd0b1a08d426e800f1fb913761e08b50846b1ce426e8947046a0a9c3b8829700be1964202436b8c16182424082130e720dac04b87e700fa1fd409c8d7f073e12bc3c785ce86d7084c357873909ba251c3bc87710eee0dac2c984031bd20d521b5c05f080a166c26a8659026235d403542138f16084c357836b00be38cc655870a86d71abc3c086bd042615241b585b317ca16545d581370f0e1a9c2b7848103d61d34772456f94123f721b5c781042615241b58b190b7a32743a6854b186e04dc2b74b198f02084c2a48597175604dc3c38c9d0e9a15be2408fdc86d7084c2a4866f06d6004a109c78b0c121abc3c086bd04263eec02f856f207a251a109c7810c16182424082131a46251c5f9800f19c6006a109c6af0f021af4304874f03de084c229866684271e042fa83c113ca1abc35e874f1b1a40f4201859b02621e1c385881709aa3acc154821300d5279671885bb0b7a163c11a90328d5f1abc3c589e515df15242128e330856351a4f2c6af0c12182c6c181fe8d5f1e044f28a890d5e1ce43f387e30fea2bba57dc1870b292bbe3c781951196296e3cc8f628d5f27943578a5a9513152416a8e59077e1d348718d128d5f15242d98be50b2a2eac09b86a7030e129449787e90d5d296e3c38a5b075e27943c08c9d0e9a152c2a4876115112ace0c78cb8951312947ef4a5b8f02205a4f2c6090c1617d43c589e50e7239043fa87e70fc21e3c144c2c705120d541a6813106da173c28a877a8dbf2ccc59086df167d283e3428687148d27d60f78f2893cb26343f589e5075e17d46c6860b0e1617ac4a385b5058e1354759834c93cb0ebc5a8498d8f021e1c4c6499b920e18d47b381b714e526362fa88169307085c2578c3700ce12c22f5c6090c1617aa4bfc74d1fb1218e1b2886292ef0f1480d424d849a3f3a4b7cac314ae2c8c5558a75054206dc1ac8c0892bf39bc69749598c12182c3f08ba52101251e304860b002523d61b280c705e22d8a445c6090e923caa43cc00f002600da431cb63018d0e0e67f89f10705209654d8a79145229741edc0cf031a0f6a411d0b51529204e3f28f9e900b033c0c6839507b51eae675862289b32aac5618b17152228ec53a84d915f10f6e16c8c0107b51c363a38b7a8df31d1488145eb88a607fa2dac187080607fa2bdc4ab03b112ce3a386d28137070404d841b8c160dae1e18760864704dc1e18322813707043f6809a863f1ce4720409b838201742bd836b01360b541df85b50966005c09c841b069e182468987e51dba24b418f83368b6b0efc38781f71dae15d43d5865e896707042bd809b05aa017425985b50c12344c3d58edc896715ec04d82d50382017425986091a261d3c645457b8fe2070204dc79f0135120600c801108a61d3c6cf409b8382026c304805d094a120400783c1058e3092252c0111f521d3c25244818efe07043f2836b0382026c30286f901e2182402e870d0e9e0f04496807d0cba100c32f82c70f0607bc02585eb0af612022f5c5eb0b3515ee0988d630af639ec781470d802620fa37cc1c10136182402e86b10fba3902358c74f00fa110c32e409b86d6070402e854908361e7c04d45b580ba1a8434a85b48d5f1ecc50c45b586d6106c02e81c10a9216d40098e5f012e39e45f98fc100361c543a18751125d16d60e0805d00fe19bc3f280f4883701740e08549002a04e45d5800f0b3a12a424d87e5083515261e08cf681371dfc3c184b3002201740e0874d0cba1144078809b03d610343f2851b0a9115ee0988d630336045a2a4c04b0f421e8c0ab8481928e1ecc24044b38382017441f842b11ba33dc009442b8e9a113432e436b8fde070219bc5cf1ab2428a0edc89f1ab107060e0880703b50c8e04086ee83b71e7c3bf80930646181c0e081810ffa04dc5ba817502fe17dc04185d706d6076c2168453080638542cf842b066d076e04983230bee0dac0e084b30302)) (q (ReplayFast.packedGroup 6 0xb63c5802c829b004c1c7402d8f0219bc0b8814d005a16ec294852f0f0216f464e8e31046a24e43a6851709b508d61e18137074d00b60a681710f0216542cb8bab026e1e1c64e84f1205227c411a8e0d0a6e156c01688ff145a0bb47b58a270f3123fe2a487dd802641b211ac14d0b2e04dc3c08787193a165427889f12052151c0b885730a6e136c5a38a2d210608d43d988fe89b715245de801110f2121a0a6c78b0f0219bc3ee814c87f3136c1fc414d829a16f4304860b13ca003c26e8f9e93cb05342de860b0c12279457dc94720d927960a685bd1f3e1e041e089e495df345c3e0892e8977100c6c544b5897612d430f4a898d4a2dea504c1710f020bb462d802d084a151c2cd49fda04a14dc40d89f980fa27340fa898d88ea197a40dc443080905360a68fd6893f362c242848700921ae222cca710cfe29aa212c6b9008e12220a6c14d0c161824008800f128e24bc3d98787143105363c7814c87d3419440d43e1816a15cc29b414d8f02053433e433f92823dfa0a6c7870782182c30481710f02205c22c814d095e3acc19f414d902e01a463d908f00fa04e4612839f05160a0c1f483e1084a36d40a682c688b310542218667080a0a2c24f44258d4a088219fcd7f0b6a01f20b8c78108b205c43f3833e82e31e0422c81710fd20cfe59f898d200d05c63c5878108b2263455489fd02e21e0422c8b2b164227e40418ad316722c5433a8425067e202457b8a090e2a2df43728787167d282621290f90b2d27e622c8781131a2aa419f89f916f227f62de8ff093f31e0422c8425067e37fc388c74b0e223bfa4c6c459067e1e04496888b0f0e254e5cf8dfe88b311643f9878b02e224e63c0867c926736b42ca8597094604ac456902e88b31e2c22c86c58b321e5222cc6c508b224cc0b8903e8d8b11643f386c492670cfc21289238e66095486d48ed9a860ee440b48099b5a165c22a817717991166404817108b21e1c8744459884a0cfc86d806908b20ebc1b88e6490bf1d2c22c8711876e1f8a212c7810e220cfc691892d15523f9c2124711884a1fd438888098ae21e52388c42502e2182c304833f10aa24b43f590e8884b1e0419f898d084a39c43f38ff28abf1e342cc442590120cfc0b8898d0fce1c442af84251b35202661f8711931a1f9c0b88b2d067e40fc212c60b0c1224b4212436d8d9e097c3bd433f86da1fdc19f45718ce619e4568433f86da1fa43c08f6306da1fcc3c78171067e2c9c5c98b30867f1ecc38840ff9cb20efc278902913e20b944b582ed067e03fc2b885368e230db43f486c582e21b121b6c78106da19be59987871ec1157e61f8ad488c70efc33742af855e0714114436d88c616f47cf878102e20db43fa878b0cf909a609c854b13fa1674272877b04be09a46ce436d88c638c42af836d077e1c421b6c36d0e2219be16a8e59074e1d0439f81371a25157e3c08b8708c7118c3f38f9f08c61fd423187e70f1e0db42ca866f0b2e04dc3538bab0abe396435445998cda19e4565455f8e7e41b2231c66f02e20db42ca84630b2e1e042cc885f0aae157c0bb8bb709be13c43c38f6e8b3305c41b685950b2e19bc22c87eb1f3e0ebc5d58131026e1a9c2cc801109363a3a337c78b0f0219bc3fa81710cfb2d1c3ca466f88b21f9c1b68f9f0cab1d041e087e288b31e0477f4389831225b21b6c3890fce1e047b183890fea0e240b8878120a617d4304836d0b76145471885bf0fce11643a082a70ef61f84424870704ca09bc14b87950f32293c17781ed179629ec05e82d288b3182c304845886db0db4170838888b3251c20cc00f20d90db61c487e70f023d8c1c487f508b236e47a08d7f0f161e3c098838902e21e0482987e70c0a17d430586090d520b541df896b1a261f7433e84190a2a0db403544198832173c2da8fe088b31e2c2fa86050f021e3c1c4817120a61f9c30484590c161c4416a8d130fba195428a866f00ca0db6153836c8cab01a42e786548e231e3c354cb4b0f3119be304806b0e2204c43bd859b0fc212bc1aa8283128d1956304860b0b6a0f041cf81390ca90db63bd87e106da2e0232ac34f069a164c84f82488b8b0abc114826f0ef516d6008823f1f520d321c4c78b07111666497801b1272254c49188ed126624ea2accb470f0e40aa109cb3316722c8436b8212884b215461f8fc087131e040b88b470c0a17d43c386a90f2a084e5698af716662c5459c85c5165505c61098171084a31dc3f986050fce0e243a187810ab216fc71885bb115a1454366825f205a1dea2accc771e761e6c3a185950b2e2e9425181790ee2408c04b44258f1605c410986051e760e243cd84250b0616cc8068be50ab205f487843898e8618142a48f2b171e025a0b8c78b02e21f9c7cf817104261ce4302854915122e3c04b84510aae153c2af84df19bd05c67eb82130b6a0e2430287810a922bbc32a874d0a9619bc71885bb0b7a3d8c2cc83c3026e205c5678eb31f663c8412f855702e232fc1fa45998e9a0dac5de85988cdf165c40481370949195630285490f022e3c64e8e410b7a2bea2dac605201a2f944fc80a502ee11442278bbd007a260c7d48d4287131e041c485bd1f050e263c086bd042618142ca85971c660e242da866f0e9a195483c8f8c8cdf18142cb8d43141205e41da8fa3012e14dc228855f09be) (q (ReplayFast.packedGroup 6 0x1e3c05181990c12182c00784dd027505be1e2816e83772c545398aa9167e2bdc5608a8f1472232c40241998c12028c305800f0276005c01687e7027235fc1e0834f095e1fd42e740a38f1e182c304802d02e21e0405184210332348c3ca8bf30cd219b418f8854833305c4051841508421e0401687e70c0a1d0403e823f0b7e38c42c78531054e08cc0f983e10fea39ec19f833d03761de44468a7b15522bdc5608199151d06ee15386b303ce06ec11043e187822b3a0f9c3c503e60a5a11fc02d0fea028c0b8841500fa00b43f3823f1f3d0b7e1e281f305d908fe7a08781005a1d040b88421080e182c30487e706820f042da8131047e0b7c5b8908f03e6079c7ba8f6906823dd45278940867f15cc4ea823b82321594024833a8147182c304802d0fce2bec3c5802d0fce028c7cf4237864e012408f422f9d1a0cec08c40a389ba00b43fa80a3027506666488a3882df0664423413b85c200b209ac22112ae0a5a088cc490d3a07d435840a38f0200b43f38f6302e2044429b86050ae634941e080a306aa0a2c1768a7a814718140b881110a6e15cc69283c10c1618243c080a312d6211a051c171005a182430581110a6e028c3c083c10e821f9c09d807d047e2dc40f38134827705c42b98781067a164c01690530e821f9c00c840508de11dc09a85c51815028e3a089f91b2e100c0514111822238344b8839e82230f0401687e701760444736839e822300b40b8859301461e0401687e71ec618141e0860b0c1204444b58a4f0f3904d6527833e82232d2c01687e71b7e321458e87b3045d028e40d8c4903ea01f2050c2ab0ed900b601680a10bea16cc2ca84a30f0205c43c587e917ca2de42b68111025e2e3405181350a6e1c9c3c7874b0fc60edc0ca83c507c23fcc4658b470f2d04463c7802d014217d45f281710f161fa42d98b791b5a04ec3c0856d022208dc5cf8d0100f6332c0b7817704763cec3168b471fe611f43fb85350aca1e7482481e91f6108de03a8011007a245428b4111805a02842fa8be502e21e2c3f485b316f236b409d87810ada14dc7068237173e1fdc0bc81771e762fa45a3800708b6122c08882e709b63fca11bc16717e637fc0088dcd1d4d04ee040874b093e04ea050c78f014200b43c082370ab214bc3888b791e22165a2acc23702e2028420e8421005a1e04304860b001e24b43a587870ade10842ac456f87c215bc389826b04ca0a5c0f781f91fe636d43cc45838d0e294a2b7c05f058e1b321f0c07711ba392c333423782e2028420a8421005a1e0411b83e1168e15bc3c387110b062e7c81545838022145a2b7c88b0c85145e5a38fe087c305c420e8415084200b46038f3b0e862de466588dd1c96273211bc17101421054210802d0f021814304860b029a1e1c297852b0a2e08dc126874b093e0f8435c804712bd08de3c0802d014205c42108415029a1e1c28b85350a562d1c30586090c0a107411b895f006e012400882410e961b34389826f1fe641cc0f98f66846f107420a842100be1ae4389826f00ca08dc5db8e8c8977182c30484bb0021145e5a3892d1f71053630586090e8627342b7890108da317207fc64b1659028601680a101fe301c2de85bb1c6205c42c185290a66053400b875d000e20943a48517001e1214656845a904b00b43c08eff0fc644141dc800e829b03fc294802d0142301c2dd85bd0b0605343c0878b02191d764458b9f001d190e04184a903b10536016817111162b645cf814c8b07217c016452d96321f8a09dc081125a04ea07fc0a10b2e00b43c0871101fe04d46a540ff81421e04016878b0f0e03fc2c1810d968e40aa07fc0a10b2e1e0401687110f0e36b45bc8137193a2b646ff874301fe006a050c78701420434016824d09771d2c197442591962d2c539424d8c16264a050c78f021a1e1c305860920021e040b8802d0c0a0434050878b049a1e1c30586090e9612ec00a80171b1614b41e28643102e10945048f1d1d51190e0f68c5b102d14b63c0852c8977127c6c283e10b361ae402385470976122224fc06700ca26bc38984ab20950f866c2859b0956128c03e806b0376079c83942bb89b2232c3db90cf104a2a52126c5730a6e40942558547093d06661e28f2e817f289c3218a2481431e3c0b8802d0e8615bc126810d0f0e182c30486050f021e2c0cc82bb0b260f8429b80bf014225dc296c75d1fe502fe05f890100ca2b7481a43e18a5a27e40538d8f1c2207e44c642bba04a1b4c29b828b058e1a944dc424d8956206a0ccc57307c214dc4fe80bb0956128c480806b048240d41378c64821b1e1c3058609005a1e044968ad91a46251c03a800f007a006c48a80ff805a24b45aa8854805b05c43c0802d0b6617d42b68be50f161fa42ca870b01fe10748148d1f00be020c042850b09da18b424687f7029e0664035878f00920aec086824d027504367bd8e59206e3a445ac8f6281ff00b43f48f9f02e200b42d985f50ada165429b8be50f1e38343c0878b0fd204dc08687f7168e03fc26d8f6281ff375407f44db96961e5a086c5f517ca04dc0b8856d0b6614dc3c78e0d0b2a15241b584db095e142c223862d021a121a26dc5f50a92126c28784db012d23fe2768403186d00b60168fd68ebb1e543cc8a2708b119be1998d4e805b1e3c016438f87823c8a11ac75d1e01) (ReplayFast.packedGroup 6 0xf0409c8c25069e0a0c49285110ef621242638d7e820b00343f38f9f022204140fc8575063a05345908ab9197a28c2082c00d020a05345908ab9149a2a1c5658691200905360068105029a2ccc5078f8e829b003408287e71ec2283c3ca413b802e00b409c87e7066e0e7a088c02d1f320032082c69f0d5d0036006802d0177026c40940a583462a6202fcb3316722c8436b8ae715ee2b0458a8a17139e261422e8bbf00be240c48589050b5616bc61688fd125202ec29e400d814a003205dc5030866325c1c48622814b1e2440b400d805a181400680a516662c545398ac102a202ec3d98e73168d02ee1e0834116722cac38b802d15ce175c3028af711ae09d42c38cfd016e00043d98e72816f1c5c67e84390876285c4c288e3122215045c580c503aa2ecc1768a8e80032ce459086d716561c5c50b8985120a246c87d86e30dc2000402c883d119e21ec11680b6816b418c57a40a5801a02ec33e400d8e9e003430285d7102e1e140528b33167229cc57b8ac1164204144e880b4820b1d3c5448a54816b39240db83050542240c4868c2d10ea081c0ea8c3b0a7902963ca8459014a311c55f40a58cfe311c55c40a38d4a1992006c02d0c0a028c0068151016a1e52006c02d0bae00342cf80a501771e1440b40a580be1e5433486af18a5017e5698b3316722c545908ae719ae3e145df400d902e00343f0805e801b1e1430286af0096182c3a7802d0afe175c629865f0bd607e400b80f10676055c052800c80bf1e1430486050c1612043a780a3005a36342eb86bd03de041402f866708a619642018a41054a166c035814f0175041635e81ef0e9e175c2e48e7b01760a5c132824a81771af4334857f0436087476e8c6d0f2a29cc5548af715822b9c547897b147102de36083f90c6502d62b88acd0d162ca2051c3c1102e02dc05180b4816f227c2c78bb4816b181440b87850cfa084a051c0a30782205c16387cf069902963ca8ad3162a2b045908a55197628e2051c817078236343e5805f014613542c987cf073d028e75283e8805b00b43f9802d0fea1e3c0828e31005a028c39985bf115a37ac72980a5016e1e040b887e70176044403d8ff30fc605cc1e3825314f615cc05a823a8223028c3c08171005a08cc05b80a5020a02ec3f387331c6216fc45681111bd622ea088c50d09520db2082c0a316f2029405b802d0e6624cc3f38a191d56028c05b80bb924600b2052c171005a028c86a80a50b7e0442052c78f014624b404080b70b2e36b4016873322221e040b8823301da1fd404287e70176101c210813b169604142ad854f1a861544234839305220a1c0ca80c5014a1dec03e86d520e643a40d8814d0f6e29e455082d9105a38d20a6cb2315562b0c548866d06b243b209dc0a3005a24b43f387811fe504160b880bb08421e0401687e7016e165c0518dad0e66444411980ed0fea24b4040808521aa14ac08890230fc60194097877307260a4403e90e9200641cc0e9804909b2040e3ca87b70cda2a82076c081010a237479d40bb814624b404080b70b2e3e8c016873322221fd40b887e70f0202ec29b855b0fc60e4c15d8194816f00b43fa878f014600b407680b71c6216345ee40ed827600b43f3824c816f00b43f3813b071605c407684150c16182405190d50e6614d40888103033a02dc0b1807d0b2609043694103805a1f9c09d87811fe600b4051817121aa04440328733033603b429a87e10fce04ec1c584210f0208cc0a68015025e02dc05381d1020604141148198829b05c420a84210f0200b43f3860b0c121ccc0a6807d04823e6c0f9822e81db182c304878102e200b411980a30e6604ec07685bf1c6212ec3c5858d115a394c5ee86cf1a4601d443c81ab04be088c6b940ed827600b43f3860b0c1240040168171014643540768111915a4152076c60b014602ec0ce802d02e21f9c09d838b0c0a1e043c580b701da04440b782a7037508be3bb8718816f04bc05b40bb805a05c42b98537017622b48218e9683371dd414186cc8277182c3048781005a028c738892d1a262d243cc40a38f1e00b43fa813b02e2066c20a80a3005a1f9c11790290e821cfc2ce854b210d08be0b8819b083a1e0401687e7014608cc72c833d0b7e38c4298823f04d208bc18f42699cb200b43f38171067e0f045db8f311e8a03c43e48268867f39648468d4301e10cf60518e5902e2066c2108781005a1f9c11985951a3e13b40c3850d1e620cf481d839314f62c545398b3f15ee2b0451c8a8f11960f6a19ec573091a01247b18b4b149e1e5a153c79921fa0a9c64a8a6a85c323fc2ce42a7992a31ac518419b805a0b84016878b0fea1e0401680a3054e38c4231819b0fce0c7a153c2a7014600b43f385950b2e2eac09b833d09e21f7219ec02d0f02028c0cd87e71cb20c7e53d8f628337028c3c08171005a08cc2b9831f033604dc11f859d11fe1dbc242431f8a9604e418f859c8337028c01681710f0208cc1538573067a38c423185bf0b3e1f9c0cd423f87861f8a0cdc57303361f74286848f009208fc798833b015203c408c423f8d5208fa19ec5950b2e2eac09b86a7063e0044257803d10f214444ec431f8a1a112a153c02d0fce0a9c7cf422f833615cc11742a7805a028c32a423f94e62cfc36f8ac11196218a119c69d20a506666db87988147)))) (q (q (ReplayFast.packedGroup 6 0x2a5205bc7e70cf9029605287e7016e1fac55d8ac1034b2d5455f40b78f0a029429c802d016e19f40a8419985ca442c17640b78332029413a800d0b0e24b41e0822f162a2ccc1198a730f0a00065958b390e2e285c4e7898506822d1c59086d7000217942f08b65116624a46f087630eca0a7c4b681a51c3620a448e4001968e2cac59c8717068233f400080b684670dec0fc400197a62d1c70d8000845f1e14052867c845b00343f142238a8e3bf20fcc235071e227a0ccc0a5005a2b8457387e716aa2b92052c539010202140068cf70a921d3c3f387eb0522066c75b80a515722b046718abe814b1d3c0068cf7052202042a4819b014a0a343f3822d033207e45548b39045e088c7c9422f8bc2179413a89cf142e21144198b65010a14e43a782911d6e2c841e28a8f130a0a341c9808100fa2374240866908ba2a2452a82a105f208cc453892907ba051430d8e39045d08ce17c82a1139e26145e98dbb046622a4437888f035e32440d890d68467050c117d0d312da20dc1ad83d883f302140408ced11b9066e00b81f90ccd066611680a50a72003467b83c505221f9c3a78549010a08bc00b8eb704662aa40cc842d122a3e4a0ccccf7078a2a3c2a48aa90e9e1f9c59c853d11ce23ac463882b0f822ccc0cd819914a908ce5ab8a8d19c62a1a117c53919ee0f14146829107261d3c2a48081010a03c433388dd085a07e4334853d00fa3adc22988e311d62a2423a8479110220ac3ca8aa916722a3c5908a5517de0be415089a314720f745398185023a045c16681ae845b003467b83c5162a2d5c54242238d9a087670087d1214d07e620181d8814b003467b83c50fd600b45738ab116ae29fa006c02d0c12182c006894700ea003c008803d014a017404d891515dd041634a81fe814b182c304800d128e348c0528105143207e46898eaa83f32154008800f16ae1c945aa87f5003504160068d23014a1824305810510a904460b38bdf21a10416304860b0022251c0078b550221029600686090c1600444a3800f007a01d448a8419020a0292088c7e7003504164a3860b0c12003c0088075007a245449782d51a261f0468b40a58c16182469180a50fd61c92052c60b0c122d5c4c7400d801a0414052802d00ba1d2c0fc879f0cbd029610e802d0bae1814304860b04ea0034496874b020a01743f687f10fca02943db8a9f134a27ac5538a95153641f4111842d0a7a238c4728bd3127e23e4293811084472a9c6e181ff15421a8474f8a96843b0034082802d00ba086c3f287f10fda24b430285d716762be45618aab1522295c1ca82f9043a10b429e88eb1056371407c421d8fda00b402e87e51676086c3f8874b125a370c3c1896e814b00b4082800d125a029210dc6a30e1904d63fa81ba820b00344968605005a04d40a881050fd607d63fa81bb0f6e07ce55381e796aa2a8a0ddcb3b029b2d545964135801a04143f58135167e24b48034135801a1d2c09a81f919da197a09ac00d020a1fd43f5874b0c1618243ca87990cd20bbc0ff870d058e197c6da8da70d9a1b4c0fa84ab0b2600f43c680b31c422b72082c00d125a04d4411802d0c0a041409a800d125a054440b905321d21e543cc86790cf60c240a6855f14c104ee41181a321d21e543cc8cbd0cf219ec17e87d30f6e04ea0d1cb5714f106763db8a908223008454f8aa7155641f44ba8f0f09c6187c25a8e2502221bac72841358fce041409a81718f0a2d1a09ac00d125a181401681050f2a0542082c00d125a04143f38ff3001a249c3a587950f3219a432b865f03f22d3a082c817026a181457b8b39001a24b45548ac1162a1d2c30485d702e207e4333901f020a10b4590819d14aa1e2453989a3186621fa0cec00d03f21d2c333842d0cbe0f144968aa9005a2b9c3028af7162a18242eb831b03361a9453988c31182231c2bf8ad308a60d644408c2d11f6140c2558c670a7e188c8128a39018a06146064171805a2b9c302892d15521d2c2eb8a8f02e22294460819d14aa40f4216819a833b24b40cc8aa883371c340f78f290d4a2c846158ad283330e546e281958f1229ca0b8cc2d17062bdc547853d072a10b448a903d03aa371c52a4135801a1e54334870d0f120662082c6fb19a2109c229400d801a1fc400681050fd63d8a082c00d0fea041409a8157a02e055c0b7cb55164d055e3ca8673172904d63f5800c820b00343f58f9f001a1fac7b1800d076e1d3c3fa860b0c121e643ca82ef0cd2129408286b1184a04e414582831dba2dd466881351b690416334874f0d5e314c32f81f90f1a36d2006c00d0fda04120a6c799197a0bf409d87b7148628a411b8a788277295c51d8237152104462d6897509c621041b38834820b055c7cf800d0fce3d8c00683c10276181408290530e82182c0b7814d0f1a1e643ca82ef149e0aac0888a7b01e2012466082af04520a2c0f3853b069a019c1678e7c82df06643cc82ef12b22d2a09dc00d0fce3d8c09d81050f1a1e542cc8acd0d0a2c6a09dc13b1f3e055e3f3800c827700343f38f63001a182409d800d0c0a1d040cc8799169604460f68ea0820b003430481050d26317c3f381110f1a1ac409d8f9e822304143c686090c16003408286930e8223743f382891f3d041600681110fce04141198c5f0d6205347cf414f95860bf4548414d8e82) (ReplayFast.packedGroup 6 0x24ac30e8cd314722e2c19381d50ae900160028265000a1f9c3c48c4714e1008672c87e70ea90016023878916aa43f43cc4003828e000c3f38b388007051c00188cb0329000e006803f008e051c01681510eb60a2457b8a8f1666001444688e3122224a40ca8b3316562c540168ae70476003401f875b0512135c5608a17139e26143e3800311be22246f3809f0e2e085c3948e2516ca1d8c36d88368007135c3ad81711c3608ec38b80210005001604e819480071c5c5b482d70006001466281e31be6334c4958216813b2cac3e3809d013f19ac73a409d97a6135c595871715822bdc0168ae7162a285c4e78985013e239c4758cf5175a225410b8c310e5233241ce89dd013a2d9204fcaf7005a2b9c5e98b151c3605441a0858704761e14482875b142e261459090fb072e1b8406880ab1042049c04f42898eaa08fc6ff42658fce2afa117c1e307360b5a10bc29f0dba1d920a3c7890d510086723802104760e6c5b2813b0db6370209dce4700421d943b1814712d9011e3f580471f3a011c1178785027507760f88f2882771e6418487e70f1211643ca4109a2261e62023c00d007e011c16a8e59077e1d34081c7611a25011e3c2804680bf1a2c3468a46808f04241e187e7007e011c3a6800f0205011e3f381090786011c02f82650f1204241e1804700be04ec7cb821702120f0c023805f03ba2e7459942178fce04241e1804700be085c132cb39157e2c7c7338a52842f04241e1804700be0e4c09d81dd162a2ccc5608b210e361b5c3c48a5505422a3c17c89cf130a29cc4cd89e1115224ac1b083631135077608483c3008e017c09d879480bf00fc352840c808f04241e187e7007e00b402f87150e9a003c02340b598f2119a02fc789016a1f9c02f8b39163e2b4434281dc80bf00b401f87e702120e4c1e182171c82135c05d821d130a273c50b8b1515ee2ccc5608ad3164229cc052805f177e232c71f85e5121a16bc2d586191781087605d8794842f2b9c5728adf0cfe351205ac7890fce19a405a81dd8f2a2ce205ac02d007e00343f381090cd2351435e81dd0b2e167c05a8e3e83bb0f0c09c81f91bfe2d2c0ee41f983f201fc0f5866709da2daa0fcc02d0e120e941b541dd96b22b8a0cdc13b1672160c58f413b93a2393c52a41098f0a00343f1874d0a961f9c01f876102071d346ff8725002600446898bf305fa3a9a076cb1f0d0a2b4205dc26517a22b4a05ac795014b2b4c2078b20808f39e472f801300223f045f9892f0ea2006a01fc00d005a00fc02e809b19ee1d3c14687ed0fca029402380ed1f421b4c34a87a91a2a131c38985510b2e019425840a5801a0204016803f00ba1d3c04d8cf70522066c042804701da3a4c48a4047805a02ec01fc00d016a00fc02383b70fc61d2c7b14047816a00fc59f800d008e0f0480340478fc61d0440b403f8fd602d40818aa9001a1f9c0528af7005a2b9c58a8081010a2b0401f9111078a1d2c3a789f1000e33e40ec82890a8e347c2018bcd0a9e03140708a390b0a12240238edf14e60d645cb8c66807f029405a8af702121d2c6a1803f0df63e8201fc0a5016a2bdc084800d010207e401f821d1be100fe0fc800d0fce02d458a80a515ee2ce40818ac115522a3c1ca810902762d1c003802d085a0a3c2a880c5042e151c1c6848f007e077452a80491472063417d8c8c83bb2cac5478d2903ba184c448428f83f2040c05a8b15014a2bdc5608aa9151e0e540168ae70ad208ce51c8def032907e605a800d162a029457b87e71672040c084813b005a1d2c6a1879b010202141af84550b0a2f3406d8297007104ee590802d0e96350c1488ae701da24547d08669085a112436a8ad3081e30146154109816a3e74081c00d07821f8c14781030f9e398a081c02d016a2b9c006823314e602943f58ac115ee1f9c58a88cb0206236c42d88851bce1e142a48a8f005a2b9c59c8b2b125a2ccc38b80850a96285c4e7898501022c845a386d71f863bb4569861d027637c451c8c3700fa10b42b481210b6a30c4450855106ae2464062883b0b99040e0068549016a029459587eb15ee1f9c0168ae7162a33d45d68108816b0a94153874b014a07e405a800d22221fd47458d4313da040c07687711f410a9e00682a50e9602d429642a583f202d47cf4289810a260c16f807c816b00340fc87e7016a1d2c1448081010a0a5e3e5903485130a2410ec74b0fc60a3410e8fa0851302042bd807c84d32abc6158ab8816b07e483380b50fd61e545aa8799168e1e3487e40b5816a07e40408085001a33dc3a782910336260c5e684490f0a419c3ca82658cfe2f5a05ac1f9014a02d20fcc0a5125a0f040fc82650e82350c7424265925a07e480b8b55001a07e42a4892d1b7d08d617b8b5283f300343e781f882131e141e08d430e2a0214006892d0a9615240408b470c9610b45e6854f1be203ac53e8c1f0d6e04240858cd90706294485d8cfb14a504ee2208df0814b00b429c80a5046a04ec0a8892d1ec50936548824196ae2b0a0abc78d14e904ee11a800d02ae001c05282410e821fd4888813a820743a40818b2315222b0c125c66d200909060068157014a3e7c3a5852c82af00341e081570e821f8a0abc0a5125a08d40ab423b8bca3b6211ac0a50a7200345b185491f3e33dc148808501da31245ed422fa22e)) (q (ReplayFast.packedGroup 6 0x12c0728952816f00240028001007e00b402589530e9212a45f88ee707fa2eec09881390692034c49b404b800a2ccc0028f610013001458a8001007e00343f3878501562ccc590802d15ce2ce436b8009179a03ac0258b2b1f8602dc569404b9bfe012c26f815081d703143f58ac1005a2b9c1e18b8f026e037c38a859d0b2e2fd451c84910faa29cc1a88a150456215c48d86c080132ce40558b33005a2b9c0048b2b05123f0c2228ad2801311442278dff026e30da002c00d000a0004004889d021a00b40758bf116f2190c097819481d700240868f9e801304340028001001a00241df8e591cb61cfc27a8bcd01c219f43c680eb146e31ac53840eb801a00fc1098dbf0ce603ac65987b31af228d2075ca3b1af229d2072c749215e3272004c0090002001407283af1a861cfc72d816a81cb000c004c10d000a000401680090e9212a45f88ee707fa2eec0988139069201fc069c8ad17110026086800501060004006800901a60ebc6a1908d0e7e37c40ec40d380020034004854f179a00b408680f5000a020c01f879116de049c00a80eb1be2042c08080d309361654265818309f1034e49282d301a603920c1c73f03b10026004810d000a000422286c51b7d00260168001021a003407a8005010600fc72d84510e9a0dac1d78bcd0a9e327409380151e2e06a4075865d0f22042c080823905a60d140044127807e0034016807f17561904124863f03b63672086c785021902de05b8df0821b1f9c33e80050002396c228874d179a3cd4000800d000a11445e687eb010600fc4bf804b01d602de3e68baa809711442a78bcd0e9a1f9c04180db0ad207e435e865c800b000401f800d024e001405b8b9f0096001c10e83c701d208d45e68551021a09a4132846b05ce0bb419083f103fa060c0d4812b12d21912086c3c71a861ccc086421d809608b410e87f502d71e340b54269973e00b406f8217179a20247778454845b012c116821c84cb00b42c2835e843b012c002800d007e000409380b7173e08d43cd817d179a115410b8a7a80970014006803f0002049c05b802d1e761d0c0be817302f223b46fc8bcd0aa216742cb8585094617540af8cad1e4207d40258cbf022907d60f58da4816f1e140fa80b6842f037c76741f5801a00fc0008005024e05c479d419d956e09a455f414785aa2d32002c005001a000401f8127033a051c7cf41d9843a405a0cec17d02f20b845e64147801a00fc00081271a861f9c3aa81471e3e3bd45e6870f19f23c820a3c7eb028d05463e68596824f003c3ab4005800200fc006854b000a1d5a000c00d005a0004093819d162a05445548f3b0e8607d42548d3f220a07643698b39115e199c216844715a63fc425486d304560e4c554802d15ce1fac14687890fa22b046158a730c76230c1ac8121113107d60008127001a00b40ce815115522c5401f8ff104ca025c79d8dff02f21e6c1c98743155200b457387e70b3a2ce4248828d0f1229cc5478ac115ee232c1ac863103ea0b2c10b428d8f8e39d210bc35911020b0c1628bd3142e273c4c28dbb134629540f981b903660d0c2cf883515fa20640f58c3b109d07d644688a71a4e37140ea8a550cbe3af433341f397a62204338852083b312a45bf91051ace22bc32f419d801a0004093819d0e923b9c2548083220a1b4c688801503b1067610b8127000200fc006819d012e07d40f9423b8152357a0f9c00d007e000411d819d8002049c10b819d051a003401f87b70fea09940f9428d801a00fc13287f521d209de5aa8b3a84cb3cec3a18c00833b085c093819c847f2d5c548423b842e049c11a879b12fa0f1c75a42359bee1f8a116c7f50cf9068e39090f4833b208c0d1879905fa06720fdc1ad03f5085e00082170e9200342548e1c842f1e14000800d0fce00fc10b867d012f3cec3a183c7012d085e3c280010fce085c3a1867c842f08b43f5803f024e0f240b8c7cd1995049e000803f001a00b409380ab042e254a055c0ab1bfe0f0c769823e824f000401f800d024e084c0b842178e9212a45bb859d0c8204c45dc421385aa0efc77384231a2505c60938001001a05c43a48c77193905c60b883c3075e00fc4c78b57139106565cc85d482e3049c006908d0002108c01f80471c1e3b9c3f1801300221ccc5aa801a81571d2405541278f0a003400087e7007e011c33e40ab89522ddc86087d1047a1b3a023cf3b0e860f0c04b84a90a364414380400180023d8c0008f9f008e049c055800d0fea0ed43f19107000242340b8803f0eaa19f46df879516aa15c433d898903d2294a0b8c3b51ba215d209ac65103520802093c001008e02ac09a81270fea4052093c0ab024e1e343ad816b8f321e5411a816a824f1d6c33e40ab80023e7c055800d008e1fd40008c9d0e9a00341d7803f0ec228ca081ca8d05ee29c2055c001008e3e7c00687f5007e0ebc64e809f8e9a1d8450c404780023d8c00080471f3d02765878c951619011e02382d5000200fc0068e59077e205c39f8102808f00040238b571c89011e7ae8ac2800b0c8c09b8019186d000e3c686a880031fac02387c7000a2cac3f38b39013e00140168003008e05440068e590fce1e24539871515ce2b042c3878516720efc5958b3315ee2c5450b898504262c84000845d0dae3bb414d827714aa1d9446d885b110a) (q (ReplayFast.packedGroup 6 0x34c07480d7066601241548651044e06f40f6809701b611042a6809481cf035c0698333009202f405980b901fa041c74180f5091610fc2208bb701e20aa40734107803206f43c68c41002202ac2228a0c81eb3a0c209838100d60ab407a40d781a60ccc02486a50332035c5db844701d2123405984eb182e304c07840d78d4a0ccc0248caf01a6035c0be818f00f62e8422180b9091a122c2648101870243dc03540d38202034c085805f02d6020c0838385024d05ae024833301a61a940cc810b020215a42b985790afa2edc223816b070207240c182d283931a940cc8bb7088e1e3463180f1002e1e2421484890a1a20320b5c0d30d4a01240b58170833307bc1548226820f040406986a506660124657810705a603ac5db80d702fa01ec1fa84430307083c3314171888e05be284848882d70404069810b00be1a941998049195e041c2bc857d082611ac01c804b0f12049c0758bb70cba1cec406412786de41d2085c0d30d4a0404199812702160b4a093c0d30d4a0ccc0248caf02d60e141b7816f0552083c093416f8d4a089c0f7816f077205fc15e416f9dae10320b5c0d30d4a0ccc0248caf020e03ac093820f07ea1f7c1dc840c824f19845db80d7136201ea069c1070ad2040419980d3024e0b4c0b583af069e0fd43138f4502ee083c0cc416b81a615f43c687eb000227040a8cb2d1646053664a8b3e824f034c000878d0afa0e143fa8121968e04463ca810d960e1ed459f410b87da1942069c33302021e342be80d302160b4c1c280b6821715f406981c90f1202da069c1070666012415986b3198219440d480f5070206f40e481010afa042c01c8789082602dc02486b30a22034c244410b839204042be8333009203643c480b70d66144406981bd039212242688789016e0acc3bd822705260802084c5a70b422c2207ac0eb044e0fd4171820081d7021404082a9044e01dc1fa40e9866601245d0848d0916064c26480e587023cdc03540d38666012406980db088a110406f803918862eda069c3330092034c11386510352025c69580d903da2edc21f80aa812f08040428081012d034e1f9839905661e243c680b7968e416a055c03901e2027e0de81e90449025e22d801701e1017e19980490d4a32bc04b8447088624d4025805f1e15025e3c4833300921a9465786630cba07c404b8935009607fc3a28f70812f0ccc02480171e7e0e0416981c5041e01ac0c9811517420fd42b4817d01e1017e0f78c448097035c0c78d5e808f06c431b402191b62f4c46388f708ce31e4312400d9d0235840008a9c801300047b84005800200147db80010f822ab2002cfb7166d000e677800180021fbc0008003000a002400687e91fe5002600280010fd22cfc8038005000624b44a94005800600043f987e9000a00347df8b550006001400680010fe61fdc3f48009207e02140068083000217d43a48ee70792012c0ee8eb100be1e52004c0010fd21fcc3fb8085001a020c77383c9158605343a48085000217d4004804a801b12a43a480010bea2eec7ea859d1ca64402002c0010fd21fcc0018005001a00847df402d802633ca010c0010bea000c00287e9001a00b43db8020807f2edc03a8110804300042fa87e900420532016c1e700433cec1e28096801b00042fa892d0425001600180010fe61fdc3f48005049a3df400080030fee1fa43f98005049a2d5c5894005800217d4496804715b22e7c009800f10aa006c339909c8007000c59980010fd23d82001c0050f8e3e7c00087f3000600340b78b308007000c3a680010bea39643fb8109001b1ecc00240038006001420d8a32800b00043f987e9037600043f480051f3d00260ee8ebb14ad0016001800500021fa42fa83bf013e3962002c0010fd21fdc126400380021fa47cf80010bea000c88882930fd215d41778a5a800700043f48f6300021fcc3fb8005000619f2002c0010fd217d42a48f9e800300043bf8001001a00b402e80090e861fc479d87ed000a026c01f804b1cfe094c01085970aa202ac3d4865e804300b4000809b007e003402e80091e761d0c3f880050fda012c73f80210d42197c2cb80ab8c82345445786cc8097025c2548d3f21ce1be2010c02d0002003402e80090e86026c79d879b0042114c3cf865c804300b404d805d0fe225fa004c005000200b404d8f9e800b1f94000c00500122aa47f8800500122aa40168ae7162a00043e380210fce2ce40258ee70e9212a45f88b790f120e4c3f584e102421f445398ac1085a111436783591cea2b4c11590611855012e0108009000a2c54000803f001a37fc02580970f0a0f1c6a1871501d22f342168b2b0fd62b043f38aa9005a2b9c5908b470156085c51c87891d5a0b9c53981d505de0d640568bc50c9d02ae0748bcd085a2cac58a802d15ce1f9c59c8ad31012140c2cf8d0e809737fc554802d15ce2a3c0258bcd01be28e43f5878915821d7c539404b8f0a2a3c55487eb15820e54216804b165637fc3f38b39005a2b9c5908b4701561c543258917119230ac5698217046502ae6ff81711a85012e6ff87e7167200b45738f3b02fa332c1468bcd0b3e18bc2168449014a2b4c5ea8c2a80430014599851f00130014000803f001a00240108b3f04263da2010ce5901562db472c8dff00423bd47564009800a00fc0068009016e) (ReplayFast.packedGroup 6 0x2640428293052200743f140b7812a02a4003833307de357a04ec0070666357c16983eb0ca102563c6800700920ccc04a8185022a02cc043857d013a10b405e80b701720ccc15986b3198202243288019122502f604a8185010e15f400380011842048415986b30179027604a8185010e15cc2be85690af2001c04e80011842035c05e82b3168e390c0a88795024a2b9c58380d315ed035e3348e430f2a2b9c5838af71852034e2ec8c2e817b02f404c409d8ad215cc2bc857d0139025604385690ae615e42be8095085a1e3406987f5013b027457b8af3192a2bc204ec09d15ce2cfc58a907b0b5a30ba04ec09d15be3254570409d8f2a027406b88e317a6148c82f85ad0cda2c8a06bc25b0a7a32542f18b2e812b1e3404380e9016602e40738095010a15a42b985790afa001c199804901ae036c11380990ca206a46108089101903a605c80e7012a021404385690ae615e42be800706661e346af80d701b602641f38bea8173001c19980b90326357a073c78d000e0124199818f022a020404385690ae615e42be80d701b6194404c82cf07662aca06dc2b301a7034c5a3800120b502661998049026a089a04ac0870ad215cc2bc857d0666012404a80b3001e1e3407282a90132035e359802b01a50266007801d044e01dc4f8828b013214443bd84d1091102660698223211a3e7c87386ce812b021c2be8095013200040158f51017b001c0248333022a0aa407582cf0ca1026604385690ae615e42be80990d5a1acc069409980920ccc04c80870ad215cc2bc857d01ce02261998049055e0224035409580920ccc04c80870ad215cc2bc857d021e1e34072809501a61acc04440958af215a400e85730afa0124000802b0112088c6cc84130b2a132c244408986660124159851119821224209803a810f001c19980490236313404a866f015202f40598185031e1e2404480db013203a406b80ff01ea0004043802b01f903fe06b80db000e19bc0c780490666046c05e86a50f1a06640098a0c81eb03d407ecc3d091634bc26482af00d503d635686b30d6a034a06bc00700920ccc08d80b3011219bc0c780db013203a43c48185017a02a404a8c4d007a110c20180f501fa1ad406b40fd800e19bc0248333023602cc6268095017a1e2404480db031e0264074803d0886100c07a884d002622dc1548c3d1e5a089c0e282cf00ee27c4145806b069613343678f9e81eb0004043802b0b2a17bc61e40e98aaa110480740db8112001c76880f50f1201241998007023602cc05e8095189a03a400080870056036c07e82ad00d61424247841f016d03f607a800700923134199811b017a0004043802b016602541138651035200ec0e2843f1e7e01aa07ac09500921a94223848d0a1201ac078c1c5055a1942074c2bf01f21e24003866f030a0124199811b016602f40548c4d01ae036c073c78d01a5036e1998049056614341138651091a06a421f803a81a7390c5a380d281af19a472180d38f2a2b9c5838af71852039c2ec8e9a81131e2402480891b5e19a435286b5015700ac0884089800e19bc0c780490666046c0598c4d003a026485b8049000e19bc0c78c4d011102660de88f1002102262a9801d8c22000430a40078f12007404c800701be036c06b80890d6a00ac0698095027a03841998049015603a41548291043e0cb40de806b0072104c250909681d32edc1e7844506de0d4c11e824500d600e42098d3281570edc5108bb68133007404486b501ae00ac6b883af1f3d025e306854e812b0ccc05c81931741007600380df01b6034c1998049003a025422084871e7a034c19980971742064c0724097866602e407e8100812b00e40de88f1176e111424384e91439007600380df01b6035c04486b50056034c1998049003a03f40c98095176e03942098039037a23c204aca211ae10076003878f01121ab410c86b501be1acc069833300922e8405c810108263a0c0de88f1176e288440685f90129001e0448789000e1ad433480f0800f025c07e80b9000e1e3c06c80d701121ad4015866901a60314199804920b602ac1da84fb013200741988101082610fc24340978f1e035c04486b5005619a406980c50666025c5d040078f1e035c04486b5005619a406980c5066601240038c6d012f06140cb87891a8a390c3ca8b0715ee30a42ec85d10bcd00ae000802a800f022435a86ad1e8a1acc33480d701a60ccc0248083010205f40c7817f174202a405c810100d2025c216846d08e2116c201801901d2134c00385c701e31fdc82d40078032001c6a38bf50b95001e33480070b961fac68d8fb71f1503a60be810100d205fc0408f450cd218b483b84d501d2390c3858b75048e1b4c38a80f101ce41ba078c8d51786270407f40e98fd62fd43d78e28812f05f408086b50cd2031404b8e830826121c27d850f0996130483b87890155025e0be810102fe1ad435686b30cd2031400c8789012a025c24384fb0a8e132c83b80ab9c861e5405540e78212148a055cae7160e2bdc2f38ceb17f9025e00c838d18ae41dc334878902210256287848718ae18b2044c0d701a6012404a808301be063c3c68089012e0064508409781a60ccc04a818f1742035c06e804905a23cb204ac0d701a60ccc02480e7174203a404a8bb7088a10fc055801501b208041f98226812b))))) (q (q (q (ReplayFast.packedGroup 6 0xd3211ac2b705060d32119c3b50752432c52c422d88d23d6210bc5ff042d08763478f06843313dc00e42178c02003a109c799168108461938f24841f1cd439b800e80bb020c02e42018d9a13c436841ff8d9a1b4c26384ac83f314f42a185d9134d07be1dd8ef283cf1e0457541db8f6a29d204ec09d160907661a9834d02f20f320e8c90517a63d5a0e6c60f001d072640f861e838b36b45d5807a837b09141a9410f8a9e17e42a9810f0a9d06ae3d281fe82df131c684816e832f00047f280011ac1060e56d87b515d105c61d6800e81db155c2a884490b0901f677b831a80f701ec03e407f8f2a02ec076407d80fe01f4007416f8d8619720a8c15102d62a4c5a0880102d905460b7881102e21bcc5a08151164a329c56b41518d3e1cc40b58a93168205440c141718d3e0acc0b8816f02d62a4c3988b410ef619742738515030700ec6be8a3c82e31cc437b877b09821b2a0b7c16f168104ae095859a82df202c0b58a9302db2d5c562416b83e21a7c12841678e7a1cec0074151888e365a086caff0d06292a082cac500022ad207bc0491ba6038466681751709034e00080d30d9a1b2c68880691a11034e00086fd0dfe342468886d2819700c401982db1341017604283cc80830634086403f81a62c2c3df8b36807b140c76040378a462b6a016c5a11d3d006e13582b8802316846ec400f801e00b46ff400f80223c2c0078e5f0ff63d3a007c00f002300040b8400f9e16003c008801300363f0401b86a1107d00de0098011001e1ec43dd893b11721e1c02e401b806e3bac008800f002600fc00d803d10aa19d40208f0b0e3a0d1a020c011001e004c01f801b007a215428180370c2e3bac0008a010bb203dc47288f90c3e168c74a403d8022004c00780cb0022003c009803f003600f408288e90a0600dc775851d1d8222e400081c107463c2a01bc16f0f5201044c7816f0ac6397c2b588f30ace3f040088013001e05ac4a5803f0036059c42a805d1402168401b90d105fe03ec0a88724806f0044009800f02d6059c02e8a0102da00fc01b8cff02a31ff40a8416d8f5a05ba0b3c00f0db101060088013001e07340b7856b11e60044009800f02d6252c5db8075178e059c05685631cbe00fc00d85671f82140c45a88a3064a0ca439290d1031a0a84020868f18aa216c42c8cf5118e22a447c8c971e0e11944cb8e370c4612fc12e828106c605b20b8ca010fca05420b7c013001e00444aa416b8aba255201fc7ed1e161fe47a7402d8f3200b401f8724805b1e5433482ef00260044007803700ea05ac42a8b550cf600b45f188cc82d719a417780130022003c01b8bb700ea05ac4668f43044a006c249816705ee31f449e416b802600440078dcf0602059c44b893c807f004c008800f0f322d5c1898309007e24f20a8c7b5143104fe24a858a826b019411e8e00824f10dc6858972824b35c47b88e310e620952072c0e515f104864ab804d043d044606b8520821f15340bf81fe821b140c2078dc90c49042e4248161099e10047e6806a8213109c487410780022ad4080c7f5160903fe4ff8001143d03f62f185d91526000454140fb854219d42818041031a189447c88fb10de231467a88e108ca192470940f58f6242b404d8d7081e339345db40e594762b0c0728a9081d31fe43f68d7081cf13bc04440e5885e2d0a06dc9a715d9035e56a840f1645018e03180fa81a71ee43dd8b02817b1b9c72b40b9886210d45b340b78b4e2c2458b85a115d101de6e982e905ce17f42fc807681571ed459d409d8f762cf204ac40f18fd02260bf801c810f305c5ad83b316e5012e01d80490666066400383e507ce089c328807521fe05f41d683b90afa15e42b9811503562034025878503a1017e20b8488809701940e380c1128a122432d8f5a80770124199819905663d0c3288075031e00ec137826104da084487f83b91002012c32d846f0b89012e6ee8f708077012400382b306663d0c32881eb0076318c0cc806b03a2012c4898443082e12243b78f3880970ccc058804a8077019c034851103a2107c38384c50911001e1998049000e02e401d86a5033232bc04a806b00be0acc7a18651010e01d40c78115016602242218912810f14440b8873b09a21dea02fc0b9012a01ac024803b0d4a0ccc0cc809d0166012c0078171099e021c2b98579088e1e34111857d0f121e9432e85950e9a043402f87b11eed02763c480b9012a01ac01d833300921a946578199016e05c404e8443015502de209807f015502763c480b9012a01ac01d833300921a94657819902e20274055c07b12763b140008f52813b021c024803b0d4a15cc2bc878d0446206a04ac03b0d4a03c201dc789010e15f405c800706660254054878d1abe063c01d809d01560acc66080b7017a029c0a880d3027e30646ae80988157021c2be878d02a20254054803b000e02ac00080a701a704e46b040ab8f1a021c2be81208077021c2be803b013b19a4055403b800e0ccc04a80a91abe063c05c80e500921e34043857d013a06f401d822705660aa45a38fe10826035c009403b800e0ccc04a80a91abe063c05c80e5009200ec20980d300ee035e21f816e81a7021c2be8579000e0ccc04a80a91abe063c04e820f017a02e40728beb0132203414985110ef61bdc7b840bd810e15a42bc80071842) (ReplayFast.packedGroup 6 0xc1418689ef039f201c50b41cb93c6080c038806f00da014c027805103960be40bd81cf03a606a41378319052e284a18cc26b1436082404780910dca1a0c32f87150ece0c46735892a85f3080c0e582f914260bfe379829685f3278c2fd82e58efe285a135c26b0f0a281a135c26b05c31df450b42df83aa0942135c7891c16278a104c05100a601b40378071009e09ac0bd820919da285a104c669011e022c04880f90d361a843be8781036e284c4f98a1b13ee1b9420786391216243448288c910ea24a423082090ece10b44c042d78f6a1ec407f42c59016284a135c6950cd209ac3c689e284d742f450b41c38f7626da023c407008d05460a8867f167904263e38d611f0e35c416b826b05be0b145f081090386364216fc7c71ac23e1c16b826b1ae2079c5a08197164a22b4165426b9ae216e413541c386e2070a16dc4ab084e30446c842d78f8e35c47c38d6103ce2d0440682df05c20b6a162c4a31d6601ac16282d708f6070a170c155215e1e9c0848f0b09460eb487542df83ce2d040cb82db964a05443ca426b82620dcc152410997c20422110c6ab05660c841144213861243120e3ca0704d2282a0aac00102aa1dfc10940c38186005c7ff82e682ab00043c68a7704420bbc3c2878b0efe2d0413590711fa60b6c0e382b310160b7c3bd84cb0baa05840ad815507ea0a0c27284e90b390b7e3c2878d00021dfc5a0907114ee071c7e9830f147a34ac1078f70838f0b6c000878d14ee1dfc5a0830f147a3f4c838822104d61e2c575878505de20346c881c7181d0b6e0008785032e3dc2110c1e714b20c345a041c78c7a1e4c00082db1b22071c6ed82ad04422b5c3ca81f10cf22cba16dc51d099e00045a1880d0baa0acc0b0815b07ea0ea485642d7826e2ea2169d0af0f4e003c1d68149084500ae34f802a85a313f42ed861e859f1e2440642cd96820b2e6718b3c858b0eac82c82bf894643aa12ec5df04b904ae0b0815d025612ac05342bd8b6604dc85942bb9ae2026c7fc42b98efa35c214bc7310d99079e0f3851d0efa03d45a141798f8e0a5a00ac17900290ade43e81bc852f358414b8d70856b0d341de83bb001d0abe645840d0f460f1c37687e285571f9458442a98166029a153c65d08a215443f1817d11b9054631787931b4619b40a88b2e854b0a941cf85970b3613bc00742a5826e2eba14fc6a518c104162ec85e302090a5e3c0809a85230b1c15a877a851f1ed4533800119490a36390871e85131ef4006411b8d46305a04fc049013e144c2bc8d3d091e0ffc0598fff02350a1e2b48049046e333c0c78dd31b5e003a0e6c60d0399028e0f88e4d0d3a34c463e817d001e059c143811f014611cc3bd42858c0e180c00741ab8aa6153c06f81aa85070ec41d9800e827b30d418c83a918322dd409e8177002904f683f8177027909ae34c802a80ef0c9c03b400d801a411a0fbc28304d5001600281f684d72aac1358ff885070a0c3fd8aa885071e2452e87990612200c54a420b8d02103c374829f041624a464b428193822aaa135c001138109a634c80871bc909960d686cc81ef0c9c2b480f680c7018c2914261962e140c59d41dfa186077a084c0010211070e00081c280ff1e4c03f4125824a3fe20d1c66b072d04e633581a2825b05fc2bb407b825a01ea099c13300f502c6058807a816702cc03d40c1827201ea00bc017018104f600b813c802b005409e40fb862203ea12fc30902ad09762d084b683771bec3bf8b3f0de606ea12dcb09162e176457c42558f7a2a72129cb171586063451d41c58e1a0562097c12f00f5065e37d819701271dfc049878d12d204c400081c50bee17cc00781ef04a62d047e9879884a7024c0e285f70be625a4098800f0dfa0e7c75981ef0f1a1bec3d8822394ea2cfc4658798838b000437d86f3101907068058f091775024e4b48131038206f400086fb0de61bfc85280930dfa3acc40741c192d204c45f386ff0df607140e0807b109218aa0e0c1c5095216740aa813900d6126403d4159801e1d1420640e19e323ce203bc0e100ed02ae59d81591aad027604e878115c9027628e80ab167a41340e0809c815700040558b0482b300043a940ab8fca02aa026c32b0ad6374c5af8159138a01320acc56b16be11446e9818102b10136790854d0e1d006e1148225009a0a1415c801b00d21b44684822281cb039458b40fd950a03f4540403f807e000480e403f807e1f94119cd8904662cd2126d0df157908d65328a7684671efc58441fd96762b0c51d8b170ba62b52071c7490e96003a053c0a700f500e6071803883ef3b0c55287c3160503666db823301b2290c3fa8e2c81b308d45258db71b6a0ea406c87230f6a295a06ccdb51b6e0ea41778a3f061e288c11980d903fa292469582e5001e059c0fb8c87089a33b432e41fd846a292c12981fd048a09320fecdb5046a0bbc0fe4253848609363df8a5083fb292c0fe85750f762962124c3ed0ef508d60008a591b6e08cc40090c6846728fc1878a231b6e36d41778233046a00047168a430492295c1ba895d026204e41298d6f113e0932129c00114b21ee4528424d8f5e35342138c8684930bbc6da8db7147e0c3c51182350473000411c4235949608cc3da8a570fd638b4521837512ba08d442680d981b20b9a11cc7b114b108d61fa823504be)) (q (ReplayFast.packedGroup 6 0xc6018899d00661e244e9403380660232018c035139e00c44eb8001136e01dc33989cb0fce022a03bc035139e01dc64089a880ef00c44eb8001136e1fac0454031806a273c3ca809d123222543eb8035139e00c44d986690ce619e433d866d139626b44cc89bf0f0a31ac0618995101615844d4830900ee032a04ec035139e430c33689bf0f0a0272061c9cf18d626544088799050e024617b89a0811f21f41228262806b1df44e98035011b1ec44eb40358efa274c019c0010f6a26da018c2c10066275c01887ed139619ac3bf89be806300c44db89cf006a022e3da89d2806b0b0433989cb00661f9c4eb4033838600c604589cf0f2a022c4e7808f137600044eb80350062178c2a28c95137e00cc4738bad1806271c04889cb215e023433c867b135a26643c5878d133a1e646358c4705de0bdc4ca89a91342012415980530506088411b81a9001e063c06e8ab31abe0574061408f8116273c04789cb0f2a1e6433689bf1016027e3c689a906122672047c08b16aa273a045c00113ae022c00089d7011e239c5d6809113961fe404ec7b113a5024601980350e3a194a047c00113ae26ec2f18031006a1512046c6690581022e3d887fb13a501ee09780a680e327043e18b08807b0f0c1a6834f00de052401e83c302521ebc36587331e761e145a28794807b0f0c1a7834d00de353409981290f5e1b2c0a487e90fca1ccc38a823d00d605dc79d80010102020c59c8b0716562c543e687850f0e2c845a38ae700e20ffc2098db115a600f457b4071962a13542028519189e10b468e8af680df091411e813302521284035406d8102020c15a81d88037086c35180010fde1d0c3f8865d0cbe10b40f5806d0fca01bc3c083390fda01c43bf878300f6006c4ab88430d9901ee00087ef138202dc57c825b15d2035c661407180de1a8c3a183390fda02743c087e504361fc408d865f03d601b43f780010f261dfc07c87830f4201c403d8ad515f22c5c5848ae91cea0984760407b80023a8c00080b70e86197c0ea865d085a01ec2eb80fd1b7a3cec37283930786003c0c3842b0da60d2404580a9014e03142a18cc705b9022e47a8105162101ee29e88e311ce239449f88c711f22b1c0ce83650f6a3a1c57f40718092056400d90ff12ae054a037c7ef0d461d0c3f8811b0cba10b432f81d5043601b43f2800100de28bc3da8a3a80df01c43da806f156a0bec541407195f22b0c12d8a91019e0bec60e406f8f6a398457680db15062fec0fc406d8e8607343d082a68037012400d4045809e007c7178044809f01b4866804f05c101b60278a17143e072c3f28a1a80a70acc1998cc080a301ec035404f8f3206b44f782fd13ce023c4ef808b1426013c50f808d141607c46d2404f8116284c0d689ef05fa279c038806f00da014c0278051012202344b34091811e277c038806f00da014c027805102d605ea046c1ad13de0c244f18c95039d022e0d689ef0612278c17e89e7062a276c04789df00e201bc0368053009e014404581c713f5022e07f81ad13de0c244f182fd13ce027c501808d0122178c31188fb040a022a07fc1ad13de0bf44f3830913c6027c501808f13be01c4037806d00a60234027809100a203fc10489fb0bb2188c47c88e50bce031477181d2841306b44f7830913c60bf44f3831513b6023c4ef807100de01b4029804f00a2071e18581f103a506b60d68a130412278c17b81c713cd022e67a88c7011508260d68a1319c6073a045c08b1c8d06b63fa8a1f1002433204fc09f13ce0bdc18182fd13c6276c4f7880b011e277c00389f319c2284a04fc09f13b60c544f781c70589027e177809f13c60c244f781ad1426071e0e3879481171c5404789df0116024438e8a0b03e2199c60b842d0d4a11944f941c7811e277c33f8673038d06b6177809f0426278a04fc09f035a073a04fc795011e277c334809f1426081633f81ce835b329c4f9408f835a285c036806f00a201c40278053011e259c33d879483a72d544b341ad85ae1df450d417b8f7209ea047c05100e2014c037804f00da023c13d81d3035a278c1028a17061a0144038805300de013c03687851bbe05ea102c08f007d06b6028805300da01bc038804f011e1e240d68a1a83a71ecc50d41ad8f6609ea047c08f035a1e0c3ca8a16835b074c0d68a1683a7023c34381cf8f1a281a0e5c7b501fd06b63c1808f84d6286c047807100de01b4029804f012201440d68a13039605ec37286830ed609ac50d89e3035a284c028805300da01bc038804f039605ec34186e50621072e17281ad142617ec4f141ad839609ac10482030e62081412481cf140e1bcc322878b19d2377416386cb16c206b4261822d1a121dec14882d30562091a0e7c9e304d6286c104825103aa074c0e789ef06ca09ba0e7ce0b039d09be43888ab060a125a124c2050396278c104820300e201bc0368053009e0144124826f02f5092639886f30c8a1e2c6ee8b61045a0924148426f86ae0824047808d04a207540e98871115609bc50f87f513de0c141ef426f84d64332102c73113c609ac50d820900e201bc0368053009e014417f817b040a09bc16f81d284df0d5c047808d10e21edc45589eb02a621f41c9837313de0c141eb420584121cc41358a1b0f6e27ac1a98b7f0d9a22b4098816e83a706dc047808b040a) (q (ReplayFast.packedGroup 6 0x8c07f81008223090c005816f096503fe3c080fe821b038c75741078b7638c475990ee82031ed400d40ff8fca026c15c40fb801a2aa201bc1e71681008e07f8a67006e2c1c0118c471569031e1d78f3a804700dc07d87eb161609540118b0101fe299c01b8b07018e2a0c0148a4b0f0a382c57f40c7806e2c1c07f8d7714cd008e01b8b07018e041c3e38d71020200dc0118b5d160d03fe3c480ff1611041e4008b0881f703ec58440ff806e03ee58380230f31010e02180ff1061031e5aa8b0480df0a540c084f7001d0146121823d00de003c24e84a700a102de1d581708047008c05b80c715fd02de3c680fa804703ec01180fb05de00dc58381070cd21a143368ac916020434541831b016e3b8a086c037160e0bf41818ab5000e28ba083c0370f2a2c1a07dca67006e2c1c17b8a83061a292c1848ab501f62c0401489bc81f700dc58383090f8e35c45aa810681f3085c40b40d795fe000459240d3827e1f12002c7df01a627d475883c30009034e34b874300e23ca432e83c303d6034a05bc2e31409025e59f8a911afa28ea011c78d15fd007e00f8023041901360c880dd023901063448e98807f1684020402d82660d3a00dc01b0f020aea013c50500b2234a00dc02702f2006c016803f0e860abc00087430cbe1974223844303fe0a2c0fd402d80361a840134021877e258200dc7ed0efe2c8c59d8ad50fde2c5c0008037003600b43c081828037008438a80010fde2b54130804d1476006c3bf87f104a602dc5618035006e175c2c48d531cb207f41c98a9111f20bec46c888f02220b644908182804300043f78ad504c22c5c0268a3b00362cec3bf8b230d021fc412980b70c8e2b0c07d8a57006e025c2eb858903fa008447c818319a62f247634097800200d41198681006e00b4311818311f21574669864b085a3b1c04b85530c1e073427f84df173502de58b825b025a2be200dcb2d0f022cec56a804d0efe2c8c34087ef1476098400080b715d2044406b88db174e231c5df8de3166a006c52b404d809a03e2010cad50cea2c8c08880d71af6082c46d86e719ea0874010404d804e1e04026817914ad013656a87ef162e2ba400080b71676098401b82030d1e0434765861f15f2175c026877f1646044406b88db174e33d44638bbf1a1a087422f8b350daa1c5421689151e76099478a410d91f223643bf811081f71fbc58b8ad51676000459680fb0f0202da07cc7f1158503d65928b59167903a61128267044d031e01b8b071926292a01bc0f5055603d43f8878101ea1fbc3e380b7006e2ad40b98b050efe2bfc3728943018e03e201bc173160a1dfc57f86e501d200dc5258e6b01f103a63bf8037021a03a207ac12f0a3a1df407a8b08806f1df43c08037031202da0b9c7f90fda05ca01bc037025f1e0456d4037806e03a60748b04806f1df4584877f15fe147437281af16021ec40f387f1156a03e40638943120e23645fc8d07025e00da0d7c77d02f235c20c4c7ef02e505e600d803e82e705e4584412d8f5631a206dc0db10ce0792092c3871ef1030e061891f0de1046628181c91931045e0c4815881cb2ccc53782f71515000e0018019026e020409680e5075a40840e586ee81cb00043c382bd0f022042036c13701020e9c1a786ef02560e42001c78b057a04dc0008003039e165c85285bd074e08f40b9817d077a0eb4036837704da1e0444385330a52232c0538551035e045c07287b1102a04940e841178232045c10a833a83a32d045928c85165d073e001818102fe072e5a88e15038f04dc1a783a70946402c095806a838b03042cd41c3962a2bdc83d85d900022c1a027cdb514aa093c54740318062013c14640bd809e02f20dac031009e074205cc031009e02e20d6c04f00621cba0d5c031009e3a220cec04f006207ca09dc0310275063e018804f105d061e02781de82f7013c1514177809e06d20aec04f0c510566018804f12d904be02780310685046e02785b0820b013c71140618062013c03040ff8062207207ec031009e2d9206dc031009e2112067c04f00622102039c031009e01ca065c04f1041030e027883c80b3013c02c409f809e20e204ec04f106d02460278834811b083c4ad408b8d661212043c2cd164901c635281c4806b01c414040338f3200cc1808035010e2a0c04588010602000468c408b80021e4c167408780660c043da8789152101f63da8a8300022e8a01ac0330602200c54887f7174500ce003878914ae08e400387b5149500c601a89cf010e26540188cbd135100c60188033137d00c601889cb006a338c4e74031806a273c04389950116266401889c3006626fc6358799194e267418189ad134207c4726807c806700d44e78087132a31ac01940878116266401a89cf0062270c04389cb0f2a1e6433f89bf011a26a4134809d1341023601a8091139d021e0458999006a273c04689ad0f321e5434289bf010e027a048c3090065021e01889c3006a273c04380911341021e34f81f10192021c1088166813b00d44e7809185ee00ca046c0311386022c4cc869f006a273c0248799011a26a400382b3133a318c048408d8062270c34f8035139e0c2417e899d134207c477182371c9a4212045c035139e022c34389bf0f3200d44e7830d0065022e01a8795139d01de35284490ad206aa019c78d1339) (ReplayFast.packedGroup 6 0x295c2fd8a74802700046b880230f6a001c0dd8035000a031c3fb89690006320c0068a91167e073479c84f3003a04a45f6879905ee29d2002c0011ae2008c3da800703761bcc0558035002a003459f86690d161a340888ad514ae00140094015801a000401187b5000e2cfc561825f001a008c3da8797167d001e003800d0002008c3da80168027003407c87e2800f003437b800100461ed45918b3f000e1dc40098c951659004e00680011ae200d472c82d500461ed459f8c8b01921e947bf8d13124a0522003c00d0002008c3da8b3f1ae22a443fa82408007003400080230f6a2cfc01a8d71048a00845dd831712c22a4426383af1586001c0de887d124a004c59183351efe07d400140138002006401a824503fe2eec6b88961075e001c0de80230f6a0c5c263892514ea0d5c56184ed07820e4c0108a910de606ec05580e1122a295c0ea835c800f003400080230f6a00d46b8802115222cfc4b083af15860bf45dd8019048a07fc27683c1062e001c37981bb015603844d58a56800f00340008d71006a0ebc00a80230f6a2cfc5618b23066a1dc40b7800384962cb2000c0011ff2000c09b80130182091400386d302a60c5c36384a9016e3f6c1e6400780023fe40018137041e02ac0158587002603043d88039000e338c0194039826e04c40aa80388057000c0008ff90026030409b81310056017401cc0930071017600180011ff204dc1078f77006500e663a8f0500d6003c14e8da0806700347fe40138002004c01b85871ff2000c0428039000d004e3d8800d00023fe40018085167e04c40158427115a3dda003cb230f62035a001c001000e000c3d88037095601742cd400780023fe40198013069e0d4c0de823d054a01ec037800680f706040be859d1722029a037c0011ff2004c15287b1006e01760aa8b25007305443ca4013802600e400087b10f3200da01cc00100261ec401b8039021241c201cc00100663fe41b7892506f2128c0478b990389004e006803300023fe459f80131586017418a830905fa28ec53a8a9100de00e41544013806600047fc8eb309462eec009403980023fe4019806f03de00e4007800705e501be5dd900b09523f6a02ec00d00d900ce0008ff90066128c25486c90d860d541a98fa1016e249400783bd00020174006822280db1e6459f405d8f6201f40b680368067167400680011ff200cc27b81c1038a3644718806f06aa0d3c12182851ffa0224053808b0f6204246ac8ac50f3202cc18a8a3c806708f41a982710da1000e25580030b3500ae0008ff902621644019802b018100ce006859100023fe409b8b3f048a2eec368820f032e3dda003c00300023fe400380c10b222eea003c00d00023fe40018b3f0066019c0b0815f0b7e0e7c73281bd00f6001c007805d15863ffc65e8a3a806700047fc8033048a0ada019c00d0002000c59f8013158632f451d808b014e3ffc11f400380023fe42558003026200ae09b808d001a00047fc8003010a005a001c00d00662be425580190b3e00047fc8b43167e004c5f38ac30bae025c00181810bee05d40bf8ae9162e32f41a7806d1476212408586cb080a1c542168c2f0f32115c05482ef06262a4408a8a5700561e34024807e812f2f9c00c80011ff20284729832f1b22025c00e40a1843236444da82db047a09c414a8350806712ac00c80011ff200cc0098be70c0e0a1412181ef20b21b4c424810d06a100ce25580011ff204c409b8085011a00ca042c137026212ac049872b20b201ac24c800e8067003400bcf77167d004e0008ff9002e004c083800680270bcc2cd80b7057d001e00680011ff22cfc0098085016e0ea41d68bf1000e2a440778b3b0f320bdc6708a7500662b52042c00d00023fe459f8b7514ea31ac51d8fff005335dc548401380023fe42558be7012e05fc05b80a10025005e0008ff9010a041c00b80288143090c82c84d31f6500a6006808500023fe459f80a7012e02dc5ba879900521e5204bcbe70002001c2f98efb032e345200bc0011ff2057c0458be7002e2dd405b806f0be60652045c00d167e3fe43cc8795005202cc51d8097062a2b0c1d48b74805300347fc8b3f14ea0c246e782f715860364548802901162cb43398b3a810b00340008ff9167e166c25182a51d6624945618c4714e9001e0068d7116863b3459f8735215e001c73b8794800f00345a18ecd01162a446b88b3f1ff2021408084a90b3a17cc58b808315f242bc59182f320a23c345cc832f02c21b545748e6501422ffc06280ef1a721e6447182f7120a29d4637800715a902860068d7116863b34179905102b6057c0b08f0d01162a4404284a90b3a3fe48578b3f1cca029c5ff8d9306d21e641f183031abe28ea045cff91ae200ac10780a1001e05ac59690af01162c8a080c2850d75022e006814c805700340b58b2d167e02041de8003026e108c1a7900b074e175c2fb817f050a071c0958af91c2a22b403584cf099600ac3cc853d05de239c1758bad03aa1b2c38a865280570034015842d2022267c0458489014e044c2c040a184860eec05040ff801a19a4560867b148a08dc39280ff152a0efc56287bb004642bc12640ff8cd208dc1a083cb0fce42d204dc0010045006e0c58116801b026c006879301fe00dc3db801a81ff026c144401b8fca006a04dc7810136)))) (q (q (ReplayFast.packedGroup 6 0x2e611e8c11016e045c7d9403b81be00ec0ab80c70002016c054804302ae0362021c13100170dd409e800b0e8a02dc086800e8077055c06380010f8e037c0158039003201f402d80bf01e600ec027820301520bbc00a8803010a1ef407d83750f0e03240618e751f86049c03680291aca010c2d080f900ea047c07f87590025010e281871d07a202e40218e1311f20a6466b86250bae17740c2807507ea03fc05b40c38cea1f1c06f801900fa016c05f80f30076013c10180a907a2167c3dc806d008623e466b85dd023a0444035823d02a6039c06b81b11321010e38e86750a0602e412b8e13023223644628cd31fc637ec66480af018612f4204804308cd02e638e8675125624c446c8cd311fa37ec66b85e90171046638e86751932046449585e911b2334c6fd80b8818705ec09c80c281733324326864b03c602e20a9c2ad06e208f40b2413d80160c5c36580ff01e203bc05b800f1d6600b2029c74500a5038607086ca82571eec08840e181de01aa06fc03b05ee037c0958a750f2a00ec17b878501c104ae01d82f7051d00d640080350f62031a02dc05b017f00ec05f813d0031040e2d085410a46031411d405b815204ac0548103018e00043dc87bd0f7601b407d87af00b6064c08e80b08207000401d82f7000633c401d82f701521ebc02d81930206054c08e80b114b9054e0018e3a8207000c67240b1822a06f40b180b101e2008a075c5690cdd036600680c68077017401d80d901be040c670805c81cb03bc03a40df8002200405440998ad219bc06f804901d6026400782ad10ba111403584c9091900ee02e803b0206054c0ab80c70f621e14548405381fe1b2a006c7b9001900ee02e80bf009e056c17780a900761c14000403b81ca057c359805300920acc11481a90ef620042868511152200ec0358fed03260fd41b98f7c82b702a4027805d017e057c17786b300a601241598229035236ac715895702b5057e02986b305660a4c04c873b0075056e0ad805300920acc359822903521714286803b1fda2a441a68f7c82b71d6c704415780021fac0544155822a008a0a9cce301ad0546752834e829f1eec01b414d820201d20a5c0c1023d04fe0a5811a827b0bd400b41378f7e01b2059c06d016600dc3df809a8267200401a41318f7a03ea086c113069d028e28e8085002e028c0628a1481f3043407c800e825f02cc01b412d80f6337404240338872102c661400580be1e62001c00314e200cc535801916b204ac00280188067000c0198a6901361fa40ed40338c2e04ac3c2803282571fac00041298eca12e43b441258af201242438e550a1e142c0908ea50569004e18b80128047166c011411f8b2e008a060c0c1004504762e18022822f164401141158262008a089c137004504462e08022821b181c011410b8bee008a084c5f30045041e2f88022820316dc01140ff8952008a07cc603004503c6255802281df128c01140ed8eb6001a00fc01f02ed03a60ce827e80971a9402540e780d2049201dc6a50075009601281aa81cb1ab46ed4051848a0142070c45900310366848802a81af3db400440c994c60082063cfd3006d02ee838803681030364044405f9b6e02a4177800506120c3c515805f1576020455f808319c22aba041c0490d4a02ea040c0a91b6e0014184805f157605ac06487390499017e002830900be30fc55740758b2a008a02fcced1b6e02a40028309061e28ac02f81ed03d201d406e8bb71ffe10fc02481a50a1a122420b80d680eb001418481a500ea00140548309061e28ac1778083192a1e5455c80ff05cd01d602f8db7015207b403a80050612069400280810001017e0028309061e28ac17780a91b6e0ba40d282370092089406e8bb70a1a035c02481bf1ffe10fc02f40059b6e02a41778a5f062a289407080c701ca298402480050d4a31f405d811f01e103960708a5f1b6e02a40638c3f14da329c6708a6b14e2059c0ee40e19b6e02a40f88004818f02a41848315144a03741778f2705d60c2405483bd046902063f380a906120c3c51580dd01020bbc83887bb00461ef454a87b9018e2af206bcc951571001652f800121fa1e1400240c78dea3c3400783bd05cd02ee0f8829f01d23be469840b38f7201b2055c039010a0054709802a801b003407240a9801a1092027c00d009d029e006819a814b00340e140a3801a03b2043c00d010d028600680a4812f003405d4093801a4372047c00d119502360068fe880f3003403c408b801a38f2044c00d14a902160068b1480fb00344c2407b801a2b02037c00d102901b60068b3280bb00345474039801a2ce201ac00d167d00ce0068816805700345694029801a2bda010c00d15cd00660068a72802f003451c4015801a2caa004c00d1641001e0068b46800b1e6464a830914d5000e3f38001800200241194001801a00046b8800300461ed43a18b2d167e1ccc13b4003801a00046b880230f6a2cfc0018b23000a1e5464a8007194e39dc1398b2d05de2b543fa80a3029d004e36680510d95001e00680230f6a01b2001c00100461ed40018157001a008c3da8b3f188e2b0a001c00d0002008c3da8b3f006a35c400286cd00061b2c0288bed14ea090c01483af05aa39643fb8bf713d2039a002c00d0002008c3da8b3f006a001c37981bb0156001400981dd027a) (ReplayFast.packedGroup 6 0x31c01580cf1bea0e6c61c405f80ba021401c809b00421684168825d0c8e002403e87d70052029465b8bfd0bce14f428080d1085a02cc35f8915017e075406380b912f100b601c8647013602142d0800900f601f45e98881008e169479980951bf6148400b802b00c2102c01682d50096022405382a1020a20c442988bd028e00bc01480a5041a21ac4398c2d11fa097416880d51c2d00b600480611102241404d805d00aa1734012835706b2067c07d805f0c6a19a405387bf00da1d0c038865d0786110c016405f8daa02cc3a186cd0456069c0ea81d70cbe1a94044405583720d842e6403591b22394081401d82920072011c7e900330064002814e8027004c0a8401980aa006400280370046017c0984023800a00dc098801900aa1bd4011805500321bd401a806702a23e845ff40678dea00d475290ef00ad017e37a803500be008e088802280bf07bc752834f06a60ef411e800f00d603fc08e815480af013408f811d00d50156002812e80330064037404d8222039200cc7ff0031011e2d48e1880331e1400c8047006d006600c878900bd00660338019009a1e5a023c047015101362b08669000e11240874047803202843dd80830e0601d200cc019010d009e1658b24803302a40508067000a01f403d8039001200a405d8789003201344a6894f12a2241c4478cd319ea20ac02b8007002a192c60d8cc50a0e10b40ea815d00ba009c00c800900f61e1c17783070116005c0448049024a0484203838d0c661b54368402780fa00a46698015198a01ec00c888f0a0e057402e803918360754325842d120e068c47288830f0e008422e861700aa379c060802705320a840448069064e01240928047043d01a6034802880af0324050405587420a6c0a287650dd2009a026c0190f0e0084004803900f601f405080670f7601e4003801500ae0bbc183808f0116005c04485790092013402a84d70bda141c21d8093001e245c4c38865104d015603380a10f760bbc047857900920134039808b00f2001c080845d0c2e1e1c02a89110c96306c21681d5024a0e340a6815502121ebc673405584f21eec482888100a901ce080827500fe1cb202ac1a305e20bbc03980cf018221a4468805506c602bc28282c9036206cc0f28c1b19a624ac3b4829907aa087c3ed81ed00ff175c01d800e80af1eec03c801500ae17b421d8cfc80af01f43dd8079002a117430b87c7019a223445389111252306c662815d00ae0e8414d827d028a0d84013405784f21eec22e8617019e015c3ed83931ade01fc48688891bce02f433b87650162036a03fc0cf11a2040422e86170346030402a81410a0a1ebc03587690a1e03bc26a82a1080e036c0d0863680af033c3ec80d700fe030c02b88db174e030206bcde717b2050a066c2790f7624145e988810346379c060829b004e24ac6698cc5019a10443738632819b046c6fd8186804f04a401340c181fa033c04e80bd0822341a05dc0050072028438e80c9002900163c4800481431e2405040b187a62522050c12f014202ec07a40a19f4e02366718f8880ff234405840678f0a028403f803700ce1eec3de80fb011a01d608080750106041c08f803b01e20df411e8113001e03041a6829520690236381808c81431e1c03f8021005600a400480a1007200dc03e86170f8e033400a871d0f76212c62589110dd21b9c5e98521027e1492066c07f006e019c05480c98f7601e6080807881732144067839b01a901e605c8078817f35ac0d64079826a01e404c810b02120dfc08a839f001d02e63a38745017e02e2063c159017a1d92061c0bd027502fe085800e80ff1e1403f4027804e1da203cc101017204d403c40b98e8e1d1405bc00f0226047a058c0bd0a0a05643b540a98f7a07da04cc7af01c102363dd8083820e01e6080814d01de03c4752806b029604540de4075820e0532034c0cd002d019e3c2807f025d016e09c8bb1045d002e001809b05de002c18280790ae9013e25086ca804703bc0118035806a044c107404b864e020a021c7c301f500ee07f8074806b045401a89650181002e054800b01be1ed4099403581e21b2a006c0a90016037c3fa80348017000405f804f0076012406f805b01520bbc005838700ce00343f580c700961eec02180d7011a02c403590f7047a080405b404b81521fac06c400d81521fac06387bb0152013c005811d00d60ab43eb8067070e02fc02d803b1006012406f82ef001a3d2c025808d01ce014e10080b880970124352819900a6120c007804b1565019e06f87c71ce5002e05f803b009e019c054805b0d4a1fac063804905de00343dd8069001603bc0614067819202a43f580c701be200c04280670bae177403a80ef0019019e06f80c901521fac06380bf009e00ec024805b05de026435687bb01d6019c20984c308fe1ee406b806d18da19bc0468be112c503ae3f587b900da03bc44940d781521fac06f804f05de0f9c1f980e70e460232033c06700921e1c06b83e707e6039c391813081cf05a487940d78ad201241fb80ea81331e1406b80a90fd6031c06f8039002a1c740348067009e02fc01d804905de03b46d583e507da0fcc04c802919fa1ee4046842d00da0d3c6a68f3f0181035e05487eb0f76031a064c0a90fd604ac06340c3a0621b4445782248077055c06387bb0075)) (q (ReplayFast.packedGroup 5 0xea44ae8d6f0e46090c0288113022a003c3d7806b0d9613dc026400780060dd400340098f1200343cc4007800e1f2c6b2800b01f2052410c8009026a0262005c03b016d0026001837500ca04540aa805701fe0072003c003023a04443d7806b047a014a002c80300071e1400c87e7000a002400580150032026c01180850f0e00842d0807b0f12000c3eb87c70072001c00d803f00220bbc04583070102005c00988c311c623dc488801f01ee00ac28180410c49007e04285a105a2097400a803f00fa00a40528c690066235c310802b030a02cc08180350d7e236c4778ba7034601640658187119e37f43e180d28027001400c8789000601ec0088307002e0bbc3c3809b0012008c042800b0072001c00d8015004216844828bd30346011c6fd8521036a009436a80b3033e1f0c07d83bf05ce03747ff80e3009e004a008c7870032026c3c48003000a01ec0048023010a002c01c8007003600842d0801f10da229c47188f7125200b403380850072026c2d082d100f6097400a803f00fa056401e8011013e027400b88330062063c055802f01ee02240db820c807f1b9c208898b0b4900f60d181b906c23482008c5a1031a02b4008803f00c609640db8044805b021404d85a105a2097403e8029014a1f0c74e88d70bce2ff407d8017018a14041df82e705da056419381d5011206dc103401f80321e1c04d87890006001403d8009004602140058039000e006c01085a117a622040238dfb0a4206d403086d501660b0c1ab835901f63054731803d00a2038c365401b802a00842d0807d00ba003402d8067003623dc12e82d1019e007c04880c11212169200fc1a3179e015200dc02100ce016c03e890517a61efc07481b5034637ec2908359017a0094030887703c208c40d3400b8032026c002807b0f12191c00d800b0085006e00c8023000a1e1c3c480030fce026c04280210b42002403d8039005a215c436888d114e238c47b89290092051c01480a511ae3b2c74e801b0056005c02580a68037021401c85a105a201ec12e807d005202947658e9d17fa188401580170a02006c0258089036e083400f8207005e033c13e883106c20272024c0390c8e026c04280210b42002403d806700be19a404b80a70d02012403b80170146175c0964049810a168402e806705a2097403e8029014a32dc5fe85e70a7a005c27d850101a210b40248489080e148446a88df1162222402a809f012222fc430843d0f860fec091858a80cf02bc1b1827e80bf01740428039013600842d082d104ba019c02f4041881e0104281820b0169019e323800900fa026c3eb81370d7e1d0c05f8de1031e) (q (ReplayFast.packedGroup 1 0x1fac09740058012000c3f58005006e1eec00381308013000c3f58785004e1e140068fa7001a00243de800b154d00360468ce320ae0024005c7bb0006) (ReplayFast.packedGroup 0 0x1000620040048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  intro h44 h58 h59 h61 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3305 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z3998,Z950,Z950⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),Z4067,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,Z2659⟩,⟨⟨Z557,Z3764,Z557,Z557⟩,⟨Z1384,Z4134,Z1384,Z1384⟩,Z2025,Z2787⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2272,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1733,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,Z1884,Z2681⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,⟨Z1406,Z4150,Z1406,Z1406⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2813⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2330,(R u128 (R u122 Z3090 122) 128)⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨Z1043,Z4033,Z1043,Z1043⟩,Z1774,Z2583⟩,⟨⟨Z472,Z3652,Z472,Z472⟩,⟨Z1283,Z4099,Z1283,Z1283⟩,(R u70 Z1935 70),(R Z2723 u49 49)⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨Z1428,Z4166,Z1428,Z1428⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2841⟩,⟨⟨Z876,Z3966,Z876,Z876⟩,Z1575,Z2363,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4051,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1822,(R Z2643 u113 113)⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,⟨Z1354,Z4117,Z1354,Z1354⟩,(R u7 Z1977 7),Z2759⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,Z2254,Z2875⟩,⟨⟨Z913,Z3982,Z913,Z913⟩,(R u128 Z1617 128),Z2387,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3309 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z4002,Z974,Z974⟩,Z1698,Z2422⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u71 Z1146 71),Z4071,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,Z2663⟩,⟨⟨Z562,Z3780,Z562,Z562⟩,⟨Z1388,Z4138,Z1388,Z1388⟩,Z2038,Z2792⟩,⟨⟨Z749,Z3935,Z749,Z749⟩,Z1523,(R u61 Z2279 61),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1744,(R u128 Z2464 128)⟩,⟨⟨Z421,Z3616,Z421,Z421⟩,⟨Z1194,Z4087,Z1194,Z1194⟩,Z1892,Z2685⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,⟨Z1410,Z4154,Z1410,Z1410⟩,(R u122 Z2155 122),Z2819⟩,⟨⟨(R u65 Z821 65),Z3953,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1561,Z2336,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z187,Z3388,Z187,Z187⟩,⟨(R Z1053 u69 69),Z4037,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1780,Z2613⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨(R (R Z1294 u25 25) u58 58),Z4104,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2201,Z2846⟩,⟨⟨Z886,Z3970,Z886,Z886⟩,Z1581,Z2371,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3505,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4055,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2647⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,⟨(R (R Z1372 u89 89) u123 123),Z4121,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2766⟩,⟨⟨(R u7 Z700 7),Z3912,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2258,(R Z2884 u64 64)⟩,⟨⟨Z926,Z3986,Z926,Z926⟩,(R u128 Z1626 128),Z2392,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3313 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4006,Z979,Z979⟩,Z1710,Z2430⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2667⟩,⟨⟨Z567,Z3786,Z567,Z567⟩,⟨Z1392,Z4142,Z1392,Z1392⟩,Z2049,Z2804⟩,⟨⟨Z772,Z3941,Z772,Z772⟩,Z1533,Z2311,(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1028 u5 5),Z4025,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1749,Z2560⟩,⟨⟨Z448,Z3620,Z448,Z448⟩,⟨Z1204,Z4091,Z1204,Z1204⟩,(R Z1904 u69 69),Z2691⟩,⟨⟨Z616,Z3831,Z616,Z616⟩,⟨Z1415,Z4158,Z1415,Z1415⟩,Z2161,Z2833⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,Z1565,Z2353,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z4043,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z490,Z3689,Z490,Z490⟩,⟨(R u122 Z1315 122),Z4109,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3886,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2853⟩,⟨⟨Z896,Z3974,Z896,Z896⟩,Z1587,Z2379,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3512,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2651⟩,⟨⟨Z526,Z3749,Z526,Z526⟩,⟨Z1376,Z4125,Z1376,Z1376⟩,(R u71 Z2000 71),Z2778⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2262,(R u128 Z2896 128)⟩,⟨⟨Z933,Z3990,Z933,Z933⟩,(R u128 Z1632 128),Z2409,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z4010,Z992,Z992⟩,Z1724,Z2439⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z1879,Z2677⟩,⟨⟨Z576,Z3792,Z576,Z576⟩,⟨Z1402,Z4146,Z1402,Z1402⟩,Z2062,Z2808⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,Z1537,(R Z2326 u125 125),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨Z459,Z3627,Z459,Z459⟩,⟨Z1213,Z4095,Z1213,Z1213⟩,(R u6 Z1921 6),Z2695⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,⟨Z1421,Z4162,Z1421,Z1421⟩,Z2170,Z2837⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,Z1570,Z2359,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3434,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1797,Z2630⟩,⟨⟨Z503,Z3710,Z503,Z503⟩,⟨(R (R Z1345 u25 25) u59 59),Z4113,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2755⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,Z2250,Z2857⟩,⟨⟨Z902,Z3978,Z902,Z902⟩,(R Z1609 u64 64),Z2383,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4063,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1835,Z2655⟩,⟨⟨(R Z552 u44 44),Z3760,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1380,Z4130,Z1380,Z1380⟩,Z2005,Z2783⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2267,(R u128 Z2903 128)⟩,⟨⟨Z942,Z3994,Z942,Z942⟩,(R u1 Z1647 1),Z2413,(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3306 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3999,Z951,Z951⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),Z4068,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1842,Z2660⟩,⟨⟨Z558,Z3775,Z558,Z558⟩,⟨Z1385,Z4135,Z1385,Z1385⟩,Z2028,Z2788⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1519,Z2274,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1741,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1184,Z4084,Z1184,Z1184⟩,Z1886,Z2682⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1407,Z4151,Z1407,Z1407⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2814⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,Z2332,(R u128 (R u122 Z3091 122) 128)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,Z1775,(R u122 Z2587 122)⟩,⟨⟨Z473,Z3653,Z473,Z473⟩,⟨(R (R Z1291 u25 25) u58 58),Z4100,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u6 Z644 6),Z3876,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1449 u25 25),Z4167,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2843⟩,⟨⟨Z878,Z3967,Z878,Z878⟩,Z1576,Z2365,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨Z1365,Z4118,Z1365,Z1365⟩,(R u7 Z1978 7),Z2760⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,Z1493,Z2255,(R Z2880 u64 64)⟩,⟨⟨Z916,Z3983,Z916,Z916⟩,(R u128 Z1620 128),Z2388,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3310 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z4003,Z976,Z976⟩,Z1701,Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4072,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2664⟩,⟨⟨Z563,Z3782,Z563,Z563⟩,⟨Z1389,Z4139,Z1389,Z1389⟩,Z2042,Z2800⟩,⟨⟨Z755,Z3936,Z755,Z755⟩,Z1529,(R Z2298 u41 41),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4019,Z1004,Z1004⟩,Z1745,(R u128 Z2477 128)⟩,⟨⟨Z431,Z3617,Z431,Z431⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,Z1895,Z2686⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,(R u122 Z2157 122),Z2823⟩,⟨⟨(R u65 Z824 65),Z3954,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2340,(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,⟨(R Z1055 u69 69),Z4039,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1783,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,⟨(R Z1295 u58 58),Z4106,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1475 u89 89),Z2203,Z2847⟩,⟨⟨Z892,Z3971,Z892,Z892⟩,Z1584,Z2376,(R u128 (R u122 Z3195 122) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3508,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4056,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,Z2648⟩,⟨⟨Z521,Z3724,Z521,Z521⟩,⟨(R Z1373 u123 123),Z4122,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨(R u7 Z703 7),Z3914,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2259,(R Z2885 u64 64)⟩,⟨⟨Z928,Z3987,Z928,Z928⟩,Z1627,Z2395,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3314 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z4007,Z981,Z981⟩,Z1720,Z2432⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4076,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2674⟩,⟨⟨Z568,Z3787,Z568,Z568⟩,⟨Z1393,Z4143,Z1393,Z1393⟩,Z2054,Z2805⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1534,Z2317,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,Z4026,Z1031,Z1031⟩,Z1751,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z450,Z3621,Z450,Z450⟩,⟨Z1207,Z4092,Z1207,Z1207⟩,(R u6 Z1912 6),Z2692⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,⟨Z1418,Z4159,Z1418,Z1418⟩,(R u122 Z2162 122),Z2834⟩,⟨⟨Z854,Z3959,Z854,Z854⟩,Z1566,Z2356,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1069 6),Z4044,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z493,Z3696,Z493,Z493⟩,⟨(R Z1316 u89 89),Z4110,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2854⟩,⟨⟨Z897,Z3975,Z897,Z897⟩,Z1589,Z2380,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3514,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,Z1832,Z2652⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,⟨Z1377,Z4126,Z1377,Z1377⟩,(R u71 Z2002 71),Z2780⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2264,(R u128 Z2899 128)⟩,⟨⟨Z935,Z3991,Z935,Z935⟩,(R u128 Z1633 128),Z2410,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z4011,Z995,Z995⟩,Z1725,Z2444⟩,⟨⟨Z368,Z3594,Z368,Z368⟩,⟨Z1172,Z4080,Z1172,Z1172⟩,Z1880,Z2678⟩,⟨⟨Z577,Z3803,Z577,Z577⟩,⟨Z1403,Z4147,Z1403,Z1403⟩,Z2063,Z2810⟩,⟨⟨Z789,Z3946,Z789,Z789⟩,Z1539,(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,Z1763,(R u122 Z2578 122)⟩,⟨⟨Z460,Z3629,Z460,Z460⟩,⟨Z1214,Z4096,Z1214,Z1214⟩,(R u6 Z1923 6),Z2697⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1423,Z4163,Z1423,Z1423⟩,Z2188,Z2838⟩,⟨⟨Z872,Z3963,Z872,Z872⟩,Z1571,Z2360,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3436,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),Z4048,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2639⟩,⟨⟨Z504,Z3712,Z504,Z504⟩,⟨(R (R Z1346 u25 25) u59 59),Z4114,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1971 7),Z2756⟩,⟨⟨(R u70 Z674 70),Z3901,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2251,Z2859⟩,⟨⟨Z905,Z3979,Z905,Z905⟩,(R Z1610 u64 64),Z2384,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3524,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4064,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,Z2656⟩,⟨⟨(R Z553 u44 44),Z3761,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1381,Z4131,Z1381,Z1381⟩,Z2011,Z2784⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2268,Z2908⟩,⟨⟨Z945,Z3995,Z945,Z945⟩,(R u1 Z1653 1),Z2414,(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3307 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,Z4000,Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),Z2420⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),Z4069,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,Z2661⟩,⟨⟨Z559,Z3776,Z559,Z559⟩,⟨Z1386,Z4136,Z1386,Z1386⟩,Z2033,Z2790⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,Z1520,Z2275,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1742,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3614,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,Z4085,Z1190,Z1190⟩,Z1889,Z2683⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1408,Z4152,Z1408,Z1408⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2815⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,Z2334,(R u122 Z3092 122)⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨Z1048,Z4035,Z1048,Z1048⟩,Z1777,(R Z2590 u113 113)⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,⟨(R (R Z1292 u25 25) u58 58),Z4101,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1940 70),Z2730⟩,⟨⟨(R u6 Z647 6),Z3877,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,(R (R Z2195 u44 44) u59 59),Z2844⟩,⟨⟨Z882,Z3968,Z882,Z882⟩,Z1578,Z2367,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3479,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4053,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1824 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨(R (R Z1370 u89 89) u123 123),Z4119,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2764⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1494,Z2256,(R Z2881 u64 64)⟩,⟨⟨Z919,Z3984,Z919,Z919⟩,(R u128 Z1622 128),Z2389,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3311 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z4004,Z977,Z977⟩,Z1705,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4073,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,Z2665⟩,⟨⟨Z564,Z3783,Z564,Z564⟩,⟨Z1390,Z4140,Z1390,Z1390⟩,Z2043,Z2801⟩,⟨⟨Z758,Z3937,Z758,Z758⟩,Z1530,Z2304,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4022,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2483⟩,⟨⟨Z437,Z3618,Z437,Z437⟩,⟨Z1200,Z4089,Z1200,Z1200⟩,(R Z1900 u69 69),Z2689⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,(R u122 Z2159 122),Z2824⟩,⟨⟨(R u65 Z830 65),Z3955,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2341,(R u128 Z3097 128)⟩⟩,⟨⟨⟨Z190,Z3403,Z190,Z190⟩,⟨(R Z1056 u69 69),Z4041,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨Z1309,Z4107,Z1309,Z1309⟩,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3883,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2849⟩,⟨⟨Z894,Z3972,Z894,Z894⟩,Z1585,Z2377,(R u128 (R u122 Z3196 122) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2649⟩,⟨⟨Z522,Z3733,Z522,Z522⟩,⟨(R (R Z1374 u89 89) u123 123),Z4123,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1505,Z2260,(R u128 Z2890 128)⟩,⟨⟨Z929,Z3988,Z929,Z929⟩,(R u128 Z1628 128),Z2399,(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3315 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4008,Z985,Z985⟩,Z1721,Z2433⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2675⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,⟨Z1394,Z4144,Z1394,Z1394⟩,Z2059,Z2806⟩,⟨⟨Z778,Z3943,Z778,Z778⟩,Z1535,(R (R Z2323 u105 105) u125 125),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,Z1752,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z451,Z3623,Z451,Z451⟩,⟨Z1210,Z4093,Z1210,Z1210⟩,(R u6 Z1918 6),Z2693⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨Z1419,Z4160,Z1419,Z1419⟩,(R u122 Z2163 122),Z2835⟩,⟨⟨Z856,Z3960,Z856,Z856⟩,Z1567,Z2357,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),Z4045,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,Z2626⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨Z1322,Z4111,Z1322,Z1322⟩,Z1952,Z2753⟩,⟨⟨(R u70 Z668 70),Z3897,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z2855⟩,⟨⟨Z898,Z3976,Z898,Z898⟩,Z1592,Z2381,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3515,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1833,Z2653⟩,⟨⟨(R Z550 u44 44),Z3758,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1378,Z4127,Z1378,Z1378⟩,(R u71 Z2003 71),Z2781⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2265,(R u128 Z2900 128)⟩,⟨⟨Z937,Z3992,Z937,Z937⟩,Z1634,Z2411,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z996,Z4012,Z996,Z996⟩,Z1730,Z2450⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,Z1881,Z2679⟩,⟨⟨Z578,Z3808,Z578,Z578⟩,⟨Z1404,Z4148,Z1404,Z1404⟩,Z2117,Z2811⟩,⟨⟨Z790,Z3947,Z790,Z790⟩,Z1540,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,Z1769,Z2579⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,⟨Z1215,Z4097,Z1215,Z1215⟩,(R u6 Z1924 6),Z2699⟩,⟨⟨(R Z628 u69 69),Z3870,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1424,Z4164,Z1424,Z1424⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2839⟩,⟨⟨Z873,Z3964,Z873,Z873⟩,Z1572,Z2361,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,⟨(R (R Z1348 u25 25) u59 59),Z4115,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1973 7),Z2757⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,Z2252,Z2862⟩,⟨⟨Z907,Z3980,Z907,Z907⟩,(R Z1612 u64 64),Z2385,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),Z4065,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1838,Z2657⟩,⟨⟨Z554,Z3762,Z554,Z554⟩,⟨Z1382,Z4132,Z1382,Z1382⟩,Z2019,Z2785⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2269,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z947,Z3996,Z947,Z947⟩,(R (R Z1661 u41 41) u49 49),Z2415,(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3308 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z4001,Z973,Z973⟩,Z1693,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4070,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,Z2662⟩,⟨⟨Z560,Z3778,Z560,Z560⟩,⟨Z1387,Z4137,Z1387,Z1387⟩,Z2034,Z2791⟩,⟨⟨Z746,Z3934,Z746,Z746⟩,Z1522,Z2276,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1743,Z2462⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3615,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1193,Z4086,Z1193,Z1193⟩,Z1890,Z2684⟩,⟨⟨(R Z604 u5 5),Z3826,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1409,Z4153,Z1409,Z1409⟩,(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3952,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1558,Z2335,(R u122 Z3094 122)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,Z2594⟩,⟨⟨Z477,Z3656,Z477,Z477⟩,⟨(R (R Z1293 u25 25) u58 58),Z4102,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2736⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1462,(R (R Z2196 u41 41) u59 59),Z2845⟩,⟨⟨Z884,Z3969,Z884,Z884⟩,Z1579,Z2369,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1825 u44 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z516,Z3721,Z516,Z516⟩,⟨(R (R Z1371 u89 89) u123 123),Z4120,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2765⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1496,Z2257,Z2882⟩,⟨⟨Z925,Z3985,Z925,Z925⟩,(R u128 Z1623 128),Z2390,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3312 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,Z4005,Z978,Z978⟩,Z1707,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,Z2666⟩,⟨⟨Z566,Z3784,Z566,Z566⟩,⟨Z1391,Z4141,Z1391,Z1391⟩,Z2048,Z2802⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,Z1531,Z2306,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2541⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨Z1202,Z4090,Z1202,Z1202⟩,(R Z1901 u69 69),Z2690⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,⟨Z1413,Z4157,Z1413,Z1413⟩,(R u122 Z2160 122),Z2832⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3956,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1564,Z2342,Z3098⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3410,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1786,(R Z2617 u49 49)⟩,⟨⟨Z484,Z3670,Z484,Z484⟩,⟨Z1312,Z4108,Z1312,Z1312⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3884,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨Z895,Z3973,Z895,Z895⟩,Z1586,Z2378,(R u128 (R u122 Z3197 122) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3510,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),Z4058,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2650⟩,⟨⟨Z525,Z3737,Z525,Z525⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,(R u71 Z1999 71),Z2777⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2261,(R u128 Z2893 128)⟩,⟨⟨Z931,Z3989,Z931,Z931⟩,(R u128 Z1629 128),Z2401,(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3316 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4009,Z986,Z986⟩,Z1722,Z2435⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,(R Z1876 u5 5),Z2676⟩,⟨⟨Z575,Z3791,Z575,Z575⟩,⟨Z1395,Z4145,Z1395,Z1395⟩,Z2061,Z2807⟩,⟨⟨Z784,Z3944,Z784,Z784⟩,Z1536,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4028,Z1034,Z1034⟩,Z1754,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z454,Z3625,Z454,Z454⟩,⟨Z1212,Z4094,Z1212,Z1212⟩,(R u6 Z1920 6),Z2694⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,(R Z2165 u105 105),Z2836⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,Z1569,Z2358,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3433,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4046,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1796,Z2627⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,⟨(R (R Z1344 u25 25) u59 59),Z4112,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1958,Z2754⟩,⟨⟨(R u70 Z670 70),Z3898,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨Z900,Z3977,Z900,Z900⟩,Z1608,Z2382,Z3211⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4062,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2654⟩,⟨⟨(R Z551 u44 44),Z3759,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1379,Z4129,Z1379,Z1379⟩,(R u71 Z2004 71),Z2782⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2266,(R u128 Z2902 128)⟩,⟨⟨Z939,Z3993,Z939,Z939⟩,Z1640,Z2412,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1731,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3602,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,Z1883,Z2680⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,⟨Z1405,Z4149,Z1405,Z1405⟩,Z2135,Z2812⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1541,Z2329,(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,Z1773,(R u122 Z2581 122)⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1269,Z4098,Z1269,Z1269⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨(R Z630 u69 69),Z3874,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1427,Z4165,Z1427,Z1427⟩,(R (R Z2192 u41 41) u44 44),Z2840⟩,⟨⟨Z875,Z3965,Z875,Z875⟩,Z1573,Z2362,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4050,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,⟨Z1353,Z4116,Z1353,Z1353⟩,(R u7 Z1976 7),Z2758⟩,⟨⟨(R u70 Z677 70),Z3904,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2253,Z2863⟩,⟨⟨Z911,Z3981,Z911,Z911⟩,(R Z1613 u64 64),Z2386,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4066,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,Z2658⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,⟨Z1383,Z4133,Z1383,Z1383⟩,Z2022,Z2786⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2270,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z949,Z3997,Z949,Z949⟩,(R u65 Z1670 65),Z2416,(R u128 Z3304 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
