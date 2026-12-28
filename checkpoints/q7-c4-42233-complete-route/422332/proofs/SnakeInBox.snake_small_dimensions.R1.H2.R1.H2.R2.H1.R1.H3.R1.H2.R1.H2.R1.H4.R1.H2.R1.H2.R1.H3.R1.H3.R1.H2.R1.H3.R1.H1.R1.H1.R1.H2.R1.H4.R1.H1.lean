import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1543322 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033573472) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 132505178579145) (lf 16712016057)) (node (node (lf 663569) (lf 136351925076026) (lf 663569) (lf 663569)) (lf 855784546461073558) (lf 1126020867820241050) (lf 3187075)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 1603338648727093284) (lf 3391835)) (node (lf 12013854883) (lf 125907840344261) (lf 132506789388489) (lf 14630821978))) (node (node (node (lf 1122437) (lf 119856968712216) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 1728709) (lf 17248788669)) (node (node (lf 7748434236364146507923) (lf 131954818023496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719529) (lf 1810589) (lf 3326221)) (node (lf 6241394717) (lf 105015911309487) (lf 196819561537606) (lf 3285391)) (node (lf 8412526040113556504708) (lf 8486466157489772093574) (lf 16175177933) (lf 10201653272))) (node (node (node (lf 630801) (lf 136350717116456) (lf 630801) (lf 630801)) (lf 12550824099) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (lf 9150449853405433495704) (lf 122610245099727) (lf 3424553)) (node (lf 2214846487) (lf 106115691389089) (lf 1908841) (lf 3219847)) (node (lf 127005875314855) (lf 745549) (lf 1657395039200673872) (lf 14630838362))) (node (node (node (lf 385055) (lf 109963377180726) (lf 385055) (lf 385055)) (lf 846776247694688404) (lf 2040009) (lf 141304358969569)) (node (lf 7896026202252887867526) (lf 106115557187765) (lf 106390194929471084095471648) (lf 3547567)) (node (lf 1318945) (lf 4765294659) (lf 57731139051561) (lf 10200743941)) (node (lf 128104984289445) (lf 778319) (lf 2056419) (lf 11275477032)))) (node (node (node (node (lf 1204359) (lf 15436226662) (lf 1204359) (lf 1204359)) (lf 401455) (lf 8855446076609906966672) (lf 2056379)) (node (node (lf 1712273) (lf 14631305306) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 15101305051) (lf 3260675)) (node (lf 102815008792731) (lf 69823216705583) (lf 130307497681061) (lf 3375457)) (node (lf 99517145063587) (lf 1630279) (lf 128108474212521) (lf 15301910628))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 132504104607917) (lf 14161584277) (lf 140754267373756)) (node (node (lf 10182836931263069331460) (lf 123159664394326) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 136901614297257) (lf 69825498701915) (lf 3424531)) (node (lf 10537361557) (lf 140200551866527) (lf 196819494158374) (lf 3482023)) (node (lf 56627600613411) (lf 12101532526851584983048) (lf 1080994217999302828) (lf 12080701492))) (node (node (node (lf 1679505) (lf 12886376500) (lf 1679505) (lf 1679505)) (lf 11363464596172608667668) (lf 999917328870719638) (lf 1153061708313116862)) (node (node (lf 47832447000599) (lf 131956697071716) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881811994) (lf 140202699612319) (lf 3211569)) (node (lf 86441664369572614550798358) (lf 141300197744801) (lf 57731273498665) (lf 3408255)) (node (lf 6715398561535624495238) (lf 630853) (lf 13577380161131920359472) (lf 15301927012))) (node (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 1396149973103861798) (lf 16711950489) (lf 17249018097)) (node (lf 18143619768329) (lf 103916399665325) (lf 17248821471) (lf 3424585)) (node (lf 123708011454623) (lf 15235326147) (lf 66527500509225) (lf 12080021509)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 1859763) (lf 12215001142)))) (node (node (node (node (lf 1597587) (lf 16644186232) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 1728707) (lf 17249034477)) (node (node (lf 10134659219) (lf 16107700336) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 14832853149) (lf 3514795)) (node (lf 120409073901723) (lf 106115691405487) (lf 128108474179749) (lf 3514795)) (node (lf 125906229436579) (lf 56630687883331) (lf 136904835670185) (lf 16107217008))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 8855301943827497320592) (lf 14832672917) (lf 210015311880286)) (node (node (lf 10537312403) (lf 139652339056726) (lf 10537312403) (lf 10537312403)) (lf 136902151184565) (lf 69825498701903) (lf 3473689)) (node (lf 12684894365) (lf 9371810785588751548590) (lf 131407277777095) (lf 3252619)) (node (lf 56628003266595) (lf 128106595147973) (lf 140203907735759) (lf 12483354682))) (node (node (node (lf 1417373) (lf 123157382692916) (lf 1417373) (lf 1417373)) (lf 103915996995749) (lf 1761433) (lf 70927023808609)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 1126004373065261234) (lf 9371954918371161129118) (lf 3473719)) (node (lf 14966595743) (lf 106115288670369) (lf 66527500755017) (lf 57349)) (node (lf 26940786663433) (lf 15906513101) (lf 141303419347121) (lf 16107233392))) (node (node (node (lf 1433759) (lf 12886425658) (lf 1433759) (lf 1433759)) (lf 105015777091763) (lf 6241869851) (lf 17248952513)) (node (lf 10330428900450345598984) (lf 12685107357) (lf 9445746397716005126304) (lf 3342673)) (node (lf 7084274890716363292816) (lf 55530505183301) (lf 128108608659625) (lf 12483338298)) (node (lf 483375) (lf 62128917192783) (lf 991285) (lf 1573009)))) (node (node (node (node (lf 73733) (lf 100065759117336) (lf 73733) (lf 73733)) (lf 16040583343) (lf 14430134419) (lf 16846266557)) (node (node (lf 12013723795) (lf 119860189937736) (lf 12013723795) (lf 12013723795)) (lf 106115288719541) (lf 1843421) (lf 3195149)) (node (lf 981886983952629915) (lf 106115691372703) (lf 1044961022799544484) (lf 3424615)) (node (lf 125906229502117) (lf 118211393151171) (lf 9150666052579047833768) (lf 17046741118))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 12148170899) (lf 1540282755446259734) (lf 210015244501054)) (node (node (lf 12147957909) (lf 136354072559706) (lf 12147957909) (lf 12147957909)) (lf 136902151184553) (lf 140202833862875) (lf 3440927)) (node (lf 14832607389) (lf 9371806279240076607646) (lf 1071984270166999206) (lf 3473785)) (node (lf 100616656707747) (lf 14027399365) (lf 1080995317645164718) (lf 13422878792))) (node (node (node (lf 253969) (lf 136351522422836) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 16711868569) (lf 17249067249)) (node (node (lf 118209782145171) (lf 139654620758136) (lf 118209782145171) (lf 118209782145171)) (lf 1126004372998078618) (lf 53332689952801) (lf 3391803)) (node (lf 12819095703) (lf 9445602264933595480224) (lf 62129454227529) (lf 139269)) (node (lf 89464347826477860678565896) (lf 1062970472298815684) (lf 8892402629997261095088) (lf 17046757502))) (node (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 855785096552530086) (lf 1126021967399051474) (lf 141303956119745)) (node (lf 10268876937) (lf 12953559213) (lf 15504007363) (lf 3473751)) (node (lf 319523) (lf 13758931139) (lf 136904835915977) (lf 13422862408)) (node (lf 499757) (lf 101553901283135817486237712) (lf 1693423836756508728) (lf 14362484822))))) (node (node (node (node (node (lf 1204357) (lf 15301640209) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 132506252353741) (lf 140754200363192)) (node (node (lf 1187977) (lf 139650460008506) (lf 1187977) (lf 1187977)) (lf 1515577) (lf 1126021967331868826) (lf 3195139)) (node (lf 50031738724379) (lf 1564735) (lf 130307766132963) (lf 3440987)) (node (lf 1017911383462019235) (lf 15369576645) (lf 132506789388457) (lf 15033171973))) (node (node (node (lf 1220741) (lf 123155503644696) (lf 1220741) (lf 1220741)) (lf 11215841098488869093392) (lf 1728661) (lf 15906611389)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 106115288719513) (lf 1826911) (lf 3162383)) (node (lf 6241361941) (lf 105015911309471) (lf 196819561537574) (lf 3375473)) (node (lf 1368103) (lf 1646665) (lf 16175177901) (lf 11274616839))) (node (node (node (lf 9887797121271134814212) (lf 139649252048936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550824083) (lf 14967038151) (lf 1153061709118554334)) (node (node (lf 30238247673875) (lf 136354475212896) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405299277976) (lf 140202699612375) (lf 3457321)) (node (lf 4228128799) (lf 141300197744825) (lf 62129454243941) (lf 3416479)) (node (lf 127005338427555) (lf 745551) (lf 1657395039200673840) (lf 15033171975))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163456660) (lf 1646745) (lf 141304358969537)) (node (lf 7896026205551489900678) (lf 106115557187757) (lf 12987084341976450596896) (lf 3342661)) (node (lf 53328528793625) (lf 581699) (lf 66528037642313) (lf 10201636888)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 2056403) (lf 12080021521)))) (node (node (node (node (lf 1335431) (lf 16107044881) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 8855446076609906933904) (lf 17114816731)) (node (node (lf 1204243) (lf 15033958496) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 15101305051) (lf 3416479)) (node (lf 102814874558611) (lf 69823216705567) (lf 125909316706469) (lf 3440993)) (node (lf 125905424130211) (lf 56629748359235) (lf 136905372803273) (lf 15435874309))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 132504104607913) (lf 1810629) (lf 137454792966332)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 53332690034719) (lf 3227925)) (node (lf 12684861595) (lf 140200551833775) (lf 131407277777123) (lf 3506545)) (node (lf 30239724216359) (lf 12101532530700077023240) (lf 140203907735783) (lf 12214255623))) (node (node (node (lf 1286277) (lf 109963242962996) (lf 1286277) (lf 1286277)) (lf 103916265447603) (lf 1843415) (lf 1148555359906676926)) (node (node (lf 47830836371475) (lf 136354743648356) (lf 47830836371475) (lf 47830836371475)) (lf 105016045559963) (lf 140202699579599) (lf 3391797)) (node (lf 10805829787) (lf 106115557171377) (lf 66528037642343) (lf 3441023)) (node (lf 8486285992611741450374) (lf 761933) (lf 13577380161131920359472) (lf 15435874311))) (node (node (node (lf 1302663) (lf 131953610063926) (lf 1302663) (lf 1302663)) (lf 1396149973103861782) (lf 16711753881) (lf 17249018081)) (node (lf 31337759301641) (lf 103916399665309) (lf 15101321377) (lf 3457353)) (node (lf 106113677893785) (lf 14161600707) (lf 132506789404901) (lf 12080685108)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 1728691) (lf 12482723857)))) (node (node (node (node (lf 1597603) (lf 17046683665) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 1728659) (lf 17249034461)) (node (node (lf 10403094675) (lf 16644571256) (lf 10403094675) (lf 10403094675)) (lf 66524279119913) (lf 14832853197) (lf 3547567)) (node (lf 120409073868947) (lf 106115691405471) (lf 130307497435301) (lf 3391845)) (node (lf 99517413531813) (lf 56630687948871) (lf 9150666052579048063176) (lf 16643981317))) (node (node (node (lf 1237127) (lf 12886278184) (lf 1237127) (lf 1237127)) (lf 12282405043) (lf 120960373522580) (lf 210015311880254)) (node (node (lf 12147925139) (lf 123159932829786) (lf 12147925139) (lf 12147925139)) (lf 101716973658265) (lf 69825364451415) (lf 3490073)) (node (lf 14832378013) (lf 9371810785588751548574) (lf 131407277777063) (lf 3375481)) (node (lf 56628540137507) (lf 14027399367) (lf 140203907735727) (lf 1572871))) (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 103915996995733) (lf 16711950551) (lf 70927023743073)) (node (node (lf 100615985504407) (lf 139653412798566) (lf 100615985504407) (lf 100615985504407)) (lf 9224227824150620029082) (lf 9371954918370892693662) (lf 3506487)) (node (lf 10671579287) (lf 7121298999747529801888) (lf 66527500754985) (lf 1105925)) (node (lf 89464347790445215167578120) (lf 14832738501) (lf 141303419314385) (lf 16643981319))) (node (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 101717107957927) (lf 6376087579) (lf 17248821441)) (node (lf 10330428900450345582600) (lf 106115557138605) (lf 15504023779) (lf 3359063)) (node (lf 8264866511433774596240) (lf 11953940561512599404548) (lf 136905372803303) (lf 1572869)) (node (lf 483363) (lf 62127843418185) (lf 827445) (lf 13422362641)))) (node (node (node (node (lf 172037) (lf 102264782405656) (lf 172037) (lf 172037)) (lf 1071961176731410598) (lf 14698569923) (lf 16846135485)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (lf 101717107974313) (lf 15101305037) (lf 3244301)) (node (lf 981886983952621714) (lf 140200686117047) (lf 1062975421309026468) (lf 3457383)) (node (lf 6641602578041397330052) (lf 127007486173379) (lf 9150666052578913616040) (lf 139271))) (node (node (node (lf 7379382255801213173892) (lf 125355600674856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 188022797295638) (lf 141304358887647)) (node (node (lf 12147990677) (lf 139652607492186) (lf 12147990677) (lf 12147990677)) (lf 136902151184537) (lf 140202833862871) (lf 3522847)) (node (lf 8117414157133615939732) (lf 106115691421881) (lf 1044962122311188646) (lf 3506553)) (node (lf 127004935774371) (lf 15638012101) (lf 1144046262788145326) (lf 14362001415))) (node (node (node (lf 385041) (lf 139650057355316) (lf 385041) (lf 385041)) (lf 846777897163571364) (lf 1843401) (lf 17249067233)) (node (lf 118209782210711) (lf 1548349) (lf 12987084341976450695248) (lf 3277117)) (node (lf 14966579351) (lf 9445602264933327044768) (lf 62129454227497) (lf 1187845)) (node (lf 101716168335525) (lf 1695823) (lf 9445818464107209818288) (lf 10200743953))) (node (node (node (lf 139273) (lf 125356808634426) (lf 139273) (lf 139273)) (lf 855785096552530070) (lf 999920078253867162) (lf 141303419248833)) (node (lf 12416393353) (lf 12953559197) (lf 15504007331) (lf 3490135)) (node (lf 11208532131) (lf 125907840311491) (lf 136904835915945) (lf 14362001413)) (node (lf 11879686309) (lf 114912858317001) (lf 17249018089) (lf 14630469649))))) (node (node (node (node (node (lf 1335429) (lf 15302008932) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 132506252353737) (lf 2089211)) (node (node (lf 1319057) (lf 13423345736) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 1810525) (lf 3219847)) (node (lf 50031738740763) (lf 34638576148511) (lf 128108474425541) (lf 3539291)) (node (lf 1351717) (lf 15369609413) (lf 136904835899593) (lf 15033475168))) (node (node (node (lf 1351813) (lf 125354526933016) (lf 1351813) (lf 1351813)) (lf 106114751783081) (lf 14832787653) (lf 140754267504860)) (node (node (lf 29139004497941) (lf 139651399532616) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184567) (lf 53332690034775) (lf 3211535)) (node (lf 85837127663781805736280084) (lf 140200551866551) (lf 1612345848116068390) (lf 3441009)) (node (lf 25841275035683) (lf 12101532530700077023300) (lf 15906676941) (lf 11275395112))) (node (node (node (lf 1286289) (lf 100067638165556) (lf 1286289) (lf 1286289)) (lf 6863008549520194945170) (lf 14967038103) (lf 1153061709118554302)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 122610245099679) (lf 3506473)) (node (lf 4228112407) (lf 106115691323553) (lf 66527500755045) (lf 3359103)) (node (lf 127005875298467) (lf 745539) (lf 1657386792259289136) (lf 15033491552))) (node (node (node (lf 1302673) (lf 119858981978166) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 2039961) (lf 141304358904001)) (node (lf 7896026205551422750854) (lf 106115557187741) (lf 12987084341976316379168) (lf 3375433)) (node (lf 10625473221738958618640) (lf 13356277955) (lf 66528037642281) (lf 11274616837)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 2056371) (lf 12080783412)))) (node (node (node (node (lf 1597575) (lf 16107315312) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 1761491) (lf 17114816699)) (node (node (lf 1543675923) (lf 15302393956) (lf 1543675923) (lf 1543675923)) (lf 66524279136297) (lf 14832853197) (lf 3449251)) (node (lf 120407060603027) (lf 69823216672799) (lf 130307766132933) (lf 3473761)) (node (lf 99517413499043) (lf 47834058006599) (lf 136905372803241) (lf 15436128358))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 7084346957107568115856) (lf 1810581) (lf 140753327849660)) (node (node (lf 10268876947) (lf 131955757547606) (lf 10268876947) (lf 10268876947)) (lf 106115288703145) (lf 69825498701911) (lf 3277077)) (node (lf 14832345243) (lf 140200551833759) (lf 128108608643271) (lf 3539313)) (node (lf 56628003282983) (lf 12101532530700077006856) (lf 132507192058063) (lf 12214919222))) (node (node (node (lf 1417349) (lf 117659824472116) (lf 1417349) (lf 1417349)) (lf 101716973740197) (lf 1761481) (lf 2105473)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276699) (lf 140202699579551) (lf 3359031)) (node (lf 10805829783) (lf 141300197728441) (lf 62129454243913) (lf 3473791)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 141303419363565) (lf 15436144742))) (node (node (node (lf 1433735) (lf 136351656640566) (lf 1433735) (lf 1433735)) (lf 1396146674501730326) (lf 1117015867253129368) (lf 17249018049)) (node (lf 84626873552489231146975240) (lf 12685107381) (lf 15101305041) (lf 3490121)) (node (lf 123708011454621) (lf 1017928977795809475) (lf 136904835916005) (lf 12214255621)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 137454121795762) (lf 12483436602)))) (node (node (node (node (lf 873787397950718084) (lf 17046839422) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 14698602707) (lf 17249034429)) (node (node (lf 12013707411) (lf 17047224446) (lf 12013707411) (lf 12013707411)) (lf 66524279119897) (lf 14832853149) (lf 3383707)) (node (lf 837756402579759250) (lf 140200686117051) (lf 1062977070778040516) (lf 3424613)) (node (lf 125905692598437) (lf 127007083520195) (lf 8855486620552901755048) (lf 16644087928))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 1761367) (lf 1720445434923302974)) (node (node (lf 99516339658901) (lf 125358956118106) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280873) (lf 69825364418639) (lf 3522841)) (node (lf 12684861589) (lf 9371810785588751483038) (lf 128108608413863) (lf 3424633)) (node (lf 56628540203047) (lf 128107132035271) (lf 140203773452495) (lf 1572999))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 99517816152213) (lf 15101255833) (lf 70926621089889)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 1126004373065261210) (lf 9371950412022486253726) (lf 3522871)) (node (lf 12819095707) (lf 9445602264933595545776) (lf 57731273269289) (lf 1089543)) (node (lf 89464347826474012186542088) (lf 15906480325) (lf 9445818464107210014928) (lf 16644104312))) (node (node (node (lf 1695919) (lf 117660227125306) (lf 1695919) (lf 1695919)) (lf 105015642841255) (lf 1558297154291458074) (lf 141303956250849)) (node (lf 10805780631) (lf 106115557138589) (lf 15369789635) (lf 3408215)) (node (lf 8265006124671490523280) (lf 13490495683) (lf 132506789404873) (lf 1572997)) (node (lf 1417261) (lf 62128917192781) (lf 204517216649268) (lf 13422960712)))) (node (node (node (node (lf 303109) (lf 12886147096) (lf 303109) (lf 303109)) (lf 1450033) (lf 14698569875) (lf 17248919773)) (node (node (lf 12013756563) (lf 125357748158536) (lf 12013756563) (lf 12013756563)) (lf 101717107974297) (lf 15101304989) (lf 3260685)) (node (lf 1286173) (lf 140200686117039) (lf 1062977070777794724) (lf 3506535)) (node (lf 8412490009117514285188) (lf 127008023044291) (lf 16175177957) (lf 1187847))) (node (node (node (lf 237585) (lf 126455112319016) (lf 237585) (lf 237585)) (lf 12282388643) (lf 188022327394326) (lf 141304358887615)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7084382990303170461848) (lf 140202833862863) (lf 3277089)) (node (lf 1302559) (lf 141300197744829) (lf 1071984270166769830) (lf 3539321)) (node (lf 100617059377319) (lf 15638077641) (lf 1144045712428351662) (lf 14362402902))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 846777897163571348) (lf 2040033) (lf 17249067201)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 12986944728738600452128) (lf 3309885)) (node (lf 14966841503) (lf 9445602263833815416992) (lf 66527500738633) (lf 1089553)) (node (lf 128104447402149) (lf 6376005711) (lf 9445818464106941382832) (lf 10201735192))) (node (node (node (lf 270353) (lf 126456320278586) (lf 270353) (lf 270353)) (lf 828762948696850582) (lf 9224371956933029675162) (lf 9482770504547611443392)) (node (lf 6789122479188201341064) (lf 12685058221) (lf 1035953273856082082) (lf 3539287)) (node (lf 12013838499) (lf 15369543875) (lf 128108608430249) (lf 14362386518)) (node (lf 12685025453) (lf 123709085573325) (lf 141303956185273) (lf 14630920282))))) (node (node (node (node (node (lf 1597573) (lf 15435874321) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 8265082710607389065360) (lf 2056411)) (node (node (lf 1450129) (lf 14362869846) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 53332555816989) (lf 3227907)) (node (lf 50031738707987) (lf 69823216705591) (lf 130307497681093) (lf 3318163)) (node (lf 55528088969251) (lf 8412634141899923931268) (lf 136904835899561) (lf 15301640197))) (node (node (node (lf 1613957) (lf 131951596797976) (lf 1613957) (lf 1613957)) (lf 106114751766697) (lf 14832787605) (lf 140754267504828)) (node (node (lf 10182836931262867980292) (lf 119861129461846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101717107875993) (lf 53332690034767) (lf 3260687)) (node (lf 10805813403) (lf 140200551866543) (lf 1612345848116068390) (lf 3457393)) (node (lf 30239321546787) (lf 12101424440460528091144) (lf 15906676909) (lf 12080021511))) (node (node (node (lf 1417361) (lf 102266661453876) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 122609976631447) (lf 1153061709118423230)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 4228341787) (lf 140202699612367) (lf 3522857)) (node (lf 6375858207) (lf 141300197744817) (lf 57731273498697) (lf 3383707)) (node (lf 127005875364007) (lf 663629) (lf 1657395039200477232) (lf 15301640199))) (node (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 31339772698647) (lf 16711950537) (lf 141304358772929)) (node (lf 1253401) (lf 12953559227) (lf 15101321437) (lf 3408201)) (node (lf 106113677910169) (lf 14161584323) (lf 62129453998121) (lf 11275378728)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 1859795) (lf 12214255633)))) (node (node (node (node (lf 1335443) (lf 16643981329) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 1794259) (lf 16846119099)) (node (node (lf 1234000593027235859) (lf 15436611686) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279136281) (lf 1810651) (lf 3482023)) (node (lf 120409073885339) (lf 106115691405495) (lf 130307766132901) (lf 3490145)) (node (lf 125905692565667) (lf 56630687899719) (lf 132506789159081) (lf 16107044869))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 8855234388183685070992) (lf 1613973) (lf 2089087)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 53332690001951) (lf 3424537)) (node (lf 10805813397) (lf 7084410014100092207262) (lf 128108608643239) (lf 3277173)) (node (lf 56628540153895) (lf 13490512069) (lf 132507192058031) (lf 12482723847))) (node (node (node (lf 1679493) (lf 119858847760436) (lf 1679493) (lf 1679493)) (lf 101716973740181) (lf 2040023) (lf 70927023808625)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 855787295844221082) (lf 8265145767599913156766) (lf 3424567)) (node (lf 12819112095) (lf 141300197728433) (lf 62129454243881) (lf 3506559)) (node (lf 1384489) (lf 14832771277) (lf 141303419347177) (lf 16107044871))) (node (node (node (lf 1695879) (lf 139650191573046) (lf 1695879) (lf 1695879)) (lf 1396149973036613654) (lf 1794139) (lf 17248952545)) (node (lf 10330428896601853558792) (lf 12685107373) (lf 17248821457) (lf 3539273)) (node (lf 123708011454617) (lf 1613893) (lf 128108608659657) (lf 12214902838)) (node (lf 483373) (lf 1712209) (lf 991333) (lf 1572881)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 14430134467) (lf 16846266589)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 15101305037) (lf 3178765)) (node (lf 981871590655615122) (lf 106115691372719) (lf 1062977070778040484) (lf 3359079)) (node (lf 125906229469349) (lf 127007486189767) (lf 9150634525732254580904) (lf 17046683653))) (node (node (node (lf 1630343) (lf 119858042454056) (lf 1630343) (lf 1630343)) (lf 12148170915) (lf 188022797295686) (lf 1720445434923302974)) (node (node (lf 10537345173) (lf 131956025983066) (lf 10537345173) (lf 10537345173)) (lf 136901614280857) (lf 123710025195727) (lf 3522845)) (node (lf 14832345237) (lf 9371810785588483047582) (lf 1071984270166999238) (lf 3449251)) (node (lf 96218610196643) (lf 15638012103) (lf 140203773452463) (lf 13422362631))) (node (node (node (lf 918828892453732484) (lf 131953475846196) (lf 918828892453732484) (lf 918828892453732484)) (lf 101716973625493) (lf 16711868617) (lf 17249067257)) (node (node (lf 118208171532435) (lf 139654083887216) (lf 118208171532435) (lf 118208171532435)) (lf 1126003273486450842) (lf 1843297) (lf 3359035)) (node (lf 14966579355) (lf 9445602264933595545760) (lf 66528037642341) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 15906611405) (lf 9445818464107210014896) (lf 17046683655))) (node (node (node (lf 927837191354318982) (lf 119859250413626) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642841239) (lf 122610379350171) (lf 141303956250817)) (node (lf 88520954912905) (lf 12953559221) (lf 15369789603) (lf 3424599)) (node (lf 1335331) (lf 125907571876035) (lf 132506789404841) (lf 13422362629)) (node (lf 401453) (lf 62128917192777) (lf 2039929) (lf 14362001425)))) (node (node (node (node (lf 565253) (lf 109961363914776) (lf 565253) (lf 565253)) (lf 62125695688745) (lf 1810643) (lf 17248919741)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 1810637) (lf 3293453)) (node (lf 2214830107) (lf 140200686117023) (lf 1892455) (lf 3539303)) (node (lf 8412526037914533249156) (lf 7896134315035445444742) (lf 132507057823949) (lf 1187975))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 12282388627) (lf 1540282755446259734) (lf 141304358756543)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 9150449853405433594008) (lf 140202833862815) (lf 3375401)) (node (lf 2214846491) (lf 106115691389105) (lf 1071983720075411622) (lf 3187075)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 1974385) (lf 14630469639))) (node (node (node (lf 253959) (lf 12886392886) (lf 253959) (lf 253959)) (lf 828761849185206420) (lf 1843353) (lf 141304358969585)) (node (lf 7895918115861830975622) (lf 1423171020843745308) (lf 12987084341976450695200) (lf 3350935)) (node (lf 8191210140627843104918) (lf 1597507) (lf 66527500738601) (lf 1187973)) (node (lf 101716705222821) (lf 647239) (lf 9445818463007429755056) (lf 11274616849))) (node (node (node (lf 401425) (lf 131953878499386) (lf 401425) (lf 401425)) (lf 855785096552431766) (lf 1126021967399051418) (lf 3162371)) (node (lf 1269787) (lf 12685058205) (lf 1876069) (lf 3359067)) (node (lf 15235063971) (lf 13758963909) (lf 136905372803301) (lf 14630469637)) (node (lf 15906250925) (lf 123709085556937) (lf 17249018041) (lf 15033171985))))))
set_option maxRecDepth 524288 in
private def p1543322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf141e088f4937f103c23e495b8ce226f44a585a112b526f63148627094226824d1c4031345026604c80dc937707040f5494b85f6252a1e6c3d1079a14524dcc1c30a7526d64da89b78936169431249b592c61894313849d129526ce3218647063e24324d8c3d71307127402b496992d2260c41a855b1139260e2b38559107525a64b488c892ef25dc2d285a7130526be4068653102926b62a08025004e1de42aa85610f1a1e244cac4f30a3126364bb85a30b42260e47b805713030bec31449778c4a189c17c88f692eb113c45849699142158441f49538c0a181c46c84a9117123de24a88f692a3194c4a4c60511b1248e18d86050c8d248617b825c923b04cc1eb8980922708ac1aa437786ee1462483c22703d91e5e39486ea8f1f080402b42b7856e180a3c1c1a304f91dee4838522803300643c94777895a264c3b2c927086d1d4e39b86f680330064232876087fb1d1c379437b8346149a124c1970b06145a00cc01901921db41248793017e1dcc1bd8797063625421bdc7730eb61d4c00b85ef0be21e1c3b4823312920a6417b8303062e0c6413e825d04b601dc05d80b302f606644ba801500ae1e0c1bd85a5093e0ff41ec46e78b460bf431341b98a96267200cc2490f2617c43bd82490f2602fc3ad8753002e1da400c876d04661dcc4a48299062e0c6413e80770bde06e43c3840d05ee097412d80bb016606640c8801500ae072c27c839906f60db2365c3dd0c6100663b4877b04921e4c3ad801700321dcc2f78787081a0bdc36585a70b4a015c25080bb0c5210cc2f2851312251b2e3ad80170c5a189c24f84a10bc2179402b81990a3610c413046b3855a254a348c23509b30bb4168401984921e4c3bd80bf0c9a1dcc32e86730ce21e5c3c1878f051e248400d80190e661ce439d86950d1e1a443a286eb0d6603cc26c86308d8708d4170825a89b3007c00c84a309b212a43bf8415089211341c4898c8493092414189ad0d861da414887651246180a361c0bf123a03243b6824905061dcc073899512ce0c6418b82330eb6135c17b897704ba04bc0b9468b8e2e1d1c37242498032006c05f891d01921db44d68773054a1b0c07989690ed2265415286030a82058400f80190be61e1c230857f0b0e15b43bb878f0f160fdc1c783ad0dca1b9c34a868b0e2e1b2c29281a3049125a648e80c90eda02fc4d68773054a006400d86c301e605844a4831712ed1b0e00f80190d621a3c36186eb12d21da430185f30a821e1c230845d0afe1ddc4c18782935b19b43b949ab895a18c24d4c1130905269e08982d88e7b0bdc31446c78e7a0754349c6930d8d1b0639b86c092a325244a849a5870614524d1c59f0bbd26862d08980933f0c6c4a4499d871e14824cdc2f704b526662a18522932f0e3c21b496b838214e24b4c01f003a006448d829f0346180c2a0896b03aa25a43bb499588ba1e0a4c9c4ad0c692646265898f8b6a190a4c6c3a70eed262e318898992761c224c3c21500ed261600a80b3014125ae00e80190a8216444b54983875a0fdc3c747138e861c4a4c0c5a300ad25fe39d897d8e221aca346c68d0c6525ee1c185188d1b1d2c34686cf04d125e63468734924317e42b1892092ef0a9433686030eb6005c17b82331236096c1ae817b03ba07ec117857f033925d62568753002e194431a874b0d1a1bdc2f785f1086e1e1c3b4838905ee08cc14c825d04b602cc0c8801512e713d4208837d06d925c617b829906ad25be17682d292db096428d496b83aa1d924b4c3a90eca0e3c0e0878a926724cc2fc496784660a7c13d49658d1e1b0a4b1c5a700ad25862bd895f8572180a4aec64d0c61256e24f862492b313cc2b685369247161c49149578562180a4a4c233053209ea0dcc75b0ea6005c2f785f10f0e1da4119829b1292065c0dc825b04be0bf417f80b300ae00541c285a509ea146a499c9330d8525560cb825a92a708ac1ae49518be21da24a7c2b9045607aa4a6c59d0bbd252e17c8056929308cc14d827c928f24ec37249458d2a1d1431949438c9e25062fc893f8c6624f6399893b8e8e1d12477c69511dd24e639a87370e4924de39c85f8926b1bac499c7290e7124c6336892f854a180a124c91b0ed21d6c00e801b04920b6c2f987730f0e0a94497866d04fa180c03a835d0bca15fc31385a7045d1b5e34a86d6925f1d6c3a982a504fe0c6418b8076925b0a6413e492b8cba1892376c6910dd924a621b8639124f1bdc39b874a924b0a6448c49238be61e1a490c44d0eed247e2d585dc923b113c3bd491b84660a7c13e491985ee0d7248bc2f70c4d24563a3871692270e14217826105ea0bcc02b490d87d62432488c5b707d601da487c1bb0af614ea486c21900ed242e32f8642921313ec00a49078e2e1d1c35f490589ee17b2481c0cf019a06ca480c2690a4623fe36881b58e521c6a0d9c1b3036a23a6474800091fb1c942e048fb819209aa47cc1af04d123de24980568d4b1a9434cc0430d0b1a1434c467f8cfe000247ac001008619fc39f869691e71d1c36648f18d2a0e3c477c7170a4123b62f488e491d70c1c31948e980c61a0c3a086a491cf1a9403148e5838214ea471c51b0c3a10ca470c8550a96215a46fc85f0512212246ec8dd119623442a188d491bb2374463854b119123762a28557119d236e08a800300ad) (q (ReplayFast.packedGroup 6 0xe242d585211011136639987470de612944fe8a448957196408c8089010e12ac2f788050b022532255c5f70fea11b44ea8a470bf1129e2158801090a12a432884a7089a1fd425587370e6a17c43f2898b010e021426c880d0fe219c417b835d0d660a0c3f0861b8ad217e2255c6510e9618c2253c8010ca212a42fb87dd0ff211b425587370e96129a255c08901061bdc39a843707120efc2a085f90bde0a5c40285890fc1129e32880dd895218c203cc0bf00f2205406e84a908a211943fc88110ca210ec19bc6fb0e221d3c31840dd80f2205425480bf010e0214032879f01ba1fe4071843b0df61c443a783371022129c32687f1054a0d6c1818638894f021c042899306061fc43368a30866f021c0428651132617c418187e50fe20bdc14c835281bb205420f8485089a113c3fa881101ba18843f88651010e0214338880d0ac61364385870f0e6e1c4439a874f0bf218d4141830306a5037640880650f3e121406e85f10fca0cdc04c85ed0c12186c508825d04c2290c1604337924a1fc206ec8150ca20224043806700d2037406c89090b7a18c43a287470e1217bc26c8805101a09de2ce85da81bb205432880bf00ca1e7c3f480dd0d2a025c13b83370fda0c1c31a8a1b04d50cde2f485e1147d09de2f485e100ce019419b833905ce0b5a03cc41f023212143028a390fda29042268451089e1fd44088a47123e129c25586d10c8e09dc2f68079101213cc513427780ca1e7c13b80988da319743f8407993aa18143238303138e02fc3ce807900ca1e7c3ad87e901ba022c13586d10e521c6c2918521071606ca48fc9d50fba181405f808500ca1e7c3f889230cba1fa404c86470c8617b4181891f04d6202436886cd0e521d1c38d87090a4613642f881af101a1f943f082f70d65247e295891e948f1a54522c7e9138f248c3f8491f93aa247c406865509b21c2c39b87350bf20a5c4e387e093ab15042a8856313a9248e32e89229487065c5134a418ff2129405f879d00f21d6c21d8a3d8dea1d0c38089c09473181408c8a3d1472191a51fc96f146d28f618a87f094771c4438742cd859a120a51cc6570c4218341688811046a28de2f887e4946b11843fa49ed85060aec4f64a338cc6021c042831b14630a941ad4a2f87fa1c2208cc11900d20194247877b8932133a0eac77b03a928b61fb8a258c62283e2e089ff8e8a26163a387228d2b0a3c5164119823201a4032848f0932134226cc655143904665158a25101a12ec3028801081a021c042879f0ebe17bc32a85f1100a1f9408c865d05ee0d7415689ff141e189c4c2824d049e08e411b80150bf20df434a4119898613645128605081a01a403380650f3e1d7c08c861d0c4626142f48235047208dc19780150c8a0df42dc839d06d926163cf875f0bda241427a8509002a111605982608233111430284c3081a01940228a31130a04641768a2f0c7e189a518c40d0f3e1d7c2f48239046e00541be844306d926163cf875f0bda241427a8984945f08d416844d98c0a1034032879f008a1d7c11985ed120a13d400a80b301b2028408c832509b128b622887dc944b28943f84a2b889e2042514c4fd0bd9289632c8089010e021451285db0c4616741ae8805144e204415889d2944f17bc4024a258cb2022404380850c820d6431182f70bbe1f94511c9f90afe17cc4024a218112021c2ee861d0bb1287e0d78522943b0fdc26d4a1b8e961b3e39b86ce94331d2c50bc7370e3128561838638942725344024a11810e02140338065124a0ce41ac4a0f810e021414189190fe12496043808512492836023875f02fa066a505c6fb14131c4436944fd801e004427e49098f3e1d7c27c8908940f17742ef85ab0b3a20242a2880493ff15040448087010a0bdc1ae8359055a19043f085dd13fd270e043808505060a3c4e14a0387fa1cca4ffc565101927f6064843a93f317c440849f7891e11e24fac2a50fd11a3e34787dd08ca27924edc2b50c05275e0b184e2938f021c0418283051e271a347c9db0d1e18142f788110cae27f2347c9db01ce01943cf881513ea27dc4fc880113fe1ff4254842d0c5217842f1842f0bde17cc40887e508c2113c05987f50ff2037c50186f90d1e1c6c50289d70c0528162a08573133a2022501c79f0ebe10dc21d8389071e03241b688090fd200540e2891a9403071429d49ff93b627d430389fd885a18a24fdc607091618a24fcc45d13c927de4fa89db09fe012402385a9085a18b24fac9e50cda1fc24f9c6050cb2189a4f8c6050cb218924f7c6050c49276e2f989db0fc927b647d87dc93d70fdc2e049e986060c1c1ac82e70fd9279e14b85f893cb17bc40849e3810a020c032879f0172097c07e82390466039234ac7e10e661a5438b89e313b609824f1c79f0ebe17a411b8239046600543f4836d07120e7440481af0a49278611b82390029277e2b986690c05277613189db85ee1fc24ecc44f0ff1275e15887f093ab202448f880c93a717cc3f249d18c0e11e23a0c60905a11a0e3a086828d4b1a9403149cf819210f24e6c68b074923be2e088ef0e45272e38d80c90d1e1b44136491f8112021c32c891e8d2f1a5c0214681894612a434049c9862a0d624e3c1eb03821fa24e2c2970fc11a0623c87fc8cff1a0433f49c38fd20c6c1ad49c183de07cc23a8103020e) (ReplayFast.packedGroup 6 0x9123d6c00f04721eb21dbc5390a7e0edc2cd47b9848a00cc01a827e8f6b009401182628f6300dc01a853e8f5b02cc3d4c25f04ba08040ce47278e4e172a3d2c67114c51e8633989b48f3f152c4a147918c0e26323c0c5430a4100563c880148e8f1df43a347438eea1d0a39bc76f0e6d1cc63c287308e5f1e5439747218f321c82388c7790e211c063b587008dff1d8c37f46fb8f1a1bea370c7890dc11b7e3b386de8db31dc436c46bb8f021aea3abc60912dd01de3af80768d731d7c35c4031804200c201dc021007501de3ab8076801b003403b400b801601da004c00900ed00563e880148e8f1ef400a47438f6a005239bc7ad00291cc63e280148e5f1f5400a47218fb20052388c7b900291c063d480148dff1e8400a46fb8f9a0052370c7c900291b7e3d280148db31ec400a46bb8f82005235cc79f002901b6036801480d701ac00a4037806e005201ac035002900c6018801480df01bc00a403380660052021c6df0085018e39080628d131c8434440018e420002343c7310d0d1aae39886aa811f1cdc04746b78e861c0235ac7430db11aa63a386fe82931b840a441258dc20492353c6e10d691a8638886fa8beb1cbc2fa41498d76052234ec6b90291049635b8124811f1aa404740638d4e018a021c6a100851a6e34d80428d131a7402140018d120002343c6870001240e0158902836700b40d946a3810a1a8a04fc09d013d26a620e89a8936700dc4d9498d8ce22632525c6090c5126e611e8a4a81a70a8c069496f846a25ba26cc65909b1244627d89b882cb00dc48840a780fa059200dc01b014d243e27d890e8153006c05443f981020fe252fc66d14bd299615886c294530ab451446cd8cda1b324a8c65512a10266019809888170224205439f806e0e7a1d0c0370741101e04484068813022420440bd804602f2117c087045d08b6043822c82e302140b84175810a05d201dc031007505ce0428172921b00dc48640df8066037a071c03301c5038601980e0839300d40e440e580660392118c0870461073601a81cc839700d40e54387804e0e1a0d0c02503410676012819c833f00940cf419b804a066a52ac08514a9298e30482e70d460d722ebc5d707ce177a52fc60914bd247614388fa8e0f0ae4529438187021472351c627123a18a21b9c6a300c50d861d583ad06c20dca34fc0430e0e1a7a394c4b3086d1c9e39387290e19298650789aa8d931ca439385c08d0b0324143826d141610fa341c6830001088e11180430d0a1b2252fc2e70c4d29764ff85c294b7121426f4a59924e27f252bc1a303d529560a5812702e5294e2c38602930b170438bc9850e2d242648485228e331d2c2a187188bbb19ec20285dc9453065c361409f813e28a2528c1c104f11c6639b87190a45293e18382c8949b23ac42f4a4b838a0a02524c05300a216a2368c40f13ed0cce06486d1139d0cc619980710661291e50788ea940313ec50049838942127c02b449b8936260a522c05300aa0c02069c31901a609ea521c0270a31247e17b891e948316344ed4987806a261a51fc3270c8928e60aa8482946315fc28e4a218faa01da509c1590891284609584808e7f0f0c1e081f10d491a8e39f86a29413008c0138432864b0c941404a078b72280a502c66d0d9a1f92501c6570eb527d62de85d893c31d7c3cf89e093db08ec2f647158e6e1c52357c7370d5d1ba639b86e88dab1b8436a49e9832e146a4eec19703c5275604e811493a713cc4e3c2330bd9270e2478078929b06d437c4925927a18c248fc2ed065d24660438085060624644fa835a9233021c04289e89213286431847ed92f217e23ceca030bf109de044808704ed1d6e30286428e8b1ca439347358a9a267238dc06700d213cc2dc470f8b3a022404386690afe177a384c4f3032e15c428c46f7871e1bce3b286308da3282c13546cd810e0214158891880f3126403c44a7871e10f2163c56b0a29094614782950fe21fa449287e480f31ff40428083100210b403c825101fa119440885f10fca0abc3f84251900201e420f81190112021c24287dd094e2044230844f0fea1fe42528251102a1b3433486d10ae6177c30b82c68da320241c784370df21ca438d86d1140a2882368c06700d216f2163c669094a022404384850ae6180c2ef859d0c46201436887e913fa1bd437d87430e221c043a784750c7203fc163830305aa1fb2368c29f13a51b3640a84a5101a26bc255c3f71316136a128c44f0ff211843fa86050cae190c32384ab101a1b34368825110121bae1c7852b886e1be4394871b0a41094632b86030c0a011c024856d0a5620142d485ed0c4e17cc3f2825113b91b46181844f0ff21fc451987e913fa1bec50489ec8d9b11843fa854d0ace20243f089610fe112ae04480870b5620241c784370df21ca438d85210a82151c50944a79002129c40a84ab0caa1fc440685f10bde1f9440282f70b3a27ca26cc089010e150450344ab894e20543ee841f100204640438085090a12ac40684d90be21f943f8865d13860bdc2fc835d0aca0ab43f044d98c0a1ce439a873309b21ca439b87470ff21bac38586cd089a1fd42248a4713aa0fdc1c486d109ca0eac32380e906061fc4491826b0fd112ae25388150c0a1f7420f88010232196425587390e521c6c26c87f9089a1fd4224864313aa))) (q (ReplayFast.packedGroup 6 0x1c0028003002e1cbc2f585e9004e008c01285ef11c61e22485c2af0f69236e1df871089d7001c0028003002e1cbc2f48027004a17bc3c4859d0a3509c62f28007000a000c32186450946057418182710eaa0c743b782af00ee1bfc26584eb0ef91ef600380050006005c39785e90bf217bc2a0875d936a1e223aac31506361ef2275c007000a000c00b872f01920a3c27545338a6e14ec2d781c8802f113c00b42cd8c8a1334265831d00ed005e22e8533002e1e643be87850006001400382cd1412121423087790eaa1bec1c789970ea61d2c318875d0c9a180a3aec5410a551d561668007000a000c3aa8573002a194c2554755859a001c00280030c06193433484ab002914ce0018005000e17a430089b50a661e24364c5f30e0114ce158877486f7136c364870c802f0dec141877d002e08ec3b78003000a001c46d86570f0a0b342f285e908c2119430087790dfe26d406489fd0f121bf436a826d04d6068c181864507da0e7c29d86fb071e151c295437b8efa000c00280070cae1e1416686030a820dec37d84610dd61de21bdc003000a001c32b8603002e08d438082758ada092e2f98788802f001c46d86570bca005c32283ed04ea16dc2d5807702b611841cf824b06f6180c299827e86f717a413986010a75092e32b85e50bd20134027824b1606189c30089b50b5109d60018005000e195c00b877d11b61e1416686fb04ea056c23084650ef21bfc4cb86fd0daa0dec3b787bd1606032414182b504da06bc36f437b8ef2265c37c81b5071e1d54301827f0a820dea3aac779071e001c002800305521b7c4d6852a84eb282446d86570bca005c32283ed0ea9005e3be8a090006001400388db0f0a0b34320815d160e09d437d80170eab123c26740178ee212143ae8755000e001400b8003098e242a13ac15d0bd228e403a83e9065e09d429f4a398bd2001c03b82150a7214fc2bc839e92171aec2308779147a265a46dc5e50cae191c5838774859b17942f58007000a000c25184ad094a1e6435d86570c8e28e416685e50cae191c2f5875f009a012c027890b065a236c241490b8bca195c3238b0714060864485832f00e616e2583c31506361ef41258b069217197c4854b098bca0c543318646947317942f584a3095a1e6432186470b6a16dc51c490b8bca17ac48586470b6616c451cca3900ed28262f58a08960f0ac43da424b8f7a092c5814b05800a000c17b82e704892c0e3de8b018f6a0bdc3ba4aff889e1d1a369c0c909d709ac36986a113f905c60ba817109d6053c3234afd85fa18a431685e50406096a57dc0b904b91a2e21e894d0a490e4e1c785550072149434583aa87230e441c988e895f30bf417f80568f1f189c312851702721e3a57bc2ef05e2260c02b83d50c492bd654e848f0c52189417782f107aa015a579c10f09012bc60cb851695df200400580090e612bb614f8278828f051c473420d84d608341364aeb83820aa40f44ab18cee2ac2574c00b001a00ca163c385058d2b9e040807b075a1fca13bc06900ce16f413b4ae5896622aa571c09101792b862ce88b48de719bc314438d871a1bca56fc55710752b7607886a70df92b6e4ce877895b312743144ad7810201fc2e44ad5810a02244e184f086130c2431949638b4a258a569c60712ed2b460d48522959f2af42194ab78ade2ada566c4f30b312b2e11085c2959308fc11e8742814f029c23c4ac7883a08fc2f64ac1890e2b02562c3f7143a04842714ac387e61702560c10308e91af655e8480814f055c2404063814e018c35e4abf838e14fa55ec129012602f2540c02f00522a043db4abb910a19c4450455f8a82157c2a9856910a6215455b884a95731f94004800d00161c0255bc4f313492ad600586de9567002c3974ab18afe24ba557c5e90a711b2e1c1851c8a4f155429344b189621b2a54fc607091e1894314840f153e2742556c6070c52189c2d388f6955705841ae41d980f601fc0ec46cb8d96136a24ac607092a26021f8c5c30b82087c1f84aa982a20d62553c00d001200d2552c03907592a8e1ce846c95430fd42e04a9f85f6252c1ea8481153e10ca54ec607091e18a4312840f0da22a7409a8481153f024c5214a9d840a103c2478a090c0e10cc1ea8a1100ad2a6e100819a953315b44ca493d927a263254bc8070f961a9254ac1ad035223a2549c5190a2a080c0cd4a91879a101a547c0d504f52a3644282a510c12a2e18388f895130c1c1354a8787d60e7a542c56b10a92a0e1f184068d5b087c2e4430b86160c24352400180021ab247ac5730c05041e08388f495030fdc1d54a7f810201f42714a7d9296189a53dc8bd1156129445a47fd8ffa0034004800b0d751aa635489c094f30db41ea83d30c4922ce05386890d79229e53c88a7116612cc45448a7895212b44534a79918a22c425288ba92a7254c46143f187ea0fc43524a7781760bd412e4a75852e00e40ec4a7382a205ca538c3850a3529be10b818294db070c29f4a6b80d601bc2674a6987ca102a531ca6310e1299e183885e94c7263442f4a4382ae0452347c68f100926d60128a42931b0c1c31a496f87ee00e41d5494380e2134a3ecc0250046097a3eac2370bd91f460ad80de8f9b282c13640e582b603923e4c4f90a6d1f162ad856511951f0612e8263046e06723dec003000a) (q (ReplayFast.packedGroup 6 0xbdc1aa835905060ac415682af05321cbc36f87370aca1a14099849502da049c01086290d761cc43ab86050db21c842fc84a912791a1600182f700d61ae40b985b1093218b208dc00305ee01ac03686710d0a046c15782990da601442d1862d0d920d6438bc49902e51b4e001868505320ab408d867105ee01ac03686b90da618b431489a10b3a17943028609033a0ce4130812f06b11b4e00186b913051b264f9862706a3182419c433f826605ca08dc0030d0a0ac439786b90f2219c417b806b067e08a41a8811b0c121d5c39e85b3825a045a08dc00300d61ae408d86c9134216cc05d813a8d93000c35c86d28d0b000c35c867105ee01ac01a803300da1a1411582290d921b4e4c1862c8d93000c4d0859d033a1f0412d81370bca18a2342c0030ce20bdc3d2835506ba1a1435189a10bca04bc12e468593e6189c2f2827d06710f7615689dc828f0f740a346498c92000c11a86d904661cdc18385eb0bd216cc317806d00de0bfc2f786e10b3a02ec00a85bb08661ec428986fb0f3e0a0c131464980061ae42d845b380061ae425085b192c616462f786e08b0b097413082b503390e2e1fb8a46849712b426d40f58cb627ba010c64d0c9e1c843a186050e79005e0d68522800f12cc318400580720e2a001c003000e001407a80170f120084125876b053e26b225ac0bf0f0510f6259843a87170e2c1d4424b802e092a1adc4b30c6909d6252843a81eb005c3c480050006001c58086c8809f19b4301404b8af62baa012c2110461005e0278795002e0094301866d0ee900960278795004a008200bc04f0f2a008400b8025854a1dd200bc005009e1e54012804b0b0e009c2c28779000e000c2a086fb0042005c13e80bf01ea11643be838f0a42253421e40f582b203d2013c2150395009601380251531012e025877484e3118438840f58006113c06f40778a461c5c2e4404b8042013c3ca80170096001400182a50cda09e413d8a530c0615b40e58071041e0d6c07a80df08a605ca027c04f0ee9008e176826080431dd4011879508ba01dc011879500421e643b78785000a000c0038aff05ce18243368629090a00140018007004a29943808275095a182400b8007000a000c14380c9096a1aec21d86f50dfa1b5413586b704e113ae0d7838f0d09008e03b8017004600942f8876b05c2098225ac02700460f9e24782cd881e10ca138c475060603fc169415b8ce2244a03bc007000a000c03b83e681cb28e439740778006001400380210f321dbc471870108ba1e1413a828715fe1dc418384ad0da501360d187cc80430134302865d0c8a01dc001804d02b603943b782cd0eba1e54002800711c61c04143876304e219743de876712c20a0c0108025063a07341a281e2859b1dbc02680770006001c00282cd07cf013c39742cd82b61df432e86050946191418186d304eb11943b1415b8cba18141664077809a001c002800300ee1c04501875482a3033c21d4077802e008c012825f04c201dc19d8648809b0134471876a80ef005c011802504be0d34130404d8ede001c0028003009a18143aa831f000e001400186630c8e128c266815b02a21df413886ff13fa1be437e81b50daa03243318021000e0014001802500ee1c04143826d034609d43b38961057207a437d85410b222b6a13ac0050006001c03b8701004e00940d7878d04ea265412542718046008415d80fc80ef005c011802509d501363b7807700ea0c742db8605009a001c0018005002e1d7c01380230cba09c42f3864711e6238c38085f10f2a113c2198a9d0ef5013e00380050006013a138c0070006001437d865d002e009c00380050006009447185ed0a321c042a085f10f2a1c1c36f81af0f7a148c38f86d5081a1194136877d01921bfa027c8e31471013603b8007000600142d9804f009a1e242d484b5135901de3b780770b620fb41f583e70b6a09c43028007000a000c00a86fb11b6197447189010e01236e0138021000e001400185410a9a236a480c0070006001437d8647000e0014001830312021d9c3838754920306bc3de890091e70c5417382d091c7005c01180250fb30bdc130475d802e0a0c144875c8f7b005c14182850ebb1f643b544eb8562097a138c0770b62013402787890b5209c43ca84b58cc618142f989170ed509c62f78788802f001c0028003002e1cbc275801504e219545044271800e001400180170e5e28f40038005000612d43de873311e61d74135875f0bca09c43a180bf0bd6238c3a38449128a242c3cc49458cba26ca485c4b50f7a1ccc3ae894491c7001400380030e86099458280170e5e12d43de873311e61d7413580c90ec6242c51c47b58cb61d6a3aec75d0f3209c42f2830311c6191a3aec007000a000c18386d9046a1c0400380050006005c3aac5f10e5d09c625a87bd0e6624ec25182710c621e62138c4b504e1190632e8626896b099400380050006005c397828305121d0c3b58b050f6909c647184b504ca19043ba8755160a09c43da44b591c6001c00280030f7a1cec51d87390e8a128c132875d09d600542f285c3043a26d43c28743160a12d4314816114b512d65828358871b12d41c64a3d8e6e08cc51cc5f10e0128263c289b58bd6009c0118499086526b62f7872e8ebb001c002800309d6005400b872f0bd215042ab875c91c7) (ReplayFast.packedGroup 6 0x20041b7850b08a20fdc0f387dd154a1f82068c049102213dc27a86b90be21f9405984f30bd20a0c068825f0fba065c4e243bf8112020c1c183be87bb0f7425dc6730fe10f7656a84bb07b91366044808700ce01a42ce85d90bbe19642de43dd8946252c40a40fd89e6202402488110112021c03380690a96203426c859d13e9034604380850106019c14180fd01a21fa40e6828d05121f843f883dd0fc91a062f482a104f5140e056846c809328d434088150e1e0124402871b1386178432b86250c8a18a4281893d0c051a06387880d120220041fb8049100a13cc404854d1386011c3408a249203012440284f310121c3c406854d00d2270c2f385e100ce019422987f912b60e3c29584e90cc211e448088148e1f0124387880492b7270c044808508a613c43fc868f89461baa024c4ff1386012434785e708c20da4219494b808e18c2340c5e70bc21a02496c11309010da61b483868233021c04289c8808f19342f081191022270c3128089010a011c024892d101a16a42798809129626bc400845308ce13c43fc87f5094619224a5c92d008e012432685e1023220444e186250b52140c301871b0c52191449ec33b0fe124b632685e1023220444e186250bce1c3c34784610866244e1b48684920312cc3fe42778be62ae208cc64d02322054327880d144e13cc13b4119944e193448087f10bc2019c03280690e36190c08c873d121717c455c49018c9a1784513859d1386189225dc7f909762b520d2c21f034a075a47bc3fd132d238e14c825c91b7193c31847c184fa009c13d47b984be096c09a87b885d708d412d82e985d20bac02b47bd846e13dc12f825b0a2e146409a83d50f73081402b47b18482090c39b47a587ae04e402b449d8f32182424e849b0db21e8617786268f331824314862505e21b623cac6290c5a178c2f284330a2609823c8c31f0c8d1e3e32e86050b6e0c74322478d8cc625823c4c7e9001600240068736803f19c411585de803b007c00e85008f0b14e429b8395038a00da3c1c40f0901026e04d87d08dff1f74005800d00121bfa3bec15901bd1dee09a80bc8ef3212c42b86491099000e0018af48eeb000c57b477180062be23b7c00315d11dae00189628ecf000c3c7476380062ab23afc003154d1d760018a9e80db000c036406b800601aa019c003006501be001806e806b000c01a4037800600da3abc0030f611a8e00186a28eab000c4c1449b8006126a3a0c00315a51c5e00189bc8dbf000c4d846d980062682369c00312b51b2600189768d77000c3d045918006252a24ac0030f210dee00188f680af000c02b4253827204b416a411b82361b8412984611359094e1bd85e504a618a42c8872f0cda1d0a129c5eb06f6125408d868508661b8409a8253017a11944d6468587aa0e1a2c8c11b0b2119262a686ea8237000c1bd85eb02361cbc2308711089e1d1c24a859d002a1ae44b185a70bd200d401b806d0062117439883f70c9210cc1b7850d0a761bec2a6838f139a1482324c5e50bd210bc05d81350c5219b42ff85fb046207ac54945b188c602f21bdc003092a1ae44c185a70dc226b41388003092a1ae44c185a70dc218742f28623137a005424c8731091e1aec24285590b621d1c53584a506f6195432987430e5e1c840108923161209121bdc3f706f516c622785b0892b12542d8c11b0e5d125624a849f0d721d0c00185e50cda29f2268c5410b8112562f286250c561d0c00182f7067a0d3417387b886a704ac08a43518932099e3378624823717c438087430043000c01a803306a21b24001835100421974390866d0e5e19cc398864d0236005417b806b006600dc036806f0e6e125436c8339060e16c41a9862b0b7623ac3a58753142e123c35d84d10952099c2f385e9089209743a389fd01721bfa133c7370e421cbc133825d084e17b2133c0030e6200d401980370bd6112429f87470df609d43cf854b04cd0d4e1a880210cba1c84336872f05ee19241a9825a8b63000c3908731002a01ac01a8033006e01b403785e10bc6181c35d84d10b7612a4224853f0c621d1c37d854b0f3e1d2c3a98a1704ea099e133852286a7000c1a880210cba1c84336872f02360bdc03686b90c92080c12e85ef0dc2065c4b1822f025e0d4a24ac00306a20084336872f05ee1ae411a860904ba125431582d7025216c224ac0030c1208d40358137091e045c16b435180421974390866d0e5e193408d801505ee0a0c156829906861b7c39b85650bf21ccc49d88eb0db208d43a040218006046c00a82f700da01bc010835105060ac415682990e5e08bc39b81ff0c4e178430286090e4216ec36c83070f621e7c37d43518006008408d82f700da1ae41a884950bca189c0ff83d7045e015c2d48137032e098a24ac0030d72096c0fd898286a3000c010811b05ee01b43148afd0bca08bc12d81e112be065c2c8872e8043000c17b806b006a00cc0368021092a18a42f2892d06a11256001803500661a1424a86c9846609f224ac00305ee1a141ae86b9092a008408d806b00da0d44313896307ae16a4101826301721c5a342c00305ee1ae424a802100d601b415882990e5e0d442d88626892b000c01082f700d601b435c805106820d7414c835113061cf21a8c60506a10d0617b8341026604bc31481278bca0972010c11b002a)))) (q (q (ReplayFast.packedGroup 6 0x11e40880450fea1c6c402893d102a0e0c042880103aa1fe42568651008e24942fc41d5808a11343fa41b9860e09a2023c71b100a011c28a85191306065c25d880c823328d4022c0450fe1025612085ec8113158c0dc838f139901161d1871b100a0214400806700d2025408c81d5008a260c40685bb07ee113c3fc839f082e25642a68808808b025438d88050112021c022857f0cee177a022c0450232205404a89c306de1c6c40280851002019c0328069101a26bc1fb866d12320d9c303870708ca1ff43f087dd0952159c31b894715490d9e336862483ab1c6c402837d0089046604a8045008e0754008801306ce076c51989c30832046412241d5812a1c6c40286630e0e1f8451987e91386011403384650fba075420a895b141a0e4c286892a8727021440083a30e3620140238069089e145c3fc839f130614ec406880907ee06bc1c94415808a011c21081db8c0a17b20eac6630e36201415889e10c0610bc288825e839710342f64095812a27e43f280eb9386106204ac71b100a27e43f28811008a03ac2898983101a158c17b809506fa0a0c4f0825a81d7204440a80851002194438d880513f21f9402282f713860df431689e10ce220342b180eb0e9625e40e585f90fc20a0c4aa40eb810a200420a80d593561fe204ac0851002260c40683f70caa170403cc9390bf10116023871b100a01e428a8983101a02544088563010a200432a83f7008a1fe4033806500d2170434a8724812b2764022c07907461c6c40280851002011c21a80d5101214544c1880d07ee075402287090fc2159c04a8416808b0e8c03c843501aa2024023871b100a14640ea80eb0a2a260c0348a9303b60e7c008836b0089076e38d8805008e019c034853b12b2076c2dd865714a503ae0238069002605ec1cf853a812b011c38d88050c0a270c32b86290a3203ac21984650bda025412a877a882f20340428801102a26bc53041d5810a2004023871b100a01e428a8983101a0fdc06a8809086a0e8c40886550ac60754530881483ab011c38d88051386204428c806700ca01a430280eb086617b412a890a81d7011c034841308220e7c35c817b0a75035628f80790e3620140428801008e019c0348515130620342dc83f70a9a267450b87250b82193432a89af10221fc430289c30c06191419d862880f301e4408854101aa1fe438d88050afe20342b6880901d620541c7806700d216e450184a30a5503ae1c7808510020fdc32988ee80f3150438d880500f215c42b5880d0fc2019c032806912160214400865501d61c944bc81cb8bf20a0c14b828d0fe21f743f482f704662bea075c08513d6200203cc0d50ff217dc2a083a3101201e44068599039623c404288010caa0fdc3fc838f010e020c39986e50bf20eac14185f103c61f940d189e30d1603ac3ee41cb80f217dc1d185990e362014033806500d2065c485407981aa1fe440485410e3620142c189830fc201e43f4828d03aa205451b87f105ee27ca03cc06700ca01a4485854101aa1fe4404838f0e3620142c189830396075440a80470a36064420b807913e1105e023860b0a16271a0eac0851002194425685f911ee1cca0e5c7e10ff21c6c402804700ce0a0c14987e50fe208cc28d819103960214400827904fa0c0c18d80bf102a1944256843f124e264a06ac71b100a011c268880d0afe160c2b588110fc2260c0ea828305260a5c14687e50fba1fa411980d51282146c0bd87c083ab134440689830e3620142bf856b1012160c3f08541008e019c4cd87e50a3606440e581d50e36201402389830a36064420b89c3134302e421949418466035414e827c83ab1c6c40280471306146c0c287dd007207540d787e910221fc4119808510020a6413c830306362054328894093371344511880c817b003c05e49838e36167440244d189a228aa366c6cd0fe113462a0806700ca01a4268869592f2242c04288010caa1fc42fc82830e36201434a87e908a208cc3ee82970fc2065c4cd4415938624ac40a80851002019c03280690c6212a425187fd0c0e105423c492b8c0a24aa268c725010a200432a83f709a1046632e82e7023125de2b389ea92c70df4219490f81720acc12f40458e36201403489c3008a10cc1be86b9073e243a022c71b100a0114232842f0e1202f24adc1810391252e176862a927b270c20c87f09203129437544198c0a197439e44178832105c35c48e58cba1814314471b93ca1fc42f98a048e1f004405e45bd84662bb2285c41d08361ae226ac461102112ee2b287e088fb0c6c32343bf8ada180a128c2a114a103f620e81130c1e11f2042c4bb08ba2044042825108be1f72042c45d1022289c22e88110a16205426a8089010a0efc27884a30b3a203432786310e9625e407e450b877e1814314806500ce01a422e850b102113662b888e489ab136426a450b8fe20bdc48544d9877e03d226ac3bf01120214278806500d21894303844b09a90f762078478877f122c03c40fd8bf2158c22d87f48093196c3144047809220440238a2681a3068c0f34047809220442f384f509ee1ae42f887e50166011c28289c30865011e0688049102213dc27a86b90be21f9405984f31012011c2f38087010603f426c880d0bf21ce43998797036a24ec29085230712068c1df87f503721fe44e183dd0866) (q (ReplayFast.packedGroup 6 0x98204bc40f0776025a0abc1571529025e24789d10946181c4f882cb0a820e1c24080530c561b4c07f8a43012e189416d8a450126027432681dd149e15dc04f4a4f8f5a0a0c4f18a630e961d244bc86b50bf22204527886c83bb2c5c2cb829b160e077413f4b178bda14bc1404b15870e0f4c23c49f1891e27c2589c00902292c460ac860c961f08d42f64b0d912a222c585c65311212c263278890867301cc19c4b0785362bd2582c8750192206a581c2190c851b26305865d0d912c0614e8af4859710ac1654aff85e609724eec21913b90ce603a83388bb708a42ed492d8c1e11e220ec60f083a24b257ec2f3088b08e42224af985e6098257bc887110a223c39a889088f701d419742cb859611ec20783030a82181c31587830c4a04ac326833d022a025c2fd809d08f2128c31f83350662085413e8283112a18d43a589790bf2224a57ac23304bd2bb648e8a1b943618e2575c3bb0b250ec61d88ae986ca0e7a56dc87b0bde220256cc2b304b92b5630583dc95a719444604ab584662482559c8d7118a195446c4aad898e11e420d841d00dd176e33885da954f0d4c3154a9581262a5254fc5ef0be2214a54ec443073d0e2e1c5889c95330c9c194800a88ff286450f447b82ba055423d85e308fd2a5e196832b001529d611e8a750176063402b4a9582520452044c3f701112a1e0c085ec94fb181c2c8862a94eb0bcc538c29904b529b61578afa93c7278c46c4a6b915a233c29588cf071e2282532c8cd14c317cc42d4a5b915e12b44614a4b8be2215a165c60f0f060b2c3154a3d89f617b251cc4fb012928de45785ef115528d648e88ae946716044d24a2b832e0ab413146bb8ce62b6435d49d980162762011c2350045094e12982609423123c20787630c4a28443b549b580ae0bcc4da4a278bd2097a511c239046e2792510c19304c5283627985710a71041e0818106839308540e44a098c0a19644d84a05847e08f408d49f98be61b824fac23d00d527ce31489ef85f61daa476c32b065a00323dac57d072a23b225ec4bd0f6927961ce803689b313cc26c49e38bde2332169c30f05a527862c8862c93bb08442ed4989825e05ca379c62513121bca4ecc009001a1c824e6c31900d208cc14c83170c1a09f24e4c233053629424e2c00d0012002c3a342f584660a6c17a41e983d607a40fd823092ff0a5c01c85f912fe03ba363c29700721b1c2fc49c383f608ba270c98b09c126f60c0817d03cd094e11c82370e41052e30b866d04a60d641aa813305760b541688a550296090c245811684a70f5c30b81ff04a6015a4dac0b504b90bd60e0827c85e70bd41798056856f0adc235859480931264302804893672074147885e93631c5c4c489af8c4e189424f8770935b0cac0e381530bca09e24d5c18b0a31266e3148625131316843b849878a722a1c29d498393d6225a4acc49901e925562f5818d05fa09824a6c5b70c89251e206841308221d1c2f785f1115621340c888f7928e0bf417f88f6928f17ac2f1826105ca109c3b5862a928b0b5c0aa811685cb17ac05d826085c70b941718056927b18ac49cc2f112330bbc02b49138c521894486c2f10ed5242e1e086a491ef179c02b876b14e11e6632c8798893b19bc24e48f389661baa3d2c7490d6a293a022c0450f490bae02282ea893b011424e4799808a1e623dec0450f7923c60228944800701140014775808a1dd23b8c0450ee11dae022876a8ecf01143b34763808a1d8a477c04515391d76022875c801701140054009808a0022006c04500191d0602287408e2f011438b46df808a1b7a36cc0450db11b4e02286d28d93011436446bb808a1aea2c8c0450b211256022849482cb01140b2403b808a00ea40ac0451219015e02280568b670b5c16881550b65204602280670012003400580370a790dee022837a901b12944cb48098c0a181c45d4805808a1dc43138801840609823fcc045001a2aca3fac045098e13245104755808a1d523dcc045032e2bc428c83d50f710ba602282e88fe3081410182628fd301140068ab48a3f011413e853b0a3e14e23f2c5e90a761f243f0c2170391126e022849a8fbb1234240478b8e3a1a8425689968a4f06bc293476f871e1cd44a6843e8ebf03641404757831629ba38dc24304821c02366c07100ea0e7c325c01101bd054e2db864a812f054c04b43f39312264a1b8c3f306e20e9235cc58f0bbd1a560ae84f081af035c0354691860e09ba31bc5f310f5025e04b81148c1b0114004876e8b3308642dc451f82b22432285c21700cf011403344d58ca626aa268c0450252015a1c8c02f072112ee0168a94882f1544375406380fa018a20ac78b152d0b1e2cf82c6872715a453a43678c1a23ca0a3c081028d09a627d8a6c83ab182434841198a0e244a075c0450016002400686fa81ab01140058009001a1d0a043c045001200340058756810b21040e088d080d301144c3406780161d7a023c19b0a35011602287f5008e1352032c2e71495011e034806700ca011c4854083870610ca023c119102201143fa80830fc2011c14b84630fb9020e0238283008a1fd438d8805010e020c0cb858903d9011e36687f1008e20442a0808510021c6c40280450fea160440686550bf21ccc49d80eb10221c6c40280450fea02144008581101a195440a81d501a9) (ReplayFast.packedGroup 6 0x2e6e28c82030a292e66143868c972f1e1c3e388030d49052e336814a812b13dc04a4b858bbe1754109822c81b7036c3064967923601a44b348cf80ce07a241ecb85119e20f42b3889e972b0aa45294b938c3e0b425c8c5f310890bbe177862a971f065428e4b8d9316138a5c5c21303d52de618a86630297052c0324b738c1e2dca3d8c98511090c96033800d0c1a1e243d8832492df0e3c4b74b7389920ca4323498587ee1cd42a6898496df00bc015802d0d1508561938a990652003410a4b57905627f44374b4380120034005871094ff00440098244936f0f44204497f8c0e1aea249c49312fd1b1e2b486c68297052c52f475f8a8e2672373c23f0ebd19be33786e70936266a35dc6730d7626dc2c8431394fe0c4a1f8cad707e12cde2078b6e8b87123c5ab45438a86170a4bfc6071685188e2b4897e8297188c0a549778ca625da402c055100900162aa800489272dcc2494b3584322de220dc60f08350ba602a82e8964f182c59b47e588622c9a1b8c55906e1199e00987e48007181c00144bf897e199a4e8c22713a12ad63048b348bb7168c2ed4aad8c162ab23abc4f70ead1f7620787dc86830d241a048f18c0a23c23bac6090ee90be633882f8831f13dc0c742678c0e099a54ec299156928461f48a9c9297181c508471b8c12252a163c4f3058d111e11a871a8137111c04d4045840a01120d8c1b10a452da61968b689713296426a4b878bbe175c2034b85970a15542a6883e970b22842a788349707153c50f47bd83221ef2396c6630c051a4e349872c97030a7c3014b7f850e2072522c3d7079e177a40cca45040a16a23b1c5f31119124e303876309261dc2142c285052220625bec72b0755085600486e0839b08540e647d589ee1f525bdc0330f512de6196850b0c1a246a5b5c00916d51dde1c7877696ef07ec100835889271694249862496eb0324145826c831f169c0c7851a96e70dec30e81990a352d0e1668b430ed625b43154b07832e2c1a368c60b0da11e46524862a88f701cc23d411580e6004408a84828ccf199c3c84aff855a2bfa5b8c5250e3a1a844cb49a98c1626a40354b6f83320dec5a04b6d900e1bc43f94b6b801600343704b699626120a5b3c16d09e12d0e0288b4296cb182c26186428b8706d43a285230416170a4fdc0650eb91a0e247840f0c0e18a431282ed0ee20f545a441478d06051a098c67313f504be097813104b92d8e338862d06ba05ac36c4aef8c52173c3154aa982ba2aa2095c607091e1c5c31286d902561e0a17cc5a305f218b24ebc00d15dd2746156819303c513f627e82430bd9239e369888c87f3123c1fc44e5810201f427246f1810201ec3fb838f07551a663b8862887f3103c4e843238da6224a189c0430d321bc447383f913ad0c4618883130ff10c8619183210ff11fa600487e896c310041ec4b5f8ee218aa5aec02f005a14925adc49511191bce303848b0cde1bca5acc66f0c592d5e166846315792d5622588c296a702cc1664b5181761daa5a7c40f16912d3643f88eb10d52d2e147881684cf16742458266959f02d413149bf937e0dec5674b43881e02ec5a14b4982ae10ca5a3c50d01210b8e171823a85a708d416b423b84760b4a4dfc37b137d0bbe17882ef07b2015a5a2c48f0c552d0e1bd84328b63103c1bd85b1086526d615789b48ff300243fc47b184761ec25a0c433017211b220dc41b001a04442414b3f94ce225259ec07300e216e259dc2e305a92ce645585f310991de63bc8854812310ac0484b37898e13244a6800c95a7193c5694b3585de0b52553c2b104b524661f685ba85d308d417441dd86a60772048c0910836004448c86070902029c5534b3391262c2658488949663224c597c8950ca2222a48cc09106f20244307841b0902043c48c862a96570a3441940e590a217cc45e409181ca02443078b2a8a0b1e2c4ce42cb84820b42072c50501ca024430782cb0da62a7c44945058122183c31580910c1e103c59780e50902043c2c982ef06fe015a072c0910c1e103c282809501220b2c20e80e4965f103c048860f0596107451c80e4965b2974318470193f21c02165c0910c1e0b2c11a8b2d0122183c4a542e1846a0b845364183831206ec0c14b2d87a60ba617482d085b3044416c40918122181c2478b2b8bf618924a1c07512852ca60e38278964f103c0ab4b25918e2c8e2f98854963b08cc14f8af50bda05fc3d44091885602421f9c8c3115e0fcc12549939186228c46c88af144e264c4938996874b0fdc1d286e5122a1cd249bc797126d024604886070c562c74590c385163f16444494b1d8122181c31583850ee21644575c5f110912b6e50285ec94b7019c306827e8fdb1fb43a5472b8dda1caa513ca5b11b11e963058480857f00ec15f81e2812f29fc3ff4091881e123c30380a7012d00ce0488032812f123c4e880970c0e13a43124097812e2bac24789d10946181c04b82cb144e18ac3c1862505b604ac1dd80ff0c9a19f44ea859b04a2278c58e8adb0f4a18c258ec8690bde21b2513c48f13a2181c04b82cb098e130c24081570c561894495812b077611b431d89d516260e1c2cd81db037e2914159821b03c2289a0dbc1b7030527d611f89f4963716dc0df853e9633064c12d4b17846e28f2527c8cb13e317cc42c415788f2055c24041dd952a))) (q (ReplayFast.packedGroup 6 0xd2044c24115320b4201ac48f0122000c26184b9006a182c5a7836f0112228c45788c311aa23441c7854d0749022630584c30972054c0488b4f0f060e141be836f006a103c10a87d516be0224086876a842b130c25180350be21de2044c0150e6202243a3409182a612e453484c3006a000c207860b012a02441b7837d083a005439887470e5e022638880890df5054e2478153099200d4305809f0f0506f631286290d06206204fc09f06a61e445214153891e000c01a82150c1606f42f4815305a2130c25c81d50eea19341344153806a000c25c84c3081e09140328152848b19341228b41153d06f600182150c1609cc31d81bd04ef1dd43144215898e0c9c10a85ef0fe909ce30586450c9a000c01a84c30972103c0ed823504d32a7c122c8a3115e230c46a898511a106f601a84c3098e0e84207860b03b613f41b681bc806b123c01a840f0c16130c23c41c78ac62272070c559119500d62478ad5006a021e32c812a806b00d407080868223044429e40e1898e132413484f3038e0df40704087806a021c26484c704e62042043c0030f1e054a01ac48f006a103c305824504e6021c4c78b4884e7000c3fa84c7099218ec2f7894b16d5091626384c904d212e4001824509f2263c0368503059909162db84c7099209a425c80350006103c30581db04e62c6c55f859b048a046c04e87a4848b00441be8b41048909ce2078a1106ca2d22043c4c70992021a01ac48f0f32123c305803507b906f6120811a806b103c30584c7099209a401a84f30bda090c0de8b65023506f6305803509e6103c2f68243000612e426484c704d229a4036848f06fa0246166846d016e1dac1774035898e00d4001859b037a0ec4048898f0d0a2c6c5b241bd800612e4207848f1682046654f8a4e806b103c30581bd04e6046401a427389e60df404a82730bd900d63058034823306f430584c709920b645748ba109f20464247841d00da204431d862484e7090c5d541bd87f2131c26482d9037a071e25c84c9098e000c2798b9b0a3203845d08b3703362d940b281bf141906f60de81c70cba01920e3c3150c16123423b8b3a837b000c0a9c893022b17bc44640fd8bde2daa001c461089e000a070c4c709922eca01ac153162a13e45d7841a8007000c01a85ff11dd000e1fc80350992131c30580030cc617fc30080fd0b6e038207eca3f102100d607e840f006a182c001842b147224b45568ae90c16103c0018a390cc610ac20e80e10b6e0c9c0368b270bf61f22089c37b1691044627c839e806b00d407ec65711dd00d60018663081e182c51c803509e615b45878b9b0c061194549837b0fa2197c31d803b141a2ab426481bf119d00d601a860b0006198c07083270cae2532070c4c9098e035201ac11508ca00ec01a860b081e000c51c866301c22c3c3d680e389f21d0a070c6570006182c0a9875d16e609da01ac0030c16054c22e8663081e15ec301865f03d206ec0708035092224b2070c40f0022090c08989a901c603f421680a0806b182c01a84f917620ca408880e0822b182c20780030c8606f4154829f022a13cc2b68ac70ef62eaa08ac1bd0006103c30581c70556045426384c915d209cc02987dd162617fc1954273870e0da45b285b7157d045630587b1162a13e408a88ed0bda191c13985fd0a750aae305840f0006190c13289ed09f20da458a848d098e132420e806d0649071e14f82ab0c16000c33181c70bfe1d74195832d09920352196c60b00060cac3ae840f0fa2191c0288b68838f0994001860b0bfe1d745b9832b064906f6305840f0006190c232803b038e13cc2b689d3158e2eac301837d152606f448241c78006198c19684c709921c04301863f0c76296c0e38aaf16511c0626484c70c1617ec06a832b86562532196c003135a0cb432b86028c8708f451e432d8006182c2fd875d0c8e190c4768a97065a2cd400487008007195c00149058fa206540f681ff0a391f4620789be84ff08f448241bd898e132431f8a5b037a09fc13c823f0fa12d9626384c900191ec61b28b148a17233c2858b8a8edf149c40d40038006131c1fc42718f622242001c60b000604ac2dc864316ca128c26489c511de119419280eb001a002400580150dfe03243b78270976b17cc5b549a7911e207444388851066149c42f498f82320242001c60b0006191419388ee80071194001477b86fa180454940038c1608644c7840f091e1a0c31480030ef610ca4c7c9a711dd1e9620787a48f63223c44587b1110d1d7630584c7131d198e3318b790eb925be2a7896e93970df45494527871e149a2d5c5730b55149e29381af0516272a5d9c39f1741120e0e082a90a3e294208ac48308f204b408a45ab8b562042134c01300160e7c2db826885b313ec120800b153216dc16c4153864e054a5d8cbab175e05d40a9800c975f16d41cd8536975b134c4f28ba0841f084c107853890a7214c4558869123a20920bacba100d2205429c415f843216ea070c0e102ea057a5d5c035006e14ea5d4c66d12c12e9e44b889b09aa22825d2c66d00c9085e29d8537042e16ea5d1c3950ccd0b66307853903860b644084ba18a76142c29b490d8a720fac29d42cb8596243428a49a78c1e269a5cfc4f509ee01b24d3c243134d0b2e1658a9284ef09dc5b541a1840606825cec0131525) (q (ReplayFast.packedGroup 6 0xe2c5034021800603ac01b864d00120034018860d048e259c01086050b721914197891f088e16cc314402180160024006802081d70034005800901aa140c2d84067887a12cc19b40378a66019c22789c5001600240068031002a00dc075854d01fa14144ec40fd801600240068031002a00dc075844f138a000c3fe880d0df206d439a4037801600240068031002a00dc07e86e10ab20fdc275852513b2035447e80030ffa113c4e2800b0012003430687530be60fe455c899f0e6d140e006800b001200dc281452580160034004803701fa113c4e28031002a13540058009001a00c400a86e10ab214261fb8a0e89d7119437f403181aa00c422789c4806300c4033c461168500c627585250a121e242d580eb00ce00340058009006215743f486770a4e1bfc15d86028a4b019c006800b001200c42ae87e90a121e2427585ab01d606bc00187fd0a82162c5a1844f138a0e3c292868b0e3a032435086ff101a11a44eb44eb80ce003400580090062157427585b180422ae22aec58d129d13ae4ec84eb0a6711744eb44eb88c22d0c23286ff0012002c006844f138a1fa42848789006e12b427580eb0ae614cc2f086d28a131834006800b00ce002448d8ab901aa2ac44fc450381fa27e216ac38f0f161e02167c2d50bca0b3a27ec2330f71134e3f0853a81b713641ce81c10ae213cc48682d90dce2eac11e89b90eae036a267c41106fa10cc022851a89931fec0018812898f19cc032849b03261b0a261c4ad094a21bc00188648973194c06e43e987d225ba257c4b30ded124e1fc88248923217c19b89fc81c708d430785ed147a038a246c669133617942f1862d0b461b642d080bb086616141c3c013070d122e59f8870891310dc4434477896624a2222ca4d10e1106e58c805687fb17cc42443f9819209d20a9c75302a50fa637283fd10190f762f0801302f6261a1d8c5150bf618b21d7c59d14650e962bd8602874313cc4b584d9063220521cfc5e90bd60db21c5c4cf0006134a08cc11911aa254446142258a4623420dfc1bf044a07aa1bdc6650d650da61798a2100ad0cb62f285e114a2070428f432b8bfe0972186c3290a2a01d4109830d0ba90ca628a85d70bbe0c361dc8a9085d70bdc336862684ef08d412e82eb0176080c02b426f8e2e1734315426b800621da129c04901ea04d43b541dd89e617b20a1c3f901c3000c070814311b2235432988c3064e224a0a1c00301c22c24193811995a62aca070c11901c2050c0ee886c841327ac46a41dd8006236446a84a30c621d2c3a9897f1186103c24781dd0652150400188d911aa128c318874f14761d343a2874b0d9e230c30388a30a9a0fdc46884db09c613cc09085c704d6250c457891904de0824129426f827a0c3406784d304de0fa40d1853c84d7000c2608443042d094e3e9800308da039c03183db014e134a0eec00311b218c43a687450e961d4c19541438286046407081dd1495050e08c832704a505060a1814104d5094e07081190946094c2f881dd108a09dc31885630e96212c3a9844d08c621344fe881684ef077442284a30c621d2c3a689790e8a09dc4258463169617e20eec48f0c0e103c17b81dd0c5613d428487d5088a008213bc9eb10a107762478607081e0bdc249862b070a0df43c185130ed62bf401080a7021e08dc0ee4253891e181c0708119000617c442d82f704a618ac27a84f70a1211143904253891e181c207800305ee124c315837d0f061dac2898253021e055a070c11904ee0c9c00188d911aa128c318874b0ea621b419680e106d222bc23189fd10510da646a8353889a0382196c8c30c621d343a2874b0ea621b4195c5c107ee228c194c463105211344fe88ae84ef09dc08c8607091619cc39e8a9e864f19cc24589fa84ef09dc2518003064e03842ab88cd10d218c43a58753089a22ac4fe846310490c9e2518119064e0ca42f7886886530ca414785ef153e22f441282e108c60e2c43d43298fda236a193c00313c506f62b185f88233046400183271295046608c8003037a0c9e274867c837b123c30381bc84ef17bc464411982321224307840f09d21a0c13b83e708be1af208cc0030cfa1a0c08c43258ae22bc218ac57b13b50bbe27d87a885b3070450642ab8ac6159441a427389f606ec48642698f8a2b7c42041c781c22354464855d114103860e380e11145071e2ab81c682a312bc0a840fd8ada13cc5d04087972221a2001c087000502260228800806b16244d540118ade13cc5cd40038da2123c0018011006a0e0c5a984c9098e1b242498b9f01a90046001803507060b3420784630c161af2001c48f04d200d41bf837501fa000c00884c90c161e0c04487e516be29242d489d5013d09a624780fd0022103c30582cd02ae000c3fa832703a903f60018011149d0226263860b083a1cbc49c80888023123c26484c701fa00d43058a9f002208e45a980b306fe1e0c0868057013f2d7c3b888008023004426480350c1609a41ba878307760ebc0368911013d09a620780110c162d22122c39506d9004626484c701fa004438d8a9e80230c9c52481d5064e131c01a860b0022091449c841d011201b2122c40f06fe170c240401180220dd42d885c315690856439887b0ebe21d20a9c38f139d00d6247803515a902463b580570c56080428b4035810e) (ReplayFast.packedGroup 6 0x45e0498669022e257c5208328822f045c30386050cd2113c22e88a708ca180c304834b053e0ac444388951066217c43885b310390d2e08b86070c0a19a4227845d114e1194301860901260d2c15283b907a617cc41d887b115621a42d9882487a720b44268845108e16cc40b43b98c0a2992116c30711f50286050806a822f19a4116899b022e1b6431482fb0697024c194c3fd11190576322815d0eb508b608b85a30ea9077e57288b4827320b42f9883a822f19a431286270272127c02b81fd0bbe13b42308b86812719a42bf859d022e024c2f086030c4a189c09c81fd0696015c1e983cf1462077c5c24137826e1892049c45d022e15fc2ce85170a2a19a430181df01260d2c215862c822f16742bf8669022e117419441178b3a15fc33485df0bc2189431384ed148a04e45c38057077208045184093865208b428b4023846a0bb4304802305ae024c094811684f717cc416416f82de19ec1ae414d846609ec4b8814d025d17562ec834f0ba9142e32e86051246034c28586448b7b16f43be891a8bbb12645ac45d7846629c22e6c6050c81134e26985368b870bdc2dcc6730c5916ce064828b13fa282c54445b18192019a2d7c7530e9613522d6c0c90f9a0fe2186c4f7033508b618681fb0459126e11b823900d503d624d82fd05fe1dac07a449b8c0a196c2d640f5893603d22d6c6270c52169c24d40af815e01aa2d5c1a3094d16562ac85c08b0b07c4474455d89aa14ce4ff89768a4b181435d450f8c0a195c3238645167a142e1f6838a8a0b12a459645038cda1c1a275c4a9171908be1ab835d042208ba266c99d1432001a121c24300d5131e00984fb130d006e07880f3011a006a253c90d0a76261c5748b9c866b003c500878507d616ea039c07300ea0cd2241c9910c8e253423dc4cd001902c6058806a825f04bc0b944778cf62d9a0f4c1e900e2142a223c413082201ac2f38035870600d20e1c4fb038629bc29c44278a2e14540cc838500ad106e101819c87af2d3446b41bf913612a44524189919a22f425488b4803b00743c3416991b222bc03388b8826314e448685ba80df0574509406d855a01bc1ad83d507a20f5c384841b0b42106417b825b15f6062403584f9082209141b6803b073627940368131037e00340b48b41065719b44ab41698ce605a434a835682630e2415682f704b62bec2bd81e108da131c098867306aa0c0c4f18a37065611dc45c864f116d0cae1b5832b0bde22d220dc0b3082610ca036c9cd139101ae035806c86b70ab453b82f3083501be0378239046e17a45d585e50bd60ab4369804f06b61c2452484270b520da410180b9088d109e2f585e907ae091421344478b52089c0f6841d848a00ea1adc2ad06fa0f5452485a906d2080c05c835a80df0ab42bb857100de0f54524842f06d101be2bd857d083a0f5c213406d80de01b40064427847208dc2f285eb0bd2046c39e836d0ce627945a0441d8ae215f42bb8239046e0ab452485a902360da405c803b13a214d41cf436b91b220a445c886d110222bc2598a5913190d6e1ea837500ae00ec48343378b5e16b400641bd884e06f4442836b11220d6c19b85ef0be2223442486050706225459f841d0bf21e7c2b2888f0e1220ca0dec1bd0c0a22520dec36b11220d6c19b81bd083a109e3048870883b299c1ad893e86d717841b588850bde0ebc446436b90be18244388605112a0d6c19b85e111d61d2c4bc861b106617bc2f8888d049221221adcaeb06b61814584836b165d09262ce824886d712742458895103a217c3798889066e1074367874b0c7212cc1b5441d91f60dae225888686b7181422f8b2e866f217c59588df13661794487819702290cbe1ad892708790cae259876506b500de50f88ff006d0c762ce89e885a722540018888847f0b6406d81c109b220540ac827d073a27d211ecb950c9a0aa4317858703820cb426c84f3090624341c485eb047e08f416989e5110e0c74444800709661d9218ec61d08f2029c2748bac85a717a4564858706fa145215bc02b005a09b43d542778b0e1cb2138c54d11e504de1e98766826717cc45a40fd88f619141f6864681c71d54213895480a30144071823505da03f2096c0e3091e107207ec0b30655038e07e871b00a20bb407185a50259038e0718050825b17fc13b40fd846a0bb4304848f0b65014617686090c520144247812c80a30bb430486270c520f5c07e8235001e014402b82d301262012028c051026e1612096c2ed0c1218a411a85b2822f08d417686090259038e07181170bfe08d4176860904ba1eb405d812d928a075208bc23505da182415a825d016602ec169811702aa0752071c2ed0cda19ac334864d046a103c09682b5089e097405980e308c209c2096c66d0cd619a4207864d089e17fc23087ad01c609c207ec2ed0c12189c314876b025a0b4a075c98706d614ea06ac6570c0a0ac417582f7083203ac06a86bb08ce1652075c2f70c0a0bac1588657056e1dac2878ace81ab03541ab8647026629ca06ac31f063a0cfc1ae81ff045d00de1468a8a806315443ce84a6802b15c4018400d80120352005c6050da5002600a87f9001a002c00485f10b6100c6279853a804308ac2c785dc802b002c00680090062005401b802113b2194c299402180422ae45da80d501d6113c01886050d76))))) (q (q (q (ReplayFast.packedGroup 6 0x21d42538b05009a0fe2077c46501de0ac443840ef9036044442e845d054e113c582887102a6118443983a5106200e4088885d0516113c43a887913be05b4001887707f21bf435380f101de058405182f70422098a0b6c87310fe21e41fb816d1106194c12584ad13150a9e336887082230a9c2178153053e1184232803b054e277c119825d15ea080422781b7081215ec18a89c9137604440124409840206741c282f310e10a9e2328153053e118443989df10fe08cc0b6845d089e21e443a82a7036e02cc219826b0bc210240ed88828813194c25684aa87430a7c11982791236056432541b7853e08cc0e281b6854f0a7c119842d04ba2bd4100875484d708cc32185ed09f201aa0dbc27912360564007416d88ba06dc135816d110509ae24286050cae1894314887108320bec423876b0c6d05b6230887902da20c4439844f0aba21d20b6c8711752054e0b6887d02a620c4153887108ba2ac443c846110fe119440d844f04d621ca186c383136e10244d2851d00aa0c32135c87507420fa413542a790fa054c418885d089e118443a887308ca1dba0a9c153057221c20a9c2a710fa118443984770c9a113c43a81530cbe19dc33a888309161ddc43c4153889e21d423b864d08c221cc43e82a710ba12bc43c86610cf211a4441881b088a054c3a544af88ee118432b843510fe0e8443e447794a605b2153c16d0b0e21f41548461172a119422e844f10e6193401d887910ea0e3c1538883095a11dc2f48a0506fa145431889850e9621fc50b85d114ae14a223bc45d10f2113c43a8883095a21f4439838f0c621d2c3a98a17087e12d429443ed89fa2c1c3de83a789ea01aa153c16d0cae2e5210aca2f101905b643e887b02da1184439854708ba21e40018877089e240443a416d81260a9c0b68883095221f443f86530c621d2c50b844f08c208521d0c8830ca621cc43a84af054f046c43b416d88ba21e2010c49b04c1002611584050b1e00842ef85a30db21b7c23b816d07da2aa41ac82190011094647b81910165085e2b883a104a106de049887e82bf13e427d803280c7018c4a44131889a071a06dc19100d5018e317854111aa17942f0860d1146071c2a6856711a2210406d806312d602142fe832d07d60a9c074c13102be1b341404063914621b403183890c160c1c31788af0c1e18cc42c874b0d9e1d4c48e882908be289c21b40638c160c1c31788af0fa623542f285e10a76068c34688eb05061d2c3a787b90d9e28ec42c8691123a033c414821707b6117c4618a2707ee2b1427181f100c5036e46a860d1146159c420854d11a2071c317854101b6182c436830711aa228c31785e50bc617842258451118620a41fb860f10b2254c31882870e961d3c34686cf0dd228ec0d18a89143a138c00a8131090a03a41c4839d036e0e9c1b78515086602c43b540db91aa228c2b388410a9a23440e385410bc225ac2fe80db07d6057a307c5e50bc2065c3848af1085e186413042a185420cb2306c44d115e18bc2a085e10c1a21b430789a508c620a421a860b0f261f4c40786070ed622e40b4811d018e07bc39f460f8a82235446588dd04d20cb414d89f08c1b182c30686071171183613284350c5e0b14237846306d5182e30488808bfb23442f085410ace021429d45d9895228b22dec39d12e5070e0e181308b2b195c30286448a5f14bc0e280b30bd913b627688548a1f024c2874113881e044a06ac09301a9104e24d8b7a806f154c01b42538932094a06fc7b5140902ce20880de80d702cc035410b821601aa06cc0d900d502b6056806a815702ac035409d813a01aa06fc41300d5022e045806a801f003c06f43f188ca209a1abc9eb0f6e0fc2184c81d10660a2c42f421186ba08441ab42438612087c52e410d821a01aa057c7bd015e09720dbc18b036d090612082428b1b0bdc0368626842308444e1458b8c0a02e420c82af135e1fc43aa434789421daa109c0b9160104464dd8347139101d611880750426044410743b98772217a261c8670986218a11cc23704710c061ae8355029e0cfa096c13504020964180411b825a23bc335866d0c9a123c30380930006224444a888b0b161e0c22785fb08c2221c44284d507ee1d2c3a68a170e8a2bdc08d85951119046e247840f0c0e0df41c284f3130e02442f68181021a046a2c5c12d091e103c3038b48825b123c2078607025a162c1f384650d79162e2478ba50c0e04b44248783021e1d8c1c2876b127915fe2718a2f13f9149e1a587550b4e1e821dccb7f10910d2e304891284f723ac4624239846608e44f284d2822f0f0c48540938126045c2b983b9164a0d2c13d844f08ba002c453811701260ee42c583d30a8213b42f986eb115513b6375884c87730ee413dc44f04f50ff635780f084f7024c1fe827b065112362f9881684f719a413d84650696045c2b9858d0a82024c14f89b10f5a117430285bd114e068c4478887071e2dc21fec1170b16221213dc46504f60ee408b85730b16163422789a6877319a44d885e5022e162c04982b105ee0ff4490427b891a045c2b98b23091a2e4408b848d0b1a09ec08b858b091a0ee422784ed102e149c42644ed8be6123608b858b0ae61634049883b113a231c4348825089e149c45543fd885a1232099c133109d0f4e44e83b98be6212a1a5c6690255) (q (ReplayFast.packedGroup 6 0x34c2e281870e4a1abc07980f10036023400040b580d202d43f182330fce074c14587da83a701a4055819f88ca203a05ac0690156203c3f7866d00d202ac40782830bfa180a055c293051a1f8c11987e680d300fc020805900b6017401e80b5172e01a42f7880e80d300fc020805900b6017401e80b5172e01a40c280ab01a6156c2d140d380fe02040ec86c10e4a024c2e2880a8157073c14180ab0a8215cc40585fd0fc6046c3fd80d308ca11743ed828b0fde05343f340d380fe193432b866b102614143ff40ab8506180c32684830ffe02ac3628a3b012e046c32b87fb0952204a055c283007e010402c805b00ba00f405a8b970156156c4ef880a81570a0c05a8069030a073c03f807b03a6068c06984fb09f2067c3d484130156246c3ed828b0fcd034e14186030c9a01ec040853b0712034c1d5811188c21fca069c07f01021ba439285c90b4502d6034818500fe01ec04084f3016a1fcc069880f0ada04444058567074a07640e9828303460efc29d864d07122df456b44838cf21fba1d2c07f01021b0439285c48223034c049880e81a7034c153880b058e0e5c0888812872f0a9c405864d0ca21fbc3ff84990b3a2782088c4f30221034e27980d3102604462f887e304a2076a069c0b50fe615a4034818500fe01ec069880b15ae1c9439186c1127607640e9863305060a340d1830304f21f9a069c0b50fe615a4034818501a624cc0ec40d38ad601a4279828305260a3414b87e30fce1fbc3ed81990322034c4da8337079a167c29b85d50a2a09741b280aa816b01a408880b5030a0e94405856f09e61594153807f00f614ec0d181d30d262b5a088c3a5016a202c1cb8069030a01fc040856502221b0439285cb054f193c32a82a6822301fc03d81d903a60a0c14681a30fce1fbc0888278874b118440740b589e60eba034c0b50fc601a418fc5f1101d0c5e02e805b00b2010401e803f0bbd0a9e3f788130a4a1ffa034c0b50fc617f425780931016046c3fd83a50c9a194c3f788130f1e181418b87f7090601a41538991081a0c7c10c816508910c5e25283168bfb00fc02e804100b600f402c856d0bbf17cc5cb431780f601f4301893105060aec3f383170fb50e96049880b016a1f8c1d287250dd217cc401856d132a0e0c1b7809310161fcc2b38ae6816b02d440787ef0b8f0bdc55345a38126202a1d2c07f0102171a05ac5a3016a19343f782f70bde200c05d81bd074902d62eb85a3007e0174020805b007a016405a85948baf0a0c12d82f70fdd02d627980a300f601f42eb87390e761e5c4be80f30fb602d43b5851b0a2e0dbc2a0856f15cd175e2fc861b0aca1fcc1d7880a8b471f643f745958bde2e5a2c7c36f15cd161e3ff8813012e12b429ec44f0fed144649a83aa89fb22dc39488ac899f08cc47144cb89360d6a0b7c2af02dd12fe25f800c898b1f4c3c988e8898302c421944af88ba1ffa23dc0030f7d009e1198941004e2a3a0a1c2f70bae050a23bc251037a2682234c3850ee211163168b510f29110e1288383037a1026219829d01761dac4b6862c880b181c5a24211840204d402b410d8c0e04343c1407185ee084412d812f00e2270a00bc54f0e961d3450b8745002e2b2c35243b1907e209c43585b311590c561198ba3093508760498b0c8097024c0254125824a1722025c45d0096234c46b811b08c2113c45288b1114e1922025c11b1176231446b804b0a8215ec2bc856d114a23341fb889508ca0c5439285c5043a05cc5304341818e031447441738cda0ac417b835506ba053c1a08172862b19b4232882b118a1d4c2f9885b056205344ba83f910dd012e025889485df11844c3404b823619b4497846512c2255c230844f1056210c45888a716ae299437e84f30daa129c0d182ee804b012c18a81c1055226ec2f4827903f600921d3c51902f62a4a177c8b116ea21ba175c5e909f613e403582ee80d3181432b8a030b2a05744c8844300d10ad627c84fb00d5035632b860508ba035415a841905d61194022c755008a07fc180414d846605341088319025d09ae1358b1c84f724ec13d886684230bdc108825a84af097c12b8262872717bc2f8888d000a2122169c4a5095a0b4a17ec719000d095e2f484cf0935001600281bd8eaa0bf4202400584a200140a3c76b01760bfc219851306fa0082002c251000a028c05c881d028e0a7428d8515030a065c12b825904aa20cc1d8862b0c5a076c449864d037a0e4c442845b0b0219f21c9c623096a1b1a14ec4f7074d051e217800584a21ecc3b9843306de0e141c1837d16be1dc4442849b0bc21814093862d04c2225414185ff0c9a06140cb81910a22224c419808b037a186c2b4829d0e721ccc40e89650f2e24ec01c8aa50d8e0e4c1d481a304160e2429d888f0c6218cc00281a9028d101625087550ed6066420282610bd2126c1be851a880b1d540cc84a10ed610c428d818f074d011e02a85a5008d0e963b5862c862f032456e89fc843308645884285850a205c1458844862b15ec4b5412593fe001a052c0a502490a7614e8afa854f132c23d424b8cf608ac20286b882430484079406980d214f20b6c4c5098200320a9c67711e9044618b8319001903be43880ef108e18dc232881b01de211c0a9866d12c220c4148811b10ee11842b684f308ba24bc227887910ba) (ReplayFast.packedGroup 6 0x8ac4d140ab801e01ec153880b004e1ffc2f880f50fc501ee02e805b00b2010401e803f0b29009e32887ef0016204a00ac03f0082016402d805d007a00043ef8015004e003c05585f710160a9c2c94027801e00043ef85771016193c32a88130ffe02d42da84bc801f003c3fb80df08961ffa00ac5830b29003e05587f3004e017402d8059008200f401f8435001e10542a889370de1003e00780ab0fe610d4013807b0102005401885410a2217e2018c5e701d5005605587f300ba016c02c8041007a00fc00a8594801f017402d8059008200f401f859501561fcc06f800f0ffd005600087df07120e3c00a8806801f003c3f3802700021f7c2f887e308be065c3ed802101920a7405d80310ed60c9440340df801e1f9c00087df00fa020406f80790be217bc2bf87e310061f6c12881970172008206fc0ab0fe6009c00087df00f601f43fb85f10bde251c3f18803032e11443ed802101460a7405d80f304921dac358880b0a361e5c2b1858e804306f4219838506fa1dc401040b58fde18143c784be815700043ef85f10bde1f8c4018589032e0e0c22381bd0a320a7421940978b12065c12d85e906ee126a034c0010fbe17c42f787e310060bdc2c48a2b032e0e0c14e85188013092c00485a10b2100de3ff84a5012d003e00d800f00021f7c2f78213032e200a007c0010fbe17bc4018037004e1f6c03e807b00021f7c2f78803160e028c079897d0e761ac43cb80690ffe0a6c02e805b00b2010401e8081007e1fcc007823f082a15442fc83ad0caa0dbc14e831d101501e625284ad099101a600087df00ba016c02c8041007a00fc225800f0b2a00de14d858907d9003e3ed80010fbe017402d8059008200f401f803713920bd40ac864b001e00cc5838594806f1fcc01380010fbe01ec02e805b00b2010403e803d007e10542a88b6d0dde1a9c07985ef01462c1c40140278fde01e440580270cba204c01b87e705120a3c3f180690fb500de00087df0be217bc3f18803032e034a013c283004e17c43f182f7006e096a013c02705ee006a013c5e500021f7c0138227011b1d543144027850600043ef80270fce0a2414787e30fb60bdc1aa835d006e098c12d80f70bca08dc0f1858d039900de00087df00ba016c02c8041007a00fc0cb8594804f01e44058027006e1ffc32a807d01020234271870d0e8a2b5a046c05d00b60164020803d007e128c491881309521fec3a0859480f3006c00087df00f2199417b86050d460dea03cc0010fbe0a0c01b80790fb60a3c3f3822b153a0bdc338815b06ba0c644c4407980f21f9c05c8a9c80f300dc03c80010fbe118c1418265011a0bcc115867102b60d7419c816b02ce101c00686d913b9023603c826500021f7c115828305ee19c42d0835506ba2d8c19c8167079e2774006407980021f7c02e805b00b2010401e803f1452165201bc0010fbe00dc3f38289051e1f8c3ed87ef00f208ac17b816e80f301e440985ef0a4a200a03cc80b00d3193c23187f30ac601fc04085c90e4624ec47582e10fd500de00087df08be1f6c14a87e30fde08cc2f7835b092e200c2d285c2804f00043ef85630aae152c3f98803100e037c10b400180021fdc046880f00d201f404080270ffe19442568b8c804f02344078037052e117c3ed4001811a203c01b82970fb60a343f382930fc602ac1418001039e2504013817b0bad00de01b806900b2016c01f805d007a01040008415011a203c2a9880b0c9e01e456b40378fde01a401f805d0082016c01e8059016a1f8c07887ff0cde02344078001082a12743f580370fce1bcc3fd85e50aa601ec03e8a9d0532034c051818503b21afc362893b122a25f429181a304f209f418180bf0c7203b425987db08aa1fda078c06900b2016c01f805d007a01040008415011a203c2a986511266023440780b50fc6016402d803f00ba00f40208001082a154c03f807b03ae07640d781850fce1fbc069c23305ee29c2034c08d101e006c40980691412202a034c08d101e00fc020805900b6017401e881301a601a407a859481a7023400d880e80d3204c046880f0ffe1fbc00d808d101e195402c805b007e017401e8041000210542a9807f010210642428068816b0c7c046c4af011a046c3fd408d88ca11843f9805900b600fc02e803d0082000420a809310161f6c1f4853c80d31c9c272400180021fba00dc5f10fc5000600087e3063e00043f180b500fe020400d87db00d2024c40583170ada02343fb8457074a07640c2899506de2b9c39585c4811b19b42b6807f00f601f4040892f0b8a1f9c39280c907f901a6049880b0ace044200dc2bb08d61fcc0a9880b0ace00043f180b500d217a40e7807f00f60c5c2b683a508b216ac0eb40018002067c0008069093617bc401837d08ed000603482330fce08d43f580010c9a0234407801b0fde1974338881310160c1c31989ff15ad023633687ee800302344058001101e1f6c00d806904661f9c24d80b50bca17ac2f480d30e7617bc2fc82a71005034e51d897d00f601f404080f1017e03243fb839d14f2112434c84a3090a139c26e87fe811b01a42f289b0803701a40e785410ad2006a000c5a30fb600043f7401b862a1fca000c06909360d7c12380b5007e0174020805b007a01643cd807f00f601f43ac80810562255c1df8541172e))) (q (ReplayFast.packedGroup 6 0x4ae5af8385024d008603c85f10bde213c45a81bd024e0e1401087710c9a18b2093c251037a10cc05d829d084e146c0cc819104b2015c035862d07b225cc2e983b509de0f8c20540218be2213c03c85ef116a06f438d8877070a0df43b88b5f09361784404802100ae109c0cc854104b60a0c2fc8733127623ac4328299111100862f788b50be2213c0de83850ee201e45af88090c5a0e0c44c871b10ee047405d8021024e065c14188370c3615a439c87330e8a24ec0958671000904ae3bf88b70c622b2c3198ac307c2025a03cc5f10bde04ac03c884f116a050e0de8251028d043e0108513086501e62fb840f0c0e123c23c848100f21dac2ce812901c20b34283837d15b501e62f78b5b153e1a0c001848f081e181c23c85f700f201541ea80e1022613a4119867d061e2e4a03cc5ef11922a7c3418003119a1e1c207848f0c0e120407f8479094617c42fb8167117a19f40a1820300ae134408e810f153a21ec4348307131a1d243a786b514760b240fc82df0dba01e41fa83cb09b5050e2fb814282cf1a0c207848f0c0e13a423c412b8c9a04ac4a58683153d04ae2f7864d025617c442788b7116a06f432785a510121a62095c12b15c1057e0c4844b1155008617280bb0041020e2c4805d088e020a0acc8d910b221b441483071731035e17388928143035c0504155918622bc51384a5000622e20a9c463022f22bc3c9882901e605a2088c5e50bc6035c0aa80a0820f265c42540f780fe01a207ac0931191000600084c4804f00044594017804e000400b40f3804e00041a040f1804e00042c240ed8002009c08b40eb8002088a06fc027062503560138001020d02d601380010d5102ae0008390812f0004013830a8103009c343407f804e19fa03ec001004e0dca03dc0010d1101e6000869e80870004021407780021a6a034c0010d2d017e00084ba80b7009c00089c080b300044814041800206ca01bc1fb170d00ae44582d3110d00a61ae81ff045d009e3d980270f9600dc0208029156e00ac3e78671058e15ac2c8803d970e18b41148754805701043e1803d0fa6009c3e5803700522adc3db87b30caa158c2f88a810f4e1b9417b81bd1276101449587bf01ba1f5a014c0410f8600dc3d9859d0f9e00ac32e87d700b201a42d7802880b300f43e986550f6e158c4f5872b150100b62b189ea805700f43e980410f8600dc2ce87cf0caa1dac08e87b30b4a16442d38755004e1f2c016805f00561d444a5834b0c521efc3d785e50c0a1f5c25486310e961d3436787450d221eac10b87a30be2159456587a708860d5a020c0370f6600f43e9802b0ce60c9c24c85250f7e1f5c02c862d0b3a010202cc037004e1f2c3d985250fae0c9c3df803d0fa600ac2c882c700831f3c225864f00ce1eea01bc03d006e1f4a017c65d0c0a1632014c02b005e10fc13a84ad005100f603c80590fae113c3dd803d095a010201ec041005e113c3dd80590fae00ac21f87530e96135401e4059807a0e8c22787bb004e1f2c015802f000611743df87c300b610e437c87971502159c3d1878d0f6500f604987ce805311ec3eb4027807a01640138029005e1f4c2f885ef128e1e9c3e381bd08861edc2a88b5d0e3a1bb41d4836f081101663d986730f8601640138069889a1eea02cc07700d22a0402c86e480ef1ecc33887ce80d31ecc03487a7007a1f4c2a0854b0aa2154c2a287cf0f6e1e8c3e38197055a025c179859f070101a601e85f10fa5016648a8b5c807b009c22787ba804f009c3eb80690cae01a45b7803d0f8e151c03c403d80b21efc015802f00d2016c22086fd0daa2dbc01e80770f46155403cc4610f6d01de3018283172a0ada034c7d316de15143e385530f4615443db854b0f9e009c3eb803d0cb218142ce862500bb1b2c0ca8754804f01643df802d005600bc013405b894a0102013c4b3004e110202cc05900b61f4c5b7854b0a8a1f3c13387c680b7117402cc02d005e0164013c0270df1016600187d70f8612b4015802f0881010622e87c2807f194c318403d8a822dba01bc5ef0f8d009e0da8528803708cc0e089c905360bd428f815f04b9005645b80931171003e47584c30c610006007880f08ba0054264801b0fee000403e80810ffe01e45c6401580361fdc000805900b600fc02e803d0082005420a800f101e11743ff84610fe6085401b4001801e203c049880b0002204c32987ff004e114c3fb402780b2016c01f805d007a010400a8415001e203c049880b0002204c32987ff08ce1fcc08d82710ff5000600087df001e203c3f782b9002a1cb401380d50fc5009e00087df001e203c3f782b900b2016c01f805d007a010413b85de802b0054326800f101e00043ef89610fdd005600a862f001e203c00d87f7004e1ffc2c380791315009e007845d101d006e007844f101d0056409800f101e00043ef878d0fdd003e01f804100b2016c02e803d0b2a0054405805900b600fc02e803d0082006c20a854b054e003c0d1807f010201da00dc02700021f7c27983250035009e00d80010fbe1fbc156819716a2095a00ac7ef002a00043ef85830cf608ac4d1801f8b3a16442ee40158fde19c400087df0b06167400f8015079e0f342f08624802b00043ef822b00d22e1a007c015001e193400087df00f60a9c40580270ffe02ac40983970fde) (q (ReplayFast.packedGroup 6 0x2134073876b0b3a128442b834b0caa211c226884b0312128c23984a910b61814323862906060b6c01682c90dae1c8a0c4c5f1094205bc3028629030f0bec424416f90ae19540c8885a81cf0084011800b00b217c41e0876901ce18b431384850eaa1784304860503ea211c42d865109522bac0b786310e961d3c0c38979147620b42fc84df044e0a0c55541878e961d243a789790d6e28ec2fc8ac108ea137c14b8105004d05be2f885410abe145c0ca882c81cf17c4005802100460164426894702de0e14073416f89ae17c406f80e78b22212206fc053093e11341ec8625086617842288515017a2b8c0238583081629a41f1844880b3016406f80a9837a111202cc1bd09ae11bc32680a90e36049c095836f07060e141be860501ce1144002867101b6132c14c8059020e1ce4399879712760f5c2b183f7075a037441580391085041e06d8283020e05ba02cc8a1037e016445240e7837a02a40958605114e00140de80a902561814458812706fa193433888ad00b32494083400b89ae008c01085f7086a1294005875312f210dc1c4897300b2039c054864d024e0e0c1c280050ce2036c08384cb15760a0c0b7c61b107d02a60de861f0151041e0de82f701b602a414182ad024e17e41c182aa81cf09440de844308d22d0206dc49b05ee248406d825a80b3008c01084a500161d4c21b838912e60d8c1ef843b12f2285c2f880e702de216c328810710ae016455b884b07ee158c3288a2480b317c43b480bf10aa23842fc85230506068c02c8845140a09f2083c5f100460084252800b0ea6039c26b810715d6164436986710bc218b45198755109608a420b8a85170d041e1c2849f07b20b1c200810710a905be57581678c0a19744958627022b127c2c840e780460084252800b0ea610dc21d836307be1dac08e80e705e217c4423876902be0082073c5f10046167442b86550ed6128408e8769004212940058753086e0e244b9836307be10ec26b85f7022a216c003874d0e8a00b4425815f108e18241a5824105a219f418788450192039a0afc3c1026307bc06541158be212843028629021f197442440e788c6205a005c021094a135c01185f10e960e4c073800b0ed6167425082fb10ae195431888e510b5002e01184d7004212943a5839301ce17c40058591093e24ac42d86510c61002e01184d7004212943a5839301ce1c2c38185f10016215c32a80070b9a216a005c5f10ed20084369867100161824316885b108e12143aa86510c6a12c41e08ac103ea025a073c4350bee06f417b80a90c56049c2f2838314da11b206fc771070a169409340a98ed6094405d810e81330e142d283d880df02dc09d40238bde223405484990bde008c010846f14f622ac45e8755153e127c3b885f701be232432a806f104a0264466892501ce04c443440e78caa16c204cc825117a19542fb86050cba245c0ff82030602034c14182ad10d209a43ce83f880df037c05484990bde008c010846f14f622f454f849f0ee21d5405c8a6d055e179423187f1113a189c32e8196804717bc0548499093e2a7c010846f01ce04540378023119a11442f788bd1192195454f85f7104a249404c813184660d6c41d826913cd026641285f710d20a3c09885f8804717bc2378a9f00de126445e88c90caa127c3b88755090a1e1c2fb86050cba04c448b858b03fe080c1808023050621ec2fc80b50e6501be20684990eaa128c0c486051246197447889170b16191c224806f0406026421687d881cf17bc06f888c80f301e43a440df8bde02a424c88bd153e28244668651004211bc0c485bf0eaa07d424f87710f0e08a436986710bca18241ad8a6d10f60f0c1e0883b104a0c0414b829910d226343a587490e9e1b3c4bc86b7147606e430d8ac10356037a054ca9f004211bc0b380a9081a045407385a10db21b4c05d85e515f22bfc219844d02dd039e2f78a9f0832039c22585ef153e106446688c90c9e22f42268631030e2272073c43502bd02a60b38a9f004211bc2f785f70152128c0ef8a7b13c6181420c80490cb61dc417f845f07a205c427840a98bde22ac54f80210152182411a82ed0c52193408a841914da233441280e70b6221a2079c06d04d1039e18781d481532a7c2f785f70152278c20c888c815306642f788e700420f041e183c5033217bc43d88ab0f0e2a7c2f888c90c9e18c43a587490d6e07bc02d81f103e611c407980e703a601a403b80cb00fe1aac054808e83a7121c45e888d033f19cc39e40f391561e1c41280f300cd06662f7887b1156059c3c38a9f0042178c2f28619078a0f0c0cc8825033e02ec36c88c90c9e019c0e6c1f1036707cc079419f8bde2a7c0b385e30bca18640cc882510f610cc1ea8115153a2bfc43485b31075066605c84630866098456c816f8d0a080c009819c82cf05bc0b340cb80d207c40f9807d019601fa0cbc5ef119a194446481918c62061e3a68745005905be2f78a9f0b8622320b3c5ef0042059c1e083c30c0a233454f871b10f61e1c23785f1117a062432886310e921ad435b8ac103de01ec04b86db05be0b24238805a82cf2a7c2f781670c5501e635b805a804317c42f78079004210140a38a9f02cf0bdc4464147881e123c303848108f2029c312812b028e0e141ec83e709d20f9455e84510715051e2478a7d1091) (ReplayFast.packedGroup 6 0x166002800f001600240bd817d0066167446a876b094200dc01a88d1009a184430f811d0f26150400188b90a7214ec31e816505a204f444081f100b100d62a6854f114600d4420406f848a2a8a031c0b305b2272c56d400b800a003c026800b0cba224a02cc1ef01d9002e002800f11b2224c0028009006602cc02686110c3e1934007876b0942008442c86731186061c318874b0e9e1b3c51d800b1102016411d82cf05ae21b4181834906220904037897310520e6451a4059816604a44b1810a80170014007800900661dac02c804d0c9a07bc00583cb078e136a02cc4a106be0f1408688b880170024019876b023a0014007879300ee07cc0f882c50166013430884a10b4e002c0408113086622e405180b701da035404780c11051013600480330ed6128401b8005001e167446a85a70b4a1e4c2a0894b069622e444083c5078201641c18513114615342b388d11082002c0dd8063009901ee22882be80c7179430281c280b30014007800900661dac250834b110200dc2ce88d5004221642a0851900b204d405b86291052181403188d902322ccc22d844b114622bc2a6856711a221041ee82a1016221b44b98287060e0e241994059801200cc3b584a1000a003c2d284330bc6013658f8628806f179c27a84f70a0e1302019c00f001215040028033009a00dc2f087170c4a0d4424f8755040207f43658b86806f0014004800f006601342a089a50a2e14541c280590eaa126401b4059801e00142a08009006614541c28b1f0c5901362a088d5009a14541c281370c0a018c08c8b3309322782026c5410bc213cc312862711a21d542a682010d96228a019c00f001215040028033009a13cc468805911aa15342a788a300ba210202cc005001e00cc3098322809b001400780330c261d540048541134a145c45181951082159c020c32311a900ce002800f0066182406b862a806700140078009009a18ac03d85e7006622e40ab8b21059900ce002800f001201ec27988d109ea13dc04585e7009a18ac440864d00421e4c2a083c5078602bc219851d015a00cc108812d040220a404c80590cba0cf40cd83ef1186236434084eb10da05640b18040815f00140078009009a2c84315407b800a003c026862b001215045908514801707bc0f9800a809b0014007864d0312018a010c005001e1e4c00484ff0a82091c0de81430bea051c095871b117217844408427023a0f040f7807a801f00242a0800f037a050c010812b070a0df42f085e50ee2109c05485ff015d003e2308009009a003a006c38b001a2c0c32340db8eaa10ac5c7404d8a061194227854108ba024c40e888b1122221c01588850a9a223c27980f701b6012c302865703b6180c5ca852714fe0a0c42f8987019201344fe40db88ca2074585823d0921003e2a0845d01260024073811b126219b4232804f08c2113c141883d01b613cc25381a3074e0e142158591069618a407786050096229c1d88653001e1d2c36781b9151a159c41740e7812611840738832801300140048a4f0126043c09380f508c222742a688c717522232093c0930be6215c2ac84611095002600281270012236450488d511ba09a401780f28013049c00280091125053e24f85a106fe2d82079c00511250026093800502de03cc00488b881e70bdc0938405092a235407988dc8013049c0c882f7115e232c2a0846f0966002442082690a922354468831514da04be22d801b90521b4c30488810ce20bdc45785b310da2a7414c80bb0db218b43aa822906010026093819105ee18bc457854108c620a4004864d0ce2237400d8169019221b2004c2ad08c60bdc093819711ba1b4c359815b001217940a7812e832f0bdc036858d0c5a179424f835a83230bdc46581c711461b4c33885610a8e179442088d106b601b424f862c82df001409388cb0a8205bc46a844d114615842a3884111a206444d885e511260bdc036822b06b629143164191800a06263388892830f230c25184a912a627dc45c416f86a6049e2a0832b0126049c23088850ab22242093c54106562232087c46112d1041e059840d038a00c2066c0cd019e000207bc02d0165039e44285671121036e44d88390ace2302016c1bb098d008e28d8acd0a39002e1c2837d00ae022c08e80f6800b17c4011800b000a0e0c010845b10a100860a18126800b008c0108143024e0e143b880a90c9a008c0108143024e0e143b880a9037a04ac30285e506fa1c6c00580050b8619c41ad80db10f2226c083829904f61cca002c021000a008a010c00b0be2214424c802d004218b43398848804300842f880230016214401683c3078a012442d87690ed6167408e88570c9e0e4c35d86090896211c426815f00cd00b62f8802d1096008c07381870ed5039e2f8800b10a2008c010895910b6039c2f085e3021e212424c859105f60e1428a84330896150405e84ed0ae2011a087c4b308962132073c5f10016214401186bb109101661c284ef07b100b62f8800b08be2142005c023004217c40058059109a11342f8800b0042008c02c884b01ce00b4254810f10b500b62f880210046002c02c884b005a0624575867102dd06262f880210046002c02c884b01ce043e0b3884881cf00b42f8800b0042008c02c859d01ce043c0b740e78952043c42d402d8be2002c010802300b2)))) (q (q (ReplayFast.packedGroup 6 0x18c314820500e6068c08d808080e701d40f34063810e123c3aa808103fe034202bc283010e1894313849f091e1d542c88081040207f406882bc809f19b4194403188ca004200cc01108ca00442308019006200cc008804f0bda08e401880110066006402785ed0936009411b84d306ca0144077832b08ba024c00480630866093c301864d0cae012c526888b00ae2212031c01108ba00c408d80330032013c2f68025046e134c1c4832b090a0144077809300122214015888b103a1dcc4488889106602d41fb80390dca0eaa02bc74d0e8a27ac448404f8bd213ec27c82eb00d6013c3aa85ff1009013e21985ff0d0a189200cc011023600441958051004a276c32b864d089e1174245804b01de00144538a6311161d2c3a487530d6e22245608887065e10dc00c83df06c6057a012c0310066004404984651262013c028826b08c2276c4e482f50076195c03982190049013e0088033126221242f98931111900c60088063081a103c019801108ba118423280310346015c027832b05062ce404380e5010302042f9884f0b5a205a040c825006a03243e640798ca6291a02bc40d0022118407b8465061200c40d1845d1116217c206840f00ad00d645a849310d100ce0088465006610ac019838509e6004404880350cda260201ac011089e002c279803307060df401a83b90022046c22e89870346217c4458057910e20742d6888880ab2244004888b110e2074444888510be27ac02a83f88067004408d800b09e6117404980090a2a2e6c28c85a50eaa113c02b807908c217b42198033042225cc53f862907122e9432686570096229c318874b0e9a1d4c3a2888b086e260c27e407989e602cc208817b05dd015e02b806388c2041a02bc93108ca13cc005809308c22b6c13f803b12e62a4c031839b055207040f44011800a004444940558e8a1be201ac10715b500460028035149e13cc36986bb11aa230c008840d089a077445183f70b7a2b6c120886d110200cc1c28591085600de00286d311aa0024314864d0cba291c46c40338a2a2e6c28c876b0eaa05f42604011800a00d452784f3002200cc1be803715b500ce0198005006a004452786d309e614545cd83e70ed61d5445c82fb08660f141e186290166041c326865d02ee118c19a8207022d00ce00280350022293c45784f30f2600cc28a8b9b0ed616943aa84d1023a0bec17186291102044c326865d11720f141e1815f02d100ce279837d08522b6a008ca4f09e621b4008803307060e141be84290862261c0488a87016100ce35d81550da614545cd876b0eaa02dc17d80330c5100464368a4f0d76055436984f3002202cc01b8515173614643b58755031605ec17d84a70c52118c019c65d006500de45786bb11861b4c46a8383070a109445180f70b222104314855d0cba2362008c86d149e13cc42c85ed006e00440c0817d12f6261a01bc37d14fe1454219861d0a4d004627985ed04820274440803708660e142c88037002218ac3b5816b027500de35d88c30da623542798485093e12843b58ab70ece059c451864d11b20fdc18383f280231aec0aa88af09e620a414380c913fa1bf436a826d045a068c46c89870cba0e0c008808c806b00d42f385e909f613e403580f3011200da026c893006f0014461800b0f260bdc3ec8921055a067420d8055013e20142028167090a19341a188b911b2075406e818700f2220201ac005006a17ac24d8081006e093412a8057115e08e40c987550099015e01a8081006e08dc00580f300ae2d7c036841a80af03cc01a82330102022421a803704aa093424d84a106d20c54333838906ca015a026c771001610cc5af83650fe2013429b4081893617ac24f837908660e7c12280b9073a02042364037806a126c01b853b07120d941ca839d0112015e00288af114608d444085eb0016232c3c98009118605545a08437090a123c3aa86f50df21d4c45c81f50d6e1e5c3858ac108ea041444986d311aa0fdc50e8371075613743268027032e00e442040378ee2015c1318035000a022444982af055a00da02bc0050112015c4494089893202060cf80f280af02ec02b8035049e02e424d85eb000a00dc036822716be07b4218841c806f20a4119886d046a2204420823912b622bc0aa878f0b66236201ac0370bda00142118034806f00dc2f6840d082202cc0bd85390a76261c1c480b3031a1d54002840d115e0ecc22d88c302aa10dc3a9874b00f60f645af407b816606343aa8005081a22bc00580590b42235426a807791b2106444940598eaa016201bc5ed081a1044059800b085210944aa803702f614e44c3837f00b31dc4026cb5f04de16a201bc429000a00d63ec88928067230c46a88af11b22e2441440218c560bdc449400f81121d52005c1bd028604aa004c0050a820024007802100661dac2d3859d0942235401b804d0c22002c01a88d100b20e0c28988a30ace21040dd8013005a09cc29c840d15b6077403b85bb041e26f40f280fb007501de32e85b7046201ea02cc005001e0024019859d11aa1dac2508037001600d4468804d0c22187c01085410a32062c0be817b00b20b2c16b8109121a05d202cc005001200cc2ce800f0ed6128401b85410a32016446a800b031621042b388a3089a05dc02686110c9a169c440811311720f141e181f102a5) (q (ReplayFast.packedGroup 6 0x5fc20d40218932067a009c45b089605c400988a28003271c002804100021d54002884110da01dc007c005002223440d7800b119626640da874d112600140cf873d030e2572000c00510da210400188b90022234401088c30046224c36988d5004a1c7c0da86d50e9a000425c88d8800306bc00284190cba059c007858b0fe208d41e283c310520a0c44081f111f209b40f9814501860002012c005002223440048a1e8047001400888d1108221b401088c3035e008c46c8893000a02e441488c3000622e40088009083219740b38045044a093c38e81cb0d420fe44574023800a00444688003117200242548a1f036a224c3a686d3007e2352010c499033e224a00cc44b115d004e278868f115d000e0028003081e123c23c8013149e1a0c00c82350e362bcc36c80e117260c3c19084b70cf900660028013149e123c01080050026293c341861f081e123c0ab843306de11e427488810c9a232c251800311b200444688009121218c40d1874b0e2a14040c28261093608cc1ba886d01c20c1c369826f0ba2264c198821b02d9004e207848f08f2128c002800311b200244a5864d002610cc2748383070a230c45180190b3a18c428488d48033123c53e88928027103c247848102ae04a406b876b0809004600280110032009452784f30ad6004c45c840f091e2d1c053848108f20b3454a89ed01c1004e0028025002200645278023002602cc0178033006202cc279876b0a1a10cc05880b700de25ca019c04f12b100be00280250032293c01786bb112500be002801100320094527856b11b2004c05988d50ae221042b788a31186061c32985330c61004e002802500220064527856b11aa15bc451802f11860fdc00984f300662b6c4368023012a22040288893000a00640128a4f006e27bc0b34051800a009400c8a4f0066025444080110ad623542b788a3005e230c1fb801309e62b6c436800900f22362017c0050032009452786bb005d013e129850d086500ce01180050032009452780330c9a1894314804d8ed60bec4494033804a001420688af02ee008c1e183c500220064527856b11aa15c4420856f1146002401786bb11860fdc019886d009a23640b3865d13e5013646a812500ce087c0664033800a00940088019149e15ac46a856f114600bc35d88c307ee103445785eb02ee11bc1e183c50ae22104004852f006623640928067043e02fc08b82a304f900ce2f5865d063611f4285809b137100be00280251125008e0028019004a293c3aa8023016610940c74023804a001400c8a4f002215bc2b588d5090a12642b880230c9a228c46183f70eaa07d4250876b108200bc46c803182ce224a017c005118623543c98009030e138431887490e9a1adc3a284750d5a04fc08f80ec8047293c250876b0eaa189c100842b0045009600c80110ada0ca401780110ada006422e80e5023604cc2b980730af615e4300844f004a2ce4297827904fa0c0c18d80bf0096194c197402f802215b42b980190cda00a4524846508ba15ec2bc85e90bd618040128adb0e1e0114219862906f21642014c627022a1892012c0e50cda119409c80730c02113c59c83d307ee009452f82e700ca052c01483450601009608d8465006a1d4c37e86d5050a021c0408133094a03bc02b8105019e0c140a0869c8033004401780190bf6117401289af005b05cc39e81ff0ea9009600c80110ada15ec017844f006215cc2fd857900a2113c184868300490066008800500321034226802d0066126c4b9839f08560de43b88b5f15de166c0368892806700642068b17000a112c2f682b50099006600280190846013c00c80b30bd6179c0058011006619bc22d81830b3500ce00288af005e20a443680c90032103c45c84230166255420f84210bd6179c0058011118611b41fc83bd0aea15f437e875310821b543a5828b04da068c1db805907b201ec12f87d9058100660178019085e0ad42f6849b048a00ca00cc0050032013e54e8892803300bc00880190afa00ce044846c8033002c017801100660064236866f0b35006600288af005e20a443680c900220eec21983e70eaa0064310823505d209741a1889280670014457802f105221b4064800b002226c434189af0b360eec219800f046a0062017c00508ca118c008800b005e00cc02782f700da18aa027c46501e500ce2cd89b10b9e0082017c00b0172001424f87550ee200bc191859a805f0acc510402d8a5a00b200cc00510da22e444084351052224c00c8841032e00bc326836a8033121421a80050932055446183f90dea1adc23a810515821bf436a875503ea1e4c1458018806309ac0db80b2805b288c2f6402581de117442f8055043a03f4006813d103a222c44487730056221c1fc80c90dea1bf435b86d5158207bc00cc20d01d9004600880090126117401980250032021c0728031089e2ce4027860308c20a0c016811b12c204cc04083d3094a04e40d380350dea1be437e87530e261d143cb86d5003a01cc1fb89eb0b8a194c0e8822100960eac1d68b7906c60f2407780d500c60c140a080cf029101ce42b85f301e9018e1fb8056806b04cc043803507f2123202bc0090e061c9456085c50416088402b85f30ed203b202bc78701d900b622e80e5089e2ce4027860308c200ec02b8283010e024c15e802d0342) (ReplayFast.packedGroup 6 0x181c45380930022000c0098093053e034c336817303c20532001c0110c5e113c00085e50012024c303800d08ba229c0018019112e226c44c88a1113e0a943298909096a019a001c00d01260004303862f089e00244538a6b0006002401540198c5e004e10e8022801b0004008800f001a0f4c2b689311109003e154857b06590036008800d027215b44988832801b000400886070c121174077809308ca18bc227801309fe15b4498800d043a003a009c0e500e6157459c401188ca113c008801308ba22a2009c011089e004c00c845d10450066000860901de0c1c303801908ba18bc42888a715d9006600080930bca006422e866d02e60ac42e3832b03c201c2009c01108ba219a008c011002621843b684ad0002024c303860910d621940778653071a0f041e284d5002f019c3a486b7158204c2009c011095a135c2278013103e27f43a9874b01262e9a009c011095a000404986070c1203bc18386390e961d3c3a98a3b13fa05443b083f110420f041fb865303de2b1401384e28023113c44b8863000200240498609115a03bc1fb8078801f00243b9881d110a2224445803909520f041fb86310e961d2437486b706c22b040f780430dc500360498890800722a437588be80030034000801708ba00042308002801b00440008013002e00341ed800f08ba143c181811b0012059c2328b7900420c6c07781331672039404383c50782129401a86f50dfa1c4c35b86d5003a2b040f7885300d207c40f985f300fa035440b80cf02c60522009c00108ba113c00984610001004e000811b114e012c049800f0012004c3368029004201cc07283d30057194c51640218cda119401640138002046c453804b012600445868022801f0004049811b001e005c22e8021002619b40154021802e003c000811b08ba024c010802b961a000423088a700960044011c6310e96285c57b40218cda27bc014401988ba222a007c00108c2003c22e844f0007004444788850006221a006c45d0a1e195c049800d0b32057200bc44f0001000e21a8009071e00ac2954001800a000452780031126003e32e800e8027189c1a38628801f059c3b584a11301002e1e083c50012041406a8103036203b2001c0050002293c001864d00161dac2d2859d09422ccc2c8862880171934312802909322cc2001c00511b2000c45c801111a20024005800f11461334457840d0026005c0da874d0c62112c0c34017881a00144208001149e00444688009143e1484291886d0712068c4b9845104fe281406c87c105020cec1614013800a003c45188d9000622e4009862b090a12641918020802700140008a4f000622e400888d10012004a007c0050016210446c8001149e000c45c801111a21e4c0048383078a0f0c1e0800f003218ac226876b0b3a22bc08e88d50966001c00b890900c206a40a9401987820f0c1e280050f2600242428755093207d40c788c309520374484874b0e9206a450b86b70a4211d41c489730116017c03f810100d1003e00580050002293c026800f075e160427b8a9b0d95003e0028001149e002c58f849f01320fec1ff83bd0619002e00288d90002293c004800f009a006422385890016020c22d81870d9618c4108874d0132053c3a283ef0b82235200cc0051146236400188b90022234400484cd115e112c00288d9001e000c45c8793118612a431887490d6e0064242849f1272016c4404019800a000452788d90012000c45c88c3095218c43a687451146003c31280190b06082200cc009000a00444688003117212a4318874b142e148c0d188a3099a22bc2068001149e224c2c8834d069e0e140f5843301f200ea007c0050002293c00188b9001e228c00c8485094212643b580210b06036a010c00511b2230c25484ab11a90066002800f114623640008a4f000622e400888d1001218ac009c59d11aa133445785d916a9003e0e7800511b2000452780031172004446887930012111c22d8187001618ac3b5859d023a23541e08909165a082c0fb80ea80171624250876b00b900060028041000a002c01880130016000407982ad0832197400740138016001400888d100121264024865b12b200843b882ff07a2117c009400b8046001400188b90022234400488d9001600bc2668018805f0014005802588b6228a005c0051186236400588cb00222344012846308a2228c16a88ae804b002c002801111a223644658023000622e446184a90c621d2c50b878106c60f7c4cc874d0e8a00244f58543114611340bc8116804716fc002802311b22ccc32980211185008e32689af0002001444982ad00421cf4007c58b008900060028893001600040078005081a22bc05981770bd62104465800311720044468879300121b4c17b8a6d0042235441481550e7a106432688d905fa019c29581ad018e0314055400f81c602ca000c0051082002c00188b9002223443c980010bd203cc36982f714da23544148021001e12143aa81f50046236432e8167008a0f141e1828305320d9c4368881035e2e0c38f86d511f209b40f98305018603c2011c00511861b4c46a88cb000622e400888d10f2600240c386530c621d2c3a4874d142e1adc3a28a1f0f022b4423a8aa110da0d8c07f80d504762202007c005001603cc36988d505ee000442084190c562364007886d01a6))) (q (ReplayFast.packedGroup 5 0x2c000860511b2003c4578607117212cc1e083c50786182444087930012001c033874b0e92031c35786c10d6e07bc00c84750196048c090401987820f1408180d5034a03b2009c0050006000430288d91052003c45786091102181c45c84b30b6621b40e780130016001400180010c0e22e430288d9001e22bc03383c50786182444088290f26002412181b2802700140018009001e22bc00086071172181446c88f311a20e8c0088499001616fc3268b330b86004c069859b04060f740ce401788b6004200ac307143608b2008c00b0006000400288c312a2003c0aa88af0f26181c30486051172220446c83c3078a0f0400b8006801f002c00180010012001422688a30896181446c85bf1186254c08c8a2c801b16442dc400b801a1134006844b000a000c449800b149e00042f282f714da2354338800d001e065c008849f0eaa185c1148b8706020a642158019085a2be40c6801480332a0c29885da802b178c2f0836d002a2ddc08881c9066e14fa00ac5e50bc60cfc52a80a080230bdc33885e50bc60be431685a10db202ec57c8433070e0672007c0050002000c4a988930016293c17b860511b2182444088d50ce2179400488d1001e18b42d086d906b602ec4208a9d002221b2007c6710bca127c3aa861706b608a42cb8b86801700043038005002a0f041e180030c0a2364304888111aa224c338800d0f2600242ce80190026234442c800f0b22007c31688c312a612143aa81f504522e1c2c18841002221b400586390606025c1aa82dd1582040c15183590e0a20a40b080a48017001400187930e961d2450b86b7001611d2008c47f1429003e2ce80010bc6127c04c83850806037a006c0050006224c0068881001e004445188af11aa000400486070c0a005446c801911e6234200cc59d0ce20b1c2b58591003e00f2009c2f7015100460018005115e235400085e5149e181c3028671002a0bdc46c84b300220d6c24f85a10c5900460028003149e00042f282f714da20a430288d9115e210400d85b30932177443682f90b42133c53a819d01a5003e0018005115e224c46a80010bca003c52786070c0a00540a782f711b20d6c53684b3025e2102007c0050006235400085e1075d003630480008007118400080030c0a012a001c00d00260044001844f08ca15b4000800f053e17942f185e1036e1ea403583a10a6a10bc1b640138022000c5c0864d08ba113c0068465036e0a7c31780010bca178c2f0860706561854453825d0c6210bc035874b06da1d4c1c48488801b0044001862f089e00040068b8108ba193404986070656229c011400d88ba1194227862f0002) (q (ReplayFast.packedGroup 3 0x181445c888111b212cc0038841002e228c47988d1001a293c42c8571002621b416c808509b20fac0744013850e0052006c0050006002400788af0002181c45c860511b2005c45188f311a2001c420800b0c1216fc006864d032e2cca006c8d9117222bc1b58067017e0bd2003c003000a004401281cf0016000c00280010c0a236400788af0c0e22e425983c1078618244408011093216fc3c98013149e001c5998019001a1dac08e801b087a1d4c3a581ef012e18e200dc00500060004414800f115e181c45c83c5078618244408793039900662f185e100a60e1402380bd0865001e00280031052004c42c82910072) (ReplayFast.packedGroup 0 0x8845f0006001400788af001616fc00085e50bc2002441486070c12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543322 : (runProg 6 (evenMask 217) (s1543322,get4 s1543322 0) p1543322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h53 h54 h55 h58 h106 h108 h123 h126 h181
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543322 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),Z2049,(R u108 Z3098 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4087,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1374 u123 123),(R Z2327 u101 101),Z3318⟩,⟨Z584,Z1528,(R (R Z2564 u49 49) u54 54),Z3735⟩,⟨(R u65 Z832 65),Z1731,Z2685,Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4023,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,(R u108 (R u106 Z2145 106) 108),(R u126 Z3200 126)⟩,⟨⟨Z417,Z4109,Z417,Z417⟩,Z1406,(R u126 (R u106 Z2374 106) 126),Z3380⟩,⟨(R u6 Z648 6),Z1571,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3823⟩,⟨Z896,Z1797,(R u126 Z2793 126),Z3944⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4045,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1260 121),(R (R Z2196 u41 41) u59 59),Z3257⟩,⟨⟨Z475,Z4143,Z475,Z475⟩,Z1426,Z2419,Z3510⟩,⟨(R u7 Z691 7),Z1619,Z2647,Z3868⟩,⟨Z933,(R u53 (R u37 Z1860 37) 53),(R (R Z2880 u54 54) u55 55),Z3962⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4065,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1320 u122 122),(R u108 (R u106 Z2263 106) 108),Z3296⟩,⟨Z524,Z1508,Z2459,Z3620⟩,⟨Z739,(R u1 Z1644 1),Z2663,Z3903⟩,⟨Z990,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u7 Z1113 7) 21),Z2061,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4093 u32 32),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,(R u106 Z2356 106),Z3323⟩,⟨Z609,Z1549,Z2574,Z3758⟩,⟨Z873,Z1746,Z2689,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1204,(R u106 Z2152 106),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨(R Z447 u42 42),Z4124,(R Z447 u42 42),(R Z447 u42 42)⟩,Z1410,Z2385,Z3405⟩,⟨(R u70 Z664 70),Z1576,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3830⟩,⟨Z902,(R Z1823 u44 44),(R Z2802 u117 117),Z3948⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4050 u32 32),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1290 u25 25),(R Z2222 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z484,Z4149,Z484,Z484⟩,(R (R Z1451 u25 25) u61 61),Z2424,Z3546⟩,⟨Z709,Z1623,Z2651,Z3882⟩,⟨Z945,(R u37 (R u6 Z1912 6) 37),(R Z2884 u55 55),Z3966⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4070,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1344 u25 25) u59 59),(R u108 Z2268 108),(R u126 Z3301 126)⟩,⟨Z532,Z1512,(R u108 Z2467 108),Z3654⟩,⟨Z775,(R u65 Z1676 65),Z2667,Z3907⟩,⟨Z1001,(R u71 Z2002 71),(R u121 Z2943 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u121 (R u106 Z2098 106) 121),(R u126 Z3186 126)⟩,⟨⟨(R u65 Z396 65),(R Z4098 u32 32),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1389,(R u106 Z2362 106),Z3337⟩,⟨Z622,Z1562,Z2583,Z3763⟩,⟨Z880,Z1760,Z2693,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4034,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1213,(R u106 Z2161 106),(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨(R u106 Z454 106),Z4131,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1414,Z2390,Z3436⟩,⟨(R u70 Z673 70),Z1582,Z2626,Z3854⟩,⟨Z911,Z1828,Z2840,Z3952⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4055,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1300,(R u108 (R u106 Z2253 106) 108),Z3270⟩,⟨⟨Z503,Z4155,Z503,Z503⟩,(R Z1476 u85 85),Z2432,Z3577⟩,⟨(R u71 Z721 71),Z1630,Z2655,Z3895⟩,⟨Z957,(R u70 Z1947 70),Z2900,Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4077 u32 32),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1349,(R u37 Z2285 37),(R u126 Z3305 126)⟩,⟨(R Z552 u44 44),(R u126 Z1517 126),Z2485,Z3696⟩,⟨Z786,Z1705,Z2677,Z3912⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2019,(R u58 (R u57 Z2950 57) 58),(R Z3990 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4017,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),(R u121 Z2106 121),(R u126 Z3193 126)⟩,⟨⟨(R u65 Z408 65),Z4104,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1402,(R u126 (R u106 Z2367 106) 126),Z3373⟩,⟨(R Z630 u69 69),Z1566,(R Z2591 u122 122),Z3787⟩,⟨Z889,Z1783,Z2698,Z3938⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R u121 Z1252 121),(R (R Z2192 u41 41) u44 44),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨(R u106 Z463 106),Z4137,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1419,Z2411,Z3463⟩,⟨(R u70 Z679 70),Z1586,(R Z2642 u123 123),Z3862⟩,⟨Z926,(R u108 Z1836 108),(R Z2855 u117 117),Z3956⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4060,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,(R u108 Z2259 108),(R u126 Z3292 126)⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,(R Z1480 u85 85),Z2444,Z3591⟩,⟨(R u71 Z729 71),Z1637,Z2659,Z3899⟩,⟨Z977,(R Z1952 u101 101),Z2908,Z3978⟩⟩,⟨⟨⟨Z315,Z4082,Z315,Z315⟩,(R Z1370 u123 123),(R Z2323 u101 101),Z3309⟩,⟨(R u108 Z568 108),(R u126 Z1522 126),(R u121 Z2528 121),Z3721⟩,⟨(R u21 (R u1 Z804 1) 21),(R u106 Z1724 106),Z2681,Z3916⟩,⟨(R u21 (R u6 Z1065 6) 21),Z2034,(R (R Z3077 u44 44) u59 59),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1102 70),Z2051,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4089,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1375,(R Z2328 u101 101),Z3319⟩,⟨Z590,Z1534,Z2568,Z3737⟩,⟨(R Z840 u85 85),(R u106 Z1733 106),Z2686,Z3923⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4024,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1184 u32 32),(R u108 (R u106 Z2147 106) 108),(R u126 Z3204 126)⟩,⟨⟨Z421,Z4110,Z421,Z421⟩,Z1407,Z2382,Z3382⟩,⟨(R u6 Z651 6),Z1572,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3826⟩,⟨Z898,Z1799,(R u126 Z2794 126),Z3945⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4047,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1261 121),(R u108 Z2201 108),(R Z3258 u123 123)⟩,⟨⟨Z477,Z4144,Z477,Z477⟩,Z1427,Z2420,Z3512⟩,⟨(R u7 Z694 7),Z1620,Z2648,Z3875⟩,⟨Z937,(R u53 (R u37 Z1866 37) 53),(R (R Z2881 u54 54) u55 55),Z3963⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4067,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1321 u122 122),(R u108 (R u106 Z2264 106) 108),Z3297⟩,⟨Z525,Z1509,(R Z2460 u44 44),Z3641⟩,⟨Z746,(R u37 (R u1 Z1653 1) 37),Z2664,Z3904⟩,⟨Z998,(R u71 Z1991 71),(R u121 Z2940 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1116 7),Z2062,(R u121 Z3143 121)⟩,⟨⟨Z368,(R Z4094 u32 32),Z368,Z368⟩,Z1383,(R u126 Z2358 126),Z3331⟩,⟨Z612,Z1550,Z2577,Z3760⟩,⟨Z875,Z1749,Z2690,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4031,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1207,(R u108 (R u106 Z2154 106) 108),(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z450,Z4125,Z450,Z450⟩,Z1411,Z2386,Z3415⟩,⟨(R u70 Z667 70),Z1578,Z2621,Z3831⟩,⟨Z903,(R Z1824 u44 44),Z2837,Z3949⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4051,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1296,(R u108 (R u106 Z2250 106) 108),(R Z3263 u123 123)⟩,⟨⟨Z487,Z4150,Z487,Z487⟩,Z1457,Z2425,Z3564⟩,⟨(R u71 Z714 71),Z1624,Z2652,Z3883⟩,⟨Z947,(R u37 (R u6 Z1914 6) 37),(R Z2885 u54 54),Z3967⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4073,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1345 u25 25) u59 59),(R u108 Z2269 108),(R u126 Z3302 126)⟩,⟨Z535,Z1513,(R u108 Z2468 108),Z3656⟩,⟨Z777,(R u65 Z1681 65),Z2674,Z3908⟩,⟨Z1002,(R u71 Z2003 71),(R u121 Z2944 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R u121 (R u106 Z2100 106) 121),(R u126 Z3187 126)⟩,⟨⟨(R u65 Z399 65),(R Z4099 u32 32),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1390,(R u126 Z2363 126),Z3339⟩,⟨Z625,Z1563,Z2586,Z3776⟩,⟨Z882,Z1763,Z2694,Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4035 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1246 121),(R (R u106 Z2168 106) u122 122),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨(R u106 Z457 106),Z4132,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1415,Z2394,Z3437⟩,⟨(R u70 Z674 70),Z1583,Z2627,Z3858⟩,⟨Z913,(R u108 Z1830 108),Z2841,(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1301,(R u108 Z2255 108),Z3272⟩,⟨⟨Z506,Z4157,Z506,Z506⟩,Z1477,Z2433,Z3578⟩,⟨(R u71 Z723 71),Z1634,Z2656,Z3896⟩,⟨Z974,(R u70 Z1949 70),Z2902,Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4078,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1350,(R u37 Z2291 37),(R u126 Z3306 126)⟩,⟨(R Z553 u44 44),Z1518,(R u121 Z2516 121),Z3716⟩,⟨Z787,(R Z1718 u42 42),Z2678,(R Z3913 u32 32)⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2023,(R u58 (R u57 Z2955 57) 58),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4018,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1158 u85 85),(R u121 Z2107 121),(R u126 Z3194 126)⟩,⟨⟨(R u65 Z409 65),Z4105,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1403,(R u126 Z2369 126),Z3375⟩,⟨(R Z632 u69 69),Z1567,(R Z2592 u122 122),Z3789⟩,⟨Z892,Z1784,Z2699,Z3939⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,(R u121 Z1255 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3245⟩,⟨⟨(R u106 Z466 106),Z4139,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1420,Z2414,Z3467⟩,⟨Z682,Z1614,(R Z2644 u123 123),Z3863⟩,⟨Z928,(R u108 Z1839 108),(R Z2856 u117 117),Z3959⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4062,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1317 u122 122),(R u108 (R u106 Z2260 106) 108),(R u126 Z3293 126)⟩,⟨Z519,Z1481,(R Z2456 u44 44),Z3602⟩,⟨(R u71 Z730 71),Z1638,Z2660,Z3900⟩,⟨Z979,Z1958,Z2909,Z3979⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4083,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1371 u123 123),(R Z2324 u101 101),Z3310⟩,⟨(R u108 Z573 108),(R u126 Z1523 126),(R u121 Z2529 121),Z3722⟩,⟨(R u65 Z821 65),Z1725,Z2682,Z3919⟩,⟨(R u70 Z1095 70),Z2038,(R u108 Z3095 108),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),Z2054,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4090 u32 32),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,Z2329,Z3320⟩,⟨Z596,Z1546,Z2570,Z3741⟩,⟨Z845,(R u106 Z1736 106),Z2687,Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4025,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1194,(R u106 Z2148 106),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z433,Z4112,Z433,Z433⟩,Z1408,Z2383,Z3384⟩,⟨Z656,Z1573,(R (R Z2618 u49 49) u59 59),Z3828⟩,⟨Z899,(R Z1820 u44 44),(R u126 Z2796 126),Z3946⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4048,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1263,(R u108 Z2203 108),(R Z3259 u123 123)⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,Z1428,Z2421,Z3514⟩,⟨(R u7 Z703 7),Z1621,Z2649,Z3880⟩,⟨Z939,(R u53 (R u37 Z1869 37) 53),(R (R Z2882 u54 54) u55 55),Z3964⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4068,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1322,(R u108 (R u106 Z2265 106) 108),Z3299⟩,⟨Z526,Z1510,(R Z2461 u44 44),Z3652⟩,⟨(R Z760 u32 32),(R u65 Z1670 65),Z2665,Z3905⟩,⟨Z999,(R u71 Z1993 71),(R u121 Z2941 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z370 1),(R Z4095 u32 32),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1384,(R u106 Z2360 106),Z3333⟩,⟨Z613,Z1553,Z2579,Z3761⟩,⟨Z876,Z1751,Z2691,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,(R u108 (R u106 Z2156 106) 108),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u106 Z451 106),Z4128,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1412,Z2388,Z3417⟩,⟨(R u70 Z668 70),Z1579,Z2623,Z3832⟩,⟨Z905,(R Z1825 u44 44),Z2838,Z3950⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4053,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1297,(R u108 (R u106 Z2251 106) 108),Z3264⟩,⟨⟨Z490,Z4152,Z490,Z490⟩,Z1466,Z2427,Z3572⟩,⟨(R u71 Z717 71),Z1626,Z2653,Z3884⟩,⟨Z950,(R u70 Z1944 70),Z2887,Z3968⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4074,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1346 u25 25) u59 59),(R u108 Z2274 108),(R u126 Z3303 126)⟩,⟨Z548,(R u126 Z1514 126),(R u108 Z2472 108),Z3658⟩,⟨Z781,(R Z1687 u101 101),Z2675,Z3909⟩,⟨Z1003,(R u71 Z2004 71),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1153 71),(R u121 Z2102 121),(R u126 Z3188 126)⟩,⟨⟨(R u65 Z402 65),(R Z4101 u32 32),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1391,(R u126 Z2365 126),Z3341⟩,⟨(R Z627 u69 69),Z1564,(R Z2588 u122 122),Z3778⟩,⟨Z884,Z1775,Z2696,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4036,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1249 121),Z2170,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,Z1416,Z2399,Z3439⟩,⟨(R u70 Z676 70),Z1584,Z2630,Z3860⟩,⟨Z916,Z1831,Z2849,(R Z3954 u32 32)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1303,(R u108 Z2256 108),Z3281⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,(R Z1478 u85 85),Z2434,Z3579⟩,⟨(R u71 Z726 71),Z1635,Z2657,Z3897⟩,⟨Z975,(R u70 Z1950 70),Z2906,Z3974⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4080,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1359,(R (R Z2299 u41 41) u61 61),Z3307⟩,⟨(R u108 Z560 108),Z1519,(R u121 Z2522 121),Z3718⟩,⟨Z791,(R u106 Z1721 106),Z2679,(R Z3914 u32 32)⟩,⟨Z1057,Z2025,(R (R u58 (R Z2972 u42 42) 58) u62 62),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4019 u32 32),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,(R u121 Z2109 121),(R u126 Z3198 126)⟩,⟨⟨(R u65 Z411 65),Z4106,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1404,(R u126 Z2371 126),Z3376⟩,⟨Z633,Z1569,(R Z2593 u122 122),Z3791⟩,⟨Z894,Z1786,(R u126 Z2790 126),Z3940⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4042,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1257 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3246⟩,⟨⟨Z468,Z4140,Z468,Z468⟩,Z1422,Z2416,Z3472⟩,⟨Z686,Z1617,(R Z2645 u123 123),Z3864⟩,⟨Z929,(R u108 Z1842 108),(R Z2858 u117 117),Z3960⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4063,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1318 u122 122),(R u108 (R u106 Z2261 106) 108),(R u126 Z3294 126)⟩,⟨Z521,Z1487,(R Z2457 u44 44),Z3603⟩,⟨(R u71 Z732 71),Z1639,Z2661,Z3901⟩,⟨Z981,(R u7 Z1967 7),Z2910,Z3980⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4084,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1372 u123 123),Z2325,Z3315⟩,⟨Z574,(R u126 Z1525 126),(R Z2537 u117 117),Z3724⟩,⟨(R u65 Z826 65),(R u106 Z1727 106),Z2683,Z3920⟩,⟨(R u70 Z1097 70),Z2039,Z3096,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,Z2059,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4092 u32 32),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,Z2333,Z3321⟩,⟨Z599,Z1547,Z2573,Z3756⟩,⟨Z849,Z1742,Z2688,Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4028,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1200,(R u106 Z2150 106),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨(R Z446 u42 42),Z4123,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1409,Z2384,Z3386⟩,⟨(R u70 Z661 70),Z1575,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z900,(R Z1821 u44 44),(R u126 Z2797 126),Z3947⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4049,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,Z2209,(R Z3260 u123 123)⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,(R u21 Z1442 21),Z2422,Z3515⟩,⟨(R u7 Z706 7),Z1622,Z2650,Z3881⟩,⟨Z942,(R u37 (R u6 Z1909 6) 37),(R (R Z2883 u54 54) u55 55),Z3965⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4069,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1330,(R u108 Z2266 108),Z3300⟩,⟨Z527,(R u126 Z1511 126),(R u108 Z2462 108),Z3653⟩,⟨Z771,(R u65 Z1675 65),Z2666,Z3906⟩,⟨Z1000,(R u71 Z1994 71),(R u121 Z2942 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u121 (R u106 Z2096 106) 121),(R u121 Z3150 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4096 u32 32),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1385,(R u126 (R u106 Z2361 106) 126),Z3335⟩,⟨Z616,Z1561,Z2580,Z3762⟩,⟨Z878,Z1754,Z2692,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4033,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R u108 (R u106 Z2158 106) 108),Z3211⟩,⟨⟨Z453,Z4129,Z453,Z453⟩,Z1413,Z2389,Z3434⟩,⟨(R u70 Z670 70),Z1581,Z2624,Z3847⟩,⟨Z907,(R u108 Z1827 108),Z2839,Z3951⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4054,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1298,(R u108 (R u106 Z2252 106) 108),Z3269⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,(R Z1475 u85 85),Z2430,Z3575⟩,⟨(R u71 Z720 71),Z1628,Z2654,Z3885⟩,⟨Z951,(R u70 Z1946 70),Z2896,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4076,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1348 u25 25) u59 59),Z2276,(R u126 Z3304 126)⟩,⟨(R Z551 u44 44),(R u126 Z1516 126),(R u108 Z2478 108),Z3660⟩,⟨Z784,Z1693,Z2676,Z3910⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2011,(R u58 (R u57 Z2948 57) 58),(R Z3989 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u71 Z1155 71),(R u121 Z2104 121),(R u126 Z3192 126)⟩,⟨⟨(R u65 Z405 65),Z4103,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1395,(R u106 Z2366 106),Z3372⟩,⟨(R Z628 u69 69),Z1565,(R Z2589 u122 122),Z3784⟩,⟨Z886,Z1778,Z2697,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1251 121),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u106 Z460 106),Z4136,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1417,Z2410,Z3458⟩,⟨(R u70 Z677 70),Z1585,(R Z2641 u123 123),Z3861⟩,⟨Z925,(R u108 Z1833 108),Z2850,Z3955⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4059,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1309,(R u108 Z2257 108),(R u126 Z3291 126)⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,(R Z1479 u85 85),Z2435,Z3589⟩,⟨(R u71 Z727 71),Z1636,Z2658,Z3898⟩,⟨Z976,(R u70 Z1951 70),Z2907,Z3977⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4081,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1360,Z2306,Z3308⟩,⟨Z564,(R u126 Z1520 126),(R u121 Z2523 121),Z3719⟩,⟨Z792,Z1722,Z2680,Z3915⟩,⟨(R u21 (R u6 Z1060 6) 21),Z2028,Z3052,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4020,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1170,(R u108 (R u106 Z2144 106) 108),(R u126 Z3199 126)⟩,⟨⟨(R u65 Z412 65),Z4107,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1405,(R u126 (R u106 Z2372 106) 126),Z3378⟩,⟨(R u6 Z635 6),Z1570,Z2594,Z3792⟩,⟨Z895,Z1794,Z2791,Z3942⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1258 121),(R (R Z2195 u44 44) u59 59),Z3247⟩,⟨⟨Z474,Z4141,Z474,Z474⟩,Z1424,Z2418,Z3508⟩,⟨(R u7 Z688 7),Z1618,(R Z2646 u123 123),Z3866⟩,⟨Z931,Z1848,Z2859,Z3961⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4064 u32 32),(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1319 u122 122),(R u108 (R u106 Z2262 106) 108),Z3295⟩,⟨Z522,(R (R Z1507 u32 32) u62 62),(R Z2458 u44 44),Z3613⟩,⟨Z735,Z1640,Z2662,Z3902⟩,⟨Z988,(R u37 (R u7 Z1971 7) 37),Z2911,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4086,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1373 u123 123),(R Z2326 u101 101),Z3317⟩,⟨Z580,(R u126 Z1526 126),Z2541,Z3733⟩,⟨(R u65 Z828 65),(R u106 Z1730 106),Z2684,Z3921⟩,⟨(R u70 Z1099 70),Z2048,(R u108 Z3097 108),Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543322 ok1543322)
