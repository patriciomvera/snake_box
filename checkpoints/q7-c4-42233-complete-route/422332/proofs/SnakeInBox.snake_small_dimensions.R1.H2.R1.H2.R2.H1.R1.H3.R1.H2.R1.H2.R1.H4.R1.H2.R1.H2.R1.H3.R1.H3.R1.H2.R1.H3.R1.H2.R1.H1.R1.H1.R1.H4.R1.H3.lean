import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2476798 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 7449862223) (lf 130857051930790)) (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (lf 846776247694688404) (lf 121510330671253) (lf 139104396091627)) (node (node (lf 2214830101) (lf 3408249) (lf 2214830101) (lf 2214830101)) (lf 17114325151) (lf 53332555817037) (lf 9445818464107210014896)) (node (node (lf 88255274378863047984037892) (lf 13422878792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893165251) (lf 12986944728738600517712) (lf 9445872513899808129212))) (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 62127843418185) (lf 136905372803273)) (node (node (lf 3422724115) (lf 3424597) (lf 3422724115) (lf 3422724115)) (lf 4228276267) (lf 66526426865737) (lf 9298240007368016167084)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 1153027620231151776) (lf 105181121531399715726917660) (lf 2056419)) (node (node (lf 96218610196643) (lf 16912539772) (lf 96218610196643) (lf 96218610196643)) (lf 7969930299079227113608) (lf 9445746397715736690848) (lf 141304358887615))) (node (node (node (lf 13490266249) (lf 3227941) (lf 13490266249) (lf 13490266249)) (node (lf 106114751783085) (lf 125358956118106) (lf 106114751783085) (lf 106114751783085)) (lf 8855446076609906966672) (lf 109412288176133265261412394)) (node (node (lf 14295408787) (lf 3490145) (lf 14295408787) (lf 14295408787)) (lf 4094074909) (lf 15101272277) (lf 140203907735787)) (node (node (lf 53330676293661) (lf 12080685108) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 139103053717709) (lf 8389615723)) (node (node (lf 792726454291169416) (lf 15033573472) (lf 792726454291169416) (lf 792726454291169416)) (lf 981897982156300482) (lf 15772442819) (lf 141304358969537))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 1482931) (lf 139653278580836) (lf 1482931) (lf 1482931)) (lf 14698569875) (lf 62129722712109)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 1135012671898681500) (lf 104576584825608357357895706) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 16643981317) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125907840344261) (lf 123710025195679) (lf 2072701)) (node (node (lf 128654538801323) (lf 116559507521576) (lf 128654538801323) (lf 128654538801323)) (lf 15906480331) (lf 1062977070778040516) (lf 9482770506747171569856)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 16040730831) (lf 15638241449)) (node (node (lf 927837191354318982) (lf 3424585) (lf 927837191354318982) (lf 927837191354318982)) (lf 1458342) (lf 990909030104334484) (lf 130307900350669)) (node (node (lf 6241361941) (lf 3506553) (lf 6241361941) (lf 6241361941)) (lf 4362477601) (lf 68725718605909) (lf 9445818463007429755056)) (node (node (lf 125905692565667) (lf 14630838362) (lf 125905692565667) (lf 125905692565667)) (lf 44535120437257) (lf 12986944727638820388896) (lf 69826975227999))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 101553901283135817486237712) (lf 9150666052578913616040)) (node (node (lf 12013707411) (lf 3277145) (lf 12013707411) (lf 12013707411)) (lf 11584834534455200006170) (lf 15101272277) (lf 9298240007367613317292)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 1597507) (lf 139103322218715) (lf 1859763)) (node (node (lf 11745435815) (lf 11275477032) (lf 11745435815) (lf 11745435815)) (lf 1663051) (lf 6778806339) (lf 140204578693311))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (node (lf 132504104607919) (lf 138553095848026) (lf 132504104607919) (lf 132504104607919)) (lf 5704933395) (lf 131407546245291)) (node (node (lf 12147990677) (lf 3391845) (lf 12147990677) (lf 12147990677)) (lf 68723839311925) (lf 15101272265) (lf 16175194319)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 9298154428528259072156) (lf 8523833435)) (node (node (lf 1044931881915957384) (lf 15704662122) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1679437) (lf 59930162520101) (lf 141304224751857))) (node (node (node (lf 385041) (lf 3178809) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 139653681234026) (lf 1466515) (lf 1466515)) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 6107127827) (lf 3375473) (lf 6107127827) (lf 6107127827)) (lf 4362592287) (lf 122610379350219) (lf 13577312605488510795824)) (node (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (lf 8412634141899923931268) (lf 140202833862863) (lf 14020088513050138345532)) (node (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 14832738501) (lf 1062977070777794724) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (lf 14966972615) (lf 16712016073)) (node (node (lf 401425) (lf 3260747) (lf 401425) (lf 401425)) (lf 8120705077) (lf 122060287918278) (lf 139104396091621)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 141300197744829) (lf 53332555767885) (lf 974899)) (node (node (lf 125906229469349) (lf 15301927012) (lf 125906229469349) (lf 125906229469349)) (lf 12101460473106039095304) (lf 123710025212065) (lf 14093884496544902529118))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (lf 123709085573321) (lf 59930565173323)) (node (node (lf 29139004465171) (lf 3490139) (lf 29139004465171) (lf 29139004465171)) (lf 11585104750432842235930) (lf 15101272265) (lf 62129856929839)) (node (node (lf 12819112095) (lf 1106053) (lf 12819112095) (lf 12819112095)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 2039929)) (node (node (lf 1433767) (lf 12886089792) (lf 1433767) (lf 1433767)) (lf 58829979607107) (lf 13060772240729089523746) (lf 1153061709118423230))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7084346957107568115856) (lf 131956428636256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1745107) (lf 8781713157805590528170)) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115557138589) (lf 52233044189211) (lf 17114718443)) (node (node (lf 12953329821) (lf 15033171973) (lf 12953329821) (lf 12953329821)) (lf 97926090784102505085681668) (lf 69825498701915) (lf 1007707)) (node (node (lf 7181017131) (lf 16644186232) (lf 7181017131) (lf 7181017131)) (lf 5436448837) (lf 1603336999258325028) (lf 141304224686273))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (node (lf 3557072917) (lf 138555109113976) (lf 3557072917) (lf 3557072917)) (lf 12544200349672429731860) (lf 62129722662957)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 8523341871) (lf 9224371956933029675210) (lf 132507192107217)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 1630279) (lf 14967070879) (lf 139105067180253)) (node (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 1695823) (lf 16040927399) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 1712209) (lf 132506789388489)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (lf 171531867521064) (lf 14899888326) (lf 139104396091565)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 106115557105825) (lf 68725987057693) (lf 811091)) (node (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595147973) (lf 9445746397716005191888) (lf 14093884494345342271550))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353741) (lf 61030076801067)) (node (node (lf 10182836931262867980292) (lf 3342687) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362575917) (lf 1777865) (lf 69826438324271)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 15235326147) (lf 139103322218709) (lf 17181909208)) (node (node (lf 2751766537) (lf 14228267092) (lf 2751766537) (lf 2751766537)) (lf 129207314784459) (lf 15369789603) (lf 141304359002353))) (node (node (node (lf 1286277) (lf 3211569) (lf 1286277) (lf 1286277)) (node (lf 434227) (lf 128658162139236) (lf 434227) (lf 434227)) (lf 1794259) (lf 1941613)) (node (node (lf 14496825492) (lf 3457387) (lf 14496825492) (lf 14496825492)) (lf 139100905971885) (lf 52232909840411) (lf 140203773485231)) (node (node (lf 8265006124671624773776) (lf 15704342533) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111747289283) (lf 69825364451359) (lf 17114816747)) (node (node (lf 129204361732267) (lf 17046839422) (lf 129204361732267) (lf 129204361732267)) (lf 7315628109) (lf 130307766132933) (lf 141303956119745))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (lf 846776247694688404) (lf 121510330785989) (lf 68726792429613)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 17114341567) (lf 9224362949183415074970) (lf 132507057660081)) (node (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (lf 13490512067) (lf 1843297) (lf 139104127525053)) (node (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 6375989323) (lf 130857454813382) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 286727) (lf 286727)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 14027448523) (lf 16175145189)) (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (lf 103366241058964) (lf 990910679573217476) (lf 132507057873101)) (node (node (lf 4093911069) (lf 3424633) (lf 4093911069) (lf 4093911069)) (lf 1144019871287591070) (lf 68725987057755) (lf 8892402629997261095088)) (node (node (lf 99517145063587) (lf 14227767303) (lf 99517145063587) (lf 99517145063587)) (lf 1630403) (lf 12986944728738600517664) (lf 1139548160517701820))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 62128917192781) (lf 136905372803241)) (node (node (lf 5570207763) (lf 3473749) (lf 5570207763) (lf 5570207763)) (lf 4228276251) (lf 66526963769417) (lf 8855504637150434525356)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 9445602264933595480224) (lf 105181121517887267174711324) (lf 2056403)) (node (node (lf 11342766243) (lf 17046683655) (lf 11342766243) (lf 11342766243)) (lf 8560262138234951729288) (lf 9445746396616225063072) (lf 141304358756543))) (node (node (node (lf 7379454313395251101828) (lf 3309861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030849709) (lf 128657491050586) (lf 132503030849709) (lf 132503030849709)) (lf 1728595) (lf 109412288176132714901618730)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (lf 8389107765) (lf 136903762026697) (lf 132507192090831)) (node (node (lf 10625612834976808796176) (lf 12885426181) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 46734143692867) (lf 139103053717661) (lf 8389615707)) (node (node (lf 1044931881915957412) (lf 15301640209) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1053955576194228418) (lf 15772442787) (lf 141304358904033))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 12148170915) (lf 131957099724906) (lf 12148170915) (lf 12148170915)) (lf 1744981) (lf 68726792478821)) (node (node (lf 1946378259) (lf 3285391) (lf 1946378259) (lf 1946378259)) (lf 1135012671898615964) (lf 104576584816600607743361050) (lf 62129856946257)) (node (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (lf 125908377215173) (lf 15101321423) (lf 1711436586065690716)) (node (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 14027432133) (lf 1062977070778040484) (lf 9482770506746634698944)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893198023) (lf 16712081641)) (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (lf 1556646) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11806208975238779502624) (lf 51133398294557) (lf 1007735)) (node (node (lf 125906229436579) (lf 15033171975) (lf 125906229436579) (lf 125906229436579)) (lf 48933703852041) (lf 123710025212121) (lf 69826975227967))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 114912858317001) (lf 1925227)) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (lf 11585104751533025017898) (lf 14564368585) (lf 1957999)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 5033730115) (lf 123709890977949) (lf 1728691)) (node (node (lf 1384615) (lf 12080021521) (lf 1384615) (lf 1384615)) (lf 58829040083011) (lf 6778806307) (lf 140203773386943))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 106114751766697) (lf 139652607492186) (lf 106114751766697) (lf 106114751766697)) (lf 6107586627) (lf 138004616011947)) (node (node (lf 14295474325) (lf 3424613) (lf 14295474325) (lf 14295474325)) (lf 68723570810925) (lf 16711950553) (lf 16175194287)) (node (node (lf 12953329823) (lf 14228168788) (lf 12953329823) (lf 12953329823)) (lf 55530505183301) (lf 9298167940976408625308) (lf 1040507)) (node (node (lf 1044931881915941000) (lf 16107044881) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5436448843) (lf 59930162274341) (lf 141304224751841))) (node (node (node (lf 647185) (lf 3277113) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523358271) (lf 138003676373211) (lf 1657386792661942320)) (node (node (lf 15235113123) (lf 17046741118) (lf 15235113123) (lf 15235113123)) (lf 8412670170696942895236) (lf 140202833862815) (lf 1711436585126035516)) (node (node (lf 4094042157) (lf 131952670539816) (lf 4094042157) (lf 4094042157)) (lf 15906480325) (lf 15638225095) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (lf 16040714439) (lf 16712016041)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (lf 8120606761) (lf 14899937490) (lf 132507057823949)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 106115691323553) (lf 68725987057749) (lf 1007715)) (node (node (lf 125906229502117) (lf 15704342535) (lf 125906229502117) (lf 125906229502117)) (lf 12101460473106039078920) (lf 123710025113761) (lf 14093884496544902529086))) (node (node (node (lf 319495) (lf 3490077) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 125358553464916) (lf 35737416622121) (lf 35737416622121)) (lf 132505178595529) (lf 59930565173291)) (node (node (lf 46731190509587) (lf 3277149) (lf 46731190509587) (lf 46731190509587)) (lf 11585104751532353863706) (lf 16711950553) (lf 69826572574799)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 13356277955) (lf 139103053766861) (lf 206716307161176)) (node (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 12175256455500821782594) (lf 1876195) (lf 1153061708313116862))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (node (lf 8855234388183685070992) (lf 136354475212896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698586323) (lf 9224444023324234301610)) (node (node (lf 14563942549) (lf 3359083) (lf 14563942549) (lf 14563942549)) (lf 139101174472885) (lf 51133398278171) (lf 16040943823)) (node (node (lf 15100813469) (lf 15033475168) (lf 15100813469) (lf 15100813469)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 17114833147)) (node (node (lf 7181033515) (lf 16912449553) (lf 7181033515) (lf 7181033515)) (lf 7315529805) (lf 13134568224772871192612) (lf 141304224555201))) (node (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (node (lf 11363464594523139899412) (lf 139654620758136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12544182333624451366932) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 3506545) (lf 120407194820755) (lf 120407194820755)) (lf 8523341855) (lf 8191345281055680184474) (lf 141303419363561)) (node (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 43435608825923) (lf 17114587343) (lf 139105067180221)) (node (node (lf 7315365933) (lf 105565196386356) (lf 7315365933) (lf 7315365933)) (lf 5436465227) (lf 15637995687) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 62127843434569) (lf 132506789388457)) (node (node (lf 1712273) (lf 3227987) (lf 1712273) (lf 1712273)) (lf 4228358187) (lf 1777753) (lf 139104127590605)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 141300197728433) (lf 68725718556749) (lf 811059)) (node (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 119311039013061) (lf 8302034753247350751392) (lf 115457101795695841518534718))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 138552693194836) (lf 62126769446957) (lf 62126769446957)) (lf 132506252353737) (lf 109412288176133265261609034)) (node (node (lf 10182981046450943836164) (lf 3375457) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362575901) (lf 2040025) (lf 13503521126143666798638)) (node (node (lf 999903581619609754) (lf 11274616837) (lf 999903581619609754) (lf 999903581619609754)) (lf 13624729795) (lf 123709890928797) (lf 16712007896)) (node (node (lf 3288670217) (lf 14630469649) (lf 3288670217) (lf 3288670217)) (lf 129206509461699) (lf 1925347) (lf 141304359002337))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (lf 1728707) (lf 62129722712165)) (node (node (lf 14496727176) (lf 3178861) (lf 14496727176) (lf 14496727176)) (lf 139100905971869) (lf 50033349713947) (lf 17114718415)) (node (node (lf 2885984291) (lf 15704563818) (lf 2885984291) (lf 2885984291)) (lf 125907840311491) (lf 12913153249393756454942) (lf 17114816731)) (node (node (lf 129204227498147) (lf 98967321215016) (lf 129204227498147) (lf 129204227498147)) (lf 14027432139) (lf 130307766132901) (lf 141303419248833))) (node (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (lf 103366241173668) (lf 121510330785941) (lf 110016382146554406048989228)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 140200686117039) (lf 9224371956382669815962) (lf 141303419314353)) (node (node (lf 55528894308389) (lf 12885426183) (lf 55528894308389) (lf 55528894308389)) (lf 13893181639) (lf 53332690051153) (lf 1153060609606910172)) (node (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 7449731147) (lf 130857454813350) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 14027448519) (lf 16712016101)) (node (node (lf 1695903) (lf 3162439) (lf 1695903) (lf 1695903)) (lf 12752142502) (lf 990910679573217428) (lf 132507057873069)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 1581121) (lf 53332555816989) (lf 9445818464107209818288)) (node (node (lf 125905424130211) (lf 14228185172) (lf 125905424130211) (lf 125905424130211)) (lf 1695943) (lf 12986944728738600452128) (lf 1153060608667254972))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (lf 62128917192777) (lf 132506789159081)) (node (node (lf 5570256915) (lf 3490133) (lf 5570256915) (lf 5570256915)) (lf 4228210715) (lf 1549304248486494280) (lf 9298240007368015970476)) (node (node (lf 4228128799) (lf 3441023) (lf 4228128799) (lf 4228128799)) (lf 1153027620231053472) (lf 123709890978005) (lf 2056371)) (node (node (lf 11342766243) (lf 17046757502) (lf 11342766243) (lf 11342766243)) (lf 8560262142083443769480) (lf 1859683) (lf 140204578824415))) (node (node (node (lf 237585) (lf 3326245) (lf 237585) (lf 237585)) (node (lf 106114751783081) (lf 131956025983066) (lf 106114751783081) (lf 106114751783081)) (lf 6107603027) (lf 138004750246123)) (node (node (lf 117108525670547) (lf 3195235) (lf 117108525670547) (lf 117108525670547)) (lf 8389107757) (lf 14564368585) (lf 132507192090799)) (node (node (lf 10625756950164884652048) (lf 12885991488) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55530236715075) (lf 8265136760400524181660) (lf 1024123)) (node (node (lf 8560081976655523119240) (lf 15302008932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053962173398221003) (lf 1876069) (lf 141304358904001))) (node (node (node (lf 918828892453732484) (lf 3506485) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12148170899) (lf 136355146301546) (lf 12148170899) (lf 12148170899)) (lf 48933972369477) (lf 59930565189709)) (node (node (lf 6107144219) (lf 3309935) (lf 6107144219) (lf 6107144219)) (lf 1135011022027194524) (lf 104576584825607806998102042) (lf 1657386792662171728)) (node (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 125908377247941) (lf 17114603743) (lf 1711436586065690684)) (node (node (lf 3020251173) (lf 123156577386536) (lf 3020251173) (lf 3020251173)) (lf 14832771277) (lf 1044961022799544484) (lf 9482770504547611443392)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 14966972619) (lf 16175145161)) (node (node (lf 139273) (lf 3490121) (lf 139273) (lf 139273)) (lf 12752142502) (lf 14564352199) (lf 139104127639757)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 106115691421873) (lf 68725718605901) (lf 974947)) (node (node (lf 99517413531813) (lf 15033491552) (lf 99517413531813) (lf 99517413531813)) (lf 12101460473106039095364) (lf 123710025212113) (lf 69826975096895))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123709085573325) (lf 61030211084363)) (node (node (lf 945853788618653843) (lf 3391835) (lf 945853788618653843) (lf 945853788618653843)) (lf 11585104751533025017882) (lf 16711885013) (lf 69826572574827)) (node (node (lf 6375858207) (lf 57349) (lf 6375858207) (lf 6375858207)) (lf 6644342851) (lf 121510733455565) (lf 137454121795762)) (node (node (lf 11745419427) (lf 12080783412) (lf 11745419427) (lf 11745419427)) (lf 58829979623499) (lf 7181459523) (lf 1153061709118554334))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 132504104607917) (lf 125359358771296) (lf 132504104607917) (lf 132504104607917)) (lf 6107586579) (lf 9224444023324234498250)) (node (node (lf 14295670933) (lf 3457381) (lf 14295670933) (lf 14295670933)) (lf 68723570810909) (lf 16711885001) (lf 140203907735759)) (node (node (lf 15100813471) (lf 14630469637) (lf 15100813471) (lf 15100813471)) (lf 55531042054213) (lf 1826911) (lf 8255266907)) (node (node (lf 1400875) (lf 16107315312) (lf 1400875) (lf 1400875)) (lf 5167996997) (lf 1603340847750594628) (lf 141304224751809))) (node (node (node (lf 253959) (lf 3326265) (lf 253959) (lf 253959)) (node (lf 33538661834773) (lf 138554572243056) (lf 33538661834773) (lf 33538661834773)) (lf 46734814781461) (lf 68727060930661)) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956079) (lf 121510733439179) (lf 1657386792527724592)) (node (node (lf 8338730055520019054755) (lf 139271) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8412670172895966150788) (lf 14967070927) (lf 141304224768221)) (node (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 15906611405) (lf 15638225063) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 131954281152576) (lf 7449468971) (lf 7449468971)) (lf 16040845519) (lf 15638012073)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (lf 8120705065) (lf 14497235142) (lf 132507057823917)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 141300197744817) (lf 53332555767837) (lf 1007699)) (node (node (lf 6641602578041397330052) (lf 15704580202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455614661) (lf 123709890896033) (lf 14093884496544902398014))) (node (node (node (lf 581639) (lf 3522845) (lf 581639) (lf 581639)) (node (lf 62125695688745) (lf 128657088397396) (lf 62125695688745) (lf 62125695688745)) (lf 132506252353743) (lf 59930564976683)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 1843417) (lf 69826572574767)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 13624713411) (lf 139103053766813) (lf 140754200363224)) (node (node (lf 3288670245) (lf 13422960712) (lf 3288670245) (lf 3288670245)) (lf 12175328513094859710530) (lf 15772459235) (lf 1148555359906676926))) (node (node (node (lf 1417361) (lf 3309867) (lf 1417361) (lf 1417361)) (node (lf 8855301943827497320592) (lf 138553498501216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14295916739) (lf 9224435015574619766954)) (node (node (lf 10738630792) (lf 3391851) (lf 10738630792) (lf 10738630792)) (lf 139101174472877) (lf 51133398212635) (lf 16040943791)) (node (node (lf 123708011454621) (lf 15301640197) (lf 123708011454621) (lf 123708011454621)) (lf 117111478853827) (lf 69825498701855) (lf 16980599019)) (node (node (lf 7181000739) (lf 16912621692) (lf 7181000739) (lf 7181000739)) (lf 6241755205) (lf 1603340847750348836) (lf 141303956250849))) (node (node (node (lf 9961593105864873607174) (lf 3506491) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 103915996995749) (lf 139654889193596) (lf 103915996995749) (lf 103915996995749)) (lf 12544200348022960848916) (lf 68727060930605)) (node (node (lf 86871888846994) (lf 3359091) (lf 86871888846994) (lf 86871888846994)) (lf 12953575599) (lf 9224371956933029675162) (lf 141303419363537)) (node (node (lf 55528894275619) (lf 11275395112) (lf 55528894275619) (lf 55528894275619)) (lf 1468216364241534982) (lf 17114587295) (lf 139105067049149)) (node (node (lf 90673421238059478307651620) (lf 109963242962996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6376005711) (lf 15235342503) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 62128917192783) (lf 136904835899593)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (lf 4094058523) (lf 53332287332425) (lf 139104127590573)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 869299194305052832) (lf 68725718556701) (lf 679987)) (node (node (lf 1324083581899038726) (lf 16644104312) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 128107132035269) (lf 9445746397716005191840) (lf 141304358985919))) (node (node (node (lf 9740061023700435124228) (lf 3391779) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (lf 8265082710607389065360) (lf 109412288176133265261609002)) (node (node (lf 10537312403) (lf 3408225) (lf 10537312403) (lf 10537312403)) (lf 8389140541) (lf 123709622493385) (lf 13503584176538449985582)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 15235342531) (lf 139103322218701) (lf 2056315)) (node (node (lf 10920688686960707141640) (lf 14630920282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 129207314800843) (lf 1859779) (lf 141304359002305))) (node (node (node (lf 1679493) (lf 3326257) (lf 1679493) (lf 1679493)) (node (lf 417827) (lf 136354743648356) (lf 417827) (lf 417827)) (lf 1728659) (lf 68727060930667)) (node (node (lf 14496825480) (lf 3195245) (lf 14496825480) (lf 14496825480)) (lf 864795044384964764) (lf 104576584825608357357961290) (lf 17114718383)) (node (node (lf 6644080675) (lf 16107044869) (lf 6644080675) (lf 6644080675)) (lf 125908377182403) (lf 15101321435) (lf 16846250203)) (node (node (lf 129204361715875) (lf 105564391079976) (lf 129204361715875) (lf 129204361715875)) (lf 13758980293) (lf 128108474179749) (lf 9482770506747171700960))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (lf 103366241173652) (lf 121510599237829) (lf 110016824881924623227781164)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 140200686117023) (lf 1810525) (lf 132506789224625)) (node (node (lf 55528894341157) (lf 12886007872) (lf 55528894341157) (lf 55528894341157)) (lf 13893181639) (lf 53332690018385) (lf 1153060609606910140)) (node (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 6375989319) (lf 127558517047462) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 14966989007) (lf 15638241481)) (node (node (lf 1695919) (lf 3408201) (lf 1695919) (lf 1695919)) (lf 1556658) (lf 972894631594852500) (lf 139104127639781)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 35738356162593) (lf 51133398294605) (lf 9445818464106941382832)) (node (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 1646665) (lf 12986944728738332016672) (lf 2089087))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 101553310987325458780586000) (lf 136904835670185)) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (lf 3422904347) (lf 1549304248956297288) (lf 9298226494919463764140)) (node (node (lf 6375612447) (lf 3473791) (lf 6375612447) (lf 6375612447)) (lf 1153027620096835744) (lf 123709890977997) (lf 1859795)) (node (node (lf 11745435815) (lf 11274616849) (lf 11745435815) (lf 11745435815)) (lf 8560262142083443753096) (lf 7181475939) (lf 140204578824383))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 132503030849705) (lf 136354072559706) (lf 132503030849705) (lf 132503030849705)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (lf 8389107741) (lf 16711885013) (lf 17114734831)) (node (node (lf 106113677910173) (lf 13422862408) (lf 106113677910173) (lf 106113677910173)) (lf 55531042021443) (lf 9298167940976811278492) (lf 8523833451)) (node (node (lf 1044928033423917192) (lf 15704342545) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1053962173398212802) (lf 59930162520133) (lf 141304358772929))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 138554169589866) (lf 1466531) (lf 1466531)) (lf 48933972369429) (lf 59930565189677)) (node (node (lf 6107160603) (lf 3342703) (lf 6107160603) (lf 6107160603)) (lf 1564735) (lf 122610379350227) (lf 1657386792662171696)) (node (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (lf 7822338331541218279556) (lf 15101321375) (lf 1711436586065559612)) (node (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 15906513101) (lf 1062975421309026468) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (lf 16040714443) (lf 16175145129)) (node (node (lf 270353) (lf 3195211) (lf 270353) (lf 270353)) (lf 4362510377) (lf 14967054535) (lf 139104127639725)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 106115691421857) (lf 68725718605853) (lf 974931)) (node (node (lf 125905692598437) (lf 15301640199) (lf 125905692598437) (lf 125905692598437)) (lf 12101460469257547055112) (lf 141302345490653) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 132505178595533) (lf 61030211084331)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 11585104751533024952346) (lf 1777877) (lf 62129856929871)) (node (node (lf 10805829787) (lf 1089543) (lf 10805829787) (lf 10805829787)) (lf 6644392003) (lf 139103053766869) (lf 8523817079)) (node (node (lf 1368227) (lf 12885426193) (lf 1368227) (lf 1368227)) (lf 58829979639883) (lf 7181459491) (lf 1153061709118554302))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (node (lf 132504104607913) (lf 128657893703776) (lf 132504104607913) (lf 132504104607913)) (lf 12470404363979179180050) (lf 9224444023324234498218)) (node (node (lf 117110136348821) (lf 3506533) (lf 117110136348821) (lf 117110136348821)) (lf 106115557138605) (lf 1794139) (lf 140203907735727)) (node (node (lf 123708011454623) (lf 14630821978) (lf 123708011454623) (lf 123708011454623)) (lf 55531042086981) (lf 53332690034767) (lf 1007723)) (node (node (lf 3020251171) (lf 16643981329) (lf 3020251171) (lf 3020251171)) (lf 7315497035) (lf 1603340847750594596) (lf 141304224686305))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (node (lf 4094074917) (lf 139654083887216) (lf 4094074917) (lf 4094074917)) (lf 12544200349672429731908) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 3457393) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956063) (lf 138003676356763) (lf 141303419363565)) (node (node (lf 1351717) (lf 1187847) (lf 1351717) (lf 1351717)) (lf 8412670172896167501956) (lf 17114587355) (lf 141304224768189)) (node (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 8707854109071898132676) (lf 16040927431) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (lf 171531867422760) (lf 14899937478) (lf 139104396091597)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 141300197744801) (lf 68725987057741) (lf 1007667)) (node (node (lf 8412490009117514285188) (lf 16107044871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119310502125765) (lf 141302345441489) (lf 14093884496544365527102))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (lf 132505178579145) (lf 61030076801099)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 4362575925) (lf 16711885001) (lf 69826438324303)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 14161584323) (lf 123709890928845) (lf 17181909224)) (node (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 129206509478091) (lf 15369789635) (lf 141304359002361))) (node (node (node (lf 1679505) (lf 3522861) (lf 1679505) (lf 1679505)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 9224444022773874507946)) (node (node (lf 118757994430600) (lf 3441003) (lf 118757994430600) (lf 118757994430600)) (lf 139101174472861) (lf 52232909905995) (lf 140203773485263)) (node (node (lf 15101075617) (lf 15301910628) (lf 15101075617) (lf 15101075617)) (lf 125907571876035) (lf 69825364451407) (lf 16980599003)) (node (node (lf 10994736874783114616866) (lf 17046683665) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7315497029) (lf 128108474425541) (lf 141303956250817))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (lf 103915996881045) (lf 12544200349672429617172) (lf 68726792429645)) (node (node (lf 119857371906203) (lf 3391859) (lf 119857371906203) (lf 119857371906203)) (lf 12953575583) (lf 9224371956933029609626) (lf 141303419347177)) (node (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 13490512067) (lf 9371954918371161129118) (lf 141304224653533)) (node (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 7449747535) (lf 16040648871) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (lf 4093992987) (lf 66526963769429) (lf 9298240007368016167116)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231151792) (lf 105180088500219139439820828) (lf 13651140118577370775602)) (node (node (lf 1324083581831888902) (lf 16912449543) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 128107668906181) (lf 9445746397716005126304) (lf 141304358887647))) (node (node (node (lf 9740205138888510980100) (lf 3178789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8855378520966094717072) (lf 109411845445267746617638954)) (node (node (lf 12147925139) (lf 3440993) (lf 12147925139) (lf 12147925139)) (lf 4094074925) (lf 136904298930389) (lf 16175194347)) (node (node (lf 53330676293663) (lf 12080021509) (lf 53330676293663) (lf 53330676293663)) (lf 8338874188302428700867) (lf 139103322218653) (lf 8523849851)) (node (node (lf 97318121824421) (lf 15033171985) (lf 97318121824421) (lf 97318121824421)) (lf 129207314768067) (lf 1859747) (lf 141304358969569))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 417811) (lf 138553766936676) (lf 417811) (lf 417811)) (lf 14698569923) (lf 62129722712141)) (node (node (lf 118757994430600) (lf 3342701) (lf 118757994430600) (lf 118757994430600)) (lf 1135012671898681516) (lf 104576584825608357357961242) (lf 9372026984762365821102)) (node (node (lf 6644129827) (lf 16107217008) (lf 6644129827) (lf 6644129827)) (lf 117111747322053) (lf 123710025195727) (lf 1144052860663447770)) (node (node (lf 95669055742114) (lf 109962437656616) (lf 95669055742114) (lf 95669055742114)) (lf 14832738507) (lf 130307497435301) (lf 9482770506747171700928))) (node (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (lf 99517749035156) (lf 119311307415701) (lf 132507057873125)) (node (node (lf 6241361947) (lf 3375481) (lf 6241361947) (lf 6241361947)) (lf 17114325167) (lf 53332555817045) (lf 9445818464107210014928)) (node (node (lf 88253503491431971867082756) (lf 13422362631) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1646791) (lf 53332689952801) (lf 1153060609606779068)) (node (node (lf 11879686309) (lf 128654940913716) (lf 11879686309) (lf 11879686309)) (lf 7449731143) (lf 130857454583974) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2476798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b604b809501b92cfe59f8902985708f43734c29869a11ba613c099012a2f025ebc6ad0f212d9e2d3865b0d5a2d9c2e748cd8cc62f5c3e489d48ff712ec4e889c9181212bc4dc80af0b4e126c25c89b5069a2b0446488cd0fee1fec48088a308e63096387873298470ad43c14b8b9716173a610cb9313a1307e3908c1d835e180260dc1af0bf9306648f8801182f231c2e74c158b4e173a609c757137a0bac57f487b8ea61ee43bd47ff8ffe21ea604cc0909762742540ca8111953046130827a981f10943724c0d884a1bb2604c49b0b961fdc4808c09136205bc605c29517d226a2604c16f17d226a40bd8733135a1cbc603cb5113b12fa604c809517d1301627e848898070d2c2e64c01876213925ffc7cf0f092ff63a086630ec9172e2e589a902e605e4464889f093627244b78935011612e425784b5136a26e44e0834d17ea2fe4057847708e614545fdc44708922a5a5fcc097012a03525fbc26304ca007a5fac5a70cca0d3c2e64bf38c161f2439b4bf1815e09fa5ebc09b0132196432d8bd697df1edc3bd4beb896e12b44da834d1371172e464816f1392026404a85cb17d6072a5f6c5a70cb617325f5c5a70c1e173432d89cc8b97172c4e44be9835607023f6c90f0fd9172e2e588c902de169c04c8095039618544da8bdb095e26e240bc81700e92f9e04c809705222f4c4d84be58cb62f6a5f1c80900a12a0e541890297c30b0c3b34bdf85f22f760d5828497b70d342e64bd985861d923f4c7eb0fd12f565ea890897af1c244e64bd58ffa11c25e9c2f906492f461648766979f180c4e24bcd8b9a2a0c46548e580ea1aec40e88b711c92f2e0e881d509be137407280e907620eb454b4bc985d61e5a170c33507ba0db216fc2e100be0b7a5e3c45309e92c563e88bc5114a1a5c58a4bc58efe1df42a18b34978709cc15a8326978306ac0e448a585ae22925dfc3e707c617825dec45908a215225ddc6cb035a17ea5dacbb5177314f434d877a976b2c6c5da4bb782aa14fc2ce4bb58ef61df429f88a497672aa41e04b7d870a2df25d8c3ed00ca14fc3534baf87d20d9a5d6c45b162d2eae1f4836c97531b2c3834ba3973e1a6c34e8ba2974f16cc2f24ba5973e1a6434b8ba3953a01945d0c2d70efd2e7e3bd877d05aa2a725cec7530eae29cc2a88a46953b14d454e4b9b85f61b3c3d94b9985f21d4c3d84b9785a609f25cac37d0bf12e4e3978732960712bc5814b918c1a17ea5c7c60f0e112e36127831e97172a943994b8983460a225c3c72b050d2e164808732970724945968732911723c44454b818ac62dfe1bd849696fb1b242fc4b7b835e0a222fac4990bea1cb25bccaeb12012dde102806496eb066c2fd4b738b7617e25b8c4bb0e712dbe572891096db12ec39d4b618b6a1cb259dc3f51675207e013802316c11fd603a87f5103d2dae16182ac96d310942c34b6796ae1e4259cc45916712d962df872c96c7227c48a88bc96c3144c23b4b5f8eba1cb25aec69300c92d6e169877e909b1ffc4264b598cfe1c0a425c90510952d5e57288c696ab184c39d4b5386c6178259ac69716692d4617c8afc969f2a044504b4d835617ea5a5c5730db61eb25a4c37f0bf12d1e0d58ac6968b1e445a1cae511752d061138088967f1fe445f4b3d8c161cd259dc3f70f21218648a8860967315742494b37922a232259ac69900c92cce1bf84949663184439a4b2f86fe125a596c7f9120520ae486882a96571e54200879296531c8c249482d921e20b2593c24f06492c962af83bd09ed2c8e13b85e696430d940324b1f857a1d9a58ec55d09e92c6e34e806496331b1c3d74b178706126258ac5410ef52c4e4808b11922a244a587c5b30c0a17e2586c4b30fb21cd2585c4ad0e752c262568738960f12b4582c6050e752c0e228849496031d5c27a4aff8aa21e5257ec261050d2bee17c828a95f31144254856509252bde2b8849895eb093c1934af3877e13ea433c7ff10cd2bc63488708914b0b5403247fd8ffa2292577c7cb0e712bb646688f111452bae48a889e95d311441b1853909052b9e47f8ae59242247a571c903120a23b2570c56f09312b7e281876695bb222c478890695b709a4133801e909323f4424486f900221ba56cc7bd0ef52b5e1bf8aca95ab12b4569c6050e6922363fe888c95a31a1c3aa877c959f0dfc2fe4acd86c6179a565c45109561252564c2d3064d2b1e13082888fab1f5439a4ac585a61df2561c3e900c92b061a685d08f7f1efc265c4cb0e712afe1b2847f05020b4455ec2cf00c92aa61ef8aa8957711442568492957317942f183eb0d2a019255bc5e50bc60fac1b34aab88262aaa55ac6dd08260222559c5a70cb618f2558c6bf0cad2abe3978792955b2444469c92111a52aae115808895530f843bd4aa78b721cb2552c8c9122a2402543ca8700152a8e057847095431fec4664a9f8b761cb254ec53300c92a6e327865704120f840324817902e202e02887ef8fde202a3f4c7e900152a662e083bf0ca92a5e00580510fd224344044a9580ea109c40a890d11292a4e347868d00c92a463948a7a951f19b4546c2c90ec92a2e1bf849095130d345104a8780ea1fb44878816950b205c03a4a838ec62a063fc891694ff0ce419a864c94fb06942fe4a7b835617f253cc0f5001a019253bc02b014e043c07a807700c9) (ReplayFast.packedGroup 6 0x2f225ddc267197d2ede3ac8c7497371f145cd4ab58b7e2eea558c7d3176d109e01d8ab4847f16ec5584143811e050a0a2c08f028902ee01180ba833b024411f417f804a05fa0c0c025030100ce019819c833f00cc0cf4375806a0dd21a9c02706a50d460138350807f024c2134021804200fa01ec021007910a604984288173008c05c4d098eb22a7a546c73f1519341e39f8aae9873187461c4ca581363292682c4bb18592d663018b58975f00bc5d74d038c26309a5d5c02f17550dae017836a808700dc021443d813610f2220c09b088110fe04d843e81a300ac06842538132094a128c09904a12aae01d8aaa86cf00bc1b34255813209520acc09702b12a663ae8a9886db00bc1b64369805e0da21b7c02f06dd06660168198832f00b40cb4195805a065266dc02b19b5325e1ee8c9685c300bc1704d018082037267fc3bd09e133f61c2860099f7247c3c94cf9882a101c3834cf78e0210243844cf5877a16ec369864c99e716ec30048f188b2124246cc8f111b133c602080de8c9319242f14863920a218a46ac91511a933be086832099db10e42cf46838d061a140324417870a105a40ac81500e933ae2b287b099d31464166876699cf15543ca481180a222dc4084ce58e321732671c74119c319743b24cdf8a0628ba663ccc70dc933760aa832290b31cfc3b247ed8fda002a3f7c23f00a21fbc42c4881921e220266dc0a7021e034266cc6ab06e217e266bc91f0dcd33563a185030ec5334e391849098e315446384cd18a9a1e42667c56f0f69333622c872c99970ad43b24cc98dce331e3b28cc5962223aa5aec3610bc11a8634a8b5c8d3f1a7c03186a099871c8c08d87830efe1bdc65e4885921a2212660c75d0c9d32fe0d7828c997b018402f86a29977114c297877f178e32e6278820902222aa40324cb782722aea65ac917117e14643b381030b05306e2df8c1a9967150c2a08064996314f429f8064995f018403182dc995b04e41814cab85ee0a1a654c2bd14252ade55b8ca7805e1792652c3e7087923de47b871e99470d3450f4b4180722d02650c02b005e121a64fc49d088a30a264ec451095a121264dc99d0111326608884f8902b243440a4c97866a0f0a64ac02b005e1222470c90d11c12bb62378aed0ba1324e3a086630ec5324639f8762991f08f43764b598136026435f8b58991b19b41a68b4f8ec62d3c23748a1920a2282465c9051195244e48a891317c1322e3ae89c8911324144444c4b8956312a644c261190f033413e4c798136026432c87050e121afc30189c90cc627122facc79095e17d2640c7470f2517d66268c810eae11640b5807b00ae12641c18adb0bea1cb427d85bb07852b6e49c897115b517d622c8c850bea0a22642c07700a6320e13480f4990331e4029805718ff12d42a54c7d8b6631ee130872c98f305ac6268c7788b2124a5fbc93912e22fdc3964c758da21eb2639c7b90d8e31aa638c7490e662b9c3c84c4d989a30b2637c901122a244c58f4c6d85ce0a12578c6ad15e22f5a635c7530f5931a649386eb11df23c44774c6783be1952632c4a118c71ccc5bc846e98c30a544d44c5f8d22026c04c87c90c2e1c2262ec4510921313625a8c4c98b716cc0c886090bc93166175879298af196c60a4c558c12178240cc81900e92a0e541873298a73124628cb130e65313e30185e0989b014c02b84af0a892e663de8b989183230c4604c4b88a22a2a624c7410cba1d8a623caad0c793116589876a987f1f0404c809717a530c63a28766985f0ad43b34be18e8a2f8258fc745163d2fae58489d095e31b9448fc91f124223a2481c0cd01bd23264648732919b2dbc3b348c9893630b244fc3830929202656b89b4900312b461647f9962222f23fbc099012e1ef45e947eb894630f4379c425094616022e9c5b30e5905ae0b585cb895e30b22c5c4ad167905ae02b805302d615942b7854482d730c44dc854d00ae014c2c589c10a8a13a42758c2f139a172c340809b013205ac35f870482d7174c340807900aa1bcc329864d02d6077a2e9c6bf1001172e4ec85d30b9627222e9c72f17e627422e5c9d90e8e13f44b789350116172c3c887950d56085c35b85d313a2127c61d890112061fdc3fc889f119222fc2c1812500ea20543f588091002180c30689c5136a169c5fa834d15822f6c23b81f102020142400c09b01321c1c3bb87028ba7026c04c87c90c161c1a2e5c09b0132247c49188010fee231c47f8c3b13a21f242e589c50c2e2bc22e5c60b0b4e18ac46687350b962fac2e94c3b893e1cca617c9d91862162c4e0805700a6151422c84e909d613f42a689b9185e26d461d89d10e5e127c39988ff1002247c5eb8c3f1391310e3a5879097af1d1c5eb4c3f93b2153403c80550b761cb413381df0e96195c3558790985f127461b88bb117a20043fb891f113e232461f8c2f13a130fe3978c3e985f310c4e487470d5a1e44387846f06820d344e285b30c0a1cb46138ba704c230ba621c74b188627141a6846f0e1e1c643c885cd0d56196461a4c4380f2015434385b50caa1cb4620c26703bd30fe24f8c37187b2cfc3994c3b813602541bf8611096e0e9261cc4b70e7530de24e84250b0130d62dd864c8b17162c6164ac98132025c5644c3385d61e52618c05700a6152c2ae8548985f015449c81670329)) (q (ReplayFast.packedGroup 6 0x364e5038d851af32c245394ca795aa329c6bc4d918526294a6c4c451095e124a653cca715aa36242a889e313f2363e1498a469b132b546c44d8d8b5a112c43b4d8b82861622653cad5194e36265398a071b0b0a4c4f84d7b895e120a653cad5194e35e64f28a531aeb0a4c4fd4ca795aa329c5028d6b93de358e1498a70994f329c50189f91ac635a62518ad713e9358e6b48d34883f107c2c04ca7994e0a446be4ca79af635346538d63124e24a447788c115ae16cc228849b19422e946bc89d11452285c6ad8d8914d61ab421286e50cb217841b288a50f0a13f42408585027a035a6b1c5b30f22358c35584a3169226d45048d6b1b122f5c5134ca79af63614492892712522cb447788c115ae16cc653873313a228a450b8d5b1b1229ac35684250dca160432c84fd1aea17826c4c5b3194e1a445be85e11afe0d9438488a5049a32cc3c24d859af635343c886ab0b6617e465385fb070636126c3c5e50bc2081c0ca4d858b6635343c886ab0f2a0b9c0d789791b0709a41434d818d221bfa6bfcbbf087935f614789ec9ad735ac5044d7b895e11443038ba50926125406e8411026615da6bcc2931a5535de6ad8a169aeb1e141b288a49ae71c941434d718eaa1a1c6b88cb30ef535c634e85b50eaa1df410281fb0bce193c32a835d081e2eca5b1cb6308dd35b62da87550d0e19343bd877d155235b26b7c873115e2f2c1554d6d823a15126b5ca25128e26d46a94d69935a25046a989ff1ad228043568c709ad325044d68d5313fe35a43488b150e42178c2f08365114a1e146388cb30d5607fc3804d6998e21ab43018a009acf08f46064d6588aa0d7419f4d638f221aac50b8d5b17ae29ac34886030b66178437f85f906c60d946b0c4050879357e11a86ea9abb0bcc17888169ab7258c4e88d5314c935660748a969aaf10941c84d558126023c2c34d538eaa352c2a185411aa32a4c452877c937b26f400b8013002a22426a7c83d11a62f2c31e4d4d8e961d445254d4b8eaa1dec3bf82d715253526554833f07d60fa43bd4d4782861fcc41d488f82860ed4447883a9a8b14446a1c34f08dd34e62d48d389a8320dc0a14d3f888a13fc2c085831676203c41d814301f6040426f8471114222ba69ec9731276269c397879505e60bc43998d3b89fe24044848aeb10e221dc460847109be13742d485ab0b02027c1f98a869a7316ac5434d3790fa0ed269acd35052a0a444ed4d3593ba0a4c4f94b9d973a294a0ecc1d90ca534ce5298503148d34c62b98575002d34be203841107490cf668e833d0929108e211841d102d2c4e5898bfc9a5b033c168827c9a57279425189de9a53295c2818a4a9a4f0d942f34d25835a1802691c087081a07f632b81fd03bd348630685f89a3f1044206833e9a3b00ec24a4d179a2e346e534866314c1346609b80f49a2f29a46898a609a2b1fec4e24d138b4e173253bca7714c6198c52d4ca7805a329a688c02d005609fa687c5c31a1b098c3964d0b88aa17043964cc38b7a17e25dac27d0506098c0cb4ba5812a010a53bc65d0cda29624d2c4530b6a0d741df84890c9a07f427c868914ed26564c689950cda26865268503148126463a289910ec52676243811b0905266613284570e5926564c689918eca0b0c4fd850313f125d6129820303ee193a1acc33506b225d24c6c74517c21d8c33689fc931300e4145498589f225d44c0c06101e925f6016802b050525e601d80390c0125d632681fd0d5123f60b288fc92e309fc13e8205032d256e22983bf077213a41b484829263130c490c6110e75245613382691161243e1df833e921b130c482c61d0e7507f632681fd0cad23f60fc819491f71f4c5da48f98eae2e9200fc95f003d23de4a588f691eb251447a48e392ce238a46ec95311b923164b188c4918725ac46148b792b622da458c947116122b64a088ac9157255c455489b927a226a448c94f1121022649c808890f324e443c4037805200da021c029008500860468020807b023401e40218062008201ec031007902264988088802f005c0444015802a0222009c0130111007e4cc801e91ef261400f48f592fa007a471c9a1003d23764c6801e918b267400f48c3934a007a45bc995003d22c64c0801e915b25e400f48ab9322007a44dc975003d22464c4801e90f325c400f407f80fe007a03ec07d003d00ee01d801e807300e400f4037806e007a040c081003d014643c8050801721e4005486d90f221b242ec87910b9211643c8844905321e44144075916e01d2407c8e3101d1fce47187f2911f238c448444f91fa113a3f8c8fd0fe1210647e8840904b23f4412480791fa201a2d8c90f0b6121fe48788dc90fb243c4474851921e2142411c90f1045213e486884e8e3f241438f4331920a0cc243bc91511ed058648a816090e324544564857922a21c240ec921103920f649088aa83eb21f40fa410b90fa042a41ac87d10ed204e46188129067230c458471f91f21c7a40ec8f50e3d206e47d871e8b6323142d8444f9136113a198c87f066107d642b81f482c320f40b0410b906a042a409c833021501d640e8074901f206c03a405190260142406c80d00a11fce407805080171fcc00547f18fe2002a5e5c74f17952d9e3a38b66957f00bc55f4c138e7a304a638c72f18e12e963e88ba4997f04646614bc98e96) (ReplayFast.packedGroup 6 0x2e8c4fe8b9f0f02196460a89fe8217042c6d148b9851e283a2adc7f51172156a45aca510d5a293a085c10b1169111e22384490fd934ee2da85e2982f05a40ef48b593de0a4c6c0410b916a00cc085874b0e9e29a44f889d912d61e04578c28f14351e066db8a93173d042e0858d9c8aff207460b427184ce09a4461410b8eae2dc43c089a9127a27b469a8ba3021609bc578879484df279c24f854d08b2126424983710972277c1a687331202241c59b8aeb11160e342bd846f08ee1c641388ac082170bc417989a9127a1d5c5d189e7093e25cc49d89a704b236dc69d88f9173e27ac32c8a9313d21ccc2d38901120e23fc4858877166e215c46a88ef15ca2fb42e78ab30dca1e44234846d04de35ac152857f0216108a3c0cb7105260a3c4e88a171b861e0424d849d1ba6116451482f505ee124c24a856d06ee00546e747819b9205ec6ea87950f0224926edc4591bb206bc24c856d1b5d373e00988c48f0322844658dc90eae11646e78b33174a28a41a68ac11b96175438c84fd0cb211cc3c080af1baf0c3c06a4b3389722cca6eacdc90a9a116424c849306e2126c25c8a291baa24946eb87929bb306bc1c28dae9bab0d3446588a11112372c2bd838c9b870b9c6e18dd31baa1e446ebc9d112c636dc47c8b9f14d62a4c3568a649ba7258c24d849d08b2374c5144dd5924a37240bd8dcf9142232c4e889631b9e0a1c14585710ada099c0d88dae9b8727444b1854d08b232e46e18b9e9ba70a1c24a8dd184ce09a41bb89889b9f11646e489d112c6124c25c8a29197213f46e54dcd81c213d26e5c34d08de1c645604dc98eae258c4e88ba314b9371e40a8a8517c6366c1a784769b8b2cec2c04b9f8eae2e7a6e1c779153a080c18f4dc189ea32143964dbf8b7633026dec34d0ba936ee4a28b35152636e650986ad142936de3ab8535174136d637386e5046a108a6d9c17b0b9d34ee49e89a90eae23e44f586ad1a7535ae15f893d13521d5c12c817d03ca279c1558ba305d6277269dcd3b13d122d60198b71116a35aa6d8c133064536be00b8013007136b631e83cf0c8536ae416885103ae0ac404f80ea9b4f16cc33f8da69b5316cc6d3c6030bc52d9e1c18600916b22d4598cb3113e122d645a8b67147136960a1858496cf0a4c4f048b58eae114c2978c95116a0a4c14789d1142e356c65c8ba311f2153452e8a6b02f62d9a6b6c17b0ba922d63ab852f0efe1dec2298c95135227b465c8d3509870b5c4528aa907d613e426184888a47014445a852299731d5c3bf877b197213d26a8c28f141534ee6a585330a6a354265dca930ef908c63ab852f0efe1dec1048453192a32ec11886870d360194088811909f2122464cc40d192d08c63ab852f0efe1dec1048453192a32ec118811900ca2aa427c84c3814e3462118c20908a614bc64a8757090a122426183eb06d2019419a8c98806735340198231140e27dc4fd893f12ee26ac50289f916e2280c69d89fd187627dc4fd89f909fe11142a8890111fe21c457284df09ba1e543c882a30d5621dc6b6863713fd34ee24f84ff088a154461d890111fe21c457284df0f2a039c17882a31a7508c61188da393ca2dc46c84da186fe18346cfc6bf0bf108c61188d9d93e22dc4598c29314e508c60198d4d16620a4c1184d9b8a2a14444054d958e3211b42e84231846236065b88a70846335341188d810aa236326c9c32d06a536066c08d8d96e2291a6c0cd4d0f221aac3ca82eb05e20bcc173825916e228e44b1899b139e111427f828705161cac13382690072227c24d84b91a7e28a445f88bd11421c7c438846f09ba0d3431b8a5d1ada2992118c9291182248c438892504b22dc451c89611336273c523844509fe154438f84df09ba169407280e901ce0ea40058a5d03ea29943aa8d6d0d0e1df43bd8655023a07ec112854503be0fa40b285e683eb0cbc491887112562f2c2d783ad075e18c43f687e917c62a1415f8177046207d2005c32f051e169c2d587ed001620e444981430b0a0f2c1f983b49aef12ec5694d698c0a2e9a69ec44708921fa2653c511083d30063028a10967b12745044b3184b227bc4f089e30aa22dc44f68af10f221aac59889e71ada27a45eb89eb0b66180c5a48b7d1afe3602598c551093e111469e4af1924a05865968c3a806700cc4f289fb16123642019cca71a9a364c01989db13fa25044d68a0513f205844ff8d5313e62c2414a8a0282c315444ed8b09140605846b4873282c30a544f985a7135625dc4d6893f1282240447f8ae517ae1e543c88a0105ce0bcc17886b7162a20643928af104ba05cc0ea816103360a12578c87115e21c7412f82a318021fc2578cd8d10ee162e22687f0806700cc2c5829315e22c245384af1851e2c246bb458b806627bc4d4893d13d2354c25787391a6a27b2019cd93194e35342c589e713c6154401989ed095a2cc459e89df13d6196c2128af0806725cc49d89a71b3231c43998d950d72212401989010b4e096443b8d8d089a1fc40ba81d502c1366656b8d2a9b2b154463887330d721adc47f881915ca0bcc3ca458b9b26329c6ca8a4914be15440bd8b6714da0a4c2c58a709b2b0a4c6ca85511612291a6cbc4250d5a1b926cac2931b2a05ec5b3828f161211444b189d1142e29ac58a84af1b121c9424a8411195615da6cacb0914b9))) (q (q (ReplayFast.packedGroup 6 0x1e5417882f30ece1d8c2c0810b058a0f4c40b43cf940605844fb83cf122e2cb46d5879505ce1ccc1edca03128227ec2518dd113e90f3e0b089f708a625041e784fd1b561e541738df2879f05844fb89ad12821d9c58f82b513e636ac3ca82e71b190a7661e8d9c82c326ac49f89fb0a260f6c4fc8551088a0584501888f124a248c4948b1110e223044c88767163e137c26e81f3079e0b1c073829d00a21fcc38f889310760cbc31883b507e63692447c9f9088a27ec2a88513135625dc49f87950f220b9c17982f105d627cc6bb89fd111e0a8e48b8911107a137c26e80e905460fec69c871e911f26ac4bb893f13221d9c4ca81f31b960ad41638a0106420c7c405824902962a141f88de882c311142a8851312ee24fc24f8161124a248c49488a1162221c44608767163e137c26e82c701d2039c14e888f0e3d05862a8879505d60bc4179849f135625dc69f88bd162205821edc3db1b912fee2a6883e87b727ec4ed8295093e38845c189fb093e144c4d58977127e1e4c3ca86ab0a9a155422c8493093212e461d890112122cdc5758b1111821d9c3b182c5058e19646ce8bfb0d721ad44ff8a01070a16cc301875d0dfe19341ed843c9c43127c62881609bff1164599416185e20bcc24f8513135625dc49f87670ec60b141638161117e24946ce4de9935a004c00b80151159372e33b867313fa37fc5004bfb8d5626ac4bb893f13fa26343318bfb140227fc6f489f49b3b042c40a8e01106e0f4c6c54d8d86420c7c145814b0436376a5fdcdcb069a19dc0b98bfb08dd09be1378d9c911f0cbc2c1858102860fcc41b888f0b5e1fa2137c26f00661d143b08d8d13ca269c4b989e30a0634ac5f082e705e60bc417589111236277441e8ae5118238844f089dd13ca278c2a88973127a269c7124e218aa21e4422284dd07660fec24f88689b1b09bc01982931c42389c3a28d2b1b1938861498e211c4f2dc45294e21851e0a4c13780331c422c241478293006609bc7108dab05e20bcc17387450ec234cc4b1899b139e285c5f0891112362b944608e258766126c711c451050e099c134889f131138863a28b710795223e23785830b020f444474cdf8a26337a1e5c2f105e6096451c8a471a66266c4e784450aa22f8448b891112361c7c41e8ae51182137426f879107f618dc19780e50fea203c449883b076a050c1e585849c3f16cc5a94e1d970e2cca6a0cd550216160c40a81011a81383622884869af32ccc5114d2b8a0615445f08b6f0f2909be1378d2b13e228f41498d789c1703fc156451f8a3e1fcc4594d2b84de00cc3a28d2b1c1a27846d5879512462c445f084fd1c16386e4f08453127a26a469a8d891be615c42b682f51c33005c0098e17802a226a706c7451c1a0a4c1478dab0f2a248c5888be109fa2c247098a169c2b09cc04f80ba9c2727444b184531b1237cc64dc5710ada0bd464d4e11802a2312707c857055938365b88dfd852628e2695c26f006637f44f08d2b1c172c244f6441f8a2e107a695c93d13c20b9c69582e718a22784229893d1c132f84703c4fd1be712bc6f94d2b9a5637465818dd1050d37f65b88dfc9c0b02bc1394e0387720da2700c80b1be22a126ffc6170e6d37f6137829305ce37e451c4639901e18e44138005017537ee12687089bf3258c6fbcb0305160a1c1338269070600e26fac17704e537ce1438b030516099c1348483066600e26d5c54d1b110eae17882f304b20b0c2a9878f10322a143f8880b1b560eac33485ad0c7537c62a9810b1676145c6a385869bdf18cc0eb4ded9612260a31cc80f150a209c6d580bb0146027c38f8639056137ae1c989b29bd316ec6db4dc586c6120a6d1c35d090509be6ce80330e8a37141378da29bcf096448b891110c61c7c43782ad0556057c31c81d7009605dc0758de5816a09ca6c8cd9113c909be12c82c30a262f84488886f15ca0ab415587930f2a08545b8826e9bc702dc139483f88b212ec249426f8aa615542a6851317c2245c43188a1099e0964161881f134e25cc4f68815150a127c41f882d1baa03ac137804b016e1714139815b0301207e267881f1bc3126c63b481f8a262f8448b886311420964161881f0526266c4e78a85105a375407580b71bbf09cc2388ddd82e2111a6eac449016a11c26e2c0330e8a2dc46e24869902a21a414c4dc59b8a27944f68dcf8a262f840b089169b8b364417582f105e60b9c3b0851317c2244448d8ae511820a4c4cd89cf142e374c11883b38b061e442c0813d07ee0c841928815040220dc17280f9028508c64b182e70a9a1164143849904ce09a41c189888217154c6e240338066042c50389db128226b450283b313ee08c450184c319730a544f944c38eae14bc3bd877f08a6130c65c43b3876637265b88a029ad727fc3568a008f031d5c3bf877d0d3a2a721d9ca0513f61e0469a874b13b60ecc61d88ff15ca11643ca854d120e222c24f8d6b037212642498371097227d46e1c34d071d35ae61d8901166e35ac5024b9f9956126414482f51bb11e063ab89ad128227f45d18d34876728143a582f305e20bac4f98c3b120223fc59b88d515ca26b44a08757174627f44d58977099e2e7c47c87810cb228044ff85a70d5a2fb45fa863b17ae0d1c1fc83b310fa2a126dbc60d169136062d585a90fd935ae4d689410eae) (ReplayFast.packedGroup 6 0x274c26784630e9609645fd8ddd173e24c45d28a2b084a373c37285230582382a6eecbfb098e1cec536896708a61aac3568a670eba16ec49886050e5a2e94515826904ce373c4bc84fd06b2120a6e7c4251937161409e80dc934b1d2c4c2cdab0f29256e3bb845302c21d2c12c80330f9a1f243ab852f12b61e4c4928927051e232c43188ef142a131c2428483015e0d04263873b130a09cc15a87830cb217646b68a1092b700cc0b087c90f9a1aac229852f192a1d5c1478a150d5a131c50984850e7624c471f8605019603044ad8d1909f11dde0b08033134a1dda5cfc2390dd61b9c21286711456243452f49a585d60b9c3e6881e930b06d40bd86eb142210944868a08857f096415f8df4903f26c44a283ce8eef27544b38836879726941df829d930a08c671c84f082c31d2c01981610ec21f84182877713da294c5cf8a390462291c1e58d2a8463294c2898be1123623044888ae510de245c43188a105861d2c12c82310f2a1e4c15682ab165615342aa8215103d08c64e7899b12c2294c3a5825905ce0bcc1788231053a3504085827308e2377461e4b9f8eee05844b18a530e96326c5cf8a469b2319fc2f04c9b8eee00cc0b087610fc236444918b1119362f826ccc825017536463bb8dab0e961e541738df8993713f470947778eee0a4c4f2477782c20a4c3bb8dcf13c11dde149893d02c21d2c3bb89e3173f38f4695477788c60a4c3bb892316222f8427e8e1a8eef0a4c6d5877717c2245c5968d988eef1d2c3ca82e708a624f470341619b2205840198e491ca627b4538828f142e1f4464d8b9f0eed326e64d8a6a9caf179c47e8654993728e44e7899b12c227b449488c1124621c43a582591936291c22284ff10ee38b426e84df186e16941d480e901ce28a40fa800b14ca29743aa86870caa181c72ac8fd0bc5326e50b8b9f93a2258c5cf8c9b079d2e7e22c89d112c639545cf83ce9cab09a4133849907062312729c925165a0a4c61d89e09c9f1184134872c9c93392453889ed0066393c3e88e209ca3180c2d986910bc5393e0198e4f0fc939362578e4d1bed393e257845112c62ccc6fb8ba51c9b0c5c06e4e2d8a0a38b2725ca650b4e2972724c161124a2cb41498d989c8f10442bb4d999b321cca291c3d90a453916210865f0dc938ee13385c30e592a9e1338aa69c5b039426f416182c21d2c716879505ce38ec6fc4e4384b2218443882730176001c0748e41876a139271fc5bb0eaa114c297872d09e209a413383bf12f138f61738df69c771d2c716879505ce0584149893d1bed38e609b84f89b4b108c6d24e37925e37da71ac143101e20ea719c26904ce0efc47a4e3183621802717c0350062355c4bf4e2d9b560582715c29313c505860b08d909bfb16cc3038b489b1f0b9c5c3cb870925362e17882f30ab505863a58259006605843bb87950f220bcc17882eb1b1627bc4d3897313c627b44f089dd09fe127c3e889eb17ae1acc61e887d19b5362e6fe8d8b09fe363a6c5c74b0f2a0bac17882f305ce1e4412c829314e2291c4cd89cf142e1f445358bd70d6630f443e8cdb093a38745144cdb888a34fc45f88bd11421c7c438846f09ba0cb41e683b48eef15446c789e282c300cc0b08cdb0eee1d2c6c587949c531a1c3c14e259372252c1e74de18286108c2c34cdb89fa153471289ef13da1d5c22c84f519b624f44d4854d1a6a116424984b9174a3782712c54d09fa0a4c7124e27872226ca712ca7112c627443ab845909ea124c66d84b9174a3784710c28f142d378606a8317079d37462dd86870bcd05863a5803302c227bc4d4893d13da27846e88dd3906e1e526e8c973134e1d2c2a685550aa61164249849909720dc44ef8d8b0f26372c4f587d11a69372e24f84250d6a30ec40a89071006222c01e83909b1724f44d4883785ce0f3a0b0c1610eef1d2c3ca82e70526258c4e883cf88b20a1c1458bbb04d206c44c48ddb07062bda0b0cdfd0a9a1d2c0198de1079e1e4c0b08293139d05862a682590eee218c444829314e21164249849909720dc45148161058202dc139828f0372285c1c887d1084a29aa0b0c28f0eee0a4c2a68459092612e4514849906e2266c4b08a711142375444485530aaa133c3a5825902c2285c45e87d110ae29ac35a8425150a0e34416834901d6202c15f82ac8eef1aac2a6874b04b221cc41b82c105260aac1568a71039a03843ab845909ea13ec24c87770a660cec2058dbf078520de45f828f02c3154c2aa854d08b2124c25c829314e2266c50b8a290fa229ac35a8425102a05821e7c29304610a7624f8dd284df108c6c54161906e362a019c0330e8a09bc503816113ee0f3c58489fb13f2140c0b089f714060a744928923165a2c4458f89f30e66128c4fa83db1b122b2c17a82f7076710446f4429d93f627e42a885030ec21e5417982f105d60a7448d88c113e61e5417389ab12ee27ec1ed83b2853b27ec4fc85510f2a0bac17882f305ce140c4c8876703e60b1c50189ab12ee24fc4fd83db05393726162876503ce0aaa6cec6b51abd30f617982f115090f3e13780330e8a281c61e83ce9b1b2cec1ff8390987b058458489f6879f09bc0198745140e05844fb83cf124a2cb450189db052a1ccc61e89f29a730bd46f44c3d87b6362417a82f70ada37a21e7c26f00661d141e78a06911f)) (q (ReplayFast.packedGroup 6 0xbac02587e31416250c4d7897b0a262f8448b8911123622844318ae5118201340858c3d1bbe35042a68551107e2832026c49b093a2824310873a80971f5c025854d0aa20134197826f039e0eae41f898684df20fc4dd41cf8a9a1544252825905862f8448b8863129a2444437891911de22843c7855305e20bcc3a58c3d103220b41fb80b5016e03ac158826f0cea08e40e786e9088e1fc42be871f065a11ba137c25917c22444437874b05860bcc05b8553187a20b42a880b501d60ac4178880f1076245c431894d1236230448c88d905d60eac137815f08ce1c7a252c83f14890fde4a68273036a05c40bd844708e2126c2be849d0dd636fa197c83f145d013641f8cde80970b0c3a58cdb1222246c57288c10f221aac4c8804b0a0601344c1899717ae30dc4c9897f057f16ec4d2404d8e962444572879104b2245c431894d1236230441e886f05d60bc41798731009a34fc222849b093a38b4151871f09ba36946e9832f0c6e013c69b8c3c809b1d2c3c8886305d60bc41798a3717ae1acc252404b85ce012c497896f079e261a025ccdb123623044c8874b12222b943c8886f122e218c42582eb05e20bcc1618259009a012c0278177057e0fdc6a08ddd016a12746bc8c3d0fea206471a882d1132201c424858501d6008421482b10472073c0cf81bc9af31acc5228dff144d0fde17385131c4a337a026ccdb123623044c8874b12222b943c882590586245c431894d111222846bc8ddd07ee013405b8273037205c40bd8d8d1b2630f4085849b1ba5364e4508881088e1c7c6c984749b1b1d2c24e8d8d08e2111c61e43f78e961e4412c82c310c6253417582f105e637846f8849b1b4a05ec13980b508ce1c7c6c08839187a050c1fb85849be337c471a85829b4b374c6d28dbe9bc3127420f8e009bbb0b9c4dc894b079e28ba6bcc5191af126464db85131321374e3598dbf94b624145134d798a2e144c6ae86b3146d336e17582f105e60b0c3a58be119d21d9428b8513129226dc4c18a370cea19b46ae87f314661acc41d8791125223046f0849b16090406005876102c200cc08087e3167b182c58541019b5604024a7c2390cea1b9a4a6c023004a09ca454c0910dd5040600581610e96040459e88a912462c44583899491531d2c3ca82e71c6e2cf43a587910d661e5417882f317ae05840058101060a118c1618731129a245c488891b10c621bc460894f132212964078c3d1152214425280fb1c692646049808f0b09253e1738503129e131c711494d8e962f8467489910a2e140c33a894d1376357259ec03302c2002c08087d70e96257c52284c71a560b9c711496797c21fe42c0481f8a062f82080c16100661f5c00582c308a604044928923124e218c588885711de2f8427e8b3d0e960b0c3b2866d0cea197432c8be10a2e13f4674845304b2207c15584ad090a02bc13981b508a613f424280af04e605c4012873b19b6259c3754cdb839a1aac35a81d710aa20446df89c6903f114c173881e996f024c2114b3d84b2131c24280af04e605ec5828a5a82031d2c3ca82e708a612b46828ca1079d03ee0258259020203ec13982b102e2075a252c5850b0610942524967884a18146bc481f895a328470441f59aaa38d42c3400b82c200cc00589ef03ea278440f89658a9a154441f89e2903f1f344ee82eb0f9227ac3a587951252230440f89e309fe30dc26689de903f12ec41f8dff0ae22e9406d80dd022a05620fac16103ea148e2a68aba83eb002c019816113de1f344ee82eb127a1d2c3ca84c703ea11446c48e23092a32dc72341f5898e09643a582b705d6248c42b82ad01c2114c3ab852f09f213d42428483066a10340608c971c76226a005c1610066148c0fa8a3b193625944cf874b04b21f5c53689671492154422284ff103e249449189290e3e21c44608e2d09ba137c61b80e901ce28ac0058c3914bd207e27f85510fae29b418289d3133e1d2c12c87950f222f5c17382f305e21aac3598a670fea16ec449881f167a336a4b3c7d714da259c5fd8929118213345d28ddd1455259e5fd8966967b127451549a58c222d224b3c9d512ce1d2c6e9481f8c2217e42fd8379035e360c47141f58f9a1f2440f89a5051e1d2c12c8a0b141a250c4d7897b0aa2111427f8b3d124a248c494871f10e223042d28e2d09ba137c61b83a901d2039c50481f50016284c50887550d0e187472a8654967b13fc2a8897b135e1d2c12c87950f222f5c17982f10d662a1443e84cd167a336a40fc81f134a0a3c5058bfb125223042668ba51412377624e84251b9f161c6ddc13d124312ec06e44cd899a24826d2ca85101e366c41d8da4903f2fec3a5879505ce0bac40f4b9f884a1baa4adc26904ce23d2291c52312b62e7c64dc28f14312e7e291895b12ce00cc5cf8ba51c992e7e498816092b70584019895b051e1f343e48925134a24a4460892711de096450684c70aa2218c3e6873b173e24c45d28a09084a1b9406d8659015e326c13982b51b9e13f43c187551426196c6004c9b82f630025cfc4c70e7626c43568c01142605ec3aa8931174a282421280db015e032c1398dbb056a1e0c27e8c9a934b0a3c50a495b851e00cc0b087cd0e9628344a285510eef38f43ca452382c200cc3bb895b134a248c4938929051e23bc4608a190fae131c536885712ca) (q (ReplayFast.packedGroup 6 0x27e42298df287b70b9c1ed88ff15ca12921edca0307b61cca252c9f505e20bcc173830514061d2c4d58977127e27ec1ed8733120224245968b11118232d444784fd0a2e144c2818e0113ee27e416284c508a61d946e2867913f90f6e50189fb093e0f6c4fb41058892281c4fd8033140a04143e687c91402129431bc54d0aa220fc4fc44cd98d21e4a252c9db13e608f4175874b13f61e544938929125623bc46087ff094a0e1c2128ba5181a1bac32c86ad13fe1d546dd8585061613f461144a5899a27d21d9c25f055904162248a05140e00cc50183b3094a34d450189fb13ee25dc18287d1140204141e7c54d0aa227e422c83cf070a12621e7c9ad12820f3c17b8d388c4326b44a08836820b109461d8909118223fc572849f020a30da252c449140627ec50283b313ee127c4ed8a0713ea0a5461d88ff12122b9446086210e9626ac4bb89ad12821e5417382f305e21292310c54d0aa227e422c861d8972124a252cd3f079e27e21d9c449140627ec4ed8033094a128c69a82950fa20ecc500457d866a148e1ee8368894b11245018523094a07d439944a5889227d447f8ae5094a281c3a589410eed148e2248cb913b512962a68c4a876710941d98dab0fd50ece22487331212230447f8ae512ee27ec5038dab020907d61ed8d8905ee0bd41d98b02820b1d2c3ca87910b0e0bcc17886b3020a07d2245c6071c3d11260198259001625a44d189d713e211243a282c3052629cc1478a1b0fae29bc2458a6102f619b43b289171232232c425886311de35b42e78273068216942d485ab015e129451e834d069e073c05b80b5145a20143f88611004220344a782390d562dd40de44a5898e3832245c9f1052629cc1478a1b0fae29bc61c8ba5145a122c5838a3c8917295c212829314e6144c24e8be1123623046dd858888cf1fe42c24449801627c40198a7508921f34578444980162cc220dc44508dd0fde057848887970dfc1d0434b88a212ac2414161895e1212085c4530a5e1212080c5b30bcd012e3aa8e28801700cc0b0800b13ca012c3eb88b88097002c01981610096295416189e5137e25444c5874b04b22944080810b14620d2c3ca8b2b0f261ad41e589171222218c43782ad02562a140b884450e3e12ec0e78b0514990f2e3568a4f0b761aac161874b17c21d9428486590cda28fc52683ab9982181472a434b94620b0c4df895104b2249449188631622215c5f08765055a0aac6e485090a36147432c865d0cda073451f87f31022293c526832f906221542da875d153219541dc804d02de09cc05a846b01d61c7c03782bf82be37ba085cdab08c60b0c4df89510e9609643ca892512462c4442b8be10eca372415682ab0cb219cc32e866d01fe147c406881100a2293c52684d3104a215444985b50e3e057c0eb80730c0a178c0b78e42820305840058a510202042c2a684bb1b1d09be28d851d129e3572085c00b02c20b9c019804b14aa1d2c085891115ca1e445eb86ab149e16ec4d284bb174a0a1c5dd80db0e5602a444f88dc839f05ec6f28d808217096416189e51462262c4a889bf02161d2c5f087650a36147433a866d1aba29343598791124e23bc61c8ba51442106c37581b5097609cc05780da82170b0c3a5885f10ce2b9448e879117c21d94359851b0a3a19d46ae410182c204042a684c71b1d04060b080330016012c5288a5505861d2c080892316221d943368b071499040616189e5137e262c3a582590f222f5c3598c3d10fa24c451084c70e761814526817b0cda1d9448b89111196218c41e8d6d0b9e09cc1a0834506961c64057848b090e0ed427e845309ba28fa025c9e50f9a22e2005c1610e9600cc005804b020227842898be11222246c57288c1021634ac3ca8bfb13c5042e3a582eb13ba1f5c4f589650f222f5c61b86ab13d20afc4ef41018096002c3b081610e9600cc0808d2b021627ac3eb82df130a278c229893d13520b0c3a58259124a248c4318b1110ae2f843b282ad055613f432c80e1039a131c24284830e7602bc06586170df609cc4f3816f17fa082c4f480650eba0f7427c410b8e9634ac08585230f29042e49d89a705860964492892310c62c4442b8be119d21d9415682ab1b9213f428b865d0cda20343f98811108220c442a810b01d6001404f818104e5042e03781d7193a056c702410182c2012c4b989a700160b0c398874b00660bcc17882eb13ba1f5c4f58dab02022f844888ae50f221acc434410193d60bac17882f305ce25cc49d89a70ec21d2c27e85170a32140c4f181011246249c58888ef0eca19d46ae8cb710221acc42d819d0dd5040622989eb127a1e445eb86ab13d21d742dd872d04d2099c1e589888097002c16181610e9609640198101009634ac08587d71aa2144c5f0891110de2b94156879516561e4c095854d04dd042e3a58d2b0586042c2a685550aa6073c2898be112222b943c9826f875609bc0b8c259122221bc1558215055a245c431894d00ea203c54288551062379c224844701d605c46f141cf821615343a58d2b065d042e161874b04b21e5449289231252218c5888857118225345f08ce90eca0ab41558dc91322145c2898cdf0cb207344068a37104a19743368a3514661d742da8a990caa0ee4026816f1c2901362f185e70c3a0d9a025c2c30ec21d2c12c82f305e2) (ReplayFast.packedGroup 6 0x18e62a684fd0a1218e2137c2590586218c4a688a10f1e0bc4179874b0dca2cec61e826f102a229c6c58445104633244a781b510d2202a411c3d10842129c23747d985861d2c3b2866d0a9a0b0c3a58be10eca13f4284865d0c7315fc1758a11142628343ae85b508b21cb471984f087130e2402744cb935e0d444db438985d615346c4857f14150d463ec8b08809f12cc02742a39466132c505404f85861d2c41a804f0f2a248c5888b1a809f0a3c5788835051e013c039897a809f2cf4027874b12222b943c886b304b20b0c48b8863129a232c17882f3150a2c340bd866d039e173a027c74b12222b943c886b317ae246447782f105e60a3c1618b070cda02c4027809301221bb2027c917119605ec2e785a90e3235b4431825904e62534488883d10de24644778a85009e208c43e82a3108e0f5472040b192f61f646f6404f919605ec2e785a90b5635b4431825904e625344258a85103222046c088490162067c31c804f04720d44376838903792cf63a582c316371d943368b0d851e2c1e39c873b0fb23002578c57f135d2bbe2bf894295d315fc4bd4835851e01cc50a46218642086c1008252808700cc31084b5052627442a687770f922e1c249804305ee0bd422e845b092e23141bd80148a1b15642ab82c30e9609645f0842309a2143428782ad101620d4542892b12412b3633686e48c4300cc3bb84b50c412ac60ab80d88c430084161874b04b200cc3108ab10f2a2494491886316222f843b286590cda197414989d114ba29943e485b502ae010c06c8b39015e291c139850902de2b3451c4ab185ce0a4c4b189d10f92010c143828b0e56099c134849506ee00e254dc4fd17c12646488883d09b9247641a891c908f03a407280ba804300cc0108847132227ba54ac39915170ccc1b4499588a614942424847804200cc4238c9b132312cc577498d8a7e1dfa4bac59d0b46101c21f4847804201cc019463782f6315a2bfc7d90e71132e3028b0c88631d542bf86870bea1dea039c7d90995008601089ed1a6a00cc412802113de00cc3e989eb13da25cc49e89a9134e1d2c12c8579070e10c42a684b115622ce44f185570ab201cc4f3863713c2111442389e90d5a169c32d8877103a23ac49188c70dca24845fa8a948c6f1f4c29c846582ae1672039c4b1156224f44d48072886327ac3a58259006618dc4f0843113ce25d44f48bd70b4e2494491887711962cb45f684650e6525d63e9893d135225966a5853f108d20de2b385631b5d10c625887d313d624f44d48837094a27a44f18bd7088a249438f85a51bfa0dfc30385fd04521b7c2b18ab1086118de3e9893d135214e431b834b1aa6279c1a089e912a32fb4449cb5717ad00863bb80211125206e550881a926323bc37248a9812622a2490c74b05e2243635a8792920b1a6c58d4893806620965d287c88aff20dc2da8687005a00bc2f3429d88a21212010c777053a1d2c12c803300421534310829312c6274453884b11562224c52e817b1672291c4128a39088a211c53285a70cb615fa412c4b10a72356c41285990d5a196c59b8419117323ac372489389622ac44e8896300e5211e6a5880505aa32c2402c755197512963ab8ba28863334c47d407391f61c8c5454021853a18846b183870e960964019829312c627440ab84c900e6249449388cb1096218c47788251472129452384450e3e169401088371bfa0dfc30385fd04521b7c2b184310b411296294855d0b3901ce4e889630f2a1e445eb82e70d56299419087550b760c9416b8a9b043225d2010c157139e266c4e8896312c21d2c12c857914ba05ec2d485ab107e21a4449880b17c6201442388970fd2008405a8bc304e608bc15a81bd0642067c1738073007e1292449c1e3047219c465886ed0832168a434c2590582378a41fc34f0cde35b241bc75515a20b5c47d48258a7218dc1a58d5b14ba0d045f648078e4612123f8c50708dd1f260ab84b501b90a7614e80328eef0a4c710463789622ba2310c29314d513362588a8a853b358c3e982931afa285a019c0330892281c4fd810503ea0a7431b87d713e60bac3a589fb0f2a248c5888b1f0a262cf44fb429d83ea112450389fb0c6e0a72252c6b5046a13321e7c42306b22f8c28b86730ec50d6628c82c70ecd0a760828449140207d4503874b13f6276c1e78387084a2e942528795124e23bc14e86e50cda27f425d8b04853b1d2c500879512462c4449488c113f60f3c21283870ec21aac35689ff0b7612ec6e7849d13ee114439d8605131a265427e875d193a120c06083591c060a72252c449140e0b9c4ed89fb020a07d401987610fc628041e78387174a250425d8921050e036c6fb815104d2034220fc8bf196a107c5f14423858a0f6e33a8764879f1d2c4fa83cf0f2a248c588893113ee144c61c898c879f1d2c4d58977127e0b9c17982f1079e1e44491892712522c4447788c1129e0f6c28c85131b6a27dc336890d13f90f6e3b3898d058e2414211849b0b010f3e4a086ab0d5a27fc2dd86110bf617e40d783791b0600e20fac1050ec2112450389fb00661f841e783db0e961e544928b2d140627ec61d873303ea27da1edc9fb07b6154431089f887b70b9c501874b135625dc49f894113f60f6c2518733120223fc4848b2d16222b944608cb5111e13f4289850313ee))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0168321064a1de411782450bce1b9c0ef89570cb6195445b405d801a0044007897d180200f4634895316ea308c47f8ae515de2314130876112d604143a58c710f2222442a687250e5624e402d805900ba253c53c8b87093213ec2058088807b31a44a98b75184623fc572890711160034008800f04c222b4582801f15de23143948937125e1aac59e829317a223d449e8cb912d6248464d86b3102a200c0d58b4d007a180430a837118b1251e5e8872b192a252c634895316ea308c47f8ae5001a00440078261115a2c1400f8aef118a1ca449b892f167a0a4c47a893d19a632e44b58c9b19761acc0d58b4d0c0218541b88dcb128d32ee0068011001e2cf447a8cd3197225ac3a58c6912a62dd461188ff15ca334465d4cd3801a00440078b3d11ea253c13088ad15de2314149893d0d5632ec20a8b87011132ee49c805900b601740068011001e2cf447a894f14f231a44a98b7515de23144be872b17322c044b58c71112132e64be87250f7a32de17c87ae99371d2c1798ce698d30044007800d00522cf43e488f498470044007800d15de308c4624c599aae251a62bc7bb18d50c1e48488c1120e23bc37583070b112d5e3a58794881b004402e840c934b15bc1e0440d881a13a41e0497d8022003c00688e30e8a2d5c4a989a518ae2404588897d0ec9315e0078011001a2cf447a8aef118a00ac0148bd10e66126c0bb4b57934a0044007800d15de23145ba8b570ec6245c5968c2397a21cca600c011001e003457788c50e4a1cbc4b587bd17320be42ba85730f5e1b740444bfb8fa61dfa5e8c00f001a004413088ad15de2314149893d167a23d45e1c72f12d60be45d1c1ab05152e1e0d382f505152dde3a28762934b0044007800d160a007c394802f005a26924bec2b5058625f44a04b758022003c0068aef118a1cac017802b0936127c24388f696af1cac008800f001a13f42898c9511ed2cf6006800f00222bbc4628261052222b2590c8ff15ca2c6e3a58c588b8f2c443b18aeb10ee171c2374b0d8e7e2f42583c15706492c16008800f001a2bbc4628b0504c222b414981cb927a183c014802d03952c16007800d00220984456894515de0a4446241cb849e072a578c5a90b561fa2577c4bb005600a406d4ae98d021932561c34d02f62bb255ec34f068e2a5a4d2c6590cda179c4ab4985881a13e24a7c02b0052052c06a429d89520a724a6c17d182924ee345868900c9247e030805f0d4d237616c82db00c9229e3be877b05b20b6c56148818efa1dec2f1811d16ed21460c885e29093169c35685cd108f30ac41fcb3711d5206e2d3881b0c6d20d65e4891f1855208e4e080150026237240cc5bb1b3d204e16586790ec91f662d5825b10ed0ff601a880b07f918e62b986db0f6916c62de85bf116d0ff61fe812d150914360d581c689971214243811d1641129e6968abc83fb1c9439481fc87ef046417243ab84020474172438b86ce17a21c4c6bf0bf50cbe1a08482865b0d9462742a3812602346f5426f8aae1e420e7c34107ed067e21c85a282ef055c06f4171849a0c8a0afc44509bd03ee126870480e714e42928a48804300cc010804313d601cc07d815f096627b20afcd350992209207dc9731276269c161874b04b203ec0af89ed02e21e54490879316561aac35689e902ee245c488886310de0aac156812b101e01d4542883110aa05741398869016a03ac222871f1b022c144f341778b7625cc49d89a705861d2c3b2850d0cb219b44f183ab13cd05c6231893b134e0b0c12c89251246218c588885717c21d9421182ab055a142428d851d0cb219b432e81cd13c61fcc40889e7065e27a20afc973134e0b0c3a5825902be05c448b891110c621bc57282ab055a24843c98b2b02561ab4542885102ba34d413980af156105c62a689731276269c2868c7713c5057e07d874b0f2a248c5888be10a122ce44f1415d82b607940eb40fb93c224ec4d3874b0af226141618259124a248c4318b1110ae2f843b2842305560ab4339866d01fe1fcc408851f104e210c269871f02be0604058c84704e501ce17589dd05ce3874412404f82ba0602021c0210066010c027883501f612cc1478aef15e20a3c05882c30e960964039817b0cda1d9448b89111196218c4378ae50baa173c15689210f262cac1a685a502561aac0b889a512fd05c60e78a8480e70a3c058873105861d2c12c857915d201cc48b89191222228442588ef10de2b9415582ad12421e4c595812b0d5a05c45428815103213442228851114e212438f815f0b62075c0cf832d02ee19d411c846f094e06f41c586ec80e70a3c574854d0a1a01ca058c26f099602c2137c94906a2250a058c0b105861d2c12c85790712248c4908b2b04de05ec3368765122e2444465886310de173c13982ab055a057c2d4812b013e2a1a137c26f05450e26161874b04b22c4442b8be10eca108c28682ad0ce603fc28f426f86a2300439d40fb8966013c3c7883505861d2c12c857907121f6448b89191222232c43188ef15ca253407d817b0cda21a4454883f129e1b946b6880b16760d3444b803e81f7096416187d9122e218c4a6891115ca21bc48c88ef12360bac17887310e9615e45748af104de19cc33a865d0c72208c2ab8c3d1aba214405b80fb01ca204a411c54d05d601ce0398c771419) (ReplayFast.packedGroup 6 0x1e545958ac10aaa07c46e34ded812e025405780d49a07126c4e8872f1a061aac18287870d6a27346c989d1013602643818ded0cb2272460485a71715340e681872f1be5381e2a889bc9c0b114c4de4df584c20a12681cdf51352340c4e88b211191380e6838e01924a2cb44644df98cc6169c5fe85cf056a05bc13d4df782c6065a6fac2951be734144e84df18ce22f8a6e0c4591b8133ee3568cfb185537be382860b0fc1379e03b80531bce01e402a81de9bdb373c04d80990e0e1c0c34087e09bd7144c58f4bcf8136026432c8663179e1c0a6f3c01901e9379628e87669bc7142458f48a78c1226a211bc237114d378617c87b09bbf062c1404a838cda2a0a6eec15b056110063a282bd0ec90fd61fa84010dc9376e3568b1a9bb30efc2784dd78d6a2a1253dc60914f5374e3978b1a9b9f12d46164d159a2a30b26e5c9b11b7f1fdc4ec4dbb869a2a9268ac5bb0b6634545fc4aa58e662a942e84c4d8a5e3132612cc2508e136be33185ce9b4b1ca414349518e5e25426cfc4dd0c5a1e426c9c60f18c1225e44b8428979b19b45e64b4f8cba2d3a6c7c33906d920fe212834d0dca20fc2e64d8d86720da26c5c65d139135f65e389bc9af3033424241c5834a07126b8c24f0e012f163048bc48de31d643784d6d8cb618ea6b4c715094230a2291ca7f0a45355e13f827b0232355a6b1c2630b7209fc13d85e30bca04641f58d5784120192473c7f511cd2436107890c9aa71d8c3b38673058e2f8a6a8c5b90bcd353e1f6811d00c9162e225858a9a971d544a982db0efd35063bf87850e461c9424485df050134fe0d485fa980719dc6014d3985fa1ec268ec7bd0ea6334e36e8cbb85f61eba659c74d1a9d32c63e8824f0e112f1630786a89787128465d4bb188761f6c2d14b79804e00942ea4b5580a2237c33d498588a626145e34b3d828214542c148a78476205a006c00d114d129e00684a691bb003446e4837801a20da482c00d120924ee006893a900b00344024b35801a354a440c00d1101132e00684ca8f0300343c04b25801a37ca58ac00d1bb12c160068dae95df00346ed44c3801a130a55cc00d1ae101fe006807e80fb003403e4989801a2622040c00d010100e60068038953b003468e403b801a00ea19ec00d06792a4e0068cb28d4300343504a79801a32c2252c00d09491a0e006868292f300345e2496b801a2ec24b2c00d1669258e0068b1491f7003447d48a5801a229247cc00d11f1257e0068a9c92af003455c4065801a01924a9c00d1525253e392872b09f205ac27d49319262241a4a2c3dd0781250608880f4927b003401d8b0292731eac24c492f801a00e4563489b8e4e1262401c00d12f11bee0fc81de8057003401543a183220a0a0b9c72504f9035e08a8322805f16ec3688600805b032413e402b8d5625e2014c00d0fa62592008c17902e62a5a007cb7908e50036016849b005e00ac0148011001e003437d8aef118a128424f88b112a6035c1bf84970b260e8237dc00d0022003c47b8b0500591bc636887ae8c271bc42cf450d8c1e2d32224c7d10ef910362b884928397053c192408986420c7437d87dc80b711443964059886a1bfa01ec5650f862eda016c011001e003401688f7167a231449c88ad081a0044007800d005a23dc59e88c5127222b4149893d1786016c01e8bdd05f2016202dc4c114f100b60168917165a016c577896280b3003c0068011115a200c224402d801e003400881cb12c624e44568059128a0a3c016893c80b3226c007800d0022072c4b18939115a2d544ab805905ea0bdc07a80890a1a238c1618be117fa13f42898509116e254c448875d164914363e68b70805b00a401686130a19072e0e5805b80b600a4016889b125e24f40d581c1038e0874307825517861cca497c89b0022003c00682950e6623d43978cd2913700f41434803807a09e60d58288839723fc13c895f005200b40e58945052a24f4307850c8397200c0e5427996aa255c01e802b0022003c006802d0dc234e413c8bdd11360a4c49742798dc234e4572803d00560044007800d005a0b9c17c82f505ee25ac044872f0e961e4c35586ad116e16ec67e81ab11360a4c4a0894f04f134e601e805b005200b44a28295127a06ac5ee8d2b038124be4a0892f04f2238c15a866d1a2134de27884150c99049609281270f2934ae10e8254967312d459c4b5596aa258c017802d1ad12d56008800f001a2d54401889a9a231d143b24cdb8e821d9a65bc7c5196d200e01e82931005334e17c896a96ab00bc0168b5499a3180c5d34cbb869a2f6c38c8472997314243a18766994311142848470973f08f45cf4c958a262f82634c60f0bf53166420818098471d5454f4c018d5a32025e8c7951656156a1edc6b710290b2e16583da971b114c2444b758fa22e32582c49b16092d563048ba6967b12b4582c451194129e6015802902ed25f625d8b54929f00ac0148dd692971c8c3d6494792022c445bb4939807a344249bc4a318a524be01e802b005a0b4c14048039a22250201ec011001e003457788c504c222b401e840d8522251201ec011001e003457788c504c222b401e82931135017610f8252807b31a44a98b7518462424460894709fa0034008800f12fa01745cc854d0b0604f420682f90f7a00f448388ef160a007c392872900b6)) (q (ReplayFast.packedGroup 6 0x1f9e6e789c1094603444d88b93180d03460fa89c505220a545f389ac812f373c4e084a30e62109437085f5012e196406889b10c2e1f9c4ec87e50ef6275433986750ff51f9e6e789c1084a128c04b80d11362185c32c85f503ea271468a805500a61f9c3c185e715b221e40c582dc95b3345402a80530e5a09d416e47e79b9e270404b80d1117e1cc437085f513aa1f9c32e89c915b21bcc2898be91af626e256cc54d176d185e30b89d90ea61d646c589d48c2f24946e789c100f201dc03d872f1826275432e86730cea27243e0875d1c0d034604b8659124a373c4e084a3084a01e403b807b0c2e275432e86730cea272406887590eba27644de85510f81034604b89250cb2185c4ea865d139219d43398dcf1382128c21289250c2e27540fa89c51a2a01e402a85e70ff6276436880d10c9d1fee2fa8dcf1382345403c807700f61f042a685511b8226f23e0cdcf1382249439f87c10e5e22fc4b7808b126a32d42c38791101604946eb47c18e5e154c35987908c2f373c2fa81f5138a1d8413b89d90e5e0c743aa8e2905a61824082431d8bea09dc4ec8dcf138201e403b805300f6015c4e48bd70aa215344de875708b22c042788c51078509de3a98ad8812f23b46e789c1084a025437286ed13aa1aac04b827713921ab46df427783ea271468a807900aa1d54343864f0bce03460b281de812f07d44e289b1047a229a04ac097012a2fe44e887fb063a26e46e789c103ea27145fc89d117a630e44da849d01a2144c3b08d1500f201dc02a807b00ae02bc13b8c27122e22845f88ca108ee1cb44de83410eba17942f386170d4909de057831d1372373c4e081f5138a2fe44e88bd3181630e44da849d01a2345404c809700f201dc03d818b04ee21e4193872d0f821f5c61389d9139a245c48c8425114223bc3728ca10d5a322c4de4bf9863a26e46e789c10a26127c613891711422cb45fc80af18492fc60fa89c5088621e4238818b17e1309e068831d1372373c4e085131a2a01e403b807b0ec6335439e8ccd1379302e5e989b103ea271468289d1052a2f9e4d4819118152f4e03d807900ee37a40fa89c50132025468289d1052626a43048bc081a3098418e8097012a014c13480d0838b07d44e28609013202540c281c495b7373c4e0807900ee01ec2a685510bea35f218ec31d101307d44e28609184d0c7640089d1135207d44e287611a2a015402b874508a22f4c18e8adb04ce3214130835d129e06546c383bf0bce180c352431d9b9e27044e889a91a2a25bc04c8097011624d43968bd30eb61d744ec89c90e5e2024399890111fe2c4457287650ec610041ac8c9b056a0b1428b89b110160c741738aaf16561ae45424bd39b9e270403c807700f626f42818763122e2cb4404873305260a5439789ad180e26c20facc2d097607d20fec33b03f91fee25d80de83eb025c04a805303ea2b6c130826907062c0c068c0d101a907d65e981f513b22f9c3dc85c51a2a025c04a80dd01aa0a1c14487fb09721e840d586290bf212346844e0582ca065a5f3ce0517a6373c5f386e10fce07d44ec8099012e015402982e505f20c72702cbd31b9e2f9c37087e703ea301a6f6c0af0505364e066848897cf27345f381f513b22f4c3e289b11b2627425f3c1f513b22f4c3e289b113a2309c6304bd393a207d44ec8099012e2f9c5e989b1168e3182570c45915c1371e4808b1108012f9e0fa8be713b1340e5758b3719c930860d18284981300640684be780f201dc03d8be71bd12fa66e789c100f201dc03d85130a0638144dc4b5b8ea61ef45ad487988ba116c43c4bc3869a144c5e648e791ce1af25c8c3330c012e161308bdc911f169c32d8b8a865f1b1c5c841f58b960cbc68289d10e5e373c3c385c5012e025402a805301aa034400c81f503322fa21e5c37f0c1a2062197cd0513a21cbc44789b917862e1444789b9079627546e789c11a2a01e403b807b1842140c4de845304c22d7c1e589d51392198c2d3888f137201dc03c807b1b9e27046108503137a114c27e8b371a0a27445e1872f17161734604832e98a3006c07a4c219622223c4dc8bc30796275439f876719260ad44e48c2111fe2b9468189b11a0a274444789b90796275439f872f1b9e270404c809700f201dc029807b063a0b9c130879504fa17d42a6855108a2031c4de80f50eba13d25e1c097012a126c481488f9a0a27443978dcf1382127c5c18dcf00ae014c1e584630a9627544e085131a0a274424f873f0e5e340c4d88099012e223c355879305ce2f0a447cd0513a2373c4e0872f0e7e34544b7808b00f201dc49a807b184224044848b111182324464983590cb227244478551137a1164660875d1b8d30866828c2097870c7415a8c510ecd0f2e70689b91a0626c416985f50132025c19387d1139a098413d827d02de02bc1e586590cb637b43c143cb9b9e270468289d1093e1cbc399890115d62cdc04d8095178617544da834109720f2a706cd031362382e1698c8899cb339423748cd919a1e4a704c513192137b63aa89c89a0734146814dc79b9e270403c807700f615342a889bd1bce13d2681cd03185920266e789c1093e128c40489b89a07274424d84b9136a12bc4dc8d0305d60d346e789c10e5e232447f8ae512022bac59b896f011624d46f68bc308ee11cc28a87150e32) (ReplayFast.packedGroup 6 0x26c658d8b6f080126b60d885fa935321dc491879a91cb2dbc37d43fb95ca20f43ca879109ba085c1fd88e4934b06c4142496f87be0f0a4a7c05f0a95253666f8a310a1228fa0acc159022a24d602080da91eb15cc36b87ac91931b643d748a780a6005400b801311c521ee114807b80a601ea43cc0530aea34c400a8013109300e414643cf8e8a0f3a021c1b30085202632d884880431e1c010400b84d6002a400c6671299010e3c380428ff71d045a74011804a0042010c26b00411fde3a28dc880171e1c00547e7894236ea3e0c08f1c691ede2d38d6c8df71d2c61943598e8a0d62196c6930659108e3a284228c2f114459245f58ea238b22e5c49d194d16c620a8d22867b1c9c19e43fd8e8a2f6219bc5a717c90c762df8d2486131d7467a42bf83ce0afa183c5b71ac90bb61108c1683eb059437d41c58b7616c2082c3a3080a0e9a04dc053002a004c00b88f481332e5404bc0530026005c00a8802812b06ac4f6408b80a62d0203dc015160901e60ca85e680ef0a4c6f4405380a626d425c8c2c80a7014c6f94057815e11da029c053114e07d44e2809b0132015c301870280af015c363805280af04146e7805713aa1cc404a80530fc231e202bc053114e015c4ec85f510f5015e0458dcf138204144d881f5138a014c62f89d1114e025c1c38d1500f201dc03d80570e5e232447f8ae50bea1d2c6198b1b0a9a154435589bd02d613c45808c971bce193a0b5c33708a20d9a045cdcf138204144d881f5138a014c62f89d100f201dc03d873d0ea61d5c4ec89bd0e5e15447008c3280ab186c428405380a601544e8405380a607144ec8dcf1382273421281051362128c04589d5012a185c068cb2d1725022e3978dcf138201e403b807b0eaa1d5c60989c9137a249c49486ad0aa223bc46086eb0612161a02ac053063a07140828dcf00ee01ec02a87e30eae15dc55d405583ea271456a831c80a707d44e28097063a0d7406881051a2a0154029808b189a1e0c22887e6811707d44e281c51b9e270408287e30116126c2518ad313a1022e4e689d502d6272404a86750ce604146e781c50fc60c744ec80d11382109468a808b0d56193c6f38adb05da27445c98b2d0f81022e0e2831d13aa04146e787e301162faa176c1f515aa2712045c9cd012a19d433981c513b2373c4e081051362109404b8341011624d43978b931c06241c59682ed060e222c3e0851907fa0e3218ec1c513b2373c4e089cd084a025c4dc849d0b960d046e789c100f201dc03d87b713aa05ac4e4875d06391ede6e789c100f201dc03d8757063b0c744de45cb812e015c1c38367066a0cdc00d8dcf138226e424e81c513b2273421283411a2a01e403b807b063a26f4396807700a603d44a7431d8aa2111427f8b630b01071606881c513921d6404b83871a2a01e402a807b00ae1b443fb864d0c9e0d9c1e08453188234220e2c0d1139a05ac4ea8753038a17d43c141c5939a03440b589d5063a27443a98105136231840fa89c51a2a0714304887915b2178a18ec7530bea2fba068c9cd00aa015c5db86a5063a172c4e881f5138a025c2ec8659012e015c1c383670666373c4e0842501a2241c47786e50d56330a18ecbb700aa015c3528097070e07d44e2807900f61fec3db86df063a07d44e280970bb22c2a3fdc1f5138a025c2ec87368fcf2fdc16e431d86ce0ccc587416b8cba0252082c09700ae0e1c0b58367100204120b5c105012e345403c8055003a0cd40b587fb063a1f5c3e68725139a275404a865d18ce27220b5c097066605ac08281f5138a01e403d88a7176e1f9a18ecdcf138207d44e2809706ba26e424e833702d6276408283411a2a01e403b807b0ff61f5c3e689cd13aa109404a85130cba2724396875d137a11145b1831c8ff707d44e28d7702091fde19a801d1a2a01e402a81df0ca11f9e36f8b0e82d730fc082c16b13aa025408289a902d6275404a8659020a1f9c04b416b8fee04164e889d9134a276408289ad02d627343fd87d115911fee4ec816b139a27443978dcf1382128c4b7808b126a275404a873f0e66240447f8b1115ca1fec4e486690cd6202468387910aa60d646ae4809812a1aac5e747fb93b205ac4e681f516b2271218ec5510a0616020b5c9d10e5e373c4e08105135a128c03c807700f610945c988ff165a2b942fa816b13aa025432e86730cea27243e08551137a1d743fd416b83ea2714169804b063904164e8826b02d627543fb89d90e5e373c4048104934b373c4e084a30cb2229c5db89cd139210945c986ad126105ae04a816b134a26a64e687c518f1269604b80950cb21f9e32e89c90eb2345403d805705f21b443da864d14fe26920b5cdcf13a22764397826b1012002a04bc09703ea271468a805500ae178432c88a7176e27344e486a516b627445e98c5b0fce26a448388ef02d52f4e68a81f5138a025c2f088a7139a2d6c4e88dcf1382109402a8057176e1a9432c85e501a2241c47786e50d5617ec0b18b4d1b0d03466e789c1094603445c98dca96b7025c5b6416b9b9e270421286e5191e365c35589b113b22d6c3de875302d61eb25dbc1f5138a19643438bb6812f07d44e280970c062732453c1f5138a19643488bb6812f07d44e280970c0a274204bc1f5138a01e403b807b012e2cb43f38de90526229a5dbc09513a9))) (q (q (ReplayFast.packedGroup 6 0x252a3d2c7b3051a337c65a479f8e4215d42b987a90f4a1e8404b479d8e5e00441e486ef0f3a35ca379cccd09311bbe37985750ae61bbc3d1879f0f4221e439480968f4315d42b987a1036226943948267122a18023d0c269134a004a377c6f30ae615d4377826900260bfc5e746ef8de615cc3d087af0dde0a4c4e847a18de615cc2ba86dd1bd20a4c5ac46f38f421bcc69147a1803234243d082ff060233323d0cd0904d21ed42fb828c8de71e8456a8bbb122a1264379872b10911e8617f83010f422fdc2f58bf90101348e6f08d3498af0b0c1fe891d0559256e133807c916f069c14543c9916e0f2439749398c2a0de454847ab8ad2315a1e4c1ab127233ac1e481ab127233ac14682ff199a1eac6a786008f570bfc6668d230db61eac00b849908a223da49cc1ab0e5209a413389150c021b7413382690e561bcc24a84af11ed0f261e48bf6916f09e4008895b0e5e24e41348267115a0e0c45b495b8e5e0a440d589391aae0a2413388b70706256a6abc93903560be41428d8304ce22dc1c18988838309140e04bf997f2005a49cc61503560dfc5678a910bfe1c9c49c828c9a9f1ca413c4d4b86020a2a634c6c718d124561c1803a916f09a4395872903561c3453d802f1522180430786ab0db61b743798499122a01f445588b7003e159432d883f1045348e6848573002533ae180828c8e5f1cbc691872b16f633aa698c291143529ee2d98a7a9a4f0bdc1464cf5870a0bdc17a8cf49a471cbc0088a071a4e09c41c18d230931349e397827913e200443978293140d348e6c281ab04f20a2c693826704e2348c5b34d278e520a22692c21d0e09348e09c84150456345600980171185342622e84989a0b0bdc0458ac699eb00546664ceb88ba116c4614ce59082203266fc5750602020c5dd85f70de6126422e807c999f1b1c3e287b299930efc592423d847a3322666c383070a004c01d4bf7835e16fc00a86db19f917ae5fb80970bd6226a4a5c7ad12961c8424c8385012d33162b9807a996b06c458a849899631d6c6674ca7963e0ab427e8dcc84ab07240e381ff04a9328e03283650905323e2fd81b10131322e0ff8252990b18542ff4c798e421802633c18b04fd0f260d882ff050900461e4801104c20a2414381b1035e0c0401c808b17f30e043794aa1974a0372379cbf908b612621e4c26105120a1c008830101160bfc22e8b150ae61262008c261050e2b1c0d881ab035e004401c845d017e2ccc0568ba5026a0354577830302a203da008c72f035627c40d889a313ae1c3c386870b065216f41c1845b16062ccc24a8499147a28b424d84b50a9a04e452b808b15de105468f8a4b19860d0427f846f113a228c575883d154222f40af85f50de603a4537860314c20dbc2e883c9002131864f88a0718b629825a2cb450b09317e13282631185317610d825287b71ae41ed4c518c1e32c2626c4c904c22b1c1438cab1702022a271c50909c50b3e16882cf00c9311e0658064988312b462e4c178ea61eec675497992f2305c61fc77d0ef6150446e4c3383f60782616c7250509309e0a68301027530963bf877b182f1a5c46e41dd83ba005223dc47b05b20b6c60b447b8e561c8c1408c2508f624143c14c258e56033c1404c1f875a205a60bc72700ca24146934c138b4e2ff43318c4695bf1d1456f405380a6353a605c0531aad301e0298d628053014c014400d80a60032253c053094d237602988dc906f014c41b490580a6241249dc053127520160298804966b014c59a488180a62202265c05309951e060298780962b014c58a4aef80a62bba261c05309852ae60298ab8802b014c00a401380a6004a00bc053002d2fe60298d309527014c54946a180a61a8253cc05314f1129602984a48d07014c341497980a625e24b5c05312d52596029896492c7014c4b148fb80a623ea452c053114923e602988f892bf014c4af4abf80a62afa213c053084d255e02989569557014c555406580a601924a9c05312a52fde029807b0026005c00a803b0bfd2fc602985310a5a01925f7c4af090d0b8e06682e297d71d4c3ab8a4a97d3169c6d74be780a6005c7084be58822105460f4bd98eba19325e9c05317a615d42b9801297a7014c2ba8573002a34c44624bcf8f5e21ec1464bb787d60fb42444bb589421cca171c053190e09fc2538205023a0b8a5cac209040e0a0a5b1c0c917692d6e2898c928ddf014c3d787ad169604e417f8e188c271bbc3094b5980a6005c70b4b4f998a1b925a0c0530a6e14ec0324b258caa193411281de8ef3193459286528c4f014c39e8b01160a3534313877911ba0f7c2dd86d10c992c962e187378446077a313c0530ea21cf45808b05100a14fc51f8543145e1df408d8ad114821a3c32c84fd0e2a1c4c5928a4705062ed439b873902de189c24d8ca315d92c96389870b093e2e2c0b78282961f098413e4b0580a614cc29a88dd10092c060298d4b0ef52b6e02983631b8a17842f2899d07da081c0324ad988160cec1e04acf8c2a2b3a56ac6dd0f692b4e30480329593180c2fd4abb8a12324253fc4a1069a0e324ecc6070bf5275630a8d2e93a30c0417f8de8939b055c2d045918b220c8a4e4c24d064d271602987010dfe093421c8a79114a1e124e0c91711962284672423f85da08fa4dcc1f704a126d6386870b1799) (ReplayFast.packedGroup 6 0x4a1b6ce231b160d9a1b4c7a306050b861b681e101560b8470984530eba13dc3bc801b0026261420a80a709de0da23bcc36d03c202ac1708e1308a61de41cf848e8ef31d742be84f901ea018402f8d8d1649148e01d8ae086d3148c3bc836889ef114c27884f50afa029c277c39f09090db6055875d0b76380a170c75d05c213dc0ec836d09de13c42d884151b1e1de6031877886db0b843ae8981002e13e41b687271b17018c59241d9845607643bc4b09918602042a688c50f2a249459687330946157441140ab961202ac3ab877b06221e0a379ca6514e229ac7088a02894f0984253827a821f29d45038dc107f902ae0878605161202ac6c5810f03c222b43794e018dbe025a456c54d05ea386417384590aba15b42478d15002e004c4538be71a0a126c45682c300221ccc700861b00151bce22c86f29ad735ac50346f39612078417a86f29c470f7419a836698af29945358a0304b2197462b46f39b161bca710ca7514e227bc50280110085387e53980211405383650182590559380648088ff16222b943b287951b812c2605581e1021e362c18182270456175c1448269161137be00880329b8329a432e8a6e815715bc0554d8b810a325c27b4ccd84b20adc1564b918e1e00446c58a7096132e4403f40ab8eb6043c2eb81e101560dae395845f08c200e414440ab8e5a13d427880ab192e0cd4040410f821e384c229836b0eae1e0c6ac877b014e0444188810b01ea0e7c055857d09e21e8c706830293a3098413f436b86d6043c70981e105ea12bc229848f999a12521b5c36b021e384c17383030456089c70f8def0aba1f8c584854d1c320d044a88a771c420e7c24789d10c022d1c2d287211b8235640708e009c43114c7108d59014e1212710c725051137be0878e1306d60c0c70f821d0456021c2ae88f11bdd384e0428e129c3f043c043808308a6325c27980a702c13806388801118ae280a1b5c56f06d523c61ce83e308790dae087875b08a613c464b83dd066a102c4788368803f004c00f410f83c2043c1b58e009c3b09845cb4e0185c213dc700898109de15b42784e0185c23802277c45f08c202021b5cdcd06d604d46e7839f0e4613bc2484981802e004c4c0836c86d7043c17084f303c20daa70dc56d002d0dae09c87230ada005c009836b073e2a7270bc7d10e0931e63a5874f14d12fb65308a6917da29ba087cc7903c2385a053c0a7021d385e70b808305c213e46e7839f1b9a125270cc7450e9e299a70bc45f08c201fa63cc2270456373463c4e1594ee1d926ebc011147630ec52a4d179a2e29d26e7c36b06de006c4c04dcd87320ccc1b54dc194ee0c743ca89251246232c58885cd0eca284416489fc863b29845038a6f1436345c5408a8e83c307846eb8e13002a088c115808b08a637042dc85dd1982373c6e68c9709e2123c18e4e13827204d45e384f30eba325a6e0cdc10b861d747014dcd88a600646e78dcd1ab1373e3908dce9c2319741fe4dc1845637041cc831c9b8316fc0f08c97003a0da40308e111b81381e53b8e0714bd38460b38e0d844e0a22703ca670cb629b26dfca6b14ba27b45328809142d36ee6dd8dbe9be727c414a8a1a9baf07846eb86071be5380e11582230c9d37ce0f08dd707320b8427b8df29c03116427c4dbf9b7e29d26f9c01504560c726f3c7db0e0937662008a1a9baf00741b583670b72177403083dd1b83370427bc139026a13ce279872309ed370600a808b1b82088c6e7c72502d9370600c8015011603d411184f90e5605b25f2c30105fe00520f0cdc103c20e7c1cc808508a600645f289851b9b043c2424be588a6021400c8485021e1c8460e8be5081e13ca087c10f01e907866e084531b9a16e42ee8267010e021400c8309035e1cb40b68be503c2017c07a84f30816103c60e4dcd810a3704229801d00320da403083dd01ea15b427948f1873e23c25b5c25916d537162298160801f003c3994dc19b8a37026e5c757114a1e0a6e4c2cf04f5371613385dd0b72021c00e83090c0e06bc1b3816d00c607826e0c08505c2006400e836d00c203d46e0856d09ed37063918be509e536fe39f874714cd36ee39f874114d1362e5358a651472362c5294b8397061e526d9c1a302d92a962d38aa492a329b453a8a7114ce254452f4daf946628f451a8a3712a228e23fdc7fb14c9362e28987fa838b0f8c1b3402b80561ab40e246538a623272328c6530e4219424e6c7db13992d4e30c8b52931b1d7422f8dd891f71f4c4c688fa9b0b159c2b18d15802a34520cfc7db033d35f6008866d171535de1228d6d85ea0c926b2c24f0c1e07226b1c2d90d321df26acc453130a325c27c42198a5e114c3c0877b0d0e24140888119130a13e464b848883ef1c1437f821903ee186c1284d5780ca0b3c016443f87c610fa691c3e9059d342625e872e95b71b4456d4cc58e5a098c132803a98cf098c6334c858e5209fa614c1630bc52fe62d98609030a2ada5fbc451095e211c066848507d22a4c46e8bef831a0a0a5e7c451095e35e256dc7590f69274630085ff0b6618a24a5c5bb0c9d21e62d986090bf521260728d58908f11440668bee8f530dfc64247a78aea33123cfc70f18511e763868db28e5f16cc3038ada879318dc32d884680230f2439780110dde1c8c392879d0f3e1e9417f83010f4e)) (q (ReplayFast.packedGroup 6 0x13ec00d80f483c30434044839d0e461c943ae8dc90666148c301835d066613f41a08491093607843878011147229ac3fd8a7083c3126c301835d0c1217741f484fd03c2139c5d58c7e89cf387c7108e1318a638421cec10d01120fa42738a951b92006c22f83350739139e273835d1b91139e303810d01120fa471183670036117c199839d89f6044c07acaf701e90e6650b82c914050ce66558e2482e305c403242418b2a0c8a118c03b092d082e302861106dd043608686110abe043404483e90c0a0dba086c56f011213ac118895f1b921f7c08685290abe139c2a683e909fa082c599836e84170ce419985dd06ae182417082411c621aac10f8033041600444528a53147229ac5148a73142e30dc5a18bc88483003446e82410fc90b8611282210c0108c62af82311b9202242a683e909fa0d042ae854b02360474086856f1b760e746d78e0705c225441cc80110ec6245c4888b2d15ca30ec45a8790873b0d042ee8357073a182414180328abf022423e8dc90666139c24a42319b920ce404484e904621f7a044cdc9066a0ccc044855f09e6224c302861115ee373a449c3331881157e6e48335011202ac3ef855f0c0a18441b78061190626922afc7df066a117c00d855f0e4a26923efc56d0ae2005a329c4150dbd157e27c85d70ca634621cfc75d1a6d08c63ae8b088113372467f8dc9066a117c00d80890eae13e411889410f0502266e480ab01121c942b68571134a005a1cec011172228a451c849d14a504360868dc8863b28742518a30821b0ce4199856d0ae2005c3658e30811315bc6e4833508be13e400d8d19021a0ce469b80e10462153405583411bde157c04487df063a0e7c1ce83550b4636bc30a89511c0e386470d8893002236fa449c89311e2127c4f28295141d0c761a0854d12a2381c70c833308be18a418e8ca90022285c5c28c5699530d04478849b09290c7670c831c91e3224c399890111fe2cdc5888ae50eca1e546548d1306d1022600d8d19021a25042ae80888abf02ac6e4845f066a08c419c84f90036250468c810d0abe017c199860f0aba1f8472380870d9623c4726455f81121f6c2af83230492005a6f7c01b066a117c27c8d191c3208c44a080e106720ccc30186091ca6386c7198c7d1bde388450b8c5785d6315a729c4f9021a017c71987dd0646017462e86009c9b1c1410d86009127299452e8a6b0cb6224a18ecb850639224e5328a5d14d6224c6894e4989422882723c01704a2390e20384150e0934de22f82311a6e2c2400b4e41882210543004a6d94da28da670c2c919c138fe5088663142538f65328a131c730a544f44c838e4a320a6acc4530bae356464b8e37810a029a536ca6d0a262942641c72b09f208c46414dc981563722472c8e5163d2dbe58f8b6f163537261458d831b9138d63a287790ecd38ce22c855d09e138b61758a089c5313046bc4e2580f60a2a70dcdf314e5385e14a89f09c2700845004e11804227fa446c88d11e53806134828c95ef116457b4dcd83f605b26e5c10d190534de3ae83bd1a6d0906120820a9a6334c45034dc9835e00e26c7c20105c9362e1558d55825203aa0f6c6eb03da1b920ebc2b1055a084c0eb49818e8a2602677c11119dd035e08c80d69a4b35544df4d1799ca05fa662c00f0212318a584c64d044a1952079c0f300f9256e134895a95df19b41fe4985831a09ea4c0c2c3056123162e181db0ca9175e27884f9026f04dc05345b18d9609246f3452583622bba1ccca6114d229d468b8a8119250da61758a1086130bac50942e194ba29942d3839885bf29a45168a5714de29cc49b8a7483c329a45378a7318a629d2055c0ab05c2175c16f875d1c060784302830883c31d7400e81e10b6204e400b430988b202ac4c285251a4a0b7c17085d701562604240875d1c0631ec3048309118a004c6f78be683c3117c3ae801b077e078216fc2e105be0ccc58485d706d122b6295806485bf0b8430282e10c06349405589850a5e2fc4584813909d6139c2ee85d70ada022c700822b04460874300820b198a22b416f4d258ade2c22456c8ad05ea15b400a4d0784c6099454e4b09961233fe22f8333093131265008c4913fd2eae08d811d05012c26055898508fa114c249498585c202ac4c0c607175d238e1308dc8918b1d7471d87a2918709844b847a3826a01f413480ac8ef30b0c15e89f28a47148c1cf84908a4711641f4836f08fa1242277c2cf04f90b8605582e108fa114c1f48a950929129e1158d2483c3078427d439994ba29c45e68a6a86db093470b42e181560fa46c78bab1b9a0b841b4c1391c36089c115860085c302ac1f48dcd17560dbc1cf845f09210786089813501e902ae055875d03c20b842eb85dd1c060db41ae8e1306ca0e641b482e106da0d740f083631c2602ac3ae85d71c0617741b283990b62004c45882e711c61d14253860500262f9c0088b08894f0db470980ab05c2175c0f085dd06ba0d942b7839988a61d7470182e7178e13c427780e101ea0ef402f81110e6e1e0c66088e30d561d141cc83031186129c6f48b6b10ae248c683860511890e66277852286db02ac3ae82e10bae380c0f08399027216c400b836d073e1de21b4c77b1b960da23bcc13908b2123a1ccc0ab0eba0b842eb81e1131a0db41cf8399092d13be3ae846119fe) (q (ReplayFast.packedGroup 6 0x2eec70089149aa7004c738454b81d63772211c4230a96354a04bcadb0da216ec18080969d330d046314e938022169c7494e9781d60ac26afc6c70f8a1eb26a5c5bf12e108ee11d86610dcd1ac63588d5e884f29ec0d588791a96109a43cc1ab10f13a5659b83368473198411c86e69d2721dc48087329d030d340074d8794520d3452e4a8994622a2452646dd8ade1d6c36e8d86994f0af46534ac98b662b2272ec957031e01926f4ce451cb90ae615c880a9aa32b1c6f44bd987722f62556c6151d0125be5138bdb14b51d063a084fa8883010422045e58c0e16cc2f2474188160cec4b746418316354231fc7410c762ab470a43d58c7e19021e8c3d507a216026aacd5505613a4638e82ac88cb130423241898b7206242f1412f825e0352747c90500ca1e0c10285e29d1b03341414e8b86423a266c783248c7f1c4c31f4e87922e3a1659687328bb3176400d49318cb624c43994e8394ca29743318a709d0306a42ff4b6584ce2d926c3c2ff0f6922e659b8425117134fe36a8d3e956f2adc6c3819500c60d9a73fc6d50cad00ee01d803900fe39cc2ff85bb0dbd20fe2d3883e86df0fa41b74e7d882210542fc421b843e086c2fd4e7b947a29bc5348a61066e28b2112c221044a17ea736ce6d146d39e6207840b183939de487808b155617ea73ac22b0dbd39ce01c803b0bf939c600b80151cd539be2fe85f904521b7a736c6ad146922d645a8a56921f17f443d85f886f30de41ab890e92b3103c20585f8882717ec20985fc919b1cfc4664199840e06622f2c5e5040e178240bc9591326271c40b495592aa263c4e188169cd700ec24c4e659cca0a1a712c3031c49110612381a703910f8e38486ff043e09421d2c66313fd0e8e1d283a307c611024b7c4fb12de13d2734c65b1855399e0c785e29ccb022c1444e638d262d72730c05f0326255a72fc5e70036178a72ec425046e1baa708c7450e9629d26c8c5b51b2130be5758b1110ee30bc7084e5b8e0e3296652870091930bec46448b18026005c00a88b09cb316d433f8e029bcb02dc28a84709ac729c46468a5c9aa7108c6a94cfb8cb633ea3d0c2ff0f41348e2bc8de496c70b445b14aff80222bfa271c44509c50e7e1df839e96031d545804ab984322ae2612c6d11a4616ec3ac86f116961eb42ba8e5897731f3c6b18a79184923ee3e988fb1772229272cc08b0c02025c11186571c060f8456c43fb8e920fea6dac8a91b6935be3a68d6e9aa71d146a94cfb8e8e33ea11ec745047933863a08ce08abf00442af4aa580222a92662c01119891e8636e87a09bcb0044005400f8022003a5b1c05f16c52e2e0088b8a808709ac0214c6580223192631c01118c536fe17b8dbe8bdf1d742f74d59890235625fcc01d17f1304e3a08c1295ff1d2457f44e38e86138a5dac011176927163ed89c4911f00444474a8380222a0a3f3c0110fcd24de00889368fd700443f54d19898234620e0c45103812f9e2b58be689db1d54276439f8b820e7a1b6c69906d9260612c898096d71d145b54c278ad6309a60ec5bf183927662d989d8956312d455848f58eb223d258ac1b1162930ee0088c3a8e6700443994c7f8fa231fa6e5c5b91bc908663ab82189b0b15946c2432d8b660cb2218c7d3086104be0978dca928b0cd44a240538412014a69dc6871a75395604f81d6991b16d434385e1191a178a729c7570b6a1a1c2f785e29c9b0f84351483f8cb620fa724c70919ee10f2723c191182138ce3ae85b518f5301e0c58c069c370fa42f04e1983162ada646ce2316132c240fa865497872f0c38c8c8c9c2708140324e1184ae1c74551827c8f03222c1c9468f8eae1e0434788dc9c0b384c5374df987da1aa2686c5b91a19007e00a801e9bdf0d345164b4f969e1d8a5adc16300712a0659b8b111bf1257e5ad8a811a2523160ff820506451a3e34d85330ef513b64af84ed0d1e23126f6c2fb05fa07826f2c69d0312179a6e7c40f078537263a787b682230444032494f87aa253a69cc18d18212f9e3e38d388a470efc4c6852317cd36fe4ad828489ef13dc6df44e78e8a139a6dfcbc7014e2e32641c74f190536c617f87ae9b5f05542cf4d378ef23442105c05f0415348e3ad856f0f59243e22f890e8baf175c5c64d1981962652683c3410ba92c163ab8b05160133fe5518282838312e442381c106aa341a0e0c8471992348c64341a18342070208ac115022e09f2664c4c51af132a609c8db09907096440e4c7f8d320b543c24823802e208a62bc9b7069a0a8a629c093011e1622610c267184131060b78dec97cf1d7400e85c119912e460ab832696b3004c5ac4437886e0fba5a1c8dd0f05225644a842892a334944db849f137d243e2e0890e929f0f642e64941859a3792478c1f91c0922b6254848291270ddc01d47fb8fb610e437e8435059e341418f45ef8bde064c4af804a8bdf081434385b5031623741dc8b248bb72c6c505455f81121cca2a5c51d0a362f8a291c4fb022624ea11ec2bd047913ae2ed86891815082e22980cf0415139e161825905550e763668704863b10bc382420b97e212220f0c01317cd043629388ac81eb12d44e640ab80c6253a044c31d093e392200dc08907d2043400d860504162a54620401b8156043400d875b0f6a17bc570401b811207846e483330a6a1d5c22f810d066a) (ReplayFast.packedGroup 6 0x302e098828c932326443b14bf18c9e103c32a4bb78da633f21f0c64f0cae0f841e0445d88ba116c03e4303810a021c1814b9789fe292a548ca9104f115d62ba801296df031403e4af38b662e9c2f183eb1815117e22f8af2845b1f6c6d741dd94e229cc5b78a16835b004c0d681dd0daa08b25bfcb4119452dc62f185e103260d940324b59819e14ec24243e787ce1a8a49ec207032d247e73e890e89df16ec1f08ad909dd200e3b18a748193032470e46df922a1804040808a8c8b01942a2823184962e420d4c5fb08261b7a040c139093101fe04081a907d60f841f6864504620b4c13d818300fd1a7e3568a6a8c972904521888f148908c604081a907d60fb43228c5b046206940c185bf02da191c34f864b00b5191e307824f038519160638457091108c604081a907d60f8403fc23100fb01f403f42318b7a11545b841a99a5a0b3c4c240818e52098c13281a91ce61914118808106ba0fac32340818e560204118864518b6191e48f8646846306a4322826504c61ca4739872512c608c462d8cbd0c8e0f8449e423186ba0fac40141a98c1e18245ac83eb16fe200c11881a896ff182430786450d3d2d663958b5901030fb46c9407f810201fc009493d84ca098c3958729127a2dc648a833e96b318243078645100732f4323c0cd1d45191606681a889df191c2fc41a98b7606a43228bb709dd1aa61f584888c8b1cac22b845504fe060c73944ef84c213ba0d4ce1d035218243078b950b7637e4354880307d61b4c322848900262664395845504fe060c03e41a98c12183c5ca86d503522dc46fc8b590d512dc65ca85bb0d1a2a4c5cb872b0c022a5424448038c12183c5ca85bb1bf21aa413083eb04fe12240c1845708aa200a5acc3eb08a2122257dc1ab0c1e0e2254eca390a12291a4dec6cb0d92004a4c4c8370931256e3e988a506410df61be8d20871316ec1c4492f86420c946778d8e91ef1f1c66948b191fe2b9448088711b3d22ae3638db6914f1f0c2b287b280ab1a4402a488185da195a0acc041092603740998158904721e42a481ab14f62aac144838312b51e6625187328f2f09a413389148baf2fc42eb473b8a721dfa10bc791042e1e522f5c4250a062d3a247c5b50d0e1d543bd85e107a30fa4440433d8602004a118c0cf12a507863cc870b0f2d026e173828680ef19b466a401f8aa21bea00bc2d90ef90056511865b1449004e00f8b591122078400b8015002624bc03b407b87a211ba01dc6870b6a395a00fc89103c2007c04d829119d500ae00f87871c49007e44881e1091e1ccc47f8ae5003e208c44881e10056345400b801500262624173874b0e7500de4a98782805701ec57d401f8056007c00a8017002600dc03d8d6480570cf4458889103c200442478017002a004c3708a9d0f0e2e4c015803b11fe182457288ab046215342ae87910e9226f2118c6e11122078400b8015002608c42f58e6b09521b7c221845911ee00a44de834d114e14246324a9d802e00540098d85096a08c219ec015002601ec258833d159d224625d80170026005454e872b00f60a22247c07b091e1cac144448f89360054247473b8022005c00a80130f2a2bfc2a6889108b239aa39cc7390e76188c3f14b2f89622cba441c4c11b451f5e51e851314e919ee758821b0d963292318c551186d152653d8383035618242d98e01177639ca224c2d30d221122271cc45187507ee029811d0b82179c2f183e9066a006c032854903f61d5432a435388aa0d7424480530bcd0d0e3eb8b7084b726ec04b89d6800f2c445758743088a32e43b1846f03e6041c1eb8be30fe60144413888311be0d0c00380b904da096c5bf8876800f001c05085c706a50d0e575844508de0f5c3a18871069a0d0c33d825b0172028404f88770c62138a12dcaeb08de0f5c6ea825b0fd130d63ac8c3485730aec15c4eb794ea15445244d299a5229d268dcd1b14e93ad65208a490cc6290a759ca190a12282a758c21b17513abe04382509d5b182c5b64eab8aca16626f8c7470e92290a4c2c98500c919be3378df09d53064c0324ea783562b3a678c451090530fe4a68a4914aa13fc51d4b7f95e216b433d425b8fb2096c33d85af10ed2d760298c3e88ff0e5c1b3847f053927562d98b4d14f60bdc555489380ca24145ae4039897200e20d0c7290e560cfa05fc0bf125d00e602080db1a0202fc0a580391126068424b83770461224e5bf803980822754680814b0082036c05f81a111260104680814b034233c401c41a18306068400a40398082036c05f833d00722b3a678c45b092905460a88cf09d4b0b4c13d4ea3859e2fbc0324ea18e4a09e274fc5b30c0e178254bc0a1020e2a5a74ecb8b0e261d8a1cdce9b0bc2021c10f839b0dfd3a6e2f08cf70e120e6e1cd8d7e9ce311145254def8b6a24ec2f3819303162c941ef806489871f4c26140d1924a126c0684ae79d0a2492422cae7187505fe01f817f108a22626eeca3d1bde29826a9cd871471354610182090645007e00b801e99d701ec6a84cb181d6075a428c60910a121760ce885d11312b860a583248eb71b3c6d8474199be33aa1eac8d507a91a5634a87028dbb16cc30185f8812f025c1c28ae08adf069463440978ade1b7404b856f0dba11646a98cb108b21d6c09a874115c132c62b786dd08b2354c6588cdf15c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa020bcc67102f236f249cc44518c920de22e8ac70fae069c41b491d85f20c7a23dc47b031609a2458c567165d04962aa81250b05224630489d517b9001e57580071941056625c815891032474273482d8e460dfc258849483132dfc0c480c08fbf03b405647d7896a124a3d3c745194d18fe315863e8f131d1c45846e980462a5a1e4c6ad07911b7e22e898887ef128c1fb44e38a26138a1a4c4a106911a2e2518b688a47099c5c4416d84c605b2016c2610059116e22d889e89db1b4461a445588aa368a230c4ed06d5115e49c80c684d3115422b40c784ce09a203ec0c700f903b6076807c817b02f403e40c1818201f2054c0a900f9115e22b807c84d309a403e409d813a01f2209ceb314190c0613086df050e2b1c18082ff0f4e32d2206c37b0972125a1a4c4450a0e0d2463143a382aa25d21bcca0d088a282a170cc0f12fe36d20b6c18b02d909964cc8d0b00f9082e1938c8b064104363eb8a568133043404b8a5701321a2c49d868709fa1f5c22984610416033c62f85df157e121212ac0990d1611643ae85b504aa0efc29183830fbe0b8473f42558eba16d44e48d0d04c902662da809908a61a2c230821b8eba393c71d807c841b0ff470489f681330e8c0868dff013206b625d8a52813302641d180970d0e19fc7088659035a29c45358a731c3e280c51c8a290a26127410641ad81321d7434585b50c0a103412a8e771122089410d8e7f035a0efc55b42558eba0ef43698881082508362128b4f0f12259a04cc3a30d0e335c04c897d14e1026604b809912fa29ca04cc10d013225f45294099813225f451c40998cb21a1c04b8e110cfe0ff448d88c1122221bc48c88ef122e2284344868b178a06cc267893b01f216d44be8a6b1336273c1068a2906f2010404a8d3f013236fc12a420d8a2612742128c371baa16242aa8553105a1ad417886e9041a139a416ca850f8220b417580eb1999335e4be8a028747025c343810d0cb20e8c5038a0513f627dc70489170e632cb461d43a3812e1a1c33f87310746208c71043a38d121a2c3438011012e04340198bc50cfe335c24d8089008237f41bf86d30745335e32c8e8707f9301e6c18c2100f92c76490823519ad03c6078807c8baf301c061827c821b1d7408684591c75031603e80c505391186229875d077e0d742eb410d8d160434230807d0aba2632230c68b021a1d7449d846101e22c7204cc0130da602626cfc4b11701364e1698c869b1f2bac4808c3a9b0b1c7424f847088d31c6438a876308d21732645c21d1915359e06689d099871dfc2a188048d7701bc03886ba991b0044555ca6b097712ec36fc72b16f6117225dc4bb092612541c2891502721b7c3948e64922b360c48a46df897612541c2849302723994555826704d21b7a63cccf505ee17f448f8cb4922b2eec48a45f38be60a22635c1391ced103622c84bb081930b650d8a5713e2359c5164c1f8706330a26cc4d9012e31e23fcc7f9197117ae3a185ea97cb2f941c28c1c972f2e5c51e4b0b96163232567c1a5159d194e3d3865296f30ebc60f4b5f8a7a229259fc06300be151463f40ad815a01f23a7c7af027231aa26cc74f0ea2290a1fcce7114790f461e8877a87373a6c1cd85e28793196c61588ed1196169c67d85cf02de1d1c47588d50f6e20241e6871111d22b940f083f915662de442b83c90ab213640e982ad056a30444d5897705722a12550c1570fb60c9a292c261158e32ac29249c988b22d7a30cc6191cc51a9e1f682070d061a84353495b84920bec19240f581ea1bbe69a801100660be414387250ddd0c6e381831b0dfd23364f4866313cd0fde5c98b3f16d103d64ed8d35002203d43ed87c707ed03d60ab89db002203d4466832506420044466820100ba31744ad89f1185a1eba4adc0110041233617c83f7804227c207ac15707ee03d41d5c9c914f103d60ab8d650756004c21a83f709fa276c00889ef119a0c8417382f913e21d2c5f0891115ca1e542a680f4919b27bc0ab8d650756004c21a83f709fa004415a805312b60b9c17c830d13e2379c35588cc92b704740ab8e8887570fdc0ab82f712b60c841d5832487ef055c6b28d8f1b0a004c17b8321064a080455084c9174a0fdc06a4aa182ae2ec45504d8582ae36126c7c1571aca256c0098d85886a12d42d149c985aa27224adc15705ee256c29e86970ef635b63928caa9acb09246b6456985f21d4c5cc8be70f5e15a410f80129a43055c3e882d315ea0c9c5b1824d12ca29e46774d1593d6376c4f44cfd944e28947168c0097ff14e45ff40378eaa00da19ac263066933be169804d8fa61e1201dc03b00992d863aa8b6099d700742dc8e1899a70d6c2f3495986b601924a2cb0912b22512646c75519190e6e1cd8cbd83fe0942627c5b3189d3296131826584ca01f2568c7cf14f20f8c3c2843911b900363aa868716022b44006811d1bdd030e061807c838b0e540e24c5b8ad2316a651cea904f50cd63928265164a0cd403e41fb86420c9c10e8252809b1d542da868715a21dec08e8065040a07ec026468d8eaa1814646403b8eaa1a343bd8aa907d200ea62dc56b00252d6e419887484e32d6c13882788f5326f43d44b5b8c1e06ac2de83830bf91f5625f87d48d8b2514207864e8033007400c8b5b0be2178a361c6c30d8a004a622c45d0ba5) (ReplayFast.packedGroup 6 0x128c399890116221a3c530887d0cb237042da8939140e25f472f8d29163d25f650d81911c2d24e61488a7290fb29cc52b84a308da1ccc4808b111bb229d2347ca7314ae128c2368a6f0e6624045888a75095a286a236c7e514e6295c43e846d145a1a3c2e2879912022cdc4be8a3d1bba2fb449c8b05149525f652b8a7308da28b453787e510fa1a3c3cc890711de25f4534865b17ee30b2347ca1b14c21a3c1358c608d1f1a3c5258341127228f4440836511ba1e146a08b97819e241249cc4ff127111b643e826b14361f945398a571bfe11b45308acf147a2e5c1fc849f1d32318614a8c6096470d8474f4acf88f60d8c4408489129a033c4828b230f0911b643e8a7308da28f45fb8df292fb1d544be446d94e629bc6ff8d4d149621f452b849f187613fc222890118c62bac238846d14d21d545678257153e2e2e22e81af158d2b3e5378a7310fa37fc6a68a57149613fc24f844518c630ec4808aeb08e211b45348a1b002221dc2d28b8b08ba2b3c70b4b8b8eaa31ea498c5ab04ba2072357c41d0d5e24c2236c65b0b4e2e2c0b780af08da3a4c12b827e90fb34c453947e38356070a25ac28d177606c400984b508ba15d239ac9e3008627e2085c0c1090d02a6102811900c9006e22980970e5a059c054810b090e1f8c00d8734879b031c3964081970e0a1c3c48cc3010212621dac66d19222444572891711421e443ca82170d6604a4542887d1a160f341a383b49a172f3423a809f1b013416521850914691b162da8d3b0d0e23f42f086c50ca92ae606683528f972f84503403b8f962ae401d4ce794de303c52b4c8b87fa281a03ec7290b7e16f403e8d4a98bb29143568a4298230b4c6084bc1941a140c50c4b81869a344a3dbc7470d5a1eda57bcb031b121044661891494fb1304228825294ef1cac2414a238c2a2f02129c5751b122e1c2b1801280bb0be40ab8b070642080462e825300ba0a143928db089970b4c105827a84df2f0c40a83db04dd0d4e14181930996121c13e835d19490a0e13f83530505276e37286ed03d208443f749b98176001472a49998c2a2d324c4c29d08aa148c0604225844a26e438143538e520d4c652488195260b64440494d8b722622440c543152624140c9888105021ca465288cd86ba179a440ca930326150c48284810bce372c4c4407980c61a6c03c48378a9a2b6a25bc523106d12ce287880c895b19b4200420d8db6004a01dc00d007506e625d8a01096e08344fe866d1a6e1e1c4ed8a03002200cc0dc8451166620920dcca03140227f433689f7157627e422c855d133212444fa8371176a12841a68901120e2cdc4458dbd03720e3a106c9fd0cda1e1c1068a03002212d4019420d895a12cc10689fa896f27f43c3891711422cb4440849b0e66280c25684b7096627dc4fa803313f6144c3cf48818f0e12ec50180111a6a00cc3e48ba516662e0439587a999860a1a2ffc88117c1001e284800685df0bbc67345758ace124a2b9c0c101b5110625c80410a46110406e845d0296124c6978012826704cc009456b8ae615d21cec4350739102e62d87ac874b15ac46640818822102c278400f8ec202040d5800e810302041c1830d818e0a22040c08114ee1d84007860f035617fa040c0810706031c1d2408194ee26f4040830d0ace12d424b43a58bee0a22040c76114ee1b1c68d84bb1d0626f43558081129a288c71f87a9074a2d1c007494d818e0e0c57b894d1d69288e040876109763a0c2518a77137a1b1c68d86ab1a4e17dc57b8c711d691ea63b084bb05223a0a040ca230ec2003c53b81ab08ae1ea4753837f051a1c9c04047a983561ea24a6c4a318e10e763e2839c8f1315c42b6801280b31f6c4de80590f11233617e8cce8f2f1f6c2b185670f1326f400982490e0117b624a84338e4e29f422e431d95220c5e3cb827886232cb43cc430d9a7e2932007c8cd15fa381c3c48d0d1d06322c4668261195626f432c82e705f2341468d800f08662e94511830d190e342c25085250f921ccc75a894d11fe11146318ae515fe2a22186c2cf061a0c72007c789119a3434741826119160c446438d0b062a0c5c6828e07195626f432c8ac70a4a33d40d78eb508ba111424a8b33196a126c5d2840701aa1c0c05780bf001e17b41a08d1e9a7f198c5274bb189922ec2686cead1c0d23363c488cd1916381c1d2829306863a0a685ca350cc628ca511ca250cc6288a3c4c9ef0f1228141498cd789763a0a3c4cc8b1c0e09847568e830f121f143ed8d1b14aa2bf41738311190e375c47f8ae515fe1494524478999161e246534cc385ea0bdc0094ca79a0a2bf23c4c7891c0e1964533c40d082a10ca3c4cc8b1c0e3ab45d28a2b1d0600445338afd0f9233d429282f914aa2c0c75a8c3f1d6e346c3cc8a3b088a1e22645ce07194e27bc6458a18994f381c4668ca719162842653c8cd1c0e198c5098c8b852a322a1d2c3a513f9322e7568e8298cb1f6c1678321063e0554126806498bf316c3d94c3588a2158c61a44338c1a10cc37f4c3589520e14248417d97c619bc0be85d4978b12d424a4bc38ab20bbc3ca4b8982ae1f6c5934b6985ce15225aec49d17852afe2dd821a956f058c0ca4a97994a1cb24ccc37f08b2157424849898b6e01f24beccc316ba2c0230fc61f0bc5253e38a8713129e0d3c6314975994a)) (q (ReplayFast.packedGroup 6 0xfe43e1826b052603d4127861b073a1c04367801305fa072a1fccb1107da1d14161876709fa0d4404b84bb153a1f0c0ab846512b6316a1f6cb110e8a0b0c3b38351012e1d841f68af908250fb6588874505861d9c04b84bb07da0a4454e43ed95f20d421e7c99b12c22a1a1d2c3cf0f5d08d61a884bb046a299414989e90c1e0e9402c423586a21f0c3ac8234879f0bec20543758eb216d4360864e86730be45cd8de10f661c94366833886af134c2c5815b13010d4604b8b110e8a0b0c3b384bb1a660d444d0826b0526109c07a4351812e12ec588874505861d841a88357148e28fc3b383750f8a0a445e04375812e0d442e28b1107fa003c36087590cb2215c3d782e709ce07344a54357812e0d442e284bb16221d1416183fd0ece2b7c0078d330eb21b041488cb7141d0d4658882c307fa19b45288adf14890d2e57888768687204c33a8a5a85bf07c4672804e859b39f46354255839a05a463682aa843726e413941eb80de03aa0c4c5b5043505d61cf8abe81af21845888745058609640f589b701ae273c0ba89af04aa2a3458681890cb213f44e58a8f19c2270c4e38c9d0b6a02bc139828f02de187c4d3425593ae096c3df881f137d06260ba89af03d626dc06b89cf0ec21e1c14789a70c461f54263873882eb07ac4db80d7139e2c441a189cb0e8a0b0c1a889bf15be0ff43b38ce31376196433684fd138e114c3ae89c30b6a0e7c1e640d790c20b0c12c80d7015e0a444d78049008a01a4035804700ce06244aa827302ea05bc14989a7002207ac4db896d1266215c588874507fa1d9c5fe8659001e19b42e484fd139621dc12782551376134c2c5885303ad09561cf860f0182068c0e1423597ce1b0c464840a81af2c4411a82c31622035c4dd8adf137e07ac12a89b6836f183c6b840d7831207ac4db8b110e8a0b0c1fe8767001e13f406b4189802207ac4db886116221d141618259036e26ec12d83fd0ece196427e8189001618246e280af04e605bc72f85e90e4216d46ac418996221d1416181b70ece13f41fe865903d626dc4dd84530526269c30484c1110634640c4899484ab2a6c14e42358cb20ff20dbc1eb136e244c27e8503137e0a444d78293134e130422a81b683d72c440f58be0842312ec4e741eb8a1226ec2898b39137d06de0638890809f172402741338fa62cd2093c45d1665043625d8b30813310742a7858080e3098454f406185c629bc53a80610cda02644808b1100e204343a2880280e329bc171806101322424460890711de24045888b3714ea19b4539830514ae275c4b48127145a128c2128ce7036e281c09980711afa0a4c60189da80e319b4606821109461c4c2d38a830596145c5f187f311c220ec35e807107ea050c34541b794ea29bc030866d05c6026448388ef14e6049c5168ce714ae30344808b1119aa292c229888b166e06dc2d285a714d21d74687826104c906de1088a6f084a128c53a866d060a275c4b48d7d0b9a300c0f4834506b20f3c3f78885036e0e441ff8374824f0b8c0e08126827b1d14541412785c6018404c8127120104ce16685190ed5049e53a8a6f0cda2c44645409994e6295c39987991876126c5168a3d0382281c1498d89160627c41bd804101ba2e1c099406194c2018432c8099091602645308a7500c237045398a3d021a049c48b813d0c0e295c51e849f0b6a19642f0834106ae318c65289c907f104f653a810d0f95049e3988a56813329d40308dc114de0b8c53a86750ce6196404c84fd1a52043406bc39f08a62afa04cca5714e628b43cc8909118224045888425094629d418289d712d21fac2c4812701321d9c0818d4681331d1453a406194ae02640308a3d14ea29cc4a38c3a80c30264530813d14ea29cc52b80d71496335448b8b2d0f3228b40f5849b08a20d2c4ce854700c2122a0f5ca5714e629d406b8a4b1d0e3352030c06114e6004449d83ed06960b7a06bca61013204f4539801103d6095406b82df0a5a0d2a0f5c13d14ea29cc0088a6f14ae275c4d1848b145a0b7c2518425126e1fac2da873301a6178448389090c1223bc46089f119ce0fd42c48235024e239a06bc13d14e6004412a82df0bca1a9204cc10d14c204f427e8099069628b2069c73315c61bb204cca61021a04f427e8d2908a6120c24d8b8d14ea295c28b85190fba0b8c1828a7314de275c4b487331202241c58888ef181a339c10886ab0b66035c03180991b761d9415a81eb0fde06cc06981fa813302645ec40d794de29cc53084fd08a6120c24d8733120e23bc6068b8d08da02641cf80d688db08bc24d8a730e6624045888a751b761d9415a80d3064d04f65398a6f14ae0d042368d29021a17641b18a2d09461094399890711de222c673838d0b66336206bca7509461ccc48388ef181a08bc48488c112022c4427e80990eba397c327816503f21cdc03280d701e22f1c2a6868b027a047c7088cca88db29d4539846d122e2dda236ca57165a11b41b18799145911b65968a57187628f2171c46d0d1e28b443e82e314ea286c5398dc70e650b8e5398a57093e28f4228893906be0d546988ca505c6332249cc8471a6121f63478a2d08da29d45398a6f14ae19643368a6110fa127c2458a3c90fb29d45168a1b14e621f40868c6f0e6521f653a866d14c21964245468f88da29d450d8a7314ae) (ReplayFast.packedGroup 6 0x206051802516220ff43a282c30ece0f640f880d70fe620c45f180090022215c12c826b0af21f6c0ab829305be21dc07a8b2705ce139c5b5815b014a134c28f80eb00da34f2004c011009e265c0218109148a002459c8a508013013c0088043132e04245228761039609ac7028b1107fa1d14161876707b213f405181f10cb2009406b82590af232546748a6d101a0b7c22988770012171470a875d073e031c0404009908207c40c080050012113a0bac1ab0c8d043e0b7817b1b522972084c0a316220ff40f8874505861d9c1ec802501ae08d425940d981b2183c4f640d982f6180c52e40d581aa03642648ba48177055c550843519ee1c1c67c80530c25028e4308259058609cc011804f01ae215c588874507fa1d9c1ec810903d6171405180bb0fe62d544188827021e004443b863305560ac4094809f042603aa087c10f097607ac147882313d9043e25d8b110e8a0b0c3b3886104b209cc0f584fd02ea02bc50b8ab10c0616cc5298b7d192a330c10d40bb85862c443a28767097602ec2318513021e0bf454e410f84b20b0c58887450ece215c1fe87f7017619ac0ba826b05260a4407a846305ce1d840878b891672104a087c51315f6293a05dc86104b20b0c139874510ae2c441fe81e70562027c07087f702520b9c05181eb0ece042432c8175015e1d84135825500220a4c148887701ea02ec2d28821105603ac267810f14162e2461f42bf8fb62c1a087c61b021e178c2f0818506ba031c056425584b20b0c3a2885716221fdc173876709fa12ec10dc6171471028e4308259058609cc58887450ece04241fe80d710ae11ac051821b03ce1fdc158812909a603ac6cc882e8437028c235810907b2008c3f98827017507ae4308259058609cc58887450ece0424011821b03d611ac05180bb16221d14161876707fa0f640e580d710ae0964410882710561fcc40981e70fee298415882f309a603aa10dcb1107fa003c315886104b20b0c13987450ece04241ec8175004612ec06b8857166e1c340088a5d0b7636844098a290fe620444138855158226e20f5c25916220ff4007862b10c20b0c1398175097609ac0f58a5d05262bec07a4213997202ea0f5cb110e8a0b0c3b3810907fa0f6401180d710ae096440987d90fe62044418882710aa26e40eb850903d505d64308259058609cc011804f01ae215c5888745191a265c1fe876707b204240ba800f14b60d0c31587f310222f8c4138855137211ac05a834a82eb013c1618861097629ac1488a1504b209cc588874503961d843b384fd191a09ac70280af10ae05d45588a6c82eb0584087c7270e5609a40c282551b65013e06b885710c22c443a282c304b20ff43b38ce305960f6410d8463021e143c027827300460bea027c10f099e086c5888745058612ec3b086e10ece0ff4336865904d605bc02780110de6297469985bb0916178c30489ed174a1f243bb404f821e215c58882c303961b84671874505961d9c1fe83d901ae143c012881110aa084c269884304b221dc02781b300860432087c35105260d44087826b0ec22c4425d86e107fa1964336874505861d9c27e81750596338c42b82be86a309ac3b08b110976072c37083fd0cb219b43a282c30ece13f410d817508c60f641658ce301ae215c430825912c21bcc52e8e1f0b6a18242f1816f04e6042417dc7f31022209c42a89b882eb004452386f308b205d210dcb110976086c17d8a471472325417ecb3914a50bee10d8b1103961b841fe866d0e8a0b2c1618ce30ece215c008810f05f628f402182bf857e03fc4c0821302b6316442942bf804a2c441fe866d0e8a0b0c3b383d90596338c06b885704b21fcc40882df1062210c42a88770302084c05282be85f7043c0128b1107fa19b43a282c30ece0f641658ce301ae215c12c894108462044415884f1086084c1498181000a0afe0ad8d8a83d72c443a2894105861d9c1fe885704b211ac05a887701d604a40f5410f80222c443a282c303961d84370876709fa0ff41ec86590596338c06b885710c2096413582730526008c08480f50fe62044418882710aa26e423580b510ee07ac17382bf021e292c1cf8c06857f0bc417982bf1d2d07ae2738b6b03d60afa10dcb110e8a0b0c25d81cb0dc21d9c1fe83d90596338c06b885710c209642678cb90a1e2a7451e894913061fcc408880d0022209c42a8043043608d6588874505861d9c28783fd07b2035c42b825906ae0bf20e5cb11012e0d440e58235073a0bea1f6c15d09cd084e3a282c304b20ab44c0821302b90e763a282c30ece13f41fe876104d60a4469a8a15082619b4260898914210bee17d82e709762c443a282c30ece025c54e84fd0c2d0bf616f887685f72c440e5876109760ff4535866d14ba09ac37985b50eb219641a8885709ce2dac0e680e10c9e1b5c36c8c27002508d625d81cb046a0d445888745058629ac3e380970aca0914532865d0ed213f454e84a908a212447558483072a101421f42458eb21f1c36883a4846b0b0c3a28b1106a208d43e3826b052603d43b382fd18b60bec1228b0685fb1f1c04b82fd0eb2378217ec4fd08ca341211ac3510f8e072c58882c30ec209ac671829313d60be40ab8b07125e0c846bb824b184e0b9462d801318be0474204859e83970d4458883fd0cb20fb411a862b001e))) (q (q (ReplayFast.packedGroup 6 0x20400d89a701ae26ac14889af02ae03ac4e58733120e23bc44588a90d5602344eb87c705f235dc62f408d8d56006c4d3808d01261ab44e381ab0b7618045a683710c2a389a086c5bb035618045ee8c2103fa031a075c0d713560a444d7801b0176269a06bc01b096e269a040c01b134e02044d78291096e26aa040c49b0036269c06b89b30102128412989b681af006c4d380410f91028e063835514ed010e6c489b68037006c108829304c226aa00dc04700d60124034804500ce006c40b80910126010c0b7810d12aa169c05189cb0cb6173c59b80ea814712ec4e780a3021e274c08684bb139e0a544d78e1d11f2348405780cd01ae26ec4df89b70e6613fc2228bd4821f011c024806700d201ac022810d12aa12ec4e7804302de006c40b8091011a0a4c5f489ab11a221340de819b158d0436108810d13ae0a4c14a89ab16a226ba086c011008605bc023806b009201a402280670036205c048808d021a272c35688a911da23a44258ae5037a30040cd8c6c821b180c02185b305260a544d589af0326062c6558d57137a2efc34985f90636178413e8333017d03fe46281948087010c10880470092019c034806b008a04a44aa801b021e274c07f8817021a0ad413d4129821e274c07f804700d60124034804500ce006c40b8af30122024c30189cb0cba034a087c29504f60b4c4d7410d96261cca07fc295135e05dc4df8ab101af05dc4df80d7189a26ca06bc4a101fd006e00d89d30366035c021810f16da273c2dd808d012604a40c08733120e23bc445810d06e20e441bf89b2821b16ec40c85f9021a272a0c0c9cf093606044d98ba5094226dc0c4c1571205060624d85bb06fe22c448f8496825326fc0bb89bf0e6624244608d2518a6153427e85030a2626ec4db875d08a6263454b410f935e043c14a89ce821f035c5b640eb91d61bb2021c9ab0526084201dc67f1b2216ec35f8cc10ca20f7456c88188037035c2dd80eb138634ec343848f0bc20d0400d89af0f9a273c0518431137e0b4c2f7804b137613f444089b7088a127c631401b81d6270c2dd80d7060a04a40d980d701d6270c00d89cf002216ec3438d3b0eaa26ac36288fd099e193c12d86bf0085006e3438d3b0eaa16ec5f9803b03021b1447e810f1532006c61c868c830316ec094c6870bc234ec3aa8e531289043e3438d3b0eaa1b1447e8a99021e058c1b58188821f16ec34385e10bfa0e5c58540eb84220a544d780eb052626ac06482d3100903ae14a89af0b8a1d542dd81b30fa60a4c4d580c904c238741698953006e1cb4066827b08c223c42a283df0ca9035e108810f01d606cc14a8293135e26ac70e8b6304c2254c65580d70511043e075810f042226fc14a8293135e26ac1308cab025205de251849f136607044db412993a626fc399890911823494629854d09fa140c28989bb136e1d7427b410f93a6011c024806700d201ac02280eb12aa06cc0468093021e273c14a8293135e26ac5b18129093613242608733136626dc483834d0f0104a61308cab02ae16ec09486590cda272c30687db0ff635945d289cd002605dc06b8e40825309144eb873f04c232ac04880930252246447786ed139618345638683174a035c0bb412984c21d943b182b5190e26dc2848b391375043e023804900ce01a4035804501d6255404880930c1618444e5866d0dda23b447588891622043c4d9849b097e315a087c57f080226ba086c6ab115104261aa848681ff03344db40eb8c0a273c0518605139e0a544d7826109d632ac14485f1035e06c406b801304fe09f40c982cf01b3077c1db865081af17c40d781b1017e004c1dd865105da07d403188e281470a4c4d54081894211444db406f921a0672027ce85117d002623b8c411b29001652b849f1479000e0e58009021a072c25d800914e609ac001804f1a61000e03781b3039612ec0048a730022028c01280d710ae2c443a282c304b2295c56f83fd0ece07c41ec87f305be20c443b8081000600140ad8d54809f072c027800914de02ee12787db1712330c30780ba814b12a42ce406f8396013c0048a6f097629cc42b8b110e8a0b0c12c826b0ece0d6407f8a57055a34c41738b8880132c443a28009036603644a080a4801301bc004826b1a6903660378b110e8a0b0c004876709fa215c12c81b3014a03fc156829105ce185c50540a580de0044588800907fa1d14161876707b2028c0f8802501ae215c12c87f305be20c443b808105e60bac4bd8109000600142a5408196221d1416187670146215c2738b6b02b6134c001406f809e028c58884bb07fa29ac32c80d9021e0c744f640098146009458883fd0e8a0b0c3b383d903e2035c00080090fe621ac32c84bb009e29ac182810f0531002625d804f14d6215c3a282c30ec2096413580f90a3203fc52982ad0fb6055c1738e8a8003215c588874505860964135876709fa00240008519128203fc14982ad01ea0b9c12782bf0c2e28c2000cb1107fa1d14161876707b2028c0f88011004a035c42b82590fe62034408883110822154040800b03660b7c43b80010212000c002815b05560ac417980ea8007028c58883fd03e21d14161876707b2035c012881110aa203442087f31062215c12c818117fa075c05280eb00de04a41f640018e8a000403680031316060456f8bfd1961) (ReplayFast.packedGroup 6 0x51e5be8d7e80db06742d986030bc20d746d4832d03fa25ec108870300da093c0328195194a175a076c0c5034a06742d986030bc20d746d4832d03fa25ec0428d7f0422047c0a3897701da2dc20a3c1fd12f6067408f81bd12e6063c03280ed828e03b2108c603033a0cb40fe897b0976266c00882cf06361b1c0f88032818b180c0d2819d0b6617841ae8da9065a07f44bd805904220194062811f830a062c4b981bd12ed03b65b780ed023d08460fe897b029e1f6c1268205064d06960ce85b30c06178423c848108fa07f44bd819d0976266c1a98977052607c44b9406d8976266c30185b31cc2063c4bb829312e5011e0fe897b033a011c0d2806d091608444cb87d1065a180c4528e490f0a09345494211834a262c023819d00da122c094897e80db06944c5804703fa25ec32c86910d0e265c4c9806d0f7a268c35682110976266c4bf84a3181e22347174211833a013e228804e80db12ec4cd81a51316011c3488997120a03e40fe897b0d3622943438993033a1a745498659002201b449682190efe261c3928753134615443568bd7124e23bc44889731a4608e44bb8acf05c1069602381fd12f6067447d87d30a721c8c68481a50f0a1a4434d890509520e8a0d2c047033a07f44bd88fb0e460b5416b84a916fd011e0ce81fd12f612ec4cd8011131e06944c587d3098604cc29c89871326084c4b9821112ee096411882770ef6268c3928047132e196c356821b12462f741738c80808f07f44bd819d034a262c29c87d304621e144528213008e25ca118c1a51316067429c8211042625cc11a8245046206660cc816704f10916678819c8463084c4b981fd12f606740d2898b02661f4c0d5864707d6229411886a2846b13040ce421b8b4e1d3425d899b033a004459b88771a26110c1a088ac842712ec4cd8211052625da108c19d034a262c29c84c103fa25ec3e981570b4604cc67780cd1a422e541f341a583fa25ec0ce84bb133606944b982931c1625da0fec4bb133607f414a897283fb067418b8b0283d71854548419d83d6260c483888b033a25cc0c6897f03fa208c4c741fd8976266c2508031006a370a0f5c9830976266c0f58bb512fd07c630781ab13aa0a2a0f5c19d03cf06344b94019803217f20ebccab137a323a0e5c5b304c218647308d56833b06744d184bb13360a4c14a897712f614946538ac715fa261c0438385035e0b9c36f8127131602245738afe833b072c4bb819d03ae25ca0efc37f0b6637f430386db0bfa337c48741d78976266c57e829505f225ea0e5c19d12e606f625d8293133506760ce898b034b067c18e4129897604a44cd419f8976266c3078615132e04a44bf419d930612ec4cd8031006a15940cd897f09420674304898f069a0e3c44589071769067625d899b130615940cd897f094200c401a819d0e4e11745fc856f034a263c4cb85fb069a1b441c789931d2a221a0cec5650fad066e1bf8615086613320c6c61506fe12e42f641818eb21ebc3d68e030ad505de19c82f90ad60a1c392875a82530e1c251879915ba38ba087c5630fad006e581801b01af0ddc06340c98b7216dc08540938c0e16cc1bf85fd174e058c048c45d0929023e3068eb117521c8410e8b18811b0dac07880ac81031d143a88a4880d718946b840699cb6101438340678a36350a000c0010421013e255872e80931c9c614845c808f10e462840458a6e067a021c88109120d941ae88dd12e900ae34b88a480370a1c5658d890822330a000c001135e0a444d5801b168e269a000c001139601144e9802b0f7a275c023804301ad011e04089bf0036269c24d84a3093e26cc4db845100820374249849502962e1c2088012808b00044e58081137e006c4d380450936128c24f89b3136e148c22e849500820ddc2b94045821e1ccc12d8907008723bc4458046805701240158081137e006c4d38043008a126c25189b3050e0c4c6804049810226fc394872b0e4a01244528043018e352402284a306ee26ca024c7250036269c015824b010226fc00089cb0122024c3be877f0cb22a4c4db849f01a5011e04688a88057006c4d38081008e275c4df80430002272c047852308ba00ac24984b907ee26ca015c01b134e020402389d7137e010c02482870e4a00aa024c01b134e2e1c3c489bb137e0b9c6618aff082224a458188c112a100ae5c3852308ba0c7c57082871b4a229401580c708223522023c2f90ea62e643d78ae1082a21ec1454001810226fc00089d30fa2010c0bb8045811e024c0278586808701ac03480670092011404980470a9a2e644eb85511b5626ec4db845918ee129424c84b912aa0dc44d98a7f15ba1e62000c0c9135602044df812913ae1cfc0008dab136e144c1618042800302044df80c9135604a44eb8177011e024c000858682ef006c4d384a302ee18944d94001800222f20bbc01b134e128c22089b28087023c0498767123623042c48585093e153402141298036269c127808f01261e1c3e28339123a096c2a682b50a061d0c2338766821f140c0c040c9810226fc00d89a7049e098409489d318220b4c06487d116ea06344b28cc31aae10bc08741298036269c01c8177025106060278c528253023c0498733120e242444588c1054616241a08513108e26da087c01b171e269a075c69b19dd035e48387328103)) (q (ReplayFast.packedGroup 6 0xa4c4f1829114fa2832086c4bb148e00442a68c5b14961e443ca86ab05ce2e240868c5c887f12ec523829313c60a445068a2f0a4611745c38003120210fc03f87d6887f12ec5238c3b147d0ede25d8a47076e126c39940c58976291c24d84a3093e287c0628a2e887b12ec1488a46886f1ee43a9875b0ad631ca219c4bb148e0a5425b89e2886312dc4fc442f86fe0eea098c24f063e2bd46b881311379076628187ea83031b043ac87b911ea06043d740c9898a03220c0c0970d021b043a78181002617045d981d8844b1a44728860303262b42048c4b1012100ee2d9803b0d7e0892048c37f0c1a306c048442b86723212213c7250749108e03a885a883f0eb428384dc82b3056420ec52308b9049648488c111fe2b940924413887210d46618c6488170db453c43ff849e2e42082c1570a7213040228c7f188e04120a6c5bf0b7a02fc6a540dd829a03721fdc83d02bd0f965f283850777117424c43a78a261fe461b436395ca078202bc34100ad0d7e4918871124a2284285847101fa137a1aaca3b14aa30fc64f428584fe0672131cb3b03e2225210ec411051204e404541c984c6377a0d1c6931c3505ce03282cf023605ca05bc0b5016e0c6a034c24f0c1e01a42fc410b88a21d542578ad70216227c1e6410b8b6a17042e180c10776042a0a8c0cb02a103261b18b530e4e0322082c80712c5028e02081050026069c0e481c7043a01941af83a707ca028c142410580820fec032810506aa071c0d18572838f071c0ff81c887f70d7c21583a687f323fc57280110df504f625d8a47149228bc51f8c3f093e04f21fbc6b516390fbe24e8ac287db196c45c863687cf1d4c3de8d1d16962f4c6f687b085b7046c16d827c87bb180c01d404d914a01321edc1d303a20bf21eac65b14210f3e2288160877736342a08484876b16ec1da43b7819a2ae46338268876b1b4c32b43a385a62fea1cfc1d505310e7606684c512690e5e2a0869706be10da183c383060d0a0e066819105050e461f18e491d5e10f21c7c05f0d2a07fc4ab43778d8e2b221a9c451019a12bc1a9433d9d52238a17fc2ff06790d664408bce86af2df44de89ad00250d461b283ee86971e842b543438b8619520f6c4bb03d90ce62db85b9017d0afe24f84b7149d07b634f8a6482071c9439187df162900c61a5875314e615e45ce8a4712c21cf442b887111aa0d0c31e8dad0c8628a433083b1075e07b419c825d124e24a447788c10062141426a8231056500c621285850206039c07282bf0061040e15882b3020608c21a5c75314e615e45ce870d0b5a16bc5eb892310e20d0c0f68a2886871c8c599433991aa21c462181e10e1a1c3c17982f10c8608462fa82fc83db291c529873d084a0ce4538875314e607b41088e450cbe0eb41ea88ea83db19840f688eb11d22354572863d0e1a310a19cc65d1a662d3a108c9610e7a1d4c5398299063a0ebc10885050bea1c3c38e844d17ae2d1410c8923020608d47074211833a08c410881e104be248c42b82b2863b139427082550a0a069218dc21103390c5e0f8819c800300041e740318002351a003c0310002001a0bec00102f90c56018800117a109be018800104dd0bf6000803116f10ae600082b885f7000433742e18062000437442df8062000455e42cb8002345a15fc031000237a211bc031000208da151c0010062156a14cc0310002212213fc03100020f6a13bc03100020fea12dc031000232ca12ac0310b15094e000841e849700c42234245806234f211cc0011b3508d60188001187908c600080311ab9086e01887c0843300c43f64213800200c46b7421180621fa20fec03100022a120f8c001006220520f3c03100021fd20e0c0310002203a03ac031000201d20dec0010fe501460008050834b0004406419f8002202a0cec00117c506660188001179506265a0829c823f329408f412982722ca2076c2d3099607ec0768725002d047e05f827c818b03146434109800200c428484450e7e19b44c8876312222b9441e8bd7076a137a076c327040607ea062cca50e560334084407f8ac6159c009406d82ae2ec2018c06d033a00c40fe81c112f501b601884bb133625dc14981e6808f32a42d04031806207f44bd819d00fe25dc0368997008e09846b38d2d0d4e2f3a03fc06d132e07f44bd81bd12e6093c307826b006207c40cc87e280db25fc03f806d12ed01fe4bf8129131600c40fe897b033a01fc5d284c1031100c64bf80310252262c0ce845100da25dc714897f00620674094898b08a212a4036897716b207f44bd853702ae03344818ea3174901b6094898b037a25cc0ce84a908a207f4129897a806300c44cb40358f32000c480403192fe01b4018898b033a1144254857512fe01b4018898b018a00d400940c5986a067201ac97f00da00c44c581fd12f601644de819d095211442d88439006a16342418d8d152a38c201ac19d08a21f5a018c98f0976266c023899f03fa25ec3cc8901162200c44d180970f8a30944c3800f19a900c625d899b033a128c3cc88ff006200d4483888b072210641c7834115ca240458880ed018a067c4b981bd108e25da076c047133e1cfc25d899b00221aac35f8791132615ec64940c583fa25ec25d899b0dfe1c0c18a824f12e60a4c57e897680db16cc3018da9018a03b44de811f00da) (q (ReplayFast.packedGroup 6 0x171c1a382c505c10e9601e8097141e2f0450c83b712022c441d28e34876f00f45078799079628221d2c5bb0eb2098402d43758eb2025c2dd8c750272316c0458223005e39fc19d83e083eb1d6436083a50f6a39641ba81f51b4d0e9636083750ad6088456443758cfe0dd21d0c4bb14e229946098a5c81030e8404043a3817a02b21d0c0971c210e763a484e486f712ec4b08a6501d20394127420f841e2e6219cc2990639005600a8a26866b025c004431d863a1404270432789fe18c218dc63d07b618ea0a6c72902990c6607382ae8623282c27f8a0e85071054204859a84f712ec539424f87620eb418d40438912010c1b285df168508be0cf8896801312ec5238009141a0a544f18009141a10f45a389f8843f098446e802d1309058e13088dd005a328a096c1af12e2117458b80be81a31ca4652827519a5013661f8b1e80370dec009400f8b6e2332004c0d1025a083c25d8a470012003c008801b148a1f4402685770066093c3078cf8809b04b400489f90272013200dc12d041e292c25d8a47001200443708735025a083c525816300360434521401b8976291c0088bd7124a2cb400d420f9a3a15aa0b1c54d025b00244fc84bb148e0a4c4f181ab0a460a2c22e8cf5093104362dd81ab176e0316661828a801303440048a430eaa3044563816308ba01c2037c7c51abe15ac3678cba8073062c668400980120e146534009958e18ac0078a3f0976291c0088009035e292c22e80d118220b4c01c816f018a291432585b315fa0b9c63c8c010c0e24941888a1e8073003c56381ab035e30446538b030d922cfc36e8196803712ec523800f147e1e6461d8a1f003628ba004c34b001e12ec52380390356278c004829514922e645064039807228345cc80d080ab10743eb400f801e12ec5238a0d052a0a4421889e2807310f456389f880572ee43908054801f00ac007824100721f4c068404d8976291c1498ba313c500e60ab800f005601fc10f8324801f003c525811f17d60342007c0d102ae1f4c007803913f212ec523829313c60434026859f085a330c5d1400f8976291c01c89f9001e29243e9806f0526278c0ab810d08ca167451784c9176a287a037c659001e29241178a450976291c01586ab007227e418280111202241c47f827b166e23bc572815512a624145218df1148218dc5eb8c0110021b9c1fa812d041e108c037427b8cb2003c52487d3045e291401586ab120e23fc4778ae504f6167c20c86e484f71f4c1178a450976291c008853f14f2254c6a88a4305ce3002120c22b02721054009422f805600e44fc84bb148e26f414989e305ee2e22103c7db19da0132051c7250e461264146822b00fd00ae068802b0146291410687db045e090410385930df20c8a120c22f014629143ed802b08161e144b28155064108be0518a450fb612ec523803913f2229421c86970e0a093c715420d8fb60834452853d08721a5c2cf83190e0908363ed80d3040e259437c8cdc840f10e43ed89c5009a1bf412040d38fb6102c3c2822d12c9028e05180d1801e2922051c7d30dc200ac25d8a47007227e40088b070ad2292c5d18020805712ec523803913f2028c1498a4913c61f4c17c82f51986055c5258d4d0056291408680d10832101c216859d114a013424d83270cb208bc069410d8fa614e429f8a790a7a0b5432240d18976291c0ab859f0b460344086402b8fa6093c21a8de700560ffa0c8c677033d047e3e388f717ce08341d240738f8e1c9421388f717ce083201cc00f149230445248191148200a452187d305a612ec523816f00721e140398a2f023e223c6908a4480730644141872302de29040148a430976291c3b8820704f62914351888f07d6126c01c8483145d0a0e3e98029158a0e8c103896a84f734840c8c7d305a623ec3928ea50326064453c80eb19de0554348820a81d7019453c80ea827b153465a411f8976291c24f8039147d003e00780090146047c25b8824823f028c0048c4d001d00e625d8a470942313450f400f8012028c2198a0c8013047c52080a3007212ec523827b145e1d8461f8a3f093e1ccc4808b3715d60cd4004834d143e0a0c007813d0796291219ac2b502a109ee0668d671186058c563411f8976291c01c89e3052a283451f80a3023e0ad41678151145e0edc06683651202319c5888269180a30c20a8c49f0a260cd208fc0a30976291c01c89e304c20a54506827d04f600b419c818b067a015e08f835b194e2bf467a845d1a3e126201cc4bb147e028c523876102a228bc61f849f007229040c8842b073a24045758b1118622ddc15a86590742015c2f3439d897630ec52343359d0e30c201cc4bb148e28fc0a88a2f093e1d8461f873312022c4458f80388507127c399890116222bac59b84e31d3a11a415a816f19fd00e65068745147e12ec0a88a2f148e127c399890116222bac59b8761187e028c3b382b500120d3401c8a1e801300242374151897628fc0518a470ec2054450f8283019a2904040879912022cdc588839d0cb2003c21f8767056a09f45f78729066a211a21fc4fd179d0e763b08081019a1d8c68884fd056a09f4746872b02de341c2444151873a028e25d8a4713f20a4414989e3087e110450689f90886185426281510146052c6804443897628fc5238035143d110621f84bb148e) (ReplayFast.packedGroup 6 0x1d1c35b86b90c5a138407380e5062d130e13d822105d6248c0f086ab0a1a0b1464484bf851e02aa14cc27b04420bac223832f0e461d1c3338665035a08fc15a8775087e0a64491801f03c21c3c38886b70d7218bc31682ab06e721d441985f5073a067c198c0e703f90a6617587470cce199411f88570662067418c829903c10c663a3862f063209fa14cc925047e1d1c175833105320d166648158866321c442b85f501ca3a4214cc8d510e2215c3a386670b4e095438e825f04ba093c32182a7073909563328667034a067c2d382ab055a18d40e981d501ce0a6412a81fd068a0dcc198443f84f6088417587470cce19940d6823f0156096425d8505033a12fc42b828f0556333416281d505320ca421f44bf84f60884175892303c2362413f8b0302420e1424344bb84b20bac3a384bb1246007c0f0870f0c5e18b41558b5b09b912ce11085c519ae07dc255827b0e8e10c43338665035a08fc32c877d12f21dec15a80ab09fa11ac54985410aa2080417584bb1246078435584b28977096442b8871055633340cc81d508960a62259c7050e0218346b08b028957171466b84370861129612e837a89471d3443884a307621372251c87110ee057c12e829887ab28541ea8a1287cb0bfc36d834b07c910c60fb8aab0cb602321bac26104f205320efc34b0c721ed456a8741002507660fb865d1555047e36887bb0f560dd437840d786fe306c0934077809a0cec055404d80ee01340bb8a0080ef1f1c17c8073023e1c8c218404d85f202ac4fd804d13ea07644fe80771876035a03bc3351202083c58880771409076602681df13e9035e4fb8b0301ae0a1a026c0ab13f60be437083350f3224041078b11140a01340ec8837189108763928723092a0874249414d8b66053224dc0111705089e563822715f911ee03f80548077180c01d41318c1e04c2081c1af0205072e30381ca808711ec021441f8e9a107a24bc4cf0a8d122e267875e890f133c2bb4485899e15121e2c4cf07890f0626783c0878f133c1e340f7899e03da004c4f90011120e278800888ff13d400440f381e60022078c0f1001111e6274800888ef14c4004446d8a6a0022077c0ef001111ae297800888d314cc00444678ae20022232c561001111862ae800888bf14ac00444598a52002222bc52700110ef61de800888a715b400443bf877e00221dcc3b900110dae1b58008889f1164004444d88a60022223c7570011110e3ae800885930b24618431b8e9a0c6a018c757006100ee33f803a82070e0c081426f8e8e09ba220c0870cf50d7e222835e83af18340eb443f818e09e221ec33308fd10ce331895e88630d2c3d2442d88ba0e8a0a8c4a102a110ae30d8e5c80872204021441f888a107a05bc023016d0eae3a48bc280bb1f1c02e42df8fa60eaa013c02705bd0b2e01282ca84cf099c5bd44278eaa2ba20bbc7c502ed01f62d9807c845308a4329437d8d920df2211c4ff193d05b62dc816c883b16cc42844199a6209ea0e2c333038903d607a82c4838f189c0404041808218540e3440989e6002219dcd350483148c22e81ab04f20a2c39480c707062d9c1208498844713ec00441c78356115c51181c71a562f720d3c52308ba1f5c5e2807f034e22dc144822304561ca439280c70676195a203c60f1a9e2d321ffc72913490fd62898b5c87cf12ec1f34031897600c2171c4bb05c5018625d8060800312ec00043eb8976392a0eec4bb03b90f8625d8d5287b712ec6c343cb8976358a1dbc4bb1bd90e6625d8398874b12ec7064389897638f21bcc4bb1c410d5625d8e1e812b12ec04a434789761dda197c4bb17390b8625d8d5a858b12ec4f6423f89762582110c4bb142d085625d87e483ef12ec53241f589761f720c0c4bb0fc105a625d8a7082b312ec51440c3897628e2055c4bb1405023625d8a5c80df12ec3144067970e0bd457e803280b712ec5298a3900b612741e58a2880b712ec040802f060a1f845298a711472016c033827b0aa200243ae85550aa61534289806f122e2444450886f03ba0bac15e81590156038422f808d194a2dea055c4bb08b20ab4157871d04be097410a846f1c6600041a38a5c811b11643ae84fb08be13d41dc8ca501560194061808c82b300bc04bcafb006501be25d8a5314e237ac51c4067897600bc13d8551001211643ae854d0a261c443c685bb1b4228a4033889d114221bc48b87a680cf12ec387879f08de29741a086031b21016e25d8a390a260c1402d85bb0d7e368451482bd0ece245c48d88a111821e7c2c08a5d083219fc0fb83dc80b712ec51c8513005e239413d404d940a140c4fd403d82b20222017c06f09da1b043ac85bb0c9e025c01782ed044205a40318ad90ad60eea017c4bb00de13b42dd8181007a019c0fa8759012e0024197802f18d215f419d804d14a629c452e8d33145227b458f89171142327c1478a39047e280a026c305012e002416282e112022c44026877915be35d44f2404d812e329402d804c85c31ccc69a884701110b1604b800914aa297c51589ef0f3224045758355051e281411fcca500b501be3ac80970d0a309437b84ef047e0e22033c4bb03021d64033806f142d05461a68c6280cf1d6403781f50102004401e8097141e284450c8bc1076e0e9448088ff06f2282c5758931093e318c0a8847100ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc2388b3d020e15542a9830b03fa08cc14b41dd84f60bac11041478396058c01381ad0cb21d840ec851303021c4404681dd0d5637f42d98603028e1bfa0e5c3010509014602888df0cf9058e013808d03ee0a9c06182590156058c0b481d905de072c0d681690a260964055871102ee2bf413d82e70aa209b45ab41cb818606b424e81cb02b10bbe12c80ab04ae089c227816105832b1c6558cb482c7096405580578b660b4c60881630316015a09bc447026d09b6388871d0e361c5c492892311422c44617847119b609b405542a7804e0234152c25906a602aa142c2590155067e1fd889c82371d1c64086b9023505d6234806482370bbc59581fc81c71c3c13c40698e8e0bbc13f8792804f171403481f7095609ec2188cd70cce19942d381ad0cb2046c013854d065e15442aa8553089e0a94055831901c6232c0ba40e38156113c0fb8747047e21cc46b80e305560a9c160828481c702ac22781f7047e074c0ea81fd033e03e416083a501c2038c23f8223000211a419480650786373c201836d04b90a9e159864301c20ea411142a584f606b412fc551065e08be130825e804f19640fb86650cce171466b8431095601a408d8463004e02ac05881b7968e04b20b0c46708a6004a096c26115fa089c5638cad0259048e1738afc804f09ec01381610d721adc35587470cce199432d85a7035a08fc32c82a7062e048c14f87d1036e0b140bd8869033e07f4090822f118e2b040ac8a670c1a2d2466183ff002508be2d3886f05560ad415241238d721adc35587470b4e08fc42f886510de230415582b3056a0adc1608221033e1f440db81fd0f0a0b1409184fd0b0a0fbc1174317888a0c5c14f416184f60a9c0b0844f04f6169c1b188c702eb0a7c0ba8b33158205620b0c5a702c206b2153c5a7035a196418c8161888a13fc13c402784f6199c2d381ad047e18bc01382a702c2196418cc2eb04420c5e3e882b1888e1df43bd846911490a9e13d802705d608843e882e70b4e06b432c870f04f20a1c27e82458e4a1dea013c1d50c5e09ec3a386670cca169c0d68659048a1c3c01382b5056e08843e882a58f0a13f413cc241058a0fbc0ac80b58c1a035a013c26b04f61d1c2d3827901c20e9443988cb10c60a7c0ba886904e602d401385d084f309ec13c829f02ea09cc05780b70652031c14481af08ba02b214fc22105330a3c127427986c6217a0bac16f02f605d41624245847e26a43cd8245124a0674431886902f6093e12082c4836f1f440db4211831a05620b0c747088a13fc38f89a9115e0bc4179821109b9046e0fb82590156095c2e2827b0b4e06b411f811b0442093c0b0825f889e073e1ba872c82c31c4438e8551039d04c6127822104b202ac388871d035a08fc0b088dd0ef613f423485510262007a127c2210e221c740d6823f065e111c0e7c6fb09fe04c20b0c2210e221c7411f877d0f0a0cbc22384fd0df604c6251892282370964055846301631f441698b0f18222b143c28131088e046c24280631bee2b1a034c5c50862335c0b081f7095601a406187d10cb21e14549824d063e330c7218d8880d71d1c35b862f098a2d6c12740698186258c223832f0e4a1c8c39087d104f61d1c3338665035a08fc32c82b50eea0b4c055825901621aac35b862f049e21d441981cf058a01ac034424f85620aac0728230839f05ec35b82590cce19942d384c50a0a06741188319039e21ca058c259018609ec3a386670cca169c11f82990e1e093c17882f304f20b140bd81cf016221cc457825e85330964061827b0cce19942d3823f04f20b140bd81cf10e622bc14c892503c2039c3a382f101610a663a382b10c6a0e720e7c8cb10c617440e782728163096407282a5037a0bf4413864311ae218c058425f856218d40ea831c849f1d1c3cd89a91246112c42b82ad073e0aaa0b0c5c519ae030c127844708d611340b0813704be35ea09bc483026e002212fcc99192e38dc23f416188d611340b0424f849e030a09fc141027e0c5a12ec0ab068e101c162424f835a12ac13d8551044207dc3a386670cca08fc175824f1246007c0f0870f0e221adc35c862f0c5a0dcc12ac2ab05660ae4198424f895609ec11082eb035a15442e28cd703ee1d1c3338665047e196442b887104ba093c12a86350996097c26f84a505560ad4259425f89fa13543c182b5055d0956255827b04420bac0d68551047e07dc332866704ba0784492824f11aa21c442b85c519ae1d1c21885a70cb2190c26381d303aa13f42828339063a1e0c0cf832901ce0a9c14f81fd087e09541f888dd02b20f1c1cb425d90e2215c2a887470d6e1ae4317862d098a14140cf81fd01ce0e7438e82b2849f0a642e28cd70eda1c8c46a887110ae12ac13d822105d606b42a881f70e8e199c33285a7047e0784492824f0c86131c0ea8505063a0a9c14f843f04aa0d12127c5c519ae0a643b7887110ae12ac13d822105d606b42a881f70e8e199c11f8635099617d425984d50566097c12e824e896706b413d855103ee1d1c11082eb10ae132c43884ce853308840fb84ab04f61d1c2e2843119ae199c33285a7035a08fc32c84b30e420cbc22382eb05321e1427e84c310ae21c446a84c5098e18d426584cf89be129415582b7191202aa265c71d09b60aca263c64309ba07542258338898b) (ReplayFast.packedGroup 6 0x335c07b860300b2330c07c40ff88ae117c03240d181fe003c5af8cd70cb216cc06840ff88c602a400787db0cb2047409480910b660d5c17b814f0a92167c57e8bbb175a10e407f838a8253180c08ec0a9001e196466b8157040d044e4de820c81ef003c21a87db0cb21b2420586ff0c06335a068c11d0c0636a40d18e128153003c32c80a919ae1f6c03f82f5049203442c8878481a3229421c85b08153180c00786590f2d01e63ed80a900f2330a054c0d10fb602a40a7813a81a30344089801301ee10d411641138fb603e60a7832081a31f6c068814f01de05c2068c7db0153004c03cc435045a019436480fa80d7180c02c405181de1022013c84706ba329422884af108e35e41f484971756044c0c5842c801f009c04685b300a209ec32c80a9001e180c6d483770d8e178436e8079080a01aa03cc38f0e0606fc55b400f8152009c04685b300a209ec19a81f70cb2076455581690cc2197c3a980d1001e179c07c80c702ce01e40ca805f040a1e0c242830707ca18e41e240f98ea60262007c0d1058a1d4c55581ad03ee03e430385dd02b2109400780c701330f940ef400f86821d4c19a81ad001e0d6c0618101088a13fc23788a315d623bc45e80990ef61df408e848481330cd411f87bd0d6202642c4813f044103e606887530b660cd42f18129018e059c1ae835b01f20652094c7530b660cd43968b7b032a09a403180f980be121474740d18b66182443c81ab14f6178436d833305fe031c14640c9851e0882054c051060209ea035c3951afd0146013808d035a07dc32c8787015216cc09482c500d602ac0648051003a19040c58da90bc6076455581ed0c0e05a40ac8baf182206bc110821502da2e7c3bd81cd006223aa064c06b04c202aa028c02703ee1d1c05480c300d602ac0688659011a16cc0d6805100c6064c6d485e70bc6076455581ed0c0e05a40ac8367039630dc19488bd188a03242234051804e07dc05480c300d602ac0688659011a04042d981ad047e01440ec8aab03da05a4330865f039631142238445020e22f44918c37013207840ac82310c0e03e44494107888e08fc438819900610146013810703ee02a4061806b01561964046810102521e1c02885b30c062df422e8ca70c0616cc2f0818107c60e6c0e2849480a302342d986590c0617841a086e101a206b411f876103962df46228447088a11bc44e88a1107a17d420f805103e6329c11082eb042503463c3808d035a196427e851309fe05a42238b430f061dec06882d3042a36a40c58c448203030c0a081ac80d709ac0948027011a16cc05480c30f0e06b40fb823f0cb2069403584fd0a260f6427f851502d2113c02884470f061dec3708aa7079a0854452835b00f101ae013808d015204a43c3800b0e1e09ac16285b3018606b432c806b089e0774301860703b22aac0f6837902b2111c55383cd0ba60e0c0dd8341020206840ca82050f0611e424c41bb884a127423788a311de222c37581bb072507763c3812900d6113c1358027011a16cc32c81e303b20de422385e103ba174a0f1c08d058a16cc1ab8467175a031c655834680d707dc013808d015204a40d280c3035a1544035865f083e2aac4388603117a172c06b8158834b09ac0f1866b0cc205a45558e51032a059c5bd406b835a154409480a900161c3c06181f70e8e009c046823f00d6180c3038aab03da056424e8c37117e22f445d88a110e22b946f284dd030b07841d7823080d708fc0fb81ad0aa206141108787025202a4005870d004e02342d980c30e8e041c32c85e302de06940ff816903b20b0c0018be106ae01ac49189171232244409081e110c6236441e82f110d20bf426341ff8b6617841e881ff0fa207720ffcb7b1889077639580c70666307c73785fd0452021465a41a58e461c9463c8286830b0adc25d4147835606a2094c659004e023430485b30bc206ac53d83330619036e24580f28193197c33080310c6a08fc4388129006102a657b80a8818316cc3048e66815303240b48027011a07dc1ac80ab009e16cc11081ad047e196415b80a909fa2a4c2a0846b0a86078c2a884bb0cbe2aac301842b0bc22e94240847d01b502a61ac87870cb203043bd8783042a32bc72880a9079d03063c380c1088d04a60ea8338818312bc1e78b031b1211540608385177604a424340c9804e19640ec814709fa023406487870ec2060419686031b5239240ff806501960f3a0a3c1f70cd219ac0ec8221004e02342318107047e19640a380ab07320b2448b8863068e0b1430d85b3065a36a421585e102de061407c835d04e602746cc81a4828f1e1c3b08181009e10746d4832d0c06051a0e5c32f188905d632c8da882c711b40ba4107804e023408382a50185051e0c98390820f009c04681ad0cb2041c0a0c49d02b200662d98607024e37f41bf8018820f095c013808d035a051c0b4810709fe04c62238130820f009c0a38169039609ec0b1871104ae1c5c04681ad03ee07740838233050a227457281410f290a163308aab0e3a1964136c46f0682313a119c2570135077638e8257004e02340d683d307ae11bc57588bd0b02050619785510263113c2e9410782d209ec110871b035a19640ee8259020e1b8410a8130820f1c4438e823f0cfa014446d88df10fe0504034886d124a24a449588a11182)) (q (ReplayFast.packedGroup 6 0x2abc59587950d6a04d40d584450ab2054466281f109a2067417d817d02f22f6c6de80f90e3607941544025976a24045758b3709421d24012402385d6008a09ac755031d008e00880a702d6008c09a8b1b124a2cb40a281a4826b16d43438755022f1aac326864f1c4637440fc816514f2012c622811704ea0652011c0a7004606840088b21028900964a787150e260d346b48bdb0fce33142908671004a04d20d0c16b0349008e0d080a702d606940118295034e279a011c0110eaa051447f8ae500460eac0c7c44f031e0efc0638c22828b2ed414a81b080471ad435981c1107607c40088579052a0a440a280230363069c4ef41458af20a8c37d4023888a2ed4250834d06923a04480890b198a008c59b87ff05f6051411b80f9061506ae222834f0fe106a60d5806e834b0a540d389e082271d544a981128343029c14a81a713d5029e05381f71426090471c412b8522281a053c12b04f6029c0a38df28257029c0d284d90d5a04ac38680110442003c0a382eb058a30ac47588e910ae2354572863b0c7a2f2414781d103aa02ac13081310ab20ec4094412b814e0694356812b04422c6c49388ef001e30ac16281478b66182443c85490456051a095c1a102d604ac5058bb511fe2b94600802185ce2da40108afd13e504ae356812b16422ed20d2c4d902d62aac6468a6f142a289c51b814b094206945738792834b289c3558aab02d628dc2508a150e6623fc572887902430a5468a40a782d6029c090822104f6030c1ed808d1012093a0d1c447031d04860088121033e2ed40d0ca09052a0a444ef84b713e9067e505812b852a0a444f084b713ed04864808b371cf623fc5728901166e33f43568c0106d20cdc2ed40a789b205ac5558c8d14de28544ae8a27146e052c52d8bb50942126c1a685a7120223fc5528b3710ae2b940b7818917ea2c6c333862f0d72029c222826f198a0672053cb1b0a9a13642bc844708b2113c18a847f024204ac0538ccd055e0acc6b582b504ae0a020c7c46108b2113c24140158b9e1f9c00a418992de28da0bac09906962c5c063416b819a05ac0b8c221053202aa0b3c167141d05ae066833a82cf0bac52b414b85d629ba0a4ce790769050645a8b1a827f1bec6dc879080872e5c021413b8682344a066c0cd04c2274413e820515260f3a09cc74b093501160ab84c1008904d60de88b28223111c3bd877f0412120c23f8aa9022104a60fb800f0c7a074c31d823f06360ebc1bd82bb0766000208ec443077e170432640f7829603da08bc5b318a903d62dd86d301e9044e32683b900c903e62e685d50b5607bc1654009877e002207bc4b91a0103d61de864c81df16cc5be40e596fe032c0c440a585ae224a051c445093e13fc6c78470812b09ac14980f4810b0a3c162408386d631f203cc50b01ca067c237400f801e020c1c2856300f22eec1dd407980f210c400780830ac607640b483851136021c1f28095010a17c405188fb060502161f281a918361b7a041c083122a020c03c800f03b205a42188a7b058a021411080a504c212fa052c00f010612d2042c8fb0e461c9424c828d036201fa041c079001e07640b48083086239d404280958b66180460e8e310dbd021632c8383018e17cc2d985fb059a01243eb408385fe305a03cc059012a335c30180a50b6601e4730818f058a0d1c05540798cb2025466b800f00b216cc30180a501a2020c07b8079010a1cac07785f71816159c246859a81df196404a8cd70b66180c02485fc810b19640078059012a335c2d98603014a034404280830d8e313c64b807901f229ec2fe8c1b156e31f42458465081203bc4ac80f281f3021464b85f70666031c396848b08ca102409a828c81ef19640078059012a335c2d98603014a034421c80650292020c37a843b00f2313c2b3816b093210f42ce40838b66180c06880830a1a09443808703087610e42cb8c4f02d615d2068c9bd0a1a26b40098435197a1c0a052c09502ea335a04ac0790cb2003c3e7878500b2029410282d9040202ac1a382c5012a183c0e140a58cb201e400787cf048a1e14052843900ca045c08c828903560352052c65900f2003c3e78245014a1c1438489bd0be2302c2cf81390519029632c800f00b21f3c03c8785014a0344123801300fe167c5a3814905b9034632c800f00b21f3c12884a7015306c414540a5810e10d436487050dfe0804307825080f3003c03c84350d92021c03f84171cf211740874079801e01e42c6858f0cb201fc2b380a514f2090c4de8704814b01ac66b407980f2003c32c80a519ae116429e83c514f21f3c048836f003a031c3eb87270e4611743be81af040a373200ec01d0b7a0e0c22e833e814b01e400786590122313c5d68bae80d716cc0354079801e14e429d8537177a12a4249406b8c060d5a02cc00f0cb2016406180790a72335c29d85370a722ef4254857500d501e602c80c30152003c32c80a501a20bd4661830f062610d45ff8de719ae103c1a8807881a3003c052814f0152044c00780a5029e19640358cd6814b016406180a9001e1f6c05240598152003c3ed80d100b203dc2cf843519860c8207bc0d10cb2003c3ed80590f0a335c0a7806a80b30344054800f00b203dc0a78595137a034a07bc00f00b229e412680d10fb60c8c07b8cc280b3034400787db0cb2) (ReplayFast.packedGroup 6 0x2d40064017804200940d6816b0186005c27f81f7011a0fac00680a1036e038c05540a182d600840d680c3011a13fc222800d014209e405540a1804206b40b580c309fe111413d85510e8e0234110800d0dc209ac37d8925124624a41af88a10e3e21c44608d45084611c405084dc802f009400b8170814f2ccc5c08158804b009400682711be50096010816b004a024c5058c3b141d02862c080a1075e10a405c88291131009601287490182004400686e1004205ac48088ff12122bac4388ae51182085c07e8a0b141e284c5088311083e127c2118581024a098a049c093014e30ec07ec0c107f1024e0b58092814f008405340c1804a15440108a0f014f0a5412089e4810b03a40444033848200ca012c33b002f113c2238261039d003601280210442005c10a80a7001a123c05586090109029e012817101820094046816b018600840d68017042a029c07e89251142108c0ac818d025903f60108025035a0b8c10a8017014e15445e4822081830094060817081d30dfc60e81268183005c355875500e216ec22e81af022e17ec5a3806e804b004400b8021042a00940068ad3091d010634387550c9e193447e8e231ba1009601082e302d601040128a0b093e03046388017042a029c19d40c18676009450a802105c61acc020816b1416284461d88ff15ca2404438849f1286004400b82151602071c05384fd0aa2111457f815f09ba318c11a893101d20cac10c40258082005c010816b01822494596855f18760a5401289e081830104008833b002e008410a82e3003e029e580846d08d223744024093852a09044f040418022005c010821505c60104006848f13f61824005404180420b8c3a5816b008223fc572809302ce2aba020ca0f0abe0a5402089e481271aac0108a51149a05ac5188a0f002e08540538a890abe022451089070126222c371838d06e233cc0d48b72814f16ec4cc829513c9024e5da84a1069a240468184fd16020a444fd401780420b8c00b81ed035a024c49388ef001e2aac1108c2b181e08441624093814e0084171801703da08840a382c5035a2f24147832f0aa2024a053c02105c6005c0fb81ed02d62aac110808d014e249c4778e69058a030c0d6883f0421029e00b8aab02d6030c0fb8021035a0b8c0f6808d107e05641108bc90aa2113c5994093845e02aa015ca0b093e283a00bc011004205ac01580171416283c422802105c636e450784d90f22051c2a8803300d309840984017805600840b5801700d22ed461d803d144101a65188799143a00f630380d6802f00f4008802105c623fc57281411bb600ac26c8021042a0b8c1848016807b0a5412089ea802f004457f8795088e113c2a6811108d211b403289050182005c019402b80220084171816b0056029c04982e30056029c26c801114a225745318a5b029600f424f86650cce1ccc48088ff15d6215c5728b1b00d2046c317819d057208e415582af01fa3612053c4d90022250c5078db914262854508849f0d5e1ccc48088ff11aa2b945598c9b1242320415081d503fa092c74940938126127c0448167149e29340c68cfb13c9024e573802105c6004414a82411a2900f6171802b09b200445288a630296127c39988ff15ca2bfc3ca844f0a9a296c2d38901166e18740c4402b802228d451b8e6d141628cc2ed82eb124a33ec59689e1007a1cca010c0a7053e029c01080ab0056024a053c021014e00ac19d40a786760084049cbb91d4204b2015c02b0449008e258845b018e20b405340218046008409585b50d0e1d542588dfd0c0e0dfc04986d31a76116c090836107822c22095c023004212c46fe860706fe16cc2fe84951cde012434e890514f2054c14140a78c0e0dfc60d8c448047008405380228243113c2308490814f029c59786d500fd045e1bf8cf2814f16ec1bf8c1d1c62117403f84cc804b16ec7534023804205ac258802304420094055828f058a0dfc30a85ec804b05ac0108023011a09ec11082eb03da2aac0fb800f004a0b1441a83c90a9a113c2664025970a029c1818e748047008c0128418814f0dfc053402380460cea053caad00fe066a011c02314220a5425b89e6804713641c385790046282c6dc8a13142a0f5405389251246249c46588d511de2fd460a87b715661b9437383f303a6074401f81b510b9029e00881231801008e00884d9070e15e40cf81170242008c47f8ae5014d048613586ad0cb604844928923124e232c46a88ef17ea305414a87b715661b9411d83f302b605fa090c6ad1ba5045e14a84b713d5029e09f854d03360482012c4b71be5008e51a8733057e0e22010c0210442008c05580a7051e069c16240238046029a004c72b0012031a010c0211436029c095802384c22e2c6114021814e008c5048025022e004401041178b6a1a1c0b58a0b14122ed447f8ae50eaa1d2c08b8aae804b05ac5058a15176a23fc572890711de24045758b370942250c00885790ec228441a68025028a248417981650f2204d40d584450aae33140f88151046105961798011142a05ac5058bb511fe2b9449082e70ec215e4012834d12022bac59b84a112861acc3c781f1026a06ac2228079046205f40bc89f3170a27720a8c2fb0dce07a46de41458ec215e40b58a0b142a00941a68bb511fe2b94480885715d62cdc25089430022))) (q (q (ReplayFast.packedGroup 6 0x2bdc0028011018600a4055801515561c3c386870b004209ec02181ad0012003c0fb81ed0066056424e8d9711da23ac47988a111aa230431d863d075207540e883270262113c06383290706007424c83410a9a11cc01280b680870904011800c806716cc00a8dfd06fe181c7378c1b082a10ba014c00d15ee0034107800500220234055801515560904162827b005206b400481f703da0fb4015c05502b100a6120800d0f922ac45d28029024e035c5998cbf1811005600687d1002a0b4c608802b00f61122015c00d002a098401982f7137a00ac0518068802b0014006801115ee012c061808d000a004405881ad01561c3c386827909fe0052016c24101222092002c043001a00b400288fb16be1f4c39181570642043c661404381720034016815700860034016807f0009010e006802d0fa609043c28043104901fe3e982410d3a23ec3b981fa8087003416a802d000a23ec3908607014900160168005008600343e982410139010e01680051a420032015c00d05a600cc20982f500fe034a002c00d005a1f4c120809b0a7204cc26c8005058a02ac04682e102f609640628aab005618dc40d88c711a22b94469886700860a740f687b7015e2acc26b827305361e6a062c00d020a00b2002c09b001a00b40828004813702e4002802d018a047c04d40c58172001404680c301560fac02180051556090416281f70c6e231c469802d0f6e0ea406284450345031612082c50c6e320c46340b9805a02c6006815704820b7c036882480f71a440c9878502e60fa46274033801a304416987d1048237d418f824d1bed00b6016803304c20034051807b195601aa051cd93001901ee016803300d300346088261048201ec0584037895e00da025c691001a1f4403586030b66313c6b683d0806f1c9405c4033805a10dc019402d800a2aac0d680a3010609ec016800f03ee00dc2a88bd7124e23bc6cb80ed02b100de0518069018900b605180c5001a30440c9818b04c20b4c3aa804b005a00dc0b140a3800a00341f380a2818b00341078005011a003413d80a3182205bc06281ed001e07dc1f58c1902463202062c0a30482003460880578eaa015a051c005013709041aa4083800a0f9c0064043804209ea020c14f05ee0c9200ac00d0fa2111c158869912ca058c5d04009800a00343b08755002a00242e285b50216015402083cb0da617c40624009802a0014055810b00861c3c386800501860b14046817b0eaa06b400685bb00aa05641ed806f174a12741f78ac109fa13fc467844f0ffa31e42398287015e04bc004405584ce049a021c00506a90056086800c800b00840068055002a295c0718005010628f470e8c11015e062c0518042810700141ac80e2800b00340718055002a295c5378a611c3a3044057816f019a28f400280a3111e111c5348b4700af09840754015801a005402b80e28087111c0414037801a0b4c3aa86870b6a012c59282db07be1212016c881001a0b4c0218782802b003400a8a5b01c60b4c608802d191205bc5318a370b4e1f9c0768a26802b0154008800d01c60b4c1308037191200545268a59146630ec47f8ae50136300200ac00d01c60b4c6448037182205bc70e80af00aa0054076cac7035e049a00ac0890e66223c4808015146900de071802d8eaa00346088e1d04c20b4c02a802d1912254c01b80ed11e203dc0c3834307be355a07bc8f1017e065c2e080630caa12141df40eb81d61ea2076c00d05a600b401b89530eaa304470e8d39043e060c1ef80bf0b822c92075c5bb11e22fc40a4893c803707ac07b8b870035038e02a80c1802200ca00acb37144a005438c8e80817308741434055801a1f4c02a81570f922e946cf8cc3160e1884145405580aa00345c3807e81531f4c04e402380462092050c00d0fa60b4c608819304160554075409d82ae03b204cc461089e1f5a049c241012901ee5bd893c8093330c0548012805700343e985390266111c22682b111f61cec1048e4d114a04dc354400d801a00863a9801982ea1cac04c401787ca0d2c56d400d82d6008400680170032012401580c300f602347288afb11fa0f7203dc0ab035a13fc04b870d01c50126130800d002e1a040db8b610c06012400f402b802e00340158afb1be500ae0088019001a005c31586e1004205ac0498a0b141e0c440158c3b0aa211143a488ff024a09da00fc6bf1591006600b800d003e0064055834715f60b1200fc33b0033003400b86810eaa1afc2dd8427023a193c1dc8ca511ba2d0c236811303b607e405f8280802f0034010816b002e1a4400c8101003200840b5807b0442003400b827b018611140d684ff0aa207dc3a3823f0d22313c1a0846f05d62274572886f107a007c0f0841f03321c4435c86b704a901ee00680a1002d0096288807a8033003400b8691004205ac00c8025001a005c348802102d6027451e80b914ad027626c8025001a005c348802102d603f404e80b989fe1ccc22280c0813b1ccc0108a4f141e00940b5801709b203f42228011001a1a4448088ff15d62b9458d83ab0c0616cc62786ab04fe0d042fd8c1f10420a442378473035e027428580b881fb28c4505855105d6126a060c90115d609b200cc01901110286227813100d6031c2338b16804b005c034833a802f00840b58025035a030c00b849d02b2) (ReplayFast.packedGroup 6 0x2bdc0468045122e232c09d807081472bdc12080a28127010c15e82e901ce015a044c011047d010e0088042807b00f404986a1011100ee41185b30c061afc01d8d91038a17e2052c4510952039204ec5bb08a22d9404e40038c82000a051c12d000502865e78002804f009c001409d84ca000a01cc0390005026e19e8002812f2c3c0014093929a000a044cb710005021e6758002810b2a04001407d859e000a038c847000501866ab800280bb31f4001403d819e000a019c261000500460118011003300cc001401180ba006402e807d002200f4030406f8d12014201ec00304c20a1c563803d05ce06bc044813908ba1534039405d803a000c008807d00e2157c47f8ae5048201bc0308261050e0b9c02e86ab029a33d42fc40718006329c206841501d1019e04386d301b1012604081608023000c008803384c20a1c1138ac7060632b40d7801588ba2c5c0384011805a1b84008807d01161b241c28085183a1174033803312d228f400a80488117329c001406780060984018828719562b1c03382e7035e04e422e813c80fb000c228824100fa00dc0054067800602246538d8908222c0a032c0030116180c026832d089a0194067847709120d7404981af03922ad4619816c8093019c0b08072800b000c3018ceb189e388c301804d01fe36a4627836b0b66002c068846500921024032835b0009025602383908127000c65280f10159022e301804d003f0f74176801e80f31b1c1f288a680e7000c13082c080e3000c57e8ac7035e022c05f87a280a7113c029405f8006181c2d9805306d606bc0c589d90c9205b2029c003088601c2028c00304c21ea422180f4809b000c2d98e60809303fc2328050808b100466a8a0e806b000c2dd837d194d00c6001826106ea075a011c3010005008622785b50886002a00ec003189a007441240138006098402f82d1022a391c0fd400b98f6000e03c80030032025a003c4a908a230d42ba80488007002c009827b012e06b40038aab0156010c1828823058a00f457b815906aa030c212849d000632543878513117a23ac48b89670b12367445085550aa6379410d401b8ce61084039401380260084011803500360252011c0070026006c04a8a07003206e200dc01d0025006641180228027030417c804d00321c945ee809480170be46b98018800f002c0038013015609741a386cb08f60b12009c33b000f002c05d87db0062055c0038d65003613040228ba501be037406589bd0026019421a824d01f6168c0298aa08017002c03cc33b02e1002e0bb8093048202ac04b8079001e07dc13d81ad047e010c00583fd0e1a1c3c04789110a06154441e81990bfe1e2c12d4079848201e204bcaf7000d024e12086ee80832df445587c508820edc2b58cce806302ec3ed81571aca024c17b80410642035412681190061024e30185b3137a004c2fd86dd086a06bc1c086ff0d4202f406a409181023112047c44f00d6119c24c8383018e32aa03cc3dd11fa369a004c00900f1020e0048128800b001406d4027800a009a040c0050915016e002805a80ff00141d04061800a018203dc009198d01de0028cd680e700245a7406d80122f32034c00904a501760048aae80af0024156404b800a07d2023c0050301010e0028168806b00145024033800a29d2018c00505c900ae00482b28053002431e40258cf2064200dc4bd0c1a10ec036801b168208241018707137a053c023401b8fb61834036843b1bf62d02003c0050012006c0468169000e2aac0618025035a0fd40154025800e00cc012807305f22f7402e4025800a00cc00d808d02d2001c555866d015600940148917119600c2019c01b02e100a6002801b011a05a40038aab0cda02ac01289171222232c1aa80330e3200a42e640338012096440e810d07d500c6046870d0f3a17341628029831a0f82012c00515de05a200dc029004a001c00d8093000a002450289fb1402144c24f8a828037006c014c09313ed006e19d801b004301dc0398bdf0129006e0498009000a001c50289fd140e2804336801b13ea12845c9834d1506240428d851d166e2c4442c80f9036606e200dc005000e281400d81b8800f00c40bb80210186023400380b507c200a2018c0050042088400381ad02d202ac06185130592245c45088cb00b607dc007808d016a0564211844f014d00a600281ad02b212740b4851301560904162802902f61c343878aec8053002c13d4021800a001c05a8021146227dc51d8035143900860108025812627f2010c007016a024c002801100ee28144fd89f5069a10cc04b89fe803b2e1c23d4015802200743994007800e02ac0488241058a2e943e480c8801b1f0c363802f0c1a132421d808f0e0e1bfc62d820312d61662003c007002a27da003c015001a0014502893f00221b843998901000e026200ec0071201005619d80bb01290036250809113e900260408005801a0904002870b0e1a1c3c008823f002a2aac004808304f60984608801d014204c40c581ad0aa211746228b61001e07dc0f6803302b2365c47588e910e22354018810715ca17d431d81d10a02061200ec009001a005412080a9001209040068c110246007402b8015000a00440468009001a020c608816f04f61c3400781ed1832078200ec005002206b400a80090106097c13d4009801a)) (q (ReplayFast.packedGroup 5 0x18fc38888cb11de2b9443783a900ae0cdc7348bc901c20564162854d04461c847534013889e022c2298072801f010c006800900220014000808d04f607b40078221095a24644778e69049d003e0008011000a00240068043011a00cc13d81ed000e022c0d68453189605642128acd010a23aa006c001002207da001c0010086001400881d88003005c00c801d000a0044021800904f600040d6804b001a05640018221057a003c06180210aa20e9a001c0050022010c0048159035a0004009809b127601bc28185510006030c0808445064e0e9c45f82b511422a8c04b40038002026c49d83650006022c0318066801b00140218011009606b413d8001009e017c0618551001a08846f189111bfa2b943558bc8801b00140008013013624ec5914001802e00440448043001209ec046866d04820b14315800f018601540ac83e100a611142848abb001a26d448b89110e3616a42d5810907ee232c450886f0aae15640bc8dbd08ea07c403a8001013e02cc0ce8855003605743c7802a801f00dc019809c80171174005400d8022010c004808d01860f84284806c801300140088aaa800b001403c800e800b00340048603016a021c22e800f003e00cc01d806b00ba159c0408bad000a03cc1d186a0801f0044021801500121b1c36e800d01860cd41bb801f0442016c00781ad0a262ddc48b88a10c0616cc4558c1f02b2021c063849d188a106c6508341015e313c08186a0802b004400f8221001a016c00486030b66011c05a80870882117402e80490012180c00680ef016a021c00a401f805a004400486030b660104008804304f6003406181ad0a2600243018033004a009c00f8e09122e228420d834100723644048401f80220024301804d003e0162013c0110012180c026800d02021a4c0304025811e002600480230031002602180110012003406180270a122ddc48b802500620562012c0111142009c046800d0186108c01681ac801300440218089001a01dc01a83e102b2008c13d808d0cee19e433183050186009c28484450dc200b404581ad07e2108c2a8849d113a2bac450800900d22b9445e8025046223840f0858310721aec0a140278132010c00880270442003402d80c3035a07dc046844f16660f842194027805a0044021833504f6023400680c3035a144c018815907c2127421981f700a219644e08e08801b0034301804d014a00340178027066900be017800d0c060134196804f0b6600cc41184510e5a025433f808100ca0032017c00d0c0600f4196807d012d0036051802f001a13042b28451014201c42488537151500be0218011014600bc00781f7066a) (q (ReplayFast.packedGroup 3 0x400185b3001e0204133800a800700240018043000a00340088001001e09ec0f6808d07d6001c11082eb095a0af44d88919122201fc31f871111b221bc0ea81d10762024c0414007800200440068089000a000c0218009001e0fac046827b03da022c00383f1018611142848abb122e246448888cb11b2096c19b80291b9215642a881d303a20eb417e81e7058e226401f807a800f004400180430012001c56b81ad0bd60562007c0010012000c0218011000a09ec0f6800f10460b14009823d0441003e0008003008600140068009002209ec0f6808d07d6003c061844f0026088417584ad057a26c448b89191222) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476798 : (runProg 6 (evenMask 217) (s2476798,get4 s2476798 0) p2476798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h91 h107 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u107 (R u91 (R u76 Z510 76) 91) 107)
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476798 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1978 7),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1320 u122 122),Z2161,Z2781⟩,⟨⟨(R u6 Z644 6),Z3859,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1579 91),Z2331,Z2907⟩,⟨⟨Z868,Z3956,Z868,Z868⟩,(R u115 Z1784 115),(R Z2456 u64 64),Z3208⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2023,Z2690⟩,⟨⟨(R u1 Z376 1),Z3710,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u29 Z1439 29),Z2237,Z2801⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,(R Z1636 u92 92),Z2353,(R u121 Z2939 121)⟩,⟨⟨Z925,Z3976,Z925,Z925⟩,Z1847,Z2486,Z3246⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3491,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1191,Z4133,Z1191,Z1191⟩,Z2061,Z2724⟩,⟨⟨(R u76 Z451 76),Z3762,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u29 Z1487 29),(R u76 Z2262 76),Z2834⟩,⟨⟨Z755,Z3908,Z755,Z755⟩,Z1693,Z2372,(R u57 Z3110 57)⟩,⟨⟨(R Z998 u92 92),Z4000,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1900 u69 69),(R u121 Z2531 121),Z3297⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4152,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u121 Z2109 121),Z2757⟩,⟨⟨Z580,Z3818,Z580,Z580⟩,(R Z1530 u93 93),Z2300,Z2859⟩,⟨⟨Z814,Z3933,Z814,Z814⟩,Z1731,Z2412,Z3158⟩,⟨⟨(R (R Z1054 u69 69) u93 93),Z4037,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,(R u70 Z1941 70),(R Z2588 u122 122),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1994 71),(R u115 Z2677 115)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3654,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R u91 (R Z1372 u75 75) 91) u92 92) u123 123),(R Z2168 u122 122),Z2785⟩,⟨⟨(R u6 Z651 6),Z3863,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u28 Z1604 28),Z2335,Z2911⟩,⟨⟨Z878,Z3962,Z878,Z878⟩,Z1812,(R Z2461 u64 64),Z3228⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3420,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2034,Z2699⟩,⟨⟨(R u65 Z402 65),Z3729,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u29 Z1449 29),(R u107 Z2250 107),Z2805⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1640,Z2358,(R u121 Z2943 121)⟩,⟨⟨(R u115 Z931 115),Z3982,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1852,(R u57 Z2496 57),Z3253⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1198,Z4138,Z1198,Z1198⟩,(R u57 Z2074 57),Z2730⟩,⟨⟨(R u76 Z459 76),Z3776,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1494,(R u76 Z2267 76),(R u115 Z2838 115)⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,Z1704,Z2380,(R u57 Z3117 57)⟩,⟨⟨(R Z1002 u92 92),Z4006,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1905,Z2548,Z3301⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3581,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4161,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2122,Z2761⟩,⟨⟨(R u29 Z599 29),Z3826,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1537 29),Z2304,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3937,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1742,Z2416,(R Z3183 u58 58)⟩,⟨⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1949 70),(R Z2593 u122 122),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1120 7),Z4095,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z2002 71),(R u115 Z2681 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3666,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1388 28),(R (R u107 Z2217 107) u123 123),Z2790⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1617,Z2340,(R u57 Z2922 57)⟩,⟨⟨Z886,Z3966,Z886,Z886⟩,(R Z1824 u52 52),Z2465,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1164,Z4115,Z1164,Z1164⟩,Z2042,Z2706⟩,⟨⟨Z427,Z3739,Z427,Z427⟩,(R u29 Z1453 29),(R u107 Z2254 107),Z2810⟩,⟨⟨(R u71 Z720 71),Z3898,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1661,Z2362,Z3052⟩,⟨⟨(R u115 (R u91 Z942 91) 115),Z3990,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,Z1869,(R Z2511 u51 51),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1210,Z4143,Z1210,Z1210⟩,(R u121 (R u107 Z2093 107) 121),Z2749⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,Z1519,Z2280,(R u115 Z2843 115)⟩,⟨⟨(R u76 Z777 76),Z3923,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1715,Z2385,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u29 Z1013 29),Z4010,(R u29 Z1013 29),(R u29 Z1013 29)⟩,(R u6 Z1918 6),(R (R Z2565 u52 52) u58 58),Z3305⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u28 Z1283 28),Z4165,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R Z2140 u58 58),Z2766⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,(R u29 Z1549 29),Z2323,Z2888⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,Z1746,(R u107 Z2421 107),Z3192⟩,⟨⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1958,(R u115 Z2627 115),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2011,Z2685⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 (R (R Z1400 u12 12) u27 27) 28),(R (R u107 (R Z2222 u75 75) 107) u123 123),Z2794⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1627,Z2345,(R u57 Z2926 57)⟩,⟨⟨Z896,Z3972,Z896,Z896⟩,Z1828,Z2482,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1176,Z4120,Z1176,Z1176⟩,Z2051,Z2713⟩,⟨⟨(R Z442 u12 12),Z3757,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u29 Z1483 29),(R u107 (R u76 Z2258 76) 107),Z2821⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1676 65),Z2367,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z965 28),Z3994,(R u28 Z965 28),(R u28 Z965 28)⟩,Z1886,(R u121 Z2523 121),Z3292⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3546,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z4148,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,(R u121 (R u107 Z2102 107) 121),Z2753⟩,⟨⟨(R (R u76 (R Z576 u75 75) 76) u92 92),Z3806,(R (R u76 (R Z576 u75 75) 76) u92 92),(R (R u76 (R Z576 u75 75) 76) u92 92)⟩,Z1525,Z2291,Z2847⟩,⟨⟨Z789,Z3929,Z789,Z789⟩,Z1724,Z2398,(R u121 Z3142 121)⟩,⟨⟨Z1034,Z4014,Z1034,Z1034⟩,(R u6 Z1925 6),Z2579,Z3309⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1316 u92 92),Z2148,Z2771⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R u91 Z1567 91),Z2327,Z2901⟩,⟨⟨Z858,Z3948,Z858,Z858⟩,(R u115 Z1775 115),Z2435,Z3204⟩,⟨⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1973 7),(R (R u115 Z2641 115) u123 123),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1988 71),(R u115 Z2674 115)⟩,⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1321 u92 92) u122 122),(R Z2164 u122 122),Z2782⟩,⟨⟨(R u6 Z647 6),Z3860,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1584 u93 93),Z2332,Z2908⟩,⟨⟨Z873,Z3957,Z873,Z873⟩,(R u115 (R u107 Z1786 107) 115),(R Z2458 u64 64),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2025,Z2691⟩,⟨⟨(R u1 Z377 1),Z3712,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u29 Z1440 29),Z2240,Z2802⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1637,Z2354,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z926 91),Z3977,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1849,Z2487,Z3247⟩⟩,⟨⟨⟨Z190,Z3495,Z190,Z190⟩,⟨Z1193,Z4135,Z1193,Z1193⟩,Z2064,Z2726⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,(R u29 Z1488 29),Z2263,Z2835⟩,⟨⟨(R Z760 u12 12),Z3913,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1695,Z2374,(R u57 Z3111 57)⟩,⟨⟨(R Z999 u92 92),Z4001,(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1901 u69 69),(R u121 Z2532 121),Z3298⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u121 Z1251 121),Z4158,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2117,Z2758⟩,⟨⟨(R u29 Z586 29),Z3823,(R u29 Z586 29),(R u29 Z586 29)⟩,(R Z1531 u93 93),Z2301,Z2862⟩,⟨⟨(R u65 Z821 65),Z3934,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1733,(R u107 Z2413 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z1057,Z4039,Z1057,Z1057⟩,(R u70 Z1944 70),(R Z2589 u122 122),Z3314⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,(R u71 Z1997 71),(R u115 Z2678 115)⟩,⟨⟨Z315,Z3656,Z315,Z315⟩,(R (R (R u91 (R Z1373 u75 75) 91) u92 92) u123 123),(R Z2169 u122 122),Z2786⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,(R Z1611 u64 64),Z2336,(R u57 Z2919 57)⟩,⟨⟨Z880,Z3963,Z880,Z880⟩,Z1817,Z2462,Z3229⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2038,Z2700⟩,⟨⟨(R u65 Z411 65),Z3733,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u29 Z1450 29),(R u107 Z2251 107),Z2806⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1647 1),Z2359,(R u121 Z2944 121)⟩,⟨⟨(R u115 (R u91 Z933 91) 115),Z3983,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,Z1858,(R u57 Z2497 57),Z3257⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1200,Z4139,Z1200,Z1200⟩,(R u57 Z2081 57),Z2735⟩,⟨⟨(R u76 Z460 76),Z3778,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1499,(R u76 Z2268 76),(R u115 Z2839 115)⟩,⟨⟨(R u76 Z771 76),Z3918,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1705,Z2381,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R Z1003 u92 92),Z4007,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u6 Z1909 6),Z2560,Z3302⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3585,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,Z2124,Z2762⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1538 29),Z2305,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3938,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1743,Z2418,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1071 6),Z4044,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1950 70),(R u115 Z2623 115),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1124 7),Z4097,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z2003 71),(R u115 Z2682 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1390 28),(R (R u107 (R Z2219 u75 75) 107) u123 123),Z2791⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1621,Z2341,(R u57 Z2923 57)⟩,⟨⟨Z889,Z3969,Z889,Z889⟩,(R Z1825 u52 52),Z2470,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3456,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1168,Z4116,Z1168,Z1168⟩,Z2043,Z2707⟩,⟨⟨Z428,Z3746,Z428,Z428⟩,(R u29 Z1454 29),(R u107 Z2255 107),Z2814⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1670 65),Z2363,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z951,Z3991,Z951,Z951⟩,(R Z1874 u5 5),(R u121 (R u115 Z2516 115) 121),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1212,Z4144,Z1212,Z1212⟩,(R u121 Z2096 121),Z2750⟩,⟨⟨(R u76 Z566 76),Z3801,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1520,Z2283,(R u115 Z2844 115)⟩,⟨⟨(R u76 Z778 76),Z3924,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1716,Z2390,(R u121 Z3132 121)⟩,⟨⟨(R u29 Z1019 29),Z4011,(R u29 Z1019 29),(R u29 Z1019 29)⟩,(R u6 Z1921 6),(R Z2566 u58 58),Z3306⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1294 u58 58),Z4166,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2141 u58 58),Z2767⟩,⟨⟨Z619,Z3831,Z619,Z619⟩,(R u29 Z1550 29),Z2324,Z2890⟩,⟨⟨Z849,Z3945,Z849,Z849⟩,Z1747,(R u107 Z2425 107),Z3193⟩,⟨⟨(R u6 Z1077 6),Z4050,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1962 7),(R u115 Z2630 115),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2017,Z2686⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3701,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u29 Z1430 29),Z2223,Z2796⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1628,Z2346,(R u57 Z2927 57)⟩,⟨⟨Z898,Z3973,Z898,Z898⟩,Z1836,Z2483,Z3237⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1178,Z4121,Z1178,Z1178⟩,Z2054,Z2721⟩,⟨⟨(R Z443 u12 12),Z3758,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u29 Z1484 29),(R u107 (R u76 Z2259 76) 107),(R Z2829 u51 51)⟩,⟨⟨(R Z735 u75 75),Z3905,(R Z735 u75 75),(R Z735 u75 75)⟩,(R u65 Z1679 65),Z2368,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u28 Z968 28),Z3997,(R u28 Z968 28),(R u28 Z968 28)⟩,Z1890,(R u121 (R u115 Z2525 115) 121),Z3293⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1225 57),Z4149,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u121 (R u107 Z2104 107) 121),Z2754⟩,⟨⟨(R (R u76 (R Z577 u75 75) 76) u92 92),Z3810,(R (R u76 (R Z577 u75 75) 76) u92 92),(R (R u76 (R Z577 u75 75) 76) u92 92)⟩,Z1526,Z2294,(R u115 Z2849 115)⟩,⟨⟨(R u1 Z798 1),Z3930,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1725,(R Z2404 u43 43),(R u121 Z3143 121)⟩,⟨⟨Z1037,Z4032,Z1037,Z1037⟩,(R u70 Z1935 70),Z2580,Z3310⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1317 u92 92) u122 122),Z2150,Z2776⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1569,Z2328,Z2903⟩,⟨⟨Z860,Z3953,Z860,Z860⟩,(R u107 Z1777 107),Z2437,(R Z3205 u122 122)⟩,⟨⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1974 7),(R (R u115 Z2642 115) u123 123),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1991 71),(R u115 Z2675 115)⟩,⟨⟨(R u71 Z312 71),Z3642,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R u91 Z1370 91) u92 92) u123 123),(R Z2166 u122 122),Z2783⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1587,Z2333,Z2909⟩,⟨⟨Z875,Z3958,Z875,Z875⟩,(R u115 (R u107 Z1789 107) 115),(R Z2459 u64 64),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1152 71),Z4108,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2028,Z2692⟩,⟨⟨(R u1 Z386 1),Z3713,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u29 Z1442 29),(R (R Z2247 u12 12) u43 43),Z2803⟩,⟨⟨(R u7 Z694 7),Z3883,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1638 u92 92),Z2356,(R u121 Z2941 121)⟩,⟨⟨(R u115 Z928 115),Z3978,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1850,Z2488,Z3251⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3496,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1194,Z4136,Z1194,Z1194⟩,(R u57 Z2070 57),Z2728⟩,⟨⟨Z454,Z3767,Z454,Z454⟩,(R u29 Z1490 29),(R u76 Z2264 76),Z2836⟩,⟨⟨(R Z761 u12 12),Z3914,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1696,Z2377,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z1000,Z4002,Z1000,Z1000⟩,(R Z1902 u69 69),Z2541,Z3299⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3569,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u121 Z1252 121),Z4159,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2119,Z2759⟩,⟨⟨(R u29 Z590 29),Z3824,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1532 u93 93),Z2302,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1736,(R u107 Z2414 107),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z1063 6),Z4040,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1946 70),(R Z2591 u122 122),Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z1999 71),(R u115 Z2679 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3658,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R u107 Z2198 107),Z2787⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1615,Z2337,(R u57 Z2920 57)⟩,⟨⟨Z882,Z3964,Z882,Z882⟩,(R Z1820 u52 52),Z2463,Z3230⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z2039,Z2703⟩,⟨⟨(R Z417 u75 75),Z3735,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u29 Z1451 29),(R u107 Z2252 107),Z2808⟩,⟨⟨(R u7 Z706 7),Z3895,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1650 1),Z2360,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u115 Z937 115),Z3984,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1860,(R u57 Z2505 57),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1204,Z4140,Z1204,Z1204⟩,(R u57 Z2083 57),Z2747⟩,⟨⟨(R u76 Z463 76),Z3780,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1500,(R u76 Z2269 76),Z2840⟩,⟨⟨(R u76 Z772 76),Z3921,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1707,Z2382,(R u57 Z3122 57)⟩,⟨⟨Z1004,Z4008,Z1004,Z1004⟩,(R u6 Z1912 6),(R (R Z2562 u52 52) u58 58),Z3303⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3587,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1275,Z4163,Z1275,Z1275⟩,Z2126,Z2764⟩,⟨⟨Z607,Z3828,Z607,Z607⟩,Z1543,Z2307,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z840,Z3939,Z840,Z840⟩,Z1744,(R u107 Z2419 107),Z3187⟩,⟨⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1951 70),(R u115 Z2624 115),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1126 7),Z4098,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z2004 71),(R u115 Z2683 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1393 28),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z2792⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1622,Z2342,(R u57 Z2924 57)⟩,⟨⟨Z892,Z3970,Z892,Z892⟩,Z1826,Z2476,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1170,Z4118,Z1170,Z1170⟩,Z2045,Z2710⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,Z1481,(R u107 (R u76 Z2256 76) 107),Z2815⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1673 65),Z2365,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u28 Z962 28),Z3992,(R u28 Z962 28),(R u28 Z962 28)⟩,(R Z1875 u5 5),(R u121 Z2519 121),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3524,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1213,Z4145,Z1213,Z1213⟩,(R u121 Z2098 121),Z2751⟩,⟨⟨(R (R u76 (R Z574 u75 75) 76) u92 92),Z3803,(R (R u76 (R Z574 u75 75) 76) u92 92),(R (R u76 (R Z574 u75 75) 76) u92 92)⟩,Z1522,Z2285,(R u115 Z2845 115)⟩,⟨⟨Z781,Z3925,Z781,Z781⟩,Z1721,Z2392,(R u121 Z3136 121)⟩,⟨⟨(R u29 Z1022 29),Z4012,(R u29 Z1022 29),(R u29 Z1022 29)⟩,(R u6 Z1923 6),(R (R Z2567 u52 52) u58 58),Z3307⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3595,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1300,Z4167,Z1300,Z1300⟩,(R Z2142 u58 58),Z2768⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3833,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u91 Z1565 91),Z2325,Z2893⟩,⟨⟨Z854,Z3946,Z854,Z854⟩,(R (R Z1772 u43 43) u51 51),(R u107 Z2427 107),Z3194⟩,⟨⟨Z1079,Z4051,Z1079,Z1079⟩,(R u7 Z1967 7),(R u115 Z2636 115),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2019,Z2687⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,(R u29 Z1434 29),Z2234,Z2797⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1634 u92 92),Z2348,(R u57 Z2928 57)⟩,⟨⟨(R (R Z923 u27 27) u51 51),Z3974,(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,Z1837,Z2484,Z3241⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3479,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1181,Z4122,Z1181,Z1181⟩,Z2059,Z2722⟩,⟨⟨(R u76 Z448 76),Z3759,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u29 Z1485 29),Z2260,(R Z2832 u51 51)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,(R u65 Z1682 65),Z2369,Z3105⟩,⟨⟨(R Z974 u52 52),Z3998,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1892,(R u121 (R u115 Z2528 115) 121),Z3294⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3551,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 (R u29 Z1234 29) 57),Z4150,(R u57 (R u29 Z1234 29) 57),(R u57 (R u29 Z1234 29) 57)⟩,(R u121 (R u107 Z2106 107) 121),Z2755⟩,⟨⟨(R (R u76 (R Z578 u75 75) 76) u92 92),Z3811,(R (R u76 (R Z578 u75 75) 76) u92 92),(R (R u76 (R Z578 u75 75) 76) u92 92)⟩,(R Z1528 u93 93),Z2297,(R u115 Z2850 115)⟩,⟨⟨(R u1 Z802 1),Z3931,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1727,(R u107 Z2409 107),(R u121 Z3148 121)⟩,⟨⟨Z1043,Z4035,Z1043,Z1043⟩,(R u70 Z1938 70),Z2583,Z3311⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1318 u92 92) u122 122),Z2154,Z2779⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1570,Z2329,Z2904⟩,⟨⟨Z863,Z3954,Z863,Z863⟩,(R u115 Z1778 115),Z2440,(R Z3206 u122 122)⟩,⟨⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1976 7),(R (R u115 Z2644 115) u123 123),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1993 71),(R u115 Z2676 115)⟩,⟨⟨(R u71 Z313 71),Z3653,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R u91 (R Z1371 u75 75) 91) u92 92) u123 123),(R Z2167 u122 122),Z2784⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1595,Z2334,Z2910⟩,⟨⟨Z876,Z3961,Z876,Z876⟩,Z1799,(R Z2460 u64 64),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1153 71),Z4109,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2033,Z2693⟩,⟨⟨(R u65 Z399 65),Z3725,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1445 29),(R (R Z2248 u12 12) u43 43),Z2804⟩,⟨⟨(R u7 Z695 7),Z3884,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1639 u92 92),Z2357,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z929 91),Z3981,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1851,(R u57 Z2493 57),Z3252⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1196,Z4137,Z1196,Z1196⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,(R u29 Z1491 29),(R u76 Z2265 76),(R u115 Z2837 115)⟩,⟨⟨Z768,Z3916,Z768,Z768⟩,Z1701,Z2379,(R u57 Z3116 57)⟩,⟨⟨(R Z1001 u92 92),Z4005,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R Z1904 u69 69),Z2547,Z3300⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4160,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z2121,Z2760⟩,⟨⟨(R u29 Z596 29),Z3825,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1534,Z2303,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3936,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1741,(R u107 Z2415 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1947 70),(R Z2592 u122 122),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1118 7),Z4094,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z2000 71),(R u115 Z2680 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3663,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u28 Z1386 28),(R u107 Z2201 107),Z2788⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1616,Z2339,(R u57 Z2921 57)⟩,⟨⟨Z884,Z3965,Z884,Z884⟩,(R Z1823 u52 52),Z2464,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z2040,Z2704⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,(R u29 Z1452 29),(R u107 (R u76 Z2253 76) 107),Z2809⟩,⟨⟨(R u71 Z714 71),Z3897,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1659 1),Z2361,(R u57 Z3000 57)⟩,⟨⟨(R u115 (R u91 Z939 91) 115),Z3989,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,Z1866,(R u57 Z2506 57),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1207,Z4142,Z1207,Z1207⟩,(R Z2086 u43 43),Z2748⟩,⟨⟨Z466,Z3782,Z466,Z466⟩,Z1518,Z2276,Z2841⟩,⟨⟨Z775,Z3922,Z775,Z775⟩,Z1710,Z2384,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u29 Z1009 29),Z4009,(R u29 Z1009 29),(R u29 Z1009 29)⟩,(R u6 Z1915 6),(R (R Z2563 u52 52) u58 58),Z3304⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u28 Z1280 28),Z4164,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R Z2138 u58 58),Z2765⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,Z1544,Z2318,Z2887⟩,⟨⟨Z845,Z3940,Z845,Z845⟩,Z1745,(R u107 Z2420 107),Z3188⟩,⟨⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1952,(R u115 Z2626 115),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2005,Z2684⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 (R (R Z1399 u12 12) u27 27) 28),(R (R u107 (R Z2221 u75 75) 107) u123 123),Z2793⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1623,Z2343,(R u57 Z2925 57)⟩,⟨⟨Z894,Z3971,Z894,Z894⟩,Z1827,Z2478,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1172,Z4119,Z1172,Z1172⟩,Z2049,Z2712⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,(R u29 Z1482 29),(R u107 Z2257 107),Z2820⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1675 65),Z2366,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z963,Z3993,Z963,Z963⟩,Z1881,(R u121 Z2522 121),Z3291⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3534,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1216,Z4146,Z1216,Z1216⟩,(R u121 Z2100 121),Z2752⟩,⟨⟨(R u76 (R Z575 u75 75) 76),Z3805,(R u76 (R Z575 u75 75) 76),(R u76 (R Z575 u75 75) 76)⟩,Z1523,Z2287,Z2846⟩,⟨⟨(R u76 Z784 76),Z3926,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1722,Z2396,(R u121 Z3137 121)⟩,⟨⟨(R Z1027 u5 5),Z4013,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1924 6),Z2570,Z3308⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1312,(R Z2143 u58 58),Z2770⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3835,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u91 Z1566 91),Z2326,Z2896⟩,⟨⟨Z856,Z3947,Z856,Z856⟩,(R u107 Z1774 107),Z2432,Z3198⟩,⟨⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1968 7),(R u115 Z2639 115),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1146 71),Z4104,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2022,Z2688⟩,⟨⟨(R u1 Z373 1),Z3708,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u29 Z1436 29),Z2235,Z2800⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,(R Z1635 u92 92),Z2351,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z924 u27 27) u51 51),Z3975,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,Z1839,Z2485,Z3245⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3488,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1184,Z4132,Z1184,Z1184⟩,Z2060,Z2723⟩,⟨⟨(R u76 Z450 76),Z3760,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u29 Z1486 29),Z2261,(R u115 Z2833 115)⟩,⟨⟨Z749,Z3907,Z749,Z749⟩,Z1687,Z2371,(R u57 Z3106 57)⟩,⟨⟨Z978,Z3999,Z978,Z978⟩,Z1895,(R u121 (R u115 Z2529 115) 121),Z3296⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 (R u29 Z1235 29) 57),Z4151,(R u57 (R u29 Z1235 29) 57),(R u57 (R u29 Z1235 29) 57)⟩,(R u121 Z2107 121),Z2756⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z3817,(R (R u76 Z579 76) u92 92),(R (R u76 Z579 76) u92 92)⟩,(R Z1529 u93 93),Z2299,Z2856⟩,⟨⟨(R u1 Z811 1),Z3932,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1730,Z2410,(R Z3155 u93 93)⟩,⟨⟨(R (R Z1051 u69 69) u93 93),Z4036,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R u70 Z1940 70),Z2586,Z3312⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1319 u92 92) u122 122),Z2158,Z2780⟩,⟨⟨(R u6 Z642 6),Z3858,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1578 91),Z2330,Z2906⟩,⟨⟨Z866,Z3955,Z866,Z866⟩,(R u115 (R u107 Z1780 107) 115),Z2444,(R Z3207 u122 122)⟩,⟨⟨(R u70 Z1095 70),Z4058,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1977 7),(R (R u115 Z2645 115) u123 123),Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476798 ok2476798)
