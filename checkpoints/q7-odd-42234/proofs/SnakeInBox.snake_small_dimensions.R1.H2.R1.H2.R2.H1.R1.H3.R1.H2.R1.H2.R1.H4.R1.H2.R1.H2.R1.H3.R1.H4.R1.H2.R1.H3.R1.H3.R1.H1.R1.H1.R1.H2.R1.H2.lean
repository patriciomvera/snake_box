import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1106053) (lf 1204357) (lf 1204357)) (lf 1053944579064430763) (lf 128107668971721) (lf 9298240007368016167084)) (node (node (lf 117108257235091) (lf 16912621692) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 14832803989) (lf 1876181)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 139103053717709) (lf 1157563658807279808)) (node (lf 99517413499043) (lf 106115691405471) (lf 15571148966) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 16107217008) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 7315529805) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 138548666662936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 123709622493385) (lf 8255266907)) (node (node (lf 4228128799) (lf 15034024032) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 123710025195679) (lf 3211535)) (node (lf 127005875314855) (lf 9371810785588751548574) (lf 128108474212521) (lf 3277149))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 12819243183) (lf 14966972619) (lf 62129856913489)) (node (node (lf 119309428007063) (lf 100067638165556) (lf 119309428007063) (lf 119309428007063)) (lf 104465886920854) (lf 122060556427466) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 123710025212113) (lf 3277089)) (node (lf 92919941079177) (lf 141300197744825) (lf 1071986469458493610) (lf 3457387))) (node (node (node (lf 401425) (lf 1638545) (lf 401425) (lf 401425)) (lf 97318524526761) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 8265006124671624773776) (lf 139653278580836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 1876069) (lf 3408183)) (node (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 139104396091627) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 1044949476249731208) (lf 9298240007367613317292)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 188022797303830) (lf 852056)) (node (node (lf 10537361557) (lf 13423345728) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 3449251)) (node (lf 6641602578041397330052) (lf 140200686117047) (lf 62129454227497) (lf 3375445))) (node (node (node (lf 368669) (lf 10201653272) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 14832738507) (lf 131407411994831)) (node (node (lf 819742003734659206) (lf 102265856147496) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437260579666835947558) (lf 123159866671304) (lf 1711436586065690716)) (node (node (lf 4228112407) (lf 16107765872) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 140202699612319) (lf 3195157)) (node (lf 127005875364007) (lf 1581121) (lf 1049465172316979368) (lf 3440993))) (node (node (node (lf 1302673) (lf 10200743953) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 6789122479188201341064) (lf 116560312827956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655861) (lf 122060489179290) (lf 1720444884832075838)) (node (node (lf 87045020344130017658339344) (lf 138553095848026) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021037) (lf 123710025113761) (lf 3408169)) (node (lf 101716168335497) (lf 106115557171377) (lf 62129722712165) (lf 3342703))) (node (node (node (lf 1450129) (lf 14630920282) (lf 1450129) (lf 1450129)) (lf 132503030849705) (lf 1744981) (lf 132506789224625)) (node (node (lf 120407194820755) (lf 15436529718) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 11476967587) (lf 17047535742) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 1603340847951945764) (lf 3178809)) (node (lf 96218878664867) (lf 125908377215173) (lf 130307900350669) (lf 3416479)))) (node (node (node (node (lf 1351813) (lf 12885991488) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 120410416455883) (lf 69826438324271)) (node (node (lf 7822230220957683957892) (lf 13423018008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 5973385241) (lf 6980042808)) (node (node (lf 14832378013) (lf 125357211287616) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 69825498701915) (lf 3383707)) (node (lf 8412526040113757855876) (lf 105015911309471) (lf 132506789404901) (lf 3359063))) (node (node (node (lf 1417361) (lf 12483354682) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 15906513101) (lf 140203773452495)) (node (node (lf 48930482233367) (lf 119858042454056) (lf 48930482233367) (lf 48930482233367)) (lf 11437260579116744491030) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 1843297) (lf 3227927)) (node (lf 1384489) (lf 11806208975238779568176) (lf 1630370142700273771) (lf 3375461))) (node (node (node (lf 1433735) (lf 12080021521) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 123709085573325) (lf 132507192107217)) (node (node (lf 7969822190145161576584) (lf 15436513332) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655833) (lf 68725718605909) (lf 141304358887647)) (node (node (lf 123705863954585) (lf 128657893703776) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 141302345474209) (lf 3178801)) (node (lf 128105521160357) (lf 141300197728433) (lf 68726792478765) (lf 3482023))) (node (node (node (lf 10403111059) (lf 15302008932) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 186922882998292) (lf 9445818464107209818288)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 121510733455517) (lf 141304224686273)) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 15638241477) (lf 3522875)) (node (lf 129204227498147) (lf 1026937276696404100) (lf 139104396091621) (lf 3539325)))) (node (node (node (node (lf 1368199) (lf 15033475168) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 119860593524939) (lf 132507192090831)) (node (node (lf 87421443301523) (lf 125354526933016) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 6510288981) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 69825364451359) (lf 3260685)) (node (lf 100616656707747) (lf 140200551833775) (lf 132506789404841) (lf 3359067))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 8707854109071898132676) (lf 9372026984762097385646)) (node (node (lf 119307280507029) (lf 128654135607336) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 122610379350219) (lf 141304224653533)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 12986944728738600517664) (lf 3195163)) (node (lf 57727649128485) (lf 106115691421873) (lf 130307900137643) (lf 3178857))) (node (node (node (lf 1695919) (lf 12483436602) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 132506252353743) (lf 141303419363505)) (node (node (lf 1270064574955225115) (lf 139650057355316) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 3825639465) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 123708011454621) (lf 15436906596) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 9445746397716005191840) (lf 3424565)) (node (lf 8560118009301034123428) (lf 7121298999747529801888) (lf 68726792429645) (lf 3506547))) (node (node (node (lf 46732801187861) (lf 15704662122) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 14564368581) (lf 24831279154)) (node (node (lf 1946378261) (lf 119859250413626) (lf 1946378261) (lf 1946378261)) (lf 864792845495992488) (lf 139103322218709) (lf 1157564759124345024)) (node (lf 1315106069726691365) (lf 69823216672799) (lf 131407277777063) (lf 3375425)) (node (lf 129205167055019) (lf 128107132035269) (lf 139104396091565) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 1089553) (lf 1335429) (lf 1335429)) (lf 1053944578930204834) (lf 119311039013001) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 17046683665) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14295802005) (lf 1876149)) (node (node (lf 4093878293) (lf 131953878499386) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 139103053717661) (lf 3219847)) (node (lf 99517413531813) (lf 140200686117051) (lf 15973802150) (lf 3178833))) (node (node (node (lf 237585) (lf 16912523388) (lf 237585) (lf 237585)) (lf 12684992677) (lf 7315628109) (lf 140203907735759)) (node (node (lf 711652314142883974) (lf 139648178307096) (lf 711652314142883974) (lf 711652314142883974)) (lf 31339772796951) (lf 123709622493337) (lf 8255266875)) (node (node (lf 6375612447) (lf 15302459492) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 140202833862863) (lf 3244303)) (node (lf 100617059360931) (lf 9371810785588751483038) (lf 132506789159081) (lf 3318163))) (node (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (lf 16040468655) (lf 16040714443) (lf 62129856913457)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 122060556427418) (lf 2089087)) (node (node (lf 1318945) (lf 15436824666) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 141302345490653) (lf 3178789)) (node (lf 101716705222823) (lf 106115691323553) (lf 129758144315562) (lf 3342701))) (node (node (node (lf 663569) (lf 14227767313) (lf 663569) (lf 663569)) (lf 106114751783085) (lf 8265082710607389065360) (lf 132507057660081)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (lf 94298575369917379513745432) (lf 105180088500219139439820828) (lf 141304359002353)) (node (node (lf 8265006124671624741008) (lf 15705358442) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 59930430971941) (lf 3424567)) (node (lf 1400875) (lf 9445602263833815416992) (lf 132507057873101) (lf 3219847)))) (node (node (node (node (lf 89070240841860) (lf 12080685108) (lf 89070240841860) (lf 89070240841860)) (lf 7315234859) (lf 1044953874296242312) (lf 1957999)) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 1777753) (lf 852024)) (node (node (lf 12684861595) (lf 116561118134336) (lf 12684861595) (lf 12684861595)) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 3482023)) (node (lf 8412490009117514285188) (lf 140200686117039) (lf 7047258153) (lf 3391829))) (node (node (node (lf 630813) (lf 11275395112) (lf 630813) (lf 630813)) (lf 3288719403) (lf 15906480331) (lf 131407411994799)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 123159866671256) (lf 1711436586065690684)) (node (node (lf 6375596055) (lf 16913072252) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 1008928926708908190) (lf 3227925)) (node (lf 6715398561535624495238) (lf 35738356260921) (lf 1080992018976014504) (lf 3473761))) (node (node (node (lf 1433745) (lf 10201735192) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 1513262256791060496) (lf 13577312605488242360368)) (node (node (lf 7969714099905612644488) (lf 119858847760436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 1810525) (lf 1720444884831944766)) (node (node (lf 87046200935750735069642768) (lf 139652607492186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 141302345490593) (lf 3162411)) (node (lf 128105521160359) (lf 106115557171361) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 1712273) (lf 15033171985) (lf 1712273) (lf 1712273)) (lf 132504104607919) (lf 51133264076821) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 128655075131446) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 123709890977949) (lf 141304358904001)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (lf 69823350956087) (lf 195720049893412) (lf 3359035)) (node (lf 102816082665643) (lf 125908377247941) (lf 130307900350637) (lf 3441021)))) (node (node (node (node (lf 1613957) (lf 1638533) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 129206509478091) (lf 1648379043718709294)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 794713) (lf 8523849851)) (node (node (lf 12684861589) (lf 15436611648) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 8523620447) (lf 3178765)) (node (lf 1368103) (lf 140200551866551) (lf 128108608659657) (lf 3408215))) (node (node (node (lf 1679505) (lf 12886007872) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 14832738501) (lf 140203773452463)) (node (node (lf 48930482233365) (lf 123156577386536) (lf 48930482233365) (lf 48930482233365)) (lf 105015777091751) (lf 1558312547588472923) (lf 17249050861)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 68723839311925) (lf 53332690051161) (lf 3277079)) (node (lf 26940786663461) (lf 11806208975238779568160) (lf 13355992209000642732074) (lf 3391845))) (node (node (node (lf 1695879) (lf 12080783412) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 132505178595533) (lf 132507192107185)) (node (node (lf 7969822190145161560200) (lf 128654940913716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 68725718605901) (lf 141304358887615)) (node (node (lf 123708011454623) (lf 131956428636256) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 141302345441441) (lf 3211569)) (node (lf 101716705222793) (lf 141300197728417) (lf 68727060930661) (lf 3359091))) (node (node (node (lf 84672462880915) (lf 1884177) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607913) (lf 121510599237829) (lf 9445818464106941382832)) (node (node (lf 981886983952629915) (lf 105565599039546) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 139103053766861) (lf 141304224555201)) (node (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 128108474179749) (lf 3277117)) (node (lf 129205167038635) (lf 1026937276964839556) (lf 132507057823949) (lf 3359103)))) (node (node (node (node (lf 110512261243017) (lf 15301910628) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 128656686547147) (lf 132507192090799)) (node (node (lf 100615582834835) (lf 15436283928) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 53332287332377) (lf 8523833451)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 8523603999) (lf 3293453)) (node (lf 127004935774371) (lf 140200551833759) (lf 128108608430249) (lf 3391835))) (node (node (node (lf 1679517) (lf 15033491552) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 14027448523) (lf 9372022478413690945710)) (node (node (lf 88520954929289) (lf 131952670539816) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168982) (lf 122610379350171) (lf 141304224522429)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 12986944728738332016672) (lf 3277083)) (node (lf 89464347826477860678565896) (lf 141300197744829) (lf 131407411765419) (lf 3359083))) (node (node (node (lf 927837191354318982) (lf 12885426193) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 123709085556937) (lf 132507191877809)) (node (node (lf 87421711769747) (lf 102266795671606) (lf 87421711769747) (lf 87421711769747)) (lf 3825639449) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 123708011454617) (lf 128658162139236) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 9445746397716005126304) (lf 3473717)) (node (lf 8560081976655523119240) (lf 9445602264933595545776) (lf 68726792429613) (lf 3539315))) (node (node (node (lf 1243039678521868309) (lf 16107044881) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 8855301943827497287824) (lf 14564368533) (lf 2072805)) (node (node (lf 6241361947) (lf 123157785346106) (lf 6241361947) (lf 6241361947)) (lf 864792845495992472) (lf 123709890928797) (lf 1157564759124213952)) (node (lf 95119098552483) (lf 96111964126363120197550110) (lf 15973810407) (lf 3408193)) (node (lf 129205167022243) (lf 114912455598217) (lf 139104127590605) (lf 3473791))))) (node (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 1044953874766045380) (lf 9298240007368015970476)) (node (node (lf 117108525670547) (lf 17046839422) (lf 117108525670547) (lf 117108525670547)) (lf 33538930286643) (lf 990910679573102740) (lf 1745077)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 34638576115739) (lf 8265136760400524181660) (lf 3350935)) (node (lf 125905692598437) (lf 106115691372719) (lf 1908841) (lf 3211601))) (node (node (node (lf 368657) (lf 17046741118) (lf 368657) (lf 368657)) (lf 15906218149) (lf 14027432139) (lf 140203907735727)) (node (node (lf 819738705199775878) (lf 98967321215016) (lf 819738705199775878) (lf 819738705199775878)) (lf 34638441930775) (lf 119311307448473) (lf 8255135803)) (node (node (lf 2080595991) (lf 1884360) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 140202833862815) (lf 3260687)) (node (lf 127005338427555) (lf 9371810785588483047582) (lf 1080992019110461640) (lf 3375457))) (node (node (node (lf 385055) (lf 16912539772) (lf 385055) (lf 385055)) (lf 11745452199) (lf 16040845519) (lf 62129722695729)) (node (node (lf 119307817394325) (lf 105565196386356) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558581) (lf 999920078253801626) (lf 69826438225983)) (node (node (lf 35736342749209) (lf 128657491050586) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665325) (lf 123710025212065) (lf 3227941)) (node (lf 97318121824393) (lf 141300197744817) (lf 130857655943338) (lf 3162479))) (node (node (node (lf 1187977) (lf 14228267092) (lf 1187977) (lf 1187977)) (lf 132503030849709) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 123709890978005) (lf 141304359002337)) (node (node (lf 8265006124671490523280) (lf 16108011632) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244535) (lf 195720318353509) (lf 3506487)) (node (lf 1342104577880981547) (lf 117111747322053) (lf 132507057873069) (lf 3375485)))) (node (node (node (node (lf 1122437) (lf 12214902838) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 1044953874766045320) (lf 69826572574827)) (node (node (lf 6641530511650192507012) (lf 102264782405656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286629) (lf 6510288981) (lf 720952)) (node (node (lf 14832345243) (lf 119859653066816) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 1826911) (lf 3514795)) (node (lf 8412526037914533249156) (lf 140200686117023) (lf 7584161833) (lf 3424597))) (node (node (node (lf 1207006484530167824) (lf 12080701492) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3288719399) (lf 14027432133) (lf 140203773485263)) (node (node (lf 18143619768341) (lf 13423149096) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 119311240331416) (lf 1711436586065559612)) (node (node (lf 10805829787) (lf 17047289982) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 1144037465621381278) (lf 3277077)) (node (lf 8486285992611741450374) (lf 35738356228129) (lf 1925227) (lf 3490145))) (node (node (node (lf 1695889) (lf 11274616849) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 1513271052884082704) (lf 13577312604388730732592)) (node (node (lf 7969822190145161576596) (lf 123157382692916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543159) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138605) (lf 141302345474265) (lf 3195179)) (node (lf 128104984289445) (lf 141300197728441) (lf 68726792478821) (lf 3408241))) (node (node (node (lf 10134659219) (lf 15033573472) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 186923151458389) (lf 9445818464107210014896)) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 121510733455565) (lf 141304358772929)) (node (node (lf 93469629776035) (lf 138554169589866) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 195720318328868) (lf 3391803)) (node (lf 129204361732267) (lf 954875284611965060) (lf 139104127639757) (lf 3473789)))) (node (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 129207314784459) (lf 132507192090855)) (node (node (lf 3691192343) (lf 119856968712216) (lf 3691192343) (lf 3691192343)) (lf 11363464594523139899412) (lf 6510288921) (lf 8389615723)) (node (node (lf 14832345237) (lf 128655746220096) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 69825498701855) (lf 3195149)) (node (lf 161631296618535) (lf 140200551866543) (lf 128108608659625) (lf 3424599))) (node (node (node (lf 1286277) (lf 1638535) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 84628054252200188107210772) (lf 125355600674856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091735) (lf 12765696389844770185242) (lf 17249050845)) (node (node (lf 10671579287) (lf 15436775508) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 53332555800609) (lf 3490073)) (node (lf 57727649128487) (lf 11806208975238511067168) (lf 1630370142566047786) (lf 3424613))) (node (node (node (lf 1433759) (lf 12214255633) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 123709085573321) (lf 141303419363561)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 68725718605853) (lf 141304358756543)) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 9445746397716005191888) (lf 3375413)) (node (lf 128105521225897) (lf 141300197695649) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 1220629) (lf 1884305) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 14832836821) (lf 9445818463007429755056)) (node (node (lf 1286173) (lf 13423296570) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 139103053766813) (lf 141303419248833)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 130307497435301) (lf 3277119)) (node (lf 102816082649251) (lf 8412670172896167501956) (lf 132507057823917) (lf 3383707)))) (node (node (node (node (lf 6198790635083801870468) (lf 1884293) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 1679437) (lf 140203907735783)) (node (node (lf 100615985504407) (lf 128653061865496) (lf 100615985504407) (lf 100615985504407)) (lf 12685058213) (lf 5973385241) (lf 8523833435)) (node (node (lf 2214846491) (lf 14228717652) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 123710025195727) (lf 3326221)) (node (lf 100617059377319) (lf 7084410014100092207262) (lf 132506789388489) (lf 3440987))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 14966989007) (lf 1974385)) (node (node (lf 101715631349911) (lf 138549740404776) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 121510733373595) (lf 16980484317)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 12986944727638820388896) (lf 3178785)) (node (lf 97318121824421) (lf 106115691389105) (lf 130857723322570) (lf 3391851))) (node (node (node (lf 139273) (lf 12886089792) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (lf 4362543145) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 7084274890716363292816) (lf 131956697071716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 9445746397715736690848) (lf 3506485)) (node (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 86321931657363) (lf 16107315312) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 14832804037) (lf 2072789)) (node (node (lf 2214830101) (lf 125356808634426) (lf 2214830101) (lf 2214830101)) (lf 833265998702641304) (lf 139103322218701) (lf 9482770506746634698944)) (node (lf 99517145063587) (lf 106115691405495) (lf 130857454854310) (lf 3440961)) (node (lf 837765199746654370) (lf 128107668906181) (lf 139104127590573) (lf 3506559))))) (node (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 972891882211803272) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579237) (lf 6376071191) (lf 138553767657652)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665770) (lf 9298167940976811278492) (lf 3416479)) (node (lf 125906229469349) (lf 106115691372703) (lf 7584161893) (lf 3342673))) (node (node (node (lf 630801) (lf 1187975) (lf 630801) (lf 630801)) (lf 15906349229) (lf 13758980293) (lf 140203773485287)) (node (node (lf 819742003801809030) (lf 100066832859176) (lf 819742003801809030) (lf 819742003801809030)) (lf 34638307680279) (lf 123709622395033) (lf 2072701)) (node (node (lf 6375596059) (lf 15705112682) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 140202699612367) (lf 3326223)) (node (lf 127005875298467) (lf 9371806279240076607646) (lf 1080992019110461608) (lf 3408225))) (node (node (node (lf 148437157003280) (lf 17046757502) (lf 148437157003280) (lf 148437157003280)) (lf 12819226795) (lf 1071978771065200842) (lf 13577312605488510992464)) (node (node (lf 101715094446217) (lf 13423247412) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813337) (lf 120960977551514) (lf 1720444884832075870)) (node (node (lf 53330676293657) (lf 131956025983066) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 141302345490649) (lf 3162407)) (node (lf 128104984289447) (lf 141300197744801) (lf 1941613) (lf 3285391))) (node (node (node (lf 1319057) (lf 14630469649) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 8855446076609906966672) (lf 141303419314353)) (node (node (lf 102815008776339) (lf 125356540198966) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 123709890977997) (lf 141304359002305)) (node (node (lf 11208532131) (lf 16913318012) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 1603340847951945764) (lf 3522871)) (node (lf 1342130966160048171) (lf 125907840344261) (lf 139104127639781) (lf 3391869)))) (node (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 7822122132367603810436) (lf 105563317338136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538930286613) (lf 729173) (lf 6980042808)) (node (node (lf 12684894365) (lf 123158187999296) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 6510338139) (lf 3547567)) (node (lf 8412526040113556504708) (lf 105015911309487) (lf 1621357445551783976) (lf 3490133))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 14832771277) (lf 140203773485231)) (node (node (lf 31337759301653) (lf 116559507521576) (lf 31337759301653) (lf 31337759301653)) (lf 11437260579666835849238) (lf 1794139) (lf 14020088513050138345532)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 1144036915530023070) (lf 3162391)) (node (lf 8486322024707295297670) (lf 35738222010401) (lf 61030211084331) (lf 3514795))) (node (node (node (lf 1302663) (lf 11275477032) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 114912858317001) (lf 141303419363565)) (node (node (lf 7969822186296669536392) (lf 125356405981236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655849) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 106113677910169) (lf 15436873824) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 123709890896033) (lf 3309867)) (node (lf 101716168319113) (lf 106115557105825) (lf 68726792478797) (lf 3457393))) (node (node (node (lf 10403094675) (lf 15301640209) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 1531274456747122708) (lf 8892402629997261095088)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 15906709733) (lf 3440955)) (node (lf 102815948431523) (lf 1026932878649892996) (lf 139104127639725) (lf 3506557)))) (node (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 1252030385236410391) (lf 123155503644696) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11363464596172608667668) (lf 729113) (lf 8389615707)) (node (node (lf 14832607389) (lf 131954281152576) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 8523604059) (lf 3244301)) (node (lf 96218610196643) (lf 140200551866527) (lf 132506789404873) (lf 3490135))) (node (node (node (lf 1417349) (lf 14228185172) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 101715094462613) (lf 15436415016) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 12765696389844770185242) (lf 17249050813)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 12986944728738600517712) (lf 3162395)) (node (lf 31339370061861) (lf 11806208974138999439392) (lf 131407546245323) (lf 3457381))) (node (node (node (lf 1695903) (lf 12215001142) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 50031738724379) (lf 138550545711156) (lf 50031738724379) (lf 50031738724379)) (lf 4362543157) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 8302034753247350751392) (lf 3391797)) (node (lf 6789194545579406164104) (lf 141300197630113) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 46732801155093) (lf 15704342545) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 121510599237781) (lf 1007667)) (node (node (lf 2214830107) (lf 116560715481146) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 123709890928845) (lf 1157564759124345056)) (node (lf 55528894341157) (lf 69823216672815) (lf 1062977070777794724) (lf 3350935)) (node (lf 129204361715875) (lf 119311039013061) (lf 139104396091597) (lf 3408255)))) (node (node (node (node (lf 7379382255801213173892) (lf 15704563818) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 6241787981) (lf 132507192058063)) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 6510288921) (lf 8523833403)) (node (node (lf 2214846487) (lf 14631370842) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 140202833862875) (lf 3162383)) (node (lf 127005338443943) (lf 9371810785588751548590) (lf 132506789388457) (lf 3490139))) (node (node (node (lf 918828892453732484) (lf 1884295) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 16040730831) (lf 62129856946281)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 122610245001371) (lf 16980484285)) (node (node (lf 14966841503) (lf 123159932829786) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 123710025212121) (lf 3211553)) (node (lf 101716168335525) (lf 106115691389089) (lf 130857723322538) (lf 3441003))) (node (node (node (lf 270353) (lf 1638417) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 132506252353741) (lf 141303419347153)) (node (node (lf 120407194837147) (lf 13423263798) (lf 120407194837147) (lf 120407194837147)) (lf 4362543129) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 8264866511433774596240) (lf 138553766936676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 9445746396616225063072) (lf 3359031)) (node (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 132507057873125) (lf 3449251))) (node (node (node (lf 99516071190675) (lf 16912449553) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 121510330671253) (lf 2072757)) (node (node (lf 4093911069) (lf 15436562490) (lf 4093911069) (lf 4093911069)) (lf 864792845361676440) (lf 139103322218653) (lf 1157564758318907584)) (node (lf 125905424130211) (lf 106115691405487) (lf 130857454854310) (lf 3522881)) (node (lf 1053937981860438178) (lf 128106595131529) (lf 9298240007368016167116) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28b607684c8945703b418e4a298be600fa513c9e30f6128963d8856a944717dc33a4a0b8bee282a510c38913e5287e4cc8758943b26643c64a1b86fa0aea50cc1a10af9285e1c98316942b144c3654a138ef60eda3a4c7b30e91284631886d88f4b278c3d24a0f8496016a386c78f0d5a1c343f74a0d8ef61d5e3f487568f671fa43d94a0b8bf200fa39ac7af0e691d7e3af87f50ef11cde3a887e10e6d280e2868a02941304fc1d247398fc61ce2503c343062d281615d83cd062d280e38887f30d95280613983e093ff0c8c35649fd8c3a19b22fec5fd007d27ee30e86da93f31fa43f349f78706268a4fac5110d9527ce17282ba93e311842ae49ef84e60f8a4f6c4e5098527ae1a9803e93d30b9c15e49e78e1a1e3a4f2c78f0ebb1ebc3ae478b8fd21e2a4f1c7f50fe5278626786ac93bf0c1c3b5c7110ed527761f4840e93b31e543ef87f893ab164c2c049d38c3a19ca4e8c27f06520a424ddc1fb0b8926de30f805a935718542e247bb8b9a16c235bc7e50d671fd43dd44f38d66254434a869b12aa255c27986b70db21b9c371890f12a619ec370894d072626bc47246b78d662544350893f136e03b434d8957107621b44e8839509e61a544aa88190db61adc4d549b78d66254434d8957107621b4350893f13a20e54279869512aa1b6c35b8316935b10ac26344f38d66254434d895709e620ec43686a1127e26b44e844f389e61acc4a8869b12ae1a8449f886d107626ec4db89c9888613024ddc6b312a21a6c4ab89bb0c62253a4ddc6b312a21a6c4ab869512aa1b7435b86b312a21a8449f886d10760c5418b824901d6016a4dbc397072a016a279c6b312a21a544aa86a1127e13cc436881909ea00fc1a4883b136e0c5418b81ef01da002a4dbc6b312a21a8449f886d0d36255c41d8397072a016c4e8869b12ae1a544aa894f0c6227224c9c6230dff1b8c36c46fd8cfa2552359c6fd0d661bfc4aa46b38d6626dc0fc81fb03e621b441d88190d261a5c4ab893f082e1054005805b007e27640768397022e0c5a37fc9b70d6616ec0fc81f310da20ec40c8429007e0d2c27a810d127e1a744ab8993062e1b641cb89d48dfb27644aa89b70d6607e40fd886d1076206437f89d31376243c37e89530dc6255c34e893f082e002c02d80ed13b70c5c09f84c293b326dc0fc81fb10da20ec40c86930d2e255c49f89d10016275e07684c293771bfc4db86b30b7607e4436883b13762554349869712ae24fc1c189d10dc126ee4db86b303f207ec436883b10321b9c4ab869d127e105c005805b01da26361c083168dff26dc35985bb0b7207e437f89550d820c344dd86db12ad1bfe436883b0d261a5c4ab893f13a21b6237ec9d3075218f44db86ff062626344aa86fd0d2e1b54261893e8dff26dc35985bb03f221b441d83170dfe1b8409c89d58882016a4e9c9b70d6616ec0fc886d10760c344dd89570d6e1b844aa89d10d2e24fa4e7c70b0f6d271604a82aa9373273c3c846b3936e07e40f9886d107620644e286b312ae1a4c34e8955127e03ac072805b0bde00fc2de84f3088a1302359c9c5136e07e40f9886d1076206435989550d2e24fc07580e513a226e401f84c1137f10dc2de46b3936e271418989bf0d661b6a4e4c6b50db1271641d886d138a2724264893f0d3a255c34b89d312a91c1e383878b08d9274e18b839713721b64359c6b30b7927264e289b703f207cc4e4893f0d3a1a5c4ab8955139a16f42f385e1129a254c4e9839307062394487867f119a0b144c749d3938a0c5a4e6c6d7062d2726436883b1032131c4e889570d2625544e484f5007d27164db81f910da20ec18889cd12ae27144aa8697127e13244e8c5290a4e016a4e2c9cd12ae21b440c89c5137e16f24e7c7110f1127364db831103e621b440c86930d3a255449f834b007e272627984c6938713cc01f49b7936e0c6c41d886d1386255c4e489b90b8a16fc4db8819138a255434b893f082e016c4e5c395063927264e18957136e0e5c18e49c5869617ba4e1c9b710da2064349895513860c6c4ddc69312aa0d2c4dd49c38b8617bc1a5831a936f21b441d88191386042c4db80eb138226e44ab8693137625542f785c2938316fc2e28227085600fa4dbc9c3021621b440c893f13821a5c4db49c390da20ec40c89c901d6039418a89c30b7e17142f7841712aa016c34989c4939324fc34e869712ae255418a89c307260e0c2df88e5121e17842f382cd12a6263c4a649c7849605b24e2c39512ad270e09b886d10762064127805b0c5a110c4ab85c30d261a744aa893f01ca17ba4e0c93f0d3a255c2df89bf8c4e253a4dec16f02d926ee43688190d261a744aa893f0692105401f49b98c5e18b402d47218e421c0e01687030e2926de2f78954936b066c4a749b38fea1d7a4d8c5870acd26be166898e935b18cc4a749ab862a07d400549a98856106a2f7c5ef0bda00fa4d3c417134b149c26049a3867a0c5a4d0c3710d91267e2e9899d86661aaa4cdc721008d266638487ea932f0bbc0684995833616024c9c6e50dce26344874991834216024c7c5870d1526364c682d70cfe23324c6c67d131725dc3464989859a23a24c3c2d711b9261646e898385ba229a4c0c493124125fe4be88dd05ae23024bec2c9059a23124bdc9590b0e25924bcc493129925de24784931261) (ReplayFast.packedGroup 6 0x2ca6289848894530c7418a810b1381180616182c911920cf41ec45f58bea28a22ffc5ff007a1802593c1a105712b1e2c48ac6964b0a041b8830896470d9c46e43a1834e0b021cfc3a100aa0e7a590c7eb0f52137435680ff0a712c7e1bc8b1d8a361b2a58dc24903fd14062818501007d2c6627e84ff007d2c5e1e683bb05710d5e01d803d06ad2c56246846c96270e1c04e82ba962324041918914961f10c423147d58faa19e2507c019141d2c3631283950db52c2e13486250ce52c261cd86dc960f09fc13e88da960b003c0898a0a9607123c3444b018dc21b641c187008f8b1f843e24aff92ee1a22399c047012e1c943e3873295fb09fc1484afb87260b02539c69514e52a6e3498a9a95f31a4c354478d8fbe1e3257bc6270db12bd63ef87b495e70dac13e8a6b058a2bc63f58ad505551d9e3c0876695df01c455c4aed86c60f7a575c69b0d912b9e17b83d881430284566c071062d2b26371861d0db12aee0358065081921e603580690b8e1734337861510f12ab655e86a895531fd455d4a918fa21f3a3c7c6ef0ab91d763c7875d05252a3e1b386c894e302541658acb06d62b3415549dd89161a32391c723008d21a63f4879b09651e963d28538904f1b9c52647ad8f5e1eb23c8c6950b961aa2357c4930d1914fe0768ab880671adc2d9402f8d5e21f43c8802f10ba14fc4138869109601a403280330d120b441708585152121a629f802f10ba1e44033806501160bcc55480d2904f019c032848b092e212c04582f301a514fe29f88528fe71a6419486ac8a7f00bc42e86af10fa27743c8806900ca00cc16182c905b229c442b884f0a8621b424986890b0a2a3a019c06b00ca1a344c7868b091621c42c287f2805f1abc43e8791005e214c16b8868805f27743c8802f0a3e21b42498adb0d1a218442584a5104d00be57386af10fa1e44019802f0a0e14fc4138869931e1a2c438858510d22182413c2cd05be2b2442b884b0136022c4134aab8d0221c24ffc2cd0d191c4634c89fe8d5f277435786eb10ba150c4368adb10961e44249806700ca2a1c23a848101a51abe57389dd09961abc42e8aab0e2121a6035806507d2103c24584a50d1a0b7c425471180d601a438886728fa70e4c36d47118b0a1a2c16e87d28d5f01ac034806715da215c357871107c21b5c33985850d160b3c3e9c8610b46213a388c2c305e62baa357caed10ae2204035806900ce00c40178853155a1b5c1c1867110b20d7c2e3869906520f8c35782c30a1a1f9438887d310d21a3428f849310d92bb6034806707120f8416182ed15d7212c574c4970d191f4e34b87990fa612d433c80d504fa0a0442989f710b12af655e87e495cf1e44026804909de13e429549dd8f220134024852d09ca14ba3f9c9dd10c11f2e3f987f50f952b9651c86ac95c728e43634ae18a721ab456fc9f90f4d2b7613e829095b7127c53e4ad989321a223dbc69b0f6d2b5e3fc8ad58fbe1d8a569c7fd15a3279c2364acf893a1a3a55dc69d157529be24e8a7c8f2301340248a6f0f2214b2537c033005e29bc285851f0a1129be3c8886510da123433d86b50d7a21c45378688959b1e5c3d787648f2314fc3c84ac980ce019416182df01a2212a3c8c8650f222b24542c84b091e1a24346858505c2213c54288749593123c035806700ca0344161868f0b0a2b223c8c09310ca1434265848f0f221222413c06700ca012441380a301520ba406947918f221c443c4846c959702542444ac9881a2182563c25b0c912b16305866e8f6f1834363470b8e161edc2b64ac38f1211c255ac69b15692a16034806505860b445424ac1834e160a55fc1a70b012af63888abb8f3212ca55cc41b09912ade03480650b0a162c0f0884e8eff0ecc387c70f0efd2ad63068a9a95670a04155499993321ed2558c5850d112abe17283e2955b1b6c555c61d10e92aa62528860954f0d941554aa58d2a17343554aa38b92161c2b247218e42011a4e9c06b00d200cc018861d13a6181c3374aa184fa0aaa538c06900ce0b5c1648a7110b92a7e19083b2953b0b5c13f832105212a6e28986c693a701ac03486e313a52a66266846c952f17242b24a958e221f4c33c47138e2600b2537c06b00d216142c38a6e952714342ad4a8b90ea299c5454a9190ae213c547ca6710e92a3638486ac9517215c544c2c90d192a1e161868c950b077c0d0885695070e24540c1a114bd29fe03b846e94fb0b7c3464a7b8b9a159253cc2db0d1929de245868894eb129c4304a738b9a1aa2538ca6d10ad29be33a887c94db0e241f04a6b86661ab2534c6950b961aa4384c7eb0e121e34236435b884e0fca1acc35b00720d62533c2eb14cb06840ef49eb86aa27aa531c62114c306942be4a5f85d60ae252ec15909fe156252dc437007e13fc3034a5988660fca52bc929115a16244914a558c4219ca529c12f02760f7a4e1c4f513852946221843b0ce5293e31184570ce529361c486dc94970bdc524c15b01a1291e253855c948b18742bd49b78c4226da521c5970af9290613983da947f0b5c3464a3d86e2285251dc6a91473278c3f24a378e221fcc50a4a358a2628ce1b586ca8f2b1f7c3ca47758fea1e421bdc04706f61c943e387748e5f1cbc3f0873c94630bc450049ef85e227ba393c2f104e60f62382c0470e0a1c9a517c3290611)) (q (ReplayFast.packedGroup 6 0x9e20c8c011032105860338160835f00640d741ad803206b21f9c01307e50fbe00983ee87eb004c1fa418f8022063a0c5c01103150636008818c831300440c447e780ce2cda3e8c00f16b11f3e213841a86b7004c1ad4763842a09e20a3c14705aa0eca300c1170a16097601e8360841f006c06840a1814220dc432837f0702016c12e8935041e09cc4db85990ce6115c48e420f927224d4050837d11c20e0c49e883710ca0dfc1c0805b06c61804498820f0cfe232413e82c916821d8c56b47b58a2e1b2a107c93504ba02841be88e1070624f441b886506fe0e0402d836312761a4c10786c90fee1fec3f487d10fce1f3c5b889330b2a1a0c5b488c904fa1ed25b8c5870ba6263c34486a90c8e0b4424584cb0892224c0ad855e841f028449a837d11c22dc449a80a1070624f449d837d11c20d8c1d483010d06083c4994b438ab615540ad84ac8c0324e449a80a106fa23841c1893d106e21941bf838100b60d8c300893b170219fc464827d05922d0c3b1c7f90fbe1d8c154868b03262e1e2c2858096870d8c43288150d922bac34e8937125e18a45a14b818cfe2dc646482c916832d045aec5850d152d0e20b85bd0b8a17bc18984f5098d1806298893501420df44708383127a0d8c1d48301041e180259dc4170b792cce0aa83e296630d8c50a4b2f888a10f43394b2d8cda10fc33a4ad78d921b34575869d0a1a24dc497841709d2130212ec0a104ba24d42cc8865106e0e044db857a84bb028449a8383127a20dc432837f0702016c1be88e106c609742ca868316d2232413e8b410f6b15ec2c08629032624dc1548ad715d5097649c80a1126a0df44708383127a0d8c1d483011266097449886f31276083e107891c8ea7105c260420f8ba61a4c2c381b110c6166c5a086c90ff21fdc3fd87df0fd21f443da87630fce1f3c354820f083e191a12ec25d12711c5620b86290b790976298858715fd083e2e986a90d560414324820f005a1c6438a87c70fc61dcc3a9833b04ba159c13e828d16b92b3600d840c94a7105c22340a1923a294c050833f10ca20541a0803f126a2d0c2c28acd12660f9c2c081c5037a2cba566c0a104e624e42c38b428f831f443e040a194a60d0c49d80a1126a2e045c38b430b0a2b3449e8693165a24cc2c389390c2a2cec49b87ed0fa21f043dd4b2d926a294c19f8865102a0d0401f8b430b0a2cb41f38581037e0724597c57708621022596c0a114a60cf44648b3111c20b241f0898b14a60cf44648b3111c20b2440a80a1165d2b36529833d11922cc447082c9014224d45c0883710ca18cc5968b3294a72d0c2c2893516e2294c0e1858094a72e0449a80a116e20b0c566883710ca26dc5298b3296e32d0c0508b3111c220541ed83dd04e624e42c3893316d22e3c597cb2f02a62dc25c7c0a107b62cc44708b4304e624e42c3860192662da44c540a19662238405083d307a218044c580a10682219440a833f007e2d0c1e88b3111c20f4c3008b8f12660f9c2c2845b13ba10125c7c58712721bd44c540a181421bd44988b8f05862e525c7c865106e24d45c089b704e62cc447083d9029e224c168898a96e320dc5c840a1926a2d0c49c858712662e042c2883710ca20545c78acd0142099c1368317062a2dc44ca81fe96e318a40fd8b7100b52b3659888e1168624e42c3893316d220dc17b8b33159a02925c8c0a71665028659888e116d220dc1ec815b01422cce599868c971f2d0c49c858712662e4440a8865106e2d0c5c089351272161c4998b97171e0f5c133868312622cc44708b690c62016c18b8b59026a2d4c5c94b99837a16025cbc93112722cc44708b430b0e24cc5b48b9585ee2e4e449849f0d192e3e1ec8b8f172319ec37b4b8f8c6218cc5c1805a971b006c0694b6985922da25c5c2910eb31f7c3ac47bd8fd21ef25c4c19f0afd2e1e3058b80970b16142bd4b83825a0c5a5c0cb430b0a15ec49a4b7f82720c5a5a1cb4312392df622f855a96f7178c2f2803e96f307cc18a4b77843607fa5bac4dd06730ce435647a3847608e4154437986f2145628a86ca8e3700b43d1871a84bb1aac324820f04b92dce08a855696e3039c0054b6f8d2a172c3554b6d899e24ba5b5c66d086219ca5b4c68311912d9e09983e096cb1edc51c87909677219440a8b3a96c705641ef4b618d261aaa5a1cb4316bf0b0c3454b5d845e08b41544b5b83f20c5259ac44f08112cbe00d8b2f16692d0e59888e11686224c24b82d10d1d2d2624b868e96872d245a1801b102a2bfc597c4a702b6034c59783dc96b301bc084809096af1cf438fc7e10e3e011a5aac169031d2d4e00d80c896a3050c1ec4b4f82d60c525a6c7cb0c912d2e34b84cf0d512d0e5a18b4996661a225a3c6290af52d16164868a96872d141e8883716622b345a180a8968b2d145a389390dea2bfa5a3c83716622d1c40a863d0dee2d2444984970d112d2600d84a702b6034c1ec8b2f80da2cba5a3c34307b22b3409780a8968b1bb457f4b43826a0c5a5a0c60b0af52cfe2a583d8967b116c2ab4b3b863e0d0c1a0833f127600fc349845d0d56171c33a4b3983f60c52050c12f07a6028259bc12d020e057a59ac01b02b6129c0684b33891625dc24b88930036292a598c2eb0572068449a4b2f867a0d040484b2d8db61b74222813d00b52cae37a84610ce5) (q (ReplayFast.packedGroup 6 0x1e143a5872d008a047403d81e70b96127c226853a981b2dd43f587e50eb21dac60649df84fe277a3c3cc2b06022f6c5c08c3d0f0d2fd63f787ad0a711e1e35782c305b6124c2898367115621341b9837506c61a9c1808c430fca1fbc4f187ad0d121b1c5fa84db09ba011e1b3837306ea011c38287410f0e052429d86410899310e45783290fe61aac26d8b75109a266c38185db18831a0445a4c3f93321aaa61ec2d90d5d30ee138867498730fa42bb4c2d90c6301c340886e864b0c9438c873b01b130ae5ed8c2b1862255a615cbdb06022e046168c391855277e192820b13be1d52615cc2b116530e626b87f3146f28dc3f24c3780f20a52616cc2d17b530d63f98c338e3a1faa618c4d70fe61fac617c78d162930b61b3837306ea0d8c3538301185622cc42688ab09ae12643f987ef0f5a1a3453c82c3185130ae23482d9131530a62898bf58a72050c1ee83e10e3e087c39e835f01ea05225edcbf511ae2f6c33e88c8984f234c30688d497b7235c46688a50cf62f6a612c2ed0576024c5944bf597ea2554459867b129a308616c8c06981305ac0fe4bf598122fd434f8c2097eb2fd46104c2392360d944784c2197e222fa3aec75d08dd307e54a87b10acd307606c830897eb09fc60c8bd117ea1264161827f06c60aec04985130375306e2c38688837712243cd879280bb017403081ba983312643464c17952a1ec260ac1f10b7d304e03c82929813302445e82d912761a04603895e982304cc1ef4c0f800a0062606c29301f20c22605c2530c99302633e88af05b219ec4998c078b161a2a602c4410f9d300e30a857a864b09fc192449b893629fa600c8730e412ffe0a4853c864b0c940b8829096d31e745b44bfd93b21b1a5fdc5910af52fe61ba83730e412fde04982ba97eb2f7450a4bf380c6017c29d4bf1891a2f92568cad10e492fbe5ee86ca97db09fc5ee4beb8d3e1a944a5472f823e035c0a4872f012d2fa638e879d09652f9e38c874097cb0b643464be38b161a225f0c50f11952f7e498850f125d2f7638e87f897b7233c5ecc58b15b12f5e13f879a97ab1a345e9cbd305ba0b5c4524bd391560b644624bd197a20b3c16c88c097a3229416488a6979f1a7c34e88f8979b2f342898517127d2f364ab850f12952e5e14082a896472c8c5cb4bcb83da17025e4c43d08192f1e1b2832307612f160fd8a2897871a2c4bc858b092622ca1fbc3f707fa19ba5e0c81713fe1fd25dfcbbf114e0b844454bbf85a20b3c4434bbd91d617344734bbb92ae133c4a54bb992c2162c45f4bb7849209340b64bb5834a160a5d9c1fb16f616fa5d8cb7b0b792ebe02c84410b8a20a40fe4bad8b2e15ea5d5c6990d2a24025d4c58b0d212e9e09e80a6974b1a5c34a894497472e5c5ca88e897430d9c1b888dc96471b2c5ca8b2297372e6c5cfc96f0b9a25825cec13901dd2e6e2b28960972f23cc51988da908b21144b585cd12b92e561b886ca9727111431c80550a592e46029804f0a592e3e32a865d0b792e0634c8693120d2b5e09e80a2940f0f942034847827a02a2010c065004121162e585d312b520ae2498497112d00be01784ed1055210e34b869911f1210610a85be907f124c3f1483d8eee133c3f1483b8d321fcc35485d3119d20e60078013090920de24988cc906b131c4178833807603ba418c0190b0520be2de88290c1106260b48188905b1634345482b897213c401f88298b7a086c2e24189842e06223afc75f0761002e410800a904720544154817902220a23fac80d0fe91fa641187e88fc720643f147e1904a1f823efc81f0fbd1f7640987dc8fb7202c3ed47d9900e1f623ebc81d0fad1f5640d87d48f8f20243e347af901e1eba3bbc8170eed20161be8a0680b7201402d4015801a0052400c01115ad1d8e11e876280430034010401d801a007200fc00d003d016e400805a800f001c02d4005800a016a005c843001520ae41b800a905320cc00547f5905e002a3f4c84500151f8e41d800a8fc3211c00547df9082002a3eec83500151f6e416800a8fb320a400547d7907e002a3eac83d00151f1e415800a8f5f20c400547779072002a028c0510015013e027800a803300640054015802a002a029c0530015005e00b800a805b1ddc01640478f8e011a38cc7c70e311d163ee87448e631f74398472b8fba1caa3a6c7e30e991ca63f187288e971f843a547478fc21d1a38ec7df0e391e6e3f487d48f331fa43cd476d8fd21db23c0c7f50f311dc63c087708f3f1ebc3cf47978f5e1e5a33cc7db0cf11c963ec86788e3b1f5c33c40478e4a011a016c71d00591c5e38b802c8e331c640164b7185a22ba25b4c6a309652d6616d8ace947b1a7c51e4a05872628125aac2ed162529763798a5c9683124c51f425f80c2097a0a4c05f0291052e02f814a93431a7c4d0444b80c6112a226c06308992cde349899c961f1a4c36447bb8d2a1eea56bc21716a91d8e034876294b301ac58749b7802629621f8c01307e1008600a802088c701ac231446780d6119a232c06b08c90236007808c811f003c0474091801e024213bc06904ed09d6034827484f701a413d415d80ce05720b1c06702c5007600a801c82cb019c0b2401f802a007a0afc06702bd028e00b80a2814f005c05340a5802e02920d5c019035502a600b80a887db004c1f6427980d2) (ReplayFast.packedGroup 6 0x1aaa60ec01b0815277e00380168e77056c06946c58c2a15f226ec1750b1615a2258c45f0abd0c9e138867083cf056c1ee4125864a277c5dd88bb09ba1b1442683290d3e09fc09284b10fd61f943ac876b13c60c1c1848bdb0d92049c306899b0e721d340f383270a2e0362258c84d06521a7c13f87f30e6212c426f84e10e321c0c39d851b1839315e24e8a78824b1b1442683290d3e09fc36587f90fee1e544fc876d0fe61cc418484d109be138438c873b024a0826247848883cf08240f346c5915e0ca434f827f17da1b2c2868c5f0fca1dac18480d50a2e27b445844dd89ba315c362850d06ce22ac45d884d06521a7c13f8c6105b6221c28b88b118ba316c4574c5d82b622ec27285570892317435587ed1522191c3408c658b0e22d262ecc5d1175315e245868d05b6221c25388ac89bb22ec34f84dd18ae1f944f188ad0d8e182c45b8745116a31662c38b0298af213462c44dd9176318416d888705860d9c4558371114e0d8c353869f060222bc63287eb0fca2bd44f18681116a161c62b84dd157a22c226ec4e509b9315e45d88b50ba6213434f836711560dc445383630d4e0c0426584dd1162315c0bb856689bb22ec36388b70f6e22e43058809109e2d5415d82b90136069c0d484dd082e303a632c8af18be22ea630cc61115e318e247868c98c3263c6204c5f86521a7c3558c5d8ba6310260ec99b17b61fdc3b68c1c89631464194869f04fe1fcc39884b109a6135418487030ee2266c3ff8bda97771ff416c8c0712ba1a045dd4c5b9866316634f87f30e62138426f8bf898af134c26a8bf8986f1dc43f84be782b615624efc9df117a2f9c45d4a279546289c3db4be78cfa22bc2478c1b0cf622d2238c07508e1192e03180610c952f6e34f83730bfb183c36445fb8bf617f25ddcc491271277e3fe89de864f09fc1938c3693bf277c4b84b51891e24e24efc2d9180e19ec4ae47fd85b220b23a2c5930af51cc619585d78bae1aaa32cc4d716290c965ed86a70e8a236446683250df61bdc28986590d3e1b2c3fb87fd13f21eb461288c70752214446688a511a21cc4310861f1776214c464811b09ae126460c86ad0d520b84195832d17cd19664668513118e30941b1869f119a2294398860b0cb21b1c5dd87f70ffa23244fc87ad09ae126460c86ad0a720b0c18f8b508e632eb44684723870e277a04bc7230e62025c2444c55884e0fba629c70302e705cc2b34745808e1d1445f4bf597ea1fca621c68112791d164ab82d918321d1261ec27f0d462a525abcb570295287e50f87f2985f287c1494adf8fe62b7c29b4835813e0aea395c36712111c6e1b386ca8dfb0fa420544dd906a136e62984c0852b1cac03d4047808e22cc16c898b08d21c6a023c3250dfa1a9c37b863d0df60ea435782d905b6213402388af09ae12643f987e50fde278c3d6851309b9011e35783250dfa1a9c37b86fb075211a416c884d06521a7c13f80470ff21fdc3ac89f90eda1fcc5ba86ab09b630bc1058295060d30be234869f06ea0dcc621404785b2144c16d884d0c7a011c3f987ef0f5a124c26ec69f0d960dcc1ba85370a721c7c39e8783029200ac22640478d3e1b2c1b983750d8e11a442684db09ba124c62187ef0f5a011c34446fd8dfa1a7c5f641478642051a37ecc2f0dfa1a7c28986c70c1630f445b8493188d314e09c84c698a32d5c0a44c4f8352160a626c1a30571312e084806f011930be61788b3126231262478be4985f0c942898c2f115e1a7c36388b70932182c623cb850d1131164f38470985f1a7c365836717e230ba61ac4230e0530be49d890b05b21bc44168938985b078c2df420b86561aac105830697cf14e429b814908422f9a4efc38510a50c961928bdb06022e044ef88d89857021408c4c298d960dcc1ba86ad0d5214dc19584210e41277e4ef88c9114a2eec612c8370d112eee2c58681119d277e5dd82c3119a135c4528bd317a20b7417089df17fe28544664c0d884a118a4efc49909ae2144353830106c60dd41b989df0fde1eb461449df86e60dd41b188890932135c42886ad0d520cac1968c0d0f52277a606c4990f2a3092429c853000a001c3ed4bff985e1fe25ddcc191199277e38f87210e7a10845ff478789ae11b2192cbdb064a1e1c5dd87f30fca0c045c0894b0f022f342594787864a0c045ed8b8113be22cc3c388b093bf0b644ef4b6d89ae2db24efc32504fe2f6c1808b8113be22cc45884cf1869277e35789de97df2f345f749df980e2534340898a8f0f133c3f987870fc91e8626785110fe628e436547878f0214442594325864a22fc16c8786824b049406c478798560c9445f8745927a301c3408960864b30ac19288b30e370b6438d44e389c61c643d0471b9262301c340894c864b30ac257827f17b60ca41808b810f0e0c94426871b0a261b2c3fc87f70eb227e43b687f316ea1aac18384db04160a5638b872b0e8a0b6c14a874f89261a223a5c0070f8d0a56105807b052a158c0bc471b909a09fc194874b0a261b2c3fc87f70eb227e43b68afd0fe60c24183820909b61c5c38d87190e8a1d3c39d817901b22a9402281e6864b0c045c082d9064a1d2e13f832918191cb624f8a78864b28dc257827f06521fcc35584db13be30b428986cb0ff21fdc3fe87590eda1eb41498309060e1c0c3898719064a)))) (q (q (ReplayFast.packedGroup 6 0x1dcc16c8c991011126e26084450b79048e31685270dc1048609081230d9500de01b800f05720b0c3b940378006000424d800b0d061f6c649880f10220b5c01b882d0f8d00de01b8825001e00340088c7d0566076a412c24104f1203e0088c930006000424d86830fb6003c006838906fa2094407812505d6077464cc1a10fad324e001800109361a0c3ed800f1926205c1c4837d104a203c64c81249927161400180010d061f6c643c2d70d15205637086550db9126e34088150006000434187db0936204463fc2d718c52a4e3758c868937000c00086830fb6126c3e382d90ee5206612581ac900f27e43bd480385da056c1ec43bb8dd60eea24dc00f05d6167c63f43bb87121b6a11bc48b0006000441f84970776201a116c237045a0ec2007c00f0916200a009c1431525003e007849b0026202a406c4911595003e0078811059a2032009c00300021a14341868d0d16205440d84990b0e162c40c87dd1042004c4044c8d89a21a5c356432f89a211ba106c32f052208341d8449b893620640078b411021321630b8700988b16642be4c1383f20c725b4c2450b7d2a7e12783a4939707e44e54a418e3a1df251bc33307610cc61988c1293730b141b28a9e903f1834575449b89362054247880d001e2044162868c9027204c009c013001a168c642449b903e201c001800108d2128c24d87e9107213943bb86971072132c0078811101a09f441ecc3314d5207e24b8803801e20444ff880c8e77092418e4035985e1aaa007c00100061cec4058011001e00d419e829f05860bc43e386830f47301c40d473b901a004c006800300020044164873b0f8e1e8c40d88030b0a16342bb88210fba20742bd865113ba103a401cb4510191e8e2c58b448baf0cdc2eb43bb85ee0eea39dc80d0026003400180010f461cec40c87dd0b46323239dc7a300060004544849f0fba201c2d1873a8f470b2400180010016263c40d87738d02322c34642ab988a1c92095c5110d3a1b2c25a836301aa0c5a02dc6f1148100d6406805b101e00d40958807104a000c00087e90cfe1f6c164849b1832206434f82810ece0aaa39dc2f718fd0aae00180010cfe1f6c164837105020aac0498c9c89370004001867d104504ae00180010fd2000c000867f0fb619f462b881481f71e6c3b089c4806b203c01a880d00b603ec405812b05860b444038c93077504ae346868b0916003c00686850d06205440d849d0b16201c404815b05ee034a07dc8250d3e0dc4140880306520b24346849b05261d543ac89e313661dac3f58b0f172a0aac3d1830904161fcc355812b0e3e108c07d871289371a7c1b8828109361fcc3f587e515aa278c15584871729126e2458013001e000c00084cb08d6121441143bb801e003439d403580b62094407880d0006000440c80350fb60004001881907761fcc26584d7104620e42458a888777206434f8371146d00d6353880d001e00443428815093200d441083bb053e0b0c60c43bb8d06206c14c86890b0a162c63f880880b7203400180010ee60eec65387e909360e0c1c5838d00b6149c2918777107a000400187e9101e1a64140850d175e2da440f449b8002000c65387e9077614343b9880d0db61bb437588190016211c41f80350006000424d8cab1045126e007800d0006000426b89b907a60f3419e80c909361f6a4dcc003000226e43ed8cad8592306201ac035195932ae3428caa995b000c00089b919572a243ed49b9801e004414f8683058626e201ac037006a0d7c3428683102a206c2c38ad8993b32744094ca7901a1dcc1dd86e70a1a000c000867f0cfa1b6c3ed881507060e2c1c6827d101e016c2938523175e1ddc40c881f0d4a13345b4c71d16d10eee3b983bb101931de1df85588777000c00083bb0fb61b6437686eb1032002c1648c1910461a044dcc98f10350eee00780110dc21b641dd83c1053d1dce40689b9071a31dc653880b000600041c68819107e1dcc36e852902721ddc4d1880f05021a9433f86850fd220545b68ad08ee7202c00180010dd6002c3418c1b10350cee38c8773067531de4068c77137132a629484c0994f1bb429286dc98ef000c00082c9071a329c36e852518ed329e164800300021bb463bc83f0d1926e64dc8001000631da4dcc003000226e2652c3430629328e19e83149943090c13b4c9f8342160a28ac69f06ea145264ec00f001a056c25380ca9937123c23740ff876a03fc1d84c99800600042ca87d6992f1b9436c410382060ecc08080fd08dd040e082810308dd325628785369927129c4094c9184ce0942647c1f90b7d2a3e34f8a8e983f162c60f4c8d88c21022645c48f102932263498a6a990f0e244fd4c1f82ea307a63fc00d002231fa642c461081d320e09c83189903148c4c94c7f84e6078263ec037001a00440ee81e1047e09e263dc0d3019e04bc0b04c798bc216f263bc6330fad26e602d86310fad126e3ec848d159626e424d4c758882131a639c13302c131c6170868c98df17ac2f4803e98db00ec01c86068ecf1d9c33c4c6b862e086418e4af1825a155a563c36b04fa2bc459b45898b1218342b28ac70f661f32629c44b18a61e12634c13302b9319e1c9831498c313cc35288fa982f305c2b24c5f8d3213cc47d47e390da001c00287e298bb130c2648117085200fa62dc3370bb6) (ReplayFast.packedGroup 6 0x22a2687c13b0739343626484c1021a03ba685c0390a15342648185d311f9341e03880ee93bf00c400289de96db2db449884d1127d341667d84c909820434217850a99f710ec212846699cb0d6c26484c1021a10cc2854cbd833a0ae263ec03103f228a2638c11306c1314e1cc876498a30e341cb8919064224124e2c62d0db11d9631786da8e6b093c31a401384fa025403b8491058e27143b087650f161cd43cb846f0996004a3f4c031000e00143f44c098816103421683f297e309040ef4bc5803607825d7c01b03bd2e561268049806201222c4c5c90b1104963618124808f0a0c023449f85ba127a592c031021200fa563c06318a50496141812484171a6410547a18d321e82023c6c3008d127e24f8ba8956f0b145634aab80be314238dc69f0e351cc634c87309517125c6384a75888a2eba507c6991555274e3108cbc90e31a7c5ca486d8d3e2c92432c24518111e8e0b487a290c300c400380050fad02d605a87ea90bb00c40038005102d213e318804b0b0101ae0388c7c80d300c400280071061019609e82c0809b0204039404b8062283a024c007178900c60268049009600c44388ce510a60194340886505ae2ada032c861006221c44e9884f0b420194035886480cb21744e9884f14ea21b424c803110e221842d0804d00960124672885300d2019454549d3809a012c0248ce510a629d443689d317e22192677c6cb06c627ca672c03119dd338e1b88b969663064c5cb4add858a2b7255dc39305712ade53a8c1910d900d634c832900692aae19486aa93a700c455548858926003a43ec169031521d60fd85be8063338c01888850ac216142c3887510fa300c4e94ab383320ae2521c009012122061b28ab290f30bd4252808b171908be1d983b7045e097a42cc6170dd6215e1c186da90970e2452f40678c3a290a018c04d00960124033885314ea21b4396884b0e9e019c55d885d0ac200c42c2858b109e0bdc67d8ab680cf019c342886480cf19fc4408a7510da126426b8c1b10fa019c3fb89f90d122be42c2887910e9019e53a886d093219fc4408abb10ba01a40338857067a216454383d890b329d443686931661215e53a867f110221b424c885910ae33943058a9a99cb1a24672887490b329d44368a3d10b1340e57286c899db135c57c4ce58b0a162c6724abb9576338c2c2858b19da213a67dccfb031d34060d3819102d92ca62468b2899ff0b746034cfd8df619c267dc06900ca07840b381de99f307840ef8167031d2aee42b8a7510da29c616686ae946b29c456586770f2a1fe451a4a7594ea219443084a1157533de199827d052533d6365812909112a1634987890f1a278c3f586c70d1218fc57c4a75950a29d455d4cf3859a0aba678c4910d190dde3078377161d33be341887099db264443a4ceb8d320c8c3554ce98b2a2642673c2d7131d339650c884e99c729dc55d4ce184220ec20e5c2c103960aea035c06b00ca0fa42044cdf81da0c6a66ec5cd0acd335e2e98cd70ac9336e26b879099b303b42634cd7939e1fb43544cd583420bbc0ef4abb95762182669c0d301a201b40544cd18b8e19ba55dc87515761614034806700ca012c024804d0d161a24161848f092e2194425886101a60344045808110a602a416b82d910ba213c2cd8a66999f09cc3364cab8b2a32aa666c70f0761206615e88190575332e0fd85c299930d141a3803e938f16dc11289c7145117f611785fc998f1aa435685d5065a1c4a53fc49114fd331631588e8998710dc08b803e9983041c0784cbf88c212842aa4cbd8b322e2265dc38d0db932e63738cb78c6632d61c586da9967215c00380050fe932c637882730ce932be36481210462266a655c5990c111f0e23086f50abd17762cb8c02805b00b43e185dc98eb31d42614c8b9096001c00287d898df09f416282a898bb189c2bd4001800231724efc00113bd17ee00085fa981f00046374bc58002303a5d9c00117652ec60008bc480a300040284b9180022ec2017c001005d013e000804e802f000400b40538002014a00cc001003120c600088308a03000428045f5800217d258cc001163128a60008a2896f700045bd4a5b8002296a505c001141527ae00089ea938700044e1403f800200fa4e0c001138117be00085ee943f1a7428b86c69073166c2c0481b894a032a409c4270831202e0008b90901316342c387c7030e1f523d1c21703f91dde24c846e89bb0a043cd42378ff202d657a8564806f20fc34440138912004c05a400d85d60df459340038002006400b827d04fe1fd457d87ae80030004405800d0d0a322a000c00d006e000c00082d705b2205c11b8808806f00342478001000600344118a1f0fd2122c41c8cab09ca1ddc34b84cb006e206c3d186a90fd62bd426e8809102620864c7800a902732ac24588128f4700040018823001a122c50f87e9006e206c2e9882119561e8c4098808943f122c41c84f91955274650f89d09957000c000883e8f4700dc3d14c8f8c56323a653c6270b05327631386da99331b8c36d4c938c2a16f263ec13501452da6328855a903b166450c4811835a09345b4480f8a2e12223dac4590cd51dce34e87b480231b8c36e400f8a1e1222006c68d0586003c0068011103a1dcc40481a1156207723b9c03717c6206a01bc00f0006000434187db006e)) (q (ReplayFast.packedGroup 6 0xeae249869309ae0eb43568c630a260eac1d787a514290eb626b86930a261f943f789e30f5a318c50a83ad0a7130d602c8057007e03c420b874304f617fc11447438cce1974114422d869e0d3401f41b3898613040728415007d05e6199822d07620a4410681b3032a1d0c0bc421186661a4c3be87eb0ff228dc1d98b3714d60844657810118692de64148864941b0ec4506829086930d245bc4da19b42223c166888a9b430b7c16888dc98d3157c63485549b3f1a8c35088f883ef07dc00346658cca15626cec341067e00fa1a5c34b069200fa019caa50b9a00ca6cdc6310b0533861be82b88427084c6704d678626359a6ccc6190c3600124f0c4af108627826cbc9590b1622da661c95f0b1622f2018c0311985000601880008bf700c42fd4c0f8062303a5d9c03117652ec60188bb0972300c45c840078062001a002c0310009140601885008beb00c42fa4b1980622c62514c03114512dee0188b7a960b00c45824a5b8062296a505c031141527ae01889ea938700c44e1401d8062007200fc031003d00fe018803e938300c44e045ef806217ba19dc213067536560188315062e07cc072803e9b27165c30f857e9b2301242bf4d8f806213c4276803e96930b7c5a44d8d857202f41604d8b8446063a6c4c6db172a0b026c3c97306d6245a6c2c2cd0d15360e2ac855d085e1192664c031199136061138225053d201e4038cea8e531ca439f4d7f89ae29ca5b4c0310bde16fa327c64f16d11d2e018874a9afb122c31e89130d1a0b5c3448d7b91a235e6341897a9aef04346834d75872a0c5412486e096ff04fc5bf4d73849a06aa6b8c00907e600f40c744fb806213dc27d803e9adf13b42634d6d9ada25d434b894a9adb1a4c34e89489ad725c434989729ad3170c2de824903f91ebe0188007000a1eba6b3c24703f935960188415007e13ac06f84c29a5718cc3704d07826a341a691c4d115f1346e02585828f0f039418d47238f0e1c8c24b88888e471c8c4634c47848219ba391cc470f0e1c8c3458585091620dc24788c90d02233c4c78c0711aa229446884610036274c2078853090604ec09880ca988f1e1c391868b0b0a122c4638837091e11544648681119e301c56688a48e47231c3918059188e346c5e984971112122c46c801b106e123c22a88c91a4619f4623840d080e168c23e86f91a55348e34088cf0cfa143422284411792281c2d1882f11aa347651388d29a371c8c24b888900ae0b0c68d8d5517a1346e463837d11861c8c24b88890586122c62388d906c620dc247815b08aa2324340867d11ae348c68d82b71a39348e2ae85570dea132c27288d51aca20ea68dc4451a353476340845502b6033406882bd0102120c240801b080a1f0c2d381a700a51c8e39182c30916347409d813101a2231c00d8bd316aa2f4268ec2c310a6012c1208d23070a2f4c463801b1a3a077a691c24f1a462f425d7c5a3175d3556245883702b6231c693c01b19a5348e69388c71a3b166c468472391120b7c16888c50e4623023c7c2d111811e1e62388d90d121a341b18d550c1623443c388cd0f1e235c58787f90f1a34742c38d229a3b311c46c83630c1623443c388cd0f1e235c58787f713f21fe43c6824f11aa187c429813f02623474691c8cf0d02348c23688c89a3b235c2b08d1d0d0e231c26584a108c2155a3c7c24f0cf6233c2c388d5118e187c377846110a60f2409f8131118a1e3c16f84a711111e1e3058585188e23641b185130d9a1fe43ca878711ae19f433d88c9119e2ca42c3858b11aa229430a858111a6068434d88c105461c723c3cc4711b20d8c30585130d9a1fdc4fc87f90f1a093c3c388c90d02233c2c38d1d11aa132c267861f1196214c694c13f026e130a691c67b11ae1a04464824f099613444658d231a521302691c13f1a4535964658d618fca357e4f187729a6b1bd46674c47988e1b5c69a8523106e35566aa86889a6b311c09f86d70096346e2c188d08e871d1c3a14c47988e0e6c1c4839910a623443188b850d162f4c50c859b118d311e4608d1b1a6a23544688d5f0db21bb441b8c469a37093c68d8d609ac7056c2ae4d619a6a23546afc97d131e233c6adc68118c6232269acd351ab535764be868c9ab7355436c86e9184935664be868a9aaf188c36c4d558b0a15ec4684d538b4619d26a8c01b080d35361c6838b10a5352e13883e287932344018867b119e352c310861f10a6054c6a6827104e6194c32d8b19114a1b042ad855f0b160f2469e848b1a9f2f443474d4d9a96188430f885302a6231c2cb84610cea1afc35e83df027e156a6a5c57b0b2e231a6a4c0310cda19ac138845f163227ac3604d47827601ca6a2c1510ab9074e01881d30039303621d8c0c9a8702640274d418d262b8c57c4d3f8c56234269ec13d027e0aea69dc21504e934e6018854902b22dec3384d37833a297a69ac61d11a134ce5478a3919d534c60cd81dc9a5f06a42be4d2d8f361fdc3674d2b8aaa156422a813110a534a622184c3026e214a648c16719220642693c57d11a1271e018841501ca03b401f89c700a134961408c329a4714744294d2199d628e438d4d1f834a05b268ecaf914e6174c469861511a9346e1c688530c62234268cc2811a25345e461828111813456214841a992b123464a4d1398661aa2688c8fd02ea) (q (ReplayFast.packedGroup 6 0xec0778e029d032114740895e9d1b257c4b68a2712e13a2e42285690d5623f419488ce986b39fc0ea8e5d00aa00242c287cf1c0613040778e6d020e147c01d80a907de0ff41ff80cb1c9126f60ea8c35137a15cc7428e89000e03ac09f84c50f9e10540fd83ed0b7e164c2ce86389d13092c743c1f502d93a161ca8397000d26f661a81d507e60d6c1f8803b007a0ff41ff89bd09813a0e710896912b21b2c3fc8af50aca2114740c96d0b9225c24dec13f000e0e3c1ca837f03ea012c0048585137a19fc048816d0322074405480cf1ce7368434549bd999614342c289bd0b4638a65818e28937b0d8c6658e21137a39ca73dce7112c138867108e7a986b15c461a4e7f849e091c2df4c3587e60d6c01d8c349cfb2e0473dce5512e939de73b8e689cf31bd43384e778a1a15ac34487b113c61b2c73ac48f127939ce28685851cd215ac3d889e30d9639c645f8cff123539a65818932986b30d4732c13f026e131261ac009186939761cd8399000d07560ea8e5d1cca39a41fe83f907d2015c02c83a7074600242c28c7501de39b408386850e4639cc28e8e709ce700242ab8e719ca639bc0cc82eb171a028c15e4e6f808e22a461088fc9a03166c6804e6d821203ba734c5711cd139ae19288fe9cd3015c0ea800907de00ec0778c749ccb39740ea805900ae00242c28527134e130463a8411088610ec07780390212041c33e8e6507fa0ffc1f485570d0a1b647348e6b0e02169c1e08b8d1c9139ae10085850b461bac0c8839d02da0adc7254e69801216145608e678152392a732c57107dd39762b88e5c9cc715541e385569cc32c0c49a4147929e23fc48988d1028e226a72fc3891b5d38c671889329cbb075402b835b00120fcc01d8c3581de131a348c35b098d07562b881d50b0a30d428e86911c9f168c719c9810d111a467198c75186a16140ea8e4f0a3a10f422280e506261a441be8e5b8d0a394272cc0cf1c913956349869b12d91a4633e80590b0a33f401e83ef07fe1a142418690986b07547198c75061e19f472780e5062600242c284c10822110c21d83ef007e0ff41ff85a31caa155437a8c350302395e5e9868a9cab00fc1f7867d0d0a120c348837d1ca11a4602c8057074a1bec0b08671043a05b415b881b10561a42729ce3f0d1139465e8868a9c9f31d407280570b0a149c4d2841108760fbc1fe83ff1c9e1ba42aa4e4f80120e4c05483ef07060584726c4831c97206c724c82b0d1138ce2b88e328d232f4c3484e478982391628e8afe99fb09d467e4e43917e258461088d89c8325d428989549c6f144c4a74e2595ea15944ac4e218d261a544b741d58ae207521deca15129d07560ea8c751c6e104425f843b07de0ff41de85550aae0f1c71043bd9c6631d4189830f1c6e12fc20883ef01ca00fc1fe83ff088619f42c283bd0b4e38940bd822904da39021dec59b077938be4af88d7184222f21decab1105638bc02c8057045205b413d83bd0786069c6694e3d9176257461088d49c6f38cc63a830f01ca0c4c02c84c10a3a111471b83fd07fe0f9401f8e371c7a169c0bd8229038e05b2720c6890d1620dc16b89129c7b16142cd8689105638bc71e4e3f8926255a71ec00902da08a40d3827b077a0f0c42380d09c7725cc4ae8d6b1c7308dc3654e378b4a16ac0cd85829c670d6c7194e3589ae253a719c4c10a3a38b2718c4d7129938be0b385829c5b161457f4e2b92e225d44b68a2712bd38a6499893d126e289c49c41d58a4e38a40ea44918922224c24a89308923123424888969c5313042088e1e83ab15c40ea830f18e907560ea85270982110c36c4e2789ae243a712c68519c9075629383830726015c00487010982104421d835b07de31d4250868509060ffc18980e50aae02a401f815d019e0be40ea81d10451339e4b8891919ce257a711c8c111aa233c4be898e9c43104437c8e1f8cfa38762b883f28c8f0b0c16482bd1965107e57c8647083e138a70dcca710c1386601f84151721385e2df85e316f633243c34e15827604d418e4e13826a01c40544e118dea358a707c1a712d138360c382f1053d372e0038dca89631bd42584e0b885a10cc2af4e0984ce381e1c283e09c0b09cc2cc81de82bf270c1a984f509d220141be80eb07b60f7c176815e9c0731d43e784c69c0319c4335823d042a167c13a4dff82fa34c2523c461148d37f62cc857a9bf7189c3704df98336374a6fbc57b0b0616540d54df583060a7a6f9c5950af937c61ad84089bdf0e6c29286e09bdb0ca45078deb986e0c226f4c6251931379e0ce82c09bcb0bbc6ee4de38b36377a6f0c26703ad377e318857e9bbb0e6c6edc09d057d311630e8c449bb312744484dd786660eca6eacb950b01374e2ca85809ba30df418b4dcf834216642c04dcd848219c26e5c0050fc13726222813f049e001a6e3c38700960b941c28dc593be0af26e1c62b0c52277a6e0c61f0c42277a6dfc6730cd6088413a4dbd889219ca6ddc61d0dd61b7a666cccd0fe136e61738b269b6f0b9c1d64db5869e057a13cc1df03ba087413c4db383520e6415c4db18c6218cc4ef4daf8e021b626d6c02101a1154e06780c9020e05842a986d89b57236434189609b530e4c3704d658a4235926d3c61b04d219ba6d2c6110e3d368e1768a1a995f166465847a5871a1b6a1d6c1a10579) (ReplayFast.packedGroup 6 0x2552524c057026e1f3c264480b936e000a32ac27107e9075671287ea808f043409b80ee800715c4001880b1a52011c32a8eaf1d4e07542c28a4907fa0ffc029852d0fb3005c02986890d16125c16187d90d0a0344429815b05ae2172524cd291d4e1f72001cd290caa3abc00185271d6119564058047000607544eb81b3098207cc62a867d07fa0fe452485bf0b0a00dc2ab8555078e195437c4a4983aa000c02389d700a2014c69480191c35202e023800306b6170c18984c68ea700143ee40478ae2011a1dfc7530009011e75781d5000639946948eb30d0a11e43918047077e29d40024047874e0e8c260841700961ebc4ef8dcb057a0bac5dd8046877f3abc0ea8d291d660e8c2c28eb507fa0ffc1fc801710160efc344849714921f6275acc55098e03bc01d83ee9d673abc0018d29134e3ac60258e1a9d5f39fc0014eab91ce0b4444c4e6586b63994755849b1d5b0d6c4194eab849e16f2001c57100053aa666c87d6851b275c14684c09d4f00142208cd89d473a943454e8b91a2049447f4ded84fe37b2731c2c911bd38e624788229ab318dc0344d1d9606247263bc48f1239309e61388d897770f0463b4a2f884e0fb24cfc8bd1776235a36bcb0312150c2613f832106110ad606582b501a50e7e02c839c800707541b18585073e34a40018e0301da19f414684c1133e0dfc1c18e210a1a1b5a4cfc39f0006075470180ed051a130433e8d290b0a267c5178051074928be2c28395134a1fa442e87df0faa1a542e68565139e1fb44ce868510a5267e2868363071e0e4c71086d79016147471c8dca851b014c3e74003873e19f41cf8d2903aa0d8c001899f1ab228bc1d386d70a1a3a042c28e3b0d0a0a3474b4a978d0a0a3674d8e2b0d961fdc4fc87f915ea1a2c7458e8f051a34744674a2f9a520e14517850d152e14747514a9786c62a5a688cd1111852a5e74d85850d122a5c72989811d4e3a62517cea91cc60ff45174e6389821f3c21d8e629d533a6c1b185851d522a5e72983bd0ff22bd454b8689108a15944bc4ea98b0a394c74c84c118aa3a9e2cd8ea18d0a0c9274cc90111fa23ec4818513144d35664cf80031a523a6437a8ea1074e093c120867107f23562752c8f105922362750ce99133e000c74d8d2903aa0d8c2c283851d42143428e8dcb000a38e63f487d50fbe173471c4ea1873e267c74c86f5197e28ba74cc003073e161472986891302168c3428e6f106d28be62a84c0933f000c1cf8d2906c60e8c36b850d145e3a6c2c28e2b0d0a267a517c39f0b0a1a2c34287231cae0b5c2d189088daf01643e784c08aa701c405140039d360e7c0ea83630b0a380c06a81370aa6149c36b86d50a3e3a6475080050f5e1fa43ef87d50b9a15943d8876b0d0a1c8c0018a2e9d430d8c1208399071619c406a86851d36388c58386911d3e339c4228dec9d3f23f44c789029d330fe421684628aa70e7c70181371cda07542c284c10f9e109c221843b00b20fbc029820507fa0ffc03880e3007e1a1436c86670aa60e7437683c1078e034c7244553826e39b41c48e5f0aae05742a982b305de160c2d346678cce168c375818d06b208a24c3c18d04510e7e4c3839f03aa3a6274ec00500153a6674c835b1cca16147508e9f1d4a3a7274fc5851d3e39140028cb307e21a2c2d182cf0e953a8674c835b1cca16141be8ea109823a962868e451d47372c00287df0faa289c0054ea18b0a3a7c722800510ba0fc42d1868b05ba1d2a74fc5851d3b275c73b4e9986b639942c289a5000a39de5818822930f0e7c1ad81d5098e03b4028469192fa261a1cfc39f0d21391e2c28e28906720cc263469186b639942c286911c8e20ce002883307e50fd63788670873f01541ad839f098239dc2868241049e01641fa85851d3238a2351c6a30d3e1a6c48046a3920e1a8c4b74e998ce21bbc2964e7787161b541abc6c10cfe0d5c1f9439f86b6131c2608e991d3a0e7c74d805507e20ffc1fe8241049601641fa83630b0a14b41df8e9f0b4e39dc0b781d69d3f092c12785829d2f3a5c46c43bf87820efa736c06f1cd90e7e1ad84c11d3a015402c839f1d360d6c26383f107fe0ff4260850d07ea0d8c2c286f91c5614b42af810702ba03bc683806f019e0ba44cf4e9d8a3e38b274dcbab120a1a8c4b64e9980aa0fc41ff83fd0482092c127805907ea19c436a8e991cf214b274cc5850daa0e7c37d854b0d160b0c15e8e9180e2028c73680d2877f0efc2af4a9792be25b454b89709d1f21143554e8d80b214b2741c93b15b225521fac3f9085a0fd261acb03127526f658189368ae700ec01e835c83ab07546948007186a15cc73f89bc8ae715cc744499f908a267c36587f90fee2bd44fc85650d5639f64888333119d267e4b088d912e6246c5cd8999133d06060c082289ab310b41f749bd986a26f433e81d50f9e13042868d29000e0e3c1ca837f06c6161473e86851d0616146ac85850b46395a6accd5911bd39f60ea8d291d22001a61ac1d51a52001c123804b186a15cc0b64c359cfe26f402a824b048e3a3c1fe816d02de00240ea87cf1a1a30d41b185851c0603bc7368107007219f434287230322168c0e88b8d1cfa143405182bd1d2e1b2c74687f90fee2bd44fc8e8a9d2f25844b988f11d2b0b244c74e9382b200fa748c24f17693a3e02a800907de))))) (q (q (q (ReplayFast.packedGroup 6 0x147c76e8d010b4a0ffc2a98e130d1220ac40d80cf020e0bdc6394553833a0ae416082ef0aa53406319819f0b051d0e0c585ab0b4e000c2c28d111c761a147018e4302721d0c28e8e5b1ab206a467e85831a0e01c412480391a02005a721c5ab07f20ff42d3858509821d0c3e78c991cde155c02b80590b061be40ac83d51a0e03bc15d8009035538ee1ad84c10a1a38a2688cd4f0d0a31a428f8edd0c66160c0d48e5098d31b8464c84c0952f169462a8e811d361614260850d0a4214747158d59033e160c3058c69125a1b1c3fc8af51a222a5c71d4c6995022c9c37c82ef18d1388e3488e229b33283c4664d8d891e24d26aac585136e353e1ad84c10a3e2bfa64cc4430f9d1d0e72983251d3115ae2d18742831715ac72c818b0cfa0fcc1ad803b0982131c26d85bd1b322e7257ec8f306d6236a3ecc617193115ae75b8afd0ad6062c3ec84db082a0d6c62a8ec507fa165c64986851cd5324e0a987c28fb315ac0c585851926186c6cc8619000e1ebc00a8ead1d6a11e434285a30fb20c92649cafd0ad6062c2de841506b6315476284790d0a0fe42cb88ff19260c9268bc5c11d1a07f2649c6f50f860c9c7494ba383ee16fa57eceb715f92e3e0f885c295fb062c57e8ec50b4600ec01e84271dae131c5ce8b07801235a257ec56b031621b41fc859715fa136c1ad86850b0a395a40cc0df01d2206401f4afd95fa16f42df8417082a0d6c0fb868509060d643678051047a07b4338803f0df6038c261854b02312bf630d861910c125f62608ba3098d21b662a8c930b5115ae75b856a8d9f00143a5886d10a515ae2b5818b0d9e168c30b85850b7a396c1ad4819982a013a2b5c003031615ac36783fd07f23b642d189a70c2e0eec40a86db0a522e3c2df835b097e1a14241835912fa386460a81ed102220624bec039023221946c6816290db30843ea46cf8316185c62a85bc8ccf2c1c68b456b8b2e327462a8b8e86af0aec15c80170346277a0c5c667000616140c58e59031a14344be83fd07f2165c2d1867d07e60d6c01d84c71a0e03546a786ef0abe1b041ab83cf0cfe0c7c1e583f50576182c4b483c90d462f442b587f711fe1a3c367848f06e223822b5c7b30eae1db42b58afd10da239c0ba88a69a9f062c72c818d12fa19f42cb86670b46000c2c28d5512ee19fc6a74d559cb219f41ad84c707e600ec5ce80090272341c2968059035a0b025d1c1391cd925f60c587438cfa0fc20c6c4c10cfa0d6a0c5c667000616140c6850d0e8614844be83fd07fe0fe42cb85a3031625a43518e5b0d16390c1618cd302b62e8c4b387f915ea3b8c734418b9da6148428e818b07ca15cc37a87c302b200fc1938b950d160b0c15f8d071c0515ce345868517a5062e76985210a3a1f3c1f984c7007a00ec5ce8d071cda3b6c004818b0ae61bd41358671172a2d7c15f45738ae61a2c161829f17a525f60c687430a423b4c001858507de0fc401d8ee11dd61a2c34482c311be0b2416888910d0a35544be4eeb8b0a396a770c51d0f9e148477085a9098e341c6f38eda9dc3131c6838edb19fb06a41604743831a199c00185851dca0ff41ff83f90b2e168c3a18e5b1c8626dc1f9835b0076131c5ce8d070d1601bc16180ce8e873b844db83f306b6131c01d803d173a341c09c80090a5a016422281ad19fa0afc17287429dcb16147194ee3984a29ec16788b89c872efc3454d11984a0dc4688418d8cce063476b85a31dc61bd47698e6e8e871d0c7214ee39dc63392737c3fd07f21552688cd1111f9309661288e69a2329ec4804c25977a15923a1ce6f184906367728ed30982130c76b87cf084e10ec1ad83fd0b46015c02c8cbf0aae1a140838359007e03bc004818d040a1d0a2b5c8fd1a2215aa774c8fd06ce2442773c0e900093b9676b8ce50b46199c771c5851dc3394c737868518493b5e62a83ef08661302419c90506ce2462333c0030cce396433e88151bd20d6c29485271065396627789b68ccf3b5c1fe83f91db2199c2d183ff0006161472c86eb102a3b743128edf84d619c276ec5270a5200da76dc00501dd3b6628f86e90aaa3b4e27289b69cb3161440a85290a4e1f3c769847d1c0639b4709868505f23962769c9b707e61a1c34584c7007600f42b982c31cda03bc14f80090315199e00188150a52149c3338de91953012440cc9df0581199e00188150a4e147c2948585006e000c76985851dae168c40c868708fa380c1f286250db632a4028807101c60b0401f82450ccd32a65af8c4c90331a144db83f306b632a4263803b01de341c0048b5f10313b5e2c28c5507de10cc2608ed58a3e38ca769c5850b2e187436d86e91c652c4640586ad14e62c42768c9650c1a258a516ca2d00a53b3e00387d69d9b2bd42b5868b1d97239c764c2c9119d3b1e0f985c29d8b167c2d183ee949304fc5244a538a4e18b45294ec38c2e16fa760c13b13bd000e2b88002986f1a647578c370fe53afe275803e8f231fcc46a879111a5399602b8e649d7b1e444804095812a223275dc48f11ee24f409288c89ac71bb46b14eb9892e123c4494eb788fa26da759c74f12a93ac609d813700e6013a61bcc37060d3abe19483231189202e47e87111221000e001847d101537361278dcc9ccb01641d34037800e001401b4e259d021a244bc8565139e1fb43548bbb8926) (ReplayFast.packedGroup 6 0xa346028ea8857f005c00c82c305920afc3fa41cd8316000c0e68715191e15c43ef87db03f6001c436c0eb06391f7e2cb859910d91f6e0e685710316323c38a829d0b0a1f7c2cd8c5519b2136c3ed8019002e191c34547df839a15c40c58c8f053a161478087df01da3364753835b027a120c0394f0193ae1f6c00587fd0f8d07362b8818b039a165c76b8c5509b6161414e859919b21f7c1f7803d0322289c77ec51d1c653bc64698b4511d52b8e2e689228fbf1f6c3e383f185b21a2a0e6c57103160a7400183f11c0603ac0768ef10fbe3bf42cd8ed70a1a066c2cd867d1c4224b47158eff000e289c0fa81cd062a094418f860b15c53bfe222858295c72b8c7474efd9c0603942c285ab07ca00fc0f7831504463bd40d38e508fbf0a3428687de9de331a42938ef1000e18cc0c64ef18a4e3bc21f8c57103160a742c283f307e20d6c01e859b19b2136c26081910a1a3bf43ef8e45144f3a1c0d280068fbf1f5400587df144e1f8277ec5271de23a1c2bc818c9de31f6c00c801700a21f54778800a9deb07bc0b64ef18c8e263a6c3cd8711d92d0e37a8b429dc3144c4904e779dc224e271dc1fb06390a76342829c94f724442e68914853b0a742b889b68b13135c49b429d9c5a15c41f88ef707e600f40c5867f00063bc466c85851dea29ec6a7829d067a0c542c486f980a207fa2c4c33d062a3bd45a781691c763a1a14ec59b0b2e1be473d8e6f0a3a0a743e387df0faa002c2c48816853b001c0d281f51d0e0a7418a4a7b83163bc466c8585199639da4ccca7b13322a9277dc00703463a1a77cc91519fe22e277bc5851cc13bd6075852109893bce4b38965126a258c71a8a689d0f3a1c0034e198c2e3862778c57106b53bbe0d482b89ddb25f470187cf00ae39b2775c46d12693b8e71a89349dc325c426b89529c6b38d44b34eaf97021ab2644cb810d5a3abc48388c3191223ca769cb0311ed3ad634582dd1d6933167578cc511853b3604e89de9d930b744894eb5960622ba0c5c57103153ab615c80b705813a6624b88908e571cac47a4753800e1d4a749c04913be0afa746c5cb0c9139ae34582d70dad399e03880169847308c4834e5b8b3a249272cc90511f6135c47b449b882e126a0f6c1ed04c7098c1144e4d83ee05b2725c51311f5391e46c82d71235390e20b8e3b8a3a1302714c4c3098e149c3e74e1f9596226a69fc00501c61aca662c33311e52c1e30b86de95e305540654a5397e621aa1dfc3db07be0bdc3f3418d80d22ed4418418b877e39640c5805709b61f3c20a8e1e8317062c1df867d03190f5e0368016831b39641f9835b007600f42638b0701dd062e1df8e59031616140c6850d07ae147c33e8e288acb2a8c4a843d7877e0f5633e8e2c877f0efc76983d50a423b5c26183fd07f22bc21eac18b07ae0efc001858507aa14742b285a50b4e0ffc430874306b61a1452985bf049a1a2c16182b91a7e0b246624a53848a08f440087af96be075a3a1c5bd0492170a2b2c3d7077e294c1ea851d031615943a18e3b000a001c3d78dcb024a1a143ed4e3b8c5616fc6b7c2450b050f560c583d7077e294c76980030b0a3b5c73784c109860ff41fc86f9082e10541ad8557020e056c1ea8685007e341c76d82bb03da16fc3458d3f1a2f0b2416d888a972723f44d088e694a73b4c28f89a71dae130426183fd07f210542ab812d020e3b6c359ca97007d0efe1eb818b0b0a1acc3a185a507fe0efc5298d17172604f40998e4c9727062c1eb86b30e860efc5298b93167614b26b4c17b03ad34460f68d1100a1345e4db83f306b600ec01e84c709b62e740048b931a2d294e1df818b07ae1acc3a185a507f20ffc0018a530a523adc6b484830d0a218454b85290c5e2e8c2de85bf0db601440c784bf10ca08f4380807303ae297c17b8ba69ad30fcc1ad803b098e16f43178eda9a23065c0b64d09974601421dfc18b07ae1acc3a185a507fe0ff4001858519ca0f941df8eb70906130426184171a2234246838ab11aaa20aa6acc17b02d9355640d80cf05ee0582688c0550c722062684c0df01c6041c3df8e66877f339423e83be99531ac435686991a11309648187f311a92a5e31781ed0b7d273e074804e877f0f5c3598743031616941fc8a5319ca0ffc00185850986120c34286e10c5e0efc09681351c951ec62e98a0e877f0efc3df8cb310a6001c41f8a888e87166c38a856518aa0fbc76b85bd1ade00ec31581391db51ace1eb818b0b4e159400187430f621a1435947b18e2a327429486d1194e16fc12280688e870f5c0c585a70aca000c3428dfb0d670c9445488c30ffa240a2b2c715136e0fcc1ad803d0b86136c0fb8d6887af062c7408e9b0006161475b87431a220f5c2868e2b0d66148428e87cf098e391c23c86850f62166c3df8e971da21a2c36387f915ea30942b28ec88f7f154c65447b187de00ec2168a968d6734441eb850d1c563a042c28e470d0a1a247298e9912f220dc2b28999141d0f5e6888eb71d023a6c2c28ed70982130c1fe83ff07f2166c3e7835b00ae016434286b31cde155c37c83d7020e0f5468380ef0576002474b81af1da2075c0b78ecd0f7e1fac2d889671202283c46946b38d123a0474d8e5312f220dc74c8ed10aca1ec44e786b30fda16c4507896c9a233adc2c28d5518d2120c23c8e030a52)) (q (ReplayFast.packedGroup 6 0x4127bfc467080d0416082896898b720a40d94105820a3e0a20fc493129d0c3e3428976820b13844ac85311efe3cf427085a50b4e1614257887312ca259c2e98693061e3d2446886890d163984581848b092e0b0c16484e5113623a40ad801b01a202747c486c70fee1fec4fc8a910d522d8462d8105083d3e263058ed11c863e24430430f8b0a1434344868b1cc2122c24b84e511360b0c342815b00362344068855705921154474809d13da3a4443087bf061e099c0ad801b01a60f641bf8e6c9bc3065c6f04f89870a067413382511002075a7c3c2c915413e160fd816c9f0716147c0c74f129d3dfe2c28f7f0d0a321e4688c8712253dfe79e84e11efb25944ac8c5912693dee273845b0aa93de61a1837f077e0c5a7bbc5e31eb13dd611e8670982304fc60847878f0e0394123c247062d34e6135861b1a713dce0f5831497972dec30d8bca9ee30bc40c181d69edf0c8416b83b09edb230c38d88c49ed70df47a74e3384e60bc437a822d07b519962c286890d0a122c2428e330986199462581511cd93da62ed832b16c13d9e029841a9ecb1aa45078e589ec71bd44f74f61859223327afc17b03e208a27aec2f702b60f8a7adc8ff0e22244a7acc41519953d5e20a8115007d351e7898d4700093cf679e85a31249270e0c1822882bf270c138815e9eab03ac6358f209ea7332c59c8f51882a36720d9cd8f036506060f881809e9f36746ca4f4d8bc6105422e83e509da10e2030c05f00c20ed23c1c0070fa91d2e002874a889b1e0c2264a5394a6218c24c886a9e97270c0d9487d842e21f279ecf3d1e9316143428e609e8f1bd47a2c15b148d3d0e1a186c09e8304b4083815c9e7b138479e4f3f89ca32fa79ec8b711a230844ac4f3b82ea33726eccdd912393ce66e382ba9e6f0b7416f88869cd71f043fd44e19cd625a226fc4e109be1c4a79ac5a112493cce04d80169cd71a0c7354e8b821a1322735ce6b1cb6161474585a10d023472731ce63118d3cc646482c911c13cbe194827f060d3cb616c82e111113cae46f82cf11593ca645482cf11b53c9e6ce8dd09e4b0cfc10d83149e471bdc1f14f219b1e130a78fc0e506c13c7648e84d712413a9e75389d69e370e5478cc39710c1355e2938d568df31be418a4f0181d61b7c3128f009e2f2bac4b14f1587220e3c0034f11863a094407580068d9328ec3644e6b8d0639aa781c0ed1e06275a735cf110b0a1a044688e6b16060282789c0ed13ae31ac18b84c91b1e3afc08b84290a153c462c2868b1e1f234416c88b69e1b03ac6358001062d10062ad84010ab12d6e73f8b5a9d7f139c75f4f0b9cfe186c63e4f09882e18642de4e6986fe39a2685c03d1a153c0e264842919920c5c18d824703fd387611183608007000c2198f031c3935066a081ac97432e8461146d79d6a1b5a783c54f07bd3c0e23e80029e03188c4304efd8b9a244276ecd9d06313b6648e8499124135061228d409daf12ec6358d8e9d8b111431b4ea991ca135c47045898b122542743c315047a0f6a131cd9d04c600fa734c26b07bd199633285569c8b0bfc15d4d4f81260822680cd010b55350611f822898d31b2c0e687b71b0d098e0f582629737244451988e6930b0674128457195b22482213c4d71a810ff64c2828d859a0b3c45541d1887a111433841cd922a28cc475418b84ce0f2a001c1d1039a062c001828d07fa0734001818b03a20a342138ea90006062c2b8828c884f332c25f8e3a87fb15ac213856b097e38ec18e81f303f200fc08987d707fa3a9a2b8c4bf062d15ae26383110b850ff609e8072853b14a407689cb1d4d0a360e8818b036607cc26180eb0982105c0e68003062a275c11187d717622edc00341d183a215c4146856b05390f2e0cb8250853b0a340c581d1053a16141e586c10de2395a1e5c3431cad0a360c58b9b180a136c0e8828d000616141e585a307fa0c540fa8efd000d0ff60e883cb1d8a00f42d1829d03162e6c60284c701ca000c2c2836104e60ff4719499992b216a62e6896287fb1bd434582c307c21a240ad8e98879715c414e818b1736301426380e509b607440e6828d000616142d483fd07960c545a7818903de3a1c76c803e8797395c60284c701ca136c19f803f07ca002457f831f0a3a12c41e5835712ce3bc44cc8e68973707440c5828d0ae20a7400185851dae3c042d181ef062a0cfc72b41d1839a15c42d28c6903160a3414e80030b0a353c60284c709b603945cd81d10cfa0c545a788011c8a3a1a0e8c18b00060a740e68571051a31a46a78c05098e03942d2858509b62e6c1a183110b4e3c0c0cc82b903a205b25cdc50d1c4238ac5cd8e8f063e0c540f781f5007e001c76cc3e51c892e6e3f587e515ea278c5cd8e299da21b1a6a7cf0103de0c5419f85a70b0a35640cc87de98d30a342b8818b000638a40758d4f18d2168c62a89a5000e18940fa819704d20942634cd4f031638a4075828d0ae2073414e80030b0a16a41fe83f918d2149c76c8de9000d3b6676c8e2901ca3b7431281f5062a3b7c1b0826504a23c160d18e509dbf18943758ede98d3000c6344d4f83160a342b881cd000616142d38d4f0b493c0e711868a9a9f38a40758c690a4e001c0cb80e51a9e0f9401f817b1de93c0626084c3084e039401f47df92fe1a2a3edc8eb06d62452146c1cd0316) (q (ReplayFast.packedGroup 6 0x18127f4ccd90fc13f9e7c181231fbe218257dc04913be2bec6594d679ace17127f2cc6b03fd3f8e29483970db93f861cb8fde9f073e0c07689ca9fbf03ac71d8fdd8a523e4a7edc27d18653f6620b86191376014a7ebcb7f18d631c40394fd58d961b1c1b1860b17610426349827d06d604227e9ce21127a255c4ba88f1173e135c13e8d129fa31a6434f89749f9f1fe43ca8b288e23135c3888fcd8fd61e3432c4e278d3233ac71386a894b319cc52c866c8ecb0e2c3b24acb91462b2c4784823800a001c4114f9784da061426c4f7f894e05442ac4f7987ce00fa6aac4a708c22b32511c45d1445331e3988cc69923006c6aa42d385a6301a61bc0e9186d2eae1418baa8c8f277c3234c299922063a1e4c6f307912fce5f98c28998f1a646634c698d8631a26a3c0ed1a8d075642281d49aab12946aa475f858a1d7a748c2671ef134fe00a8f7e986f2cec69f4bab84fe30da588cbab1621191e02486469923200464843c98cfe0f221abc2e506ad3a1e1bf8e869a7304d4748455380aa154a4e3c5b9138d152e2a58d38985b149c6164a5f870e297a776c47f1dd900ce34a803293eb1a744fa4c95899a32526a4c6f51a913e562cb8a44806b09fc01a4bcb80722f2a7c1c62f1f2d3dc62928f829e1309b47b8429d853a275a32ac5f90ca938261758e0897430c045d042cb87520b2a660c6eb1f29325e28f8c968d230a0c3484bc5825a3302018c2270061136617b8bc480f301e426c8c9a9c3f177c7844a7f9c3e23a250ec7f3143a29fa084c2c502110b2e16382cb11113f2e3a187a30b853f261cf86e09f8f04dc68a42c7858a0b1c4474fc5800a34347da803b085203bc26141098e3a0842047c06f0212023a7e1c437085e19d27e0cfb509911d7e3af8c6e9f7f092c0d74f9f9f3e22827dec4370c113eee027805300a22ae27bfc0531efd3ee60038e9c9f6f10942324783800a1e0a7d8c16700310d5e6e383569bd70e6c4304d77891e1a3a200c4c11aee13221eac4d71a250d961408699064633ac1b28dea838f199408281c708023ec41ea4fb58886106a7d8cc9709d21b9426084430e6a1b7279ac8fd1836240a1cfc057073d16961cc86e08803071c33d81c70cca04142d283d50dca13a42008c970c5a18bc72d84c287ab0f540e3430b83c60c2a75ec6e70db1071e0e38ebd1e6a04142c286831f62395a7d9c2e901453ec62c28fa31ca13ea602b80550c693e8e3768a4c9e6b3cd40e34f838dda32ea59dc62d16753d7e75f8d6509812bbe0388aef099210a42614ebd9d7a38b2185c0d506153bde5d18d3f00a13af634081c68f231e4475e8c249cdf105c414435d9cbe1b820e3c6650b4a071c1ae8ef709ca27b47378401025a3ea2712c6dd049e3e8a417c417105d0d762c28aff020a19942d281c70dba1b6412785a70b0a0d74712838d07361a2c342897e86bb1614316843f088617fc260800308ea101c00d8e48838f071c77b4219938208641ae4d27826204ec06849bf882a26fa0e3cd270cca169408281c70bfe000c7c189ed1f52015409b86350dc10ffe1c586e0838f349c33285a50b4e04147c186ed09ca130420a83ff09ca13044f685b70b76000c7d48d6501d21a14027835902f605b40e38f5e87ff27b41ff87af826e1b821ffc5851f52000c1ff86e10c12012c11082250f5d3ebe1c5838d0fd13eb613683d89f4304bc15d4e258b0a00da693c6650b4a389422a8d271f4217fc00185a70b0a1a242458d511d7138967168d278cca3e842ff80031d36015c2d285a7020a16147d48d270dc2110c26084cb1c49349e02b8fa90e021b4c72f83c1078e349c3444fab8d0a2342693c48b1a4e20aa7d4c4e513da128473684849f431994082862d082e3e847d3882e9bdb1a646f64fa7886e13027d0c417020a18b42de4f9f927629fc46b4f958c4a0e2c36f4f93872e3c4c0274f5b9eb624d272dc12d020e3b6a332ce5b0cc93cbe0718005082200fa78dc429099134562618d1509913a2e34c8f2e985b105c6168e8b134d316e20b8c5a9e031b8c7ca4c2d96f63c2236bc3230d3227e43b68ceb060e171c6164665820a1b5c780851f0cca16147c984610d12122c6b18eb89e0319947164e4f871a2182332c1050dae1bac727851f09ca27b479f84c118aa19941c18f009c9f393c08286d70b0a1a143758e51149a0eec6ab85290c4a00da727c5851c9d2056247893a8daf04147d088150a52149c36b8f9f1e3520560828fa10dae20541cb8d571f3e1b622c4c58912d93e7e312886095733b6c55c46d78b0a3e7c7d385a30dad3e9e2c28d1d1f3f04147cf851f1f42139479f84c118aa19927cfc5851f3e2bfa7d2c3990db53e8e1cd87e89f4304142c286e915fe04143748f9f8b0a1a244c085a30ae53e7674d8b111cb238c42c485cd19d6242c6bf890e9f3705642ad4f9985ee0f827cbc3951762014265ac6eb19691cde06c873704bd3e5630b86d89f27161468e4f1b9aae3c6c36d4f899db21a227adce351eb5359e36a8d6709913cf67c687e089c3047c0a5410589c225640828f891e7a2594468889b05b6263a7c8c67d1f1f318c49a4f8d83e6337a643c24502d606ba082c4e11e7a169c2d28105190e3e0c17b801b09d21bcc0ad84a71496100428e852119a638244ef41d78446087c0eb4c879f1216146434f8b92260b5c4684f898cfe) (ReplayFast.packedGroup 6 0x3bec0c58e50a0f719f41ca87010db5289e33e83950a52149c36d8701144e106c6ce907a944f1c0401e8c29144e01446b78a2aa0f73364742805087ff0ffc6d741b39e3606ca83ccf8310c1206626084c3082a037c5bd8818a07318b420b89bb2071414e82988e89b5f19f46d750779226259c47f836511d141d62e082150cdd41ce17482ba97cf128c5f350718dda30923dfc91314fa226a05bcda90726110c64c8b9505721efc16082ff016e128c24250678726419a837c26f03060782836c449158941ae16f889aa0d33e2c3464cdf81da14fc7e084c9087619bc10a821f19bd29ce4b18a7312b1419e1508da918d6189431180eb15f541960f780530c69418e37586dca0bb25545a089189783001c5e046f98a4e14a47428395048e03b437c505b84de0784112866e9d0b001c0fa8e850629414e4ff8912a09b2a244684fc991a20ca44b345738ae624927dbc0e91a2916ae3188dd48ae715cc2d584e50a3e27b44d38dfb026e30b60258ca68b571a042b986270b5637ec36c8a57185a329c2bd804b0496166432e8137073616fc79081f10355295e52b8ed58c4e1b646fd8d8f09de39bc828870118b70e340344a579bf6189c4d384c3209a04dc03445ab8ae6189c29385291eaa16ac7e48627194e012c1228c9d0cba16fa2d5c5270a5215cc3138f551a02403a2b9c6810ae63b5462d85ab09ca27b426090530dba34ac37086e90c623f1472d80e914ae122c7db855694af416c52b4e5f9b421a322d5c5ab18b613b427889810ae63b5472f86310c66187455c905d14af295c344505d9f6a41742644e5f8b5613bc4c08ed50db2397c37590630d0a2f52831ced50ae6418462d905ea0c3015c7e3505f8dc22864808839c9cbf1b8472f86851cc61a322d5c9810ae63b5482986e10c3a1a242d58a56a0a7130480690528b57316c76a85730cfa414426185ab0c623f1482ec0e920b72654027422992e2161c4af41bf84da0f640df8228a0a7130c09b900e8b5713043709053071a403403445738d02161476a85ab0c3a166436c86eb0ae541660048359130d415e55289008b5716ac2728ee4a0ab25c460d895ea0a318cc695904f8db20e2c38045ab8b56161476a8c5b0982130c62a8ee520a2413c37690530c6215e47e286890d163a643428de512fd414e26186e1026e327c1ce50518986161402a8e6d14ee1212827c5ab20621b7409b80051b3541363198d2b0db20e2c33e87009dab3b547e4504b8dd632da824c0031c0631b407750118c662e226cccd9911f53b764fc876d1dba26746f688f29dbb2414184891898b73b743138f831eaa316c6fd839700d13d56293852900d13b7676e861d1eaa1b6437490109eab3d5476ac5851da9409e1ca8ed69dbb1a047aa85ab1dba404427289ed13ae03ac6cdc7dd204e066c6cd501193022ac47aa4edd8d0214a429387531a023d520f5cd8f09da13bc25d81eb1dba1c027aacfc91eaa404430e86d90dc21ba437589810d0a1c8c348868ca00f014c07684c9087615fc0d5826f0cde089c80350119f9241248084f55a04a0a846d483930c623d5457d5049a04a13944f684c101d640343a950118cfa3f2458086310a7e3f4c8084ae7829e2b9a808d0110fb9411e2c588aca08b067c6f95043919a30844595041809615fa81fc4010836345401d8d069f93149c294900e9f8f3f1c3704f938c623f2223bc0ed1f26029c4eb847700e502961cb80eb014933f61cc8cfc930f08144c3503d9a1a2b047b3503b80d60b0241ac835009d31366268050a073149c516c417145940de0028014a06b025446d4bf1873e0e740258bf0a067119c20250318a4e2842817c62b171120be314882e901b23dc46d880d111940b631585c4a0570e5c78650298c3a3642813c0070c662ed2808c0071d0a18cc8085025872a34aa811cad51541408602a8fe495cb1a4c57286c6a03f08540ff501d92320dac477501b888a15ea7ebc0eb009e04f409f8fd69fcb3f9418e5019848608fe11f857ca02f0914124857ca027404c49c4fd381d6345278dc1f30bca16fa29fc0ed0a7e275a12ec03b04b939ae7e988d89a8f105c31489ba9583110c560453f9e3614fa575c115048e351a3afc69b0b6239ac57541658496160a052c0a502ca050212dc25b0ebd4056467827d11cd37566ea818ca027183449b50118afa06940b5886d1b21403e2c08b950af54036221857aa01700642c04f1f8346006275bc4c31d6e1012788cf11062a0c7410f8f1ea01308f418a50078436337a802cfdb1339400e7f58b5a8787116428e867304e20f0c75f855aa0032d8c2fa4fff8d261b2c51c8b609dfb01ac18e47db977a1f6c1b58efc9a071a4c6814ffd844a063a7b9cf73007d3fee10d8b5b06353c2e2ef8f0a8d931a4c3644c2587061b7241dc83b184937160248dc490ef00ec01c86088e4321dc3904ff990de1c827fbc4370c093fd6134819d03bd3d6e7ad8966848f091c18d4e318b9a234a2c4c6ad16c216242e68e309fe709a40ef4ff1881a102c2168466997b0e3c65e4aa1858a2a827f7c38f0722012415e4b5b844e0d8235dc22316b50d2e35d834b082a3362617cc2f0d593fb613e8bdc9eef105c2634e1783f63fb470b8619000e03ac18d8f7719913fb630d81f91c2d3f767ef8fdd10c13f7e7c180071d0a3f7a4d6c6091f7a26b27f5c03b0072)))) (q (q (ReplayFast.packedGroup 6 0x98e294852704c6001a203c5290a4e41e213dc5290a4e189c0c6402f808e00bc13d8ed509de13b46c78573080e11d423d8553038e1e3c31690328f1f011c6d786e11cde0e34002447b808e00bc13d8ed508ea13bc276847b0ae5154e81c8fe1000911ee23d85530e6b015c20b8d0c8aa7071c819447b808e15cc81c8fdf1a7d101e02384ef0c5e0ffe82786e084f71a1413d40ef80aa3e0c077427b805e130c13d8c4b090a122c023868114ae41ea13dc5730cfa130467d8047082a269c2528c291a7e3f7c52b81c7080901b631783fe805f1a04342852700da13b423380470ae609ec252802f0c4e420213dc06d008e20ac0f582638c5e00ba0f5c5290a4e214c0eaca791915057601d80390c12342205bcb9d098e1054028803f02f6065c726406d8ae602dc036868102ba20ac83d415d894a154a061c3991bcd023668b878f111101b63428573008e189c7aa867d0a52149c34080c302ba12fc0c88485011a01b467e908a811b02344188039135a2e8a0c8c47b031a01cc6278ba682bb35bc2e240c39852063205bc5290a4e011c7c1806f8092386a023c573008e139428f84a113da1a0433e84c10bfe01bc1f28c990f9e000c02b805908aa15542ab840d0dda041c0ae803f0d0a006c13d900d016e416407740b79c7a36a4711898f12b101be023851f09ca13042b989ed094212143428c4b00de39b40a881370aae1b8422d8fb480df011c272851f098227b4342868101d601bc838897b016e1f7a037c51f13da03ac2b984a109ca12143428c4b098201bc20d84550aae030c203406f8a3e104422d8cd6808f1a14023847d04c619f42b9804707d23a040f584c119320d7439a806f12f607546cc868880df07ac26080470ae619f464c83e90bfe000c2bd40478d02098c0f58573008e25ec0e3806f19f629dc202406f808e0644278826303d615cc2648401158203a4037907b105625e464890429583098c0f584c9008e08046864047832213bc27681eb0ae6011c2648cfb08ea3f041ae8ac11d6d011e2b981eb032213bc828804701d20014318835d0af62b062cd87ae808f15cc0c884bd08ea13c41318d0703d613bc2768d0d008e34fc09686dd07421c043d7878721151ebe841908712f106460f584c304c606441008e6d090a122c83d42019f521eba0c8c57303d6130c33e84c104c641440c8803d0072080476d80ef1f6a4034004835d0b06166c0d5420183d6064401e84c100ae106a0c8c1eb098619f482884c1032203a479741918ae607ac26184c104c61adc0c88b25083612145608ce6832315cc13181eb0982130c33e90510d6e080467d803b082203bc6838e5b026e1b7437083a10e0206442428ce78916129483f419188f6312c3c3819102da15e4202478785ee083a35bcf670b5700ec02780ee84c71a14340826288ef15cc252800908ed098e0f585730b56363c27684ef08ea11f45808ce71aa2098c1c98f130dba1c046ce878720ca319a131c57303d616ac276847508fa13bc5808d8f19ce35444bd8e490ae607ac2d584ed08ea11f42778b011b1e339c6a886b704c618d26a8c63108ce335a673c39701d631aa39ac97112be235c74a88ee8d6f10fc84045b19a2a03ac003883e84c716ac26584f109da13bc4bd86891d0217fc4b382630fd61aa424984f284c72bd43458ecb12fe159c0b782628b5707ac26084c313ae03ac33e8b01193216c46258485091641ec55885aa8b6307ac26180eb0cfa2c042608443172a32643058e8119f615cc252848519ae25ec31a87351aea3ab418f8ce71de21a542d886b71d1d339e46b8b4511dd335e8128007206e101a0f5c68103d531367e488fe944f1a344e8c8d1059223a20f5c5290a4e07ac77d4553890a25f467d908083d707ac319826192f63e020f5c6850aa613bc2ff852709da119c25d8d8f099614a42b981eb000a409c74d8a271dda11cc0018cd7189a20ac4bc883704c24214843426184c2067c00d81df03b60b0c17b816f1d3e27446734c4d989a2e248414a279aa2289c83d4d51891620ac0408d51210b026c0394a27944e31361cc81a9150e0ae2513c68920fa1a3468b84a51aa107ae2948527144e154c27785ff0a4e13b423384cb0ae607ac74d8c4d08e6000c0288a6119af25ec83d840d105625e400d8e3d19ae38ba626cc4d105641ec37c85830352420a626c4a51aa20e6436d870105da31326a8d08512f23544843cbd1131e38f2842d08300362ac4207508397a21a320f5c39503d61b6a2a9c5290a4e3bec34285528df3166c5c445538df214a42b99083210a3bb470180e300e2421c648908b0732154a845c82b20fd421e71e908721131a344c78978a10f0b0c5e98bd107160aea842d0830ae630a4415907b189e41fa841c67d0df214a42938573210611e4824805114c225ec7f88689105625e400d90438926410a841d083105641ec29485270319420e37c8573094a1214841897c9e3f3c7c756508399f612940288bb5210136662498d98a1031014203801b0b4d41fe344907d1a2e1a3283ec8d50b0e233a83dc97b0d113dce00e84088df314a429386f91df70014513c0070f06002c41f8c1a8df31a1483d83950df236743c3c7871ee51be61ca8a2712f615cc1f286f9063a07d40288e491853020425284848df30e5483d803d1852289c4bd85290a4e03b437c80510622) (ReplayFast.packedGroup 6 0xbc001818d1b52011c2788d8f08fe080c0f48da9005e19f470980a91ff6337a023c0031b5215cc01b83e9005e063426087cf201a115c0d284a5081a006c4bf812c806f000c0178037014a011c37581d30c4607c427884ed19762ae20f8c02f0c46130c83181371f89074e01781c58dd61b620c8c4570cdd03a67db8ab8808f011c001802f01d21b8430e815d905641a2074c0a501d2011c0d284ed09e200dc01780030ae606341cd8147957220ac3468bd51f1603be0d08dde808f1a042b9802f031a011c30e80ee808f15cc07484ed09e2029401b8003005e06348308573094a00bc0238ab881d302940178037000615cc0c684c109860644035815d028e188c7e280e9026e0b0415d82ff03321ada0a3c15d0006130c2b9802f031a0294260819100d61a0406a867d1d3600dc370836307361c8c7ca81c51db6115c208803f08120074137866f0b8e3b743bd8146838b00ec01c8c6d0836115c337840903a609d40e282bc82bb15cc00184c3005e06340528191189605742424191894a121473681370dba0a7437040a5800600bc05286eb1849029601b80030ae600bc0c681f1032213c46c790671056094410d8623014a2f0210dc573005e063400181911b1e419c12881f1006e19f4101821a84a300bc33e857308ee094210dc82b1b1e13c40c68bc108ae3dcc22b826f0cde2d6c10d8447097a0c6a0c8c037000615cc017818d0cfa130426189d7032203ac24584031f6a110c01e825d000e2f04203c1ff18cd100e2b9802f031a000c01b8191091607c417dcda91cbd07c60018573005e0634252825103e20e5c10186dd053b195c2024251808e14fa0f8c003005e15cc0c68037094a06446c7906703e2011c2d84203872e1b820f8c4a5008e2f020c8c4c1098603ac0238007083640dc22e8a06808f115c2024037805e000c2b9805900aa1894660803709e2011c2d2819115de345473681e9834a07560b084a5080d0646023803709da015402c8003083634320c5c4a51839011e01780030c4a0e543704037800600bc660862500aa01642b9818d0982130c34086e104820e641ca8f951cda121425282fb016e2fc420189a90cdd000e342800308fa011a001c02f0a4e14a400180050c4a32d401785270a52000c0028573008e380c071803700e230144be862518e611e40c5882b03aa397a0c6c5970cc9062e1f480cd19220b0c17c8c4f025b365c34540478d021a1401785270a52000c0028625196a00bc2938529000600140238d8f04ca12ec312857308ea1204039812d10562e9c1cc818b0cca102c00e819d150e0632096c003008e11d42938529000a00bc3128573175a04b20c5c1a900cd011e01785270a52000c0028625196a149c0018529000a00dc2b98c29005e1894004818b0732075403583d7098e121420d8191007a117433282030812011c00e41d587320a720c5c527000614a40028573005e18945d681f0806f00bc33e857301da33641ca8317083611742158edf04b9000e34285290a4e00bc00180370b0a40a443040038ae607541f4802f0c4a014400184f11b1e11fc13281e903460944825838b031609a66cb8e5084a331cc13481a483470e640d18250800700bc3128cb500a2000c56b882b1cbe0e640d182c080070754701857300a200bc31283e90cfa14a40018eed20922e74530810704d2169c05b4269894a211c0cbc0cd1036006c17c40038ae6129401786250a52149c33e83951d0a03940fa8b5b06c231cc788800304ca068c0cb866f05f20fec66941d58a52149c017857304d2001c41f81d50d021e0a0eac007206e214c61087c70b46102c25281d484d31a040178625196a15cc01782691b1e13c4294806d0c4a02dc23d8399008e07a4028447b88f606922d3c2ef00363fd223dc4a518e6211c240840799220be40664269805e189465a802f0ae601b40f88573073209a456b829d81863912134c4a51e3e12120f8c02f0cca15cc07781a59056397a0c6c1d910020942077c4a501dd05762458e5e825b1994077c40b003602de6cb8e5680db019c0d28050808f09a44c2402f808e00bc28f84e50982105433e89ed01aa269c03680e3053a03a476d862f080e1b842e3838b0732346c83b406d8d0a01b2037c5c720ed01b6023802f0a3e27b42b986810cfa13944d3806d094202dc0378f5f009e34a4096813503e237ec2ab855912f60fec37684831036395c6ac81991ce502de023802f0a3e27b42b986810cfa13944d3806d0942121462580b71fc23dc409b81351bf625ec0e3840b018e0aec3ef40b790a61e0c0038647104101b602a862f02ba03ba017c685005e011c05b818d08fa01b44d38ee70985101e61b8a971e41063605b8573005e0f941f480470a4e14a4002862f0cfa06341f48260831b346c0c686090442086c128819f03521eba0f5c58b1175063600190170b7d02de2b9802f07d2011c05b818d12f607ac33e847d08f201b42618ecf1a5204b409a86dd0e0239245aa87871ca107ae81c8734831b011c76a8dfb0c4e269c694818c816f15cc01783e9008e149c294827b0cfa11f423c840708f620ac0f5862f02ba02dc2d3801d1fe111ee023802f0ae60fa413d867d090611e44bd85290a4e0f9423d8ff1002a006c00381f70c5e16fc30482251e0a393223dc3e507d2000c2d38609044a00e468889df1921)) (q (ReplayFast.packedGroup 6 0xc4c54571813a41ca2a9c1a11bc914fe4c789328a4f06846f144bf800a001c80585930ea512ee49c8917015a23b225cc67f000625dc0cb448d9e1a2bea23ec58d115911ee002847283d711e40f5895c88f3163463244738c6221740038afb0f060b3441043ff853a24a215ac8f7093223ea14ec5871245092e125800312ee00dc23c8003006e0ad41258473126a0a740e3896512ee015402c89250d121a342c682c3116e0ffc5ca824303b2077c0c3801b11a2315c44d429d849600dc0018977053a11e63128cc10b4a414a23bc2cd122111ce01b839508e618943704473856a3e0c1258003088f25dc779440389ae3462200c2cd13050ad601b82b50c4a1bfa1f4c3cb15de0b021e5c2b91f660b0215ac67b053b092c0b2427b99f637c2125c037016f34ac12586330b0500de2948527006e02dc430426990a627a43a54263800a001c0248c1b0fba27543c1421b891a27fa0f4c003104619fc42981d58592318a056c2cd18c500de01b80ad0c5e086c1dd81e91f06000c05b8977129e0754344897b0d062344128cc3111fd0756056803703aa02dc4b3421b815a000c05b803703aa0e2c4bb862f04361bac135866516d619b40a3804d8586013210dc6890d1a23a44bd82c903e31a0c46841e9800624d405bc00312ee14a429380b70d110756373876482c7242c4ff88e082c3047c39940b78b0a403a056c0b7000625dc01b838b015a37a431286eb04d619945b5866d150e051e1ed83e11b3a08b4113810f06bd02b605b800312ee14340a3815d02c225944b18b030b1a253c4b38e35116e336c3f587ef0f1a1e543d6846f0412318c29c8075015a024c161814316a6226a0b0c0b7000625dc33d907a828f249405bc147006e412c05b8b02828f00dc001904b12ee05843444037828e000c0b180370cca24d4631891314de0b3416e889b11d2169c45b419792fe1a320c6c9671c6a29ca0b1c925028f00dc2948527028e16448074147800625dc01b81970cfe051c0c68a6300a207540f489110346058a0f4c97703d2189437c81f10d12162c45988ab0e2222a20f8ccc31d0507a6485868d05860b346d988e083ab18941ca80ed14560c5c11e8cc908ba19bc018842b19b106ce48588af03470b7434641479246000c01b8147123a411c2b84197800625dc01b8bd5028f16648084037828e1a0c01b4147828e05964bd806e828f01bc05bc5290a4e059405b895d028e24a205bc6330b1602dc49441658b0a14a4293858d0b0e058c0a390111159058e31989230df222d20b0c5290a4e000c49c85871266051c48e4037806e23444a78b41122505760018934817725dc83d4037806e000c29485270176051e2c9900e81772bfc83e80bb12a62d0448b40bb8b0e25345a08910816f1be445d406f80062bfa01bc9250c6600dc38081650db5011e631893a806f00dc319857a806f19ec680402f841224c2001c573005e000c28f86e91e7d000e01780030c2e15cc0c6803709e2363c5bd80470dd602ea023c685006e363c01780030c2e13c45bd8c1500de011c2b980b7028e013c37081310736343c0d284a50102065a0a3c0030ae600bc0c6806f006e185c6c784f116f6057422b841720e902de0178617036500de03780470ae600bc0c680030c2e269c40c803680df15cc01780031e9a01bc27880b680df15cc017867d008e130c06a80030c2e16940c6806d19823e0c02a80591e9a01bc77b406d80aa016480740478006149c294806d008d02ee138866c80db00bc2b9818d00da00bc3758764808f1a14001802f0176011c6c784b9179502ee2b9802f0a52149c0c6800300db185c01b4047805e15cc0c680030c2e011c62986db0e4615ec348804d883e1a32023c02f0cfa01b41ac8573008e14a429380031e9a185c24180b7009a058c0a3811900a212fc0fb85c4809b00bc00185731e9a02dc01c8617009a011c24186d50cfa01b41ac83e9031a058400480e3028e01cc0c780bb017a026c0f0897f17862f520b0c57307d200bc29485270c2e09ec02881f70796068c134406d8ae614a4293802f031a000c30b8f83006d011e29485270ae600bc0c680030c2e011c03684f11b1e098c34084b916f62f2c2e08049206e1e8c10a81db0d9d01b6294852700da057642987e316822172036c02f0ae6000c7a6806d016f2dec359406d8a52000c05b8163005e15cc33e804706b2051c036815c828f038c61540b7805e15cc252848501122dec54b8e18809b198411e85be808f14a429380030cfa3e0c7ef855315f620fc6ae40038d0a000a01bcd9110c1000e0018573005e063433e803707d20f94023804d08fa1302026c6eb19321f3c22b8a4f0cd609c430340478ae600dc1f283e9000600bc0238eed009a187464c86250c46130426484011cb613c476d80b701d229247dd80a5034a066416040a58036206a026c0470ae600dc1f2802f0006063405284f1009a06942d286e11492051a026c037014a11cc27880471dda15cc1f283e9000600bc0c686e1149205840ea8399056a2ae41fd801b088e02dc25e8ddf207a0adc02641d5873e40fc0ea41d388ae1032052c02f0ae60634052882b0af641a2052c573000600dc26087cf005e115c1f4818d094a103400d857b016d011e01b8003005e011c64c86250c461304264853f1b1e03ac83385b11781011e2b9803707ca) (q (ReplayFast.packedGroup 6 0x414a05bc0370a3e02da1a5c34b11da3164473434b9d364154131828111e60b3474f426384c630cc74742639e6a0c8c125c9111836245a101c14f1f3107c62948b0883d318947d2418d838a105c38a8fa7105d0596003806f800a345468680050b56106a034c19b188900de0c6806f006e0594034862d02461b640f483890e02105c31687350992038c5c841e9806e01bc0c6806903d218b412586d902460f141e081f1038e105c0018977040639bc2e287a310ca076434190828407000c4bb806f031a01a401b81e903e218b436c86eb20f507c6037818d00d2105c3168e6f0b8a21942c141e9873e048a034c00302ca0634037824b006e01a40f881c504060e240f48977126a259c77188ff10c2259434c868d0d120b0c2c68925116e1a0c62688d10d5a28743f5889b0f1a02740a7846f00ea2d4a101c037049601bc10181f1800600dc125806f04c601a41a581f112690f5639884df198d0d2e6fd862718b5098e00189770e2201a60378003049600dc03481c504c60e240f480ba84c700dc125806f00d2080e0e281651bd61b8464286dc80d3000c12580690436393c001806f00d2086c4bb803720f607a63758b0680d30594037824b006e37ec31380690db20e343808c030c4e166432e85bf194e05ac0d5416580de05940f485e7167507a601b806f1e02000c4bb81e920f5059633d800312ee01bc01b8f010496059483d81c59bf6189c1cd806882cb19ec03780371e0207143138164838b071401b8ebd049606341ce86d90d6a34a20e2c0370dc106360c6806f006e07143168417160213240768fd8838b07141cb8037049601bc0ae8860838b063401b806f049605747f3418d80de063431680370496057478c80370496057436e886101d638ec0278f4b06963e320c6c03700de092c36c820302ba218420b89a51e961ae40f985c082bb37ec31383970db201a420b8d471cde359a037c06f00061acc01b81c502ba2934375844682bb071413186b302ba07c40c6435d89b2059c0d741f1929e23a465681f0831b3a6c47488ff1a4a0632131c003006e25dc03781c50706098c831835d07971a0c83d435d91da2a2446a4263800625dc0e282630d06289a131c63d20f5071603786b3049600dc0d981c5091a098c1c48a4d06ba18c42018e9b08f6254c48183d511aa36e41e5857111762a2c44f43d584fe306416c83d519d222ea23dc6b3049601bc1318037149a06cc1ae8631080612340e2800312ee11ec3c88389000625dc6dc868308f21a223c8c6890b1a1e4467488a9186222923c8ca8308f111ee3c8847a8fbf306c4a6447b919a306c346894d05b233a4459440385421f7c57d4263891a071401b806f0366000c359897704c63a6c23d840311da254c48182810d060f5674083d48807000c4bb86b300de0714246826308f61e443418e9b183600dc0d988fd1d02100c473479198361a0c4a6447b806e06cc23d84d71f9a1e4223dc8e515122332131c48d038a00dc03781b300061acc4bb824b07062c04789863110320cf423d800704c6002a40cc037070606cc40c882111d62a24469482189ae1a34534881b91da0b2446a4819849600dc78687e2891b071401b806f0366000c3598977049612341c4835d0c621fa440c88d705ca36e42b882b9095600742bc8ff11255206682a8c6305b233a445e47df871203ac23d8fe5034e2c5a246c00312ee1acc01b806f0366123434190548fbb1d14495448d91de2a2446b41c5806e01bc0d980030d6625dc12581c507120d743188823091a23241728db90ae20ae400e85790d06339468284091239123600181b312721a3460d82d9126633a445741c5800607140018037036624e460d868312650716798868c836718740e2406f891a01bc0d980030d6625dc0018ee30e123d6a3c1c39b0ae11d2e489886114de0e6c2b8889a80df1acc037800312ee092c01b8ab1148a1c0450886dd0736098c32b46b78dc20e6c82f41b38d6601bc0018977126a000c485824b006e12fc380861d03661a3416e8a19115d06ce2cc81b2897f284435b86dc891b01bc15086b3049600dc6d483930dba1c04311848c88f703ac1cb831680df01bc001821b92ee414a037c4bf0006092c01b806f1f26086c30e86e11f8e0e7210dc93912a6245c10d88ec80df11ec00186b312ee1e0c037874b0f5f1a0c4bf8c628e97092c30e80370dc20e5c2c28d910f5e1d2c3ee890f12223f346bf47dd8496187401b86e1072e16146c889ff11ce28fc2c588c1114e265402990071e051ebe2c28037000623bc6618b71114224ac00d845719ca10223c7c68311ad1e0e0018162897f000c4bb8711097d1d2e48a89ff11d51c46346868312fd12fe344858711ce27fc488447b8d661c0401b86d91422092c7f184bf08f51ace0018977049600dc0f486b30dce19ec367907b0db21b741c689931f891b3e3738c248d6f0e6c41146b383d219fc332c0030c8f24d47c58c628973085c0ff41e9849600dc25c86e7104e1b74508838d03d232ca25cc0371592000c25c89390cfe191a1e5c00500920f2a32bc39b1cba3a72323c91718fe235225cc00312ee12e433d8c1b122116c661e88a88ae706846f944b98972092c01b857305be0b5c16e8553073619fc5e988530a4e231a2a9c2c30dc218c474985531b720aec04e88868aa72f4c2a988888ae7) (ReplayFast.packedGroup 6 0xd2e17b801b171a10342058155085a0a9e1168df5007d0a3600b80a902fa06640ee428b9a86277a134c4350cea02ea131c68312c21a1417b801b0b3637fc2bd87e118120264245900f0c3e306c4b9423782760e9a04cc099029e2d4a107c7b319ba27e4552828b0f3507c621f84450ab9071613a823d04820c520d1cad5042106363778cbe806f00dc340867b11de205434682c90f1d0596168868c806f14340018e2b0cfe19f401b88ed1272075446a40378cfa19fc2868165006e24cc7658c62806f19f42c38037137905960018e9682c70a9c54a415d8cfa3982036cc630d0224ea023c48f121500de2e482370f6d000e02380370a3e01b44e2800282471794420866c8007011c0368003006e147c57b812302ba0f043b2816482bb314c0b14123875200dc28f8af700060f046298400816f2bdc4b3406d808e00dc00186e90dda1b94036805700b240e4091839d016e24e448b848f02ba318c34482d70a5225ea0aec0370a3e0164316818d0ae6068c45d40b7808e01b401b80030dca1bb437480b71216244c02c903900ae00dc28f862d02460e740c685730e8a11f458140b7808e01b401b86e90dda1b9405b8003126a123c01b86ed0dd2318c1e58f8a816f016481c8057006e147c3168123073a000c0c685730e8a11f475a406d806e011c03686ed016d05064ef804904d102de01b851f028202dc001893518c61d2c7c541418c5e169205bcdfb07320712036c403006e1ba43768003097600dc376800300da237447086ed18c62c0c2c3836480db000c01b80470dda1b9405b851f028205744858c63058636841468b031bf61614036900f1212343c09884a7041d057600182cd02ba0a040e3cc6311ed057605682cd006e147c6fd83630c4e000c47b86d7194e1d84598414191de2464056893a816f00dc28f8f8302ba3f72037c11d01ee2d5a023c263006e147c0a080472062071c03780b70c460f0c36f40b780de05040239031006e147c7d18003126a23a44b2848f209a306c341895880df098c01b851f0282011c81881c700061b646ab843f126a244c4b2848f0f7e1a3416e88b71afa2b344924047816e01bc0238037122605967b88860808f02dc0a0806f008e058e01b851f1f4607c442e4047800600dc05b81630a3e050402386d90c3a098c1a58f7102c90d2e24786a70f5e0d2a0b1c8231ee2242a037c141016e01bc0b1840183e221820b1c003006e147c1d484bf0802208c0b18eb902a2291c48e44bf8c6a1b62037c0b7008e050413184bf006e147c36e86d90c3a149c0f88e5d00dd149e24783a90d4e0d2c2b083650d1912fe01b851f0db2187436e83a90006208c25f8163026e04c42458d831ef63f02131c0b70282098c01b851f0a4e30944894527800600dc28f82630a4e15361c986dc8a4f24d4200c98918c5098e7f180370a3e000c81886dd10462bec00280070706123c4ff8816828305044b180370dd2000c49b86ed122a100424789ff11d6098c16e8ce9117110064b58c5912b5098e0018c63126d050601b86ed0282244c05b8047000610040a08527006e1bb4485848f0dd2245c28f82630a9a21743188b030b0a163435b88aa8a9b0b0c1cd854d118a2f4c16d81a11bba223a2a6cdb90ae214fe45582e1111d098e01b86e90dda23cc3538e9b12fe2374140868304c5149e00180370dda137e631890a828300dc3748003016e050449c84df05ae0b3416e88d511da22ec29f8db90342195c6f1892889bf00dc3748003088f318c49c4141880200dc37686e90006011c05b8141088e0b3416e84df0a4e191c29fcd791605149e0a080370dda147c3188f93160616142c386b7116a1d1445644df8006238445789350006149c48e4447816e011c200814118c6000c346891d105a24d4457852709bd050601b851f0006050416182d705be0b3429f844710462324449878311c114fe37686e90c6a0f046f78dc4888f0b7416f82d70dda2c0c2c2858706ca154c369839b1b210d96166848d12fd05062e580370a3e000c3468eb9091e23dc4118ceb02a21fac56a882d131e24d4457893320c233a436988e105020d9455380d501260502200c401088e000c6c64447880200dc3768913000600dc3748401126a1a3416b8d7b1605100622380370a3e18c46d4840109bf18c401b86ed0dd2000c24789391216238448e82cd0e8a14fa200c447006e147c3188da900ae1bb426f85510a9a1a341618da119a6100446e828d00362422200c2cd0802006c46f45298d06235226fc0370a3e111c3188da90dda1a341fe80b700ae3a9c02989950b36366a246c68311cd111e01b80b70a3e40ac2234473891e24da223c0370dda000c4118afb015a2172023c04708e6259c001893b006e147c81886d90dba38947d7844688e711cc24680b710c200dc28f84e91392325a239c48d006e325c05b851f206211cc7e2448d806e147c36e84e91a5111ce01b851f159213a464b80b71fc61b3c33d8ea708e5011e01b86e512ce00dc37286e9000624ec3768919088e000c40a905519d222f416e8003008d11ee16e882c888f246405688ee87d3166c49540b7806e147c05b83e907321b721f4c0b7006e147c1f4800307820e2c36e43e98c661b6205bc0370dda02dc2238665006e147c2d2824d0732015402c83e8888f02dc201c003006e1bb41e0c935091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c11d86ca8d6b0bdc50046b3892614e2332c0050a46271232bca1f11e1191e1cd80048b970e7c36d84450db9172602c83a4866f162c79d400b8ba20cdc5b04005800a002a2d5c2d70421169655585388b0311842d1840c80931d4c024883910c1154e13985a3165515462cc86c486af203c28b8bfc81171344569401588b6281a002c00506ae1a2a002c48b000e001400a89df0586154442e82d705be214c64580cf011638e22a8c007000a15443e3848b000e001400a89df107e125c5258c8a8aa30b0c2458007000a00544ef82e1191603440ad883e86af21842c280051ba9002e346800b0aa22172005c68910c216141618007000a00544ef804906ae1f1c70281dd0016202442982c9075a1fd21abc007000a2f94167885306ae1fd22a8c007000a1a344ff82dd05ae05043fa4495807207cc5b443f392aa14c4450849507e514ae27b8b3c8a5324f426b89748a4f3fb4519451f900e2f1a283cd730b0113164338003110512ee34b84ba897f144c28784bb91e2000c471447d8072141a216c1a70af9109e6c989de87e7228448c83f311dd100e1d6813b1b8215fa200c44101310fde75488ee87e725d47208a348797308c5d08afc878f23f482b8904855f2ef44774095972e025415743c1973e25d215bc941129217344a2429b91c60dac486428b92321344485427ba0322952134c19d1095098e6358c71062d06fe26784b2831f361c48b88d5154223b2079c69b0d3a251205fcb6d12922554266893a813304f41a540919f2e3de200cc01b081a122c25284a70122006c17b81bd00e202640628049029e006413684d904460f8a00cc0710132063c26c83b900360bdc0de80c500920e0409d814f01920e3404881a101d2006403a8137027e0d8c01f857b0c1609ec2048435136e1b0426280bf179a03cc3c5828b1e6a2324497893b0f4224f2062c1df03ba09b40c7409981320e3480740999f2e33a400d80e905ee06f4062867b070202843f487e31f72372c26b86590a262a1200cc04901320062062c01b05ee06f41d3814f02760324027807d018a00fa079c7f70d9a3a94346409181d2006c17b81bd00e20f141e381df09b20124693813b071a129c25280c90dee024433d818e812300e40c280911ae21022074c01b05ee06f403882731c0a299c26c819b0092053c07982630072089410b8223030a06fc1f18d2702760e041c686f10dea129406480910cce04fc1b18c031cd603a474d8bee84c7006c038827305ee381426c819b01e600fc7d8809985ee01f404c40f3807a11740c780c587ce1022038c2f7003601c421680c50b3606f46ff829b007e03cc1398e0504c601240a780c900fe0f2a131c45d166a187c21a866e81e710b414d803f003603142cd82f7037a09a403f8099000a2cd42198071056e1294253868304f619fc245901b0af601cc260860b0c6218a407980bf04c62f3474080a1084e4152134c0c505ee006c2cd8dff056e122c3418268853703142cd83f2818b19fc06242698faa306c00540c58d060adc13480c500fe10b420183c100b2129c245807105ee006c20083f703be0d7426c816714420a6c1e586f7155d09a621684030782016415b84a5094e122c03882f700361a0c1538b5308020fdc227835d081227cc1e38268885b01c417b808702aa2d4a201c68300e2006c17b814f0192015415b848b08020fdc26c835d05360e1c57343f784e641ea1aec2f700360d740ef43c1856e122c17b801b078201fc0028683054e099c1fb84018b4641ea1fbc1df172a41ec22e866f086a10221e0c01b05ee0f043eb43cb85ee09cc00c8bae856f01c417b801b019e292c15b808b07960fdc038801b05ee033c045859b0d0630221fbc3f7081a102c7f8842d20de00fa1fbc5a10b4602ea1e5c3cb056e006c2cd840d089e00fc1f9c18304da13621e5c07100360bdc067808b149638b41e5868301750f2e00d81d2878305f46f08006869714ac001852c856f0bdc043828d82aa2e3205ccf09007d01c605c8f4900e10416001810485170f0423740bf8fbe254a038c071003602fc0a7868310f2302205fc07106960bdc00d807f051902e603882f70036166c6ff83d7069501c617b801b056e166c6ff8d4300360bdc15b859b037a0a2c05c80bf094a129c4ef8071045a0f2c5cc829e879708b42cd81bd13be1a0c33f83f307c6102422b86f680e30adc2cd801b00e22cd20dec19f04ce077a038c0b9056e1a0c145859b05ee006c6ff80bf094a129c21a8433002e026404d80710cfe0f2c14f836513be16042bd81bd0c3e3c8a1e5c35b0b36122c18f833d0796077c0cf83a707c21bdc6e083f68797024c13984c707950a2e15b859b094a02e4253848b01260bdc001828b053e136418f8351067a09cc34183ca85170adc25284a70916061c145831f06a20cf4001859b012610041c6813d1b760f2e82a83cb0fd61e542018c1b128e003c4a944039282003c4a644019b6215ea145c2b70b360bdc00d8dff017e0d9414581bd07c60f64369857a8517377c14543cb96da32a21e1c09b1566005a15bc683094a3df405f82f7003609cc2d18baf09b2059c15b822d02fa005c0c384a505ee006c04d8f7d0b4611740be8187081210d47be82730cde077c12681ae87832db42668948856f0d940ef83d9056e06ba1b2c05900aa099c0ef804b07b1) (ReplayFast.packedGroup 6 0xf6250cc13f201d25b662a87cf08762b322b4cc3f0ad10b563c8857e858f0b1c44588c105aa237225fc4bf11c90206040804e90f30e5c002462f974a25b43508948859718b43178004858f0b2c16388c4904f13f44f5480b960a0f8a397cb13000910e602b80550c7507a6640843903d2191a2b5c8a904fe2292296c90d06ce23e2039c073009d10e66f485250021107636d813f0db10fae1c683de813f043418b4017813e005a1dccd9f12021a944a242bf8e4a1e5c53f4161922223f4774880b064633320afc6dd071a00120a4c15b0dea0f8a092c1e913b1026e135838b07c1002e09288a505b60b2416b8bd317a20b0c04d800b116205244548325071222cc249815f117a27b4413415f8a1e1a942678bf50fe61fac3f287950f02003c39784b482932f445e9837d0586229416d8887143a22dc50c82b88017049445282db110e2f4c5e882c300060c94454837d143a04940018bd117a6229419288a906fa0b0c0058315077222dc15f8eef0572069c0ff400b82be04944598003117e2f4c452832511520b6c289849301360b2418f83411b3a0d0c45e8161001605245b087e50fde278c3d68689153614ec2c2860b089206242fa88b51b2e2eb482341898cde0f4433541498292105445c85cd188105262e380030982131c26d852d087a111418884390b820fac08fc8b90b9a22d2005c8a505b60b2409288b3000622fc5e983251152124c1a188bd0d26367420e815f0a260b5c42681890ff21fdc3ca89f916ea002c38c87410292047c244400b863e000c45f8b610b8e002c45c84150ad506263498513142a1adc090837a82c31a4c289884d115e135c0b0415f824a22cc00188bf17a22f4c452832511520b6c289849301360b2442684cb02be22f43498189063e058635687eb0fca1fbc3ca89e30f5a122435b81610a7106265e9812500060c944548bd106fa148c04d815f11660c540c48879086613b44578ad90b0a15dc343487997a62f4409288a500060c94454837d062a3744072803f057f07bc15f4523886e00c443c415f8de2057a1dccb39057d026e09282c317a22f4c45282db110e0ee40018523064a22a445b8da30572026c50cc1a7057d0ee645988b10a1e124c45285230772286445e8a35064a22a41a18a26946b1b9c4138b551457271436d4a27900a1b945e28a1d81360aea50cc7eb0f52133c34b85390d5a1fcc0a1831f0dca22a21dcc4930f2a2fdc0074125914a2f4c1618bd105b60ee437a86ed117e04944548523110e368c15c809b009e069c45b46e587b21b9410a83148dcb402413b43b9910e056c45283b90a460f841ee821f04ee148c77788b68a470e241be88bf024a22a21dcc88702b6281c29183b9094613ec13883e307c200c41c3800508b207442ae43b9910e056c2918a01117a132c50388af1432001422c83b901261b9401e803904e214241f183e100060c7c0188363117e289c19346e5891e280445e8ebf11621b941ee831f022e32341af87eb0f2a203c10488bf0a1a188c6d446e586c60e2437288be9403287458c43b9910e056c29184cb114a22f41dc83dd07c60d8c1c4837d04e222fc4548ebf0fe6358445843b9917a221c0ad8a071432001422c852309960c7c0188a0106c60e241dc88bf1cf2289e3058d029403045c443815b14020f8250cc8870a46056c1c3809d14320f741f081171403087c515452382b6281c4528523140200141c3809d07ba0f8410f8a27094e008406481131457368c1af4a2782b61f0c6d6452382b6281c50c800508b2157c2ad848b0a3a148c22288b1117e1a7451387530bee2ac46a44a278a1a0d8c1be86cb17da22a250ec3531a9528660ad83870ea613f422f8d3d0ab5281e1358e06940311644f488ac93b329347b889d893db0eec3118099057527a60ad84a70abd141e283857a81c3038402749df8de61b024ecc5230009275e5f08513000623624eacfcf156901fe03f804e939304fc1a540838106013a292c5230a492716222834a937b0f741f1824104ed14962928004936f04f40024403834216642018b2693570bbc6ed461b8c32186c00249a99aca136a4d3c131025e0b022e4c0570b9126962df84430b8526562df85c5085610624c4c6d90db62c344c2c13f0009260e1758a1a92fb0e3c609491d80ae01641d1488386360c5409b83a490f30c5c792810d007d0216042804e90cf275c027486183f60c6a42ec4cf157a2d2a429c6f51f35211e24b889e908304bc2ab47e38fc62502410c6850cfe20846078071103201c463b483f827a334a418c381062920be315800490470e040024821807600e41a780871c1a182240cc3ff0d11141601f850504da3d7240bc8a305a223c2404c8ed100f0b4444f47f5979e1b1a3f1c587128d1f8660d8eab0d19076645188f1127a0b4463140538b3209cc0ec40519b8e36e2027c04f00a6014400247df9d321a223ebc5b70af51f5609b83d88f8f037c263470789a21c1a3dfc59918051ebe6ce838107bd1e860ad84a70f0d15460d085508f23188430f80048f07156c2ac846109591d4e37989eb07b91d2e31487448e6b187c3758af710b2110477f8b7913551cc63768cb68e2b24cc2c389388e23085413b4581894e006c2c046e58ee6276440746d782a2155a367c91b00062432077c399073603bc00246b9911e1a0c16d88c48d6f)) (q (ReplayFast.packedGroup 6 0x2aa62cd810491e723cc47a4a7f8b2a0412432c6150d8a048c4324a318b3209cc667866f0dea30322d5c36b0b5523ce47988ff0b3622a42c2868b05b2230c3428ed286df14641b786ca91e723cc47f46b582b61bd435a48f3946223cc53f8c630d1a1a2c47b84970d02223447e8587180e240c4548aa700ae03a253fc2a105920b4479488c300e22232479ca7f11ee123c4ff88f294ff23cc16682a10cfa1a1434089050fb2199c47e8cc5131e240c6198aa514fd28c646d8a3111ee1a0447e86851186264461088a89463236c2478991146222a2553c7910af528c65f28a3111850da622089c8828b0da40a283b4952f04ec0514a7f98062402351c4610d4529ce0ad82ed07c11a8e2d18b0a87731a8c1dc47d9920a00bc0018842883b07a430b85e10fb239fc20e839c94cf08c438f4a318d062f8c47e412f84e61bac1c48a2114ce28c40978db494cf0e2417583da94bf09cc23085a30aa619d42f085f10bf2282c52d885302b2111460883df049e01221d1c3a3049e313a51dc36f1639276645482d917511a8e00186a28b97166430e89fb0b96107482049a991ce161c476499f8dda27a24cbc017009e01ca3e3c69317e5068e16281a284af1a9c12b45899caa16223a5c6a71f391ae60018fe88d63000c79e420182720802348c0e72041199630a8b90831b13e40c640f1800639d206dc6270b79013e06d804e81cf039c027407d80fa013a004c00901e1028e00480a281530024054434f85e20d3a320c5e712cd17ae3768c5313b114f600d8996821f250c34b8966820f043c083886088e340744ba42b581ba38ea13ccc5307361992003c683000d095e72c8ceb1c4e242a003c681000d05068178a66800f095c00185e70bbe001c0008c0f01ea17ac2f485c7056a235446c88d7119a230c4648851064a33b426b8499183232ac3f287ef13c61eb456c8bdb0a2a231c38f87690282222400d8279118227fc4d08aab0c8214f213cc2c303620a840d082e3205e0ea413c4141836229bc16888c511821d2c0d0902f14be050215ac0070bce177c12b82b512aa24ec4cf849919d22a5a15ac00704ae000423888f711f60ad460c8ad917ca0b242c288a91322236a238c5e70006001c12b85eb0bd20c94655847109221a3468b82d703421ae48178a5f14cd11c6003897704ae000c2f38007064a11c42f485eb1956171c000802f1eca1f944f18c0f0d1a0b244c888f1059226444728ea917b6145416b82c9015603d44c88aab097e2fd2238c5e90bd6179c65580070bbe254c49c8cad132223b212bc0030bce177c00380010d02259412b8491113629e446842578b8e02ac47f893512ce25a4439894f11a233b465687eb0fca1e544f18bdb0a2a1ccc59441299d7e26a2003c681000e177c094896483ef2f6c12b8b4c825304a416180070bce000460785c711fe24d44b3848f0d12163449288b70d0623448348a0f05b605643f5889b0f1a129c2388b8c81c7038c0274129800e3e3a017cfd117022412003c1290bd63afc6078e4303ee1f1c017800683ef17ac75f8e43025235942db8bb5000d04a602785eb1d7e303c07184c31c8614842b7900e805f07dc816400180021a0c60780e5000600bc290851d000a25f40948ea50a53318c6214129800200bc290851d181e03942f58ebf000a131c2f482471b3a25f434185e70a1a2aa446b869100d900be5538a7f0006179c2ef86f70d06000428685eb181e17a42e38ab5005e04a47ff89731cea255c56c858d0d1a25a445f8ea5001a391a094c0030a1a03942e3831f10c2262c0948ea50d261b2c3fb89f915f233b47b083f68253143407280030b8e3c9c5398e471eee1a4c36584cb147500be60780e506c62ae42ef85e9181e17ac34180010a1a179c00186f714fe2a9c55a85c70a521f943f789e30f5a00bc46a88d9119a1a4c26b849915b204a436345298d562d84358852909e500be2ef85e9181e17ac34180010a1a179c00186f714fe2a9c55a80f50b8e00bc5608c19129d2b0616b82c912263dac474402f86c614345608b610fd61f943f7879513c61eb40174ac1800639d43468be505863a9459388be805f315c34986c70d6e00bc4a98e77093228fc29c8a5382422aaa017ca53005e135c24c8ad90253190429b402f98ae25dc4c5802f059204a255ac0e50006171c49c88c9127a1a4c5548ab506c62b045b087e513c61b1c30585c503f224c41b1872d11262b5c5a0890a95af3674050815504ee0f7a560c0e515730c7c18b4ab5800624f44648fff0666242c7b580a11ca216344574aaf9c7637244dd4aa98b8e16e418e831b06c60c7c7ff4aa78002303c07285eb154d29fe34185e70002303c07285eb0bd2255453f893b154f363c2638c750b72272418e4a7f94fe235a54bca8911dd29fe0728cad11de3c9c53bcc7f123129ce072897d000a2dfc1c88117063a16e4516ccd9009d000660780e50bd628b40008860945b303c07285e710ce28b4027803115d503b6076804e94d3056c253855694cf2d1c0024a6386fa329440283431d0e0f6c3888a1b1566399a530c43707ba0f6c0888221007d295e6fc8df6825304a404b4a4b8d3e33ba524c9710d2e35ac00189468347068c6374a35890e3ffa513caa90fc9287624386ca8b4b144c3c4878b0f1a278c3d38b21163e1adc2d2421184220ccc5c5434f869e) (q (ReplayFast.packedGroup 6 0x204a5cbc4a10f852e2e06480cd094e00825c0c15b0292193e22c8b2d0ce62cbc018864e94e709cc37a8a728ecb005c002462d8dda1d943768b711ee218b40024b79822e10fc2ad409b813614925bac6e902492dc636d86d9071614925b4c6e902012d5e2cf8cce96ab33a44a14a19a0362862080cf710c361d940804b4d8b32333a5a3c69917ad2cf613586f502b605241f080311b992cee01e80390a112c960018b251676255c60c8c429677000c272893d164a318a598cc8f00092c96001868311b22c947528ce912d12c9616c88be961303ac4c64afd92e62bf42c38e5295fb2584340896112e62bf449e4ae395c6255a57ecafd12ad2c1e1bf8743160b10547a74afd95b230642c68969117e1a0c6748ea495df136c1a584c08ba3246c71f85d10d1a0b5c6d545d19c7e174448d4ae395b224f255cc11300e529ee7778ecd057529c627280eb148314842614a399602200a50dc0e31e41276e51c8d229333116c1f3840e93131ae47638d8e930f054c3d74137826e0022480c1fb138221821c7c31507220e3c002487980b20154297484580b201541a59024905f03bc6dc47db80fe01ca3bfca1b00d637423a3c6150b7d1cfe04180728d9f15845dc865b8f7e25a22e8c3a90d1227fc738858712d223c46e7897283af075c12384c3098e110400241d781d6276a0cecb01000a3eb40ce81d68b5f166c532427787120bb40ad8a7307ba087c13b8ca11f4916a61b7871e878f312c13143c58a1e144c36743b59c762ec46a380eb105d0ce680b8d3b0cdd084e2928212866b093c76042b38db61b641ca8524855f1b647d2852484ab054c00242399dfa3622109c8790db9071679980ce832b020406741618dea09cc08f414589f632fa08fc4611aa503fe26a8338809f13ec5f34045809e01144ac404f8b5201161e388450b5e174435380450782187408d82b3009e0abc14080030c5e290453d85d1059a2d7407f411b8dd22c34080c5250db103fe42286e90b8e19b4335825308b22f1c4c482b2808b16bc2e883c714f61a9c02782af059a21142e386930fb601144ff8d850b0a2b8c230848f160e0184305866f04a603fc3be877915aa278c519848715421a1457e4061866a2c3c68187ff02021dfa022c3c7009e1f6c53d86a7055e0b3411c87ff0e1e36142c28ae302362ba402285af0ba221141e38a7b0d4e013c15782cd00c2058410987030e7e2bbc0a583b504aa355408f411b908a0f1408d8791078e29ec02787db0d4e0abc16682390ffe1c3c030816104261c0c39f87130e8e1fe46c2858515aa16bc2e885c708c219bc1298145076a2f1c1d884e105660c7c6798193032a364c0d8800504ca07121e2c161078908e60b082390082010c1e24239878e013c53d86a7055e27fc1e38a7b0d26058432d83c7009e1f6c5878a7b0d4e0abc11c81a315fa123c3428b068cb728ec1e245af878e29ec353804f14e20aba1e3c5af108a0f1c2e386f50cb609cc4cc86748cb71a9c1e381910d1a122c55c848f160d173e0a986f50cb6117c3d745af809e1a9c2e882af092616bc3468afd15c60644168807115dd16be35382af05921abc2e843c7908a165c57142b39202173447e41618bb2173c4ad404f908a2b8c02780c78c3e2eb2027cae30d4e013c5778b0503222ba2027c8450b2e2afc584804f00fe0ba415d8eb10ed5013e4228b090566165c55f86a7160a064408f85c715fa0f1c15d82c105da06a41ac80050b5e11842538151080a10340638c63180e2c1c1f280730272013c2ae8557007e1ba426589870782094c0b045af94f62d042e843c787722c1442285970d4e0d8c58085af198a17443b5839b0782285419287f713f20f1a3b5c79120810ace1598fef05750ace2cb8abf05660b040d4869100090ace159839105a916be42284a708c22c142cb85c70ed60e442d7476b8f22311c00245af86c629ec57e83330d4e064408f8151027e0e6c2ab83c1099632243458d030fca162c3b5895b11fa16bc7454b09908a165c55f8017108a1e445d64b05908a1be41778aef05862ba237cc1a11b262c9c1d6813b000a1e4437c4afb8cda2cb431d4ab98b8e21143da81530dea2ae433a855f04e213ea55cc8451333118457147b58dea1e443da8791000a09ac336491582fa014a3f4c7910cdd1746592894c878b0f144ad85db0e410f162e885cd1ff106461618afb122a1fa408f8b09059e0abc4cc8191160a27ca0c8ce8113322bec3f4811f059e0abc48a8b0916aa1e442e38dc703222ae45714191922a1fa408f82cf055e2c244cc8dc71d022bec5aa87910b8e0f14571859703212c962e68950933326643f44b1f894e1f0a58ec51b19e92c4e5aa8aa696131fa408f82d915f92c1e49b85cd12652b8e57189268fd322f43f482d911ad1fa645e87e9059e0aba3f4c9151d02330c3f486f50d0a3a0a582c2b915ff069c79947e99d020b0c57d891519862bfc79c809d0fd2281c0ad8eb296030e141c3800495ff24ac7408aff00ae1e444b34aff9d02171c55c8966922b245445e82dd1231245608f891505ba244248ac11f0b9a0b7448a4afb95f62bbc170811e95fb38c44674afb917a0b844504aef913a173444c4aeb8dea08b41ee83db02b22b5e138803e9583149436f4ab98b2e115c33548578dd6187442b4ab59cce04d40044a6d8dda29b21f5c15307d5) (ReplayFast.packedGroup 6 0x217c2c2801500ba21346aa8ae910911c8624e807705551b3e00a868a8c9727742af453b88b22cbc2aa44c589ee12c21f5c01518c61a0443143378b46118458585250aa605841398623000a054c1f580310ab5084e374811b161a188c10941ed84e607b2027c01b05ee056c3d08cd3027a04ec027826d04050c4e0b08a5f0bee27aa0f6c2f7175d079e070803e833b0bdc0f3417d90d6124c00a868c80c7056c17584a70b421e8400d8b8d1f2e02744cc803f022604541b2800508aa2f24534405f85d6100a028c1a11071005600a886b0926014442d82cd10aa0174426805f10f6373c439405f82fa014442d82d710a20b3442a801510d6017c03185130a761eac0f68587033905f6028885b059a215416b8851002a21ac02e884d00860104013805f0046018c01284c50a1e14ec3d48795001e024c6db8c008253144c29d405180a221ec00a886b02fa04a4428417d80a221ec00a886b0926306c0ce4129859221540be874e80a3014442882db10920b2442a805d109a09cc16180430082009c011802510be006c2d78c0080a301744268273058604a442482d110aa21cc0d080510b3229946c9801e802b005442a82c905a20b34428884910b604a602e884d00e2217a00ac0150252212416d82df10a2216c189805d109a010c02080270046009419b8c01069b187c028433780ba21342a9885e82530054094831390f605f434441ed9522192c305805d109a327c439417d80ba21342c3886f19d221ca094c2c3002a04a442882d710b6017442680430082009c011802504e61bd435a8b0117021664600412980ba21340218041004e008c01286831ff2217c34485850b0e355443d4015802a216c16b812910a1005624582c300ba213424b848f1092218c42f80710036056c3d0885101a60b24044885507ae06640be8015007d05f61368d68810b09b40cc8d6880bb010402180250046009c6008025004e010c0118041010a1c840be885103da21fc02e886f0d023124431405d85b205d42c583370e9201720f6c17d10a20b6401280270086008c020867b0cfa3fe443181d9891e2ea20bec025004e010402180230d063fe40948be2810b02140ec817c82531a1409441d9810a162c0cec68310dd0216042887b0ffa2142042c0851805060e2ef8746830318542f085bf0b7a19b43358123047a10ec2128275000a27ac01f86c1021a263443240858b0a0214428817d8d0a2c0c4314085804a009c0208043004602146108ff88253123c43140858b26217a041c7d5033a076404188d9010a04a44b082671d46126c5808a8112d104a60bf8a7f0aee1a0449e849b10da315c26d88a3145e13647cb827302522bf2042c08311b202144518c5705b624f4345868104ce2582042c1810626241c04188d9168e1e4c3ea819d03b202140be858504ce25842bb8091125905f63448ea31c7e3ccc3d0892c810b0bdc071817d010a130c286818312c2099c344848b03d9099e367858712e5060e340893d1a9e01ca0c0c1d9033a126c189808311b21f547e58415030225cc57e88211b9639fc1338183007e038c0be80850986061c45182f707c2151c0f6cb8d1259061e16d8ae8830723640c2822312c2263c75282db1006228a042c08500fa24f462b88a282fb05640aa89570e5a228a041c7d5033a0764189817d03da061c0c18fcb12c210541168685007e020c071811901e205645848afc83db07640ce817d09361f54178818115fa20846e58743082a08b414f81ed010600fa0c0c65b0fa905f63ea819d03b2196c0be8afd0302390c436418183020d340944181825209b40c0486d97462edc6e54821939e29023eac8bf0faa25cc2c683f111b21a1429147d5917e0674189890712d218542df87d511b20c941f886f50b0a21923eac6850faa1a0c5dc41d98626076441084e512d2241c3df8ea090432c944b0886d03b11f5607886888d73054c2a7861b1cf11ac6179814883b32c943588960833b001c4b0819d03b21ac64b98afd0b0e1394291cb0312790766003896116f61b3c27584f115c506760038961033a076446c8c210cb622fa0ecc19d0d0a001c4368960833b001c3538afd033a148c3588e43098e130c4d685b90a420014342822503b20bcc4b48d811a3e01fa358c3130a46067400386a715fa1ac43048129007639b4683868503b20bcc0ad882117151ac6189819d000e25844b9858715fa2d7c110834d1b0239b40a987d48a4706743538afd06260b9472185230d620d341108d810d0a28e404746b19602001c304803b1a0e27ca291c2e5000e390c26384c3135a2c0420a834d04422cfc0a3419d800e25844b985870d4e2bf418988d9184222fc34586891d460b0c16d848b1146056c49687a10036390c04e8d39033a26b2189c31303f20dfc514862b12d10c4e35886b90626148c7a7841514590c4e358800712c21a9c1c08dcb082e2ef441485c5061a0c4c0eb8ba71b1e21b60788b088d7307ec5da838110d91ac63588f5319962c1c1c084171b951ac64c486b1127a255c57e8b9f12c21b3c56c46b18d623afc07686b91ea2075a5dec62912d12ed66e58d4712d12e9e00389ad174307cc18d46b1867e1ac25cfcb251c3e3c2c35c8dcb082a0e047a74b098d9e1a224c4cb071312105420b8d9d161200124c4cccb13112e76136803e8d73332c35c4b998876)))) (q (q (ReplayFast.packedGroup 6 0x1302156c98f12a5085e33e897682f7124c4bb882b02f60bdc17788e5042e0ab4277893f18c22604281894d061e20dc48782c31b0a263c2c28953129e09bc2fc886f0e9238fa20fc59b0036074c30a8b911026062a156c493121e132c1878837177611f462f800314d638fc3f2836b15e6278c50e4217861e20dc249882b02f60bbc472827d05ee243c26589771b1e140449f8bbb18c220f20bdc82b1302006c2498977091621cc0bd803f07ca10bc43d840e82f721fc245898112ee20ac18788370926107c4a7895304da006c2cd86810b5e06f426c821d08162534472821702f608940c9847f04fa0b2401380cf000a024c156840d0ec210ec21f87b30b82159220fc87f1056260400d848b0b46107c0e980e890ff20ac4c0801b091625dc4398c7b08fe124c205887b8b36253a439c08902222e32437c6e313f9021617780cf18f60214799453d813a14f20cac01b05de21bc01f821d03323ccc0ca421d83ba08740ef486f87ca113c207486d85de2e32435c2d910cb1a0c46548638b2e18741208dbe90bf026c48f42b3856635b20fbc60f03ed216e30a894290ab39e422c845f130e00123a4cbcd0a4d191e69e89c486d31b6c1b485bc8c6f016402a834a8c1b27ac4ef45d1863a09147f245038b42140c2fd874888fb00f423e4583872640ec50b44db8c3a2fea240c3990c8d11d67b688d88873022408c4405918e283c47a416d82da00121f9c49711350be624b889882db0e447f2403791a60b24475403394e203ac0018033006e130c79084cb09de31ac0f98363026204ec1c8838102fa0c7c1a280310446120423a85bf00e6182c0b6805307e6340c2e8410592c2099c3454053819a032c0e482f8806f00cc09f813d1dae215426d403380ae3f4c09f8ed709b6106c21280eb063a1a440b4816b03c6380c5bf831f027a04cc3408a7100061a1433e82c104ba014c2458e3f12f226044158787080a161408285971de200dc71e860d0065014e543868500ae106c33e825d00061094215805500a6041421c818920f5014e2c1863700a6420a42ac0eb062e31ac20a8e3b157200fa2d2c38d198a3142016c5a508d9005600a802c8b5700542d545a9802a16a2428c01514cd0dee00a837a834700540d14211802a084204bc015012d01be00a806e87ab00541ea4733802a1cca084c0150211213600a8da48677005419d4849802a2fe2271c01509c5208600a899a8e3f005438f4705802a1c1238cc0150e311c5e00a87168e0700543814713802a1c4a401c60b0d990f161e2890e8fb31114297425784ae1aa23d5c68b0e23411c49142bd857a2a5c15c42798c2e314c13c8ac08d9f168c20246998b8a11044ca41418b360502289c6cf0fb1141e11e871089ef1a3c23c88bb1752257225dc68d180e25e2246c0450d51026e04d80670d0a262a04dc06700e2026c37a838b8d0a0b3a04dc67f0136116c033807113d213dc167867f0136116c253815b1c16101433f809b08b627a427b80670b0a165c246409b894e08b4342809b02b6019c03882f3059e11843e185070a121a0c043838a86a3318c49e409b81363d1c1a8448d9aee24d21c5c29f019a21f4709831a81370bcc28e8521000a026c1a8c68500ce01c4167cc630d1622bc2c689388137129c0ad8461167a1f0a045c6930975019e3428067059e022c47288e109322f8c246408b80ce0b3c04586f511da163434285128117019c16784a70cfe23bc04d88f10d260bcc0ad83510a1a1a14470838b11da11843e1872d0d320f8c1ee827106c63afc365808b11c51a66265831f00622b943058ab103110e2e033858d059e144a1a8c067059e3d1447686850d06239c3968c1a8137019c16784a70cfe056c03882f300061bb404d88ed0b1a0e2c6b1855908b608b4342835087171bb4179815b0a4a0e2c1ee822d08b6267c27b85139606238204dc6ed02b6026c7a24507894e056c37a87c31c222cf41ee85251cca137609f852e86a32cec4de406780e21a14457848f00e2019c33f88bc80cf141c0388683116a0d4445386850f5613743c987f70d1216142c388bb0a2622c434b80668a2701c445788b50b0e22ec40180030d321a4c45f406780e2144c0b38067117e1f5640782a50ee5144e0388685115e0bcc14f8075148a0cbc45f85130f111a6603888b50b0e22ec00188bf0d322be43f28513915e058c28685131e8e22ca34cc8b50b0e22ec45780451c2e22a41408ad089bb01c445a88a713f21a6400188bf0d261f5460d86a91176011470b84dd11511f5645a88af0996135c459815b094e1f0c60d88ba8f5701c445b4699915e1c1c45845078d0601c434485850a0e365a1a8c071114e0cf445482810d0601c41a888bd067a22a434c822d063e1eac45c87d50d11200e26584d711661ff60ad8b1e8fab22d42c285871b2e22ec30a845d0bc606223d5c8b518662a923a7cc110ab90496376812504ed08664e081fb04311d2661c81850a011d0e14786ac8483165c52a824113f51cb624788e08413122c4f88dd882c71dd410489e302c61b2a071c0e300e51b3e42186a512910fae4eb88cc87a307ec073417d80aa015c1c7888280bb0b0415d82ef1021010e54a8a248083168c6674027829e350c3c34025934212fc363402387a2077c0f0819b1b1500560be8025004e0104021802307d63fe4367858710f6) (ReplayFast.packedGroup 6 0xc1e42082db112a0b2447182d911620b5c48682c3060e20f40ad87f710d6213c43c86ed1c1121ae4a181a1123e2176251815b0036166c054852b043a00fa427c50d0a4a252c363860b193e250a420c92f0592238c16c88b105ae2434420893f1286003461888f89083123c16d88950592238c16c88b105ae2434161884110ba1a22183cb4711f20df4183484194e609cc37a8b0117021614581476d84e605223a2c8b110d603e2121c0f905ae2192099c7370cd6210439b86750cd6090c2228005026604fc286860b12962b9418f8745121a0ccc432474587ba0b0c07ccc6301f11cde2ce891e8c67161c3a2462b8a4a1c02184c685125d0c1e5938942846b05ec18a422b888a068431589b70581083629286331285049e33d8940820f041c16b811d931e049a083c84f12960c0408383a90a5a03f4547832105ae1c6c06c83b30d1a0474610812798c6250407cc681125d0366190827f0efa1dec3ac876d05260c1c1848235024e03e406c411d909e252c18083a90a5a041c07e8a8f06420b5c0908b41023a1dec1d8885104621cf43a8825f092e00a40a5411d864209fc3ab876d05260c1c18480b3046a01ba07ec32104fe0b5c3fc87f70ffe1d643b6870f153a0a4c345830706120ecc10683b1037203f4115811d0e6d213e4a3884f168224fc374852510df247c23082411285213e4a3884f02860b5c346848b168224fc374855d10bf118448f484f86420b5c3458585109e12044a48b470ef60edc129885e909f238c4dc877b168e213c4a4485f85ae2d04346893f0916125c374891f112a118452786730c4a14946a2800490bb2d543f1484f9592250a421c67f1195120600889930901210630e894285670acc421483d8d4e2e942f58d6c8f8f127448f809b11291ebe44a885f12191d16344868b05ae232c342848f125d16964b480031285164e4a0800312c10e366ce8f9703ce0c6a163c2f700fa032204ac6830d02164c3a2884f072e0e343d783630b4a02540c98dd2812b0b1c333809511c2230462b888a812b0ee43b380948da7124434645a58b261d1442783970cce0e34098813b0da62864001801b12fe20f42d287c68ebb28fc48545a58d0225dc3d783970772000c03a867b0e4602fc2d28c2f0eba24ea41ec6810b263dfc25389990196045433d85088f8f25fc00d89dd01951ebe31387448e9b405c0ff417f82fe165469847498c2a19ba39cc13d10811b960fc800488431a74259433b8d261ea43f587f9164214dc35486ad0f8e108419d416591de059445046dd94562932352c6a517d119862f0861706d21b6232ac61d103914fe79b853e8bf3134c38142b38d4e35b45d286e90c2e0aca05cc45908be1bd4719822d13de04c40ac804b0171170659780048307060c30a83388a6b056c174833d06fa0f7437a86e48a670b341b58535146614cc34645358ffe1c3c3468535076515a634089348acb09c43d74503832a169c002450185ee2cca277c2e508be11645808aea897711843e1847f8caa2c6223ec2731eb911361ec866107b910ee37a859f04e640046674425830a30e2146c28d0b81107e4ed87728407080c3f2440b8b7e34ec33843e582a2027406843598d2e2172187c6dd1a7a28aa15acf331b45036606c8739104104ae4f1878102550ab6196884881cf039c18b428d882e0012143c71f0899085e305820393c6287a0efc72513ce2c520e2c393176106be02a83971fc9062e3a6882082f7042c55a4175871a080a0a6c917059a23b2083cbeb179e241a054c089015102961878837010a0b644bb86810975010e2c58175008502161878837092620ac4bb8981091622cc0bd8681129a0214052810707ca00fc04480a9121e0b5c15685a3081624fc630867d177601140a6899d1fb623920a6c2ef0806253a083c493130225dc459882b083e062a054c2f7051902964bb80a50cfa2eea052c0850926122c4c08977116605ec340894d1056006c1878837014a1214044803f015226d44a7859b081e112422e8431084a254c66585d30b0e23ec5af8b4703be1f3460540a981021212052c0850926122c4c08977116605ec340894d061e20dc41583e5007e02240a680a5003602a406780cb15e20bbc0a18107121e239447d8b470ef626e2054c6a70152050c0aa80bd020e243c66282d7131e254c47d8baf168e094c50940a990da2e3470980a905ee046409d82b506b10296052847c829b20ac4bb808513020f9401f80890926122c459801b042e02940a0814d05de07120a6c1af190e016431b824d14362652052c089029a350c0524217892626d2042c4931166085c5dd8c5f091626044bb8681129a20ac1878837010a2544022841f129e10ec4a98587182e263c14382850ad110ee62f801b04de074c074890f06662a943f5871d04fa3354472441f90f622ca042c493130221ec21d882b1302006c4bb848b010a062c5cc840c810b122c4c0882b003625dc249847f083e0204042441f80722e3c5bd8ff0810b122c4c089771056124c21d80390d02253400d830f106e021447282c9129e107c156447f80ae11f60a0894e8877122c4c08977105605ec01e8aa90816085c0018e3f17760c3c41b8493183a253c2498c5f0072006c2458483010a23940a0803311e62d1c1b887610fee28747c3440b8d02102c20d8aee8817006c2058bc912da)) (q (ReplayFast.packedGroup 6 0x47c4a04127a08a250a08fc049135e243208ec049121a11ec4a3410781f2041c36a886e820f03e402c84dc81f304fc024890d0a4a0e9407c8947023a25040838cff1161041e032881d128503e6032863d01e61a2c2c687e307a222c2079c049121a1ebc16b884312910196222812700ca08344a5406580ca22c4024890d05ba1a2c2c5824312810196024890d01f2182c286806511f21fd429687ff0e1e03cc4a487af0d160c8c69983b10b8e094c3228947023e247a079c049121a019447c810710850196024890d00ca238c14d82cd031203cc0d1894910b620f20d1c50d0c16012448686cd0ffe1c3c3fc8759128618540d187e281e70194471850d0c160124486829b0d9a1fe40c487ff0e1e1fdc3de89f90eb225140798943045625240d18941056e1f8c55285b30f220c7c0f18c8283470b342b0886502f3068c13e817884570124486850d0cfe149c46541898092361448640658d8608ac0c48943034201943c8422b8456250a0c4c8791d8903e6024890d0da203e46b6818905ae210a0c4c6d101f235b4377883c81f31b444a5860b0a1a1b1c3fb87bd01f21bbc4a4811d1282250c30a87bb128904760248243121903e636884450092243443c87d90c72241c16682dd05be03e2024c1890092082408e4127849e261208ec127128e0d340c48049088a0c2446588790fb218e408e82c905b20b6c07cc8e3116210ec44a404992861f1c02480f9129104ce1768a7a80930c24465804902b6225462b867d125d012609389470092213c024813309f20d4c4978cf1112904ce37981330c1a25b42ad40498de604cc361812703120c2446582c905b20b6c47188b1112a38241a9860d0ab611440248b010c7210ee0d089aa82670c2446580f912921bcc09982d905b622c444a815b06a61564253891e826703e44a481270d161a343f1848b14ba17ea07cc1270f5e03e409944139d721a32099c7af0d15049e0c4812707e204cc4a443f18ca2194c37a85f7141627ac27f815907be156c104c24f027e111400241338f5e062409386510ca61bd4346848b0266157c0f8855d006230441ef824f000904ce0c481531151049e37a81890612232c48f816111620b641f888eb12861e440a981271e8a08243464127824e252448f816111620fc42c589410826132c23086f50265104e20983f18612232c48f816107e222c2209c91f08c21bd44f4889502c222c418488cb11d6315c49741278612232c48f816111620b6423086f5082627a444a867d125e12745d481268827247c23086f5163209c443d8674860f1bd45be860c83130c1c2098947031213f421d874489fb250448f8413128e154c42088b08313104c4a3885f031225243d78413128e1bd427e80310a0a25042fa81590c95141620989470a0a21cc45845058826251c0c489490f5e1bd42c5868f0916125c2af815b112913f62098947031225243d786f516ba19aa0c4c413128e06244a085f10e6e35220c4c3070826251c28286f5031213f42b985490cc60f7a27ec1890826251c37a830708fe1b04505815907ba0f7c2af82c304e6122c5d488b08313104c4a386f50612232c4f584fd08be17dc0c486710b0a09cc1e788b10abe0b64245868e8a0b1bd428289eb09fa117c2fb855b079e19c2282c6f50a0a15cc505866316c515ce22f86f51a9218343348f068a0b1bd423f86c110a6282a209c86b129219ec4a0898f10d6252437985050612232c16c82db116222541a9895087a315cc4a141e783f207cc1e880050826079a282c50510d625224a6c1f9132921ae3d7811c8a0b18f428283091196238c164883d8cf621aa282c3091196141444a82db109e0c1c175896d0ea71bcc4f5875307b605645ce4505860e0bb40ad896d0ea50c1e18488cb107a0c1c16482d905b6252447188b1112a1bcc5808353129a25421a9c6f309f213fc58c84fd06a614124a8c9e9123d20f641e811d12a120f64bc883d120d25e637a890681f303e43f1483d907a2d74339496d88b6247a4a8c85f128d208e1bf8822929b115448f49398e220fc241ec83d120f03e4435c7e30d15213e41688b090830c2461088ca907b09cc458830911961d1461089408f8f1cc44a5434d8e62250a184c83d0f5e0c24471868b10d621044a38273069a213a184c83d0f5e0a8434687c7061123ae2c58681128122e613982f107b522a63c8894290ff1764381487b8b2e250a435c8b10b1621aa427c5851082251c595891e8e631bb43988f7116e218c4002484190d620f43d7898e907b19fc4a447418f5e1a3238cc7190e811ebe1838309060e20f447182cd05a21eba41ec307091e20f443543d597b61c7c1ea483d909e20f4183884105c222c460d89470dea09cc27786890b0a19cc1a6c34d128521ce2a9891e908321045f188b0908322544278841060d213e41e8307121a0b7416f88b1112a1a0c427894090d71a0c4a0484f98b2251c2c0891e908301c448f483d90822504183883d11621a144978bd9127d21063418306907b0c1c41e88e31082247a41ec83d16aa250241ec3070586158441e87e3123e250c42086f911c5210616682d1121a01c444a483d927e20f456c892e907b1a14183c8cb05ae0b6416482db11622254420830711c6243448f853d0b36250a29ec4a5015214f4281801b032a3fc2281c4a50b46140a29ec14f0a79) (q (ReplayFast.packedGroup 6 0x428989bb1ada2ec41c1800710c2012434b88750856332446b831f12320e541b181c511de177c3208a4914ae329c45e819304b5001e00080490d2e144c6b681c511de2ec41c18919059a26ec0fd83950d3221d400385df0c82292452b882d1179001e000813700921a5c43b80070cba1f5c4b340078002012434b80b71ad90006001802f006603ac07681fb000217145148875138e105c4118f1507490006001802f006603b40fd8001097a001c2e14001800600bc01980eb0c36292404584af01da1a4c000805301062bf407280731c8600145db824f044a2ce460d83610d0a03c2000c0eb01ca2c940008072811700cc0718003005e03ac07680e500e616dc2608dc9076a259a039cf59093600fc00286bb176d001e0038003005e00cc075861b01da038c0188fbd0d262ce411280830596383c7c2405392be1a4c2c94033800600bc0198053062e0c6c43081f303ae3afc6c7807312ee022c0534073827e04ec2648f5700e5022e001802f00a60c6c0f981d71d7e13cc6c78693164a24f44b0849904ce1a22029c033000600bc0298693022e032c001802f0066014c34988d9020a21d40588007011625841338b44820b000c01780530d26045c08a810510ce3ddc0b7897d1fae00120b7c0030d2612bc3468ea301e2099c3408592820b014c34981150209045e0018082822b000c0298693022a020c7234115800600cc017833d019733241a38415043226fc51640538066000c01781171232014c16f82d7059a228446b88ef0162032c3ed40538006045c019802f00a60d146648347082a086451681150d19045e0198003005e0cfc6ce8415137628b408a830880a700cc001802f00a625f405880cb00e6044c1318b5b061a0e4414640cb800600bc01980b112fa3ccc00b88a1000a3ddc24b80a6816326ec71d84171e29014e48c88d7063e00cc001802f08e223bc02980b1043221d408b85c7000e257c065816f15ba1c2c3ad40cb800600bc71d8e891412130a058c0b100e6024c550876115aa1d5c3be8add07620ecc346868b037202cc2c288bd114220545dd86811256355411440b1800600bc33b868b05261d543ab89b30ef60aa47c383b107661a340c98093036a050c058848b117a228406680cb039e3e1403940538226098c5ad830d0b7d00ce001802f07a2105420b85bb0b6e0c7418d8e7f10460cd41048cc9000a00cc098839112fe130c08b82b71c3a014c03981050d26100a082c003164a0412029c003005e290c77a840712fe235c49d8c571142277402944078d26022c49e80ad12350f462648003005e0f442228aaf145a3afc6c78209062e029404c807308061a4c041860112361a3403f82df11450f460f9831b044e170a08acebf1b1e255424c893a81c7000c01780ed097a000c01780eb01ca07ec2e18437006200fc6ca82251dea012c6a38966814f000c01780a701da12f44dd40a7800600bc1e8803b022e13ac08a84f1048e3654430895501c6029c00285c912323ccc56d88a087a3000c017890100060c2448c83d1082e132428e895515b6228420380731e6627fc47744078102100a1e8c003005e00141238031191e259a184c003005e0f442038309014d101e7bb84c710462c12053c93b000600bc203837d070223bc0538c630592235c04d892a880f000c01789a311ae315c4508f3303aa23ba1e8c3d1000600bc03983090006100e40a802f0d1a100c03f88a102ca0b7c48c837d1345100e01788d705ae2f941648919001623bc006896687a3000c01784c7082a075c6ce8cc9123228fc46b43998caa259a088c01b0b460bbc0018461094e14941f2855d0aaa103c08884330a061422157c61d055d0e3e25286fc86af0a043b38880861f0e241874353800601220f2c1690971062e0c581e4869b111421f855685970b2c54f430989da363c6ce8ba085733f9455a80390216101a15bc11706c10ace0b58107169d0a6e7ea8e28837f1e640df400f8f2a003a093c69d06ad047e4a78b291269012608f80491292049c4214049809224fc49784990e81047e093811e82bf1b8c330412782be243416b8126841b0e0c6fd418d84e61664597415f92860634465820d02be049c16c88b103421a245408ce916021f8c6c9891e84870d8c540415f841a06344658a8911c504e63738cb91422057a008c6f106860e0c00886db138a04e44e6418d8cfe0632115c2e5057108460858008841b012405241af827206ba0d1c6e313f506364a487af024f012407cc0a50d1903ce38c84e0809303cc346848f123e01244a140658b421092024c92f00ca03e4024818d12921ebc0938ae9112a06261778402824f0124032892f031a25243d786811282301c4584049925e1a044a08947009218cc48640f9925e1a044a08049121a238c07c8597024d03e649780f9009224343408941024e238a07cc92f00ca11840c6894901f2252c374861d0cd60514110867282f711843748862824f26bc4a340f98092238c14d80f900922434166868d090e1a1446590230b5503e6024890d0d0225044d7894705660b34519868b0fee27e434288cb04fa08442b18b3680cb247c07c8065175a250a08fc685119503e64a18049121a03e448382cd05ba0b5c47188b11b72232a08ec38f020f05ec18e40f9827e03e402c852f020e251c07c80650732238c08e88b1024e) (ReplayFast.packedGroup 6 0x23cc37086d9017e0d8c39186eb0eba2eac53b403d8c2e177c2de80390006110431b88130f4615dc2c2859d0d023e2201cc5df1d8500ce3748278800f000c1c98033009a00e41598abb0586001c04f80c1000e029c3438003072600cc026803900a60acc55d816903de027c3b1808301860bbc0368abb05de0e4c05e82c31b6204f42c1854d04ba0adc380868d091600f2061c2c305fe04b404e8db08183212c03240b18a4a3e8a053c003072600cc02680390566029c55d404d80660e4c0018059023a091455d80a7000600cc1c98059023a07d479980070d0e013400180330726016408e82491b5218dc2a38543048a1bb405e84851576160c17f825d07de02c42cd9016817b3ab41e340b1800e000c019839300b204741228abb0586027c03440a785d20a642c1409f80060e4c01980a700720acc55d82c3013d029e1098625014d00ce1c982bb058600cc04fc21301f100ce003803307260b0415d82c3034201960f5868a80670e4c15d82c30582001c0198199025900ce032800707260aec16182c1035a00cc034c97b0d150196003839305760b0c061812c809b015402c839300061f4c6c48249023900f602b8739090a11941fc83fb03b500e67f28039046900ce109839305760b040d0804c800f001c633839300660b041228b4f05760b0c340803d0426027c17786d2807b1a040038c67072600cc1608b4f048a07fc01e81e516ee285c15d82c300ca08046a080050396260c0e4857701060fb421f89dd081901963408007072600cc1608c67048a0aec1618065000a18c46d48525131501961c980330582001c5a780e6800f0e4c01982c1000e05ac12283111fc9001e1c9803305760b040038065017a0e840d081a9016201a40028683035e400c1e6854c817b01940038393063a00cc15d82c1040215bc341900313060f346d18069047102c61c982bb058215e40d487d3079a020a032c393063a042c01982bb058602c417382ef13060d842098065016f3a6434640b1800e0e4c01982bb0586022e34082ce80d30e4c001805700b201a40d68631203636a2003c31f000e000404540a78c6e36a2045c21307260c7406a868112ee022a04fc4db0359022e001804916da1ab43f587e50f1a1e042368bdf096900ce1c980030066041c18a403380660e4c0018039049236a4045811b0c6d022e0018393006600e412487d3048a022c18b8b1715760b0c04f82ef01471a04209409f9e660b0c1c582fe811700cc73340399fca07fc01c8ab480670e4c001805303ea00ca029ce1500d100ce34180530a4a3e8c6d481ef00060e4c1598abb0116027405e80c100660012045c053042614947d18da900da000c1c982b31576374c17f406d9f52028a029c00307260acc55d82c301f1001e1c98003000e014c6d4806d00d207d40b5852505822aec5dd80a305da0ba41778bd480db0e4c03682c10ba20e4c03682c1011606a44b3408b872601b415d80530fa636a400380050a4a10f404f831502160f340418bfb0bea022a04fc0531b5214940038005087a0e4c03687d316ee1f74045406d8726000c15c80030726016408e824515760b0c0364053800e0e4c029809f014e1cec7f240a780062ad401c810b1636319a04fc39305822e54318896680a7001c1c9800300d205ac02982c080d30c54108831c80a7001c6d8896680670d3415b809f0012285a003c3930006015c02a8007027a04d404e8da91c4a05b418b82b315762c5c0298fa91bf200ca029c39900671a0c17f400787261a441d089668003000431780031c41000600080491ada1a5c003862712cd001e00080490d2e00cc6b6800701b6259a003c0011ada144c03480a700921a5c4e5852509e6014c4af8007088210641a58099072e2dfc0588967139615ec65380b711de281415d81cb1232097417488bd093e228205bc2a107d206aa058c6db1ad9029e0008033000e144c2df81e70b79022e15d82c1035a260c0e581c30cde1c02034c001011635b4024869700d1022e00085131ada012434b8da911de0e0c48c82cd00a6257c36c80490d2e35b44c7868d14921ba45dd4053800200cc28985bf03f235b4024869700a636a40038df712cd01a66fd896680a700046b68513006616fc0fc852500921a5c029878f00921a5c82e405380a6000402486971ada144c106896680a7000402486970a2635b401985bf000e16f40f389f711ae07e402988ef0592149407c40539b521f4c2f58401140900ce00380010a2600cc60785e900a601a40708f2680d300046b680490d2e00cc320851300a61cc400388451bed014e00080490d2e35b428980330bbe190402980071bee01644a640538726022a019c00100921a5c2898d6d006608a4029839300d2022e63e808280d300046b685eb00cf029434440538002012434b8033045223bc029868b05920b4446b88a100ce24aa029c0530002012434b803311de01a46b6807312cd014e00080490d2e00cc4778069045235b436d86e10c6e1bb402940838db618ac3704073993a18ac6fd40698002012434b82290a2635b41c180539b0a2462019c5e50bc6000402486970066014c45e8cab1805014e00080490d2e144c6b68857123233fc4af40338002043a017c7050f91001e00080490d2e144c6b681fb137621d4215800710c22704664802f10ee38bc0348966805f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4202ac05519a50aa6253801b11d2166c20642a78de62c642af4299811a16045e84293811a3cc45e8897f05862c0c23685850f121e2c3ba87a709121acc29b809302861124731801b16a6102414986f104e6202c6584293811a2f4400d897f058626a4149817f11d103267318f311036124c34485871d9627442988cfb08922f4404680bd0586124c06484930a62024c70982a7059212fc14c42a79c26024c4eb829989121e543d48c950a6e132c0244293803608cc04840c9803605fc2d081bd0a6233ec22480f1046600fc217844f000a0a4c0a7878b01921e9c3e88c9500910a4e2988cfb000a119c0a7842f019201d43e8846f099a0122146c28305b2002a13cc2db113509de2d0801b071d099e0ad8eb8826b04d41604265839e075c01f426382a61e4212ec6f50d822c642a2854108fe09c42228b0107bd096e37a81e302a61e0a124c45903b6156a10ac21504ca220a122c6f306861b0458c82711a9219d459685cf0a9e08e67348004846b0d8c35a423382aa0b1a114c5950c422e22111c79117f5062e119818a83cb0df418a8ce11d0e0f6c5a7901e8013002403f413780aa079409b421d81d60c5a10cc6f11e8508263748ac081ab234410588cd0412235410988c30dd2187408788c5118e05ec2cb846101aa0abc335867311ae25fc46085c704a6147a104c209119e0864468810f0d02232410e8c6280e740bc039421d8b2a26444bf4219821e22945e9882c841308244c7420b821e02f4298820e8413043c06041df89a221a2087c20b106e0d4c34488d10b0a317446986a10416043c10488cd118e2344344858520fa1a340468bd100361a0446482c3037a02540bf80f111820d4c3a681df1186006c1c6869107ce084659a800483bf0a0426681de8413082c104820f906e1a32104c209118e1bac08782c3011a2f44139801b0b46293c26c8cf91a9a088c1ed4209918e1674087820b041220dc346808d17a2083c139862506b9083e2ce86eb021e0b0c5e8827316ae293c5b585f11a9a051a104c8c70b3a1bac105861d0d02031c4648d4d18c6082436f410f8416083c46a80a50d121a342c282090416083c08788d4841f029434485850b1a2344106c9911149082e39888d0841302f431b82c30dd608240468bd104e605d42e04209871227b2100c2e70df107d605284970b02223a0abc15703ae155a0d7c7e5141d060e2c88182804b1a7c01240d581aa06ba0f9c4af0a11002625780088093131c02441ef898201220f4c4c3009103b6076804883cf13d402440df81be0122072c0e5009103ae075804883c7148402441db8a3a01220ebc4eb0091074e2748048839f139c02441cb89ca01220e4c4170091071620880488387105402441bf8d4e000453541b58d2a083a0c1c5df0305013e252804e80470f3401141b38d3616a20d7c6e90b9506b634b8aac8033166c00c41ab8d4e16220d4c32b0559065e1c486dc832b12940ca417d8dea2e020b7c301107505b62cb8b1282d30bb4397415f8d2e06fa09bc83102f904ce34e836e825f1bb413b411d96ea04ba08dc6f3140102462d0809081d3166c07440ef870a34da04ac0ef012900461098010822f2c0409940a9894a02a208ac59703a504462cd882e821f1bac526410b858a33da083c6eb066d04161728f38820300c453040fb8de60c4a077c59b01dd03ce250852a81e316847cb40e385e20a9a070c5a30b4d036e0fd81e681ab1b8c0f440c38036129c1f280c281971e4440e40c38342006c06540bd97a625fc16180c105ae0b6c4478913017a242404fc01b0b36027a05ec97f17a6030416b8913103a02f43c840c197a625fc16188c505be222406180c1118e006c7c580cb8b360eb404f8ff5084d030e5e9897f03423e2a060cf8b12fe0b5c16f8889013a2f4c16183ac817f132402440bd97a625fc16182d705b6223c04e83ad1225029e03e8b52813f06842d7821d104a2c9a041c5a30b4e1ba4088406d8d3e1b2a02eced9103100f600088ef1d521aa201cc68d006723a4168889a800700cc01e803900ba01b400180bf000201244b38977126a253c28787070f4e14e434683af151901b602e80330072029451f8faa80bb185c0198c03175a3b92029cceb169623ea01cc039007b178437180330c2e0da437f4039807a2164019803d00a6253c01e805311fe014c001804912ce143c0298033014a185c37580390002000c02484cf00ba1a243d385851b2e14dc1398dbc80bb1e6425a89f913c20c0c3cd40538dd600cc30b81b30e6a1e941a5403d807a244c30b8b84807b019c019c0390c2e00cc3748b6900a600f44fd86e9158223a448982cd025a1a8c492405396d21ba4109841c807b084c5b486e900660e7c02989130c2e1ba401e850d0db100f63748b6900660e7c02988e9059a23fc4b3800300920a0400083630a621e6c33c8a950d4a0d5c07d877b0ee21f9426a84d30079014e57b813f185901362d18acc807b0c8c1d9820b01e500e601e86e9020200f437486170bbe00e470084590b7a000c22f8418807b185c2ef85bd014a00f443a8859009a1a0c02986e1088202645fd805d032d014e0528393032d013630b85df007a057c2de8001014a000c02486810d0602fc17d850d08820d2c5bf84b3063e1e743cf878d0fde1ab47cf403d8d0200f4052803903c6185c00186830cf6) (ReplayFast.packedGroup 6 0x23442cd8e6283c31a0403e417f80fa1a0400c82c9011a2f444bf907d1cc623440bec01b094a04540744113849a010203ec01905923cc403e811311ae2c0c0bac019059219ec83e41678de6074c360411380320b2408988cd00fa057e046897f02b62f4400c82c91e620b0c73184a716062344078907c8227006416480d511b21a4c79884d71f9a1ab203ecf3117a2006416480d511b200dc046897f058609cc03e8149119a126409380010226235a093c72300b501f67988019059225fc03e88cd0932049c46b89eb156225fc3788bd104e6288c73141279e620064164807d119a12645e880d511b225fc13980370d26044e26b86ad0fca1fbc4f187ad0d1216141f580f58d8e41b429b407d8532398a01bc08d17a225fc161807d006e09cc0538e6281a309cc50586f101a1029e00d85a319f208940f0402782b61bcc35e80268123056c05385fe806f01f4765801912fe2f4416182c91036398c01b88d10552006c0ad84a70f42334c693813d012200c47d68fbc8123166c2ac85570046116c7d68608806f398c03e801905922f4440d897f012200dc07a88cd02b6129c053c6f3014e180c21882a681eb006416480d511b201f4765853101ea0fac3db40f58ff22bd455140919cc62f4400c82c900fa41f44bf82c30bde17b40548f3101222b6446640918e461d4a03ecbd100320b2404888d112fe0234607807d0586398c2ca801b037a05fc0028d43046503c600d8b8d0f0e05fc1eb409181222f4400c82c901aa023403e897f184e23440748e62812302443408f30812300641648bd101aa2364046807d0b8e25fc16180910bd2303c2f3815511ae398c00d85a1091e03c41b182a506e2049c4618d9d06ca087400240f18036035446c86c9083e132c26b88cd094e1e846698e13027a07a2048c0190592035446c85c7006e1d7c5e88e630b420242064c5f502aa0d04226409180320b245e880d511b20dc4461808d00fa25fc1618091003609cc2fa80e906ba05541a08364812325fc5e8808d01e2006c00c82c901aa236415280371036275446684a7133219ec302407d80fa0242053c26d044e3d7203ec07d00310246731809101ea032440d801905a20b2404681131d4a171c4bf83a917a202a47988499014e179c00088d709ae33b43f287ef13c61eb41bb83791556275c29c40a7822602344bf809117a202a4798801b02aa032440d801905923a94161803711a205fc4ea8093014d024600c82c9011a2f444bf88d10b2a398c00d80f101222cd401f41138d020b0c4bf8bd100320b24466808d02b6044c01b8c0f1cc6006c2d08455094e2e345e48b7282273cc400c82c912fe233433d88d7011a3a94064881b0b5a3fac089815f007e3fdc2288a691cc5057e0468bd112fe03c473141138a1a076c2688b6481a30d5428040c98b8e00645e8859f0be217d42f9807d01922f444bf827300320b0c04682c902fa2332064c00117a225fc1398019011a0b2446b897f02aa3a9402c805700320b0c4eb80c90fee27e457c86ab19da132c18f8f3108720f641d3815f01c9032650a8a3d06c6230c6ce83d880fb0b2406a40198032398a03cc1c903b607ba025c6f513d60d541a18a0b104e117c7328dcd130a0c1a013c0d1107e156200cc07d011a009c25f80a500320c7c089881b11ca012c75288c105b625fc1d486811e6219ec00088ef07ee2a145728ae117fe01e43078a52807b132c0f7401992fe023400c8155029e2f4400d82c3042201f200cc8e9007a044c025808d004e23945e8801b12fe0b0c2cd807d01e202440bf8681007e2cd433d80c90dee00641ee407d811a009c052811300aa206a01ec1131036023401388e517a225fc0548f31093200f402acc1b1d9500f6046897f17a2006c16185a106ca00f4474808d12fe2f440548f310226206c01388e500963a9400d82c302fe01f411980550126350c4ea8005006e370c08cc1c90b7900f60468bd100360b0c2e388e902fe023401388e512fe2f440548f310932006c25f807d046601540498e13091204643c981e713f200f2089c08d004e2f4400d88c112fe0b0c13985a303c205d40b385f50aea044c280865f0811044e046802717a205d434088c1058625fc0b385f10b8e00f43f587950bea0554052811316a6024c25f848882cf1a04078824d0b4607b400d827303c2059c05288e516ae19bc378844908ae117447783f701d200fc7df815507b20d0446d84bf15bd05d64bf8bd1011a093416185a3003609cc0ba8cf8849b07b42d18273049a0d7430f80e882eb006c2d1905b08ae03a447441478b4609cc02c84570fd20d72025c08d17a2006c4bf82c3052609cc2d181ed0dd605d452781e1172a2dac0258167199e051c2f88ffc8527023401380a5011a25fc1498155029e206c5e8801b0586306c765821181e21684048803f11d206f41084293804e239414982ad1e622b6433d89a8855b19f4149c353004e015440d82930d023b2c154c0a518350a4e472835311de133c0008075103623045e88f310fa212642378c1b0f1a3b2c3f587f30d5a23a446d831f012a0c5a02ac02711ca23045e882c3171a2d4c24584a501263cc425f84cd110a0a4c3c9800111de1e2c4fc874308dd009e0138bd1107223a2013cbd112fe129c15484550586056c02a800511d2066c013405580360152154c08d0552)) (q (ReplayFast.packedGroup 6 0xa1c4a78935099a24942d18a2313d6016c1b18bff13e90a1e3618dcf124a057407782eb04e61bc42d18a2315f627ac068805b07c62c043f38b2f14a202fa020c02702ba0bac13986f10082186c1c38fa107c1010614385e102ba09cc37886710082303463c430781f62492025c15b009611f20ddc69d0a2e06ea097c8e9025e226a0f2c15d06860792143c15d0bc209cc37882eb01de09a430d800508b20fd2134c153070e0f82097c07704fa0aaa06fc15d0686208c1ef40b182ba054c0e981e9060e037c505409182ba1bc430a85e11699009e33f867b004e057406a8091051a09a4058812f0cfa3ae427b416982d224d45ac889a84d3057401380b10e6219f46c683108177128420740b1804e0354048828d014a13da048c15d004e024405d8269016102ee0ae86e705d60c3a048c0270cfa0a1c05d831d01220c4218ec62d02b90a1e00c802702ba1cc407c40c58a6e14e4143802b1555009e33d8027018a0c660f58066818b03144b28319018a0c7219bcb0114f5031633f80c4844b05741be8ca4818b0c64013815d068a0d1c19b88fd064a256417681a100ce16141ff801b044a031219bc0a512b2003419b434b9b462bfc67043478b0e009c03343458cfa0d1444c88cf18ae24ca1a2c0270cfa124460d431982ba0c641a68345063205741a3834a869b0d2c04d89288697009c1a4c01901f10d1e04d8922868b057418c8027131e006404d867d00b90cfe266812a866f07ac34443318d121f84346880713510c6633f80270cfa124418640559c962032013c67b004e0c6433e833702ba19f42458eb902b631dc02a86bd06610cde18c815d0de63ae4176867f14c63aea19acf2d00150cc60ae82eb0de615642af845b087a2c043a94027804e07ac18c815d0cfa31dc75c809b1ca1009e01383188627057437988230692329458c8312804f057433e848b18ee3ae400d805505ee009a048c48b02ba31dc0488eb881e30bdc078432380ee30f456143198cf60c62189c3130dc90c464bd831086330c6483d40918122015218cc3190cfe1a341918c1b119e0a34195c05110310c8e46a828d063b014449443198cfe0c32189c15d06860e04360831701ba17ba188c0190d1d0c3600c868c861716044924309903208ce1198688860b133456985110d3a04cc35b802f0d8d0b7e18282cd05bd0c16470849911c90b9e166898a85bf242c24c890e82bb057405282de8593373c4b4423184623dba0aec67b0592057216bc93319fe22ba164c67f058a19fc33e890b017a24cc67f868d115e0b9c63b40e58592074c50586bf01ca091c16b81e8815b246c49e80ad11e10c0e7a081e885f71a34173c5811d710b260e982c781d6078c0f442b398ee1a32125c2cd11e1057633d82b30cfa092c33e815d12662c0c5378c6312f60b240f5415d8cfa0b1c4bd815c858f33fc1638b491606361417342c78e2a07ac2c382c685cf22bc449809f11c1040e19889e502050b7e33f82bc858f0b1c63142d783b60012165cb0311910b261668899013e26a2163c9170586053416f80c3113d092e023824a858b123c15ec0bd0d190aee0f18004857336e46db813b074500be0178612856f02f434542b38cf619f4158c3ff1a390786488895b12c225740f088e685230d9c190827f052228343aa825313c6200c33742ad920630f44b542a7921e28cc47242a583860124046c08d01d6186a14cc51708e9027e177809e85030a044c7829385f21a32140c8d5113e211c53c407b8e5201ea126c61b0b7908ce0f5811112f508960d38b86843b25cc1b389028423012460281e883cf3b4478b41e186d6207a0eec89105be24220bfc91b05ba22fa0bec1990579057e0af890882eb0f1416684be82bf0b3446f414782b6128c262413d878226744ba4127834e0af208cc305096903ce67483fe81cf070c2e1408d81ca2ecc0764085946216f2025c04b0d69008e25280a90b36006c0ad802280ab1bcc079882713d2116c4f5404f991e21d42de81c90386208c0028d9d01cd006600c8e62806f18a408c402d8a1a07ba00cc019059202144618bd113a2013c18f808d12fe0b0c00d859b005a23340ad84a70f4203c40a38cd31c260c6440081dd0336350a016c97f17a2023401b89d101d2206c249802d1e621a0402a402d80320b24046849312fe035446c812711ae000405583a90059021600c82c901aa236409388d700020234055897f07520214798848f027a2334016c4d7005904f609e808502bd051e00d84a71a4e334a078c15b094e03c209ecbd113a200dc046897f1cc603a60748057028d02165e889d1011a25fc042817d1cc5021600c82810592035446c8371024e235c0008037010a23340ba8b0f10e2182c613850d027a1dcc3b781cb03d20c2c2df41758ff204f656a808d00320b2404288cd094625fc0ad828117a2035446c837113a20b0c731801b0f42334c049813d0562064c42e408597a2006416481b10a621a0483e80850d11049e4bf8bd1009e0c7c00c82c9058605d409388d482eb19f431e8019059225fc5e8808d006e013c18f80f3119a3cc40ba8ad881e71bcc7ae86c104da2c6203ec5bd1e36070c01f404f809e05fc033404f83ce078403e8bd100320b24046897f0586056c25188d11cc6006c05480238f42334c09e813b01e600fc02780231f59079e00c82c917a2) (q (ReplayFast.packedGroup 6 0x5dc11780f70056061c0a5417782ee15b20d9c00111561f140d18517143e1adc30940f780021d44389822f09aa03dc28b84b4834704cc0d9884d06da2c3a0cbc135099613ec57c82710fca085c5954193802238ba0c6c181008a1a2c2c28c0303d506060088cc30d1505ae37a8597026a118461d84fa8177165c23080ba8273233c4c7813911aa231c1078ae90b0222220b4cb9704c6154a09cc139119d059e23085970671057630a84610b2e0ce42df4139980e229209ac59709421ff4649801d0f220454595826b000904be23085970cd5046e5bc863481d30064028828c814f017c05380e88227166430e86eb04e62964339843d0db103ee00084d705120a143868776809f185402740a784e60bdc05340e58022035480a827f000e23f206ec01112cd036e13e87fd099603460008ad0816300043cd40918dd218740018597094e118412086730cd614941108a5b0aa901de17780130185016e008892a80970044343404380220004488895f008a2672020c6f504e60bac13480ca804f03ac12d8c6b04c9004e2cb86f504e60684175826905a9000600080118cf619fc33e802702ba010437980110026016c02580431aee22ba021c15d00821bcc009804b00b6010c6bb8932809700442c281811b2d010e009815d0082012c2f08b690de60044021404b82ba178410c83131632186424a40439752122c0218827163209c435c83e307be39fc02583a705fa30447a38c7680970574379825d0aba116458040438bc2057437986c10c1a117c258855502a6152c1e781d10009004e02080110026012c05880770086002c34740778b0a2a9c6cb40438082004c02d80b10096074c0ae86f3008601dc0b383f1141605641248959000a09ac68d83de80ef0104058801102ba1afc34785851b2e1e446a4405b8022057414683c88097074c0ae80911d71010e02080e511e60ee40e9815d0de6036c13f8c1f0b8e18345d4845f0916099c2af4013808200440ae801300b60a3403b8043117e012c45740778022004c02d828d00820574499896100971cc4247804a80870044009805b051a01040ae8077008625bc39884730095010e13e86a1008501de008805b051a01040ec815d127a2dd4470405b81aa2362009c15d00821bcc00886c30d3a016c00988a5115e09f445684610e42221c0ad87fd094e01dc41384ff163211fc505827103e218ec6e683de8027016c15080190082004406888cf1266004c47e80fb091e037402540fb808205741a182a100321bcc00882fd11323a1c24e804b01be031c49140df904600140a983dc802701041b88959002603764918077894e01da009c15d00821bcc0088899159e1c44230801281a3016c2c582a10022394203bc15d02b61bcc3fe84610b2e12ec58c83f11875016e020801102ba016c0ad8077114e0bb408d87fd115901de020815d00b6056c03b88e705da046c3fe892280ef01040ae805b02b6004406882c3051a01da068c04102ba056c5d4848f11c20bb408d80918ffa31da03bc11b0ffa231a02dc69d008200440ae833500b6229c45288af110e127403b82ab0ad6201411288b7012216143888245202e031c50580dd000902460088acf110d016e008833501a2010402d869d0122222444c888d04fe010a048c04100b60244467893311fa127419140db82ba0f2402040d192b624dc06d889c80b7004419a80d100b62262068c011066a034447388e101b7162c56740d180220cd40ae86f306fa201411280911266248c2308acf0b0a365c13d824516ee01ac1d0409180220cd402dceb91751010633f80408097365c3474041814a0c3433f867b02ba009c378804100960d0c1be8805044a0794176806b0fce0b0473483df02d609c40ff404b82ba009c378801100960e246f4867d077603544fd86231b2e05a2025c0a500220c9447e89d9118501060ae8027002219f400185e100820d0c1be8805044a086459c80db021a31e4332861b102204d2020c011064a230c47b828d18c50046013815d002203ec020892d0e622492008c67f004e0574378805b0022249409c81a3031a2722008c0270082012c048815d00b600441dc80d50cfa029413986f10b46288c52789eb01a2037c65c81391822001206fc12f126903460ae86f101a2044a02dc0a50096009c020805b01220574378895711e225bc46c850f04fa1a84392879715960344089892c8123000c32d405b809601040ae802704e61bc41a9867f1c7e19f446c893d00b6024474880df050e25a2048c8f104fa009c0ae83b9055601dc4518969125a0344074405b804e1efc2d2404b8082009c0ae827305d60b240ae86f109020e245b381968083009c0ae86c30082024407d804b00b619f4256892502ba09cc378859913a6091406f86bd0a7503960ae834301ca059a02dc67f0622145c02d83b9004e057404880fb0d8601040258e9904e61bc433382bf0b3206ec0c9857f05aa182c1f881531a5a32bc1b1845f13d60f7a0ddc66700323a640dd879b060e40d2188c0270d860104048804b02ba03ec13986f103a619f425689250b32274c29d80050163078c058404b82ba1bc402543078ec2338c46f42878c3e37f206fc15d0686037c4118b8300090246020867f0691016e020867f0032009c0488f90808305740138dcf060e009c6e780410cfa057417582730de2) (ReplayFast.packedGroup 6 0x12da059c01106bd01ee008860680d30004354406580021aaa026c0111179010e00889048057176c43f402981f200540348015124a1a340148461091601341f94029802a04b2011c4a10b2e118409a816b09f6089c11086730f22054c3a7401581f200540118627170a1a2a011c0010056005406a80e500ca257401480231866010a032c68d1246024417c402b931e03e4015801501aa1a2c2c2806500f6317400880010166001c39888ed200a245a059c903055a06ba03dcc5d0089019600a802b00ca000c10986e9008a0abc333807b014f1fac000871c80f7000420286ab020e3312032c0f9002a1a2c0f587110e6205ea015c011002a25c40158bbb0d1900d630e86eb169900ae008868d092e24ac04888a0802b0054015898f12c100ae00a9089006a019405380150272012c05980cb0d160a7403d88fd168e02ec3fb802a80f7012c0e5807a8177005431e868b053a032c01a806502722d1c3468a0f0ef60be43f58023013e1d6448880bb135100ae14e81cb0b8e18fc01580511725032e4c78014816700d400a863d0272263c05987f713f2008c02140b3802a00d44c7868b053a005431e82810046027c0f040a996022a02053c0f9002a263c4918015006a01944c780a70002244400a863d0272145c140809f11ce2e6c2d5836b0ffe1d643878178814f005401a863d004501960088015131e257a01ac015005311e4345401581f200a4496802912e600542c08ae9114500560258015039600a44b08973027222fc09a82d3123500a601a80290d5e254a014c029005f0ffc345402b858e00dc5984029809600540e58029122e00ac09c80650b5a00bc03dc2c7028100be008800112e2240c10e8b4701fa2a3c3bd8a3b046200ba032c011000225c409c8029122e0ccc0158e8f0d1a1fac3f2884715aa278c04f8c69090e063a01ac02b0052005403280f90b32012c0e58035058e2a9a01ac5310b32012c09c8cc500f6300c00080450d561a343f287f113c61c3c47a89090e56249c01a8ded151e375c30880b300dd01ee2cc85810942118403d83cb014e14340f181db1ffe00142e38da70089029e0e583030aad01ee25084610396068406581e3134e155a032c02902720194008905c80cb0044015892b0022160457488a0805700440008029002a04e4025806512be257445a891100f6267434687eb0fe21d64387868b0b0a1c4405380bb11ce02940e5802b01521854362815d018e34bc0d38b7b0906265c00240bb86d605e2054c1cb015200aa053c91111fa3ba47b781b9153901ee008895f00f61bec053407b8022257c02285c7116a057449c406580ca00a400a807b01f1029e2e380450c2a16fc2de80a70b2e30347ba840a814f16fc091866d047a09d203dc1390096060403d868b0b161c4445580a70666229c346836b146a2ada053c1cb0b2e00ac2ee80a70153084407580ed0f2210b2053c001198a1aac3f28c210b623be203dc5c7008a18542df81670f5500ae2cb84a10176121400e8abf010100a600a802b01f200a4011c68b0502161401183fe805300a402581710002072c0b486f50d1a3a640c386b517ce1f941b18a028053004402581cb0051013e2e3804f008900ae07c801500ca012c0e581350f55005609c80150056258403d80f912221a3417c8923002225744af80770212239a03dc0150056257449180a7052500ae0088001002a04e401589730f7e373c478827d01f201ec48d8c33027901ee09c8dcf11e209f4008800112ea1efc022804b125a05a42658d1280571a3405280a90d1a1a2c00a813900560ffc0008917108e145c04f852711d900ae054868d00f6005409c802b12123a6428b833301ee3ffc1b1836b11be0bbc59340f7808a154408488de8057000429880a90d1a01ec00a81b1027211840fa80ff133a1fac3f28af513c605dc01580f70aa2063207bc0010a2e125c0e68077113900ae000899d0fca278c09983330fe21c3c3c087ed0f82068c39e875101ee08bc015814b0f7616d40598611006a097c0c58a3681ff000403d81390d16161405480150d1a07d4199804b08d2171c02285cd0bb617642b185510e92094c0c687e50ef21d5407f83b7052e1c5c0598294831b278c099877306d60db4017865681531a3403d8015014a1a343458585031a0ffc140802380960bdc05487a10036008c0de809d032a00120c6c04b02e2061c3f289e3031a3a6411a8772831b1bd4139855302c205a4305879100622c3c0a98aec830f000437a86a90d56132c18f816908fa3a620b8c5990b8e011430a8d3480f7004400a89710d1a24ac5dd8011092e1604450402992e205a44954015802204e4025818712be258445a8015031a39f434680a50022257c4888b370fd61f944f181330fe21c3c3c0875908d214c428b8a8b0052064c26981ac805300a40b88259052e0edc03d814a83270044488895f0a2e064c26a84208327000428b86b702663fe20c6c95d0d16161438880f90022065c4af4015802200044ae895f0096171c02285ad0d161614388851701f205ac2308911031a00542118abd037d06363a48911116a081c0b882750522323c47e40158002145c00a80ff09aa289a0c3c18717721a2a0c3c139009606340c9868b0b0a07ac2c5871101f214c40cb88ab06662cdc3f587e50fe22bd44f187810e1e04cc0d9873d0ea2)))) (q (q (ReplayFast.packedGroup 6 0x8c4161801911a20a3416d889b02b600c44b486ed0bd60e2453680c5033a382413685251582046c0594031804e08c400c88d1051a0b6c44d803100c62492018c02704620064468828d05b6226c16180310042012c4bd89590ba602d4036892506fa128c0ad88d100421e84436808913f206d40328963063e2ce4040406d86fa0a841d481cb00da32f403c406d83960b1c18085d312c63b440da87cd0fee192403681e7031a146c1bd40b5806225642e988d1004225ec47f80b50f6103162f5800680f30b1c03c80048113145c3fb820707ad01b60e581b902ce01e43058c7d0009010628d837500d9009e468802704f2009c415868c804f009c78780f8806300844b24027804e253c00c868d003200a424c8568804f0bdc013810f07122acc15a80dd014a008483d8925129e09dc1288934804f23444a780dd0062009c07c802115fa0a8449280a5060200841d482770142135c07d89651c6e05e45428197039a326c1bd828f02420792018c02700422bf415080ab124a09dc4a788ff168e1e4c3fb8515032e0dcc399811e804f0984010c027017a03540628027003201040058f2d004e006406280d500821bd416180d902b6012c50380230946051c01080d307ca02243c88005007e116413883270abe00c40a440d5804e02f406280270032017c14688cd0416009c062801900be0a3419a82c3064a03261a588c2818b009c7c580c9018a009c5ba80188193009c7c580c5004e006416186eb061d031646880c5004e0b6c14680bd11361bd4139802700321ad423e815b1602193c22c859f0096128c0f8855f006239e2062c8d1004e0b6c44d892512d20374013828d0032038405e81ed0332035408186810b3e09cc05282c3018a0df405080c901da1c1c3d387f701b6253a062c02705b602f41d480a50c7a253c49a8e3711fe068407d8179039a0312081c96901ba16b4340856105b218f44a789351c6e03ec56c81790b1e2a6c0e687b90f8a184a06dc50f099e03d206ac027051a0b6c05e80190096249444d85a30a79034619684d51d5d03165a387f70f4e2fd409080c4804f009c01484db046102b630e86e902f6118404a8241158101be2678930804f085c0378027015a009c0378217044a318c058c8c912160424470402781622364013821700de23c449e80d504fa0342058c217082601bc0138217046208740588123037603dc09980db00b502c6346815b0dea122c63b872d0f863d1c265850d091e232413e80b10fee287c305812f0b8e06b2068c48f09a20342037c2310052040c037811719d20bfc2c88abf154e0e4441a411780de040c118821700520874674811718ee2f5208bc59119d211840c18aa7013a0e441d0869080df085c037841280ef33a4014406f842e0acc055821702060d441188027043a00a423080770306045c10b802904621644013821d0a620a641128cc500dd045e3fb89f9022e04dc0dd8bd4826f1344644411784322322081c029046208d406cc22300ae045a05bc005033e0b52021c9db02cd009e0148231043a010c06c8223016e03ac0f180570052009c23082c7039e075c13285f5017e040c0ae841a8207164413781850e921f3c2bb40fd833e3fca06cc0270b221a0411181e301d6036416380bf03ae28bc2fa85770366300c09b40d982a203ac0f180570b22118425381570aae17d40e7826518d60e4406c8749083602fa06cc21f0429009e340810301b20e0401340d98dea16443c880d902b203f2081c6f502b6036416381cf0aca099206cc6f50b221e4406c80fd8bea19ac336845f15ad036637a81d70682092411c4043805214a40148d5b04620874014863d045e071c0968043032a0c8407e871b151e074413f80d91ede0ecc428873d02062ba407f41038a6202ac340814b01ee06ec08141c7843a08c41178029198a071c11ac0a30051071e0e382298d020aca0e3c0ab0b2214c42308681094e01bc2ef803702ba1d24114826f000a09940f186d680df071c5a3877b0fee1a34023847306ce3dbc1d98a8f0c22094c037860b19a237b2117c029045e016c37a859108c2031c13d800502a6078c2ad81d704ca17d461d422f8052085c11a822f056508d65a388f28463085c7c7422f8dea11843fb868d1d723d1c3fe850d03ae09940b385f50c160c9a113c6f504922c041f0422598c603da10ec2171315086607b8b4711ed085e340802881db03b47f2421180b2186442a420f86fa0c52054c1cb00f202a208cc51900d90006000811882c700040b140f5800203d2041c001054d0046008808280e7004403941df8002077a0f9c01103e5001e0088006840f000414d40d9800203620b2c01102c907d6000853281fb000407e41e580022b820f0c001091907660008256832300440c841d380022c720e8c0011475073600086b6837b004414541bb802220520dcc0011c5106ce0088e1c8363004461a41af8022342a0d1c0111d0106860088e34832f00041de4195802220ca0c9c0111985063e0008d12831b00042fe4121800204820c5c0010bad061e000899c83030044636417980022f720bbc001152905ae0008b2282d30004519416780021b1a0a0c0010d9504f600886f6826b004437d4133802223ba096c0111231048e00888d681ff004445040f7802224ea072c01112a9035600889748197004428540bb8002) (ReplayFast.packedGroup 6 0x13417080fe808f1cb41668046816b04b4166813280c3092c48d4015802a01840098ec9116d02ce2478047015b0b744574061802a004c018830b00c102a609682dd009901ae45588b3075622ba030c0dd002a00844b4894f126a010e1d58912806341ac489401581ba002c009801500d6005401880428097008475c8688806324940188061002a25a43fe84cb0082056c37a8a470a1a004c0d684cb0dea0b0c0ad85c70322012c21480a907ba0e1c12640a9863e2b9430585bc8097002c342822d15d607cc5808087134a21f414f403180160054009806b0026005416180610062010e02080211d7201ea01dc8b505c22262018c00b09de1bd40ad8a07005a156c0e78265045a09c4358402d83b60aea00ac013002a00cc00580150061009e005822d1c663d8c732824f04a900560308015015225a4005868304e6009c0108eb90d1216144928b2b0c1624d428b8042802b01844b4800b00260b0c3418273004e008449286f50aa60584305802d09960054080402d8016154c305816101661bd401d842b005a22e458081db015900b618f8b610fca278c01681668077002c01d8e330096076c58040b3801609cc0ad876d044e073c11640b1917e0b8445140af91c20b4444940ad8076012c0e281ee8097002c02580e280d700c45df406180c201ac018800a80d700cc009406180c2010404c406192d2006403580a9014a0ea4009894f0a1e133c010833b11361e343ca880f015e0182035c04100d60266052807b9b2e1a22035c94f12d2249400586830152004c161802100d601ec05a87eb0f1a196449a407b8b4609cc2f18099016501ae00585a30d0602a400982c3004223fc2558273014a08b405880b50fca1fbc4f187ad00d60d6c367844908ae2c0405683d880d70084139806b099606bc065810d00f602fc28680f4816b0114676893480d7002c02481ef00d6143452540b1804202c40e480b3801603bc0be8765020902c6005817d016201240f7806b14ea0412058c0ef035e032c08681fd017e191c2e240ad828604a2054c00b00e22492051c8e505a2225a04ec8b305c2225a04cc4570c3219ba009c0130042089204ac7310225004e009809180420aca037c4d100dd021630a80848027002c3418021002600de346868b091e1c52014c00b05ca00dc580810504563bbc0d387648027002c014859701f21184009809500061874374817b015a09040978673022202442928209044205141ce813114b61e0a04ac00b00260254010809d0132171c341868d008e1cb405380a319d61fac56a84871101028e02380a71a4239ea04cc021082600a407c8013013a05740108095079611842cb84a7008202641e580450d1a011c39680a3014e132c345851f1772094c56286c881330264588868b0fca357c5dc40a38052011c39680a30aae05443c8866f04a6147c053c48f11ed028e0f181db0f22001411f866e813b008417d80f8812b008404a8412813306f426882d6812b002c01480f90b2e129c174808f954e2afc0a8809d00fe0332045c2010015004e00580130136008420940898b2e1e443da8b2b030209ac138803f000a10d459a40238016154c1318f62802703e401486f50026008c044405380a62d2c487408982da104a040c00b0bba05b4255859703c2011426580631322007408a810500d602640f44017802e041203bc8a3112e28f444540738016026c038812480db0e241e18a2080c30cbc49a403b80161bd4172803b02b2075c57582491601012e04781e880831a0c005403181362492014c0211f1d009e00584ef0dea0b9413485c7008a186c33840218d0a002a00cc2830017002c00c80c10032356c09c40198042006407b800b0589008600580bd0052009c010804b066601dc00c8061006201042c2806d0d1a0b3c3968c77012a09f40398473014e2dba036c93d03aa23c2030c01900ee012c00580bd00da0104030877b0fee1a34396836b161e190c51b40618082006403680770096002c05e89f90eae06fc0c3818b0baa18fc040806109a202c2040c00b05790186199872d06d6042c0fa806108d6138a03bc00b017a008400c82cf004e002c05e807680db002c05e8021088d012e00580bd00521a0426f404180160ada018cb51147d009e0058f8b0461006600580bd042d00561b186c88017009c00587310061002e013800b02460054074805a802b009c00a800b0d020892005c02700da002c46c80e91259002e03680190042012c46a8081001616341658681118e233c19a800b0042235401380190586032401380310586006404485170ba616340fb808b0fee01043b9882101461fac3f28af50f0205cc000c00109aa035c05d40018e06134c000818e814700840b7806509a606a2045c02700620b0c00c80890ba6163429880210f6627e47b4816f09aa134c38187850896159c42481b70ee61f2c326408983960cdc0ed845514d102064638051004d012e0368019004200c401380e9051a0034674804b125202040548517001a248c47a85d30652090c7ff40818042068c47a840504fe029a03cc375023101b60368027002a0084045406d80da009c051801480db009c00a803101e208a2031cb4b00d213444984031804200c446a80f90032029401386890b0a1634106403181f20064013828d004203a405280f30d11009e06e80270042)) (q (ReplayFast.packedGroup 6 0x2c179833d06fa0f6c283820e802b002c00b80138026005400fc7110059005600580010026026c0b685350131004e005807100b6002c000833d05e61db4007868500e23c74490892500261efc0f0892d02561f92009c00b00020cf4038868505e61db40078925001a3c74050804f00d21f9449688df1dc2058a008c68518ed003e0058273067a27dc1c186eb077d0006009800f0022077400580130022003c0008da10a7e0444018401180161a0c005800f0002004c00883fd002a00840598308802b004c0078011004202cc05e8013001e0044010802b00020ff41618b030b0a365c55380c7073629ea008c011002a004c007815e802b004c0078011002a009c010802480330b7c34440158016004c0078011016a00041a980030b02011434280530fd61f943c6879502ee00041a98013001e05d416f84890546239454c88e08023002c342801118ee206400f80118016000400a8011022225ec344800b0d0a00040888d8c802b006400a8019003f000432a89248033002c00080a50466002c000811101ba002c00080a506a61a140378003001e1d2c3f5878d02223baa007c00b0d0600040078013003e2efc00c8b7503d6012a00cc013001e007c01d8001177e013404e803305520062019c00b06a6133c5108093000607843f587951109007e0058683001e0004009801f024a01cc795401f80160084007801f01361c447c4401f80160004052830900022a4c052807b001f010400080350026007c0078731006500d60058013003e003c755800106a6015c01080af09a2124460d880900061bac13981e10d121fac2c2878d00660cbc01a861d00ea06045b580e2803f01040058071003e0ffc016c0211a39007e005807100020254492400f80161a0c005800f00423ae40008a83023a41ea007c00b0002004c161806c80030104009800f0002007c0f5802101661a22015c0ad1215007e00586830042004c000801f001e011c014c689004f05344d4858708ed00960238688803f002c00082b900161a0c010800f1ef9000600586830042007c0078013000200ec75c8c1b0033227c17088ba8003002c00780210002026c1584001803e003c0f580210a46007c00781eb004206c4007801f03d61a2400c803f00260b0c19b80250542007c0ad80ab001e07ac01083a916a2029c01387eb0fda1f9457a8a9113c61e045ed802900f21c7c410876905c6123c49985d302e6145c0008772805331dc22a8b5109160164016855704ca00a424781eb115e24cc2e9893720263a340db89b0805318a40e48828804f00fc00982c3066e00940108c7708aa029c0078b51091601640ad8531003e07ac01480d1091e009c3fc87fb15ea2a4445789330ba62be42698ac70c9a06dc2b3402781a22f6c03c83d5104224cc0158026805300b42ab84cb03c22be42e38028807f008400f800f126a07ac5814025801e0c6400fc00f003e00840128eb900820cc2013cf6915f203442fc401f80160084007801f0d06009475c832a804b002c010868300e2003c158401f80161a0c007801f1136008449a849d20f5007e005801780e21a14158401587fe019a007c013001e005c00a83fd1b4216040af40158026005c0078061002a057c005801307fa166405a8da105861a14341801b02ea03f46ff906f02d607f43fb89f903b21d2c2e38746801f002c341800b002e004c0078bbf01361a14058400f8016005c00a801305861664139800f0dea009440b8057007e007c05c86730cea1e440138685086e054c25684b0807f002c0208171004605842a98021063e08b421b860b0f220194101825a804b002c37a82730b3201c434286b50eda08b422f8b6b1f861e4409f8b42801f00540208013002e020402d800f102e028c01080af09ae00940f08af90b8e0212012c013102e1fac3f2879513c6015403b801d85a2237a007c017002a0104040805b04e6004c161802109520224022892d001e182c3c8801d06c62b9c18f81ab0fca278c01288f4803b3c74364400f801600fc00a80410102008400982c3002e12a4044805b008a017c21b842b04e616645b580a5003a01fc04780931c26012403187eb001e2482047c00b019a033c1e9829f038215f202fc03f04e600542cc805f0102004c161801d004212a4047814f001601fc6a180cc811f166405b403f8016005402080170102004c16180210952022400e8599007e060403f80e2807f002c11682730cde118c02c8e65040a1c9c0aa89c3007d022600582730b3202145bd808702aa0d3c066902f046d020600580150082005c04d80210bba004c00b80a300ae02bc26b80a50e120782035c73f0015017e30f84530cdd015e09982d101fd0076005819b1229005e00586830026005c00a801d00ae14fc01080b3017a002c1618597094e023a02bc041001602940098017002a0074054817f0d0a01ac16e8be31221007600585991b7236dc48e813b0ed5005e00586830042005400982c30102017c05d81271d72007405e800b0bba022402b80168177008400a805f02da02c63888d1c81030054009805f010202c40b6892c8103002c341801500be004c05d8021002a017c00980c1013a00ec255801d01021c443ef40818016017c0528081022a1fac082879501262f8c59488ae8183005402f80a502da02f63888688817701340b6805a809b) (q (ReplayFast.packedGroup 5 0x365c4bd80010016041c007400b8036365c4bd82730002005c06e8021126a24942c28011008a007c01386f51656002c3058363104611142218969083e00f436440278042002424880388023006c0108d9712f6002400080110922007c01c4015801200c2009c0091121004637a8011002e0054009401f8002005c004801f0efd009600483f2803700240254013804a09cc06f815916f60842008c37f03f200b2004c0110026002402081ea80132c0c00980210012004401582ce8027008400480110082004c0138b0300260084004890b1b0a2382009c02f002600a401080090186006a017c021126a2c0c008804112f5009e013803680530104010802f001200440528029006d00be020802f00220c62017c021005e00240088041013e0172017c041014a004483d400b9172002a016cca3001500964f7800a803f0b9400540199346002a00bc33d00150056178800a80270bd40054011802200041098009000200440018007002a18740108b850025005600880030012000400380210435004e00c868a80230104008801f0022002400a801307fa1a32009c01500020044009807a802b004400a800907fa0084345848f115e162c4994015800200846c680138016165c55383910ae10046008805b0b02002c012801180220024016801302be0242008c5810022002401780150012005c05280350a2200cc0228358806718f40194035921e239438385170fee05a2019c5ad014a144434681df060a1e4c3fb87d511b900be00580110d0a02ac1508977031224d438387930fee25a43b98a1f0a2e074c11d809680230044017858100b500be005802581ca002434280f7004a02d460c402583120372008c0250022002c342800902be0aca008c5810021009600580110d0a160400dcc7700261a22008c0090022006c0108ed902be1a3200dc01100423e24009c58513222492008c0090026004400ac06101f1004600580130b460bd400d906f00121a1409a8001060225dc00b801120a603f46ff81ff11060c7c0d5868d0fd61f940ba879513c6020c0a081cd02c6074c1d5837a8023002c000808d002a000404680110636091c18b8a09074a02fc09d85bb0b7201ac03e401780160024342890b05ce238200ac1fb10c233242f180e68027002c0048685011624d42d28043129d00460058001063e332422e8001011a178c0e182a50cd602fc265860b0a1a2b92004c00b0d06000400980150022002c179833d06a627dc1c18ca310fa141c14f83d9010e053c00440118016004c00a8001002e14d404d88190016000400a85350136004200bc00b00260054000813d002e026c795802e802f) (ReplayFast.packedGroup 3 0x60004096800901fe008453780f680030104000800b0006006c0048193001a008475c81648007000c00480211d72001429f868c800b000c01080091d72007c5df868c80070104001801b07fe002c004805100423ae419840038082002c0048001000a215c1098003000e0692002c0050012008475c800f121229f4009400f800a002400580211d72022c72f40058012002c0108eb900020034002868d003a004a002c0010016003401080a1002e002475c8023000a134400781e10d1a1f9440b833f01450016000800b018e274c411800501d60062007c7bf00170104012800b002a1a32005c01b124a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h33 h35 h43 h58 h60 h64 h122 h125 h188
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1054 u69 69),Z1842,Z2801⟩,⟨⟨Z451,Z4012,Z451,Z451⟩,(R u57 Z1229 57),(R u122 Z2162 122),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2372,(R Z3316 u124 124)⟩,⟨Z876,Z1563,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨Z190,Z3932,Z190,Z190⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2839⟩,⟨⟨Z521,Z4030,Z521,Z521⟩,Z1322,Z2260,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z694 7),(R Z4105 u36 36),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,Z2412,Z3384⟩,⟨Z933,Z1583,Z2689,Z3746⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u71 Z1999 71),Z2865⟩,⟨⟨Z563,Z4048,Z563,Z563⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2323 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1510,Z2463,Z3472⟩,⟨Z980,Z1620,(R Z2750 u125 125),Z3806⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3992 u36 36),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1190,Z2054,Z2900⟩,⟨⟨Z612,Z4066,Z612,Z612⟩,(R u60 Z1395 60),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z789,Z4152,Z789,Z789⟩,Z1533,Z2541,Z3574⟩,⟨Z1003,Z1638,Z2781,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R Z1848 u99 99),Z2805⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,Z1272,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z664 70),(R Z4090 u36 36),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1451,Z2380,Z3333⟩,⟨Z892,Z1567,Z2660,Z3707⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3944,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,(R u70 Z1940 70),Z2844⟩,⟨⟨(R Z526 u107 107),Z4034,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1344 u59 59),(R (R Z2270 u107 107) u124 124),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4109 u36 36),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2424,Z3413⟩,⟨Z942,Z1587,(R Z2697 u124 124),Z3760⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3979,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),Z2011,(R Z2881 u64 64)⟩,⟨⟨Z574,Z4052,Z574,Z574⟩,(R u60 Z1379 60),(R (R Z2328 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z760,Z4138,Z760,Z760⟩,Z1516,Z2470,Z3509⟩,⟨Z985,Z1624,Z2754,Z3825⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3998,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1196,Z2117,Z2904⟩,⟨⟨Z619,(R Z4071 u51 51),Z619,Z619⟩,Z1404,Z2358,Z3298⟩,⟨⟨(R u65 Z824 65),(R Z4157 u51 51),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,(R (R Z2564 u34 34) u49 49),Z3581⟩,⟨Z1031,Z1733,Z2785,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3914,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),Z1880,Z2821⟩,⟨⟨Z472,(R Z4020 u36 36),Z472,Z472⟩,(R Z1291 u58 58),(R u43 Z2227 43),(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z674 70),Z4095,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2385,Z3341⟩,⟨Z897,Z1572,Z2674,Z3716⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3952,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2849⟩,⟨⟨Z534,Z4039,Z534,Z534⟩,(R Z1348 u59 59),Z2280,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4115,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1493,Z2435,Z3425⟩,⟨Z951,(R Z1609 u64 64),(R (R Z2721 u37 37) u49 49),Z3775⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3983,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,Z2039,Z2888⟩,⟨⟨Z578,(R Z4057 u51 51),Z578,Z578⟩,(R u60 Z1385 60),Z2335,Z3245⟩,⟨⟨Z772,Z4142,Z772,Z772⟩,Z1520,Z2477,Z3545⟩,⟨Z992,Z1628,Z2762,Z3830⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4002,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1204,(R (R (R Z2141 u34 34) u41 41) u58 58),Z2909⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2362,Z3305⟩,⟨⟨Z856,Z4163,Z856,Z856⟩,Z1547,(R u122 Z2581 122),Z3596⟩,⟨Z1037,(R Z1743 u97 97),Z2790,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R (R Z1900 u69 69) u97 97),Z2835⟩,⟨⟨Z501,Z4025,Z501,Z501⟩,(R u122 Z1308 122),(R u60 Z2235 60),(R u57 Z3112 57)⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,(R Z1478 u125 125),Z2398,Z3376⟩,⟨Z926,Z1578,Z2680,Z3733⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),Z1952,Z2857⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,(R (R Z1370 u89 89) u123 123),Z2304,Z3198⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R Z2458 u64 64),Z3443⟩,⟨Z964,Z1615,Z2736,Z3793⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3988,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,Z2045,Z2894⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4062,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,(R u60 Z1390 60),Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z781,(R Z4147 u51 51),Z781,Z781⟩,Z1529,Z2484,Z3566⟩,⟨Z999,Z1634,Z2770,Z3840⟩⟩,⟨⟨⟨Z440,Z4006,Z440,Z440⟩,Z1213,(R u122 Z2157 122),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z638 6),Z4081,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u124 124),Z2367,(R Z3312 u124 124)⟩,⟨(R (R Z868 u2 2) u17 17),Z1553,Z2627,Z3614⟩,⟨Z1045,Z1837,Z2794,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1055 u69 69),Z1843,Z2802⟩,⟨⟨Z453,Z4013,Z453,Z453⟩,Z1269,(R u122 Z2163 122),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u6 Z650 6),Z4086,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,Z2374,Z3320⟩,⟨Z882,Z1564,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3936,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2840⟩,⟨⟨(R Z522 u107 107),Z4031,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1325,Z2262,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z695 7),(R Z4106 u36 36),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,Z2416,Z3385⟩,⟨Z935,Z1584,Z2692,Z3756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3972,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u71 Z2000 71),Z2866⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1375,(R (R Z2325 u105 105) u125 125),Z3211⟩,⟨⟨Z739,(R Z4134 u51 51),Z739,Z739⟩,Z1511,Z2464,Z3488⟩,⟨Z982,Z1621,(R (R Z2751 u113 113) u125 125),Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3993,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1191,Z2059,Z2901⟩,⟨⟨Z613,Z4068,Z613,Z613⟩,Z1396,Z2351,Z3292⟩,⟨⟨Z790,(R Z4153 u51 51),Z790,Z790⟩,Z1534,Z2554,Z3575⟩,⟨Z1004,Z1639,Z2782,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3908,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u6 Z1067 6),(R Z1849 u99 99),Z2806⟩,⟨⟨Z463,Z4017,Z463,Z463⟩,Z1274,Z2223,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z667 70),Z4091,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1454,Z2381,Z3335⟩,⟨Z894,Z1569,(R u60 Z2662 60),Z3708⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3946,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2845⟩,⟨⟨Z527,Z4035,Z527,Z527⟩,(R Z1345 u59 59),(R (R Z2272 u107 107) u124 124),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4111 u36 36),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R Z2430 u107 107),Z3415⟩,⟨Z945,Z1588,(R Z2699 u124 124),Z3761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3980,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R (R Z2033 u36 36) u39 39),(R Z2884 u64 64)⟩,⟨⟨Z575,Z4054,Z575,Z575⟩,Z1381,Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,Z1517,Z2471,Z3517⟩,⟨Z986,Z1625,Z2755,Z3826⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3999,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1198,Z2130,Z2906⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1406,Z2359,Z3299⟩,⟨⟨(R u65 Z830 65),Z4158,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1541,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3589⟩,⟨Z1032,Z1736,Z2786,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3916 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),Z1881,(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R Z1292 u58 58),(R u60 (R u43 Z2229 43) 60),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z676 70),(R Z4096 u51 51),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u43 Z2388 43),Z3372⟩,⟨Z898,Z1573,Z2676,Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3954,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2850⟩,⟨⟨Z540,Z4040,Z540,Z540⟩,Z1353,(R (R Z2297 u37 37) u41 41),(R u122 Z3195 122)⟩,⟨⟨(R u71 Z721 71),Z4116,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1494,Z2436,Z3427⟩,⟨Z952,(R Z1610 u64 64),(R Z2722 u49 49),Z3776⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3984,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,Z2040,Z2889⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,Z1386,Z2337,Z3246⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1522,Z2480,Z3546⟩,⟨Z994,Z1629,Z2764,Z3833⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R Z4003 u51 51),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1207,Z2154,Z2910⟩,⟨⟨(R Z630 u69 69),Z4077,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,Z2363,Z3306⟩,⟨⟨Z858,Z4164,Z858,Z858⟩,Z1549,Z2583,Z3602⟩,⟨Z1039,(R Z1744 u97 97),Z2791,Z3880⟩⟩⟩,⟨⟨⟨⟨Z187,Z3926,Z187,Z187⟩,(R u70 Z1093 70),(R (R Z1901 u69 69) u97 97),Z2836⟩,⟨⟨Z503,(R Z4026 u51 51),Z503,Z503⟩,Z1312,Z2236,(R u57 Z3116 57)⟩,⟨⟨Z686,Z4101,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2401 43),Z3378⟩,⟨Z928,Z1579,Z2683,Z3735⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3964,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2858⟩,⟨⟨Z558,Z4044,Z558,Z558⟩,(R (R Z1371 u89 89) u123 123),Z2306,Z3200⟩,⟨⟨(R u71 Z729 71),Z4121,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,(R Z2460 u64 64),Z3446⟩,⟨Z977,Z1617,Z2742,Z3801⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3989,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,Z2048,Z2895⟩,⟨⟨Z607,Z4063,Z607,Z607⟩,(R u60 Z1391 60),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z784,Z4148,Z784,Z784⟩,Z1530,Z2485,Z3568⟩,⟨Z1000,Z1635,Z2771,Z3841⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4007,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1214,(R u122 Z2159 122),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u6 Z642 6),Z4082,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1424 u124 124),Z2368,(R Z3313 u124 124)⟩,⟨Z872,Z1555,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3615⟩,⟨Z1048,Z1838,Z2796,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1056 u69 69),(R Z1846 u99 99),Z2803⟩,⟨⟨Z454,Z4014,Z454,Z454⟩,Z1270,(R Z2165 u105 105),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1440,Z2377,Z3328⟩,⟨Z884,Z1565,Z2647,Z3690⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3938,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u70 Z1935 70),Z2841⟩,⟨⟨(R Z524 u107 107),Z4032,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1328,Z2264,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z697 7),(R (R Z4107 u36 36) u51 51),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2418,Z3386⟩,⟨Z937,Z1585,(R Z2694 u124 124),Z3758⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3976,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2872⟩,⟨⟨Z566,Z4050,Z566,Z566⟩,Z1376,(R Z2326 u125 125),Z3231⟩,⟨⟨Z745,Z4135,Z745,Z745⟩,Z1512,Z2465,Z3491⟩,⟨Z983,Z1622,(R (R Z2752 u113 113) u125 125),Z3818⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3994,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,Z2060,Z2902⟩,⟨⟨Z616,Z4069,Z616,Z616⟩,Z1402,Z2356,Z3293⟩,⟨⟨Z791,(R Z4154 u51 51),Z791,Z791⟩,Z1535,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3578⟩,⟨(R (R Z1025 u5 5) u17 17),Z1730,Z2783,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R Z1850 u99 99),Z2808⟩,⟨⟨Z468,Z4018,Z468,Z468⟩,Z1280,(R u43 Z2224 43),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u70 Z668 70),Z4093,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,Z2382,Z3337⟩,⟨Z895,Z1570,(R u60 Z2665 60),Z3710⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3948,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2846⟩,⟨⟨Z528,(R Z4036 u36 36),Z528,Z528⟩,(R Z1346 u59 59),(R (R Z2273 u107 107) u124 124),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4112 u36 36),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R Z2433 u107 107),Z3417⟩,⟨Z947,Z1593,Z2700,Z3762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3981,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R (R Z2034 u36 36) u39 39),(R Z2885 u64 64)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R u60 Z1382 60),Z2330,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z766,Z4140,Z766,Z766⟩,Z1518,Z2473,Z3519⟩,⟨Z990,Z1626,Z2758,Z3827⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4000,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1200,(R (R (R Z2138 u34 34) u41 41) u58 58),Z2907⟩,⟨⟨Z625,Z4073,Z625,Z625⟩,Z1407,Z2360,Z3300⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4160,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3591⟩,⟨Z1034,(R Z1741 u97 97),Z2787,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1886,Z2833⟩,⟨⟨(R u43 Z484 43),Z4023,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1294 u58 58),(R u43 Z2230 43),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z677 70),Z4097,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),Z2392,Z3373⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z1575,Z2677,Z3719⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3956 u36 36),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2855⟩,⟨⟨Z550,Z4041,Z550,Z550⟩,Z1354,(R Z2299 u41 41),(R u122 Z3196 122)⟩,⟨⟨(R u71 Z723 71),(R Z4117 u51 51),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,Z2448,Z3437⟩,⟨Z958,(R Z1612 u64 64),(R (R Z2725 u37 37) u49 49),Z3778⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3985,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,Z2042,Z2890⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,Z1387,Z2339,Z3247⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,Z1523,Z2482,Z3563⟩,⟨Z995,Z1632,Z2767,Z3835⟩⟩,⟨⟨⟨Z421,(R Z4004 u51 51),Z421,Z421⟩,Z1210,(R u122 Z2155 122),Z2911⟩,⟨⟨Z633,(R Z4078 u36 36),Z633,Z633⟩,Z1415,Z2365,Z3310⟩,⟨⟨Z860,Z4167,Z860,Z860⟩,Z1550,Z2586,Z3610⟩,⟨Z1041,Z1745,Z2792,Z3881⟩⟩⟩,⟨⟨⟨⟨Z188,(R Z3928 u51 51),Z188,Z188⟩,(R u70 Z1095 70),Z1905,Z2837⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,(R u122 Z1313 122),(R u60 Z2239 60),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z688 7),(R Z4102 u36 36),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),Z2410,Z3380⟩,⟨Z929,Z1581,Z2685,Z3737⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2859⟩,⟨⟨Z559,Z4046,Z559,Z559⟩,(R (R Z1372 u89 89) u123 123),Z2311,(R u122 Z3201 122)⟩,⟨⟨(R u71 Z730 71),Z4122,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,(R Z2461 u64 64),Z3469⟩,⟨Z978,Z1618,(R (R Z2747 u113 113) u125 125),Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3990,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1184,Z2049,Z2896⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,(R u60 Z1393 60),Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z786,Z4149,Z786,Z786⟩,Z1531,Z2486,Z3569⟩,⟨Z1001,Z1636,Z2776,Z3854⟩⟩,⟨⟨⟨Z448,Z4008,Z448,Z448⟩,(R u57 Z1220 57),(R u122 Z2160 122),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u6 Z644 6),Z4083,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1425 u124 124),Z2369,Z3314⟩,⟨Z873,Z1561,(R (R Z2642 u113 113) u123 123),Z3616⟩,⟨(R Z1051 u69 69),Z1839,Z2797,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R Z1847 u99 99),Z2804⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,Z1271,(R u43 Z2177 43),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1450,Z2379,Z3331⟩,⟨Z886,Z1566,(R u60 Z2658 60),Z3696⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3942,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2843⟩,⟨⟨(R Z525 u107 107),Z4033,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1334,Z2267,Z3158⟩,⟨⟨(R u7 Z701 7),(R Z4108 u36 36),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2422,Z3390⟩,⟨Z939,Z1586,(R Z2695 u124 124),Z3759⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3978,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1150 71),(R Z2005 u99 99),(R Z2880 u64 64)⟩,⟨⟨Z567,(R Z4051 u36 36),Z567,Z567⟩,Z1378,(R (R Z2327 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z758,Z4136,Z758,Z758⟩,Z1513,Z2467,Z3498⟩,⟨Z984,Z1623,Z2753,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3997,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,Z2061,Z2903⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,Z1403,Z2357,Z3294⟩,⟨⟨(R u65 Z821 65),(R Z4156 u51 51),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,(R (R Z2563 u49 49) u58 58),Z3579⟩,⟨(R (R Z1027 u5 5) u17 17),Z1731,Z2784,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),Z1851,Z2815⟩,⟨⟨Z469,Z4019,Z469,Z469⟩,Z1281,(R u60 (R u43 Z2226 43) 60),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩,⟨⟨(R u70 Z673 70),Z4094,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u43 Z2383 43),Z3339⟩,⟨Z896,Z1571,(R (R Z2670 u36 36) u51 51),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2847⟩,⟨⟨Z530,Z4037,Z530,Z530⟩,(R Z1347 u59 59),Z2276,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z717 71),Z4114,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1492,(R Z2434 u107 107),Z3422⟩,⟨Z950,Z1599,Z2704,Z3763⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3982,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),Z2038,Z2887⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,(R u60 Z1384 60),Z2332,(R Z3237 u59 59)⟩,⟨⟨Z771,(R Z4141 u51 51),Z771,Z771⟩,Z1519,Z2476,Z3524⟩,⟨Z991,Z1627,Z2761,Z3829⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4001,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1202,(R (R Z2140 u41 41) u58 58),Z2908⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2361,Z3304⟩,⟨⟨Z845,Z4161,Z845,Z845⟩,Z1544,(R u122 Z2578 122),Z3593⟩,⟨Z1035,(R Z1742 u97 97),Z2788,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),Z1892,Z2834⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4024,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1295 u58 58),(R u60 (R u43 Z2233 43) 60),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z679 70),Z4098,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2394 43),Z3375⟩,⟨Z925,Z1576,Z2679,Z3722⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3958,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),(R u70 Z1951 70),Z2856⟩,⟨⟨Z556,(R Z4042 u51 51),Z556,Z556⟩,Z1365,(R Z2300 u37 37),(R u122 Z3197 122)⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R Z2456 u64 64),Z3441⟩,⟨Z962,(R Z1613 u64 64),Z2729,Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3986,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,Z2043,Z2893⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,(R u60 Z1388 60),Z2341,Z3257⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,Z1528,Z2483,Z3564⟩,⟨Z998,Z1633,Z2768,Z3837⟩⟩,⟨⟨⟨Z437,Z4005,Z437,Z437⟩,Z1212,Z2156,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z635 6),Z4079,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,Z2366,(R Z3311 u124 124)⟩,⟨Z863,Z1552,(R Z2590 u113 113),Z3613⟩,⟨Z1043,Z1836,Z2793,Z3882⟩⟩⟩,⟨⟨⟨⟨Z189,Z3930,Z189,Z189⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2838⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,(R Z1316 u89 89),(R u60 Z2242 60),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z691 7),(R Z4104 u36 36),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2411,Z3382⟩,⟨Z931,Z1582,Z2686,Z3739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3968 u51 51),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2860⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,(R Z1373 u123 123),Z2317,(R u122 Z3202 122)⟩,⟨⟨(R u71 Z732 71),Z4132,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2462,Z3470⟩,⟨Z979,Z1619,(R (R Z2748 u113 113) u125 125),Z3805⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3991 u36 36),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,Z2051,Z2899⟩,⟨⟨Z610,(R Z4065 u36 36),Z610,Z610⟩,(R u60 Z1394 60),Z2346,(R Z3261 u125 125)⟩,⟨⟨Z787,Z4151,Z787,Z787⟩,Z1532,Z2487,Z3572⟩,⟨Z1002,Z1637,Z2780,Z3861⟩⟩,⟨⟨⟨Z450,Z4011,Z450,Z450⟩,(R u57 Z1223 57),Z2161,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u6 Z647 6),(R Z4084 u51 51),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u124 124),Z2371,(R Z3315 u124 124)⟩,⟨Z875,Z1562,(R (R Z2643 u99 99) u113 113),Z3619⟩,⟨(R Z1053 u69 69),Z1841,Z2800,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
