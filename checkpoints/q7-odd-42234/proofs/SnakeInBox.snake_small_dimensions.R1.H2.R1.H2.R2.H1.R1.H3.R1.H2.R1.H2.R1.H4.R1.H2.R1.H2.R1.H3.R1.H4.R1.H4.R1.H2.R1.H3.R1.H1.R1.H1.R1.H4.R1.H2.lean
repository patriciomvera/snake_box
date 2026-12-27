import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072805) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 10200743941) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971885) (lf 1567320846287601692)) (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 16643981319) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 57731139018789)) (node (node (lf 118208171548823) (lf 3309875) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 1080992019110461608)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 16643981384) (lf 136901614297269) (lf 136901614297269)) (lf 48933972369477) (lf 69826572574767))) (node (node (node (lf 73733) (lf 8389615723) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 96114251527134608856825886) (lf 1826911)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 12885426193) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 57731273252903)) (node (node (lf 84628054252200188107210772) (lf 3391803) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464594523139899412) (lf 128654940913716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 130857723322570)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 48934106587207) (lf 140203907735759))) (node (node (node (lf 1122313) (lf 8523735135) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 17046683653) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 16107044881) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 1908841)) (node (node (lf 32437673615379) (lf 3162439) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (lf 7449747535) (lf 68726792429645)) (node (node (lf 1335331) (lf 3506547) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (lf 1777753) (lf 7584211053))) (node (node (node (lf 1286289) (lf 8523817073) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 589831) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 122060556402848)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 14630977560) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 57731139051561)) (node (node (lf 6241361947) (lf 3375445) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 117660629778496) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 14564368537) (lf 1085498367919587504)))) (node (node (node (node (lf 9518817198302440767492) (lf 1876149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 12080021509) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808193998979228) (lf 14832853149)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 17046683655) (lf 129205167022243) (lf 129205167022243)) (lf 97322144410151951708749891) (lf 13134550210374361710628)) (node (node (lf 118209782145171) (lf 3473717) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 14631469140) (lf 101717107875993) (lf 101717107875993)) (lf 51133264076869) (lf 69826438324303))) (node (node (node (lf 1122437) (lf 8255266875) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 15301640197) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 1576329145188204574)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 13208337187768711561254)) (node (node (lf 88520954929289) (lf 3195197) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772796951) (lf 139650057355316) (lf 31339772796951) (lf 31339772796951)) (lf 14832738507) (lf 130857655943338)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 15302606948) (lf 1531963) (lf 1531963)) (lf 12617996333166656897046) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 69826438225983) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 10200743943) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751483038) (lf 140202699579551)) (node (node (lf 46731190542357) (lf 3244315) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 3424585) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167352037526) (lf 116560715481146) (lf 101167352037526) (lf 101167352037526)) (lf 7449731143) (lf 110016824881924623227781164)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (node (lf 103366643761306) (lf 138553901154406) (lf 103366643761306) (lf 103366643761306)) (lf 66526426882121) (lf 111225344864161882050265136))) (node (node (node (lf 1417349) (lf 8389599297) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 14362001415) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3408169) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 131951596797976) (lf 106114751783081) (lf 106114751783081)) (lf 57729259970569) (lf 66527500509225)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023605) (lf 128655746220096) (lf 66524816023605) (lf 66524816023605)) (lf 12396716465226540220432) (lf 139104127590573)) (node (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 121510733373595) (lf 1085497268139327664)))) (node (node (node (node (lf 1204359) (lf 8121032761) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 12482723845) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 139103053766861)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 11274616849) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 15638241477)) (node (node (lf 7896026205551489900678) (lf 3408183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 102266661453876) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 109412288176133265261609034)) (node (node (lf 6375858207) (lf 3359079) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 12544182333624451366932) (lf 110621361578709332567638062))) (node (node (node (lf 73735) (lf 8389369917) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 15704342533) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 14967070879)) (node (node (lf 1812127763) (lf 3195157) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 1785873) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 30239992635415) (lf 116560447045686) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 68726792478821)) (node (node (lf 106113677910169) (lf 3408241) (lf 106113677910169) (lf 106113677910169)) (node (lf 32439015923739) (lf 16644784248) (lf 32439015923739) (lf 32439015923739)) (lf 122610110881943) (lf 140203773452463))) (node (node (node (lf 368657) (lf 17114710206) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 12080021511) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260913) (lf 14967087265)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 92369177608216) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 66527500755017)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 126456320278586) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 132507057873069)) (node (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 48933972287513) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 1729450434685173824) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 15301640199) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 7181492323)) (node (node (lf 47832446984211) (lf 3244331) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (lf 99135754527523827993837576) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3424599) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 1080978823360118928) (lf 9298240007367613317292)) (node (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 122060556427418) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 16711884985) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 589829) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 69823216705583) (lf 14832803997)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 12214255633) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 1062977070777794724)) (node (node (lf 31337759301653) (lf 3522871) (lf 31337759301653) (lf 31337759301653)) (node (lf 93089501971846011145191444) (lf 117659824472116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448837) (lf 131407546245323)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (node (lf 106115288604825) (lf 14631485526) (lf 106115288604825) (lf 106115288604825)) (lf 14832804037) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 16980353213) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 16643981317) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866551) (lf 17114587343)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 130857454854310)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437233557518980268054) (lf 126456051843126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 10805813401) (lf 3359091) (lf 10805813401) (lf 10805813401)) (node (lf 94905178124557991190806554) (lf 128658162139236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 122060287959190) (lf 9372026984762365821102))) (node (node (node (lf 630789) (lf 140203706269886) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 4362575905) (lf 14832836769)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 1035945575865442438) (lf 62129454227529)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 138550948364346) (lf 35737953558569) (lf 35737953558569)) (lf 16040714443) (lf 139104127639757)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 139654083887216) (lf 35738221977645) (lf 35738221977645)) (lf 16711885015) (lf 132507057856689))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 15704342535) (lf 102816082665643) (lf 102816082665643)) (lf 869299194036617376) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3211569) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855234388183685070992) (lf 11274879016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829174317131) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3195229) (lf 14832378013) (lf 14832378013)) (node (lf 94300641436780481776779288) (lf 15301640264) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 5839151171) (lf 69826572574823)) (node (node (lf 6641602578041397330052) (lf 139269) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138589) (lf 1810525) (lf 2072825))))) (node (node (node (node (node (lf 286725) (lf 2072789) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 14832853205)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 16644104312) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3375413) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 1117020816129425576)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719529) (lf 16912449608) (lf 106115288719529) (lf 106115288719529)) (lf 48933972369429) (lf 69826438324327))) (node (node (node (lf 172037) (lf 8389615675) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 14362386518) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 69825364418639)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 56631493189671)) (node (node (lf 84628054252196339615170568) (lf 3440955) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363464596172608667668) (lf 131953475846196) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 130857723322538)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433594008) (lf 136353804124246) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 52232641470487) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 8523735103) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 17046741118) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084410014100092207262) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 3522841) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 16107315312) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3539315) (lf 2617548835) (lf 2617548835)) (node (lf 104466222637226) (lf 128658296356966) (lf 104466222637226) (lf 104466222637226)) (lf 48934106603593) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 8523817025) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 1105992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 122060556337312)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 125354526933016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453641) (lf 66528037642313)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 14631305280) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 139104396091597)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 16711884953) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204357) (lf 1745077) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 121510733455565)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 17046757502) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 13134568224772871192612)) (node (node (lf 118209782210711) (lf 3506485) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3457381) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 125358553464916) (lf 136901614297257) (lf 136901614297257)) (lf 48933972254741) (lf 69826438324271))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 15301910628) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 14967070935)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 13208364209916567142438)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638441930775) (lf 102266795671606) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 1941613)) (node (node (lf 10625473221738958618640) (lf 3342701) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064487979) (lf 15436824678) (lf 33539064487979) (lf 33539064487979)) (lf 12617969311018801217558) (lf 140203773485263))) (node (node (node (lf 684626317392527492) (lf 14093884496544365527102) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678565896) (lf 10201653272) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588483047582) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 66528037642343)) (node (node (lf 120407060603027) (lf 3457353) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 117660227125306) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 3422904355) (lf 3424633) (lf 3422904355) (lf 3422904355)) (node (lf 104466155389082) (lf 139653412798566) (lf 104466155389082) (lf 104466155389082)) (lf 48934106505241) (lf 132507192107241))) (node (node (node (lf 1679493) (lf 8389533761) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 14362402902) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3457321) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 136349643374616) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877828) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3539285) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (lf 14027448525) (lf 9298240007368016167116)) (node (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 122610245001371) (lf 1007715)))) (node (node (node (node (lf 1335431) (lf 1693419987324829752) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 12483338298) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 11275477032) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 15638241445)) (node (node (lf 7896026205551422750854) (lf 3424567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 109412288176133265261609002)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 12544200348022960848916) (lf 132507192090855))) (node (node (node (lf 188423) (lf 14020088513050138345532) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 15704563818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 14967038159)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 1786001) (lf 15906218149) (lf 15906218149)) (lf 1026937276495052932) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3408193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 117659958689846) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 59930565189709)) (node (node (lf 10805829785) (lf 3441009) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124558541550665770) (lf 16913219708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311441649815) (lf 9372026984762366017742))) (node (node (node (lf 630801) (lf 17114579134) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 12080701492) (lf 128104984289447) (lf 128104984289447)) (lf 35738356162593) (lf 14967054545)) (node (node (lf 86321931657363) (lf 3391779) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 120409073901723) (lf 3244363) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 139104127639781)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 66526426865689) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 15301927012) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305118384) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3260715) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 100066832859176) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527527676485877768) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3473751) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023593) (lf 14227767368) (lf 66524816023593) (lf 66524816023593)) (lf 5839167571) (lf 1957999)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 999920078253801626) (lf 811059)))) (node (node (node (node (lf 1597603) (lf 136904835801273) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1089608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 16980353229)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 12215001142) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 1892455)) (node (node (lf 31338296188951) (lf 3178809) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782372) (lf 14631206964) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 131407546245291)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184553) (lf 125358687682646) (lf 136902151184553) (lf 136902151184553)) (lf 14832803989) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 16644087928) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866543) (lf 17114587295)) (node (node (lf 10403111059) (lf 3375385) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 15436226662) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 1071984270166769830)) (node (node (lf 1269787) (lf 3457347) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 128655075131446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 68727060930661)) (node (node (lf 12953329821) (lf 3391859) (lf 12953329821) (lf 12953329821)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 118761685827734) (lf 9372026984762097385646))) (node (node (node (lf 630813) (lf 8523849849) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 4362477601) (lf 14832771233)) (node (node (lf 99516339658901) (lf 3260709) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 10201137176) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 62129454227497)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 139650460008506) (lf 35737953558553) (lf 35737953558553)) (lf 14966972615) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 3391869) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 138555109113976) (lf 35738221977629) (lf 35738221977629)) (lf 14564384921) (lf 132507057660081))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 15704580202) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 1876069)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 1486230763086635074) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 15435874376) (lf 106115288719541) (lf 106115288719541)) (lf 5839151123) (lf 62129856897103)) (node (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472885) (lf 68725718556749) (lf 2040037))))) (node (node (node (node (node (lf 548869) (lf 2072757) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 11274616837) (lf 30239321546787) (lf 30239321546787)) (lf 7084401006900703232156) (lf 14832853197)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 16912449543) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 13134568226422340206660)) (node (node (lf 100615985488019) (lf 3391797) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 1117024664621449384)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 17046683720) (lf 106115288719513) (lf 106115288719513)) (lf 51132995624981) (lf 61030076833871))) (node (node (node (lf 303109) (lf 8523833451) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 1785861) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 69825364418591)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 589841) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 13208364209916567371846)) (node (node (lf 84628054252200188107210760) (lf 3522875) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163456660) (lf 136351522422836) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (node (lf 9150418326558640242840) (lf 138552827412566) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 47834326425623) (lf 140203773485287))) (node (node (node (lf 79790579942186610048679940) (lf 8523604031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347790445215167578120) (lf 1187847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751548590) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3162395) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 66527500755045)) (node (node (lf 1270031589472165906) (lf 3375433) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104465954168998) (lf 105565599039546) (lf 104465954168998) (lf 104465954168998)) (lf 6375989323) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (lf 66526426882133) (lf 7584194665))) (node (node (node (lf 1679505) (lf 8523751489) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 14227767303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389105) (lf 122060287901856)) (node (node (lf 7822230220957885309060) (lf 3309863) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645491191824) (lf 126454038577176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933166964745) (lf 66528037642281)) (node (node (lf 6241394717) (lf 3424597) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 125357211287616) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 1117012018962530456) (lf 1085498367919390896)))) (node (node (node (node (lf 1335429) (lf 1135043460841767092) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 12214255621) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 139103053766869)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 10200743953) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 13134568226422339960868)) (node (node (lf 6715326495144419672198) (lf 3522869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 92484965266054652776169490) (lf 139649252048936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 981897982156300482) (lf 59930564976683)) (node (node (lf 4228112407) (lf 3506533) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 126458065109076) (lf 136901614297241) (lf 136901614297241)) (lf 12544200349672429731908) (lf 69826438291535))) (node (node (node (lf 1351813) (lf 8389501021) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 14967070927)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 14362001425) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 13208364209366475784230)) (node (node (lf 119309428072601) (lf 3309885) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 10625612834976808796176) (lf 3285391) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 33539064487963) (lf 15705260138) (lf 33539064487963) (lf 33539064487963)) (lf 12617996333166656798742) (lf 140203773485231))) (node (node (node (lf 756683911430455428) (lf 140203773386943) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 14967087321)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 62129454243913)) (node (node (lf 120409073885339) (lf 3490121) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 14631256122) (lf 104465886920854) (lf 104465886920854)) (lf 14027448523) (lf 139104396091627)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 66526426882073) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 8121098305) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 1785863) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3506473) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 138548666662936) (lf 132504104607919) (lf 132504104607919)) (lf 99135164195684672269221896) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3359063) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 136352327729216) (lf 66524279119913) (lf 66524279119913)) (lf 16174948559) (lf 9298240007368016167084)) (node (node (lf 95119098552483) (lf 3178881) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 122060556427466) (lf 1007699)))) (node (node (node (node (lf 1597575) (lf 16712016089) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 12885426181) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 14832804045)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 12080021521) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 128108474179749)) (node (node (lf 1253401) (lf 3473719) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 12080185396) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 109412288167125515646877738)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 12544200349672429617172) (lf 140203907735787))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 16107044869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 17114587351)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 3440961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835947558) (lf 14631223350) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 59930565189677)) (node (node (lf 12953329823) (lf 3457393) (lf 12953329823) (lf 12953329823)) (node (lf 94905178124558541550665754) (lf 17047437438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122609976533143) (lf 9372026984762366017710))) (node (node (node (lf 237573) (lf 140203706269886) (lf 237573) (lf 237573)) (node (lf 128105521160359) (lf 12214255623) (lf 128105521160359) (lf 128105521160359)) (lf 4362592289) (lf 14966988961)) (node (node (lf 117108257235091) (lf 3178789) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 963883583311200390) (lf 57731273269289)) (node (node (lf 120409073868947) (lf 3260747) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (lf 13893198023) (lf 130307900350669)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 66526426767385) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 15435874311) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194305118368) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 3309867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 102265856147496) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485861384) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3490135) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 14362001480) (lf 66524816023577) (lf 66524816023577)) (lf 5704933443) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021021) (lf 120960977551514) (lf 679987)))) (node (node (node (node (lf 873787397950718084) (lf 136904768684216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 14227767301) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 16980353181)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 57731273482279)) (node (node (lf 48930482233367) (lf 3211577) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 130307900137643)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 126458199326806) (lf 136902151184537) (lf 136902151184537)) (lf 990910679573102740) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 31338833174537) (lf 16912449541) (lf 31338833174537) (lf 31338833174537)) (lf 140200551866527) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3408153) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 15704342545) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 127558852591782)) (node (node (lf 32437673631771) (lf 3195205) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579116744491030) (lf 131953610063926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 62129722662989)) (node (node (lf 12953329817) (lf 3424627) (lf 12953329817) (lf 12953329817)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 999917878962077846) (lf 9372022478413690945710))) (node (node (node (lf 630829) (lf 8523849841) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 12885426183) (lf 128105521225897) (lf 128105521225897)) (lf 96716463925156082222497824) (lf 14564335777)) (node (node (lf 117108525703317) (lf 3309861) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 116558433779736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166964805) (lf 66527500738633)) (node (node (lf 2214830107) (lf 3244369) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 12885491776) (lf 66524816023607) (lf 66524816023607)) (lf 16040714439) (lf 139104396091621)) (node (node (lf 55528088969251) (lf 3416479) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 136903762043033) (lf 132506789224625))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 16107044871) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 59930162520133)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974313) (lf 15704342600) (lf 101717107974313) (lf 101717107974313)) (lf 1744981) (lf 62129856897071)) (node (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472877) (lf 68725718556701) (lf 2040021))))) (node (node (node (node (node (lf 286739) (lf 1876181) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 16980353243)) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 16912539772) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 13134568226422340206628)) (node (node (lf 118208171532435) (lf 3424565) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 1925227)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 117661971955796) (lf 136902151184567) (lf 136902151184567)) (lf 46734814781461) (lf 61030076833839))) (node (node (node (lf 565253) (lf 8523833403) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 1785989) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 1576312102153994270)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 1187912) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 13208364209916567371814)) (node (node (lf 84628054252200188107194376) (lf 3178813) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 129758144315562)) (node (node (lf 8191210140627843104918) (lf 3244397) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405299277976) (lf 139652339056726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12617996333166656897094) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 69827243663423) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 1187975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548574) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 3408201) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168982) (lf 12482838586) (lf 104465954168982) (lf 104465954168982)) (lf 6375989319) (lf 110016824881924623630434348)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 48934106603545) (lf 7584194641))) (node (node (node (lf 1286277) (lf 8389599345) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 14228185172) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389089) (lf 120960776274080)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 128653061865496) (lf 106114751783085) (lf 106114751783085)) (lf 57730333745221) (lf 62129453998121)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 126456722931776) (lf 35737953542169) (lf 35737953542169)) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 122610379350171) (lf 1085498367650955440)))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 12214902838) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956091) (lf 121510733455517)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 10201735192) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 15906709733)) (node (node (lf 7895918115861830975622) (lf 3359031) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703145) (lf 128657088397396) (lf 106115288703145) (lf 106115288703145)) (lf 12544200349672429731860) (lf 69826438291503))) (node (node (node (lf 1613957) (lf 8389500989) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 15436128358) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 17114587355)) (node (node (lf 5570207763) (lf 3178773) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 14362484822) (lf 15906250925) (lf 15906250925)) (lf 954875284410613892) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680279) (lf 12214403126) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 68727060930667)) (node (node (lf 10805829789) (lf 3309935) (lf 10805829789) (lf 10805829789)) (node (lf 33539064422427) (lf 16107913328) (lf 33539064422427) (lf 33539064422427)) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 237585) (lf 17114710238) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 11275395112) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 14967087313)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 132507057873101)) (node (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 66526426865737) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 1729451534196801600) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 1785991) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3522857) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 139648178307096) (lf 106114751766697) (lf 106114751766697)) (lf 99135754491495030974873608) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3408215) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 138551351017536) (lf 66524279119897) (lf 66524279119897)) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 99517145063587) (lf 3211649) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 999920078253801626) (lf 1007667)))) (node (node (node (node (lf 1335443) (lf 16712016057) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 12885991488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 16980353237)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 12080783412) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 15906676901)) (node (node (lf 13745439023113) (lf 3506487) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 109412288176132714901618730)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 14832836821) (lf 132507192090831))) (node (node (node (lf 581639) (lf 16980484285) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 16107217008) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 14967038111)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839556) (lf 130857454854342)) (node (node (lf 7969822190145161576584) (lf 3473729) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835947542) (lf 125356540198966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 68726792478797)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178115550791936065562) (lf 126459138850916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122060287959238) (lf 8855513644349823500462))) (node (node (node (lf 368645) (lf 140203706269886) (lf 368645) (lf 368645)) (node (lf 128104447402121) (lf 12214919222) (lf 128104447402121) (lf 128104447402121)) (lf 35738221944865) (lf 14832836817)) (node (node (lf 99516339626131) (lf 3195173) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 1035941177349128326) (lf 66528037642341)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (lf 14966972619) (lf 130307900350637)) (node (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 14564384981) (lf 132507057856721))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 15436144742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305052832) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 105564391079976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3539287) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 1785928) (lf 66524279021593) (lf 66524279021593)) (lf 5704933395) (lf 69826572574827)) (node (node (lf 125906229469349) (lf 1106053) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138605) (lf 122060489179290) (lf 1666398938913718322)))) (node (node (node (node (lf 1089541) (lf 8523849851) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 14228168788) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 12483436602) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 61029942616103)) (node (node (lf 48932092846103) (lf 3359035) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 131407411765419)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 8523833455) (lf 1630343) (lf 1630343)) (node (lf 31338833158153) (lf 16912523388) (lf 31338833158153) (lf 31338833158153)) (lf 140200551833775) (lf 140202699612375)) (node (node (lf 1220629) (lf 3473689) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 15704662122) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 130857387475110)) (node (node (lf 32437539397651) (lf 3342661) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 62129722662957)) (node (node (lf 7084274890716363292816) (lf 3473779) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 122060220711062) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 8523849793) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 12886007872) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 122060556402896)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 66527500738601)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (lf 16711885013) (lf 1085498367919587536))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 16107233392) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 59930162520101)) (node (node (lf 100615985504407) (lf 3326257) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 14631108648) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 1117024664621465828)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974297) (lf 16107044936) (lf 101717107974297) (lf 101717107974297)) (lf 51133264076883) (lf 69826572574799)) (node (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472861) (lf 1567303803253391388) (lf 2039989))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2294077800308b101f61e6847a8007283450282030312039c02a80250046000c00089f118d6282418f8903112226744dc89e300fa320c10c407d831227ec4f9805900aa0014001800113e21a7434f86cb0fee28d42d18a25028a212c46388cb148221e443f88e112aa085403e82b9058213ec6148717109e1e545184459941a28141018459199f28e4666c38b0691332628585f688b32834502820310262724443890508b1331e30185f088b300940118c6b069228241c1845899830c7c486c88f121922960c48055000227c464288a51442086c08e811b01ce0cc46608a390d82080c6638a2d14321fec51486d9199228d2665c2f504d133264fd89f30bb21af435c85b909a61e7c31b8092998f1fec51486c7143133163cd884e998328141018cbf145a3304661ca1503ee28a436e8a1883ef1b0401380250046008435e86b9097228643718a3505ea1e6c0fb8a4114120c7c4828887128e216c2768a3d0ac61d743f44cc1945a1b0410186b914321b8c51a879b195132fe3688a1899770ff403948a58312015400089f1114a3212635c37d06912296510821b140a080c08e811b0312039c19888a5147231ac37d86f5143228a45168669197532f6446896899771764013802500421a244c38887128e13c425c85ba997316444c5c98b136e259a65bc969196b260c4854cb393ba258a635ccb3145a28643ff8a09004e00940118021063e2414443894718d532ce013802500461fec3ff8a29141219a418f8689196330c44844caf904e2902656c5d7195716e43158a249953218c5204ca78b7218d45204ca590da28d20fbc38f03ee098a650c9c7193f27944f148a59442080c0128023114a327c51688131392221c482831f14123284651c809145132863348c9a993f009c0108a191026273c445894b18d713c425c86bc914b281402a89f9000227c46358c9f145a084c4524c9f804e008c01086ef1452286464d88130fe227244e788871116258c4a5859109e2287425c85d70b75327663389c69937009c01286891933311c4094c978c7e16fa64ac4c10d493246334868898d728646358c7b902631b64a589b7139d23b63fe8a1c91c728444118a3c88b7214c3178a2486332714471421b98f60c64101811d0236062407380250046008447680ef141a116c51c8c6d1412086c12588e9110e24141a4838708b3285422bc4590645086e506820300aa27e4001800113e20aec64b821b08ae2292643c3b318ef224448f445798da282429d8c95142a115c6488a1105fa321c63b87eb0fda22444b689910a953246648834c990f14ec64a8a1508ae114c6368a0905fa31dc4f28c86992f01540008c82992b27ec4f98387069610b4215809288b7047408d80250042116c1258c9391d6222c4794c9193f627cc21b84350125323e02a89f900020514646c8c5191721d446681ac91db062402a800113e223b46424c8985fa0094011831e990f0b7c0d4891f07660f3422b8a15070e11ea640c0250046241463ec31f1299229603f8c81114925363ff8a0891db062408d811d0412083422d88ec91e7273c40943b1911a25321d7c875118a051218cc2030582116c63e820d06321b243698a290ff628e218cca0d031223cc1d783b1023a046c07380250046008412588e911d6221c4458905139e0c622a5c4c70b4e152c3524c8581f2320445b4c7d88b606241608055000600044f88c7d0436320e4708c8190f2231c0a24c7f92e227344f44c7d823a046c07788ed18f731e451c8a190dc21fec5144c798dd22862476c9f9004e0094010800513e2092c476888d129a286463584f100fe132c4538943938a250a22dc18900aa000422d814498ef00940118903138e0c6618c8a0918da204c51c4c7598d62862639c79b0fcd31c64098c6f988a2412635c027004231aa22dc8c510ea116a636c3810691116e466805513f2116c0d64c6b89e214f427a48f380ae01540018001028609d446589ad11e531a617e83d70635319e4f2899098cb12843444c638cd21a1a627c55d189d31863d8855d0125317e144872898bb19ac396871298b7088437a86bc98b30b6c62bc79d012531563c9872898a719ac398871098a327944ce4c4f85b6024a626c52b0be9312e3d7884e98931e844274c47930e31164ee89c8988703cc0788c3c98830cd43538c3f922a265e4db8996987b08441098bf997f2002261dc559109d30e61e281a50be130de0aa85f0986b109c1e24c3389361a12618c88b131530be0778336985b083419a4c2b8b52163c612cc2512d930a632286430125309e4438905063930964488960981700240f38c0a984718440394c2188760f2a60fc3f50eb530763918729056a14ac0394c1b85ae075a60cc7ad0f56024a60bc8a51133017c43c8898982b21d40628c1390e60022608c50b0e4d303e0668c0d8012302e02f887313aa225a604c00912b627544394c0793ca243a602c8a313aa256a601c89109862644352475b8eb61d640394c018a122ffe32185ec97fb0f941e24bfb8a0e12425fcc07f10ee275c4524bf7914a01fa5fac88913bd2fce4dc89e5138d2fc6246872097df040c2dd4bed844e1af25f5c36916592fa659785c916652f9e5f28b2d06d22c3a5f2c35706ba2c4a5f1cbe3177a2f1c3618bd497c72f8c5db86cb17752f8e36286d717892f860ab800b00e5) (q (ReplayFast.packedGroup 6 0x25341d64d0791da0472462ca410ed2116a1d6c7ef00460084462414380060624073811d01de283447683ad028628e2648c027004a32420a1cd07142a050c1b78cef9412321664d842f1482316642d88b7900a28f2350c75f0fd1050e6838a150276008c0108127117a22fc443888b120a23ac3508a0518b2282464488b714220f340a18c8510b6290262cc37b13f627cc012802119360d24215842d0406024c12382410d821b4c37282df145a28d42b68c590fcd1a860108023024e230444689d1117a221c48283830d4228246448d01142131ae3b18cee8d4331ac40982270d4228b2684c42f1935341e011802106ea049c45e888712c6338c4348cf1143932964fd89f318d60df41118ca5068d0eb60738003023a03bc50688ed075a0d3c4a68a151a02284466e889113721ffc504836b05fa28143fd87fd069228a450e82270ae628b433487f69a0b1de4681c6690d4933f62618ce58cd21aa266ec96119c925361b3894c875b04ec0118021024e22f444389050ffe282445b83cd075a33f452043ad8042008c09387ff141222dc45e8887120a009466e8a15070e340450883ad063d3406211834699ff089c35c4cfd990a28441d68c7c990b10e41e248ed8b9a171c4768a389903330c474411d8312015400089f1023a0c9c64248b7804a008c0108127064633e445e411f85ae024a08eca21000604ec0118021141a047450a811f08160cac19788b71472320409388bd110e241467e845b148133f6205841714220094011831f17fa2822640c5d5143122de0118021116e231609388bd110e32020a1c05700aa00040a188c510ea33ee49383e299f32774482411f8006039c0118021023e0cb41988955024e22f44608887111a24144e88c7d03ee28e267bc6d1102507de1018a19102631e436886dd140a28b40fb8a2899e718ac2dc4c7d804a008c63e495599e625545204cf3916e28e42e98cf3143922de3fe8a1d0ba2286208fc003023e22dc1aa836314121ffc51c4cf5928e330e4ee8986916f00840118127117a221c4b180271176224448783350fea164450e82fb1016282208fc0e7023e330c51c85d3143a33d445b8a4099eb330c51c8cf390b633c64018a3c99df1d9403948e7980e239a676c9d119d7260c4604ca990c628e2614c7830d590476510811d01ce32a451c87f9147a30a44aac5c112a932a645b8ca899d322244e54ce793aa231245bc5d31926287208eca0d06b6000c0118021024e039c08e8a3d10d2217c45b8a38991f17642dc411d8276047445e888712c6009c0118635192628742ca8a250bf217c2614c85f1481116e31a8852823b290443187f91471000e0c48003191d046e08d842f084629044138a10823727ec4f9811b147a208c40f8a25142229041e58853069a0b44614411b93f627cc34e8a11104e20a45208a31144a214442987ad1851000e001811d02360094011845b14721fe451e87ff1412339c1ee832299cf242c446896919cb23b4671c0270046336a22dc45b000603bc50689fb13e6218c520843f194b1104652809299c31e8466fc56d0fc9329631c8c491949116e22d8a4110c628e466ec7f910be28f266dc5730b2133561c08346999f24241238c8d911623aa60cc7f7120627944dc48c78c7a14242fb476993f627cc21484310866284404988290c8e28c460c884e8d3b0fac1e244558ed201ca001c69d1442062402a800113e2000c22a8c850816062409d80e700aa27e400088c71482105c6468142918f06a466a44559442039c22a88b7999e290222ac18900aa00044f8840f0822050c07c88c713ae22da001c69d1442000c08e811b031201544fc800113e2115466d8c8b81f2322c45a4cdb9472039c66d8a05190731e46414cdb9472285420581a902763354520841710c2216c5088a35147a0fac17a847699b31e6c4284cd785ea11e266aca2513f627cc31f85f10bee16fc0d38859091e14a42aa8c190a1d334e4ee89da8d3b1a7451c80030236062402a800113e2330c6424cd1844e0d22667c5d912a9330e4a6802500460bec18f8335194f301c4814ca3910e264a34eca210006047408d818901ce015400089f10d3a321264dc37b068d324e2eb89558c6a16e234fc6d319051a7634f8a0500aa27e400089551122243c19a83030286231443a88cd19061b4c34e4c83804a00844cecc93048d2556012802111ce31e412348e18c8216fa34fc05513f2000434f87f305f60c0c5048143118a21d446688a50d3b28b434e81ac914b328c3628c9a8d431b146514219804e008c4e4888712c6164450e85d704311a7e0d48335121e224448189c70d3e086c516869d142a08940128023063e28241c786a11482216c4308a3d146a0fec35ac2f508f51a864fd89f30d42191c32480928d4327ec4f985bf09a61ad4049843310ad1a7e409821b145a330c34ecca908b318d44368cc51469086e65f88128433218c6534003823a046c073821b114a03bc22c821900061fbc3f686c1141a28141018027004a008c6358a09063e240c4858891111a25b44b48591143a1a742d384b90d421af4516469d827618846638a2484332834502820308160d2c1c184551429000e073821b114a03bc5068a050406333c073821b114a03bc5068a050006080c635834d069228241c182fd142a284421c8ca88007039c08d811d0436) (ReplayFast.packedGroup 6 0x130c2d34597959617e42cb8aab0c9a2834563888991122a9a687cd111535338e67189d099e31fa45614ce3997a163a444c0a50146222436086e30da22b0c55d87e70f36276e42d8ace91132afc41085c119e222244ed8ab6941b165c5558a0d0ae6338a4edc5c10ff620245638a971a1e276c44389c901460284409834f06d20d5c42d8aa315362b3c688c42f08f1343e05180a110d22a8c419885b079a0f5c56784771a1b10a454f4cf1957e0294051872b0e5e2b0c3f485c1157e02940518085010620545638889156e1bac404868f0df22aec54b87e5152619c43b987bd06da214c40989c7139222444438991120a1a9c352820d09862a6c557842f0872176c5518a9f151e0f4417e8cef81960c72444c82101460284335873109421a144c38989110e22244e489df106621a41e68aa310260d3c23d4ce38b2e2aac2e08abf014617e43fc88150ff62b2c55b8a090e6219ac5618aa70db232fe25086851316163265dccb10d0d253e4ea894e995f123429384b4995b19a43358bc70f262f3a03ec31f06420d3c03e46a18ade1a82654c383194b089c1344c8b87fe32ea644c79f04561ae2642c3830689320e0dd861d0cc1229626988a498fb14cc2574c7989a231e435b85bf0f3e1e74085809298f3006c26886b70d7a1e7c1184c598bb22e6a62bc5d916e9311629984b492f325e46228af90db62de2622c6e70db22c02611c79f0fcd283605080a5155e17643324a0980c60194052876f0fd127e65c286e1178125e64bc8bba93e70dac4f8c043024d25e65bf86e1160d25c64a68b7b0dc22c0a4a6c6c70d922be24a5c195034211da497c613184524a62ac854d0fcd247e217885291d70e64471c1bd026d2316622881291831e7c62b46b5837a1ad245bc2f508e522b64db894a914b1e7435b488b84061afa43cccb313911da665985948d3f1e54427445993ca261222bc9cd12e109064f2896c823b319c4c24055823a28b2000c0e711c628e400080ef141a01541b783751412321450a411d992228a202bc8a9135a24ba02ac00101de28344718a3901da047407389fb13e6115c50a8055148210bc02b881310a6214431d863901261e8c3d88a350d9628b202bc42f193628240128023004227244e789d1110e222c446890511d623041918127079a06a41a3834d0706080c502824105be11da02ac05700aa27e401280230042216c51e8805141233c450e8ce312c625a4443888d117a242c0938323191206b41f188cf13ae24a222bc00111c628e408e8025004600844348a3d100a28244018a1d19c6258c4b48887111a22f44858457024d07de26186a48003238c51c80e7144200040fb834f06de0d8c1ba8a09141a28546808c9b14221da465741f78002039c08e88e3147228840fb8a15118a209c40f882510c2284451e8a25146228d41f5821b8e9a0866303883a83ef07dc4318c7d148107de3f680270046272444389630b2232b450e4003885e116a000c0e7023a238c51c8a21000607dc5068219142a0dbc02a89f90046008400089f10436221c45e81270306322a10dc90519122844680842307060d345028203190508661b780230042218c10d41f791c628e41b7811d004a008c01082fb063e240c482890b1122221c446890f117a251c4e48969024e204c08e88e3147203ac0738219142a1164520845b081607dc19a44598352016402a89f9004e008c42d8a3d035a233c43c897908b222b450e4459804e00842eb86170b76199c4a68a188433218c65f84591481000e4718a390006283410c8a1501ce33ba10cc8e314720dd4510811d01ce008c01082190437290465281270352229463e421991c632a2001c0e7023a238c51c8a0901d6000c62c8a41116e086450a8363144201544fc80230042247c09381a9035a18d446688751146219c51a8cc5145a1a7c10d8a05081631d61c78cd6914b324c50e8635004e008c01089c9139e221c4458963129631e210dc363114a086c1b189f913e2271c4e788911116243c4a58335197e084c63a807e923f009c01188bb117a2244443891f12c6116c20584291926284450e8303076a20c42ca4c5991c628e462c8a0899bb0e3c35a42199442218c5208635109e1dcc10c845988b228b210cc3630436271c10c88910fe226442df84b9197e1a92652c8c1111a274463ec81308b232fc5164c798b2a28642fc85bf0cc6253625c856309d922961b187f311491a7e106869e915b18042ca488580fe2214456487f915221fc4be862691c704740738ca501de28344a687ff141231e41a7836711c525360738003194a03bc5068c7d069e04744a68a151a02284466e8891123e1ffc50487f905fa0d1c51e840b1a170f5c1da4d07932227944a24c7d994a03bc08e80e718f328343ff8a0918f228541c38d0114221ff417e8a1d18fa32dc6714c798ffe282401280230ffa1fe450e8a3d18f2338a471ca150ff234044714ca5944217646524cab8fea1642652ca2101ce32aa63cc96907ba2234485832292ab122c26b48ef85f60c7a476c4b90b7d0476476811c911f05541e543ad8ebe01ca0a1c88f11dd047651080e712a9046e64f89848007039c0128023004204ec00181430fde04740778a0d0236285468383ad14720dd409388bd1182221c446890513a20c7c4098a0910c629046528c7914090eb609d811b142a))) (q (q (ReplayFast.packedGroup 6 0x28c40986c110da2b0c3f387e90f361d7455d86c5156d1b965558aaf19e22b1c2e28a9f0c4217e405180a100ca01846b88a8f112225b43178d0f0c3e204c3728a97019635bc6a980ef12d22a6c446842f121611dc1e683eb1a1a0c72372c6c1014a028c05083fb08f611dc1c7884d15261f9c372496d810a0204567864b0c0e35d2448c5c50ae6028c05089c713922244443896d12c635946a98a9b01962a5c1bd8d0908f62b3c1fd8d7590b62b2a687c0a301420d3c1b18d0e9ae31714050809f026e04c41cc834f017e2a4c6a98963110e27246b8881299e32abc555809f153e02846788137151e171c2b986210bf2028c032806300c21ffc3fc8a971596187c065862f1aa62b3c4b0889112da359454d885f154611ec680840699e32a7c5578aab0c4217e4050809f069e1ffc54b8d75151e04c41cf839d017e2a4c5518aab19e2242c44689691aee354a6bac7ff152e0d3c2b985c70196354c4b08969112222344b6890b1aca2a6c1c3838b15462a4c678c7f90ff62b2c55b83dd185707941914a9f81ce2aac55785730c4217e405280a30142027c6ba8a97153e2b1c2e285a91ade25b405f80cb11222a3c4e38139069e204c3608aa70dd21b8c3688a9315862aec1cc87e715461e6c6784a9f955617e43108d75152e039c5578573153e2a3c2e380cb18552a7e54b80a1013e01844ff8a9f01f60e340718138953f039c5558aaf0ae6028404f8081148e2a6c08982fb002e02dc05d8139069e0e7c1ce8a9315462a7c48b888d12ea16a46bbc5c3154d2a7e041806306720cdc106840b0822103455d8acf153e21441e587a5051935d66ba87ff158d35d60738aaf0ae617142d4896d112225842c68aa70942202455b4d7386ee35a26b8c6e9154d35be2b98c2a9adb16a46b5c241138d35a637488129acf1f9c56146e58dca2b0a6b2c0ef0b51355e6ab831c9ac7170405280a10cc62a9c2fc84a10b1935861e6831a9abf21745614d5d8c5e198a6adc5730b1935663b986a49aaf09044814d558ee6213a6a9c5730b1d261e4c3834f118935464e48812912f017c27d894f112d353e623868697e71fdc5f988129a9b08b435f4d4b8a1e17b26a4c50f0bed351e3c186a49a8b0c0c19b4bf590662fd44c44d4389861aa26a0c7830d4d34fe1bd847a9a7b127c3424d3b892e12ec2784d398af2276a69bc731106534d60778d31881a0cda697c20d0d5134b62ba8577181934a6335873309461a12693cd110cc522ee48789e511753496335872d0dae1a1226fc5ab09be048a43bc9d710ed305e60b807e9a4703bc19c4d219a0e13aa66dc2fb066d145e38b87130a2e13ea639c0a301420da41ab8d0f1545278e063831c90eb032c66d45978b822afc2cb87f9100a20044018ac7152e2adc555866b10ea2a8c1b489e318e62aec36288131392221c4c38d210e5620ec68fc6071565343617e8a9e98e71fe45638801156e343436086d7158633c405280a318e534364008ab710062aac4028a970ff22b1c1b48abf0cd6028c04f8813138e27244488887121e258c4c38d1f03b207946868a931a4609943798ac3154e1cb468d4d238106018c1018221044e0a3454d8335081610341e18a9e9a3f19ac05280a30d0e1cac3968ac31a621fa2686c7f5062a16442508aa693c7165c3fc8ac710ea2a8c4f18cf190c62b3a4f1c597100a21d40318061080a20e45598905077a18bc2f849058c5e214a43ac59710062aac4008ab7100a2a5c3fc8ac70b822afc52289fb014a028c04a80850106278c1e68839106e0fac54f882905fa33c46868acf10ea0db4549886115861fa43f286f30f7921d63358813138e27244488887137224144c387f7063a0c6c2bb85750b0e03340ef81e700121a14439873310ea344e44b805e9a1b20a43358d0d10a210bc6938a9b13720d5c44889c71a25343617e80a30142348c4e48887120a34342058d1e9a47348c2178d1306ae2a6a691c0a3014211e41a7881299e3029405186c10dae33c2686c2fd1052028c050890512420ed409d8d0d1a3f11e41a7831d0636032c0f28a8f07322a4a686c84d0be22aca4f1cabf0b2e200455b866b10062aac4028a970ff22b1c2e080a30142347c2058d0d08f60d3c6948891121e26444dc89e31a5e272444389871a5a10a42178d27153e2a6c3b9884d05fa0cdc69187f701ce34942b984b90b7e2aba696cabf10022adc33588031556201454b87f9158e029405180a1010a020c5678861158634b46988abb0f7a1e0c3f2884b106a34ce31086629a631b043798aa7152607946324d2d814a028c0508d2c9a5f102c4008ab70ff22b1c05280a30142344c567886110262b0c3608d2d8fd21f9c41a87730cc634ae310884a9a530d3c2e089c710261b745534d13814a028c40986c10d8a1b5c6894d0d904a20a46868ace9a4f10a44278a9f05fa1fdc55985730c7e2aba692c66b014a028c395872d15861fa43cd86c10d4a2aea691c987158e19ac690cd1b154d347e05180a108ed34762b980cb0b1d346e36e8a0989421a122cbcacb0b822afc0518597158e1ff43ff88150ff617642f18aab152e282455b8aaf154e2a3c561866b0e6212842b986d90196346665c86849a2f02940508d159826198a689cac318e62aea609c62f1565276e43a8c128b2f165c05280a10cc62b2c559862f13b534463158ab2941b) (ReplayFast.packedGroup 6 0x2e4c56e8b1710b60bec5ca856d1a56273448989cb066e03bc5c386330cc6199430e85c11c62204a695c85b172a38bc5558a1f13d23864635874d0c3a2e3c33188251a55386642d8e19172938be3b987830fca1d345c74ded9c4a0bd43b68429172e299c5558425084e024c50f8ded1c5e2e4c42d8b9507d631ac70c4e319556287c36086c51c4e0eb45c54e2f87d206ec23d4ded85ea0e6c3fd86fd103a389c3ff85e3009609ac13482b31bd938b628487209c5706dc23d4e298abe15443f34e278fc2154c3f44e258eda10a45cb8b9110c221745c987f91729388e28487a70e4138861aa8c2e9c3f1fec5c549a3936e268a70ec1f504d5386e38e85f4920f2734483499f93ba267a704c16d08e9380e0cf83c48edb2aac50f876d1726380c7044e199076181c5c44e178ade198a70ac74f0ea201ca709c2810785228e451807e8a0314043904e099c122e5a708c2a90519382e2618de29af7130c6bd4e05818e0f8418e4df382d20c7243fc87f00fd227e02f897f113d37863f886848edb37845988a671556287c1cd876d170e382c7028b9105ea11cc23c83cd07ca2c5c0de8add009603bc1aa8df29c1f19743f44e0d8fc214c43f34e058ff238145ca4e0b8ff22e5437e8b911c0b3814704c8530c5e2e223b6c39b0eda2e4437e8e078bb220723b6c7f9172a1db4702c85d172d380e5c4886117220bd442d8b9507d608641f58c6b1c0306ec23b487790ee00226ffc287078537f61f481b708e924f64eb893c9bf706f423c4df9817205bc0714df783aa0f0a6fac4b90d6d37ce17d826b04d20764101831b194e0ce26f8c0ef15b91dee35e82030671108610886750d4d015e3bd877d00fe015c2104c05980a01fa6f7c289078537b60e881fe8edb1db44294deb8c7e21626f2c1b502a6069a6f1cde30d4937861c18d011bc22e4c5558a67068a087c50f8deb0ff637945c886fd05ea2074239812b0ffe0f9c0ff804b04d537961c18d01068a37845c98aab14ce088c6f28b970ff237a26f5c3831a022aac5338345044637945cb847908ea0bd45c883eb1bd321745ca4de78e961d344064de187060d141118d0114ce2aac6f08b971bcb2144429855f0346024a6f0c3831bc1378e3f885aa9bc3218442d8b91172a0bd41f584729bbf080c073834a9bbb0f2c1e1817118391db631f8b88875b1d841d6476b8ed601c43b6494193aa25026edc2270689376618184170769111e116834c888b111c04684449baf03bc2e585aa9bab13542a7855d0fc5374e21b8c4e9ba331bc18d4dcf8c3618740394dcd80de01c42024dcb885a03fc1a34cbf8cd232fa6e4c3591b8f0c0c2068334937726ec3fb4c418ce231026e2ccf509e1370e1068d630d49047e01e811e9b831e8c21d88509b7f191c6244dbd94de024a6ddc44110a536e617e82fb165536ce0f28db3121d36de0d085be9b6b19a43358bc29947130c36387f719461a92451c9d5114536ce658831a9b63123428748b98d4a0474342488d8fee22342d340f580fe03d445489ad117136b617e831a9b2f16344c586889acf10e41a64d63987e0cd26afc3d71a0b277c4194a478d861a124c8c889148e2aec03085f91abe2b3c3fd8ab70cd21ffc54b87fd1556029405180a10cca170440a85e3151e2a9c06584c30d8e354c4b089e513221a9468287731acd357e3fd8ab70cd21ff45558573014a0284332884f0b2e358c3b98795154e258456186d91805291e44480611b5a2acc6d78acf0c0e2b2c6cb859f014a028c0318a47010a01946d887931abd25964e689649b631adc26a850b0e421fec3f387709b2f018405280a10de22b0c68f8acb10ba19946cb8ace9b5f1e944274dad8b2e01846d5c0a5014219924c4c9cd131136a62758cf50d09222603080a5014219944448ac70bb22aba6bbc6690d9235da6bac9df129327344a4488991122b3c68f8d749b4f19c43c18cf0923324e448c48899566181c4444d9f8972039c2df488995962acc6cf8ac300c2029405085f90c062aac332884f0f2a22226d2c019017635226d1c01909a204342df4da18cd21cec5044d9f9a3e219c5654d9d894216526cdc39908e136662d386a5196b265c4b949b584421ae24b4c9b71369258e4b48cb50639231646289629b2f213c3d285969b2b1cb46c84d93980e25826c8c66b0d0d0cce19986aa9b1f0cdc6218334914f229c03f4d8d898616aa6c5c79b10af10bc42b4d898ee61f926c3c01902aa35226c2c38708f101866c080609b071e6c3ca8abb0ce22afa6c0c603156534be3348d2e9aff1eec3904d7d8eea35ee33886a49af30bec18d4d5989723562487c1e518c5116622c890e9aef07943444d718ff22b1a6b7c6ed0f75344639586849a1f319c4b04d0d83b23426065831e99e3083435340619a220182671c20d0fee1a9c651cca3137531ce4f48c25939a244a54fc9e9132b27344ca46e583ca0c6c6588c648c9b040c1c281368c3f174c0658ce310250186042808100c22b3c325864d0c0e33c4565885b158d018603280610dca18bc30f496d869e31ca448c9751306245a446c96f13ba26ea443c573098612842d38c250b191b965558aaf0bf2028404f864d153e33c43728ac715461714448888d1392221c4b18d53017e04c454780cb100a2a5a446c86310d22b3c4468aca9123028404f834f06ea04dc547488d814a)) (q (ReplayFast.packedGroup 6 0x2c82764cb210eee2c8a763c4a109e13b16337866d10ed3b0e2ba857710ed03e605880f89d8307541454ebf9192051275ec573174d3aee5b8840d16853ae64b18d529d6f22a44c286869d6b30c43434eb39d6208b42df863d1d1d3ac611684d31d1d3abe25085909d5b025c04d824a9d571284370858d0fe2319215fc2bf058e090a754c58d1d4f121449c4ea5907617c4751c3cd02760ed2750c4a10d193a7e5dd877717713a763358b9e9d3715d433b88aa9d3309fc3914e978ae616a274ac57311553a4e17e83d51d23033418e4e8f802a004401e4e8d808613d2745c1e50d193a262ab8d2a9d0f1e4c35b4e8586da39a617e8e689d070c7c2c3c7f10b0e1a22740c1db03c234b2653cca7149539fe658831e9cfb15d42bb89da9cf71b846324e79820604ca73bc0cb15a11d1e3a3805f1355073e13981ce9ceb2ae453a8c169ce71ba45bc4e71820616e2737c20b040e2fe2736c777175d39ae08183469cd30f4c0f0831a9ccf130c6cc4e65882e0cda731c55d09a9398620d8419182d397e07383469cbb148c6894dbd956636f272dc91906693966334866b17561e945d64e5785fa24e272ac87b1191394e729837306d22bc2729caf706da2c4a728ce5106c20db45874e5195e20d5c5794a4b879e292a727c8271699393618183349c970a246ee4e4981de16b2723cb3b0e622cda722c19f02b1390e1bb8043049539065e086df161938fe16a82d903ad38f611586be9c770a2470a87229c7338543904e378122155c39489f7051538d6411882116a538ce01f803b0b7504460d181109c6320845d64d418ce23502717c40f082e2cb26f6cded1c4b2f4c3988bc09c331dd43884df9833e055a6f6cbd31a5e2f026eacdb51b671cc43424d2f8cd61a1253dca7b179a1cc45dd4a8b97822c345e58d2f16852a1e411881f16b52a0e0d1810e94ff068c089404d813e013253dc72f0e762ee253bcb3714a62c3a539cae101de2cd2537c109068d29ae4118b4c94cf0be41578a6385461c8a52fc06f02ad296e01f803d0d7d169649c86a90b4a0ce252bc72113ee1dc24f2c1d313c9294e0f28c68949f2cdc1c68ae294970bf41b281e5063528fe285849093ef1c84154872893cb0a940fc49dd83c6318a4ebc6c91b65221e2e18886803b28dc00e49d5944627524e6ca1f1399271650b89c49387283c4e149c1947e27024dfca3b137d26f652189bc937728cc4dd49b9943626e24dbca0b136d26b650189ac930728bc4c1497f945625fa4baca0712e9255e50989569263289c498469d88461a72049c9ff012500e60148038809b00a4026404b8052012a010c0970041011604b80448093025c024402180620082022c031008901260188048812727dc0494015802a024a009c013012500460088092803b29fc00e49d594d600724e6ca670039271652f801c9387295c00e49c1950e00724dfca83003926f6545801c937729ec00e49b994c600724dbca53003926b6525801c930729dc00e497f94e600724baca4f0039255e52d801c926329bc00e408981120072043c087003900fe01f801c807b00f400e403980720072045c08b003900ee01d801c80bf24c402f40099262002247fc93111fd01fe4bf807e910325fc440495192fe255a44ec9ad1139220e4d6888290fb26b443e48db935a236a43dc9c510f523664e288d891672714459493b93ae254246bc9d711ad22c64eb88b091bf275446f48b593aa22d2455c9cd115524e64ee89ba839f27740e7492193ba2482454c9e51151249649c8924918724e44614901930625d2244c9b709111fde4e187f691a727043fb48ab937a1fda454c9b90fed22864df87f6891324ec244430d92020c320e7c8d3039d01fe455807e913b22a403f405f9142017a44dc89b00bd220e44e805e8013220c00448819102002243ec87d001121ee43d800880af1de402b46e58dc21b9245cc669117132fe3638cbe98f3005463c4c438066310a61ec0351879374e01f8dd49b431b346d0461f86de187a6d1c0151b4521ce0128872985319c46144dcb807e374a630c3851b95243e364890e8acf00fc63040f7806603da172c09b05c90b8e04d82e2835b02640d641ab813206aa068c02301a10b8604d82e083d300940f441eb804a07aa07cc03301f1085e01a8216842b00d410a44c9806e1322265c0370995129601384a4808f02742b340218042011a022c021008915a604e85688093008402440cf8046033a629c82118a5255601f895498fb00bc63e4c45805e311226ac03f09a9136601f84d889af00fc26b44b3805e12ca026c039009915c6052857081bf00ac06f40e180560382071c02b01c50be605182f885ef028c17b41bf814206fa025c0390095313e01f8c4e821b00ec086410f8076043a088c03b022108c601e8230822700ec08944af805e12ba072c02b01c908060168200846b00f411a4233807a08ca25ac02f096912c601784b0896f00bc25b41ff805a07fa0fdc02d03f507f601681fc83f300b40fc4db1805637e2695c5271b6132be0178cae90e719a43398675001207ac43989d511a9244e0388408918314242f6476d8eda299c5558425084e024c4898e2505ea230437987e70a9e1ada4e5c6630cbe06f42f249138eda108c5988429172e299c5558425084e024c2058b8d1c4a0bd46f6834f07360e64233838f08be) (ReplayFast.packedGroup 6 0x1e8c80b8fba8d9f1b3c8094fe99152271a7ddca0f13fe1e8c16a84310f620b3c16c87ad14663eec80a8fe90ee6402a80ac00f001a002c4108829138240744ab500b941e003c006800b003a28ac4c186c30ce200a40169015202624e44df8a071392402c1308803069e0e6450f88130ba626b27ddc00f001600344298fbb139a1ff4401900b137d3eee007800d001615cc7dd500b801e0034005900b0039405e007800d0016405c00e501d8852406e1f583c2a03317044095017801e003400590171002270280bc8670ff628ea7f4c00f001a002c1818fe90852255a80ac72d0d8619c4014802d202622ac49c8f97140e26cc4c9839b0d4a098450d82df09b61f224ffc0930abe27fc4294fe9801e0034005830305f6255c5058be187ca0f0a4ffc09300d601a42ac855f13fe019c2148be1001e00340058fe8a0271dd43388ce29aa717146a950118a32146c6ad500f82d6059c6a9500d801e0034005866b0cd226ec3d28a2e9f773eec4ea500b90ce2702804c22505d20b727acc1bd1eb2198a803c22308560d2a802c1e707b20c6a801c2870e454006005800d001e24c27ffc86913813ff620883349ff31b7c7fc467d996624e433e858c9ff7180c4984ff986da07943358687130a263c61888a9121a273c18f858310253fb6014802d1fd93fde0d2819f078d3fd631c8c489fe7214442987a30f423fc631d80929fdf3b944ea4fed85ea09aa7f5c85b13813fa62fb89309fcf1e8c3d080929f9f003c006800b1f9d3626334820d1c9a244448a8cc3191a22b44cb8685049213d4353872b05be158c6c44fe58cda19bc4ed4fe38ed2264a7a3c4a118ca0c7c3f88f469aef003c006800b0de21bf44c18d7712e93b9601580291dc93f8642e801c9fbf18ac2f88f9119e53f763a18fdb8cda19bc6064fd98986010c36080cb0b8e15cc4848903121622b41208cbd19d613cc506858f13e6158c31085f91faf06a43314edf9dbe0c7a7e2c6f71f8a28aa7eac8d31202375a7e9c4c31af9355e2b985c70196355c6b24fd1894207946cb4fcf8c8a24c27e6c64312613f2e2618dc29f9310a44294fc78d5203b47374fc5801e003400586f10dfa260c4ba8ecf14353f0e251849b18193f062ab85f49f7f03fc0974fbd833a110a7ddc63f126136460f38d909f731d5c3aa80729f6f0834339833901e221ea7dac06f00da1dba7d9c5ab196a1aa27d8cd0709e5114e10680ef09861b540218dd712e625dc64688c312320924092845306753ebe26284c717f1100e200840300e53eb619b8fab92321fda791c5730b8e3c8a6c9c3391b2616427d4c5730b8e032c4b185909f4f171c68e4fa5866e3e8e61389109f430f1415383ca80af0bec3618669121e275c106898507ba319c60386a706720cd40c680569f3f0b040e382749c230f141e482d31c213e761ee836503ca262448386871f371fcc18d4f99833206fa7cbcf410d093e562f885f702fa14a40394c0b83be302a7c9c66f05fe24e265bc31d196e163a7c8c19b02190b1619b82c506713e3e2bc84bb0b553e36113838b04cd3e2e060830106393e26009801500753e1e0de81389f0b05ec2034f83895e1a627c0c7930d713dfe2ea85cb17452ace6588ef0944f181c5598a269efb027404b84f51549289e5138dce9ef715bc3334f79837a0e1409c4f77891612ba7bac4770cb61fa27b9c2f308ed3dc605b80de9edf0bcc3f24c838c56320a7b6cc6f06393dae2e28e969ed3071414a82769ecf33b40904f658196048a7b1c7fd1c3d3d860e382429aeb35d47464e79837a0e1473c4f5f997a234a7aec1bd0cc133be1b38cee9eb715cc57d4f598a9a15c27abc5d11d8d3d5624584b09b2b1b6c6ca4f538c0e289a7a8c66b0dc93d3e247855509a93d3633086670aa215c27a5c67910f536560f28d949e930dac6844f47996e16427a2c6370c663a3a7a1c0bf0b213d0661888a09e7f1cac7454f3d806200d45388f3b83ca091a79cc0a1014a222433144558ece115279bcead03ca2ad279ac1bd070a11d26d5c49d09d501866d580a1014a01843334f2d837a176c3264c839906181c79685f1036a055c05d8cf29e6700dc01985aa8043224c0104f318496091c15d82e49e5f19c449c4f2d8c0e3cae31586609daf0bf41ea8ed69e530bf47348e93063e30546894f2789461cf47454efd91ea02c477e4f2586da0d945b64f2381961642790c6a50fe2169a78fc20d1c993c7633a82070d4d3c6e246852709613c6626184ea9e233c442754f178cee21ea789c4bb1e2503de05480f6857b0af41244f1586d633ba789c5790b4d3c4612089449e1f15cc2d34f0d86d6278c73488989e1715542874f059e0a17b2784cbcf0cd62ef2783c04309e13c160cf85f49e0708bc35f4f0184520d126f9c2fd1be53bfe1ea831c9be70f546f94efd84ee0ee277dc1db063d278e17e83d513c53be602284f29def106c20c8bf69ccb0c0c7324a97952e004400a8013136d3bd61c28e6a9de7062405881449de319a436486889ddf241c49145ff8bfe220c4bd4eed802625d2775c013137d3ba605f83209dcf1e0c5e34ee5820604d2771cb931dc3201c5de4edf921633ac0914edd9b5a39a476dc1db18193b664658144990f321c4814ed7819a0c8276ac5dd1ce13b4e2bb80c50b1d3b464cb88a09d9f19a43724ecd8e861d046064ecb8cd6)))) (q (q (ReplayFast.packedGroup 6 0x3f7c521800f001a002c4fe8a030b3e178c09a839f12ea00bc50f8573141e0bec1a8886b146e3f143fd8a2b03ca0c6c4818c0711520cd4334900d04061ae45174ffb8bf219827efc00f001a002c0248a171db6217c4e04edb8ff201aa748c1e11db536761ed8e909a9718e44274a238c4612fc2d3406b801e003400589bf0092285c0358a2b10023ffa035c30f009200bc007800d001626fc50b806900ce19ec406886d10c628dc5218a23080a01aa4ffc88312f61802017c9fd1406003c006800b0bc23fec0174135805600a4005813502720654089402f805e00ac2ce49fd8092003c006800b13fa26fc1878a1700d2019c007800d001621b44318869146e290c4e089ff1446101268ecf6d1025288e7fa8dc1012610f47e749ff801e0034005806b926218bc303800f00d620ec427874d0f42352a26fc5730b8e032c7d4831d1206242c1208ceb09bd258e06585c712c634724feca0f13fa288c07782fb0092285c1a8800f001a002c3fc87fb0ffa27045158a1f07ba032c2e390291aae0c74310890b197a33ac68e81210bf206a433049fd822a003c006800b0bb21ff450f89fd0bf23f7c49849fd8092285c005800d001e1fe44e083dd141e0bec1a880cb063a242c65e89fd001e003400589b9124f17446ce4049801e00340058049147640bc006800b001e012451d9023009228ec493800f001600344dc85c10ba240ac5014927809228ec49389fd8ff628aa45dc12311760ce2493c00d0016003c0248a3b0ffe26dc4ff8a43141e0bec493898f121a27f44ba835303ca0c7c0658ecd140527f6007800d00160e6c7f54927801a002c007804914761ffc4db89ff1486283c4938a03073a286c4fe8a071fd739747f04ecd8bc640aa4fec4a105f627f44fa801f06a607943708c651e8e3a2c337866d019a03147664927941e0034005800f009228ec3ff89b705f627fc52183550196249c5178feb12ea26e47a3c1e50dc23d1a7f5c00f001a002c1cd86f51fda3f82493c85d146e249c503839b1cbb1bf47f649278cd2032c1aa82fb03ca0834364831f1212240c4cb8c070d4e210c19a404993fe290c007800d0016012450588051fd50f8e11886be8093397450789ff1486003c006800b00920f8c7f544858f12228a1f1c00f001a002c4ba901f06ae0bec1d4844f001e003400586df03ca216c4e083eb090a249c4308a37203a204c4e489cf198633e4646831f0636059c1f182990542090c4878d91040628bc4dd800f00d61d343c9883b0e42181c286892d8aaa1afa242c35705f6002c006800f1382079436f901d102627246618cf9090a0c7c496831aa03b200c81c8a1e890b07944fa801f198633e47458687063e1214337901c925b059c005800d001e270422789fd13ea007c15083e3125a227c29086890cde19b480ec9db1006031450f404993fe290c42d8048a003107c07583369e531be434c4049846e283c1ab82fb1cba27fc521800f001a002c4e083eb1e5226b44308a371006287c80086070196174c4fe89f5003e20ec400872b0e9a28ac51988250cd61a0480e8813139227446618cf919d6346c6c886871a520c740ef8ec31cfa22540248d12a03b003c006800b20391a0646987f7127232f448689c90b220c7c3408812809301240b18126a063032c2e989fd003e187c2c8816b0a3e24ae1f188831255407e4008a2a9e530e6472e83eb005600a400581bd1f0e11d409785db084e044a72eca0f13fe290c0158029001e00340058a130606105c80f89c1206226fc40289b71cba0d5c50181bd100228ac7948a0707323e1c09785c101ce286c19b86dd207724644e988129e53002c006800f138220045158a43137e20144db8357206e209c20b830313fa27d400f86df03ca40e440989c9138e330c6598cf9180e0c7c19a8587040a24e43368a1b1e52128475585230d1940e6007800d0016173c4dc50378016003c00690359006273272ec00f001a002c4df89c11cba290a819c861003939761b1800d0016003c40289b7082e0c0c40088031456287c2e980cb10c228dc72e83351232274c409901d8dba26e272ec029005a080c72e831f19f2272440986c10dbe407272ec20313fa27d4014800f001a007c005802d0386079c0f28a0705ea099436086f31026286c4c189c9094219a46618cb319f216442ca86851d2639f472e503180160034007901f205f1fe44e0502d8cd22232815c39d1f0d40a6007800d001617642f18a23135a286c813c4a11f51407e50989ff141e407c50590270ffe28ea813c9ff10b6290a80fca43001e0034005901f2043216c4df501fa03e0f5c52184170606003c006800b204217642ef85e31446287c4d6902581de032c7d25021a03e290c20b8303001e003400590211fc2003c006800b073625d41ce89ad203e0c0c40b87fb1456294c4818c07066e0cd407380ef040608344ea8a2f0b72229435c86370f3e024a810c3d7001e0034005881d20423f14811c7fd13994086521800f001a002c7f04f87805600a47c3501f805600a41a7835506ae280c51d8fcd8bc63e1a682c8ab1a09120624084fa93ff27fc80f800f001a002c428843108663f34049501f93fe213a809c153202617da80eca0705ea099280bc6450bd940563228852a0271c7c1e5500b8986375a7e7c63b10a527fe4ff8fcf1f7710cc42949ff93fe) (q (ReplayFast.packedGroup 6 0xac4e28805070a40344db402ba07a00ac51b401f801e00340058069137e40f451b801f142e00ae4318a431fea40fc7f9401f801e00340058069137e411c51586dd000612842b98067009220144db801f135a0dbc0658813005321e42c8401f801a002c0078067100a26dc03489bf207a28dc8238a2b0dba01240158029037a04bc016897506da326400f402d805e00a401682f504c20d0c23c401fa08e28ac007800d001601a44df86dd000612842b98067105601244fa801f03ca0db4745905918ca32e440987eb0fe619bc06280cd139221f433e897b0a461802034c7f900cf0034005800f1382019c50b88691476286c811800f001a002c01789c100ce285c4348a3b00d20e2c4ba8381136e0e344d6834f000601248238a2b0ae6024e0658cb880d3002c006800f1382019c50b8869147621ac51b87ff136e01a41b383651406281c2f18fee80d30034005800f1382019c50b886914761ffc4db885f1486282c50982fd07ba1ff450f886b146e411c5158fc520522072033c00b001a003c4e080030092411c515802f00ce290c42d8a3b0ffa0e1c7f58ecd143e1ffc4ba89ad0ae626dc1b580cb197226e2033c02f001e00340058069003a40f451d83870ffe019a034d045005d019e017842f0006167c034806700160d1c505840708ea3cd40ca810e8007003c006800b13aa00bc007800d0016024c00e903d14761fe44e0886b10ba000a049c049208e28ac0178029001e0034005802d145e271479689ad1466281c1c182f51cba3fb413089bf0d821bcc50d8223130619a46c580930c663b6c2058423085e284c521882710b627044028803136e287c1b7881305fa272466189211a363d4c498872b1d493b6e006800f001628bc4e2802f1466281c1c18d8b005200b417a8261044639744df8ee51382216c5218fe71db53b96006800f001628bc4e2802f1466281c1c182f508f206a41a380e7005239744df8fed0d823cb44d68049100a200c4db8a1f06de204c0658f669b1700bc2168d7782160d1a519c00f001600345178237146626fc6bb8d8b148535de006800f001628bc4e2802f0c6a10bc6bb901f1fce21526c5c00f00160034014802f138a3cb44d68377208e28ac36f804910b627044098805100627244db8a1f198632cc67c81e501960c7c19187f30fea0bf434382a1206135de006800f001628bc4e2802f0c6a362a519c00f00160034014802f145e271479689ad009217641c387ff103a26dc1b58d76945f00bc8238a2b001e00340058a2f138221a442f8a3b14861ff42ec8635143e1ffc50d869f136e28cc1ee866b1fde25d41b286e51dca0bf4065895714060e345054fef805e0e2c7c3c6fd10393b960249047145632e43fa86e4945f28bc22d8ff5207d0126017800f001a002c2e0906914063fbc4df8f8713aa3b941c28a1710d221b443189c1146e290c02490369f0f003c006800b1fde26fc2e289cd206e27044348f8713893fbe8348a03005e003c006800b071a1ff450f8fef137141ae435801ca0d3003c006800b20d2287c2e889b8a0d341a43fe8a3aa0d3002c006800f1006270401785cd10d2216c4ea8003800627127f7c5c1005e003c006800b0ba2170c7f78a029f0f00bc007800d00161ff44df85cd14060e147c350038f52400a833c7a510a141960218e8d1fbe13c2831c19b021d41863e68662a0bf1bcc67f4cb98dc2128465c8f46a0bb135c2df505b8d92130c2508f06a03f00bc006808d0216407a828c3e1018e0c8a7f5c00f001a002c7f54f878bc23e1a6bbd04714560034005800f0ffe26dc50d8ecd135a1ff450f84a1019635dc4c6898f197a24342ca85910bf21fd42b9831f126227540f2862b0bb2281c2db865f20a2153c26b4d77801e002c0068ecd135a1ffc4db87fd143e032c8238a2b09421b046bb801d1e8e281c82889831b4240ba7a3c1e51e8e1fcc6325059892e19b4344503fa07e00ba82bc56d0fbd41564498044941700bc21c8851068a214c16c8a0aa0a7130c7d95051805e00a40168f8d8dea3e32827c573127141362b985aaa08f003c006800b10021fec4e089bf208e412e433801ca09317b42af8720a08f003c006800b0ff626fc40089c1005e21a442d89c5148641162178ff28007000c5215043870a040c68050418206176c679503f887e1104049503d805e003c006800b10da21844e28a43123e10bc505863b0c6a214416c8345069a0e14087503985ae08ca815c385037a11c280fc233069940760608122a01b032c4d641c98392070c18d4fff866e22442d54ff1860e15dc49c4fdf8a7a15a2797c4a11a361fc42c84edb94162152699c1a91a65396e2fc865e9c8b20847974a0b8c723fc2024c00f001a002c2e985c51406275472286351cb500be0178a0b0092285c007800d001620143ff89c110d226fa4fec89b11b207aa017c9fd1406012450b800f001a002c01789d51db627047ef8a430c6a39144358a371cb73f9c4274e458bb600ac01481b3020204c2610c20d1cb528be52188630ff228ea507c319042d01ae16d844a805f01ac3fc802e826b0a1c610402f9fbe290c187804900d2019c007800d001627042048135005e208c4108957137624c4317884f10a61eac3d6843d012504d60248a17141e019c007800d0016102c206895710a60f143178e44805f012450b83dd00d6) (ReplayFast.packedGroup 6 0x28da814c10b0b7128de0308a36a01b1cc439d8b9f0f2a2e82229c5cb08a537561ad900c9aaf0bec6ab4d918e0e37523dac7351b211ece3d980910f693d1e3708f46805700940154069804a01a2229c35908a53ebe01b8fae9d0300947404e6f806a39ba7e3c6d11f8d39d62e3905a9aaf0d546ab4a2d945a39d2790c66b1e413c9e36d8f2693bb1b244ee4e378abe38da721c6e91c85351e3388d469fa71b347e94e8f8cd63a3a719c79f1c6537664138dd8a00f0e0c80340f9831203e2760c2d11d81020e2aa80829f2302ec7c8502380c2004c008801513053ce60308013002200544e24ef98176418a710c061002200540098a169bc3068c1a64d8396821fe459f4d819612089c5e3411f80c2047a51bc013146d35e656e880315d9230e461896a9a8b076424986989a2f272467c8dac9a2b0c0c19c4ccf882e3932609c3dd159f0d446bc4acb876213aa563c0c1063d2b0e21c834486ff040c1bf8348957f010c6678d089577032c1aa831c956f102c19b4aab8822307214ec29d0532090a553c35303ca3a2c6588dac9547074c0fd4a9b85121c8a4b6ccb3198625b2549c21f06892a3e00b80e2948b10346a240578e76015a504c79513f710a442849918ae63eca4b6cde10b19254617d833891cf19bc0e186869113006c26a48798672239c123468f85f6388206fc01901bd165e67c8322865319a435341cb8402075a052c1d103f5025639f8d12810b09ac13481d103fd020e24784d6810322447244063802e055a030c09500c62aac68b8acb0106020404280610bbe2b1c42d8879159d02560318d811555018e68b8acb012a018c567885b00c2178c56340a38bf612742c640a1817e027e073813080c7025468b8acb00c2178c563806310ce2b0a032c8931df1018e0508f39012a01842f18ac7154e170468b8acb014a028c031806503961b0404f8abb0f361bac37987e5156e1dbc54984a120ce356c659886913922a8c409842f06c22a6a04fc1cb014201845538f390b82027c19440a1814a02842fc8d148653028c05287e50e5615cc65f868f156d027e04a8061154e3ce426181cb0d82178c56385730b820294050809f0ee6360c6cc86a50c42264c4cc89970cc632cc48089cf0bf216ac409858f01ce0d3c186c0bf025d072e79c809500c2178c5638aa70ae6170468b8acb014a028c05087e90fce1cac3b9879b0f2a360c55d8abf09861b444108d990d4a18844c98999132e198c6598cd3133e391448089cf0bf2163438987110b56204c2c78833093a12540e583ab0a8a13ec054896d0652254418640958afa22242cf80610bca01844448573151e171c68b8acb014a028c0508083010a26443318aa70c42304c567885d158602543f487e70e56165c55d87bd141a1d2c4b78ab7198619a43638a088b2f028c05287e70f26165a04ac6c111122a3c2e38a45012a27ec37b86fd0de22a9c55b8a931576416c2618edb128926061ad80cb07ba0bec7d1900c8c5322144c08628a03f032c1914d2781da18942d44aaf8706376a444c889155e02940508d26a01b10446174d1f8a1617b268bcd17159e1fe45638d1f00c2165c3a6886115852fb63778bec9ae30dac7d44d1f9ae2347c4008ab69a3f345c56780a3014a218456187e90d821f943b980a50142347c331862100c2200c2cb8aab0f262aec334900d0c562abc2b98fc7154d345e68f8d16a01b020c04080851b793fce0b5831c9fdf0d3412a83469fdb05541e44feb8e621a1a7f3c62b1b793f1e2e48e669d1f1b647474fc582aa17d27e0c24114193ee61a989d69f2b330c4b74f89988e346a7b3c3031da13ce655786351e713d4e49c8911185d3d166fb82309df70bfc77d40b7827204dc05b81129e6b0bd43f04f2f87fe1d6a65dc6e103ca32ec5254f218e5a1c4278fc34920720d1a772c2890e4d0fbe1f683ef00e5306e38c82b31836282a76dcc6704823b342d385ad0f1a1fc42bc857b1f8d3b3663382411e413ace16d844d011e1ee2758c5cb1ccd3a3e3968a089cbb14dc0be80729c9705b40ac4e3b8f3a18cc2b04e399312241c7cd86889c671bcc70ac2250d7134f63a08d3c9bbb1ec421888509b9f2a6c0098011002a270a6c5c2f50fd135766998b6f10c62f7a699c85b10d22dc264cc5cf1e5d322e02f89ab0e89222e3b9888a98d73f042f849ad951e004c00a80111359307e17d902c983b0bec1a88334981b2e7478f8b4a8007000c7ca44038006100a605c0031e89296e0018f8888ab000c22a4a4380063ee251dc0031d6128de0018e8e9467000c7594a2f800638ea515c0031c9502260018088943f000c71c40878006021a01dc0030075022e001808a807b000c01e4a1b800638ca01fc003007d285e0018a5a875b000c1d64a138006373a505c0031bb9281e0018e149407000c63549f58006322a497c003125d01ce001807292f7000c60e475b80061d6a4bac003183d21e66de80a50142357202bc35300ad19f629a84b08c0305c40ab42bf90c226f20bac17508ed01a6251849b1815019e3c986ba809316ac2a385a8805f082c15f86a6805b16a469981208057078c0ee8c0c803f0e0c2118dda801f077c17f831e801b0e0c1a5400b81de0482001c067001e003400590351436411c515800f001a002c03489bf0dba000c250857300ce0124017801f069e204c4e48cb30b22))) (q (q (ReplayFast.packedGroup 6 0x15c432f50738f5a1e6483950b7834606941a350b585460bda6bac7fb0ffe2c743fe8b1709421fe4593847908ee205c1cd839d079a1f9c5788ad31066158c37085d11ae942ce03086550376281c3f250b184463212856c2d3152d429e37890a09b53190c58d49b7a14e428c3ff8b290ff22c9c3fd8b1d0e621ff458b8b15136e2c7c3c190ac936f1fec3ff8b1d0ffa2c5c58a84a1136e428c594865d16461fe459387310cd61bc442f819916262c6445285d9152e16e42db881d036a040425c839b0cca2b4c57885630ba21b846d44cf599ea13aa857c22104cd26de85187ff0cba2c8c3fc8b270ff62c7439887fd162e26dc3b9879f163e2c54856cacb0972130c58c90898bb216da4dbc7ff21462ca43fc8b270ff62c7439887fd162e066458c85d90b6e16e425c89b7163e1e0c58a8acb894242224dbc4b90ffe197459187f9164e1fec58e87310cd61ff458b86f11c66134435c8c8915e22c544db82cb09421b8407e8c230d0a2b4c2b1898d0ba22b2a855c22f0d71348649c89e71095197685187ff1a4240e432e8b189a431ffc3fc8d21164d42a627b8c52a14f1ffc81c90a583322c62851c7ff03322c6c3158b18a143069435c86b7213f156c08f509d8ffe17e484dc5ed1635426626187831171425e030850b0a0a05340aa80731836022284ac55f0c761e8c54b41998ffe066458a50939652238e3178b1a8333197431087fd0ffe2c5c2b9859f0ff22c9c3fd8b1d0b8612840cc88e31cce2c7c84984b90ab613542d3848f12de32cc49090870b1a1fac3f9866b0bf220c45908b1b0e5218c42fa826d152e04ec1db82871621424e3ff87f9164e1adc35f86f11646217459486390c76047c4284e678942170c2b98669141a421c4b748e38b8618842b9877311c62c7c3348e6691c7157c84988e29b6719ac6d950938f3e1ec4839cb231a43217459441998cba1ffc3fc8b270ff62c7437086c70db22bc458f8b231c6634842af879b152e2ca40d2819910be2c4c1cd8cd69a431ffc3fd8b1d0db22c8c3638b1f0dc22bc471986c10d6e156c471ca970c622c6a32ec0610ffe1fe459387fd162e1fec58e90731652217c42e8b1316462c54690908d163e1bc435c88e30dc22bc479a839b05ea088440e87e70bc61974025847b04d60ad40ff48e38ffe1fec58e87fd162e1fe459390731652217c589885d16462c548468b1f1a421bc435b84b90942170c2b9859f11c632cc843858d0cd617e45908b1b0bda4246284850b09a9238e4a3896f09e213ac2d580410ac6039c3f382f515e2010c56985e3073a238a846c4a10b8615cc33484c30d8e421c4b78993141a21043525087998632cc342882d0b1934863fd87ff163a1ff458b8b150942170c3fc8b27103e1dcc8439091211a158c3ea9093163e19a426186c71a41424e3fd87ff163a1ff458b8b1509421fe459387930f3e2c8454b8731036a11e440c839d073619845698af10bf21b84746896d128d423603087ff0ff22c9c40f90870ff62c743fe8b17162a12842e1908d102a178c40c8ad30096424c0da866308ea11e42fc83cd05ea356c578896712ca22b44ef8e7510662c7c39887931641424e58a90910ee62a5c816879f0f320b3c1348b1f164225c4261908ea1231dcc3ce8797163e2c8426186c7211f1cc445c508d8942170c332865f036a17e46ad896118ce423c54b879d0f2e4232847c79f0f32423658f8b2109861b1c6a350878ffe1fe459387fd162e1fec58e82db211a2a5c0ce842d084e2c3c5888303162a1dcc3fe87ff162e15cc3fd8b1d210e2c843c98b1f0cd2328a843c7ff0ff22c9c3fd8b1d0cd6421a846c7730f3a1e5c58f8b210e622c54845c4a10986422636388b888cf119c3324cbf8ae6170c65f50738ffa1ffc58b85730ff22c9c3fd8b1d10a6213c16d9089164621ac5898433085e10a454b8b0f16221ebc3d58823060636d44508c3120e5422616d87730ffe1fe459387fb163a1a7c3cd87a11b6a2c8454b8821087a06742208b11161e0c0c843c8a11346314c27b90858bee2c6a841cb1106062c3a840c5290a1d34c61a88d30a0ff2d3c0f28af494ef29dc579507d8bee17b40b98156a0f72d5439d8b4ea0f302ec0ab507780c2214c81b884ea0eb1b1c3618b7ea0e72c8c58b8b1f1b422c5252dc0610022296a523c669148d41c62ba81df181d41be08085b89afb3b446be506d84460d12834c061050e282a831c43f2089416e32390478f56213a822c7ad10a1348669086a4a07f0b6c3db50258bee2eca687c7f917921fec5df86690ffe2c9c3fe8b9520722e942b99045081640fc427877305b6343c81e853b0f561e842a98bd117ae1cb43619025168210e45ac82fd10523e5c2508b82a04b1b0c3348ac9150a28f417d802d15da178c33281bd16de0d44812898518ce301c35284c51b1d40967478b82805b0bec2b980ef0196171c1aa8c2f1222245c6598ceb1202163c2fc802c9a1f40fc427877308161fe481c8ba50ffe2c9c3fe8b950ff62efc40784330882065c21e8b6f1b062d646dc8351079e343c8128aec9f473e8c6174d0f8cd2178c33085f91706130c2e186c709421a946878d5aa07f1fe481f50458ff2214c81fc62f176540f60308013002a00444e0503988b601842ec86350b72213c2db90378342313a818cb9b16c22e8457e83dd0e760d944eb502d85b2) (ReplayFast.packedGroup 6 0xfbe03083eea1bb0ad41598324a1b701843ad8722a1b30184039892f0a0617b22f9c06107ea0fcc1de8073125e14142f94eed80c20054776503780c20d2435e90370d71435e2ac85f7192e17b4701c17320f133ee433886916d511460d28e0285330d4c10686c90cd207943448985131e319c6038143121a0ca43548335067200bc121831b063e15240c6829908a2059c4518cfaa1ab0b641184f119e2216aa30cc0610c2a186403950d390ca2dba868c60b0be9433e5da881f17654336393872105aa0a2a865c0610026004400a8956a1930b4c14550c796d2218c5e750c59aba2f6a861cb4510c62d5a860c20d0daa1aa27c3c39b1f0d42fe26185cb1fa632d665a85aca15b1554247850ca14b18242f850a380c214140398609029217c284dc6f50d714256084834ca12707c471f5079833641e271dc4d30ada38ea6b6c1a51ad941ce42d8b269fd31bac35c4da98b9e1b7425084ea9adb06742f84cf5829a0f22674c5810d1126de1b18b0e91c7083410881e88acb159424f84ea8cbb06f4332421983322c9410c8b290cba2c9c4348867162626dc591465d84322ca432e88e319d2213c16d8cf51646312454b819d0be22c6a67ac8e304322ca4674884f05b619740cc8b2510da2c4c2198cf5152d33a610c909291c7086459488e310a5284e1a2834d069e039c6b68812936f26dc429909510a126de10c8b29086610c454b8da91891261e3358bf284330664592802b90b621844318b2716462c4c10c802b163e086c1a789b710022c740cc8b250d8a19a44018b170e56284c40989c91986261a509c5cf1629261e68d8b148437018410c821b10022c740cc8b2500562c7c36289870c42284c41d872b0e9a280c59081bb0f0611ec23a82f50fb6102c5788667109617044f48989132a33a463183290472204a509c06114261944650c2f308f5086e4128b2104362c6a4c3c219130e018450188350376198c3ed847a930f26dc10cc06110022c740cc8b2500562c7c3628803162e0fac41c883713ea2c442b78219037a06d4231846f08da2b4c3f285d3130e32845878345205a33d62ac909a9943200c58b8199164a174c4138801163a1b141b18303082e204c4e489211d4a2c6a4c3c773104e066459286210abe40b41a28b0f06c6105c4098ca11095086603083eb1622209c4fa856f106e20e44008b1d03322c940158b1f0d8a200c58b86630cce18842e089870fca1dcc2af8cf5069e117c40989cf138e265c64f82410652212c8398203043133d623c8cf505b62a5a4c3c06113ea15bc41c86670b82198c1f58b11106e200458e8199164a2c7c362866910062c5c17682f508d6428c58c8573130e42dc54b855f0e060d024c3cb0f1ca20c0c5f9402b80c2200458e8803162e0664592802b0f3e1e4c3ce8b21152e19ac41281b5130e0bcc17a87cf0faa284c578883b0cc6199c36f83eb08d6428c85b85c116222c645878e51102615cc1818fe8930f00ac3cf879d152e33d44c38b149e8706943314cf580c206d423d8479107227d40d28e16930f01844008b1d03322c9436e8803162e12842e7802b0f3e1e7454b81b50f262c84412866b0ee60d3c40989c9138e330c64f86850e56197441d83eb13ea117c588856f0cc61fa431081a30d62212c10cc34d217d00ae0308801163a200c58b8199164a08643608b150b9e00ac395874d106e280c3ec8b21037619ac23d89871a3500ae0308199164a200c58b8219162a173c4008b1d094233d46ba86f3009a1b043f2883b05da0fac23089f508de11ac58885110cc6199c413802b197a240483990a3163217942b98f43025d428e3198637152d41ce31080e70b623a5c58c402b8c422c442508199164a173c5788a9514a226344e888131ca20ddc85b8347068a08b45698a9701ce16c407d8e371632022c59085730b5211f4335896f11a63194659830b0056356c0b485909aeb018441a8f6f142533d603087d70ade27d44dbc83b0cbb181c58d421980c2200458e8803162e066459286b709720d043958837140620d40dd82190e9a2c6459085730b8a19ac32e8563162a128436e8cf51a35197635b84b903322c943f3866305ea18848508af10b4e11d436f8901069e2744409421980c20d0450181bb106a20dc39586b70972200458e8803162e066459288a509a22c542e784a10dba0864590866b0d0a263461883b1139e13ac4098563069e198c8508474868301843f087df05e615bc50989f510750866030874d0e421f7c292850d13ea08620ccc7ff0ff61ff43fc8b1d162e2c9c4db8b2121461974591869f165235d43c986f11d0e1ae425c820310be06645898b190bb241cc2dc881d162a039c1a7839d06820e6c2508ad3161e2bc4370804309e2251c4a28c0706721fcc3fa9086820f041c043509d834202f2842c72b0ac61f7a839c7ff0cba2c8c4db8b211aea1e4c58a86f11d0e134445286b921461ff458b85c10ba216e456980fd0202286c1158a969aeb1ffc85280610ffe26dc59090a30cba2c8c34f8b29163e1fe4593881f0ffa2c5c3fd8b1d10be2c4c2ec85b90b6e41cc58a84b901061cac503909d159606ec3b986650cc21ca42b687db02fa35d44a590aca0e71ffc3fc8b27136e2c84851865d164616e42db80830e4241cc3cb8a970336421285fc417161d42f620b8303067942ee40a865ea173)) (q (ReplayFast.packedGroup 6 0x40f442d8eea94bf297c65782db05ae109421d82cd0bea17b41de883b23cd2fae5f58b3f06a22db25f5cbe517d5479e8f791c109261b043f2862b0d7e479c8dfcbd317b247e45d38bcb170a26146338fd294bf483465791d3237e467452f52138bea297e00a801114be12d2908c4c32225483e31680150022408689d902120794836657808d23e347c42fa520ba416209c4128b52a4172d6c4148bd2a39f02e48e75209924a1fda902d1c5240a481e4358b5ea40b47142b9920390d62d8271ace3516b220a45e8520197822e5c5c28bcb1cce2e9a8cdd19b227f44fc5ee91ff90ba2f528fecb7d0b9e2e3a8fccded17bd47c625984b70032297a8f7c52d096d475e16682db221a14b43f251c1891612ca8cfd19f1ada004c8f891c10d2a47ba8e0d1f1233e47046b680130876200c21282cd05b6006c8fc90d3a3ae434c5ef51d7a3ca475a8fdcbc116522d0c5868bcb16e2389417d835307ba275a8fcc7e50a5a12c28f8d19f1ada004c169811f23e21a540eb513f90b644fa8fbc0ef217d47d62d784d4a3e3476c8e087fd2382023416b82d303ae005c8f882cd22e2055c0b8816d00da200c405820104b611ec86251e394f6478c5df51f3859a0b6c3f251f1a3b6467c69591e98c5e17b28e0d19f003647048f4869523de004c0a981a50bde34ac28284aea3df0b5c8f6c28303ad47ae21d843d002547a600d84b2a3cf4794869d0d317ad479642e91a6a3c72f443968bd6a3c30ef441d51df97be2f045cb8e251a3147568d191d4a3831a448e051dd950e209c5ac51db85b60b4c39151c1803612d4657806f238147665ef91d796e221ac5ec51d5a36a2f7a8c1d183172d47068e091d3834a06742f751c1802e47028e8c441087e004a8e7c16f02ad47365d38bcb1a862e128e5c2fd1a152a9e1eb8aa6a3932c7c58c8b211fa62c528e3c6710d4d47165c885731741470e5a58573169147060ab85f4a37f32bc2fa51bd931226548dc91bba35246da8dccbb917362edc5bc84c31a8d46de3448d911642079458251b5903e20945e851b3988e37b2773cee7179d46c65dc8783176d46be3218c48a18b45ac86251ad979e36445de4299977e2a145648bc916162d0459382fb0531015e5668a89161a2f045e58b2900ae2d0a8d5cbc509862dfa8d4cdb5177219c45db51a797b2469642f8b6aa347207c4108bd2a33f1a448cf51a19aae2bb28cfc01b233a13fc258411b82361a128cec62d0bd9466e5eb8bdf10c22f6a8ccc643232f30ec2f6519585f60cd28c9c8030d2212d28c8c52d095d463e61e8334a31b01cc2828a1ea3170b5c22551898e5a19ac7cb5187898615cc27583b111a546160378071080d460e2e2862b174d4606209841517ed45fe4cf899299ef0dbc67b517d84161e1c353517b8c6e18cc89dc013227535f63388d7ca2f30ba48bbc42b08f145d617a86f304d141c62508cc3196634a46328ed30b2a41c42c65173900a2ca28b8cc6b1a5617d28b7c80117bd45b63cb879914b545ae699916996da217c5ee5167993a204a8b2c30b1151458e0f98324a2c30b44394515f8dde1ae28aec0fb074d456e220863b10b145661c2834aa2af1e8c4285155809609828a9c43f088200528a8c5b50699453e268803ea29b174c2e78adaa27b44e489e514ba05a1af28a4c10b085a0d32899c4d3085a10ac8995147870633428a2c4230789450611383830de645028a1c9f51075450681b8aaea27f219c5ec513d834a157c16d913b802200544de51398abe069416d8012a26f04242df5135885a047c1bd842b14b60d22899c013224944c63d487a714b544be5b8886d17b144b63f387df055e0bda895c5d7172d44a63cd8854a24f0df46ed512589a2134c008803ea24705dc0df5121802a004400989d4a23f21a45e4511d89fa158429684909fbf13c47ef84f4a2370df48364ced99da048a88cc54f09a9374e17b8dd2a14718c48515117873206f409951158d8a0d5c40951138ae62232808c39b08e611d4177817900e512163c584849b5740446d551118de6362a887c7830ce23f1a886c3f907ee01ca885c5f10bda053428280729c270fcc7094f998cce3e6432f510990522d32883cd951962294a882c0ff034d440e52586691831398e35c8e630d793f3e2198fce850b0a14009510188c6213433150ff87d20f9c03950fd87ea0fcc03950fb88460d1287cc359060a08147fe50f790a2214c16a855f002143d63cb8799002143ce8798b010da62eda879c6c50dbe2c0a797cbbf0dbe2c2a030c0611e5d306e0308c1a9cbb018472e400380c2000a201c0610805302e0308c0a88ab018422a4a4380c2290a51dc061147528ce0308a32945f01845174a2b80c228aa50fc061143d004e030801280230184008401580c200521d6c0610759372e0308dca941701845054a0780c2281a63cc06118f1280e0308a0293eb01844fa492f80c224ba2b3c0610acd012e030804a989f0184627407380c201ca4bdc06112f51d6e030875a92eb01844ba50f1a1de2efc3fc8bbca1df20043fd8bdaa1db06645928809177943ae2ba8577187943a636281e718c60a8418d46bb80c228dc0088015002600fc35d50e78cd21b14342460f80c2183c30580729b1b17246c64feb8cd63faa872c2b103fd438e1c48e6a9dd7018400a8eeaa1c32144816834ca1bf1984332852f0ae1) (ReplayFast.packedGroup 6 0x17d4782872121ea37e2950cb4508222caa868c79510a1405e86890171e363c1280bd01718064a846018f1b0e414a9642d8b5aa5470f5c1db52a18f3243d43cb90218026408294fc2850e454a7613f87269d3305240a88e9900e545761a6834522ba00ea949c5ed252617d294dcf1b0e061e4c3904e999d32021a94ccba5179228345c150839b72420a94bc41716614a4e0cf91ce9807300c946c803096549ee4018cae9807405c941862b0c5a18c4868862124160f0424986c1096201bc296928d25261bcc8d4927b218a0bd43f28773153e216c8d68b81178e2e8c6018984953f2e0c5e48ba5250e07dc54f884aa52b2b7c2e48adaa4f748e489d877324f54a4e31686310e06431494792918026483a947c79f24fd4a363168d2b0c624a3438185f520f249f480390c4a51b17d483c927d251708bc1a6528997ca2fac587528796b2105c5a04db3a50e105c6d948f397ba2d0c8fc8aef18620d8c4794db39b662d3a943d287166d36ce6d98b52a50f2cec7238d2ea50b175c67952839e3612c429985eca5032d642078b6e988b0794593460d8c1a311293fc2ed0fc949f60088156a1a3180c62250178782336478d84b109661c0c037852d0a6643445ff901702ae00443d1927b85d61f9293cc40d16c949de93b87790eee2f0a93bcbc50f062f3293ac62d0ac1370e17d8dc2a4e70b4c16682b6a4e32cdc1ab8b1ca4df0a043934d6f834a35ba74ece9d173549ae31f926b189e213a936cba5164e2d043478aeca4d718fc2db5269a3b60a0439187270a121eea933c1a114b549961d2847a8957006428584aa87831a441e05263961a2ca478a8aeea4c3218c4308b6aa4bf1824039525d972a15cc5d2525b97262e8c5c085c317262d5c5e78ba3178e2c942b98d5b0ce20bf47af4f6d90b62d6c5e58aef16522e145cb80cb06de3db467b4e37811e38da8e4d1c9164549665e88b83174a2f247e98bd6a427174c2e28adea33f23146ad4cfb99f6467a906d0c917b6467e5ea886b16d9432667d8b6f10da2f5a52fc3d707a22c4a2ccd1db08990f061e0859914bd38de048844c9adf023c0ce8d2b0bed297e1e08533096d12ae2fb8173033a055a1e0c6910956297c78d83c080af015c5ec43c18e4e0f042fa44aba41a20049068e370956467c6b68a5f23b612b46b7925f1c6e35b452f920d233e12ac256862f1adf476c2f885ed1182055c284806d02da432440187231382484c4de885b137e1bdc6b752138bda14243ca85710cc538de52f91db233e49640d28e37002a484a92cca5f233e347c90948c191820042909d24124b612ba906ca5f233e484c4019259233e297c9098d6d24ba1ff493085ed0a124832930d259233e297c9098d6d24ba497e3fe920ea4bb496452f8d6d180200443178f1b20f949668ed8a5e9edb0bf47b651ff97ba47fc5ed5213995e474c92c92131c6e17b2909ccaf2425496e03890cca4b30b6c39052579e720054835d06b207930ee61b8c3b0bd949564de89cd13aa26ec4dc924b1305494e7b78072a4432df45828bc3173e4884573525197a22d045e48da71615370e1a98dc2a49f16fc2db85dd1f21493642d8bd1172a2e945e48b83249715cc88752498f723882923c6eb233549162e485c516e5490e9178b969d933b2459452418a4e123425752318b7248c42db523fa0f217ba606cb33181a2bf291dcf5f1ab548ce5ab8b2505fa0ed2917cb850b862e9a910c4c31e0d297e3488a5ea3ef114c56b51e9971e2e1c5988b73171a2b748fb8b90a3cf2d845ae8b671fa62daa8b8c2fd079e0ed253fc0910885297e8cf8a5f1ada29fc8b88155100630ec2f691e9084a10a43fe862d23ce44ea8f4ca5f14fe467c8b8815518760ef4401814d078235b491091e908960b3404484a700e60adc86290d30dfa202c0fe522b8f06212a910c4392441489e89d903d10be3ce2910c7fd218930ee695848d011529fe52f880314be30ec53f87fd2335485683f8b10a3af175c9194d0b9312265434291b898e721845aa4a7f94be1ff452f8d6d18764854226809105b60b5c91382cd245218ac91587e50a5a48ec258801914fe19542b186211c6a102c24986c10e06342c05f8c7308f60f348eb9221245e48f65de8bcf17b62e045d18bc721331cc484c522f90b62d645e88b41164e2e945e48b8306060d5c3c185c9098648bc18e522197ba35e491e4c73869e0e3c1cc923d18e6216c8d68b8115d63dfc9104c7397a22d045938ba517922bb43c1868f18e6212a6bccb4306ae2ca2685cd6d089a0b3471a857d0816124c88b880b043245c46dc813b02ae05c423d834f247a342c5a08d79174a2f6c5c18c2f0b9640ea91ecba7170a2f748fc85c9244148ee91286bea42b48ac61d8a5f1ada10ac3fe92151e3617b2685c85b235a2d5c592898505fa31dc685523997822f7c5d38b851c4a2f2c91bc4c3117148d609d91caa46716e42db8a5b24630424266803ea457297c3fe922aa45f3b34481522d96ca217c5e0522b98764312914c6530fc9489e0488d2b0bd9489624584d4a44702ec08751ad90b646b2910c98d18620ec44e7881317022e8c78c8bc6a43f2f443c18bc8987718bc61d521d964621ac5894c3b8bda30ec695521b8ae636621f1c6f507c54866008801ca42f27047f089bc94bf297c65791d30966467400a52158c5a483689d801123cf))))) (q (q (q (ReplayFast.packedGroup 6 0x4884660857325df2bf45ce8da7166548465bc8b8b173648445db52c58dee1ff48f788150ccd4a6e42f8b6516be2d845b39261a11a2d72197ce97065e4b0212dc1c1091a17b40e0848d0032096c93085f51e0a180441d524da49a2f3c5e38b8117262e8c338928d8f06486a930c85904b607042468019078217d47828df90c0218bc0b6926121894a0e5c985731745348e5988d2315b949e693c8b4ea4c318b423b82ed002912d612a82dc84b70704245848d07823c1415f825b0d22200c8f7883b07e60fac25a864310a200543d89282896b12d4897c52d17ba2f544328b6c8a5b498489744b58a5a1bcc25a452d8d8246a438186210c5a18ac00a82eb0fca1dcc2968bc717022e4c5d1921b8986170c90d452d8a5a492e863886316ba2d7c5b0924b16cd4a0e8ab86fea41f2c5c0f28afa896b12d43cf87e505961afa296cb8517962e9c75e8fc684b7070424682bf0bea0534782801b0782216431790c5241e0bb412d928f0a5a195487f847684b74a34317862b0036483c42c90c505da188424986c104b647bc3f287732472493491e44a7a1fe0f0a12dd28d003618bc9078859218a0bb41e084a70e0601cc87f928304b611ca946c62f00361a5425480732507431490790ff05cd464e1ee86e4a13303bc4a8504985960ada7e2c3e705cf09e41734e89967e10445b64cc1972a2e1c5b99099171927562b98a0c9307079458444b5802a0bdc25942bf9e0a412495c8014838307042f686911e3507061e08905096a07043fc82bf1d123c147e283c10926260c97889d521a61ecc316801305061a443808caf85d24bda4eaccaf0381260e36089bb138226f442e801d0dee1bc4315897f1372260c84c89d4857f0f0448281c1057e32be37b92ee98772cec5cf8d5715cd18364c782fb06a6330215fc3c1096a0afc3068fc5242d183634881c10ffa32ba0e0c4b5078207043068c3b2506442c8c983e724194a0e42c8801250530ee41d8905233518360e084b50782183461d910b23260f9c96290c498770f0425a81c10c1a30ec941c1cb0a4e32bc40190ff0c5e431261dc3c1096a070430688010c5e072c862852721fd18366f7883b0c1a30dc4df89c110b64b144de460d9bde18347e28f05011218bc907460d8bd60f1215fcee50bd64c120e5c5f5077e1c9a0e0c691251a12d49418e890bea0534782862125360afc3068c3b03821a4498183c109261b04862862d0c56004c14182ed07860f9c039852d0fca1dcc81681cb046e48e491e885b147a2a145e48ba517062c9c5e8910f0b9235ec261857b0af226644cb88770762273c44a84f119ee0112941c69125054bde10e82dca5371a4415f86fea0cf087c1a2825b03ad18361e0860c987712d461d8e891f8a3c144df808920ce26f4907886310760fac4e25067896a18bc61d44b38aa2157c3f242bf896a0f042598e2320061a4483382bf0512004c93dc1530795419e379929a857f12cc8338691096a4bdc15f927b1f89464e2f6852723254bde259919b20cf0f0483344b38d2212d497b92831e363c1498186f309663f141e08cd9262212c40388201261d4c561a9804301de21e2988c0891006483a97bc3c125ee183498853138ab6157c35f53119006466a987c62d23db47b41158012a61b09f40eb530b978a21745e54c45988a2c2a984c0890116021c924530797ae1ddc5ef530585120f2a981c80b25ed4c065b2873116d10afe4df82bf003938fe00991ed1c7e0b2c3f252ff802608a48f6d1ed00254bf639092b90f754bee317865ea5a74b4c08744b5896a1ff497b52f9845e0d1297bc69109654bd65788cf1161d35fe95c90491afd3f667ec92f387ae3c5291fd23f0b714bc637692ef8ffa12ca553c73b154d2ace0f28ab3149512d634884b4a5db16dc25c8d469b9308346e452c794be4b1c58852eb81fe296a974c62b0bd94b9e0778e64a5cb2f745e98bcb161a2e145a18ba70ce20d842e492c389864b0a971c85b24a14b0e9618812a5ab2d6c5e98bcb161a2d0c75e8303041a19c496a88a0a5c31f7423c5295a52a3dfc2e68b74a4ab004c0089254a5bf2d6c5ee8bd317be2f2c5868b8524863af459482fd06da39144e48d68a5bb28dc52d834a9f832f2c5cb8b8524862e9c75e85911f82258296dcc6d1d194b660dd90790be14b5e05d803a9d773aec5ad52d5932e4732969c1a3033617ba75ecebd172d4b4632a8476a0431e6487a90209d3318c42f88e9903261f4433150498a12412213dc27b05cf0b9c15b52cf96520da45b852cd87060044111900705d203ec8aa519d8a124672965cb9d1aca2b92964c6731db9484e9098ba31726171c5755213a4262e1c2e68adc84ef0edc1da82c304ed4a8e41192a2a58f0f745a252c58f2a215276cc8831db138260b88e08a587273c4cb90c0a5832cbc5068b389e332cbc78c8b38a57f130c3388303111905d60bd8174a56b4ad459852bd86062cfa95dce211c7a285a95ac40d16bd12d694684b5256a466a95cc72105aa1c9a95bc35706de2b5295ac62f25053f86008903d00263f8489d52b3967a2c8c1ab831ca5632e945ca8b2710ea2bb2957c7ad255b09ec39152ab82a2021a42cc62f2335183631788590c1a17b2954c62b0b6d4a9e42e8b3ca02f0ba42394d2b8ae63e5a601c7b110a118362ac8d2a896b405c3068c03100612d4657806f0bda) (q (ReplayFast.packedGroup 6 0x2e145948b9725be0f5c2e790411ed94c9e71a92e3147a2a145648bc917b62d645e88b0b17062c9c5ca82fd0f0619c41b685cf1ad227244e789c7196624e44cb8c9f1da615d42b98d4722fa3c7443b8ba509823bdc5fb90411096063c91152e390b62f1c5e78b0917022c945ab8b930f060f5c17e92e3117a264c9788d7b09722e8c31590410b6e16fc57585c101ce010c065836b02454b8e67c8e451e2a15cc575904117453b762fc8e352106180c6108acd14822a245e58bdd16b62f7c5e98b0d170a2ca45a18d79172e19c41eb85cf1ad227246698cf91c8a3fc44198e930aea1cdc76e4c21a106358c72892e310b6266c5e48b0b16824a1c6104d63a1062f1c5e78b09164a2cfc5ab83531b4e083420b8d6285cf0b9c8cd5325a1fe4512969c34d068a0e149694c6b87ce0aa41e142e785ce1d2c37c87610ebe0eb43ec814d218a43fc993914518d62ff46768451084a18b40094c6ba1fe053499281a5084a4ca430785f518d6005428753298c421b04315924d25c94c9e0a6925f0be14c962398477036e0e92744ce8917b9499664e8d7a97ff49945ff53239706130c5d253218f421f9298ec437086a004a173c80105cd1eee772828903ae142439182d90f750b9e173919aa61b17c42f6814d0a0601ca948c34f068942960aa8c371f42497a349cfa10d25404e1f38df726191a4e00183c485cf1a4c7e3930305ce44ec3188fc7260644ec0a99013084e4312173c2e70d263f1c981863125210b9e34986f9263a20247e393031dd6054c85285f10bee1414862925f084e0b9a852cfc726063bac0a985f7010636dc8524eeb80223baa98ec80926394c7e68f89c0a63b1a4c9818fc70df2431442d821917922c2c5c1903d06da054c21381b5198e069c5ca80e70b9e35a491189c7020209045d2931b8ae6363298cc013002a004489085c913714c5e1a689c2a623476c6ff525f8c0a497a987c5db0cb94c0e8ed9068a5ef020c2df50a5a0d24b140a99013a02642947d0918ca0d31e6483452c5802a296c82e4fc78a121e5c39046938df21b043498621258a2f2c5e98bdd161a19c4862862d0c5618c489d82ed1f8e201c75e4fc797962e145d384c30b9228347e3897312021dcc456899713a21f948e688130ac608f4279515988464562660c42519814b1696286930c421b04403924ca58b18ac34948f7914623dc1724693900e1a4a932c5070115370e283801499db0f141e482d305191a4e37c86c10d26431467689cb0ade17c40a68dc300e533b6862869323aa1be41d486c125d240ac27b80830b7e16dc07385c1101208649328bcb172e2f745868b8519da2bba932d22314722a045e38b9316122e045ed8bcf15d61e0c338836b0086032c09188bd117e32cc4cf89970e221c5c9788d411e3a20b439c8f9f097a3b4c43d88f0a447216c5ca8bc916162e0c5768ced86da010c67b80cb19d948861a982fb041a2afa815c5db1eb93f2e15884088d271be436086050c1201cc86286931b87202486282e70816108c972924d1082370c8398b249b87370c42d8e5117922f445858b8316822e9433882fb1f95370e5e38b0917022f3c5d18b3f0ce2130c6e142e785e643fc9108477205606d47d083c3244609f415282e706991a4e40486050c1201cc37c92650b6e020c26686931bf14996302860900e60bcc87f92c50cb2176c2119264899b17dc0aa827d04f200fc2668532a5e32f1c6a38bce8d2340f48258eea8a6700540a985f684b716dc2ed8da28383096c0e085330d2212da173c2e704654bbe7178ebaa58b182432c8f7300e5471e57e8b9d173e2ccc10691c6a51b196c23b527595f60834598523997a6217c5b4522185e643fc23b8473037a0e92900d1c70d56130c5be51ef8ada49d28f3c66903ed412601f803b0b7937e617990ff056d32d687f83c68b0735ec2618cb4891b079471c43c1968e2be45bd8b2f1b922d72197c2d505a21afa173c2d12091096e30181c18382123412d87f90bda0f0448282e7065e070412d83c10ffa123400c869123de434c2c185f49a1746a468545839bf2160c0b6881b0ccd46de3168631002946868f38b6885cf070424685f5029a3c1419782bf04b60f04482862d0c56005486991b70ffa0b9c8f784930d8246845cb8bd317823af49218b290cd6477c40a80cb0cce47c60de8aeea343434c17387fd23de18844078019102a205c0cc86670d2a06f41e68a831a0246f442e8b95174a46846c151bd97222e8459e8d5715d146de1f283930d2b0f0c164847289532df45828b9f16422e3c57385731d62024a173c695095243fc173807299830bb423b45839c1237e2197c25b0ff20704246863104b61bdc19787fd23e10cbe0e0848d0c6218b400a92b90c560f0412d89050de21bf437b86210032124c36092c50ffa0cbc2c1920117bd160e8d4857f17a22e0c5ca8bc9251a2e922bfc85f16ca2d7c5b08b671cce2d72197c6550752475431082ed037a1ffc3f28a830ee640b491c834d23520a648de89e9109615fc3fa8583236e33044c2898d18ce09041d8832f24233ac45ba85d115bd3ac62e185c715b50cbe91092ef0fea0cba2c1cb7917362edc7588ae28aff46a490892f1236e26144c688a9197a33042b9857f0b062dd44938ade998333045c752f196f22e2c2e88ae2a42346a490891b7130a263463388a90762) (ReplayFast.packedGroup 6 0x4dce69e87f101450c5618a8590a6e34cd49b7536d85e24db29b7c2f5071e443423953358ade4cd29b6c38f07ee11ca9b5c5950b1a0334696536985023fb413f89bea6cf44349ab5365986e01c41f681f3056e09f413c85f10bda054c6e1808b0a1d4d8e92f93618cc605b42f8535f9f8e35660098799253d287e28584911ab2287a74cc06d00e2180c6638d1f1d32055c87a92ad118109fe0f6827f056d4d760f982f100da01c41c7910d26a24d5c13d8325118203829adc04509e94d660da865b21ea1f929abc39926ab06f423d53538a1627da9a8c1b519b94d3e5e48b83172a1284873534d82ee198a772c5051dc94276852909d00214d2e2858fc7260614ca9a4c14d0bed4d1e0a685f0a68b268462953439dca37bc28290fea6831e3426386a4a67f10942138eeaa67b10dc21a8eea8c1f183c8854eed80223bb299dd1dd103e2dbc81e90ff0f320bb421290b308ed4cde1e283c3029a4cda99ac74f03824cd23c7c20b0f1e0ca299cc5230d094cde1408072a66b1d3c28286050a71344636084931a220702551c2a515454cce25187410d094cc62a28480a6570fac41d5327832605b40df52e385f624e249fc93f09494b260f28fea824b039c092514da29a2b742ea8b72a4ff2f146a08bcca26f44d41a351058b82497c330865f037640862b78072a03b2d1c2e78b489f6f2d443c18b5285cf20041734efd860645c46988189016230f2774c6310be1382e27b871085cf0b9c8cd4c2181f600ea4becaad14d221fa470c6730d490cce2e484c30666382a313cb1506ae2cba1dccb1706ae2cc2173c2e7077220245ef8b5b10462e1437c8b0d17ba2f2c5448a41159a1b0459482fd07ae0db43138807172e173c40989c9196633e418e8e9324c603148208ebd1272028c96448cd8cba2bba313cb0d16520db45ad83d705fa2e145e58a8914822b340268b43041a201c5cb85cf102627244e789c7196633e44cb8c071d0a31a418e8e9324c6254472681db017e039c75d81bd0262176c5d38ebd239a3edc051889a877320241dc451990b6497c31589c1029617c21dcc2e723ba30843a586f9009a1b041dc8bc717b62c245c08b2516ae0f5c17e90c50c4e25f44668ba30986408477e890708ae2654470836b15d606f477488410b4e15cc28c4ee9869e130c70586ab01ce08e4774812e9dfb2c945ab82fd1f8e248c4f49233076604ec13687230ee61f443cc884b1dd6188421681b5034e331c33280ff0bc923365928b5705fa2e04584862b2082233457589031216201c021836b1dfa31dc6758b932466032c09d81230bee039c97b497d964a2d5c5ed83d716121d2c7e3840b108a210c4be8ba3204240741a7836b15d606f423c847505da0bcc2038eeb02e218c488250218b86146280ec4c305fa0f5c5628a8114723b344b08903128a0c744038b931d2603148898dab259125f62058b2505fa2c245628a8114721d2c7e3862b2082233457589091216010c1b588ad132e33ac78e897d0d56080c77e84f30ac645241a68eeb22da49fa4afc88512be4b8a77ec5d10a3125f625c84c1097a16dc2df8ef70b82039c80e88768c4f2d5c59282fd17b60f5c5848bc7150228e48ee8fc7167e083420b83531c9a244448a8c2519f224844cb89e918d20c7491983b303b602ac1368c110e461dcc81086ab1096060426184c1097a189c43e897c91c3130c4a4890712ca0bf41eb8ac5150228e418e880717263a4c2e185731b56031496488aa919b41045758f150a33201c5c943b985ce4774610874b1f8e1c1c37c87bf0d82431410c886310b628f45428ac917922d645858b8305fa0db499788131392273c4e38cf91242265c60382411cd24cc428c8ba5098623343b9884310821e3439192990b5a3c4c13687f10af60ee435481891cdd233626182411d9a3c740fb8e0b0d56211431286230ce6082c03f8efd1cdd14661b68813139233e47348b8317922b245428a3d0c56410457689e30a321dcc3c6878f0e4223342858083030216fc89b932a8a33010c2cf836d1026274467589c7193e273c4cb88ad15922a1451e851910962384972887f098214fe29f84f2a5cb063c99348e18572082c81e86ab021612e4470451986da204c4e789971e3a272467c89e3008639a44e88ceb115a106420d88cd098213c427986a50a3219cc786889b10f6233c06081ad024d2336021836d1026274467589cf191a221403f88a312be23f446692e505ca06b425e824913e60304737533196824a1c616532f8baa17242e78aed174a2e54315860320554cb61eb82fd07654cae94f803aa6530db41bb8ad2857b082c15e4c2190123082993c18702494b961bb80431026273c45692e389e213cc28c8568a5bf080c1a252238c4a212a895c51100e5377e2058dde9dbb2bd41b08b2a98431b0417386f91dba30845ee8b0d170a2ca41b692232256272440985d50b922bbc8208ba6a2572ca45ef8b5b07ae0bf467c912b100e4b7a895c62b25d241040419263225616da911cbdf16522d6c1eb8b8517ba1b048628edd25ca18ac974902b0be2020c5778f910baa16f42eb8f6c984330849718bdb17a22c2c5c18b2706da488c40985d50b922bb48208ba4a4472f243c18b83139e265c6a38d7b09722e9431590410b7e16dc07385c10bae488a971c80725c53b762fc8edd0c064c9c5ee8b5b17be))) (q (q (ReplayFast.packedGroup 6 0xbd45e486690d824d5c57688870c4218ac3168631174a40f42618a1308f611cc212842b05b6477454f90b3243d284e1a7838310262d044e382411c91221e42d90c505ce09ec5df870305ea4d5c5768b83265e2f2433486c1110e487c4058b2719ee273c4cb81f726fa2e92443c85b05ea4d5c5768bbf17064cbc5e486690c062b245428a3d0d824df45d284c3110e47745ac880b164e0dbc67b82fd1392273c4e38939132e301c12085790d4a4d0467288431082080c6c785ad1682039c1c18348910f0bd461b931f221510160f2836d06363a0c4848903139230c44548ce91025072e3a68fc7080a20ec2fa8f0503964ae41ff927c84f7309c13d8621110e0b9c36088050c5618b43188a130432441492583cd07d627d441b856f038214e4281924d0e06495417a91f30fca40b46429083251206f4236804b256e09840ec8dd110254a2617a8f7b08f20e642f24c7198e236b2926c5c1242606f47bd524b910e309c509827b0c560b9c41d87d90fae280c0dd86670e064d5c2f25105a66a1d348a14a1384f618c4316862b184e188444382e710c62d945af8b6716c23ce42e28573249619a4402886316261b043a693810f3220ec8ed872321860a9c760882705fa284c49c8b2d13924452613c27b0c421b04315924d218a09ec316885b0c6240f41768b950c562e942b985c505ce2efc5e486690c42218c99a933b0f3242cc8388b590e062e0c261888d05fa08648868cdc938b1c446288984880b1d34282914284f709ec44384050be217b42cb8c27010620ec1f589f507fe41e42b785bf13951d962b98b308b2f1d941fe883a880b09ec402888705ce218c5b28b670cd2165c28c90c7104a1c0c4e28c27107610140b88002984f1f5c9b18a02938b2d7c5ae85cf0cd2201458986c1186e4d1c9c28a0321b215bc2f885ed107627140a983bf077a13fc8338e3f165a4a240ec82fb222a3a0c4e44519a66a1d3403985191075165e4028b1316ce2d7c360806d0eca20ec1f985f10bda430c83c882705fa0a44863878316ba020c2df8b610ae63b446bd42918eca20ec1f9806d0be241e41538d1f1f8e1c8c26b87d10f3216fc331865f24fa06cc2f2427b910e0b9c42d90c517922efc5ca86690b2e47745ac827b05222f447f18b83220a309c9b291850ade272c331902b036a118c0258aed269e0e3c2b78b8305ea1b040e085390fca13fc281902d04c207640f78c65138230c453789cf16820d8c4095365894219a45648a85147a1b04039910d03762c9c33182fd0d02158c8c38aed20562e92613d10517060bd45e88b59172a0b9c5df8bc915922a1451e86c126ae2bb461381bb00e615bc4e58d2d164e1a063408cf7188e1ed2696c2f5071e11cc696934f8a564ba2696c56f038214e43f291f309fe1ef2613c2f526ae2bb45ac8ac9150a28f423d8cdd069e0e0c593881321061a0406589c907a6309a148c27b05ce431444393351a3e01cc38181bb26c619843eb87d1052214660b885f08523431417a93570bca1c8428c90a326bd09ee42d859716b247741738bbf179219a45ca8ac9150a28f486288870d820a4c038827b17a23f8c5c1932f09420a448868b2705fa1a04576902b174a23064e58563230d0a465c18bd105e60a4c5ac91dd172a2f245648a85147a4d5c0258aed0d022c9c9a8935b0522080c3958d41023a4d3a340c66905fa032c67b836f0d0227246618cf91a523a4c0078d2c85230bcc038936f03e64d6c939844d056e087c148427b96b20b9c5df8bc9172a1b043a8870317064d749978b2705fa09ec15388c1036a4e2433148c19a3e1d449af89c121ea1c8a13dc75105e619a49ab931f15da33dc1b785f11392054474188c103b209ea2cbc85b172a2f248628887186e3f8c17a8b83265e4d949c2856f1396198c97481b5261a14ac27f89c10fca40f414182db205a0f0c81583cd07ca11b40258aed164e09840658cf706de07642cb89c8a70b4d1c0395365a18a216c7f18b83265e0bd44438c3705ce2efc5e486690d820f9c9ab931f23aa2f4490f93650e561f5c9a789cb130a4ba46288e0aa6cb30dc17a83e7263e2f445768071172a12843349365164e33dc4e48cc31966267c63292b103b24ba46fc84f704da1c5a98fc06d140e09fc98f4fe385ce1c0a443c6071fc618842fc82e710b62f245df8b950c562e944438b82a0e343fc21284769fc7181c1738703270a17e442d86c1218a28f45428ac917922efc5c18b9523ba181492f82f5265e19a42508293270e2f4490f8fe3221a2c9c3b48aed20e2264c4e481f7222a2e948208b409fc72e0c9ab804b15da1da4593838f03e64d6c1928203017e3f8c6a0538797064cbc17a925f0c122d645e485f9140e4e1c59382fd0ed22bb49ab82a70cba2e942b9923a8cbb176c32e93898fa21c8a9c3c609140e0bd492f860526de443466e84ab04fe4d644e04e83998633e47418938a70b216c30382e70e0617e48628bc9177e2e0c5ca86090c0a497c17a932f21fe12849ab804b15da1da4593936f071e07cc9ad8423084a0c9411a9383802e03823b4ccf701961da44e4535b871e07cc1304895912a4d6a9c0c74d266a4dfe87e883a916f102c207841716da2cfc4fa8383116d4df6301862b26f7175c9bcd2e9010616da9bbc09d012e2ab426184f2a6eb108c99bd0ff266d15262a485411b51) (ReplayFast.packedGroup 6 0x20613d8bc705ce2ef433480811056087408d84b5100627d441c83eb16ae0fec10c82fd03962f3c3c188271726113c3108ac515021efc315862d0c6221c45d1924d1dd627b42b99113057224e426389e71146180620d884a896b18841e686690d822db4402862b0c5a18c45928ba31dd612d45ab8827081e0bf428c90c70f06212c4f489951af62e0228cc74d0f32200c3918b9304da15cc90483b2896b181c87e88370ade07048f985390bd60f2c16a82c90fc9087608d808105ce09ec10e83fb07d627d41fe83ff107220dc00185ed039641e427f85250d82198c0de81b508da118c23786011dd60d1c3f280171ac60b648729154843b046c040827b178e0b9c5b68607043a2d5c413840f0a32200c14890c70f0612d228cc7d7269a280a25ac805164a2d5c17e8607178e1b042f885ed1d4a05c483c808312462e042df89951af62e8a148c2910a3108765de8805164a181c5b683cd178e19a436083f321fa0fd461b880321b2000c2f68b93137e0efc1de815309fe1c0c5c08013043a419c0eb84a1167e07643448cb1159d046e04082e704f62ef45e386690d82200c5c984b5100a08646e886210c0e20ec0e5872b0ec6280c5e788250f063a645ab8eef161222dc5c0884b0942046a777c2fd178e2f3c3c188250cd22b1451c890f130a327c6338c511152212c9788d410e2215dc2ba841b0a8639ba74cc14d0bea155c99f83c49ba304a40404a9f85f6209433481e506a6369c44bce83132504a6303883b0fae04a450144b590062e4c5b68607100a20ec59287d70e9a280c86388250f0604a4310862b0c5a18c45d18eeb0ae609fc5ab840f05fa348213fccf5029a09d616983c48253181c9b0408185ce09ec5de8bc70cd21b048628bdb103e09fc44b86210c5618b43188ba31dd60ae417687031702399c2618b9301022f3c91e92f10e621e0c24b8993132e330c4cf89eb1fd61c4c42581d9052a0714205827516ae105c59f8383259a088c803847904c204a45414275950228e41d483e504ea2c9447a88810af60c0445040818c062e04318862d1dd60bb43158ba30c424cd43cc832b221a2c9454f8aeb1efe374450381710bea1c7404084b508f10206205842b0101374630181c1245216740bd8723054e463254fc32b0c060bb46e849c585fa22a244bc27f079a09ec5ed881f218a0b9c5de8bc7158a28e43608b81153e2f3c3988783112e2f1c5e78783177a1cc45c0881f0cd20f9c87f859924be15bc5c989cb09424ba48d684f71389225e5ab88970b322e4a44bc7830e62207c33484a1159646b426084bd130a30c462889e10e221c4c419826f0bfa17ec44b4c1187ce43fc92f8e16953f431413d827f266a2a7c0dd81b5140e01cc9af82a7182226fc87a897a953f09ec5e382e7177a431413f8b8117b62a7c5c9908d17464cd487f8e9925d217c40418a1f82e2287a74cc27b178e0b9c5de90c504fe2e045ed8a9f172642345d1933521fe2d5c8868b2505fa1c1c38182f5079a207c3348a8114721b042fc860924be281c14982a7056219740258aeb0196249c4b0896712d631dc4548c31121a15dc2ba8c65063a077c1a78355110211e41308b3f11ea10b408f82770276231a443c5730cd2262422b8995115634bc2a58d271a820c2c24d8e6e84ff4314173827b178e1b0413f86210c5618b43188ba31dd60bb43818b8126ae130c0258aeb1efe221c5e787830b06039c0779007167d221e318862d1dd60bb49ab8aeb0c562e8c310888706562c9423d84770706102c040cb3f01021a3a195c2ed0f3242ca13fc27f04f62f6c40f90c505ce2ef45e386c10e060cac5e787310f0616665c08603177a2f1c33485ed26fa13dc5d1871122fe35ea195c2f50c064cd419585f10b3206ec5038e9900e5166617a847b08ee198c1c1819d0fae166213fc27b178e09fc5e7878305ce2ef45ed8b93218a1b043818b8105ea4d5c250804b15d646b491e85d1130a26346338c51197a3504629820309ee4ba42fc925f0b2a4d6c0658b2499d317b42ac87e521ba473c2f8433b92320cea509c279078509fe13d8b9317b60b9c5de8bc70d8209fc310862b1746399c5c0427fa66a09ec5c98bdb103e43141738bbd178e19a43818b81096e0bd49ab84a1211a012c5758ba30ba20cac5ab827f25d246742f880830276221c59280cb142606ec50fd0790b7d284e17e83d708f611dc1a7840b063a3bbc8e5488785ea4cd49b88cdd26a2047c0dd935b00e509fe17a832b16ae4d5c57586c10bf2182492f8a0704fe12ac59283d701960bf42ca896112d6319c4868a1f063a26fc1a7935908f512ae92f82f50c12281c13f937119ba4d6c255935900790cae1958d1f22161d449b4432b8c12497c503934b26d109ee13d880304f6216c17386c1218a2f243818b83265e221c67486210c5618b43188ba5207a130c50991d517a2487c6bd85831d9a265c07389c713d6401c409884b06562d02509c6310c5a40f43158ba50c422e0c99782f50c061b0499a8799221a42cc5938a1315da37462f083990cce11e43eb91da9427130c67b8a13138e11e48bc8c0708161a3c5a04ce9910e431442d827b17064cbc3018bc90d822a7c5e8921f10162c9c9be8ba51af6265c4e78cf715da309e2f08f5c953f4cd466390ff221a05c42038a071d31221e862885b05ce2efc5c1932f0e06)) (q (ReplayFast.packedGroup 6 0x130c88d5183a2ca214c2208eeaa2cb10fc429511b9b9230fc8604e1b887a42940434d498be2198c0b6c19302da49f2670cce1139617b42b7856d1c35338692f86090c0a1d841798ce11a9144163e887a30cc6065c22151018a5217da87ac8232659437619686a8895714242554fb986060f5c7dc50d9940e3f1a833cdc9167d40ae220843f235e3baa4e2c829138904a631781290c0e27d442788530ade4402803c30312713fb621891569d4b1b04429884f08663a922d2c9c7180e273c4cb89c906c2083418185a49fc70db45294fc1972a17145d24ab995724ddc5524f7f802600544bf49dd8e6a27727aecf5d16f13db63548331115138fe3038e3e9ebb2edc5c589d517353bbe5b98b75162a15cc4e24ee596a22d2c5a391c314193a963b987a32046004c0088015224226e48f3897e9d332e345c391e716e5395e04780910f42110c42a4d49a4fa00546a44e3fa35e213c42987cb0f4620ec4028dcd0bda35b470dcdc30a1d26f631f89bd235e214c3d18d112589358e8d78d629bd32d3c5a98b4716921cc468d4dd1887e21426b1c84f10a61e8c696c4412079344631f81a1033a4bdc2fb4ce98376198a608c39908f127b621d8a2b01110afe28582be937b18fc42749758866191442a48f3887a47ac00a80111399233639e8d13001e0c7c73e86830b210b9e06280688357060c0d5400385ce000c37f48c18cd2230225ac75b0c2625d425a48c198c601a434248b7879a20ea438c7f51a1120e6588836f15ad1c561408fec8d030bbc239465d85a2075411a460f904e395a25ac14d1c3633d2255c9f70c1d10161ab8cda877f0da4569411b9bd22e42040cba110ba2e92001c2e70d8202045ee8bc10006188408d8803100a460c594862b170a2e5c2508bcb0cd22e9c7e089d512de240466189d118ca0c5c40942918706108c1a5421d815e034208dc0811fc62e145ef80030c420b9c5e08bdd17961b04315862d0c622e9c89d85c91cce2e5c08d8a8716b6431410e8813069e202c5948d79080a47c48bc421d8c5a18c489d8b85179618ac5d384c30b9218844e489c719f2090450685ad0fea039c4059007165235e41eb8405063a2bbc05f85e1222d046e7f18081000618b4318913b05d62e145ee862b174e172431082e717822f2c33486c1218a109408d8813069e11e423981bd07ca2bbc1b78b28823710945c28bcb174e130c5208acd139e271c4cb82411d9a473478985ad0ee6080c07382dd001a0a1c5a18bd30f0a310a001c0810236000c4028b2910062e5c1738bc117962f745448a41159a1b04303812905220fac4fa920b17a62d6c2b78663077e06f457786811709046e10e808102362d6c5ef8a8700060b9c5e08bdd0c062e144058b29080a309c577440585fa0f5c3018bcb0cd22a245208acd0d820dbc2ea88131392330c67c89391a2234f48748f8b13c631a418e8d1303be02fc4ed859d0af2175c5d3421d843a02045cb811b16b62f7c543800305ce2f045e5866917ba1b045c285cf0942101459482fd095640ac4608ba689572d6c59483d7172e2e142e78f6c880b02045cb82e71782000c08d821d0e062e142508bdd0b9e2f2c33486c1080a30c44e788130956443499a856f0cc606f40da846311e617b4642911b09fe28da255c003071e0bd40408bdd26a233749ab847303762bbc1b18b43085644ec2b689cb233a34b46748072880b2e5c5e08b8509421b0468d91f90e564cd49ae910d00e606ec66e421d81022e5c08d8b5b17be2a1c00182e717822f2c3348bdd0d8217e410e8b2907ae0bf42028b0d170a173c250876915de12ac17a8bc117961b0492f9357054e0ad4820865d168647e4623911489572e5c5d38ebd24750fc673e916513b508760408b970236000c1738bc1179619a45ee86c10c12181492f910d05e63f8c9a8838f19ba07cc9ab8b850cb20c94025914d094202fc07084ab11e6477c00b92cd24623af208dc08117be000c1738bc117ba2f2c360821d186e046c8d18e2517a60fc42f885ed0e062e149be82f5174e17244058b29096a43fc608856f0a5606f43f28aef0ee6499467b44b590162ca45c28ba70b9213dc0a98bcb0cd24d5c5778cf71392273c661899f132e1a1c38a91cd03b209b410183c303ae10946e189bc87e302045ef82e70006087408d8e2517822f2c3348bdd0d822e5c1f88b290e060bd45c285cf1a3630c44e7881319ee0d3c6bc8aef084637ea1f8c081172e0b9c001821d02362f045ee86c107ca3f8c17a838f26ae2e141f88472843b020400182e717822f745e585f90c0a497c30190ff05e62e5c10e8b290e064d5c5c28aef229a12843b4421d81020b9c001860524be08743018b9705e643fc5e08bdd0d823f8c9b69357170a0fc6211914d094223ca08dcc370236347c87f89bd0e9e3b9210ec3e70ea20a049a5821d07910efe2e085d31199000e173808117822f2c3348bdd0d82431425a800316b6181c4028b29259e0bf440185f10bda2e5c148817120f2020c9058b850b7e173c75e8bf2800712d41e690c501022dc41738bdd0d820fcc87e83f507e224bc86c876316524b3c61b81c1137a15bc001865f0a721c0c1df83bd02a6170427f90671c7e204c5a181d9139233e456744b58252431213dc281079108762f48155253a26f208dcc371a3e26f41448def079206740a68a0726bd) (ReplayFast.packedGroup 6 0x2dcc5a3888724be0bcc7b782b508f606f456d87ff162a3bbc4b085f91f4d221e3988b47154a286432f85c10bc62b6c2f6888709ee4d128b2c7fd03ee39d44c98b8f15f6330c882c73121bb243c0cc508f82521ff42b686f723521bf43608e57209639d4752cb7d0f062e1273ac5730b8612848468ea5210e2c342fc89470cbe39d42f18aeea09746c45e04ea5997e42347124e57971e1e0c5cb4d638c0a13fc2f649bd82521ff4094884f0f461dcc8d789bd10a61bdc36085991cae358c22091d122a6408c8908011137225fc4dd89cd098612848474e578dee1f443d18773235238d437e86c1220a110c2fc81970cca17042f18ea51b1e395c3fa88c515ea2d1c59591f716892316462830316822cdc5978e47094248da6c7d1a91c6a2d445e18d8f17913a963b98b75174a2e1c5cd91c7201a12844b689929caf395c2b988c52385395e45087f7132e24640fb83c0918b2d7c5b98b31231a2bea2ccc43323be408c8908013002200544dc897f137627342618731159504a60018129118a1a7c2cc4e3f909e214c3d5931e99c30aac1588476918b000c462920d025249346708de9a63e2412670c003025223149268c43a41a2414579c4310866477c0098011002a412a462c1290d3e000a2d2c86916c10cc62e288c51aa504a619881290b33200437f412980060cc40948e3e86630cc40018599230637a462143318b321b040019183137a37a41988af31c6a2d645d28bc917a23f045a08b0b0ce20d842d2881295e7000c2cc91831bd20cc438189bd10d22bcc5b391a312ea1e847dd902295e716644348003230637a41988703137a1b045798b9f23fa2cec5828b6906c208344ba88130ee6273c4cb920095e7000c2cc91831bd20cc44de86c10ce22bcc5a58af51dba2d1c80e92c316552bce2cc88690006460c6f48331137a38d43608af316c2395c5964af3800616648c18de906621c0c4de87bf1c6a1b044ba8773101239448418af316ea471c5c385cf22cd2bce72b8be916622a6452a8b2f15e615cc7524975a34625d46704ea5898619c445088a91c8a22344568997138e25bc8be86a91026152c6c6823d031e257a72bc6710606395c2b985c5114222a47228997138e25bc409836121ba2be272bcafb16e60d842d285c9102537a66b188691d490cc61988c43a306000c3018c431cae213c3d187d11a91310e30191a3109e1f443d08d48866316648c186f92352000c4de8e350d8245946218b4b16a22d648e18de9168e2d3c434898509863a94633824111522cac67283311b19459637c91a9137a1b045c78bc317a22e7c8fe8b7d177215cc43484c309423a948438b3b12de264c4e48d8d19ca0cb44094c438b32460c37c91a9000626f471a86c118862efc5d28a3d1592358c5ca8fc11682473c5c184a10ae60c0c4c289610d1216342c88f971a520a7c78cc16913fd310e2cc91830df246a400189bd1c6a1b044348ea51886363e5db8b8d173a2dec6c78b389d4b247c8b28853235e110479c4c438b3221a48c186f92352000c4de8e350d82310c5b28b61165a2d745af8d8f8e6212841818d2a988716648c186f92352000c4de8e350d82310c5f48e4716622ccc59b8b2f1a3632fc250898d0bf20ec44e585631e31310e00189bd269a0bd437c86c10606310c5ba8b871736173c3988d1b1862273c409911506c62c649b38ade9887000c4de934d05ea468c37c86c1188615cc72291af13263a92621cb8b143a2aa45b985c9188615e49a78813139e271c4cb8e990ee6301c50e885512ea102c914853b1b1d4d3e1b183b926ce2b729a6c56f0c0a272a621c4c30b921cc47228f9712de264c24b8d8d0a96310c67250dd898643746c6532f8ade44328c1c5991c6a000c906932f2512247c99f918326972d544338b58a67f2f344338bd0a3074ce43609182a67749544ba5339978a219c5e451838ce2460c4338ba5172a2d045c1857306064cb62618d7ca3072e8459e9007172247148d585c512de264c4e485ab21ba204a2ccce35179e4cb42cc9183100e1c0a99ac3531649460e2cc8b09000626f45d18bc70ce22e4c2b98003137a2e8c5e38b571702130c8d79183167e46b61818ed12181166600189bd17462f1c3388bdb16ae1b0437c8b81177a1cc48d68b931aaa16628d6c4c30ae612845658f970ee60c0c8d68b3ea65b2f6c5e78b571c6a000c67d8bd5123e2cfc997932d25134a24427532f900e1bfa996cba306062f1c3608b930ae635f42618b809c0717b470185f685cf03341734fa581e203147d2531f886210cc7754e959d2a2e8a97bcb5f1626342456c52f18ab2143a6e4cb6b167a372458352e9973e30bc573503f909e181c2f68559207e214a6c7cb8d14ca2aa45c38d8f166129fe0478a7ea59b19a45b3529d8a3e4ce2944d0d7207e116a93ec55d0ab212440455255811e02343db524d8f56142491dd23b2497497c2f64e2d8f5638b291ed25f214617b286bc55d21ad369605d8da50bee14a42f84e198ce2386291dc50913ed48c616d84332453432c8118015002644840088dcf104627344bf83030ae619a44544d2d90a60b6c69651f98a12295a8f8c197034204da827c303209d401e8e290071679477e21884332079473e5ac8b95174a2d042b98303115147365ca8ba51f4e2c9a8d6d02b10a1419e8338bc6a3471e8c2188854a31b)))) (q (q (ReplayFast.packedGroup 6 0x46ac56553619e82243a918ca8724624d76334885d0e762e5c5c28ebd26b312847cb535197422e445dd8cbf16fd46fe8df8bc0a68b28f45648bd7177e2e0c5d29345110d4d3e16b8234a68b2f5c3bc8bdea62b28f45648bd7177e2e545c1888717494bce51e8ac917ae2efc5ca8b8317be2e943bc8886a39b473457652e18a6e1dc296fcb97174e258c57752d5a4ee1dd45e9433b841a0cea961c01324313ec67d886a4a52f14942b84d1190a64a244278d1120b60b6c962523789422e12443c5730942170c8f3923713261cfc39e8886a37f2e5c5c284a1237d49864358b64a49b2eec918c85d1781480e901886b16b9480e39d84a1246e480a914cb55174247145bf91ab15d22cf44118dd7200e25ba900cfbb246200540098011130a00744dc8da11399477e5d08bd9172242345bf51058a0a18142f650a99dde2d6a827c853109e1eac8ef4fd990a6213c21884330f563dfe0088f7e9ddf21745aa43ab82521ff47778bc902520eac34f8fb923722d4458f83d705fa04a437b8bb716f62e342508bcb0dfa2c0c5ce8d7115ca47f47b34eef82521ff409486f707561a7c7778bc10cd22f7c5438b5b170a1bf458686c1172e46e475e87ff21522ca2777c1290ffa04a437b8eef177e19a45c18b5907561a7c8ee86fd0d822e548dc8ba50ae61ffc5938c4505fa413a7dcc7ff02513bbe09487fd02520eac34f91dd0dee46e442f8eef16ca2d7c7add26116c13bbe09491b90dfa1bdc7778b7917162d3c5808b9b0ae63d6c3ff8fb9163a2b8c17e8fd89eb71bdc5bc8b9b09861bf45808b3722ca105c106833b15c53bbe09491b91dde2d2c5a4908d168d3bbe33486fd0d823d6c3ff8fb91b122be45b98eef162a2b6c48182fd25e536263349105143b130c8468d89143a2aa45328afb162e2b741b58a531212240c4cb8edb1082479a7adc6690dfa1b048b28f5b2307460c691c6690986423457d8b3124ea2b7418190c106be30fc69151fd9f72459219dcdd701de0d7c19d8976a3ef240c52551bb90be2d7a7eac3031fa9460e57e8b8716662b7c25085d11171459e57d8b3124ea2c5c907931515b9459637e804d073a06f42f181370cca02dc0d092e0a20b2bf45c38adf16320bf41eb90dd86d61b92854c2fd03ca413e454898518c93ee61c386fd009a06f42f181370272198407d860901c53d6e56d8af916e62dd459780ef0ae60c0c1068fab217936262e185cb15b926f67ad8afc9173010c20b835f1b110eae09487fd075626f445c8fb797962f247b3c85f16cd22e609486f7075626f437e86c1237222e273ac2fd079e1b9245cd1a91cbe39d45d28bdf17a228f45648b83177e15cc2e184c3243e128445c86a50e661cd44c988879966221c6ad4e759a1648b472f8e7517a642345cf4e759cea2d8478cc85f174d39d62508d91131a0ec48d485c3098613ac2b18e749cbf2e546d9cb5f10be2e5a685cb8519ab217c5ae4a1990be2d924bec4a1237515a65a48b8f16622e2c57d8b170e623ee2289c51312b615a22b0c01902190eae4de81290dfa1bdc36091b907561ff42b08ba7173a2dd45d28b9f170e2e6c8c684a11b22261463391c71a820e1c96f4561a35238d48b391a91c6a15841c3897d16b22f7c5e88b951706487c6bd85730b86130c4c9878f0c1e039c66a8b2692fb46a44be8af916fa2dcc5a38b790ae6423c39888a9130a43724bec3872352130c4be81f7132626646618901143215cc2e18e5f0b5528665c78b8b220a2bea4bec4c32352395c2b985c31cbe1e3e96f8fb28ac346a471a8fb725aa28647b3928703ee264c4cb8cc31b6615842b984a1215222822b0d29716910eae4de8129237238d437e86f70d82102c3fe904f0a7615843b983ab174e2d2c57e8b9d16ea2e945cf8b8717361cc42508d911a16261449189e918ce212c3c7897d0316472c0cc43ab82521b0437b87fd235238d48b386c102521bdc37e89bd23721ff482785610ee615b471a83ab17a228f45648b9517062efc6bd85730b8612844c9923719661ccc39a858d110f3c642c843ab82521bdc8d486fd0d82460c8b28af916fa2e145b98b470e6215cc44385f9220a26146188c511152278438983ab106545968d49164a09f46a48278b9d16ea2e945cf8b871736463439884a10d0a261463391c7085610b489051b98bb246b667985b70106380a827c40b2352167c8278fb71b1d413e71a842b085a44d4865903d0026004400a8a97139a26e44bf89bb05fa15cc25087311f2d3ede2cf91a91c6a4b5450c8f6703ee3edc4c98b59172a413c5a04f6795f22df45b98b47165e15cc7b38da69f6f07dc4c9899b132e24644f5884b1f6e15cc846893921532cdc1818b4e9f6f2d24598927506060cf42d188a09433395c7528fb70f0615cc2618b05235a2cea2b0c9bd02521bdc360856d0ffa28648dc8ba716ea2e945cf8b8717361cc42508d0b13422e745cf8731231a2b2c25c90a90ac146e62ec8cf30b6e1554701518d974e1e0c5cf4a1982521bdc3fe91a91c6a1b0450c916796a22edc5e18b8d16f62f24398857309423e5c847c2fd033128664de81290dee1ff48d48e350d8228645ac8bdf17a22e545c1921f22ce35ea50cc1291c6e1ff42b686f723521bf4360908f1432460e2cf91a917822e2c5a791b922cf15cc4c9860f033128662cf83870ffa459457c8b7d170a) (q (ReplayFast.packedGroup 6 0x1e8c86544538b8e128426184531bae2bd44b78395196621d4588433b8b3215a41a7833b176e2d9c59c8b9d081a0c0c2b98487185e2b941cf8f6712e22f2c34f8d8e890f208c48889391b6a1a7c9be433b8b3215a419d8b65166e2e6c2068303090e0e7c5808b790986446c462c85f23521a7c5e04487869e2e6c2b98ae30b8e03bc6178917120216ac2618b78867716642b4833b118a2d845ba84871e31231633488230ad204a42b988c5072e0e7c84189391222264c1e085c301c123163348823069e04a44628eb11eb63f547178d3721060c0c1ca8d23165d23164118905109e1e8c3ff81990886297c84181970cc217e44b18eb11eb50cee33488230b3215a409485e306762d8462b848710be3f52243cb33081a0c0c36384a1155a28843348823069e1a7c4278b9f0ee640346c88c0d15963e5c4c28395090e13046338c0718ee2c6477e86a68677170441185e31eb619a41a788c51faa38bc69b9083072a0cea462c669069e241434f884f08161dcc69b9083072a25344624d378ae619a449c8911132630bc0708b2e8ad32e345c58569070e0e4c1cd839d21062dcc4a6916723722e1a2b4c569207236ca2b4c56923764db45cb4569971a2d2469b8397073e46ec2b4869f172d34de5c692b517151666094881d0b8217642f1804b0b322d445a48b4f15ae470c5a38d37168a1ffc0cc8e0f01262bd269bc81d168e17645a585e315ae012c2e08d3716564db442f8b5a9a6f1b1c261866901de375c2298fb312de2bd41018cc326c2099a2ccc129103a178c02585d90b8234dc2cc87ff0332383c76d8b8d176e2b945ce8b7b160615cc049c36b01253b6e1eb82fd104617047d68a2914e22ad45c58c5915c62de45e08b0109861b541b58f1512c6240c2fc8c771db617c442292349f5b0f5c17e88230b82253450e93771f5a2e9c6c48c569f5b19a42b988a91272240c4c98f1501c22be250ec94d16e62e1c50e8b9686770cec4118669129a3f548c18b7318ae2b6c5978af90ae60c0c20b80ef06be3eb2707c2f504d209ac0e890e503fe11ec1598e0e86772e2c62c8b3715c62de45e08b010ae6105c261833a9eb72b5418193768b331764482869f109e46bc8d187730b3134de094881d0bc617649168d37171a2edc5b38ae516722e745bd83d106060d6c2508fa9033134de40e85e30b8234dc5c58b6518b22cdc5718b790ae603bc181927906b6130c7ff4d37904620742f185d90cd24ad469b8fd510be3d6a7eacebd170a2e9c5778b4309863f5269bc669104620742f185d90b82241434f884f0ee61e8c3ff8199230e110c8418a5f033a4ddc2f885f91a6e20cc1b3896320194ad65af8add256a2cc45b98b8710be0d6c18186c7172e30bc34f884f122a2e3c3b989971af548b6094881d0bc617642e087ff03324db4916937116ce4df642f8bcaa6e30bf441186691b66409c9bb836716c24dc45ae53778cd22b6c56f93718ae63b4676880e0a04f0bf452f937116c22b648138b5ca6e319a417e882326e2032c18e89031152217c75e537190be2bba9b6c9050d3e213c8d7843f088242129b4c35106aa2b629b0c1d918c9461e8418443230e0674904c4f70bed34de5a28b6516d2297c69b518793be278445589a3230e15cc5cd8c53173d461e5c58c53171d4216008801520fa4bc4037852902ae17c26ead2091bb105be181893912223752070c5730cd2228461884a10d8e479c8c386850ee6421205cc0b902de03829a8c6c91fd54c565ae8ad90196249a297c5370a5e1fa27dcc3d70dc9372636a8b00997f2c7c58b8b1d163232fc58a4ca7a6a22f121d5cb0716aa2f145dd8b2316d6329c6e4412982521fe41d54d119ebe163253fcb29170a2c3475e8fd0875704a43fe81290ff629fc5a88bc91f722c7c1eb82fd262a04a45c683ab178a1b045db8905109e2dec68884a1173a4d843d58d8f123e4d729b0c84f05b6408c2208fbb032e2ce45b390df06a2178c7d48ae4a6bb21ac5b3531594fe2f241d5930aa5e703147ed4a7f82521fec53f4c0da38e30fc606520786a60dac56a51ad8ce2416e76881f69dfb103477e4a7f82521ff41d591ad1a2246b41d586c114fe28f45648bd7177e2e545c18ba51aaa221a53fc3ab20b63ee484191ad02521b049038bbb17162d3c5bc8b37163a2e6c41184c307ae15cc6be8bb91fb22d941a8890514fe213c3d68443032e437c2f18ae301de137a903d1ad1f720eac360931525e6481c901cd5524054bce6aa92f2a62b46b47dc83ab0d82213c3b992f30e764c545a5936716914c5636083ab1f7246b4427877325e61cec429843120b6420c41192010ab217b42fc8e991abe2c645ba83d717eb2fd46d04d5f904619a42b98cbf1156357c58a4e9990462c5c74c83d71326334c419505ba35a3ee41d586c1123e416c930c905262a213a90ed261177540c639d8669104640c42b9886b243a2bdc17e9360a62b1dcc98a8441087e4d745dd8b8b169e2de458e8b9b1046130c17e85731afa2ee43d5915323a200444bf535d8ee6418c9ae92f2a6cf422c5a3535d8ee6480a979c66916aa2e848e28b7f1646208c8f382fd1da1418e9038b90a0b74a24429906320b61104962503196320bf481851ad875604a43608815235a4bcc926ca87215249348efc19905fa4d748ef5363a6c64d9642e8bbaa6c7020442e811b16fe) (ReplayFast.packedGroup 6 0x130c2e18a2303021ab46ad8ed318c2125461e8b3e90df236c19d8b9316ae0bf45d18573104624e44b788ab13421fdc49288a9120625840a08bbd178e2a045628a39179e21bc5ee878312ea27bc57581bd0cc2198c5c0934d0b8215b426189d5144616ac42286251f6643d409d80b104e609c42f788a70a1e11f443d49ef87ae208c17e80cb1f4e3c54190882d0bf617f4389829504e627f24bac8db06762e4c5d18129061e17e4304925f1f4e0eb41798aeb1c4e1f840de87bd24b60b6c249847705621a62437c8db0f7e0cec5c98b5705fa2e8c2b988231142265c454890312c20f5c0a08bbd089e2f1c5408a39061e20f46af8b3f15762bac6c785f91702496c4ba84c30b8612543b9886f0d5a3b4c4f7821110ed363e0de8d5f167e2e8c3318b8112ea154c3ea84c3263e11e486083991611050646d833b16ae0bf45d18b930ae62f1c5628a39025219ec0a0882b0c0e36d44c289611b1e2f545f1908f0bda13dc84e910513ea3d6441d8aeb0eb63c8c7d3815b094627fa84ecbd5178e40fc5e7920b1faa3c842c4c9a31141050633d82fd17462e4c2b98bc715022b1451c8bdb10460f5c45487f7114224e44c289d9123224944cb896f213a2f548ff8be30e764ccc84786851066247c2fe8589167e2264460854b230203c419e82131f6605045fb509d972642745d148db91b60cec5b68ba3172604a48648801177943264158b57178e2b1451c90c917aa21945ee8f0d0ee6221c5c050c985fa363e6c7909c91b70cec5e388db0ce22f3c86290678d3e483260ec8c911e23bcc13b48db86762d5c5d1812917260bf45ed88230ae61fdc49289191152240c5b683cf178e431490690c91abe2cfc5f59067081a2b3c6988c1d042243d47d9829503d6236c749913d91963bca864cb9305fa42761d58b80a12f24e44b784c30b56063c45089970a96416c35482c70c51423e39f81e718c505be413816e86671b4419947698b9e1da2733c6c71ccd2ae617d8ab8a0f71b1c8f34fd58f7e3f52710c7a5109e18bc31c8851034a047c35f8e2105a61ca48ed852b215941de19b80f301e2463a466c73f1199221e36c8886a0c71b1c8b3504f82aa42726d5c5c31b552afe1b58abe8437201410d5031a2ca231247bc09b11ed096e268825a8d2b109434a502b8b8a467a7f0c0151fc1409e38e909698370a2460d4af395e64322806c613268d37e60388df8812717440494d698b9e35a27ffc67122f933de2ea8cf68acb1b642b24d3185f634c2519c22f146527562e189d493db1eb44f64fd985de4d6a7eac69b25a93f1e17e92a29f73175c9544fb39046472a7d1c38322f13d6e36288129cf3176c73c4efb86da3bea51dc22f14753c661d492ee872f113c1cb43818c560e02786c62f109d3bf628a933097d70c3c5f54edb901e4a52768c83d23c93a662ad91f49cbb18d48bd44818a2a1202725c83d23b938be426913c8327064c7254df1856a39726dac2fd138a22a45e788271c7e2f726c7c829104e2f3c34f8bdc9abf40ac4294d398e963f1a69bd2cb167134d696f8b2886771fe419d4d23863a27144814cbf9be22e1a19dc7fb0675328e139851698af15ec69c4c0da562147c4ff4bf590ba2e4255cc0cb06aa3e8a52fcb430b322bba527c5e3129b0e7c40e4397a6d20d6c569433ba3720cec5df8b9517922d640948ba50ae60e5c4a68bdf23ba2e0c3639345211e0eaa4a6cbbf0cd2213c82787ff123e1dcc5c18e352106328a1cbc33b172a2d64094839717be47748698ba5177e2f245c183ab05fa15a63ff8b268757170c2b986691da10e5e687833ba3720cea1c0c5d90b7241dc844433b86760e041cb8bb717762de436683ab123e49321d5cb9b16f2130c5dd86cd171615cc5a78823166e0c0c9188d7d1fb22ee21cbc33b072e2d441d58b48872f0e0419d83970ad2247c9854569872e0cec1c08b7b178a1b646c78569261523162f1839d1039166618183d706aa3ea22b4c905109e3eec21887ab20450e5e411838106760e5c48f907523bd0e5e3348381067604a483a8397103a0e4c1ce9083245248c4482884f0862119c2a99200872f41d433488230bc648a442e873b1faa241442784310ee648042ac85ed0bf21ffc8418cbf1d32357c1eb8bf518ad0e0619d921d07020cec1cb8b51075741ec8548b4b109e1dcc9b34397867615a419d839720ea0cec86987ff24c10e5e1c0833b02520eac2f18396875719a4411922910ba1b0c9018fd4872f20741cf839720620eaa2b4d35d1789114e181835b1a690e06831833b825216641a7856906760e1c1c9839b073a46e48418381169e2cdc5cd8b1d15c62de407783d709bd0e068418875118a038633480e116ea2c647dc8afc81c319a441189710ae63ac4454893926ee2614481894512de264c69b9333192229dc55c8f330a9603848c08af91e1a2c5219dd1b90b3215a419d838107160e342298b4f118b2d2c8e18b1115ea2b5c2e38093168d114e2cc833b071a0e2c1c0856908a62edc43acb9d163e2c0c57285730b8e024c5bd44538b320cec1c08a5f10460e2c193856908a62d945278b9b163a2c042b982fd1e2a240c46288a888a7166419d8381071a15a41a7819926da409a19dc5990ad20d3c19d8b51169e470c5a28b2b0cd2114c1cb839f1622420c57a9193168d114e5a28b4b16a22b5c2298b46890f))) (q (q (ReplayFast.packedGroup 6 0x2af460b51b9945229c455a8c16a33f00fc01d85be9f6f0d546844e6b82060e347db8e6aa3270bac1118268a2cb2f245df866922c9383e7078bde84eb09d41e44e0f9c1e44ea8c7c43520d1461e3f487df059e0bda8c1c7f5012545f65ca8bbf1706128414c517b8e622c828bcc10b14b5459e92785f6a2cb1b1c632511385d609a2864d31516c922460ff8890823b2efc5c18bd10d8e319408e8d40a13b16dc2dc80832089425e46a81eaa10317dc84085f0824b04942df506d886a41b21acc35106b22bc266dc35119b541167c885f6a02b0ac41004409856a10223b8c2b50ee114d629a84b69f6f047c1a44c4d9f6e49ba183c30710f51dc63b892e118993ede2f483c69acf28dc52d8d671b9d3eb66e091af1cce405479c4f5d9f420a32470c4c511c13b5e322843d10a5386e57d8365166249d417d8ffc93db10f470d413593da055409a4e1b82a64c1404686451c96386a733c43b087a3ce2725c50b0a6527b63d6828713da142c39448f3887623ca716c2e70635387e284934921b1383e5b88b4306a20bec1ee8bc117962c348fd89d70e564c0a6f4d2a71681046e08d8b969b6b178c05b4c7f9046209c5ef4ae59782399c5c2489184d6099c165823490b335944488452819f22bc06745198e561f82195c43f22ad016e02d80e117262f1c5ab86310c5a18bc7758003065614643348671177a2f3c4008859143b0bb43a587990fc114663178bdd174615cc5e386210c1e25bc4ea8b808657038402d862f0c6218b47758b5717262e8c2b98bc70c420cac3348bbd10024312195cbdd16da103c1e7882705fa183c4f3884b218a21943c18bd50a322f3a070c05b01c20cac5a886690ff62d3a4d3c85f16890cae317862d0c6218844d387f9143a2f241eb930b20462e745c68621061e05d41768ae51aae2ce41c387fb085646a41958478943b1fe43f9830f0cd2287463f8db50ff619a46f44db5861e05d43fd804b061e2efc5cd8b7915c60f5c4ea896f19f23c546da8b009bd34d945df4c7f8cd235124d3c7f90c5e3edc31786691a8a1fec4d34c0f98fe27524d3ca19177d038602d862f0c5a18c40708bcb181e269c5c68b9d0ae62d445e5882705fa234c65e830f261605d45728b7b1e46128460ec7fb176d303e5b3885f134d1e3e37e894c81c3016c317862d0c6218840708b5b181e1fe45a490cb23862d2c1878e4b168e130c2e1911321060e1c2158347068a039c111878f0daa2bd2607cb5b0ff21bde5a2885f16b103863fc82fd00b618bc31686310c420c3c6078a1d01c22e945ef8573104e234c4808c1c81c30c3c318862d0c5e18846078a1d05fa208c0708d890ae6234c48089d50dee2dfa6c4cba710ba2e8237bc85d17090386411830f181e287417e817501c21b0437b86fd1b1237a45cd4d8990460f5c17e830f1c1e2e9c6c48b749c1f15cc73388a915b62be44818f1481c3208c17e80e11bd21fec5cd4de98ae63ac446989010ff63d72070c04b05fa0c3c33d8d8f1f5a20741a7838701c105d646281bd073a178c37e804d016e04e409b80fb14b6038c176842b02e928765ca87c11c3e2e5c42e8b9105da37a433d8b9710ba2e440258db5143937a646281bd073a178c37e8479009a10ac05b4db58dfa363e1cd8e0f1f0d303e72f8c0f174e342e5b0885f1749303e2b98c0f1a16351442f8d5f8ff62d926a2c7fb1781303e2b98c0f1a172f7c307896f183b27545c14c0f9cce342a4fecb7119de2bba4dfcb6519de2b8a058c2eb016126e65a989752195269e3fc8bc892eb10c482247c1802200543e048db8022005400989b88f83004c4e647558ff22d62351c74b23b5115e1e782fd19de292c568414b9da623020a0c85f16c102c637e87e080b704a419d8bc716ae0bf446d81410cd219c45de8bcf10022f6c1eb805b2336247c59f814b0162115c3aa8f590bd9115e8cd8e2d1bd1052e5d18b930ae62bac9098abb01de0d544818c070482254435185aa8163182492f8a43255e38b47e78eea80b719a45de867110022f6c5e786750ce61fac5d18b930ae62d5c5408ac514721a7c5ee805b1206242c65e8b810b8602c4051813b0f8217c202dcbcf177a1d2c5ab880117b60f5c17e8ba3172615cc5408ac5147225d45c0934d0986170c22b805b1a3e17c4257813b0d32076476b8321018a21ec05889610146226c1498073247a052c9af89be816331dc1208fb3108a275202dc5c3179e2ef43a58d390f7e20045ed83d705fa15cc5408ac5147217e492f883305260bcc3f087991dd6318459f805b12c2028c3e0405b98ee09046ec85ab016221ec4d38c1d00b61d1222bc5c30ae6277c4ec896508ae31dc05189d50f8227f24bacaeb01963c5418e832116120d3c0ec886f85ea1f16025826a8f8317e492f858f1da60a4c6074141867605045de88010676236c5d18b93178e2f6c437919b17aa2d5c17e8573104624e44b788a9120627641eb8a81158a20f448f8b3f15762bac0de87c10cc217045c089d50d9a425a3e0c5f910661f043e2905b170121be19d8b9316ae0bf45d18573104624e44b787f7124a05045de88db178e04a4437869f17ba25d45c089d513fb21142f8813b1f6527be0658f231a8a0c824bac69f17ba1d2c69c8b9316ae0bf42b9893912de22844cb88a912c22b1451c85f924be3e9c1798aeb0fc21dcc3cc8b811dd6) (ReplayFast.packedGroup 6 0x4cda02bc3a90ff601ac05887ff0ff204748be8971023637a402b881f23fe28fc2bf84271a3d047603587fb0ffe1fe43b68d8f23ba0474213857f23c646fc93b91f48aff28fc3dd411d80d61db43fc87fb0ffe363c8ee839b01621a4c8528153029a480c08e90ff0d0201ca08ec60522161ecc2f640b188460e1c6808345023a02c4316863125b9050687f8474823b0b4416583cb08f206f477c40b1870e108c3fd87ff0d2649e46d888c5037a178c8fe8701027101ae572811d0c6218b4310916d07521fec3ff81990ff201ac4b8917d0afe383a035cae5023a18c4316916d0ff61ffc3fc86fd25aa012c4c082eb0282284c918918b00d615bc13280b105661dba509c2eb0dfa1fec3ff87f9249a284c7da80b0828341a49818287081648c450383d9181a158c67a83cd028246ea572c11d0c5a18c426c862122da1fec3fc926912e2463c8d492af15ca1fe43fd8971235215fc95744d9a0da32ba08ec3a90ff61ffc3fc923d023a4a9c08e87fb22da1fe491e91d50ffe066440786fd25aa012c26c8ccd08164ad2666d2d50dfa1fec3ff87f90d26054c0a69327142626042b692170cca497c40c82f104d60acc7134a1385d649343f08e0d14261dba26cd0f11b062e0c5d28bc9172a0bec1d5411d8ff645b491e91a90ffe33344b8811d0ada136472d85f925364a5272dc56d012217b485d8559225933567528b7a89b31fec3ff87f9101e3c4426c85e31cb513668788b83174a2e5462284a10ae608a62e18d96823b1fe43fd8ee9244e10d4852869322da136408e9279264e3be440c86650cc20d342b785e9045212dc248803c823b33343fd89710ff248f47749227086a46a41c68f011e3e0d140738203023a2f2c5cb8ba71d7a48bc8298b84823b1fec3fc87ff101e047466a91bb12e246a493e897d130a319c7b38ce50d4e130c8c6527d97362edc2b985c320a504768d490f117922e54622811c999b3ba48b687fb0dfa41b496a8caf0ada4b2c0aa93271df2198c666860524be087c25b82f124fa1f9a965c5f10bee497c1788928a4f31a4c77c8346995f296c657523da2da0ea43fd87ff0ff2387c91e91e70ea24c0c96592d522fa4a6c93c52d58dfa293a965ce1f1302472c20583d9256b4a6c606523d8ff61ffc8c78ee914b628dc6578349071a48d2836c38b20d9442e0388605221545b63fc90d28e4b45b4503872488133ed420483c2a46301ac918844aa38f19c43894c0d972e2e9c5b88b4316522bbc1edc3dd15710f665d28b95147a2f7c5648b6f16822c9c57691c70d1e171c1ed83d9122232cc60691cca38f2dbc208923c9b9318c48e548bb91761f0254fc56d0c5a1f9c179846924be198a45dc9ad2242236c8118a971b9e3bb407785c701960d5402182fb041a22ea4b8c9711b922de243ad1a9153e4ad443a897d130a319c0fb91c6a36346c43c18874a56b2e6c2b992b4912f2f2c5d38b851652130c44b52b597362edc58e92b5166d418e5988b1705f6418a95ac2fb20b512a62548bb8953f2a7c58a5063970e2e345b9906317152a7e5bd8b2f16fa2de454f8af8a06340c43188db49b1f1bf46c78a4f00952b965e58b9715ca2e9a957cba5172a2f245ef8b83243e486a6e4cdc9176d4a9e8be927923764a9c4b88a189c372e345af8e1b162d4aa677c83caa54f286442f92a396ce2bdc5898b69153e2cb294acb97245e4a5291cd23910661cc450c529594fe2f0293ccbcb172e2e145b88bc116862ca458683dd06b20bec7675217a42e178c32f52758ae6416a934c62d0c62489a788cba5172a2efc5c18b2716163c44576526196be2d9c5b08b5d21162d9291ac9ad1dda3dfc89088db0f822a5c788c5730125050691a923d02823ac42b98f11103e217c5b38b5d07562d9292dc2b303fd493e92f930c94271024509524d811a024416a902d07960f0c132814d1f953c4617d8ad3162a2c7c58e80ef098612843638f10a47b2e945ca8b2715722bb291ad229168148c616687e6a45b2e5c5d38b431652355c577522990be2cb290ec74b2605485e33193270be1260679c903d22421f0489d8dcf135a260454b5203918a0e740de85e3016e1c06380825f08f1405e1cd90169b6b0e740de8db49f2b06ec0bf4a438502290c3934da197962e9c75e922f170a2f645e08a0d1f2a3682657c38b199a047c1a3489192062b3a3d9c04b1bd246fc08d87b323aa47fc360889121fe01cc34a82ef1b8609ac0f69216912301c427f88911fc210941418caea40306f42f18660a3ff02042b991a923c647fc5db8b1f16f60bec9ac51ffa4ee478c9b151e5873a06f42f181328ecb1d94599517fa2fe1c4251fc11b23ba17e4302925f21fe28fc21384251fc2046c93491f90e561dcc653885d23c928fe92f87151bde28fa68fcc371a3e485c144811b23ba4d0c505872b0ee647948fad36326152aee17d8aba9837217457447bb986e17b48ce910b147e004c60d931105621eea8f3d25f221528fe90b850b1a3e181425b8a57147e49f426c51e597962e9c5c2908b1781477e5d28b95170615cc366905aa37f2f2c8df9075178147765e48bbf20ea47726f4cde9168547769a28bc8a397392c0a990a5260a021a725c08d011e392a774c153086e3e8492f8ee89caf07947414c1781960c8255ece571719225e5868b4317822a2c1a981e505f6225a518ca3114f2)) (q (ReplayFast.packedGroup 6 0x223a204c6f1122625f400a879f07b213343fd84090fc1244e2ad855f0d6d1eee5ec8bc10db22e123b8d0030f520a1c39485eb0ee209d23d9cf5d07951d5e3d482870e52223c285803e8a6718c48db80110079133616782cb0d710f8e5cb8bd917a62f047478b8487b30b4416a86b881cb015c07283d90de21e742b6811d0fce1f7c157924a87b72e9c5948b430d1e2bba1ecc0e50a66133402b85330dea0134360916d01ca12dc1ec87f907c61fec0cc87ff011e17e4302925f21fe09f41e184231b6a3c44380885d172e2f4c5e0922f07b51c065c891c50d272eec5748b0701262dfa299d16d00ae039425b87f907b20f8c3fd876b03321ffc08d811d118a088411681d103aa17b4302925f21fe404c15b840b1e22119440e86570a661a4a254c4a917211a4e5cb8ba7168600b4577453390ba36245c88b3d005a2ba2266c5ed0a9a42ea25bc4d321110f8e02b80e507b202443fc916d096e1bb43b581c1125e4c240aa90a50bee108c2ac83e2896f015c08e85ed0bee18140aa808b099e12443fd84b688232e2c3d989be87b314243d3923a81cb015c07286f1099a0f6400d8c890026054c84043d980ae039426686f1130200f44b8924f0c0a0f6487f82f30d260054213894b1bc90f6602b80e50de213344c0803d249e0f643498533091e1042349c6f1011a09e44be83c288230f6402b80e50de213344c089710bf21c543fc87ff0d6e05d435e879f02a61fec8ea83c50332102c21b823125aa10446068d0b10be2d7c5b28b69165a15cc98a866b05f63d7a1ecc05701ca1bc4266898112e217e401e924f0e2a1fe43ff91d5079a0ab46f887e10f3e005429987fb02a6123c0cc86930d7a102c21b823125aa0f64606923913be217c4b290c916bd13363c991e704570a043a8872281cb133400d87f901ca015c3ff87fb2102054c00991ed04561bd440b820105621a54869435196e2304c5a1422b803642040a9801304560a0c8f687fb0ffe1fe44be8351059e0f0c38082b1118a08041cd804b04d11c0600d89130a1e17b42fb860902a61eea266c7f901ca015c38086ed0ed61bd43ff898103fa4c248b6924f00e23f141f3924902a64c942664715a29e4222266c98126121bd437687ff03fa1fe43b585f70be2123c92f84cd04f249cc1e3470181ca1fe402b86810ffe260401f8971091e181492f8533011a25f43fd876b22da3f1487f901103f910465ef8b4116de10441ec46af9d3e2f02072c05701ca1abc38091e7102a437c0cb801323da0acc80146af80ae1fe407286af0e03472c2bf46af92fa109c86940e580ae1c0437686f50ff2442c8f387ff0ae201b4072871501c61d5c4ca87a90d5e44c484491e524691c5661b8715002237c480149958eae1ea492b4757942e142c52b40e5a3ce01b43ff808d1c963724043904f032e03942f186648e031fe402b910b23ce1c046e4842722d91c064be90a50e0200f43ab850b002a1ea452b498182aa260461b491380de244a1f1c55507c526068808d8692fb05d408f8c4f0d7100f601e803f0d7925c62f685f102a605d4247803e925f133c5fd48f38fea15cc60b8ade91770e6c11282e904c5225e00a88758026467a3ddcfcb23d91ece58e82fb166d1c965cb8b8516522c34577809317811c0685291cb20060054009803f09b11a0635e86b705b21ee22bfca2b0f52004a26cd14b257513363dc83e289531ddc5c743db8cd629fa1a8c6b90456075493d86ba8677184487e892f0c261d6c1408c4c82eb1af481686b681031bd426a8c5b010104762ac85550d6d046e35c855d0d79038692087268103135401e86bc80af015c1c0862f120a0cec7e4843b087a1fe40cc87ff0ff6343c0588fad235e1a7c1ee91eb1ace00547bf8011204602044dd82fb06a24b5439889d71dd902c602b8d0f0ff61fe4317884f0ee60cec4828fc9070203843d5855923c617b4058926081c310f421d88db23d623cc00a8f7f0022408c81e9121003a1cec84540b18bf221ac6534081887a10ec2058a9711e6399c6b3903d22420f6c4d6406b887647ac7338015002241aa02bc80f0332015c070862b0675015e02b862b0bb24224035862b0b7202049bc80830c0a497c87f84cd0786108c212909d258a06f42a786648103054c0d0869280d7015c3159089097217642dc83a90ff61ffc0cc87f926f2020c2fc860924be17dc266815300d6427486992d50e4a25c48be91d523f6286404083dd25462d7a040d1fb247202044ef8c251c3501ae02b862b2112020c2fb81530bb24de492f84cd0c1217e425c85b90ff61ffc0cc87f91daa06fc8b687250cca47548d485630ada4b1426c843512e20f0c1e6806b1b6646a40408b8516e22f045868aef06ca460c372408192e246a491c89df13122654040897d16f633543524081a3522edc82586a480d72e0c5e48bdf172a487c5858aed008617447d8405780d602c402b86210c5a18c43fd87ff03321fe404084251fc23dfc890913b2046373c46d903d0f8205d42b98eb1103e130c60f408187521fec3ff81990ff202046c7817522fa48d483484a88103046c8ee8de91b423f8490180811836355c1e683c3202e0a1c254405780d602c41d487fb0ffe06643fc811d009a45f402b90310952387c8f387510afe4c0c21388ba8953418c4b891d52352225c43a91b1160a481c254457fa216) (ReplayFast.packedGroup 6 0x325e64b85db20893b568d78cfa9d3f36ec7338e9f235e313c758c62f1f9233ea74fced70c5e3f2479c4e6790d2313a72ac43910a526ee00a8011002626ea627cdbb0c5e395422d884f1c1e225c627855924d6435c64b85f70bb610e47c84e559caa2f447338bc91d3e38d475891af0c5e2d64338813517ae48343ba891f16820c0c8ef4eb19caa3a7c71a8dbb026a399c5e88bc90ce23f0481e86451682473c4e38eb11f9e2dba758c35d10261b445c14ea5a676483274fce551b763b5c81e91af0c5e3f249064e678c5e285c42788531cb71e6c5794e559c9636ec3178e5b1caa40fc7fa8157802a004c0ab4e559c9618bc42986071e1a39543db8015201a280c8f090809cb7392c786862f142e33140088015002600744368f391f92421272ac62f0c0e465a725c62f10a638f63038d6c9b7718bc78682db10a519163228dba9c3f47145aa8bcd1c3e2eea716c48f09a9055e008908120fa00440ab850e9c3f20a433585890e2138765b08b69185e19ac7d54e1b920216aa70ac6eb0d6d383e0d0819d1802325a44bc011112d37266598cf91c5a16323bec77d1b91380e0ea82309bd72cf41ab8b229bd3226c33b8f4a8093226c689887b009203c416243b793b621ec68988c904de0f4c0a283b6854b0a941464de59caa05126e4c2130651370e22091d122a648626d9c22722bd36c601b8033209a29a2024c8a313b603c40244daf8442046a611c6e317aa2eec36e8b7e8dc71b8c6118b80935f2e042508bbc8dc71b5c3714791935e1e426d0c4d50d7d03d601980f49b371bd44b84d8988e611e487f910d056a05dc2034d87989a2dec6c1c6dd176d359e17d834d1671352633589c4980330042fb4d1f952a3cdc54843a3823e3d5435f41ed83da099413382ef074533f65df8d03179133565d28aed164e2d041b7909897cf2fac5f38b24936f4adc4db8ad2988707d41314c018aaa123c840415780de140c043815693db2f5c59183d716a915fe2bf8b5089c72f443358bbe826b138c09a87951e1904d609a862f09c61ff48828603100630042b8920d1a9212ae21887ad10a904d662184e30ffa04d425589ed1dd5310e31784e30d3e200c27187fd0c0630046214c3d97062e9467e8bbe8acf2d1c5a7907b1695138e2b3862f09c6180c9bd44e38c5e200c2b387fd0c0617b427b8c3d1a3e138c5c08bcf178e2f6c5d18cd517a9347e8d18fc91a3d138e3178603187a309c48f8cc70276200c2b38fc910164ce499f86712696420c6b3886717422b0451a8b7f15d22cf459191ab0da20d8c67b83d71392273c67c89211c8a265c7c58fb30af21a94354841509c5359e5c18b2724b22bb44cb89cf19ed30f631786030bda331c40187fd241a30f42b7856d0a1e213c3d18dc3033a214a6abd11f16cd347e42787a11f76421267ac6cb0da22dfa66ac67110421dd4397917f1fa530f6663860325f6198c2f0932689c71e1461e41258972138c0924ccd85de3872657c2f103e609aa636c04b04c9316e026812e989b1b143688b788c7f31b427a457f963e0f5c5e445678ace15fc31f8dae986f054484045678afe18fc9428cc71f7202ec0cd84d309a2159c01f8bfb23d637aa497cf910b7d15fe2bf862f0c0624bc42946e38dc62de2497c5ed023a24ba611c6d917792ffe5eb86d7177d24be2f8819d12f915fe403862f198a180c2bf492d97ae2f447908bbe8aff18bc2f685f10ffa2a0c4018705142e214c0ce80110afd1a4649780148aff370c348857f04421ebc496469197fe1a4260fc1b11b35306e5e78bbd0e622f6a606c6dd0dbe2be25fdce030a1e4204037907895cb123c35b4a838f62213a53fc43f180528fe77c834c8c870d9456844ab8c861eac2554a2b8022005401c4a199e361ca250bc6431895284e3228fba92e31ea470a48bb89aa05d2447c2270716205e81b8dda8ee32d143abcb5510d62d6235dc11d091e05d22f5c7a90e5101ae0728ed701ca015c03586f11b8246bc3cd86ba80d701ac0728429120915fe00d801309aa1ec471e441188222c72299c43b1805070626786b680d7039402b862f120a312c3fc806a81cb039431881c08813322400941c18812015c0e086f101ca244c2bf80130a6515fe3cf82ed1846383432a9070865f0a8c14641c181ca18c407284090382015c3ff87f90c5618b419786f50dda1dc40268a3714b648d48ac8db4865f18b44be81750afe18b43ab853283831fe402b88bb0dda1bd420480e50ffe070440b862d249247b480a86948383015c45d86f50dda1ffc0fe876b08120394315862d249210947e281c126121354197888e8383497c204805701ca18b492488bb0dda1dac0e080190bd61acc2478970932b3af439249718812015c072862d2492109431587ff11761bb437a804d0c424b4c0cc88171b6a1c0434a8f11079a217491645eb884a0cbc24885eb0a0632d245dc05701ca244c4be924907b2223c3ff88bb003647b41e187fb202a18ac04048bb80ae0394489897d24920f644478175229e0f0c02b83d9111e039420488c515061ffc31083cd07ce06643fd928b03fe48b48de88bb10ba3c42204c0e500ae45b437889130812322431880128813015c072916d0de2244c20487931d0e18c44b8498196661d942d3497192fa1d5c35d440980ae03948b686310de21ffc48987f912fa102401e801107b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc3558f1d0482323419980ef01e23ebc4ed8021057900767e5801d1e7236f44318eea807314143ac8611039635fa00ec01500720074890801110e900e600e8fe7224100a667b80cb005100767e58dbd1dd6286c00a8013002200e451b88db201a408c00e86d109860bd47de8269069e0e3c1c1839910262a5c6e789ad139e271c0778997180e09042028de3109216b27decdbd1f7a40366de8eeb00260054008803f146e1af43799032803b00540098011003a36f44308eeaa00f36f442d8eea80cf1bcc0334dbd9f96004c00a80111b7a007442e902e9fc30bf48814fcb9f8a44ea6dec7fd1b7a004c00a8011007e28dc37886bc9b7b015c6de4fc580b636f250dcfc50ffa004c0088015139a286c89085c311b5286e00a85c10022004c50d4fc59dd600540098011263217047f390489f7b000c6de4fb980da0a0486d4fad8b46212a7bfc5790cee24e27afc0e70b713d7608080fd081200ea7aac5b5034605d27a5c5b7122605d40d185ba9e3f016c5bb4f1ba1aa1af26d9c99725d92fb63fa836f063900f65f684d1044e1bbc08d8db3212a00f4223909322f13c665a28869100a2d6242cc5c710b13c3636f8813188e3faa780cab100b62b32774cb431daf016c59a4ed580b62b8275ece251d77016c72d4eb184e20eca752cebd00b638d274fc57302dd38f626a9119012238f2733cebb1e324a82723ce47168138967128bde9cb72ea45d98731175929ce5398b989c972e0c2508bbe9a33128468c4e3f8ade461a71ec79d225938d650b8b889c3f2ecc70ec85f16c5323e31b8c8e8e7b20945d640958e7a0252707c3dd1b871fe45ef4dbb80ae2ed26b1c0cb0ba216426aecb43179608344a84d57897a13045fc411785f626144c78c07028624344a88247022e0c7a696ce7106920d1c31b8633023d33ee7f286770e8933d633c893899971bd44474c97891e313e08e850e98232e5c75e859095e709a413382ef03fd2b1e5da8a63976621745d74a2b9fb201ca001c05b0005285e2b98b98942708941748268925b44348b18072920b00640894897886211e2408c1a108991ede1b78301158d1dc65e08ebd172e055c9178d188ed7154c2af86648d9f20146ae4645861e0662317c5b90202225a2f9c81d0b4b0e2c1cd8bb501ca3aec5b8839516522d0c5cb839f15de2d6c1e78ab9174e2ca45a182fb16e22bbc5cb80e516b60f3c6778903180e34c40738cf280d301a42c8455d80ae2d32255c05b16990f4620581bd18210e06807831c830b06140c18336856f2d842e28b5e82af2e5c91b8bc0826b26bc5c9405b826a18bc02d8057120a1fe46628a83142e213c0ab8d2d1e0221ac6e1415780b61fec09a862f00b6015c6628157056e0e04902890500d62a0c2218e210ff21dc442787731c6a478c2558bcd16d62cf45dd83d1060619ac70f88ab09ee277c8e985f9106512ae09a805b00d618bc02b8e210ff233140ab82b7070248144828a831f7a1dc442787731c6a21ac5b48b2d16ca0c0c33588ab1342482462942b780b61fec09a805b00d618bc02b8e210ff233140ab877116820c0c1c08ba5172a15cc4828a831f7a213c3b98e3509c622ac4d092091259055e02d862f026a015c50b8a831c4201ac509815683e72cb45b28ad90606387202dc62f00b6411c0f9862f00b638fc42788530f5a1e547758e3d241907ce02d862f208e18bc02d82b703e61a7c31784ab1f9e04a20f9c05b0c5e07cc83344b58ea2298c3f042b78c5e016c0f987bf15e6214a0f9c62f1e1a181c34f8dbb10a607cc71e8011025221b479c907d220a1c648a141f3896a17cc41d4129802a4b0a02dc1290b4a016c8d78bd480b704a450b808f0c5e1efc02d845b109e4a2493585590aba395464b405b8b4a04a43df864517b618bc02d891f19f5016e09a85a517262e8c2b98129142e2f3c3df864517b61cbc4108bc70eea19c43178b3f19f61edc5ab8d6300b60c0c59288ab0d9e44344d08b09238e09b48cc925f03e60bbc15b88090ed51ede3df85a5025219147588bda8c8b285c317903e825316946dd862f1dd604a4707845a825320442d28dbb1dd63b5c5ab8645167e0c0c7258e35026a2e4c5d187b7178e016c317812917020eac87648118b4a36ec7758e4b1d4a1ede2d28dbb1dd6392c5ed862f109e3f3c3cd8cfa8b4b18bc74f87b70b4a435c42745a59d3e18bc3db8a170252313c2d2881119ea20ac99f48118b4a204462745a59d3e18bc3db8a170252169467a8a2b189e219c5d045a5945616946274a2b9d3e18bc3db8a17025228ac6658cf58f422a7c42a4ccb8c5e28ac48f8e9f0f6e285c6b18c4f105638d409a886726724d2c59e8671200e2724665835706c20d8c5918b0715d244349ab919905de497a665c1351722171467a881294571edc76a8c4e8f6f36ec31787b708b6383c44b47b7989e36ec3db89bb1f9e20464348b688f6f36ec7338ee91d3e18bc72d81291b76399c7808c4f026a1eda3e0cad715762c420abc62f02ad1ede4158e35109e1f043b987b70ae617144088fcf219628dc00990231b9e0c0c5158e451392355c1a783611995355e40986d111b520466ab8b45165a19c418189391326272478d88111af62d7278dc8130da22d72665cccb1dd93c06317891f0c8a3ce2774d1211f9e2d8272dc62f10a6313c4158e5b109d1f063e08fcf16bd) (q (ReplayFast.packedGroup 6 0x116617d890f08b230b2222c66916822f7c1e4844516b2337458586c919e2265c23d8393122a0ccc5ed41178f2a1e4c3a68a070ea21d2c38c87990f2e004c80781a50f9a045c2bf844519d2497c5da457f8f321c6c3cb8013033a40341e441178f2a1e4c3a68a070ea21d2c38c87990f2e004c806900f033a1c6c2bf8117103f0f242224117832e06940ce87cf0e56102c213847b069e40448418117103e277c4838c2510b617dc809839b1761404e53b8c2d15fd207e40f872b202e404c58e5017869e207c3e6872b10b6405c1cd8b2507ae20cc2fc8ce8a02f1dcc395901f0d92405a80fc81f0e562bc4809c3d72025405e334901725ea0f5c4eb50179326266c67c8919185a29da08bc34f169e2cac588885b16ae0e6c1ce907f15ea2b5c364890f041a045a808c7cf032e11ec0d287cd0726216c6748f67a4be2ec22bfc197034a1f3c5db8f67084e11ec5a890110afe0e4c42d8bc68aff207c395857f202720cc2fc9060a0230d3c4ef890710b62f1c1c9839b163e294c581500f833a0694812900f0bee2ed2807c42d032e06943e687730e56217c8b590610cca18642ec9260a01b065c0d290079be241827f3c7230ab21c9a7e5c1a500253f161ee901e8ee32f645e08bd30e5a1dc27dec3c907860674225414b998632cc0a546498c92004a635c3c518d605cc03940d981b2021a7dbc2fb1f6d3d0e14483c8807310cc21880389e73118c8914eeda2d22f6a775c4d11e953b6e2dd8f550b6d3ace76d8ba315d6172c5c04e57944e199a711c91302e9378e8a68aeb172617445c044bb8a5642b425d4dcf884e0f0a6dbc7a70f52004a66bc4270025326603982ef26ad093664c8cd708e60ba412686b902361ee266bc1971c6e25f264cc47b08ea093475986b8943721845dd48cd95de0d8c5a147c7834a36da2b2c1b51e8611d22aac861175d022e3bb8bd481131bcc17a8262810f021c0458089002512ee38c86b686731864333425f8e9e15bc3ef40498092466c3c986f30d7201248cd90c50f261bcc79a8a070ea20bd470681bb0fce15b41128013061a3b0435b825f18a90c3687f842708ed097e85190ac809301243c986f30e9a1c8c39087df096a1494513883b21fa3b047c0404997ba2f642968cd7100620042aa8b29168635e402482250442080c17d8bc10dae2e5c5668a8914822e140ab85650b9e12e440989c9138e330c6598cf9180e233419a833915de102c0738399037a286c23c8c1104a20c32024cbdd0a5a335c594855516860bec5ec880117821b5c6bc8803172e2b345448a410f8e1e9c3d48013030206d42b284b90d7a2e140ab85cf102627244e38cc3196633e4603824104be039c0d081a312a2437c4668aef0732176c23a89c3174e3a9460883cd0a2212ec066831b0392079c02448cd8b9e0bec0658abb1932249c0b588cc84bf097c72e85be84bf2f745cb8b850b9e204c4e788ad139232cc0da8ba7182240ac79180bf0bf22bbc1cc812f0082097c27a84790ac606944e5456597821b5c5cb8acd151229042b247c797821b5c5cb8acd1512290435f84b90acb2e140ab85cf102627244e78cc3196622b42b284eb0f8e3a844b686851932079c0b492f28aab200c1138383228e376c215842d002644c498986bf09a615542a78721106a272a6bfc2270de63e0266bc805233521c65cb8b0d15de2ca4392836b10e130fe06585d103ca0d4c17d8d0919623d1a605c39d0bba207254bc85b1769296e3cf879d002528de2f286609437302c2df49cd9dee488c5fb49c393ea11d2463c8c70a1218f42f681730f4e388c4fb90d90eb64b824e0c05b173126fe56f8afd16ea2e1c0498b9a9377016c5d749ad85460be24bfc63510a925d66d38c3f0665255e019803512a22952498c39919ad24ae7e7897511b7004c43ac639208d1fae220801288af3a94454890308ae2d8442c8af688af0c3c1e7831b0fd6115c9074859861e2d945af81e50ae6306497b47eb937e2e2a26cc091089504a62508ada807f2d1c5ba8adb16e62164597401d80b62eaa009cfcb002300747768dbd1dd6286c0098015002220f442d89c1100a2a5c1b6803f137613644bf86df03ca19ac40989c91986236c6329034807f36f4775886102521fac8118013002a004401f8793257513663f5902300260054008803f09b21bac92448478dbe4b22150c31f0636059c150892a8fd736f477580391e723f14431913a80733f1489d801d1dda36f477586d314360054009801110ea27044028a9706da204c4e789c7132e301c4d687eb0fde00e46e78cf1108e30b201cc011002600547e289311afe21d44e089cd12ae1a6c01c9374935b004c00a801110ea27044e689571b7a3bac00e8eed0da6286c4028a9706da204c4e38c0714b628dc4d689c3041a46524d6cdbd1dd6007477686d31436004400a801310ea27044028a9706da204c4e48a5b146e102c4d682fb262d35fe00a8011002627344ab8dbd1dd6007477686d3143621d44e08805152e0db440989cf132e3f1489d8a5b146e26ec6d389c3857a270a4e6cdbd1dd6007477686d31436004400a801310ea27044028a9706da204c4e48fc52276209c17e89ad900620044e6897f0cd2395a43acfc5200e44ea424c74b0e450cce1b0820d199d0af6211834c8043271c603820d06c2273c4cb86d30d4e1fcc19c8335031a) (ReplayFast.packedGroup 6 0x1f64dd8bd90ff22f5c8d28691071a1fec5dd87ff16461ff45c88b7f0ff22f5c6658b0703ca178c40e86c112ce30c463287f325922f344b5890d009a31840de8fcd026e02fc07d9131064201f407183cd13da299c13f8bae8d231a4435dc7f917ad1a4659e86911376469a348c0e517420e743fe87fb172247145dd8b7f0b861ffc4628b230dea2c1c02683531f9a02fc65c459993163a2a204c2fb03ca22a444840fd85f6079475b40b78bc60e7446281bd0dea37747e7804d1c5e02da072c9bb0ffe0e5c59e85dd16460bec8b6839d0ff62eec0728b07009a0d4c0f287fd037a3f3409b80bf01ce03f418f80e3120605ec6038ab708e90e5e1c685dd1ce22fbc2048a6f072d10262ee8bef09a639c40d28e6a872f453c2da8446855707647c6428f8e322bca12cc39715aa2c3c1b38b2c83af1ff4040c08100ae05be37a8a4e82a318ac7758cf3096e2fea072c6f5118902063ff80811b1e0392086c5d91f0d039602b81511996020437a840905d60434204816f04b20204175805b01ca0bc414782ab03ad102602582ab00ae054404086f504d2166400d8daf08121904340c05b01ca20645fd85b88b33015c2ec862b19e61c5425b8da48557015c0a88ccb01021bd41108225021b015c08688a5229e09362ec8eda82df015c0a886f51c0d05463ff80570dea016c07287f9009605441c582271f1a329438c82ab03fd054672f815116262ca45888ad31d962c6474f8b0e82a3399c0a88b5b15de2f7c0ab8ba70b322d0a0a8c1510dee342c42f83d716be2b6455c8b2c82a32bb42718b5924ba2e945b7816f1681043600b810d002644944898150821b19040864151823a459a086c019011e30da040c0810032005c3ff80570dea016c07287f921a60e6c665881d00961764086826b02a2244c74c868082a30bbc92f80190dea1ee42f8811d02a222ea086d0e50499020602b86f50ff2016c04086bb021a1adc84d848b044a1a448db90d3073606d43dc85f7033a11e23dcc2ef2495043602d805701021fe437a810d044a133402582690736434a086c0570dea1aec02d80e5236e1ee4047907c8103015c37a805b010e36bc11086b90f720b3c0468057010e088437a80810bb233cc025810d071609a2040c0570dea021c6d780808d77016c28186ba8f772f643dd8bc102ae462235dc6bb15ca313a851c4d10d6d1aee2ac87b925e2023435d5095a12a016c3fc91d4a13b2da44128b70a12b1fe45c64a8390a6312c5419093887a004a5c6ce3117651cf639e8bb496f72d2456b8b4715ea024c5a74643832e437a1b8c37115b2190c569437186e20dac1b38af686e32c4c1b88af096072e345818b7aa10b1eac3d68012a0ff2b845d58b8916ee2c6c59a922115fd41b67478b7694672c8c5198b1c872f0e5c9b48b12a0d70bf446950699c9a2d326b1cad10942358a833c659194139d630d89f4963f04ac1a54b03963e2edc5b38b0316a20d9473a5063996234220e7c207039d414e2bf87e4a09f46a48198938973b2e6c5a58b1916c22bf47f08b9ca09b40d459a504b986231924dfc9bf16313fd64e291f690b32c4c57b8b61168a0bf442c47eb811e02343de432b9fea411c19587eaa0932b64589809316bd02f605e808688233b2c208866b16d22b9c6778b8ea08f455c822c81f10a51f0659587c1169107ce0f98b449d973b2c58e503f90a206944274457963a2d3c17e8456a07b10cc23b410596b60bf4594403b820a00ea81acb8916362ea45708b77187e2bfa819d10917592c5620b922a94672c547478b1682f3437c037817921710dfe1bf810318c228ca818c5370566281c1d6876ea05f0cac717502580b62bfa44bc2ed112d407e5828731160131ae29b8df118d532866508a26a01f2bc41b78ad11ca606f4728834f201e2c3442d886116162c1c80b901f002615b46508a27204a198a650c3fd194140963168afea04720ec23084b2a03f06f421689c30c3615bc85b8662a02f0bb48bb501398ca404618b8590a01f06f4806c42f201a11e2717c91f1f9e38ba806c42f123e3f3c4288639059e004a78dc36d03ca204c4e48cc319f23e6c6d68c65168d04a60948adc9e0b3c6c35b4e639c362f02717c6390025386e02d8ba89b972ca402d8b1a983f0aac17b4c018dd6000c5d840d781ae021a40fc639103d0be623a847b059a0be240fc63b00251f2e2ad81a300250df6379822706fa1f2c1a686b914b6042c73148179c36234a3e5cd7f044e1bcc35e86b9023625f4717819d18022ed238dc2270de6205a1bec2270de61c6c1be9037224d1c6e37982270d7a13445d38b850d72296c719801b1afe2f0459487cb16e2332c5ee85c917ba1b7438d47cb844e1bcc17a838315e610b4044804b21ca307a38dcbd30cd6113c1b48d3310262f7c4e3871b16b627144018ea48e37372c1a6819b0f651c6600d8e628aff1e5c3cc801289b3428c7824499832e06541a64467811e136222cc35308b1111643b84991131045e3a587510e9a1cac3b987990e361e5c3c987cb0f9e1f3438c8795002606740cb900d201e045c5df8bc9088a207c5938b4117922efc0cb81a5081611ec1a784591616119c1cd8bda88cf102c5df8bc916822c9c1a7845916160e6457682fb0d8a15fc19a8203202230c44e788130b82119a808c6c518c60764636457f979224644e98cf71705))) (q (q (ReplayFast.packedGroup 6 0x21845aa90c316922d1c4dd8801169e128436e88051622173c2be832705f633ec4e48cb312721634334866b0bf22d445a987931bce0d0441d86f3079a3c6c57a49bb8aba2bcc5ab47c18bb602c2243c6ef000500a60148b11100a2d642ae8b5710ce2d5442d8f190f82121a014c55d16ae2d1c01486dd0da22d3c5a8880116b21f062ae89bb16ad00a65a480cd061e15745ab8b470b9e00a45a7880116b20f843e08ca51656420c1ab8d1c994b2d642ae8b572696216c8178b5a805315745ab8b471692173c2508029019a0d5c17d8813139232cc67c8ff30b2900a60148b510aba2d242be8b47094203345ab85cf165612ac5ad8567139232cc67c85910b2a470c0b58b4d17da39622b3c55d16ae2d1c5a485cf10262184861836d194900a65a48b47094203342ae8b570b9e15f40148ad70ace264c4cb8cb3139e1644409911523860d3c2ed8e5e8acf15745ab8b47169212840148ad70d360c3c2be867b101a03343f785670bb62d34303862b26f100a60668cf70ed200a44e4816b19f22fb25f7c5db17dd159e334869b16922d1c250867b0aba2d5c2e7857d153a2d2c8e18567098600a42c88ce512c20b1c12088a91dca4c6c2a582fb0602063c07a478d8f1a32526c9c7931f0212d47604d0b8de63cd25a4c55d16ae2d244018af395e62d624ddc86910b62d144dd8b5a98e717842ce448796b62d447e7848710a2213c31c8038890f1e842434b7b837a24c2579c4ab254902c61c280b095cb1d0c44d49bb9bba31ca3e0c55d16ae21a45a24755844e2abc1c190368c970e1c40e455d8eaa05e432542ab84823c3a0bccaf302f2157437887fd16921ffc7c38b11103a1fec57a839d070e2d3c56b8b2b187e2d1a0bcc5e30ff22d643fe8b4902f2157456b804b0ffe17645888b4b23863e9c4b5890d0ff62dec6c78b45258e26ec15587c0934f0684087417982f21ff45a448c383a207e20bcc7ff02f1192e5aa8b4d00b621745ad40c381d2030c114c5911186048a0bcc57d0bf2157458882290de21bb437a8b55009a05e48e18b7b0aa22d1443587548aa3178c90081bd073a02dc09b86671a16068c2a8864a82f3157411486f10bf217645a6862b096e197c0bc85710a4a48fa114c5f904522d2c2ec90390ff22d6c5ac8b4d19e6269c31585d925b2198237bc1bb20f108a637b85e315ca2d146c983270451364e5888ad70196012c5a385c30ae6167c2be855d1656420c1aa80ef0ff620645a78b7b051e12841018d928def15cc588857d0ff22d3402d8b5b0dee231440e87fb07362dea2aec7fd0ab9397e0588b2a9b5f077c4dc8f9298ff06f41c2847898e7207c6258fcf219521d62e1898d197a356a3f7c8750fde262e63f903290eb2d643a9805b14d51fbe3f78c7316b621d4221898a98e72b5443acc7310ea2d6c7278607233a20ec4fa83fd0a0a136495c90ca90eb1c1c43a4c738e0e1d346d787f916ae31cc5ad88759f9e21d272cd04115ad36be5a2874d16aa21b43f7c7f916ad110e19587950e9a43448ed903f08850e063f780cd07013696113834c9a6f10bc696c38308e533ee80e8b4710c22d5442d8b5919f6204c36e8801169d33ee59583571dba0d8c58882f515ae0fec9ab4229895608a23abc3871c5e10bc6e882d9068908a62cf87fd238606643fd8b2b045217e45a68057199633ec3ab8b45070e2dec685c5e3240206f4316804d0272199c94b929299f72cac3fe8b4d00ae332c3788cfb071a178c40e4cfb83321ff43fd8b7a84532d6c2cf87fd23861fe45ac81990ff61ffc114885f21522d146c78b7a84531fe45ac8b5b0b3e1ff48e18b490ff61ffc11486f68eaf1fe43ab422996b63bbc46286c1169e1bc496a8b51168e485433484a10451329657a914116a931fe02d920a986f12847914b158602031418f49b98fda1fc43fa8e8290eb21d44dc4af3968a2b9657284ab16b52b962278ad58dee1fe486148e591ca085a222cec50d0e1a140ef84449587062c0c89232956f06d43314a87860621ec43b88a723023ac2537c90719dd115e2ed8e70876f20a41db437186e2115a45cc6c7117121661b88858800b001467d48bb8b3e22ea014c5d30051299e4128b14949f0bec7d249758da625d24ddc3671f891df602d85f28d871b0c84741598d861df20a7c05b1cb1021e0a780868213042404340d381a6021a06ac0d5010d05560aa8086814f029c04340198032056200bc01702b1043e00b810e8227005c089498b968a21b45aa498790d62eba489c07d15d1236e0dd8f4c85bb0a1c16e48bb9a6e4b042d48a0d01de2b6a448c7b9087a10ec46d47b990a621443d6881e89b3497c26c475398fe2a1c5ac47158ea61d2c02d833b8ff6466a151d3052272317a0c9c1930e2a2c8a0c9c2fd05f62d5459e80bb8846406c34e83eb0d2a11cc23a8e09135a0a8c0398d01152602ec043828d03261d6419d82be8e2b20145ea919b00b61c543dc8b3d06060bec9a58b2317fa0f9423a83c3036a43dc0c947b9a3361c541a2885105b238ba38cc345059638ba38ac42f08522cf41818b548d231b7c4c3427f82060e7469640b1820634b203ecbaf00fa1ff405840fb841a0d4c3648f3a81cb2b0c21c885310a218ec31c902c81c726ec5ec407d937603945d086910ffa1fec5c891c517762dfc2e184a10ff2178c665804d00fa164405f8f7921a5) (ReplayFast.packedGroup 6 0x20f4752805b122225bc1ad8adb165e1a3c0cc47c38d3e188445d44eb80b62eac02d85d90bc6177c41e8ea5005a15745d785c120ea19a427588bb0c422cd418187c3198624e46488a6b109e2ac45bb8b890ee6221a3e1c05b0b8217642ef85e3107a3a945d7907509d622ec310899316ee355483d44eb8cd2177c2e0896f12e6330c45689970f722cc459784a1098641ec27587c30d091ee64bb891912de00b42ae883d0bb2177c75285e300b60c0c827892b181100b61b884390a6620f42ec85df1d4a178c2e0805b005a26644808b9917562ddc1adc4c314e616aa016c371087a10ec009881f109e1e842a98439112214cc20585e30bbe17641ad8ba117222ba459e802d0ffe47221adc5330bb20dc421d881f109e22443b9805b06b61ee45ba435b8a6617641b88429087a10ec009881f109e1e8444891a100b6177c2f1883d1d4a102c21c87731e3e2a0c5e18ae7102e2cec366897706b607dc48c87f325d12a0e7e98baa8f732eac3668b991af62eb21b8c5d90bc61ee441083710a662144541885324aa207c31c82d51806214c310805b003a2ebc5708a73175a42fc5bb4c03a55243821b8c8210f7220f42ec85df1d4a016c2ae83710ffe270484a8b77182a2c6c17e8c02982b1b643668c1c98072eac9968bac95a7481c569835f161d2d4e3fd8ba8902f2df4573900b16751dee3fb8817123212e43bd437180b62ebc3dc805b175a336402d83711755216657080cb17110dc641086710bb2177c2f187b9212a2d4c60182370aba20f42ec85df1d4a178c3ff87fb03321d5c42c8fe106e1300e2f1804b00b6300c57f86fd23264112601c38b15fd2d4e338883d1d4a17046018b5298132d8c2298ae098071ffc8414b538d36234c48088bb0c42214a541cdc1208927066019044904317644e04533950614cc40f4649a126214a189c63720510b1e35482c70d49029641580a50625191e3238648814b20ac052882118352d4630c8c26969f1b2417d81e5063624244818997180e33c44218c2c96930bec60c8aba95e7370440f884e95af06d43ea856f06191cc631d8b4886270c4c3984a7b86861afa4ddc6330c6e004a410c85b1d791cc6712885f260119166268d828b671f8471387bc862720ac75d40a594f60c4c37880a48627203c4158312847f33e441083d705fa3dfc60a831c82f3296c82b8b10814b16cc46287fd137608fc53d87ff15e620ac6c780a502f201ac72d40a59056029432283d705fa20b44b145b394f620ac3958b4715ae134c2688b11169e16cc3988c1b103a1ff43408e5a8e6329ec3958ad709a62c445a3882b16921cc25a7c82b14f62d247128c8f10b6306a5a4c43322512b5e415872b14f62d1c8448c1b15ae16fa5a3c6330c6e2c4256bca7b0e562b5c0d1863316212b5e53d872b15ae1e7482b4ad794f61cac56b8b1194b6004c57ac2ed0fc12b5e53d882b034244a43984a11860a33d20f7c1ef011127ee2dd85b70202388a27ec4d109a63d72052cebb014a13f460d873190b63892322cb9f0e622e6a27ec645014a407c4fd8a1123c61cac579835306da391c60d84fd0de2318452d87df21561adc2a7801289fb029480f8af306da0c4e60d87fd00ae396a11fcb8f0e622e2a052c9fb1422138c5df8b0b014a2c9c622835306da391c60d9095009a2e0c3fe86e1172a392c632898d186232f47968b95174a49742e1859106262282052cb0b014a391c1b087ff183508e6215842d002502960528ebb17bd029650889fb23c60d3c5df864504722b5c6308a5b18362f4439984e30e5646d405292f919360d14009822d1842133c4fd834f23c6225427e91ef1cb502965c18ba50b92318452d8f2f069e2efc3228b0b147a2a143df8423226a2d642b68f6f0fca11844058b9524ba392c11f8c651b2e26342fc8cbd1396164498980bf014a0c9211fc34f03b2077411f8325017e16444b08967115222b41858d3b18123f7a56bc37f1cb508e60268a1113f63cb43228b8318363cbc5858ba50b9208e44058b9484732f245c18ba509862efc7258ad7187a08e411e8dc522c92b5e4c9899919860ec4778823f09e127ee56b8b0b13f62dba56bd01f15ae2d941b9836521d92b5e80f873116d227ee1b9836513f5284656b89bb1422407a579d17b16392b5e5858aed14230dac1bb89fb8332306a4ddcae70e622b8a44ad10d08ea11cc0dd856785e601ca0cdc81f10a900663cd89fa802f00640cd801680334b5c0cd80188a37175c26985b6895706d481e44459a2602540f3868c862f40dc1a2405d80ba148c28d84451d162252014cb49168e26ec4008b4f094215745ab86dd100a2c4441580290b9e15f45088a9d09562d6c43090c316aa0c5c8e18b4d1906181c0e585db16a62b5c41c80cb102627246618cb31a521ed44ff8594862f15745ab84ab16b61fbc5a48b47137620045a784a10dba201458885cf15e62cac18b896112ce32cc61889c91026159c5a886690d120c44454431795e62cac2ae8b5709562d6c4308b5521862d245a389bb10022d3c25086dd100a2c442e7857d0b1a16442fc80bf01962b5c6308385037a39e480b90cb0ada272c3108af512e624044e888130ace0c5c5a8866918621a2257ac55d09562d6c8618b571cf22d2c0de838510c22d545a38b490b9e15f47b58ee501ce450462d4af38aba2d5c2558b5b0fde)) (q (ReplayFast.packedGroup 6 0xdbc5778c610eae1eae17a925f18863cd4713902c8f1f016c3bbc7fb0ee320048cd475780b61fec400925f0ec2466a392c351161a0db45ee470196860d8458646e78dd6000a35dccb30b1a24e42908de888a334e490e8013084e11448e546af8de6000a34fc66f061222a2347c8dd03d5183697c92eb068d058e0b18167024d1666158817b00e51436867806b0ea510f63788f8086a31ff421e8bd90ff22f7c5c28b0d172e16646dd86f10ff61ffc5e089f903320794306850d18ca263c4868871072e23141a8450d9e9622947758bc10fe219ac3928bd309fa1e4c7c0825f19e616e428691611cb91836586843d17b216646dd81990ff62f040f286f1103a0d3c0ab89f90ffe2e5c3fc8bdf170a2b345208a891d4a490c4ca8cb9071a231406280cd16862dc417d83dd18261b94484890b0cda19bc6188cbd10f63a2c9b98ae48b33178c2ec87ff0ff6265221ecd451b862e1458686e70e761ffc21e87fd161a2ca40f2867b170a2e5c4388cb11d4110f658687bf087a16643ff8b2903ca176439d8b850dce01343fe839d04fe2e5c7e68b431d4202fc30645998f7e10f439d867b170a2c34373804d0d1e1ff41ce815724863f3405f87ff18221664594468f8cf61ffc3fe89948b9706d418644a98ffa36ea0a8c39d037a11e423a9185055a01cc0bd804d1f9903b61e18437086a004a071c0ed01d22fe2016c02d02a200740718bd3212a1ff43ff8ec905f63a943fd87ba81c7007401680e302a212a45a185cb118a1ff43ff87fb0eaa2652321c8512142213a1c9d025161900b63fe86430d1e0e741c387fb073625e41c98151005a4132347c4a91c0d190e00e916c8b971fe40a8801d23b1038e07181510ef6016c5d580e302a21dec02d875681c7038c0a8c5cb0d76172c03e9277107a12a43fe87ff1d923b444208151070e1fec40e8ccb0bb21c020a8c83d105601f4563806b13da46f42ec81508b971ddc3fc87aa89531fe434f86ed0f1e016c254868f0c8512a634f86ed0f1e016c35787b923c61b043bb8b7f095234bc25087fd172112a64c683b10f1e1ee43bb85cb17421a7c37a8b0716fe244c02186ed00b61abc36087fd0c56422425484b91ead172e34f86f50f721ddc5838b7f1226010c5608a7d0f121e2c3c7805b260e1bb435786c10b3e172c3b887fd130a263425491c5048232f41d884a11a4e028c6028fde8f732f343d5c7ab17a11e3e3c78bac8f57217400e8bd28f1f00747368bb48ee34b243ff8b228d3f49dc34f877b00b61dc23bdcfd517951dc65d587578eea2eb234fd27701c51a3e3608bd917a63f545e586f50dda2c34357804d0cd61ff43ff8199102a47646ca81e5131e24344388f2d1ef202fc3b846438d821ff4016c05b03ae2c343fc806b02ae15743ff802c8c7703742ce463987ae2aea2efc23925f2004a2abc0d70179154e33d880f1c821b140248bca8a6714cc13a85f10bea155c009453382a630e2275c8250eee3c8222dc43d241911061bb85d50086267221ec82b003a434a21cc7fd00d5104626185cb1c910f062618b5c81cb0f6485a87e2816f207c324402d97be2f045a18b29154e2f6200ec7fb0ffe00b400e80b70f361ec43d789c1103e104400940b7805a016c3fe81991a1e039440f884d0f460b3c16a80b709d61d5c1e08479073a0e6c82643c1805a207c3d691a9212a0b643d1884d0c4220f481c87fd1d4a06643b98e1b00b61d5c0de811123d246f461d843918ce0f044544439930a41b2072c83d20721ff47528d0f033200b43b9801d10a60b6c072841100261eac2a990952352029432f85f9194e21ac9308fc9123e157484183d71a091046047864281cb00b416d801d0f421a7c0728013212a46a40528197088210f43309083258e17e468243c185f6359c597907b166502de1e683d70786157201fc2db24cd00b63ff8359016e00b41b887fd033240e46878851109e188440f843100b629ac2ae83d7107a3a9470d801d175619a449c8911007e10445b08b33170e2e744358b4912261e3c56f403f87822d7401f886b25aa01f2208c55d14d619a4835890113aa2e22016c359005a420a1acc851109e10ec40f402d80b600b4347855c816f02dc1ac43719a9640fc6e8801286b3016c427881f14fe2cd205bc0b700b6214442790a10dea2bfa05bc5330aba388470d8851016e0d640cc87f92072213c853841086b30d4c0cc40b7846e0c9c2cf837106b22b4c1a980b716250dc602d8b1b10a21fe442790a10de20dc2208cba51742441c5cf437180b6386c71085330aba2ecc5d79107175907ce0da801281cb10c42198013103e3122016c43901ca3954428845b071a18ec40f863905aa300a00ec7ff003a0dc4016843f0882207c6258012805b00747109095005a15741b885e30bbe17642e087fb0332205476b882108220d540f944118bc63b520f9d083081620f475280ef185e1dec48889171d9633e44808d650b56188425c8c4b02ea10cc0f983cf082100762ec805b003a2e62347c2fd163500761b8801d087e1104009881f085e312402d8d0f09d7261c5b1435b879e2ae200ec7fb0bb200b42ae883d0bbe3a942f1805b003a2de45db8b3715c6130c1818dd712de25dc827891908a624ac5b2401d80b62cd42e085d90bbe178c1b8840b005a1574275801d06b620f4752805b06061ee43e1904e86b7) (ReplayFast.packedGroup 6 0x2484661830f07522ef41938b3f1bb20d4c1aa815f01562c2457582f5037a11e471b80670302068488b85e10bb62e4c5d1857312723e4c3368de480cf2bac0de82f508f24d545de80bf0022047c16d85190cd619a40ff8bcf178e445c03386f3162202242ed84d50036496a28ccaeb17022ef405f80230a3215f42f080d1116619f436086871a7a2b9233ec2630fc2496c6f8801b0cfa167228ccb81177a2e4c09a8c650d161b0428c41ff977a19ac3348bcf178e019c3798b11011213f415a811303fd0c9e17e8823021a223c1eb8cf91b5a0c8405f899515062ef45ee916b069e334c661832716120dac57581bd202e316c07f80110ada247448d86c10bf23fac4198bcf0e5615fc7b78f66923b04344478cf907ae45ac6d6899515062ef41938b0906d62bac1a7856d06f20bcc7b3891b837a198c45dc62d17610de60de8a0126a90c9e447810d05fa208c1eb8cf91b5a0c844ca8a8317ba20ac8b58023069e1eac4908cd319860c3c1d482f5064e2bac06580c706f222c42b68e270fce1cac45d8797195a20cc345840b179e1aec87a826f0bfd22c617a823908f206d4008804b23250de63578bb0864f0434447916b132a0bd411b832705fa0f5c67c8dad06422a0c540844f00460d3c4908cc3022a27b40de935506f2102c11c891b123a3ecc50088b102be02ac36080d11fca31945c04a83a2d60d3c187836d06de216c8078d7915de0bd4539c9ed037a4d5411c8a0114bf1abc5da4a018ada389c3f38e29200d27e6187836d201e0d5c5968b7b256d27b617a8c7e933b15fc3914995911e043489f4987821a223c41587bf2335223e02d810d111e2ec24bbc7a5109d223e02d888f10ce2eba489cf17127122ee23991851b1122468d187a103e64182447c05b021a2ec444787a10f46004c02d8869112210cc5b14891911e1e8c8224889950228e45fc4887910e2ec2266c7df0fc21ae435b856d099a2224118488f821a223c427c851109e10c440f488f80b62ec402d888790d22d8a438c6f91e690436438810d003a2ed2438c7fb021a016c1a882f10dea1ff43be8b9706a217642f18ccb174e055c52f410d8ffa221c7b1888710e2043402b8cf9061e19ec42e8b910de223146c7886b95ba21ac1b58afa910f21c408680570f5633e46598cc310460f5c17e830f110e1fec448885d1176231440e85c10bb2223c5008a4902522ba456d8adf1b1e15cc6ad8ad10146164449c85fd0dc23a2c0628fdc911f33e444382fd07ae22ec40e85d90b821fec659830f019618e478a8913111e363c59e4913937a3abc57c48bb8de21bd44898f15160d2246438810d00ae33e43fd88910de24d92448c7fb07ae0bf44628ae30c72305c78a804b166e07647c68b00910f0f5c17e834f07360e7418e886b01961fec5714871821a015c42f8cf919660f5c17e8b5f1abe21745b586f10b0e20741a7831d14a6032c57b816f15b1161e2ec85e316ba2d8461b8ad8821b217c5b1810d107a161a435c3d705fa0c74634830f14a639dc907458799f220ac2c388c50de22b1a2c3cb8907ae0bf457086391e2a2cd46658afe821b2d4c5d5885f10460f5c17e885d0cd224e471a8b6317122ebc2c3810d15fd161e67c8cc303ca1b242c3832090433da403d81448f571eac554878f0ffa2b1240bc85d0f87007456647bb89861e0c7d847b986da0d5c1b78a9115322a3417a842f18fd1eae3d5878f15891eae558857d19f2015c780885f10ba2a8456087ab0de2032c4628a8c8f5715f402b807900ee01d4029804f00a20f5c17e831d06421eac54687fb237207940b78a908f5715f402b836b0c722a446658a988f1f216c780475780b629b237dc4831d4d1aee290851f1065121e17681bd26aa11e46f891f283f70c9440481fa85e31ff402b40219996015a001c7fb00b620048cd925f090e016c5ee800310022f7c010876105e234cc71387e9070608e432d8478890f016c4008609090e0eb48cd448780b6180c5cb925f000620045ef8021090e2d6c4048b29020a0f5c37d919b05e6389c11c86ba8df7016c8b546bb961a2f745ef916b23360bcc63f8aef24c6174c67c8b85139235ca243c05b24be000c400802117be44fc8b582f308460f9c7ba400380b6200400186ed248d008602d86bb000600848b7400380b6000c37d83508677338434c40219056016c19d805b00422024594402180b61aec3fd8bdd1796121c2fc8f010eae497c30182f30ec22e5c71387e90fc2193c32b8773170a173c3688813139232cc0108b0d03ea1a6424989551ab616dc5d34021938e301c5e58b4314822a240108d5d1ebe2e9a3b8d07100251d5e02d86bb0c06015c8b546bb80b61aec3fd860721891aee404805b0eae2d0c40087fb2336016c3fd8bdd100e2e5c4008bdf16520bec24385f90dce497c35d82f30ec21fa458687e102f2195c0fa8ad70d322d6c63e83d71dd634d23abc05b16862ca417d875706a22c345ee8801100e2e5c3b886e70d77016c5ef84870bf229045448f0124be0a4c17987610fc21fa40bc879315ae2f4c8ea8b5b170a0f5c2e78d69139232cc6698cf91da620cc6348e930d761cdc740477180b61dc23abc05b0ff620045ef913f0ff61bbc1cc805b00920bd492f81bd03ea1d8423c86991ade1eaa37dc6fb0005121e404805b0ff62f749678b290e4a1e3c1a784871af2)))) (q (q (ReplayFast.packedGroup 6 0xbd40128115019617540258b97102609ac13289c70706080c6038b4312a20cd405a80eb08262e9c19c85d7027e20cc0da86371ff5038667c83d705fa0c74447898700222f640868bdd00ce1eac4908823076a3f1c20581c505860a545bd8aef1f16032c5cb80e114be05820e6c4930b3905860da840b16f62bbc17a802503b22e1402585d504d609941c18b43082a02d45d385d7027e201c5e0413f84062a2436e8813139e271c4cb8c0712a2039c09f8bcb0442089489285ba827f355c67240e199f20c745bd8aef01962e5c7c582f508f20e0c5a18bb505ea2f743578603016a2e9c31585d70cc102d657780ef0b9a08dc544802503b22e1402582650406254448b89191202274c7c7881313b61b7484b407b911e261c0088bd9021a248467c882307ae0bf48b582f500f60c744f1815f15de0f441da407b911e261c0088bd9021a45ac17a8bdd061e01a61a7836f1af229cc5774011911e04348b58067004a07644c3810d0f5624846698cb310460f5c415830f075201ec42d8bd5037a004458482f5073224c49aa840b230a43d47d981c5052a03840348bbd03d61be446a88dd06f2098c08f81a5027e227c35d8161016a2ec40e68b930bf6164a0e6c603184d05860de893105ea0e6437c826306f2047c0c083ae827f2a040ad813f075a276c5d8869908fa12bc3018d6c80d32484086898717aa06f4584893108163ecc09d839905ea4d5403381d919a6208c1eb882b05fa0c3c1d4867b039a01a40ad8161080e20cc5d882b5183619fc26a893906f2098c3f0823f0472047c01f8793222e06949a78cc7151d0736490840b21ea09b47d9810d00ce07644c38bd505ea208c17e80b512722ec43358cad09aa2f3c54f872304c6047c15a84d880d303840338921021a261c5ea81bd161224c420590f5052a3ecc4478a810f56334c659882307ae0bf41d481cd03c206040d28339106617e43308c270b8208fc0348b9286731d0434b423f8bc2176c94141e1837a2c2449882d707320bd4540811f089a0de46c0834309aa095c43981371e5a24e42f08e3481c3019c490810d130e2f540de8b091262102c87a82951f66223c0ec80250f56208c17e83a9017e057c05580e1039a0b5c0f08343102107865de8a811966445c2e085e10bb62e4c09a8ba31ab615cc2fd8fdb127107360868b090732019c0ec898717aa0bd428c826281c302ac0af80bf037a24c41cc82f50df207341bc811f04c50046086885b150201ec03380250f56248467c8cb307ae0bf40f081db00220d3c1c2831d167e376420b815f015643d45c080e10b8217842ed8b93174615cc0518883113e344c46588f5047e2082070c3d70f5604344c3806700f6216c67c82fd00220d3c18e80bf12420e1459f8dd902be105c87a826d015606f44118339179e2ec40f28bbd17aa1d2c26a872301c215fa19cc1db03c207945408cd3067220cc1938ee286732a0439b870b095a3a0449c40e1846e01340988b8103ca2ef40ec8cd30202068c5d186610bf220cc395869909260ce439b880701c22f3a19cc1db03c22a040128cb3095a170c9b54011821a019c03d885b046e06f43d5892119f232cc1eb82fd00222cfc6ec8353063a02fc0af80ab18b6039c7328917120208dc62d80e7150200945c0804d027217042f085db17262e8c2b98f8f01463a42008c10d00ce261c42d8bd50a3201ec086898710b62f544158237037a19f418783a9009a00442b683790b0a0bcc2f08338802306f480b8239002231fc23a80ff05e63e14097467d809a3cb203dc88f021a20ac8cd810d10b62bac33e807a8f771b5433887ba8f8b1e0c388467d821a0f5c03381e519f20bf478a8ee2895b2e4c0f28ee080f7043442d8aeb0cfa12b458487c5167e0d5403d47c5870622c203dc3d710460bf40868067095a19f442d8cf915d638147c5831d01962e4c4908b3f1bb2105c87a81c5052a04ec58482f503b20c3c1d48bb10f8a23244788145030201ec561900100223da461289e914ce2f1c1128c6c8f8b2a0401288d910f607ac3368939198e15e43158ba28d2f009476c467d90b6019c0868518895b019c08684ad10b614665d884d58dce1abc4c18bbc895b216c03381d9021a33e41eb82fd15d612b45c980cb1e2a0c74584834f10dd12b60868aeb0ada019c0ec892119f2334c41183d709aa2cfc6ec8355027622ec2568bbd14a62c2417a89290fd21cac41985f90bde2ec226ac1d909aa2c240f28bbd117612b62b685191c4e1a6417984ad0c3233a403944d585ea0e0c3e24067911e043467c83d705fa36b4190834f132a45ac5418bdd00ce1354575835501960dac59f8b9316120bd437c88b11c4e38a42b685198ec20eb430c8ce889ab019c447810d05fa0f5c67c8dad064202fc4ca8a8317ba45ac1a781bd09aa2c2462d8353167e39e480b80ff0022146460085858ada0de417988bb1ece272a28cc5e1009a3de226ac88f021a45ac0de806705fa208c1eb8cf91b5a0c8405f899515062f74011834f12420bd437c893106f2102c87a8fb302be02ac0e68011023e0b6c13186970fc10c9e01185fb0b0a244c44d41cd84da06f44988a810302068488b85e10bb62e4c5d185731272073475f887b0ce63dfc5e38bcf03ff1e4c4244067911e043417e882307ae33e46d68321017e26545418bdd150245ac011834f0f56) (q (ReplayFast.packedGroup 6 0x13e08d8ac5009e0db40f58a94809f3c0408d8ac50586099c08d8ac5061e3c0403a807700a201e4027805300ce28b436982371002200c8dc8d1f155219a40f288e9191a330c67c89cf10c61a244098aa10b1617042e985c5063e2a3455682fb01622a620fcc0cb0ba227ca08dc0670ffa015c558409b99c207e204cc8011591019e028807900a601dc027807500ce28c408d8a9501322b141228ac90516026c55a428b86da079436f884719023ab204dc099158a026c3748aa481370264562811b152a0db41228ac910ce2b04375809b012e216c4348acd15421e6c00c86b9153a080c00188e90491091608d8a9501322b141b6805100f2014c03b804f00ea019c5188801100646e455481e50dbe19ac75688e919863194552409981321fe4564409982362a541188aa1102e2b043788099069e0dac40e85e31519026640b8ac10de2025c04c88c50ffa2a345528aa90196174409388bd0f562a740358ab08463217c3e1411b83d6046a100c78f159107f636f881283d71e3c072417390d203964028ac880cf05cc0338ac901ca2a84434811b8ffe2b12072c7ff158a216c0f5406782e62b240338ac110ba07ac22d40678236019c11b879303fa09141008ab50e961a644038fe91d0e0f643908bf103aa149c8c890ad0fc6039422882f30515080612281fd152a1e4c0b98ac900ce08dc7c083d904060754118820106a22a841ee82b286a305cc56480671f02080c10088e90f562a7400c8423228a2b3442d8ac508720e1c68080179c12005a159cc8d126e026c04c836508ba217c2058851159909160fe82a700ce3e0476083bb048a3364566424582e62b2442d8ac508722ac20fec793152a05cc564806700f201dc03a8053009e01440ff91b903fa091410082031f0109161e6809b013223a464687ab126e2a74505897b08160fa4550836508b907f6028805300ea01dc03c804f03fe46e43c98a9502e62b240fe8203040223a43d58a9d07921c8c503814d156108060f2809b012e09143708aa483fb019c7c0411b952a08dc03c807700ea014c027805113ca0d448dc81fd040240540e882b3023609dc560411b82e62b24033809b013a1cec36d8867158a1ae408d87730f521f246de89b313623e740868aa11b9e2a721a8c23713ca0d440ff8ac086a305cc56488670ff62b1213bc7930e4505ce0b98ac104ee2a8443688650f862b1213bc17315821fe4562886103d5099e4028a9482e7019c11b816f8f261d3439187210fc21f7c25a82c90a9a149417b801313ea01cc41d8173186a364a033c07900ee01d4029804f00a21b040b791b906a22b14033880510062a54554836d1e6e32344e78d691549019e5648067152a202c554805100a601d403b8079009e05bc8dc8351158a1b0455285cf09423df445689cf10260dcc42d826680cf0144029807500ee01e4027816f23720d4456286c103ca0db479b88e900ce2a7442d827710d22b345608a0915410d46360809b012e02740cc86f10ff21ff40f28ac1154a2b24554873b09423a2c4c6898f19860ec40a189b109de09143e484b911150d0e42d8acc867321740084327959a0b0e42d8ac884ef21b44308267954207ae4bb8acc82c30fec0b041e190c22b020e2c6bf22620d220b7c6eb15821bb4562880102c3219c564413f97be487c67e40b5836a196c829407b87224d52034c6310c5a004a012c2ef00e500463fd87fd172e0d440ab8011069e0e541cf85a507360e2c5948aef0bb22dc45a182fb174e383c7d4401186a212a43fe8157172e1fe45ef802517b24b543ff801106fa2bbc5948d8f0bb22d0c17d835516e22e9c1ee8fa8804b1ff41a884a90dea01a43ff8025165101a61a88bb51d4a17643be40258ffa2e5c5c28bdf17821cec0348aef0ba2012c1a884a919962d0c36c86f502ae0d54065859112c2259c6038c310d1a00940ec85d904ce2e9c101909880d30d440b784a8804b17cc1a8401186a21bf42f9400399f20434447801117ba01a458687251fc62f040018e9301c100162ea92db1ae5000e67c83d7111e0044034810d17ba2c347f18bc1130e2f6403381d919a6208c5da86e7000a000c41985fb01c1000e28880030e561cdc34c8bd3100e0afc2574005911e004467c810d17ba01a45868fe31782261c1eb82fd0e4a0c740338e8515121eac669882300f620cc0708025113e26a468981db1cfa031449c80051d2101ee033802519f2223c086801117ba01a45868e850f56220c465889f11ea344c7f18bc1130e2f645da86e700f60f5c17e8725063a076c5448921104617fc73e80c512723a44193867317a609dc5e58715028a06040bc407b821a223c8b54069911e04348b5888f130e00445ec82f5021a2f741878069111e004405a8bc119f20f5c17e831d00f62bbc06580e1900e2e5a03dc88f130e00445ec80b517821be41eb806703b233e417e831d170a02fc17a807b046e00943d58921196606f41cc8b7b06f2098c205811f21ea06840e28295026607ac2e085e10bb623745cb8ea50146227a05ac88f00220f5c03381d9021a2f744c38bd919f20bf418e8b85017e0bd436e8a5f016a2bbc0de839916f60de4131840b023e08e410181a1168604cc19a85c1207502d617e88230f56043444780670022261c5ec807b03be33e41eb831d01c202ac0f38a5f19a607645ee8b850dba) (ReplayFast.packedGroup 6 0x13c22244af8062013c5434095809e02520a5c031009e052a256c04f00622732254c031009e355a242c031009e3f0a150c04f05410ede0278031076d11f6018804f0c51116e02780311b911146027907681eb013c07a44398062315a1f8c04f0e8d0f7601883f085cf013c01882e687b3013c4ff43d1809e00c446043bb806223da1d7c04f006221fa1cfc04f0062257a1cdc04f00624daa1cac0311fc90e2e018804f09090dfe02790ea86b7013c7d7435180623b0a1a1c0311cf90cc6018804f1ded0c9e018804f1d010c1e02780311cc10be60188880801300c400442f1806221f2164c03110ed0b0e018887a856700c44ed42af8062013c5fb428f8062013c453428b809e00c445142698062013c44242678062013c44e407f8062013c03f4259809e220a126c04f113d017e027805e8493013c44d4245809e2262114c04f1a2508060278e6e83ef1b540fb41eb8366178c09b881d0fa2068c33241e1981a39cc58041cb9fd62efc5ca84e31c961a220d8c7e523e60bda0b9c349134e0d120b0d2bd16ad04060d88101026500ce6df803281630b244d64037974a0cc45ca403588f60abc17c403182e62a040188a8510b60932019d1a3002500c6401817315021d5c544803514ca05cc54080371492174c0198a4d0eae2a240e58a7510c2216c53e8a850de60bd4530804b195229541b1880114e21b7463d8030806f00cc5268757151205cc54081cb14ea218442d886314fa2a1452e82f526ae27d43b180b0806305cc54085cf006200dc0f5403590c62972019c173150200cc36f8a710eae078454440338eae2a245328173150200cc53485c50ae6058442d836d04cd00ce0b98a81039629d4019836106ee0db41b98a551492294452e837f14d900ce5328173150200cc6b48a60806729940b98a811392273c4e88c8d19d600d452a820114a23cf40198a49045229744008869150908a68218a5900062004542403382e62a0401880330ba63d9201ac035138e301c019895114a208063ab8a8902e6096454041eb8dba3b1a0b9ca610ffa08045348031006e29942e181eb14921fec53884a102e625cc45684f10dc21b6452692d514f907ae3fd81eb069e04540258201039629d43ff8a5106ce0dac1aa8a5d149a295437a8227051d07ae0f5820114d229942e18573006200cc250822901960912100c1cb14ea1fec100805103ae29b2100c201149909163ff8a50840329843fd8a710dc2080452487ff14a20dac79e88e919861ff453282318ba2032c7a34201839629d453087fb14e200d40188033072e17743ff8a5514a20bec1188a4d06a60802118c6f51299080637081e510f1072e0e5869b0ffa08c20f5c7fb14e1072e540824d048a072c52a81eb14920d8c1458035006e1b14672899b123209a20f5c1cb14aa08040f58248851729c40f0c80103c1092601a80330492245485e8a5904d20d3c1ab835d06c2294452e8a4d07ca1ad2134c033006a216c4a88267950a20145284249806a00c401b8c8d132e30a467286ab14f229c43b9874b0fca1f7c16f86f9149a0d8412442018396158c530820114aa245442d8a85100a08641ab895684031b4401a8031006e22b44cb84f319ca173c1338a70839708040e58a69208229b2133c80714c90806524825914a200d401b885b150a29843688cf7139e265c672820084b3216c4028a84849b1d5c544423180ae29b20e5c1cb14d907ae11881e190b62a120e5c1e11502016c544869b006a00cc01b81eb150a181c1188a610b9221844318a7d14ba200440181cb14ca46a44c8424590c229f2118c6c50403200453841eb83c22a0402d885b1511078634d82f082e7167c2e18db082c3204c6b58f3282370c1418340eda48a2dd42e78b86816f023404780ed1f7902663a680991076181c034409993ea01a430881ca80d31fe45d8405181321ffc3fd8d8f01321bd4462804b00a202dc1cd87ff0ff21fec0088d9b14c601a41478221220a046c3d38013036a1364177847b21ca09aa08dc6b723f238b452b40b78ff61ffc04c8d8f016e134c6cd8013036a18dc2ec90de81cb09a4135822121c902de37a86b70f4e093204cc6f5013201443fc8e8721a502663fc80510ffa332c3ff819900221bd404c8259016e434c7c0820301ca10e470f40e58aba399c0728b6f16822bb45ca835b174903960868911199e48a205bc4d109a602dc028916c816f366c00986f51f0208840838c8e8133014496a916c80a31bd43d28642809f0144562804f15221ffc04c8ac90462205c5508ac10ff6363a04cc0510ff22b12028cf01154a02dc5548051156a216c04c40b790060802058c56f222102762b68e290cbd01462e78050812f18547bd407995e637043d080b680ef1d8c4fa405180a2025c04e84a10dba18fc40940678dba204a028c34f009e2a440288a9906ae0d8c1ae8a95151a2a840de806705ea2dec03d910d07f62b241a180758ade225c219881f0026198c29b932080cf2b0443380e480a30d3c0288a8d06de0dd454a8aa100ce2b040278a9103c22b3421781610e3234da033d02f100a0c9a029c6f90d4101461a78051152a0da455081bd009e2a440298ac105ea2dec9aa87b904722b342b6885b159227d43b18ca12046198a028c173154206f40288ac100a721848068acc80a305cc550804f1522337481783fb064d))) (q (q (ReplayFast.packedGroup 6 0x17dc2f6813b0bf220cc4ef89d9120e31dc6ec8a7683af1fec028801d002221742be882b0bb21ffc034805703ae18ac25b807d0b6e1bc4268868110390e1e3358ae7160a024c5be40518ff6014208dc2c312a501463ff8050806300c44ae405180a20074008885d105615f403e83870cb901f6591807d15d22dfc5dd811b0d26032c2e881e506d61fd473f8f46870f0e1c2be87930de23e0435b881d096a176408e8c5502a23b0208ec11d1c590e1e028801d00222174415838d073a0e1c21e8b2315d22dfc5dd8b3d187e046a21ec38d00a215f403483a18f261bc41c38f8105a21c8c50381bb0ea201ac92f864910323caa1c6c051003a004442f857d1da22c4c5ae8b6515ee1bc47c081e50dc2080c1d0838d20922b643fa8abe87431bc43c986b704be3e041d085e3096a01cc0dc82d10e46315425d848f24be3cac71e405180a210f2054c0a9066d1b6e0388e3e8d771c8c85a87e4826f06cc07f81368ad3004c2b68633261d12de31984b6801f26244b289070ad20d940f286bb01960dac2c9800f06462c5482883df09091aee0f285690afa2b6c09486e11d16164c63290590e861d0433784cc8d2f12843708d2e8c931e4c34b45b594662c822b4c0270046164a2a8cdc11b7e191c32444f182a2157221ec57d0cb90e5e3fc801686cb358c57c4277858623c20a8c06b00d1021e2da80568043021c1e24017803a005c21e8b83003a1ff42868b950ff62efc02b806b0aba1ffc59382fd00422c2c62286e102a22f440e5898f121a09dc1cb8f4915d909de92e856882a31fec5df8b83003a1ff421e802116161b843ff8c4500d6157459382fd00ae2e54725850d17be05445b7928106ca0f3c5258e391212248c61883b310ca3a2c1368bd70e5609da0a8c4f1087a0e1c3fe80570ff620540a8862b0626231c2db823914760d120a8c7fd00ae13c4378843d070e1fec010804d0ffe01ac78881bd0aa231840a881370c0a44c48fc823889e31fec3fe843d00421ffc32588c50bb23c4221ec43d0bc613c234bcd931d0e424439445b58ff61b6a21ec01d0ff61abc21e86bb161510f600e87fd0d2e10f22b4cbbf17a2138c7a081ca887b15a411b86af09e200745a0855d087a2dbc1ce830f009a207437881bd02a204dc71b91f1007e047c86f8db50b6a1afa21ec7fb177e0d4c17d8b83003a2f7c3fe8b95079e292c372890309c6301c4328ccf17ae080c21e44f18ffa0074278856916822bb45c187fd172a1fec5df8c3f161601a436dc05101011aee02881d7002d1abe00e87fd09e11a5e03580168cbb0074278c057002d0b461688e0283a3074411944cd818a0334278445985f223921accb5d10c62e120e6c0bf03990ce63f982ff06021a24004893e846b08d432e87990e4509fe5d88b6310c60cac5da423186b2433a034c01d002f1bb4008880f00d22ecc70e819906721ff45c48baf0d5e2bfc3fd8ba9002e2eac37886f5118a24245bb8ae1186207ae1b58230802f005c2ae880f00d22ecc1eb82fd0d5e2bfc3fd8ba903ca1ff45c486e7002219a435d8b3516ee3b3c632836b130a2b8445485e304fe38d200bc0110d2e2ecc70e8697158e005c1f490ff079a1ffc58d86fd00221abc57f87fb17521164266846b03d6097c51786f117561aec176823321f62cd235dc66906a62d3a0f5c6af009a2ddc57f87fb175215fc3e981eb0ffa20745708b890bb2285c04944cd8e9e15bc37686af15fe1fec5d48b1b03ca1f9439d87e90afe06d46c28479073a206c04b907e88b343fc3a78427084a11842bf85ca802f1ffc58d8697176600443578aff0ff62ea438c8017166a3874266872b0d76102c22c8bab0de21ff446290348d77004434b8bb3002e387438c86fd099a281c0dd8cc10d5e3d1423b82df0fb21aec7c08baa899b004434b8bb31c3a1bf436d84cd084a37fa36dc0110d2e2ecc70e87190dfa15fc3c98427036a2eac23b82df0d75133635787ff0e32004434b8bb3002e38742e582df0d762eac37887fd0db6133235dc7ff16361abc57f8017166a0d4c17d86ed0ff62ea40f286e70cd2083412188e91d061aea2e5c7e50ada15bc2e58012802f1a5c5d98011002e387239dc6f10f261f8200bc3871a02108c00b91448e331a5c56346fd8dfa066238ac85f00211bf634b8bad1766004470e87fb17521a5c5d986af15fe0ce45d786ed2592263c486898518ce004437a8bab1b4e350459a8203070e43ea37ac6af15fe1fec5d481e50ffa1bc45bb8b89118a2b841b591831a111bb63578aff0ff62ea43708b7686731a5c19c8bb28dcf1fe486746db8d5e1fec3788c0b20991b664028bb28d771ff45c446af83320c3c3fd87f917661abc00e8d8f158d1abe5b1885f003a004234bc80f00d11a3615985a48a9b247c59a43198e961be4390854d0fbd08561478319042919fe3b1883a8cfb023c04684d7003608d2321c1a5213d18fe45982488c53039c73245ff914a296c85580128a87175c5d2408b8a863862016c02d01150fbe1f782748be72f3c59083571675022e0458bce8bbb05542fa45bb82c222a22d2c7390e6e08a22c5ce5116124cd459f4585938e09044e789971eda16aa293c2c3051d14665d58a0d16ed13c6159822889b343fc239411b960e217458540318062046a027c04f111113560278c8a80bb00c4027805c81c700c402780e2888b) (ReplayFast.packedGroup 6 0xe4429455182ea1dcc0348bb101d62c6c4e489cf0006265c5a68d7b1732216c2a8465d82ea01a45d888010f2a119654b8bb282eb05d45d980691762216c23245d1837a2b820bac19902ea17445d785550d261bd432e86550fb611da37ac6930ba22ebc0ba8069176203ac58d8d7510761cac3a68a03175a06ec335847508ee199c1a782f50b822bfc36cc1fd0dbe07946a746938ba22ebc0348bb101d62c6c1e683eb13ea2d3430d856f0ec61f7c3f286c105ea11bc57f866706da07942e08c708aab15544fa861b0ade1d8c331846f0fc915562aa865d14061f6c700465d8ade0d048a187dd251915566ba883b19d2280a214ccc31b2a2ea2012c9f5138611cc0dd8024846321845da417580d22ec40758b1b02ea19741ab836d06de2ecc59a8aff15c210bc11c8bb5046215521bfc61d144e186c1fe8c9884630bd42b687e500ef01dc028417580d22ec44278bb506fe213c5da8231081601a45d881750ba22ebc3f287e71aea1d343ae876314061b045d6873d175227d40dd8ce90cce18842e0842910262bfc4e386f3193e48ac5d545d1909e1a4c5da41d79076198c0dd875a82eb213c5da840b00d22ec42e88239166a05d44fa856f0aa905d63498baf10062e240758b1b05f601a45d88b7702ea173c1a0883b0d8217e440989c9138e330c6598c070db22eac6168aff00a2075a36cc0691762173c37586f317522bfc0f28eaa8ccb109466b45d180d22ec42b685548463213c5da823100d22ec421987dd0fb60d041bf4231846217422f1c867176517462198465909e2ed2219c693175d08c62348461059a01a45d882f515fe08c440f8bb508522ea41bf8d750eba20ea214c069176203ac58d81e50dbe216c5d98d751076199c395874d0b822eb40fe866b1a9d0dfe42d8bb284630bd457f846908ca01a45d880eb1636199433185c120ce2ecc54b840b00d22ec442b8429166a2d346dc8003122227243a38c2d03fa080c5d58fe9175103ae0348bb10db2216c5da80eb0dce2eaa075c5e3175e01a45d886d910b62ed48178b350d0203ac3b987a30f2a1e8440f8bad0072004c33881b518ea2bfc3698cf1132e273c40985c10cca15bc3ea910d095503ae2f18baf00d22ec436c885b176a40bc59a86810eae10cc218873b103e03ac3a3891913a608c417a846915fe19943699018846301a45d886d90d021bd440985d1046103ae2f18baf00d22ec436c885b176a1d5c219873b205e2cd41068aff05ea202437a87e516ee2ea4395866901d624446618d1b0463202c5c440eb8bc62ebc0348bb10db2216c5da902f166a20245d4866916ee10a45a68303007214ec218881f08661cec20582310d02289419b80e70efa2e649878c9315c22e2407584a106fe3e5a3bec4510b92130c2bc85858b0a204a3abc5e3175e01a45d886d910b62ed48178b350d0221540cd897f0c420bb45cc86f50eae2b842e68813138e09042088b768eaf0e440de88968e8f102c21490688e7715b42b78013221a468c21882ed25a11c6617a838f08e51bf63a082448deb1b042f18baf00d22ec43f38e0d221a2ddc03d86e900960d9457f45e38bc61b62376c18503591b9e6ee8fcf109e1b963d780128d2701a44308bb08d0319741a780691762219c42d8887175e2ed48178b3506c60d845708aff037a2dec17a8cdd00ea443232ecb1b00d22ec41b78ae106ae2cd41b68aff06d22d8c0de80691762216c7d18e2f176915462a88bb48c9701a45d8886909e1178e034886717610c16473830506690bc617888d0846308c453545d180d22ec42c3c5cf16ed14368b7805b09e320045d9443d844207c421e846504c912ee2158476887b07c437790ae873b0a1c009438d85ea11cc66e8f35032e296a1c3c6d11af5030618080e901823b7a191c4970d0907360e68322846320ac8678e310f2a08c21b2c56d0ade4dbc8868cdd032e06ec08f8a2a83af2b841b7885917122ddc2e7856f02ea450c2fc836503ae27221b2c36f10261b740cc41d796ee2e246598927033320045d441758b9e1cac3a6875d175a2ea436e866b1f12204a094c16b07b104362188433002611846f8932081032dec2f2407d85f60b12035c3991c55015e1bd856f0ada08e444a405185ea4d5a007c57d0cba003c00e801110be1fec02b87ff16262d940288b6916ba029457b8697131a32f42c3898f121a3b442be86f1103a0d3c52984f080af0074008885f001e1fec028857d01022d8a007c0510ff60074008885d0afa003c04087ff1b1e2eba007c05703ae003c0cc87ff0bc6170402887fb014a20ac2be801d0a1a00442fe85fb106201a4035855d021a0bf445e896f00fa26fc0948a2916f22ee45808ae31ae2032c0218f151a4e0dac24a8123120603a463b88a90cf20eda094c2fd0afa0e1c83588a9197a2614481836503ca3c54094868a80fb15f43f88573137a2dd462c90dd15bd003e0cc87ff00ae178c0eb80510ff60294415857d003a1434034806b0aba0f5c41989df120e003c2b989bd11e6079462c400f92ca15f44df800f1f4e2b8a02bc06910560074008885d0ff61ffc03e81d700a202942be850d00ae01ac378855d03322074462864b021a0f5c1a7896f073a1adc3ce8f05003602940ba81b50c62420433085e907190e762be921107ae12e408e838d0c423c3c4c08b7517362bf461f8ade871b)) (q (ReplayFast.packedGroup 6 0x21c285925f0be9021e02d8753010e0f24140925f0a65021e007805b0ea6021c86290ff0a0a317c30285dc810f003c02d8753010e142438f83cb0cca4312043c5f700b61d4c04382a324be1772043c28107920ad43934015a6a6157c140926f056a0f1c7fb82db002900760a9857f2335005e2e9858d0b1e0324242401186063eac522400f8ffe0e5c3fe800f003a00445fa80450ffa021c3fe87f9002e003c0cc86af0de223140a7855d162e081457d82310c922e3c7b1920f10d61b846588fea84631abc37881990ffa053c2ec84b70c5633cc40e8eeb07422fea102c7fd16e6003c1cb4199872e003c0cc823080fb0d4c17d8951200201f4102852684631ff45af41d383a60a920ccc01d0e2a0e5a0c4c0ad02eb016c022415182aa01120a7c7fd02a10516280807281d715745ab40ad80222f72054c3692009022e05680a880d30c04161403380663fb432340339f7600ca023c37b068901160348bb1008e2d8c436804480f306340c88f6a808b01a40238baf008a09fc59a4045808a05d458d404580d22ec40238b6306ba2ebc0458045144a21a44318bb3176a33145d58079169a110c5d6898b0ce203ac2c38045198a2eac0348bb1222a0662075c40d079e0bec4e489c719f224846038d9d1a62371c18e81c9076a03140c48145127223242ba82c28117011c03482e1046101d61459055073d01962ea89f0808b011c5b18069176203ac03a8b99008e2d8c0348bb1029e2cd41ae8b770b92011440986dd0c962ea2022c069008e271c120823100d22ec403a8b9916ee172404580450c423364032851882eb01a4023823a829f022c023806904fd022e0348bb1008e022c5b14075808e2d8c0348bb10c6a03aa022c04716c601a45d88045011501964018e34808b2ddc0348bb100ea053c0ba863517320b3c5d4843b169a10fc59a8303008e2d8c1ae82cd0572102c3108a250dba172440989c9139e271c66188ad132e301c1208dc708a6291478980f301e201141598aff0de62eac28c907b0986114410884390a820192159c04716c601a45a689c919f2292c58d823b900a08c2022cf130fc21f9c3958563060a0acc1618893051e12fc2d384f30fe2011411d8686859f01a40238b63087e2cd421d8b4d05ae0b347f486a317562eb43388b770986446c57f86f90fc21d74118c887176505d60238b6300d203ac5d8414f808e2d8c0348bb1103e03ae4318bb480eb011c5b18069176201d45da881f0f46022e4368bae80eb011c5b1806910c62ec2023c069176201d45d782310116188403a8baf02ea1dcc0348bb101d62c6c41e884d0c6a207c5cc82b90f620b543d68bab175a1b2c338814f059e2b842e688131392273c4e38cc31d9a131c02385e310060f0c71a89c51699011e0348bb1089e219c5d9850d07d62ea48848d95008d0b3e0ba808b103e1ec45d587ad175a19c403a8baf00d22ec436582cf109a20f43b980eb163606f463f8479166a0e6457f8cf110ce264c2868428829f05d4045881f059e21340758b1b00d22ec41a7836f0ba211e2045c0eb163601a45d88433176a022c1ab854c811710cc5da81751f764214255817508662ed403a846500d22ec45d7886717663eec8428bad10022ea40a780eb1636247c59a82fb17561b2c3b9844f0116264c4cb8cc31272273c69288130b020b864018b8881171cb417d806917621b2c0ac8d0319e20b844d1808b008d0b8625c80691762273c45088130b8216842db8b98808f1cb43658c3112d2268c3618d251c32120428a8959129e23fc4ad82e10f92136c02344ab9f92262a232c4330dce2ed2219c07508650dfe1c2860c80eb05d403a845f06fe2eca22fc7cd0f9e1d8c50189f50c3a06ec23b866305b606942af801286ff05d403a87cf00d22ec442d8bb50f461e8440f8013112237c4255407596ee03ac58d8069176211945d486dd09e22ecc3408bab0cd21a4c03a8aff03ca0dfc30b8b8918ca311c6b4437f81d62c6c2328ba900ea2bfc0f2868100d21c0c2788bb30d262ec436e883b22860f341f5856f169a1fa46d6846f19f23dec4e4901880eb11942788bb30d262ea43408bab00d22ec40758b1b06fe20ec1e683eb169a01d417e8b7b15c233dc4e48cf9063a200c42c407588ca13c45d98ba90d022eac1bf883b07d6450c17a817505b61bd432e855108be01d40d2844c86ff03ac58d8069176217e430b837f17122b8425087688cbb05d416d846509e22ecc3498ba901d62c6c0da84630afe004c41d8bad0f421cf432e46f588ca13c45d98693175205d40758b1b065608e42118bb50f2e157c7278bad0cba20ec23185508d2703ac58d806917620d5c1b6836f166a2bfc57089ed037a0dfc11c90230aa11a060ba80eb163601a45d88a5b0d020d5c1b6836f166a2bfc570842d13d91a060ba8793175a296c0da879b0e7a11942788bb300d22ec45d486dd01d62c6c32e883b22860f341f5856f1ef62d3488885c115fe204c0f28d168cbb01a45d886dd144a17e430b8a2717120a4c2e784a1102627246618cb31b5e34a41cd45519c2e450a278c06917622ea436e8a9702ea1e6c3ca8bab0aa22eb2232c17500d22ec427886d117561e6c400846489e31974278405385ea014a32ec65d175a05d40348bb10aa22eac3cd8a968aa31a040ba806917621544409885b0b922ed45cc86350f42) (ReplayFast.packedGroup 6 0xa9431586390bb217c4302860900e6123c17985bf0b6e252c2ed86570ac24bc47b746398ae60a9431582d70c7201bc0dd86090cc217b42ed848f125d18e607584170c721d5e404827e8e8f0a2407584170e8d074e0e983968ea70d5411d47478ae60a94315867b057e03ac40490ed230a000c488846302fa18e42ec848f0e7b16dc2df85db01ce08ec1aa8336891f123c785463981d604ec83c8fb30b72248c2ed89070c7208ea231c62b0bda17c40b890790b7e123c04184d30a1d05b6008873b02c203ac4c5870505120b5c182872b0e7a15043a381750c0e02b441d9143079a0ffc3a98573054a18ac2a885ed0be2118c28184ff20f205b42aa879f20b91d4e3fb892507663764384813b1a421d2631085f08e8f102c20b904701591cf641590ee8e7717d429690ee881b19e401140118e5e03ac1a9871504fe0f3c2c282d7081a05844c5870505120c144158607100243c42a087330e6a1ca400881df04e6321c567472984fe03ac144831d062e240c2b98c77054a10fc3158728802303ac13f83cf081a0d74066802304523a6c2ba8ce712460044779843e8e5f05d41e34729827617c238fcea30be11c560ba8805078d1c1640385288c7b102c23b8473037a0b82294c80309b513862ec85f10a52313a06cc4e118f218f42ff408985ea036404446ef8dde1af426884fd020e012c0f882648e071be42d987e105b60b541e1426984d2013c4ac8ca280bf017c4d5874883a71b0437581d2865f108c1e190fb0d2a11cc6fb832e83a7369c11840b7811a074c05b46ff82a60f1237ac36b04751b3e4018288889709fc22583a720be0e5a2fac305059e1cb40cc45c794f616fa296c3050e5e0b3a224c6710f0a3252218c9b716f616021e0c58108620ba41dec34f1bf626da1b8c7a110ad04ce1cc847b02f604ca18bc2fd1a450c461168316842b05d43674007962616141b78ad9000e2d840dcc62b08ad001e5ae81750b0a2f9458983a706de0dc45b3852d15b20f041e38b710b8e172436887bf069e181c4018b5f062225cc5068d8d144618840c7884101ce001c15c80f50366198c2b181b910022d920dcd07b1a0e36a207ac607002615b433181b9140620ec2f88347077a1122003c07501ea25140038c67042a1aaa188c3c716e230c44cb880116ca19a483d8c65108220fc188888c8b8f15cc5af817510060f1a1e0c4b917de0f045b0405d9376115a02cc05900b9072e38381ca871b1bcc1c643198f2e0c62061c5c70185146e319851a80db01b452140458bea01122f6c5ed008917c62f880448c834aac02245078a0e0112305c60b0089184e30980448bd317a40224149829201120a6c14d0089054e0a980448a07140c02246118c22011231ec641008918c631880448c5b18b4022462b8c560112304c6090089181e30380448c0b181402246038c060112284c5090089147e31e804489ff13fc022450b8a160112282c5050089138600d84d11e09017628f805c876f0bf41db44af905212ba092c4e10249072e33d81ca88b7116c65b438d871e0e32378c6e11fa11b9695982ce806f00dc15f40c38aee030a371c06f11b512b641384ac899b335415f44858bde2a2a032c37700c9008e01184cc800b1ba400240e386d227e205bcdcf016d000600080e288831ba42204027804e1212365c9bb23ad1ade21590b086ff08e41bf46af8baa35ca351c37b226d1a4e1c7892c82070e24081435986b20aca2a9c55301591a065019030809305d402442b7856e0d4a32ecbff057d192e41c80ea8c933f0415f46278c4e0aca323d27103310ee61dc82888c6b35e405645f7a59e02b22f9cf2f057d17be72080ac8bcf2fa416b448b891646422f2c1971e71178e80783968a5b05d429643719ca616142f285e30a5a0dc453f86e48bcb0d3c2c28e5316260dbc56c80ff19a1178e52d905e8207040c66845dd8bde01122ecc5f70089174622b89bb0446162a2ddcb1310d2168659382bf06d22dba2c5c10307120d22007c00f1dcd020600780808b0f003c2f94585801e2f9a2c0c00f0b15157600785ba82c3003c0b0404f801e013a11fc00f047d1536007912e8a83003c7844533801e2b0a0c9c00f0325149e0078eec8a33003c51b4049801e012228ac00f184514360078eb28a03003c6f141ed801e07b209ac00f026913ce00789ae89e3003c37144db801e306a25bc00f267912ae0078e9488cb003c7444453801e272a225c00f17d5110e007919a887f003c919443b801e484a219c00f22b910a60078d80878f003c86243b5801e431a1d3c00f1e490e960078cac8743003c1d34397801e2c221aec00f14710d4e0078b6c860b003c5e742e1801e0e9216bc00f167d0b3e0078bd4859b003c40642bf801e2f6a159c00f17010a960078ba28547003c2f24289801e2e4a13fc00f164908ee0078aea8463003c5e34205801e1bfa0ccc00f177905560078704829f003c381411d801e2f8a06cc2650732012a06bc11d0d6d021e00780d901ae203202dc5c90986161200ec2c311f5005600a8b8d00b6475200ac04500b61d4c00a8153010e0554144801d0e52282c54d90270a12199498e844a803b003c02d8753003a0052043c05b0ea600540a98087001e016c8cd924f0afe08aa043c00f00b61d4c00a814d0bce0afc503919a802b016c3a98087029e33242858014829f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e746ba87df0dd6136a22ec3050a8219c4107823083370f342be818b00220c14395819b0fe61504338866b0cee19e411884e70bf243b487886eb0eaa0e5c152872b0e721cdc0bc845d18c2008c11d836b1d71139e3758179036a318428c419b854a139c2b9819a89cf0a2440582890a5a185c273452d851214b4395853b2286139a29dc803230914b60c590ff07ce18545a8817289cf201c26d419b8afa062c008819b04fe015c886860508a5066e0c5819b01d643fc273860502e5139e2b781bd0c0a198a0cdc30f054a0f34008823903160c1439583a905fa27144b089030336136c273823b037a0e1463f901705e6004c20380ff1c12069a273c9ef1e2a107637c8396833715f41e689f50ade186c331865f037a020411d8f15072d062e00883050e56062c26d854110062014144827f0c560a942b9841d079a0fac075819b0c5a004c63090b704760d3c0658316883b20ec51386510c9e35d4179855f047211da0cdc80504fe200c144842b05da31fc11d80cb079a0fac4fa80eb0ade10749488316831720040ba82bf03361b0437582310df212cc1cb862b015a062c159801108560bb463f823b00860c1433886210e560a9428681f724361eec2c189930512158c0738603083a05cc1a580eb06f6000c13f44b38c621226316801283370044182872b091208c4259823909ce1dcc3c187e1015a0bb40cd44e780221cac2598239060a0afc24482310ce218c400982ed18fe1fa402b864f0caa0acc13f81731f4603ac1cb8003132607dc31582a4896715b42af87de891318c40bc445d900e318421d42798ada33a20b9c0110e56108c99584db02e61bfc8a283c3029a117403982f304f2172c009855f03551176211817307861bfc2b78277002618b40eac4ff0bd905ce0ba842321fe15bc0b983cb02a6075477c862b05aa17b420e84ff002507562b78347069a11ac236841d03aa198a20ec2ed05b21f9216ad0ff0ade108c87d834d08da3dec2d88662841f1bac0bc41d58ade1a843f284b30dd61ef20b9d0ff0ade0f9c2118277051a083c0ea8173069a11b408781a30cc509de17682d50fc9083e1f3828d13760754331846d21f500461078809002105b630286090ace05b20d5c5590bd903de2068012802306ac008820f10020afc2968175015a062c16b83050e5609fc17d827701ee181430490ff00e60bcc0b686c10dd61be41188397041a18f4620416d9c4e1fa4332928c81ef0b5c13f82fb02ea02b40d58011041e200415f818b060a1ce4296882507521c14144835d0e5603dc205816d083a08ec55d8909132e268c20f81d302f208c43388b490ae60a9431585f1038e3e444768c2883a71be40e9441f82a618c42f8441d82ea02b441281bd081a107400986310dfe198c2b790fe883b0acc0de82ed20e215bc7bd86a1251e08fc2ed86c1046246b4152440d8ada18b4331416d82ea02b416b80f7083e1074205827f035600441078801057e14b4182835d0e560f341f085a5051614ec0b681bd19820b8637f801282db1034009816d036a0b8423a440d82ea0bb423982e11c661c0a07bc72b002206ac1078801057e14b413b82d704fe05d4056818b060a1c14144882f01ed09de13f82d70b020d5437c82f50476389c3328b7a81ef0bec40082bf0e6e1ce40ba80ad104a0d74395827715760c7411d80cd037a169415988b505c603dc204c573047e0a94315866081ef0bec18e8abb11521fdc69089611232188419a83370cc207240c7882d0b82008c07b84951ab50b8e33b840c84ef05d4056882507520d7448489031346327c603884b066a0cdc31080e7038e22a433882310dd605e40a981b5084e069a0e3c7f10aee15d42f684f70e2e3e7c0e38276841f06ac008872b09b6181c99541ab860a05d4056882500221c1414482d70e560d4c232871504fe161417d838b09b606642a085f50c0e1cb4399873510760f3487e856f035636744818c0711520cdc2b980e7054a18ac2dc85f10cc608fc99341ab85f60d741148245119e23e41078343115624e445489351222240c19a81ab066d083e17d8175015a077c567890319f2301c4548933066a43e42b9820f054a0b8c3158fd708b90e2e0ba80ad21de0c8642f835283572aec0d5840908ba0aec171430d9982004a0c5c52d014a0c141ae872b0ee6003c37581790fc21f7c0c082f30ade0e2c039815b0b4905b637c82f5036a1a84186415f88162dea055cfa704fd00460ba80ad02da0afc26d873b00220584075898b0e0a0b5c182872b0ac2062c3758179015619dc33c870b0e561cdc39c867b0512057c491882f105a25944838321004643b2190c6eb0cf60a242c984930d3243b40ec83208157105c3fb892502be1c240558d2082bf105c41783b2815722ac4f487f7124a22a44b086310e6e1ce4144835d0e1209cc138882f105a37643a382b3091234442c7849502be02ac34644898b8241bc280418b8ac203ac16b80ad082e0c140b682bf0e6e1ce426d816113161c141448231001e19c47228d21115222843fb882f105a264c4f38961124a37641d9818b0e1a09cc13887470b3e0ebc2a38d4710120acc13f8489092a139c011858e8913164c24480228e8f0a241ae82a50c4612b4122815f0b1e170c1594639a21a15bc98745618e0a0a2416b80ad02da0afc26d873b0022058439587470ae6) (q (ReplayFast.packedGroup 6 0x15bc87e80eb0336074417e823b04aa095c02e8137054a08fc82d417d80be004426d832b015a003c3958081107606641188033060a14a409a8195100a0bac111872b056601c4144808d065602b4412883b079a19c41a9827f032e074487e83f5096e15bc7f7817d068a18841c4921b1f3216c415241d184fe0a24412867101d60bf40cd823b0b1649d4152419b84fe03ac17e840f0512209406583670e51065e11182b300e20f343f487e10ade0b6c87e80eb05fa0eac15290e30476012c6778265121207648254195833208c41a98397029e1b6c87e840301d62acc13f40718d8e0aca02fc03300be136c0ca81d10dd601c43958011032e02040cd848f0bda023440f83c6833700cc02f84db033638520e8c72b002200cc02f84db032a066c0e8420f8c6214620e8c6eb032e023482f82f70fc1065e52d905f2156004c2b68c1f0fc5065602f84db0dd600cc008872b0d32201c0e8803d032e01c40ca41d180be00cc00881d122b60f1a0e8c05f0066066e3cd83c6832f296c7bb8e14832b1bac52d905f1c2a42ac91284cf1ba5017e02f86ce8317004c52d8f0280bf0204395883b0066004402f8573054a18ac2f88457264e198c2b790fd08c5017e040872b1076004434d8033060a017c1f982b108020ab4075880104fe06642a08177072e10a4379826304ca0e2402541779fea0d4a02fc72b010200cc41d8173060a004419580ad104a0f344158353031615bc159807321fa100c0ad817102ee05ec075827f081e0bf40ca805f072e0e9c0cd405f84fe1efc02f8ddb007e417a02fc2fd056615f41ae834f00bd065613f82fd065602b41a9840f0ade01cc0ad82b30afa209441587bf06ba06540cb8349069e074402fc389047614040658cef196e240c485852318ee32f41d98591052e128402f41d1869e09fc159839703373d44878419784fe1a6c2148227067e316c400823b012606620cac34d068e08bc11383a1002601340988653034d062e39580810022062c3f287e914b61ac424c8663034a37820c5c72b0066020441d81730022062c1758013032a06940d18da4832b198c0ca81971b49062e3958033010220ec0088305072e461c17b86eb0fa602348f9822f0332150415987330e6a05f40c591511e05062e415835d054a170c402827f08961bc465c816907b105f6331865f224604b458f4173812215b43ce87e50fbe0ab437982f681571b8478340818c0e00cc397403d8dd617fa019c0330512200c26d8033100e0a22019c18b002215f4019803d0102198c2b7856d047211dc23a82f305da0e1403980130a32042c0a481a6810300cc395803d1076136c33d857d031600440da81bd047605cc075820f010210bc215823908d216cc2b686c10df2197c28082a3015643b2040c67b21da06f411d81bb035220ec15f857d000622f40be865f01020e5c0fc82b2810306ac040417d837a08ec0dd81a90ade0acc03981f905e634b41cb403d8c0e00cc008872b09b600f427386eb02f208e40da819b08ed00f615f84db0066062c008872b056600f4817817d03361fa42d9865b097505f6056817d03370bcc04d417d8df20e5c159804d1e5a08ec021857d0a021b0411883050eae032c1b580ab01d6108c23b81a90cb2049c6d988be81570e5c1b580cb0566010c15f801500060f5c45e8260807b0c1411886710bf20a940be803d0df20e5c0cd87730fa607dc4c98cb30156108c07580030ead02ae63f847304760dec055419b9ede026e302809a82fb15bc2b6865b047211dc179809b8c1201ca01ec231054a130c2e18573060a19c42fc87e90fbe0bd41768773072e07dc4c98999196624046ad85ab0926039c34c81d1007a08e41a6403d8c12151a019c57d031600440cd809b1cea136c01e817d03560e5c81780ad001e08c473a8015057e0f342be82b3009a1b54796823b0a02010c16a83e707ee03ac13f800300660dac45e89e708364b9442542d582fa14ea0d5c45707061be4029804b199a01ca01ece7509b6062c008872b09ce08e401e86eb18f231f434c85ff10120ac44619148813700440cd857d03161cac0d583fb05aa17fc21681b5021600f43318c9b088e31e42b7809b1f050b561fd819b03160044395902f06e20b5422b838305ea117602591930b650dc621584610b650b561fd801103361cac16a87df0fc215b4176846b05b335dc00942d58e5600440cd81ab0cf643b41878397205e02b40078305104a08c41fd83cd0fd60dc417682d918fe1a8416a823b228603ac065836b05660afc17e831d0daa000c481803313ce31dc299860086e3066c0c580110e56004c77a817306e10fee0d5867b03360f342be80110d821bac37c8397009a0acc796823b02e61404021898b01d643b417e80cb06d63c544858ceb04c307e4091818300670e5c17e8f151212268c4cb8305046219c415982610aee15d401984491ffe02b4007826886e315b467486630bca11b423783470fca41e42ac85dc84c3032c1b58316835700440c5872b09b60fec4fa85510ade06d40de85e508da11bc2aa87e914b6053c0258a9321ca09840d5902c833715f40c5819b0ada114c395818b0336023c22e801106e202b4152817d09ce08c400785470a5a39d426d45479c4e0bcc29dc60500e514b62b986f9072e0acc0fb89930c0a43fc88680eb0c1e09fa273c56d0e56) (ReplayFast.packedGroup 6 0x67c0bf4281850249bc33285e919690b7e284866485b301dc0ba8635033600e413f82fb004a038c2c282d913ea0ff41f580eb082e39d436780eb104e0b3c118877905661b3416f85250ad60bac15284c30ae635f497e830485d706f42ed862b21bd0b7e0de86631cae18842ed884b181e0a9216cc19b004a038c2c082610b090b5621082130ce60b0a109c4210d4e1a9410984a885a7176c09942b58c6217b2102c50900da0812156d00315361c84284850b0a0a199400990ff004108be3d3822e852f1bcc713415b82b61c82130d35710760bbc51342558e4208ac0adc50500e504ce4dd862e80ef00e41ab8175165201dc12a40858c0e20ea03bc58101c616141a782f526aa00e41ab81751652038c2c28431037a0434839402581c600e42c08585004a01dc042835702ea41cc59440858b0a1604071802500ee0d3c17a81bd16f64d5412b8df1010a101c08bc40d0cc90216071834f0b0a16040ad8647004a00e413f82fb04c20bd403b8b7b26aa095c14283b90266176c15285c11be206f415f82b3002a3ed41f4811701d6000c4a3896f052e198c2b187d7010a0eac02082311bea13b214bc6210ca627543f386f3046104ce17a93551be2095c5bd81bd1ef619843338073034a15b43eb8133023e098c872862b02250a166f881bd0bc2025c5a8866700e61dbc87f81a50f9a03740ba844d0b3a0b4c50c4261869e1604071815b004a161417a8493026a06f49aa85e104ae025c6f8863b00e509764fd84fd0b71093e25f85ac847f1bcc452897c81c700e44db875304fd00962c2858102ea038c012417f82fe004a071c5db01c505fe14285ea81c706f42218257049d00960ba863502b6145407182b3007209fc17d82cf0c8e1cac2c08585069e0a94221817f04ae06f41278a270b82178411f83b9026a3e5c2a0866d0cde1d64030802508f6102c16f826112de26c44f3825d0f02212c3e486210ac6075a130ccc319664044750425d9446094474b86211eb217b2128c0f301e2013a08dc11b090105fe4128827060a03ac3ad8061036e184c0a68f4302fe034c2858044849f289c72b86e30a6201ca10bcdfd0759056e01c815b06ae05d4594825502ea2ca43ae907282b700e42c0858504fe0d5411d825d075a01446f881710e921cac12e875d057e05d431a834f0b0a1604128827f00720bec1aa83ad0ebe1d2c00a82f5047606dc127858700a20f34130883312621994075800313ce24440ad86f906ba08dc4258a670ee6003c3c4878b052e201c1dc821721ea248c4558e9b0cf21ae44988203023e0cf40c081a1034a013c12980f10549085e3c5826f04e61c3c6ea85fb0452339c46f8ef3042e0cf214bc25d0b0a1604128827f00720d541d682f5047606dc0288df10df208fc403866102660ee47aa829684c309743ae82bf04fe09442c2858100720d5411d83ad036e0d3c17d81750c6a1d7c3a5801505ea093c2c389310cca03ac00189e700a237c40ad876113be27644b28c7721ea09bc138826110961c3c455823f100e19841dc862b052f15cc152426184fe000c4f3896f0b0a00e41aa823b0b0201446f882b306ba18844208b510cc20ee42e085db047e028c1528a23048a12b212ec175088600e413f8355047609442c08585069e11543b383ff0c3a4d5c17480130ae21592128c17504a1095e17782b526ad09564308dea84a31ddc01c85810b0a0d3c17a86f904a209fc1aa8379047509462c0858505ea0d3c1bc89b6849f102c20b847121fe03aa01cc0391dd108be284872080730b5c12a88010071081604d81d18a12039631685ec80730b5c01c80e381ca37aa01cc2d7136e0d3c01c85850d6a1602035c5050bd900e616b8b0f136e16042c2806b03a22cf43798b3901c606f401c863504aa04364fa83ff07d6280c73a856f1c6e47cc7e58550807326dc2c281bd0782207c01c856d021a198a0e8c06b0f7e0814127858480d70b5c0358deb05ae03960ba822e80d7039459c82d7136e16142c081d100d615bc4fa41d18b02161417a82d7161e26dc5a080e3037a280401c885b0c69039616b89b70b0a06f416b85810b0a039417483bd011a02444be40e581ca010431382d70c8e1b7458789b70b0216141a7825108620bd4500866500262cac39881a50c6a074412b8663184e158c2b783b913ea12845a084f50006251a12bc2d71942095642d8b4084a7176c2dc41d185ae0d3c2e085cf0bce0744080859b166109462c282d71bd6093e16b88610dce2d0a072c2d70b0216141a780e505ea11846f5886113822d0a117c8610c6907462e085e713761982035c2f51b161d8c50189f500d506be187836d0bc5066e0ba8442832f1dec5ec41958cca0f120bec1bd08750046008873a825b181c2f6412ba5f20b6207ac4c105650046019838b002102060a885f080bf115c18991230cc10046040803300221cac26d883b00be18b42b68091011e0cac331865f224604ac09680f480bf136c40284db1006017c00884db065605f43de8013015a003c3958081060a066441d823100660d4c15981350d8e06540cb819b0ade37343ef843704ba094c1a2419b855a0f3433890fd00e6066c0e881af02f608ec12782511f7d065e395803300be136c040883b026a06540cc823105661b1c13f8011065605f43de8013015a003c1828825079a19c41a985b30fca))) (q (q (ReplayFast.packedGroup 6 0x7261c58607140620dc0a68275091217c2080c54d04fa02b4232810110020b5c402827f05f60094401828906a6066408a82310cd20e940758355079e03ac16b880504fe0bec3a683a1037f12ac49183b3075609b4318899c822b0664402827f0e9a200c14483530f26097c39180eb06aa09b46c983cf07661b04379892309e612341cb4101900209f4182811504fa08c408083a10549040613e82d7015a200c144880504fe0bec2b98100822b09f40cc8541015a0c14232880305120d4c2a6869b022a06fc1ac82a4837f0584075882505ae15cc49c88a90fee24444818925100a09fc01283cf19b62aac7498a4b22e20ecc0e48ef304e2283c464411584fa02b416b880305120d4c2a68805004a04540df82a4822b201413f82fb033215041828825002215cc08a893912223ff410186b90716296a13ec2a70742153413e8805004a1d34401879304be1c8c40080291b261b0437982d10d7e12e41d78bc1161a2dc45cb8b29170a292c6378066875f00a4012835510c62d7c5b28b1316ba2bdc25085cf00ce07944e489cf1372330c67c8f93115a32e482c8e8b1d0a36a428e802284fb09f415383590a99019e2e7806686b32014303862b05fe17c41d3848f06b10e9e6e6867e84fb0a9c13e83a18c0e18ac17f85f101060d661ba85bf0bb63e4213ec1bf054d096e33592e2837f1534303862b071617c412d814d02a209f42b7865f0cc6176c0df42a7900215341ac8805004a1c1c3df880310560e9c7339083054e29045b88b9717823a945d38b4316b62ca41e785530b8a293c40989c9198633e422d8d9d0152292c5868049179619a41e8929d07e10a9e1ac83a710c60d545b282a7259a0e82153c54d0e9a1e4c3918607045e098441d82a71d8236821d5c74d0c0e20ec38f8028874f15341ac83a58e9a181c195937e84bf1e4c3a690030456289c41d90fd0ade097c37986ba86b320041ac43a19006218c56a8b5f16ca2d8415b8b2d16ce0c0c2b988050d8a24e40128d508717181c20f4359900620ac402802501da0d641c58a4116e22e5c5e08157174e2d0c5e98b290dba40ac17d88131392330c67c87b51a5236741ec438b804a218c1da8b5f213a2d945b08b2d162615cc36e866b05f62fca1c4d0e3086a01721bcc4b906eb18ac2db428b89460f6204ac2af0516091404a84a3148d0dce29085231ab50dc6011831e862b330c6598939062a31921b4c02307b23ae2096c607025a0da4318862d1f72056c00983f5029a09d21b4c7a90f4e0da41b6c631002504b630383691f7204b21b4c7a90f4e0d5e00981530be10d5641387ee82b71d6c0ad412d8c0e04b4282850b21fa01cc040814d1e850d1e9568072867b0cf4790433f98a213ac19ec4f705ff18ac09642d5a70602e4708407f851e01fc3c882d480d30bfc034432d96aa35245e6416782ce0c6a191c64506450cae2828045007300e40a9857e85ef088c13242ef800e0dd41df42e186d2001a13ec07321fa09f41e1862b08ce143c2f642c7a4fe2f62158c6c51781039628380e484c72dc41b98b0c849f188c1274253801e41ec1184097837a178404b419f815a271c409819b8b922e1208bc35d051e013c10089431e3a1ab436a84c8822b1b0437980fd072d0436118860710020acc0cc86c7104a1e0c38380110ce2200c1448135211634bc15289850c56314470585ec82030acc0cc86c7104a1c1c00886711f2e200c09a40e38a1217b206ac423045a0d141a68385021d02d6008830505660664144813510ea1a5a03bc605013644341798751016a11ea03ac3e5045e400c33282e0807305341308a2f02a100960ba810100ee0a940cd803904fe0bec01280e30b0216141a781bd0d6a2dec15983cd021a005415f80750bf2026c304860305620a9c1dc85c30ae603546ad8d1112ca277c41980110e4e25ec92083a51e52066206ac4931e5204d203ac0770b0a066c1a7858101c61ad40de817516f6043415f827f022e43fc0758003132625bc4a38e37004a0acc31a8101054a1efc08a8039046e067c6858f3510e208c4360864709863394334907b058e0cb43c6800f04c212c403a85c10b86198414486310b3a4a7c06a407580ea18942d6419f80ee16140cd834f0b02038c35a81bd02ea2dec08682bf04fe045c87f80eb0006279c71b8015081618d43b982db1096004c310819d0be1045e3028117230904060ba85810b0a066c17a803900ee09fc17d802501c60d3c0cf8099057e094c35a8b7b081600fc3f2856f0ada43fc07580031222098431584d70e7900fe2ed8b7b0d6a0bd42bf8797007e18dc21381010b7a4c3c8c285990cfa1f4413142618a161c820cfc34f0b0a160407180250336067c129c6f305ea2dec79a837914b600fc31b8252833f18d42c3882500ee066c2c280330b3e00e413f80e30462003c338819f01d6098400183d713ce06f42ed8a670c4219842fc883313c227644d18c770e221c4c29982eb8a8a09c41d74261833601dc01280e30b02161415f81bd04c20b660868b7a833f16042c2819b05ea009407181bd16f6176c33284250ed6172a0cdc077059e009407185810b0a066c0ba863505b209841f580eb104e16142c080e3004a09841f583fd13ea39d40de882b007201dc13f82fb1002200c87884f1026a0ee40bf80110a8210247cb417f845e141486680450bda) (ReplayFast.packedGroup 6 0x1e4202405580b2006c4018861000e01540a58805177647145918bc50cd22d5430789c91eb606bc1b786b715d2071663080130327181c0e8414b800e0fac211869d0176406c6f7838507060a1c1198a3e80ab2014430811d004a204c4e48cc300aa33e465989c7000e20ac5c88bbb167a47145d08b23178a0bec33488a921d20d541c083eb010a1cac342828b0295016600d880300b22e5c5ec8ba717822f2c0cb8bd30e5a422c5c2417397b2001c4e489c7198627146ca8b5b161a0e0c05d40598036200c402886124ee46a408e8007177647145d08bc5179a20940df834f0326416c5bf401b9006001c402805900362f645d38ea51652078c0b9834f0e4a0dbc1138aaf15de10b411c81bd1b6e07142ad854f1e9e198c4fb8a2682e72f0436b8b97102627246618cf9000e1b5c5948a411056181c09680e916b604140b98e93072607947938e85162a0f64114902b072a079e0bb868683c72f645e086d71652200c0038bd30cd61cb40f18813069e02ec082898b02ae3e5a0f1c66b1392271c66189c51b2a2d6c00f8b0c837f2e4459181b11799006e02c88050036078c0df8a1a83c7181c00380e902e606bc10c41bf80b2006c402880310c2001c1a780bb172247145918bcd065a19ac4c289610a2a2dfc25090128037286c02c88051006218400d41738706089c8a38aaf0d6e071411c87cb01c5006e3038b91238a2e8459181b1179a03a46db801b16fe04b45aa8813139233e474989cf115a32cc66182fd094240ac79181730b2106c6412866b0a2a2dfc40984a1062a2722074c0e9000d05de39586831ac220ea0a3c00707d6109c41d83c5028e1d6a074c63100be17c48a181490eb501664028025100620ac28a88131392273c6618cb3115a03a45208b9717b22e9c7528bc11652055c5c28d5b0b223c8c0b480c500b211141ca86850e7e0f62074c0e9100a200c43080250a2a204c4e788ad139233e46598cc317222eec59e91c517422c8c5bf82fb0942356c2c88f2302d205ce0628059146a20ac09683d916aa079c1e9831a81d3201401288030a2a204c4e48cc307c6201440180250a2a204c4e48cc30b6a21845ec8bbb179a2cf48e2882504b501960218065024606b407482f0800f05d4003416f8b121c4a08ac2031fd10406262835b058609c43c389530a2d02a6335873503c61a1a035cd2904f9017e308806a80371b0467f8978800f200c2a6800706a602b4144801b0e9a20040cc805f0152040430382ff0c5620ec0418a1f0be10406402827f01d60f3c17e840f06aa08c4334874d037d02a62a683a50035017e402827f10020d4c3c9825f089603ac20782fd0229006e00380ad10060a241a98101003603ac02f8305046219c400788250c0e0044402827f05fa0f3c05482ff0c5613dc22b8711047629bc4d040a985fa08c4338840f104a0a9425585731246268469091710e22188409d84f70bb9017e00d800701d61534303801106a60404402827f074e20042a0819900be18ac15985f108ae32ec2319327072e20ec830905e80bf001c2a68305100206642a0880504fe200c1448101054a06c42b98177072d006e00380ad0a9a181c00881010036003c118882b21e22004401828903920d641c582b3107615bc153908b054a18ac1c491230cc5006e2a6880102e5001e080854d1006006c3a68007172e02a42e085c500be2e9a054c01b000e15344008bc10aa6201459485f710062e5c5b88a410e9a1c1c08087bf1056204c4e48cb319f207ac5ad8105079e3a4c52589fd01522c341be85d117962e9c0b7837307e107ae2a683a5003505be3348cf919861a1c34283d102960b9c18085f9116e0c72003c54d00361d340808803000e170443182b700bf181c315805f1075001e2a681010036098c400880502de0e941aa8863142a2d945b38b451626001c36286691eb60bf44e48e83198632cc67c8daf0c1e079c0f28e930ae60d0c1148af716c24a742e890c882df1534080801b04c6200440287070f7e20ac12f8d7f02de394c3608029102627244e78cc3196633e44568863142a2d945898af716ba3a4c0f28e8503d63a847558b1500b20fc2131c80310c62d7a00dc8010036200c5cb82b504c50bbe69487b51d260d0c114426380362f041318bcb0d8a2f4c3358803172e20142fb8b291eb627246618cb319f234a43da8805165217dc5e08803172e2dc4520882b170a055c63281df07360f646ce80cd1955098e00d8bc110062e5c5b881010a9a0df42f78263161a0ad440989c919f20bbc5ad8a4b22e50bbe2a6817382e6040215ac5cf1709006e400801a84fb1ed4114401b84fa46a4080854d1006201430382b50c560bfc2f8845709ee020c177850100964c9c2df840d0cc6042c009856f0a1e006c1ac898b08c620ec395925b0fae1f6c17b90f31606204c4e4899f10c61f145b443598c0e07249bf42b5900a09f440180ed10c62da45b28b67000e2d845ae87830d8a49947ad42a7829e1b6a13ec1010a9a05cc4028607074e09f431582ff08ae17c424793270b7e1034085818a84fb05cc4028607074e262c40181b11ca6218c57b8b5f16d22d945898b4516c20adc17e85730d2106c630386f3044e417c35e8a5b091e0ad20b9c8051006181c1c58a5b20be072441d83f321fa05cc80a856f0db64bfc0c581b10d66470421985030a71)) (q (ReplayFast.packedGroup 6 0x27d441b81bd0ade4a3c07b4029813a03ac17e8099072e07941828011005215cc15280950566176c34b9063047500a60f289c5130a39ec1594027813205d404e898b0052079c0f0802716022c3458285e3140a2bc408f8afa804f079c04e898b02ea02640138e631b9629045cb8bd3020a06bc7fc81db0e56021208fc66b102627246618cf91b5e0bbc307402782fa07ac0f3809d0052262c3038007004e28a458e8bb91716076c04281c908be280c59b81bb12ea10345db801305da11dc4be811f0d821f5c35f881319d2199c25c85af138e18841558b9a83b707ac04e80290132001c41583cd13ea20dc28881db1392204c36090f314b60d020edc2fd196633e47428e9306360c740ed83d900460c9c75441c98c0e001c042845f140606ec206823908ee1554176836c82fb0264003834f035e086a013c6df03ce0274014898b03fa27246618cf902fa2e3c5908daf1d2607947428dad162a0f340138f3f010905f60f381fd13921b7c04e80290c0e0264335817d162e483c17e81c883cf170404a80ec8393330c67c81e70d1105f633586df013a00a44c58607000e086417e81e51ff23a0c39589c9228607f42b785c1012a05f4333412d8cca004c0da8474825307943358cc319f202a43448dad063e127c1ea863f0439028649c88a91222240c73280a1063d04763bc866919c502664008805025a009408e8099025205d4731815b013a2ca44018b971d4a2f4c33580ad16b627144e380671709026608e8099013b001c1f581c901090266096811d107a097c40280250252143413c80991316420c04e8a2117362ccc5cf8b4b1d3a2c645ba8adf0dba204c4e489c719f224e460389e31cca400405989211986200c65f8d291b5e15d41db409d84f2262c08e883d025a097c003809905ea04a44028607100600948418029054609f43798e33013a004c0f5c63103d5097e12f800684fb03b441e91a91b0e204c4e489c71272327c60387650ae6399420b8abd1f5909e608e815b800e1d3430380850b2e03a41ff857f02b504b608e8803000e0bd41c182630252181c35b80130ada18b42294099907a001c08e8129054a02641828541104a200c1448573025a0b5c402813504fe0bec4698cbd1e4608ec12fc1bd05b20142096c11d000e0e0c096871b046104b6003811d01321a6c086411d9002200c00d8129054a04740088199059e04b411883050eea0a24113d08b05650476094801b033204b408e805f803608c415282cf0566200c144805f038a02b202fc5c30ae6130c33480070ef2422c6cc872b0c42181c02f9142825b006c28a880504fe001c0968383017603ac17e86e7015a0d5409482a5044e00442a0825e844f089c0038c85032608e2096c01b100a09fc16b82fb000e1b9c0568129054a14540968011060a1504412825f9006075e0cc8289026a34aa096c007025a0e640de8607032603a400982e908f611e403091da825b006c16b8805004a09fc094801b054a08ec0cc85150a1a0acc09680110a821b3c06585731a3104b600386e7015a200c14481351e46258460392e7025a03aa094c27d03ae001c12f82f505020e0c09482630c0e0bfc2f880830b7e1adc145907904f2004a145c00707d60cba140c25f07410436086830484fb075c12f83a1000e1d3417a83830d6e098c2bf8cdf0025098e0da842d08f1097e0eb86f31c6622944dd81eb0025096e332847683c71bcc4b0896b180e24346678fb70406078a0f5c007036a181c2f885510292280a0f1c1d90111075e400805900361b3c00d8175015a0c140cc82cf05663a3c19f8984838f053465a401b82ea006a0e2c92b000d06fe33c83b683630dbc7b24197847204aa036c2810a1201b20bbc2390c1905ce0038423203505ae05f869281c726ec07141598bf217c20a5c50b0bb1038e07183568207020c2f6401b8206006c4018147856a2e5a094c0070d6e26ea081c01b100621845c885cf16fd01ae00386651c26406c513806a812b181c17f862b06ea197c292848e8037200400d406b828e0e7202acf9120b9006e00d805500b3001c30382ff0c56064c282857113ea075a02ac01b000e01540358bd917822f4c33580591796065c4028b2900f23d6c4e48173133e1fb419e40798e4a0dbc04a8aee80b301ac5e08bd90dae200c02a801b100a2ca402c872506de040c577406b9436218402a801b1006001c51a8b91179a209403c811d24ee2f144028b2302523d6c0df89c9139e1fd42ba8cc319f2267c6d789970c0e18ac69487b506860b1c011806b1dfe071a094c36f035e2ba404ac1bd1f46017203ccbcd172228d44158805164601e40df862b08ae2ba428a8b7f0196204c4e48cc3196633e469487b5124e04a45f6407986de06bc0818ae880ab01545e08bd90dae200c402802500b3204c4e48cc307c501564308803146a2e445dd8b3d179a2094402802516460bec02a85750a2a2dfc40984a11392330c6598cf91b5e34a43da83430736008c035816b0dc901560d88bba8037200c003801b023a01644028055172e2f645d38ea517822f2c59480790296041404a872506de1adc0e28aee812b19a400388131392330c67c860701d2064c00986b70726079448781770d1101e63348b2914822d0c01282fb222a27244e789c7198632cc67c8939132e301c12086c3070205642a5809501e6) (ReplayFast.packedGroup 6 0xf1c3c9801d1afe1bcc17a8d0b00921f9c503875110b6064c2b681bb01162e0c9438ba50dba172440989c7180e49b4028828516f50076003809f02ea110c3c983c701260784014885b16522c345c280a116b608ac30c80b3174e146c00e85d5011a2bba00ec0070bae079442d8a41078e113c22187bf03fa27244e78cc319f2323482c80c70cde3e6c1e683df02fe007457740c783fa272467c8cc303ca1b64344882f039902ce003817508861e4c42d8b5b045618640f28a41078e113c3df85c903fa27244e78cc319f2323482c80b30fe619bc7cd831f07be20bc05f801d1d162bbc2498c728167001c2e4885b16b6110c1e3815b0db10286003817510b60f1c00189c903fa1abc2e48aef174e180c3158c268053001c04f817501262c9c62280070be62c2c22183c717be1e4c5c1804d018e00a45ac822b0c32038a046c097014100a600385d70a361e4c17e80290baa2bb40de80970c9a0b4c5a0808d05da02cc4888cf91b5a0c7c1e680bf08ee0e8c301859c8167175c0b34029800e0ea42eb844f0f7e28f42be81fd1392273c6618cf9191a416474280b30fe219bc00e8aed037a19345a092870051007602187b7003a3cc2063c00717061e4c5d285c903fa272467c80c716b208ac30c811d0fe63e6c18f83cd017e0434503814d1f2904762e4811d0db1031e0038b83174a17240fe89c70482273c64689c919f2113c3df82fd1d0a0c7c05f860301661fc40638aed0bc206f404b8c271ef21674098863101a3241425840c78b92288c2208e431a4e0aec1dd40b383fa272466186d90d121484063409f82ea001c0498443078e027c42d8b2901661b745c240b382521bcc5c280b3102617042e485d5174e2bbc0de893104ba18dc11f40b3802a2e141be8b4305f61bcc5e9866b148227244e38cc319f224e460387b51bda3fac69e86fb03b2077c0448203066a254420580b316f60b0c0688aee82532f4c58685ef004e4b244c78c31121a273c5c28fe30d5e17245ad8aef174e025c28d80a1a1fe05fa04fc00709c62f4404f80a10dba2e0a050c00708860f1c8a08bdf164e024c050872b0252204c5c185d515da01440de893104ae0a12094c007164e2d0417d86f31392271c6618c070d0e07640448203044a057c4a885d713763d7a050c00716820bec17a86f31e6a1fa414b877314b61e7c5c18ad716b24a1c05088130b8217242ea8ba502662bb2050c015000e27244e38939193e301c4258e650c42039c2d18ba50a8616e204fc00717be2c9c1e3844301262c2c62285f301421a1c36c8985131e1704603890d170601342e485d5174a2bb428d8f2d037a025c0998b4105da41c44778b59017e027c73240a1800e00545858a3d0afa1ccc39a8b83009a031c40986af0b8217245768ba5037a025c28d8f2d02662d04176907105f62d6405081291222059e73280e70129031e0038a3d089e1efc4e489cf138e274467c8c8d19d605f40b38b410c06031c0aa85d515d9059e17d816711dd064e2eb819282bf001c5a084cd02be0cd2071c10d01c61d3c5038425050e071a0e2c007147a113c17d8069168223ec8218aed0086390c14d8f3082c7197c613866109a215bc0dd84b11ee21672063c0070c0605540638aed1856010c0b141938de63bac3c98e8712e226d489289bb020e16e20c4c6f30e5602943c98f3480430084009417f837a330416940c7800e02fc0638aed0bc23de20bec007002a33e4661857d07e20934124866b11fa3cc45c19059008601a41508129115105ce2b681bb0115056e395810d014905561c281bd0bc2405c20681370025054e1768012823f19040d3411d8e5604363c982ac81ef0f842fe80cd196d0186003806080730534503803880bb06f480b805c81d3216c5e540d19c0a092205dc379027d02c60038526813b17e4206409989fa025631585b88127001c166408b87d2096a042cbbf00d7216c5e0406190b62e5202fc85b1651016600383c6806b054c20f8fa1013500b617a86f31951009e0038bdf17822c345e981e51e19006e0158b28802b0054003c801100a200c0038099004e006c1cb827f005a01641a7802506d608ec0de805f00c200d202fc00718c21f0404280bb0036066404c897910760ff40aa805f062236dc06b90cc80b300b4013801b03320a2413f809912f2024c16b806b0ae60164152406b8036064c03580eb05fa181c074801305720714056835501320e5c167811d0462016415280950e5603f4337866d013a301c0458e650c46094204ec66d0cde0bf40f2898512063c9c7348370812b181c0748db70326004c035800722864ab40bf40938036064c03580eb05fa181c0748013000e02641cb81e5051208e404a823b012634243f8857312120a9461882ff0d0e14143959142812b0e1463f82cb0689024e00d8099072e0a2411d80930565022e20b8c9f180e212c73287810efe0942042c007106a39d404c81bd070a11ec23a80b11fce08e2016c02700360664144827f013225e42a0818900360b3c04c8397060a36544c28c510022209401684eb18ba13dc13680850ae60bfc152408581320e5c6ca898501fa271416b817301d5009e0ad802680530bf44e489c719f2301c6d6831f07aa022c06888af072a183a013c0070132009c1cb827f051206642a081750c0e07ac056810d005200941b581c90476)))) (q (q (q (ReplayFast.packedGroup 6 0x210410182d905ae1044003c23b26ae001c5bd402f80020664334817f04fe03ac0018993054a4d0447482fd10ba113c1ae80930afa1cac3a08041072e0794529802f1212240c6188c77038e3bc42bc857b010a04f449e82c9094a081c6a1413d82fe09fc07583d706620abc09e8242810b294c4818c7703ca1d043a1800311d20214183822911f243d421c82e51ec1010600081990cd205fc13f800313260a949a0896f128e244417e835d01260bd415984c320f61aa43b988431082080c3f2856305b20b5c732841108a2039c11d84970bc223ac02084ee85b30bd41c1823918fe45541a5847304c6043e08790e4850b108c1e141cd9d6a07320b9c79305ea1bcc68587e702e6281a050c6030141058e02f80930bae180c315837502c6025200ec5d70c0618ac00e86610be21bdc2dc41d7940e342a00ac01503ad05be00a816e820300540804007800e0a12134c01504d100fe003803e859f005495f42cd800e1682165c0070b75021e003808680b7005402d42c7802a284215fc0150ab90ae60038542856f005434f42b5800e4c8a09fc007027d00de00380368397001c0e542ad802a3d4a155c0150a6503f600a80fc854f005469042a1800e392a14ec00724b90a6e00a8f7e8533001c6c44297800e138a145c015238d0a06003916484fb001c32e4279802a344213ac0072399097e00a905a84bb00541ee425b800e192212bc0150955094600a8516849b001c90f4249800e110a121c015087d08fe0039298843b001c928421b800e4a1a10cc007256107ae00385f283cf00547f841df802a3e5a0edc0071f69073e00a8e9a839b005445041c9802a22aa0e3c0151151071600a8938833f0054446419b800e28f20c9c00717a1064600a884a831b001c5a0417f800e0afa0bec007164d059e0038aec82a7001c5ca414d800e2f22099c00717bd04a60038b82823b001c5d2410d800e101a081c015076503ee003876e81c7001c5df40df802a1c4a063c0150e2102ee00a8832815f001c5854029800e2d6200ec0290072199428f801c810b1d0c37e400182ea001c0008084814300e401482df0089017e30185d700be18ac330865f184e06ec2b6895509ae037c2ce4029805200e487f83c48053182c3a7832a804f00e41e282750cca26ec00ec5090bb100364dd85d8800305d40038443000e0f1c0068027003a024c17a8001015e02ec5948603170a00a45d385c91eb627244e78003132e2d6c83d841f00721dcc05040bb90b60032059c7e50b9615bc14384a6815f003400e80e8814317c402290b30c5a14143b84001803a024c014801d001a216c5e586c5004e2e9c0cf8c67180e090400089c903363d6a000c093174e2f2c3628bd3165202948d48cc30006318c5ad81d903be2e141c384c30b920c8c224878719ca080c000809f80a2025c87f4001974e0bd4577915500020e0c2d683db032211f2006c007004e2f7c1e3809f0126007400680298c0618ac081805e801b001c00e8bc90cd21b1451e8093174a00a40508f5b139e271c4cb8c07048233f49a08ce51082210c10186030b5a169c07387f50af211445a0800d03a208e204fc007078e00745e48b270126027c4cb89cf1eb602845d280070c0618ac61380af1705027e003801d17921b14049813f097200a402fc5d706e900a6003801d26462f22013c007003a024c014802700be0f1c42d8bcb161a027c474899313923d6c0cd8ba7009a2e1467b8aef1e5a2d0c24284e501f5027e003885b161a2f2c1e384431986243c395800316b6180c20f814f011b15fc3ef87e10ada054a02fc05f0051009e0038029003a43cc8d4805f078e216c434886717a62c34013884703ca26144c78c3118ce301c0a1890d139e3f8c5ad819b174e02348218aef0d5e2e12046cbcb005e2d0c6ae82fb041a30b4678818d0636090c14e8785077500a6003801d21e6024c5938bc9161631145ef866908860f1c43188610052027c04680bb132627247ad8b8301662d0414c84dd218102ee00385d716b22c2c5e48a3d198633e44878ef10e56148415082fb16820c4c2bf8a9b0d96053c57a408d800e2f245d2808d139202847ad408d800e2e945e48861013e218c5858a3d0afa330c67c890f1de2148415087f501423d6c4e789c7132e090404688412531027e00387071616027c48889c906663d6c5a080a1174a02ce003804d17063cb4057ccf715d9028600380a0813f001c51e8cc319f2243c7788e851b5a14841ea83f08053001c5ef886110c60f1c6228b0b003a2c9c879809300522d6404f80af13262724928904301662bb2057c0070052027c5ac8bd116162f2451e90f30afa330c67c890f0e660a8417d8b4120862bb405789cf01671abc5c140af800e2f445e4890f0e663bc451e8c8d132e04fc23f81c50671027e0038bd117be487c5858bc921e62e9404f8007147a15f46618cf9121e1ccc150808d132e273c7ad80a18b922e0a046c66903ee238419c4029800e2f445ef8bc9161628f4879808d0bae00a44c980ba80530bf43348cc319f2183c4878ef113ba36b418f84830e660f540578028811b001c5e88bdf179228f45d2808d013f264c991813e811b005417e8669198633e47bf860f121e27746d6857b0e660f54014c249039e0b0a00ec007003a2efc42d886917821b9c5b2401d800e027c04981750886) (ReplayFast.packedGroup 6 0x3404f850100e2216c0c98167015e04a467b80430da6273c4e8899719d6351c6cf81b080e3014c37c807121fe18241d6816c813f18ac0de930f0bb619842b7856d013643fc3328f72801b18ac3a58039001a4c9430285f0804702140118bcb16522d6c5cb80ad0266000c4e48037970a00be36885cf1025008e042802302fe0d7413f8231051203ac17e800312de264c4f38059056600dc15285730b86130c51180f7005e0c14019800f0ce230a40b781c7058209bc4b084ad01460912017c289054a15cc0bf827f000625bc00082b30b8608c426185ab01ce27543108a231326244445e83d705fa2114420809f04760a8c4b185f90cc206a40da81f9083a00ba04fc2890566170c2b9835d013e0b5c6168451072e19cc24a86f916f609e4017819d02b1027e0de84c30b860e1401f839718b61b5405f86ab1d72080c04e8239069500fe37c82f504c600ba01bc17f04fe03ac00189e7132624441eb82fd051208c4000859f006e0c14019800f0ce200fc0c8809f0476032c18e89091206268c63b80df018e0aac175409f8c5606f42ed8e710cc20b5c04d8c2d199e074c179839704060e64621403f8c5605fc1eb82fd06ba106420b841b05ae115c11d80cb063a0c5c4848903120e15d42bb89a318ee277c13480df018e02ec27c82730bfa0eda01bc2890c56167c000827f01d60acc0bf80031326244445e83d705fa08c41ae867b0f7e1c1c3a5803f013e00dc11d80cb063a240c485890718ee32f44ef824321ea04ec13685f10e4617e404d8773196e165405d82930fe215d424e84d50e8a05744d28127024222d412e84e9084203e201bc0010e9608c42ed8e71006e0b5a04fc74b0c56167c159817f0006264c1eb82fd04621064421841708360b5c22b8083047617e430480cb035632dc1cb87f10aea15dc36a878d022d00fe000874b02fe09fc001891105fa08c42e085011ce20b5c20b8037985a0e5c37c8f35073200fa011c085013e03b442d819b02fa05340a98129023a0a7401482b50da2204c4e489cf138e32cc67c89210c1e22b41208dab1d2619cc33a89d5108a03041e983d9004600da060ce9305fa066c6d68369052a040a04fc0590056000404f808510b6066c0a68153025200a412681930ce21b442e782fd102627244e789c713a233e43078997193e33ac2ba85770d4e1e3410180a1009a02bc10e82011e5a106c0b38191030e07e2050c62b0df20bd405081bd0bb60e643308c430135028602581671a1a099204fc09f0055020e31581d10bda020c28585bf02163564084409f8002113c315808510b6066c0a68153025200a436885cf102627244e789c713a233e44568c0719d63a4c04f804d015e3a14199818d1e5a059c0fc80430362039c0c185bf035a12e44678f07093a091204fc02905fa054c3a586f905ea0c6450e802f0fd206d416981670196342418e81d9079a1a6423b848b0f8d022e0a68129023a09341c38192810b201c000407185ea014c87f8703075a06ec206808a8083103411c8478805f1d2c046400d807200bc1f490ff04aa14143cc800c805f00bc00382ed137500be01c80071e86147c4dd82350cca1e6416e402180724c14391872104aa0984143850907d20082003c0390bb214240ca400182ea001c00080ad033201c402c809f005e03ac0b98084805f00048a082d7008200bc152409f872e1b841594071800e00040cc80710461001e0038058812308ac0a24007800202b4003824880fb108c0de8097070a0502020c00104fe0104049402f800205fc13f80031222024c2eb86f322820b5c7328ccf01ce080c2dc808913762d1c644925a803b02443cb85ca800f000413f819902fe0d740498603000e00441828541003a0a940178085072e079496482b3009a26144c78c070482050c4868c6901d6107c04f82d705f603f418f85790af602fc050823b0a1a03bc127807c814317840de8097026203442ce409f8c06107c211815501aa08ec021824704060d3477c83cb008a4c943d9856f0a5609da042c001003a0a94049860304fe0bd4379914105ae0104075841f14b605e470687e701f615b415486652012004a020c2fb0de60bd40bf8003082e244419a8337185e080c073823b0112178404b93570b32445a017c001003a0a94003801104fe06641188041072e243c4c28c67005d01060038001001e08c400e82a5060a024c13f819906ba0104075809f0476013c16b82fb01de02142bc82b30a1a094c2c1899b108a188c48c8450810b000411882a50a82097c159404f8126027c301841f05ea0074211838308e6013c148810f22a9013e20f8223043e004c3d980e502a1010600082a504fe06640bf8003132600be12982b2803b058c04940078126180c000827f033205fc00e80a103a20a94075800311d225bc01782310f260acc0208007072e0794529890918621a1c74590590fe219bc249804f0bc2025c613859d0c6203740098a07068d013e15982a5047614340218a231a4e091c12580c10576013a003c793000205fc13f80031222024c17a86f32282342c25a82d725ce001a020c79303a206640bf872b03121c8c390839704da3d3c529890318ee43d47e3841702760b5c2f88631031500be000817f04fe03ac001899312de0f5c17e82a50332024c334802f13ae0e5c17a804105661d44261907b0d52)) (q (ReplayFast.packedGroup 6 0x4404e80ba80e315cc2e186d50986251c4b789931e1e288c31288410d56082c11e839e80d300041a78025037a405c01e842300da11d407f83e9002615fc048405f837a405c2f08097026e04e400980dd0ada1dac1d69252805706f401e803300360a94056827f02fe0004012834f012606642f0807d01d6000c4c982b3009a053c12981370272023406e8a068037006c000836f035e0b8401e8aef00020dbc0d782e1007a00aa02dc42309b100f617a8001004a2dec02881bd047228042b686f9012617843b586671be21f92019c001004a00cc13f803d06a60d9c0dc823a807b09fc0008025069e017411d836b072e0bd4131803d00be024a019c033003500f637c80530096464c66689bb002601cc2b6860919d100ce0008023004a01e41a7805d06de00ae42d816680470b84165400182ea0002010c6d100b500368a081bd070a405c006808f06fd00363758a5b00261ae470a856d045a133c3ef8c21075a034c62d400180020034015817f015a00840308320804300ac056827f02fe000400686eb01d60bf41eb806903020acc01185f90c06182414483ad007a0a942e18eb90ae60314066805902fe03ac1eb82fd06ba008401983050176277c4ec8965039e072463b80a3037d00f604d817f00062444038865710be1fa41798352804701a4318802b015a05fc0068023047600f40428088807b18c40bf827f01d6000c48883d705fa000437580710bae0a24065885f063a0d4c4818021007a06d463b866305ae37642b7841702761cf464b85dc80e30c4c04a862905ad008e015800d00d202b402c80010dd6008c0d988070c6205fc13f80eb00062444038845305ae15bc66782031fd21f342f885ed02920674920833b00e5022642f8353036a1462034c02b01d6000400686eb00d218241d6817900b101a60068a5b005605fc13f8003122202b400086eb00d20b5c855801300021bac452862d01ae17b2034c115199d00ae000800d0056018402c4065844a444a030c061006b109c01a40618dd6296c03081bb00c901863758a5b00c201961d687df0fc215bc2b340618c120fa4206830c805701640158061174e04cc5948b5b000627241eb8105000200340328aef170a1abc5869141168603bc26f80e080cb00ac000800d00422f4c0308ba702662ca45ad8003139224441eb810514821bac34d8807172e3a945c28d69161a45045bd8b4308163934527820301120764634890318ee271408186770cf209c422c4061805604cc5948b5b0006272448883d7020a2904000800d0dd61a6c31588a500462e140258aef0baa1abc586805900a60bd48a080491c66201c5a18bd300262e5c0da80cb1576240c63b80610b7e134464b8065081610f40ce81031c9a029c2ee827104e611642fc8575196d019623b81a702e21904086822103d9018637588a51c66004c07386ef04063452015c02b001a018402c40238bb6008a030c001089e0084030885b033604740148193010a054c14e825b025201a40b38065015e45040c6821b03c62ae413a821907aa0f4c24e83d880cb032c17e86af0dd227244e389d10c3e33e414d824119d637cc77d8d2700c901a642d800100c204740108029010a054c094825b053a0bf40c9819b00d202bc6b489c9138e32cc67c829b0c1e301c1208e931d0a19e451180990bf20f6424e80710b2206340628e65199e0b240798209055d02666a98d5b093a0b8a038c385037a10340bb4069825200a417e80010042064c08e819b0dd619ec11b914100a2063410d83cd149e01a4488896f02be3994511820301e602240ec8dad120631dc4e286770cf212ba034c2fd19f2248414d82c71b5a040c17c82950d1d018600080210dd618ac403885b02a600a4094803d031a086c030890319f2301c4e48e65199e35a40738203015e16fc7f480530112134464b8a5b03ea07c4320809b0bb90186000803d031a04a4375880702a60184452862b00d235a405782f51c66004c16981b502ce2aec1e684770f8e067426884e080d30bf4094862b0f7e273c4e388ad193e301c7328ccf01ce080c04a85bf1fd202842ed84b90ee6296c0578167032206043748043041214fc1cf403d8dd622943159141007a08e406c81b50216111c08f40618b821404011c0991e9500863758d9303fd003602c8085001a0a2411880ad04fe008c0008021060a00cc00780710ce20e5c03082a50ae60acc02684c30b8607dc36a8d991326266412f8621133e240417d828b0b560b5c13680e7050a01b41f390ff0546026c2b7865e80c300840198305051218ac04f82b30a0208ec36a80cb0086018445e89930246369c6a080e705ae080c15e4061819619c46598cf9133e0a2c063826d09ee17b42fc86090136163c1d68df90fea3432006c023010a00040068b2900b22e5c5e5802117a601c43388b0d0da601845d38ea50b8a204c4e789c7132e09047ff854b170a275423e818f1b190186369802117a629040998b970f7e027c5c2850115de00bc06580431392273c4e88cf9115a265c6758efb1ffe11240fc812303060e7c157828f097a0d440348e44801b00ac02c800d10b60532006c00100460084042800d00c2216c094808b193a00ba036c423037a0e148ac9017025e11d4119817b151d00863a582050cca00842bf841f0c0a01b404d400d80460214000862b00c2) (ReplayFast.packedGroup 6 0x44349b78cdd1c6e0b6c0f94041800200f403c8005069e202c5bd86b501da0fe488686050ade114c3108631089a47cc503885b17962d6c5a18ba7170a3a941678bd2807b000440482f5007a01e4002834f0082216c5e58ba717822bbc33486c50b9a006c7528b97170a055c68c9087023225bc98d404180020bd40de86b5008218148864079800a01e4043808990b61c02043c079000a1f04042c85b01072c341bb8aee80fb00042ed81bd16f61ad403e81a5089a44342b784871ef501e603c8005069e18ac03e807f90b6233203ec0010c721ad203cc00110120bd400d87c1007a361c42d8bcb17822e5c0ab8aef170a19a4037c685131a32f4034c0010d6e00b44dd87c1003600dc03485f90c0a05ac4934069806e07540008693017217c202ec00100ee0742016c00122f21a8a002c17500090086162818500dd00160108249000a00a402c8133005a00ac000800d023a04a42e4819b01c61b7440989c9138e32cc6038069031a0c0c02e8e6501e2202c0a9829d054207146ad8591072a05a406740698002047409485c901c61b7440989c91966202c08e815300d20a842fc8d5a805b001402c824900520084016818d005604a4024813301c61b7440989cf138e22b46038ccf1cca080c073800101c604a42cf862b012a16fc15c85db0972054c0b3804b054202ac057838f22e9012600085cf1016054a016c0010252006c3e0837b02a6012c01680af1ad2273c45680490dd622940cb40498f82012c01680af003614040b381530252038c15080ab0972000402483750c0a026c32c910d05e634fa038c259227901be13388d10dd901b60248068800b00ac0ba800480cf00041bd8349193616fc2168a3a800b001400d885b17822e5c5c281570dba46cc033406b80020e4403d81bd05da0bcc206847500260684318812f08a6036c810406980020dec02b84530c6218b42ef406382ae37b2024c0010c560dec02b8663036a296c01d812b112a13fc71d403ba266171a002c1750492000410a800102ea001400d8049009a00ec3a78a070ea24434034806b0546216c0dd86090cce2e14586815700c62bba035c001072206dc06d812f08ea07ec0d0811280d300dc503403b800a008402487930e421c8c01d8f4f05a21afa024c02110b60122023c7931a1500163df817500421a6c2cf801b008e078442d80530c562f045cb8b85161a055c57785011ad2010c00289c9139e27442b18cc3196622b467593731e0e3f7c29e812512b606a44a08663099617e42ba858c80c7158c002403b80020dec01d822f02ed011e3c986f31c6626d474390a3224a041c32080bd010e075a01dc00106f608bc11c86a3008e4be40958ef9045a004c01d81a30295017e0da820e804305d400088090041016e047862d00c6177201bc00106f601bc0dd8609112a103411c402b90120002010c059000200ac02d814d01c604743348037031a202c14e8021025101762e6903b25cd00de000805b01c60534362866900560474099802906f6006c0a9829d04b6204c4e489cf138e267c0e28997193e090415b830b0492015c02e8001029a0474334934103360b24004895904b60a7402f8077006e08fa02fc24d032612b4138825080bb131447088411e1d016e42d8bc117961b14334802b174e006c7528b970b8a204c4e48157210d00de31084528057006c0158037029a00a40a9805b005f00bc094405b801a063418180e3029a19a40a98133033627244e38cc3038a301c66782110686235409482811a360a7c47140378036216c5e58b97006e003442d8b5b00562d0c1818bc117961b143348a4100362e5c12489c9138e330c0e28c0700b63934108834311aa2e1468d8c650e86238a02dc9cf132e22b45e08bcb0cd22e5c4e481e719861b1452087bf082a104c5c28157042636442a4807e80a7000431581bd0722176c03b86608057000400d802b029a00a409980e302a61b1402c824910c20dec02e81670ba6204c4e48cc300a60a848734053939e265c45689c91986271c027c001001a1cac1bd805d02ce038c0a686690266066c09482a105020a7c012824d027e064c19484bd0e66070c12e88d512b641940f4402580020dec012403f8c12281a015c05900d603a4000801b1b0e0dec124885b00ba2e5c57785d310262724661802b02ae439a01ec00100ae0dec13180338e56414c052402b80020dec39580a5004b01dc041402385622f2a00dc80b000100361878001800205d41244003883e074400940018002000c00682cd00360d4c225879b10be02b200dc001004600360018001004a45042f1800d26521bd413f400d800200940019141069e00340de8093202e178404b804d027204dc06e8a5b002601cc2b682f31ede199c6f89354800705d40008025069e006c13f802b04760dac1b3839706a60bd4001803f00a61be422e83ad053206ec11c8a0108f5000e00d827f000200ac11d836706a60dac1cb8033054a08c4056817f004a0664159803d04a6264c02780030c9500f60cc8001069e009417a8263054a09fc0bf857f007a000c075842300b61d3c059403d89861b1c0498001004a264c67286030406074416c402b80b200cc00d82a5046202b413f817f000200941a787bf007a06f42f1901700560acc026805f051201c4669800301d6108c036821708ea03fc03483cd0026))) (q (q (ReplayFast.packedGroup 6 0x4e0058085011a0cba006c00300360a2411881990cd202b4075801305ae058400683970d92083400b82a50ae607144c9801f0d51005e001823103321b241448017060a00446d3899319861a5c159401780060664029823b056604d428088b8801b000c05680eb00260b5c20b816100360a2411881990cd208dc00b83050022003c00e82a504ae15cc4d089e9057e05bc15380c7130a09bc13982710c4612b446b893b001a1204345401d8006001400380ad002e003c008830500f2004c0b082d700360a2411881990cd201f431582b3026a012c3638acb0142077c6c884c1097a15dc4c28c6718a2350421080c704060b0c0498953013613ec674912a802f000c009801b051208c40cc80ad002e0074152401f89860aca00ec003000a4234159401780f201dc03e862b009201742f8850b00a9004e00180eb003608c405687bf011a010400983050022003c00b83970006001400381990d9208ec1448669056604d42808acb0d2e03d425e8985131a319c62883b11e3a314c746825d0a25005e00182890332005c00cc2270549005e001808d008208ec14481990cd20acc09a86c700dd004e046804100ae00dc03b8a07004a017c02782f500b5001e001835c800b05fc001c003003a0014015827c800b05d402c80170026001400b8019003a000c00381ea803b00ac0ba801d0006216c2f7401d82ea0924015817500b2001e00d82f500061b0403c802d009609ac04a8017142600f40028085000e33b414680b702a2027452d81c112f9001e0168079000a005c0259175007a007c04280270072011c00380990792281c29a871d0222190c2488068802f00ac0ba801710b6008c00140178006038c362814c802701840024003805605d4001805880170114043808280070924044802f0f7e007414b8193005a059c00d81530ba6038c0cd8005006a000c040818d00ce02bc40989c9139e27446618cb303ce22b46758d290152002c00981290542072c2fc80431fbe07742c6834312b5002e659802d02ce054c2e9819b023a0a74163801707b20594064800a80070014042801f00c5000603a8001000631ac04d80290cc902260478248805f006c1248089003a0534124808f032604cc126801b02a6038c0168067005e27244e78cc3132e0ca410e820300f20bd48aa81d903950226002808500c6108c0514083807209ec0224081800a021401686f3013e01e417a81db05aa1a5409680970f3a3832031c02d000a4514142808d01722a8c0444013800a00b4031862b0be2368c7c880810b7e134c332801305060272031c08d007500760ba801d014a006c053802d10b62c345e0808300c607f2053c85b028d02961248059011f001404280750966001a00ec17500b2001400d876d010a00b400e885b0492028c57784230ba6233440980639392330c031401d80f2001404280750492023c17a812d0376281c00e4075884a0a1c04e400180ea000203bc0770001028e38c800081430d94000409f871a000202bc057000102765f0800080f701ec000409997fa000204bc69300010256657800081273f640004091a21a0002047ccdd000102361bd800081170fe4000400d801a07a2044c3250001021e1f68000810b0f940004079871e0002032c391000100b60ba802c808b026c0008039008900b60168058808b0114001850507dd012631585ec805b05d41248001000a00b41c883e5009a06f403d8cc108ea109c2b4806a804f00041f28026805b000400283e507221ad2002c175000a0922014c7a70a1227da002c059005200b4032800480530004024802d005200141a786f305ea01cc02583650fce1fa452d8079101614dc0da82a31ef501fe02f8a5a80e7000417a86f310162dec35a910d0ade38342978a5b034a114a034c55700010126016800500920196380885b015e0d840c64049800200a4002834f0de600ac17a804900960d94032826b0fce1fa44dd879314b6076c3408ab680cf06341b18166809300b4002834f00f900f6000822103dd00b602c8029000a0d3c8a0802d0082020a016c029000a4504039885b005900ee00081970f3a134c3198d4d00ce00ec084911d112900b6057837702cd00a602c8001000a0d3c01e814d005204cc024816706ee0d8c057818d1012038c36281290baa006c0168001053a04740a982f504c6015c0b381290baa053440480e30cd21b140cd8037009e064c126808b00fe443c12f89930e6a188418583091966114c2fc8016809f15fc50387e4805b000440481290036054c15080010d6e00b400d81531012038c0b380290f7e01a402e896112ce064c6338c31115a013c697407f8cd20214311862500fe264c6818329040645540ec81cd18c60c2c184898518a2040203fccc3186601fa042c6691b32131c262807f12de264c4f385a90652377c0c8407f9986267c0e28685018e0c2c184811a8093000401e813300520534002834f02521b44039818d06c20c0c057880901c619a4405804900fa047414e82b5033e210412f4073800a0d3c020403d807a0014039808880d7000440582ed05e612cc04d806b265e114a039c03d000a0d3c020808480b70004020803705da0bcc259809b00e6146402f846f002613fc2ee805b017207ea020c00100ae06f480b84b30cc6181404d910d05e601ea01ec03d000a010403f40798002) (ReplayFast.packedGroup 4 0x194039839705660134370806b00f60214045809102c215bc30284530c6200cc027854100290006001800d05ae113c0cc801b051218ac1598135001e08ec2808013072e0d7c370804300020c140088697130a26346038cbd19d60ec40558e8d0972158c29e81250b7e06a40738663024617e4064858d0fea0082000c003000a001c00482b300260e5c37082d7001e08ec1af801b0a0218ac0ba80ad051200040758017003212e40558947128a330c659892112da301c9b989270e8620bc73280c900e2376200cc0090f2618ac2df86bf1f220b442f8803f0e45005e001800504760b5c0ba80ad0bf220c42f8813b1f2237642df89230972252405540138012003c025862b0de601e417a80a1012a1fa43f3809b14b606d4830400f8c5601940de85db261e19842b7809b01220bcc9aa400d8006006c004808d002600dc01d8057054a450402d839704c6013c05a85f900d900260ba802b000602c40018005000e08c40cc8669015a006c144800d00160c14008800f00260b5c00b83970d92369c4c989971986267c0f389eb26a2364406380df03ba126c1368009013a25642058efd0321005e001800b001e004418280850512066411880510032000c0028231033219a4159813500961b1c6c8898518ce31446a080c7040613dc049809b0091)) (q (ReplayFast.packedGroup 2 0x1b84009800b02b60c142a080b50d2e00542fd8985131a09041d88f8f00624192009c003000e001400d828905ae0d7c02180c30dc215cc3df80eb02c2105c97382ad122224541ca8cc3196622b44ad937320c9004600d80090de601e417a80a1012a1f9c04d807e801f00140018001054a00340cc801b0012) (ReplayFast.packedGroup 1 0x5d4124802b02ea01640018005000e05d4056819900360a2400487bf001a0b5c00082a5001e08ec28080ef056604d40258011072e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h100 h112 h122
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z3903,Z897,Z897⟩,Z1525,(R (R Z2353 u45 45) u48 48)⟩,⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3973,Z1039,Z1039⟩,(R u1 Z1647 1),Z2557⟩,⟨⟨Z507,Z3560,Z507,Z507⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,(R Z2696 u100 100)⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,⟨Z1405,(R Z4110 u100 100),Z1405,Z1405⟩,Z2119,Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3919,Z928,Z928⟩,Z1558,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z3989,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2604⟩,⟨⟨Z550,Z3591,Z550,Z550⟩,⟨(R Z1294 u58 58),Z4058,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1422,Z4128,Z1422,Z1422⟩,Z2172,Z2840⟩⟩,⟨⟨⟨Z141,(R u64 Z3219 64),Z141,Z141⟩,⟨Z972,Z3937,Z972,Z972⟩,Z1579,Z2421⟩,⟨⟨Z424,Z3437,Z424,Z424⟩,⟨(R u7 Z1122 7),Z4007,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2647⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,⟨Z1356,Z4075,Z1356,Z1356⟩,(R u7 Z1968 7),Z2770⟩,⟨⟨Z792,Z3840,Z792,Z792⟩,⟨Z1468,Z4152,Z1468,Z1468⟩,Z2223,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3269 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,(R Z3955 u100 100),Z998,Z998⟩,Z1615,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,⟨Z1184,(R Z4023 u45 45),Z1184,Z1184⟩,Z1804,Z2663⟩,⟨⟨(R u6 Z642 6),Z3707,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,Z4092,Z1384,Z1384⟩,Z2005,Z2792⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,Z1500,(R u112 Z2262 112),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2981 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3907,Z903,Z903⟩,Z1533,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3977,Z1048,Z1048⟩,Z1661,(R Z2565 u58 58)⟩,⟨⟨Z516,Z3568,Z516,Z516⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2704⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,(R Z4114 u45 45),Z1409,Z1409⟩,Z2128,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3925,Z935,Z935⟩,Z1564,(R (R Z2406 u45 45) u48 48)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R Z2618 u59 59)⟩,⟨⟨Z558,Z3599,Z558,Z558⟩,⟨Z1325,Z4062,Z1325,Z1325⟩,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,⟨Z1428,(R Z4133 u45 45),Z1428,Z1428⟩,(R Z2193 u59 59),Z2845⟩⟩,⟨⟨⟨Z164,Z3231,Z164,Z164⟩,⟨Z976,Z3943,Z976,Z976⟩,Z1584,Z2427⟩,⟨⟨Z434,Z3445,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,Z2651⟩,⟨⟨Z610,Z3654,Z610,Z610⟩,⟨(R (R Z1372 u89 89) u123 123),Z4079,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2779⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4156,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2231,Z2882⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3277 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3959,Z1002,Z1002⟩,Z1621,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3509,Z478,Z478⟩,⟨Z1194,Z4028,Z1194,Z1194⟩,Z1815,Z2667⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1388,Z4097,Z1388,Z1388⟩,(R Z2035 u48 48),Z2797⟩,⟨⟨Z866,Z3883,Z866,Z866⟩,Z1510,Z2311,(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3070 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3911,Z913,Z913⟩,Z1541,Z2363⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z3981,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R u122 Z2581 122)⟩,⟨⟨Z525,Z3574,Z525,Z525⟩,⟨Z1271,Z4049,Z1271,Z1271⟩,Z1905,Z2721⟩,⟨⟨(R u7 Z706 7),Z3784,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,(R Z2141 u58 58),Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3174 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3929,Z945,Z945⟩,Z1569,(R u112 Z2412 112)⟩,⟨⟨(R u1 Z379 1),Z3413,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),(R Z3997 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u100 100),Z2627⟩,⟨⟨Z575,Z3613,Z575,Z575⟩,⟨Z1336,Z4066,Z1336,Z1336⟩,(R u70 Z1947 70),Z2758⟩,⟨⟨Z771,Z3827,Z771,Z771⟩,⟨Z1445,(R Z4137 u45 45),Z1445,Z1445⟩,Z2203,Z2850⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3947,Z983,Z983⟩,Z1589,(R u112 Z2465 112)⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4015,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2655⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,⟨Z1376,Z4084,Z1376,Z1376⟩,(R u71 Z1993 71),Z2783⟩,⟨⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1485,Z4160,Z1485,Z1485⟩,Z2238,Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 (R Z3290 u48 48) 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3965,Z1019,Z1019⟩,Z1634,(R u57 Z2499 57)⟩,⟨⟨Z490,Z3521,Z490,Z490⟩,⟨Z1202,Z4032,Z1202,Z1202⟩,Z1823,Z2678⟩,⟨⟨(R u70 Z667 70),Z3719,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,(R Z2060 u100 100),Z2805⟩,⟨⟨Z875,Z3895,Z875,Z875⟩,Z1514,(R (R Z2325 u105 105) u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3094 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z3915 u100 100),Z922,Z922⟩,Z1549,(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z3985,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,(R Z2590 u113 113)⟩,⟨⟨Z530,Z3579,Z530,Z530⟩,⟨Z1290,Z4053,Z1290,Z1290⟩,(R u6 Z1918 6),Z2729⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1418,(R Z4123 u45 45),Z1418,Z1418⟩,(R u122 Z2160 122),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3933,Z953,Z953⟩,Z1573,(R u112 Z2416 112)⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1746,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z579,Z3620,Z579,Z579⟩,⟨(R Z1346 u59 59),Z4071,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,Z2762⟩,⟨⟨(R u112 Z778 112),Z3833,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1454,Z4148,Z1454,Z1454⟩,(R (R Z2219 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3263 u123 123) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,Z3951,Z988,Z988⟩,(R u64 Z1603 64),(R u112 Z2474 112)⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u100 100),Z2659⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,Z4088,Z1380,Z1380⟩,(R u71 Z2000 71),Z2787⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,⟨Z1492,Z4164,Z1492,Z1492⟩,(R u112 Z2255 112),Z2898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3969,Z1032,Z1032⟩,(R Z1638 u128 128),(R u57 Z2506 57)⟩,⟨⟨Z500,Z3546,Z500,Z500⟩,⟨Z1212,(R Z4036 u100 100),Z1212,Z1212⟩,Z1855,Z2686⟩,⟨⟨(R u70 Z674 70),Z3743,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1400,(R Z4106 u100 100),Z1400,Z1400⟩,(R u57 Z2078 57),Z2811⟩,⟨⟨Z892,Z3899,Z892,Z892⟩,Z1519,Z2329,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3904,Z898,Z898⟩,Z1526,(R u112 Z2356 112)⟩,⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3974,Z1041,Z1041⟩,(R u1 Z1649 1),Z2560⟩,⟨⟨Z510,Z3563,Z510,Z510⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,(R Z2697 u100 100)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1406,(R Z4111 u100 100),Z1406,Z1406⟩,Z2121,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3920,Z929,Z929⟩,Z1561,Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2610⟩,⟨⟨Z551,Z3593,Z551,Z551⟩,⟨(R Z1295 u58 58),Z4059,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1424,Z4129,Z1424,Z1424⟩,Z2183,Z2841⟩⟩,⟨⟨⟨Z161,(R u64 Z3220 64),Z161,Z161⟩,⟨Z973,Z3938,Z973,Z973⟩,Z1581,Z2422⟩,⟨⟨Z425,Z3439,Z425,Z425⟩,⟨(R u7 Z1124 7),Z4008,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2648⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1365,Z4076,Z1365,Z1365⟩,(R u7 Z1971 7),Z2771⟩,⟨⟨(R u1 Z795 1),Z3841,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4153,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2225,Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3271 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,(R Z3956 u100 100),Z999,Z999⟩,Z1616,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨Z1186,Z4025,Z1186,Z1186⟩,Z1806,Z2664⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,(R Z4093 u45 45),Z1385,Z1385⟩,Z2011,Z2793⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,Z1505,(R u112 Z2268 112),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3908,Z905,Z905⟩,Z1534,Z2360⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3978,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R Z2566 u58 58)⟩,⟨⟨Z519,Z3569,Z519,Z519⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2707⟩,⟨⟨(R u7 Z701 7),Z3780,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,Z4116,Z1410,Z1410⟩,Z2132,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3926,Z937,Z937⟩,Z1565,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R Z2619 u59 59)⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,⟨Z1328,Z4063,Z1328,Z1328⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R Z761 u48 48),Z3817,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1433,(R Z4134 u45 45),Z1433,Z1433⟩,(R Z2194 u59 59),Z2846⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3237 u59 59),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z977,Z3944,Z977,Z977⟩,Z1585,Z2434⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2652⟩,⟨⟨Z613,Z3656,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4080,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨(R u1 Z809 1),Z3860,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4157,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2232,Z2886⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3279 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z3960,Z1003,Z1003⟩,Z1624,(R u57 Z2493 57)⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨Z1196,Z4029,Z1196,Z1196⟩,Z1820,Z2674⟩,⟨⟨(R u6 Z653 6),Z3715,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4098,Z1389,Z1389⟩,(R u112 Z2039 112),Z2800⟩,⟨⟨Z868,Z3884,Z868,Z868⟩,Z1511,Z2317,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3076 u58 58) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3912,Z916,Z916⟩,Z1545,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3982,Z1057,Z1057⟩,Z1693,(R u122 Z2582 122)⟩,⟨⟨Z526,Z3575,Z526,Z526⟩,⟨Z1272,Z4050,Z1272,Z1272⟩,(R u6 Z1909 6),Z2722⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,(R Z2142 u58 58),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3930,Z947,Z947⟩,Z1570,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),(R Z3998 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u100 100),Z2630⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,⟨Z1339,Z4067,Z1339,Z1339⟩,(R u70 Z1949 70),Z2759⟩,⟨⟨(R u112 Z772 112),Z3828,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1450,(R Z4138 u45 45),Z1450,Z1450⟩,Z2205,Z2853⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z3948,Z984,Z984⟩,Z1595,(R u112 Z2466 112)⟩,⟨⟨Z448,Z3479,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2656⟩,⟨⟨Z622,Z3665,Z622,Z622⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R u71 Z1994 71),Z2784⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,Z2239,Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3966,Z1022,Z1022⟩,(R Z1635 u128 128),(R u57 Z2502 57)⟩,⟨⟨Z493,Z3522,Z493,Z493⟩,⟨Z1204,Z4033,Z1204,Z1204⟩,Z1824,Z2680⟩,⟨⟨(R u70 Z668 70),Z3721,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1393,(R Z4102 u100 100),Z1393,Z1393⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,Z1516,(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3098,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z3916 u100 100),Z924,Z924⟩,Z1550,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3986,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2594⟩,⟨⟨Z533,Z3581,Z533,Z533⟩,⟨(R Z1291 u58 58),(R Z4054 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2730⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1419,Z4125,Z1419,Z1419⟩,(R u122 Z2162 122),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3208 u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3934,Z954,Z954⟩,Z1575,(R u112 Z2418 112)⟩,⟨⟨(R u65 Z405 65),Z3432,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4004,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,(R Z2643 u113 113)⟩,⟨⟨Z580,Z3627,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4072,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2764⟩,⟨⟨(R u112 Z781 112),Z3835,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,(R (R Z2220 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u64 Z3265 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z3952,Z992,Z992⟩,(R u64 Z1607 64),(R u112 Z2476 112)⟩,⟨⟨Z459,Z3493,Z459,Z459⟩,⟨(R u71 Z1156 71),(R Z4020 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2660⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,⟨Z1381,Z4089,Z1381,Z1381⟩,(R u71 Z2002 71),Z2788⟩,⟨⟨Z847,Z3874,Z847,Z847⟩,⟨Z1493,Z4165,Z1493,Z1493⟩,(R u112 Z2256 112),Z2901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z3970,Z1034,Z1034⟩,(R Z1639 u128 128),Z2541⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1874 u5 5) u45 45),Z2688⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1402,(R Z4107 u100 100),Z1402,Z1402⟩,(R u57 Z2080 57),Z2812⟩,⟨⟨Z894,Z3900,Z894,Z894⟩,Z1520,Z2346,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z3905,Z900,Z900⟩,Z1528,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3975,Z1043,Z1043⟩,(R u1 Z1650 1),(R Z2562 u58 58)⟩,⟨⟨Z512,Z3564,Z512,Z512⟩,⟨(R u57 Z1231 57),Z4043,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1407,(R Z4112 u100 100),Z1407,Z1407⟩,Z2124,Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,(R Z3921 u45 45),Z931,Z931⟩,Z1562,Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z3991 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,(R Z2615 u59 59)⟩,⟨⟨Z552,Z3596,Z552,Z552⟩,⟨(R Z1316 u89 89),Z4060,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1425,Z4130,Z1425,Z1425⟩,Z2185,Z2843⟩⟩,⟨⟨⟨Z162,(R u64 Z3221 64),Z162,Z162⟩,⟨Z974,Z3940,Z974,Z974⟩,Z1582,Z2424⟩,⟨⟨Z431,Z3441,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2649⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3652,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4077,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2776⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4154,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2226,(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3273 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3957,Z1000,Z1000⟩,Z1618,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z473,Z3505,Z473,Z473⟩,⟨Z1187,Z4026,Z1187,Z1187⟩,Z1808,Z2665⟩,⟨⟨(R u6 Z648 6),Z3710,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,Z4095,Z1386,Z1386⟩,Z2023,Z2794⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,Z1508,(R Z2273 u100 100),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z2998 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3909,Z907,Z907⟩,Z1535,Z2361⟩,⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3979,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R Z2567 u58 58)⟩,⟨⟨Z521,Z3570,Z521,Z521⟩,⟨Z1237,Z4047,Z1237,Z1237⟩,(R Z1900 u69 69),Z2710⟩,⟨⟨(R u7 Z703 7),Z3782,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4117,Z1411,Z1411⟩,(R Z2138 u58 58),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3172 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3927,Z939,Z939⟩,Z1566,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z3995,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R Z2620 u59 59)⟩,⟨⟨Z572,Z3603,Z572,Z572⟩,⟨Z1330,Z4064,Z1330,Z1330⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨(R Z763 u48 48),Z3823,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1434,(R Z4135 u45 45),Z1434,Z1434⟩,(R Z2195 u59 59),Z2847⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3257,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z978,Z3945,Z978,Z978⟩,Z1586,(R u112 Z2462 112)⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2653⟩,⟨⟨Z616,Z3658,Z616,Z616⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4081 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2781⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2233,Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3282 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z3961 u45 45),Z1004,Z1004⟩,Z1625,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3514,Z481,Z481⟩,⟨Z1198,Z4030,Z1198,Z1198⟩,Z1821,Z2675⟩,⟨⟨(R u70 Z661 70),Z3716,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4099,Z1390,Z1390⟩,(R u112 Z2045 112),Z2801⟩,⟨⟨Z872,Z3887,Z872,Z872⟩,Z1512,(R (R Z2323 u105 105) u125 125),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3092 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3913,Z919,Z919⟩,Z1546,(R u112 Z2366 112)⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨(R u6 Z1063 6),Z3983,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,Z2583⟩,⟨⟨Z527,Z3577,Z527,Z527⟩,⟨Z1277,(R Z4051 u100 100),Z1277,Z1277⟩,(R u6 Z1912 6),Z2725⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,(R Z2143 u58 58),Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3201 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3931,Z950,Z950⟩,Z1571,(R u112 Z2414 112)⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,Z2639⟩,⟨⟨Z577,Z3616,Z577,Z577⟩,⟨(R Z1344 u59 59),(R Z4068 u45 45),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),Z2760⟩,⟨⟨(R u112 Z775 112),Z3829,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1451,(R Z4139 u45 45),Z1451,Z1451⟩,Z2214,Z2854⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3261 u125 125) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z986,Z3949,Z986,Z986⟩,(R u64 Z1597 64),(R u112 Z2470 112)⟩,⟨⟨Z451,Z3488,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1794 u100 100),Z2657⟩,⟨⟨Z625,Z3666,Z625,Z625⟩,⟨Z1378,Z4086,Z1378,Z1378⟩,(R u71 Z1997 71),Z2785⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,Z2243,Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3967,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1636 u128 128),(R u57 Z2503 57)⟩,⟨⟨Z495,Z3524,Z495,Z495⟩,⟨Z1207,Z4034,Z1207,Z1207⟩,Z1825,Z2682⟩,⟨⟨(R u70 Z670 70),Z3722,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,(R Z4103 u100 100),Z1394,Z1394⟩,(R u57 Z2072 57),Z2807⟩,⟨⟨Z884,Z3897,Z884,Z884⟩,Z1517,(R (R Z2327 u105 105) u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3103 u123 123) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3917,Z925,Z925⟩,Z1552,(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2598⟩,⟨⟨Z534,Z3582,Z534,Z534⟩,⟨(R Z1292 u58 58),Z4056,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2736⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1420,Z4126,Z1420,Z1420⟩,(R Z2165 u105 105),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z959,Z3935,Z959,Z959⟩,Z1576,Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3433,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4005,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z583,Z3633,Z583,Z583⟩,⟨(R Z1348 u59 59),Z4073,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),Z2765⟩,⟨⟨(R u112 Z784 112),Z3837,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,(R Z2221 u123 123),Z2858⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3266 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3953,Z995,Z995⟩,Z1608,(R u112 Z2479 112)⟩,⟨⟨Z460,Z3495,Z460,Z460⟩,⟨Z1158,Z4021,Z1158,Z1158⟩,Z1801,Z2661⟩,⟨⟨(R u6 Z635 6),Z3691,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,(R Z4090 u100 100),Z1382,Z1382⟩,(R u71 Z2003 71),Z2790⟩,⟨⟨Z849,Z3875,Z849,Z849⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2259,Z2904⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z3971,Z1035,Z1035⟩,Z1640,Z2547⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,Z2691⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1403,(R Z4108 u100 100),Z1403,Z1403⟩,Z2117,Z2813⟩,⟨⟨Z895,Z3901,Z895,Z895⟩,Z1522,Z2348,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2980 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3906,Z902,Z902⟩,Z1532,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3976,Z1045,Z1045⟩,(R u1 Z1655 1),(R Z2563 u58 58)⟩,⟨⟨Z513,Z3566,Z513,Z513⟩,⟨(R u57 Z1232 57),Z4044,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,Z2700⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,Z4113,Z1408,Z1408⟩,Z2126,Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,(R Z3922 u45 45),Z933,Z933⟩,Z1563,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u70 Z1091 70),(R Z3992 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R Z2616 u59 59)⟩,⟨⟨Z553,Z3598,Z553,Z553⟩,⟨Z1322,Z4061,Z1322,Z1322⟩,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z735,Z3813,Z735,Z735⟩,⟨Z1427,Z4131,Z1427,Z1427⟩,(R Z2191 u59 59),Z2844⟩⟩,⟨⟨⟨Z163,Z3226,Z163,Z163⟩,⟨Z975,Z3942,Z975,Z975⟩,Z1583,Z2425⟩,⟨⟨Z433,Z3443,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2650⟩,⟨⟨Z609,Z3653,Z609,Z609⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4078 u100 100),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2777⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),Z4155,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2227,(R u64 Z2873 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3275 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3958,Z1001,Z1001⟩,Z1619,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨Z1191,Z4027,Z1191,Z1191⟩,Z1813,Z2666⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,Z4096,Z1387,Z1387⟩,(R Z2033 u48 48),Z2796⟩,⟨⟨Z863,Z3882,Z863,Z863⟩,Z1509,Z2306,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3910,Z909,Z909⟩,Z1538,Z2362⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3980,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),(R u122 Z2578 122)⟩,⟨⟨Z522,Z3572,Z522,Z522⟩,⟨Z1269,Z4048,Z1269,Z1269⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨(R u7 Z704 7),Z3783,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1412,Z4118,Z1412,Z1412⟩,(R Z2140 u58 58),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3173 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3928,Z942,Z942⟩,Z1567,(R u112 Z2411 112)⟩,⟨⟨(R u1 Z377 1),Z3412,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z3996,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u100 100),Z2626⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,⟨Z1334,(R Z4065 u100 100),Z1334,Z1334⟩,(R u70 Z1946 70),Z2755⟩,⟨⟨(R u112 Z769 112),Z3824,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1436,(R Z4136 u45 45),Z1436,Z1436⟩,Z2201,Z2849⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3946,Z982,Z982⟩,Z1587,(R u112 Z2463 112)⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2654⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,(R u71 Z1991 71),Z2782⟩,⟨⟨Z814,Z3862,Z814,Z814⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2237,Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 (R Z3289 u48 48) 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,(R Z3962 u45 45),Z1013,Z1013⟩,Z1627,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3515,Z484,Z484⟩,⟨Z1200,Z4031,Z1200,Z1200⟩,Z1822,Z2677⟩,⟨⟨(R u70 Z664 70),Z3718,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,Z4100,Z1391,Z1391⟩,(R u112 Z2051 112),Z2804⟩,⟨⟨Z873,Z3888,Z873,Z873⟩,Z1513,(R Z2324 u105 105),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3093 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3914,Z921,Z921⟩,Z1547,(R u112 Z2367 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z3984,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R u122 Z2585 122)⟩,⟨⟨Z529,Z3578,Z529,Z529⟩,⟨Z1283,Z4052,Z1283,Z1283⟩,(R u6 Z1915 6),Z2726⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,(R u122 Z2155 122),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3202 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3932,Z951,Z951⟩,Z1572,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,(R Z1745 u100 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z578,Z3617,Z578,Z578⟩,⟨(R Z1345 u59 59),Z4070,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),Z2761⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,⟨Z1453,Z4147,Z1453,Z1453⟩,(R (R Z2217 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3262 u123 123) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z987,Z3950,Z987,Z987⟩,Z1601,(R u112 Z2472 112)⟩,⟨⟨Z453,Z3489,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1795 u100 100),Z2658⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4087,Z1379,Z1379⟩,(R u71 Z1999 71),Z2786⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R u112 Z2250 112),Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3968,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1637 u128 128),(R u57 Z2505 57)⟩,⟨⟨Z496,Z3545,Z496,Z496⟩,⟨Z1210,Z4035,Z1210,Z1210⟩,Z1852,Z2684⟩,⟨⟨(R u70 Z673 70),Z3724,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,(R (R Z4104 u45 45) u100 100),Z1395,Z1395⟩,(R u57 Z2074 57),Z2808⟩,⟨⟨Z886,Z3898,Z886,Z886⟩,Z1518,(R (R Z2328 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3106 57),Z35,Z35⟩,⟨Z926,Z3918,Z926,Z926⟩,Z1553,Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z3988,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2601⟩,⟨⟨Z537,Z3589,Z537,Z537⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2742⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,Z2170,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3213 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z965,Z3936,Z965,Z965⟩,Z1578,Z2420⟩,⟨⟨Z421,Z3436,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4006,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z586,Z3641,Z586,Z586⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,(R u7 Z1967 7),Z2766⟩,⟨⟨Z786,Z3839,Z786,Z786⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,(R (R Z2222 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3268 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z3954,Z996,Z996⟩,Z1614,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨Z1163,Z4022,Z1163,Z1163⟩,Z1803,Z2662⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,Z4091,Z1383,Z1383⟩,(R u71 Z2004 71),Z2791⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,⟨Z1499,Z4167,Z1499,Z1499⟩,(R u112 Z2261 112),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3972,Z1037,Z1037⟩,(R u1 Z1644 1),Z2548⟩,⟨⟨Z506,Z3551,Z506,Z506⟩,⟨(R u57 Z1225 57),(R Z4039 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,(R Z2694 u100 100)⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1404,(R Z4109 u100 100),Z1404,Z1404⟩,Z2118,Z2814⟩,⟨⟨Z896,Z3902,Z896,Z896⟩,Z1523,(R (R Z2351 u45 45) u48 48),(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
