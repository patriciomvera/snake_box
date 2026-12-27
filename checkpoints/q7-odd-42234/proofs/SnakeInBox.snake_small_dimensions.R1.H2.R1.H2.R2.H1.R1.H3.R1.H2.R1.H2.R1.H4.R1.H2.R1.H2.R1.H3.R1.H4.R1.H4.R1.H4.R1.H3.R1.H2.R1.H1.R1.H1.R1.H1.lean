import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 14027448519) (lf 140754200363192)) (node (node (lf 12013756563) (lf 17046683734) (lf 12013756563) (lf 12013756563)) (lf 31339638497305) (lf 1794139) (lf 3416479)) (node (lf 10805813403) (lf 139100905971869) (lf 1144037465621381278) (lf 3514795)) (node (lf 8412526037914533249156) (lf 97926681115943859833552900) (lf 7449960523) (lf 16644104312))) (node (node (node (lf 1220741) (lf 105565599039546) (lf 1220741) (lf 1220741)) (lf 7084346957107568115856) (lf 132505178579145) (lf 141304358887615)) (node (node (lf 6641530511650192507012) (lf 15301656676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288604825) (lf 1810525) (lf 3408153)) (node (lf 10671579287) (lf 140200686117047) (lf 9445746397716005191840) (lf 3375485)) (node (lf 89464347826477860678565896) (lf 56629748359235) (lf 8389533773) (lf 15033171985))) (node (node (node (lf 368657) (lf 12885737536) (lf 368657) (lf 368657)) (lf 1387141674337476628) (lf 119311307530437) (lf 70927023611969)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 105015911276699) (lf 121510733455565) (lf 3522869)) (node (lf 8264866511433774596240) (lf 96718788228421268288241696) (lf 127558718603460) (lf 13422862408)) (node (lf 129204361732267) (lf 128107668906181) (lf 1144046262788374702) (lf 10201251864))) (node (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 48934106505241) (lf 141304358969569)) (node (lf 50031738724379) (lf 68723839311925) (lf 53332690034775) (lf 3244369)) (node (lf 29139809902627) (lf 5033730115) (lf 57731139051561) (lf 10201653272)) (node (lf 11879686309) (lf 129207314768067) (lf 15168323762) (lf 11275124776)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 16040714443) (lf 1153058409375531192)) (node (node (lf 29138736029715) (lf 128657491050586) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719541) (lf 1558297154291458074) (lf 3547567)) (node (lf 10805813397) (lf 9298023808194401632412) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 56628003282983) (lf 117111747289283) (lf 129207851638955) (lf 10201735192))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 12282405043) (lf 8855446076609906966672) (lf 140754603065534)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 7084382990303170461848) (lf 51133398294605) (lf 3408159)) (node (lf 14966579351) (lf 105015911309471) (lf 15369789635) (lf 3473789)) (node (lf 128104447385737) (lf 113812943986883) (lf 69826572574827) (lf 1187942))) (node (node (node (lf 1679517) (lf 138551351017536) (lf 1679517) (lf 1679517)) (lf 99517816152213) (lf 121510330671253) (lf 70926889525345)) (node (node (lf 119307280507029) (lf 139654889193596) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844221082) (lf 139103053766813) (lf 3408193)) (node (lf 1335331) (lf 106115691421881) (lf 127558718357668) (lf 15033171973)) (node (lf 102816082649251) (lf 8560226109437932765320) (lf 1974385) (lf 128653061865496))) (node (node (node (lf 1187977) (lf 131955623329876) (lf 1187977) (lf 1187977)) (lf 855785096552431766) (lf 53332287234073) (lf 141304224751857)) (node (lf 120407060603027) (lf 139101174472891) (lf 69825498701911) (lf 3473749)) (node (lf 95119098552483) (lf 15235326147) (lf 132506789388489) (lf 12483354682)) (node (lf 1433647) (lf 5436448843) (lf 1040487) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 97318524526761) (lf 8781650092566125297862) (lf 141304224522429)) (node (node (lf 46732801155093) (lf 139652607492186) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719529) (lf 122610379350171) (lf 3178765)) (node (lf 14832345237) (lf 35738356244535) (lf 106390194929469984315408416) (lf 3482023)) (node (lf 100617059360931) (lf 125907840344261) (lf 129207784521898) (lf 12215001142))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 12550856883) (lf 14295916691) (lf 2105473)) (node (node (lf 84023517546408279781031942) (lf 16643981414) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1414164371881811994) (lf 68725718605853) (lf 3457321)) (node (lf 35736342749209) (lf 140200551833775) (lf 1053967672365564066) (lf 10201636888)) (node (lf 8560118009301034123400) (lf 1646665) (lf 69826438324327) (lf 17046683665))) (node (node (node (lf 385041) (lf 123158724870216) (lf 385041) (lf 385041)) (lf 846777897163571348) (lf 990909030104334484) (lf 70926621089857)) (node (lf 101715094446217) (lf 1548349) (lf 139103053717709) (lf 3522881)) (node (lf 15235063971) (lf 141300197744825) (lf 62129454243941) (lf 835589)) (node (lf 837765199746654370) (lf 1663051) (lf 141303419314353) (lf 100066832859176))) (node (node (node (lf 1543675923) (lf 14630469718) (lf 1543675923) (lf 1543675923)) (lf 31339772813353) (lf 136903762026697) (lf 141304224555201)) (node (lf 120409073901723) (lf 139100906021037) (lf 123710025195727) (lf 3391835)) (node (lf 125905692565667) (lf 8338874188302428700867) (lf 128108474212521) (lf 704519)) (node (lf 11879702695) (lf 761933) (lf 843831) (lf 116560312827956)))) (node (node (node (node (lf 172037) (lf 131953610063926) (lf 172037) (lf 172037)) (lf 132504104607919) (lf 62128917192777) (lf 16980345020)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184565) (lf 999920078253867162) (lf 3211535)) (node (lf 10805829787) (lf 106115691405495) (lf 123709890961617) (lf 3424633)) (node (lf 819750800901554310) (lf 8412634141899923931268) (lf 7584178221) (lf 14228267092))) (node (node (node (lf 6198790635083801870468) (lf 12885606464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550824083) (lf 1744981) (lf 70927023808609)) (node (node (lf 711652314142883974) (lf 136355146301546) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916399648939) (lf 123709890978005) (lf 3391797)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 128108474425541) (lf 12214902838)) (node (lf 58827831894059) (lf 99135754527527676485861384) (lf 140203907735727) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 48934106603593) (lf 141304359002353)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 9298167940976811344028) (lf 3424585)) (node (lf 12013887651) (lf 9445602264933595545760) (lf 62129454243881) (lf 16107217008)) (node (lf 1417261) (lf 120410416455883) (lf 1153054011328954544) (lf 116559507521576))) (node (node (node (lf 12013707411) (lf 15704342614) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 136904298930329) (lf 141303419248833)) (node (lf 981886983818403986) (lf 139101174472885) (lf 140202833862815) (lf 3408225)) (node (lf 125906229469349) (lf 46734412161093) (lf 1117024664621449416) (lf 835591)) (node (lf 12819226795) (lf 14027432133) (lf 141303956185273) (lf 125356405981236))))) (node (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 8781505959783715651750) (lf 14966989007) (lf 140754200232120)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 66524279119913) (lf 52233044189211) (lf 3449251)) (node (lf 10537361557) (lf 7084401006900703232156) (lf 1843297) (lf 3539297)) (node (lf 8412526040113556504708) (lf 112713432342723) (lf 131407411962059) (lf 16912539772))) (node (node (node (lf 1351813) (lf 109963645616186) (lf 1351813) (lf 1351813)) (lf 8855234388183685070992) (lf 132506252353737) (lf 141304358756543)) (node (node (lf 7822122132367603810436) (lf 128658162139236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184553) (lf 53332555817045) (lf 3490073)) (node (lf 12819095707) (lf 140200686117039) (lf 9445746397716005126304) (lf 3391869)) (node (lf 128104447402149) (lf 47834058006599) (lf 8389533741) (lf 15033573472))) (node (node (node (lf 630801) (lf 128655746220096) (lf 630801) (lf 630801)) (lf 1387139475112755220) (lf 121510330785941) (lf 70926889590897)) (node (node (lf 84628054252200188107210772) (lf 139654083887216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911211163) (lf 139103053766869) (lf 3359035)) (node (lf 8265006124671624773776) (lf 96718788228421268288176160) (lf 127558718603428) (lf 14228168788)) (node (lf 102815948431523) (lf 128106595131529) (lf 1080995317913600174) (lf 119856968712216))) (node (node (node (lf 927837191354318982) (lf 125358553464916) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552530086) (lf 53332287332425) (lf 141304358969537)) (node (lf 50031738740763) (lf 68723839311901) (lf 53332690034767) (lf 3375445)) (node (lf 55528894275619) (lf 13356277955) (lf 66528037642281) (lf 11275395112)) (node (lf 12685025453) (lf 981897982156300482) (lf 991335) (lf 128654135607336)))) (node (node (node (node (lf 1335431) (lf 116560447045686) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 14966972615) (lf 2072701)) (node (node (lf 46732801122323) (lf 131956025983066) (lf 46732801122323) (lf 46732801122323)) (lf 101717107974313) (lf 1558297154224209946) (lf 3383707)) (node (lf 12684894365) (lf 9298010295745849426076) (lf 106389051217826615441096736) (lf 3408241)) (node (lf 96218610196643) (lf 125907840311491) (lf 130857656139978) (lf 11274616849))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 12550840499) (lf 8855446076609772716176) (lf 140754602934462)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 9150449853405299277976) (lf 68725718605909) (lf 3522847)) (node (lf 14966841503) (lf 140200551866551) (lf 15369789603) (lf 3506557)) (node (lf 101716705222793) (lf 109964519030918) (lf 69826572574823) (lf 15704342545))) (node (node (node (lf 1679533) (lf 139650862661696) (lf 1679533) (lf 1679533)) (lf 103916265447589) (lf 990910679573217476) (lf 70926889525313)) (node (lf 119307817394327) (lf 855787295844155546) (lf 139103322218709) (lf 3440961)) (node (lf 11208532131) (lf 141300197744829) (lf 61029808136231) (lf 15033475168)) (node (lf 129204361715875) (lf 8560262138234951729288) (lf 111225898279995991730552880) (lf 131951596797976))) (node (node (node (lf 1319057) (lf 136353669906516) (lf 1319057) (lf 1319057)) (lf 855784546461073558) (lf 66526963769369) (lf 141304224751841)) (node (lf 120409073885339) (lf 103916399665325) (lf 52232909938767) (lf 3490133)) (node (lf 99517145063587) (lf 14161600707) (lf 132506789388457) (lf 12886007872)) (node (lf 4228243499) (lf 5167996997) (lf 1040471) (lf 102266661453876)))) (node (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (lf 106114751783085) (lf 53331750412361) (lf 17181941980)) (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184567) (lf 121510733373595) (lf 3195149)) (node (lf 14832607389) (lf 35738356244527) (lf 123710025212121) (lf 3506545)) (node (lf 783718705347707014) (lf 125908377215173) (lf 1071985919098699946) (lf 12885426193))) (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 12282388643) (lf 14698569923) (lf 70927023841393)) (node (node (lf 100615582834835) (lf 16912449638) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272302936090) (lf 68725987057749) (lf 3309867)) (node (lf 53330676293663) (lf 140200551833759) (lf 1876069) (lf 11274616837)) (node (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 140203907735787) (lf 92369177608216))) (node (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (lf 828761849185206420) (lf 990910679573102740) (lf 70926620958785)) (node (lf 119309428072601) (lf 35738222026805) (lf 139103053717661) (lf 3547567)) (node (lf 11476983971) (lf 106115557171377) (lf 57731273498697) (lf 1089638)) (node (lf 1053937981860438178) (lf 58829979623499) (lf 1153054011731804368) (lf 102265856147496))) (node (node (node (lf 1234000593027235859) (lf 15033172054) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 31339772813337) (lf 119311307448473) (lf 141303956250849)) (node (lf 120409073868947) (lf 139100906021021) (lf 140202833862875) (lf 3440987)) (node (lf 125906229436579) (lf 1613893) (lf 136905372803273) (lf 1106006)) (node (lf 12819243183) (lf 14027432139) (lf 712759) (lf 12080300084)))) (node (node (node (node (lf 303109) (lf 136351656640566) (lf 303109) (lf 303109)) (lf 106114751766697) (lf 101553901283135817486237712) (lf 140754468700348)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 101716973658265) (lf 999920078253801626) (lf 3244303)) (node (lf 10805829783) (lf 106115691405487) (lf 123709622460577) (lf 3449251)) (node (lf 1384489) (lf 8412670170696942895236) (lf 8389484645) (lf 704529))) (node (node (node (lf 7379382255801213173892) (lf 119859653066816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6863008549520194945170) (lf 1531274456747122756) (lf 70927023808577)) (node (node (lf 819738705199775878) (lf 138554169589866) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916399648923) (lf 123709890977997) (lf 3424565)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 128108474425509) (lf 12483338298)) (node (lf 58827831861283) (lf 128106595147973) (lf 140203773485263) (lf 105563317338136))) (node (node (node (lf 1695879) (lf 138551887888456) (lf 1695879) (lf 1695879)) (lf 105015777091763) (lf 48934106603545) (lf 141304359002337)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 9298167940976811278492) (lf 3457353)) (node (lf 15235113123) (lf 9445602264933595480224) (lf 57731273269289) (lf 16644087928)) (node (lf 11879686315) (lf 129207314784459) (lf 1859795) (lf 11274993704))) (node (node (node (lf 10403111059) (lf 16107044950) (lf 10403111059) (lf 10403111059)) (lf 35737953542185) (lf 136903761928345) (lf 3162371)) (node (lf 1946378261) (lf 139101174472877) (lf 140202699612367) (lf 3440993)) (node (lf 125906229502117) (lf 55530505183301) (lf 1080992018976014504) (lf 1106022)) (node (lf 16040452267) (lf 14832771277) (lf 141303956054201) (lf 12080431156))))) (node (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 16040730831) (lf 136904768684216)) (node (node (lf 7748434236364146507923) (lf 125358956118106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953443865) (lf 51133398212635) (lf 3482023)) (node (lf 12684861595) (lf 9298023808194401697964) (lf 53332690018337) (lf 3391845)) (node (lf 1368103) (lf 117111478853827) (lf 131407411962027) (lf 17046757502))) (node (node (node (lf 1613957) (lf 116560715481146) (lf 1613957) (lf 1613957)) (lf 8855301943827497320592) (lf 8265082710607389065360) (lf 140203773386943)) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184537) (lf 68725987057755) (lf 3522841)) (node (lf 14966579355) (lf 140200686117023) (lf 9445746397715736690848) (lf 3416479)) (node (lf 128104984289447) (lf 56630151028807) (lf 1957999) (lf 15301640209))) (node (node (node (lf 9887797121271134814212) (lf 131954281152576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716973740197) (lf 121510599237829) (lf 70926889590881)) (node (node (lf 84628054252200188107210760) (lf 138555109113976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816351084699) (lf 121510733455517) (lf 3391803)) (node (lf 8265006124671624741008) (lf 96718788228421268019740704) (lf 1044961022799544484) (lf 704517)) (node (lf 129204227498147) (lf 8560262142083443769540) (lf 1144046262788145326) (lf 123155503644696))) (node (node (node (lf 139273) (lf 14227914836) (lf 139273) (lf 139273)) (lf 855785096552530070) (lf 53332287332377) (lf 141304358904001)) (node (lf 50031738707987) (lf 106115557187757) (lf 69825498701915) (lf 3391829)) (node (lf 29140078370853) (lf 13624713411) (lf 62129453998121) (lf 12080701492)) (node (lf 12684992677) (lf 1053955576194228418) (lf 991319) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 12214517814) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 16040714439) (lf 8389369917)) (node (node (lf 29139004497941) (lf 136354072559706) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974297) (lf 122610379350227) (lf 3178761)) (node (lf 14832378013) (lf 9298023808193998979228) (lf 106390194929471084095537184) (lf 3441009)) (node (lf 100616656707747) (lf 125908377182403) (lf 130857656139946) (lf 12080783412))) (node (node (node (lf 1237127) (lf 12483084346) (lf 1237127) (lf 1237127)) (lf 12148170915) (lf 14698586323) (lf 1153061708313116862)) (node (node (lf 30238650343447) (lf 15704342630) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 51133398294557) (lf 3408169)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 15772442819) (lf 3539325)) (node (lf 6789194545579406164104) (lf 113263121064070) (lf 62129856897103) (lf 16107044881))) (node (node (node (lf 918828892453732484) (lf 116561655005256) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447573) (lf 990910679573217428) (lf 70926889394241)) (node (lf 119309428007063) (lf 846779546229620890) (lf 139103322218701) (lf 3473729)) (node (lf 11476967587) (lf 106115691389105) (lf 13208364209916567142438) (lf 15301640197)) (node (lf 129205167055019) (lf 8560262142083443769480) (lf 141303419363561) (lf 138548666662936))) (node (node (node (lf 1450129) (lf 138552693194836) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 136904298930389) (lf 141304224751809)) (node (lf 102815008776339) (lf 103916399665309) (lf 69825364451415) (lf 3539285)) (node (lf 125905424130211) (lf 15235342531) (lf 136904835899593) (lf 13422878792)) (node (lf 91277957943850287122169894) (lf 5436448837) (lf 1040439) (lf 105565196386356)))) (node (node (node (node (lf 873787397950718084) (lf 12214648886) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783081) (lf 62128917192783) (lf 17181941948)) (node (node (lf 117108257235091) (lf 15033221216) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297257) (lf 122610245001371) (lf 3293453)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 123710025212065) (lf 3539313)) (node (lf 819747502366670982) (lf 125908377247941) (lf 7584178277) (lf 13422362641))) (node (node (node (lf 79791760605864921497911300) (lf 109964048269376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12282388627) (lf 14698569875) (lf 70927023841377)) (node (node (lf 100615985504407) (lf 17046683750) (lf 100615985504407) (lf 100615985504407)) (lf 105016045559987) (lf 53332555767837) (lf 3522863)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 6778560549) (lf 11275378728)) (node (lf 1400875) (lf 99135754527523827993837576) (lf 132507192090831) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 13422608456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846776247694688404) (lf 1777753) (lf 70926084087873)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 9298167940976811344076) (lf 3178821)) (node (lf 12013854883) (lf 141300197728433) (lf 57731273498665) (lf 15704563818)) (node (lf 1053944579064430763) (lf 58829979639883) (lf 1153054011731804336) (lf 105564391079976))) (node (node (node (lf 10134659219) (lf 15301640278) (lf 10134659219) (lf 10134659219)) (lf 35737953558569) (lf 136903762026649) (lf 141303956250817)) (node (lf 837756402579759250) (lf 106115557138605) (lf 123710025195679) (lf 3318163)) (node (lf 99517413531813) (lf 46734143692867) (lf 136905372803241) (lf 15033491552)) (node (lf 16040468655) (lf 13758980293) (lf 13872528070709319761976) (lf 119858847760436)))) (node (node (node (node (lf 565253) (lf 138550679928886) (lf 565253) (lf 565253)) (lf 132504104607917) (lf 114912858317001) (lf 2089087)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 990912328639266970) (lf 3490067)) (node (lf 12819112095) (lf 140200686117051) (lf 9445746397716005191888) (lf 3187075)) (node (lf 89464347826474012186542088) (lf 8412670172895966150788) (lf 8389533797) (lf 1187926))) (node (node (node (lf 7379454313395251101828) (lf 123158187999296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482805) (lf 1531274456747122708) (lf 70927023743073)) (node (node (lf 819742003801809030) (lf 139653681234026) (lf 819742003801809030) (lf 819742003801809030)) (lf 103916399583387) (lf 139103322218715) (lf 3473717)) (node (lf 106113677910169) (lf 1581121) (lf 125909316706469) (lf 12885426181)) (node (lf 10994736874783114616866) (lf 119311039013061) (lf 140203773485231) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 14227783764) (lf 1433759) (lf 1433759)) (lf 105015777091751) (lf 53332287348809) (lf 141304359002305)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 9298167940976408625308) (lf 3490121)) (node (lf 8338730055520019054755) (lf 9445602264933327044768) (lf 62129454227529) (lf 16912523388)) (node (lf 11611234469) (lf 120410416439491) (lf 1859763) (lf 123156577386536))) (node (node (node (lf 12013723795) (lf 16643981398) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 1008925627771322520) (lf 3195139)) (node (lf 2214830101) (lf 139101174472861) (lf 140202699612319) (lf 3473761)) (node (lf 6641602578041397330052) (lf 55531042054213) (lf 1117020815994978472) (lf 15704580202)) (node (lf 12819226791) (lf 14832738501) (lf 136904835801273) (lf 128654940913716))))) (node (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 14966972619) (lf 1153058409375531192)) (node (node (lf 1220629) (lf 14630568026) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 1558297154291458122) (lf 3514795)) (node (lf 14832345243) (lf 9298023808194401697948) (lf 53332689952801) (lf 3457381)) (node (lf 56627600613411) (lf 125907571876035) (lf 131407411765419) (lf 10200743953))) (node (node (node (lf 73735) (lf 12482953274) (lf 73735) (lf 73735)) (lf 8855301943827497287824) (lf 8855378520966094717072) (lf 140754603065566)) (node (node (lf 7822230220957885309060) (lf 136354743648356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614182553) (lf 53332555816989) (lf 3162395)) (node (lf 12819095703) (lf 105015911309487) (lf 15772459235) (lf 3441021)) (node (lf 101716705222821) (lf 56630687899719) (lf 62129856929895) (lf 835601))) (node (node (node (lf 1417373) (lf 136352327729216) (lf 1417373) (lf 1417373)) (lf 103915996995733) (lf 119311307415701) (lf 70926889590849)) (node (node (lf 84628054252200188107194376) (lf 139654620758136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844221098) (lf 139103053766861) (lf 3522875)) (node (lf 8265006124671490523280) (lf 96718788228420168508112928) (lf 125909249589412) (lf 1089622)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 1144045712696787118) (lf 10201382936))) (node (node (node (lf 663569) (lf 128657088397396) (lf 663569) (lf 663569)) (lf 828762948696850582) (lf 48933972287513) (lf 141304358772929)) (node (lf 10404224882845128286226) (lf 106115557187741) (lf 53332690034719) (lf 3424597)) (node (lf 55528894308389) (lf 14161584323) (lf 136905372803301) (lf 12214919222)) (node (lf 846773498580123812) (lf 1679437) (lf 991287) (lf 138549740404776)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 16040845519) (lf 1711438235534327868)) (node (node (lf 46731190542357) (lf 138553095848026) (lf 46731190542357) (lf 46731190542357)) (lf 136901614297269) (lf 122610379350219) (lf 3227913)) (node (lf 12684861589) (lf 1564735) (lf 106390194929471083827036192) (lf 3457393)) (node (lf 100617059377319) (lf 117111747322053) (lf 130857655943338) (lf 12214255633))) (node (node (node (lf 1368199) (lf 128655343566906) (lf 1368199) (lf 1368199)) (lf 12148170899) (lf 14295916739) (lf 140203706269886)) (node (node (lf 47830836387863) (lf 16107044966) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881812010) (lf 68725718605901) (lf 3424553)) (node (lf 1318945) (lf 140200551866527) (lf 15772442787) (lf 3383707)) (node (lf 8560118005452542083208) (lf 113263053914246) (lf 62129856897071) (lf 16643981329))) (node (node (node (lf 253969) (lf 13422477384) (lf 253969) (lf 253969)) (lf 846777897163571364) (lf 972894631594852500) (lf 70926621089889)) (node (lf 119307817394325) (lf 855786745484361882) (lf 139103322218653) (lf 3506497)) (node (lf 12013838499) (lf 106115691389089) (lf 1908841) (lf 15301910628)) (node (lf 129205167022243) (lf 8560262142083443753096) (lf 132507192074449) (lf 98967321215016))) (node (node (node (lf 1712273) (lf 139652204838996) (lf 1712273) (lf 1712273)) (lf 35737953558581) (lf 123709622493337) (lf 141304224686273)) (node (lf 120407194820755) (lf 139100906021045) (lf 52232909938719) (lf 3359067)) (node (lf 99517413499043) (lf 14161633475) (lf 136904835899561) (lf 14228185172)) (node (lf 11879702699) (lf 6241755205) (lf 843863) (lf 109963242962996)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 132503030849705) (lf 62128917192781) (lf 140754468700348)) (node (node (lf 117110136283283) (lf 128657893703776) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297241) (lf 999920078253867210) (lf 3162383)) (node (lf 86441664369572614550798358) (lf 35738356211759) (lf 141302345490649) (lf 3252619)) (node (lf 819750800968704134) (lf 7822338331541218279556) (lf 8389533803) (lf 14227767313))) (node (node (node (lf 110512261243017) (lf 116561118134336) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 981901281160872082) (lf 70927023841345)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (lf 105016045559963) (lf 68725718556749) (lf 3375413)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 1603338648727093284) (lf 12080685108)) (node (lf 58827831877675) (lf 99135754527527676485877768) (lf 140203907735759) (lf 100065759117336))) (node (node (node (lf 1302663) (lf 128656283091016) (lf 1302663) (lf 1302663)) (lf 846777897163456660) (lf 53332287348821) (lf 141304359002361)) (node (lf 7969714099905612644488) (lf 33539064504365) (lf 8265136760400524181660) (lf 3408201)) (node (lf 15235080355) (lf 9445602264933595545776) (lf 62129454243913) (lf 16107044869)) (node (lf 1053944579064422562) (lf 12175328513094859710530) (lf 1153054011731607728) (lf 109962437656616))) (node (node (node (lf 10403094675) (lf 835670) (lf 10403094675) (lf 10403094675)) (lf 35737953558553) (lf 136904298930377) (lf 141303956119745)) (node (lf 981871590655615122) (lf 106115557138589) (lf 140202833862863) (lf 3375457)) (node (lf 125905692598437) (lf 55530236715075) (lf 136904835670185) (lf 15301927012)) (node (lf 11745452199) (lf 14832738507) (lf 141303956185305) (lf 123157382692916)))) (node (node (node (node (lf 1122437) (lf 139650191573046) (lf 1122437) (lf 1122437)) (lf 132504104607913) (lf 123709085573321) (lf 141304358887647)) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280857) (lf 999919527894007962) (lf 3227927)) (node (lf 14966595743) (lf 106115691372719) (lf 8302034753247350751392) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 8412670172896167501956) (lf 7584129101) (lf 14630469649))) (node (node (node (lf 237585) (lf 125357211287616) (lf 237585) (lf 237585)) (lf 1387141674337476644) (lf 1531272257522401300) (lf 70927023743041)) (node (node (lf 819742003734659206) (lf 136355548954736) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015911276715) (lf 123709890977949) (lf 3506485)) (node (lf 7084274890716363292816) (lf 96718788228421268288241712) (lf 128108474179749) (lf 12885991488)) (node (lf 102816082665643) (lf 128107132035269) (lf 1144046262788374734) (lf 116558433779736))) (node (node (node (lf 1695903) (lf 119860995244116) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 53332287348761) (lf 141304358969585)) (node (lf 1269787) (lf 35738221977629) (lf 1826911) (lf 3162443)) (node (lf 1351717) (lf 9445602263833815416992) (lf 62129454227497) (lf 17046741118)) (node (lf 12684992683) (lf 129207314800843) (lf 1728691) (lf 125355600674856))) (node (node (node (lf 14161207443) (lf 16912449622) (lf 14161207443) (lf 14161207443)) (lf 66524816023605) (lf 1117015867454455960) (lf 3219847)) (node (lf 6241361941) (lf 139100905971885) (lf 1008928926708908190) (lf 3490145)) (node (lf 8412490009117514285188) (lf 97926681079912863791333380) (lf 1925227) (lf 16107233392)) (node (lf 16040452263) (lf 14027448523) (lf 140754200363224) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64e0178192873b00941ce4399804a0e620c1c025073d008e011818282ff008c0bf4181804606020bec02302f9274e1fa89d2860f00941834a23827609f41a04a2180960c3250fc3df092d179e1ef859085230a4418c880b063a179a50ec3df0b1521be2ea84050bb11e661ef84108e37282c4344037806e037237ac2a314011aee11f86978e361aea34ac10106b1179e2f6886e85230a4440587990bcd015634b805481ff03fc1204045808a1bd434a4711894a217a28dc51b0bb11c3e38787110df9284e4fe88628db31c6c36c83b68f330a8c509879910d2286e2ba86008f330a8c5098a0110c60ba43cc4a138cc6284a50cc56f0c09285e2cb886c929325241634a158aee11ec303415582aa054c163486b83ba0b1a2f3c5e710d5284e43782910bda202a508c3910a91283e0e782c6941b03c40964a038b2a219a500c56f0c011e662ce886c85231dbc3cc82910e6608c41318865140221ac0c78a030bd221ba505c59710cd28260d2835c940f17bc42e4a038cc6280a502c86913fe21b2501c6290c56103c09480629403178c432470b8e461c2a4cdc1f70b19020e041899a93ff167443149fd8b3a21a24fdc9fb0bda17cc44049fb901a17ac40f4805900a17cc41349f98bca179c40649f7916a27d62f5887693e707ec0e949f189a6134402644cf899a133c02649ef8092012c18149ed8cbe17fa4f5c457087527a6129824f021e028a4f3c82f05aa210a4f2c64d1375278e2ba898a93c305b42a149df8ff617c43f449dd93ba21924edc9db10a927762f8880a93b717c44044945805e25124ecc5b9065a18a24ebc463131d27562b385488e3b07cc2eb46978e3a1a5a4e9c36507c91c1e21d87070a6d2746195826a8aa315441be83b3122e10ea4e7c6570c4d27360e785908dcf1c6c37349cb87c2162a4e4c2310bc1271e38d86d8938b162416749c3810203d24e0c2290bc126fe11d85e08d9b26dc366499388ba264a4dec30f04c526ee170860e9373172c4dbc7110e1d26d61d38419076526ce11785e0923310f4375c6eb1232090221bc00f002610da34dc69b00a926c62fe835c935f19744b346ff8e021bfa4d6c5df07c2127c162867a93570a4c1ae49a985b6183a4d3c5c50b15269611582c89347027406e49a18a1a183c4cfc7230df12676187862892b3256411f499b8f5217824ccc465132f04ec286499588c6264e20c85088e131c6c384499182ce08fc48788fc8f53003c0088530833f083c0cf479d8f521e724c7c37d0875263614a826693170a743004989897a185a4a5c13b1295261e1f2849e930b196430a46d18cb2184a344c6890da1260e1478229049d1ea62f787a8930319a4309497f8cae184a4bec4c30c251a4e349805492f702341204979812210fa348c69100891a0e30787270d061aec1204977812210f24bac09104811b7e38e86de860f0d941fa839c860b0c1c023830492e710b424c491f8cde0bf630a892d05fa247a4b8c971099a184a4b8c6130c2a133c48f496f91ee0f8a4b6c3fd072d25a6427847710e51f7e1fe839c8abf25a43ef87d70abe214a3efc5650aba1f7a4b4c96911490bee309861505f623724b5c2810066031a4b4c8590ac21f922a9c55310aa15843f045538aa615543eb48dd899223724b3c3210c5525961c3854492c714ac2a146db8e221b6a4b0c38d0a81257e0b9854292bb0794026495b853e18024acc2d10c29255e2d988f092ab0a7c3014953841e06824a8c5270bc1253e29385428997132c309494d85b60ac24a5c4190a1d25262ee858c8dcb1b9439286f892730a3c30246af8e361aba494c74d0c1d235e02683950a8d1d5e19089288e9b235c35d473d91ae1b9a399c31912711c16118832b0591006e00e801b002e180c2ff82950526153c2b9856d0e661cf43ab874d041e068429b87050d59251e16d890c928b07f40314943851e180a4a0c6b90d9124fe14c86028d731c9435c47058e4a1c12351c7010d4524f62b985fe8d4f1c7435347198e321c6c36549138aee244a49dc2ef059124e61188264926f0e54026493584520a3c13246b185aa183a342c6850d6124ce32d861292630f7c24f42e985d21852497c29104d124b626886128e471c94391492b85321802494c22905120992493c32104d124961778614924705e42a149218cda1852360c6890d81247e17d804c8d0f1a1c375491d8cda180a48dc43f0e0f1c1c38886e892331c0435f49178dae245639286e492270a7430249118a6e243e46f86bc921b1294307490b8cda1b0e14986008d171a2c36142438036006412149098526180a36ec6870db9241e23885fe920b08a41478266920719cc2ff490185b608fa47fc3fd009923f61be853691f7044c26d83f70b2123e633084790c0523de1fb861291e71b7c38e86d4881b103447948f5839e164a479c20100c523c632f862691df169c44a48ed8bbe0aec24c48eb837e0b2a474c52b0bc1239e2db86590c4d23962ca889291c7044c16448e181e6126246fc6850e0d1a0634086e508792376263804c8d33195c31546938d3219fe022867f0d2519ee29683e10b21000600080450cf61c74348471f87be13ec24b467d8002015433e871f0d31236e34c805491b3167444c48d78d061c9a46ac36906ca162a469c15f0a8d23461c68546919f05ac12948cd87261502465c09d089d) (ReplayFast.packedGroup 6 0x50c08c8acf09312b4e336861295a3101c24e4acf823e050a566c65513252b2e14f8ac9813a0942563c573079d2b161b58401075d2b0e17f8301009923fe30a861305fe0c0447f495d8c2a184c2a1811312b92b0622d80910dd610fa1b1c363075d2afe16481df059d2af619582c68f471e8c00580090ddd2aee147826295730b6c2558918956f022412046bb85c209f435d4a6b8cea29aa49bc44d089e044c49b4ab580160034016490f88da24222aac90f0aa92ace10e85d69563165c45c4aaf935210ae215872c92eb09f44ba4aad87760d8c1cc44a98b2a21e2245c48b090e039407084a9000129f61198a7c9557149c4664aa9850a04ec1a24aa786ca2a961fa8398954729ec2284a6d94da26a2550c0df093d2a7e21684c308992a7623d8734953716744494a998a86151c2b683968e9b1d344d44a97850225d254ac4a5133f26a44cf8508952716744504a5f84fa297a548c0b704c92a3e11a82330e2d1bde33786f6945b0b4c5164a8d8f021272533c47114cd29fe53f84969517151c0be8590951310d411a85e09503129c5404a8785a6288a542c233150714bc2f04a8181c212221dac033076929fe092849c94fb06441314a7b820601dc01042d98d3a1b2207fc2d901fd25ee16c897a94f30abc0da858c8827104c1d183b694ef0fcc1134a7585aa04ec1a0478d8f1a0024006800b0d551c4625987108aab155429b4a73801600f2538c6bd0db60eca537c00b0da529b639586ff0a1929ae2b386c294d311d43e04a678726112a16bc23f05ae05840004a65871a112a531c08f018d298609d87b494bf0b4c52a4a5988f6296252ec233046a1b1a52dc0df093129662b685fe94af159c3004a558122288c4a0824094a714bc0e2858c94a30b4c0998340949f024c1204a4d801a00240174a4b8a4e151a1dcc0330771292620389d2948f0dcc4694a458dce10ea47ec56111f9290e20c84690a1129062328976947f1e9c3bc8692947b0dcc2a042d785ae28ee0b2823e9473083c398496f92de27c43094a37906a0a4c4044a35916e106442b496f8a4e18540f281df0a8e16342c8838d081225ba519c6e5087528c629386130c2a15041fe8a2f8226135a428ca2f10c211644284a2f88ae11744264a2d841e09ec19f4a2b8ada2152304c2a50c1128a6217838d06e1289e23a8a25852e180a4e5c47513952856449887509c222124e5c2a50c0526462ca88c0912317ac43a47f5852e18023a0c23303250a1e250861285071fd427087f284ff0a0c143827f0f9d0a0e3ea82830fd913b6169874089cb2244272888309da21ca272c4e509d221c2448c89f1102138444849718382163a4b6c0630b361b1249dc09f05ee094247ac11f028123be0fd81ff02b922ae0e7858c9113101c2c547df8b2e1f2a205c40b075d1e1644b84a511111e0e2f685e910291e0609280f48eff22f42cd88aa8ed31da445b859b11491df602e85c48ef7017428047778a5e08b42f0477580b6015c2804773885e14b42f0476f825202e23b6c129017d01a64778896807701a401d476b8ed61f4413b87b28ed70a1413a87b68ed3165c2ce88a28ecf149c4e547658b3a224c25288848ec714b429780148ec31d7c26d844a8ebf113c088844a8ebb08bc21885e08e9f003c117874e8eb716743fc4759847600b401782688eab012407a417d829a05f23a9c48f0b151d3e04b874b84a609440f2817e8e8710b41f083db091e0e64225474184f6059c11f473f862209d419f473b901208cc11a86b48e730f841b8473788e21cd62b686048e6304ec142834682fb07740be46718ce225c200ac75900291cbe3a387668e4b1d0c3b247178e7e1d8a380c7390ec11bc63ae872e8ddf1d2c39246d38eb61c5a363c75f0e011b163aa86f08d6b1d0437746ab8e6e1b4a354c7310d8d01963a986c480c71d3c35a403d8e6a1aaa015c73b0d51007e00f802a8077007c01e4039803e00e2013c01f0075005e0328027002d003600680628017002c03140098012018a00ac77f00291d9e3b980148ecb1dbc00a47638ed600523b0c76700291cbe3c180148e4b1dd400a47178f020052380c78500291bc63be80148ddf1db400a46d38eca0052363c76100291b163bd80148d6b1ddc00a46ab8ec60052354c7690029016602c801480af015c00a403180620052017c02f002900ae015801480b7016c00a402d805a005234fc7170d3d1a3e38b868e8d4b1c94378469d8e4a1b12337c72f0ddd07b636981ec822f1b4c08b442b8da61b1a214c6d30d4901ce380807283db1ad40f641178d56045a213c6a9022d01ce34e8072884b14bc47a441b8ac22642041c08101050e0633782fa86ff0a9c50a40b1845624ea014c0290161007600e837e80cf00741c0403580ce106a00bc01700690ba633682e8804b00944b6440d804a1f7a1d7c031075d0eae01883aa875b00c41d6439b804a0e6a01ec02b007901be037842a844f01bc212422380de10a2050c06f084d008601080a08147008405140a580420292036c06d044508860368220827f01b4113406b80d604fa0a2c06b028900e60158038828f01ac0a3403b805600ea0a0c06b02810e7e018840c817300b405c40bd805a02f205dc02d0175065e0178196817f00b405f4397804a0e5a053c021014d08960368224828701ac0a14195805e06520ccc02f0331)) (q (ReplayFast.packedGroup 6 0x133e3ce84ce923f1e7448f42fb8f3a0bea338c79d0ce10e063ce838091bb1e7446e40398f3a00e2013c79d004d0e7e3ce839e809b1e740264c098f3a1314260804c980f0274085810d1592177c2264c058bc622ca011c1e50045300e13e8ab694df1e740068a6e8a4318a45d4826a8143148429283fb01410bae3ce82ea980307945ffc113061129ce3ce800d14e52ff62cb88ac97f7041c5e4464397f6190c322889897f7226c32488be97f3190c323884497ef130424e4bf58b22162c0fd81d097e71e740058009001a00aa5f7c58b17de163a5f8c5b30b16163c3148bef8a5e07e40e84bed8f3a131c561861497d70444128490f854619d44874be9802202e25e4c12117912f9e19983310f192f962ca87f897c7165c3fe4ac78b6e189a0d5cac70f3a06ac01c4bdd97ba1fca5f0c0a10a392f7e149826297bb17bc3fd4bdb87ee0f925ecc45709c214225ebc84517ab167441f4bd39056059c3e947d184de09ec3e84bd1824e0cd25e7c49f092e041c07a4bcd808e13725e5c8310b3a20aa5e4c07b01e92ad63ce800915692d0e43285c18ff6170444a48838ffe2d0c3fd47118e2221842558882978f072416343ff87fe0fcc1114bc5860e127c24b810707fa1372003c465000d2f0e0c782628187024413e80c29783043c1864bbf852a0b3c0a98192977b07e42c64bbb82522ea25dcc33117692ede2dd8626976b16f43144bb38402170a5d8c79d0016003400486f0975f197c5d54bad90ea2eae2ce887a975307fc526c79d149926464c888a88b831f1c57e88408b7f1e74081804c89b316fc03085c089ab135402484d894eb193453a4a3f8ea228fa5c5c64b17150b7613d82dc882711742094889881e22224e6c52f13992af61188abc945314a45144aeb82b22baa599c14d16652e9e4568ba58b2e22ba5d1c3cb08020f3a5d0c59d115d2e7e3ce800b001200340324b9d8f3a002c004800d0e2d26464c888ba923701ec48d49458f3a2512526c00b14992e6e46485eb10fd2e6614b8a9c972f0a241908262972b003c0b989e897270b84137823e972308dc2f041a180660a140d04b8f86de0f8a5c6c2310656098a5b5c22913d22dac0078b1485af12dc1ba82d697170b5439f4b858ade2e125c4c09d170f0a6c1294b8588ea2e0e15386048c1319d430449cb8cc6272a5c0c14d02fd2dfe0c6826296fb0c743144b7b801e052c4f445618ac200cc142813b041e106428786fb0d5e271c0d0853507712b1e563836307992bf613e8afc957708a455d4b79829605fa5bbc5c50b1912de25b837908752dd614b8604841b0824106474184ca1d041344b7388661782470c43511c1254e019828512a52c264dd873d16112dc61f0849696df083c1a34b6d85de18625b5c25300ea27a21b6c36d075d2da607982cc96cf0da41ce4b6581e612725b1c36907312d8603f807d0bc12d7e06e80db00ea02fa5aec09d08992d6e2ba8b59852a1802552c8d515492c561338b1504c90bb6115824f05d70bac176804c96af08dc11c870096ab0cb42de862e92ef116c4bb4b538a56151a5a8c43508661c025a7c613099e0bc430a4b4d902e165c40c4b4b864a18aa3c8c79100160024006870095a310b456889728273115c04981390dca10f25a4c07f0edd1e263c4800b001a00243544139827212d42864b478bbe098c133812701712b161e78ac507952d162f787f29687169c3fe4b4190f6209c43988390caa28b259fc5f3167b17c443b48ff87820092106c20d0d25000e00188fe9587000c5614ab580062ad217ec00305f92576001895c926f000c49b4a4d8006293246bc00311ad25be001896e80b3000c02c477580061dd202bc00300ad00b6001802c8eb3000c3ac405b8006016a017c003005d00c6001803093e3000c4f844cf8006133a4f4c00313d1247e001891e85f7000c17d438180060e0246ec00311b90136001804c9677044c08382ca96730fd41f14aeb83be2baa59bc1e304492cd608280f495b72b6c39741d783ae079a599c1dd03a12cc6084835a965f04340a04b2d84a2095414e817e8ce3000c3384af98ae62be247ec09111f92cae13d841a921f15d430346778cee243a3a6c74d12012ca632c86289237048405c48fd86fa246c47e411781c60c5408b4b2788462b1a4cdc19303fe266a1bbc3770a6d030e09d80c2964b11f43014b2388da19843014b218cb218aa58fc6630c012c76259843a9637125c207858a963316ec27d862e8b9b18bc2e6862a962f1a243764b1583fa064a589c1ff03252c4639186c8961f19941908628961b0dd40004b0b8956183a584c4ab08792c1e1078a3b8832172a16ec2dd14752c1632b8614960707341674b018d921c8c4dd4a4f839a0cb416742df85be293a57fc11b017d2bf617080910966119448c46eb8122116c375897695f7180c2ff856f05512be623b85fe95ef19d42b9860691fb059c47e4af583ee074a579c42d08a12bc62cb801495df024455c406d83ea01b2528c31514a1264e270899295db196c3134aeb85720742574c4f30c552b9e2708acc8da71b4c2f1806495cb13dc4734ae38cee24fa36ec6dd0d9d2b862f8806495bf0a9c301473f841e1cfa56ec0dd01b2046c0a1474788ae001e09d89770dca1432002c31d0cc618aa001c747000e00140018adb8bde019256cc57515af167400a4ad58bbe) (q (ReplayFast.packedGroup 6 0x7f60cb801318fa32d4295853f196e07f400580f10256126c4e983db039e0e5c2c685690b8907f611b81fd0392057265bc32d065e002a65acc7d032e0c1c65b8cb48c6718cc64b4cb7825632ca65ac49b01e232ce0058c9d865a32aa648cc9d115d31f6009800f18fa176c29c839d060e0124546849698fb065c63e8c910ada09725dec201177932460cb8c7d077e004c1ce8307180a012400582010b16324465548a78bc6229a648c00f01ea126c00581f30402188c2eb8613132131f6009839b072e14ac29f804907ea2ac65588c058256048c24d4ab1801e002c4a280f503f212742ef815c942f0ccc198800a888711341ecc10301e9065e0cb8caa85ef159c6574197832e10b417b806100be003c27d871f092e2b441ec840901ea040c0828619088627e61e0844c888710b400983990a56113422189f90bee189a4fcc5e10466190e3218c0513f22ac23e6c8270bde20b2321c9f9117d110e29585e10466189c3328334832f004c221852b0a7e065c1ec851f95320972235c597108510463f0882d108228b43fd427f90ce285c43440db81b2036c08480a484c3225441688410ff62a1c3e3425d8bc631f443e41d5906221143ff889914be1f2a0cbccab088614fc29582f700c2017c009800f061e13ec5f2849701ea177c024804702060414080861915320e5c12a83c107860eec1df85710ad2147c20886430b7607540ae819704c2097419080db19222314460889d0fce21243e6827f08d5324638c8c7d8bc617bc45848b99922218a221c2f700c2017c183800f00260e7402480f517ca0cdc02588b90936103c5f7844317352f9627d849a91730c1c5f242f7846e31f421688e905ee004c45c857307320fd45f2cbe5195522e663e8ad1056e32cc20389cd18fe22e2659cc7d15a20adc63f842d092e0f7c45cc6191965229e45c88a70b36231263ec2f7002631f42b98567073531f617b8cb5195e15a427d85b718f932d617b8013060e2f946574cb399361dfe3bf88c897cb13ec2db8be4996313ec657cc9b0ad532b6461887b09d2226217bc2f71957326c650cca1110132a643d8ca78bde22ba652c87f0bde22ca3efc7df0f91328e45783a710b132862f788b4993f065c0ae4c9d8b2a22b264dc5e913ed326664c88c30c6a226264cc6330c92227a64bc8c30c6e211264ac42d0bc12e6e5cd87190bde27da649c87d09d2226a648c4b31125323e4318867191b16544344c7b90ea3056254887a85ef08dc0308013065613ec63f82f70a5615b429f856f0bc2065c216815d072e0b0c1fa849a85ef13ec63f831d046e3054568842d05860adc07584970bc20f64204815116c6189c2bb82f6982b13ec60a8c7a9917192c324883c9913322464587bf08be2182645c45708b61f12644c87310ba11943e04c87967e321640685ef1029305664183d91829320e24d82b70c31207640e85f310fd32065f187fe98ff0cac63c4c05980a231263ec013072e0fd41fc83ab082131ee183864f939a2642321c64311822314327889c98f3178c40d85f310f92f9624b842d073a0e6c1fc83bb082126463b489908ffb1ffc5f287fc94df178c5374c778b3a018a56bcad700c531d60938121059d0c2e024804b061531ce06e8a19007506760b3827b03392dc62198b70988f002c6234c7185fe1852637c42d15a2274c24e456b8bc6231a0f7c5d70ba607bc0ed856b044131b60e2859098d717741294c6982ea095a633c597102d305e60b887898cb12ac4dd4c63905e31862cb883098bf00bc1354c5d8466015a62dc4a314812ca62dc8b2898b314a42a04c578b2e22ca62ac14106b9314e198833300191d7e227875f0041032622880c90895314627b8aec989f12a443a4b0d94be1f1a55cc87b182621d2245c09110422ae4424437586ea122a1bcc379161931265318c48989b1bfc2874c4b8a26184a624c12b081e0804623c009001a1b1a531c40f025608040054135826a298a622c5970fc5310e2cd88a098830f845fa45f595e21b122b1c00d0012002c397402980e200a2235c46b0ac617d45544a5b8942296a61fc2d514ea1b24391890c987b16f45fe42258b3a22ca0f0c1b1035e07841124c3b84520a2c5e145e593d2028c023817e8bc7178c2f2887698731c6443f4c3782e6094a38ccc1d10f117d638c85f4986b0cac3174c33914230c62f78874985f276431485b715690bde030804d05ee174609f81e685ef17440f342f585ee0bd40264c2d8932125c07583db009930ae219843500c925564ad895508f615ea4a0c33f128208fa614c297052a00e2613c57708e20a543024c2588e215cc4f649478c9a251a611c2d105a61c144164c218c2a184c2688ac2983f128c1be8a3317b130762cb887a9837077c0ea4aa98caa2aa260cc66d05f92aa61078aa8899719ac2654c178b3621d246bc59d10e9072e0e5800a888718641a586128603110c17f830111ad110e2ef825508861862173c59710f10b9617382e50099305630c869385e60bc402643d387a61a4a46bc5db11ad304e2ce887e9823185417889f0981f166c43c4c0d8632098a605c0f7009a048c178879d83860b1a176c79d05d92d3e3ce8b4e80071e740014ac38f3a2b0a17ec79d05f925763ce895c926f1e7449b48d78f3a235a4b7c79d12dd002e3ce800a80131e74004400d8f3a00324f8c79d13e1) (ReplayFast.packedGroup 6 0x2ef42fa838d085a206c50f89f919d6016c66385670b8a2fbc2c64a1f885a27e4312858d057e17824fcc42d12e60b044a845f58d8e2a942fa856d195d17d62fa812b072e0aac3638539177a2a941a589f9081e287c66345f5954a0aac36385390a7e0e5c5b885f507b62a646574bef857e25423aac2eb04a91b1e602875510360e5c3638bef19d60aac0cb8c49070a17ae2f5872e9893206c55389f9081e338c6244c058eaa206c1cb86c717de33ac15581970656189427d879111aa2b825f7cc9d072d1b1e1cb82ab032e2dc4470872f154a17ae2f586c6954b0e5c537c32b190d1d561cb82ab032e0c1c6028b650bea1d544fc8625081e00341cd805b14de15cc2e249f98b16163c2ed82c309391d5610088d500b117d624b849b0bb60b0c2c84397872e206c15585f50a722ef40cb838d0eaa222400489f88eab10b45de8754943f159c2e247558eaa125c1ef89f9954a1cba1cbc2ab0bea14e45de8197072e04ac444800d071615b40958cc6872f0aac2fa8539177a065c5b8838b0ada0e5c3698755886a287c00443978246015c21a849887170d2c1c583968beb2fbc0cb82ab0bea206c2168c7f198a00440048ad1081e0f644fc8754998b2fbc0cb82ab0bea206c662842d19de0e1402d8ce30d8d33be553849d01ea01240238ce996c62fd2662cbef032e0aac2fa881b085a1c7c64bc563154b17bc5cf4755954a1d541cc4c7f885a125c24c8aa707b227e25f7ccab0662321a2fac307180a0c6c2fa8cc3092e22242078b670eab012c5f745f5860e1d54006849d073a176c1c5c04b17e90c6e100897117dd0aae0cb831b055617d430c82b705e20bcc637804d07220e2c67445f586360aac29c85f5085a31bc54fc2c10bc117d60cb831b0a7e0aac64b8a9f0a7231fc2b3856d06962d942fa89fb046217842198cd48beb2d94662800d0bea2ec263fcc7f055533b64708517092d325e03081f903e632644e98b65093a016415b80eb0716325a63fcc7f195d33ae004840716c933a61a58adb16cb10d45b24cd790ae1f8c456887919ae1f22673c60f09661c6a155c2ab1955338e2f48b9e86970fd41b2839685570aac18d819706460c8454f853919c60d2a672cb3d1019338e6618cdf16a10d2e54f834b09f633863c88cdf8be6158a64bc1e700990aae1558caa8c67325c319864b1095335e1d383b485572a7c18d8539032e0c3c155838d085a31bc06f83d90696188c27d84f312fa178404080f500b21c5c378801f005a00ac3778101066a0b5432689c104b60ac45f380d50d3a1e243648a2285570c6c29f8539032e0aac31184fb0c26274c12e856719ae178424e80810f02012454c8c53169b2d346524cdd90ba336e2f7886499b3210c2cb8844969b2cfc5a64cd7886610d466ac5f50de132fe41c8c958bde210254fc05f13a63012453c2d30561097e06b825f01b90aae0cb82ab114e10cc21a8c9900ae0cd2453c499092e048c4e9856980c20cd2155c31b0a7e14e40cb83330696177c2198435005e007c016851704ce126c1ec80f5009204140808397153209541e0857101ae0aaa1a5c5e10932125c04085168637065c453842d10360d2c63780f3056e0b0430c8517092e2a7c18d831d19aa15a254fc8a7085a0d2c0cb8c6f01e6145c24b82b70c320b0440d8a9f197e0ce402c8369192932fe1968cc5197d2a7e193832b153e33562788cbf801a32fa54fc42d0ad317841b487748a2f274c1b2805a8697229c40d842d0ad21864637861307b20d2c54f83c1154e125c3118517066e01842804cd38452094a5e9cbd30fd5334633a89088ad315a46554ccf988622b2660c07b017115a6453819718de048c2b484fb0c4a188c2798ad31982322e0f985d71321320e64588450c9a2262569c3bf07f2089a2b4c8a718de048c1ec842d092e0fd41b28568914f065c18388a715a6320c309862319a219ac30c82b7199e10cc24e4cd1914e0c1c5698c830c26188c6574ccf860e333421a8774999b127407987749997118c4394cc9805a2c525f2cad70de12b4e0cb8ad317ca32aa663c00914dd32ce4b686f097cb0c1c6028cc519812b4e64e88a7860e30140cb88a717ca32cc19b8ad3195d32ce1838c05198a1d54659849a97cb0c1c6028cab060e33143aa8be4998b13ec24b8cc3886610d402d4be597ca33060068009197f25b45d84cbd8b36018a3aac00d00121d541ce4cbb912a32e62f78872914f0c1c0cb8c99093a229c02e8083166a1862659c6230c25229e183819719321274453899087b301dc1ec4ab19182212432a889c914f01745588573114d3266219843500b131f664c88c9118218f444e4ab18736060c008875488870efc1fc818283fb01240258308832f110c0cb81fd103632ca4a2c8c9118218fc424456b907e0b843fc4443832e07f440d800b03e607e41008945085a0c3c63e852b0a7e0e4c1ca858d02ba110c4e9822d046631bc24b8ab101be041408086190ad6159c23a85f70bfa11b41af8ca505b2322c3214cb58bde21fa16cc9df0c860b642f88c6685b320b413082d91299190e40c85f310f515ae4a2800b03f214ac0ae8201046616342b581f30402188c27982270bae190a40dc12b024625ca221c42d001e110c637456b8ad6178c2f6881a98fb31f42978bbc98fb01740fe842d0026003c63780f507b201242b4c9f90731)))) (q (q (ReplayFast.packedGroup 6 0x1efc3ec8a39106d0ac643087f712f21f120f5c84116de1f820dec2b3056207ac0de4cff8fb621ec5b7883899fb10641d38b1d122e0eca67dc2e110411a56082869496a32e7c13585f116a132662ef88ef19312cc60878b3099f321cc259885c87170d2c1c58971001533de4e98c6d09f618b267ac84506222062677ccef101533ce03a802c99df0c4441b4a039406218a671c4b3112925c62c581fb0b2105a62de897082bb05a40ae4cc58b7a07042c640ef81de015a62ec23518b9322e0058ad698ff18bc6368496918b08541ab40bd817a31bc462844c98db10244e94c4985b60aca607c52f039616325f7c52f18d92bfe2f68790954b125c462849c94bb0994131802d03222ad2462c12507b1068e2be828b198e068c134474f981e21fa2d8c0dd0e9e2bfc06c45ab90562f4c29b45a9954e0e641fe8496869b08642eb42c3801203d205ec49718fe017c4e9407d80fa02f4219836506d20b0c44489c914ba27ea15ac2b50b5616a445642b5915e16c445b419789be127a05ec2b500fa065c1fe8a9f154a231429c853f0ade2a642168c09017a0d32462caa5032e0ff415a8a9f00fa2ab41ce8399098630241df8cab065a0cbc3b188c4954b065c1fe82b5153e01f455285390a7e15bc54c842d181202f45cdc9c913f502f6196831d027e02f2552c19707fa0ad454f8aa507392a7e2b38573073129762198a9f14b92b3e24f810709b92a96261899085870da41b284330b222ef446a82c3093e04ac6454a9f865a13ec0064a5d953e127a4a2c1c70b2102f605e85e0918b0aac6624339867222260958aa4900b14e42f047998bba14bc67746458c8a2274462865310911d8e27d85bb0f31191e031859d0ec5191632288470c9a226a322c6450c8e20f23aac22b0ea90ad615a8cae869b2ef40e3858d0b220f7c2e242bf8586127a15aca6f00f902f615f82b503cd01f60cb83fd017a14e429f807d177a0d344448805153227ec21685e119362972444c349111204ac00648ff888a23fa402c34d195d18f600f81ac869b01f405e8539177a14fc0cb83fd094218f41a4825d0ace15bc2b68a99007610b425c84c5089211142618c090bc225141a68805064a0aac1a84805861e0cd45e88305027e04740f380d7036a2bec31889df100a20746788cf2869b0d3419a89f98cc624fa4a2c30f06660c844e08c49046608d45478bf3176233c464186ab002a00f4516863f9622183a31ec48f0c4a162a1a8c23b138624c4004434988660d221a6c5e10eee08bc02b434980220f845f7407d80fa32aa12fc25f0692226431f883c869318f4320884484bf227c46186551095075e25f804c80fb01f44fc825e80fb32ac0cb83511812111422484c5017a0e4c25c825f0256123429f85390c4613ec12e856f0c0600ec03e832306920d3400581d680fb178412d812b159e01f419a45319736318a12fc19704be004421985308c6718cc4a24b9b9352320217bc255049e0a34051425f832e0d44261825f05ee2e6a630c82f18c220ca663c28b19a50bde12f82f70179097e0cb8351017a10b429c825f190d32762cb882e8a3f0804313425f8662097a1a8c0bd0a7e14e428f8196869f0d3c1a88524980b057402c451f87fa147a5fcc65d05f522fe43488610caa20da328c65117f222fc32588468ca3212446286511181179e1468cd284bf301462485e0817b065c12f80bd0256123c18d85e711aa322e207800c8bcf097c0cb80bd091e0c6c09585e718120aac1fe8399191632ac261812b09f63312645c57304b9179e1fe840d16ce222400640bd817a32aa155c1c5001614bc2f340bd832e097c1558c9d070a30242618449077e0f0c1e083fd155a322c05e83250646331c2dd8a538016331205ecc09098610b46718c790aee02f41008621066a2f44301811d0246035c154849f0eee160c3ae8056817b302426184c5097210b4250830f14a6189c31885f9017a049c0918057010a1d3c2ee858d036a20744ef8bcb05b633ce4d4842b055d02f60a1833501ba2ef418d8059017a1774249808499e30b6c16a87ec99df021402b4ce386660cc466385bb142e3312663c79914a633165d8800915ad3276183840d002210cc5f74c8b84be16cc478825c953720ac358883e85570ff40c18aa7073210b4262849f00220aaa38ec2010e3918de31b889d0c82212231bc6370c6a20f23d4ca9b11390cee33a8ab284bf32ac0cb833b098612e412f84fb15a61ea203ec5e119161d7403e8a1e9917016405f822d143f035c15447a989f61894311812b191617d65d8800d001600244b6425f867610b40cb825f002214c61b28bee84bf0cec2168aa5032e302426184450892131425c83fd07320f0c50f8c0504ba15cc2bb825f0cc6189c20485f484bf0cd40a1813f04be31242f085310f52055c0ad81510172079c4828304989308cc11a805a980b2a944e9800917df0e5c24f4aa580be048c4e9849e943f065c19d84c5085a018402e89d30beb127c04180f48677065c1fe8307081a060c008843307820e5c2fa84bd093e04ac4fc8a1f0a02018419b833b0cda242250fccaf13f313ec6298c868d8f2b0c4df45f5832e0ff40c1840d08860c1c2fa86c7195d206e64888a08d8f15cc4c845f580220e5c219849f0256188c31284fb191600321cbc1070557048c07a4197832e0aac1cb86c70a72) (q (ReplayFast.packedGroup 6 0x7245538b65034608ac2be824d02d61b4a126c57d170e11fa0d1c025085a062c1e080e9088e07245538b6500fa11bc38081a318f1085e41f859b1085072629f83950ea9062e012842d089a025c36980e9004a10b403e8b6d16ba113404f8097081a085c1fa8497071e009c2be8a7f039232c40c5421784560bac02682c70386071c65941c9845615e4115839505d6013416381c7038633520c5c22b02d6002c0e4818b042e0b1c12681ac8af315e41c7864f85d6013416381c317c9103621682f784562012012c0e900fa193c1fe840d004a0bac4d280f305ed193e074807d0ef62d945b687a9073609742b9864e90b712cc433481381e213f44bc464f8c9e2f923d4c0e900fa1dec12e856716da1ea43e8cca50e3217bc5d347a996ca273456d47818bde1cba2dfc935051e301452e438b8b1625c42e242f78a7e08ac1c882eb0eaa0b1c4d280eb0b7e0bdc0e1838a8ef708ac1fa830705d614fc16389a50eaa03cc2df81c70386145a380cc0501711746030877a85b333cc58a4197885a2a9463789d300be0f620acc9711636269a074ccab019f033c12e865712fa184c30a83fd081a23740f285391531033e03e825d019e03a40cb83c105b205622aac293190d0eee2c185e0832f10b455383990b5201241fe8bf709fa13ec55287810586113404185bd0bee18a20acc0e900fa097406785d1032e0dcc2a7857702b2216c419415984ba15dc03e80cf01d217440cb8305085a2ba42aa84a1181205645e58305156226d439386970d2a0eec45287e5108a13b43ff469591421f8442084ed0ff50eee1dd899102d22fbc09f81930302079c34a8a8f046a018c01e84ed0d551a562f082630b0a17e43144159891e0564317818118da160c0a785e08aab15dc1e085d1032e10b41b980bd089a2a945e585870d2a22943f288450ffe059c2aa84ec8d2b0eec34a8079046631da34ac5e10b0614bc3148cf30bf22c522e8c42d0ae62a7c32f85cd154e01245fb862909fa13ec2dc82c2832f10b40cb8aa7073215ec02483fd03fa0a746898aa504a1065e2bb842d032e112417a8c868b0f2a4c45743bb8b3a17c440942f584520a3c66985e102a21d2a0cbc3bf07760f0421680bd089a1d8c3bb809719e6016402b8065126a17c43c840e984ba033c216807d0a7214fc1ca85e101d2198c0cb82d90cc623fc2fe89111a261a5424e42d98cc624246434197927e0a6417a844704ad03a612e80cf085a14e42f0856d0ade159c29f807d15d21c0418280e90942131460481590f9a065c688881c832f32a43d48ab1032e277c4d4872d0d12161c11d8081093e13f427d8009198a0b622c3cbef05b3319c5d685f316821f6a0cbc259046608d462e873b0d561cbc4e1841908ba065c4cf4159891e18bc63685bd0b0e1742074c25d019e10b429c85670ade178403e8ae915621c042b683730a9e1f442fb84750bfa244431586291a26127453f84fb01be03a46608ba90eb209a40ac86430b22329416c8bad8f9a2eb4420831110292eb66338311140b17bc41c47d1885a113404387d110461f4c4198829105a20c43f5882710420e9c20c845d05c228123e8c0790fa21bc4119881c8fa31f446544a718bde21ea3e8ccf100f2021c55887d10fc2210403287fb04f608cc12088150d721b2439f49118bee17f4315862919ee13f427d85bd1a1a0024005823a8fa333c404387a9175a277c3e888098be220323e8c8090fae1f541d3841908ba1f444884809901220d440383a7083211741388910901317c413d880904820e9c20c845d14e12eb603c808704b22a3c119873b007a1aac39783a708321174502c27b122329c412047a9912a346411982350ddd1c064e0875d045a0e2e5708700819f01f412e8ae906e6153c1c5840d073a0e6c183804900960f042b98577019e198c49f862b0c520c2c27e806d06ae0d6c1528140819f2ba448880cf140a1ea45588bad11521f9c43f8801165b059c5964bad936a1c9c37389eb17591ea63d48898965b115c383491195d234240678a051a2e1ea4259885b91521f9c424880102ce244427640cf83fa0124689804b019e176c552825502a22cb2067c04b0bc210d4067817f029a16444c8438b84ba01f429c853f0ace15b454c80250696012468985e110b6198c315862909fa13ec64c838b0b85216e2a7837300fa097457485670ada14e4012834b0a7e2a640248d130bc215bc21a80cf1a3a216a665c851104620cc414882d104a20c467e882690b72ac4428885b08763372558cc8315612146428884f1996217242dc6e90dce1b6c39389b510b5347612e807d15d233e42f78d1b99c6219267cccf910fd34662f888109a2f2304259889899c7338c45940cf8096012468a81fd0cc60a6449f862904a627a4067806d06b9345612a824f053e028a689c5df093a29fc4e14ae98cc22ba2688c233046a1bc24dac60f19e220a43f589e51041216e459887f118222744da885a99f733c467d87ea93cf183c4f3859710621ac4422446f88de2d72687c8bb112e2c744334d0d949a2ad41344d0b80f600b2684c833105212cc4124c0582523012649cc93118d3016090849a83df07bc2c64b1b87be2c6a0e5c1cb18090a2e114828b049d30162c68ba9180a1712683cba904d134162f788269a07126424e84fb13a534062f9887692f318bc636849a8567) (ReplayFast.packedGroup 6 0x84e63e82fb04bd06560098631091e12f428984bf09e2145427a8633009a0e2c26c819483b7159c2b9818282b7009425c84c318121314222825d01ae18c424883fd00fa056c3018213156218ec4e582a311ea15ec1c280e905960b940ed835a8427100c54f415b804a12e42618c0901ae18c412e848f07fa01f41fa8c7d0426174410e857316c6056c56985010676047c2e3835b08df077c2c842f18fca230445288310ffe1f2c0b382810e990b2e17282ca81af17b412e8025091a137c1fe84a100fa0dcc2a78cab15d2035c46e84c305f6195c00186150c520bc40ef85a5019e19ec008801306d21b1c2378183078215dc5128c8918f616fc501843b0dd21bb446f86c10b5617bc34a45bf8fca21a44528899165a1ffa237c56d10a2153c2b78169194e17bc515889510ca28cc4ca416990f62174439884f0fb620e44ca8419041e26e437e40d7995613f427d85ed004a123c1fe816901ae2d9c1ce86190019035e01283fd00fa09746558ae902d21374089810d008e13f427d85ed091e12341b985390a7e15bc2b68805153201b4008800d12e2035c64389c10b7d035e2a78ca5007604340888b3b046207ec3b686290bee035c23741698bda32ac31d8025181213f427d807d0922123c33280cf001a05a44c84665957e1774321c945132118ee0128c0900fa12442468805071a03a405e863984722b6a17dc66d05f518de609887a8c3325c44c84213804a124403e838d181203a405e8abf04721dd20cac21312120d6c0ca81df040517b612e802507fa01f454f8cab0cbe100a126c1f704990aee17888ea817b08dc0e182ce804b0094008843306ca0da415d80bd092d17ae2cd88968b8b11d45ae42bb8c32127453f85e105762cd2036c66306b601b431445bf8a9e332c4288ca519020b6c2bc87270dce343c2cb8ca88af3339c44b89e70b2e072227ac4f109ea003223fc8930c922292237c46f0b2e190a05ec02506ca02f41b480eb0fa10bde42d8896817b00941b282f704ba15cc2b38433002202f40c18049151902f603e802504ba02f42fb8cab080713ec27e86290b72003205ec25d004a10cc1b2836901d60bdc2b380bc85ef09744c082f687eb18dc464889f0c9a212a0acc891103a166c0ac42f7804a0d94219836904ba272453f82f701d6159c3c1877e85ef13ec0e3800c85d7116422d87bc85730ae446388470c82226a15cc2b90c7618e441e42b9913e194c425424d83e2079a0e5c2eb058d056e201840f0bad05662f6881681d710cc53f8b1b12e20032012c25d049a03a401280eb02b2125c24c8ced0af223b41fa89d3057a0bc40f28a9f00c2264429c856f02b50566075802504ba0934074807d14922d9424e82bb02b2184c32b85f90cd617843ba815704c627ea0acc0e901d609340128a49093a0aec53f825d02b232ac27d800b100a26440e3c65f13b1056e4e48c9e82b329245b2815881d7009412e824d01d201f430c80eb19da15e411b879c81d729245b28a7f01d613ec0ac8237178e002a0acc6c50de22bc42b38cbc81d729242f58237058e056c2f0402584ba0934074807d004a03ac4708497093230b417b88ed01e20af40f28159077618ba0acc3f5153e0f7c0ac852f039505661fa8a9f07be01642e2858d0a722f92075c02504ba0934074807d0da603ac17982f10c26013432b866b07ea3332075c07d01d21b4c075802508fe01f407486d302b21e0403e80e90da609342038665057217820acc07d01d21b4c126853916360ae44a840eb804a097412680e90ace15cc553849d057a163c2d987a8804b097412680e9004a01f432788130c3205644708499185a1aac02c8057003e016c37880eb038e0b1c4a482310b8a2ba4002862b0dde1c5c56a85f70bf22d7c01086a9089a125657e872482b301f4074864f02b211fe2df8ada82b3204c03e80e90c9e056423f8780858b164416285e088ff12543bd4159902601f4074864f049a14e458d89c902b2125416482cb0472073402b847e902701f4074864f04ba1ea432f85b30c511ea612e856701d215cc55385eb96ca17aa3c0cb6517c91dee164870184722f92369c9cd092a062a332c5dd092a2712327c237141d0ae611c82b900b22dda0c5c237031516fe27e823901e6293c675457d8a5e2f921a6c5b90cca0d322bcc49709320fd4075804c85ef093407482f7185911fe57f8c468737165441f42f785e21862126c0e900fa176c2ef842d086a093418382f7139a25c4017802d00b6015c5a842f799560974216824d073615cc4bf8990849b10b412e843501d215b41a582f7139a093217bc25d05ee111e309840d8cae32aa17bc5db04ba10b429f8a99009203a4012807d05ee32ac2168435014a15b42b785670a7e177c2ed83730a9e2ba4409840d0bee17e4331814318e6329423784470e3111be4288cd7122e343a223c5670bde2e92206c62b0c5213ec47785c285ef10d4126c7811855072668b8868834722dc4218b6f0fc5062e0e782ce804b03a403e822b004a062c1fe844918120bac43587548317009421680e904562db40c582f703460f0422385fd154e0e6412985e116ca012c0a8817f00c62b6437841a3831603a40128b6d085a0bdc03e844d034616a45538cab085a113404b822b09f616fc64341a3812e027c17b822b071e15cc327418b81d200940c583c1088e))) (q (ReplayFast.packedGroup 6 0x7261ed8cb5186215dc2ce8ab110621f940e487ff108a059c13d874c87b732d41ed8c308efb017c3be457d8a5a15f24e6c87b10d21bac3e5431b849a0c6c13549c582f631ac2a34195888608bc04b8195181103d625d80f50759186631586270ad22eca018c03100b6186245ec2b50b4e22f229dc53b05b1270e21684b908da112a4d9cca51366321a3c1c0250f0526ce12e86370ade1dfc14789b3137f29c44dcc597122d26ce11480250a4e270416c84350866269e0b98cc8934b08b45ca498999e61d2a4c3c33317522ad4482473d9286321a248c00909210f6e5d589fd0b3a2ac442c81c911320df41ed873d13d526062dd8bf292f3198c4b346378efe30c42f7863692e70a04560496d88761cf427a477f84ba1dfc4ab8caa8b63027414f84750b6125263ed883916561fca4a2c47914491dde0a5802e85eb0a3c3bb822905ea178458a852d19e524fe618859b122f17bc43c4911804a112a3bfc25d0ace23ac12e8567122217a43bf491184ba197c31388ff8b7218ac1838c8711df0ccc64b48ed8bde158a475c8ad188622ca470c009001a25b2469c4c70c25194e32988408c5b1ea431648cb892e2fec24f415d831a057460d861482e305c42a3441186221042464c40907c9231e44b813b0f9122ae0bc8cc6913f004c29489be9123196c25e8aed0f52224421a89890c562cd444f8bb291232bb425e865b1121227e204849a843b10d42198cc30439224624b8409176618aa2b4c05f0ad121ae198862e81eb017c00883dd01ea127a42dc1e5020a0132423c4bd1265204e408880b0fd229043db4805908a0b4c3ff47f98e461a742988a5b12991ea602f805d0b85199e3338b4a81df127c5f780ee8f3b2dc405e85148a27145452581dd83ba19ea17bc1c90b2e0bda278c00b001213c428947838d3218ba3c0c52714391b4e31582010da51dee2dd8a1c8eeb16340ef83088d8b2a6c1edc60f1796167416a8844869b00340048c8a83df0cbc02b8159886a056208cc5270231074629385b307b61b142c68c0f03de2acc1a681d08edb041418447558f1a0b6c5f9473992e62bcc09183d88e031c044b946998a4e2ef42c68b330a8d196632c86988e2f0b5434e8a788e030f6457946f184620cac61785208923002c0068062819f124406742f785ee22ea161c2c3001a261a374c3310c511b4e1998bb085430a841ae46c789b20162362c69909f6089a1edc04900960f6a34cc5b30c4d03ae29683e101d519962c685dd059d075e02381d687b70f6c026462d864a13f431644bb886612ea323c87f19f220e4358882687b70f6c5f8464394f611321ffc3ff044610142c5463b8d26185230cc223078d17b65f68612844b22bc11288a08bd7042408582508ba3175c53b858e8b8f00343d145bf81be229a2dac23316fd16ae113871c8a2b004c2968c408a2700ac4d486aa89eb20b4358884089e31c9425986ee857f0afc2c744d98a5e22aa172c9cd0c9e0f6c17241598472056225fc00914e512ee2968738892707745c04101820201aa246cba71165110e04b8af2885702cc01642d98452151c12985290a560b62201c42d11950f0635c88d312010efe1ad8c0915450e7661589b300c9075e216809f03ad0e2e16d82ae86b730244b9430789f62b1a105c23916d1076e5b6817b11b9075e604845082b303cc4708abf0592127c604815902260fdc26e418384622d5a0acc4bb03ad04661ef85b50b1503a61058a3e819f2afc60440bd80962f3203ec5290a5600b2036c433001a03c424f402580da01f401280e904b9009601283fd017a033c1ce843300da01f412e811915d22f1208cc35b017a00941fe80cf030609742bb81db073a10cc00980110782110c5b3830700da01f45e2849f097e2f2407a805f00ba04641c581930a4a17e43bf826902b10d6e05e802507fa033c12e81db073a10cc5b3830700da2f1425f86430099033e036807d04ba033c074c6991955033e12e80cf01d20d9421980bd00da00941fe807d19562ba4567424d849a064a067c53f0a7202f4036802507fa01f4067825d0ada2a64574862b069610cc32b8ace843b01642e141cb90c2106442640cf8a7e14e405e802507fa32bc54c8433173502f60368025094201f421684c508923024261825d195618ac2e6862f0c6217e433181cb017a033c0088365093e037c07a805f00ba170c33d81b503be077412b8ca5043a0b165d082bb8bde2eaa10ec7f910562a6c2158c48817b01b401283fd03962ab4655807d0b9a130c604842d043a0efc1c280bd0926264407880f316aa1d8c1628bef0c8e2ec205ec0bd0e022afa10ecaa716c6127c1628990839710b41c6880501d208c4643419582ea094a0adc755045607740e540d78bd6224a036c02507fa09740ad81db01ae18c4248848d094201f41b9854f032a2ba427d84fd0c520d6c5b38183073a0f042bb80110026003403685bd11ba0bec00186150c060aec45f82d10d8e09b414b8c7b043a16fc32a87bb15821fb21adc19500fa009406b825d15d20ff40ad81db0ade01b417d8ca9059632ea19dc5ef11290b2e32a8cbe843b21cc3fb8ac10f89084e44b8655108501b626e8ab1008e0434089806c832b00941fe825d02b6076c06b807d042608745b38183073a15dc0ca421d84ba035c01283fd02b6076c109807d0a7214fc2b781951531) (q (ReplayFast.packedGroup 6 0xacc3fa865f10d2282c29385430a820d2c1d7c97105d72ccc2c842b390ba0ac442683a7104a20dc16a88610c9a214403182eb0f7e11f443486050396155c14a87d9056600cc36c86ca872f0a9c30042b1856232aa1a4c34909310bde14f8a9c856334141af815d00c6321c03b8cf1140e2e6417b85db086a10cc15885430eee2d1c61483810bf62b141c883ff0ef60ebc1e642b19562018c2bc87270dce28f46448b1d05610bde17b85270f3a17845478233046a1bbc3558afd0d510bde6788ab10af21c9c373869705ee32046788397014717bc3e04077851e08a454e8b9500ee028c05e839d8a4e27021c0c3810c4d02f624c849f017a0fdc26e8bff022209442ee822f0a2e15021cdc05f0f5218bc09188890932127c1fb8c5907c90e5e4bb897510710d7e03189ed08f60bae32f862b11e216dc2dc806305d609cc50b8c5306662f9c3d18b9d0f12002424a42eb8cbe18ac0ae80630c0223c42db85b912ae0cd409182eb048b197c31580630c0223c42db8957048a176c21a843312be015a122c1231112126424f83f707ca14a42f082450a890bae15482bb8576176c21a843313c2015a15dc499093e0fdc1f282c3113d0576652815d186509ce147860082bb05745d082bb02bb09cc2aa815c835721dc17587fb0fc21f1c47e885482bb05741398cdd00c6321c1478295052e0d7c41588270fd61f4c3dc845b11fa06aa1afc273190e30a414b8295051e057466e8cf106be228443b87fb0fc21f1c22d88fd12e621541b98477164d0d7e618815d0ce6018c2ff8273190e0a3c678829502ba337428185ef129225a20d5c82308ee19cc21185250a3a0434035805f03561762011c21f036206cc0a580230a360d7a139c15d00c619cc300426f84de09cc3dd415d82ba32921a4c49f017a0fdc5ff8beb09b905760ae821d93be161a0aeccab02ba25e4643415d9956197c18388f102ba1b4c643415d9956197c031860102ba085e1478c8682bb32ac32f862b060e23c42dc80630c02057464382971685057664385ef0666158a06bc2170c9a035a03bc07704a2094c0fe885a81ab079402640a3845210d42198b470eee27a203bc0770206028a049c3fb0bb1018e12e809300c610b44be84c30bee2442031c09304ba32ac4bf84bd04ba018c2b38cab0126195c30a85ed0ade2fe4012862b061e273c25088dd03ca292c5a985471766186410e85dd0812232c58a829704e22f7406a882d10ca225442084c5161903562f780a5904e2174439883901aa1f02031c0931956211c6558063014a057464342ab9a0220520eac83510720e9c20c855082bb097404986570c26097414a80930cae18ac1998575139e080426388dd03aa2ecc20d8409072e127c2ed85df02ba08720eac8dd040216ec1a48615055629340048b3703ca18f2031c063190d03be07785db0b21018e0528cab012609744e7865700c615ec1ce82d7070225fc250827103aa0e6c10944c5912a1954420439b8736195447242718fca20c43ff8845100a09ec4e641d59956024c12e86570c56018c4e7839d014a15ec16b838112fe131c20d8397061e075422c82710ff6308c42042718126097465589cf0cae0e7403180a50af60b5c1c0862b061e075450184590fc21fec44a88410f8e09c452a44598bde313a20dc083058507560ea8868870318ac1998201061e1e042dd8be718a6285c3d18009173a1e24392801501ab195452f40a581260bec12e4063873a024c12e8cab139e195c31582010ae619641c088e700761b444c284c709920b44031833517a2047409182c3014a03542fe8a1e81ab180c06a847c8587004421a88c9093d018e5f3833318a6285c1618ab500121c942ef8b1500c61ad401e826d08350e76049825d19560d4632b8bed12fd0b5e23d8a24844b0b4c59540db8cd217b2049c25d0efe036c45788b30126131411280250ade0e745fe87e10ff609c441682db13862254324842d0a4e17841e086c905ae20541a8873f10810b5e4bc85128127036c459882d0efe22bc12e8cab073a1fec16d8225004a15bc51587e110ee09c40498ae90cc20c3c313820117fa149c2dd8b9f0cce151c420815f0c96083c4a0409390ca116445982db0f4e1de43a888951a3619244d489190e4e022c04986e70d2e0b5c4f5427184e209ec40a897910810e7606d88b30efe22bc5fe825d01b60894655856d004a149c3c185bb075a12ec2a381730739131606d89f6844b036c3bf822481b7036c6434351885a198c31586270e720c8c19285bb098a002c1a840db994a097431b802501b6270c3bf8cab12f22ac42b789b30a26318c6408a71188a0b6c12e89c3085a1b74187862b0bee112c22784a1010e26d43938697048209ec65f46dd8ff21b245168cbe8a2710b429385130bc208cc11a8c5d151e00f401586ab0e0209ec250874d02be292a06dc77f04ba32ac06d8c87196a29c44dc86610c4e2ba419982010b7623b206dcc8701b632d2278c6dd0e61036e3bf825d195625e455886370ade26cc2f7887b104e1fcc3ed885d10e620e44df8afd09e2036c3e047818c56189c5dc83331301036e12e85f70ade0a5c06d85bd0c4216ec3a080b51a19036e12e82970ade15b401d862f0f020cc41998ab50012036a278c9790c56189c5dc830f066616ec5ce8a2d18a62c4427849df857630c21edc00900c5) (ReplayFast.packedGroup 6 0x6be27e8c968333197c0e3862b12ae32dc19788e082d315bc4914037806e0972065c179020206cc0d781f1033100de01b816900ca032c17d88b3195613ec27e8663173e072419188af187a18a2065cb451956019427d84fd190e198c14c83211576032c68641eb8be6205a0b4c03703d632ac0b488af098a21dc432889508ae1fec420882d00ca137c27d84fd173e321c1478229066230ec53e8abb0fc230ac0ff820f0c52195c67188b305aa07e4393872b0e5a1b9c37f8689087a2b34398808710aa1f1c5cc874a82d31fec0328cab09f613f40b441eb83d6341220bc4fb09fa04e45f941eb806e281c0f58caa86e317c440341eb83d617bc32b85ed0fe507ae65a806509be07ac27d84fd190e2ac42f787f310e620e467c856310f6191c16a83310e561cb461d86ff0d121f6c4ca820f109e1cc43e08b9911ad0b761ce82f483f30b5455886b10af216741ce88b883d732ac03284fd09f62d140b4cc8702722ad4526890482730cc429d413383e607e42e840cb83fe18a201bc25d093600dc2798caa80470a8c011890e806f126c0b48cab006e13ec27e8663173e0c8c3148ba903ea321c149890904d20d5c1ae810b0196050201bccab108220b443b886509be08f427d84fd173e07a464383310a7622bc26281eb052e29f461580370cae1fd431482d717520eb413185dd046a1d640128371091e184a01bc8950272115c67188b30d62267c5368727082e105420c812f02661b9c34b8a3f10aa10f416e847b010e00dc3f041eb898a20b442082d310ca225411e8b430f8e22cc13e813b12ea195c35c84dd0d9207aa0b4c49b02d232ac27d84fd0cc6321c2f78293064224242b18629175207d4131826906ba08d4065876e8a730c8c5da4523854a11ec57b41c9864614ea0b4c49b09be08f46558c870bde13ec27e882710e620e42b182d3066214ec43d86550a46072432b85390c520b5c3fa84f50b4a153c143816883930a5c439883910f6195442e8cf90c8e1cac37f8995109e11ec5cc81c90c09148e439883910f6195442e87c104fa2bf409d897510fe1ae432b85228a77197c2dc86288a73195c2b188750be220345dc84a88a4713743648cfe8a371e245dc87c88a2f09f43db44f5854e280226ec295164a12f62bb8b58814b029444043978cd215d41cb44b5906e1934430449b80ca097224ac457183d106e007841a882311a4208445b8a7214ea1cdc52d0735108e2e488bc851325f44b741d198e2133c30940238cf2008a08cc11903a109163268c3e81df0a2412240318cf603ba00fc01f0061106e60580f8882319542b043ff801a294a1ecca9d18e504e625a8138873f08044c3415b8096056a0cbc449032d0e6e2ed87988703119c47e40c388ca030a1afc4a317b10d564b78a30869716f4363434989f2199a059c33d016505c6295817085d708b461b42bb8c3a326a159c365167106362da818d06620782158c1330a190aa62d688da8517284456142718c82001a032c065195509be2ec886f044d029641c864110e5019603286570bda09bc032865700c6321c4d787f5014a0e0425e897e814b019432b862b139e321c199839f00c6180461482950fea26bc2ff826f061e22445d9847d080a0f241b9861512fe0b442508271014a0a2c412882910421fac3dc8a410caa2c5c511428b851617bc262428b8cae17fc22a860104da18ac187828b05521fdc3da87ed0f9e2aa452286ca85532b042f787c68517273c32b862b176610241878861106e280c3f887bf150e234c364869d12ba229c2ed8aa083ab20fc0ea883c814b02943f9426f80ca273c32b88fe848b05e41458355036505760ae855b0aae1f920aec8590ab21f5a080c17312c501960328063017b321c3618663195501960328ca480ef11e405e406582ba019403b8cab00c62ba4330862704e608041378245066901de6558cbf00ca19840ae80630c0201dc13782950bfe2ba43138201066611e413682a9020221ec2b185bb05cd0aa641887811939040619986270402018c67881010a4e16ec5448be718a61e2450b83ff0e4904066788bb3080a102438d87df0202128413886eb17c504062918101093509be03186610bfe11dc57486270402186429385410a860d2c175407780ca057403b8caa817b0a9c30340b384de09dc3da40778ce6018c574895711e227b430083070b7211e447783350552048c15d4065994a057403182b110ca346c44a884110ee193422b896d09ea0dcc393872b0dce1bfc21e808700ee215415988af0832144409d87c700ca0a7c4e28c870452108c1288c370bb6149c18481050179019644a88410c9a21dc22b84f50e561bfc288813b0f8e1c9c373843d010e1c84345896d06e620b43fd8c87052e15042ed85dd0a5214ac03280b304ca021418785be856701dc65580630836321a03bc2b11a362254420864d09ea1cb43448cab10ee0574031835f115e0acc03b85f310290ace44a88410c9a20b45a18a9d17320a9c2088814856332ac158815d00c6321c20d82b3051e08a4302847d0846176c293839b06920f642f3825102f61db2211c2291382248c21a8433134e150a159c2b319710ffe13e8a3d15810ace031815d0562321c20d82b307fe149c4df43ff956212cc4da87270dce214403183fe883727b432f87f508f90ffe51e8b1c85670ac40ae806313ba))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc0d7862a810323c431484fd0669002e040800b184a27642dc853b03e6053c2ea842d0bae0094113845107e62a920f7c8950c9a21020a7c4c10b55042e34a882c810310b425c89c309e6274c24b4079871a15042fe875e80b710b46818af2801725f43e840058cc6001427d8967190d0016002800b0bba016c2a885170cc6002419185390c522ea45ef8b4c804315b448340058a2e198c216802109f6001403c40218042002c02d85510a2e272c10a8ce10102016429589908103002c2a8802100b614a44c8405b8cc625f2010c00b0aa2198c17e85270af9002e28b8663085a178402d800f046e008400584fb00f3189c2048bce8043198c28b805b00f210b42f0897d029e08b4007855113960c8c574862903ea00841a8843480432cc401040798a72002c27d8bb680b710b42f085170cc6016c040810b00f213ec568862709820b0a03cc42d0cc6145c02d85e10102042c4be8079002215444e5800903de0c8c279862903ea0d442ff89910a8211146374351885a0094228844f165e26c2085c539001213ec498405b8a2e10b408584fb00b60f740028bce8217145c4e58663042a042c29c8ce0842b145c331897906420a4c314876f1a0d042e28b89cb0ab60a8c5918c970546198c1918351042a18ac1ae810b11e9156e21685e10aa2145c4e5866319c20c8c02c8ae90c5618a40fa855b075a1584495823b05d225844c84561885a15ec5148025091e11442258b310bfa31522adc9cb070a11c44fc875e8aa3145c33183070392325a2a4c32105261d0228bc66309fa2d2a219c5e50e950f8621983e1179d143e32b899089930fec111423980ba015c11c84c78aa20b3a21ac54313210b360248a208387070c16643e58166145a160c29f11f1019601b8cab09e60f940324077893e03cc16080770bc10fe666f818287cb29bc5744177852a05da1edc11d0a490f36294852b00b101de294852b00b5008e3398575004601dc013437192360b3a1abc37110810c7611889c900fa14a4079831d16c90d4615188c4863f11e456f857b0bfd06ae2f781ab11410c761f28abf063906ce01381b280fb0c6411889c90a5201f462f431d80920c3210cc31d0c5503c610c831f01e10d36151867514350c662958b9085f717642e981f504410bb611b8a8285cb19a45ad42bf879a0f2c1fc822284ef20a4430883d0f8a1fdc1698974841720dc3df82771015032e2b7829d0195076e0ed884282bb29340f0411182ba22bc3f0856510a9029e08880a683f30a5450041ef893e2f6c24c41db912e231c51a850e8363225c4638a350a2105de11883271785056e0bb8548819b07d40d840b1805a00bc1334037806e02c40668cab063a161c174887f0ac21c62078c35d06ae042c0a040cd8162033433a803702b632aa066c0cd01e2264417d80b081e302c401b8cab0cc60afc1a580f082b7072418380f1884a07ba066c0b1019a036e5358c86819b00dc0588cab019a198c316831d0c5218ac27d8ba9190e0a4c5c640cd816200dc0668cab0cc60c741a58425163217cc3c840cd8a4e0c64118829303f22a2439982e5005902c601b80cd01b632ac2c380b104160d2c1a882bf01e201b42b140b181b600dc65580cd016215e461c40db819a0bb406d815b03b600dc65581c70cbe0c1c21285f48673197c4f142ed82b6076c01b80cd1956082e10589908347210c46381a285b30cac2da420b85de2c120edc03703b632ac1a5865f12ae0c1c27e81ef8be6060a0edc037019a32ac1a882bf03b603c61a5800b196e03c20edccab019a00dc0ad8351057e0f6c1a5806d069906fe1398c8682b7321c01b80cd1956076c115828f06562e3449a81bf0a5214ac03e8cf301e6056c57a82ce837f033401b8cab051e2e340b489c9151206fc21987770202009416c41db816217bc2ad41bf851e08ac0b489c915122c54219802c816308ac2f682ef03de164c2cd8b6d098e132446e81db1a2a0bb421a80f3041617e405881bf067215222cdc2ef04560a3c0ed824e8b27149c0ed81998a8e00942a140cd806e06640668cab03de21fc2bc87190b0f071c32f8307084a158a2bcc52706961584197877b0ac515861a58b1901e2158a069c557147503360cc803719b617bc65581ef116617040668561115d03362b389ed038e197c3008307019a034c5cf84fd065e28322b0c5ef006e066465581ef11662ff42adc5270696156c197877b173d156e1a58b1901e22e7a2aacb990f8d060e526800d156a1e440c189d08aa32afc0e9434585c228e2104c31704120d12106c419041913761188262841b08342e5442589fa0cbc3154199833232aa09bc1370a1906660cc803703df195c26e41999956066401b81ef13220f6e15f834b17620cbc07841ef833200dc0f78769057e0f6c078849106970d2c11c80f3149d03c6078818b00d90f6e1968cb7065e00341ed41ef833200dc2ce842480db017427e806d03dd151623d8577170510962cd88b7057e10942a2834d0b7a07341a580f30cc9151602e84fd01e205640c5801500db0f840364425865a0cbc1a6434b8b7a07341a5852d07c2164a15fc4fb16320f7c2dd842519860afa0ccc037033219a426ec613098e18ea24dc23104ca2efc1354199833232aa0fcc52d16e507c623d85730c09066601b81c70cbe0c1c0d7865f038e18ac19781991761) (q (ReplayFast.packedGroup 6 0x200402bc20f02ce0b4c4a0403d8eb62f54170860f0e421cb43458689129a0d04414813b0f7100ae1b182be804b321c00f8c29001617e414b86610cbe00540188c27085a046417a8a85030211c43af806f07960044205401f8016198432f8c87002a00c42168c2702320bd45428471000a181401584fb09fa188c30f81431a1a007c012844f0ebe08d403a8264803f007c1c283c300b2025406e401f885a112c22784c10ea60254296801e806311c439a856d072630a45d18132805f246c135402b80c630d44e48b8d02ae2c4a00ac00b0cae329464382590016197c32b86610c620014216805b00da2a14018839d0a4e088c2f08a8900560a542fc825b022201e42a08b1900b23174547873b002a00f435486ef0e5e0dcc3aa845d0832083c27883b8805700c41118027190e016c2938a89085a17841ce8a850016195c036802f0056188c30f87670eb100ae005865f022210b429385e1190e2a241ce8a850cae01b412c86610c62001403185130c0a0dcc1c68455151e1d6439d8015007a1aa401586ef061e188420c83b90e2e1b5a017cc870016197c002856f0306056c1c68059005e0782018c42d190e016c542800b0cae01b432f800500ae0a542fd828f03020c1401884fb09fa187c3a181af181213043a985dd0a5a2d8c56b844f001201d418d40318016195c643828f085a2a1414a81810cbe17ec136807d00da18c4002820300de16a4553801116e2127c1f084a101be0bc43ad8bd505c2183c39387210d2e1a2c11f8bd3189206d4018406f84060014216800b0cae321c03683050cbe113c3af8a7b1512127c2c185890c5e079c198813e80af016c03e842d190e2a14005865700da197c00280cf0c0a015c27d86230c3e060c1d682f500de2a9c22288d5093a2b5c48d8235162901be182818109762b5c11a8b1504c601d4579824d1811015e005865f190e10b432b805b00da01f40678605150a1984041805705ea068c025804700de03d41d5876315ae08d45448b15119602dc2c1886b1569015e005865f190e10b432b806d00fa033c3028083150a015c11481950ee602c2041c42d0b5211145b84057800a321c005865f085a195c036807d019e009c0c686610346012c023806f01ea0eac3b180f301063174548805681e70ccc198815c819f15ec0c1806280fb10b40058657190e01b432f8475052e18142bd806309f613f4311861f0e8634340d7818f03823022036c25906560d2c1768b1900d9016e643800b0cae0014216811900fa033c02d8229051e270429480b1012e334c128817b0a7a075c184405b885a321c08c80cf001601f4111865f0cc218c4002819709f613f431180f30bee17ec686805b151215041c6805880b7002c32f8c870232088c0cb80050c62198403e80f30bf6060c27d84fd0c46343422a84df085a033c66c85dd079a2c5448d807500b61284298872b0dfe06c46548211112a215452187c681e7336464082e1085a0564170842d1432181401280f304fa089e13d87b2832f001400586310cc2197c66c8c8105c210b46438119019e01f41118063032e11542fd82270346056c02585410bba14a458a80b11236126416184a10c5e14c4187872b0e5a1bfc34481b10b2e226451187ca844f001400586310cc2197c6438119044601f40cb8455190233642168373088a31fc1878227113220c43e587f90d922a1a113cc810b2e22b444b882f10f2215c51a87f9074e155c36b83b282b7056c0d1c42d077d065e0318cd919020b84216860502b309b414a80f306e6065c22684a10a621c9c39689c70d12068c2cb8111113221ec42c8ca30f961f9422e83b481e7112c22784a1010e1a0a067c23311d101f6643800b0cae0014216832b046201f407981590e0a13ec067831d18de110a111cc87001610b423a82970c0a0094225844f012a01f403184fb09fa188c24783ad1a1a28a453e805880fb0cac03e42118bde30720c1c4fb09fa188c686818f04d2098c11a876e8287050c084810d089901b60368182840710b41ad8c090c850336008801304761dca041c62f00c6033458c8409093e020c5e740cd82ba2ea406641af885a06ba0e0c1c10422080a10ac095089d07d623a829f0806009430241af954a11320a7c8730be62042099c42d08e2299c1c988cd09820db411183c48233002c32b865f132101de23889128017002c03b8119026625f46438bb903f20a54300806309f613f41ff4133801610b4176834b084a04cc31385bb030600240068ae0826713ec1fc41198016321c12c8bb9023210941958b1903050466216800b190e2ee45138077000a25f408c862b163206ba08cc2dd17720ccc08c862700c616ec300800904b60eec5e7411986660c3c27d84f30c4a2fcc5d88b9d0012171c006878d142e1e245588a87002a1b242ce87170a4e124203bc07701032d6c64340778016255c27e830700ee1bc46434077801616cc314830f12ae13cc27e8c25060e25f42bf8005085a046403b833105ea289c20b851b17622e742e384bf09222f9c13e8a7502ce1aec36540778016255c2798c250b6618a4183800502660202005c42d001613ec183862b0c4e25f4204814f00ee26420f9c47515bd053e00584fb12fa0014183842d0c4e102424b84b91562127c06f84a10c560c3c30c806304e631846528c81155e2532005c00b190e) (ReplayFast.packedGroup 6 0x27c429b8377033a25ac06281d906f6061c038808d000103a63f087c7108221dc34a88950066059c03686bd0d6e138446f86850db619bc29b81a108262a041bd820701d106be57288ef04dd06ae3348c20803f32ac00f80930aea19a40e48c8712f22c3c14185490b6e050a00fcc871956024c334806f003e173447388ee803f32ac334806f0356007c1608439012615cc2ba81a701ce11f44a182250bde0b720d5c01f0872024c2b98575034e06bc0d582dc803f32ac334801f06ae321a00fc4390cd2007c6438945060619a418ac61513de0d02004ca17001108963fd88a110821f84112882c803f32ac21c801f190d0b06049857304430c5442a401f8cd231c430982c10606024c2ba806f04420d041fd85d70b6e078c1cf801e86af01f414b8231065609940948c2e86a7029443843038cd225f403240b38cd202cc30a42dd85ba1fca17dcc5b0f8102160428ada84df2ca40738b2083cb18a4095862683c7325c0ab85b911e102de0958628805b02dc01640938cd2184c30a81130bfe024c02681e30bb214641378471006e0d02049c6690c02044c0258093099a13441fd835305f6005c4f18302834f19a42b381e50c02184c30a811303c60d4c02683fd07f627540d382fa83cb159c33485d90bfe184c30a85190126044c137804d077a07944ea410d8cc62df2024c0a1009204345f040f180ba03c2176c11b05d90a0e037828286930bf4314428392ce0d2414142df845a0b7a1a8cae70e1e0c720e0c6f90d4a0702141c4f7192d09c63f9828309d2001440141dd84e207721a5c65714b1016602c8834868b15bc4c543418c2628bc30a4323845a08bc56d40b5816a0bfc19140b58cb6185204cc09901690cd64cd826a8647133c49940b5851a0942001c9250c26185400181130169039e27b80e6863310dc18c431d8aca2c1a18dc657060f18ac31487a905fb103c0ab42e98ace09ca172c4a112fd06360c6824e85bf08ac1178bf506ca2b6a0eec5270c2a184c089804d03ca077454c42718c2623dc1fe808881cf13e464b40e5856610242c640d98bb61634204859081870c9c581409b8136044c22640b38d2619a449640ad88ea0a7c04e80d88153083c2b280e4814b17bc4434035915e215409888a0802f019426a840d00ca135418382e5029e0c6c03284a109aa080c17482fd060e15d417285c903360c746448357014a203c3f487b704e2204c04883e5027627b437186ed122a11f433784290df20ec419180c70a16005c01a8816814b128403284d504060d5c64482ad016617cc43887f30f82316c048813b000e1b8c37680a50cde10a436089ed0186031c16f847d015202b41d880170d1a1a9c0738488806b1a3c370848707d20f5401a43238b6618542e984210d250c7603284d5072e0c1a18dc06509aa0c1c17289dc84e31fa43db8271103d0c1e65d8b3f19ba0bf4174806509aa080c250830706fe12f43db8819100e1fa440686550e8d0c1e59f8cdd05d201941838887115e21dc42a84c5102a106424a81f918650c1e59f8cdd05fa0ba42508307062b17bc42743078bde203418386fb03f21b9c4eb8874860f21ec41c865513290bf626f82fd00fa321a178c65505e10bf603284e485e3106405542e980ca0ba426a413f8dce214465d813f19b90bbe114828f162a0174093819315750bb62f5814085bb1f043ed884f10ba0e0443a42c38cc61b0a15fc87f03621f043f987db13ca2c441a241e783ce1472150c84b000a20ea134c56f163d096e1a486610a72093664b84f7176d08ee33085fe844715a4314840f0c550856147825084231f1c457889512962152101c2ef081a1852098c9950dca275a072c1a1148e0ee2055c13b08d2144201ec03d10a502262938a8a80db038c098831509de02bc036842680e703940558089156e01cc35f418188e206020f3c10d00d5078614a8a1883af044c29681d683bb044c296854703af0ff41b2846f0099074e3cf80050f61067e27484e1103e001440740d3841e155c20c80330276144437d86fd0d5e271c4db819f076e152c06941d187fa136a0e1c04709b507062c08486836321cc43f84a510e101d63a58075086506be334892483471f0443989971071065e55f8bc10591065611b81c2831f11d42188214828b046c0a2418d82f601320c1c3a1074a19f20c0c675127904de253813682bb1c44447889d094621b20adc66b169d0566565809d0c222b0c1c78452828704a40ab400d870600341d4814282af13fc0028500827f04fc21e4143883a0f2209fc7110946223a099c405081e1492096c2991275037604f829f08ea301c06e412385f2248208cc66b03a103d6170820f0c962c0419f40f384fa0b8425586ea819f187c310812c816b149c2a3817b02e62fd41fb804c8163077428a40838b7a21aa03ec32b0c5501e609e82a080df16e4374406d8d3a229a031c84110aa2c1c3f0405b8a0e172a004c33318a60024058401f845202d400f405982761ef201ec59510ad001612e800500c900c60e98abc80570cc40c8823304d500961f783ed0a11007e1468264802b1ea4091862e800b001412e400b8d9a1cfa002cc870016197c32b86610c620014216801508e2309c018811900da0bd400f826d052e17e4614802500561c7c58c83df09420c3c178805909f6127c06f803c80b321243f388a91066))) (q (ReplayFast.packedGroup 6 0x1f3433080230036180c14787fb05a608ec2b787e10f8e0e7445786b90b2e2a5c45984cb10c9024665f801b004608ec2b781bb0036008c1ce85ef10f221ec2cb87c10036008c11d856d109e198443f815b016a132c3e687f310ba0b4c54b809108ce1afc3438287087902862d782a880e3255c090401b81f6008c330823b00e218ac100801b0b6e173c1ed8c968037198401186030476006c07d831f0af60a8c024805f014101c600d80fb01ce16e433080230c0608ec2bd8295190d006e07d811901ce16f42dc801b0ffa1984011873c803703ec08c80e70b7216f46198c15000a02940db86f30cc2008c301826d01f6046407385bd0b7207a426f81bf0f9a264430984a1099e122424381d901c2038c643801b0bde1de43d38071115906de61986610046180c136839701f6046407385bd0b7206dc0b387e1037717bc3ed41b78d2e25644c8411981f6008c33081190606180c57c862b069e107c5d9411981f604643308af9037606fc0db80230cc22ecc3d48569128a0d8a0dfc15b0377198457c8991036f093464341198cc218aa07dcc870cc230cc12680fb0e9e17bc47540fb98a207943748c9681e7198419580fb00fa18a414b84f901ce13dc0fd80f28047321c0e384790f8211b442e800510e211dc42781bf0f9a008c18784550cc20c84126883910f206dc139811910fe04842b38c1c8233198422a846d00460c3c0df87cd038e11dc427800510e2217423c87c1064220e41268879023206de3b887450f361fcc04882d312ea1adc35f868b0cde1a1c45382af087a10fc2418485036e06ec1ba41c78cc2321c12681c7003e07740fc85ef103507762f7846d037e1f343308c870046071c08c8cdb064211e407487c710821fec16982870dd5071e0118c8706620ccc64b80e70cc2093456385ef0919000e00181dc837f06fc011832b02b620720dfc023065e0cb464b866101ce189c2db8ca905060b9c0118283065606fa011c4790cc209bc0118629038e18ac3d480e709ee07ec64380f384620dc4290402384de0e9c45680f30b2e008a0dfc59703d503ce1bf85ef0cc20e94459402380460e9c4574023874e198422a846d08f211dc1bf87cd000a221c01187fb003e22cc1378ccf0ace06fa011c7c710ca007c459823d15de03cc14088410fc21bd401140f39166219407987c6874f17bc1bfc26f08da11e422a8661000a21c442e87c1074e04841d4887b0ace180413681c70f9a2bbc0df87f2838f19840e3837e875309bc17383a78cc221fc1d2cc4b0c550e5e23b8577047503c633a829301e215244bc8b0f081e050a056c675144e0e5c2ba80ac824324fc66740f781ee048400740f79a16048407b4127851e08a41318905024e2fa21d1c12701710e860af8982873f15b4466424d849a09ba1cec56712050e5e23a86088203248c4558101071f14a404b43838cbe2d6a18fc661063d0e0623a860486030c040b9823486ff039c315420d8cae18a200cc2350bc1000600c8000826b1954106407b800a01ea047c08f02690d96088836481671954059431b803e0c6a1a8c65506a1034e32a80d281eb09ec07a4015824a005211cc323131103b60768238863b195418e41a1845a068204cc22901310dee4d680d4818708c40614377885e299211ac42f046903e611980f8812f025c56d40ed81da2b6a04ac09515b508d62188ada81f308d456d407f80fe2b6a008c01101f103de00880f6801f003c07b40b9801e02e21b2c7e10f8e215445789531081034e14280d286c7196c0508aec8563128c158408380c201740ab808286b717bc42a43578ada2aaa1a0c8770ab21f6a181c6630a72189c31585bb064a325a16ec663121102ee5b080ba849b2ee4199824c85830c4412242798ed61eec3ea8279100d0aee460889910621f2c4228cf5048a222a141c66104de0cbc196824c84df198431586290b7a039a11bc86d10be20943df8837048a2182117c75d0ee62b6a0c7c4b31481035611b8638817f140c2708cad000a222a056c09d053e11d401d80dd134602b408d818f017e16c4117839515920354129418f815a0a7c23a89a30236063c05f4227800a198444584a5113103ee5c6832b0cc218ac31484f909ee2ea2000c489090e03ec1b08000844b11d430142078cae17fa0f3c929047d07262c68621157506be04e8adc833f20440cf880c8047243c011847c835717dc63841a7800a27ea0d0c29d119d067615d80051941061e608861280f708c4195807d0c52103c3d485c30a4207ec55e82cf05e601ec07b41338ace27b208ec71116110286099840503cd0126024811d014104d609a84ad0d021a82074c06b0f76089c3da406b80d60a0413e87d480d71fb414287ce80930284024806a812720dc3dd883508ce024a059ca87145a1eca049c8370f761fb4245883a811b16ec2de8c9680e30f541e9406d92fa221c3e3884100da007c26587c7108209f41698461115e15743bc87a70ea20ec444a84c50832084437d86fd0e061a5c4e389b70d1208fc4bd8a87061e18a42d2859f0a6a0834037c3a30765007e037891f003e3372037c01f00de02cc66e406f8f9a007c66e830306a60b040d58669190e289c04985750a9e069c655806f035e2f746198cab01d217bc41c87450f361dc43ed87c110e60a1401984ed02ce11a409d86bd0d7e1b4446f86850d46) (q (ReplayFast.packedGroup 6 0x5e412785dd12ca0c8a08acb8902d608d2080c231181903fe1148b9681f317bc3cd407380e6186a06cc385089d0336153809d15922d740fa844f0136074205ac56f02010136004825c808b163c0da899d055d0026655801b033a002434e8723024203640228663195600243918121033a006c34e80d9008a0c0c29c80b50b76050c0268549190d013665580090e4604840ce801b0d3a03e406c8045060602d417e8125023e16ec0a186250c1608f415682a30c020d741ac821b034a0c2c026892f021e03341cd83e301fe1642022c0450b3a20fc4498947110903fe65586010d3a0024090801b016a16f41ae8359034a2bac4c68c86816b02d431340d98036197c06c40f999560674004869d0e46182c00d815d1352048431880f912ae16cc314830f02560e2c0da858d0b1e14b42038c9707c60fcc38e40f9858a11fa06cc9570b6602d6314830f02560e2c0ab81b5080e163a004c19d001101b643d864910e500266438cab00121c8c16d860b047a006c03685c901b202d4307859702ba1e1423a852701d60f042a0856f01d103ae1c6844102e103662e4801b0e460a4c13480d902ce192400d8cb881b30c84331801b0c1e165c3c283031772029631485490b76050a036c06d14d632a2036c01b197632fc391860b128e279405281b080131c8c6438cab000a006c16e818f0ace0024022c8451132251c4454009990e1c8c16d8cab05ba063c2b380b50c1e128400d860b000a05741bb80f907e20ab411e830501d61a7435c85970b461e142938171046a020c0a4800904da0a5c121824101fe0f040438045072a1acc03681bd036a054c0e280df055e01341878115028a09aa004c2350a4e03e400281ab01b201b4004839504c6052c2a341ab836a054c4de82ae831f32ac00d80050d721c8c16d85ff0c0a27b4318826d1952183c480859702be253c3c24167912a192445740eb8e46178c3d780eb0f26059c3d881d30036251c3d0416780a601440278043007e01040db40eb831e1e5c2f187af0d7203ac0d5890102be06cc3c581670f4a29ac0dd41b3921e15d4151821f08ea11c40d940eb8bc61ebc0c787970e461eb407581bb8f1e17cc3cd40eb85b619dc3d08649121a183c2cb879f0b3a12843d5842d0f4a149c07581708357014c028804f008600fc0208a3f035617a43d841ab93960d343c382810f15063e0c785e30f5d063e39181ab135224540dd87a10c92063c326863519521e1c3c987b1054a148c3ca89d70f4a159c58f41bb80a601440278043007e010400d87b1036f17a451f41ab887212ac3cf85e300ca1eba0ccc773012d065e20a84e30a1105fe27382b082fb113422781d70731004e009852f00d902c62938199016210b40d3817181f21782072c527129e05f42a080e50b21056e293894f075e15041598391070e0184599806c8207040c1fa40e3813a038a081c01f04bd03160438090816704ec14280c4812b02542264069939208c43b98235039e01b406c806880db16342c8840907c501a616682c706520c9c64b40579952015c2d388790bde015e15a8ca9036e05c408180570cae01a43fa8c8680d30ad465481b702e2015c08186570b4a273c30081e50036056c0348203051e088c0ab4069856a32a40db81710206195c034807b055501a644182b5195206dc00d85a500ae01a40b881030cae056c26280b30f8e17fc22a820d061e273c26f87cd04c2297c36788650dfe11c4036415b92160aaa08cc9bb0b2e1e1208bc299163d015e15a8057190d02ce42288430b4e2102036c0690caa08442d381da80af16940dd81970cae0834190805705ae32a451381970b4a273c26f801b033a0464034841902b622b444384c510ee21941af84a30381015e2d281970cae0834195832100ae07e425e81bf184201b2057c0af022d01b60bf85a5041a0c8419581bf110632a42d2820d06561f344e786570642137c08c815b00da21da02bc1970b4a083419587cd139e0c8418784df0036015c0d581c7110632a408c806902b6106442084c510ee1f1c059813b08ba313436741c78cae006c147894308fa15ec22d8301138106ae2b6817f9142228c2d388a480af065c2d2820d06561f3432b8321061e079400d8533038e015c147894308e206ac5b5817f16f202e44824057910603a40ec88b70fc6210c109805683b3165465441c78a6615ea0dfc6570036067423e8943062906ee0db88c2835f11b457140dd853e11d406e81ae82e305c465440d388d2034a0dbc4231169065e654810302e32ff40adc5a7122d046642a85a710ad040e45988c10b4e22ea07dc8f307ad03ce05a865081cf29ec0cb40e3811e05ec49b844f04a20e34191408f811e094a070c4e109d20a8205ac60b0c66006c641409184520852039c9f105fe27c40bd807304aa023e2ee88d1064501ce4f8817b0892151c0b8838e80932c445c54023820603da00dc66100362514643401b8046006c02482dd04b619c41ce8b4c8093006c011823b0ada19841ce8073050609bc12685270ad22ef4073804880e71984011801b073a024443b88ad115e01cc57d80b50b2e3292039c01b004608ec2b786610fc221041ce88af0f8e15b442a8005110e180c136828f01e61fec3e680e10d5a0d940b2816100e6132c62b407385a6118401987a70ea21de4432807312e6023c1bc40e181e6) (ReplayFast.packedGroup 6 0x124c0e4814b0325010e2ed8229000a260c129810f03fa1dd418485bb03be2e3c2c8403f80ba18ba01bc037016200fc01480db006e048201fc597017d00de01484df060632aa014c009033a139432f80bf0086016c0ce8353007e12943a4860b036213ac2778711096212bc01487270d96038401b80f90012139432f80bf041e01b402782e104f604642d1833f0a4e053402a83170626067c03487cc80b700dc07c80e1033a182c01f81b10e22038c0e0828506a612943a484eb09de12c425780290d960024272865f017e083c03685970b461834058814d067e149c02a830f062e0c4c0cf87cd0452071c0eb403f80521c9c38686cb01c200dc07c8009033a139432f80bf041e0d4c03689bb009e01c40f584e709c61d1430785a30b420b8c011814d02a2067c0b7834100aa09d401f805b041101c60ce84e500521c9c03680e11376013c439860f00460772014c1a701c200dc07c8009033a139432f80bf041e01b43058873036200a42d2834100e2013c170827b13ca1ca439689b70d12172c283834680e300240ce84e50cbe02fc01b802910ee1694439860b0362053c07080f900da01c401181e480e3083c31f87310f820bdc427831d0e16183a014c60b033a06c427280090cbe02fc01b80f901c2137c317830f01ea013c03880230052067a038c009033a139432f80bf01c200dc07c860b036201c426f862f061e03d40278873029e1b9c107806d0c7e2aa419f83430f8209d428280e3033e217461a843b06e61a620a7c19d09ca002432f8043017d01c6004819d09ca197c03880bf817e226201bc16f0bde00da075c10501ed00de0ce8037142a15bc070860b10e606c40a781e90a4e248c2a0804f06e6279439386e70d2e2e4c0cf81e101d6115421d885c83d3067400484e50cbe01c443d414f80120674272865f10f600dc50a856f02be253c038c5970161008e16882d501221f341958705004624d201bc19d06a60024272865f006e138446c4037833a00245d784e4805317c40b74009990e01c4139804f033a01c413984df09ca01f43e68353029e17fc01b8a2701d2096407c80e100121a840148873034f17bc0b7402988e211540f584e709c607bc534884f062600cc014414f80e209cc03684df00ca13941a9871100fa26d439386e70d2e1fd413b81eb04e20bec42e4037806e2d6c0d3803709be13940a781e90f99053e01b8b5b033e0d4c03880e10622180413682a7029e07be0f582450f8105be44a81eb10ed03e63ee81eb0fb502c644b81eb10f100de03884df02de22642cb859d112e224c29385430a8203e4293803709be02c20b7c07109be02fc2cb859d03d621e443a816f0a4e150c2a080370163139431383af0b760aca01bc0b1006d07ae27081b3995600141a9416f89be21e443a80f981f213943158627065e16ec0d940f981f20192038c071033a139207cc42d01f101c626f81eb0ace01c2014c16f005107ae65d800506a6138426f80bf19ca028417341e98c56189c19785b7036503e61bd895080db01b4070864d10e617bc0f7406d995603e426f830303d201b40f58877058620220f5c567182d07a6002835309c20cea0f2c5f1033d07762f9819e81f3178c07c4079864a01e20cac4d113e2130c349841b032905be34f816e80a70bd421b805282db0b5c2bd87f482af006c65541498b4a18a209cc91d0ce211f206ac5270ade150c2a0816d071a035400c41378ada11c40e84125865618a420781390de204a4092849a814301f44ab80a0814b14e400d83210149035e00d801f06420c1a050cbb90c4e063c31540618512028202ec06100ba055a063c0d7029102ce54086f7026d00a609d8285016600a406341db854609a20ecc65f05d107063e184e10f8903ee2f9884e80cf0d841f580fb00cd063e0e085bb031d0516119814483af0dc449a41d3812e0bbc5f441d187260f2c1e7840106da23320e3c22b039e0062071c475053e038a0e2c5a50387083465541c18efa0cda0acc07708e2007c4aa80d902b106fe2ed88cc837b006c18d8657003e06cc5d981e4837702744f886110375012e02581c283770a6c634402f865600bc38240e3813a038c1758234836f18cc00d8ab0817f02fc43d41b58f8220e44a5884e8367055c64b851f0c5503be5c282a30e6e009c37a80ef0195063e19888ee8307149c1d7854680cf0fac03340f9913621f464984e1000a2232050c3550ade000a01fc0f9007e0282000c0f9007e00020b8c0f9007e060a09ac0f9007e04d20b7c0f9007e1a6a02ac03f01f201520a8c03f0cfd053601f869081c320f40708838828b099c1d18262825707bc45940d7803e13144574041831e04ac101822d020605443188173029a3294020814514c6163406b41458c520b3c09282fc8257063c081863102de052c0b9816b02e205145588c25007603740d58223194a078c09586290b66035a095c1030256255c06b41ab920a2aec19980b882e308b40c7810302a205c20c7c22d02a218c432282b9184205c600284370bc1052644a86531161051600f89f10c2e092c300860308e215ea06cc3230bbe11cc04e80d881f31de42f7877080a70a3c2ef80751629014642e84a310e5013e13887f68087167450a40418c62006c30582190c56189c079832f0b6e078a01fc04f00a20104029803f008603e451f411f8ae2)))) (q (q (ReplayFast.packedGroup 6 0x8d400c809512a20bd4073809108a211c40418b6303260b34017402b99560cac00d800d046200ac00c807d046a00fc685891b06d2032201fc2cf157e131c4f9803e80fb32ac0068231003208d44bf832b017e006c49a8265052e039c04884510bf60da403e862901da0bf2015ccab01160cac11880c304d600ac0aa849b020a005400740c39956022c1958231014e2e3414b80b90f5204a461a40a782a603440aa4095846a11d404a40898fb6213c18e887a810b007c648407b87ee1d82036c11b02810036006805f994a005e0008cdc801b01ec00680f503850036032806d00be055c00f8017046202140c9800d01ea09ac26e80c5052e161423e85e1040e01fc3be8be8801b01940068085864e030a006c01700ca01b40c980f504620034135406d886e2a12006c0650186005c02f806d0072007c118891b018a062c164858501d61a4c2f0807f16920d9c0068ac50efa17ec03e405190f621cc43a885d00a204c4427405f881a03d4309815700ca005c02f85db0a5e14b41018089003e05b40538085046203142c28629195502163098231010a041c30a84d7056e0af447b826b0b1e030c0c9405f802e019411885e1086e017c07980f5865632aa079c2310669017e0328437003e022400b857b02ae01fc1b5836701e603ac14b85fd185217e45f483c70c26017c26440f380ca10dc03f8089003e005c194840d02da2fa2075c01700ca08c406284dd039a064a072c18903d902260ab8203002e0194118831900c203944a885270bf2266c133807f06de0d9c044401781d6055c00b844681d703ac0458caa81d732940008a13194a000414881f90c6232ac32f885d0bde001a03dccab003e195c03d40e98a9e18042ff829508e2157a070c22904ce2dec58a4099851a08a456180990319037e269819481b70c8432e89270252018a068c0eb059d031616382cf05e603da061c23103f607fc06182c701d609aa05bc8b5000a221a051c223037901c601c813680c70d244b34035867a055c00f812a8017001c00d8895000a221c43284a3000205bc45980350cae0b5c6434007908222bc00d8895000a221c00588650002128c459865700c2015c00387c709ea0d2c3f0885506a221da003c01b112a119409d8005000222cc32b8061110e128c457816f060e1434003830f0e061fec344834515521f82005c841115e006c44a800b0f8e018c32b82890042015c42a82e505e21bf44db831d0fc207e4155406380362254002888711661294051400b80e22e143f080e30ff62104457801b112a0d2c32b818705120444513882d00ae2054169800b00c501c642080e30ff622bc00d8895000a221c45984a513ca1cac37f807110aa2b9c43b40718ada01c2051c01b112a22cc051845f10ed028e00d88950276028c054c0370a19028e457800110ca1bec37c86af138e1c8c4dd87fb17fa006c44a8527073e05a442a87e1083202a2048c0e7089a113c1fe84db020e238a035c1cf0c9e0b34009400182ae0002022c65f044602dc0f140238c9a1ac200ec7b305821f52000cc870002115401b8cab000a0d4c65d84b3003a30cc011806b08f608844c7859d0dc632a4345866f0cbe022c24387cd07a204842d9804480d7008c655800108aa00dc65d84b3087211f40128cbf0c9a268409d805b81461f1a012c2930cc62c7c25e857300b5008e655802500462f7417080d1197d008e168800504520a3c0118cbf0642198c1ac82ed0ead0096000847b0442000423d82d1003a30cc6558455197612cc1be859d1952022c1c187cd0aa60b6c38383a117b90076655800108aa00dc0028353197612cc21c860b0a660094324801d05a201ac23e80c10126265437d86f9027e1a9404384890122037c5ee870505b61f32035ccbb195600141a98037000211542998025003a192425983b10ada024c1618cbf0046001c5ee40259956000422a800506a610e4012847d076215b4654809305860764045838317ba01ac57787cc804b0a5c654865f14ad0076259864916161c9c390872b0dce19bc37f843b090e065c012899506c2007436a86df0b2e0f5a000c037195600141a98cbb0966182c00082dd01e60314585872b0dfe32a44ca80db012603042328999192a068a049c0930bde155442a40db80020872062ccab05ba000406280db058a15aa06dc00500462f5a062c2d10c1632ac16e80f3006e00141a98cbb0966036c37c8ca9018a2654371866f0912037c38287cd19f60b5414787351069036e168860b01e600141a987230d4a121c24483d101be1c1467d89e71272260c29f8182818b0b4430580f3006e32ac0028353197612cc6548995018a316c17087bb173220d2062c0db08ca266421e80c50fd9036e0498457087a021c04887ef17321ed2049c7c11732213a000ccd11956022c655865f128633ec01b800506a632ec21c860b070627b451280e90ae63224049864d0966000453089a08117197c092807c800312cc21c8c6505c2001c08e87270e42079c3d987bd01161b9c337816502c212dc000843a81a30b6c3e680bf821a198c149807d02021ccc2078bba816304240a340a5824e08e2038ca9d08f60e4c0e880d1037e113a036c47b16e9016e02d8069814a0c0a02dc3210cc6006c183404f800a08a417a804f1306094c021810f06562e3449a819301ee062a027c2f50bb6) (q (ReplayFast.packedGroup 6 0x2e00a857b001e0304005809313b5002e009802b005a003c0058caa805b004c032815710a2003c6548cdd005632fc03e8419002a15ec1a9801100ae00343e685ef0fb61d1443c8089041e202438687130e2a32ac04c86e70dfe0c6c1f3843d02fe065c288830f01fa16640a6805503720392015cca900fa055c32a8a05018d00560098ca9002201f40ab856f1322005401588bf0caa031c23181d4805732ac009800f1952004422c800a802b004401e8ca88027003c14f815701ba0e0423a809d03ea00ec0d481a1009200fc12b82350646026c015400f995600b400a801100fa00141a98339001e32942528013016a2642017c469109d003e00a8157001e0a7432b8603184211f2016c011005e00b4652402f802a003c01380cb0022048200acc8700220054652802f19560764090402f9956003c0ab804102de00ba020c00506a629c400a8ca500fa129400785ef197e213c3ed80d30f81007622f87bc802b004400a804513f60056206801504520a3c007801f04e615ec22d83010bc100560078157081a11f44a1400f801e15b400e8015051e09cc39b8065081a010200ec00f0ada0a7403b811f02f201941458040802b003c00e801f00e2019400a401d80220074016c0451955007613c8157001a3294655800506a60aec00e846a801f00b44508011001e0044042402d833a0d4c0258439005a0a3c114804f01c201d45bd8144809f00040278ca480970044240802d009611c44a189390ae6143c655404b8022219c4318041003e3232021c15702dd00460088c86802b3294041800104150046008806500a2055c021801f0029010e021828f001a0044032805100fa055c0258cab00a62c943188657194a000436288370f7e21a442681cb0e561bfc0554053894225fc0ae404b84520a3c00880510a4e26940b480e105de25445f4807e8087004403280510082010c025804f881a12f2025c06500a5010e006856d02b501060ab8015994a0574009c157000212d400687cd106e1ac439586ff00fa1efc09d8c8901510046028800d002201dc2388039026e321c14789431272004c03585730bb605140a981910b1a063c49a80b90efa195c027401380220d5c03b82f4802300442068c20802301440ab800d0022040c0db833900360a3c0ec82f500d601040214011802201440068cab0026005400d828f03b20bd403580590296010a00ac013194a00141a98157006e00bc00a8943005900be03e88410fc22154457804b0f8d005603e84a50bde20e44278a6910f6034c3ed4013994a01f40028353094a055c01b800d053a0d1419c860308aa004a008ccab042e197c0ab8011002a0034302802f0af605d40b5823500f6113c2268aa707fa33a203dc249033100be002800d0a4e05cc29f83af046a01ec22540158cbe00141a9863100a211542fb80150a4e05cc0bd854105be08ba00acca502ae00dc03e84a5001a1b1439586ff005e32a2008cca500fa00141a984a50cbe18c4006805102ae004422a85f7006e253c009c6c50e561bfc0178ca703450046002805102ae003404580b1013e004c4c1824f0bba177c19180bb00220054067808c8027027c002800d03fa091c184877303be004c04b408b811e094c12b85df011501460ab800d053e32ac02880dd070211d404e80e3044a195c030803b0352068412b8235011707f40be4061813a11d414f838102ae037400680d907862b241298c0108a50146655829f00a207c454e85451952255432b8ca5000227fa028ccab000a01f40ab805f003e195c65480610c2621442508cdd0116014426f80a1190d022e32a81d509890146655805f0cae055c0028061003e0d4c00585ef00a1012604e81f3034206ec11a85c4803b329403e84a504f232140db8157001a1f3415d801d00921ac2041cca50002055c00687cd19de08da03ec157197501ae114874b03a62c5202cc9050356029201ac15719760026002835302ae00343e6800902de1f8443b88550ff61f1c22e813b009622bc00f8035194a1294536404b8b92195420880071141002600281570bde1f6c3f9884f0f8211a409d800910f6195415f82e501a500260028157001a1f3400f865f194a06c4004864d14d9011e32b8157001a0c52022c00d0cae028a00dc01b001a255c2d98044801b0034643403f822a0332018c6f9005f1424286841900b100b62f88c8480571134227838909b500a62f98c848033167441f887515ce214a00ac8d508961d841fb858a801f0484652400d833a08c4655832b001e0a540bb82d904ca003426380f7008e0414018400d802a3294655808b017e06dc1958231001e0a54132800d05b208d4613801b0ee60354685842b005a33cc0148705011a0b44314802b089a115400c8765044d00ae16884a10226136c1fe844f08aa0066307872b0dfe068c65f85ef0421005665580150019003e655800d001e005632b8186801f003c00c8cab065602fc00d8231009600ac089803f157624d407b8015059d00ae1958231157a1c1408380f704d600560fb8192801f0064655808b065602fc00d800d0462037c025802b005e00fc3828015020e003a01fc113061900be655832b04622aec05389348057193c29781cf11f50066655832b017e08c44bf802b003213640e7808d18ea24d40354019801a32ac118802b0ee625fc19580bf0036) (ReplayFast.packedGroup 5 0x4c0018a71083217bc0074013800a0e0c078400f933e1fca001c35300fa1294003800d0f9a1fec43b88af009a1be44c940019956000c0008ca5000a19b400f81570872001c1d88c8705260c8448589af164a036c031857b034a01e2001c001194a10e40028cab03b619b400180d7190d001e6558007001e03ea003c007001e21340008ca5000a19b40ab833d190a28dc190890b135e0834207801300c6050c02e80db027a28243a04013800a001c007884d0002329419e8a370271003e6558b3f190a00940024009800a0a4c132806d1355001e0038009195600140c08663004221ec43a859d001730646524009909e001e002802906b611c416e8caa800b00146428b3d005200160028cdd000a01940058001194a011c655400580162f74003807d000a0b2c0048a70800b001c0048a711956003c0098b8503e6309c03e800d0f9a00141a98657194a129402686f90031004e00687cd000e003c6138295001201f401380111956004c30081f90a9e00542f787c110721d140da884f10ea09f4169813b0df61c0c34b87090d12300c11f8ab9150e29441a3815f02c60c3c1898205035a07140b881850a99005600781f9000a01f40ab84df03d6285405084a8802701f40088157001a1f3400283530cae329401b84a5009a00c2003c0090016055c45787fb098a00343e6800f184e0024005807d02ae005400888410ea205bc43b88550f8e08444fa82d3083209f409d86fb0dfa1c0c65580b7015e1a5c4e389b70d12001c00980b304c22284074830f029208fc2cf853500de04d200ac07d02ae07cc0b7887710aa106422e8cab002700343e6800506a6195c54a8ca4801f00240078475144e32a43188cbf195600141a98657194a004c0038a92802701f465284a50016003467d87cd001232a414b80230e5a1a242f787f30fb6235c107827b068e1a0c097808707b1003e65f800b17ba004c655800f0bde1f82007c013001600e40048035026e016c654807d001a1f34169800b001e1b2c34b85ef0215004e01c8009001601f400687cd0fe61f0441c87db10f60b4c655800f006a1b2c09b869709da21d2008c011005e1f02008c45d0039003e32a8a38801332ac0078c250cbe004423a8081001601f40048cbe8023007c652865f001e309409989ed0aea004400d81208023002c03e8cbf144e0022007c01f00bd002e007829f0016007c0f88ca50026005a005c00f053e002c54e801102b20182008c00f0016151414f8a9d12aa0054007829f00162a740088c8e801701f4009806506a6002c2518cdc8017004c007800b12b6337400ac001081a3292005c0130022002c652800104fd))) (q (ReplayFast.packedGroup 3 0x12944c986fb0df2271c35283b90826121c2cb80668023010c004c5ef001a001c1d88009033600442bd8013194a001465586630be2321443d806905cd004e0018001000a19b417c8072802302f40024009801232ac0028001000627e42f78a68801303040028001000606bc2f78cab0cc6045c2f88c850fb603fc1148321034a04b4004400f8ade03ba006ccab000a00040018007076202b433a89e3035e03c4643400380be00140918001833a000466e8005183201f42818cab000a272c6528003001a004c643400d80fa19242818a7102cd000e1a9807d194a12942818037000e0ec40028cab1396004400687cd190e) (q (ReplayFast.packedGroup 1 0x2c0048001114200345d04001801221dc0028001000606bc44a800708ba00344578419002210e41d8853301c6003c00987c702221f84652803302ce) (ReplayFast.packedGroup 0 0x9740d980050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h54 h59 h107 h115 h122 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4061,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z411 65),(R Z4131 u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1389,Z2276,Z3331⟩,⟨(R u70 Z661 70),Z1526,(R Z2433 u107 107),Z3763⟩,⟨Z895,Z1718,(R u54 Z2703 54),Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4077,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1210,Z2049,Z3246⟩,⟨⟨Z468,(R Z4147 u115 115),Z468,Z468⟩,Z1418,Z2329,Z3433⟩,⟨(R u71 Z723 71),Z1567,Z2484,Z3873⟩,⟨Z977,Z1749,(R u54 Z2767 54),Z3999⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4096 u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1292 u25 25) u58 58),Z2145,Z3274⟩,⟨⟨Z527,Z4163,Z527,Z527⟩,Z1466,Z2360,Z3570⟩,⟨Z787,Z1610,(R (R Z2588 u118 118) u122 122),Z3916⟩,⟨Z1034,Z1839,(R Z2854 u115 115),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4115,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,Z2232,Z3296⟩,⟨Z590,Z1494,Z2383,Z3691⟩,⟨Z847,(R u1 Z1647 1),Z2663,Z3944⟩,⟨(R u70 Z1095 70),Z1895,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,(R u71 Z2000 71),(R Z3104 u122 122)⟩,⟨⟨Z424,Z4135,Z424,Z424⟩,Z1402,(R (R Z2299 u41 41) u61 61),Z3339⟩,⟨(R u70 Z670 70),Z1531,Z2456,Z3787⟩,⟨Z905,Z1724,Z2745,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1246 121),Z2061,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z477,Z4151,Z477,Z477⟩,Z1422,Z2334,Z3462⟩,⟨(R u71 Z730 71),Z1572,(R u121 Z2522 121),Z3877⟩,⟨Z993,Z1773,Z2808,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4100,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1303,Z2161,Z3278⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,(R Z1477 u125 125),Z2365,Z3615⟩,⟨Z792,Z1614,(R (R Z2593 u118 118) u122 122),Z3923⟩,⟨Z1041,Z1848,Z2859,Z4027⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4119,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1373 u123 123),Z2241,Z3301⟩,⟨Z613,Z1511,Z2388,Z3712⟩,⟨Z872,(R u65 Z1676 65),Z2685,Z3952⟩,⟨Z1110,(R u6 Z1909 6),(R u59 (R u57 Z3010 57) 59),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,Z2005,Z3200⟩,⟨⟨Z437,Z4139,Z437,Z437⟩,Z1406,Z2306,Z3372⟩,⟨(R u70 Z677 70),Z1535,Z2461,Z3830⟩,⟨Z935,Z1731,(R (R Z2751 u118 118) u125 125),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1255 121),(R u121 Z2100 121),Z3264⟩,⟨⟨Z500,(R Z4155 u115 115),Z500,Z500⟩,(R (R Z1451 u25 25) u61 61),Z2339,Z3512⟩,⟨Z745,Z1578,(R Z2537 u115 115),Z3904⟩,⟨Z1002,Z1799,Z2817,Z4013⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4105,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1318 u122 122),(R Z2168 u122 122),Z3282⟩,⟨Z567,Z1481,Z2372,Z3619⟩,⟨(R u65 Z828 65),Z1620,Z2648,(R Z3927 u115 115)⟩,⟨(R Z1051 u69 69),Z1852,Z2903,Z4033⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4123 u107 107),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1377,Z2263,Z3306⟩,⟨Z622,Z1516,Z2410,Z3735⟩,⟨Z878,Z1687,Z2689,(R Z3959 u107 107)⟩,⟨(R u71 Z1142 71),(R u54 (R u6 Z1925 6) 54),(R u59 (R u57 Z3014 57) 59),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4073,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1198,Z2028,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,Z1414,(R Z2325 u125 125),Z3384⟩,⟨(R u71 Z714 71),Z1561,Z2472,Z3860⟩,⟨(R Z950 u115 115),Z1742,(R u54 Z2757 54),Z3994⟩⟩,⟨⟨⟨Z188,(R Z4092 u107 107),Z188,Z188⟩,(R u121 Z1261 121),Z2117,Z3270⟩,⟨⟨(R Z522 u107 107),Z4159,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1459,Z2356,Z3564⟩,⟨Z755,Z1585,Z2570,Z3910⟩,⟨Z1019,Z1825,Z2841,Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4109,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1322,Z2225,Z3292⟩,⟨Z577,Z1487,Z2378,Z3654⟩,⟨(R u65 Z835 65),Z1636,Z2654,Z3932⟩,⟨Z1057,Z1880,(R Z2911 u118 118),Z4037⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4127 u107 107),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1383,Z2268,Z3310⟩,⟨(R Z631 u69 69),Z1520,Z2418,Z3759⟩,⟨Z886,Z1704,(R Z2694 u115 115),(R Z3967 u115 115)⟩,⟨(R u71 Z1150 71),(R u70 Z1944 70),Z3096,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1158,(R u71 Z1993 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z412 65),Z4132,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1390,Z2280,Z3333⟩,⟨(R u70 Z664 70),Z1528,Z2435,Z3764⟩,⟨Z896,Z1720,Z2738,Z3976⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4078,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1212,Z2054,Z3247⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,Z1419,Z2330,Z3437⟩,⟨(R u71 Z726 71),Z1569,Z2485,Z3874⟩,⟨Z981,Z1751,(R u54 Z2768 54),Z4000⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4097,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1293 u25 25) u58 58),Z2150,Z3275⟩,⟨⟨Z550,Z4164,Z550,Z550⟩,Z1468,Z2361,Z3589⟩,⟨Z789,Z1611,(R (R Z2589 u118 118) u122 122),Z3918⟩,⟨Z1035,Z1841,(R Z2855 u115 115),Z4023⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4116,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1370 u123 123),Z2234,Z3297⟩,⟨Z596,Z1497,Z2384,Z3707⟩,⟨Z854,(R u65 Z1670 65),Z2665,Z3946⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R u59 (R u57 Z3001 57) 59),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1174,(R u71 Z2002 71),Z3158⟩,⟨⟨Z431,Z4136,Z431,Z431⟩,Z1403,(R (R Z2302 u41 41) u61 61),Z3341⟩,⟨(R u70 Z673 70),Z1532,Z2457,Z3827⟩,⟨Z925,Z1725,(R (R Z2747 u118 118) u125 125),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1249 121),Z2063,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,Z1427,Z2335,Z3467⟩,⟨(R u71 Z732 71),Z1573,(R u121 Z2523 121),Z3878⟩,⟨Z994,(R (R Z1796 u107 107) u115 115),Z2811,Z4005⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4101,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1306,(R Z2164 u122 122),Z3279⟩,⟨Z560,(R Z1478 u125 125),Z2367,Z3616⟩,⟨(R u65 Z821 65),Z1617,Z2613,Z3924⟩,⟨Z1043,Z1849,Z2884,Z4028⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4120,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1374 u123 123),Z2242,Z3302⟩,⟨Z616,Z1512,Z2393,Z3713⟩,⟨Z873,(R u65 Z1681 65),Z2686,Z3954⟩,⟨(R u7 Z1124 7),(R u6 Z1912 6),(R u59 (R u57 Z3011 57) 59),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4070,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1191,Z2016,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z440,Z4140,Z440,Z440⟩,Z1408,Z2311,Z3373⟩,⟨(R u70 Z679 70),Z1536,Z2462,Z3831⟩,⟨(R Z947 u115 115),Z1733,(R Z2752 u125 125),Z3989⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,(R u121 Z1257 121),(R u121 Z2107 121),Z3266⟩,⟨⟨Z503,(R Z4156 u115 115),Z503,Z503⟩,(R (R Z1453 u25 25) u61 61),Z2341,Z3524⟩,⟨Z749,Z1579,Z2541,Z3905⟩,⟨Z1003,Z1820,Z2834,Z4015⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4106,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1319 u122 122),(R Z2169 u122 122),Z3283⟩,⟨Z572,Z1482,Z2374,Z3620⟩,⟨(R u65 Z830 65),Z1624,Z2650,(R Z3928 u115 115)⟩,⟨(R Z1053 u69 69),Z1860,(R Z2906 u118 118),Z4034⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4124 u107 107),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1378,Z2264,Z3307⟩,⟨Z625,Z1517,Z2411,Z3737⟩,⟨Z880,Z1693,Z2690,(R Z3960 u107 107)⟩,⟨(R u71 Z1144 71),(R u70 Z1935 70),(R u59 (R u57 Z3015 57) 59),(R Z4053 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4074,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1200,Z2034,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,Z1415,(R Z2326 u125 125),Z3385⟩,⟨(R u71 Z717 71),Z1562,Z2479,Z3861⟩,⟨Z951,Z1743,(R u54 Z2758 54),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z189,Z4093,Z189,Z189⟩,Z1263,(R (R Z2138 u41 41) u58 58),Z3271⟩,⟨⟨(R Z524 u107 107),Z4160,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1460,Z2357,Z3566⟩,⟨Z758,Z1586,Z2571,Z3912⟩,⟨Z1022,Z1828,Z2846,Z4019⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4111,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1349,Z2227,Z3293⟩,⟨Z578,Z1488,Z2379,Z3656⟩,⟨(R u65 Z837 65),Z1637,Z2657,Z3934⟩,⟨(R u70 Z1086 70),Z1886,(R u121 Z2942 121),(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4128 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1386,Z2269,Z3317⟩,⟨(R u6 Z638 6),Z1522,Z2422,Z3760⟩,⟨Z889,Z1705,(R Z2696 u115 115),(R Z3968 u115 115)⟩,⟨(R u71 Z1152 71),(R u70 Z1946 70),Z3097,(R Z4057 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1163,(R u71 Z1994 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z417,Z4133,Z417,Z417⟩,Z1392,Z2285,Z3335⟩,⟨(R u70 Z667 70),Z1529,Z2442,Z3776⟩,⟨Z898,Z1721,Z2739,Z3978⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4079,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1213,Z2059,Z3257⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,Z1420,Z2332,Z3439⟩,⟨(R u71 Z727 71),Z1570,Z2486,Z3875⟩,⟨Z984,Z1752,Z2806,Z4001⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4098,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1297,Z2154,Z3276⟩,⟨⟨Z552,Z4165,Z552,Z552⟩,Z1471,Z2362,Z3591⟩,⟨Z790,Z1612,(R Z2591 u122 122),(R Z3919 u107 107)⟩,⟨Z1037,Z1846,(R Z2857 u115 115),Z4024⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4117 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1371 u123 123),Z2236,Z3299⟩,⟨Z599,Z1509,Z2385,Z3708⟩,⟨Z856,(R u65 Z1673 65),Z2666,Z3948⟩,⟨(R u70 Z1100 70),(R Z1901 u69 69),(R u59 (R u57 Z3002 57) 59),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4067 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1178,(R u71 Z2003 71),(R u54 Z3178 54)⟩,⟨⟨Z433,Z4137,Z433,Z433⟩,Z1404,Z2303,Z3351⟩,⟨(R u70 Z674 70),Z1533,Z2458,Z3828⟩,⟨Z926,Z1727,(R (R Z2748 u118 118) u125 125),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4084 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1251 121),(R u121 Z2096 121),(R Z3262 u123 123)⟩,⟨⟨Z480,(R Z4153 u115 115),Z480,Z480⟩,Z1428,Z2336,Z3509⟩,⟨Z735,Z1575,(R u121 Z2531 121),Z3879⟩,⟨Z998,(R (R Z1797 u107 107) u115 115),Z2812,Z4007⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4102,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1307,(R Z2166 u122 122),Z3280⟩,⟨Z563,(R Z1479 u125 125),Z2369,Z3617⟩,⟨(R u65 Z824 65),Z1618,(R Z2617 u49 49),Z3925⟩,⟨Z1045,Z1850,Z2890,Z4030⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4121,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,Z2261,Z3303⟩,⟨Z618,Z1513,Z2394,Z3715⟩,⟨Z875,(R u65 Z1682 65),Z2687,Z3956⟩,⟨Z1132,(R u6 Z1918 6),(R u59 (R u57 Z3012 57) 59),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4071 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,Z2019,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z451,(R Z4141 u115 115),Z451,Z451⟩,Z1410,Z2317,Z3378⟩,⟨Z682,Z1537,Z2465,Z3832⟩,⟨(R Z948 u115 115),Z1736,(R u54 Z2754 54),Z3991⟩⟩,⟨⟨⟨Z164,Z4090,Z164,Z164⟩,(R u121 Z1258 121),(R u121 Z2109 121),Z3267⟩,⟨⟨Z506,(R Z4157 u115 115),Z506,Z506⟩,Z1455,Z2342,Z3543⟩,⟨Z751,Z1581,(R u54 Z2560 54),Z3906⟩,⟨Z1004,Z1823,Z2835,Z4016⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4107 u115 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1320 u122 122),Z2223,Z3284⟩,⟨Z574,Z1485,Z2376,Z3632⟩,⟨(R u65 Z832 65),Z1628,Z2651,Z3930⟩,⟨(R Z1054 u69 69),Z1866,(R Z2907 u118 118),Z4035⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4125 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1380,Z2265,Z3308⟩,⟨(R Z627 u69 69),Z1518,Z2412,Z3756⟩,⟨Z882,Z1695,Z2691,Z3964⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),(R Z3078 u58 58),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4075,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1204,Z2038,Z3211⟩,⟨⟨Z463,Z4145,Z463,Z463⟩,Z1416,(R Z2327 u125 125),Z3408⟩,⟨(R u71 Z720 71),Z1564,Z2482,Z3866⟩,⟨Z975,Z1744,(R u54 Z2764 54),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z190,Z4094,Z190,Z190⟩,Z1269,(R (R Z2140 u41 41) u58 58),Z3272⟩,⟨⟨(R Z525 u107 107),Z4161,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1462,Z2358,Z3568⟩,⟨Z771,Z1587,Z2577,Z3913⟩,⟨(R Z1027 u5 5),Z1836,Z2847,Z4020⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4113 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1353,Z2228,Z3294⟩,⟨Z579,Z1492,Z2381,Z3658⟩,⟨Z840,Z1638,Z2659,Z3936⟩,⟨(R u70 Z1089 70),Z1889,(R u121 Z2943 121),Z4040⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4129 u107 107),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1387,(R Z2271 u107 107),Z3319⟩,⟨(R u6 Z644 6),Z1523,Z2424,Z3761⟩,⟨Z892,Z1707,(R Z2697 u115 115),Z3970⟩,⟨(R u71 Z1153 71),(R u70 Z1949 70),Z3098,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1168,(R u71 Z1999 71),(R Z3103 u123 123)⟩,⟨⟨Z421,(R Z4134 u115 115),Z421,Z421⟩,Z1393,(R (R Z2297 u41 41) u61 61),Z3337⟩,⟨(R u70 Z668 70),Z1530,Z2444,Z3780⟩,⟨Z902,Z1722,Z2742,Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4080 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1214,Z2060,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z473,Z4150,Z473,Z473⟩,Z1421,Z2333,Z3441⟩,⟨(R u71 Z729 71),Z1571,(R u121 Z2519 121),Z3876⟩,⟨Z988,Z1754,Z2807,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4099,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1301,Z2158,Z3277⟩,⟨⟨Z553,Z4166,Z553,Z553⟩,(R Z1476 u125 125),Z2363,Z3596⟩,⟨Z791,Z1613,(R (R Z2592 u118 118) u122 122),(R Z3920 u107 107)⟩,⟨Z1039,Z1847,(R Z2858 u115 115),(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4118,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1372 u123 123),Z2238,Z3300⟩,⟨(R Z601 u5 5),Z1510,Z2386,Z3710⟩,⟨Z860,(R u65 Z1675 65),Z2684,Z3950⟩,⟨(R Z1105 u118 118),Z1905,(R u59 (R u57 Z3003 57) 59),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1181,(R u71 Z2004 71),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z434,Z4138,Z434,Z434⟩,Z1405,Z2304,Z3353⟩,⟨(R u70 Z676 70),Z1534,Z2460,Z3829⟩,⟨Z929,Z1730,(R (R Z2750 u118 118) u125 125),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4085,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1252 121),(R u121 Z2098 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z481,(R Z4154 u115 115),Z481,Z481⟩,(R (R Z1450 u25 25) u61 61),Z2337,Z3510⟩,⟨Z739,Z1576,(R u121 Z2532 121),Z3881⟩,⟨Z1001,(R (R Z1798 u107 107) u115 115),Z2813,Z4009⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4103 u107 107),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1317 u122 122),(R Z2167 u122 122),Z3281⟩,⟨Z566,(R Z1480 u125 125),Z2371,Z3618⟩,⟨(R u65 Z826 65),Z1619,Z2647,Z3926⟩,⟨Z1048,Z1851,Z2891,Z4032⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4122,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1376,Z2262,Z3305⟩,⟨Z619,Z1514,Z2395,Z3733⟩,⟨Z876,(R u65 Z1684 65),Z2688,Z3958⟩,⟨(R u71 Z1139 71),(R u6 Z1923 6),(R u59 (R u57 Z3013 57) 59),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1196,Z2025,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z457,Z4142,Z457,Z457⟩,Z1411,(R Z2323 u125 125),Z3382⟩,⟨Z709,Z1539,Z2467,Z3854⟩,⟨(R Z949 u115 115),Z1741,(R u54 Z2755 54),Z3993⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,(R u121 Z1260 121),(R Z2112 u107 107),Z3268⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1457,Z2346,Z3563⟩,⟨Z752,Z1584,(R (R Z2565 u49 49) u58 58),Z3908⟩,⟨Z1013,Z1824,Z2840,Z4017⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4108,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1321 u122 122),Z2224,Z3291⟩,⟨Z575,Z1486,Z2377,Z3653⟩,⟨(R u65 Z834 65),Z1635,Z2653,Z3931⟩,⟨(R Z1056 u69 69),(R Z1875 u5 5),(R Z2909 u118 118),Z4036⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4126 u107 107) u115 115),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1381,Z2266,Z3309⟩,⟨(R Z628 u69 69),Z1519,Z2416,Z3758⟩,⟨Z884,Z1696,Z2693,Z3966⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),Z3095,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4076,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1207,Z2042,Z3245⟩,⟨⟨Z466,Z4146,Z466,Z466⟩,Z1417,(R Z2328 u125 125),Z3425⟩,⟨(R u71 Z721 71),Z1565,Z2483,Z3868⟩,⟨Z976,Z1745,(R u54 Z2765 54),Z3997⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4095,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),Z3273⟩,⟨⟨(R Z526 u107 107),Z4162,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1465,Z2359,Z3569⟩,⟨Z786,Z1609,Z2583,Z3914⟩,⟨Z1032,Z1837,(R Z2853 u115 115),Z4021⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4114,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1354,Z2230,Z3295⟩,⟨Z580,Z1493,Z2382,Z3661⟩,⟨Z845,Z1639,Z2660,Z3938⟩,⟨(R u70 Z1091 70),Z1892,(R u121 Z2944 121),Z4041⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4130 u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1388,(R Z2274 u107 107),Z3320⟩,⟨(R u6 Z651 6),Z1525,(R Z2430 u107 107),Z3762⟩,⟨Z894,Z1716,Z2700,Z3972⟩,⟨(R u71 Z1155 71),(R u71 Z1988 71),(R (R Z3099 u122 122) u123 123),Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
