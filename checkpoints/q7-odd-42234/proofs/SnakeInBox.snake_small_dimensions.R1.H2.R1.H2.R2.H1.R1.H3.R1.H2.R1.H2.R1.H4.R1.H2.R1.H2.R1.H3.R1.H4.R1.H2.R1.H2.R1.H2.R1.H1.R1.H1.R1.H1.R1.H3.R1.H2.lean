import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2439461 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3375413) (lf 17314627618) (lf 17314627618)) (lf 103916265447573) (lf 14966989007) (lf 130307900137643)) (node (node (lf 1946378261) (lf 3457393) (lf 1946378261) (lf 1946378261)) (lf 106115557187765) (lf 729161) (lf 140203907735787)) (node (node (lf 810742502202319010) (lf 1785946) (lf 810742502202319010) (lf 810742502202319010)) (lf 9445602264933595545760) (lf 8523604059) (lf 17114800375)) (node (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 6778560549) (lf 141304358904001))) (node (node (node (lf 13691617436) (lf 3391811) (lf 13691617436) (lf 13691617436)) (lf 66524816023593) (lf 132505178595533) (lf 59930565189709)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 136354476007636) (lf 9372026984762366017710)) (node (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 53332690018337) (lf 8389615723)) (node (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (lf 58829040083011) (lf 108203214782563297027211302) (lf 9482761497348356702400))) (node (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (lf 34638576050203) (lf 680003) (lf 130307900350637)) (node (node (lf 105563922088092) (lf 1376296) (lf 105563922088092) (lf 105563922088092)) (lf 140200686117039) (lf 120410684874907) (lf 141303419347121)) (node (node (lf 32438613270563) (lf 116561655005256) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 17248821457) (lf 17249050813)) (node (lf 132504104607919) (lf 129207314768067) (lf 7584145481) (lf 3211529))) (node (node (node (lf 155037179543579) (lf 3408225) (lf 155037179543579) (lf 155037179543579)) (lf 1548349) (lf 14564368581) (lf 1957999)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 16980287693) (lf 811059)) (node (node (lf 1053937981860438178) (lf 136353669906516) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912860231) (lf 15504023779) (lf 140204310388927)) (node (lf 12550824099) (lf 1712333) (lf 13282196226605658472488) (lf 3490073)))) (node (node (node (node (lf 13020446866) (lf 3522869) (lf 13020446866) (lf 13020446866)) (lf 846777897163571348) (lf 16040714443) (lf 129207851638955)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 6510288981) (lf 132507192058063)) (node (node (lf 1026919682631073957) (lf 1917034) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1597507) (lf 123710025195727) (lf 2039929)) (node (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 130307497681061) (lf 141304224751809))) (node (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (lf 136902151184565) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 52232909905995) (lf 9372022478413690945710)) (node (node (lf 97318121824393) (lf 139650460008506) (lf 97318121824393) (lf 97318121824393)) (lf 15235375299) (lf 12986944728738332016672) (lf 8523833435)) (node (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 135805189808295) (lf 3219847))) (node (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124557991190806554) (lf 14295916691) (lf 132507057823949)) (node (node (lf 3422871587) (lf 116559507521576) (lf 3422871587) (lf 3422871587)) (lf 864796144299262110) (lf 16980386011) (lf 1085498367919390896)) (node (node (lf 10994736874783114616866) (lf 126457259802696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 141302345375905) (lf 69826438225983)) (node (lf 132504104607913) (lf 1679437) (lf 6912811049) (lf 3195149))) (node (node (node (lf 102814874558611) (lf 3539297) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 972894631594852500) (lf 69826572574823)) (node (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389105) (lf 1135030266031145116) (lf 2023635)) (node (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 15772475619) (lf 1153061708850118846)) (node (lf 33538661834789) (lf 1941709) (lf 61030211084363) (lf 3244315)))) (node (node (node (node (lf 1376393) (lf 3277117) (lf 1376393) (lf 1376393)) (lf 1515577) (lf 8781650092566125297862) (lf 1062978719843958954)) (node (node (lf 1286299) (lf 3375481) (lf 1286299) (lf 1286299)) (lf 139100906021021) (lf 66526963769417) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 2080894) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 140202833862815) (lf 136905775325369)) (node (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (lf 972891882211819716) (lf 129757741858980) (lf 141303956250849))) (node (node (node (lf 14161191059) (lf 3162443) (lf 14161191059) (lf 14161191059)) (lf 136352328261812) (lf 1008921229322191048) (lf 68726792429613)) (node (node (lf 6509830173) (lf 3359103) (lf 6509830173) (lf 6509830173)) (lf 69823350956091) (lf 104576584825607806998102042) (lf 7583965233)) (node (node (lf 101716705222793) (lf 123158187999296) (lf 101716705222793) (lf 101716705222793)) (lf 46734412128323) (lf 123710025179345) (lf 8255135803)) (node (lf 62126769446959) (lf 120410416455883) (lf 1108012517094375590) (lf 3326211))) (node (node (node (lf 270357) (lf 3359067) (lf 270357) (lf 270357)) (lf 105015911276699) (lf 1744981) (lf 139104127590605)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 14698586269) (lf 1007735)) (node (node (lf 102815948431523) (lf 138551887888456) (lf 102815948431523) (lf 102815948431523)) (lf 954875284611965122) (lf 7181475939) (lf 14093884496544365527102)) (node (lf 1466419) (lf 5436448837) (lf 8121000009) (lf 3326221))) (node (node (node (lf 120409073901723) (lf 3178857) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 6510288981) (lf 69826572574767)) (node (node (lf 125905424130211) (lf 131953475846196) (lf 125905424130211) (lf 125905424130211)) (lf 106115557171377) (lf 1826911) (lf 1728691)) (node (node (lf 7315365933) (lf 136354072559706) (lf 7315365933) (lf 7315365933)) (lf 126457663250626) (lf 15772442787) (lf 141304359002361)) (node (lf 11363464596172608782356) (lf 6376005711) (lf 109412288176133265261609034) (lf 3162411)))) (node (node (node (node (lf 147339658756124) (lf 3408193) (lf 147339658756124) (lf 147339658756124)) (lf 3825639465) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 12684861589) (lf 3473785) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 126455515512999) (lf 119859250413626) (lf 126455515512999) (lf 126455515512999)) (lf 97322144410151951708749891) (lf 1008928926708908190) (lf 1153058410315055288)) (node (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (lf 972891882211819656) (lf 1892455) (lf 9482770506747171700960))) (node (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (lf 34638710399027) (lf 696403) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 3473791) (lf 106113677910173) (lf 106113677910173)) (lf 1432213954964701230) (lf 14698569883) (lf 132507192107185)) (node (node (lf 828755251310133384) (lf 131954281152576) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042054213) (lf 141302345490593) (lf 208915598884924)) (node (lf 106114751783085) (lf 129207314784459) (lf 8121016421) (lf 3514795))) (node (node (node (lf 10330573028833030733832) (lf 3211615) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 855787295844221082) (lf 1531272257522401300) (lf 8855504637150434525356)) (node (node (lf 12013854883) (lf 138549740404776) (lf 12013854883) (lf 12013854883)) (lf 35738356228129) (lf 16980386005) (lf 1007715)) (node (node (lf 129204361715875) (lf 125358553464916) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 6913024067) (lf 141304358953151)) (node (lf 1378133375302656034) (lf 13758980293) (lf 8121098281) (lf 3260687))) (node (node (node (lf 981886983952629915) (lf 3457387) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311901) (lf 6510288969) (lf 69826438291535)) (node (node (lf 99517413531813) (lf 1523770) (lf 99517413531813) (lf 99517413531813)) (lf 141300197695649) (lf 6510338127) (lf 991351)) (node (node (lf 15906218155) (lf 126458870415456) (lf 15906218155) (lf 15906218155)) (lf 4899528773) (lf 6778806341) (lf 141304358969585)) (node (lf 101716973740197) (lf 7449731143) (lf 109412288176132714901618730) (lf 3178801))))) (node (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (lf 101716973625493) (lf 16040730831) (lf 131407411962059)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (lf 106115557187757) (lf 991321) (lf 132507192090831)) (node (node (lf 1026915284316102818) (lf 1835104) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933595480224) (lf 69825364451407) (lf 16712130791)) (node (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 59930162274341) (lf 141304358772929))) (node (node (node (lf 18120032302) (lf 3178821) (lf 18120032302) (lf 18120032302)) (lf 8120705081) (lf 123709085573321) (lf 59930565189677)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 136354006204616) (lf 8855513644349823500462)) (node (node (lf 101716168335525) (lf 131953878499386) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 53332689952801) (lf 8389615707)) (node (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 135805726941383) (lf 3162371))) (node (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (lf 94905178124558541550665770) (lf 6107586627) (lf 139104127639757)) (node (node (lf 123156108132508) (lf 102265856147496) (lf 123156108132508) (lf 123156108132508)) (lf 140200686117023) (lf 999919527894007962) (lf 132507057660081)) (node (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 15101206689) (lf 16980484285)) (node (lf 106114751766697) (lf 981897982156300482) (lf 7584145449) (lf 3227913))) (node (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 14564368533) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (lf 11806208974138999439392) (lf 16980287645) (lf 679987)) (node (node (lf 1053944579064430763) (lf 138552693194836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027736546106405347394) (lf 15772459235) (lf 140204310257855)) (node (lf 12550824083) (lf 15906513101) (lf 13282196226605524254760) (lf 3522841)))) (node (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (lf 828761849185206420) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 3506547) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 66526426865737) (lf 132507192058031)) (node (node (lf 1324083581899038754) (lf 1966192) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4765294659) (lf 140202833862875) (lf 1693419988264353848)) (node (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (lf 114912455598217) (lf 125909316706469) (lf 141304224686305))) (node (node (node (lf 13825851550) (lf 3211591) (lf 13825851550) (lf 13825851550)) (lf 136901614280873) (lf 132505178579145) (lf 68727060930637)) (node (node (lf 999903581619609754) (lf 3473789) (lf 999903581619609754) (lf 999903581619609754)) (lf 9298023808193998979228) (lf 12765696389844703002698) (lf 1974385)) (node (node (lf 101716168335497) (lf 109964048269376) (lf 101716168335497) (lf 101716168335497)) (lf 8338874188302428700867) (lf 1585320401054597152) (lf 8523833403)) (node (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 1108016365720846534) (lf 3227907))) (node (node (node (lf 98966516703378) (lf 3408215) (lf 98966516703378) (lf 98966516703378)) (lf 105016045559979) (lf 14698569923) (lf 132507057823917)) (node (node (lf 3422904355) (lf 119858042454056) (lf 3422904355) (lf 3422904355)) (lf 1144019871287689390) (lf 15101288605) (lf 9445818464107209818288)) (node (node (lf 96218878664867) (lf 128656283091016) (lf 96218878664867) (lf 96218878664867)) (lf 125907840344261) (lf 9445746397715736690848) (lf 14093884496544902529118)) (node (lf 864788446912544936) (lf 5436448843) (lf 8121098341) (lf 3244301))) (node (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 6376071251) (lf 62129856897103)) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389089) (lf 1135030266031079580) (lf 2023603)) (node (node (lf 3288703013) (lf 126458467762266) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 15504007363) (lf 1153061708849987774)) (node (lf 33538661834773) (lf 1695823) (lf 59930565173323) (lf 3277083)))) (node (node (node (node (lf 1638537) (lf 3277119) (lf 1638537) (lf 1638537)) (lf 35737953542185) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 3408249) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 6510288969) (lf 131407411994831)) (node (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 140202699612367) (lf 141303956054201)) (node (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 125909249589412) (lf 141303956250817))) (node (node (node (lf 12013756563) (lf 3195211) (lf 12013756563) (lf 12013756563)) (lf 136351858458792) (lf 1080987069898670284) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 3383707) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 14967070923) (lf 13577312605488510795824)) (node (node (lf 6789194545579406164104) (lf 125357211287616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 123710025179297) (lf 2072701)) (node (lf 62126769446957) (lf 129206509478091) (lf 1108016365720617126) (lf 3350935))) (node (node (node (lf 466977) (lf 3391835) (lf 466977) (lf 466977)) (lf 105015911211163) (lf 1531272257522516036) (lf 139104127590573)) (node (node (lf 12013838499) (lf 128654135607336) (lf 12013838499) (lf 12013838499)) (lf 1581121) (lf 16980336845) (lf 974947)) (node (node (lf 129204227498147) (lf 139651399532616) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878649893058) (lf 6778806339) (lf 14093884494345342271550)) (node (lf 3959857203) (lf 7315529805) (lf 8120999977) (lf 3162383))) (node (node (node (lf 120409073868947) (lf 3309929) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 5973385289) (lf 69826438324327)) (node (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (lf 106115557171361) (lf 6510338139) (lf 135255098540210)) (node (node (lf 11879686315) (lf 138553095848026) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 8634112179769926238370) (lf 141304359002353)) (node (lf 11363446580124630417428) (lf 7449747535) (lf 109412288176133265261609002) (lf 3195179)))) (node (node (node (node (lf 1417373) (lf 3440961) (lf 1417373) (lf 1417373)) (lf 66524279119913) (lf 62128917192781) (lf 62129722712141)) (node (node (lf 1286293) (lf 3506553) (lf 1286293) (lf 1286293)) (lf 139101174472861) (lf 136903762026697) (lf 140203773452495)) (node (node (lf 126455515504802) (lf 123157785346106) (lf 126455515504802) (lf 126455515504802)) (lf 13356277955) (lf 1144037465621479582) (lf 136905708208312)) (node (node (lf 11879702695) (lf 131957099724906) (lf 11879702695) (lf 11879702695)) (lf 972891882211803272) (lf 6913024071) (lf 9482770506747171569856))) (node (node (node (lf 3557007381) (lf 3211601) (lf 3557007381) (lf 3557007381)) (lf 34638710399003) (lf 6107603027) (lf 132507057873069)) (node (node (lf 123705863954589) (lf 3506559) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405487) (lf 14698504347) (lf 141303419363537)) (node (node (lf 828759099802173576) (lf 136352327729216) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042086981) (lf 15101272273) (lf 1711436586065690684)) (node (lf 132503030849709) (lf 120410416439491) (lf 6913040457) (lf 3547567))) (node (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 119311307530437) (lf 9298240007368015970476)) (node (node (lf 15235080355) (lf 139649252048936) (lf 15235080355) (lf 15235080355)) (lf 35738222010401) (lf 15101239453) (lf 1007699)) (node (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 5302198343) (lf 6913024035) (lf 141304358887647)) (node (lf 12550840499) (lf 1679563) (lf 7583899689) (lf 3293455))) (node (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 8120967257) (lf 69826438291503)) (node (node (lf 125905692598437) (lf 1572928) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 8523620447) (lf 8523800679)) (node (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 5436416069) (lf 6778806309) (lf 141304358969569)) (node (lf 101716973740181) (lf 7449862223) (lf 131407546245323) (lf 3244337))))) (node (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (lf 103915996881045) (lf 13893198023) (lf 131407411962027)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 106115557187741) (lf 53332287332425) (lf 132507192090799)) (node (node (lf 1026919682362613922) (lf 1867876) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9445602264933327044768) (lf 8523604047) (lf 17114783975)) (node (node (lf 15906349229) (lf 126459138850916) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 13134568224772871192612) (lf 141304224751857))) (node (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (lf 8120639529) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401697948) (lf 136354476007624) (lf 9372026984762365821102)) (node (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (lf 14161600707) (lf 1585320401457315920) (lf 8389615675)) (node (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 135805726941351) (lf 3187075))) (node (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 94905178124558541550665754) (lf 14698586323) (lf 139104127639725)) (node (node (lf 123158188531868) (lf 105564391079976) (lf 123158188531868) (lf 123158188531868)) (lf 140200551866543) (lf 15101288661) (lf 1153054011731837136)) (node (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 17248821409) (lf 140754468831420)) (node (lf 132503030833321) (lf 1053955576194228418) (lf 8121016393) (lf 3293449))) (node (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 55528894275619) (lf 116560312827956) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421881) (lf 1135030266031145164) (lf 13651140118577370775602)) (node (node (lf 1053944578930204834) (lf 139652204838996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 15369789635) (lf 140203773386943)) (node (lf 837768498751226002) (lf 1679557) (lf 1925227) (lf 3162395)))) (node (node (node (node (lf 4899282953) (lf 3391803) (lf 4899282953) (lf 4899282953)) (lf 846776247694688404) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 3539315) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 5973385289) (lf 140203907735759)) (node (node (lf 96218610196643) (lf 2031736) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 123710025195679) (lf 141303956299993)) (node (node (lf 4228259887) (lf 138553766936676) (lf 4228259887) (lf 4228259887)) (lf 119310502109321) (lf 130307497435301) (lf 141304224686273))) (node (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 136902151184553) (lf 132506252353741) (lf 68727060930605)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 12765696389844703002650) (lf 62129856946257)) (node (node (lf 101716705222821) (lf 116561118134336) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 15101321433) (lf 8255266907)) (node (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519692063703115) (lf 1108016365720846502) (lf 3260675))) (node (node (node (lf 116558702747794) (lf 3424599) (lf 116558702747794) (lf 116558702747794)) (lf 105016045559963) (lf 14698569875) (lf 139104396091597)) (node (node (lf 6644129827) (lf 123156577386536) (lf 6644129827) (lf 6644129827)) (lf 1144019871287689374) (lf 14698586317) (lf 1153054011731607728)) (node (node (lf 102816082665643) (lf 131954818023496) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 1859683) (lf 14093884496544902529086)) (node (lf 1080961229026328744) (lf 5167996997) (lf 7584129097) (lf 3260685))) (node (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 12618104422856315781190) (lf 62129856897071)) (node (node (lf 95119098552483) (lf 126455917625396) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744825) (lf 1135026967093543068) (lf 1859795)) (node (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 113263121064130) (lf 15504007331) (lf 1153061708313116862)) (node (lf 33538930286613) (lf 5436465227) (lf 61030076801099) (lf 3211553)))) (node (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (lf 4362543157) (lf 53331750412361) (lf 1941613)) (node (node (lf 12684894365) (lf 3424633) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 8120967257) (lf 131407411994799)) (node (node (lf 95668787273890) (lf 109963645616186) (lf 95668787273890) (lf 95668787273890)) (lf 5570650179) (lf 140202699612319) (lf 140754200477912)) (node (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 936859236700815496) (lf 1062975421309026468) (lf 141303956119745))) (node (node (node (lf 14161240211) (lf 3244363) (lf 14161240211) (lf 14161240211)) (lf 136352328261800) (lf 1080987069898653896) (lf 132507057873125)) (node (node (lf 6510092321) (lf 3408255) (lf 6510092321) (lf 6510092321)) (lf 69823216705583) (lf 14967070875) (lf 141303419363565)) (node (node (lf 828759099802173604) (lf 126456722931776) (lf 828759099802173604) (lf 828759099802173604)) (lf 55531042021443) (lf 141302345490641) (lf 208915598884972)) (node (lf 62126769446953) (lf 120410282221763) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 3825475605) (lf 3440987) (lf 3825475605) (lf 3825475605)) (lf 102816351084699) (lf 1531272257522515988) (lf 9298240007368016167116)) (node (node (lf 15235063971) (lf 131952670539816) (lf 15235063971) (lf 15235063971)) (lf 35738356260921) (lf 16980336797) (lf 974931)) (node (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839618) (lf 6778806307) (lf 115457101795695841518534718)) (node (lf 3557187619) (lf 7315497029) (lf 6778593321) (lf 3211535))) (node (node (node (lf 837756402579759250) (lf 3359083) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 8120901717) (lf 69826438324303)) (node (node (lf 125905692565667) (lf 138550545711156) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728441) (lf 53332690034767) (lf 2023543)) (node (node (lf 11611234469) (lf 139652607492186) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 1876069) (lf 141304359002337)) (node (lf 11363464594523139899412) (lf 5302214727) (lf 109411845445267746617638954) (lf 3244331)))) (node (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (lf 8120639541) (lf 62128917192777) (lf 62129722712109)) (node (node (lf 1548445) (lf 3539321) (lf 1548445) (lf 1548445)) (lf 139100905971885) (lf 136904298930377) (lf 140203773452463)) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 1144037465621381278) (lf 140754200232120)) (node (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 7449927751) (lf 9482770506746634698944))) (node (node (node (lf 5704491029) (lf 3342673) (lf 5704491029) (lf 5704491029)) (lf 33539064487963) (lf 5704933443) (lf 139104127639781)) (node (node (lf 123708011454623) (lf 3539327) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 122610245066955) (lf 141303419363505)) (node (node (lf 828759099802157192) (lf 138551351017536) (lf 828759099802157192) (lf 828759099802157192)) (lf 11953868503918762827842) (lf 17248821465) (lf 208915598770236)) (node (lf 106114751783081) (lf 129206509461699) (lf 6913040425) (lf 3383707))) (node (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 14295916693) (lf 9298226494919463764140)) (node (node (lf 12013887651) (lf 1474612) (lf 12013887651) (lf 12013887651)) (lf 11806208975238779568176) (lf 16980385997) (lf 1007667)) (node (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (lf 6912811079) (lf 7181459523) (lf 141304358887615)) (node (lf 12148170915) (lf 15906480331) (lf 8120770601) (lf 3326223))) (node (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 794713) (lf 110620845065368920025317422)) (node (node (lf 125906229469349) (lf 1638472) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 69825498701903) (lf 1040503)) (node (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 59930162520133) (lf 141304358969537)) (node (lf 99517816152213) (lf 14027448523) (lf 131407546245291) (lf 3309873))))) (node (node (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (lf 846777897163571364) (lf 14966972619) (lf 131407411765419)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 139101174472891) (lf 66526963769429) (lf 140203907735783)) (node (node (lf 1026919682631049378) (lf 1884262) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602263833815416992) (lf 12913288357932669026382) (lf 139654621749478)) (node (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125705) (lf 130307497681093) (lf 141304224751841))) (node (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (lf 106115288703145) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 1794139) (lf 9372026984762097385646)) (node (node (lf 101716705222823) (lf 138550948364346) (lf 101716705222823) (lf 101716705222823)) (lf 15235342531) (lf 1585320401457315872) (lf 8523833451)) (node (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 131407143297191) (lf 3195139))) (node (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 94905178115550791936065562) (lf 14295916739) (lf 139104396091621)) (node (node (lf 1335331) (lf 109962437656616) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 15101288653) (lf 1153054011731837104)) (node (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 123709622460577) (lf 2089087)) (node (lf 132504104607917) (lf 1053962173398221003) (lf 8121016361) (lf 3178765))) (node (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 14295802005) (lf 62129856929839)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 1008926177527169180) (lf 2023651)) (node (node (lf 1053944579064422562) (lf 123159932829786) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 15369789603) (lf 1153061708850118878)) (node (lf 1482805) (lf 15906480325) (lf 61030211084387) (lf 3195163)))) (node (node (node (node (lf 145140367032329) (lf 3522875) (lf 145140367032329) (lf 145140367032329)) (lf 846777897163456660) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 8120901717) (lf 140203907735727)) (node (node (lf 127004935774371) (lf 2064508) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 140202833862863) (lf 141303956299961)) (node (node (lf 7449485359) (lf 139653278580836) (lf 7449485359) (lf 7449485359)) (lf 119311039013001) (lf 129757741859012) (lf 141304224555201))) (node (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (lf 105565532881064) (lf 132506252353737) (lf 68726792429645)) (node (node (lf 4362346525) (lf 3539325) (lf 4362346525) (lf 4362346525)) (lf 35738356244527) (lf 12765696388194831515674) (lf 7584211025)) (node (node (lf 101716168319113) (lf 119859653066816) (lf 101716168319113) (lf 101716168319113)) (lf 46734143692867) (lf 17248821471) (lf 8255266875)) (node (lf 1450033) (lf 113813212455107) (lf 1071983720075411622) (lf 3293443))) (node (node (node (lf 116560313417877) (lf 3490135) (lf 116560313417877) (lf 116560313417877)) (lf 103916399648923) (lf 981901281160872082) (lf 139104396091565)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 1144019871287591070) (lf 16980336853) (lf 1153054011597390000)) (node (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 6913040483) (lf 14093884496544902398014)) (node (lf 1080969475564880044) (lf 7315497035) (lf 7584129065) (lf 3293453))) (node (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 1777753) (lf 69826572574799)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744817) (lf 1135030265628426396) (lf 1859763)) (node (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 126457260597442) (lf 15772442819) (lf 1148553160883421374)) (node (lf 11363464596172608782372) (lf 5436465223) (lf 58830516477995) (lf 3309863)))) (node (node (node (node (lf 630829) (lf 3375425) (lf 630829) (lf 630829)) (lf 66524816023605) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 1319069) (lf 3449251) (lf 1319069) (lf 1319069)) (lf 139101174472885) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 126455112851618) (lf 116560715481146) (lf 126455112851618) (lf 126455112851618)) (lf 6644392003) (lf 1144037465621479630) (lf 140754200477880)) (node (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 972888033719779464) (lf 129757741613220) (lf 141303419248833))) (node (node (node (lf 945853788618653843) (lf 3342667) (lf 945853788618653843) (lf 945853788618653843)) (lf 1531963) (lf 1728595) (lf 139104396091627)) (node (node (lf 1297089473536073756) (lf 3441023) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 1432179870104240174) (lf 14698569931) (lf 132507192107217)) (node (node (lf 792726454291169416) (lf 128655746220096) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734412161093) (lf 123710025113761) (lf 1711436586065690684)) (node (lf 11216124826914795126824) (lf 129206375243971) (lf 7584145509) (lf 3449251))) (node (node (node (lf 5972959253) (lf 3490139) (lf 5972959253) (lf 5972959253)) (lf 855787295844221098) (lf 12544182333624451366932) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 15101239501) (lf 974899)) (node (node (lf 102816082649251) (lf 123159530176596) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964864197) (lf 7181492323) (lf 141304358953183)) (node (lf 3959840803) (lf 14027432139) (lf 8121098313) (lf 3244303))) (node (node (node (lf 981871590655615122) (lf 3391851) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 729173) (lf 69826438324271)) (node (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728433) (lf 69825498701915) (lf 8523817079)) (node (node (lf 12684992683) (lf 125359358771296) (lf 12684992683) (lf 12684992683)) (lf 48933166964805) (lf 7315693667) (lf 141304359002305)) (node (lf 11363464596172608667668) (lf 7449731147) (lf 109412288176133265261412394) (lf 3309867)))) (node (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 4362543145) (lf 12396716465226540220488) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 123159866671304) (lf 9372026984762366017742)) (node (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (lf 14161584323) (lf 1843297) (lf 8523849851)) (node (node (lf 16040468655) (lf 138554169589866) (lf 16040468655) (lf 16040468655)) (lf 50032947060803) (lf 61029808365639) (lf 9482770504547611443392))) (node (node (node (lf 5704687637) (lf 3375445) (lf 5704687637) (lf 5704687637)) (lf 34638576115739) (lf 745555) (lf 130307900350669)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 122610245066907) (lf 141303419347153)) (node (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 15101272225) (lf 17249050861)) (node (lf 132503030849705) (lf 129207314800843) (lf 8121098343) (lf 3178761))) (node (node (node (lf 155035032059931) (lf 3375457) (lf 155035032059931) (lf 155035032059931)) (lf 855786745484361882) (lf 117112149942421) (lf 9298240007367613317292)) (node (node (lf 8338730055520019054755) (lf 102266661453876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806208975238779568160) (lf 16980385949) (lf 811091)) (node (node (lf 837765199746654370) (lf 131955623329876) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912794691) (lf 7181459491) (lf 141304358756543)) (node (lf 12148170899) (lf 14027432133) (lf 13282196226605658701896) (lf 3424537))) (node (node (node (lf 2214830107) (lf 3309935) (lf 2214830107) (lf 2214830107)) (lf 95507501207548606221221916) (lf 8120901705) (lf 132507192090855)) (node (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545776) (lf 6376087631) (lf 974951)) (node (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 7315693637) (lf 141304358904033)) (node (lf 103916265447589) (lf 14027448519) (lf 130307900334251) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p2439461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e42294b8b8cca1d2a5c2c72717091f4e11587168f4b1e943e9802295cb02d45724b89878a130a5c3c7730e892aa621c8454903b2aa40fb47bb8f7620725c2c6650dfa2dc25c1c43908aa2b3c39d4b8188821e8a5bfc72116fb187c39b4b7b887a27a25bcc7850e2d2dde05a82e296eb02cc4f7c9ef004505be0b7816b05c50ea62fc85f3079e0ea254fc03b03e11ea601f8a9e8f4f1ea43d34b73842e074c13181ee96e313ec3a54b6f807e07da3e3c7c700312db62c0845696d708745514b6988722d9e01f845496cb08743854b6386ba11b25b0c61f0e692d7e01f8b5d91361ee422a4b5b84ea1ce25acc0230cfa1f6c42d887e96af12b4255805d074e0e8c4f44b558dae00fc074821903e520c644f8830854b0c741ec835485470a9400d82a296a71e345a884e114ed2d463a28b4f89c62b0a568c42d15a129de14d8a76969b0f8c1ef858e96971a2c5a4c1130b592d1e26e8a970e8a137c53b4b4587b60f0a5a1c7670ed60b0c5214b4187d2008426f865c967f0f941a84b3d87ca0d52595cb2b167a231c2e78946967b176c2e688ce96771a2c3664b3996722354463802b0b821a6c4684b399672176c2e48b1d13252ce64a6802b0b861a6c4a44b2b9656262259bcb2d166b194c5004b338ac2164a598cb2d165f193c5004b2d8e8a0a64500400d8432003402c4b2b929a175446a4b29964e25242ea88d0964f16ec2de88c6964b13dc4b84a0189aa2802591c68d084a1b32590c29704112c7e1b485aa963b1a6c0154b1b812e2b0a58cc21715452c5e3678b15833e1b12589c18300412c460e1813c961f18542c74b0d94da224a585c18100412c262b485aa960f1ef4424846c960b1cd4581ca6511452c063408a2e95ff1ef44588acc95fb13ec5668afb94ba11b2426c89710992be6509846c95ef22cc42442b780460adc409c7d910fa204a575c29f053a2baa57ac5630de52bce07e8af18ac62bbe31a859087e70fc41f94aed88ce0832542c22715092bae326802095d3076c14082068fbb089c0e482fc8f67008c3d987dc95cf084438b4ae5883a14a2571c43f09e612b2570c6ef0c192b7e42088a710c12b7637d86790e952b6e039825e95b319240104ad78c8e2b561a6858e95a719343674ad18c921b3a561c64d158527464e88804959f27444214acd89f61bf43a74acb8d361d9a564ca6510bd2b1e0d3802a8f6f1edc4314a07940e22c2562c80310310fce1f9874a9007229c4014ac38c9e00823f0c8670fc12b061a68592957f19cc2d04abd8f6e22523fcc7f90fcb227c3f24abb81520b3a55cc74f07f61d3255bc1db04b12ad601180610faa1f9e45087e69567126c38d4aab95562002558c8b10f7a22445514aaf88da0fe43a54aad8cde1d2a555c7bd11621d3a554c8030f6a2a9e4498aa2954b0a3412c4aa38df21c2a550c0fd0b212a7e21c8456953b099439c4a9b8dca2004459888495330efc2614a978ca6008254ac22d0e2d2a4e34387689523224c547c8a711492a363ca8714951708a438b4a89857e277a543c4f70e9d2a160e48306950719842d64a8183de29fe40187b511261c2a53ec3c1098529ee3c4871690131eec4044a79839204ea53bc29900411ee63dc884494eb1e2438c4a7383e629c64228a6f90ce201a536c8a7108129ae115871a94d3089c07e813494cf2244532c8b31161298e24c871490171ef44054a618c7a1d1252fc49b0e2929764268897116d296e1148a598f261c5a416c7d7111e20b227fc6ff087e13fc1b0846c94af15842d84a1d943a200a52ac7910e29294e3bb82970e8929460e9826b03dd293e1f28020949b0834525c29505260082524c30d079a0ea419f8831113e208a523c5930b220f9c3258020948b164c2c883e706a1290e2068a3094831a74206802a947f05743094a3d8aa2185c2f94a3b8cfe184a51cc7030de528de37b874c946b154430f85f09467154430f89db0be221d645188b310e928c60d5802a945f1c043bc8766945b25e42df897c945727844be4a278aca289a514ca0302ae097a513c56700112896038802a9447053412d4a21858e0b140154a1f8d1a1dcc3b34a1d914e224a50dc03f11d121be441886e93af275c0004a198072115250bc0c50155285604e82589427281c42449e781ca279a508c3e90c15283e28a8a0d8a2600aa505c7050ad21bca504c6e70c151e9e3d38000940f1ef441f4a05807e07c24f3c00101d6279a501c44d08960022500c4d3004127fe148864293fb0a44147802093f709744fcc1e113ef078c00449f58c1a184c0c289f387ba00824f8c6990d2e00aa4f7c7d513db00643d487c88f471e943d1800093d715bc1e0861093d300044f3c0190f46227c3e34839800220e444f87a293c7278c3e949e58e021dc43b449e3913e20e24f0c5cb12ed190e32286430041277e0ed828104b1277631489db84ea1cda1b2c36513b30eec19549d780461e9c45087d493ab1f5401149d3807200da4e8c7b71151273e190831d0c15273608785b093970d344a249c9935e1c2a4e3c2230e1527161a689c381fa164a4e0c8ed0b7e23c24dfc21711f526f647d89bb844223024dcc95b0b7e257a4dbc47b08fe25124dac8fb042e23724d9c9b3131626542db89a2936726cc4c285bf131126ce2dc85cb132526c623d8976935f26bc23a847b12ad26be4b0847112fd) (q (ReplayFast.packedGroup 6 0x183244fc00303be227a5c1c725176e1cd431488ea968f11f44bf4b1b91d211ec4794abf84d61c9431488a713a21cda459c60b1116197a443c0d1110d229e0748a50914312cc268888b0041227e0238897841608240c08102911f074c10980e903dd22361e0832a9117182c0bc8612911302d410f82e2910f05d40804885939e158c1a783c30c1521f63c68b1a90cf11c45c1485b8f1e2d1a42bc4731729214e37d8abe902b1c0c65b4019902a0062000c8150001008e42d80228f5f216c3d747c590b61f123e6c87d0f991ec643e87b08f5b21f43d641d9911e07623d5c88f0f551f0e44787c29067228441947f391421fca3f8c89f0fe11f6644b87d890a3229c4434319914e0c62427c8a710a52036453880c8fa322cc3e8481f91662142407c81f101d1f8e40f87e29043219c42b47ff90ce213a372c88d0dc91f6e44586e48fb3222437247d1910a1b9218cc821063107663ff81d880471f6c01147cd8fb2008a00cc7d100311f2e3e580188f631f3400c40018f6200023d7c7af00011eb63d680008f571eac0004cbf8b7e171c46a80fd0b8a25341a685930aca159c00480470dde083404e8597030a0fa40104a3f8ae228fa65ec56b177932ee4e4897e8ae700cc2b94b89889a2e22598c78d166128ce3908a32992b158c64a4c0d8dfa303255fc557157d2a4e3828a92954b076c5524b4b8ada2d2a58cc47b163132e63818a94947715a451d4cb78ada273265ac71f13b532ce38f8a36946b1c8451a4c6982ea31a2658c78918d532be1148ae898a7089c6294c1987b23062656c0ef01f20582655c0b5042a0b7a654c09d09de329e00f82aa96370a1c58d8306994b0efc3054ca3881e10043664ca18d8e100c3674c9f877e15a4349860a91070c6c2d84879910621e2452c8a50e1532760928394993729945c54805912e201243bc8a710ed326609085ac8fab1c143b447c98e3e322433a80230faa22843e487350c4e189400c4c978696165a64ac63f0c160f642c748a5914a224a649c0a704b12c6e58d8744992318e431d8020991f055412b4c8d82f20582645c0ad0a55322613e8738990f00ec13e81f0990b034412b47cf8032216c3e74c838a02320621f846c98ff1c8463ec6190e6d31ee2a386ce98f31b1c1f186cc98ef028c1824c75951e212a639cb8b18e32c0c5e04c6f817e0c0a636c71f0e6d204e409802295c32b8412b482591422092635c2870e8931a6068810698cf036406b825698cb1bbc2b1856702c2095a631c66118c30d642d54c5f8e461cd2452c8a7114a1cda62ec6910edd316e339874a93c7107c4f1802298b3057412b4c5781c207ba62ac3430b1d314e07e8ae88117027c04580c298a302f403880aa989f10fc4aa4c4d8f2e10bc3664c4b8696163a56cc25f04ae023c4fa46578c962b6232ac655003e195a2b9c0350ae531263908a3c9053227c4144c478e9a311615888fa98871bf44884c418dfa266261fc01d00361962166c4f311cd0b2e1668025059530f645488630e72021c2934c3b86da0ffc20686c8987306940b04a818da21b745404c3789c613840104c3589ba137c01048958dee13dc44a44f989f214a41f7846c9867007400f82a0986311c45c64c2f8416081c04c804c985b2484132893698570f8c2184887910e1b92614c0f10b21309e3478c25858a1da2611c1bf0d1e1b32610c917122a246c48c8b91890a10ec5c84c1f83a623e260ec005000e2f9a60dc54f0aa2264260cc31d07892106372884108d9305e3b78767057e1e8260ac1d303dd22c622a80510a4d210e45b88b1112e22cc421885f1827149c608c0511551301e3b88c06981f1c043bc8714979b2f344584b618e422d82606c71f16e1302e38f87349813229445388611725301e3808766980b18a419c8c038e6a3006567845297ff225c4214bfd8d221d9a435c89710d52fee3a5835915f51f7e44b87de97f31df438c4bf78f262f8a5fac22f0e352fce30484c297e3011c1044bef8e4e1d325f6c03300e92f6631488a717b12fae05a852a97d31dcc3438bc697cf07943794be5816a0b7a5f1c7030e292f8623e846c97bf02d41704b9988f22e625eec7030e352f6e08785ac97b3229439a4bd786b211b2440c88311012f5618e858e97a71dc438a4b0d961a114a5e8c1df0de52f3e1e18610979b22cc42f8b9294df15844e14845908a29bc0f84bcb85621d325e4c66906ba2bec3a5444f8006001c22747d78fae008a5e3c7050ecd2f163238b8697872b24293486590ce21925e0c721177f186439a4b89800a01cc5c4487590ea17ca12ac6f1078227ac12a84c2977b0d1c2c74bbb892a1c2a5dcc2610e712ede392826b0e712ed637c8894953b1c9454e4bb384462a8a5d8caf710bd2ebe334874a975b22bc40481ee97572c0c39c4ba996061d2a5d3c5270e722e9654788609747016c2564ba1808e083216bc2d70a4d225624a88948ae715cc37946058c0a097a5c5c727171520b64168022973f12245c94b9d807e07ca5cdc48517331074292486d912e21b25cbc8bb0f72114a4e3c5690c15212624789c68f7b107423688490f7a217c2924573800600142b948419096229c44347b590821ed44308526972b1bfc21c835d067211b45098452912b088c05a870b0a4e1ede3db889495f32be45544b93816a149a5c8c33908a52e3e33086c8971b) (ReplayFast.packedGroup 6 0xc4c1f7845306ea0f446a24d399a7223fa6a0c54f0aa2256c348895c9a73240448188dd0872074c69a88d9180e34fc682c54f0aa2234434888d297c3153c2a88d0496ab2d545f04c2183a621425f0cd1f1236245c494891d11be24642388d230e9e350421d88b714da213c4268c2118622aa425684ab06e60cd40208d4c96ab347c6a58b5512ca2564464895712aa23943a7843f03a622dc45a884d0fb2213c2a785530aaa12ac6a48be096ab347c6a5843916aa25d44b389691196239c3a7847101d222d410c85ec96ab10e45aa897711d6263c23881d30e9e22dc45a88bb17fe21343ec884f10ca114c2368313095614941e683751a8d2d5623b843916aa23dc45f874f116e22d45ff884d109e114c23684ab06720cd46a74b5596aa1d3c4c18d3511b52d560e98439116e22d45ff884d0fb2213c23684ab07ea34e227fc4ff16aa3566380876a96ab347c5aa891b122e24a448e88df1232348c21d86fd08e23504536884f1842114c55484ad09560dcc19a80411a9a1ffc45d874f0e960fdc0cb8d2b9a56017a6a6c46d1a9a214402f8d5783aa1eac3f44d41922e246c23886fd123210ec691884b10c222d423685250a4e1d3c3a583ef032e1ecc3e6882f107a1fac6aa84ad10aa2ffc61084531a820dcc19d8669083d355603f805e9a83245c48c843b1842114c1b9833506c52d566a08d511aa62d5437e88f69aa71bf44b24b5596aa1bf423889829aa31bf44c74b558dfa236c5b4884710122d526a0cd4b1a8223726a7cd4d10a2075c2de8d3a9a9b153c2aa8d3a9a971cac39889749a83350447f4d498baa34ea6a0cd411209351e1fa8d45867e208c41487a30ab60d8a6a0c901118211dc6a04d4390a222d26a0cd1f1a6a240a69ec3db07ca0caa69ac43b1a7a212c430846d0a4a08641f780e9087635042a985551a7220fc423881f101212b42558c1500ba0f2c69a4d398aaa154c2a78453067234e26a0c43b03a634fe3ed87b916d134f65368b689a770fd469cc363000220ba2f6c1d314da200c42881f3182a154c2aa804104ce1e8c3e385798676114a27fc90d0af226bc2f688f91a6e1be427f895911922554472821b087e074c385876b11261c14428854f12b513fe46e86f903a634e421d84ff119a25dc10d876b0e161c144498d3b12f113fe21d81d30df234f4467821b0ed61c2c38288931122226c4c28a6d109e214457b88650ab6155c2ac8453095613fc29283d1106b0eac3d588349a7b074c37c85d30ed61c146948aa311a2224c69dc54f10a134e64b485d3119517b62bc8d270bda34c648d84f3123117b669886f90bda34de39889009a630b3447445ed83a617b44498d291a29349e4ab84f312a917b63b685ed0876214469384f312ed349e2a7855109e634164bc869112f517b64b484390ed62144382854f12d515e64d78d1f1a0a348c2bc896112fe235c4c58971135223cc2f688b717fe2da22f6c9250dfa2aac49d81d301d2349c108803f03e629c455445799a62341437b8d231a3e26bc2bc82110bd9341668289aa9a6b099c4f44579935e348c2bc896112fe235c4c58971124a26a4479843b0dfa2aac49d8d27116e2ffc5b34d278dfa10ec07482191a4d34ce5ff88549a4f1d3c699886310c220144278d27182934ce3a782b503a6149429383f3015a2754180883304c229dc60a83c91002207c3e884ab0aa615441d54aab85622aac44745799a4615e4698c8c30ba62472695c7e713a915e637b8d2b1a6234cc46688d9119e232445f88cb03a610fc69a8579116d34d637b874b0cc2172c46a8d3510c615e65ff87d90af2114a69ac5250a4e104c05686c506020a6c5614d338436174c4754d318dee17b638588931122226c536884f15ee2994432874f0e960ad469881d30bda233c46488cb087e11b4255885107f2114c186855513ad34c647288e911ce10ec45845ed8dee1c2c4488a650e9e0ad43a5889b10ca2bdc449884f03a6174c4bb8969087e11b442884ab07f2149418b85ed079634be4ea8833075534ae6958d2d9a5a088410b88be9a5b231410d88e09a571bdc38588931122200c4278a650e9e0ac449688c511c224cc497843903a603a469381ee9a53230410d88dc9a4f08ec2564d259a4633aa447c263111d348e3958729123134863958cea9a3f347c27d850112cd347e4c184f312e933ae67588f89a3b053c3074d1b8802102c1cc4d1984ca0b7268bc15d15b1345638589b10ba611ec4664d1392fe268c688c5270a4a02c4687c41b082e27ba686c7211211342e02482950411342611288c09a0f242430f89049a0b263c2e988da9a07028c0614d018cae008467fc34f0b2933f60d281a901bd33ee08985b499f30574648860c99ef32443054cf58052101c679c6131116057a678c7250e422482677c40b06e133b637d890699d731143a74ce99342187c4c74ce7921633965c5890899c7198c2f84ccd999a266c30f898899c3103c35380250a39337e2b8851b83ba1bca28bc51b004e145a66ec7250e3e24a266dc4470ade1bca66cc9b712fe124c4a74b4789062d1a66bc56b0b5533562e785d91315334e0ee86f301aa081a668c209041e07740814ccf843e2302666c6190c52261a665c47d0a4d33266608734998f13ac662c09b08d1330e0ef84490de5228626688a099831c8c3928918996f07340bf8b9582e6))) (q (ReplayFast.packedGroup 6 0x2bdc40f87d108da12ac2ae8d46818f23746be8d1f1a96074c063846f17c635fc21c847112f62c6c4bc4d7f92aa256c4ae843f1635031e48081d31afa347c6a5843f018e2c6c4844d7d8ac618f43a2858f07ca20ae04e84e6818f10fc68f8d4b1afa0dcc063884b14da2d9c47f40c7920e1c0c2b0843f03a611b41ac8bbb0b6219840d4874b116e1f6418981150352158406380cf0b221e9c31e864710561a941f583629afb241c6bdc7031af3127c38a4d77822a001c0678a449aeb2ec45cc4d73936e255c6b8c473128926de2388479128100061bc89b70002243a6b6c7bb1179000600089109ad3158c31e85910e8a060461b400191ba00044814d678c8e1642000c47d000134fe0da821305b9000668f8d4b120200044604b1b8aae19cc428836f916a1d2a000cd63163615341b785570aba157c69f87030e2a000432384610b1d353e206836c8003179421f800108da1ffc45d8ce680031c0c1ac8bbb0b6219840d4874b0d4a22ec1f588650002242a69fcb1b0aae24d469f8b53132534fe2ab843f171622dc45d884d10ca11b41ac8d3f1ada252269fc5570abe15741ad800086df34fc6b486470b1e0dbc2308be286df191c2c7834d068e359c1b785c91a9d34fe21f8d3f116e213423683590bb6353e6a7892b126e35be1a6863d0b1d353e6a78d6d89360d3400883969a9f34dc4a54d3f9a7e1d3a6a0c5db12552c6e21f81d3108221443e887db06b222d440088210e9e1d2c6a0866101c22eec6a78b1b1ace19a46b4c99b1a6e24e26b3c9351a6e264258dc6471636165c2c8835d069a158c4a54d4f971619cc58d89929777158438185aa9637191c2c8856116a624d24dbc3791a3e352c4db8973130223d44d488d9135a10fc0e9821b08f61c2c44988911006213c4288a651a0926de6a589b711ee22fc47488f316362eec4708d2d056235a43854bbb96a6176447849b7936e2442000c001105e2e641b149b7936e230256bc8b7157a2d924dbcd1f1ace15346a788b7157a2eec4bf821b0e1617644db8ad712f935ae323858e977722dc55e890d04362eea6a7cd4b1a9e213c401890d12021d3c15882b50e9634144988d3712f615742af867513ad341610d874f056a1d2c36f847b1546224457b846d06260fe46824d6783a6352c6b388cd11ae232c23d843f10a2224c694870a9acf074c6a58d4f10a2359621f89009a9f224c486821b0e16176423d89b70b8e25f41a689790c8e35362b0858e86f30de44824d25856234561318caa9a0b1f5c6a080e30f550de628b823706f2347c6a58d251a0a25cc47a89a911b226b421f8d1501d2359a682cd051a3e352c6a68d4f1196174c4b84d5b856a27ba6a7c1d3087e1f444488d4f1356345446d4d4f918203a40e9843f10a222d46ad874e9a2b086c68a4d4d9aca347c6a585511a9a353c465896d1a6e2aac4974d4d9356236c6a6888f143a2c626a7c5511a9e235c4698d371a5a231468a82b11ad32bfc4484d4f8dbe03a45558d4f1276086c68a8d6791262244401884f14ca35043a74d4f8aa2359c10d8d1514ce353a6b3cd371339353e07485510dbe34dc3a7899d043634546a788929acb074c68f8d4b130623344b3897f155610fc10d89311a2a34dc449897b0aa22142692cd1f120234946b2847d130135966b2847d11d13596237843f1a9611f40e98983119a2aac4988d3712f6154442888b50e9619cc5f189789a4b240c46e843f1a96074c69288db11b2359442888b50e9e0ac44628d3711a62d4c5c588d49acb15444698d37118a358e1588d6184c6357e5668d49917a1eec6554d2583a610fc6a58d251abe26b456688b71a921f626afc1d3087e357c21f854d0aa2138c6a4874f1a9a268461b888f0c8620043a2881f02ee12ac1ce86109a9315542a9854f087e22dc45a884d109e11b46a484aa9abf214445a8d5d8e9e2442692c0e903a610fc6a58d251ab71f443ed880110423502692c90f01d210fc6a58d251a9f200c4278d419a8212b26a6c9a11a6e24fa69fcd3f1889350611d82191829349645a8551122208dc6928d3f9a6e242269cc2b50e960fe441683629a6f138c2708b558c8613fe53b874486f313fc1568b5506f2230c48e88df124e34dc2e989249a6f246469b872d12422c042e789229a6f301c69b891b122e11c460f8917123210ec69f4d378a9e154448f869112410de61bc89030bdb13cc48043799a6e0de44d785ed12b2262c467897711d634d610d81d308721c2c4498891113629b44288af7178f219423688359a8a14922f6c9af0bda23244aa88e512c210fc0e9821b0e16224c428854f1a822f1c4ad45ed887220d42f68d05917e174c47945ed88723414465897101d2086c38585ed112534160e984391a6a235c68287d111222d92682cd350a9e34145e3899517c3174c4684835919a25fc474821b03a61c2c44988510a9e2f845e3897886f30de41f6c47708fa255a1bccd3912b226344bb88eb12d2301c0e984391a9a29b4427885108a612ac18b83cd06f211b457b885f0a4a0fb46a788351309353e5f486911312261c5cd855f07eb0cfc000882686f3114c1e6831707ea20d418b89850d22261c2af83791a75353621c81d3109621842368d3f0a4a0fbc1898d45107e207c25583cb1a9a20d62ad855710693536189898517d21a444c489871736351e2af8d3a9a8b) (q (ReplayFast.packedGroup 6 0xf2a221c88901c6321c5a383cb89ee36fc29289d513da1e9c1e5844309552c9627b8dea93932edc45488a3157a29946db8b250e9d0c5e18b8961176e22a455e89c8862f0ad40e9826b1b862edc24388a9114625c4402881f14ca13dc21d8c150e9612ac3ec80e307ee0c5c4eb43a1874224426f9c5dd12a50e861d089029397255c0e9826b0ba625dc5db88a9100a2af40f8870b007211bc2ee89cb08d10e86000823719ba0e8427d8deb9bd21d3a6d3c1d304d6369a6f2c49516c92bfe57f8bb69b4f322445488a3100a202c6d34c87991227446434d9989fa074c1358bb71146202c5328245048636643a643a187422302453c8ad0fe3219429345df892a377c38543a19bca08dc0008cdd04320e8220cc1c70d9d0e866f8847d094e37e413581d3100a321c60a80e3114e222438482b5176e22ac45188ad10f2202c532886507421d2c20c8deb0f8e091c3f88df30f4910663a582b503a609ac6df852500462754687841910e6177c6d143a1856a074c13584fd0e921f5c4ea87ab13da368c1d086250aba17c26fcc8a9176d37d61dc84309be309ac0e98bb7115220140f88039114e22b443288a314ca202c55e8df108f637d26fbc34d0b2d37d6237896113161114234834d19b137ce33a81489be3074c643870b04d6305407188a71112129c15a81d304d636fc01189d510e627b46d184fb0a4a1d2c5c584190bbf19cc2ef4def8c1a221c2c84ded81c627a26f5c8890f621fac0304a7f94fe364a6f4cddd11692bfe57f88a29bcf13f45db88a9157a379c46b821d1b6d379e22884a7135e2edc454880517fe074c13589d50fce018402081f508aa038c21e4dc3976e22a45ff88ad10ca228c532880504d630546cd888901c6370a6f2c0011bc737844814aaf8a0a2aba57dc50515f62b726f0cbb711522ffc2388b689bbf224c6eeca8f176d376e5db88a9100a074c1358a049b87370c6dfc4fd1b7d000600088dc9bb3343c2924dd78f8e0cd43d14dd58e0616d26e9c55111dd3746478866911d9373e477866511e12cd659a87448663121c3d289d5066210f45ae4331807a1f1c19887a695370fe4236407f8aaa154c3d3400180022a6c4c0807f099e255a03fc983119a074c2538dcf1262098c109807f14092ad6339897a80ff084c13182b10e56074c40088031016299440c824504861d343a782df03260fec03f8ab49b9f2cdc4bb8b310b9e25f26e6c97d0cca25ea54dca9b121d372e1bb843d887a1e9a6c6c5630b212aae06b815e95372aac0e9800115361b6c395872f11b6268410c803f1b1a201c6e4c7b906ed36360f881f304c203a4530898e9537363446d8219153536c61318db0953711c446d81d3087200fc54d893f04c6371254dcb3709aa2cb44c7864301d226840f98551153537164228aa88f5b121c385889314da370a187c4870e162244532874f09fa1d3444988031b36203453680e303a61eb421e8453061e21423d6c7ad0f561fac3eb80611b89371e59b898a9b8b064c1244dc38f4a1f5c3e387ab066310f419884529b7f0fcc2924db7890e1c2a6dac2451b32090a6c6c8c1043223046db8d8d1182074c21c8d8e9b1b03a46c68dbf165936366da80e701c603a427d8d8c9b8319a449a4d8d83a61d3c15889331b1a18f43238937171624e26c6c74504c2122401f81f1100e1ee4432837708b2149c2928d8d01620f443e34dbf89aa2cdc59886431b7b262433289869b6b13ec6da4dbb926e199449c4db789f636da6dcc33908b136de460874b116e20140e98b9d1b6b074c07488349b672cdc4824db1807e32ac56281f09b5f15c40a9860c9b5b10e43ec4dab842a23126cdc1d304d201040f84aab80022aac3958d9b135936a605183029b4f07c404082449b4b17cc1e785f89a97164c2c780cf1a95368e3f387f302923686030824695df15845774d9f8ac619042ca4d9d8ac21642555c001121e2aac6cdc4cf12c92aae26788c909f62aaa6ccc19315692aae5558959166e24b41588d4984c635243a74aab955624b459885cf12bd2d5626984d516a9365e321874496bb2d743854d958cfe16aa6c9c21b1113074c4444b7b81c6039c5bd4d918876074c10c803f06ee20fc423881f101212b411d81f09b1f0864539c03f14e60dda6c6c43d0f450dde2448b6686eb0ddc1ba85249b1316446c489309b17157422188509b1303845b94d87883214926c2c0ad0605360e5b98d81823e0b726bfc21b0e1535f62c9858f1a97060c0804d3f8c8e1b1269acb4d08612f1e46b8d3f13452d7e0da82dc9113099c07381ee905320a44114379836a2222063c44313ad00061bc8001018e243a458cb5f0e1520d62388439116e22ec5ff884d178e1f62063c5751a3e352c06389af106a26ac4c188db12ca34d447b4835906a2372112c225154520d668f80c7135e35f4480890303a615d46a5843f106a35fc58d88d30b8e267241ac43f116e22ec5ff884d157a1f64432846d11622a8c10d8835119135fe21f8d4b0e9619844848b8b1afe158447f8ce70c8e1b142c78413065a149456f8452960f2c1c4484d7f932a23444c9821b0c8e1b1438584131a8f226c4328524916320d44b040c79a3e352c063898312ca25d447b84710872074c6be89a11a8e155c42887d110c220fc4584d4783a6259421c898308e226643818715093e00fc1b98aa9107e) (ReplayFast.packedGroup 6 0x11d42e588cf0536234c56b8b8a8327064c7104bc7978e387a54bc72b056a19c43a646518ca22a5a5e3cbc71a0a1cac0e98cd51a2617644d4850112e2133c6e3896101d210e410c803f03e620043e8855116aa2672712cd97053230d270ec6650e99344e4d18d131349385e2ab88509a2714044b78b370ba6262266acd1319aa385a41ec01910790a6e530829b10b533566f385d90e5633543a588b717fe13644b08d7f88ee2da266ac6610cca19a44ce89951bde3352689c72b13462694689874f116e2af470e4d139a26224c70e4d1386e61cac0e984831afe224457b8a650e96389423688510626344a712c439087e257c267896e9a0b341470fce1f0bb2176c4a74e238e560ac47108d6d0e9d387e4d18e198bba2532682cde71c322f1e6828e1f178d38861318b5e978f08640e985d90b86335449d8bc7132a098c40d8805182a32ec07083cb12c1387e15885d91275341649c82b11346341470ec4831afd34164d1821b1126227440187bb1a09386e01f8456978f24ec1318bc69a0b268c68289389c331e3c70bc9a90bb2269270ace0d1c27383c3e38e118c561cd2707c26f0e7138361368e0b8c5a1cda704c52718232ffc6084e0797fe38164328c129bcf379c46e4bdf843e2f7a6ffc8f10bb222fa6f7c5690c7a37ba6f8c31d07b20d4a6f3c0011221377e05a893e9bb7229c5db47c38f861f2a6c4c32d1a9310ec2294d418166149a55fc80503e10cc613581d31a81000600089028327206c40c8817100a20345328889182a090c55c874d01c6064c4ea866506610c3e21c8bd6800323041878001157d35065db88a9100a32ee10c8a0493a327440f84abf84d6074c10c8bb7115220140f8803f11fd0006187800109f62afa560c4451a3d2afe3958c451bd50056220846c800313ec187801500021e4c10c890b157e2b025bdcbb7174a1492560c7931bd2339c4828563176e22a4456880510ca29445cc80e1158223f2592c703120d2a7e10a8dfe861f13ec1878001002a23643c488c505621cac6a443a1887e2142187c01500020c3c1d0890e939710e423643a18f121e141d049c98cca368c4ea43a18e56074c10c83a1139222dc45d88bd100a21943dd8a9f1a4a24b427d803f043220145ff848903e6116419680e9126603845bd87d90a9a164a4e4c72b188a2b321d0c95f12720ac46ff430f861e0e8448745df8e062aca221c2b10e9d0e8600080150f0a1e241d08011117a1eec69289391a82126c45e87bb1a4a24e42e185cf126a24cc1a685610736163c1cb83e3087b0ffc21943a184321e143c48c450e561d3c3a68ab909ee24bc4b78d25087a19c440d87cd100a1fac54f8060861f133c4874015802a0e8446b8219061d0c5e31a858e861f25fc46b826b0e56074c187831712c227245db88a31016299412282430e9a36243a7430f92fe235c39581d3061e25c45928bb7056a22a445188ad100a207c5328865088629421d0c0150bbe233410d8cbb0742114410d84451395177e10e85de9b13064c6f34aff9bbe36da18bc72b062e376c6f845df8bbe0052187c4510e5637c457f40158002005445b8805061e2604466897f0ba6171c2ec897712f225f42b086470f1a3622701c5951c03221c3084b7b96f6106c2924d678ac2359a6c1c99d0aa2262a682c2631b050c3e00a890d116e2af46f24015802a34144c0830f099e347a6ecc5710de50c3e4bf88cd0e560c3c0004db580ba12b2682c90d1a0a243a6c8c0a7006d341646084fb002a133c6824d39873a182a682c72b0e9e0ac400085d91a0a24bc3c6896e9a0b12545b28893109e200c39581d3087e34144284d138b3e34e2458c08d005a012a21ec1d304c632ac122880d1031005600a8981087a25fa187c74f05620c3a21ec8cd0436255c0e98001007e123c6bf8893100607c4131830f92621e342ec897c8283074c6da4015800210f418780151196235c464843b090e087445840158e561d3c15882b504320504395874f1b220052187c4f711962554187897094ff17644af43318fe60522187c4fd06620ad4187443d894e1cac0e9800109f61d3c15a82b1087a236446b88c9118a08742438b65007e1e34449889b11aa200c4328d9b03e214941338d0e887b1cac3a782b1056a086400a814192c62584496849516ca29fc3c688931136257c4018865153e376200ac2190e561d3c15882b50e96074c70089a912761e344d1866f1bf61f9c689826701ce22246c78801087a202c0a08247002a0182689c219091200fc689886317fe20146e580e303e53806244872b16ca0cc444d88651b7d2a7e0e98269153d37fe0e98db0861f00fc24482190e56074c5b2889310060c3c0f94331807e122410c81d316ca29fc4498a6d100607cc07183309bfb04fc3064a7f843629fa6fdc2b513a937e61588be48003000446e4dc38e9e0ad439c87350a4a36fc13683d313dd369e1eb843097cb09945f24001800224421cfc39f095500064608219118200044814cbb846e25fc2e98977074232ec40488af199218542e385dd12f225146ccc56115a932ee135897f0ba625dc1d08c1501c2171c2ee8979128a0f2e1a68b3287432edc4548abd197500061d08237000233741e58b251b4e36646f543cb8796321e40488af176d0f2e15a81d304d6305444480e312022edc45188ad103e29944328c8708fa)))) (q (q (ReplayFast.packedGroup 6 0x163a2d9c6e70b653d261cc8e3507353d1e3f7810a9e8b18fc1a2860b081a0caa7a1c26511f13d060e486c69e7f0a340ed82569db71c1476d4f3d8c2e17c279dc8bd0f760b725f7c6fb17dd3ce604d8b3f1e6f00140264f3582ba1842796c20b040e02647964f3383b6081c798c28905160082797c1dd0ace082c10385910b2602641f38f2d830a00821fcc6f909f61d2c23683f906c53cae0ad825703561832794c6eb04b2097c04e817700413c9e11580109e4b127c791c01107293c861148f1f9afe237278ec5670b293c6e2b185691e33241478bc5b7120d3c561f4809d00411f36427872909560cc43a783f70102065c3e687d713aa1fac3d5807f00be075c4284f1389be30d45618f11851e1d12787c1110b593c3659287169e171e4c785830101720082785c793038e0bfa20acd870a4a149c20a808713dd3c26161876a9e0f1ddc34e82c10ed13c163be8cb89e0716fc2ec890714de2302385c78d03921b3a290c739115222bc55e87bb0e16148416f4f0183be15a437581dd0012076c67983230b5521ee1ea8633803221ec3194ed788363b9a721c39b1c860e5a6e5c20b006230ba185c0eb1dad005618580148f8300fc05a8ee100b2372c3e0800e9dff0274048825a9dfb0f9c1a94efb8e5214043a54ef987b20f0a77bc17d039d3bd607f8a469de705d40af4ef1812e030a777c09100ed3bb604d804c97bf06d45ef4eeb8ad21c142da4ee98412083411581029dcf13ec2924ee584ea1cf24f3c33b066a279a771c42f07292b5e3c78ad69dc303940ea81f29dbf12745f14c87990e294276ec5690d2a39b276dc6910ed13b663b987689daf38a413d8a80971714045c54ed58f1a1d12769c7871da3127438a4c8b84e203ac0fb48138826322a15cc81305713b3e720846c9d9b09f401d81f69d9706bc3644ec9884e1b12763c49d0e393b1613881b11a1d3b0e74986e306ed3b0624c877b0e313afe39485010e9d3af6341860a9d77103c3054eb98d2e144c3b74eb7807e3a8a75ac47515453ace54788189d631c9439b4eaf8e421ce2756c52b07e2107a755c32f13d13aa6146820c9d4f1c8470b4ea58e461ce2751c43b08a93a863c88be282d709c40f7816b05b93a7e2a685ac9d3b06ac1674e9b82b60b1412f4e9984ea0b726f6c0e71bd90d6e282835b08d93a5e3328bee9d2b0cd43d5419384ea064a749c275007e12240f88807100a1ee445484550db62d6a748c1a504bd3a3e01f84771b8936e62468db89d1b1b9c38a4e8b8f261c724e8c9d10e6d31263328c489d1304542d64e878cea1e92705c27b1c1516063ed86e50f72202422b858103e53a1627b87290e9e12b4156805b04b13a0e10582e504193a065488db6902310ec740427f8f62204413f4e81807e29c273fc7d1112139f614082569cf708740c94e798eee2d0a73bc7750ecd39d61e88b8c9ce702245544e718a161daa737c4f3173139b60ad860c97971cac5e5457d951e1cd453688510afa114a735c1f30b061162734c71f16b5399e05480a704b539962d58e638b621a2c08a4e61827204f40cd81ce976310e45b18bb11735397e31b860a95931d2c5648b9896d311c405a87b516d139760d385ac9cb702d413a852b174a1cf272cc2bf0efa1daa72bcb9910c621844268a8f08da1b6c39a4e558082375e19d8dd69ca71f444514e5185622a7a727c69319e5393605282c89c9713ec6904b638dfe2d8a724c63104ee1cf2723c6410c7e0082722c01d00361972721c32507fe0dc2720c35f06c2275a71fc29d053e0082527c745053a0a7c5274e3d8e8a38ee2c8809d1615386e21c84771c3538e631a86c4908b10e423b803f108a115a71bc42f073138d618d83709c6710fc3ec4e3181220972717c6eb04b2097c0bb82aa9c5b09640bb825e879b2adc12e81a319190cf61e6833c9c5715540ea87d89b2b15a46ca4e2984f618c439b4e278aaa07544284a7184d607c453884549c4b15ac711c56d001133ce3778cf29c43140c56e4e1f8a1a00aa6f5c67f0b59368e0e0802a9b0317544824d05869e163a50ec5030e9522262808968866310ec25640c7818e23020c9c48f007e2d9450e81f0818f064c6f38331018e23fc262839f8a022402063c72b1bd6242c10c82b504d61cac0e98bb71152228c402880b103e299452881f111121d2c5c580e30cde27543f98149048e02044f68da30f4e031c1cf4c1582fa0732502c8a3103e12aa4e4c439160d203e40788ae8327064c46048178f721f6a14dc2151409084e21c88c883270a6c39581d31bce34146c08817134a24f415882630426064a40bce1f09921cac0e985050a0224bc15882630426388440d8819102e20144068a65182a07c44448245152e1d3407180811391387e2648db38a0225ba6c0c90f12162f1c3ca85010aea36cc4804d059a0a36026e3c323080a0db26c0cd8111f6084c7114d818e5624e4158826304261d3c45b88bd100a1eec6c08c149a0b379c4858d05121d344e2ed88fc9a0b216c5e3c5cf1209216e26f885a85371cac5e388d911ae235414d88c51a5a0ac4682874d0cc2199433488d311a2172c6f788ce9a0b098c0e988b7117a201455e87bb03e21c2c02b82de861f0c3c464429b978e23646f3878f11aa235c14d88d90a02232c59b8cd58b96233a14dc8d50536379a56bc4df1c490a6e3c784d91192) (q (ReplayFast.packedGroup 6 0x19626a7c0f10b251bde07782068cdf16b46a785b08a071bdc398889311222a3c5328a971c2619bc2818fbe9c27383439887a51c2505660ac802aa12b1bc4079829d0419424e34e876899ff424c14e829f19fd424e378845d0419424612e80a500ed423e1428283004142361488650a1170e8c4f74cff8dda00843288cfe93ff1bb451f860d13fe06141ee865ea1130a3c61b5087846a081a789c78b1e2505b60b8816ca10b01dc01080a5051e054412b50838ed21dac0d29081881e00aa83fc253207941f63418685005541ee2538cc10e712f865f088cf0b8e26125f0c5b917c141e64c685d311b141de0b8827e9ddf097412b80a51ddd39fe21c8e7f1d6941d6344907386d216ba838c9731d7e26b2837c6370c1d41b626884cd004141ae21f84f316c541a60c08106a0cf15ac00450659c7e1d140c1820ca0c714540155061986e196a82fc0fd1542164c1f38f2ca0bb1b9c374902ea0b7120c5585059813a0a9a82bc1850306083a20fc5251a82107a82ac6430c19414e1478a00a0a3241c486904f8b7e242a649c0a91925413637586ef0b62335c825c1a90229412626b904589b6008281dc47916c540de38f891092d325a44d6872312e925a638f872912e517fe81c90450c7a18dc3a186430c8a024404d84df2076076c81b825d120608342ff85fd02ba040c7748227024641244b4904b0b96269c394896ea09725c439489aa92d3262c4998969112a263a824c6370c7a26cc38285aca07740ec47c50478c22182c0d2815ea08b40ec3a2828d11f140fe305903f0c1d410e37387610c1541063408cf70c1e1da481fc571207b068c0af503b8e62240481cc4d309aa38fc6cb5037851a365c81ac09b041140ce3c48b54a063191c6258e3ca05f0d342c78593198a40b61f48b12a05708b438d4bf98e022fe2814c22d1d15364637786ed1b21409e20283230785409600383bd02c1408e38185aca0431a743b7501f8c3223ba80ec06b04b9406e2dc88eca03319cc47750178392313280ac7971e81404e1328ea4a02306cc16e500f8d1a1d9a806c2c3058200aa805cbff17190cee27d885708e210e437d871f116e22d445d8bff109a2a3c4328b8d155211b460587391dce0cec04483610c62107a5d2c6cd0d8e104c30a8ba50a4940267a49007826200426d3c3fd1b4d40161b685aa8fe3122405a87f0a00705cc0e550018a6e02fc64886ca9fff2f2c5818f669ffb043c09c4ffb881614727fcc851116a1d527fbc72117522d827fac4711ef53fce0c082569fe33d9c7f7cb0308853fb6532881f0e9e1d2c255819707ee2d627f5c04f006d3fa6217849d1d1608b4008839b07320c6c59e4fe7893a0e427f2c3db07893f8e21c88e49fc310e47efce530e693f7648e80e911853f6e261809100e93f6600d84ee9faf248c314891c9fab16ec2db894c9fa723c447685c111c53f467e784c301220f842774fcf87fa0f5c2194fcd854a130c04883e509dd1ed624480b50f6a0dda7e5c099055537266e487da9f931a5c3b34fc78d321da27e2c1ab0d453f0e1cb839907be0d527e0c19d02753d160748a729c9706a40154e159d2623ea6a2c7311e892c6e36f8d4494e31c9470a46a1887629c234fc2d31c95031e3a380c68003079c00045b38df62c6a1d7c56f075d16be2d985ae89d31a7c01486a089cb139400e84e89e8b10ec2554c038e42300a538c1d314e1392e37e8e4a982311dc60840c783ce031a000c74700012c6e3938b1a875f0ebc7a24aaf8dfa2aba408c1d31021064e11181929a4308dc6904c478e56311a7dfc6f70e953cf62a88f3c88871cac2214e93842a3a4a1adc6fd06b5383e3928e0e9a0b19246824e0d8e4a3832112c483044936d63988db49a770c4469d4d8b8e5a362a67ac40f19e93e663928f9897df19cc5f74fbd8d163c3a7ddc47515513afe37e8ebe9c431ca47104cfb8ada33ea79ac5711e693b063808ec09dd71a44775433d861a0cf27a8c70112212aae0d08aaa8b0f161c7a84ef381a23bca7dcca9f12f13ede60288fc9f6b2c7c0154fb38d36290456385b09f630cb42cb4faf84362a8a7d6c00301ee30ba7d5c4391ed93ea601c84589107220c1a84fa783c21bca7d2c4f70a493e8e443825689fb1bdc27e8aac9f432af45514e8198161bdc7404e079152381c4564f9f889e1bca7cec32d01c2164a7cdc72504d627424e6c36d13993e6613587369f2f1c143794f9581b204527c9c0d102053e460ae860c831b0b7c171818d036d3e3e34087811f1b0afc3b44f8b864a0dc27c4c003019e30ba03cc079006d3e1e42784aa9f0b0d9c2d54f838e0a1a1c2d64f81805e1bca7bfc00500953df65d5874c974b2e946054f7b8dfa13ec21c846d18ea302a761c2151d853de621f850116c53dde13c87389eeb0cdc2294f73873a18543054f7188961bca54dc3fb15352abe57b8a65155d3dbe07b820c895f017c18684ae9edb22dc45a8bff151e114c7b5c735161f0cb45874f69959e3a8a7b3c7251ecb099439b4f63809a08327b0c1b505c50c7e18f86f29ebf0c9c1b8416d82da0b727aec37107293d6e039825c950309ac0f8427d951e09f454087389eb312ac2f4874a907b09d40f8441f907a107a41dc83b083d300e30c8c029eaf126c0274f5586420d527a9c32106a53d461908efc9e9f10fc6a18ebe9e9b319c08a4f4b865a) (ReplayFast.packedGroup 6 0x48be9098020a45b09d4489522b921a48a647e85c5120d489e340876ca44b23f45b18906a447245c13588e4a443306490085130ed9450e8a188dea29f453c467521f91f23484488521d846a225a901d20312b1486e30581a50c21486648386691215485e4b187a911e948564918bb711e1484e34c814f0c190bd60e180dd01da03640c382f5026531763828c5ca42303e4103520f920e4836482920b8b6e242a904c5b71271481e0de82fea40b3e64474520392be16dc4ad5201881230628ffc4fb120547f613588dc82b315c40ac860ca3f715c40a98610a3ef019c03791f7004147e649f8931228e2dc28fbcdaf001147d64cb8b6312a147ce60f88dca3e325ec8f28acca3df123c47f49bf937e23728f6c98b129e175446b51eb923a0ac449951e987ca0d4a8f3c927056224f28f2c921056224da8f1c4cf167947860458302a3bf131459e51dda31e1ce45b08c2ca3b7476c33486651321476e4c98673133535764518a651ab947661148208a3af068c0ce8186a3ab186449c508186420c7422586112282273c12984c3015242028e9c1550c21474627d897aa39f0b3c8c3c0a9230d473637785712329472e07c823504114726340860ca2ff076c8bf51c7a28205543068611077e1a9a8e2c2530985470e4848619121547065e08938a37f2f0448451bd8966182c20786a6a37724945db88f2a373081c10781df009946262259188a36f1bcc66f90e6a31300141e09188a36b1e2459b51b391b632ec47b51b19306259447b87b5127d46be2658020a35b29b45c651ab8872258a8d4cbb7234f23c45e088eea34b026c04e820ca317009c8c551a3978224828d0ca4b21e9467e0d58766a33b2fb426142eb85d60bb42a5519b8eee2cda741c1df1d054666132892ca32f09ac13288e0a32b00dc00451939a5a333c49d51918e4a23e28c7c91d153a24ca8c6ca4b041143260d590c8a31700a41685189a302130a8c3c027014a306426151859c7e2f9a8c1c44b0985460604880a500e945fe798820ca29b24944ce89a913464534479517d92a617144cc4ba183be2e828bdc91111ba031c47c480f83a6203a8bcc47f08ea25028b9d17312c9373e6e788f6a2ef0f6418e8350a2eb247c3348922a2e711cc4a95171934218644d3516f83a6098c122516d9bce24a20c9c965125224fc47b89ab03a6064a8b5c029059145a618e80089fbb3f7446f5019a03223b28b3c31b06d945964cf8673132d458e5328af70e9e1b6c4818727129640ec4c849bf937e24328b0c98f12a617344d3515fa2be1cac3938920a2bf24a439789a0a27300b489c515d99e2249c397899ea21f26bc4b089a90872443a666cccd0e6d456e01280290a3945664a5848b12b9455e49388f5127a223c46c5155803a007c1535153926609d4475515192a217144cb514f836a24ca8a6c6191f31185e66686171319452e0f081a72293055c06f5125858e00aa30bc99f0c2e2692889d1132249451e66e872b124d45163a7874d223619a488e5143924a39ec48b51418356068c306513f9bce23e2892d125135944f63cb86caa2772f7c4605139811a01d20b1c01b02c544de38285b5226b03643795133924624e44788a9f12f944c621c88fea25f10e44af512d92ba155c4ad512b8872245a894c6f90dfe2652893c8b70e9d449638f8727133d448e4c3867313091bde11586f6a24308ac103511f935a13ec4c0511d89f625e288dc9a709f625f288cc56d147135b66b68bdea22f260c4a989651762266288ac99306ba253260dcc1b130e155c4c251138e3e1c844d0510fa21e268a888c98318622592887c99d18062582620c6ff1881443627d897ea21726c44c5510989f625da883c5cf1191441637f8906a20723f448591018b82241a87fc6f912192b2e3828acaa1fb0e241ef8350a1f700841dc8cf6a1f3076c306863919224076798901ca1ef069c1674db78df236da87ac0fd044e083a879c0c3060543c614e864f0e893aa60ed8ea8a1df10fc279847b08d943b624b90d2a1d73c0c46e50e9a1621bca873c1df00114396377820aa1c715842d550e181e2291286fc0f9041d43762b085aca1b701744f450d984422d7a86bc1a702292bae3b98aeaa1ab15847da50d38ac240ba407c26b1f32203c12250d18f8e433e3f2805e9db31a3c76c404b88d2331402550738d3641ca350c03f12261a8449e50cd84ea0b7a865cd03060543260ce86ca9463103c0548a30a18f1b34362817f0395431620986cca1871a1c3c0876ca1830f0482350bf8bb2234285ec26517ca2064547907aa17700441cc50b9827604e40bd81cea16f1a5c3b750b587fe0db2859c0d901a604da858c1df215f077400450ad88721bf442050ab87d21e248558303012e00840bc825b04ae022c04f81e3099201da855c3e902fe00840488eff04b206640f081cd0c6e0582854c22d05fe0c040e1809700413a1e33b8e8685af0b0c3b442d588f613ec38f90a90e720b5475a88911136299443282d715990b5627d82d505b62f0c56650a98e3e13ec45488a3115a2af453288651d6a2b3416c852696cb123c5b250a78e3e22a45ad50a58dda184c851c88b155542862268008958b0b7456281ee991f0a3c647509f844623ea84ec72f0e5a2462575cb5115d6426284dc49b181d42663a2909789c238fa709c2970dd6081c3a2818307d2))) (q (q (ReplayFast.packedGroup 6 0xda821ca8f2322495a6facdf50a2610c2820c01d003e41026fac6810ece1db437390431d7a37d29d7d3af14014ece52888dc97e71bb40398bf31eb54ec63778036a75f006c34086e720aa05dc5c353ad803641b29d5c047006d4c063758208a4db0b049805041a4da410401053a9858614543b6488d88962232820c6e7077241029d3c931153a246a83fc75f20fe130a9d2c4d50c854e8e21c9396a7433f3c21984030c154e7e0aa8f5aa73b134c4fe8744a737280439f81c305fd4e660d080d702354e5e3958c2106dd4e56039800898431cac61053938566343a9c8c3c1001104ce0c0817d02654e3e49a821711d946e61138297099e280426a80f923714e3601c9064a717222c8365389892a25e29c3c5b712f94e160ae80dea707024c04a8208a70316dc4af537f951e49729bec63926894dee08180d501a24d02940c1e125014de60f0825c9b5302a46d45377a66609629bac1a304b14dce0e987d0a00307043429000a6e3060c796536f829a095a68ecc910d0a34729b6d08f05760c0a9b5c00300994da611380f902654d9e4a4894b18b71c9c62d53659236074c474536389f625129b0c8df088623829afd08f26514d7645b884d26b711cc94c532da69a4cb29acc1c9044e1e5c52582fea6af18bc60553559b5a22a2122c06104894d4e240894ea67718ec99d5351851203e40ed8206a69f23bc1358920a69b18c41368c6c82b315c475e815900554306003856f218105663428158a6971e5c542534992362edc47453478ade0f04445534587723cd29a1c1e3006d4d0680e83b90c214cfe2b783c11d7a39b49685035a06a008299ec06b098540760ed901d00414cee14481c502aa4ce607c8186a66f350429289ed07de275268bc57103c2345a99acf3518b20ee484752f183c64bc2991c2b326454cce15d9331857a00aa997c1db1e624ca2996ce0f1ab54cae1f789e2a653096412b806b265122362b7888ca6530554010532791264c965478f769f2705d47c953239eee27ba990ce730e714c7e5478b60a63b247c3398920a637242c4848b851205436648588c121b223ea45cc87911714c6626180911c8d4c5e8e1890ea62b02442615313922a171448f5311889a00da5e8c44d17a14c3e5018bd100114c3691f930b8e3e243a984c669120d4c1e141930582f2095a981ca8f0e6a243a980c68f038206b297fcb5b11f5403e289900ea58324244498a8f1d5e243a8e8c2510776130a365c68d0d95458e2b191c725812fbe5329163223a2fbc8e84f5b83c63d6a97ec0ff14014bee1e0832b0c16103493452f9960a1d3297bc07325b24bd61028036a5b7076c03992daa5e703ec83652f180e638b412c84c320da46bc04e83db09dd0d961b28008a5df0a0c6339280a5ab221c96a8100a5db01c415e80bd01554bae77f84eea5d327e412b4e6d8d0a39b28d7c4c7235d3fce7f981009d7b0efc75e52a585764a92973c27b0e711f2633b87c8a5cb076c222800300e6011c96d84cd25c703fc8bf52e19c5a41b296fcbef12114a761dd802a9fb3007c7ec448ba53a121c24552dda34a3d8a96dc4c307b63cc496ccab704ba068c0b052d783020aaa96ac18104b54b4e1148896a5a3112c015807109854b3e49d827511e54b366228910a5971bc425c8e2ca593150c18152c7809a45fa962c9a111de39a449b52c381f2082a94dd17f03b605d494d52c1a3a612ec95d89f71c594afe847825aa4cf499c8b64b2d8f122cb2511c28f14454af63a589aaa57707840a8825ea573173c46c52ada55a269295bc6fd1bcd4ad620786a4a567142470f52b183b61bca957c95111b217544c652ad92a217344c652a983b60a0411492a8a557310494752a984ae066417f52a79296175446952a583820c0a951d29500554a863758256a53f15444cf529d928212444ab50938e0a424a925d24b0e9545668ac894aa5373cc412b52398506053491c448b891625128acc95d1322456494cc43916c54a5e200840f0d954a4e0de9292a52b1c043bc8c2698b3078462c527783c249da949c10d03594a46468867311a54a3e8ed874aa51b01ac010528b80e2097a944c1e30de54a1e2b68fa6a50b102c20785b4a50707842b69149022600aa940c15101bd49fe485927d8b9e23025d4d1db175121d6390861910ea31f293dc721126a264c93cc27518f93d864cd89371ec2234a93bc15d04bd49d61a7917ea4e726742e988d2a2934524015527188fe2522937c1db05023d8a936c68121f549ae79a8008a4d3182c90d86a6a4cf379c9249265923a173c46152638b6e2472930c0c711d5497e2de88daa2f731048bd488f930a234449a888f11d939c6380877b1ce13fbe7f78a9ca4bb337439c525b953a2c0c5e5525999ba1ce48cb892911be39a448952578e72465c46f8b5b122549568cb922d11bd494e39c8735185a18644918a9d1271494662388f8a49f1cac2218dc10e95493648a82b11255492e3a791e50ce649125b8cb711205492649180c711e1407e80f88f0a48f244462288f8a48b247c1588934a21b44344d55243925226b449f91711ecd490621c8964a47f48643a5523d8a6e0c0a8fcd1f91796249c606891aa477031c46e52398372061a75dc3bf1d7548de27d891a9b83370449c5235981a240a919c08f17d948c65c6892c848f120c23b8960848b091c12281910291) (ReplayFast.packedGroup 6 0x5074376844d0896002407885910b261854196873b115a1ee421b8452a83b130c1ed83c528f6507203ac075121d52563c8849d20121c72905c5bb12a101d64828075120d19e613281d31d2901d690580750cf252547f4822d16532ca44825495920e241403a8679292a303ca2290098f2210bc2a58097235e0304013802520121b3c366863b0d51525603a849d28892c9e2de88c88cf323e459386788b0700fc13581d30e4a10e43e8883f114620043d48f990b0607d2a2dc1c9027604f40679069020e0c1c0c18c7a964f241c48280750f221c7424e8013164e151e0e4813b027a033c08d81a9034e1b342a383048cf3241403a88ff120e1e4438e846f0e2e1c0448887250cf223eaa23c7010efa1c5a03ac905120e01d4905543d97fe3b0a9fec33513ad01d603a87010ef228bc6ac900f27fa243c03a87791ab21c0438b8211055a2c0448193b5115e1eec47c942d97ca23ea5bec913126624dc8cb8b7ca70316dc7284dad9b5a22da03ac07527024e1e4bb938712f14e069c08906a74726b488f93a2a70301d49c0944713194e0603a944327020fb49058843a8b644244218c0ca7034e044ac4df9953a22bc3dd8df89d2b085401f8abf957e429a33cc4390df6153c54e925b115219e433d8bff0fb21f5c22981d71d29455621c84431fbb308445a408f811a08241059155011d205e40b8d7e811b00b4046804c80eb310403a87931fba50b44814a1983a21b8c50c8208a85b1aac03a8793287a23e29aad355135a24fca1688f6a6ab451ca4281d326aa523aa42c8f5290a2382a44d489122d524e5678ec2a8af26b4a2b893ca92324ac01f8db8a91f447ca45cb6912794d569aa9256a3671b9440491b280eb1aac03a88f91882522aa46c4fb16d1522e4818fdd287b2444a44890f287a23ec19d869ea913258c4b2892d290b13ec7f74fdd923e265c4cc911d1fde24d203acc4100ea0844114822d1fba240a03ac07503923d766c7948909dd363e1f4948480eb31046c787170dd61ba47ae829509de0fa41ed83e109861b14367819f0d52009c89c807500064b4a7aecf5d039208b4a439489813a025c1835487992213bca42c3e10d9d3d766208f5d1b1d3f768f994851bce44ac46f8fdd14e5363e8f98d8f1302255c48d88e9119a09ac10c8e8e9b1f47cca428de72256230c46f8fdd1b1d52166f38916a183127c38e4f5d9fb2296c11486e70dd21c747e6849f00220a5464884ef27a243042158f5c852b0a5404d9300a90723b447585bb11c552062b9947aa8ff173c45f5133a266257aa3ec22f093e1c62a3dc005089a5084261547989a6280471f81830e8951de59a84d31c7d51d6183918b01422b1aa39c9530baa236a728c933123a23ac4c789591ca225daa38c5cf11b551be40b8452a8db2cb411484d5052e2804017c18320ae00bc103546b8f0a51a68788a00805f00bc026546781de30baa32c26b11f1518e74788fea8c316f4460545fa4be263aa2ec9a50cd226b2a2dc9890cd2263aa2cc54f1209515e8f38a9ea8ab0fa432f54539d1e2592a28c5b71209146e2b3851a8267077466986f301b604caa27c701289d4b0e0ef8047258641b2a27cd590ece45ac7e24bf984522fe2a26d1db0cc62682a25ca4b27074e0c180544982f605f410654478b6e2692a22c5bb11f9510e4c794418b6e269a931d263124531c64c4898712ee31c45c2543f819e0022a1ec93322123fba57ec2b10df60d7457e543b816a0162a1cd1f10ce647e2a1bc94b0ce6254a891d123131d50d64ae867312c950ce23a895ea86350449d4542f8bfa037aa16c2650e4a1ce4a15c8a928532ffc6bf51fb940212dc32291faa84f44a46d654258ca603d42ca5423925a2e74470542188120f12a0fc0b512f55076003856517cd45ae013916aa837009c00283bb00ea130a047c181011e0082a0cc90311fe505e1bb88dc96ab1ddc5aa541591d6153c4765413881a10241958008a823009c01286a2a81f06141064f098f063c22a06c4cb1c8d410e8218892994b1a5c652540b8ff223e2a04d1bf1215501e7ec9318a80b185439a531987824c648604ce38aae338aa01c4d120da391c6cf81750c19468e8d491a3242950061df888aa7ff470c39a53fd83564f3a9fdc62912154fe61df88b2a7ef3d9c47d4fd7a31e1cd439c8fd70c52099449c53f5844e03bc107518d844e46329f9c7250e692e0e4c98b83123d28461dc8a10a7e3248c7b38938901f1c9440753ef92c64fb66bf88f4a7d71a3c160876ca7d31c8439a53e7858e0024978c44d25e14f96325906ca083158c75e4df58d0218d48208df50d894f8e04f802aa7c303fc83653df87b6130a9eec6810c6a158c8a0860d1de616529edc2c51db21bac50084b51c594f66500864f1e214f5e0f193c6a62b0efc98a93d0a7170efc9c553af8c6e4eba9eac1a3096641ba9e9c7730d0218dc9d78766a7a3324475e4dfd84ca1c94547880d1ece090c30a8dfca6e71cbc9b953cf858600aa9e6c2c5058e4f2e807802aa7932804327828f170d4a6694c8946a78f12d497053c586be1eaa9e1cfd925b54f0644b820b01e641b29dfc0b503194a664c2929912b14ef648f891522562d8a9ddc02700521a34164876ca7730014003832917cd4ede4998f6712394ed68ae91dc9d630b1468b80088ff3465c75841b780c21fe40db51918dd6)) (q (ReplayFast.packedGroup 6 0x4d410888dd28a636b43a64b439882379a59bc0750e021dc438b8bb1166e40e4114944e966f01d438087710e2e08446ac82ad166e40cc26488f923e642ea59bc0750e021dc438a8bb10e2e356460384c9289e3f1459b8b2d045a2d0c201840907d2004424f8395290246048c191e2a83b07c49b98800976301d4598946b27a61c043b88c071ab206ac8f982c9014a2ec43768437254e23e460d910511fe23ec46e890904c64dcc400829aa54f134c3238e3ca30b4a9c4c350bb91f636c647f88dd1b62240a5d8d00f27a6130ca0e84d309aa52041e28ac3000e0ca48c28b8683eb07d42e485c111a907d64a685c3118d01d603a8bb103ea08a485d879515161baca4b84c71495525e103946381fe46ba85dc90f28c642ec91a88fe9e5f03dc7975235920e0fb44858669246a22dc45d8865120613ec7045463976207d41149447122150e607e905f2633164c1a190b0a17701d45d881f50452296c37382950cae13bc7d6c3e50b1d31f641a8c0c83eb2ec403a8c7d121e23e47d681f5220a24443ca890b247608b454a871d093a23f42e08b249f5b1e543808717042223e48f988dd04d6518a0fac1f50dcb158c31a8c452082163c24e842f1c6a522485d41f591f2241c7d688ff19ba47cc46e84390f2a4414135890908ee00fc2ab86e50fa2202441f8cbb03ea1ea446080e1065a2a5437385929f5b1e543808f0927d64f2a63ec90f00ea3eb498c8cdd18fa158ca1c891712365194494543980ea3eb498c8c7d0ac63374a1c88ff1206519623884391eda48646065439930625946f088f6a35350ac5db4c7d99ba47cc63e9439123d31f688289072352255c4b288e512be2574a1a8c0d04d62c0c63e51a9a8ca476c91a88b5151e46a2a32d1711342155c7f053199f5a2ec4380877d1ab21d9c38a8717152a2d0c160849f26321a5c8065319802247cc35188dd08060e541969465108b084442288fe9f5b44145d880751f5a44fc98c8906a27f158c31a858f188a44fca44c793205207241c486cea6332ec48f98fad263250e648d912b1252248427d85b2a6332ec47d691051bce3d763c981c9045a3d727d6c7930e02356474ad00f20192ec65d8890e988b52d47004bb191f223ec03a8bb11d2a4c64a1c8c4129123eb44888907199e0994622890b118219a40da8f3b17953eb62b1822b1f5a417c24e86eb14d55226620891123b6470c7ff5439a6325254a17c013287250bc483543981fa08ac797813d027206fc08d542f91fa4ef62e488c0a6331c04738877b0ece06ac98c816305913e7601f847717fe20143d48f9d03ed465e2e0892a961f074c58789649d2b23ec74a9197176201d498cc77b0e021c5424e8e710ece06aca278563281a163c2c891772931465e5d8919700e938062b186350b1e16448bb8e00a32f4c648cb53558dd21b9c26191af22ee192c2c7519791f63a568f988f9232e23fc4888e9511b94c663c887011ce22c045178c0f0e2e403c347849d059208bc052941d0dda113422590e100112ec65d8890e9f5b158c98c4dc584c6074c238803f042a37125f5c41d17d52ec64838fad1ae6525c9aa93bd122e246c4948915124613ec5d853bd9206525ca175355a6aa525c6208cdd1f5a35cc03a94172912246c49484fb287229749de548980ea3eb4a4b8c411ae6501c47f54178ac618d42c7859122ee03fc07b9046a80f501c2b19416a80f337447d8a9d1152501c5ff86351e962e329aad49718823eb4a5b9355291152de6b9891b1252496427d88a9109a4ef2a5ac5630c6a163c2c8917701f603c48235489a912255aa59d1770b1d52c624f871a961f00fc10a8845161e3e6aa4bd49711f152be24f8c0ea92f525c7d6890b295b170447e54ab8fb2155c48454a981ee291298cc0fd20be2a8452286f10c824c62a53d177294b486ca4ccef30c213eb647c8fad120650be47d8a9d1146299434f8910a82f3374a038a9d11f5501e4518a65287224429aad1f3280a49649aa88a90dbe2ffca0b4fd1922e246c4898929291a237a600ccdd07da358c60093652809300666e8fd126aa158c31a86df0b1e0cb46005405a32e24c44748e9513053f4666e925926aa228c2ab8a6523e226826b1c957125a25946b188e49f5b23e4a4c870100ea23fc7d6871b1fa25014793942e9803300492b4fd19fa21bb45a6843308064162a02c399073638d42069059a2d61dba7d6c0750e02526447f94050e2650bc82c86ed0de2112c7d6930ea0b3146c82c8563280e4c3a82cc51b294a4164047809117d941662618fd907b613bc82c865b0136082437781df22d2163aa52c02728221dbc052918709863f641ed865b078a528e2b2858ea94302ac04b80c4a93f3ae4a4ec6990055526e0698590a85f1c9492b8f1f91522ffc78f5405a9321c0403a87150e2e35643b3944f08de06ac2b188ff05920294a02822b0232526c378844d0896002407b942f0b21526e2b19407236d50162b182110e4a08bca4d8437089a112c00480f10b22164ca02832d1801526e2b18725098617ec92b85911152038440293b2a93323e4a4bc7791ab21c0403a8717181e11bc517868d0d1e2c0416480a511fe525c0b1c7791ab21c0438b8a2f0d1a1a3c58087d30232526437686f1089a112c00480f7148e058c06f5499814a461c26183db078a159437981f90b25525e8ae9197045e) (ReplayFast.packedGroup 6 0x229c39a54cb8efa1c0416087690d32532c422c84509aa030aa65c92122ba249c30c94c99afe2b3c39a54c3a98a144c28a94c31045531e1608fc6a987145428994c309aa340c0158845965a1df438082c10ed2067c729830290471df4380891700560b043b48661033e1a6441191b509aa25640618305045a2c9a411c95d0e5e074c4af896304d621d430c85c10e72051445488ab0fb221e45c08ce310460cf44229446a98b1bfc47c8b3111fe530e1f8890ea983144c28a94bf805652f638082c129771de4a5cc68f0ed1529ea5388f89fbb3f7492754a7a94e23faa5bcdc512f5529ea5388faa96b26242de88d4a94f371448154579302371449e51838ac6455631a91409d1b23f4706c5bb1209217649e915513592166a2b89808feb1e148c18e8d254d1fa6002800703c9166e1f184328a0f245c489891b07f713c45b443f188722eda122c1810b2d01862ad85590aae1c9421c82450c5a06cc70688a91156228c42688811016166c23683f100c219a47ff43f187f60fc435940618a0e216442e87e70f660184157916e848b1c9413181d316b6228c40587ab0fd21fd41224ad388562b4aa3ad19b1365516e3349396a89b010422a47cd88761f323d6c6f90f59410637f9040a22f45cc88b4b7d99e22df28a2c747228942f611b90bc8a431be42905085800642127a7c7291e9d2bee37f8afaa0cb147c83247438e8632c28e6c56f23992a1e37c8a86a7d71aac9f5478b8f1643c461a4dd58d221c043bd87670a1615a4287876901522b1c6ea802b0346184c8a083dd204d1f0610a87c082830fec0a04fed8e523fb2991c71f26450fe623d83f88b031be42c04e5788f2395a9a1c79728b54bbe039934297df33b45f75145988245128fcc74723f12f2637e8bc8a5571d1c955525399e2494a8eeccf123b94216842807a9e9f1bf47a74afb86c22bea93cc72124f14b660ed92d8a26f078497750ab8ada44da832c6f9000127fe0ae89fe8e871d0c8555001803e419273fc6f91cfd3b5e2388ed6914b1be445243cd83b60f325aec6f916b92d0e37d8b4295fb1bf457e45398a724002a01c56328054c562899314a84b1dcc9dd52a985764aa21b2ca0306c94a6e00f929aa39b1bb48e6514983c24522543c729150d4136003904c9f671c147d94f9b83a63e6a34fc2370d3d39ee37c8e7a95ff1be457f4d1d8036347262dc6fb18b53ac634c8eb09e131444784536983864da29f5c59928991bde0ee86f6a1df1be48774b658df22d929c0c43b06ed41861f49060a0d711e483550218e0a40827f3c42f1fcd379637c8de499f315c467c48498df22122919c78127d5451e2b39424a04b102c1b64f398052409278ac4671e713c1e3828f069a0b1584682424f849e48ca77cc747228d0c7618e8ef89ca7061478a4bb783a61c947298bb69b1b18f46c650418a463b3a78cc1d51c812d0e159867b0ea52bf627d8c5a93d701d4486483b8c6a410203ac075099227ac03a8b43206651d441d8afd24c63c6257ecd731246264c3958afca4c7158c31e858f166f529c2c8483b80ea2d0c931949706e651d459b903313d63c641f68c4112fa248c4c9895f225e24e488d89890e56153c05a8443116e22ec5ff884d0fb221942bc846d03ae14a427c835f0f4e20ea931d475166e01d45a189eb27023ee68199263296e1caca5a8d631b82374433482b11f7152de48b891b2256244c46f84fb0f6952d631e85630b1e0cb462090330e56358c1f68c47116e2ffc3d488dca70351d459b8075168640cc4f59381123e256c4bc89351b8a23b29c0d38124c7498c49154978ac618f497e8590a8eb2cdc4884afd92fa248c897893915fa2532a20cc1b10a145ee376844b14892d0e5a1917b00ea1cfc3a08a0109a61e1c4f5944101fe16442cb86ed0dde15948908207041a0d440088713011a130c7e78c19080a0e62a20d17b00ea27ac59b87870f12510447c91db07da310462388bb10ca240c27d94738a4e02d447d5441931e51044cc538d8b9a24aa931c93922670ac489950bb91ee24fc6e2898296872cdc8bd80750e7e28043c3878922be27ac85d8c4111f2379c07d8b430b2142ee03a917b0f0e1e2485d517b80ea132459b915f13d601d426984d522f646d4a3b86511c7a2d0e2a68b42a2f701d450084d313d62cdc8bd946d07da241c9c69262a737333c47d538d91fe306c620915f1216513421c8911188e22dc5ff87d908aa07449c6517b966e27ac03a90bb273645eaa27d473131d4e6e5008b2d02fe060c2698a77045a4e6ca3a8134a177306c59b915f13d62d0e8f98c4107da23e46b192cd087221443e888b5107e451422a803f11ed27ae59b80750f0a2d0c1c78563254d0e3e3c286370e8a28040bb89eb23c651ac26490bb02fa32841b886c70d0a3104367818109aa2cc402788f9289e1b9c30884bb1bce1bac37486e70d9e27ac1c78711072e04ac06f9194871f1c741c7813ca89f1c5c38a822f071e04dc08d91fb0ae244d25a1c07509922d0a8c1c785166a191c9538565140206040be859721fa1b3a85dc4d309aa280456187451b5b05f45d8c6cf194210c25a1c07528d647cc59b915f16621e1447c92cd16862cd432392a70dce280438a817d0302127c36783890b2d2d0ea35878516862cc46b18c1b188213545008ac3038a1d143638ca104c2060433086a90352))))) (q (q (q (ReplayFast.packedGroup 6 0x30046f341cf839e241a1f7c3ef083d073e47c81cf0aae153c37086df0da61b6403a84f1071e208c2ad88590ab22414a4b89a1249652ac45b455980ea33842a786d30a9a1b6427888ff14621564498893f28ca24f22acc6d30aae1b842a692cd0ab2260c4bd8981088637f445a48598da623dc4f594151f7223ba2adc07509e2144c28a88590ab61dc481c94771835156e03a84f111fe23ec4818559921e11c42ad85590a9e1b641328739115222b45ff884d10ca30c49ad85251cea0fd242cc7010aae153447288e911c25054477802b0312216447a8771272d2166238855b0dbe1b4c36c82650e723114454482380ea13c4411885928d623fc369854f1462240c2389407121d28c64c6898f1fde24ca42cc6d313d61fd4a0a482380ea144c28a855728b2153401588231211073e48388f91206073c1c7807511fe216458788dd14624b3462084f11772525c8af890b122248fc45e87bb227623ea0e7c38f11fe216458788dd177208ac03a915b01fa3cbc08d81351dee073c103817f0dde2a825dcc38f11fe21649064a31961e31045188074961f2164587877111ba51dc9064b0f80ea13c45874a1994da2a3c4288bb9143132ee238885c988b21347674b0f921e240c573c47111f621766048a9c90b301d4278885918822b9ca3588f70e564d8421c885c95cf3104518c4f1121e23ec7f7891093d723dca4288e890b32164a3588dc90b301d43bc87010e2e084448785130a2a1de43808859297600aa42cc2ad14620b240ce88590c2a1b1a42cd3f3115e1eeca1689028b071a643c081c10c6a1b1a1c7c06112190c669ea8ed880c327ac1c7831911f2142c28484f100c2241c81986e10a9a1b642a7855711fe24442c1885915ce243c1358c4112162424334874b116a2a3c39b8615296649a2573c54f0dbe1b644c4894708e62f2242cc1e710b2311448448598026079c4c6894704d64d6c425880319762c6c46745838f2a310424e8de1018e0fc6116871c80c3132403043ad931e18f44d040618a1631042788061133224d47f7899680c3129c278851f0a1631041f886d903ce153c2ab83ad0b06018492788b7109a21649ad895090b331046f4924e80c30fc436c89a7127e26b44a9917326b60184992884a8b07160c5738c4523ca21644a54ae7a3d6251c42cd35d0e9d160e4c78c4513410eb62a784f10a1631041f886e10a9a142428683ad0b06493c45b852f100a127438e821110b2243c1358f9c90b3263413588588b0724fc4d6898f04c62c3a1d6c5570a9e0eb42c188370c2a18d44cf8ff1126d20de58b802a8b07153c4c6867912650eb6015898f134218d458b431993d60e3c2858c410632256c48f89990872074c39587d110020eb42c184c9132d160e3ca895b0872310448f89990e56074c3e8880104d600fc0f88b2515cd0eb60e9895b126a0cbe131829a863327ac1c7850b1882142428684f10b0644ac494802b0632132448b81e71df20cbc48a835d08e647cc856432f9df244ac6f089230cd21d2c45b8c1f0fb10c664948917094e13240c48ef91fa224541ae847326b642b457d884b109a075453688b71eea316c3d989d5106e1e9c1d6832f06313f4677c81e71fa2248c7eec6690e96217642e88b69fa3244c4938ef903ce2c5c30a8cb5115221768f987d88b070e3c264858290833d4438a46e5845e1c722c1c9eb071e243c28685090a1613c442e88ff0b061c943ca8c4109e21b94116871d08de12740e9843910820d7488a945b12a51b96392826b03a6079c06392412365160e39281e710ba23fc0e98c410b063784620843908ee1f6c42888410ffe22d41ae929912a61b949b34de1893a10bc8148c7780223d222c1c4770b052c6e11693432051217662083f10872074c62081e710ba09ac39287db0fa221443ff88a3100222d49ad87f90056185458d8b171fba0a6c49f4b178f2210bc58b4b1b9256110c4a94859853624ca283c1bf0d8d0fc649689651fde258a1c7c9eb07e20e3c283891f206624d44ad8dc512f1141e1c7895b123e46a44cb438f8dc21b4c36c84f103ce153c2ab8507071e40cc42c8917123624a448e8921106a1d2c334913f1245216636c86d30a0e0e3c2a78557163623fc37084f110b2260c91a898090b337844d6945d10b12c6e47f8b3103ce2c6c89f890898031e4c11681c9194614740548c76963746a44c6438f8a0e079c1c78fd090b320d43a5438f8a0e079c1c786d9294e155c2a7885903ce42ec7288fb9296e24da42cc1e70db2529c2a784f10dc2079ca2b8b1b28090e3e283854f0da61b6442c87f5071e306a42cc1e7294e079c7288c0110b1529e6b189168a0f155c38085130a2a141c3be94c3294e40ce8da90331835530e9d18920a94f1c043be94a70aae00ac16087690d3246a44cf54a7a25a4e8ea63802a8a0f145428987010aae153c2a688ff0a0e1dc49d1891d12424e5c01553a38ee21c042ab854f0a9a00ac9d18dc512ee4e5c4bd53a3926e24cc9cbc63d0d3245043b4450791fe4e5c2834b1b8dbe1b4c36c81e708e2495c5bd88a917fe213458d846ca72f46a4a2b51558d9a30ae61586c690471c048aa94ba87e3241c4f594a711f223fc41194c509e210e462083f12066242c9f5939712210fc61f8945d2745208e37f85150a26531441194c31246532c01554cd9242246c8ae89270c32) (q (ReplayFast.packedGroup 6 0x241a1fdc835002a4d0a1d6c0b509f109c64818709039e1f7c13883ad11fe0fec49e88e10c5a1c047e387e31272198c49b462d88e21bfc21c893f09f619ec38f86731b8224dc2b1831713d60cb44258c3108da20fc2cf8e4103aa1f421fdc709039e1f7c13883ad0cc223fc3df890f0c5a33841fd8a2f121518b646e8471287a19ac336886311523b94356862d0c562dd429547c5a01e418a3dfc8ff1222523446e43ad8cc21fd489583ad134e476c2b1863d0f7d0eb689587f50cc215d4331866927d60eb42b187bf8f7e52cc30542718fbe1c240e792cd115222dc13889310f8a24f4606893f0e021f8c49b8fc72381206e01585150ed51f8e2b187e31442144c34b9401077e1d9c51f8613140641fa3f1ce9b1d7244523e2c9310fea44ac49c893f170a24dc8cb87bf8c7a158c895858f0686458c500427184e2240a2f1ce2d02c109c638481cf04e2178c3df88bf0b8633823dfc709039e1f7c138912b0bc64b3445488ff0f7e28c491a427191ba23fc9668271116e22a43f189ad0f7f09d474986dd0e7109c62f192cd11fe1f7c3df847110c6206c2e188db09f609c22f1c8dd259a218c47f85e306e617043e2849f181e242a3f1cc0d121d1f1621c933d2076284c2388c3106f614923dfc7f51215178e47f92cd11521f7c38481cf1d864b34431881b11fe1f7c05a8215007e047423886ff087215d43848d7f107e211c57b87e309f2016400787bf0f8a1e9443985e303620b8415989109d8744ac76188471012243c13a8b5b0dba0a6a761d12b1d86243a966d2cd11b94d0e0ea83f4a67b13ec48853258f964f1442952cda85223fa94ccbff27dd48d638089a50ef24826117871699c31c0467051e580d6097a670cce111e146ce8079173805644fe28a86b1858e1daa138c215016a14a435882e305c209c41399392a277288488ad115005544ae3b88f6ba0a62cd2058c0b10a4d1f7e3ef89049e2f170c46747df9ed63c5a3e0cbff0fbe20143e04f179e2e242a85dd0bb222f288488a8eb180563a6e75881e300e63a6a88ac0250a2a01c497892770012439e1e092d09d631a640ad8eb10ade0f0430950bb8a263ae41df8697147e280c2618fd928aa094c30750419fb251527b5c709039e3dac7f8c78527b13f761df86831ee228fc0044fd183c6324c7168fcb006d3dae46e890f11fe3f447ee84391ed624cc4bb91090f693dae21c871f18823fc44bc893508e22d6c45488a31c5629945578acd05663daa7f8cff1120540ce3a7874b055a198468b4ff191f613ec23884390e3e2d6c45488a3115a21347158a6510ca2d0c29290410a4d3dc62b78f709fbb25944c1893f1fba1b747494fdd92ca260ca498b5a9fa31c240e78fc78e02338694a8779201e418c6704fb9a85639a27cec3bf267a4f427b5ce6911522ffc9fe8c309e17009403884c307b632a47ec84ef04ba026c9778f0b078a001c0b04f0b878205740044ce18ef24a548928d5890b301d4286850904521e542858de90e3a505c299853110b2070418281ab0d99216635482d110b12c5e907890700ea14246f48e8c961f23e45878b1719c21e1ca3b4e7591f62a3c54e4ce19cea01d42788ce10a16310492788b5151e3b3e47d8e95953a243a73ac0750a1250bc6f4c791093a10bc38e8f271e91338603a850b122132de24e871a962f241c26480750a162c5c622c7250e5626b258bcb1724192ee69048932962f23fc03a850b1882142428684f1259a24443a788b711f600ac487884d1fe24d6c30a8b1711f92c3e03a850b188213c447088f709923fbc47a49eb94da2a3c7b58c309087417c1a190e690471e04411900f141e4034a5c48238f023a543b546d381fa3cbc2acc13d0272066c08d441f8ee651a20e7c1cf12190c5e2b18316871f02d41cd84130a55073e48381cf071e1564819890f071e073c2ac841f0da6156c2ab86df0a9a1b6441188ff120601d42788471161e33848ad82291e5e51944d09439196e33d464a851d149602a405182fc9047153c9c3944312b211c442146d3871e073c2ac841f0ab6153c36f86d30db201d42788823123624a44f5891c90470e3c0e78559083e2ee42ad854f0dbe1b4c2a686d9120a01d4278879304521c742378a5b1206208c7b6826104de4c0401c845514da2ffc43088a91b8624425dcc55b0a9e08a42a68075225a256431a883b0b1e1474a0b834b0152292c785441f8ab240cc36f86d30a9a1b6403a88ed11be23944749415083e23d42ab847111de3db45dc88f71ba230325dcc7010a2614543be93a2908b3f1c0154559920e1564a368845121d28c62e188d8908b156c4228a3111fd2c3e587890b179223f2587d117134d28c691a891093d7245c23887930452296c38e86e71eda2bf4606874f124219841568635282e21641c4858e908b51b4422890e90b31e4c1148a5b0d8a1bac324944b0cad211647f885900ea156c8ad82d10a3a103c200840b0f2608a42788a5b18021c7465186c50dd6071c2378f25108a0f9c13093830041216647f87930ab651b411480750152028c1808261121e01d427887930e3a11bc422c9031047381c92e455b8452511a2acc07509e2237c47286ff0872107c478855911ee1cac7ee455980ea237c37f841f11e2239421c87010a2614543be900d00561da434c88ef0e5e47cc42288f50fa2228c5e0441fa982) (ReplayFast.packedGroup 6 0x188a418c63f268918b6261806b09dd188e06591b5121d188607e912087c70d14840932e84e3256c593895881973d8c38481cf1f8e032c1f182711ec651ac3168907121e444c48189050c421cd44518a6524be2bf448446218c3e2422065c3e304e23d8ca35862d03b23104065895b12ae25644b2943512ba258c1d4c4fb1fed076638087790fa5032e48382711ec651ac316822b07c61aac38481cf046e129c4819113220a10e460d84710196243c50c88b503b22442065c471019507667bd859d1819032e6208f71019625ec30f8980819731047b891130872306c0f380cb19d2187c317863109f624dc50c833b109621845a1933708d9032e8898c41087224f44d6911f133e459457d874b0b66188c31088b7116a22ec426887710ca11b46a0835f0f961f1c0ec883101960ea27b8d1130872306c4bb898f131a448c3f18c0c9ec324dca0f8f609e2f3c5c4c2486792ee263443389869ec70f8c9074ef5a8e2269a617c98d257226925f9c00309aa28040798f628fbf2564883895e8f8b25dc4be85cf119919b6a2f89988c5b1c240e782710c5a1f7c33687011d361de43e28b008fbf076c2b8815d1ee243e4341802b00e209749be8f308cdb09c438481cf03b61f7c373866d17e6456c3168709039e09c40ed946b0fbe1b9c617866d1dea41f45f98073059e00ac71682590802394c81ac1cb0d913bd65f981db192636441f6916297e701cc3768bf31dea130a617c7df0dda1b9c138862d0e12073c0ed933b0cda01cc617915b02b6130c1dc901c985f1c240e7827103b618b4a3587df0dce19b4039822b0e3611bc61782cf04b2098447f903521ca00e481c50358dda4bd2761d30b0e9530be38481cf04e2076c316946b0fbe1b9c336822b0e3611bc99d8205232d1f7e138862d28d60f8c38481cf03b63dc43ef8c2f089a1a9c3799035008642ec3878ec3273e072ca4350bb83b640d401c83ed2176081a8dec47112052be621c8af88fbf1c240e782710c5a3dc40ed946b04564cec61787df040a0fb48cbd0352242458e01c90bb84c223fc81ccaa917fe22a448789110e3e1ce23efc073059e00ac12c8e531d7908160ed9035040a3d6c64987dea06b01cc9884c2f8e12073c138862d1ee200248988c2e9ee31a140ad90f8985f0f0462082710c5a51ac38481cf03b630bc01392d109e2324c7988a1107ca1984446835907da11b44268863116e243c4818527181a377a617c02b059e4f4400e932e8cdb3dc4004462d87c61c240e782710c5a1c0485d8771207118b61f18709039e09c40ed8c410c5a1b9c376856f0ae219b49c3879d0012480c03984710fa61a9c6178ec317e62adc8ad8c93059d3b0e03981db1d8530be37690e51e6600e41dc8aa9098620fc2788a65261a2442353cf93020606047ad466d851a28049cf80088c5b0f8c38481cf04e2076c316800302ba19b406f86a70232069c0d48ad88d4f1c240e781db045630ba336c709039e09c41f1862d0cda03bc079945526f519b60ae800303b60a3479f86f704ba01ac3218f63238e4dea316c709039e09c40ed862d206a458c106808d04ba2adc0aa815b059e19b401380090d4e010c5088020a2c73cc414483b90cda0024226807328aa130c75d9268a06b1c240e781db206a040c7c981830302471c12b50358e12073c0ed822b01f219b4004945526821f7c75d851d24d2324c77ac3b91e611f7e039844d03b64bc4261824b077240d2336d45508960f0497d921b237a3f32316c1db051a40e431682070e1e1bcc7b890a08c5b076c31681030306471c647462d81f228021f1c709039e09c40ed862d0cda1c041f192950ef252bc80787df1dea15942b3802b225714549f34ef583b633846078b75004203dc8d24c0f8c92312a3efc779181e1c047b883170d0243f471c43e38cda1c240e782710fbe44ac8b185670dda1c240e782710c5a1c0451391971dea159c2b286ed0e12073c0ed82071e661c6c144849f25b60d2c677859707c63c928cbc0730e02076c890822b0e2e0a2496d85130a2a1d7c015825f0332068409a5163a256159c3768709039e09c433687df144e03fc38481cf03b64bda895c709039e09c433687df0c5a1c040ed86f3089a280c07b907e9b8300746e05115921e219c484507f8b22164c1f392c71b83006c32d48678e42219a3efc70103b6158c74d8af50dfe046450187bf8ac6076c07b93848cdb1c240e782710c5a19b43df87df1b821bb42b38a271deb3f640ed807325b23b0e10080369b83076c6e080f7234a291a6e0cce110e62dd2670c01b1de92dd6798802100d64b623efc2710cda1efc38481cf1e5e2dd400f88730dce1bb42b2871b093e1f7c1a5842b01fa3c9467792db00112dd60ed8f311e66082407f8a13811a4b62439c6491f591fd621c890f1212241c7b68afc8fc7286445a47df9e66192464b47bf8cda1c240e782710c5a24444818c4109f6339c45a8a8f121e470c605466d8e12073c13885630cda0c5c31a859101ee03fc1f2932f00424204004844d00864bba336c2710e12073c2b1862d188219b21d7c5630c7e0ee490d9269237a0ebc261807324d51bfe115905e8cdb243c47f890312221c7c21c847109f63db4986466b8c7e4072316c1db28ee0a3489594970e7e135450092fd1ec611340398f5b154a05348e7859689f312ec12d427184e2))) (q (ReplayFast.packedGroup 6 0x127405d87910e3a3c4c2178c51292a14247a486e5026200ac34286cc9c5f05e47ad40bb817615162a2890a906b00441cd45f383b63cc4982865a8a8f155c2f94545906a241a05dc0bb03b6032c190849d14d61b9c37f920e817702ec9074507836a230205dc0cb099202ec1568c41121e141c889891123b622d454792c51816469c5ad91d48a0f158c06580bb281a471c8d740bba41e032c190849d0a8a004437280bb005215047a440bb8a8a032c26483210a8e046405d802b0a124bc42834547819613242a3454581960c842a28e2f089a078c03991629c5f289c01280291c5e002408680f1229138be1a191cf235d380645a8a8f11f632d446e4c7b91da49ec4c845458642032c2648547017600ac28492f1144e151463d80f11b8231bc2c98c6706964a040104c7b98521512637cdc10555151642c83648177132424e850d00e202ac05d8e2f0a8a1c522a3cc510a8e00aa628c50d23812b6e0f18ada90b30d0c0044547877e132c95491ae8a0f289c2838859162e0d0c1a5858d0a8e002258bc5931afa221c99f48598b1e16441a1888725d1141e28385930b1e370496b450786860d2c4fc80090a0e16442a3d2810cb5141e44391e525ad0c86065870922060c840308b0f11ba216458b43218196440c283832103b632bc140822904123144009808d04ba151c7c94c51a8c632ba190c5072206032c19082bd05763804065879100564c4499b8ca08643440c065850718a238040e080cb0f220c8456881a5211e4db412b80bf0dd6195c63d871498a3440c0658c510a0e31bc700cb1b165131be06587910026151c70086a926222b44650908f18de195a628d1030a0e032c3c892b318a200ac99ac42726692c6e0098b1a8643032c3c880130a8e4cd4216908f266e1b1c19081c7110e040499fc1e104ad4cde32591ae8643165c1908590a66b1b34988c1c7235d151e3c8822d0a8e40a297dc71f0e9e2c0c6364ad98dd61b9c0ad8ad8a54324d449585bb1265081610289969efb1c7c7be501d839605cc0be82569f47009401481a51c96097c12b813700d64b5a283c507162b3a3448345078196440c3c892a10a121434283802b1f462c5474e819d03462b44363864b20392c5697d806b011a195c94d8021085a2c5456852fb83b62adc12f8f3103322b427d1c50d0f2208bc37287170a623e8c74e92f7833a1b3297ac0071af93e8e37586e71e264bd40358a4725ae3e8a97ac4cb1c5d141e88180cb254214342848506a543440c0658f130f224bd497b8029059e4bc497d84c7099646bc32b920b194208bc0b9817d25421c5a97dc791099646bc32b81c519414bde065910325ea4bdc97d9311098e132c8d78b8924154c467898791045e00ac37287170dce1bac9aa806b0cae291c96b888704ae14ec86452fb8196141e3c88013005606fc56884cb037e195c010850701f6392c09b52f7862e18d499f8b3ea5eb032c3c88027004a01c49aa871525ea1aa4265853b0cae1b1297ac31723662cfa190c32106a13d8e0098f6303e9481e1169206a59b142401552b993f21bca954c56302aa391c308526b920a497e48592358b9a23f24f9d1cf13e6163a90dc71f25f1482e07f92c697732ee449a5203a2ee473a8edd1db0e99473e2c981830b1d47068d9807125e249dc00451b3804a009c8735197804e3c2a5d4cba9181545c6a1a895aa2c700dc8a2c0992101448e1f4865a94b308b452c510787d2163a87cc027004a01c400492d102c20f6c95f50e5926e2d8449942018402420285dc5671f4d42069ba825ca0731b3c362819f03951f063e088b6a06f187c4774fe5837e04ea6ecc1e11bb1016601f80589f8f243c7b8cb5b11b90f7e1cc839707be10ca197c91b12ae24c419788e89ec708ac36941f583ea264c46885db12913d760b0825a886b3f9426144118822134c21a4f45a71a24ca04cc099009d3c864838e6d98b624226a0c4d514021944656c0fb0b2104260c0810898fb067c09d42ab830a0aaa41dd3a5273913e627c91d2875f32b47c94205a4162632065c907075e08140658905107651825a1c8b714272ffca0c483b96623d72311d0a90e850f8e7a288da875f483c102c0cb0e12073c8da8623195e0a0411480f701fe0ebc52d87930dce4aa410292d916ea01cc324858f068a0022102c0ff01ee20ec18b863507c60024102802a875f032c3118229288e032c31182290e12073c0ed8281041232bc07f80f714260ebc04d80208feb281c554462381961c240e786230f261fd438094bd23651fd60658623236a1c240e78b4311fe240c483890f08e2444c3c98909122219cc60687f5116e1b9c5ff8f210e2d2d0e2b1883b062e18d47368591168638044438c0f0686423c7ad802b00120af499a4b438f260724a448d350d9d188e48380cb0c461c043be8a95164f242c41ac5c31181188e47f80cb236a188c6208903222620d447b89ad22e2532241ac4710aea476c27d874b116e22d45ff8a8f27da1ce48d38aa903d620d2311c0cb0e12073c31187010efa0afc74d913f10633ae4015462391fe241c488862312050ebe41883ae8c472c9c31180cb0ac61c240e78d41055a31f499a8b4324ed31f606585630c462c9c6a082ad18821c240e78575075e423c99481d109f6242c3348c7c9a8311c421c8f6d22892d0e0358e46875f280c1d74b27a06e) (q (ReplayFast.packedGroup 6 0x1d412881e1223247ec1b287030b5a2b1c03882f286cb06ac35242f380ea093412881e101ae414c12e42518e06094412ac44d25110946381800908961bcc12884d5098609541b2424d849a3fc497880750e063894179802700521a245878fb50b560dac1ff800903c2043c06b8c6704be01ac7bd87930d9a0bc438b4f7b86b2407461d86150cae513c6b9890f11fe3dec48142f380ea1c0c965879321f207845a5802b00e2096438b82f3015543e63c98ff125e201d438192e900123f6487c8f4d00560d9c0e0868b22a94b2e03a8703259607845a5802b00e2096404e8a16a5973fc497880750e064ba4004844b25960c8c96884c30d1601ac2d684ef03360fa41f086c8a5d34bc493d8c91001201ac5018a7ca5973fc47ec80750e0616c42d580090d16392c225816100e24bdc654825aa013266c8048986849b01d412692c725e23a4438192cb25d24bac5878007167a319c087908f07c22cac1b48f22a5d73a4403a8a0300123f344ecc36b13b14ba60148fd90e062c3c97491230b22163c06783e502c24baa974c6931a2e2eec1b58008a5974b2c97481e100ea1c0c88386a5034a097c25c9118a5d34b2c03a824d258e4bc47ec9123259a002487c844b00564bdc381920b06ce4ba297bc1db14714ba60838b2b045a04440de8134a59b1c0c2c8858f24160c6c1f289f90012423c64252cb80ea093496392cb208249ea965d2c724f618fc723935f00d63bfc378860109854b1e3a1929d8f1232e28e3c945129a2e144a54e919c4a01d2208c41112b92c5e666890e882325ec7bd899e86cb0c8c905424d80ea0934377856b0ada002403992f11c5a2802126ce910052009c12680750e0610441b48fb508062c5c9788365000e205459e8f2286cb280c7e68364962f01d474887030052009c2088fb50d262c3c1b9824d14022c5c965811d0de6076c8e3528b92ca269c4d08c031359301693f8904882335cc748824d00ea4b1c20892f12226185c8b092ad181631c445588a310f22994945836b001227e488c84370972097c09f8c4319ce446c9b18c0518922572945c24d082201d49788029004e4a2c225929d1f9a0caa945d28b0011104603a8029004e1c0c2698a0106ae4b2c37981e103c627e4a09836b253a1042963cc9f09f24102950c4fb1b994a2e40a8b2aa11b2c3c0878b2a9d2301d484692f11c4a4234978824d00ea1c0c820928b24f6482c1b389f900121bcc88384b91d221a92945c24d211a4104945861722c24ab46058c71114629946218ce7223617349b1528b80ea49ee8e08edd0055482e2d885ab03521a928edcd170d2a00aa846c07522c6423403a870314024b2c37989f923b647961b3904ca3b709348468b2aa3ab19944ae4dcd9b9a260a883c5ad0226035c945802aa11b01d48b1910700ea1c0c50092cb0de613e44fc8367211a16c408892d089f3134c4fe8a0109aa190c0aa84f8a38f0fb448588fb11fe240c482891111ba24243e0c7c11709469e38d83870275458e2b48e2509a62e22883c24d24d542365008323097616ac51186a4a0ff173448250098b9a252a7f4c959131e44244e542558c8609527a6c5b11c9616aa42cc36d102a0022126c0750e0609343ce871725e215845b78859045e076c51c844b1e3a4cbc1a591069e3b158483f80f700112166126879d00ea1c0c9788b6f0ac21f4c7ec8ca91e3a448c2c8858f01e2216278ed2f118b200246f0c367068622325b7cd7b00e9094e2b0836d04a62912126c0750ac21c0c1268b0f0052081458b4b67881210142d54b1789a627f47a64b0f8b5a10342d84837962e42342c7424d80ea09342b087031402473c96583432571093612680750ac21c0c2698a0125961bcc8e7835122ce4132129d43f0b61093603a82058ac2350203ac0610196142c03a8e71058e1c043bd8e59040a127451084230a96132c06042058196018428580750e021dec73882c7058a4f2c06580610a1601d426488370e021dec3b38e711cb208145108697098e132c8d79481258e03e459442058a161d9c1638a210d2e102420186170caa4a8410284cb235e520c06082750a963b9423788a9115e2ffc40287bb042a23fc12684c3086e2d9a126c2ad04a6093416e81af030e03845b748378196018428580750e0239c43bd8b0f279a20da587c0610196142c03a8e71058e0b14380877b0ece00ac2048321098e132c8d7844d241520de06580610a1601d42648e710e0239643bd876714421a5c20491af06421bc42258a0309722cfc07a81511e3a31bc12e4321898601cc1288a270de50baea1b8948817710141c8406181961c2419080bb00c22c3c46e81318f2a402205dc0cb0642127405d88371d1610bc1148de10a123fa41758130906f032c05d8795064220dc804c2291d8d20de06580bb064220dc15d82bd0f2a127476392cd05760af41758423005531463ca849d07e231da41bd20f019602ec1908131893a1e5438a86eb0dce0fc4263908f1e52095c035888700424c1c2c840bb81960c8424e80bb0f2210bc38e8837026237a42849008906f452428680a10a9504c662880cb0642127405d87910e2a1bac38e8f13085e20dca4a85090a1a3d24372813100561b3436781a51c8a0aac12b4837a92a14242869337106d3146065832101761e442178c51292a14348a4ce9d25ee0b3a628c0cb0642) (ReplayFast.packedGroup 6 0x27fc0044109849a132403a804f0ada15ac013802900120b3c978404f849a01d402781090f221a24213812f8d9a1b140bf91ae821301d4126804f0212132409784b90a7e1e5403a8703161e1c5c38a80cf01ae12748bd865518ce0b941748187235d319e58780cf226e46ba29fc12f000e000c03a824d009e0424014802709921c0c587810f019e0b3c633853f1e3a31bc2c8453f965612741b480111f8512e68b0812e896f47544af42f38f2a12741cc83f1002104be12684c900ea013c501810900521c0c5878b670986131c8d7807300120dac19585ab08060454381832d2226243c097835701f6164430a87351152093e5ff88ff08ee2e32097c49d073204ac38d41098d2650048d7404f849a01d4381804f0f220424001800703c22d2c01580710e2e1c5424e885906da16c406b825d04be0b94097822e821301d4126804f235e042412792ed005504261268075009e042450189ff001246bc12792d118320c8c7f382f2849f1e4438181bb049e2cea179c0750e06013c501824d021227fc00491af09924bdc88987910b563d34330868b00e24b4460c91cf0e2a310c29f890f01560ab448888dd1efa1d3447f827522a622dc5ff9490849f14ec38a41098cfe46bc082c1550c761832027c24d00ea013c082800702121e54381920b0e2a12741b64109820a078402780750e0604241279283004a01c4352825d01ae16b2127c1e1019e03442d6836504ad042603a8703049a0414003804f24160db424e871b0992093c084812f898e3cc2084c2610e0607840978109250600943529107055a310c4878ef524fe0bca097c1e1021e408c352819f19fa0d940978fa2849f09340038003099201d478e8c6f0b2203d48d74105809e093426480750e06280c90592f713fe002418d832306ce131c8d792d10986009452184b7239e195412787952472423c8548104849f093426486550c2e01d438185ad033e46bc0a68a0325ee444c1278257030e07440708105002604ec10884b9121e454c39a88a9100a508c13a88f10b9a238a25cc90f0e7222a440281ef11b9093e03a8703004a093a25bc14d004a4bdc381819b022235f432a8105030e093e12786f285e736f44c7425183c24462027c075049a132402782f302ba07843818251148601c412e82610972198425b82ad1c393bd64828ef50e3e1d3445a890b151e18a46364e1d988638744874f0ba7f6241270ec9110e3e1d3445a890b151e31b45afc629120912dea0684b71e6912e625b8a3e85e747048ed4251a2c2013e12684c900ea1c0c50184c7235e4bdc00d82512366002402792ee84a3290c978927b001219041e0802b0d2a22ca126c07504a23fc412686ed0ada15a4712807313fe130c7ec802907623872126c07504a2093438182f3000e2d2c25c80270d123ed42d590b5059e1e4c36682e9218112e625c80750e0609441798b4b03c2001c7f8824d055a290c15e807116be3e741b6905321f23cc41448e530856072c78585a70d913c2e13087030b5a198478550f983c2000c12e80d125b9414e001822b28cd3e760f087030b5616c433080d704ba0984785c9111886444c3a68ca7916a2a3c39c890e96bf0bcc12682511fe2078403a870314860af462180710972444c1568ca904ba035c2d6866121f224422bec01d194d12e617981e104a23fc403a824d055a19fc0ae8cf90c1a01ac30a825d04c22444621890f23fe4bea179c07504a21c0c50182f30d122d9c2d584c306d64e52179c2511fe2093403a870314860af403882f322260ab47859187098607440f18009064616ac82685b10cc2310c47f84b912220fb43a68905116e22d421c87d90afa4a7a25cc7031666163c09186b50e2d0bce7f882f314063e72179c0750e060bcc521425180ea094401484b90dda15ac2b68569001201cc26183db16be3bde7ec8e1d89de058404e8f5a96bf094425c86ed00ea15b42b5800900e6130c1ed85690052009c12689fd1eb6323465882ce8973094412682ad16be12e477b916300ea38748898c43086e00a40138703161e043c0678caf238e414c1b48fb50cc2100c791832d232d471e8898c43086e01d4381917b166643541968661232f0fb49458b430e9938761df8e1ca2c72d7c8b0c1e1223201d2829cc430c2e444c8b092ad0e6a228c532874d25421d3a7bdc7351152228c5ff8a6508a60ce48e34e1d8d2628fa25ccb5f03c201d438186f30972387277bc24d04a23a460148027059d38760f084d3140227f45c4c15104b92d7e126825100ea1c0c50182550de64744004425180ea094437685691d2227fe03993df171109461268f7b03c2001c12882ad00ea1c0c52182bd00e21e7478587150e2e310c10889ff22260d9490585ad06da0dfc08780cf01ae2ccc12e8617185e098439b890b114622bc53287bb1ec2387449f8b5f11b527fe03a8703148601c415e802503c20ab40ae825d1dee27fc729861093ff1e7403a8c4307723cc482989ff0cc2244498590f98e9a22d47e3ca8f1f8e23ea829c7030e2e1c54003800304a608bc40a810f01e20e1c09b4f0b80ea4bdc7854f7b849a01d43818f7b057a290a7bdc251049a01d43818a4305e6482c501807100ea4bdc8cb84c3064627e2179c0712366002422682f294873d345638a430b590bce26183db078213bc004809b25dd094603a9163049a)))) (q (q (ReplayFast.packedGroup 6 0x78c039802b21021a741628e9b2126098456d8771033206846338ca90b5e15841b68adf0fbe185c03981e3089a0fb401b803910ce24244878b7f11522ffc5544adf8456469a53dc56d03c200ac510869d220d28f616290928d4f104404c8321147a144c03a870300561a7450180090ad616b497b81110d4d28f604c83210a2601d4381802b07631a74004836719ad0c86208809900ea14d41908075013214d4001844d00e600ac261869b077e0ec46038ef68a6b0b14810432180ea14d42b680990e0600ac34d8b0f16ce1dbc7da80cf147a45ec1904a3d8a6a00ac03a87030ada026434d8fb521191ef68a782dc8d4f127c5fa4535813201d438190670012142452190210055142634d836b0b55104604c8e7100ea142c3bd81099596288204cc075009e02642b5856d0ad2042403880a90a7d095672986c8821301d408480990ada013c381825508221e4c52c87150a3a456c24f811520e9104612a8075013215a42b686ef009e389403987bc84ab01d4084804f0f22095420892b284ab01d4381804f021214d43c88509229209540158adb03322cea12ac0751c4a0262084c6a704aa01d404c85690ada15ac377804f0e0614748ad80090816103c03985af0bc604541168cb914f60b9c7ec81088d4f095403a80990ac215b437786ed009e14243ca8cb91c4a01cc353802b006e32bc8a247bda2b60d92172c8b90bf1095602782551ff601d404c85690ada15ac377804f05ca00a4004807306cb0b3c2f142e585ca2b1c1b285ae85cb0b9401585af001212e60d08ada85cb4ad40d28adb0011095603a87030972013a04cc04f09e201d438180991fe2093417280a904aa1bc45018c93220e310c1308661122214de446890e84ab013c172850d00ea026412a8c01015201c401287030a6e19fc93b8e888a6f01d412a809905ca0094027850d00e202a460085370e063e9c29fc0251b7914de3c98703000e04542d883671af5104634581c1167631e429b936c8133013c17280710152104493b8a03009e095417280a900e2104493b89df0146143403a870301322bd40f180091bc214fc18d85930b1e35f47238e53045a3bfc17e85fd193114fe381904d045a52c204cc04f05ca0954208807501524b1c286802709e2026429f835906da0c8c7ec94550c1619843de453f809e0b9428680991ae6095462180a900e2104493b8075258e13c438185ab0cc223fc29f800903c600dc649803904c22b7c4468983134e28f44a94adf934a25444c08a3d95522b7c5cc453f87820d5c1954099809e0b9412a80a900e2104493b89df0a7e00240f180370132324a446c71f17561d2a3decd7318861ef4956871f0e9622dc45a884d151e2dbc2998fe88f7b260c4d389ad12a6263c3148e5686af0f941ab453f88220f0402782e50a1a01d412a80a9258e3f64a2a860b0cc213c41b3832b065a310c47f891107da3b0c80588b68a6718a46054411809e0b9405480750822009401386a50e0607848834411809e0b946218075004a02a403885e313f2078c12a92c72226009c28684f10e06482c1ac83671ae623fc7ec9123259a185c48892ad082231c47fb8f7b0cca44ba27ccf9304b90b9603a8703009e0934521802b18de095428e879505ca0c0c299871485cb0954263908e84ab013c27880750e0609547f8824d05ca07845a5802b00e202a46499277220e098433089111886444c6538ec285cb01d4381804f04aa09347f884f114064bdc172867f1b2a04141ac90fb00d613e42868e1f00120f041b3860b1ae61854621853f248224fc47b89ad08da31d4772453f98864c2c7e3884b0a5f44c423644f9948633f401542e580ea095450192f71fe2013c17280250a1a3f6465481611ccd0b96381824d005614743458c6f0f2214d43664255809e01d438182e504aa078488c84bf111a009405492770d4a441a12ac52f05ca013c29f80a909f214bc02782e50a7e310c28680750e060954004802509e21a9490585ad06b20d9c08a8d731a82134c4fe8e67027e28f49208983134e1ef44a94a3d947a1c9c8044a3d9ae6339c48288b7116a213443b8b6f2012199451e4b6fa25e11b229fc04f09921472297c2e5009e01d4381852f0de212fc29f888d004a02a412f927701ae1a942d6488d8e0600ac0ab8a4304bd14fe501852f80ea094417280750e0614bc3ce853f0de6078c0048b6f06ce0d0c446920a8a7f14bc172804f0a3a14fc297807525ee013c0388e1f00120f04820860b0cc201d4381879d0e2a38041b3849e9c3f02a47e84e0189e2223419688ff121638044c0948f11e938067008e1f0db61c7c8d84e1f8e6a387639c862922a5380662188a911462ffc5328ec3222114fe29782e5009e01d4381920b22b601d4172804f09e200ac03880a91222310c67388b5151e14fc6dec9f90bc7178c12f453f8c2e0d9c60592ac8a5f01d497b82e5009e1c0c2868f4d1486387c67e8c670a7e2b6c004831b0b1e185448784f1188614ba67ec69502b6184c56d939098df067c0cd85ac8a6b14c429a871498cf06840d285ac8a7f013c621861700ea4bdc278890f0a5f24447008ce6897314b4297871485cb013c03a8703049b102c20785aa821305847ad404f849a01d402785610ada15ac37786ed02121e5465c800900e61a9c2658caf1fd5042603a804f0ad215b42b586ed0212) (q (ReplayFast.packedGroup 6 0x1c04289851522ce31f62668f531e992fae612869d005507ee09983bb0e023b040fd87790d0e31f20fdc44517d611a4760860302660eec3808ef51cae07ec02588b1000a10d20fdc44503f6011c379911920cd3bd62228beb0c0604cc38085130a2a2cac115871500961d6c002802b06da3b9608885ae97d73b0426283bb08de133c5f5890a98fb32643b387690a2a0b240d38c7d14852fae5f5890e9d8304cc380926b0ef2403c343913f184b30940154e0183b645fc144817504b9180e70084610c0538060998e011c3e49aa5f5d1dd115a21947a2890317d623f274cc76f014a10d42618e598646335a72bc69b20b138d62b5836c9c3f1c043bc87169c031584681d1cf20d931f62d7856b20492c063438a2e941b11140f180731037118c01b47659c6a0f7a301c7010e35058e18d91e8826704cc0b187790ef61114301876509360d348178a0d0a26289c05dc07309863f3c05d46a3888a144c34b83bf2716130c2b793948ae7158c817413382c61dc448781330c06126c58081630ef21dec1dd8701088a0d34506902f099a11a4013916b0ac6289c89c947b0edd04ce1dd88fb02c61dec48180131602058c3bc83bb0e021114099857318fa38043b786a32822158c379881b098641b42fd8cac8d472c0438083bb02c6004c0998c7d1c021dbc2b987790ee2527c009844522ba3f4c13a82150d4600a42048fdb20da000c5ad80fb023622bc09b87bb035e2dda351ce4b0d46067c6814e01888a45ac700906d01f6387c2b186410b21387e0529187086a15948e74e01a2d60b24563819d1a074bcc09b4c7d82c61de40fa481b8ac6019c0378e47293607922b9c1630ef23d8a099c1630ef2242c0098b0107761c042228f0b03ea04cc3b78d030ae60094a08881b23d231f46fac91f0b82245263ed1f30e4a09943fc88a9100a237410a89d114a200e407084690e2642e42ac80db2269206e002800703ca336a2b9c4450776058c3bc8b010026340c380876f18fa08442b987010ede0eec40d8e4b002621140708137033e00aa681c7010ede08ac63e8025282242e466f811a98fb1dbc63e85739d72102426185731fb531f60158e4b18f904ce78582ad0266206c653c8af0f76237413a8caa826711141158ca7004a42e483681330235329e8b582c9158e3f02580c51302c61de43bd86030eca2836222849b069a40bc2668f5f08660e423b2c1630ef2440a301c1630ef2483a2c3c49b14d5058e2c38701141a058a2c3c70114be2c040b183bb088a133c6fa85871ab21d9c15686990e2a1c5c1648211014a130c836890f0bf6181c30184d108c227cc5dc82a30eca06bc0c380e1108a2e0e8c792150c52206a422d1f31152201465388dc8ecb1d9440c8a8f17063f548c747659d3223722c3c70102c6144c28a884502c61d942c385631141161e3808a5f02c61d941dd851505921c0468181a3033a004c7008df50b0e111425a88a108c61bbc2b791948b0f133c22287190966084430786150b0e11a401c883d921e20f44898f9b11c120f640d91f31152201441e88dc9c0311142b890b30de537d668187010fa5340e38081631a06283674d913f10623a6c89f8df5141a1d9a6fac6971441340e38083bb2412058c3808d030ed61da475c851529392bb6729818315d936f666180089a07058c1dd8701088a1c54681876723121a6416491b7014a118c8e64d03877614543b282c9034641b425988a108c6183c3778caf8306503a580c1630e02403c84d8681160214542858caf22aa06fc0154caf8e02058c5808515201e4a8c0b18b010a16426c6fa8b2897f33d9c47c481b8ff23b9446f45879be2161c30941638e02058c8078bf883b308ac9a841638e0232bc0b186a320c61d9a0b1ccaf0e0245cc65783bb0e021114681816303b2206c6bdc2c90eca029426193b90869058e1dd8caf1a061c046bd8717045e206c164876502c535ee84d8b289a071c0451787690a2a0b22657c4c5195e426c380868f297606748aa4cfd8c2a43225bec8a911ba276c5be488f911e247a657c70117f1329e13a81ee97f3297c88143bb8efa0eec5fc8c998a262b2a5fcc77d07762a6459ccc0100552a66160909287773264600877d0e020eec01485130ece511c38a822d09362ce21ddc3bb098a3264600802b194e00447af81f509360f7a1ddcc010efa1c0422286f30776000c0f08a990056144c3b384091fb52a66380877d19320b047388bf887771c0422286f318021df41dd8033153232bc2898767099a51ea657c4450e021df460083bb0de600cc54c8005193200ac21a850b17f3329c38a849b03e92a66a63802b0a262a621ddcc010e0211145fc851300120eec72c8fda97f330045fc822d1d8200ac653c22d0efa1c041609207037a1dac18280951a052fe62228c99001207d41a0849b17f2012a64ccc010efa1c0480794be98031df428a82c31ab12fd60ef8a388d2b1a547874bab86da3d325bfc7870e29285e2e6891c90cf2d9c1918f4c8fbf18542c786168d4f1a54309432180ea1c0c04c83210a2a0b1c038913f1cb2317473887710d4e078412c8ca90516285a353c071058e00942f181db19523f647ae4321813201d438183210ef24a549e543218642026403a87030efa0afc72c909314191046003802b06da1a7467d432181320c84289841100ea1c0c53d86a7000a) (ReplayFast.packedGroup 6 0x144c01580dd0eb61a744d941579e62055a89ac1db278d2d2625a906d257627da3adc5150a2600ac3ad84b5088a2d24883c1df27552d2606e81fb16921d6c06e84b303f611144d9870521f7389487d90afa15e1bca3adc4cf0a26145406e875b0006001401589f7168e457430b91039c6a423439a88a9157a2daa3adc5150a2600ac26781fb01ba1d6c8814b49868200244d987051c4a2d22881d15d0c2e2d1c4d990790e0a439a87dce25217143e62e58162a0f334a45518893151e1cd483c475b896a133406e82c50eb63ca43b443d187a21492873c111076215b42d650e5933e15444c650c18a4a260285cc3670655423647885cb11d541d647788f118fe23d2833c903287623ea351ce9b0d46133c89d50638b96241282cc563239d1a8e34b83bf147e1a8a829c5bb12ed29c63d28a709a6f1ddc69b504d9292175c4c94fa79f4e241a81bc60f02e61b22812c5c511f9403e2df85c51299402e4549009957a3c727fdc1c501f204f25c7c413171d3fc68ae915124ae22a455e8aa3271e1714495821711c53fae0ed8f31239645fa7f3c00900e627fca3d84c307fa1b240b9817d1eb53f5600981369fa726445b089849fa326d45518893151e243c87289b51546224c5478d0d0e721cd45ad903722a53f0e9f489089f83159c07a85909f4f16e42e289469ef716fc7bd4fa3929e26542dd898a9f431a3c015415783c200ac0ab8a2104ad07ee06e81fb24553e767d088a89efb2e840044f7b8bae25225c1c0dd13651b664a789a30b8226522fac06f08690eee36c85f483f713145c186910ad207ec3828445077631748c48f5d262a40127aec6910e0a1d9c62e856901ba41b42679401199a4f3c3d04b8383f611141dd8f5d098a2e0a7aec7050d0e3d743b34b83899e1c145c18561088a1bcc1dd81fb01ba33344f984c309a241b40198bed239e009c1a39167139a3e542d849f38ac22d9c60c858f1b8227ca7b1c90d1e3b427c5514b8381ba3c743438b829e3b0eec0fd8705088a1d9c78e8f5d8f023cd47a2c7050ede395c7a2856b14853d4e6968aa69e8b1c143b782c91cae069c1b685ae9e6b1c140138e989e3b03745c1cf0f1705273671289cd00113c3e47e85d112093bfe929890e9def224c760ca8f23ba243a71ac9a50b962632666c7050d3a40843b382c10f4128d630b915d151e21dc7178ccd185a28d49db4e2f934a267c79e898c87770eec06e85150a2600ac6f8cc7d23da20f641e89049bb31e0454c4ca790062a3c8ee9157131931f6382869d022216b4301ce350b5d0eee38285130a2a10442b083bb068e180a612d205123507ee0fd85690d223a6c507938b224a31725f5c0471c0127662b589d9005527de16293d700111d6e83684cd099e12d40a692bf0f4107ee382844503f627dc3ad8bea93ef15841a390bb13ee1bca5f5c53523d237c428492d08eb707ec38285130a2a459c7a6856118f907ee38281fb0a6a1d6c343876f058e00ac284802b088a41b49438a25801201cc26183fd080a16bc08a81c50d92061471745098e0a15ac284475b898a133c06e81fb0a6a1c1460b869b0eb60afc5f58a2513bd2fae22281fb01ba1c1460b869b13fe12940254b83929e268c2e6898a8eb703743828c170d3614d43d0917283f71c1428985150a1607ec3438c2500561d7c3ad4b77933a262c30f89a8907b17442e988c68eb741b426684b5029a06ec218825504b50eee28a85130e0a15848e785931e9a4f840808a0f14820a8e08890dc83f707ec15f906d099a12d495f814d141d07ee26780dd0e0a144c28a850b0f422faa0b1c9a31312174c46a4133933a175c4a540dd8e02058c24d81330e2a1dc43bd844521a6426c1dd81fb01ba15a43488a0b0b5616b41b380d90012330c4508c5d055a243c47d8903194e2e0a06ec1fb02660eec380875b1cae1d6c0b18133088a126c86987010e2a1dc484d861703f61dec2ef8211077620f41a0843520da0374037802b20420ab448582a30b0e243c8ee8903115e1eeca1692648547195430b915d0546243c8eb91a316fa0384422c805108a4ecc48940dd893611142ef90d320da19541088ec12232037406981dd0546061c0d788fb1206243c8d188af0f76237413a8b768eb7058c09984450936434c38087150ee2426c30b81fb0ef6177c1dd85130a2a1d6c41e83411bb200242b6911901b216b26ecc49b088a177c8698617107a119c25a8dd89deb23642e7898c9bb3177c9d8802b0b5a330c088822e907b084424d844508d2133401c843307363c9c41e41fb8e02058c24d81330e2a1dec84d85df088a09440fd8dd90a6a3bd4013869b06d241cc7da8cd7022a1bbc004812b00e60e5c23380369deb11144ff8ec19d820d040044ec1899a0024219836707213766222813304a21c040b1849b0e2a144c28a875f00564f5c1d8416382660eec0b181fb1bb21a442b4870118ba395c8c490049bb3058c09988598d2215a445041fb8266111450587011bb23a6c0f186a30012283c873416382660eec380844502c6158437981fb1a060d1c3018e57086a459c5d580330b62009442c8f948c07144c28a8baa83f71c0422281330ac21bcc12881e300120d1c68141639d8207ec30181330e0211140b191e9000a001c2b586f3209a08ac0f24ec183f637c409987011d8214d48f4856b0a124b42760c1fb0266))) (q (q (ReplayFast.packedGroup 6 0x204c1814b7b81761e040fd93a920da071c591802a9143052c06181fb01761114268906d1142195c7e091cf0b2e15940bd800916ee1a3421286c896ef17d40154b49931a2a062dc8996946b25fc4798925135224ec8dd8eb31a2927de26780dd10d927663ad84c281eb030c05d80f511421e0415f876b0dd6134483681c70506344487940f5817607ec22293e50b2e2b5483684cd01ea15947f348a181ba133c5a388459fa224320a5c0dd0176133c061923309a241b40a5915d168e053432b859701c203ec8c9890f24ae2114454486d968e05323d7c70519ad052e05d906d0376030c919868f01ba133c162876f0dce1bac8e78e3504c2394c3648413168e052c4bf88f313522ddc72d893a82974b0478e40c38f5e02ec2898515018600ac3478445096a119c0a58781058246443b4414b81ba07ec06185130a2a00ac3d78003000a27dc1a684f1099e052a40dd10b0b724e223d7c0c30f5e206c0ef804720da32bc076481b81ba030c3d78b470176144c28a802b0d1e001400184f1099e134483689f70cae06ec8ae85970d921b1c07d841310da1e0440d88759a5a2a8a40dc89311362a3c432925721811ebe05d85130a2a00ac34784d120da06ec40d87ae90db25fc479892516f626a242cc5d311811ebe2898515018600ac001800513ee13c426780dd02972d1c3d740c38186283a076c0ff0b2d030e9d680bb03f6030c513865715a9030e07693ad0a2a030c06e8b4709e202ec267906d0376052c3d7878105820a4c18147af921a3c744498a8f23ba45cc4c0414d8f5e24320a5c2c52269043617d890481db283c0fd814d06820d3406e80bb099e1a3c004906d096a052c43680ed1bb20b04949885881db2d1c11880ed194e224c7b140ed83760434076813490db0b1495d485997c224320a6ca0f029a289c681414d81761a3c268906d0376053440dc78105821b1c72990ca829b037426784f1029a206c4bf88f3124a26a449d8b471bb5206e5a387af9dee3c720a6c0bb20da06ec25984b50d1e07ec22282c5029a4f1c5a4825b0dde0cac72986c90706012a2f8c13518d206b20a1c5b9120902ee26280dd028607ec1a685f1017607ec0a1834d01ba21644d945f193663d7405d4143817641b482c80bb028603747ae89b28b43009c1df8fda85f716e448341438a2614540a1802b017612cc17d8699114215a45c142fba0da13442b194031c8e367c34c949885cf087446e41b9a3e626d446e88f91502243a0a1c5150a263ac405dc4c501ba243406e81fb05ce0d340dc80bb028626cc06e81fb0692133c666870508ce0d0422284d108c20bec7e784bb240230647cb875b0ede395c839916907323a0c092811485f71c1422284c305f601bc71290ae85f71114261870503f63f6c0158bed0006395c839918d02290b9e0a182e705f61b9c68142fb888a146c83680ff239e165c2b28e531ef90b9e06e89b301ba133c32a80bb22ba050c0fd81b9088a1c146668b4720da133417386610d3600ac2d0829305861dac2f8839d09763e5c717816711262a8c0558d0905f64ce22f8c4c300de43ea2d0c44501ba133c0dc8ccd0176050c173869b005619845a387050f423c743b58893014a28d41ce84c285cf03746668705088a1d9c3b787a105860bb417389d919a60024961889e8287037448681fb02860d3418ac90505eb172c48541438176037417a906d099e45745f391cf0a9a206c4ca899d134623cc4d48925229a198c30c81d304d622a4455887510da21e40a181450be244a47ef8e41062a16843d785c31e8d206e0dc81fb05ea41b405d91cf0ace11142b280090dde133c06e90f909861d6c7e7881b072143e68e785670dce2f9c016846908de022c88180fb0b2e394c0bf912b21f208444da83070eba0bf2895c7670ede1e8417682c1023604d2881cd2921f3458455150ab81f604d25f3c561239d0bd606e82f512191d6e202832308690bd65c181b9088a0bd42618fcf03f603742678ccd0e0a02ec8ae8655099a41b47cb816717ce0014a3d83c50ece1dbc20287a10eb60bbc1739073193a061a7cbc007078a508420290aa97cf111438280bb001215ac5f34e2f8c2e2a3c43b87351c5d0bd626780bb22ba185c22282f5005a11a4237910285eb07ec0dc87050176133c8ae865520da03742228e2523021bcc3b581e50f4203643ad82f50b620e1c025475b8c2e41e487c910a817706e405d875b25ca454271ac2c526dd2836373876a8eb703740dc80bb1366076c06e84450e0a14d47cb856d0ad6133c60b912b163902ee0dc875b03f60d348368445141a38d405d914e941b1d6c8368a0d229d38d60fd81b90eb60d34836844513fe45223adc75b226d344616380711c591d6e267861701ba2d1c3ad908d043a2a8c4498a8f0e6a1c844cd85cb130d1d6e2678e34837344dc0fd875b069a111483684b50372473c37793ab144d06e68368169099e07ec3ad834d0a2a144c27880dd22ae458c5a38ef10056062416081b91a222a8c10882fd1ca60912688c89311362a3c43291a3134a34444c05163a2ae03742678b4722c545ce5da893ca2c73c748b0c893151e468c4874ddb816a376a8abd06d0eb61454289802b058a053456d9151a0da453e0fd834d2293289c8e751458ac23e5a89dc90b0bef16fc48343bb877617da3adc75b226f0374486475b8a2a) (ReplayFast.packedGroup 6 0x25e42e289448297027c05d81e3083e03744d7818909e212d40a5899d12fe24ec4ca894f13524d6c390884b109a2a3c431873904ee10520a5c4b503c608dc04f80bb083e079c06e9129135e1aac278814b135e3c720a5c4391126224444d8abd14da2a3c57b886522b2052c4e591f518621c8461e8eaf0e6a14941e883750c4e0fbc83b44b5813e037425a41e381ba027c4d781e3039e3fc40f180bb0d1e144c3b99155037e067476c86e7254e17ca0f1c0dd017613c404f84b527b6078c4ce8995129e26a4967935b18ea3aba0f1c09f01ba12d40f186a3936a3ad20f1c0bb0d46078c04f93db09e2037425a89af1126224457b91590eae052a0f1c6e703c6289a3abc4f1087247d439089ea8d4703747d1809f01764f6c4d78fd0896b2584083c95b0b8a250206ec0dd0e0a158487f809f0a2614547a68359135e13c447f89c91ec50376382809f017613c406e841f020e2d2c1d88255120a26bc47f84b512fe24ec4d48cbb124912d634784b5121e174c46688c51976230a25acee506b21be44e58ec11095095634782c500e62b6c55b81991e6210ac12a41078a2637c206ec7050176027c06e8b4b0762078c08384b5135e47cc47c890521fe49cc3978551087221447a9890c820f1c145a581bf0222041c1188134820f1a3c6348107035a060c3af86c683c7027c162807303c63b64654908081bb027c05d851318fa03742f9c09f096a17cc8f991850d46262c47589330db3098c73d46a38e5e464c2a88e7f121917ce492891d0ba2245225ac961075b25642e988c881bb1c141628ed9135e461495789050e42187c83c91ec8177242c05d80dd0a5e027c27880bb064203742898075075a12d41f688ff0be61a74380822b0fa6439c3b8844d03be185c0478037007223ec481890f04ca44522f9c7011236244c48e85cf016a230ca6687710fa50eb647f83ad11f1037604f80750d3a1c042898561177603742d68111022635f48b3837f045e2f72297d27d12090eb647d91f3120623741d68e1508231dc448743ada1260ab454f40dd813e01d434e87010a2a144c2b080dd1776290c8b390930b1e473c3b891228177145404f80bb075a14bc4d18995039e0b140fd89b30b82170c208894f11ae1b9c3ab80fd0b22164c7b5834b0be510460ed86f30822289a297c3ad227510460398adb154a1e8484143ad921a02ec184c90b0d3a1c1428a85130bae17642e5890501ba31f446340dd8ac243740898f4d14060d9c87440bb921a242c04f80bb01ba26e451689c10b7e24d46e2891e81bb027c27880dd06e602ec4d99129135e0b140fd89b9138216fc4bc8935163210e44498891113629b45478af710ca31ec4cb8f6b0eae0eb44e58439031242ec416836306120054004845700e6078c4e940bb921a104434e8705013e26bc28a851309e21be429790dd0ac204447a6887506b202ea297c6f90d3a1c14846852f12fa44bc4cd89391312248c58c855126e62242297c6f90b9617644ac898712ee247449988cf163210e408888911d3e4dca208c69d0e0a0b143b482930f41037604f80dd082206e40e744bf929a0dd45b744118d3a144c3828515082231f425f85610b56459c6be44bf8a2612d663e8b2a81bb037434e922a81bb0374382922a8373403c82640dd83720372149ca01096a288a0fdc6f1097e28a20dcc2c50a2606e40028adb06da06842d741b98a2614542088c7d058a1da43d080091c4a1ebc8b388371655052e4bc895726b6251206ed2290db102ee4488af70a5d027e26280bb013e1a04268906d192203743c086c081bb41b405d809f0d0213446488daf268e133422280dd029600248fb910681bb027c06e84cf0d4624345a3890f20863c720a5c09f03f602ec0a5868120da1344648802b084a0efc81b41598e0a15a47da414b8526037405d809f099a1a042678445004a3a6c91984d120da32440a593471a3a056437386ef097600243b782ad275606e2409c81b154506e651a8b471e3a00dc4498039100606e23adc02500521c1462e856914851b060e386c68527283c04f80bb20da12cc68e414b992248ba07ac6c103321832076c5690219030e0028b76813f02ec26781fb088a030c07a80ed24661e0404f834d06820d244508a4b13ee130c83681c716462ddc9f191810605027e06180bb01da1e0491980f501ba07ec2678445168e41b40e38293164600ac161876b06060bfc37380ad013e084411391cf098600443ad83950826052c4ce897f131626a4295931f10c1052e551889b10ca14ac48140ed81ea41b426681fb01da119c42280dd1fd503b683684d101ea02ec0a5865701d9052e06e84cf10da07ec07a84cd20da037405d84cf03b63cc46888e3500561a340ed8f311c6a00ac212814b22fe32bc0bd86c882972d1c231839b0022071436486151ec6224c5478fc3121d03d606180dd03f602ec267844501ea0d340a592330f0222848ae906d038e2c8c01591872186204a4fbc781240230642128b230d8a071c32e48a181761e040fd8349088a423c15f9221098641b40e391e0908b0d344fb414b81ea03745a380dd03f60d34267884481eb030c06e80bb099e052c07a88a10f022dec343868d20da071c01582c30ed61b9c8e7915d10272d1c486890f10262e0e5518905043a406a409c89311362a3c43287350e724d2430a82610d9e)) (q (ReplayFast.packedGroup 6 0x224a0a6c14d20a1104654e88f88633053404f81cf0052014c74d82c506321a3c3b786e70dd204341d8858f07df30641f2862c8763195c324806b1e510c660a6913a861f291c07d8020829b027c0e789af00a61c1481085350d3a0b040d390dd0eb60532184c2a91269073e0298309039d0aa62df8938839f242c04f82a9061e17dc0e7430f921a0b14154805306320c3c0d28adb144e0ec42df85c71a8223521d8c9930bb23504468430f9ed60b143b786eb0e820c3a18cc2a913650c2634787730612067459786c6861f38d450043098d1e1dcc3b641e3800a15ac0f185b48553014c81081a717d21a743828221a1ba07ee18a890c83c7112c1918fda831315847a640bb8d0238e2029ca0f01ba46f40f1809f09e2014c74d80bb00ea062476d877d11f223ec42e890283c7014c05d809f00ea06242088eda8313027c03a85690e0214542898a4282af16fc48f41338b7e265a05dc0531d36027c05d81cf02662d5416089af0d3213c448190510f0207042c18c790d8e1b3404a84130422351c40940bb921a014c2b48705013e26bc05d8aa30d2a342205dc0bb0df2014c2b48133013e2d544d786991d3613c44498891151e2bdc4e583591dd60684306861511f24fcc48740bb80a604cc6ec8705013e02ec4af4133813e014c74d8133039e055c47f88fb11f221244498a8f1d29055e0298189275e055a0c4c053026606242b189b28313014c09989b30c7a484c5004133813e26bc099890d00a6078c1ac87050ad23ef427886f9031227244de8aa283c71c146ca41898e0a055c2b48fbd0d323a6c04f892d12c6245c46482650e4a088445286150c1a06847c141578d320c62099c90d00a615a4382809f135e1a64099869518ce16b443a861302260f0498741339216224457b86f900a615a4382809f135e145428984f10bb23d3434a830e817715a42ec86951191014e04f80bb00a601d43be8a9880a702ec160851309e2027c25381332252014c4ca81cf0312055c34787810382208c63c86c70dd6423c983928d26ed055e4ce89a90e4225844d789a3221e18645e085c1115222ac42688791396338c2db83611491014e04f89af01760b04278805316621a3c3c081c118f21b1c3668615082602541088aa31136055c432852512f5025617f8305211e292c0c280950551055e48787211206224c44d8a8f10ca1cdc29482611b09014e0999129013e26bc05d84f102ae078c0fd897d133626944c989b30b8e235418488611126149c0298eb4861310e45368a8f1d4e2aa4757803904c207ac87a89c083f707ec2df89908527224c44d8a6d1c0907ee2df8979132e381c5e041e3817604cca3a418985820a4a0abc09f137104ce48680dd0266027c05d869d1bb21c144d782c102ae3ad41088309031243740888d28831342347d7818919aa058a0c4c1bd022217c20abc6f9087202ec783915d1bb21c1428a851309e2224c4488af713960d647a6854d10a20c248f9414b8b962562099c09f01763c1c6ec8705135e0b0428a851309e207ec06e8133133a268c4bf89a90c321c8439a88a9115a2ffc4328aa9173200e44a78a7b25de0ec2099c0dd01760b040fd869d1bb21c1428a851302663ad41088a7b02960ec456d8073034206644ef90dd0be234a20a5cc7d165634a40ed914482671be406e809f01763c1c34e8dd90e0a26bc16084f111222bdc4e5835919f604cc1d884b90b5d04ce4d7814b0266266a0a5c89b10ca1be44488af711262a3c5368145121e30c45e084be828b25f42eb894481bb027c47f40bb8a26027c05d868f01ba01d438094bb0ef2069c0ce8be30b5e45541c18b3a81bb037404f814b039e44a44d784f1094e055c0a28f1d1126226c4328a6d151e304c9d38980828b45744ab895d225a24b44ad891712c62ecc132889311222af4547880d15ee30f47b386270c4a1f1c0a2885108da075c1f741458fca1b8c5c081451b41055e06e809f0296073c05d89af083e26d45518909013e13c405d868f135e0374894814b039e1dcc20f81890872224444d886503c6155c2f981570d451d5e489937311c11a8e21c88dd0aae4dcc2dc891c8be723a49b9891a83c7224444988ed123e074c9b9872f28821534953418992ae24b44ad88e51632226c43285b912b2055e69f84130a49052e0a5837301ba44a405d809f135e1aac0c484f127b6078c4ce897f127626544b089a90aae10e439085f311e6055c4c58b61115222b45ff884d10ca15e44e5852506c2278a2f9c99522522d6c454884d284e3c644e544b5842e3e745ad41e3813e02ec9ed814b01ba44a44d784f103c6055c78e82550312224c448889b151e2bdc43289cb16923f4c1b084b50b72261a25aca8f14da1c842dc893312ee3ddc6188eaf07a209dc4f7425592b616e44ac415784aa14542898a27181e33840ab8b7483c7027c05d93db01ba44a44d786ab09e2078c351809f09e202ec35589af01ba44a49ed81e302960dcc0c488931122226c5368af710ca272c4818c310a4a0f4499541e392ae2574896892d12b623944b18275042e2c6439088a51126224444e8abd0c4e18944018af70f7630f43e787c70ffa078c3e8846d03aa0fbe1af87a283c71b8c5c081ef01c64efa0a5c09f09e2037405d81e3083e052c0e7810706ea0fbc2e2892b122a32ec4a843ef926a265c65d891e86eb) (ReplayFast.packedGroup 6 0x27c190807500a6023c6ac8767055a1c043438903121623fc1c784bf24c90e3e3808717042223ec3e991f31b6223e2047c09f00e60c841d8850918021de447d84350de210dc28a875d0e4a014c47f875f07da240ca50808f0e263c9c4879253115222b45ff886508a60cb41c7475f813e01cc19083b10ef214246008760886b01cc3bc8053013e0ec47e685150e4a14246008027064201d43af843500de38940048a3903ba1d8630b915d121e2df45ff913128311d7e330877906ce15ac195839d11f23bfc0f1c8ab10f2078a28ac073013e01d43bc850900a61454602472f86460db2392c0730ef249aa284c50900e6027c03a814d00a62b2c01545098a1201cc04f8321029a1df4164450980e61c0404f8075029a014c58e876e8763027c03980750ee20ec42b08b3509a6394c71e43b18a12027c039807500a61dc45658be90e4a1bc4225844d00122054269872f23c610cc79183b08e5f280414e8bf28763027c03980750ee20ec46008725089a112c0048509102a1c04a3e472580a601cc3b88d59076202946008509013e01d4603869115962fa43808321029a461c6bd84c31f9e35e43e98f228763027c039807500a61dc456583b08a13027c039807500a6301c3488771159635643808a41014a1c544ec844b06da0dfc2848be71401142604f807306421c040298e790ee2356403a88ff055a2fa447c8903097f23ec4858905153e23743e9927c875f01c421a41fb8c961b220a5c14b12bd078e48489050e5e3cf44854073921a014c0f1807303f612fc2848697029a16843b38eb905de0bb41df809f135e243c1d785632802329430986151de62aac81e81351e5e34a4551859311260cb45368a8f184a30c447f43af83c601cc0fd84bf00a614241d7814d0d2e16843b38781136516861df86e70dd2500430985a10006057a1d7c1e300e612fc1df86970e0a0eba284c69722d63ae43b686e70dd24c543d044bf829a12fc9e781e3097e014c0a685090b6a4142284d3cf18b912fe0f184bf013e07ec03989af013e23fc2b1890f11f21c942848902897f12fc08645b58f02489a25fc09f03f601cc0f189af029a014c62e802b058612fa1f7c0d702290ebe2b494010c262aac2d641fb83c6027c4d781fb2336158c31e94970b1e26d41968aa3112629b45c688fe83f7078c02993d3062901ce0f18053075e01cc37386e90ec20fbc1df91c50c2501ce0fd81e300a60fbc34b83bf182e28fc501931509861bbc0398fdc87df0ebc16383b0875f078c1d786e70dd60fbc34b8ca51ca6284499443ef83f6014c0f191c10763053401543af83f6014c0f191c1029a20c20fdc1e303f61a5c0a6912500a60ebc0a6876b005646cc0389277001228043a0939e83f7078c0fd83af8dd620ec5008759191d07ee02985b503c605343b3802b077e280439f81550c1d078e486875f075e07ec0f1814d20a20374487810d121210e437c89070aae171c46088f907622edc46e43b5819e046a1d8c1c9044e29a4797811a875f027c02989af03f6078c3af88ff057e4bc40a683b50ffa242c3c0876b0eda1b9c374868d07de0ebc1d8858e875f0afc3c0876b0dd6027c407828113be095c03583af24dd0fbe04f83ee901f10e437c8c1b1706224c5368fbb1a1a2a3c428880f0e7207ac477480fa63e24123fec75f0d5641421dac2bf029a014c4cb85bf134a1e043b5876d0dd21a3401580711e5210d41da84c28ebf014c0f1875b1216027c4d781fb00a6078c3ad80dd0ebe418c48485610872300c1968be72246163a3d7c58f239e448a3afc1fb121d1d6e38286870f021d9a351ca7f1191078e0f1890c8c5b171c46645f38ada225a0f1c09f03f6078c4d784be883f03f42cb41e383c6027c4d781fb00a60374086890f11f6240c4848721096a237420f850993d6224c78e441f813e1bb451385672785078e2f9809f03f626bc0a680530e0a078c8ae8e5712161a1c3b782c911fe243c20f88931dee2a3c2b089eb274d107e3828aa31d321bb450185ad021e26f20f1c70500a6107c343876f058e027c0fd89af029a0374015850903c6435431689b51d6a224c4878d0d1f8d078e487890911f61c840a686870e0a014c3b782c70056142448284b50ba6237446081e31406002451292da8c5b1584382809f2562291407b8a028be717dc0fd86ab0f42027c4d780530e0a1dac20f9063121223ec0a682c90be62a8c10889b513763cbc5378a03230d17ce4498a8f1782243a20fc1fb0f42014c3828767029a44fc58e41fb883e07ec598890a83f707ec20f919b0d5626ca2f8c17502c1107e48689090be207ec06e85f3120e242c47c8557083e1cbc4da91f31cfd17ce2f893c9121517c60fd85f68b6b01c4163876f09a63ca22c1c76b15964f3a0fdc05317d2242c48681fb040a0c620fdc05317d207ea28ac7051e6a1bb45ed8a028a27175c2ec88c68633176446041e38ada043c587414d80a6027c0a680752042069c18c875b03c50c6604f80750d3a1c0437685ac83c700a404f814d00ea1a740299021034e1c04012832103c643746038a2f0c2e067416082ad086a016c89c8319148616bc377856d11f223ec481890f276a203c45788dd0f762f9456f8211112d0c66012869d20420b047a241cf942e24520a6c90d013e073c4d780530632053491984bf921e23e425ccf1d1cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a0ffc8b503f32a3c605404f809e03dc2b08a4703ba4692027c1ff144e0c6c537870303f215842c786b521ba04543c2877914821e4452d8a9f17ba08448ad84e5009e28a2513c5610e06438c5138a7a953f07e43c8870303fe2a7c520849e957f10e46274a9f86860d9c5378a7a948307e43c887790f0a07fc2b08ce10e06296c6828347088e008418b858f198a4eb448891130d6a11bc3898d1f1776394c1ac83511886290467541f983fe158438187d30e2e29ec18d8325166607e451c4a41916e21346b2846c83ff1584381800903be1bfc520871514f62a7c24d849d06fe35ac0ff4a9fa16a0db453f8115161d07fe38185610012077c37f8a4114f61c5c108871519c2296c24f8c0f00420dfc1b48383062e2ccc0ff8a7f005604540318f8325b228a253fcc6f167529ee2b08e6321c529a605a892c94831e443c285610e06002466181df0de611342724a358052072a514c90311f624444878df911f1289e3e986b515411bde11586f7041228960238008944725a44d6945d0e95285e7cd922d13a1283e7168fcb04b127de45e87bb13e7240c46e88fb1a4a23e24e9c7270e5225b24e4c1e11711270690880209377191461a491989322dfa450c0ff0041225e3c9871490eb26dc6b8486d8f0e0a3e3a2828f1869217613a8abe9093394c84c48458e061c5a41dcb67078920de893884d16de172c7f4483186ce0d0c1ca482380421944625481b8dde1bc4195451d8eee0b0c18045198a32014c28e481387d2139a407d36900411ff608881bd02751e8652590df00411d8607b875f888e1124004475d8452342a392c49b20b91a760e58199033a095a2d0c2970f121d1228ac7870e8a142e26e8e3e871f1c0c5bc435183b608247998049162508864f3845683c733ac5819258839f23e47cc88dc829b133c26c891909ee246a06ec4751259027e75a88fe80e72444029c0dd00e6014c285877b013e01d464c82211671037604f807300ea014c3bd850b04422c041908dd5099239c43808e4d01ba014c039809f0a161dec03a870119322c040a6844b089a1c5424e89cd16550536029809f00e60c8428580751baa39c43bd82211c9a05340e787010ece198458084c3073a078c92941cf80e61c04029850b0ef6027c03a8b011baa132406e8073013e01d419080530a162c04380877b12461c5424e81ce81bb2f8c2b089f3093a130c26391af08960d448e74073921a01cc06e838f00a6142c48586810ece1b9c284d1af097318ec5ca86c6886b03fc2c8438f80e60374029850b0bee04be3828bfc81bb01cc06e80530f0600a409780270a161a5c2d082c91d7104be1df869700a6142c51f8a03235e130c9a3939481bb014c3bf913b00a61dfc485807300a61dfc3c18775013e445c2858c5d055a15a4348890f11f623e447f826501ba224c44e8a8f1bfa1eec7b391f321b218543148aa1120903763c1909f1d6901ce4868053086a01cc06e812f0d1a4cd2097c43500e6326489d40dd825e014c285843500e632649dd913a80e7242409784b900e610d41c780dd02990ec607d8a4681bb014c1d8802b0dce1ccc8ae88fb01ba0b0ca1880bd120e155c284821126220c12284c0531d6a39fc44991f3263e241467091ae89730e3c02980730e0a0ec647d8f0900550e3e0a6812f013e23fc47c847505a612e2097c073086a0e3c1d8802b1216014c213868d025d0e3e2fb83b1071d10d6484843500a61e0c47d4435886a014c3bf890a886b053421a822309061864399915d1e86229225fc475137110d621a809f23dd10d6484814d01ba014c3c1877f0872131c8d7909f0e421ccc5518b5d112600e45478bc10e6a3abc49c861704ea4b8c47843b180a60b1c038913f098e3ca21c7cc990055094e07b859080e7243404f80530a1601cc0a6838f0442094c47f83b12466242a1d8ccf122761a3c3b6819d0d8e185423a8f1d11262a3c47d8f6511f1094e0398252871f243403980530a160b143b6868f1216094e029850b0bee0886382869d0ecd053648784c900a5023e2b090e880e7243403980530efe44ea039c0530efe142c382869d2042069c11040678aa23722029c09f00e601d403385690e021a4404785ad00a61d9c3be83b106420534129811501ae033c3068b330c2a0cb41c7892d126224f44898c31159e4fca1c7c073011e1c0404f807500ce1a4419085690b5a05341298115019e2ccc19680d70c1a18547ca8a0b086e0ec448788ff07da114c5ff88a917f1094e04f807300ea019c348832100a631748c487010ece1df42b485ad0762043c0048a0317ea3f64555860d0c2a23fc21c890f28322ffc454940a811f027c039832100a601d403387010d220ec458085690b5a3f648208aab0c19019e04f807300ea0ec40298b01262e014c039809f00ea05340478253071e10d460088fb013e01cc03a83b100a62c040478253029a0e3c21a80670de2158450184bf086e3004190915d11fe243c39a88af0f7623e413287af07da242c6678f61065a300a25fc561021e03c46a7859101be0f9c0bc865a886b15843808fb514820622129c05300e6027c03a8b01071e027c0398075011e1c040a6802b00ce112c226825280cf027c03980750e020ec404789f30ac2014c2618fd92246019c7d68020871f1c0404f832100ea32643be8e56811f01cc2848c010e02) (q (ReplayFast.packedGroup 6 0x3afc4b5440f89be365a1c9c78707562b5c37387030e02491c26c8075157e0e4c7a88c1f1a46137c61a8d970c8605dc30686610fb222dc3a643938e0601d456b878707561c0492384df186a365c14e8f5123e63d3c4734327a8b21f620a8d16b0ed2103c3b54079986e117484a404d845229d2016c02700f1000e14681db0ea61e1c3c487710f0a01340018005064e166401687f502a2112402382091dd23c9c389801f08d22fac1a9806d0eca00a41674151805a1fd4156875311961dc43c38b950072054203bc6fb0da201dc3a7402d864e1664465804d000a000c3a987850ee21e243c381db051a18845528011005a420455b83930c7a158c59f8af50e1a1c3a59fc00500620824389870f859e163c0138765167d00b64658aa5157e1d4c3c383ed0ee20c9c2cc8d1f051a076c3108011009a01a4016803504121c4c38784e707c20f941cd8af512223c845d0c8b7109a48921c9c28d07264b625cac8cb009a000c3a9878703b60a347748393803e006c27343278ea61e241c98aa5064e23ea552c04d051a2e8407f8c36864f0a340ed87530f0e1dc44658d1f12222a94104808d156e0ab41934aa58ea61e1c3b8804d1196347c1c98911000a1c3c4838327055a023c01a8aa487271d4c3c38771119601343c28789051a32643fa82ad07262442465c7530ee232a23fac04d0006076c1468aa5005a4a6c77443939a3e0c9c002800303b6011c5d082091dd208ac00f818302ea380456f805b00da0b3c01483c30c1e1f14484890b0e4e2e1445a88bd109e1eec5ef88cb087e12b2193c3ed120624045e68ebe82a30fb448888ff12021fd475f40778e5219a44b7404d8ea61e143b887890f0e076c146873f19523bbc0268c3709c60764270817502a20044103820d172a0024389870f08ba01dc2cb86f3004e0c9c2b5843307262ca2026d2dd01a205d4004804d0136329410485650e1e0c7c2c7404d801201340108ee907ca528a3a9cca70ea632ee0298ca9899e0262653c28d0e8a0fa464781db000632946cb8021079a00b48004ca58036026c7744753851a1d141f48c8f03b63bbc0bc8c3700424b7404d80d11dd101de0ed807721020b3c55b475183b60a3465246d18ea61b443a84ca5a1223cfa64cc78911f5323e0ed828d0e8a298432886530122469407b92d898fb18a462f4c7b89ee110a636c62704f631b263ac62518150f461e8845298cf125c71b4c5d8e5a385a4ddc63d0ac6380a1d5c9bb051d063621f8501095611b418883aa815f02bc0c64a73887629ca627c5610e0a16c2625c63d10da498a5e4c43f0e5214045e44c2b97fe4e02612c49b112d305e3928ab29827299c57e4c0388f62a8a600cf7309552ff6220855d10a12fe6115838e876b0ed409e4bf5813a13b25f9ca7f18de1a2c61547cd8e521f343a54bed84c23a925f2c7030ac22eec5dbd04b0b6120d607e858d10692ece14b86471da92e561f2820d234a119c27340c19e92009c68d854b012e03025c4c703093a10bc3c88de91d8e00a41148f27218e10341cc4b838f2a12741f84b81868e394c2ca4b7d8e462df25bfc4fb09e62df64888b7980a624025bbc9071222310433484f70e521d2a5aac3db00412c0647d88dd11fe11dc33c803f11f23a8c1908900953b29044818b55153a13c45808910953b1c0c52d88fb08fa2d541c7822b14821c0c52d80b50a4e21845478a9d122223e43bc8687252a2de43b44b55809e2d5427d890516aa0e3c115874709f21c7c3818a5b188623ec05a847d0a4e218442f8a8f14ca2d843a7874b19d62424156866103b615a468b8b7599b636f244fc26111190e3e5208e1f071e4cf448146f78642347a1c7ca4112061c0c52d88fb009e290470f838f0dee243c89889110e3e2dd237bca411206387c99e838f1c3e243c488870314b6387c5ee846f1886227ca39871f009e1c0c52d886110be2a3c5328ceb120a076c5b087391212098466d86f6913f2f74381838f1c3e29040278a5b113e2ddc488890308de24046218d1f087e23ec5be884d08da0d645e68c431d86198471285aa96fb218c5c94b778e060e3c70f8a41009e296c5bf8b810cc219fc8898b770ad62df40ed9247188624443a68ec111690ea662183a896ef111444f8b769703111444f8b8116ef2ddc0044b81888a1c0c003856b19ae16b41b593ad170214645be81db23392e06012811496ff013c44f85df0e062dfc72c8e2316ce40125bfc04f17ba1c0c70f8a4114b61a243458b7f059612ec25994a100552dfe0ed846327812df62228a3896f71bb4225844d0012043c3374b79945e431c16384010a312ce62b58b3896ef077488c4b398636399243ac87508a513e659c8321009e13e44b48a410e06296c55f8d1f16aa23ec5bac0b507da149c42f8a6510c22a3c4318bff120a23fc488890f155e15e47249323159913e60ed8785051a1d1456191a5012213e259cca410e06296c59c946b16df240c47c83ed11f6347c05a891117861a7a59cc70314b62ce45aaca4112052ce692389111df22b3445a8a8f1d9e23e259ac4fb159a29744e54b318a02272a597d24100a62afa58ec55112112c4e47d8f43121d2b7e12e8257014a3a7256dc2ad04ae491a567c1150b5d2b2e683890e953f33a44d64a7b885a40e2520c7030f221c5424e87d3009e28a648285d59182175447e4a27873e) (ReplayFast.packedGroup 6 0x3640f240c380a6457c22680c3248e310c278891113ef27dc3aa4d918f0a1d1404e86e70dda1c541c480211c7e05f436786c7194214ec5d8849b1eae0e0c41580cb1b2a34743458e251b22030a1c4c7850e2e027400f8d8f09ba13841f082f1207201dc3e982a0848b1e14323824507121b9c38b8745013a05f4178802107ca0f842cb812d20710e2632387850e1d091632387850d9e3a6c32387850d9e1b9c38a87450a76363c04e8bb100420e241224e9b969a38f20cdc1a903361b1a74cc7010efa3e326f4c3e91ca637a274ac21d117d3a0e4a6894b249a3a5a5dbcbb70b5538be1a580128da70774369481390261d12170c29f05c119163c482970b42365c3228e2e9cf3103c7298514859b0b3427d805311ed26ee4dd8a608a370d6428d4e618ac208ac07e8aa1027a05fc07e8e609ceb001c2b394a88a3719845dd444f889e146a738c0a90a3139963c3851509be0a7c3284e639cc613cc4b74e6380a6446a415c82b0e8939662b381008a17142c3ba84de8087077c021820c89bf137c3a24e5780860022727c653086939365a690388a23143c2884e49889e42ea71dc789152938e6380877b0e2938de3ca8a8a8da7076c0ef9169208d0e36369871b0b260e340094e3586020c1c0ce81cc9c5f026c11482950fa63342530c5630c7a38ec53049bb87b60f944dd45118a2200aa70bc0070ada19ba2b9c49b0ae5385618e84090c1909ce58785b10cde459c97a41f799163b840fb82731bad381638d849d0f390cce3d3833313d937f631b8dfd121d380e0ed825c9bfb1a0448886810cfe310438f86610c2a0ab497c47f98e9a2c0c3fc45ed914629943aa891087bb183430983dd07850a1e2f6846c80ef0c8427282870ee201dc0018abf11ba23fc68f8dfd12053806a1488b69bfb1ed447d4df9909e299474240a584ba095c05282ce9be319a477d4287920623fc14380770642139400188fb18572da446e46f7889e4462170cc3f0e890a1e1908d2709e201dc19084e500061bdc38087670ed606ac15682c70056287c4818abf059a122438b821106ee23ec4238a6d016a1eec430890b195614ac17082731d8901de1908901064213943c48cb107d20a1c85482bf1a3e23fc19084e500061e2465c8cb107d20a1c85482ad057e310411684e7012e0c1c0e48c2b1be222dc03b89109be310ec5094c2b92f225ac476899909ee1ca43a78c2b116d188e84787890c4537ae26880749bd3096498380910041011602280089bb7444c9474a239446265a6eccf691815372e21d848d1d46114c7ba803d1d5529f62258a7c9b8b05749bc42b58cf60ad451b4dbd940a317a6dcc449088e00243768d4f869a353a1c8c36706820e426d8c48326a50f2e12384831b6211242238009090203dc1e5894e9b63120c123846f21a64d4a6d0c5910b1e03fc1a780209b3f00ac08a92849b0b060c0814d7b8de2372a6a3c56907ba409c6a34d718e6a26b26b5ccc10e6d2c86375820690cf043c06f4837857a095a28ed03d03464cc20dec297044e06f40ef8b21040e010c81641bd9382025439f8297044e35ac82b820f21ea082498093f50dde076c00483e9237230d43d08097150a0c1c1808c3f037a048415685ff10ce16c428e83591a3e243487f8247106d35ae04a8eec90cf15a401588671c9d342e2b0905e906f20dc4884b11920a172c4d34095812a0fa409c49c18e061a963c48a8a83fb072409a4139844e342c52589c0812b089c0ee81df001204e43528095068e0f9c72287a103fa2c4204ac3e90d4a04e453786550392391437581df03ba1bbc00486f1044e292c0108ffb00260d9c85c85ab10ce1ad404a46a582721bac0ef81dd0dde0024378822716a635ac53783e90cb2060c32c81c3027a04d4009811106ce42e42d58b670d4a014c1e34d6b844e0d1c1f38c3f0cb2060c5884095860e028404a4d4192d2224c4488a8f14ca1cd483841399a8207f40ee86eb0de201240238569044e002458881390042070c09e801306ce42e46a3c5fb0b552c461f383410042004c58841398dd615a434a86f107ba3c0419590b90b4e004c09c4d418ad235ac37586951a820fa46a34d6b844e394c1044d47844e415c8d0918d0cbe19fc7804d41844e415c61b4d3f8cfe15a431c86c907ae182a696cc69026d349684782bd06050ed600983b5027534763458689005534462b486890f021c140978f8f080e4a148518a3a9a1b15a46f54cfb8e8e347c69181e713ee33aa678c48108ee2502674c56919ed33564b788f112fa269423e84f3016a1c8c4538b5a99a701240104ccf926a171c4624ccd91222994449884f1eb1330e002804a9953033c08a4ca788763f7a64cc72b0e62307e49f8053125d17ae2f584aa97d7014c5f5860d0c1640f400f902697d7014c31f8641204e40f43094b958e96065c3a74b3f88f6149a552c7011e121deca638a758056143c7e448cb851e137e26f8650910724446218efa9083244447d8b13248e3cec9284807982e0d343928a5f1e4e15041cd47f589062a8a3b2c5910b1e048c23083e511051d4e2b1863d0e1f163c386c3e51c790e4e56b870d072623ea386cad70f0e103c13083ab183e188440387b9007e36e447e4621853623ea1c9c787081e09841d58c1f053620045328451093a2f8c03a88f90f0e12745f1871510821bd41c982b10a9e))) (q (ReplayFast.packedGroup 6 0x36414e820501f208ac890820f03be3bb2102c03309a6133c01680750e06280406c829d0896014c04c84c90f7208143798f5522320fb49238c4311fe49ac48887c506b23c8c219840300522b3a102c6ef03ba42c45db836724d500ce26984c909aa280401684cf00ea1c0c02980990ac2194c2c78fc1040a280c379821f1406014c019831b2836482a019ca031076002401984c2843f456c95a8e8881b3133c029809900e647cc10f811d0f721324029802d099e026472883e30dae036449089171236237c24485cd0f81036636b87b90992014c01684cf01320f8c36192471ac61bf421c8815116a22f440188510f760cbc68a80d88daf133c3dc84c900a6026472886c3126e24b449888e10aa209c421c8dc887c724e44d391331245087e3dc84c900a600b426780991ca2087c93386d50dae0f8a3dcc4d30992280401684cf00ea014c04c91b5165a1e2453b817f19720c1c11487b8860f0c1c17f80a11de1112e378844b089a4b740798008902b3a5c8f847c58d862cd43e247db8e0629aa3dccc4324cd1e16016890a8e2324dc393893e8d871b0c029915f1976444a084c1091ab11b0e484872d1201188e65882bf07d2188a35cc25d21020582350cc370ca63c4234ec7871195069e0d381188d1f25bc4a688f112461234408421f843e08646d5421f91c2087c45f466d925a24ac246864c86af0d5c4bd464d925a2384350892e84bf019412f435786ae25722d0c56721c1151e27b8c5a86af25b49c088ee863f0e9484542718dfa24fa122cedb025e02a40f2c1510a31036e249891a81ab34cc25540c388ee23fa03bc027004a1aa2033c8c303a622fa01bc9f3122100b6016864f0c6e09143c28b41186e030c35c80370e021da43b3840d0e2e0ba40ce85190396018603b8150806f030c0168ac30136193c61b8a01048a18dc5a08e53006e01dc0e4806101aa0c7a030cc4300ee491c26e8abf048a1bac38180611836079201bc245005a18dc3278b41140230dc06186c31586026c0488e530c2a1e1401b806719a23c9c11480d50e22072c0148f491629019e68f80671882306c55f827111ee25d44d0872d01b509c660d8abf13a6237406dc81704e1019e62081d123e61a7412c825d055a0ba409f8717164a19b41ab8908806f091401686370c9e2d045008c3701862b0c04d80910f0a1c0c42284f900ce072c63786ed0dde15ac01b4067957e0ba4621874323e6137446e89051206242403388fe81b3374c47540cb8b5e16ac06d8114818700b43278c371402091431b8b4101b20354065807714b2030c18fcc4311ba33ec48840c3805a18dc3278a01186e09145a080cb00ee137406c80d50f0a47cc3a3831f165e151c206868718364414061440d8ed202a43b340cb81b203543c28717048a00b431b864f1682032c18f840d0a8f00ac28c868f145d103656180971ca608bc1c5c2c306050c7e6518a1e819700b431b82450716036406a87850c9e30dc5a08d79188218dc1228c1b0f0a1c5c3278c371586025c5008b411ca6193455f8d1f0cda004411780cb13a60c0c9b68d25055a00ac21286cd0cc210347fc839503a23d5418f8b3c8a7724a40e988f6806f00dc71143e387c61bf44c143e39aa61bf41f188f68717036406a87850e2e1c540168ac3012e193c61b8a01048a18dc5a08e53045e0c0c24f838b0d9a0e0c2d585af0ada435a1c5cabf055a19843438d1d1a3e310c15e84dd12220e265a1875481ab1e1438a846f005a193c61b8a01048a18dc5a08e531586193452d80030fa60e243a38151165e127c06a83c70dde1bc40ee81df00120e2c59c90b88717137460d838a89bb4274490873112d90e2e88281d10fb61ee43ff890311fe2e34143832d06b2206a1c4c4f922be306c6208d1f157e03540e887d9116e487a06ad1a5194a03547cf41e5a3e624446a181e486af1c9c33987551172151a178d445120d0366016864f186e280455f82450c6e2d04380870318361bd43758ac30136394c06c890528c22c920f2c7011a3e1bd43aa89090ce62c92065cc1b22be032a06cc07722be0184065d1f301871f6c3dc941880c308ac104402d848a1e143a2809d1b22030c3808703005a293c1f2802114ee05dc0c0817d0d9e1b1c6508061099e118426c80d90e3a2ec41c58137045d01861f2835700c210bc273402d81861c046c887850e8a032c00f8d8f09ba134c27083e10d8a07942d0903904561c7423789110e021c0c37a86eb0dd2000c3c284d31a46137468f85a1248e19843aa88b7109a2ffc115800309c2134c55f84dd1a3e0f6c3a2809d08da0d6469e802d00722aa447f402d833e082ca5280ef0d5200b400441e58f0a2afc3808d1f048a079465882f103921c744888d23164a24148f986f50a9e1f6c3ff88ff08de1bd44e583591e49079604e903900ee0a82065c0c30e061c0437a8d910f0a1d1404e8245004238fc53b89fd02ee06040be92470d9e1b1c650866101961364264842f157e3d4469180d91faa079445b875511125114193c50112d507968f98805064e223a06cc19b02361aa40038bce81971e1436386610e02491c37a80cb1a3e3d4469189f681971c0c26780ca818736443c28745013a1c5c38a8389004238fc53b89fd02fa1b3c3638ca10a7619845d8849b070620ac0658d950d1616c406180d90de6280c40a822e81b3) (q (ReplayFast.packedGroup 6 0x1fe60ed856302ba03dc62c914b01491f1631e820512d2391c31a86150f8a244462084db1a3e243c582923e8f8b1f1431e82050c6a18542b187f910561e7440b871690570e3440b882a871b08ac07e838c8ff318f448787c50c7a081431a85630452310438b871b0f2a11bc3fc482b996e07d240bc9690452491c4888c41121e486497c47c58c7a08144b48e470c6a185437586f51ca6026c1048229248e2444485890f0f8a4be433483268ff3244468f8abf12d248fc7b688fe8f8b1bd491f88b5151e13f69fb88f8840b391c27e8deb09fa1f04a0686410ac61c0c8368bd1040a08a45ee8f2f0012378424f42058c8207fc3e084fd0e0641b42b18bd100a618f431a940d0cd618543ce8715121e127c62192471222378400480f716660dfc1028bba8daf0ab418044fd8dae43fca068b47121a014c48881ff11f21f0431a856309fa084448585d70bb23c0c47e8f2f1086230227ec0530c7a18d4a0681ff0cd62a8c4498891151e2994485890309fa1d423e0c64120da18f4029940d03fe1854481890f0f8224a44b291a911ed1f0633583ed09f61cd445688651152382447f46958d2a19123a8ca9714e117fe2ff88a881b7036c48a473d8b7e2662357cf2f1cae0822335cc4519ba249a226c43908ea2c1c75a41ff8c8207fc836832083ff503448686d7089a19ac37c805309e21854488871f03fe1d3a335c6350cd618f402987990dae1d4430a82ad0d5e098439e89af1546224c5478c0b12211cf610885ed13691abe31a866b089a13c402986d70ea223fc37c86150e7a22a445188ad157a299443287c111e223dc474871f090e1abc3a547c18ea22d9447f46af8d5e14923a8c64120d91b5e31e890e889b391c035844d013a3712226ce4700d629f4004809b089a4bba335ce4700d6190431f8f310cd6371430086d7098629f485046d78c8219ac2fe8e4700d618fc7988dc503b642040298c930056280c36b840b15ea314c14a91a5195208a42d787068cd7158c33593408daf158c0298ebb0c7e3a4499746bd887211d4557468b88ea10e45868eb48c8b00ac3498fb4808f026c61b84cf008e05d43a846038dc6121c22a45ff957a37922fac2970e8a026ca3c86510306190c1f48b4120c2139a2f6c3e906020bfc04b817f0041169e28f8e62837b0a5c0de87448a7b0fa43a2429388f60a4a043c087167d12de04a8aa088971b0c2ff89ba8807191470943e3a1120ea62718d96848b1c0c2b486911db637540978245081a0b146cf8519080e28fa1c0c0a914850db637e89a686d725e455a8982855708b481487930392126c1da802922a9094633981bf120d070e90781bf813200cc0298703006e126c24c8013037e2fe43e9822b0f3a070c09e80f920d9070e0e1906c843f1bbc5f88e24837f026401b8703037e296424d926a842b34742d742058cc24be20e7ca8f24a506fe01b8099093211bc01986c3035b243c565890311ba23ec03780b5114e276a06cc8dd042a23ea037cb7f120500de04c87030066014c5ee8715045a00dc06c806f098a1e72037c68b0d1201ba06cc0370cc20264381871517ba08b43ed84450066014c36181ad121e1e743448d1d037e03642d8821f0cdd03660298c4301b213c40e78c43114629947618910839f1cd439c92c5153e3fdc8a940d9821e0364025c44507c6130c8b4804a81b301c406c41bf806e1c0c38a803300a62f7411681ad0f3a1aec0df812b0b4e0e620dfc099006e1c0c38a803300a62f7411681ad0f3a1aec1c886bd1a3a1f6c2d881bf088a1bcc1f1800900960e0485941bf813200dc38187150066014c5ee822d0f3a1aec1c88d1d121e19843ed84450d8613c405480a7037e094429f41bf9886491c2f69258835b131404c403781322f7411680330fb61c0c38a8053040a06b40df806f0b5a16ac087812706ce131400480530e2a00cc487879d06d60df436486151c8a0aac6468f5b039e22bc3dd803686d700242228f8108d106fe1b485af02560e6421184250f3901be037802a835b081404c87030e2a2f7411682110fb6111401980530d8600a40888ee520461bbc71284c5121e1e748ad81bf13fe0b2c1b581ad070234b2102c205005204443019022840b0264381871517ba08b410880330fb6111402986c3098a243c3ce82050dde15ac03782cf06d613341a9436b88d200e44588a0f24b247cc4518a65122224148f888dd0c3e285a037ce250ada1bbc019805317ba08b44878c430fb61b0c03783e309e202a42f181e31221081610884450b5a16ac0878127040a009c1b6821fa2ce330a102c053088a00ac87b824d06d6002461d92f10c2a3bf48f984690072285c46e40d996f6009c1f18e25183a273204cc0750e06036452c820500a6026401986c311ba243c47f91f311f6085401f8d07142d03661028053013200cc36180d91222185c487840323e6087c1d4803f1b76085450b4403925a259448b8d53096e0ac43fc421f91c2373c47b88df0dfa3ffa06cc4030f2a0814029809900661b0c48880d9121e087c9a74403997201d21f1c44d000a009c2fa43a99886491c3fc88f8865f276c13a82151759087e8f98c4301b2185c63885511fc2488a102c0750fb61c0c3e9853d00a6244403a8bf90066014c487890b1212240c4828665075103664888c4323fe339c45a8a8f162d00ce2678a010066) (ReplayFast.packedGroup 6 0x8bc46085bd153a241a554c42f093a1b3c38e9007018119ee33d8aa8810f13cc449889b151e219439c8171109e1be421f808710a212b43e3823d219d2ce63cb81c9166b10bc36746cb884e1b2a598c77f184e14443b34b2d80e2277a58bc6fd19052c3623d8ab118192c1e3fa8a6703bd2c1668e8ac70b5d1b2e3c086ca96031b1c65086a895cf29746064acb8f2e34747648aca959f0b0c8614acb9a3a00ac0e086c683fb03bc0fe4ab587c210c2556c1c700411db6288876c8fab1e0434382bf0fa9066e86e819b19510e2e05e838a95530acc51b4a9f94ce3afa54bc2751d492a367dd8e5508a52a2e4f5886094fb1afc1cd4a7589323a82538cdb9205d293e24d834d072e0e6c1b48432948712645464a3199be2892517c49b17c5288e067810094371e5476f4a018a0a2ab226ec4f7178613724ffcd7f140e13e2219c34d0b3610cc56a8597003e39624fbc72514bd21262b28a24875321241d448b989e6381c63e48a7a0d6245226ecd2309ee1bec45c42db914e13720f6c08905b607b483b49cd839210bc36786370c8e193c5a049c781f630d23b0c76119fd25d601e8b5c92d73ad44498a8f0d160f54605492f9eee31d43e393231d0e28da338c67105661d32453c05322bd20ee01f8b5c905714443b5480b8e0a2fa43438a9302a210342888381158e308c2b585af085e42d23fbce471b411b763af86f2831b1bf40c6468f8e3e370a0a0cd9b0281078e66e81e2880700b4201466d8e4e333219dc5b7067516863a38dda8a7f33b491f44f98df637c2226c6f90899120600385a0856b1cac15a43778dfa2e2a0cfc6fd16610566348815881eb067c07a432580da14fa166c67f19d1077e37e8efa80f72fe427c40698d22271a004c0690011018e031800880db01b40044035806a0022018c03100110016002807a829316fc2e388d4819b0814723863f0c7a18d430a81df0d32111c16680cd121e25a40a48b8311ba244447d89db11522ffc580414992d22afc47f891102921e54240414988ee24440a482ad157e120411680bf060209848478d6b115221341cf9224829324446208149007e37644804149914e23da066c6150c6a18f4723807d040a077c34c84470bca0b3455f8e39154a0c9441d846f093a036415691f3220a19b44878cc124aa35ac45488a3115e2ffc40287d910161eec47c88ff04860b7434780cd036206cc0a487f70f9e3dd414d88e2859b20ac16686dd06ee25ac4738973125e259a4b5c9030e4623d449e896d16d10dde4b1872312a90b3641582cd12c6255449689570e6a13cc456886507da2e4a166c96b12da1cd44548bff157e0fb422a8a1b06ee0b324b6c97309e626024b5c82b12d61cd447a948b130125ae4548bff157e0fb422a8a1b07da381a415c22d288e23fc48184711a3e31044b4896b0e6a228c532882b12be25945d7895a92d731049f78a07144520ae68f88a9182220aa497ce93125d15ce4fc8af4888f391c26d86990ae6077c102863d0c6a111c237896b071a240c480843f09e6489442688631cde23f24b5c6350c7a081434c8573045a511c4b68d1f12d218544b58c5f1146299448891050c6a48fa4b5c96f12d617044a1444991da2f244714447a20a1a642b98013088e0814723863d0c6a1854662858d089208b4a23871d0ab204f44b48d1f05ee0bbc4b68c59122248fc45a8a8f1991112631a863d040a077c1c686990ae626ea223c6990ae6077c102863d0c6a158c3748449088e0024078859308b61c6c11689751c7227324e9c723120127361c689bba95a241a4bac6990dd2158c2248447001203c42c9845b0e3608b421b857303be081431e86350c2a25a44b6891109030e7c882923f116e22d44268a8f244a120447189db125525b64d289ad132e25cc4a88481179115ce6dc857291731d2c9279174914f374497c482b915a219429389028f8b1c543ca84e48d3318d42a24697925e10ec496438d99aa24e20faca31132d077e31a85630f8a1c040ef838d1c7212740fa41df8f8a1c042b1838d008607740ef800903b61bc43e282050c82391c31e86350c2a1a5c024834708d2126c72980970d32242c4878cc11aca20ac45488fb1eca37d234cc2290efa38d234bc63d0086076c3e287010d2e1df4545469791fe01bc48188f915ce243a021c7c50e02081431f863d0ac61bfc0218f3110761a5c34c856301ee1efc68b914b02311a665ba84e48d2f1a6434b85fd00560b1c12b483b8e021dec19282c7058a29d2415d105109a240c47e890708f20d7414340438086158c37f863503e90c963bd87011ab21da434c851080871f14021849d1c71010e19282290ac61bfc00887c50e021bcc1028e470c7e18f431a8615107620ac8b58c7708de126c22788ff008616347c58394911f258c4aa8917125a42f44ab484391523324487482b8c6a18fc3e28701064a08a441d85630dfe0044102863d1086223c3898d1b1055223e3808a5f09c9010e2c9832d06862e340048bff008622a41308d6b121d210e2b186ff00221f14380876b216e20ae3898f48864b158c37f80110f8a1c04379863f0c6a3cb438d94471e5e1c5c2c6877b16ea127c41d8395064a0dc4677882a907710cc200882ba2d642da3e2c5630f8a076c37f82050c7a18d430a8911120214044858907188225a491f88b5151e170c40bcc0b11b1)))) (q (q (ReplayFast.packedGroup 6 0x2dba2face4f104617d42c98343216246922face4f10460a7c2fa8e65000627dc40a45f584521a943c485f52601205648888f9248e1cac48583ed1886205448188bb10ca23ec68f8b9293ef158c6c6863d294a163c18e834b068600a477981f4911701d45018a388e3b158c6b786628dcb310c8b64515a3ca42c2283c321040a2cdc6a644ed8c7e391c52584e99cae4762204cbdd009e2fdc117428f8f2a379a0fac60d0c2210241e140439702127402187150dea07d4147851511f248ec7a841f59dbe2e040fa84ed00e907d608489111702242c76f930912023b7c0fa810912d2127438a8edf09d223742838abf17021b9c0ef920f11fe195623b8f6c8a0f2e0424e8807241d13b64fb920e89d3077c47d88b508472a3c54b437184ae2b7c72e80a48183133c03a40439ca6004406084230852127438e821117023b7c38a86e50dce1bac021839706e20c8c27491cf0d32137c89144e9800e394c30a8109194a3614010820d02f23cdc56d84d90caa222c56f88f9121e2ee42838f6680871bac76f8e530852042459e84ed09d2010c207835515da515259ece53000e0d0c1a08ca51b0a3cdc10644ed9dbe13b426c8e65167913b62118429171227dc34c80751b8213b25c4c6e70caa51548ef83c31115030624e80111dbe03025c0c791093a29545c486e494271e5454a49e5812a2e2a331c9f7182e1e74114822d002210ca030c66500c20424488455b942622a20a8c825067d018603089e502a2198c3328661122223ec74c877d0ab623e451788dd235223fa572c70315ca43724f2c90b00c2240c23e89e48a6b00a401285190a692796484806f18122f02030c6610cc60544381890f1702301c5e989e50ee2126c054851900520934839856d022a3c140304ba3939646b44254b7b8e06301c1c089e495cb126c869834d0ebe033c599415192162dec5c086610cc60544487890b170223f48df8053115a21944808e6f1205054602987030d86301c5e989e50ee213c415680a90a3200a412681510dde15b40018d65120611bc48088dd174621a447d8ae511f92e8e3dd88fb11fa02d4655841d04c214a43a28861191a213c5d1825c96f7198c5bd8f0517012e2e2b08aa0970319944884b7b8ef6242a5b2c40b180d17ce377856d0ad628942f94663920e242c33189088ccb19944854aa58ad615b451246ad89f63b9c29386ad182222a460546658cca242254ccc371ca605fc18343ab8f0e0eaa50ec67f0c19283e72b919491631c9c3328f3c90571c143c18a9910551e963d28e8714390a764588a0e8417082c14e820e92df13cc27d8c1e88670d3424d839b072e0ffc21949438e8e3afc28092472066339a424c9f922890a763778b81216105be61b829d02dd1ebe2b3884882df138c61b865101fe05bc10686ef216214ae1a3859482df30dc07f84e30ca2119c2ca9147109101462798051167d00ee01d8709168e3c7201dc263136a08dc8f988931136227440188650f762dcc0f88903121600ec24a8cab016a0abc0b78d0f0a551dee68988c08d631444358802a8d73164c2cb85670aca195c325828500121ae23b2c96f270223c237bc0fb026d17864008b9c8bab18a47b3450784ca22bc3dd890b0a0e0b72249c7690ece0b142884109821238e21c7c0bd00550426249838f148212743bd87010fa60424595452d83ba1bda084c493071e29046ea81090a5a127424c877b0e0221142b0850b045217548b591670f5d0e3e3b28e1f042200b42f0810911f2126424e846f0ef61c0402988fd1b020e3a3b2c5e1093a49aa2f0c493021214b424c849d0ef621142f0876522d608bc552890f1286242a552c5610d0e3e0c5dd812322ce2cca3b2c5610e020b0465c8a328bc3124c2b0877b108a1274380885b045e30d432987648927042447c874709322cbc24e846f0ef61784249884b244a13c4552870100a623f448393bd023a1f4c54a80d9071d2a96084852d093a12643bd8701005a1d9c42d815118963f12249c5e1220a042447c874709322cbc24e8053151e23fc47e8901120e124c4848aa511f6404c625890e8927014c480873118ba124c8f9850b121d1786482849d05e1042629682c7058a00ac3bd87010a221d9c346890b021244042f0452d8ef614b46ac4b439022256a51ec21911b9250e39988f908de1c040298211071e014c4a1418984e628cc014802502262eac0c4831b1af9250e2ed8942946735dc13949439286238c40889408e77176c46045e1893a23f22eac7d31cea2eda249ca6d151e31740eb8dcb04da189c39d438f921e240447f88c110221f4c46e41098ef6042451e851086db06fc47c836d28fe1bf4063436d8e8e354493041bf8e8e0db492441ad920a06b43c981bf197228bc2ea41bf8f26241c2dd85bd11fa230424d83f0835b06fc4828909035a426c24d85df12221c744838c410f2219cc0378ff6835b06fc48286c30e6623f42dd8b251e1a241c38d8791071e11bc0d641bf91f624146838b430bc223f42dd890714ea06fc4818901092602d462f88ad10ca01bc29345e1920a2d0c11588dd11f6341c84d849b122232d44518a650bc22f8c790850100de21c626289008bc3341c11588dd11f632d445787bb114629941b9827512121aac3c8890319562bf4159811d1212241438489070bc200dc43889011d0e1e941d28a329687) (q (ReplayFast.packedGroup 6 0x1c346a648239b72434a1c5c42f1846405c59c81c90d1a00ac729838a8d631dfc5988c270d1a1ac240bc0fd040e1bbc98c481584b2204e00480208ff31c9c3a7400d807e123400647df957a089235aca2f15ca1ad46cc47cb8122465238ecae50d221c723e2c5690c6a28723decd8d25fa393c31e858f294a27dc61b9176886b158c21a4783a16204e23b2cead0a4d150e05e854320fa44f23a1c983090e2592369c15504b908162b1820515a91a66247883a8cd7163c2c8834f01f6411232fc7050f0620ac30b869b201919163c187050d22185e3b48767058214422eac56323911656203831d0b2916de1a78bb0870309341c0454994da35fa2a2c79114c514de2b48a1c8a670cfc41483628a5b0d0427acf7f08d113b62e2895289d3171c4cc44c1a72a097225ec5c711b50ec683684d1076112be0f58602882f105c27a8524889729b45478c890db65132214c03916b90a963d887cb0fd612bc3d54113800e15c40fa4035849e483c4858c4302260a9468f828f0806093c488890f064e00d41b8c66518e23fdc4844035921e1c0c6218d1f080624442b492b10a5a00d43308ec3120a2f6445a40358ad214542d585ad06ce00d408a908102b60a2c4fa43279fae2c0c6754113851e0a94127891100ea0c84381851512160b2c1b886610cca15a444585ad1472035c08990a50c1a19141dc84c1097a197c055801b01890a964858327049e00441478edf0a2a1c0c24e89110852198433285690b5a112c190888b059628e408990a50c8a0a9426084bd07361524055444b922210a43328661064e093c1478c430e06100c4878abf089622d454785331209112e2b485ad12022d7c2b48501128633ac6de8115073a056c3534429849e0a3c62184031222243c1b88a27116a2a3c48286290b9e205a1b8c911121e4e6c621832111f2491c92888b5117a2a3c3dd88fb0baa09943de43278806093c488832706e2112c214874b116a2a3c77a85331e2d10a637d8428889719a4214c8d10b9e26121b8d4b513250c9e48880751b66093c4888075111216dc193428f849e0a3c50d920e85c30b84409428f849e0a3c1abc703241d0a3e127920f06e2093c147851506ae22dc42684290cc201bc45b884d188615a4114871b08de112c4458a391f1210dc5eb85b088972444621890b089600e48ec82610a6d112e55f88b5151e22dc5ff845512c6255463e8958885314542b482290e3611bc2d585ad06b23e244458c43157e347c23643578a2a15a4114871b08de0a3c20183570cc216ac2d683591f124b4c4458c430072347c57c88fe86af01bc1ab440392d20c843354371849e0a3c03789110cca1b0c1ab88b5185e2a3c30b86c30e690d5e4888c430e950a3e11486a50f12100a127c9110712010c12786c3051e0d5c1b881311a3e243c95588b508272a3ca04437180860a3c1148357157e3cbc12789110cca1b0c50d83ed1a3e310c5fd8be486af0a3c02182291e5e0e24127891100ea158450d8bdd17ca0d641bf87df121e240c7fa88fe851f010c488828f0712093c021891108260dc450d8d1f08521bf41ab442992be25746a98c7286af19943618d1f0e9622dc45a8bff151e0d5c5e0876512f9104e48888dd121623fc480839f93fe241a127c043073e2444127828f80ea0c8447c86fd051d093e021824f073f158c1148f2f073e1a642c8858f01fe0d2c1a186d3149613a4010439f84523cbc28a8bdd17ca0d9c1bf84ed1a99093e12780430e06158c1c48c43051e23e47248d7d17ca0dfc3e2428f9bce0a3c76f424f8d32093a1b8c973134a267c1bb9299116d06d62808fee8087010c1c4891111ba08bc62180c711f20c840da824f019a1c0c7028844849f158c2c8844b0b1d06d61c48043045e0044488824f093a2f742a24043871224449cd80430cca0dc419088f9248e310c62388b5117a2a3c3dd890b11f6243c1328c7f05ba06d446943718712243c488839f008624443618c4319ce22d454793fe849f1994361890f18862afc68f8ce7116e22d45ff8a8f0826242c5e0897a80870e243a18515008613942b1820504a6222a021c7430a2a158c02180f70b22469472340438712093c008849d06e21d0c3818cb7008614542b1888b17ca0d9c8138bf50852158c1018e571c8e1642214c515085117f623b89628853158c10694a50a8220d2127c011093a0dc41c487430e06158c488832125ee3cc43fc8be506ce00d4127437188520d2c1cd424f988625a428a85631e620dc48408259022a0ab486e86610bfa3534196874d049e22da3a1c5630d3216442c780ff01ee20541a5802106863a443a18f3100122ada3a1c3890e85205603a831d24d11d0e47c89112736243c47d890b18821d0c468866924b51d0e62081b5261221022facef300520c72225c88706960d0c0fa4389922217d440a87430cca1b0c411838908951d0e2b18d8d0c7a221c2c78e150c210fee45d8865116e21345ff8c3108e23b5c1fd444b9a3e2afc008844b12ce255c4748e0103bd112e37e874b140e104e1f6874b116e22ec42688650a4e1494236841306b20e54196845314d10e2656f8823102a17d448887890e861d4c22582ad0cca2afc68f8c4307112b7e2fa88f910462b6e95b891090471e1c42d8042902b17d448884c906424adc47c45f58bea525c01945f5800617d437386a51cca) (ReplayFast.packedGroup 6 0xb44858b250e02244438186f519762404394850109f2170447e80b110da240c90685750e4a0fec47f40b18ca2483a032cb250e02244437a86e90dce1c7c05880d512160d74481806f019a24140d6854f047e0bcc4808d6500ca0e7418e84ab10aa213c410884d0fb222d4456906b159a303439c88fd0472198424d88f9020a33145aa406586ba240c17989011aca033448280b101aa242c0d68701122201bc38f86f50dce0aac47c825f02aa019467b80210cc20f24606888d116a2a3c4278c5f095a18c404190d080cb08fc05880d5121603340d682ab11f2097c0ad802b02ba055438089110e3e1bac03283b50e72098412c851d11f609d446e80491dd10ed61ae890305e624046b2870112221bd437588a314ca207c04e8e8484bf1bac37386110c2632446fe825f20f90aae1ae80cd0162035448581ad0e02244403787030dea1bac3738fef11f60aac6f383eb0eba324430842ab855640a411681c90d0a126c1da43eb8e02244437a86eb0dce379c7c9875d045233dc1038661113d0bce06689050162035448581ad0e0224441ae89030e3e1ccc59286f50dce0bcc1f58661181a22d454785bb11fa126c239861120da1ce40aa8b1311f21e4c1f88e8b0452379a239c0b101aa242c06681ad07d6181c4828661164a0d744818701122230342dd88fd093622d4547871f0e661bac25d873904c2097447c8b131bba3a2c11488dc87d70bcc06680b101aa242c0d6870112220d7403787030dea1bac373860d0c160ee41e083eb004236bc0ba817702aa23e4239820d1bce0aac0f1447391f2244451288dd1bce3774155881913e50fae26880b085e7033405880d5121606b42688c90847f02c406a890b019a06b4373823f09a24f4211fc0b101aa242c06681ad0d060fac59289050a9e1c04488835d120601bc38f86f50dce24046b282f319ee182c03e861518163f7c4518a65103e2b345ca84ad047e34aa179c35d120624046b280b101aa242c06681ad0d060fac4828701122201bc38f86eb0dce0e741de83b3095636f442788210c5e22d44568acd0e720ab4996826111f204145318814819b0d74037890301aa242c058870112221c7c59287030dce1c9447e847908e6242406682f31d7a1a0c4808d650c163de41ce8f8710950bce38184731212033406a890b062e02c439288fd06ba240c592870112221b9c2ce84c109a20bca2cec479120222147bc866115cd130605880d5121611cc4848317068e1c0c0668af10e020d7437a86eb0dce0ec48368de7110e3f040c084c111f10116022919488e70d7448180b10e4a23f459280d512161c0448886e715fa22dc2e4884d118241ac1d8890086bb035448580b106ba11cc26d865688e70d7406a890b016206b426d8c9086bb0354485879101621c0c373835d15aa10bc55481ad0d8a1a0c628435d81622c9437388fd06ba19ac9de435d91fa383459242f38cae368206acb250d5648340588725295902c638089110e3e2c9438186f50dd61b9c03a88ff120214041ae88fd01624834485824f09f219a437f88b5111a23744f5827512062e0c47d40b18dea1c04488870300ea0d7447e890111fe2c9405888dd01aa241423b82f312060cee19d847285e723fc23b807512021e442178955007e0d646ec82f30c2a2aa206ac70112221c0c03a88ff157e1c7c37386550e0224444808501164a1c0c37381df18b619844848317019a27fc196860b120630c41ce80d481630d7447e870112221c0c03a89010a0223fc38f86eb0dce02c447d84770b3a241437f8b8112062a2c5cf459d964a153c05886f50e022444381807506ba23f447f8901157e1c7c23988b506762864481822b170111ce28081df0b3a2be44e58ba3109604c619a87cc81630d7447e86f50e02244438180751202140447f8abf0e3e2c9416981310452240c8de8afb08e624142a7833b14321d3c5ca88610162149c15b8c1111521a3a239c793026246f4114870112221c7c37a86eb0dce303c6708f6d149600843a791d901261b5a1aec70112221c0c03a89010a0223fc55f871f164a1bd41ae847310ae4d6c59d8ba31096213419b8a8f109e22dc25680810a021c7c5e487390e6a316c5224b3b86ba11cc57c4b37850220da598c925089a245a581c72b0a7d0b8602982970eee0b8234ac5690d2920be113881686c720bc1b14aed88ea2bb2351ceb50d452bb6739907695cb1c7c5be4adf8876121c5ae4a699b52152a357d0b10d5d298e3418d16948b05c43194a398b26165c37785670aca195c72b820c827b03f411381c9027a28e440b80129473089c07e81c9027a292c3248e2f0b2d28761308816940f37dc07d8c3693ff1e442b180cd062e1b14213831d0c1527d63918c5f0e7212ac2568171079e020c31949d3865a0c5a0cecb3b033a2a4a4d9c58f136526160ae815500da01941db802092e7009405249678e9622dc5ff8abf283122ce63e8904906b15a42d593f90e5e22ca17bc835121d04ee17b813b027a043c834495591fe240401f84770a022be2445ce1d18152106513832124a120ee2c9831b148920d67db8904905715a434887c3121e014c48081090d223c142b487c300a620ac6b2806f11f6240c05a847d0a4e2184547884f09560e7462f861500d120ae4e9890e8f871c0c2d58b6516f5003e3e1800e90531c14358470d8eea))) (q (q (ReplayFast.packedGroup 6 0x243a14dc3af04e2243c44b83930212244447c826303a600b42a7926300c21bf45e588b7100a0a6c47f439384e20ebc48784d9120a23e41c981090066240448881d305622c747a74393872623fa1d7c90f112e0eba138c90f112e09c41d7c69d005a49aa138c90f112e09c41d7885b12090ebe3c3801d152a00b42ba8b2a84e313243c3802d003a09c43e983ae84e3240401689391256103c030893704e21734499878709bd09c6495801d04c209c448c892c84e309c447c88e103a60424488872b08761234310880114ca2bdc3ab855d0abe14041ad87a71bf61d52138c10904e1103e4708787081e30cc2a78a61125a0e4c4994897921e007476941318dfa212c4268a6d116e2e340988454910b01b412c486d972a27521f9c3f313c5215e00e8ab29037198440aca6503bd146e431885f109a299458b851b03bd033640a801d112e40ac0664815803a1e5476843ef80a615a434885ad0b560da41b383dd034306841f747cd982a0c022f1c025058e178a3dbc56517a907760ee8f6e87771e4c00e8a9515b5090612083ba8ebb007452c45a78b4e25f21cbc34d09360e5a392c04113d11c764a2905312f106560ca82b683eb158c31e8d8d0b1e0d3c1a384cf03ea05d461b47098e122d1a389c4e1186e133c4fe90851391044e2708c37099e054c089470388560e6a380c0370d291bfe1b4842507311bde343819d218d1b5e56c876c8d5b007471d465b8c52381c605443d90c21ab21cbd1cf0b1e0e6c1cb8b4d0cb50e5e2c7839b072e18fc21e45598902004c2ac45b3893616ca342c8871fe519a62b285670cae002472982588ab303f41158e610ab1196638f865584ea194e05a8ba68c9304bc1c08eda8b93076c73e45c18052009428c429f81360a7c10445bb909e212a2d9c34d072e0e6c1ff8f5f1c8640ba2cec0650e9515ae23e92248a9f007448c454589c230dc3a08dac8a5b138c3288a068a3b1e0c09c8341103501e603c875e89f300a4346903489eb158c3fb44c180521bcc7ca8b0e88f31e241174473a3ae4dba232c01d0a3200ac8cf8d58875f0ebc462443188d230dc8a3875e87e315ac85c43eba0722ec451a843086bb1ba41ae875e84730d3c11c43b5803a15121d7c92b0bb624e21d5c17f0ded0d760878e168653006c0fd817b148d0c962b08ad520921c74830420b81fa1f6c1158a6f08ca082a17ec0fd1bed0be62e388c685cb4d8447b42ab92ee26c45c9425191c63e6448a42398c92165a01bc44500a6009403884c505560c9400382f9006e076c2f180a920da130c26782890652444c70186f302ea00745908211047100de26782f9064a001c1558071004a014c172803709e202a42f186ef04a222d4547911306b909460298c43122200744848f211d86094408a8a82806f01c417c82e500a6244400e9113009613141558325000e111426189d909a20ca4621890f1a0e0d5c45180370936031405582ad24362fbc3308cd6806f014c8898357114629940378053122200747908037176d0b9617282f9864a46cc1e0856f20da05548e981851ccd0b9602991130096131415589bf04732434487835711522af45a38aa283871bac3778f84826b2a3c1ab404b864a001c15584c500e200942228053057a2cb41d585e30dde1bac17e906d0986276426784cd05060e7495f813f02f205cc63483af015a012c2378c4305f20bfc0e183b5047204d49cc85ab0cc20b9c11f82e483871e4c24d81c316550be623780ad04220be41da822d09362ec459543b5a2260ed41ab88a9115a2af44328aa312fe08fc29343b59352447c4c08aa30f6e2cfa1d7c2bd00e202ac17ec053064a001c1d58c43014613c415e8071004a178c37586ef165a0aac2628027088a133c83684d1099a12cc8898283257e05e40b98d2505fa08441da83af1f2a08b43cc852d168e10c43648661121e0d5c45488a3157a299455192bc876b1184389832b0f32129485c838300ee1b221d7c0a305fa11141d785b1063613d21d7c027088a014c03b83af0f2608b42968b2a875f014c22287990d9214b421843ab857a01c4266906d02aa4afa1aec90f06af341c39a432580e2133c836805313f238b415e832502aa25cc13084c5055a2444621890f0e3e1ce44518a6500de1d3a192c44513f2009c1d780a9278d0b964d5899d1b061c9c172874a855701c4155832513f24b82192c3470aca340a179d0bb0ae60c92155c0a920da111417982ab00e241b42229187068e07fc4fc8fc123290bce054906d088a119c155c027239e41642b283ae84bf189c31287c6847f25fc88684f300a625c211ccd29121903563348ac8819b198c12740c189c230dc53b86530e8902c633086d080cb25bc498401d8e06019448780c1164a0194487802d121652b405889030e02244448085011aca0074032890f164a033473291f313ee16cc48440b180ca243c016890b164a02c4a2840cd80ca243c016835681632404032890f005a1c0448885010e06007447c8b03116e2134592906b11fa147c5ff8d650dd61b9c392824f0dfe506200ec065121e00b44858b250e022444058801d003603544818cbb120213e445b884d019a1c044888b2500ca243c016890b016232ec48084f9116e2ffc3818003003a006c06a8d65241e1c94a0c40d5805a21b41d5869d0cb1033683588fc81630194487800311ba) (ReplayFast.packedGroup 6 0x1e540d3424f921600d4480807b021224441cf84488457140437e8a65103e2abc43684ad033f1f9c02f4083810620fa066c03508a201d406681898ac200740c440cd80f6103c03d801d1426114419088f900ea00d40848911019a1e44422819f0cc20db4623419f8ac2007486e8bbb024620ea066c451064201ec00e8a1324aa23e401a833b0212244403080cd116a4942066c733151e377483a40358e66114403d81090806244400e849d033e1c6c52a824f019a00d4115890100ea0c8447c8c43064e21041b6c8b51bba2372193c561003a198433290dd0f82048c2c8422b8e6601ec24e8109033e033400e8a5508a200d40d3c8dd11f650ac54b419f80f600740cf873308a201ec084849d006a2374399845100f6042424e8035034e08ac92a88f9064e074c03d8109122200fc33c807b02121ccc2288403126618a406c89d0864f01ec08489110cf224e2115c73308a201ec084849d006a069c5c1836d1221069e03d8451046e0c840d3822b05a601ec0848c4312021ccc22884031222242c48285010c52302c451843b010508ae399845100f6042424e81a7006a100c488822b1e3e222a115c8f1045624e201ac01d14d600d2115c07b02123ee448841a7803a067e3c88ed08233045c08c81a70352345a03dc45100f6014c0cf41e3903e0cc206bc5bd1209020e532881f0e9e1d2c5ca84ab07ee0ada03dcc4308a2020c480832111f201d4488801d01ae01ec6f38a5900de078a06bc06f08a2035c115808312020cec03a8d730ac224443998403064d0dc61968fa8867701d42b08506864f3eac67340839206244419388b5151e302c3998451080613dc21d884f09560f3c39c8171095a020c45d8865045615d419d830d0032209c19f848506f63e9219dc327116e2ffc481843b01ae11444db8452864f240c48884f7087608ac06b8733064e0cec1b88453065a0dfc18b8f2086ff2444620930c86e311446b9433b9206035c1158327122213dc21d873308a2100c621874b0cc22eec1ac833b0c2a3534196887486773fd448840818102017a193c91109ee10ec2ba873308a2100c00e883f14da2ffc40f8861115212ac2568c0b0e72016c30a8261053633b447e85611736164448589f500f617a409d91fd0da2296447c82ad110e096a14dc171095a020c25583cf0e962e541fb89ee845708ac48280d724be1d74514422b81ae240c488873308a2100c115829b12020c849238acc853708ac488873308a2100c27b890511fa12145c88a6d17fe21844548c0b0e720a6c0b88c41172a105214dc73308a2100c63e8327121508ae45a8a8f053608ac480432780f604ea14dc73308a2100c39c80750642495403d8fd684571ccc2288403122222d454783570bca1ce4605817111762194427843b09ee12ac25683cf010608ac4a38b9b0c6508ae48884f71176219445b8bff17222e7c49540d781ae114403a819f8e66139209dd2ff11b904c6532881f1d09035e0cf8131027624443998451080600740378c4304560dc401a856906da0c8406b836906ce0a6c3a590330cc216b41ee815b02290a6e2288911033e04ec1158733006a0db4190833b1201035e2b48bb70b5616c40f080d70cc21a4c725889f106d08ae621819f0276240c488873308a2100c00e807b1bce23e41908abf045636542ad835684570d641b483671fea18546838edd1a1a19fc08a856901ae0f720cfc131027624443998451080600741278561019a01ec1f6806f18860eec47c8321157e3db43a586610b5616b41bf8d4a826304ec48189110e661144201801d0262093c2b0807b00de310c0f18471087227ac1908f6d109624043a58c63033d04c62cc813b06e6240c488873308a2100c0378c4302620c9c01a8321120a0e344808abf18fa18a44548dbd11ba08ac7fa413198861664488873308a2100c00e807b120a078c238843906422404098819f06b2365468383571b7a2374454822b9c5634ea09dc29b075e10f46218903122211441fd8321120213dc14d81e704561ccc201801d045a12341b885690d2a1c5c38d82bd06761d2c81986610b560d9c1c389f900da04ec12c443d845610f4907848d9886240c488845107f60c8448084f70536079c3998403205207243c9846f174a19844b3443d875e0a6a1fdc8f91bc60a6e11584511222240c14d807500de0fb41fd807b11b90fee485865b12090a6e00e822b12061144480829b14b20fb448588b912090cee45a8a8f1166242a14dc01d0e6623743e9879d12062444480801d0456114403d8a6b08de3104483833b120908ae48189110e661144201801d053629641d783fb087a240427b88dd091202d41158a1d174d10f603a804f11b90fee00e8a5911f50ebe48883af12050a6e00e87331222240c14d879d0fa623741d7d48d11f50a6e1b9890312221ccc2288403019a08b4237806f18860ebc03a8abf05360fec7b6853e87f71ccc2a68563175216843f1901e85371144621857512221ccc201890b0536158c1fd85a0875f0dcc2b0839312160a6c46e4393902e29bc1a58a4a853715d41fd89eb087a3032137c26f1ab5024e04980c484e3243c44b8271075e0a6c1c984d911fa237408487871cf200cc480802d00c2244447c872b05a60074246871908de2afc6218841116e2134280884524491236115873a881f042462143938f0a)) (q (ReplayFast.packedGroup 6 0x1c5c26787531202359448486c300c21bcc35088f90fd2098c68a82af1b6a19bc17181230366164418f8615048212c2025c6ab0096241491a803511fe1ccc00b801d10ae297c116833b0f39012e01a88ff00e6158402588fd093629c2025c03511fe01cc10588dd0d56005c481847d00de0dcc20e801300ea244403f822d0ffa2e6428d890110c2217c6ee8a6511f230340258061005607fc64f407f91ba2b9423e865511f501d600b890308fa01cc4158f052386396c47d401780e60074138803511fe290c24c87db11ba042448888fb14ea242c5728075120a27744518a65188619c450089d504e201cc01a88ff14ea242c24c87db11ba007452188fb15ca01d448289dd114629940848911188602640308f1b24d619842d583672046043c3af92b919d647cc50088a900fe005c23587d88133042462184c5144d005e1388073003a00d447f8a4311f612643ed88dd14ea242c5728075120a2774454880500fe20cc41281091222228c5ee821124d60dcc40f88ab10f22134435862901320cbc766858503aa0ccc19e84c5002e22c40c68900813309c4039801d006a23fc52188fb09321f6c46e8a7512162b9403a890513ba22a403f87f3021224444518a65188619c4455887901d603943d384410fb207440e981471892242478d84c51202250c36e407580e60074138803511fe290c24c87db11ba042448888fb15ca1584335861513b6228c5328a75188613148248a270c820182039c01d00ea01cc4818271093240ac535809911b901ce06a88fb016a01cc1b6890f15ca147c03a801d00de11f4293886310c2213454792250b0e04ea06ac0730a3e01d400e822d14b2215c485806f11fa35d42b5407386da243c572851f00ea241c00e86d503b208b452c8857121623f40378d6501aa01ca0ecc51f00de23ec05a836d121e2b9403a847d1aca2e9c589827511ba0764836436d8a3e00b4037910508fa0db436d8d6500a61ee448888fb179a48fa1b6c36d00ea00b4485822d10ae26ea1b6c07508fa147c037802d1216007447d80b50a4e218c42f884d14ca489452f877116ee0d96267890080eb23fc03a8035120209c421d890306ca23ec1b688dd00de1ed21b6c8ff00ea240401a827106ca23ec48180b50912243c0168907003a1f4c001877109ba24421b2c8ff006a1ab4487433b91f6042448180b500a6240401a88ff120a426c4858c7d115a21940378cca8673241c2df8143027a242a193c71f10c622a445b8c3d0a4a1cd439c868f07a641da190cabd15463c7409c8d0885ef1b7c2a68a8f109e300466442c5a52e5092125c2c7058a00ac346863705ee287c203824b0c1d0bde31b86e70c1a092e125874483cb1a1c20681e517d1066e6ce86870e0a066a167c7350e723ddc0b8887a853b109c216879726b2292c54280a1017e2b1c407429b81fa2a8482f859307ce42c48d083431e2909f62798b3e849f0d3424b842f20920e6c07d801084031c9c6f2821d112622945868a8f04fa09ec33b867518ea27ba0dac9c71b19069e1d184aa8313234462d88d2819b0a7423483e509d6024450a409991f6026424c801d14aa483c04c80cd034e062448341a7888e158c335418981320ed4485810912221c7c04c8c411212155c30c92791156228c43c8a65098a338c790867112020e9c1d284a913aa3f7c0ea87a6819b241c04c83b5164d026601a88fe80f72d9c397403580f604244888189040206d42b48665049e341c066803508a200745958a6b013211bc4808c0b034e228c4c489871112354464d424f88a208042b08075120210ec03d8109122206242b18665006a14040ef84771741080600e807b019a38dc10041a788a22afc0d38c0b0c52253419c8b9703bd0806127807b0212080401a873308a2100c23b829b157e0bda14dc07b0212310c100818908a2244419088f90536341c3328fff11f50a6e03d810908a20c8447c8075006a093c621820103121ccc488890511f618a47ff8661003a284441a424f8312242a100c189121600d40668451031215643bd41b588a201d44808733006a062403d8109122210ec23b8c410a02489452e930c83130334399845100f604242018911003a290403a89010876062452a8a5b08de31040da8f6d108219844ff85011e4106d6066807b0f22062400e871708a200d473a8a5b14aa1f4c52081090dda1bbc2b18565036a0a6c167824f04024652127c08d0012195c12788a122fd0b3e01582cf06ca4074004865719410a6e0128077218e10b487e8f31014a01b451c817525b106d603d8109019a290400e8c4114b6114403a8901122223e40da88fa849f007c53d41a7902a228a0c4c0cd00f6290400e87910fa600d459440cd80f606243ca80cd034e093c65c920e849f069c06680351655069e0668189006a01ec58d8a288313114403d8189049e1e440d3890100ea15a433f8508849f2374066873300f60424228890b08060364127832123e62414314803f142d093e0d3890083130334228807b0212244400e8c43034e2404190809911f2237411780c70f221c5a066c0cd120210ec01a873308a201ec08484031222007462183270312093c52a846f0a024894425884d151e213c45b8ea50536302a127c0cd1202093c193c07b003a284c0d3424f864e033401a84510312093a193c0cd120201ec00e846f0e2a) (ReplayFast.packedGroup 6 0x26447e8aa30ba217142ee8905120e230417380d58ac212dc84f4099912211bc00b890d16d623744518f1d1546084468483390726241418a808312122d84487878d0379020e0e4867f1a7e04e40e18782805b072417f8a851e82028468e401d88de005c4868053120200b4484872d003a125c02688a311222dac46e8083121e317c11283570c2a0bf44604083802e24345b588dd15d6242c2df8f1d1546241c3bb81bd1a11013603789031212013403fc90b00a6359448089090e5a005c486807f121e2efc2e588a9120a2af41a68b6b21d501fe00b890d00fe1ddc5da88fa80ff005c486805312021be4484872d00fe1f4418a86a102de47ca03fc9090a9a15442ab8905120e0d346cc91cf20c101360298d6512021cb400b890d0df201fc4878773009a1f442a685512062241203fc903002e2434029890115ee43bc1ac881f00de35943968bb5095623ec1ce83a30f0200cc1128b6b118223740e483390a3a1a1c63c401d8086136403a8017121a00b448488fd0086171448386870e0a1dfc02989010e5a185c84f890f0efe11bc00b890d0e0a1a1c5498829003a1d9c05482c9114a14c467e407591fa242c00b85d7121901868498510809b2bac3b991f3006f42245a840339126213c547872d18be17ac043402d802e00b4252804d120e00cc460846f006e005c4868563028500de029890100c2224c547803700e7241400b85b9121900de01b8ad480c3005c4868b6b0b7223744e28904809b00b448180331182014c480846f002e243438286910ad201342d585ad06b20d9c08790ef0ffe226c5b588dd009f42c45ba404d805a010e00b84a4805b005c486849711fa175c2e2890b120e1dfc0164033802e243401989050ac6010c31a8ad50bba23f2025c70521b9010e00b890d0bb2242a01bc6150c7a317c4874033802e174c486402d8ad21c14324401d8c2e124c5894017802e2304001890701ae00740018017002200b42d988fc805b000c48380172779007600b8003120e230447f8035121e00b42e1890a800700740018271006a23fc53a8a4300e5000e00b806f006e1aac02180531aca00cc47d804b121e1dc412286c3000623fc51780611451000e4808903002e23043da8b9f11ba21844348003109e1eec47c84ad17be08ec1bc40338086014c6b28901006e240c0378033002e2304161877d1db62424361804d11fe00d4487862311f2270446e8a3d283247cc41f8a73103e039c0718b56809b1df400b88c1145e344a021c0370d56005c00e8043121e013403f80610d4a013c03a404d98861aac0378017003a44c404c82d30f722404041804d051e127a041c9110e52005c6f380832831026647f890311f602640018c2a813323ec4888017118223e49238d6d1a4101fe021890f1886244401b806f1206005c460807f000623e439589c111f6491c6b68cea80ff243c00b8a29009f177c23c8a2e808700dc00b88c1178e00d447f80370d561ccc00b88c10cc6344a01bc06f0066005c00e890b005a243c54e803511fe010c6218de711f200dc4808d65009e10242b086b504e611846a5404f921600b44878017153a010c488803511fe2b942cc81ad0bca013c7f688a30275010e0198017003a1de470f868705ae08ba019c07f11fe00d448780430066270446e403380fe23fc01a827100de240c021890f0f1200cc4858017118235fc5368861173623f42e789050ac20e24232869b0f8501fe02180331216005c00888c100fe286c2ef822908662f1a03fc03300e9010e019804300e701cc03ac8fd1216005c39d407384e200d447f84991216005c46085df045e201c5e34043808600cc48580170a5d010e019804b121e242c00b88c10ac201842ed88fd00861f0c3b8869b08c9018600b804b121e242c0088061149e126c3b090d280c3005c3bd404b802e242c00888c10e6600d447f804b0ac20e5c689404b806a23fc399890b120a48d419d879d145d00ce00b801d005a3474487803511fe29d402581ad153a013c117871b00de11bc019404f803a34340d08d950ad2309403d8a3a809700b4487803511fe005c00e804f0812158435a8bbb21ba352c22d84c122cd00ce016801711ba243c01a88ff14ea240c47d822f1c3e19644884017803a01cc00b890300de11f4019890b005a2fe452c890f11ba23ec57286548067005c481847d00de01cc00e86ab0096243c94e807511fa01fc42b8a5f0b0e126c3b888dd1222310c04c803312021ca403085690d2a009c06a835906ce2c5c4fc884d0dba22dc81940d587be04ac2d840618096243c03a88fd003a01fc52f8771122201cc00b8903253a161c46e8099006624043948d650936208c4828c430d5611f403785991212018467388b7116a21347158877162e34ec79e4033803a1c040194099922223ec47c92470e56358203fc017120601cc025890f253a23ec037801d11fe01fc46e87d300061dc447c89110d3e1fc445d407f91fe01cc025890f253a23ec00b806f16d2240a03ac017120601cc025890f253a23ec05a847d00de0dcc20e852910c62ffc03a9131093e1f6ca0c4075802e01bc481847d083a01cc025890f253a23ec05a852920fe01d43b889110a360d9203ac0730096243c94e907f0416036446e856106e60d7400b806f120611f420e88fb016a14a443487bb10c221dc42786ab003a))))) (q (q (q (ReplayFast.packedGroup 6 0x91437586e905921a0431a82e7040a158c30580d9036e014c56a8217094a1d641218259019a0f647984245802e1a0431a82e7040a158c08282f315aa1d7c25282450ae50bce17381b700a61392173c5630d0218d430582c900a60b7e31a85630b2217d418b40bb8ac61a0431a860b00a602ec1eb83fd0f6e0f0a05dc017168e158c34086350c160e742ba85e50d560bcc14389a905ce0b7c42a882115aa2ffc45680bb12c22e343c082cf12750b7e00b894f12fe0e740298901047e10fc16f8995207616ec17342f38c6a1a043b986c485cf005c0298901087e08fc14384aa85bf1c1403d90e2859318d42ea42af9a0e317a153c7d5203a1b22151c9f911090a6e63090ee8523183406c860a851f1dfc36b86b0850f2b94487427f8f9a0c12139c2650ca5034606885f084e313dc120836e849718541ce8dbc848f27e430292b8848b182c4e783b7198a0082121ccc707d20f6c3054241951e317a11dcf3106a108be7f688a2845b1bec710886c84531c2455142259e5602920c3c1c5030d02265e2808904c2315c2cb42178c6a158c56a820b8c16369c36242058ae23e42100cc9513f907fe3d7858b24e905460a889d483e3159429540378ee600da0eccae102aa30da0dec76907b628220dbc6810ee618dc5c3824b0ed227f414886e707b633da0c6c89311222a3c53287c90e95062e0e48ca282d71ddc78387050b0503063bb80c082cb182c0a3cda70d91035e5ca80d68277138c38940a7814e178a096c773152504ae0aa8c348247083410480fd046904863258df6823f10bc3bf86f68213072456840e1885e1b1206cc15b02aa261401583b31e72204a069c797084e10b40158a4b24660b040e0923c819f072411382fe8123089c1c940898c8e2e1c1f289fc810b022413f403b8ac629c201ac26303a6085c45b88b5117a201440687bb16e607c4121916f05be05ac16e811f010a062c0db40319546224438f8aaf12d627ba001c0630ac2014c3828091006a1a1c7d982c3058e000c4e180fd1542113c1a5834321621bcc018820d1c7e06146e082a68007018c2b080351f660b1c161869b0d0e000c08491f3121a23fc46e88fb0db223e2001c00300c6014c06c80cf06b200ea067c063094226bc1ef8c4f024a2ccc196890d1546224c53688ff0133386c46e408f92c6258425a892c806b02442b0870500c643742d582a321aa043c1b48367058e0b6c04786f1006200d42b080fd1542394c106408f8e0a15842d58367011e024438282a321aa0b1c16d85610b560da40318035858e0b0c38285ab06b20e0402980d9006a2dec5f48e770077026446e88fb04c600ea04ccd31166100ee87f91f3228600ec486403585860b1c02982ad006a042487f8247121e03648f99255121a450c5518893151e377475288e6806b03644478099006a243a04cc0d907da1934487890d096a2372048c7050ac21a4434a90dd0b560b1c0878bea80c7158456a8615013243b4817849b019e03ac031863d040a391c0708091055a034c382869110922fac2d540d3a1fe25a4069409181c2158456a80cf00c6391c72986350c7e18f41a68099205e126c8768b330c2a048c3cc809081c3158456a80630c6a02641a690b90bf60482048c20512d243fc048809701a603849238f290ae5048e2b08ad500c618d404c8205019e03ac3828a0b0d22351c15190d502420bcc6794063869a15845f38ad500c64182090c0cf069a2ccc1b3818d024a16ba070c301025a0c0a031c0cf01d60d345378561013240bc24d90ed166603845f38ad50c2a191c32b8e5300c61bac38291130242048c0488259121e059448682e70255048e2b083b1019d04862b08ad50c8e018c38291130dea195c04c90ed0c2a0ab4069c4d11a3e243c6ae873480c7158456a80cf0cae0264817849b069a29bc32380eb08de43b45f38b330c2a3ef409180d306ce0e0c031906d012e04843438517121a02ac1738aa3055a3502090c46f0ac2437409086cd02760ab41c08147159e24346a082e71545051e00e879a827702ac00e85168247033c1a68b330ac22b548718a570d6e3272069cd1d21a9033e2b08099205e126c23790ed069a2ccc0708ad50c2a048c32386570c6a43fc09d80f701a2033c0698f83028e394c71841b3a0da347a0a3cde7028d04ee2b08ad5024618d432b8d050c8e0264817849b08de18541a68d7d0a2a4eb47298091079a243419088428247158404c8011031a0d3459981230a2a03dc09d87f7035b01243e5418d813243b41a6856115aa20c485c83fd0b3504ee1a68be70ac2418456a41238ac200441a68be716662b545118d7d110e001c06990610ac20264876834d15aa081409185af06d20f72091c6930de6166c2d1839481330d345f38b330ac22b543748db902461114511888721ba11740c6809908624124192906107d213ac348813a8133126c24b8561069a2ccc6dc81230dd22f9c51185b121fe11bc1ac8445086e240c04c8af7050d06366dc834d17ce2ccc0918a23110e158456a86570d6a3e0c09d4147924a24a446f89271242080448d413ba1fe1bc48248e530122379c12e88f8825704ac4798c87124904ae3848aa3114a224c1308a8f04ae3322091c34d0ebe03dc59940f1844e0a6a075c5671a9d03960788ffc81c719fc36440d7913621946df82b6813311bc00b890d1122) (q (ReplayFast.packedGroup 6 0x29da1ffc69b07fe438a227c51308b50ffe20583ff2186113a22dce1911a911463ba8060889f2e2c67084f8889304bc226896280c31c14030876a888f158438643a18df20e845bc424f824206962e288e282cf06940b34121849e04848244033887e224c01986250481111639e89a68883074ca0e443d89060a6a149c4fb05250ed639583b4886b0b6c8f8439f89b20e7a017c01b005d0a461028290834f1cb40d3433d8eee0cf2219c01b255110c625384e6800b129c00243c7894e0f1a1e1c4a7078510762538516882b4e54480440f89662402206c4cd120110262688900880f1354480440389762402035c06b120101c6038890087fb134c48043fb8a1a24021f7c4cb12010f7e264890087bb131c48043bf877e24021e0c3c112010ee61dc890087b7280c48043d9888a24021ebc733050e1ce21e5c733050e2d6a043c723010d0eee39084b4876f1ca4436402d844e00b2155c2ab00a50ed61638b7087670c5c35c43b18e4e1e921d7c77f101500a60148bf287470364833427185b6492a081d0b1020509be3918270845b1ca4116426d84da09ba047c287011d0e7e39f8a98873b1bbc33443978e464b9a1c9c48f12e90e361438d70805f0614017438b858e49421c4d0d901990e1e1f6923087070b1c673437f858e33aa0d3c43b034d0dee37e8a0086f31c141f74375906e25ca1b7c5630f790db60ed8b3686bb1e041c543518ac217ca19ec2970a790cee72985ec86731e3c4e641e1844e1e82025c687009504ee0f0813a8667120c036432f8c8210d2192c31501990c8ea1982428643007c488414b829603b218fd08d01750c761ba82a0860b28b415040dd81ba0a6a180d27100d90bfe4dc80ec85ef3a54153413389862402091c9a5026604ba081c0211cae29348c68102802f005c091408f802e023a11fc017047d0bce00b921c85cf005c4d942df802e360a16bc0171b610b3e00b83ca82c7005c0b14193802e064a164c017210d0b1e00b90fe858b005c66c4235802e08d2153c01711ad0a8600b897e8537005c49d428f802e1e7a139c0170941092e00b899c8463005c1184233802e08ca121c0171345056600b879a825f005c4d44129802e253a076c01712c102ee00b88f28153005c383406d802e2652029c0171315007e0298901015202ec036801f01da033403d85b912ed03b600b8979132a01ee2798bb4803f03b4340856900d21c1403d801701da007c76e8681040a01a42b4870500da0b4c09780a900a62c7c7c185ab02b20d9c510831d204e27e41518d3f0afa0f5c153812916ea1284381407b80f616aa00fc0ed00d21a042b4860d0e0a014c1218aab003e409c6ca42438ad23e0a0bbcdc71dd503b6029863b01da05dc3828d471a1a2aac51d417781da185409780a900da02ec029890102ee090c5a481770486317c4548245957a08f2121c017168e0a1c4d48925047e09ca11ec223180505de00b897f037a25da076c0cd017603b406680bb02ee04320dec5b912f106de4488af7190105de06680a90c2a04bc340805312021c142d5835902ee28843b784f10e121be464082872606212a0bbc6810e0a02a40668615025e01b405d8287163e05dc4a885d1131905de38482d320161cd20a1c017168d01b600b812f00da2432097c681036e1dcc31b8b8702860a640978a7682871dcc0a18637036e1a04029809d054205f40bb82c520aa15bc5a2906e828718dc3b981b70d0243c43a28e3f025f06f41ed903e80db02ec05f893300da045e2dc893480db02a405f806500a6240421f8681022e15a4082812f047a079c02980bf015224f405d8933050e24040a1806d03471744495406d8ebe1c1458f85ab0a6a2884015836700da0a8c4fc8fcb232904be05f80a9017624cc2dc893500ca1c142b4812f017e24b424380530d2e08f449e80bb12660a1c37c86811202068c30a863100d20e74255885517fe38ac546423d80a604bc05f80a9127a02ec4998117046e0a1c340890111c2076c2dc89350e0a15a4032843f02862dd449681a30c2a18bc034839d095621544108bff115a2bb439c41a3927a0904425829a828728fc1258204817f02ec05f810c825f02a448141178152240c47d88f900a6240421f80a9121e01bc05f80a90e121a043c080bb050e1be40298901022e21845f085250392431208bc84f095a2a3c17b907b047a214205fc78101521a04382875b1a220b5c28c40a9819a02ec3bf80a915260432054c117015220a448340a9822e1a043bf80bf22d6241c0298569025e02a42888ac703463bac353832307b9045e00b890d0176050a06cc017213e243205fc65f017e02ec5f080cc817f005c06c900d084e1a043bf86170ec60e2c0e486cb192218ec05f854b2092128a06cc77f0d02185c37385b50eda14e40e0830301b2394c30540d98efe1a043b685b50a1e02ec32f805301b218e43008907078649b4003811707163a3206cc1c10efe1b1a066c017121902ee05d877f0ac61a0431a860b00a61b14213831d019a460c01582c727b9033605d86810c6a0b242b1860b00a60a3c16f40bb85ce02ec16486810c6a08142b1860b01b2014c15f87811e822a242da92d50b2902ee17381b7050e02ec38485630d0218d4305839d0aea014c48087470bca1aac0668b2f1e3a224c5368a8f109e12ac4b68d2700ca0b3c22940cd802e) (ReplayFast.packedGroup 6 0x1c24551889115ee299427980b30276151c0abd06b12a504ee4a5843f16c502ce3848aa3113621944488a6509e61be44cc899112921ca40ef86751b0e02cc5ca89ef02d230da06dc1d50f55031e03c84d9063901fe03c800509b21be40058911051e01fc6b486a1024637fc0638157037d01e600284d90df2002c031807f0c8e045c1b280791bce0f2461b4079936a24a448d80db0e5213dc03c41178016191c2308d671a0a018c00289fd13f230dc09d83c902f605d4342837518763a44582407f89b2002c488828f0d4201fc1588145078e091445b407f9246175c48a400b819a0014005807f09b226d417e8b7880ff0bcc08b82f3000a136403f800b037a007c90741bd85b6306c0de83a111260ddc1a943a1963223721bbc8dd03a60e821a9c5b9123d0c4620283c285fb1c24551889b10ca24cc4bb84f317250bce00584d900fe0c540f2c7050ee607920b9caa311221c24026407f819a002c01b920f09b21c2437c8005136a2a8c4488af700162de421f82f308da0d640b98311006e0bf4551807f11210bf638282fc862300dc51542fd8d222c22179c4d9001600dc5bc85a709e627820b9c00b006e49aa059c0b304f9002e005891080f32a8c4488a6506fd002e002800b01760a6c0b988f904c60ac439584d91abe0a82005c00509b226d40b9814306e61c2455188931122299457b836500f23afc0ef91eb0016065c3a48729109e1be4877843f1c4e09c472082fc85cb0f041f8417382e624420ecc74f0e960ab433081d882e703341b284d902e6240a138c311095505ce26c8005136a1c24551889114ca3afc37c872903be065c3a48af71126213c0a1837311ba241421f8b171c4e2abc011887f02e617941f1828f0d56390433e41739cda2424394843f05fa0e9c255400b801624c20a3c4b700e241f20a1cf0f019904de2e888e28227238c2e288ec80f3310c28082e4803b23dc477837711e1002e4c182b11235001e91b8270800b425c005816f00f230dc003811305e642c41a08005003a11a2089c00b07521cfc08984d902de13840038463144a15bc09b8aeb27420e44907413780160ea439f8113000a289208dc3c30c25031637884cd0ebd002e00584d90286001c066804d0286224478e400b801613640a18365019a03640a384dc80b72ac40ef4047887e1ca475f8501055a12b402d8ab6801713640a180cd1e3a13640a188911136299443283650016240c92384f31d7e0312005c4d9112229941b28353169e118c03c84e1186e00e400381db0276011c0b98473144a0b241de811b026e002c1d143c7898e24421d1c14311361f841d143bd87220fc421283c686a70e0c48840c59bbe149a002c4d906ca107461b84e307520a3c1a980c502de1324165800501550d4e2b7907d19ee41541de814f00550c6e4a285d112ed001e0b7800715d649aa179c20d01e60bca0a3c16f09c230dc09d84ce800f136427180c502de138461b8365019a036420e926b09ca051c2338353000e0c6c26782cb000a02ac68e82f30dd6335a179c2f30419133e0ed917f05e703e4179414781b2033426c836502de13949358043002601e42348147099d13961628aa311222bdc38e84f3087e15aa26ecaa31122299426e414783b6051a26ed24706573afc4884147954a01e43798b4f186e136409d8173008e289416481370b5216940a3832a89ab198444144d3923637345e544d1888636ec3a543838a020e0a267c911058a240c9238ab1150d1336106820901de08d2265ccdb14620832264c63702260ea43a08c3703b64cec164804705e5068e0d1893287e30d041f844c7950e0d92262c7f912110eae0248b8b14de0d3c1a38021144a043c1d544c387721842260c29113bd12ee14083f91dba4ccc0158071156d12de03584b319f21052259c3c10ade182a254c56d17b50b463c6918b05a22ad4864403b8076048a253c6ef0ade105412e44a582aa474c9998403257d128e76e8569040a182c1df83c107724ccc015908f05450fe62b4869307f1127e24f860a8943182c082849f8772008224ec74b171e1492240c48107b511ee3c081c91e8232847d043f9877e182a199cddd11f10bf621f872908f61be40ef8b9507f22a6c41642f789d2236a10dc1e704360bda091c52d02460d3417e89c30dde1ebc65791228247018c091849b019a127403189910666264c5518893151e2f0224ed04f0199126e46e821d0199078e2df892280bb01740f18452825304a416b8f7889330f741f78020891b02746ce88731615122605e8d1c82131e5c084448587ba0fbc556879719421b3c99992c888f3157423c417382e606ec052447d8f2e072405e8ad11a4911e62af872483531e5c0e48f4100262c040d4813687ff2b540e485b70b1d0df609d875f197a212207bcb8b0ac21c146ce804b0d0e163c07b90d7022a438c1ff8c6f0d920df469a44778e4e29943e885e70e9507ee0e281fa85df1d141fe89fc842b018c6828461211e367423b82bd057634746548215216a30ec17786c488ef11844fc8d9d190a11844fc85610d0a09640048da088e3159c61444618aca2ef21e4c561195904fe1e4813f1b4907fe07e8aa103fe165a12bc40708c104fe09f89fd04ad11ae30e861b0f8d119627b832683c7078c41f446187fa0082103c2070412023422ece032102034222dc74507fa))) (q (q (ReplayFast.packedGroup 6 0x41f6849b1546224453288ff0876240c27b8fed18f604ea01bc0cd12220b1c04980750002011c058892d1262244c01b843b1e3a0a340ed88931bf22242023c099008e08dc1b740b180ea00041f6801d0132011c579939b058e024c2f286ab00ea0004551889114ca23fc21d890309ee04ec7f640478126007404c863700ea00040588047019a0b1c48888ff11f610ec3988903120a16e427b8c7b120e22d433f8569109e031a058c0b10199031e69c84aa81630b1c488849b0bca1aac28083ed1546224447f81831209011e06688f912220364146809300ea00041f68aa31562224c42780468127026404980b106de01d416388f91bce363407d82568127024c06640b187fa026400e8637028e27f46e283db018e02c455d815b094e4502058c9fd04b6055405840c78c6e051c4fe8257026605541e089fa8163101c010409380ea00041f68911021a024c4da8aa30df2007404c85e50d5616640589247018e063a058c099003a18dc33f8569080e1282049c10d003a026431b80750cfe15a41fc8e5f096618341dc90b11c7e101c2078403016212840ba814f0596083401580930155026604c80cc8103213c396843b095602041d38d56827713dc3948a87045a1f9c04088611126149c16c8aa2810310ec5368080813301d400083ed013102be4988afd126902664888075013201bc09d8f208133067c00e80af0c8e353419681e9136a2a8c4498a6d013107a600e86471a9a0cb45c5939b0d1502be05780cc83cb200c5368b9d007e2db2057c0af12210206427845501020cc20c1c43b0b723fb2057c8fb120a060c057819f003a1aac000823d1212121c44d8865112629b44488a650df21c9c5ca91310af2174405ac0b507e614a20cfc00111fd060e03a806e803b007403a828f0ea60c92057c0751205007600e80cc806f24b42438930803b1be403a8001003a24b44988487027601d40f4401d803a1be403a8709027624442698435170a0b6c2d384d11245007611b86f900ea0a3c488870903ca02bc394843b006e323c4da8aa316ba224c448889b109e299443281df003a3afc6e68749008236fc1db819f066100de0f280af087601d448887290e1208dc1478037030626d4551831f16ba2244020822a83070a343a24037987e0fa401b40af80ea0a3c05782ef080e1942057c075051e101c1fe89fd0e8a00de00080af0042060c000803683d324446dd87110b39079603a8709051e2444000895d12ae257c5c288b7157a2a8c0a58c8f1369076600080c2837f00fc110881c837b10eca2641b583a6065601f858080eb01d406641738cc203841754117a03623aa03ac0750f16126c000809f02e62444923889114ca045a0c7c891113a29943dd838b157223ec24d8b59031e0b7446e826311f105ce7898074829b2244532888280eb036406689110002058c03a9247022f3afc1ef4075922205cc08b830907be310c03a8373000223fc0a6890a822f0c942b1863d022e01d46a68d8d06960d0c4fe81b513f2221c112414d88761ca475a85010b7e224c448844d109e299435e8671029905ce488800107be0e0c0b1c8b7157a027a085c1950e990326064810a829b1ecc13883628277402445b412b953e3ad2057c0cd1622418c49c899b12be26240b188f10e4e11d42a8811d136a2a8c73f8893113a29b440187bb1c3600fc19a81f71916036c0f489e70ff602ba01bc28d006e3aa208bc1db051a04ac11240c78e5623e2058c643093d01e60ae82a2806f4dac04683cc80171c14510869b09250016158826303a607bc5628801035e299405886c8800303340058001006e001403181170611001626c8037126200140008b79136a24ac2488aa311222bdc0638037125600dc005800100f2175c49c40798ac21dcc3238078806f00040058037069a018c08b813b0016000401b8117029a048c03181578b7e42fa0a6c12300c605260a48992822f2f143238c37030237da01bc0371ef6001426c8001006e0c744da800b0e122a8c4488af7022e2f143238544822f045c4a6403780fe000401b84d903ca242a03fc5d711f901e66828e3c806f0004005803700f20d34031807f027718f42b182e680ff01e4000800511ba136403f870902762c620a2c70902e504ee026889080ff002c000803700f2018c26c830480f3000403f8037028a00144da800100fe04ec03c4145a01e252209dc03709222a8c4488af7022f2de4835904c80ff0004005837d00161cfc3504079800200dc26c81448003001426c86f9001601e4470893f00fe244c00081170a5a24aa08bc07909b2001449f807f1226326449889b509222a8c4488a6506ca13dc1bf40c7a0d624d203fc4d900f224c449f800511c2002c350828f0c8e045c49a807f12562b542b189371826379203fc07909b2002c350828f022e171449a40798df2002c26c800500fe01e429686e51bce05345da891a80f301fc03c836522fa001426c89b5018e224411440c789b20c7437c8a6515ee31ec059c8a7123d01fe005807f0c8e001426c89b506ca02cc56a8df70dde159c3848aa3112229942968685055a0caa02dc70900b502ce1b2807f00f2001426c89b50016031c32386f90e1213cc551889114ca2bdc059813b02ae191c39481df03b21984100413b81661c24551889114ca13cc35086f913321ca43a081d88167) (ReplayFast.packedGroup 6 0x174c4c34047805e3c4c0288d2900221ca42e988eb12b2247421d848f007e074c41e8501008e212c58b83591dc60cb422b805d107e211c40f93731012069c2ae8ded03e500be066804d012e00045d9802e809b01440264097819a002c0008b5307da237400580a10002191c0288097178a29dc14c83e50b1e39642cb40979222240c000800b0f1a028432380ad0136126c02882d320ca025c48b40a18002002c5a9800b0136002c028800101422f843828f0702d604b434382c30a32102c06540a19222240c38480a1046e126c00082d3012e23fa067c8c30b8e247a056cc6b0001028e6f388de81431c24028800105a6379c46f89170436025a039cc0500a30b1c000805110b6000405680510c8e1c2c3c681c901462b4c27f4051815a0004039833900a2244432f8b1480e702b4000878d019a01cc0508fa702d604b40c58e70814302b40008073019a07243c68ad3164629dc48282fb1e0e05ac6d4802a80e72444028c0ad0002014419c814280a303343a380ad00020b4c3848073093604fc028823716a623fc48180978a021ca475a812b1562035a028c0ad0e8e01cc24d80cd0e1204fc48291f30e52014421f8b1d10a22a9a039c00103921e3414b8227150a033c04b887d01422b0c09382d080a302b40288073120d04fe04d80ac824f00040e4878d15a629dc183409b80021e3404d40c196a60002056c02f0199028e000878d0c8e0f845d8409b88b6193c12b405180021e3433f86371e8100be000802f00a2216c6024051805e005400580510002294c19e8b79014610c406082e1015a026c14b81dd003600bc3bb8f0702d61c140e68da91b3d0306005802f00020144529863d180902b637785892349028e017800b02de3012017c00100a2002c19e8a53044e028c056802f004102b6000805100161ddc529822706760b04161802b057e0a5c14a829f01361bbc87a93f5187e33d44f88766814700041cf8a52802b23042e389068017242c02880150002216c06087090936028c46e8b791546224c53689032702002a051c05100020054060885b02d61ddc78387050146126c27887090ac208cc48186a31136219429380ad070209fa051c49b000201440b584f1002a216c38485610e0a3c1c3bb8b790df20e04126802b014604fc19d8e530606049c6278359036e2a8a09fc0010eee1c3a063c4970735013642c8904802b242c907804d093601440008b790e8e166432f8709165e240c55188931122226c5368af710ca172c00a814a809b483c24d80510002197c3848d3715462244026807e80a30144488409d8bb2230a028c90b00a2031c684809d07da2a8c4488a65263604fc18a814f04ae03fc6c6414f862a000409f85630c7a014404e83ed018e3424551889114ca1ca40a784f7150e3efc156866109820dba09fc051013a0fb40638d09154622445328183029e13ec09f4183818e014437c8de7062a000431e818304ae0ff447c818f8ac612941df843283070c5404e80c700a20fb46848aa311222994394818309ee3efc3308def16ed060e02883ed11d2255c0c0c03f08762d7204ec0c71a1201443848aa314ce02740fa8314818f0c5400080c7052e20bc03f40c7818e0144384849b15462244532809c818f0144384849b062a053c55188931122213c53285f70c7a0f2412b85630c7a1ca427b81df087e1984063415585da42aa0a7c051120504c621d8130827f1be4672413b878204ca058c49512f90276028931a81130f6417240818dd63e144fc40518002216c18a404783a6140437c8a6d100620344278c2117fa06f46c981a70abe35144f690db074a17bc6fd8248803b0874475400b8b7e256a000c1d9019a02c4005801d178a0274323801f008e23744da8b790002014428f8431154630cc4498237100623fc044890900de0202028c00b003a02c43238bc5003e1be45bc819f0876014409d8903121230d4396855703023ec4a37413b808e47cc789890280a3014448340b1808e007446e89b501622a8c4498a6d00a22de49c0800105fd02c6481819f003a002c3ba84df04c2232c02391f31cf62372028c00b003a158402880b11789014647d801d16f2011c46e89b51546224c536819f037a10ec44d88651132220437c800b0aea0144229832d0276242c48484170e5a04fc6c588510abe1e9c3d189d508d606c433385d70d66106c1fa413f803a2de4396804711ba26d4551889b10ca105c4498a6d0876114c0de889d0f7622644408877109e1d1c0e886e123e6074c0ea84af0102053c0d8866705c60b7429182ad0d6604fc30e82a4829f1eb415c90108277002c31e8d4c80a3014448140b18c8e1232028c01d0eea002c26f8e53088d002e00580510002011c46e82a101da0a6c11f8b68802b105c22986f909e643bc737801507a214ca04cc7250af607ca028c00b00020fb4000800b11fe000400e8747165e011c4da8b791546224c44d8a6d10ca0144481400b819a043400e800b062a0ebc08f883c80171dd400584508127076c11a8206808f011c06640758b8e2322023c8fb003a011c2858075003a011c285890280a3014422a4047808e23ec481807580de2ed2023c9050f160bd201bc4f708761ca44498891113629b44278a651fda21941e8845309562e54710830d1a5d0076066891111f600dc04c82c7012600742f286ab00ea)) (q (ReplayFast.packedGroup 6 0x656005874e82b300040ac412f800204ba0c5c0011279060e00088f482df00044b1416b800226920a7c001132d052e0008980828f00044d641438002254209fc00109dd04de00585f8826b000432e412d80161cd206bc00b0e6d031e00088d881830004493408981122412058ca8f0795015e02b885c814313dc06040898b7200144834087817e2242040c47f1ef1019e3cb907d0d8a1b1c2138da2808f1b04010401d892e10bc0339049030a05fc3668d1d017a29a2002c9050b9600145bc8051003a02040238c5f11522af40588aa2808f25f45bc862f0aee1c240234081800a0284043401d9216000400e800500a2174404088dd16f21be4343801f10521dfc68391f3011222a40638915085e038426b86cd038a1972063c00b100a29442bd8e328113002c128873706ba4952040c051000a23740408c050ba6021c2ff88cc810f2de400f82ae81030014602883d0cbe047a022c6870f023d02002d0631222242c00080d7000a237400e8051010e056402280530ad219fc1058615018d01163848aa3112622446ee8a65024e014c2b4867f010201142048c90808b022433f856907b2128414882050089014e005870900a5049e005923706fd045e23f892a80af015c86640f58cfe183425c86c70332072a073c5690cfe183421780e10d9203d480140d7800a2374028890b010e1c2455188931bba02d447c80cb8c2a032c68340c78e1202d655181f91125021e438801c800b241448887f500a223744498891000a37744278a8f00161cd430f8086805f00bc47e4087801638a46448a650b321be404389db087a02fa043c5990df218bc3e787b110fe1fac280800b0e962e54043867c800b0144002890b016a07244488a650df2077c3848ebf0e92240c060c00b113621944488a6511262a3c62f8615093902d64498a8f064a002c05a8734817f002c532843f0a02077c5578b9516b102d630a8d070cfe405204cc891087e14043368fec800b237400e8859131e233c0028099000226344998cb50fbe22a204cc0011312263441e8099015b317c050c8a9157a08a204cc00101322632002c001001626244c685990df2007430a8d070bca20f421f85010142019c2178933000a02b41e78a05079500160718933119e05a407381cb000a3b7448e40ad8016140421f8633045e3222050c501087e1be43848aa31fda224204dc6f907623a1c1598cb28133412460581c71146206c626408787ee017c21f84b080cf1e5c21784192091013621780c6808f021c551403794ca00bc74381de805f2bdc532847f087e3afc0ef835b032e2d6200ec325019a00744ac804d0ba2250200ec02f003a00bc026821d026d00be000800b005e013424586ab006e263447589471546224c5368a8f08960d5c39c87350bca09ec31983370f5100de017804d091604dc01b883d00ce3e9c38286870f0207248aa86cd08021d9a01bc02f009a122c09b8067006e011a033caa311262a3c03385d1079624aa033c00100cd00de005802f009a122c5518893151e04dc37c86ab0132377418d85d116c2254c48a83570e6a00dc06b409980020134033c5d112a1013624d88ff0002002c01786ab11ba01344c689771b6e121c44984b5151e112c499873906ae1cd413d85e5017e18cc4b5898e809b00bc1f680011546224c547804d16f2007c157890e809b002c017804d1546224c4018a8f14da2374033830b0136026473f409b80162a8c4498a6d151e322418581d51bae2444734838680cf0004017804d11ba24f40568aa3113621944498a6d11220dcc35586e30af200040058981135a299437c911f172a02d2026c02f11ba01341f6804780161be40338b79003e306c04d8d07194e011c04d40679546224c53688030136011c2dc897913323a0401f8e6a808f002c5518893151e32241858a6d0dc60754023404d805e0fb401788dd01422de400f87d50876030402680668183000400581d326ca249c56f8d0703d62292050c8dd1546224c5368a8f10060284060830b01d2026636f8555013103a60058e7e81af1854065c67f09450306050802f11ba02b6000800b135a2a8c4488a6511261be488f91ab08922e5471388510d7a0c4c4eb40998aa615e404c40a180162a8c4498a8f14da237437181d500a20c2c64480479bae114a017c0cd005e011c12a409780d632440a3402f920a025c023800b0186026c10e87f50872224c5368a8f03ca386c714802e813700045404097808e045a039d0a711f50136005843b1022247449085510099019e000800b131a4394493821d0369011e06688ff120a2374033849b0186014401f807300162a8c4498a8f191229b447d9131008d01ce061849b1546224c5368ea30f2e19fc2b484b90931019e06180510016126c029caa3026a224a028c001121d011e13a81be805f0e4c0ea8dd680170a1c000c2c7000200bc42d8073005e1e2c028804700160a9c02980c100cd002e023800116a6002a023c04700e5019e2e78242808f00040178ad7008d01762a18302808f014402382a7017603b402982df043200bc78988f900a20a9c125843901d2074c9b985e0808f026c01780510002011c03385d300ba236a033c051008e00bc000898f00bb197c5f0404d891e0652023c729005e01446948047119e234c45f88c90aa210ec247803f0b023c4c0334047808e) (ReplayFast.packedGroup 6 0x3040b4814f132223444ad843912d611d475a88931122226c5368a8f10ee299412d87e1044231b44f687c7003200c43f68e87104e02dc6598191026e00344a4413786e6386c524833f0aba04da0b4c28d000e00d406080a1006a0a3400380c102c20a3400380350282030403380c306e608dc16980750aea072c5368877007e171c551889114ca01d40c492910426234c2828cb308ae155c15b8a49032204da0a0c63507ba063c24c40c18212423c02fc3ef0cae121201ac911019a019c01a8099022645e402f403580ce001c355816902da060c0c5816f0182081475a8263006a224c2218bcb100620340a0416da4aa07a447288ed11c2237c7f182b108ea3ad411281ef1122227453287bb056a05b401841e983d207ae6ee81ca83d3244c48b81d19d6a2af48534169851a05a40c1814f049603040e881970aae4dcc41f822e83a31e5c31a8b35038e12620b4c1cb14da2a3c19988e511da237c7f18eb508ea09d44488a65056a00c40b484988397224c04f41b19bba2a9a050c5c70b8a231a04cc0eb029d023e551830108fe0be202fc05f1545019e438800680bf224c6ee9312808318d403340079886033448180a1000e1aac04781b1008208f40a3404189ee02640c1818b02de36dc2438adf1126224444d8041109e299443281e918f6074402f87e7076d02662cc809883630284003828d00c606c40a388f7127e254c248824283630144003808f0b321aac04cc7091546224c04c8240811f01441468007011e052c050870911ba24241dd88fa811f02840e583ed011e051c0d888f6811f072c050808e80e72a8c55e807283970a340038d050ac21024187418d8a92224a01bc037015f097c09640a392ae0fb40c040a19206014414680070142052c05183ed1546224c54780af12ca23dc4d08b2f16ba0f5c096862503d605c423c81ca815f0fb455180af07da2a8c0c6829312b906365bf818c8147028414680070e122a8c4498a8f0146094462f86150429097644d88651122299455e84f7033e09340e88b59031a0c9a128c28f0429028e14680070142052c6f38709154645b40518921246e06320a5c7c5110e2bba050c0a102962442050c1c9051a001c2b08d05061e1c244888aa301421022123c24d056d08f647b87430363090c49f41618b8e031a0aac07512b5001e0668007051a15d40aa899912ca051c4c188f70e862bfc6db82431252224c44d893f14da2a3c225886504a20f5c0b88261095e05844d08b2f1d4d058635585e50c660f4c1ea852508a613c421b843b019d023e1f6808f05262a8a047c08f11c90556481800702970fb4551813b852623fa067c09702660f041df89f926ed02be14988e4800f001c066405b81520582003c00705ee016c0038de7051a033c3848aa3112207c45328709027602bc0aa825d11da0eec4c8413b82b204ec3af8ac1047904ee10b8661033e06dc27884f7055a103404b8f290276091a02dc00705ee1c24551889114ca0b4c0038de7051a06c4141814b00b60552141c0071bce07c414682d30e122a8c0d8889114ca016c141901916190a0e3848aa311220a0c88e818d13210a0e532825d8b8e2bf4469405b8c6a016c206818f043b102401041f18c5a25e20d8c89114ca48dc48f8195049a06c415b41658b8e230202dc4f70c6a158c543819f047a0ab43308105052204040f88d0113f20a1412c4007851a016c0ac800711ee060c4748b0d0cc2085c80c40078e122a8c4498a8f00b6001c0a383cb127d001e028870915462244532889300b605641468ddd000e02a40b080af077624220b0c63504ba11844fc4007840e001c330821682ab053c10e8c5b032d02be057893680b70a340e4805b11ee060c4748b0d0cc240642b1863515aa059202dc28d00b6051c0a7821d0e122a8c4488a6518b6065c2b1863515aa03ae2e2814280b70724146828301d602a43848aa302c20d3c1a389f904ba24440aa805b051d097631a8af508e21d7a0b0c70915462244075828d0506072418b891100b62fbc1568295073a1594206815593f2423c0e4847117620a5c20a825d210209649cc815502c10a5e0508902852b0b145518893151e0a342c781b38c2a04b2075c911051a0a0c3848aa3112229941a6831701d6072402d82950dde15941d9841501f616240d984c5033e0ab433082590d9210ac847405b8e122a8c050836b00b50a5656a828f8812195a141c70915460ccc449405d8f2e41240e3828300b90a3604480cc8017002c571410b8016042a000c00108910a1e0058f70831b002c0c64035801600d213fc00b06f5023e000808e84f7002c1ab427580164c82138c00b0cf5096e00586bc84af002c497425580163fe2128c001071909360058b94849700048d5424980022c4a122c00b1c21090e00584b4847f00046e0423d801640ca119c0010bf908be00093ee845b002c7f0422b80024b5a112c00b264d08860058c88843b000488f421b8002459210cc0012485082e0009216840f00048fc42058002479a100c00b215907e60058f7683ef002c55741f5801614820f9c00b1c1507be00588a483d3002c19841e5800239120ecc00b15f50506005814083a3002c6df41cd80161f620e5c00b10a106fe005837e837b002c61e41b7801628da0dac00b159906c60058adc833f002c3a54199801612aa0cbc001133d)))) (q (q (ReplayFast.packedGroup 6 0x15843bf86870e0a01841c0876680071a1c3bf811f085e000c0ce876c8047000446e8b79004610fc34c88fe8047008c003c0070e122a8c4498a8f00a20a1c47d401b8cae325c0104007819a014400380010cbe00540178007000223745bc828d06ba006c8bc902516864c4a017c00700470a34090922880370afc358847d0dd637a423d400780a21aac146857500022de400f88dd0046001c21f870915461a640068956800f0144384800111ba007c5bc80070faa006a003c28d00022de446e802f000e00cc01b8615015900de15f8781003e0ffc23d84710dde029c5064033814223442ee8948805f000400f814480471c244bd84f3087e2a8c4498abd151e213c12081bd072e06641e7863280372a8c4498ddd12362484006c4f30065001e3848aa3112622446ee8af70166246a000cc43122203340008237000e003402880c30036090c46e401b819a030c21f8aa30a02224453281f7048e3afa000c0070002166400686ab0186006c01780228037006c097402f818647cc21f8aa31126224428080bf151e11dc60580508047051c02b88f6803723e405d881101d9001e14680010ac2166400680070d56341403180470036008c017807d0cae291c010822b006e11840ba802513f2029201bcd1d00c634142b08657148e00842308fc102f60ca44fc8c3b084e2c14342402f9222033416b8f1d11262244547805111fa00dc017401b808e0a340008063001a006c0a5924705ae0104488401b808e491c146800100c634142b0800d061e006c16b80130462244406480e502be1f14020c5010081011e066828d000e0034000806305ae2a8c4488a6509aa1e5c68284db0cae011a020c05b1122010202dca65098a2442020caa30199008e1468001000e34142b084db061d00667ce83d68003033401180010132044c02082d70031010649a85c512550006011800d000e0a342ba8373024210fc00088f7030623b447088e50a0225ac09584750d16113415980aa800304840008147127e05a44b24001824210fc020814f031608cc0b7850102560764000807105660d7c2cf87d701b603a2020c1210082048409b401980322a8a020c0dd030224b201fc3d504ee18ca011c91100460034003828d0082060c47685c511c601b401f404180460034003828d0082016c23e808f1126224457b805d016202042a4894080bb0264146847d011e224c547822111221aac05e82bd0c6a017202dc00d0082016c03a40b18a92256a02dc00d008202640118007051a016c14682d70d562a8c4498891151e088405880bd8142252401b89908163158c83e8077820a412202dc05b09b6042432b802101f606a203accf11546224c5368eb711fd0106020805080e33ad4533819e8083001c14681210046003401f804100db001c15e828d08fa02f43cb806d1d6a224c5478ea51816098430a830301c2071c03b8c59054604041a1859680db048403a40418216256a01fc04102420dcc3cb88ff1d6a224c4488a8f14ca302c30a817303bd008e01188f9025e02ec6ee884b00da24440068007025223e409780bb04d6074c14681211d1e03b2011c007051a00fc0118999028e17144a981210325008e011814f01d6008c0c188f9007e062c13181d3000e0a340908e7b02dd008e47c803f001a001c92a802311da23840d282b1051a10bc752925b115e198480c87bb0c6a3b2c16e402391f200fc00680070362377445a80230162045a011c1b1051a0484011403f800e0a3401f8999028e23dc494853b04d613b40909452807f0034003803f030623b446f807111ca10ec23a896b1d6a04ac0ec889304da4dfa038c8ed049e0a3201fc007001a0a34060807103d6053c075807103d6053c01f863516720582038c1210132048403840c18182245c085c18d1d6903061468121262502c61588ebe815707641af81508047123c011407185ae06c201fc0c3007e051c02bc9291022259201fc0c3087e015c0e981b1029e05bc10d81970a0200fc2ab82010882073412a836104d2099c42a81a71ab5015e98e8b068047377440c81d3125a0ac402b400d819a0a340068561000e008c05883fb00e20304055813310e2480c24c40c180e20fec013828d00ce10bc03180c31546224c5368a8f07ba0fbc24c822f07ae195c13089c907b604cc060801101ce20c41e240c1838a03ec0718c190b2d02c668e83ef0932195c05880c1005502ae37483db07b22d2c05540c982223f92055c481015503060dd86c70a821b22058c561084e0ca424c40ab8ac21ba4519406780ce02f41fd82bd00e202aa033c7971a3a0fbc32b86c50d8e10b4556402391ba003402880230666072a01ad1791545008e146806306660b5c553400d819a00d40338007051a00344b2814711ee008c0b4893e8047266406084bc801b237401a823700ce00340588023029e24d40e8895a8047042c0c5816f049608cc0cb8eb503b2155c44c889101d221bc53281d504e2390401185c710a61fbc064410b8282042c00c8eb48217037449b843912d63ad42ab867303b2224c44c889101d22a3c4378a6503aa0884636810b264905a623a824281630a340068067016205bc75a889314da08cc14686350ac63d2c10540b1828202c475a4141925a04de00c809e8163224c53689d31c3500660588892801b00d403380070a3e0a342ba82d30282) (q (ReplayFast.packedGroup 6 0x3c01a8893151e012c3229408809700ec01280710006003c8bc8aa311262244547809f00c2012a018c43900610206001803b09162a8c4498a8f03660004012800300e2003c034cb8b089d012e04e892280770004001802500e2003c4f2844e8053470c03486910c1a06840bb4025800201c4001800f013e012c73a80290132009430a80910169009e4a085dd11910096000800f000601c40258e75005200ec04f80810ac2163c5658027004a459c08a91790b5e2a8c330814c813337cc46d403b8002000c025848b001e01c473a80290075012e00780710122023c5518893151e026430a8c5e8053000404f85610e0a1e04014804a81430ab40ca8910813f00042b080f080530454012802901a629fa04cc0011a0a292c03f802100920774000846121621d7c03f8d05035a0082048c2cf0001023e682807f043902160008095008901c60018f0e80cb003c2cc86f9017d013e4b2825d12ad000e0078003009e01c40318065011e021435181cf1125023e000870516f21584348832f192a43742d58aab06d20d9c08d408984920e22042c001009e003c0388b8b0c2a0b3c037407180060c52036c3ed008d013e000804f001e000c0328091059e0de455184131125013e001804f01863c2c023404f8006301400780650cbe003c0a280010e0a15a434885ab09520d9c027406580ca000c0078063062901960618003154622444498a8f11f201864888a650df2242c13f875080af03e4081402f80020f6c0778d7a8007003c017842f00ae018400f86870efe000c07086cd02fe2d02030c05700ca1854030807080cb003c032806100ae00bc07380c31546224c042806d00e73534196843f00e5021602b800f00c2030c032802f01ce01d4040c49900ff00042b08ce080eb341c02340739546224c5368a8f08a649748cc891680cb019430a806100ae01c6061806f849207ba032c00100c2015c0078b8b00ca030c551889300db2a3c8ee406580c200bc217800f0d56166437c85e50642038c0e280c31546224405f849880c3000402b802f085e003c0318497072242c4030806500da004411a804d06924dc409a406d8002003c017805700c201940318d07085e125c1c890b1002208d40268c6706a201b436485a30de6117c0628261090607ba036c001085e125c1c890b1209205f40bd82c880cb136c64880e680c30004007802f085e125c1c890b110e2416c4418661209203e40e286c902f232bc552886714490176000842f092e0e44858805d144a4124a248caf01c5017600085692162043c07780df02a6412202dc25b04ad015e017800f0cbe003c0178797003a030c551889311222a3c5328057036600042b08ce10f2e038433088830931015e007802f0f2e00740618aa311262a3c02b827a80b3000480b84892695015e3cb867f03660382017c001001e00bc00f8709008e185407b8d06808f2a8c020ca91025900be007802f008e1c245518893112229b45478a65025a18540208d4d065a444403781be80831c245518893151e04b430a889114ca010444e87bb248e056400791dd0cfe1b1c19081af037e34640324047805e491c00786f900c61c24551889311222a3c5328041008e341c06b8f67185a24fc03287f8808f00bc3848aa3112229949238321036a240a020c127125100be01783ed00772a8c488813b120500be000800f00c61c2455186f91122299447c8893151e2444482806f269a0ed49ab8e0f049a27bc33a890901062162007d13b00a248a4017800f007604340908b7901862a8c4498a8f11f6404c47c403b801e1c2447d8aa311262a3c208402f80a2015c2228057008200ec086805b123e264c02385031546055c0dc802f00b1016e00080570076043415481e304ca16fc65f83230031015e48889070076491c020810d11f623e4132805b00ae228c752405b80022bcc0b240418082241a02cc48f12b501068278911120e00ec923804100b2015c448809e80b302a4020803b021a016433081630715016600086350ac612cc85886f304a60f6a02bca6525bd0106438891100760104023c6f9123e24d4922897904ca07d47f74041821a00ec0ac86f90e122a8c4488a65040e19843398217086900ee007913a806f09840f74023883e000200acda10001003e000810d027a0052006c00508c9002e0028ea5010a3a8a003c00101f24122002c1e70003033446e8051000226d40038005001624440e5842316f1002e00280c3000226d40394005800a00044da808900c601fc0054007800223ea002c0370199000606680510936000418c800a80032374005807f006e0004002800b023a147c169837300c6030c551889311362a3c3f081f311fe00ec12282210fda003c05b80588003014401b804116f2237424d80050aea00041628aa3001a001c4814001893600145bc800100c60fb4551889311362a3c4278ddd10ca242c01180a2800f2a8c4498a8f03e62de4110889b10ca37744278006801b00044498a8f0442226c432870912fa25342d3839718be361c0068632804708840114041893600dc48187091546001402080630016226c432806f173223f2020c13b122100de01b8906807707cc122822113d900de2df800a805f125c01d402383e6001e0038c5e8017000448540078c561f1c3f2800b1aaa09f2000c49b019a000414680070046) (ReplayFast.packedGroup 6 0x315401080e700f20024015809f05d200d2006c10d001a02a402481b9024603fa024c00d021a000c05f8033199e04840f8801500f603f200ac04901be195c00a40a981820432006c10d00060b4c05580ff006604840f8870901523424006822881772a8c4498a8f14da000c2f280b31a923a9460580bb07aa15fc52240af80e6022418192a5038e3194068809d00923402021c003015601cc03180891a0a01fc0108049042a03a404e858d0ebe11a426d804280cf019c001409b800602ac684403f813600fc4ae409b813602ba022c04512590306001808901b6020c0248016804b022401285610f8a18d433f81a1062e03cc30585af192a273c188403f9d4a302c01f8d48817f015c07b82390cae012405a400587aa0012006cabd0df2003448840a9815203ec06f80fc817710ec1c9401d85660072059c499010a022404b86d30931024e00f8003012a02ec1ec80730126033c204840f0599028e00181b301e501de2b4867f00ed02862b4800301ea08d40594095800602ec0504071813e1bfc999402d800601cc04480c103920254038802d26661e5c051825881270f640448073015203ec0788f93012502ce31c80be814302242068097016203247c980b280f301cc07182bd00f100be001805500e61be40178097019e027c27880a082030aec0ad80ea8147022c05140bb800602ec206821c81ff055c0a440fd881a102405a8061004103ee04483d90de5024e2b884a68003024c00040f988ba000207bc1ff000103ce25d800081e3132c00040ef95e60002016c02d0001005e00b800081db2a9400040eb8b920002074c1dd0001039e357800081cb28e400040e386da0002070c32f0001037e3d7800081bb2a2400040db89ea000206aca250001034e73a80008193380c0004095812a0002062cb8b0001030609c8000817f08ec00040bd8f7e000205dd33b000102e696c8000816f4a6c00040b5a2fe0002059c2c900010016002907681633cc400040ad9e660002055cc530001029e55b8000814b2ba400040a38fba0002024c0490001027e4ef8000813b0834000408f84120002044c1db00010216144800081070a2c000407385020002037c2030001018607f800080b703cc000405781fa000202ac2270001012e532805b1211011614989308053000404b802880270004001809700520004001809703b60f6c0098e0321022adc55d81330c0e18241e0860101021282014c15d1b8a15c479886390985004e000800304c23cc421580030df2025c31c83b90d8a04cc33084f11119000e00180d900260182011ca9107ad004e0008013013e04f489d4013920a0bd40098023120a197c1ae82f080470004482801316f2014401188ff07da172c485801f0f02072413d88a90b722ffc4838ea3008a1a1c01c81e518f20782011c0010006008c06a813d197e241a011c013021a021418a401380260364001401380063424011809f00260c92011c013241e06e4000882f14960d2c1f480228027000c06c80031a12000402581c900521e5c02b8013053a1b3436783e900a9015e000805916720fa452540298096027c787804b013e000c10886f906e62444028890300e609cc014867f00ad00a6001890300a223fc48287090d561be4683827b115222b45ff886511f224242a880290459015e00081c91a7e292c041805706ce36542d781251641015e00081c91a7e292c2b4806f013e015c2d58d0d070a0494364820f1cae324202bc0011496015c59040838002072469f8a4b0ad2027c53c80c91ff61bfc555802b004202e4542808306ce18341aa8a7c81070e6435f85368103283c0004073800201bc0e4809f012a020c6838073149604e43c1821f005a1bac1b381c306821aec2d8839502ce04940c38cd3041d01ce21586c90cc209bc20640718d121084364406f8002043c0fe4069868a3532025c00300960362032c8c5119a0b54464404b8096018668480028097012c00040558002292c9ac934b231606ac1c7404b827a043201ac4250d061b22014c6e303ae180c2bc845300aa0cd441c8764804b00041138d0a8007000c028401d8cee06da007c7970039000e0008071001e012c001802509f9000e0008061001e00d40388561000618545c5802880c3003c0388035006e000401a8b7900e201940074037800218545c580f70efe066a01ac003006e00d44498a8f025a0004038800f0c2a2e2c001803700c200d444e87bb004a01a2030c037000645e45518893151e04b4007800300e200dc0309179004a18540394061800600dc012806122f201ba030c00100e2000c007807f004a158430a8b8b093200ee0ac8e4d07d500de01280710006003c01d8037089e00045c58a6f047e0f9c1a38013004242c41d58185002d00de00180610076003c038844f000229bc07e84f5068e0b3c024803680d3491c04440618002000c01d807100c2003a032c04b18bd00ee00780711a0a01fc010807d00761aac0348aa311262244532891100ca220c7438a8f015d01a626d870880770004038800f0076012e4548abd059e2a8a01dc069009600ec01280710006003c37c821927e20244551889114ca175c74140698002003c038803b0006018630a8068809701c402584091c8d00de85880370419012e000800f00e200ec00180688077003c0478070804b020401d80250006))) (q (q (ReplayFast.packedGroup 5 0x224052808f011a03e2005c893151e028c00440078016003400381a30036088c16b8074800f003400580090006022406c801700ea11bc384842f0722008c8248007013a03b406a810f2501008e00184d70161005e0058321002e225447d401b85ae002c35580090b321be42f283210033021c78e401780120174481400d8016025406c807510e21c22005c02d0013000c0868009029e16fc2e385c502d6031c0a180bf003205ba004c0030012002c07f801f001a005c01c800100363c7200bc00b001a000c07f8d090066043404480150242005c114801b84c2008a006c00901fe007c0198003021a022403980dd057e1e04075800d011a027407480b701a230e40e09233189a1702006c0030242022c057400b80122de40868003011202ac02b800b00360bfc25f843b201222a475280d904c2003200dc1b9021a000c05580a90245002e0048b79001610ec08680030156036405f80c30112018200cc00916f210ec08680030156036405f80c300ae022400d800d88520272005c003021a02fc47f400980a244ec004800d021a15d4355800b137a00cc6678029006a0bdc01c8aa30032224c448827914da2a3c532803e8073123c0aa40358006158c0708635181e31540588021046a039a014c009001600340aa8033137a043400180890052012402f80c31546224c5368a8f007204b404e80e90c2a03e401a841480bf000c1ee80b08093000c0aa8033021a02240f883ed1b6e224c5368a8f07ae04b41308615006a012401cc003011200e4046845901f20cb40724029800602242b180e10c6a025c0148c0f18aa0f6c040802080170024006810d00060224005805f19e2041c21d80d900c33c745ae889300722a3c5f6801680bf002c08680570012000c044801b01b2027401c805f0876123c5ae405f821a002406c800b01de00344b29171160d002e08680570006002c02f83dd016202d478a80e480bf0434006800b000603bc02b8009011210bc00d809d011a42040538e9109321aa40fd401b80060214041801a801700341f6810d00ae002400180891e3a224c5368a8f11fe0f5c130809d06e20392004c00d021a000c05580ff0012002c06181550876026c169823715462d74449803d14da2a3c6a483d700570014096400b800601cc02f4009821a003400480030156055401980ff01360b4c11b83ed1546224c5368a8f07ae04b40b88615006a00ac6a483d5001500ae0018073011200ac024c0e9013a105403080b88057000c0398089011a00ac07c80a4806b159462a402b8006022401c806f08b20cb41d94009821a000c055803301fe01cc2b1810101c2046431a8c0f017a) (ReplayFast.packedGroup 4 0x2c00380090006009401a400d8016001c00480030112018c2278d05002a02c404780430469002e00380090006301400587d51052007c4de80528017001c00680c30016342403a400d800e20f460280110012000c044800d046a003c24b842f009a0e441a480b1015a023c06a805b2091003e003800d137a002c029400d8016001c41e8c050012003c68480528017001c488852f180a003406183ad001626f405d8aa300ca226c02285d310ca4424155400b800e00341d680c3180a244429782d31a1202ec5518017001500360038c050012244429780030126342403b8709002e0b4c0ac80a0800f00240018007012202ac0628f1d0c2a0102003c3250006001c0558009018a185404880411e39001e0018009000e1f5400f80d91052014a003c007001a004c06180d900e9004e009800d000e0c842f286ab0df200242cc80c30031004e0098d07001a001c06180d91e3a07bc4498891151e23fc47d827700962442009c00d00060c840598f0f02b2004a006cf0f0006002400388ff00e60b4c06180890df20164006801b04f6228c48881311205006e21d86ab0006022411b86f90642005c481813109ee20fc451885f0a4e0f447518ea503da302a00bc0090b321be4551825d12050036001800900aa001c065812d11462994017800300e6)) (q (ReplayFast.packedGroup 3 0x2a3c007807f0ac206cc01d4005801e004c0038d090012002c0488003046e0b4c3ea80991546224c5368a8f0022019c21d8ea31816114c752803d0009004e0068007004d0046001800b001200943ea807305a6003400780d300fe004c05c806b082a195c034813e801f0044007800b0012158460780030162003400380008023002c004807f0ac2303c010807d05a60044006843f000e3424004800b0122000c11b8aa3112629b454788ff08a600ac7524013800e3424355800d0012002c04885990df2011c55186151126013c6a68a6d1b110046005800900fe15846078021001a001c008800300ce01ac1398070801f) (ReplayFast.packedGroup 2 0x19a014400383191216003400580070012000c6848001105200dc0364001801e001c04c8d09002600240058091000a1aac00880bb154622445328893151e0034001800111f6098448481f901ae007431380308023001c6848009001602440028aa31126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439461 : (runProg 6 (evenMask 217) (s2439461,get4 s2439461 0) p2439461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h52 h58 h64 h91 h110 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2439461 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3563,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1307,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u6 Z638 6),Z3829,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1508,(R u43 (R u12 Z2232 12) 43),Z2834⟩,⟨⟨(R Z892 u66 66),(R (R Z4068 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1636,(R u43 Z2394 43),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,(R u52 Z2557 52),Z3299⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3623,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1393,Z2040,Z2759⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,(R (R Z2272 u76 76) u107 107),Z2854⟩,⟨⟨Z978,Z4085,Z978,Z978⟩,(R u65 Z1676 65),Z2442,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z1148 71),Z4161,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1858,Z2620,Z3316⟩⟩,⟨⟨⟨Z440,Z3708,Z440,Z440⟩,Z1442,(R u57 (R u43 Z2078 43) 57),Z2786⟩,⟨⟨(R (R Z786 u72 72) u76 76),(R (R Z4033 u27 27) u91 91),(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1569,Z2320,Z2900⟩,⟨⟨Z1009,Z4102,Z1009,Z1009⟩,Z1721,(R u110 Z2475 110),(R u110 Z3200 110)⟩,⟨Z1198,Z1895,(R u52 Z2653 52),Z3352⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3759,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1481,(R u110 Z2154 110),Z2806⟩,⟨⟨Z845,Z4050,Z845,Z845⟩,(R Z1612 u64 64),(R u110 Z2372 110),(R u57 Z2927 57)⟩,⟨⟨(R Z1053 u69 69),Z4120,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1763 43),(R u121 Z2516 121),Z3255⟩,⟨(R u121 Z1260 121),(R u110 (R u70 Z1946 70) 110),(R u52 Z2672 52),Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3570,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1318 u122 122),(R u71 Z2000 71),Z2745⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,(R u12 Z2236 12),Z2838⟩,⟨⟨(R Z897 u66 66),(R (R Z4072 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1640,Z2410,Z3052⟩,⟨⟨Z1110,Z4149,Z1110,Z1110⟩,Z1836,Z2574,Z3303⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1414,Z2048,Z2764⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2287,Z2858⟩,⟨⟨Z983,Z4089,Z983,Z983⟩,(R u65 Z1685 65),(R Z2460 u64 64),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2640,Z3320⟩⟩,⟨⟨⟨Z466,Z3716,Z466,Z466⟩,Z1454,(R u121 Z2100 121),Z2791⟩,⟨⟨(R u1 Z806 1),Z4037,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1581 u91 91),(R u110 Z2358 110),(R Z2908 u116 116)⟩,⟨⟨(R Z1027 u5 5),Z4107,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2481,Z3231⟩,⟨Z1207,Z1905,(R u52 Z2657 52),Z3373⟩⟩,⟨⟨⟨Z612,Z3764,Z612,Z612⟩,Z1487,(R Z2167 u122 122),Z2811⟩,⟨⟨Z860,Z4055,Z860,Z860⟩,Z1618,(R u110 Z2378 110),(R u121 Z2937 121)⟩,⟨⟨Z1057,Z4133,Z1057,Z1057⟩,Z1778,(R u121 Z2525 121),(R Z3259 u125 125)⟩,⟨Z1274,(R u110 (R u70 Z1951 70) 110),Z2703,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3602,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1375,Z2005,(R Z2751 u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3858,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1517,Z2240,Z2843⟩,⟨⟨Z931,(R (R Z4076 u27 27) u91 91),Z931,Z931⟩,(R u1 Z1653 1),Z2418,Z3088⟩,⟨⟨(R u7 Z1124 7),Z4153,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1846 u116 116),(R (R Z2589 u116 116) u122 122),Z3307⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3661,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1424 u76 76) u91 91),(R Z2059 u72 72),Z2771⟩,⟨⟨(R u12 Z752 12),Z3880,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1538,Z2302,(R u52 Z2878 52)⟩,⟨⟨Z994,Z4094,Z994,Z994⟩,Z1698,Z2466,(R u57 Z3124 57)⟩,⟨Z1172,Z1880,(R Z2644 u116 116),Z3327⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3733,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1466,Z2117,Z2796⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1586 u91 91),(R u110 Z2362 110),(R u57 Z2919 57)⟩,⟨⟨Z1035,Z4111,Z1035,Z1035⟩,(R Z1741 u66 66),(R u57 Z2493 57),(R Z3235 u64 64)⟩,⟨Z1216,(R u6 Z1918 6),(R u52 Z2661 52),Z3380⟩⟩,⟨⟨⟨Z622,Z3793,Z622,Z622⟩,Z1492,(R u43 Z2224 43),Z2815⟩,⟨⟨Z875,Z4059,Z875,Z875⟩,Z1624,Z2382,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z1077 6),Z4137,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1798 u67 67) u107 107),(R u121 Z2532 121),Z3291⟩,⟨(R Z1292 u58 58),(R u7 Z1967 7),Z2721,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3615,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u12 Z1389 12),Z2022,Z2755⟩,⟨⟨(R u70 Z676 70),Z3862,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,Z2261,Z2847⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4081,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1661,(R Z2430 u107 107),(R Z3101 u122 122)⟩,⟨⟨(R u71 Z1139 71),Z4157,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1850 u116 116),Z2594,Z3311⟩⟩,⟨⟨⟨Z421,Z3689,Z421,Z421⟩,Z1429,(R u57 (R u43 Z2067 43) 57),Z2782⟩,⟨⟨Z768,Z3884,Z768,Z768⟩,(R (R Z1560 u15 15) u27 27),(R u110 Z2309 110),Z2889⟩,⟨⟨(R Z1001 u116 116),Z4098,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1707,Z2471,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨Z1191,Z1886,(R u52 Z2649 52),Z3337⟩⟩,⟨⟨⟨(R u12 Z553 12),Z3752,(R u12 Z553 12),(R u12 Z553 12)⟩,(R Z1477 u125 125),(R (R Z2143 u46 46) u58 58),Z2802⟩,⟨⟨(R u65 Z832 65),Z4046,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1593,(R u110 Z2367 110),(R u57 Z2923 57)⟩,⟨⟨Z1043,Z4116,Z1043,Z1043⟩,Z1746,(R u57 Z2502 57),Z3244⟩,⟨(R (R Z1237 u9 9) u27 27),(R u70 Z1938 70),(R u52 Z2665 52),Z3386⟩⟩,⟨⟨⟨(R Z630 u69 69),Z3806,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1497,(R u43 Z2228 43),Z2823⟩,⟨⟨Z882,(R (R Z4063 u27 27) u91 91),Z882,Z882⟩,Z1632,(R u43 Z2387 43),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u70 Z1093 70),Z4141,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1802 52),(R u52 Z2544 52),Z3295⟩,⟨Z1297,(R u7 Z1977 7),Z2726,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1309,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u6 Z641 6),Z3830,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1509,(R u43 (R u12 Z2233 12) 43),Z2835⟩,⟨⟨(R Z894 u66 66),(R (R Z4069 u27 27) u91 91),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1637,Z2396,(R u121 Z3027 121)⟩,⟨⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2560,Z3300⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3632,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u12 Z1394 12),Z2042,Z2760⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,(R (R Z2273 u76 76) u107 107),Z2855⟩,⟨⟨Z979,Z4086,Z979,Z979⟩,(R u65 Z1679 65),Z2444,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z1150 71),Z4162,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,Z2637,Z3317⟩⟩,⟨⟨⟨Z453,Z3710,Z453,Z453⟩,Z1450,(R u57 Z2081 57),Z2787⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4034,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1570,(R Z2328 u125 125),Z2901⟩,⟨⟨Z1019,Z4104,Z1019,Z1019⟩,Z1722,(R u110 Z2476 110),(R u110 Z3204 110)⟩,⟨Z1200,(R Z1900 u69 69),(R u52 Z2654 52),Z3353⟩⟩,⟨⟨⟨Z607,Z3760,Z607,Z607⟩,Z1482,(R u110 Z2156 110),Z2807⟩,⟨⟨Z847,Z4051,Z847,Z847⟩,(R Z1613 u64 64),(R u110 Z2374 110),(R u57 Z2928 57)⟩,⟨⟨(R Z1054 u69 69),Z4121,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1769 u3 3),(R u121 Z2519 121),Z3256⟩,⟨(R u121 Z1261 121),(R u70 Z1947 70),(R u52 Z2673 52),Z3439⟩⟩⟩,⟨⟨⟨⟨Z141,Z3589,Z141,Z141⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3840,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,Z2237,Z2839⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4073 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1644 1),Z2411,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u7 Z1113 7),Z4150,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1838,Z2577,Z3304⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3644,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1416,Z2049,Z2767⟩,⟨⟨(R Z735 u75 75),Z3877,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1533,(R Z2297 u46 46),Z2859⟩,⟨⟨Z985,Z4090,Z985,Z985⟩,Z1687,(R (R Z2461 u46 46) u64 64),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),(R Z2641 u116 116),Z3321⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3718,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1456,(R u121 Z2107 121),Z2792⟩,⟨⟨(R u1 Z809 1),Z4039,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1582 u91 91),(R u110 Z2359 110),Z2909⟩,⟨⟨Z1031,Z4108,Z1031,Z1031⟩,Z1731,Z2486,(R Z3232 u64 64)⟩,⟨(R Z1210 u72 72),(R u6 Z1909 6),(R u52 Z2658 52),Z3375⟩⟩,⟨⟨⟨Z616,Z3778,Z616,Z616⟩,Z1488,(R u43 Z2171 43),Z2812⟩,⟨⟨Z863,Z4056,Z863,Z863⟩,Z1619,(R u110 Z2379 110),(R u121 Z2938 121)⟩,⟨⟨(R u6 Z1069 6),Z4134,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R u121 Z2528 121),(R Z3260 u125 125)⟩,⟨Z1275,Z1958,Z2706,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3610,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1386,Z2011,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3859,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,(R u12 Z2241 12),Z2844⟩,⟨⟨Z937,Z4077,Z937,Z937⟩,(R u1 Z1656 1),Z2422,Z3097⟩,⟨⟨(R u7 Z1126 7),Z4154,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1847,(R (R Z2591 u116 116) u122 122),Z3308⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3663,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1425 u76 76) u91 91),(R Z2061 u72 72),Z2776⟩,⟨⟨Z755,Z3881,Z755,Z755⟩,Z1543,(R u110 Z2304 110),(R Z2883 u64 64)⟩,⟨⟨Z998,Z4095,Z998,Z998⟩,Z1699,Z2468,Z3158⟩,⟨Z1178,Z1881,(R Z2645 u116 116),Z3328⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3735,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1468,(R (R Z2138 u46 46) u58 58),Z2797⟩,⟨⟨(R u65 Z826 65),Z4043,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1587,(R u110 Z2363 110),(R u57 Z2920 57)⟩,⟨⟨Z1037,Z4112,Z1037,Z1037⟩,(R Z1742 u66 66),(R u57 Z2496 57),(R Z3236 u64 64)⟩,⟨(R u57 Z1223 57),(R u6 Z1921 6),(R u52 Z2662 52),Z3382⟩⟩,⟨⟨⟨Z625,Z3799,Z625,Z625⟩,Z1493,(R u43 Z2225 43),Z2817⟩,⟨⟨Z876,Z4060,Z876,Z876⟩,Z1625,(R u43 Z2383 43),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z1086 70),Z4138,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,Z2537,Z3292⟩,⟨(R Z1293 u58 58),(R u7 Z1968 7),Z2722,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3616,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1390,Z2025,Z2756⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3863,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1523,Z2263,Z2849⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4082,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u65 Z1670 65),(R Z2431 u107 107),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u71 Z1142 71),Z4158,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1851 u116 116),(R u52 Z2597 52),Z3313⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3690,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1431,(R u57 Z2070 57),Z2783⟩,⟨⟨Z769,Z3885,Z769,Z769⟩,Z1562,(R u110 Z2311 110),Z2893⟩,⟨⟨(R Z1002 u116 116),Z4099,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1710,(R u110 Z2472 110),(R (R Z3183 u46 46) u58 58)⟩,⟨Z1193,Z1889,(R u52 Z2650 52),Z3339⟩⟩,⟨⟨⟨Z580,Z3756,Z580,Z580⟩,(R Z1478 u125 125),Z2145,Z2803⟩,⟨⟨(R u65 Z834 65),Z4047,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1599,(R u110 Z2368 110),(R u57 Z2924 57)⟩,⟨⟨Z1045,Z4117,Z1045,Z1045⟩,(R u43 Z1751 43),(R u57 Z2503 57),Z3245⟩,⟨(R u121 Z1249 121),(R u110 (R u70 Z1940 70) 110),(R u52 Z2666 52),Z3388⟩⟩,⟨⟨⟨(R Z631 u69 69),Z3817,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1499,(R u43 Z2229 43),Z2824⟩,⟨⟨Z884,(R (R Z4064 u27 27) u91 91),Z884,Z884⟩,Z1633,(R u43 Z2388 43),(R u57 Z3010 57)⟩,⟨⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1811 52),(R u52 Z2545 52),Z3296⟩,⟨Z1298,(R u7 Z1978 7),Z2729,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1312,(R u71 Z1997 71),Z2739⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1510,Z2234,Z2836⟩,⟨⟨(R Z895 u66 66),(R (R Z4070 u27 27) u91 91),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1638,(R u43 Z2399 43),(R u121 Z3036 121)⟩,⟨⟨(R u70 Z1103 70),Z4147,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,(R Z2566 u58 58),Z3301⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u12 Z1395 12),Z2043,Z2761⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1530,(R (R Z2274 u76 76) u107 107),Z2856⟩,⟨⟨Z980,Z4087,Z980,Z980⟩,(R u65 Z1681 65),(R (R Z2456 u46 46) u64 64),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,Z2638,Z3318⟩⟩,⟨⟨⟨Z454,Z3713,Z454,Z454⟩,Z1451,(R u121 Z2096 121),Z2788⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4035,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1575,(R u110 Z2356 110),(R Z2906 u116 116)⟩,⟨⟨Z1022,Z4105,Z1022,Z1022⟩,Z1725,(R u110 Z2477 110),(R (R Z3206 u122 122) u125 125)⟩,⟨Z1202,(R Z1901 u69 69),(R u52 Z2655 52),Z3357⟩⟩,⟨⟨⟨Z609,Z3762,Z609,Z609⟩,Z1485,Z2158,Z2808⟩,⟨⟨Z854,Z4052,Z854,Z854⟩,Z1614,(R u110 Z2376 110),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z1055 u69 69),Z4122,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,(R u121 Z2522 121),Z3257⟩,⟨(R Z1263 u91 91),(R u110 (R u70 Z1949 70) 110),Z2700,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3591,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3841,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,(R u12 Z2238 12),Z2840⟩,⟨⟨Z925,(R (R Z4074 u27 27) u91 91),Z925,Z925⟩,(R u1 Z1647 1),Z2412,Z3084⟩,⟨⟨(R u7 Z1118 7),Z4151,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1840,Z2586,Z3305⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1419,Z2051,Z2768⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,Z1534,(R Z2299 u46 46),Z2862⟩,⟨⟨Z988,Z4091,Z988,Z988⟩,Z1693,(R u110 Z2462 110),(R u57 Z3122 57)⟩,⟨⟨Z1158,Z4167,Z1158,Z1158⟩,(R Z1876 u5 5),(R Z2642 u116 116),Z3323⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3719,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1457,(R u121 Z2109 121),Z2793⟩,⟨⟨(R u1 Z811 1),Z4040,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1583 u91 91),(R u110 Z2360 110),(R Z2910 u116 116)⟩,⟨⟨Z1032,Z4109,Z1032,Z1032⟩,Z1733,Z2488,(R Z3233 u64 64)⟩,⟨(R Z1212 u72 72),(R u6 Z1912 6),(R u52 Z2659 52),Z3376⟩⟩,⟨⟨⟨Z618,Z3787,Z618,Z618⟩,Z1490,(R u43 Z2191 43),Z2813⟩,⟨⟨Z872,Z4057,Z872,Z872⟩,Z1620,(R u110 Z2380 110),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1794 u67 67) u107 107),(R u121 Z2529 121),(R Z3261 u125 125)⟩,⟨Z1281,(R u7 Z1962 7),Z2712,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u12 Z1387 12),Z2016,Z2753⟩,⟨⟨(R u70 Z673 70),Z3860,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,(R u12 Z2242 12),Z2845⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4078,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u1 Z1658 1),Z2424,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1848 u116 116),(R Z2592 u122 122),Z3309⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3665,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1426 u76 76) u91 91),(R Z2063 u72 72),Z2780⟩,⟨⟨(R u12 Z758 12),Z3882,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1549,(R u110 Z2306 110),Z2887⟩,⟨⟨(R Z999 u116 116),Z4096,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1701,Z2469,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z1181,Z1883,Z2646,Z3331⟩⟩,⟨⟨⟨(R u12 Z539 12),Z3737,(R u12 Z539 12),(R u12 Z539 12)⟩,Z1471,(R (R Z2140 u46 46) u58 58),Z2800⟩,⟨⟨(R u65 Z828 65),Z4044,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1588,(R u110 Z2365 110),(R u57 Z2921 57)⟩,⟨⟨Z1039,Z4114,Z1039,Z1039⟩,(R Z1744 u66 66),(R u57 Z2497 57),Z3237⟩,⟨(R u57 Z1225 57),(R u6 Z1924 6),(R u52 Z2663 52),Z3384⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3801,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,(R u43 Z2226 43),Z2820⟩,⟨⟨Z878,Z4061,Z878,Z878⟩,Z1626,Z2384,Z2999⟩,⟨⟨(R u70 Z1089 70),Z4139,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,Z2541,Z3293⟩,⟨(R Z1294 u58 58),(R u7 Z1971 7),Z2723,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u12 Z1391 12),Z2028,Z2757⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3864,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1525,Z2266,Z2850⟩,⟨⟨Z951,Z4083,Z951,Z951⟩,(R u65 Z1673 65),(R Z2433 u107 107),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z1144 71),Z4159,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,(R u52 Z2600 52),Z3314⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3696,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1434,(R u57 Z2072 57),Z2784⟩,⟨⟨Z775,Z3886,Z775,Z775⟩,Z1563,Z2313,Z2894⟩,⟨⟨(R Z1003 u116 116),Z4100,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1715 u2 2),(R u110 Z2473 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z1194,Z1890,(R u52 Z2651 52),Z3341⟩⟩,⟨⟨⟨Z590,Z3757,Z590,Z590⟩,(R Z1479 u125 125),(R u110 Z2150 110),Z2804⟩,⟨⟨(R u65 Z835 65),(R (R Z4048 u27 27) u91 91),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1609 u64 64),(R u110 Z2369 110),(R u57 Z2925 57)⟩,⟨⟨Z1048,Z4118,Z1048,Z1048⟩,(R u43 Z1754 43),(R u57 Z2505 57),Z3246⟩,⟨(R u121 Z1251 121),(R u70 Z1941 70),(R u52 Z2667 52),Z3390⟩⟩,⟨⟨⟨Z633,Z3823,Z633,Z633⟩,Z1500,(R u43 (R u12 Z2230 12) 43),Z2829⟩,⟨⟨Z886,(R (R Z4065 u27 27) u91 91),Z886,Z886⟩,Z1634,Z2390,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2547,Z3297⟩,⟨Z1303,(R u71 Z1988 71),Z2730,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2742⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1511,Z2235,Z2837⟩,⟨⟨(R Z896 u66 66),(R (R Z4071 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1639,(R Z2406 u15 15),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z1105,Z4148,Z1105,Z1105⟩,Z1834,Z2573,Z3302⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1412,Z2045,Z2762⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1531,Z2276,Z2857⟩,⟨⟨Z982,Z4088,Z982,Z982⟩,(R u65 Z1682 65),(R (R Z2458 u46 46) u64 64),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z1153 71),Z4164,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,Z2639,Z3319⟩⟩,⟨⟨⟨Z457,Z3715,Z457,Z457⟩,Z1453,(R u121 Z2098 121),Z2790⟩,⟨⟨Z792,Z4036,Z792,Z792⟩,Z1576,(R u110 Z2357 110),(R Z2907 u116 116)⟩,⟨⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2479,Z3211⟩,⟨Z1204,(R Z1902 u69 69),(R u52 Z2656 52),Z3372⟩⟩,⟨⟨⟨Z610,Z3763,Z610,Z610⟩,Z1486,(R u110 Z2161 110),Z2810⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,Z1617,(R u110 Z2377 110),(R u121 Z2936 121)⟩,⟨⟨(R Z1056 u69 69),Z4132,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R u121 Z2523 121),(R Z3258 u125 125)⟩,⟨Z1269,(R u70 Z1950 70),Z2701,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3596,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,(R u12 Z2239 12),Z2841⟩,⟨⟨Z928,(R (R Z4075 u27 27) u91 91),Z928,Z928⟩,(R u1 Z1650 1),Z2416,Z3085⟩,⟨⟨(R u7 Z1120 7),Z4152,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1843,(R (R Z2588 u116 116) u122 122),Z3306⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1422 u76 76) u91 91),Z2054,Z2770⟩,⟨⟨(R u12 Z751 12),Z3879,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1536,(R Z2301 u46 46),(R u52 Z2865 52)⟩,⟨⟨Z991,Z4093,Z991,Z991⟩,Z1695,(R u110 Z2464 110),(R u57 Z3123 57)⟩,⟨Z1163,Z1879,(R Z2643 u116 116),Z3325⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3722,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1460,(R Z2112 u107 107),Z2794⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u91 91),(R u110 Z2361 110),(R Z2911 u116 116)⟩,⟨⟨Z1034,Z4110,Z1034,Z1034⟩,Z1736,(R u57 Z2490 57),(R Z3234 u64 64)⟩,⟨(R Z1213 u72 72),(R u6 Z1915 6),(R u52 Z2660 52),Z3378⟩⟩,⟨⟨⟨Z619,Z3789,Z619,Z619⟩,Z1491,Z2223,Z2814⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,Z1622,(R u110 Z2381 110),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1796 u67 67) u107 107),(R u121 Z2531 121),(R Z3263 u125 125)⟩,⟨(R Z1291 u58 58),(R u7 Z1965 7),Z2719,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3614,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1388,Z2019,Z2754⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3861,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1520,Z2260,Z2846⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4079,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u1 Z1659 1),(R Z2429 u107 107),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1849 u116 116),(R (R Z2593 u116 116) u122 122),Z3310⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3670,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1428,Z2064,Z2781⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3883,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,(R (R Z1555 u15 15) u27 27),(R u110 Z2307 110),Z2888⟩,⟨⟨(R Z1000 u116 116),Z4097,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1704,Z2470,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z1186 u8 8),Z1884,(R u52 Z2648 52),Z3333⟩⟩,⟨⟨⟨(R u12 Z540 12),Z3739,(R u12 Z540 12),(R u12 Z540 12)⟩,(R Z1476 u125 125),(R Z2141 u58 58),Z2801⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1590,(R u110 Z2366 110),(R u57 Z2922 57)⟩,⟨⟨Z1041,Z4115,Z1041,Z1041⟩,(R Z1745 u66 66),(R u57 Z2499 57),Z3243⟩,⟨(R u57 Z1234 57),(R u70 Z1935 70),(R u52 Z2664 52),Z3385⟩⟩,⟨⟨⟨(R Z628 u69 69),Z3803,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,(R u43 (R u12 Z2227 12) 43),Z2821⟩,⟨⟨Z880,Z4062,Z880,Z880⟩,Z1628,Z2385,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z1091 70),Z4140,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1801,(R u52 Z2542 52),Z3294⟩,⟨(R Z1295 u58 58),(R u7 Z1974 7),Z2724,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u12 Z1392 12),(R Z2034 u8 8),Z2758⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,(R (R Z2271 u76 76) u107 107),Z2853⟩,⟨⟨(R u52 Z964 52),Z4084,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1675 65),Z2435,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z1146 71),Z4160,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1857,Z2606,Z3315⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3707,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1440,(R u57 (R u43 Z2076 43) 57),Z2785⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,Z1564,Z2315,Z2899⟩,⟨⟨Z1004,Z4101,Z1004,Z1004⟩,(R Z1716 u2 2),(R u110 Z2474 110),(R u110 Z3198 110)⟩,⟨Z1196,Z1892,(R u52 Z2652 52),Z3351⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3758,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R Z1480 u125 125),Z2152,Z2805⟩,⟨⟨Z840,Z4049,Z840,Z840⟩,(R Z1610 u64 64),(R u110 Z2371 110),(R u57 Z2926 57)⟩,⟨⟨(R Z1051 u69 69),Z4119,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1760 43),(R u57 Z2506 57),Z3247⟩,⟨(R u121 Z1252 121),(R u70 Z1944 70),(R u52 Z2668 52),Z3434⟩⟩,⟨⟨⟨(R u6 Z635 6),Z3824,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1502,(R u43 Z2231 43),Z2833⟩,⟨⟨Z889,(R (R Z4066 u27 27) u91 91),Z889,Z889⟩,Z1635,(R u43 Z2393 43),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,(R u52 Z2553 52),Z3298⟩,⟨Z1306,(R u71 Z1991 71),Z2733,Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439461 ok2439461)
