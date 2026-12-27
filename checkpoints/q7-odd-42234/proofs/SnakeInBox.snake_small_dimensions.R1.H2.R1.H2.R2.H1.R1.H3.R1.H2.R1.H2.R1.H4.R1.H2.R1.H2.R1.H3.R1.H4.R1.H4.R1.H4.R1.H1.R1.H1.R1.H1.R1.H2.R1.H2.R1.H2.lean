import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 8389566525) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 16643981408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412161093) (lf 1826911)) (node (node (lf 1187857) (lf 10201636888) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 1663051) (lf 57731273252903)) (node (node (lf 7896026205551489900678) (lf 12080783412) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552431766) (lf 14430150867) (lf 1071986469458690218)) (node (node (lf 14966841503) (lf 128654940913716) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 53332287332425) (lf 974965))) (node (node (node (lf 1122437) (lf 17114710238) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412634141899923931268) (lf 1144036915530088654)) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 5167996997) (lf 1071984270166999238)) (node (node (lf 119309428007061) (lf 15435874321) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297269) (lf 4280059004650550493204) (lf 139104127639757)) (node (node (lf 12013854883) (lf 109963645616186) (lf 12013854883) (lf 12013854883)) (lf 69823216672799) (lf 136903762026697) (lf 1859795))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 127007486189767) (lf 15369789603)) (node (node (lf 117108525670547) (lf 12080701492) (lf 117108525670547) (lf 117108525670547)) (lf 4279914871868140847124) (lf 5302214727) (lf 15638257893)) (node (node (lf 120409073901723) (lf 117657945423896) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 1761367) (lf 16040943847)) (node (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 122610379350171) (lf 8121147479))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 3837319128084159954952) (lf 4280131071041755185188)) (node (node (lf 47832446984211) (lf 15301927012) (lf 47832446984211) (lf 47832446984211)) (lf 4353710855362368127014) (lf 12396644407632502292496) (lf 16712016073)) (node (node (lf 12684861589) (lf 11275075624) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 999917878962176198) (lf 9372022478413690945710)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 103366442483872) (lf 53332555767885) (lf 16712007864)))) (node (node (node (node (lf 1204359) (lf 4612235521360850026556) (lf 1204359) (lf 1204359)) (node (lf 3837174995301750325284) (lf 128658162139236) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 97926090784102505085681668) (lf 69825498701911)) (node (node (lf 663569) (lf 12483338298) (lf 663569) (lf 663569)) (lf 11879686313) (lf 129206509478091) (lf 4353927054535982366758)) (node (node (lf 3246879172297385738248) (lf 13422362641) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339772813337) (lf 14698602707) (lf 1941613)) (node (node (lf 10805829789) (lf 102266795671606) (lf 10805829789) (lf 10805829789)) (lf 12685058205) (lf 48933972287513) (lf 958515))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 1630279) (lf 1144036915261587614)) (node (node (lf 7748434236364146507923) (lf 16644087928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 7969822186296669536392) (lf 16643981329) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 121510330785989) (lf 15906676909)) (node (node (lf 8338730055520019054755) (lf 12483035194) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325179) (lf 1117012018962530504) (lf 8389599349))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (lf 7315234853) (lf 127008023044291) (lf 15772442819)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995733) (lf 14966989007) (lf 16712016103)) (node (node (lf 981886983952629915) (lf 126454038577176) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 4353854988144777773078) (lf 17114718439)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (lf 12819341473) (lf 122610245001371) (lf 8523800631))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (lf 11879702695) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 100615582834835) (lf 15704580202) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091763) (lf 14027432137) (lf 9150634525732254580904)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 999917328870719638) (lf 16040927441)) (node (node (lf 100616656707747) (lf 138552827412566) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 121510733455565) (lf 136904768684216)))) (node (node (node (node (lf 1597587) (lf 16980345020) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750308872) (lf 128658296356966) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 1466419) (lf 120410416439491) (lf 128108608643239)) (node (node (lf 84122774184073) (lf 14362001425) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 14698569875) (lf 68726792429613)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 66526963769369) (lf 974899))) (node (node (node (lf 1122439) (lf 8389599329) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 56630687899719) (lf 1859683)) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 14027432133) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 17046683665) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 1117012018828214424) (lf 8389566565))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 8486466154191170060422) (lf 59930430971973)) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 16040714443) (lf 136904835915945)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 119311441748119) (lf 17114718383)) (node (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685090993) (lf 999920078253801626) (lf 2039929))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 118209782161559) (lf 16912539772) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 6107603027) (lf 131407546245291)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 66526426882133) (lf 15906513073)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 15235342531) (lf 139103053766813) (lf 8389615675)))) (node (node (node (node (lf 73733) (lf 8523735135) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 136355146301546) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 10403094675) (lf 1089632) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 119309428007063) (lf 786449) (lf 119309428007063) (lf 119309428007063)) (lf 66524279021593) (lf 4280059004650550607940) (lf 15906726061)) (node (node (lf 11476967587) (lf 128655075131446) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 119311441764505) (lf 811091))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 113812943986883) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 10201653272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4279914871868140961828) (lf 15906480325) (lf 66527500738633)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 990910679573217428) (lf 61030076833871)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 4501419935184131276826) (lf 7852564533))) (node (node (node (lf 1417349) (lf 3277077) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 57729259987013) (lf 4280131071041755430948)) (node (node (lf 47830433718291) (lf 14630838362) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 15638241449)) (node (node (lf 14832345243) (lf 109962437656616) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 122609976631495) (lf 140203773485263)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 104466222612656) (lf 53332555817045) (lf 8121131065))) (node (node (node (lf 1433759) (lf 1106053) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 118209782210711) (lf 10201735192) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 5839151171) (lf 131407411962027)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 53332287348761) (lf 1071986469257216176)) (node (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 995415378645057692) (lf 8255266907))))) (node (node (node (node (node (lf 1204357) (lf 8389501021) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 16912449632) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 139273) (lf 11275378728) (lf 139273) (lf 139273)) (lf 11879702697) (lf 58829979623499) (lf 4353927054535982596166)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855784546461073558) (lf 14698586323) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 66526963769429) (lf 1007733))) (node (node (node (lf 1220741) (lf 17114710206) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670170696942895236) (lf 1004422578034032798)) (node (node (lf 14161207443) (lf 15704342533) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 6789122479188201341064) (lf 15436226662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639145) (lf 121510599237843) (lf 139104127639725)) (node (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (lf 12819325111) (lf 119311307448473) (lf 1859763))) (node (node (node (lf 6198790635083801870468) (lf 3260681) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 127008023060679) (lf 15772475619)) (node (node (lf 117110136283283) (lf 12214255623) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 7449862223) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 47834326425623) (lf 17114718443)) (node (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 121510733439179) (lf 8121147447))) (node (node (node (lf 918828892453732484) (lf 3260721) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 114912455614661) (lf 130307766132963)) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (lf 4353710855362368126998) (lf 114912858317001) (lf 16712016041)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 999917878962176150) (lf 16040960233)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 68725987057749) (lf 16711876792)))) (node (node (node (node (lf 1335431) (lf 139104127525053) (lf 1335431) (lf 1335431)) (node (lf 3837138962656239321096) (lf 136354743648356) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 1187977) (lf 13422862408) (lf 1187977) (lf 1187977)) (lf 11879686313) (lf 120410282221763) (lf 4353927053985891008550)) (node (node (lf 3246879176145877778440) (lf 13422960712) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279136309) (lf 14430134467) (lf 68726792478821)) (node (node (lf 10805829785) (lf 109963377180726) (lf 10805829785) (lf 10805829785)) (lf 16980091061) (lf 66526426865689) (lf 1007735))) (node (node (node (lf 188423) (lf 8523849849) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 47833655337027) (lf 6510321745)) (node (node (lf 1220629) (lf 16912449541) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 13758980293) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 16644186232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 121510330785941) (lf 16980484301)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 12819292335) (lf 977398781112287384) (lf 8121131109))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (lf 11879686315) (lf 127008023109831) (lf 15772442787)) (node (node (lf 117110136348821) (lf 13422362631) (lf 117110136348821) (lf 117110136348821)) (lf 99517816152213) (lf 16040730831) (lf 15638257865)) (node (node (lf 981886983818403986) (lf 128653061865496) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 4353827965996922093590) (lf 16040911055)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819308721) (lf 999920078253867210) (lf 7986798679))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 114912455614601) (lf 125909316706469)) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 941365585509941392) (lf 1925227)) (node (node (lf 4228112407) (lf 138549740404776) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 1777753) (lf 16040927409)) (node (node (lf 127004935774371) (lf 139652339056726) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 139103053766869) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 139104060407996) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 14362484822) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 8043744303020015894674) (lf 15906726117)) (node (node (lf 2617548835) (lf 12214599734) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 66526426767385) (lf 1007715))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 56630687883331) (lf 6913040483)) (node (node (lf 46732801155093) (lf 1187847) (lf 46732801155093) (lf 46732801155093)) (lf 6863008549520194945170) (lf 14832771277) (lf 66527500755017)) (node (node (lf 87421711769747) (lf 17046839422) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 1794139) (lf 8389566549))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 8486466157489772093574) (lf 57731139018789)) (node (node (lf 7822230220957885309060) (lf 14362001415) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571364) (lf 14966972615) (lf 128108608430249)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 8412526040113757855876) (lf 126458065109076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090977) (lf 990912328639266970) (lf 8121147497))) (node (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 100615985488019) (lf 17046683655) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841255) (lf 5704933443) (lf 130307900334283)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 48934106603545) (lf 15638077617)) (node (node (lf 100617059360931) (lf 128657491050586) (lf 100617059360931) (lf 100617059360931)) (lf 14161633475) (lf 139103053717709) (lf 8523833451)))) (node (node (node (node (lf 172037) (lf 8523604031) (lf 172037) (lf 172037)) (node (lf 101716705222821) (lf 138554169589866) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 12013707411) (lf 15301640197) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 1053955576194228418) (lf 131407143526567)) (node (node (lf 88520954912905) (lf 1187936) (lf 88520954912905) (lf 88520954912905)) (lf 12416639157) (lf 3394597273064513765396) (lf 139104127639781)) (node (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (lf 34638576148511) (lf 136903762043081) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 118210990497987) (lf 15504023779)) (node (node (lf 99516071190675) (lf 11274616839) (lf 99516071190675) (lf 99516071190675)) (lf 4279914871868140961812) (lf 15906611405) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 972894631594852500) (lf 61030076833839)) (node (node (lf 125905424130211) (lf 119860189937736) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 4501428942383386017818) (lf 7852433461))) (node (node (node (lf 1679493) (lf 3277079) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 3837319128084159971396) (lf 3984965149814424109092)) (node (node (lf 30238650343447) (lf 786439) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 1712209) (lf 136904835899593)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 122609976631447) (lf 140203773485231)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 104466222612640) (lf 68725987057755) (lf 4464643554372395663416))) (node (node (node (lf 1695903) (lf 1187845) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 6715326495144419672198) (lf 11274616849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530086) (lf 5839151123) (lf 131407411765419)) (node (node (lf 14966579355) (lf 12080382004) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 66526426882121) (lf 130857723101360)) (node (node (lf 6715398561535624495238) (lf 15301640288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734143692867) (lf 1135028616763703452) (lf 8255266875))))) (node (node (node (node (node (lf 1335429) (lf 8389500989) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 17046683744) (lf 31338833174565) (lf 31338833174565)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (lf 11879702697) (lf 58829979607107) (lf 4353927054535982596134)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 14295916739) (lf 1062978719843958954)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 53332287332377) (lf 958563))) (node (node (node (lf 1351813) (lf 17114579134) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 8412670172895966150788) (lf 1144036915530088606)) (node (node (lf 12013756563) (lf 15704563818) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 7315529805) (lf 1044962122311188646)) (node (node (lf 7969714099905612644488) (lf 15704342545) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639129) (lf 119311307530437) (lf 16980484325)) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (lf 12819325103) (lf 136903762026649) (lf 1728691))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 118211393151171) (lf 15504007363)) (node (node (lf 99516339658901) (lf 12214919222) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740197) (lf 14027448523) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 10201333784) (lf 837756402579759250) (lf 837756402579759250)) (lf 4501284810151336230938) (lf 4353854988144777773126) (lf 16040943823)) (node (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 12819341497) (lf 121510733373595) (lf 8523800679))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (lf 4228243495) (lf 119310502125765) (lf 128108474425541)) (node (node (lf 84022336846697872777953286) (lf 15436144742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353683833214512447510) (lf 14027448525) (lf 15638012073)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 972895731106496662) (lf 16040960209)) (node (node (lf 88859811120685952352403462) (lf 128657222615126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033746499) (lf 53332555767837) (lf 136904768684216)))) (node (node (node (node (lf 1597575) (lf 16980476124) (lf 1597575) (lf 1597575)) (node (lf 3837174991453258285064) (lf 138553766936676) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 1319057) (lf 14227767301) (lf 1319057) (lf 1319057)) (lf 1450157) (lf 129206375243971) (lf 131407277777123)) (node (node (lf 3246879176145877762056) (lf 14227767313) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339772715033) (lf 14430134419) (lf 59930565189709)) (node (node (lf 10805813401) (lf 116560447045686) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 66526963769417) (lf 974947))) (node (node (node (lf 319495) (lf 8523849825) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 47834058006599) (lf 6510223393)) (node (node (lf 29138736029715) (lf 16912523388) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 14832738507) (lf 66527500755045)) (node (node (lf 7969822190145161560200) (lf 16912449553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 117112149942421) (lf 16980484269)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 12819292319) (lf 1117012018962530456) (lf 8121131093))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (lf 11611234469) (lf 7896134315035445444742) (lf 8634112179769926238370)) (node (node (lf 6641530511650192507012) (lf 13422878792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447573) (lf 13893198023) (lf 15638257833)) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 4353854988144777674774) (lf 16040911023)) (node (node (lf 8412490009117514285188) (lf 119860995244116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819308705) (lf 8191345281055680184474) (lf 7986798647))) (node (node (node (lf 1302673) (lf 3342685) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 16644104312) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 1728595) (lf 131407546245347)) (node (node (lf 6375596055) (lf 139649252048936) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 53332287348821) (lf 15906709713)) (node (node (lf 100617059377319) (lf 14630518874) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 121510733455517) (lf 8389615723)))) (node (node (node (node (lf 873787397950718084) (lf 139104060407996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335525) (lf 138553901154406) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 14630469649) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 1744981) (lf 16980484331)) (node (node (lf 3615787041520735256611) (lf 125356540198966) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298010295745849426076) (lf 119311441764553) (lf 1007699))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 56630687948871) (lf 7181475939)) (node (node (lf 46732801187861) (lf 1187975) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 15906513101) (lf 66527500754985)) (node (node (lf 102815008792731) (lf 92369177608216) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 121510330671253) (lf 1957999)) (node (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 4501428942933745877066) (lf 8389566517))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 16040714439) (lf 16712016101)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 122610110881943) (lf 131407411994831)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 12685025441) (lf 999919527894007962) (lf 8121147481))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 128106595131529) (lf 1062977070778040516)) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 5704933395) (lf 130307900334251)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 12685107381) (lf 53332287348809) (lf 130857723298000)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 15235375299) (lf 139103053717661) (lf 8523833435)))) (node (node (node (node (lf 303109) (lf 4686022498755334094910) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 139653681234026) (lf 128104984289445) (lf 128104984289445)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 1053962173263995074) (lf 127008828350631)) (node (node (lf 101715631349909) (lf 15301640209) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974313) (lf 4280059004650550607892) (lf 130307900350669)) (node (node (lf 15235063971) (lf 138550679928886) (lf 15235063971) (lf 15235063971)) (lf 69823216705591) (lf 119311441666201) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 127007083520195) (lf 15772459235)) (node (node (lf 117108257235091) (lf 11275395112) (lf 117108257235091) (lf 117108257235091)) (lf 4279896855820162596884) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 16711622825) (lf 990909030104334484) (lf 69826438291535)) (node (node (lf 99517413499043) (lf 13422559304) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 122610379350227) (lf 8523817079))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 3837319124235667931144) (lf 4280113054993776934948)) (node (node (lf 47830836387863) (lf 1106016) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 12684894365) (lf 117659019165736) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 118211661586583) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 104466222547104) (lf 68725718605909) (lf 136904835801273))) (node (node (node (lf 1695919) (lf 1089553) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 11275477032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530070) (lf 6107586627) (lf 129207851638955)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 48934106505241) (lf 130857454665904)) (node (node (lf 8486285992611741450374) (lf 15435874400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 1135028616763637916) (lf 8255135803))))) (node (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 1597573) (lf 1597573)) (node (lf 2066251531580122365960) (lf 126459138850916) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 401425) (lf 12214902838) (lf 401425) (lf 401425)) (lf 1450159) (lf 120410416455883) (lf 4353900032388126785574)) (node (node (lf 3246879176145877778452) (lf 12483436602) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339772813353) (lf 14295916691) (lf 1071985919098699946)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (lf 12685058221) (lf 66526426865737) (lf 958547))) (node (node (node (lf 1613957) (lf 140203706269886) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 8412670172896167501956) (lf 1144036915530023070)) (node (node (lf 14161240211) (lf 16643981317) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 7969822190145161576596) (lf 15704662122) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622839) (lf 119311307530389) (lf 15906676941)) (node (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (lf 12819325087) (lf 136903761928345) (lf 15168323762))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 127007486173379) (lf 15504007331)) (node (node (lf 117108525703317) (lf 12482723847) (lf 117108525703317) (lf 117108525703317)) (lf 101716973740181) (lf 14027448519) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 3468384250458863616022) (lf 16040943791)) (node (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 12819341489) (lf 122610245066907) (lf 8523800663))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 11879702699) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 87421443301523) (lf 15704342535) (lf 87421443301523) (lf 87421443301523)) (lf 4353710855362368028694) (lf 14027448521) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 999917878962077846) (lf 16040960177)) (node (node (lf 96218610196643) (lf 136353804124246) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 105181121531399715726917660) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 16980476092) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750325256) (lf 139653278580836) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 1450129) (lf 14228168788) (lf 1450129) (lf 1450129)) (lf 1450153) (lf 129207314784459) (lf 128108608643271)) (node (node (lf 88520954929301) (lf 14228267092) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136297) (lf 14698569923) (lf 59930565189677)) (node (node (lf 725166411895472272) (lf 117659958689846) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091037) (lf 53332287234073) (lf 974931))) (node (node (node (lf 581639) (lf 8523817057) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 56630151028807) (lf 3579091739248066953248)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 15906480331) (lf 57731273498697)) (node (node (lf 1269787) (lf 16912621692) (lf 1269787) (lf 1269787)) (lf 12416622761) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 55528894275619) (lf 128655343566906) (lf 55528894275619) (lf 55528894275619)) (lf 17114325175) (lf 1117012018962432152) (lf 8121131061))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973625493) (lf 14966972619) (lf 136904835915977)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 4353854987594686316566) (lf 17114718415)) (node (node (lf 8412526037914533249156) (lf 14227865684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819243169) (lf 999920078253867162) (lf 7986667575))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 5839167571) (lf 131407546245323)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 48934106603593) (lf 15906709681)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 14161600707) (lf 139103053766861) (lf 8389615707)))) (node (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 139653412798566) (lf 92919941079177) (lf 92919941079177)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 10134659219) (lf 786437) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 14630920282) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 48933972254741) (lf 15906726093)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 136903762043093) (lf 1007667))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 83417800140907063963435012) (lf 10200743943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 2213861519564692815892) (lf 14832738501) (lf 57731273269289)) (node (node (lf 120407194837147) (lf 98966247473176) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 990910679573217476) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 4501428942933745877018) (lf 7852564565))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 1646665) (lf 4280131071041755430980)) (node (node (lf 30238247673875) (lf 14630469639) (lf 30238247673875) (lf 30238247673875)) (lf 828761849185206420) (lf 16040845519) (lf 15638241481)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 119311441649815) (lf 131407411994799)) (node (node (lf 30239321546787) (lf 136353669906516) (lf 30239321546787) (lf 30239321546787)) (lf 855787295642878112) (lf 1810525) (lf 8121147449))) (node (node (node (lf 1695879) (lf 1089543) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 118209782145171) (lf 10200743953) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 6107619411) (lf 130307900137643)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 66526963769431) (lf 130857723297968)) (node (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 8338874188302428700867) (lf 1135028616763703500) (lf 8523833403)))) (node (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 140202699579551)) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 1053962173398212802) (lf 131407143297191)) (node (node (lf 119307817394325) (lf 15302008932) (lf 119307817394325) (lf 119307817394325)) (lf 101717107974297) (lf 4280040988602572242964) (lf 130307900350637)) (node (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 136903762043033) (lf 4501537042519412064306))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 118211393167559) (lf 15369789635)) (node (node (lf 99516339626131) (lf 12080021511) (lf 99516339626131) (lf 99516339626131)) (lf 4279914870218672078868) (lf 1695823) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 16711622809) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 122610379350219) (lf 8121147495))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 3837319128084159971336) (lf 4280131069392286416932)) (node (node (lf 47832447000599) (lf 15301640199) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 14832378013) (lf 119858042454056) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 56628540153895) (lf 14362083414) (lf 56628540153895) (lf 56628540153895)) (lf 104465954111648) (lf 68725718605853) (lf 16712007896))) (node (node (node (lf 927837191354318982) (lf 1187973) (lf 927837191354318982) (lf 927837191354318982)) (lf 1369121227842879504) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 7896026202252887867526) (lf 12080021521) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828762948696850582) (lf 6107586579) (lf 1071986469458690250)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 66526426882073) (lf 129757943038128)) (node (node (lf 8486322024707362447494) (lf 15704342624) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042021443) (lf 1135028616360984732) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2457822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c3f14ad188862aea567c41b08fd2b3619983e095971b0c3ef4ac98e36203a563c5a10fbd130e21a854509861a0a562c4290a892b0e19987e09583110c3524abf8f5a1f6a306c7cb09ee183421a8544957b0c6c55b4abb8a0216542b24ab98e921df255bc38b07c12ad6150832105fd2ace1c5880e95631ebc3ed4aaf852a0dac15c4aad85260c1c15e4aab896e018a554c7b7080a1972553c6330cb12a9620e853305b20e24551c38700c52a863fc8a9f89e21e7a543c4ad150d2a7628085970ac52a6e33c867709721ca40314a998cf219dc25c841e952313545484a97847a1c1a54ac1eb0da21a92549c7410e0d2a4613c807e951f191c00a4a8d846e0d8a541c3bb1045213e42789ff0fda280c5418a8b86f62042544c1df0d092a1e257880c9507213c4ff87f3140a1fb450187f913da246c46e88990bde17c4031838315062a144128a6f0b8208b41af4a85877a0eec03f4a8395060ac446e8899055e00543d2884f13fe1fe44f687f3140a186424885d506aa2092541c84f13fe1fb450187f913da17bc48d88990be2018c1c18a8306b609444074a83909e27fc3f983a914092a0632387a694ff19043d34a7d8e9e208253dc0e301c2078253cc945016625ea0f0c1e103c628f651e800094cf02ac28e484f909e29ec5024a5d81421e9a52cc5070f4d213e5338a03109e296411d823d046a246c46e88990fea29744f68497092a123c52d801500fe018c0a182b10be229e253dca59109e1bec11d891b11ba29ec1de807f099e208253dca59109e1bec4114a67909e296411d823d046a246c46e88990fd61fbc50289ed092e12542478a5b002a01fc0318a6702860ac41de816506b929e61ae81810b9d299e4278a59047608f448d88dd11321fac3f78a0513da125c537801514cb050c2e7484f94b208f446e889914ce213c3d28a5b13da1fd45028a6507520d7253bc0df05c529ce0ef82e094e3037c2a44a659132237452c823d109e296c4f68a650fea28141ab882294cb226446e8a59047a213c52d89ed0fde280c5338a74909f296411d82351236237444c8a65109e28143f587f5140627b40a08143027601fc52a8a4b00c61bfc2f784d70b95213e5328a59047608d448d88dd113229c450187ef13da05040a1813b14de213c52a80630b9612ec37f4a7194b229941ac8a6714e2299448d889902b2292c533880e94cb29cc53285d513da1fd44108a0494e729645338a650baa27b43f78a75140529c640986f50f4d29965338a59047608f411a8a6513da1fd43f78a05140629cc5388a758de2203a539c6f5101d29c641183530f4d299648d88dd1132174c5378a050fd6280c53285f100c5299e52c823b047a246c46e889906a2299c502837b14061fbc4f68a5b0baa29be30d861900fd29b632187a694a300040db8a5094cf29641a8823d046a246c46e88990fd61fd450189ed070a018c532c5ef0ba6296e288850f0029296648d889914b2296c3d087a306c229945338a050fd61fd450189ed070a0e0c2e98a698bde018a533ca6514b2296c3d1836106c61e8448d88dd11320ef41dd884f00fe1c0c5358a030fde27b430c85d494cb296452d87a306c20d8c48d88dd1132297450283bd077601fc244849514cd296e52c891b11ba226452d8a0514da213c3838a6906c20d7c15782b114ca0052534c8dd1236296c5028a6d109e1c1c3808a59113229ac5348a030fde27b424a807f0776297c1b14a6d94b6281452c891b11ba22641de835f06c61e9415782b1002a29a43828a6b14061fbc4f6861b0ba929ae1c28a4a94d3246c44c8497091a299e4f687ef14060e141c1806294b7296448d88dd11321fac3fa8a0313da296c24b8a5d06c2297e15782b1002929763f58a03070a297a52dc70514960e142f883610f4a174a52cc91b11ba226452d815714b205040a18a5514c2213c50287eb14be280c5258a5c94c31c04383825d095e018a52cca5b02ae246c44c89ed14c21fbc52c4a5b9236226452d8143027227b43f78a0314c7292c4074a5b9132237452a8a63055e0d5400a8a5b13da299c3fa817b104a281252dc91b11ba22640a0813b14ae125c525870714061fac52d4a639132237452a891b06b605e453187010e0e12bc532801514ce04ec24a806300fe096c13a81a894cf27b40a387ef02b220445014a659236237424b849313da01fc3fa83bb1409298e0bc891b11ba226413c807f0eb213445028a5d0fd61fd450189ed0276292a530c9ed0fde280c52e891b1132055c1c18063095a27b43f7880d1405297e48d88990fd61fd450189ed0706123c0314a5d9236237444c87050e0619243258015028604f44f687f514b72814427c75b0eb201fa423c84f009e20e641c884694b3292c50148339066000252bc649092e1c1252ac6490c960052529c00114a3013c41988731089293e30c85cb149b13444104a4b8e461c840314a49892a18642e54a4785460dd41ae4a458f5e0ae2519c7a31465290e2218560948310144de4a3f8f961a0a51ec06b106e21d44274a3b85361e7a51cc3eb07d21bfa51bc1eb0d4928d60788564946707c43524a31819214ea517ca2f13be16344dc4a2f8aee15ec4de4a2d93c215dc4fd4a29945228ac4e58577139d28ae2c1857113bd28a64eb89e70ada2802513c1450006018a512c023013205540a2806d00c5) (q (ReplayFast.packedGroup 6 0x178c28e4c3f880a197a61ec90b184313bc202851e97cf2ffc4958be7067a0ccc47e81b512012f9e5ff892b17ce1aac3f04be797fe24ac3f081ab17fe24ac61088fd036a2404327808f011a015402983e107be0e2c39986c917cd30ee06f88f898670a6c1714be791fa2f9c49386350122023c038806f12461dec39a87610d0a0ebc0ef89049843023c04586e304512f9e5ff892b0356249c047808d011630cc5f38901036a23f419e82290da20f7c49187c50f9a24cc1d7890497cf1e0431a833317ce244c2cf859710ba30841c58bd7125d2f9e047808d0f9e1f1c5f34c3786420a841694c3397fe24ac0d5808f01161aac60d89130b36242c35e86af11fa248c1148c07065624cc3e4890497ff15ac0d58927011e02345ff8c3311fa30dc3de87c3126624141918be4986f1eac31a808f011a022c61b8305065e0c8c3ed8901120a1aac35682930446248c0ea8c0705c224cc61cc397073a0f741bd8906986f023c046808b043e08a40ea86ab0fb60f841c5890106163034482893303e2248c61ac7370d0930ce3d5808f011a06d435d8901071630cc3ed830507c130ce1c5808f011a1f0c4828c2f86360f825ffc1ab124e18d4327808f011a0154029892f0e662ffc47e81b5185e24043de87c3126624141d7831b07bd2ffe047808b17fe1efc3e18923120a07c4191821e97ff1eac5ff8091011e022c3ed8305043e08a40ea86cd0ef6248c618c7350d0930be3d5808f011a1aec3ed8305061e20ac5f34c2d87fa10ac22e4c2b8e162022614c1df0d0d309e27984f514a5309615282a70029308e31a870d080e195a610c05110fe0b4c16d82a7019d307e36487e0983b024404787090efd306e3e387cb1266248c60cc6c9180d21d63fd8a3a90bb166c2cb890b080a243a41bc00110ba21d441b4c178122022c369844308f1211e423806a982b10a42a54c1381be0b92608c29305c5303e19b8228981b023c046830b17d5302e05882ba961f02cc5874c098f7e1f6a603c091011e2ae2602c4f11807176428c4c018e921dea422c845009d2ffe048808f0d561dfa5fec1b515512fee31a8091011e1c243bf87490d561a0c4914bf987520f725fbc56b0b36169c4898bf591f22fce2778bf18166147241ac6b917b520ce41a883297df0e5c1b283dc97db10c42a24beb97ca24125f4c6ab1763023c5d84be7920a24cc5f2c3af07bd2f8e18a8ab097c302cc15d4bdf8e162f6a5eec47912152f6e2028656961714245854bc18f4e0fcc5e085c310192f663c88781016606d418982bc97af1c2c32b4bd587d212ac2124bd3832e0bc416b4bd18a06173a57fcbcf15ce1cac57f4bcf9022203c2fa8b3e979b028407d4bcb86462f260f8822695cf0e3c5734bc7896a12c433a4bc58e9a07d43514bc386460bea5e0ca8709312efe410882507662a425bbc44b16ed2ef625b841e9777142c2248bb90d4215a43a6874b01f201fa5dcc01308921a84352874d03f52ede25b8424976b1d343be4bb3806600dc2b488d49763014c02a80910e661dfa5d7c9c90d7a283a5d3cba30e5e1cc45d34bad975a1aac5d4808f0122242c3bf86bd0e4a247a5d6c6ab004a009c44586b70d7a228444e8bab8c7619e25d4cba30e5a1cac5d3ca6900c62e961c7881097472034407838d14d12e86189803b02192e7e4f5859713b52e765ce89c10d7a25925cec6af0d6225625cdc5090baa172c2b4809f0be205125ccc17102fa0f72534c5f114d12e5e26884c50ef92e561d88751104d2e4e3a784e70ef92e461d78824971f0e2c16a4b8d88821a825c5c7a10a752e263e18ab095f7166457d4b878d961a8a5c2c1d504192c8e0af84bb16452e0e14783d89703103c33c4b7f851208a25bec1b916f7079c1124b7983d20bfa5bbc74b0d412dd60fb82fe96e710a43544b7184b2018a5b7c3390fc12db63a1882096d710c43434b6986721f8a5b3c1c70db219da5b2c72d0722203a5adc39307222d6a5b1c4310d052d8631e87a696bf0cbc58a4b5d865e2bc25adc72b00c52d66151837505a52156197828f07ad20fe035883f10a90d161b5834496af13dc30185b6955f1ed45574b558f461c025a9c3050fc52d461f3844e969f0c843f24b4d8702204a5a5c14306c52d263938062968f0e2c4084b45883619d25a1c72b0efd2d06392880e967f1cac5914b3d875e2bca59dc6330d052ce621886618c661a1a32dc65b0f0a1982589c3a316252cde0f886a2966b13543be4b338c3a2cc63ae8820965f110c3504ae990462ba44124b2d84ea01fa595c6c90fbd2ca62148682964f0c843f14b2586661f8a591c72d00c52c862f1851a963f1b843ef4b1d883619e258dc29b05c114863738ae28a37146c3c3852096330aa41bd835c962f0e2c18d83da962b0a3c1ef4b1385520bf2588c41d00c52c3e277851e961b0a8419082fc9617184c584c4950ba92c1e3988062960b1b44581c33d0fc12c063a4882295ff17cc4064afd8b2e1f8a57dc5010ac92be62cd87de95ef0a4c15e4af58752291a579c2a106360bf2578c28f07c12bbe3d782bc95db125c2ea4aeb867a0a3c1134ae98c3e1d4403f4ae7871a018a572c01d00360af2571c3370fc92b8619781c704412b7e3d587da95bb1eac32e4adb8c2a15a256cc2ad0556005256bc3270fc10b063dd82bc856f0adc3c482c095ab1e043c882bc95a7) (ReplayFast.packedGroup 6 0x2ec16b4bc199121e9c318806d00e2188c2e0890f12262fd42778601011e023445a887f190e248c3e58bc10c7e190431e8015124e2f942d68c61191f048408c80a897cb244c3e5890f09de01b445a805110fe2f9419f8333064e040406980a897cb023c0468c609783248c4878913123615b45fa8601011e023448f8c951216323c5f2892b17f61f745e04be5921e244c48d856d17ea1f442d68c7717c92f061ef83e1103e0ea44058bc097cb247c489808d01160adc64e8be502460c146454be5811e023403688b502322f940814c9d801e00443264c878f4e243c489891b0ada13bc536863b151e247c15b80a901aa301c6438bfb8d562fea64dcbed121532660ef88fc992f0fe428c4c958f96324e2778bec991f02440458c8f19230fc41f58478991f02440458071116a015443f8455084a11e2646c6ab0d621f8447e8c7706820cdc22c88f901662402547c8b510fe19145474c818efa1dfc3a4872512461ab448f4c7d8d560244047808d07160f7440f877c97eb243c4898c81125615c43d68bf50bae01c4036805500a218a42ff8c7d11f2322c5f5c08f011a0c141888bea99171f04048808f011a1f6c355877d0efe207c40583dc98fb15c43d6808d011631f2640cc810fc532165388904990706d415e4a718f9e29c2640cbf5121e244c27786010bae246c2b68c8312022c9c6408339120a29c447c4c83921e15b4046808b0f76320c3dd856d17e52fd6489890f0c02175c48d856d190a24ac6458901191a1eec5fa4c85922615b406a8c84991b0234045805110fe3234074832d01a204b2646c08d011601b445a8103012e0cfc0964c8b811a022c03688b5191a322c4958b2702020ce40964c8b81aa322c4894c8d81aa244c03688b5012e040c593892b191715c4642c4ef1909322602a80510b7a17e2643c92b190b1f042a44c8391f231f663e812499031f043e7892b0642241263fc57318f131f60558c5698f7014443f809d01a131e63dd8bf297832034038806f00a631e411f81a5034e2f0437f4c7980e2015438187010b7e0fd424c4c778122023c3a187150ef531d6202851898cb249c5fd8be718c931ce1b282b898e31c2c32c4bfb8dc22fec4854c6f89de146257bc19d0f4d116622c86e115ee2f9c4938c658c6a3192610c08f01160cac5e44af78d5630845f38c070fc2248c18286b111fa0cac19b890515ee2402636c5d718ad3116406892e984311642b585a1121e246c2a0807100da18a42778091011e022c037805500a2315c28f85d70bc617641fc892f122e11e43be88110ec210f424d85cb0ba20dec288814488b3242c622890b08b213dc48b878f09da15ac610890f12160adc327892700da0154029805110fe31b439985eb0a7a204421083e907d600442e987a7069e0512636c6350122023c3bf877b0d921cd460b4c6b8bd624ba22cc45917f72f9c493863517f61964048808f00e201bc3848c1d0d921d843bd4bfb98ce306c5f389270122023c3f086c9124610c455387090ef61cd45fd4c698e6a2082633cbe7124e18d43ee8c65983a1962631c32712091166493856b17ce246c31a86ab0d5e248c60d8c071266182460e865f08b215125f4c32b05fd0ade2b580ab056e23e45f4890f0f6e318c61ec59f0b4e30f44894c63923624ac4938be7056e23e45f4890f0c6a318c489859d12161ae45544c639256249c15b88f917d2243c3db81210c6a023c04687c109de20bc4998c6187be0ea41d7890710ea2412621c3f90a3d2fa6090856b0b4a166406485a31256244c48d890112161f0435c8ab1105e303449942b797ce310c15b8be898b70cdc3f04c5789de147260bcb6312452fa649787b10c9e249c31a8be90cb10ade3278105056e305c62b805110fe204429880d3019e003c008809d054e316c3d34c5f85363176277879e98b719346038c598d9616c262bc05110fe204429880d3019e003c008809d054e1e9c60c864c982f0adc60b8a25102131560fb86a898a707dc3524bdd8122022c35586bd17b9289602a80511449305e493863517ce041415b8c4300e201b402a805110fe2044298890f019e1edc008809d0132126c2ea8629182e24ac42e865e98a3175c28e4c4f8bb2147260bc7ab0fa2310c0828be7124e18d4048808b00e201b402a86590cbe1aac35d86ad0d720fe447e89231216305c23c85ad0c5210f429885270936172a626c49b0ba9310e15b8709124e1c2c407892e944b14c42fc42b7924e310c385892f07162894495836501562f9c15b4c43944a24ac1b280ab17ce310c15bc901062e0ada621c7ab124e18d416882cd0cb2023c04586ab0d7608a447e48358f5620d2512c10517ce249c31a805110fe2894489859710ba243c06980cf0f6e0b240078011013a197c3278091011e1c243bf86c9189928961b281050c9e0244047805110fe289462187090efe2034364853101a6033c164800f00220274626c64d0f4d310e1b28a2518861ee41c589009897126c2e94c43820a2f9c49386351886312635586589887014443f8c4317ce249c31a8c450cb1311e39b8682988b1af435788fd160a248a621c90b0b42034c16687e0944b02ac493864f0ad60154029892f0e661ec448d8c41121e14c438587b10fda0244047808d00aa014c404882d0bb624cc48b877b0efe1f741ef83a9103e28945e84c4189de))) (q (ReplayFast.packedGroup 6 0x30744954d058e4a340e048808f0daa1dfa5f1c7250122023c5f186c10efd2f8e3928091011e248c3bf891b0d561b5436b86d91256242c47e87bf0b1a32045f189009a0314042b04cff8c76071c363867899b31edc63a4ab7811e02341998ab699a7003c0098512990b0a5415d4c678c6a19625fac305181a2fd4480485190a201aa60bc7350e92334c60b4bed8862152a5f5c6ab0fb52af61cb881c944b1b0433a468d86220c5c4828abd12010bbe2b58917011a022c0288055123617e42fe8a2505de2fac09185990b4616941828913121624ac3e0868d12663404558833112011a362d2868c97d7246c47c8beb125616842cb890b122613dc3018cd918ce24cc3e3856b17da248a633c60309ee15ac048808f196e1b243a087e10efe1c9448f8c850d92308419088fd12021af43dc8c6699b3165c489856b19de32125f5c8f90ad60b2460e893317d630cc66c87c31a0533663ed8ab10f56240448f8c8187162d02619c091011e1aac6404c1d905e246a5ffc4f70a910bbe17789330c0a03542b58bff122613dc3e3854897ff165c499868d905e24aa177c523059233fc48382ef0b2a16642cb890b1256340466c8825104234143d386311866248c34687530c76247c60e8bff0f561962682c06d116a0bd45e64c338f7e20941cb8b9101aa30cc4824cd999b2340e5c889049a031aac3598c0712450bbe03688b5122613dc3018d011a061f043e5892b1246169407e88251042028417787a70d1a1f82681c91301aa15ac2a44d019226180c27b80d50ad624143e7854899ff0b2467ec3a9104933ee27b86030a91290e2808a4299f300440a18c4c99ef1d0c4144cf5811a022c19c85a519ad33ce27b8a7099e315e448d4c3b8f9e0c1419f8c3b05c533be047808d075e0c9c1ef4ced811e02341f04ceb8fe233a61b588089983249c3a1877a85930b244978cc119cf24ac672c8311235334e3a48743124618dc4934cc1859224bc66985d70122023c0468cc10fc20f7c1f086d5103e0ea41b2891f0ef6241c3d887090fe22022660ccd3059224bc2eb8091011e023467287dd06661dfc3be89010e12207c3a187b507ba249c1b287ed10110b2666082c900e201b42f5862299cb1f7c3558305064e0cf4592833f0d921b8436a890511fa240447c89231216247c0ef803b19c706d41064cc19982334e4998cd319c324bc66fc82d1235337601d820c99b70a8c1ae4cd9811a022c182830b0622240447c859919af03240964cd58746241a669c2c900e201b42f5862699a318dc3414ccf872e0b82618cc311045333606182d8998b03c457d4cc180a2015430a85fd05923304666880b199e24ac2cb8cc50fc5333e047808d0f8624141d783dc998b14042cb87df0ec61b843648823124633143e68904999b0244047877b0e92248c3e687bf120a24ac665c59715a5332664e87a6998f1ee40da8aa6998b01c445a82ef05d215943d383f1089d330602a861500a217f448d8091011e02346608cb90ef6208c355880b0e4a0e5c1d783a907c2247c4828907060a33144918cb70d9624ac48587ab0b1a1f6a662c29b060a331449586e3198d331614d8305198e0cbc6628900998f29cc47e4cc18c2a014402a85fd12360244047808d103e0f7c1ee830506ca202c1bd838b0efe241c48086ab052a33044958cc519861b5c485858d1561331635583050dca0cec48588f90b1e2ac2661c91f125623f40da8a4499830c1437186d511fa247c0da87b905710b2602a80510592330430a85f899832f04164890f00aa0144499891b0bf22eb438a8ca5105e24ac37186d5101e23f448f836506f60e2c4838901052a32a418283130fc6167c47c4cbf836a197265ec6f906c532ee2cf8b68994b1c54048808f0efd2eb64998091011e20bc4958cbb0fc21f7c3bf833d0b361c2439288fd1216247c5d68ca499770244047808d00e201bc35586e10dc61b2436a890b11fa1d8448f877b0e12202c65283e099730244047877c996f024404786c90ef932d6048808b08861b3c2cd847c9967166c3f24cb181660af2657c589195b101428d4cab85261e7a654c7b7036a0ae2653c4050cb5329620283331202328e0da865a994318cc3cf4c8b8e2a1d82644c0f1064a04aa5fbc7ad17ed31f632186fe97ef162c3ed4bf5811e02341828ab6957b023c0468abc9783015402885fe859301c4036862900aa01442ff806d00e2188c2df890f1226246c2b68bf51912180445a8bc117ee24ac2d687ad0f82322c15082a702060b2463e87da8593023c046808b060a048c16483e0991724ac3d6856d1202322c630c30518192fde487891b0bae0234045806d116a014443f8be518c2003c15282ab01a2240408187bb02462fdc2d54c618fc21e8c489856d09de175c45a887f1942247c3db8bfb19461d4c4918c95121611b423983f718c20052651c7a300de014c411870706a608fa650c9130d861b6c491890b193f1f2c5f64be58f46243c489891b0ada13bc3ee8be50b4e2dbc1a0890b12021eec6438c9f123e325c33c4c9f89de31d2643c05310fe066c0e54be5921e244c48d856d09de23e42d58be512020a846424c61854e24045f2c7bb17ed2f064878913123615b45fa8c8909de180445a887f0f4e2f043d687bb0f6e24ac480891f0c7e190400a8be506720c8464288f897cb1f8436d86670b56) (q (ReplayFast.packedGroup 6 0x2c9c19b86ab133a2a244b54d198ea21d3c3a48d1311e227a44ec8a1f00fe14042cb861f0ac214dc3ef846716a1344e40688111916344c2808d19167e346e01180270a7934662808161072614e42cb89829a2722445ad8976991725d44478b5a90a727845068a0b113a20344088763167e1f7c1c9859712fa1eec4e842c98592248c429885b125e1bcc415892a90b71bcc49582c91236344c645892290a7303449940e580d60394429886f10b5344e17785eb0de60bdc2a0892b123628a4594891f12561ab43d58d28991b0a5415c4c6b87720c0a60bc7cb0a892fee0ef868897832adc48046f385de2f042f5890f0de6248c17b8d05123e1edc60b8c7717f6318e6468c64982f0bbc5e085eb121e0bdc48d856d0de6248c4998c630c121b8464a890a97f70bbc5e085eb121e341448f87b705ee13bc48d856d0bae1f7c3708bfa97830bdc3798923059224bc5e0891b105a24cc410882516da0e5c6358d130b4a168447c8c171215344e3d887b5123e2404670c6d51585305e670891f0daa305c3f04ce18d5e319260bc3050f96305c35b88fd06560cdc482890119730a4c53b4ca58dc22f8a635ccef104a1f8c5928905072e24041498c3a97bb0aa418146f38de62f743648ca497f731d44854bdd8d921bcc32182ef05ee0b2402880550bfe140c3d38bdd158e190c2a088b500e211345f2c7410d412f7632184970baa34641ac8a92959f16845674bad86b21e9a5cdc57509de3362379c6c90de52a3e3db8bda8de71bcc3ef4a5585521e9a379c2f70a820bbc048808b10fe015452a86450c76247c3798a8f0bd6243c21287b70fc232e4632847917ba344c2d54a8f8de6295431d8bb08de7295431d891f05ee0bbc3798bfb121e1ec46354a5585ee29544978a8f0d86247c3d88bfa951f2954048808f0efa1d24670893294b720b44974a5585ee1504177887f116a01542eb85eb1236243c3798d05180e247c60d87e112661edc632860917ca1e9c2878a5b084a29545ee8a9511f92956177891b05ee18242f5890f09de15ac56246f38d86247c3db8bfa85ef0bbc164806d116a244c2848d2b125634cc2cf8bad0ad21bcc3d38bcd05ee295449186c90d4929561778d310bd6243c4898d2b125634cc2cf85090de61e9c45a82c9175a15a40368bcd054224043dd887f1736249c31b8a8f123e2f9c52a4a8f9a6234ac682892a94ab166c485885d0d5e1972379c913059234ac49582ef0a122eb42b48d330b36242c69885eb121e18c454789230de6349431f8d1a8de70b2417789130a1234c4695892b175a15a454789230f4618c406a8d330b36242c2cf88f90bd6243c43f88b514aa18f407b809f012e247c48285d50d5e34743e686f3155206ac693890105260c241714d279a5624ac6998091011e0b5c3ee877e9a4b14242b48a8f124618c42cd890b0b3e243c03688b500e2015469280fb1a4e346e48f87b710ba1abc5f3865c951f01c402a8a8f0c8634925d6c9131a5624ac699859b1a6222d40388bad07e234b25d6cd3105de244c28482c910fe22d43d38d370baa34641aa835914be346c5d6871514ad2eb648982ef1a6217ac4878bad123534de4898d311a5624ac699859b116a01c41f68d2d9a5a113a699c2c905de244c6958d33125534d60da8aac9a6714242b0856300da22d403887e30fbe2cac370844f064e0cfc00880fa9a63244c695892b05de1424164806d116a01c402a892f1a62158c48d882d1266208467787e30e860cfc69280fa9a6334ac495891300a201542cb85fe9a5f18cc3588cbe948716545214d2d85de1424164806f00a621fc45a807100aa112465c87a714be34642ea849b0e2a1d0438081a5047d32e634786991971307660e89329a57246c5948d2385de0b2469185eb1866303448d890f12461eb42c18d2997ea3022693c87f116a005456c8a7e9a4b004404f8c4c9a1b1ab4359891f121616546864d2392363486418892e9a3f1bf41b14d1d8f460bbc037805310fe22d41cb8d1d12660e74483837b06ba0d6c0a181a714aa090268ec3971a370b244124d1980da014468ac0a502892b6643f88b515b12e6e284856901ee0aa41558b9b092e0052688c63b1935330e3a9882099370a843d34c2590fe22d461287a698730cec1eb42ef80a201542fc8c391256246c16482ef19172ca4606c74910412ca6417893285df30e4495891b05de245c49187bf181a2ca448984f70c0615dc64d8be38122022c45a807108fa11fc20684549653303465c8735187224ac49187bf17c6247c31986ad05de0b242808b290ac1303661c892b12461efc5f1891f0d5a1eac688891b05de0b2445a8071191620bc499882510421d8c407836507160ebc1d48901120a30341498d15122614046618d010dca345e227801100260fc415987a69a2b15dc3ed4c8b987224ac48d882f126634441648c8b104930e668882ef059230e449988250fc61f7c645c8210ec60f144074c638122023c03780711972322c3bf4c3985de344448d8b2b12461f1468a89170c0a1fd440e808f011a0e5c61c8c6307bd3456048808f0e6a1dec65b871512461cdc4934c39811e023461c4d13868223f2688c05100aa17f2687ccf512012f8e028805517c617f2686c6ab0d663432567c6db159d3436567890a9a1713dc30185770a892b3e048808b159d342615187a69a0f) (ReplayFast.packedGroup 6 0x34ee6b0865f15d234e45ee8bd91ac2214c32f8a851aae0fcc2b585970b3e204440785d70e4a27bc6a789d1128e13c45f84d399ac2197c3a48c0d16561b24411861f0aa61a9c596c03516592f7638a87431a8a203a5ecc65f17b2165c6a9837b1aad2f666b0865f17b22a0c69f8d39006600d41dc8bdc95071d445414d398f7234ec6a48d3e97b31ee46b088530cbe355c1f98bd90ad6204440786e30bae12ec3f084eb065634dc69c4d618c3a29f269ccd511a9234c415a807f0c3e20940be887309da358463a8d389ac335444d189cd13a626346afc7fd1ab31f343cf4d39938226ec4c584f10f9a34e26a4cd3111ca236447488d11a92231269bc2850ea21df25eccd570b3e165c42983f3101e1c9438a87090cbe2f643a48c0d0d92208c2a987e10d421a9c323803504ea0bb40fd4bd99a9e34c46ae8d59104a29f469d8bd9173a0f0469b4d5d8ea2356e1d888229ab3187c30e8d311a762f6603f88d9117a23a446888b917b22a826abc85307e6203c39288110bae197c3ef87631042208c30a861d0c3e354c6a783b100fe233446c88e111ba30144684d379a6234da6a9c501179e352e01180270a7534de68e8d4a980b16042788c7490a7166c58f43f39a8a1d443a787430cbe15041f988530c2a14242f78825176601fc0bc817d0baa15a45adc3ed0935214e1c683f31016175c6a68d450ea21d3c15a865f10a6187c03f800b10f2233446e88d903962b9c57f84b711a21eec2c084f110ea31d447048758daa19f2429c65f0e9e1d4469d8365104a2e441e283b30fc61f8403f85970daa231445e88d111c20c1c65443f38cbe35143a787511a761ffc3e8880d04ba1c94395876310a60fcc3f087df060a15ac2cf88751aa630145ad88e11a6d35561e088249aa7185428488250b9e05e40ab8a269a9b1b8c5814d3b85220a541498d3a980b1f443ff83f30ad61d0c3a488751aa62d6c50389ef1a9a28225adc749080a2d6c4f88c0513f9354e3e887ff07e61d244ca8b5b132d351632f88211046187430f8d449aa30a5414989889a9f1eec3dc89d09a9b1f3431b8aa09a972554698896512be259c4ad8d498f9a2a826a3c5010b2e14e26a2c3b1071a0e3c1e3807f10f22cfc031880d1a8712cc3bd465f8a82023c04882f71a0a31dc406891f0e12197c65b877d1246217635586e311fa2adc66389008cbf1c2449386350ec61f7c2cb885d17ce243c3db865e9a83248c35586e3198e23f269dcd3b1a7e00cc01a8c6b118934fe03f8a851a2d34ee46489891a6f01fc1e08d178c3e20925adc80d0ec61f8418287090e921d0c69887bb10ea1abc5ed48758f760d945f0893c87e7214c3a8874f0e922d6c1f98d17101a1d8c6458d370fbe165c4f187490e9e1d441f9885316b6345c4068c8b1a6e1d8c3ef859711222cfc1c289a50b4226e43a189e50fc21c246988d3b0d5e331c4ae832b131e1f3443a4d3791da279c03f85010a7234dc29e4d3b87e6214c5ad8d17101a322c38487490e8634c43a8874f09da14e429e8d3b0b2e34dc69ec8ed00fd34ee1fc89e70b4226e435786569a6f01cc2ca861f16a22094692c17d0ad1345e3a487431a620ad43a8874f1396275c4ea88d1111e274c03f880d0c3e1d8c59f88250fbe0e141e0817d0b36268c4c687cd10ea13b4439cd170ad10fce3a4874316b634c442987510e9e21cc4ea88d1111e274c3e5880d0e562cfc1c2815713460a543fd83f3139a29be27b879e87e729bc2e785d107e6126a439c7490e8634c43a788731a4a2032698c6330c6a2842692cc8b0e56140c29e80271a322cfc689c1570ba521ce39a87490e861d3c429880d1a4a322c3b1870910e614fc6898a13114228443f085a1167e0e144d68d33132e0cac5ce8d309a671f3c43a4d3192ca34760da86589a2715ac68985a11a3a222c44c8d2d112934762d087cb0ad62cfc1c28d1d13e6269c3fd8d329a3b1f2c69c8431182e180c4ff8d371351344e3e588a9143227d459f87f9070a34cc4d848738e6a1d243a1874f10a62034692872b0ec61c240138b3f070a34c43e58d1d1a261f7c50c8d3b13e92136439884c9a27344c69c85a1143234ee69b89b09a73270c4d08d378ff234ce14a879e9a63009c1fc82b514261f7c3f085a10a4a1084008801307d61e9c159832b173a195a692cc8b0e5613b43c784f70a7a009c59f8d190a72055c2e98d1313e2347621886af0d0534661f4849a9a2727d42d089ba9917008c0b08b3e96b7214c3a887430e92282c470889d140e28244e88637101a1d8c59f87df070a055c2cb89ab13c21fec14a87cb0f3e13b427b89ef14de173a429c7490f021e1c68c880d10221d8c5ad87bb0f72282c44e8a0710a627443ef8b3f0b4215ac0ab89bf13f610c42a286010c062f444f74b5b902220343c38d2516b61edc6898d1d19152d6e44e8b5b12f934964548b5b13053476406876310221d243ef87e10ad6168468e888512fe25cc4bd8b3f0862055c60b86010c062f444bc4d1d859a0e4c59f80271142222c44c853d0862140c60b8603112934663c387510e9e1d2439a88f1143e2854506807f0f6e1ee44ec8d19130a349428189f71a3a15ac2d089c7140634b62188d2b8c06305a693c0ab021134963dc89851a3a1edc4ec87870ad616844e38a030862305c300860313ee173c0bc88249a3b1e143c087e30fbe)))) (q (q (ReplayFast.packedGroup 6 0x1dc00a403380660052027c865009d00064328000909721bc431484390de210a41dc871107521264388856908321c4420404f9096013a41ec849009d000641e8000907720ec0004a978c962a5a550c63515412a960138aa48cbf1abc32f4bbb801a2eea5dcc00d1771130e3e584c294f700ac53d41e1805a0782591c08d164535be01b8d6e999302946644bf7862e2fda67cc51119f12efe01b8bbe86e71ed41b94d8d8c7a36326bdc7cf1ae132962d08ca497a70aac5e94d49855635ea663c3251a91308e3588cc6978b191c5e24a938f6e308a13fc08704fd02e63218a928037006c05c41e5805a079221bc02f086d102600f8408952b191c54a403d803200f2270c08909c100fe00c803e816f006c05b4db9849a36e26f3c33316b136261978d8890e702444394b51806e2d425dec027177930863688c20976f009c5db4bcd80662f3222ac03708a9113601b844c88a300dc2284453806e114a227c037089d108e0138422808f00c402344eb812213aa066c0230199033e01180ce81a3008c06840438062010a022c0310089063e046818e952300dc54840fb806603ea07ec03301f90406019810081ff00cc07f41ff806a07fa0fdc03503f5040e0198102883f009c20f40d38046034a0e9c02503a5080601a820083fb00d40fe4425804e1092210c0270841109e013842683a300940e841cd804a07320e7c025039d072e01281ca9b3302346cc4dbb804636ea68cc4ab1a312f560138bd49bcb06e40e182409bc715fc5384de18c7a1c7433b4ddf808204aa6cbc4950b9532ce24a870490c321841d489db1b2e0cf46594d9790c20ea44ed8d97139d3776218860f09ee305a6cbc82f1b2d376e38a880e9bb30dec59183e09baf06341f04dd589ae13243be4dd38eee132c3bf4dd194e224fa430c28f10c132ce69f89d690c3218465989d7160236a669f89da99672c144304b039062273a52fcdbf13b521864e98dd1136e21843558cb31606275c52f89db105627641bd8b4094bf21843558b0313ae2344487888f1046273c52f883106f62762659cdd1136e21844e886ad13ae0cf46598da89ba3218435986af1ba1085e10b84789b4b01040964a5f87b20cec6d287a307b20cec1ee8d991b4a0d7c157827314be1bc46e34a5f8cea19dc52f8419038a018a6d5c1d51b5d36a66d58da9139537464eb89d11b0f0cf46c94a5f8cea19dc20781bb14be361c00a4dc9838a19da6c7c15307b5363638e86ff095619d2430cd8f131a21844db8d4d13ae1f0c6e48d8d060a0cec197893f12ea164c5584dcf89ee272a591c80f164620426e6c7170e32018a6e5c23506b5213622584d880d721340354dc9939e276c6a689d7121e20c44ec828f06f60f641ee833b1b3236941af8823055e09cc3a1880f1b8f09441204cd1886233421b9c0b106e60aea6e2c60f1b8713dc2a24dc18bb627326dfc82d139d36f63bb84b50ef936c60ba83de9b5f0a4c3e780df1b6136b636e87e49a7f20bc4e748619b1e263469f8305067a275c19d893f065e21844ba4da59b4a0f72430c7af0f86273c2c887da9073013c41c886096ab2d541ad4d9b86f6203a6c5c30b0fb534fe6c7898d1a7e1f3c6cd893f1b5a275c6c5857f06221f6a6d6c6e70fc136a66c7898d127e0f641ba89750612353c1ef818506ca037c3738da91b5a36ba6cdc28f07b20dec4ec89cf1b3636ae3738daa9b7702640aa80d09b7306640e84db78082048a6dac1a1033e0d6a6d9c7a30c7a1904120835a9b630c241724daf852608a40d582b89b5b00e40854dab8b4e1f926d4c56b0fc9369e126835a9b4b36641ae4da3847a0d6a6cdc83113ad34fe6cd89d71a7e36344ed4da187f2197269fc9cb11a2243c41188250c3a1d4469f4d9f8c2a20a26cec5090f4d366e65989ca9b3305bc0a9818e9b1f0c8c6c78d9793ae365637187e09b271b743f04cb38dce32ca3f3c6e70fcd363e19182a905f607b458988d1121e363c4ed8823104a135c0bf807e9b2313dc4e64d8f8646363641589d9051e0dec1ec4d8b8f561ebc4e889751b13071c5ac4d8782720d726c2c4190ce929861b1835b02ae29825a4c729169133260538cc89b0707c417d4d819b021f243e789ea9b03263c3e3899e9aff1f043e1898e9afb285c3e389e29af707dc1814d798a0617ac4088bd11aef172c12e8157150e018a6bac7870f0235c26b9c17d03022a72629c64718a535c606f857d0a9535be22684c709aa1de26b6c273048135ae2fa85f300c535a619687e29acf15b46374d6585ae0b4c0b080ce9a930eb407682fc9a731f3431b879e95332a64574c0270cf121ce25a84ea8cbf18cc5ed43f38cbe34e41f9887315d200cc01a887911822ad46ab838b1022203c5e787150e5a2cfc0b1872511a221e400588e1039a1edc16c82911a91358e31b86849aaf1b8c62d4ae99ac2197c57483b10cbe35841d9807e9aa706ac1064d45837619da69dc4050bb22f763db851897b30a6c5d9c7cd14e52d6e2788cd8950b1f3434148739ac2197c2a086150a1220944108b6d17661d4403f817902fa173c2ea85690bde2d6a1f9cd391ac2214c32f8541056a0fcc30a8509104a20845d98a850ea201fc1e0817d10e50fce15a8d3910a62f745ec8d3b0016003443c88e10daa1c943f087df101a203c2cb8165177a0fcc1c185f910ea12cc0e5821b0efd) (q (ReplayFast.packedGroup 6 0x7e43544f3382aa02640664f3182aa14f2797c6c5165d3cb638d881298170a541b48c0a83671c440d94e8b85363a2a795c4a909d53ca64808009001a002c45c4f278aee27aa6e0c5e31b813c9631d8b449e47106c5d54f218a0214ea78fc6330d62197278ec00b10dd3c6e00588cc9e331b5456b4f178e6e284a78ac41b0cf93c4e07881289e23106c29b409589f602542a440b5816a0afa787c5090b3e3aba27ac4f5015e1472786cded13f53c2e32186a89e1318d44c04f079022203c3988a689e0b101422e4f038d962cba780c73713fd3bfe36b87769dfb18ec743844915313bee200851a9df3067c11f4edd9dba292c5d14e918b4e3a4277bc4ef13d53bd66418a0e9de7167c6b44ef185560ab44644eef81e23baa768c6091da13bb62848ee903ee15a43098eca9dd7167422185649dd307dc2258eca9dcf020c04382109dcb221c440888b0b4e2b4a771c59b1cf13b86392889c9dbf0cfc19389389dbb17c45d24edb81663b664488ebb11013b5e1b381b119193b562d38e789da71b543f04ed189de1522767c29506d202d415d4ecd82ea0f72765c00d001200d2764c03b041d3b0e31d87131d853b1e31e871f0cf53b1631d8ec38d8219da760c4490b5d35e60da8c8c9aef20444068d770b9d344e2f58811101a09742818d1b1af2344c38d872f00c6055c0b085d30a7a3afe2678d189a2717ac408880d04ba140c68d8d791a2605840318a870ba602647144d1384ba140c2f58d1b0a7214f42d084b90842018c1f48d12984f31d44b941ad835a06c46134ebd8bb213c475c44f389e613d44194ebb8b3e21a2093c0f1024d3ae62c28bf09d6f165c3ef4eb59242238c4234eb38d7e26fa758c5010b323abe07885629d5b07740ec8a3c9d57166429b4ea98cf219d412d81ca9d4f2f1c2754ea581e20bf2751c1df18693a8615d836510293a7e4078a871d3b05942fc4e9b83f6004c0cb8a989d3313bc2a24e979d2e273c2b789bc9d2f15b42ba89b69d2b18dc6994e938daa19da748c6db0fbd3a3e19f87e89d1b0c1c5394e8b873a0b8a744c4d508993a1e31d86c30d413a16282841507ed3a0e3d182fc9d0316946b44e7f8b4a21a273ec18507bd39ee2d08e798d9e1f7a73bc6350f3d39c673885f50be6292c573880e9ceb27ec4f0860313dd245e48b800d0012002c4314e73865a1f82738c80d10220e3c5254e6f855607f2434c33f0fc5130654383f7097212dc4064437805e130421b800110d139b64bc860312ed39ae4e789cd0c06272a734ce69061e0c544b74e6992a60c2c4aa4e678fee1fd44d34e659cca399c4f6860f13bd399e302860913b9399650289eb0c0627e2117c22f0e05398e29d83e70ac9398650085db13e9397e30e861f0019397626484d308f9396e71a83f10ac9298611e8a609cb3032c1c482d49caf037c2a64e559caa255418c89389cab0c4418789349ca7266438589949ca3283c35d896c9c9f05d40c74e4d9692018c725c41d0cf5392613982770351391e0fa86a89c8b373437f4e4380fa133c720c707154208fa71fc6cb0d4138f63f887ed135d38ee26984cf07ed38e602d80570bfa346a71bc07300ee188a71ac03700661592719c17f020138c62be8a709c5f134c22a4e2d8fde1fb44f94c358c6e1f1461a4e279c4e38ae50e870b141d38a60bd81449c4f28747108a0e9c4b0adc48f4bd79a622f5a711c8c110e2388631a865695d300945744c29941e25b450b899f0c661f346144e1f80f218a270ec02500460b5a70dc64b0c4b0a943d346218c4a01ec3104e1980ee01cc3144e178fe21fac4da4e158a0a19243d34e1382fe03f2708ce111c2616342c989449c2726f42c8893c9c2328044a6858f138937ee20684769bef37ec6fb4e0f82fe040a706c6450d41382e15287a7033a0b4a704c2d505b60a940e640478116011a703c003000a0aca702c94301be26426fdcdfb13be15fc4a24e039c0217f429b4e018a76058c29b4a59854e29626ffc0f705f937f63f787f1134d37ee2bb8591128137e646c8577002937ae00782a71bd537de50089e70af225326fac97b12ee15dc4c14df380be05126f8c02500460b6a6f7c037006a1aa22a1c54305c923d60cc88f49bdb06d45574deb818637a616b82d504b207326dcc4210a6d2eee2d086cf0fc92ee624b83f696331b6c3f24aa18dfe094438348f5849a072a478c57914e106ce0d98aa691db1edc550465f8f6e197a474c645177523963228bb891c315bc64a48dd8de6203200ac8910029234644788d0918b221c46248ad915a238246cc89911b9233645488d8919322c446648c1914a232245ec88b118122e644288bc916b220445c4895914222d2438c89d10e121be441886e90cb22244324863912a218a46ac3a3163101fe43f807e90af21fc42b4031804200c243cc0251b71011e01080468087008402140458042011201ec083007900fe041803e807b00a401e403f805200fa03fc87900fd0036006807e8017002c03f4009801201fa00ac8d5002923464688014918b231400a48e191e2005246ec8dd002923664768014919b23d400a48c991d20052460c8cd002922f64608014917322e400a48b591ca0052438c8e1002921be45e801490cb232400a486391b2005242bc8b5002901d603a801480e701cc00a4037806e005201ac035002900c6018801480ef) (ReplayFast.packedGroup 6 0x3f3e3dd8291000e0014001833d19053f2644588ed1f6e223c7e480b311023f2e2cf8e8e9f931e8c574889d11da3edc44784051132178c2c0851a9907320c4374fc58daa3cd444e4ee581661eec15d4c6989de312e2b98a7091db31a43f18c69112222640018005000e312c45688ed0bae15ac7e4888f1f8a1f8477286e1113a2e6c4454fc98ad631a44488899000600140038c4b115a3f1447685eb0b42218c44584f7183e3f2a7e3c7150dfd31a64488c6911621f1c44c8003000a001c62588ad1f8a23b43d28fc90bd6352c2d085a510c6222c45a84f70ad6001c002800314e2327c2a288c5114210a47e34fc99132223c2b684ef1f8a175c3d18007000a000c19f88b51f921f74574889d0f6e3f3c75c88b89f9f0a8453888869f932264447856d1f8a001c00280030fbe3b9444e8b9b1f7f1b8445e4ee5911e13bc32786db1f9a222a634c8911132000c0028007189622b47e28ee50552221c6348fbf111e289c7e0c33f11013efe4488ee50552221c4768003000a001c62588ad11323f143d285eb1a961694431856b19e531a64488ee511da000c0028007189622b47e088991f8a1f8c2b58c69112a3efc2f585a110c6222c27b8c9e9f7f015c02d85f90c32186c2e0807f0776208c1bd827306bd31a60018005000e312c45687e30ad61f8444888ed1dca0aa444382a3117222647e285d70d861b3c44e888b0f723efc634888e9f7f15ac0038005000617ac2d2886319e733cc45a4ee59f7e208c3a48ee49f8f1e8c17587dd0d493b960018005000e312c456889111da3f0444c8fc50f4a015c02d88951dca186c7e34ee59122001c0018005112a1f2c4768c4b115a3f047df882309ae2224148807f0c461d6c2f588a5111e1fec31b84ef1dca0a8445c87bb0f3d3efe0018005000e312c7df88ac9f8f218c2fc84f71a9616842b58c9f11153f16300860911623f064128fbf87520ebc772ce071f723b92625c89911da015c02d87ff189617f27dec6af0c6628fe2188a3e9897312c41688b09897312c30c861b1a37357403f4c4b8f4a001c02d882116da20943a8874f093601fc0bc85d491db226444887a5000e00140018d1b111e23b44568c4b1f7a3c6444e4fbd8bc615b42778ad70dc233644454f35800e001400186e3195221ba529c40707fe294a625c8910f4a346c4478003000a001c47688ad11323cd41b28c4b110a0ccc3f084ef0bc61ecc15188890fe21b84445856d0f46009c01288090e1219ec66c889c98d31aac3e784ef000e00140018519080a227436186dd112a21bc2188c9f03be18046348688989722643d28d1b111e000c002800711da22b479a888711220ad4159834f068e20b445888251896180419f8a271169312e44387a51a36223c44c889100460084003805b0006209441186011c1e135c51388810246062c03f86230eb6312a79ac8871122008c010800500063b94159882d11620ea441288230c02383c26b8a2711020cfc09183d9031609b403f4ee5866637c2513c56d09de29c2476cfbd0f4a346c56b8ad311da1b842d548ed901a1c2456b8ad3064e3efc45882a911121fdc3d28d1b111e0014001800705ba226444886090f8e15b427782910f4621fc02c805700b604142d38ee51f82289c7e285cf10c617647e38fcd11da197c7e488c11142113403f87571e693f360038005000622743618fcb993e22527e4c07d0522001c002800311da197c46088a10eaa39027e3c003000e001443184810b693f163d286210c523f0e26785d29f83008c010818b01da048a7dfc80d1f7a0ebc56b876310453ef67dc88109f7729c445a4fb9800a000c1c5837b05653ede3d285971a953ed63e78a768e3f1c7c38e80629f67032416a4fb180be01743994faf8f96152a7d3c7cb1f4d3eb62188d7a9f570fbc26384549f530e441c980629557203c406839107262aaa5b8c80f101a19dc0b28b709f4f10c47d2c6b70d0d3e8e68985eb102220341c183850972018a7d0c4ef0ae63da27cfc3e708a931ce639880e9f3b0d7412783629f3714ec4ed4dc799b60d841388dc69f33071c33b4f978cb21e6c15c4f9586420c7c6fb484f909e1ff44d44f938fe2213c4d44f919236002c00488d894a306bc5284be58c862f927c7c32105f53e363dd836b05753e2e1988b589f1305dc07d426585c609941724b118a7214ec0b28b10954739645514f87808211ea337c66f0ce212f2720c7a31c813e16005800d00653e0e3a086a29f0315942698b509eff164c2be89e69efb10745124f7b8112020c23089089ef30a341ee4f77851a1dea7bac0b30211049e19281269ee7119c1f384209ee31b0c56b4f6f8156147a7b6c029005a338c46f4b078e5e2c1a1b4cee7036a2472131c211041a098c13f40b5852a0da405a4f2f8c763cba7b5c5011e213da6059851e9ecf1b243f24f65841e0834123827e9ec7077c58d46398c7207643424f6187d23d7e25584209e4b1b14792445b8862116a7aec84110793d6e27885189ea310ac7a84f598a02165429b4f578956174a7aac6770cf61b6c20f4be186262f827a9c41b0a753d4627c85449e9f1b0c3f24f4d8c621e7a79bcf370b953d2e38986749e9319ec7a3c8f50e093d1631886849e87144415687a69e831b0431d87250ced3cfe50c863514153cf606a82e29e770aac79cc64b0f4d3cde0bd85d29e6b))) (q (q (ReplayFast.packedGroup 6 0x13b441183b1076601fc30c85131bf23eec01180211fee20442918129079a04927fbc02300420f241e281229feb001400180071fb622e41498fc11122015c02d8823072e0ec41d9807f0c323ed44408e7f1fca17e41e488109fe7221c7f888f1000a000c0038fdb11721ebc3e1829300b21e9c411863107520ec41d9888900fe187430c889110c61ff45374ff191e220827f6c30506160c1c4548d9511052fae2b685851db1038e071854891e3221c7e88beb1fda22140038005000623c44668899000e00140018fdb106222b268bc3b31a2d3fb6003800500063f441d98fed1a2e00527f6c007000a000c4438fd117d623c44668079004200947f686ab0e92225410086b511060a3c1114fef975622827f6c005000e000c47888cd0a8237e43d78feb86163fa63e187da9fcf186c2e548f18766001c0028003104a180430f817f02ea22644488fe511e222d27f2c02300420cfc0914f8d81663e325f5cfd117d63f8e1d9882497d7001c00280030c36187c5f54fe189da1e9a7efc3a91fbb0dec1ad4fdb80b2008c0128fd787160b627e7c58d113138e602c8305061637c2703c059060a0c1c6f8ce1d11092fae43184f711212ba61ba835a914b16742b148078ebe01fa174c1ed07560c02161c23b0e01016602c8007000a000c40388cd05221e947ee88b11fae2ba446882e90e921d443a78743112a01fc4528637076620940ba861f0c3622444318e3909ee1fe45f582c311721ebc3cf4beb87ba1d9c40742e9800e00140018821104606041cb82e91c0e0ec4443833100fe22d430e8fcf11212ba67ee88b11fae2ba402c8305000e00140018807119a1e8c01380250f5a37c444e8beb0cf137c60038005000637c44378807119a1eb47ee88b11fae2ba402c83051f731aec3ed4df19fba22c402c8007000a000c19783230676381c44382b3116a208c4128a830e9e180403f861f18d22242633c6bb18cd2ba600380050006201c46687a5004e008c2b5853b1be2223a542c7411e0501660028007000601647ed88b080b32a1470380230f4a000c003800500b223446a5856b100e233454288b90042208c41287490ea21d3c44a807f0f7e05d40bf8123116a0c5c5748ab080b32a147ee88b100b2381c41188250ea21d3c3b38db100fd381e1d483af1c0d01667ee88b11fae14547dc80589faf001c0028003100e23343e187bf118a22847e9c3af16013ee602b805b101e20347dc8fd7075e2e4441187510bf2186c03f40599fba22c47e980050006001c54288b9100e233402c80571fbe0c541858883118a0a3c15483af072a0f627efcae9000e0014001880715622332633c7af036a319a7eec007000a000c7edc807119a20bc44c4fbf804200946794ae9800e00140018807119a1e8c01080250d562ba444e86bb1f7d3f660c0817b06bd3f5e02b805b14fa18642fc4fd582fa048a7e9c007000a000c40388cd1be3160c44c4a85950a22c400380050006201c4668df1071620ac4564fbf910633ce1478228950b33cc5428d1b8c3a187c68d4a8599e60a844438007000a000c40388cd0f4a1e8c41288210e6a1d243a8874f0e86225403f88a502fa18dc2b185690852113c2368ae9113a1ab45424cf399e6209441087510e9e0ecc03f4cf391223efc15088871be2008c01080031c1e33cc7e7888102460f244118fd18ea21d3c03f4fcf800e00140018807119a1f0c14880df06220b8a679c6011122001c0028003100e233401180210c3605d46fc8863024633ca7dfc2a1110e0a8c4448df1000e00140018807119a0e5c1ce88b10716208c41288ad0e921d443a787430f52225403f88a50c3e186c31b889110c623b627b8d32900f23b4403888505460a8444488871f7e0e5c1ce88b1104620943a8874f0c3e01fa7dfcfbf100e22141508887054622244768007000a000c3f087e31aae1b242cf886f112a22d47e4c30d17b13efe403833311093ede3508edb8d4a1d340fd4c8399062272403c8ed100e1f7c0038003000a167c45a87e11f6e223c3d18ae9113a0c140598fce858306d41604807900e3f225a9c36505752c860ef87cd0d09201e590888b0d56000c0028007100e22b44768fb7111e1eec2a084051db202cc5a9831311061b4444a86331db53cd6003800500061b2437188951a5e21ba5a9cb21111623b47db888f080a1aac0018005000e201c45687bb16a61b4444a863318e622d40598edb8b12195c384880d0bae146a639c59f06821f8a5a9cb21111623b47db888f0d56000c0028007100e22b443781b5080a1eec1488ca30e1231ca590c003000a001c476859b0db61b9c3f1889d10de06d418288ed1f6e223c3dd854105223b6c15e4807800e00140018b211f7e23b47db888f1fa622742028fd116421aac2a08007000a000c3f18b531db20cf4059858910de32b40da88070cb52d4e4768fb7111e3f4c44e8b5316420a4479a4fd38daa2c827e8cb2111da3edc4478007000a000c2b5859b0b3e222c45a88990166178c6568fc98daa22727e0c8230c3e18741d8807e96a73f045a94f13804600847894fc1964223b400380050006167c45a83130dc6220a590c8ed1f6e223c3d18007000a000c574889d1f820c143f2856b0b36167c44588b5113210140598b209f831e8c574889d11da3edc4478fc90b361f947e880b31f813f464768fb7111e) (ReplayFast.packedGroup 6 0xc0c3a881fc8a27220400b8023111215040128059000e001400186e10e863f443ef864d078216843d388250c36144a440cb9b002d008e0018007000a184444588891106009444e80171fb622e40118305064e221446640238006001c002802311a2223c6f88880911f001400180070c223f6c45c88b51162233418b888e916322242a0801700b200146a587e11f823f1417e86c91f75223e0038003000a009444e86111fb622e4444888b110622163e086b91561008e4458025113a001c00280030046233435c88890f821edc4418885060a1f6a442c007000a000c0118881919a226403fc82f00fd008e012889d080a1edc00b8007000a000c01188b9110a220479a8e7280ff01fc4584885800a000c00380231172009444e8405111213bc3db88831ed10b0605982c08c23000c0028007115a221444c8017075e000c0028007115a016441888a9064e352c17d861105f922260018007000a005444c80171112233441788b11a362e42444c0050006001c00a801711120c9c447885315ae320c4454e1d8dc61fa2441c017000e0014001856b1106220470e8ed90029387600380050006387446685411bf1387644188810ad635a400b488391063d3444748838ad6220c2b58007000a000c6fc8e1d11513fc6321875705853fbe3a988229fdb1b3459b42c18d7a0b027f2c44f0ad13f3e1cb88249f9b03e41814611904620940bf86109f7f1b947df43cd879a07f203fc01700b20ebc5c8807f02fe0bf203fc01700b20ebc5c882fb104609dc03f43cd84ee0f327e2c005000603f403c86c903f93f0600b805900060bec17f8f21875a03f2641c0050006001c64188b9004a227420287b91e690b060da82c10f362aa2770c5e31acd3b461dc88229a5713dc6954e1d95a6005a6f8ce81002d184600286111e4101fe26b807e9a271f1c7684c8380b238725f5c4ef0a952d4e2e584d70dfd28f630c8828804f0c940788b12804b009c0128a3d000e00140018fc1119a2d4c4568beb10de320c6898ee10f52302444a4b53800e00140018fc1119a009c0128b530e4a21bc33e8ec51a26320c36b889511161efc7e78df1156222e27e0cf19002d3eee13a81fc9e4309dc0fe4023802e0164011802506420b5a789c1fd06053b860038005000637e42b580171106223c2c588811db30c947894df1802e0164011802506360b5a641c059060a0c546f84beb802e0c8c36c8fbe97370ebc4114b538e4a2faa51ec6c1175522861c082d8912313c42ee851c910f1664790486384760d8a403c7f90f3d18463ae8806879b09bc380405b84761c1a02bc611085a1512010c6d10fc9005e00b8003000a001c45088ad06f62e6c45488111b3600946f388b9079a22c444380270046226451e8021116a015c29d8501112215e4431405786122264149805900ae001c002805b0006223c2fc87bb0166381c00a85090fc61f7c3d3833d0cc6320a51ec89906f620442eb8d9b000a000c00380251bce22e4149805900ae016c2b58a3d002a3b642cb859b0612223c2fc888b016614243d38b530fc20cf44378ee1195b02cc1604b538cc632b444e4a3d8ad60dec4318881067e16942d3888f16a6222a431c6090f92001c002800301be381c4688a3d17fe218a7a6c58511312fbe0c2827d17dd3bee0ef8dae9c731b6c57c4e078c12289a6a5c6e31f7d344e01380250d561ad47f74c6d8f920e8406d82e297d7009c01286d90cf92e6e1e688768ca71ebc28f82bd0ca62ac251ec027004623c62f5887d8a0614f200bc3cd002e21f2215c42b147921f600380050006233443bc899105e22c200bc003000a001c45088ad079a22c44438fdb1172226400b887d061221dc00a887f11a222262cb88838a02352a43fc7bb1d7921f61e688b11132005c4408ed9067e00842b585a70b4a222c44785d911e1005e44383cd1162000c0028007114222b47ed88b911121fdc14d87c910fe218c689888f0f76005c18483071db2220c2778b05112a1e7c6c386331139005e0018005000e22844568887079a22c444c887f10c6344c4478beb1fb622e4444829b10fa005c05988811db20cfc2d3888b16a60d947e287e096a720442eb88f18fc213bc3048b9b1f9921f60028003000e22844568fdb117221fc689888f110e0f3445888890536016401088b510ee005428487df0f4e3f1459586d506ca376c326487791120d9e1ce829b1f690086011802100060cfc75d812d032704a40c58102802f226445880171db222640028003000e3f6c45c87bb05362d4c5f580050006001c7ed88b90f7631b4408401797d6001400180071fb622e43dd839d05361f2415d83651022175c75c829b0f760aec1b382bd1d9e001c002800309de00542cd888b053621f443b801705c2064c2798efb108922861e68885916220b444c43cd910e01640118007000a000c01288f11fe20f344568e07072e0ea41d883b300fe22844428e0f85ae0f1416c48a18006001c002861910c6187444884f70f9e134c44487f105361ed47f688a111823d3472148a185361e7c17086310c6e075435488a09c0f23c4411452389ee378a1e6c8f110463fc400188f11f82383c44383cd1c7222a400280071fb622e418488811fca381c4418b05060a008401283b104020f3c10f43cd910e23c47f88fc11122000c7078601000e00147fa88cd1fe6)) (q (ReplayFast.packedGroup 6 0x344e2b68d12a077065c0e650398f9218cc3588a889a1f1edc3dc8d0f121d40de1148227206b065c0e8503387da113a818c50d0f4d29de3e48a76a05f1a64292841515b21e9a816c60f193d40ae046808b00a204b4095809701a139be17e8e6f060140a63d98c6ea04f1b0c3f050258a1e1e9a811c6db121540861918d8294cb1444532501f83820b6280ec4970b953f7e16b8097175135e61f884549a473d6422a42ef8bd60bba682c14306c13306202890a81a7048406941d983b220ea65bc57b193d318e32f890a97af1ec45eb4c3f87d61092618c1430ba5306e048808f0e121c2c6604c0187d610825fcc08f011a2fe234cc699180224bc618892b0de6217638a880c8d3330044978c3112561bcc40687a11a0a1a64499885d0ec61f7c712888f121e1684445853c911f306449183f31226341448f87b718c52176600892f186224ac34c89331832248c68283f31226306c379880d0f42024404788210efa1804370890b0862217448d8575111614dc74c890e91170fac447485d986224ac600892f0d3224cc1f989131832248c04780910efa1b8448584310d5620843008d051836247c2b58c650f0e151234ccc01125e30c44958d05123e1bcc40687090c620244045805510ba19145958cb70d9238945f386991116243c21287b708f230fc485488b8f421684445485d980224bc618892b102e341448f86f3101a1c24048808f00de01c4491876110ba1df2618cc1d180224bc61887251a462032618cc01125e216c406870918ee30c448f87ab124630cc3d086310122022c037806d00e22d1c7948c2311fa195c32c83f917ce14dc4878835121633b6372847e986330044978c770f4601bc036805300e219fc31d8647180e247c16482410d9a1eac40888fd06ca2fd45a38fdf1e5235e44834c018122023c02980550ffe337c4998c310c8618ec3998c00986330c46734c3b8d661f6a618ccdf1266248c318808f011a33bc48287cd19e230c44808333164a355c1f083df0fc223f41ba83970d561b84483890b187623e42cf8b6b122530ee14d87cd061a0b82618c9230ffe023c046805300a20ad461d8913186233b4667c3df07520e52618c85312163aec47c8cef120a33c43e68631067a23f435b8c3119de24141848293199d30ee4918cef120a33c461d84ef121e39fc6d788f899e3023c04581d503be23f419e86e3044d30ee6778905011e023461d83df104a0cfc47c8cf10c0229c261dccef120a0a4c15a87ff011e02340298051072e0ea41ca8c3b07c13356149829519aa241280dcdb503f529760518a5ca033028c081501788522f9280ac0c90a713e7e23e8f9f08fd404e18d82d4a0230a3c3bb500f8dc60cac3f045438f9e1e742a14f5f94723d7a806c989136a3a8c4d7500b85fe3eec17e5009847a1c12801c2d705a60584801500785460b4c1bfc37d06fe018a802c2a50c820b5c16986770cf2058425c900384ba018a800c2af056223127ffc3331dbe31fc4b74ffd8afa327a7fcc5011ff13fee320867a9ff3165c29b4ff78a22143c4624ff5897605940314ff38706203a7edc58715613f46525839310213f160f786a283671ec40d94fc39f820f6c0c480629f830a341ec4fbf96663ee468b8faa9f731d7c6ad4fab920a002c004800d11893ea6147877e9c830a9c32182a51a960a841518e4107da1a8435486cd03f53e8e2818fc317a13e160518e129e9b23e4005800d001222d279ac2930f9e1ee46504f0788fe3eac23d4eed82c20332774c973193e25da5ecc9e317b2269276ec47317793b66047808b04461f7410f4aab80de01b403884ed0a06151430189168007000c5554ecb80063e8a551c003154539c60018fa89cb7000c7c24b0780062c1a38fc0030e3d298e0018a629c9b000c7384b7180062dc2588c003162135de0018d769c8b000c7834e3780063b725d1c003174538d60018ee89c33000c7654df180063bb26f7c0031c9929860018a6080eb000c03a4dd9800638da6e6c0031c3135ae0018e4480e7000c0394033800600ca03bc00300ed00d600180349acb000c71a4037800600da6a5c0031bdd34b60018e5a9647000c5914d1b80063762641c0031ad52d260018b48979f000c6e64ba9800635925d3c003179d2cfe0018b3e95ff000c57f4ae780062e9a54dc00315cd29ae0018ba894d3000c5344a5180062a6a031c00300c5292e0018a4a9163000c53548a98f8230cc3ed489d82ca05641af48998006215c57f488f89721082445c4210a79222627b8d2c910b12ac24c4883903e15a2440c24d047d21de25d880e8c230e2c0af881080b30e2c02c872d101d01661c580591021144e0ad83dc80b3000c02c831b118a0ccc46687c3066222d4197886f060a215c1c58d6b11b223442c887ad101e1c947dc8870880f057c0c743ff82b2051a02cc85707160164147828d101e000c59f87251c12058c408405980060e2c59183e0804b190c3a986a880470b5416c83370399005e20383ff14a1001e1d7800586460c02001c0170046000c1918fbe8007001400180070c22144c4668fdb1172009444e8059112a1ab43d5888310de0c5460445138046005c03fc6e115ad0166011801700b201fc454405990ee005c7e9805880ff1b3c56b4059802e22242a08059000e001400188990a26233403f832506462e441d78e131046) (ReplayFast.packedGroup 6 0x242c35785cd1266193c42d880d0e1231dc319891b00de01b403886590cb61e1c3d583f9125633bc1f98bbb8a06244c48b86031ff92ec62e689330c9e216c406870918ee248c5d88be70b4224ac3d586ad154d2ec65d8864f10b6203438489230c66024404587df08fe2f8c49583f91a1a1eac32b4bb18c9e216c2e6893318ee3c2c4068709124618cc048808b00e21aac370892b0f562a9c32b8be711bb0fe469184768d1b246c487858517760b24491863311ba24ac34686ad0f6e302246ec5cd126631dc3db88dd111e1c245d887de9777243c3db82c9124618cc2e68933125e339c60d8b7317631aac3708cc10cad2dce2e689330c9e0244047877d0e862ec255cc831125520d61b28bf888b3003c22c42c9906a242c36582c8956f003c0d08459832e2ea2164c459059220d448585cd1266041432787491571116622c8bfd16e6308464c890488b320d448582c90b9a24cc66a875308b202ac55b89010c9e0a445e08cb50d3e2eea65ac6cf0d320244045806f00aa1a9423c842500263fa40fd4bc1956e240441a890b0d9e316a5b9c835121632d44898b7317fa30844828bc118252ff641a890b059217344998cd50ea611640558ab71202193c5fe8bbb03ee0a847f4c3211bd12ff666a8835121632d448986cf12360b2448785850c9e0244045806f00aa24145e080df17fa1a7c0fd84790026109266ac2c9121e20d44858cb5122613bc3678ab71202246c2c286990d4233543678e2586421f8266ac9051782037c66a4c1581be2b6255bc5cd126630542e68933156e1d4c16488351216041432787d10d962ae634c8091011601543508b2f087a16b4212847e956f0b2448780b3106a242c2e68933124e11644958ab711fa1b4c6034459921e1edc32780910116015465a86cf12261164821847e956f0b2448787b7106a242c35d9046859320d4485864f0cfe0b24037806d00e2389449587ab156e249c55c8bbb03ee07c447e86bb1fd23ca4823c1b50c6a17344998091011e196438487490d961de27f4c64f0d323c2c52c88569e1714142068cee9573389449589050b9a24cc64c883512162f0448d85910f56024404787db0d562ae256cc29305c92ade2e689330ea620d4485864f0cfe0b24082869900de014455b801100261414206843d1c2a14f43508f0b019a1b4c15081fa956f17344998753106a242c5b9806d00e22adc53685010a06376255bc29115b224145e08c99156e0b92712c8351cf6242a677c5371c4a14f241ac5cd1266306449587ab0e9233bc48d858f0d320244047877d0ef61b3447e831920921aa441a8fe9120937663118820906b023c04885cd12661d243be86cd11fa1dec3848c1912561eac67781f72096196432b8835036a0fe448789010542411c28085030a0e14146ec8820a09717344998c1912561eac3c687daa09300ec18c8cef1236163c2149049120a117438487ab19de0fe4202890f15be1e343e089130a02112456c8659208f193c33f82c9208e14da824c3190f5633bc48d858f1fd1411e5368be699df173449986b9182b30644954b738b9a24cc34c81d516e61aac3a486a296e72dcc4828c9912363054485858f03aa1a6467786a30d9224ac3d58fe89b73246c2808aab122533be2e6874912652dce2e6893316e633bc4954b738c9e19fc16485cd126601bc03680710f5636e48238b7305420aa47949049120d2dce2e68933075e30544859047007636e435c891b0b1e075434c830301aa042c316845f0e922dca824c1b51bda323449783651021411e0ea864f011e022c02988fd208e0a8415581d10d9a088a823c8fd03aa17344998ed9875e2f0a6dcc30506320c5c47e8901075e0a846c14d078b9a33c6677893299ab10a4221854b12253266186831111fa2c144954c1583aa2eea5fec90f0d3232d436789130d4a13bc60a4bc18f9e1f0c4898cb512552eee34c85cd12662e1e3a48b86956f035406f8ad11225173668385cd0f621ee45e0892e8b9b2eec5fe890f0de6193c02880550b9a36e252dc53f0a72141421045cd97fa243c2cb89130b9a2eec4858b0511fa1af46328091011e1b243a0877c8b9b2eec5fe890f0de6193c34c8055124618cc82385cd0022141c210853d0137026c3d345cd92461f1467889131236242c2ba843114b62aac2e64a5b92362adc52d45cd8b4a33c403680fd12461f1448988f9102e01c431486f3011e0234037805300a2015479480cd0a7a108400983e903a232641938b1307be241c0a28cd50fee17343cf84f7122d3266491806f120a08046d78ed91931411e5dd864f17fa243c379805100aa36e66dc9047084214148228538a08f14fc822ce7f164a03326dcc0110a0e36e2678c6f300a201546a385971ff23aec5928421194b00440664c6395a63aec07d4bbb97fa243c5dd885319492eee5fe890f0b42246c048808b196a2eec3678913064e0cfc23e86090f8e241447c84290af2395a5fec91b14b62ff4491806f00da01c455b8b051e5223f436487e1036a1edc1828327067e241447c829319612ff6038806f00da337c4978ab71e52318c31987c5102e023c0468cf107be0f841bd83c30fc2403c35586e111fa2ff44854cf1864e0cf448288fd19e21ac481f4c638122023c39a877b0efa1c243708c62a08711f41f38424a08316947b3503f8c661a1281ec2a11f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x10064b481f114250dce0288b2c85ef002c70c409193b2288c68989e8811f072c33d40558db61f82028c0550122023c028877e811b106c29e405580aa247c04686d712150bd618d8c2085df0e7458d42c9801e07045d441ad855e1e9a046c08d00a20154681891e824b077c31b8fa6811b246c495808d1a41026e28087a6811b049404d8901125602345a387ad05de243a092cc1d1255026e48d892b0f5e339c4978b29011b246c2c68bf5011a0144406408d91520bda045cb6f0b55020615483b905f501c6304854c80df0a84078831f05fd014602a891f0e121c94028406d8f7632c2029c2a117523f7c007900a80a324bc672892b00a6020448380510f16026c48787b31236178c4168809106a24ca028c09b121e246c02885850ada06b4489405199ca24ac038806f00da3ca4028809b121e1ecc48d85e30d320bd44898bf318ae359c47c80ab07f204943d38913121e246c046808b0a220cfc164812301aa344c67841259226015448f891b0d320234045806f00da01c448b8cfb01aa048c09283410fba3aa466987a685eb01c4037806d1e52014404d890f0f66246c2f18699035a3f8475c41ad99ca24ac04d88f90b3e0cfc815408180e201bc0368f290136243c3d9891b0bc633aa028c91b1572026c48787b31236178c037806d00e2014415882a7120e33ac794405180a2014e02a8ce1123d014637988fd0136243c037806d00e23ca4643805111f20c4c059891b0b0a0a443d985e300aa247c34c88b3010221ec75c851b0d1a0dcc0d683f90802408c33c405181361ffc02880d1011e02340458053067e048c16482f505520e541eb42c980a20344046808b00da0b22379c0551b0e247a346c2910f6602cc65882bf06120dac48282a9120d0b268158c1b0245026e02a891f19ca24ac379809b0592351c489868d12461f2c567890b08622aac29e84150a722b8c47c807100de01b454a8f290dba1a64047808b0f4e40bc482830916d2215c10082b10446241c0d58aae96d3015448f808f011606ec0d082229557246c02a891f159e242c57188f90b1e2aaa04dcce512560b245718a950d320144066850701352b8e02a891f111f1b744474a9580aa247c36e808f01162b8a42dc0c9066a0b5a346c2c900aa247c48d885b0d1a004420a850515721bcc7fc8a948d1b1a3442d82c900aa247c363869900e22da422687490d412da61648055123e1b1c75b8ce695c7071c6074a9580aa247c03886f315c614f420a8857089a2a52571c055123e014457185a50a6633fc0664ae380aa247c36380511e9e2b8c1a080cc911f16941a087e490b7015448f891b159e2ae2164c91b15720b2447e885b00aa247c35a86b712562b3c48542c992360b2455c45cd834207ea164c8fd0592173442dc85b1245150e2a18a7090b73064346ccdf1265173602a891f159e242c2cb891308621f2c048808f0daa3c643be89050e6a2fea164c055123e0ade36a87de80ab0b2442d85cd126601bc036807100aa301c7948c191a822dca02ac5cd1266216c02a88f918ee0adc67a8b69111e243a15bc85b0b9a24cc1f989131832248c63b8bb10d321e9c346805511f20234045806d056e309447e86b118ca35a480c8124856f216c2e6893307e631dc379880d17621a643d3806d00e20adc63d87df0a061d8c6ec4c33875e3fba612c85b00aa23e41a08d9498430ebc17d4c079762216c164805511f20ce467a8b6f16d2243c35585a71216301c16b81ab194d301e42d805511f22da42d3890b19ea243c202856b17621a643d384ed0d1a3dba164c85b0de61c241648c4497632ec442d805511f22da45d88c070156015447c885b19ea243c346856b1879301e02a88f910b62ec419c82a7180e0234045806d024604b460dc59f02052ec642d86f300aa23e4037806d00e23ca45d8880d0e1239fc19f890f20561f842d386ab121610146518d9511f92ec642d805511f21734499833f1761301e683885a97fb15dc67d4bf9833207325f3c0f116792f8e2d18538978302ac16d4bbb847a1c0242dc92b0b9a24cc42d86ab18662dca42dc92b1236216c6904adb8a122b6a5d8c08f011a014c0288ccf07c12e260f482fa91bb0cd42d180c91b49216e495891b11ba248c2e68933180e1b2c485858d0e92208c327885b168e01bc03680711e520ebc6308b891209237648d867f11ba160c2c6890f1762242a46ec68d0b9a34a4499468d80aa23e43d58d0f12550b262e68c1b1265015616489230c660154346892f0f6217344998c1b18922dca346c055125e246c037806d00e22dcc3468f29036a23f43718ab88d1b0b24491863300aa24bc3d885cd1266306c5b986ab0cae0fe446e868d12362f0455c87430d3201b402880710de63fe44108a590c4638a42818bbb0ba52f061ba8bf897771a6428184971849296e3a189278752208a46ec055125e2f9c46e891b0de62ae246ec055125e249c38587b10d1a0b2449186330c9e0244045807114b6242c7858b730d56237432b4a5b80aa24bc493870b0c9e1ec434682c9124618cc48d858f0d5e195c1fc8cef0a02244c3e584311b71015634682c9124618cc2e689330c9e246c037806d00e2216c63b880d10221c245d8890b0d5e2f045f380550cae0fe467784ed0a022eea02ac64f00aa1eac3dc892b1202296c16687e297830b24491868d1762) (q (ReplayFast.packedGroup 6 0x5e40918df1031a052257dc7bd0f7e285c0fc87c113d603c43c787810c8a11242858afb0aca15a44ed856b030228141b98df11c76427c4fc40818f7e1ef43e08081213a27aa84fc3f91805427618f82a107463a92040c31f05420ee404082fd1d4a03b44f181f905ee1d744114d8b8d5a362a84dc4ef0f8e1e7a84cc4bb21320f741ec815f067e018c1288d9906bd426625d825700c6056444e835d04ce0abc38a8240a12f1c0c37f81a7047d2afe35f8abea12b1b347d450938766208a847c80b211d424606282d4a11f0b540628b3ea11b07c417f45b98bba16e2845c389070e018a844cd471ff20584843c4b900c542162818bd10b9604ec2478062a1072a844404d018b2e34026e5c3831b95420637385a106561f9283fc7bf0f86265a83ec7fb0ff2269a837cba720de41e283dc5a1163d41e6407880d0be639c283bc24f048541d636787e0a0e706ec33c507183720b4a837c72b1ce13a263518e890d4941b620e906b838219ea834c9e920cf20b44ef50658a02418e57f905ba0b627a211cc239001541863118828a0bf1e940de839105b141763af88229c9741741c883931c9541763d282d920b214ac5838812a0b720c44ef50598f4a032c16c505786f20ddc03150559026414e1c2838300c54146408880d070a2c1a725c7a100c62c1c725504f95162e9c1c18c82a09b0e8c17d504b8f621ed44be4be3817a2f8a824d04912c61ad450350498d5a1aec4b25047941a1aec4b54fc3940217644fa405180a23f0a7fac0511fe9400e0289002a00f0144803500580a24012001c05100053b2e0288eca954701445514e7180a239c272dc0511cb52c1e0288b068e3f014438f4a6380a2298a726c0511c992dc60288b70962301445884d7780a235da722c0511c892e8e0288ba29c6b014471a4df180a237c26f7c0511bdd29860288a609ad701446b5400b80a2002a004c05100110036028800c9cbf014472f4d1b80a2346a641c05119052d260288b48979f01445e74c8b80a2322a474c05111d12e9e0288ba6967f014459f4aff80a22bfa573c05115cd2efe0288bbe9537014454d4a6b80a229aa534c05114d12a960288aa494a30144528404380a2010a022c05100892a460288a9080c701440314a4b80a2292a458c05111610ffe1b0835b02f20ffa821c6cb0e961104353503980a20bdc004800d001600dc35350338c661ab432b502f8e2a1c0a815c0510bda17a40315023819205740af8fb30f4a14e280cc57b17d93df618f8f7c83cb1efc3e181e498e318d4638500984b207427f4c0511ce2203c7f0c25b05b13c6e028800d1e3534f602886190c3634f27e8c70b0cbd3e964118ae306053e863d08f97897212ec29e4f8d80a2071c7cc86790972400a7c4c99303be27f21bfc05106fd3df60288aa31f653dbe12e825b05b53d3e06283311c113c760288a4b0e013c2e028800d1e393bf60288e710e4a36125b7c05105fe1a945b786a29df3134428485d515b6172c767c159188d3ae604b80fa89bb10bc26e845e9d6b1ac43198cbf8f7232fa756c7a30d4a383413b81fa9d0b15d464f4e638bd2174a72bce5714461fbc4fc4e578fd61fd44fb4e47865e07326adc75b1ab5390e38286ff04e608fa71bc0ff03053876028800b001200344324dd98dfe37643814e198716376a6ffc0510e8635ac38188231bb3192c6e0c271047d36e60288fd1101936560288e369ad301443928d8516e13506028841b1e2219d433c8e010976096c0314d2d83be3e92694c33d1c39348e009849304812b063698ac09a4303dc1814d1385620abc45c4d0f802203f2623c177188d343636086a29a0f04ec1b04d038d5a25fa67ac73713012ca63728b2899e30c444b74cef90562612673c3b307623ca2672c0f500e5337e2628f2a951f1abc5474bc383da2f0a66ac429182d333e2c085189983166c43d4cb983d6089265ac6bd0cad32c61ce881c995b23844b94ca78e6e40e264cc32705f5321e24b844c98f715bc3e384ef0c6610c43578c9f10321a0a63bc971053625ba24dc4ad093531964d581b512ad31862ea85cb02b20512624c05d0bfd311e04f8144988b01444128b6f104130f602880091cb530966e089cf0bba27b2610cbd50baa172c0ac84b70bfd30760f682fa983713bc79a4c1994e2253a607c7fd1e69301e3198c5c97f71ff43cf4bf582fe2b8a5f9c61d0eb220825f0c75b10452f5e2b68c9497630144005800d001222b25c6c45516e711ec23e84b108492dbe0be8a9096d317644854b2d808208a2594c041044d2b8e13b82f780a20bda567c0510c3e397c00580091f5600d4019830295730c4c65649238d86248a555c6eb17ad244e184891292031f1448045fb855a37fa2fbc05102aa018a00ec5f700be17ea00bc01d002d2a560168eac92670a547c6492f8f723e5a495c7bb1f41248e7978efc923f1414731491b913e3ad2489c7cf1971015e3e38056921f1c9c7be490b8f763ae221bc7bb17c10f961f28436920f135c72149058f9e395a480c637188d23f63d08d2c83671ac40d948918f66224227ac7bb09e923e63dd8ece9167191c72348a98c964022174c32305d1222e31f8e84910309bc77c487b899a40ca334c6691115215e0cc8880906b027c7c4478b88f6131c23f46f380a2002c004800d11291a665c6868d80a20024006800b1a95) (ReplayFast.packedGroup 6 0x20c450241e596de4082083c7bd0f7e285c083896d02671f044f581331de2079446480f7064642320f2c7bd1de2276c3df8a1703e21f044f586471582079450786c703762a620f2c7bd0f7e285c3e089eb03e2191c56089c90faa02044c3878f0f02101413080f103c909863de87bf142e1f5404089870f1e1e04846832903cb3da44a841338f7a1efc50b81f10f8227ac32284490d9a1a92083c7d70faa1f4c04087bd130e1efc50b87c113d6080c09980d501e203e407b90ad12a2010c0f281d505f20bc40fc81f705ee38d44648107141e09844ed80b304fa1e3c3c08c4284fb080c3de8081130e1efc50b8ea90d8a0b3c4e44261882a1b047544107836a0834104803b04fa272413089db016639f40834261948616542648dfa83cb1ef43e089eb026603c44a880f70f7e285c85680f90fae1f543e988f30102261c45790c10d521a8c78184290896112436089c9187a2324507803b04c206440da8ad5015a083422e81e507fa20da167c0b30fae1f5401d810882671ef43df8a170f8227ac09987a305563bc422485690aca0b3c35486a51f360c0419287d1140a20c458b8a22859f3bc422487a305d60bcc50288311446130454d8b2307b504ce3de87bf142e1f044f5813303ee191c6a483ad0756002c22585590ad104ce3de8133059e254404089870f7e285c3e089eb0f1e232432284490ad21594176830303f2281434e8ad10d96276c5bb800d0c2e2da44fc469d8f7a28144188a230fa22bfc2d842ed8f821ef44f587bf142e112432289510fae1f4c04089870fa20eb41d58f9b001a38343548e3b099e075423985b11392222c01d8ce3141d0b3e3de87bf142e0c9417e82ff15f6432a099c7bd0f7e285c3e089eb015204cc19282ed05fd04ce00787bd0f7e285c3e089eb0266348417f817907460f141d58009216e431c3098a05029220c40ac82ce82671ef43e089eb0f7e285c176869d0ad2158c85784430d3e1a5c09987d1140a16c44188a23167e1ddc14683d11906205234ec1f90fa205ec0048e35140a132426b85651062288c34e8b3f0eea2c5e57f8c588d3b05640ab881085db07e417e8b1302f237c40a4815902ae281441882cf9022288a040c7bf0f7a1f0472d89eb142e1a74040844b219e157c57940818f7a396c3e089eb059e43141768081119203dc57940819cb61ef43df8a170f8227ac16790c505da42e434e808105421914627817f216630f426784d71c761aa470682f1219237a4502883114462c5c0ad818ea193222c3388fdea167285c15081f92191313e3de8e5b0f8227ac16790c515e60bb63de80811cb625443e089eb0d3a06048598373140a164417c87bf142e07e46f889f903e20bb41678f9b05421e3c3c0856521a6383435088c90c7637a46f580ab189e276a869c7bd0f7e285c3e886910d821b2c2d88deb1bd223242998e3aa1671ef472d869d059e3e6c3df8a170f8227ac15086a90c8a232407b90d09f37060426b82790f1b002400688c8859f1a743de87bf1cb6285c3e089eb03ee191c16790b32172157c2acd0d50d510b3e3de87bf1cb6285c32381f70d3a1f044f582a112da434c86b89c921b2112c2a9855f0ab20c0c17f8181001609c40d481ab03820b3c507878d0f02197455483f91f35436632381f70d5243546a4817f2181435e3de8e5b0f8227ac3df8a1708861b2c62950d589ae060413c800aa1a71aac35f8c5308862722863c0f70a1a15a234ec7bd1cb61f044f587bf142e431c34e50d186360bfa867c3ad06e60a8418d83ab187a0bfa863c2a106360eb41d590c70896433600590b6a18f431c2b482ff0a1a142c865c1f71191431e07b82f9218242b4354469d8f7a1efc72d8a170f8227ac150869d218e03dc85690cb0f4d06160c2810aa19703dc150850b119207dc864c31b05f5431e6a48569218b143428588c88d3b0a8422490c50606352434e90311191431615080f70aba42b43d350c38eae1d5461e50c18e961d3461e50bf8c3e03e41e080791a921a7c85085690a1a01ca72dce5b07822bcc0bf8b90a17b1d2441350bb892e390a85cc2a1063a360a85bc4490896002401b4e5b9cb62cf285ac00d0012002c00a50b385420c7484650af83f238d42b44e5b81021efc72d83af13fa20c450a831b215d42c61c4818ea15f0e2c5a3840707b5427e0b180ce9cb7427c07b90a51cb642b4354844b0abe30f41df8826a15b191c32280329cb7429484f80f705f207e472d861d104d429e5d480cf00ba0732851c6a303f21a6284fc7c10f7e278c8528b9aa13b0ebc413466f898e1132040c2a1063e020484e909f214603b485290a71cb619bc03b81f70c8e1aa4855c4d3104142a60e082d68cdf428c076909d05420c7c040909f214e396c85280f10c8a111c33786a90156032417c88290f82272c3e8878f0f0218644ef8a29189e2772853c1f9077e0bea337d09f0c8a020485180ed214a1aa40f8866ea14b1d743af8c3c8cdf427c32290a301021aa417c882905420c7c040909f214603b470686450d5207e484e8e5b0026133c337888b1bd119be30c84cf09920a845c78013003a0b5c16a8de90cde422a851cb3d0101428672f850b0ad1427e3df87c113c62f9c040509d810203a459e408181020c7c15087bf0f7a1f044f58a171d4a01bc07881f903e207dc57d80350a1a02ec77780a9008e))) (q (ReplayFast.packedGroup 6 0x2a82ace2714451fb63f69054949f04ac52786d7223d449e70b87f71365449613c82710e01448e3d487b313ad447e0958013084a2f5488e805f001e05142e8911f0ba614243145055a0aa288a890c7c50f92265a83fd07f13b5447e1d8800aa1af435c50687b713b1293e0098423083e1904338805f0956293c88ec18102f21742527c00f00160dcc0a282710ba61e940d441ff87820efc005412b83fe04ac527847300f6140c0078fa3222214e288bc2ab21fe032c0de8062a22305540a24a4f83fe293c09591172221446e268877aa23328bc4e289e70aea280288bc50300f601f41e191138c82444a88ac6d521e9444e15587a6a22301ec0ff812b0026003c210805f028a3e8a887d0ed1d692dae6be89eb142e2dac4e450eda096389c876910d905a27ea885c97b221320b44c34a4f8256140c527510788e614e21a2c2950689328e3858ca2a1f31aa457bc1a10f4d04ae0098af721f2121c87b40d1825204ac0ad80d0a20b020487889e6a207275431b89d29f133e244b051018a12158287ccaf70daa43e287fd08b21fb0c6c16950fb934a13bc4d150f994fe2bdc0ff807b0026003c875814500be43de36b841ea1e302043e58a1295ef07fc03e807b0026003c2128bd50846017c239814521d60f0c569801315ed43ae30c85d095ef2f548648a7f94d643d20ffc2af03fe140c53f81ff0a060abc00983f921d61b8421084ab21922bdc28185cb0c261b2445486e30dc23e8c1a588130d56379c870ceb521c243bc876cd31209643b2877ca0913c2281c4df8431120143b632e8aab130206d44b350e19446412c7134d7da1c235f44f550eb83fe3e8c1a5881321d30ea487a50cd8f521eac50650558fd61fcc50d4f1787961dea6cec3311f6531c63d88c70996f3c5c50c41ff802607fc37086d5084507fe82a86410dae1b046ce81ff0c02184c40682af0f4e13b487890eb21da287c4e38cb713d107fe82a80130dae107c25586c10db219c432082af00fa17441ab81fe9b3b1b5c30c874f1b3a433282ac2af00260fe42128bd50846017c03086cb0dca43bc3d090c920aa171c87481d303320dd41b050e9855e01f400790f71026439c87450f7855e0d240ffc1a9074607fa82ac01317aa432482a90f5a1e243ce87690f2a19318643a790c8a1df174c2e5834b0c3243ba879ca1f105e280a878ca05144220c451150ef855e003c40990e915ee439a874ceb521d243b6415882d140143ae4fe882f142543a650288311441439e16c8f8b019d3ad65068a1512d63ad44c250e5944627a43048a02a1bb43744f04d7d8f8a35f2698cd31141218dc5034ee19dc227aa3f6c7eb0fda2872871c99d18d2253a770ca051dc2276a870c7cb1af9367632082af1b39437e4f3860914013c9e5028f271441437630489faa1b70b4c16c8335019d436632381aca1af1ec43d989d0a1ab435486b893f0af2273a86bc56d0ae6251286ac9df139616144a050d3a1a61f3c3e689e2a1a7263c3e58996a0ab434c2439054a1a717441a58812a19b19c432082af0026107c25584b10ba213641ab84510d2e06a2865c08113361f3c4f350c98b96140c21284230962119c26c50c78962107a788d0651e2135ae031848f1ad5341e15187010e2e2f3c1bf8d06a18b05dc04f8102a167017c0308394a14b33ec4fc50a18dae2d1283fc58314094076287901ca043071c19782da9877020418b8c3a9f9b077439d86848f1b002c3c64fbf87560f7a7cdc28f0d9a089a450c2a311413da63db86569deb1eac6044ef18a063e8c68c85d29d4317ac2818e45101a1c6c583815702c23e8c2e98d190a7939f6637851909e2277272dc40b08f212a41fb4e3580c6422c8484cb9837232e2706c4b7211537ee3d382a5054e00da6f8c7a305ad348631d8d209aff18ec07d90a5001e348635086a90d8e07ea62cc1c305b5314606488868f8718ec36386a28f7b26744188992810302043e18d7f0f7a267c7df907e989f09d40fd4ad18c3e187417b47c1855a0aac44c47bf8c761b146a040818f7e3f4c04042f38c3e18743e081f905e61e8c155869d0d510bce0fc830305e6157c45947c1855a00240fc8d208f7f2b4404087bf0f82278c30e861f0de6310e1df8b1696d32034408838f160d2c5e3a888229107220c50a40cd8a7638040664afb8da610f451947d586521f5256ac283043d2b465c88080910720c44fe4837801a111485047d78da607c42218ac118a628cc35387a105e6156444147d587821f4e07683008d3b112401b455981f24292179c2f10606348485290ad026600ca178c3c11f9902063df87bd0f8227ac50b80810f4a43140fb82f1060609843de87bf142e1f044f58081218a07dc3d282f105fe0bcc192895085e71f4408287c10f7a27ac17887bf142e020486281f70f4a0c0c3d086a905da159c28085b10f821ef44f587bf142e020486281f70f421b2c35242f18f7a1efc50b87c113d603e404090c503ee157416742eda1aa3e6a175cae30d490b3e32386a90e961d34005427d81f20eb4181426188960eb41d590cc8267112435440818f7a0204130410787460d72040c7bd04fa276c08380ab0faa1e3c3c08c510f7a041c05587d70102261c3c88781026625b41678ea082671ef413e87bf0266285a13ec7bd04f90b3e3c887810e4a3bd2083c7bd020e09f657f82619446) (q (ReplayFast.packedGroup 6 0x204c1c1838506963d5c031412b88ce1b9c1a28f5f0256293c8b391390c02140c1cb8f611546174c39a84d705da0d5c5d887eb0e0a190c37987c51039119e1d4834482573d7c37391390a060d14527812b00fa09e41dd83b514922a8c7b0847308ce2f8c29c8eb9157618a27afc6e72272140c1a28a4f025640745328bd10b9601d403b834b1ec2204c5d886e123363c6a6cbc7430e011b9e1a28a4f02562f5488e8c310dce2924551881f05da135c0068d9722561c141a488129b2f108c03b88ad0dc2458a551c6ff0e061e841ab85d2949309e451c80748dcf172c2e887a106ae1c121a2c80d0dce44545249139149e1b9c3329125025619c420a841d068a241c40f870122d608fc125877a868b140c892839717a2172c6cb812f028a1254432805d02ae37044098701115a1fc43a183c315460d147944a49949e1b9c332912502563d7c0c08907001a2922874c50922ed3d7e52786e70cca04ac80e8a498dae29226cbc5111b2e00226f9c17900e614442e74a499fee43a420f46e7901a46a40958a4f1be644e428191ab0dce00440048fa309ae44448838f5e8dcf46a40958a4f1be644e43738503149211cc20691771b9929267b085d3028a017c02e8c011c851b9e8d4812b149e37cc89c850314922ec40958a4f1be644e48d485031492003400488711c3a46ac40f8f5f08e6466c46686e70fc621bc1828ded06663ca28cdc00d23353d7e7af91a5084146ae28185cb0b9e3d848889106a35304ac5278df32272140c03e82791e2e28e47af807508e6119c29c9111012e2f4455d83b10c51469e3d787ab12f937ce5ea911d1e2e37cc8b085cb120e135c61f91a580c237626f9cbd51be600342e984250f4243a60308e429e2f09e41178dd8949f203452786d521d23c5a8d1ca652312172a618c51118613c5e4068f16999b422c1538ccc95470a8418d8aa305a546868d089d90f7626128d0c7b50f6625d28ccc5690ac2167c41a519385b644442e9500d935a40344ab5133810244cc5104f17949e1b5478b512988ce44027fbc4ab07d2107a78bd0f5149e04ac7fb8503083a3bc48c99111075e293c3388665025644a43d38619103e02948b582b321163c5c16d4ff787620ebc8c986651fee46625ecc98f17b225728cfd08b05b13fde71e84ed0a1e14448b08ff7115a230443288d105361ecc8ce86c31a721bca8cecf1b233720c47c85199a3260fe489486190c2a00340048bb11f2242d446890298ada178c81451978f5a1ea44ec519584d61dea8c9c07b1a3244728c8ca230f8a2852894c7a70b9e172c0529188949f04ac5278503227244a4778814306960d5440991890b960e941d4919122a345446e651918c261e340068bb1231f20b446c518d92d6462e0ef8fa6a31334641f48076a253203489451878d3a15928c2c2a105ad45f6825917c98cb31944b84cf599ea25fa8bdc99d130a27a48bcc913129d45d64cf830b130d45c618d8de8a25344a4527913922ea45c41e15175a25238f45279139072e0fe435591750c0245e4299917b0c52135c2648f1721ea1b8c3648d7d0ef60a341e38e0921da286c5118a1523071cdc40e5181941e26d44a8896d22ff0c4c6f6517d941a1ee44c2517b8b2e43d28bccad321e945de309800d001235928bac50321ea1b847b085caa2e70f9c226517184d609e403e916ca2df286c39b8a14a2db45ac3bd5129949e04ac1fc86ab1de205e48948619076200340048bb1118221c438587b11c4145ae2389169896213aa894ca4f1de205e488885030b9612ac1f49128949f20345275165839e097a8a1cd651b9944c62c089de949f04ac527913122862f5437084230a1e0fac2e983550f4d4576416915d139d450e8a190f4a2c720ac78d5143a1ae2f5488e83f90d56458c00680091762388e46088710e16388a898ca4f17aa04ac8a585d302860d548a88074949f04ac8a1880d149d43ae1508b8e949f2f5488e8a4f0d5643ac8b2913122cf1b8487a516597aa174c2e8850f0a1214446e650eb97aa458c1fc8df321d5458e30c85cb22c3143c2888076a1d743ac2e985d1001a00241b98bb10f42207c46088710d522aaa6f9c00d001237cc212515fa2be36fc4ec515fa2ba26cc4f48985052a426a8aec82d137a27f48adc8e113bd45663db87ad1415455e8ab87f70fe626ba8abc9b50ff628728a9c08122a628828aac08114261f145105111813244428a9c7c713cd45461f587a6a29f27847da89469c7b38f44d987fb143545362778d38a297143c2888074a293272450b88e113d5451e3c887c513a62594503897f157225228a2ca0f13b627245118a171c56197a8a1c27904d6447c3bd513d9386161c4ea51318846109c0088df2a23f11c42588426949f119c1f38422825744c40958a4f2272447a890d121133e1f3450b51318256293c89c800b2262106c20e913d001544ee89d91418f521ed44c1513f8aa6113289ec26b04f213ac3bd513b943e1ebc4c25139830205e45e851378f72197289ac26b04f21dea899c0810f92266a898d1310c964492898c079149e140c009800f1de20514888805f2253441c2104a4f8256004c52791290c8219c4898800b028206042e88d19091e43da898c2af04ea44be11b81a8a25b0eec1de800aa253293c0958bd52252060488f512b8f42204c1a585d2a25317440a0911f874a) (ReplayFast.packedGroup 6 0x48360ab8d14a417173c2e986191a3148264fe8b63137946e640691b8a40f278c5388948a37346e48eac61b014220928dcd1d52371363e0ab8d8ea37346e477885030256199405092058f4e208c68a876b02ae054c1ee5203886234b28fcc98b193e265a8dcc0a123f21444412861910461d448dc52018c6e28ea8ffc9d31396273c74289b68a2705842895123a246465c50f51fd93be178c4e551fb87b20f7419d8d98947b34648f18a3ca3f304ac33286d71fee107c2e9805f1a2a1e9a8fbc29b133522ce34688b31a9547d63dc82baa3e7025c01951f18f5627428f7c5e313f947b619782d6a3d71bfc1398704a3d30c2c18b8938961f27a44ec8985161e253a414c82923c6172a8f3c1c305a547961528a80870b0e1477891bb0a71478e2688d18a3af283c3d58a20825704ac8eb919d10b9478650587b91305477e3a190f4a3af475c87a51dd8aca025c6b242398c9608e438051db8b9646ec2e951d99ec21ba43a08c7ca3af04ac8eac7430142208a6a8c9e9142a327c4e34c779aa231da0f9c2fd05f600cc0f98c3ca3a70e744c64c09861e30228ddc17b222104ae8dd812aa3a325042bd893ca39f28044a6858513ad47364d9839d1339064e0968deb032504ae09590f4a397271c50a8b6313d147267b08421096e172a095c0a107f21aac0958503104a2edc4068b171e5946fe0da8984825704ac8ddc80d233b17ac5db412b825611c405083f90d5620948bbcf2d22a31d44895c2870ef53cb630c861b17c63cb27f3c00902893d7e8458d9d1dbb36641ee43858b9646ac03d8d1884d7193458b800a825702845808f610842108c02f84b71cc63f9c7af40a1870a1b540508385225604ac8e4902b0a6a004c371837704d63b740e7834786660b52135c12b239240ac05083852256143c1f5917714920fa41f3919d04d60a342979129002600441a39151237509ae371826b0f4e3b741a3519d877646748df8821099600328e4c385025612dc8e3c6e1084d44ae1c2812b096e2c22894c5031a0244a42b24edd85463b72584c6d522550e16050812b161229341c251bb8a1e17541ab834b04be1dcc8dd51c58baa470e0ac85fea2ef0fac1f4850f0e0a449451c83570baa06048bb51c19fe629a28dfc3bb0c3200328b6c995061625f2584c12b22da2c228dec2350e092c265358b08a377097c89a876b09b20032584c0a116120fa41f3911f21ea46761dd83bd001a18648bcc74f09b12c260958b0922db17ac1c2c38521e944a63098c3c9493060452451018cca1e9a76ec2af039d39168bc899c9967185488042ed85460bb2584c12b070a459c5db4a4f82fa30f2526ca69103f0e0c7224385875202821a3c353068e097a050c3850daa02822e1c52f1db902868ce8a4d070a19948928671025612dc40f85c301423d5428185ed0a5e40ac3d383af164a0ecc6598a4e903f16fc40f86fe8dcf42d44898f4c814304ac52685c301421b9c8154a4f8566345458480088dcf29341c286650e861bfc3808495049645b22e1c50f149d02860508a29149a0e1433291250256175c1fc86e70a22170c37f87590766002c89446e7a24a12dc1d98ae70bfe05642ea84950dcd46e678d8f91236f20c45d85129a16a3c6c78b88d0814329341c28665224a04ac28487a7149e44a4297902b0ac605f40508cb30065293e0088497149d44a65de8edd225129361c286d5149946d64b68987086e25428cec38522cf2b9c87a4a4d870a2b9c87a9167149a060430c800d22d644d28b3c3850daa459c0959139233946ce2c68a02a2cf04ac8ce902b149a18648b5916695470a941538d64949b04ac52680110a1e2a8a8d8c0b30a3546be0b1816505b1441e03d9106a22b0c748c24a4d949a04ac8ce85eb222a0e12526c12b233a17b41c285030cca29243d38d150baa293468c51ad934a037c49d51a9a11640828cec3850256466e36b8bbca2c71ebc3d68974a1ff0a8487f4f178f5a31ba61fc31f23090e16095838522c606042df8f17187e28e48bbc4d7001930fe1c2812b22c616fc78b8181187e40ac2f584b7084211c437090f522cf207c7bb4c3f896e2edc61f8013120e00328b1c12b08ce45dc8b19166996708cc005864b1965459e2f59166a2e30a848b8519582fa05e403982ad015145de5ea8bb70022143c527516396da0e127b1cf6313351b9e5d880092339119e25b9177084d0e1609583850a5e1b9c8ca818122c6466c23351a5a1160b528cdd1950c26060409584b71ee60e14281852f0aca30f413c916b1eee40aa8cad1630dc204ac25b838522ef140c7b084210022293a8b1c12b070a1b9c89cc5eb21e9441e03e83c28dcf04ac1c285eb096e0fe435586e7030218648b5910707620034895c6e10841441e30c881f03022f8c8ca8f2d9762388e006800b0012388a373c3850a0604ac373801115470fa452746e7870a140c095902b096e108423886e71e5a2a8a7afccc902893d5e501857713d13cb63a78f7697c7433450587b1143d2a8e5248d190012293e1a285d4949301ec0bc8d190ba91b9e13c8820870b2e8c1c244678c5201f456983c2870b04ac25b8bd5176e109c37090f500220d1428785d5030218641d8800c868b05640bc81448257293c1a2812b0cca119c7968383070a0d2403184ab0e09119e095846722290bb61bf82d882570d1437385030256)))) (q (q (ReplayFast.packedGroup 6 0x43b2822c6c90dc61b541fc86ab0a721f8c19f9045050e43b430b9128a393186430d88230ea20032714cd8f1c51443e4068e230d921b8c36a822d07d60fa428783f90d563cdc11b91c90f4e0a8c88751d598c615928e4c61915060032822c513208915ce2b78573127946fe4e8909b13c1388e11683e90a1e388c2e5518f936e16344e7517794e22512609c98d182624fa873c3dd050e0032711c80d1c4543264ba81b512b5388e11683e90a1e3cdc87a8da78c3200348b5915096a70dfc1ad4423836a31c21a8c58713790b3626484d70ef508de2878f3716a647ac006422d859a08dc11685cb09562c22116c12b046e0b3405083511d7e30c479b822d0c3218542118a830015108e2118014845b04ac166823707f208b440683511d7e30c46d182af15021aac36a86e3221d368e456918f1191347e8778a0e967726644f28c691295108e35586d50dc21b2443888bd167622521a8c0a1025632fc11b86d50dc2108c7658350975b0d6438245c9975a1c121a8c2370daa04ac3708f61186221c4371886f0d9222541fc822d22fa34bc45c4237814204ac16682370b92347c2e983510e0620348ef4d1f8956415a2e4c471102a172453288cd115a20ac67b88c88b9311c42e48c31246d17262e4835f0df6208c87a4cbf9152172413548298f46172468f4471855e368a135c2af04d508de40690f51b4e388c166812b0142482c0a084710dca3d84864800b0ea208dc0f3828504f511c67118cbf0d561ba42388829101a0fe48bb4829859a02844144e23859a04ac33281ad1b4f0b3409591a31d7e30c44668a8b246907660ec883c997f32fc36086cb0d9a4762664c2b10f4d32fe16686c102561b2c7b086ab045a1b3461890d907f222e443888c110de18d465f45c789a6135c35442cd8a060b3490f86d5059b2034050812b059a171c87a4a8da37e25aa2e3c503084a018402f85110f4a1e841fc86ab104a488491b85c7151a3cb2166c80d0a2248dc40690f50a061b5c20f84b10ce21e943d0812b014247544128619247509ae11e8362845b04ac05082a3199208b425b853520560dfc6d382ec845b3324281812b05460284355822d059a09ac23985330b2e1f747b0842123920b5c3d38c311e6e01840ce81cd117a01d44388077002a373436886f316771f2c4118a6d88621cd459d426b845a1b2466485030a72030c80a812b045a0b3415180a114da3d8421091c91cc609ac8738e231b99439e309844f242220d42b24e23845a04ac66485031a1206746f34d9f9d462672135c6010a063cdc29c80c3202a0a8c6cf86190f4e484413588bd11b2225445a8015118a163c218890484d722a41354a6d81960b34151841706fe018c1ad87a7046208d432642cd85464402116c12b169a332428182a3014208b42398533059a3d842108c3100c2388c53690e700ea090457450e78a06439a7afc2a306ea3672711c2a30dd2388c0dc92369c4747b437442cd8ce21074176422d82562d34664850301420fe435585390196030c1668f5f17c608b47b08f370d9a4764684864700ea388a873c2a3150108b65f182a307f2105c1bf806306b6336c1188235045a0504711c8ad00ee388a7afc0cb054610741bf806306b6336c1258f5e859b33242818539018604ac5a692370256332428180a1169a405429c80cb0186489487384ab082e01143748f37059a432487a50e785460dfc8738062a44b0a8c3328671083a37bc1bf90e786b608c491b42cd854606e4005823703ce0a141ad82cd043d332609582a30142332425b8bb706fe19c466d91af0286439a664d22508461b840958b4d199243d291dc00b225e3924134877a99934894050812b19922d346189237054643248ea800b046e2ba291bc8cd246b22b441888d8a45b28544f48bed138d48465868321242207ca897d12f00154896338812b0142332461886d7083e017c873c2a306ea439a910c7431ad5332615184ab17aa0dfc338835b19b60bb40a185f7046a08c48c4412b82561b2409592210a0644c491286e116123d8402f8061096e48dc2cb85cb0ba63cdc7148629001e332403e8745246943b6876922c9c3f01f470f5239929e29de14d8a76a46f140c8ed8538a46b08fc381523383f20bea918c39d1f6948be8f9900aa45b47348bd522b92a62a244b752298a06476c7788d1900f6444253bc30d14ed489e1b58436a44b028409592212262140c3708b09104a3d8402f8e631046186c30c87511fcd488e1508321230a1e9c0ce8de8a44304ac898921f8dc2108a90ec4ef0ada2f72898c6d502553a5e74b89b92262272a8f7d1ef13a547f68fe89e8a3df47bc50a519b85b20b4c19c80ce9a2b1e942e98f371a2904ae0958ae702561b048cd90f4a37333348cf82a51199466e8dc85c302560284355919b083640ac6cf9105243a1cd43a88743243e34f4412521fa43e20c450a89e9138e334450d521f937a277c4fe8cd113fd48767bb8827099245aa6cfccb31b3e1354227521b81da30f28dcc80d23711f063e087a6a433285450d8737239548064da8a1d142e267c77b9200a3a347447bf857f1371485e269844ea42b0b5c1e882d8813f027c0195213936626a42f189a2a42305fc90850dfa1be2882908c1770ba13bde77b89daa37346e487a4b53892a2d4a002c033006a0012907c2a1063a0b4a12ac2550729) (q (ReplayFast.packedGroup 6 0x44b4006800911a149e607580329bff123c6ff52778bd6140c408880d070239c425c84af23b621f293ac633154e005c32b52738b22162c4e7527192f6164449b526f94d20a241ec526d828601da7b7c5a30a6d383613a83d895ab121c245845495473dbc81541458a064994064921f028a40aa436ca030b22253a2f3c59d18a2179c2068aa28bcf31449328e0d1b39079e0f38ad4809f013c43685e698230c2c608526b82b6057416a4f2b8ef63cac38152699846261a933c81507c2063459f52658b4640520a2cf6f0289498e4ed8c6f13d5498638b924aa4bf0abc1b04ecd83023b3292ecc5d13cd496e138835c9ec73ccc43e4ef19ec626c25d3c5eb174e21744068b3f1916055c778887ca41348244ef52598e5a0e3440a525783562aa27c8c00d1f2108be5e78747045d495682b83a507b9332600780ce843f0cbc0e1821e993b32746645251872e0e74928899aa4a726a414a897aa4a32a6c1918b8297130aac5c4524f8112020c488843108bd2ee682b8bb89557101455552438e32490a926c5030a6d0df61be81c305460b4a5e0c1ab178142ee00986492175492e24788a8a49323442f188d8a48f192424b913105861092922c13b0ba9490e1be828b046a070c12f52419ce220428afc50902860ac48af8b0b06c6185c11d800894c3192c1578a60a47f22a4238848f20ad48f6158915e8e7b1cf421a8682a10b40ac842523b80123c2a91bce7110252ee61ae835b027648da39fc649177107760ee873f207d48de11a8062a46b00bc016868697f309345fc486786f62052204c867081148be06a82fea44b10ec01b5221a19e0bf290fc5a3146148660748032a4230a8433d82d70c7e1904917520b818a0b6a518c503146148162b4846d0ac547c64b9830b1315477e4ba830b1319459e18682e490d718f464d483f8a06032c8b344a3907e21ac25151d9815a2a528eac99d239a29ca270c315063224da251c45d08be128c27051c992ae0c3c4c451c78cda05128e2d057020f0aa408351c3a0562f4213dc751050e09ea8e0c30f0fb5467630c8a7ca327271c21889e8a31f00341aa84910ba945ae272877a9a0b0ac46825167a05614f28afc14314ca3e741ae85d52056059425685fe8b8723d42e181caa2bb0cc471a4f1b80123c6a55fc587157d45362779018a0030aa480042c38e8e0b0a89cc87b0ad13f960068c3d1fc944c624a87450dfd38a61d28e28a25314dc29e80c90b5d43de7ce902a99b701ac42f827e989301846244351a31e160c1a84bd592c227fc7518992974708b42b4481f99b60d8413882408b8709641af422d8c7e1904019412b866637a2050c1450d9204ac050882504591096287800d02821752116cba321e9051609580a1104a170c40f8bd5045a12dc212850f025644a42ea80110be244c40a2807900f629a487b8a57223f093c40750f7a23e43da898c22d238244a62e1881f045a12dc212850f0256308240fca6b103d3de67bc8062903f207c89883e90a1e170c095822d096e471240fc12b0142209440f510f8102284c3e6899a903f19c433285c3025608b425b91670db63d547fb850f0baa0564031881f238543864e789ff229a264a796c95b03be26322e1c12b014220942e1812b045a12dc36a8f731a022c2400886e10dc63d842f5902b0a6a17b428180a107f21aac2ea8f2d21c2051403d807922d643de3b08f76a1c343845a9c2ed054609345a94f2d8b861b543708f610a0604ac2ea822d096e3004584902b014228e452b91eb0e8a1dac127800d02de0f7278bc7431471170e05085c3025620926d3c6370d0d318e01b80330acd109e146905704bd04ae11684b7084e04ac2df491f925625122dfc6d5238d04ae213822d096e14bc29a86c90256185c584801118c6247a095c22d084e12dc050812b23922c22095c22d2056109c2df84b7014204ac70f828d0dc23004166916b0c523ddc0ba876107ba353e127870499a3415c1af4cbf97ba28225dbc7cb19a129364e18a11192a2752466cd4f12ea1edc4be412b845a17040508415205604ac65f8f9d05623732213cba3084e43d430d8da68b8744e411645bda2b247c44eb4427845a028409584270b7a29348ce45bd896e16f487b84248b7b17042e185bd205632fc7ce82b107f21aac4668bb6997f0abc1188362976f01d47969142919b44041579236884f08b4050812b0b8616fc2de85d707f232fc21387a305621c144668d65046a005481588d114523c5a213c5c10b7a0d8c880823520562eda116c22d0a1e0fa421385caa1df26cc4f4899d13b20a6c84d50ed9c462612651cd31194541563098617001941162cb91289c4727644b58a0d1572253a68ac2a306ea0ccc1334ca38cae43ba133c35b04ce0f62213c80d221e388c36486e30dc21b5411683e907d608dc1f3850f0026004405083f90d56472465190d7084e345482a4e29850e0f7268ac05f00c2073468a8d310c021aac714833317522c942cf915d1afa4862714c05f1c7a34c435590b3208a2b4c7145045a1ae18043ee83db1c9e167c8af4e298fc60cfc876861723a9328e1f583e707d2143c009801108221b8c36a91931946482c30d9204994738a437186d507f21aac8228a1d1446283c4b68ca3130d38a61938e290ba5464e84583331f8201440e69192a08b1b2437186d507f21aac82285a50b2e) (ReplayFast.packedGroup 6 0x10145548bc10a3d3b3e92b82d29b3f065c01a4c7b809e1b541fe8b6d0dc61b846cf882d12c226f44e789a918f6277c610862b2216494c2cf836b19520c4c4a24e27934a268c4d08a6d13511db64b089df2406264a0f9c3330dc61b543708ad305422a4c2d587a10a22143c663845103e612543a291310eda13620f9c2a1219e07ca315c5090c56158a549c321152537ae3198aa8984314241998e1b1526308443d85d50b9605646248bcf039a42ec7218037013237c2610c5091c3630842b491990e7e3b3c2e791f3091e31242ff81651c11367e02786d5221935de1868b1a9527386c15092230f4e402c32491f287fb0ff45ef8a9307fa013c36a8d310dc21aac6bb8a23143646448b791cb1446340421489009aef2a4c1fe804f0daa34c437186e10d562aac6bb896d139238ac6cf89eb1e4249a41938deb1c4d3c862188c289c4f3a041508b6b03aa2ad47908f8e9b3f165c5928e2b24d225b26bbccf50e6e1aac02786e10daa2a4c6988d770f8a20b49044d779a0210a44808cf495270ff45498bdf93fa285c4168a1495270ff402786d51a621b8c37086ab152626cc50d89d9138e280c2c08bdf21ca328e64a89e897bf25ac5118d9f141a271c4ec83271d76328c4c282951c452a4e02786d507fa2a4c555d10d141d2a4e02783fd0dc22a4c35583fd14be10145ef8aab19eb20b44ff4ca3a4ae014a604c39d1f912f7e02786d521ae0ff43558e2696c7297c5278a9393922a2641689bc949f3a5c5278a0f13c2437464a4a4fa1ae10147708a4f13ca27fc536c60911c1293e86b870b194528b641689da8d0f004407d4657a3a6268a315c56110f63b3a261c5411afa34c471e90d72402130c5b1895913863a8c4c544c38a8235f423387370862259c6968998897f33d44c3446793861cdc4e4445b93aa1cdc4ed43fd904a467441087510ec602841fe8503222217a42f683b318990ff602788210ea220948ce86d50dc21aac1d992a507fa002c004800d117a21c44608fd111a10ff686b8d311422130c50a42458536301a027c04f16da29fa0a8c827172a49f4952800b0012003446c88311e35051628185eb1aed013e5358a7f0d5629b45278b91009e0ff40a886d7219a220c3de905b048a28b46fb8577140625844ff870b184637d4198814482a30ff453f8a6d1722013c52786ab0dd2471c5178b950f7a054489d8245110505462819129107e17a48158b49051a0542122c45b1062091222dcc0912c10ff653f8a6d1722013c52780810d56448c1fe896513a6278c544899687fb448c1fe883114522584604899287fb2854948899d048b30244b54151a1160724122404f809e1b646988a7f149e29b444181e102a2286c124c83113fd07864d988311351054637286d9219a020471e86ab02a227a44ce89c7053609240f0879e8493020495541e193d21b944e3843101021aac41392a5097e1a1c4f484fb09f2271c218892d1156280c88c808114f60784305854c82a31b9436c80810d5620c44fd88971232277c4de899307fa13e495589df0dca26f421886d9172a140c04086ab104e4a1c93e839708ce4a142f48c4d097e1a1c4ef8919112e02040ea8a7b252630444bd404f94da29fc02786d9219a1b9452780810d56275450889e5227a270c50484ef08622e444cc90190cc20b7c3ed404f94da1b648668d310dca29fc52786ab0b662f7c50689e9142a22ac49689d92522271c20284ef08b62b7428c851f0cae2a4c124862b02a2013a5efca6d0db2433469886e50d5620c44fd89bd17be273a261ca0713a62f7c4e043fd886215ec38580810cae0ff480c84c314f61982544c571238129b671e8a7f0d56284c50c8637149e441453689691722266c8d58735151146ae53f8b9524fa46aa955c73516c52f6e183898294db29fc52789e7220a284c50f86ab0dca1b644e28a0b17c629b44d886ab0c6e279c37289c50db2282c3858bdb13ae10c4413927d08ce44442eb866103aa4a4c67489829d9f172c76785d4a2cf253406f9166a5530ec41d98f1aa4bb441492e41bf8e6206fc33d5115839219ea77cc1c722293b1e26a8ef884bf125455042459d8e19ec122825ea54f0cbc0dc82daa34b0cbc8d252a587620ecc5d8528185120f5a91ec9d913d231fc4c24fe78a2248f26ffc63d226108e631e87430e2637fc940870104723ddc8a8823e82a705bc0a98fe6a54712b42ea52a193a63cb4609529f9a5a26727bec2a11ef944465e8887d02f24442122c64104894a7642b867aa53729a43968ff2a3573c6c8ce8a7e88cf119c8d55299979e44c294bca3b13354a560bc9282a5270a3c281832f225240ac1c381c3043e2d7416d811b00894a464ec857113d14a3e490924f121132ce005800d10e1293e30a8a4f1965481694789bea1ef170487b4a4f8a1249fc902919d104a1d44527528f940e274464a89e0a51b26b44d289a121f6327a626cfe7001a3132659c5090c2a49fc8ce88250ea24a347f24c458ad628a465985090c2a31142b1528d8c2a05f40bc85d5240a44e2945c50314fe49fc289887d0a7211cc2d786e9031a4a2619d83dea50f17b428185cf026e4a168d592838a06173c888853ca5032db430c84ea9bff017c0308dfe846f192424b8236907f017441f427b876209ea93fc615104137fe6ff8062a4fb0ecc30d88268e7f143c39f527b877a))) (q (q (ReplayFast.packedGroup 6 0x3c87c462b8cca18aa874c61721d10bce1df82f29b171eac6c5480b9016366a6b4c6d71ad13bf636b8efc9e9f0e247a741dd8f8a077255fc081157d164e3d785928b7313c42dc50899fea4222122c7cf04893c863db8f209f0b3e1487751cb8f7249d21c2c3850a6d194e0408652980f1edc60342399bfe08e27edc0811fb5299e3c48a66a1f30ab48e5462b8c7618aa66dc08719b5099e1d28266903f0a8c40f42f38ebe0bca84cc64721f1362e3e68d8a9017202c84c4fe980c23fa2567c61d159d3d3e02e8f4e9fff0c9c7ff4dc78546371a39ec7c70e7934561d28d14a29b1f2c8a641dd8d620772213c061084d2d4e0308b52a25f14d49144df3830237ca7e6c2af225d30ee31b8fcc8b27164c61d45b98fde16e2964c7cd1a593ab60098eac97ef02045fb40b58f7602d2117c05d045d179e28085e698230204608421f8512087a5d1c7a117454b1e3968f769a170204685508984ba422262ac64718a93bd63568ef4a58b15d44444e638a06398a819c7ab20653a2e3e48e8aa50f0204558524d81021f6a0dfc641037d48362f5924ca1d70c6c87551d18fa2474289fc4d3227d42a615290a89a4701f4691490f8c76243a893c34f24193e1640b91269a270a8c689455b8ab63e12442c3e911093fd612e8ff4965b0cec59641e38e76078c6b14dff8e2637fa942c7bb18b933062b18cc10ad1481e9038996a3ab045480551c1a382283a653cca713f944e63bf8dd309d5381e4bd893712de381c4c3491394d64a1c193891322720cfc19e8333236b0c148908bdf18ee46d48ea8a22a36b31dc8858a5f236a0dac94251b5a21646d44168945086e258289cd1d30fbe2084412919d0ea244e2961cf0b038e4b0611482250506080295fcae3044d401686a8dd09e1707048024913a3a62b0c8e98ad712252c3e0ef8ad89227244c4f489d9140615b48d08f0b23a64afc5119127258218f438992b50cea49241fc8b0ea58328548d08a1b0c6e43ba95fc825233a4a92934c82d142d247e31e87130cea0fe495a9249123d47f64d4921321f624ae4858970923f247c8fe926913bd247e885892b1b7e20b448f52bb9a520a3c237877e9257276c4c3892b12a149262d38e8e9227474c9248913250b4a144d44913a3a6492448989df105a27aa489d1d32492297c27792bb2572244a95ec2790ec1244e416910b132625141ce8912a57728144c385e31216254495cc33f0fc149264128b950fc246741d9833f001a339c85a800b00123d349248c7f11a14ad695a8f478c7a1c4c33a86771fee3d1a772c3091dc94ade31e87130cea19dc7fb81c90382390a95ac63d0e2619d433b8ff7038a06ec72152b383822a6242bd1eb10ae1c12958c15f0305301e3e58c06a55f1fc43cf42c186260b02908cfad133d35c62188d709e1748448e98821104a46743a887e1060a0ccc19e92a50766339c004800d1c3a002c7858ded10e144e6284859b1fca05e40be91390ba930ae4fd8c2b13fd4ab64a892ab8bc6242a92bc25900c548469089287060a0cf4193833f24ae280c4fd89a912f64a7e6f68960a4af31dc92b5293813205540674a6785221e7453382d4a3ab47544b54aad941e25b44a88aad133d4a464ce896b1812253a536c99f131629b44c74ca793f628144b089ff194e264a937c4bb24dd4a1e8e987e0a4df12cc3bf5257a1da495c9379285905a26d2937c82d24c6442c5078ca912d948064e7920112f549a6885882d1841498e1b5910aa4af28b44ec5239867e489e2d587de9b7736ec0915211a3a62b0a904c6b712c51db64fd89bd0c661db2901d0e51aa148064ef8c7f1289474e535804ea39b1f8c09185aaa39703dc80551c1930e25b455c8950a35729a42f885ef06562a6c144926f07c20eb40c74c178862182460b518193923bdc66c513d96ca29a45a35131860e0c4c49c50dd88a21362866c913128942ee1cb8912a033308c4ae4fd19846256a787c5090b9e172c43d9198996709d41004aad836a02cc5564c7b930e30864ed89eb0ccf31fc4a846258c821892331c5a1164918ae333866324210b2615282c889f347cc6f444a5880a27221fec0091965013e0278a1507fa2db450b81f3905a27f20ecc7f70f3d013e1fe804f16da1b8437186d50d5607644e48a2303e6140c31589eb086212944c391811d0230a2252ca93185107ce02786d507fa2db40ec8a0f0dc227244ed8405144626d4371896d140a178c0f98987052a0dac55c8ca9243a254418389eb1e1e267a0f9c04f07fa2db40ec89db144628142f186e11392160436a8a0f080a1ec43718c2124c507661fe804f16da1b8c36a86e10d561f148938c7b136622ac477892d138e28344b5863303e618ac50189e9086215d47e8917d130a2a3414a879f09f213ec0ec894f1d024a7a0ecc43100760c4c611820d1dae302c22f84a503b13f46281896b13662a4c73f899d239a48e20f9c04f0daa31ec506863313b2013c36a8a0d0dc2271c37186ab03e62a3455441f3809e1b5486b83fd16da449c37186e1184207cc877419381920ce42d2819298f7013c36a8c7b221929de1ce8a7698f7013c37083fd18f618ac3e28b6d0dc61b54355882d12c226f44d489df086240648858fd1105a3a048bf8944a033140c3e286ab15263f467c486608c57165c3154fc9852a489a7c7cc770f3d3c86199908b1783) (ReplayFast.packedGroup 6 0xaa41d1832705fa03545358ad70ada13bc3708faf0862271c41689c8836729ac5ef8bb91afa23643e881d9036621844ba89d112b62634183829304124b2c9504209931a18cc8c589b683672ee46be88d914d6306c4bd88db13f6281450189930c660a4c6a689611f1206d4358830703ba06cc10482e10e7a0e8466d4c1b89de2ee46be88d914d615b426185e32206306c30489872302242c965895098372384319856d09de29ac86b8c1b25961b8470392d50fd61f846558ffe983729b44b989c90fd6306a881c56d132a283c3048a27128e4b2c90244c38ada130a5dcc7d103b20aa41d18bb90e2e492c19382fd1ad6403c56b8ad3149e07f4370807501d216aa870c6b116413ffe2f18ffe9bff0ea4405c80b15152dae58980d50121236667088d895cf12548b085d291b31f440ec86d511b20ea458b8d5d0fc246744128be9067e18046358f91144e3d3246ccae70fa2076446c8d8725a63c6486986d516d627f44bd8a0512c23e244c9830715b22f5406f86b7128a49244de4b6b9e3215b426192691e3215b426190d30daa37fc885882d143a25b431b830703be2b6406f89512492272435b8b6aa0d30cfc2d54dff9e32312e416899e898713bc872899d2406312c26148d98daa2b9c31e8dff18be1c4c1fc82c30cee41a47a388f51f0a103c82b8d052206236481492cf21c2234246ccf9121c22362881cbb1115a43861d3923ea0d31b5414792bb1d4e1dfa803ca83233a2fa485a4d078546192c11e90071a0e1d14005814106c249841bf5025876e03cc58650078e8e08ec6835001872e0b9a7c2c7271b090cde19b8d929e9701740e48a509dff0a8c1bf900705aa0724062806298d70bdc0068c3d1f5640046354e279f3a09026b5c2a905f5328e541919d17d23d3264cc9bd176e27fa62fc6d504712fa630d83bd10492c5e541919d162e4b3c30d882497c30aa45f44b63892e109259dc4970e0d2c5e1dd927a95574a6c5454a4f8c924092526c6af149d21ae36e8f988fe31fc43fb8a2283b3076453f81d90f271e4c8ce8d3d25522c5a3c9c825233a4aa2122d297136108e631e8f4a83b30764489824525ba48a40ec886b048a4b7431889130c6618dc11c8a4d141a286c1998792949b0764122886b047218cc6708aaa8f271c4c6ff86d50cea18a495b84190302422c02842398c6e18cc3cd87990f0a1e4c48986190c36440c59289130c32186c19987e104724b342b5860116761b6c52690e11ab63e42526cbd7149a356c9684b3b8ad626544fd8bd7193121ae12292dd122625fc4bd89850c6e260488486190c36339c5f08f28848b244c12289fd12fe44f459d4245848a21aa3b6c6db1585091662f8913048a26d4713876d0dc22b5c4c4476d936a26944d189a90ada43ec3008e27259629c449d424598be44f44898601250a0914314876d1e322b5c569900f0d561b842b585ab1e9e3bfc5b18ca3138d1db662f913d20d244f462f8ce121ae35ac67092850f661fc42778c5f1afa2b0c37186e10eda28ec5364245a50a317c89e8333122606040bf8175161a0f6c1ef838921160e1c670906921ae09146b5cf851445130e965894e848b0a3c6be89131c3e180412286ab0dc21dac3b784c3091e35ac381864b047d09163f884ef0fd215ac8bb92cb0eda20b45368245141d45de96a882d22ee264a942cc5f227a4b4a77fca930f424a6264cc9bf14e2169c4a34c5f9226186c30c8a6b25b64abc11c8d5d19c22ec486990b51f56435c3f88c5e90d721ac489491f8522326463b486b94d6261488586190c363574794465590d62a4a11ccc43187a0bdc55a41d983b2284c32a891f0c6618dc50c8239144229ac87942399416186c69e875b050e1c4c77f8238923f07644d889d7052a44144f3891f250a1fec6ca8a18923f0a543dd8a1f0fe249723f3c33d0fcd076632a81d925ba247c914c9fd167728549469268923f1e6431986372452180453592df16764b2c48f9068967729ac30082b516761b5495a8a1b19eb33d450e4b3b9d2e481248fca6b056a43549708f190daa2cec48f894f14e22672970caab14194b7e53592d2a45318dc31986190c3648a488152dd95ce365469852cd93ca356c85a52298c3618643008d5d0012003485a800b245222d44388c691e323eaa881d1031ab64b3a93ac77d10e721cc3bb52298012003400588c124ea21c2871d0e313d1076632a922913a6278c4d687bb09de0a549468a171afa0762946c6190c36357437952298caa48a46be87cb233a186c6ae90b4a45329ac3009229134a43ec4d189a9242615b4485893b25964a32957c6190c36357470e5229856a29ac8d0829525ba4abc834829524524b32957d2dd14d6468430c861b1aba42d45d884ef255d4b7653589d914be4b6e30c861b1aba4b3a966d2cd144541a683489eaa5b320b44f452d7928a31a44c952d592a229c44cf52d394be2762967c009001a4b3a968c009001a002c45e52cf80162342966c7f721354b2e37092488567004400982b2a4eb3a4411c52298fe20a543da8c5ca1f30a240e28b2c8cab244c51489d71362474c4f38a6b0ca92d0e2748b428cab280427787bb143e43d43f8836b0bc62e5428c8b9107f2266c63f8809129a1c2487c8aaf0356195433e8a0aa1f30c141838969051e374c78d92a903160f7a122c7b704890e162818384a1df)) (q (ReplayFast.packedGroup 6 0x1a92549ca0f12da0b044a8446788ce2702526c56f17b928261588b4a924b2e744df9209140d244e4ed9181141d232612d81d09183037c5f648bd80263aa2451c9db13d6267c634895091374b3c85a92d1192a1bca437c15b07c11cfe02282288e7b0a4c772464d8cf2096c33a45bf8b7e05047f3826b00e516fe03c807b16c5130e0e482d8836706cc002861519fa244a02dc33d1a520a3c371859f24ea011495f40058366214c02d81b3000a29ac6a68ebb098616fc4378a5f0c9a285c5078e2b0e79193641689a913fa264c4a28c0912c116fe26181b31d76353400289130c2e184c1938ad315ae43bc1fa85550d564154968800b259e48ec37983fd188237ac45c44c383663aec6a68a6b000a3c6436a8ce1236a1f8202dc1b310a636540d980051226185c309850900b6130c6a68ebb0c9a0ccc70d8ac3164a154c44a889b0f460a9c03a84970e7e47ac25c85be9137293c6f48747050e01d405f8bcf1c9e3cac13883de912b38747d5878d24763d3460486f290df285451192911365193663b90ed2216297c44a894512c22ae44fd44c3800a06cc6a68b190daa3d1a02dc1b3000a244c30b86130a120c9c78c8d4d1d762a4c1fa8e1d1e520a5402d43f5850e0eac261405ba59e48ec7a68f2915720ff2002c1b310a6016c1fa81b30a1221bc00282a306ea0ccc68a87a71c161932002c00503663534535805b1d7621bc6f28ca7112b442c52f882d133e0a4c8e0486f836600146a6805b07ea3aec30b86130a1206b436a8ce10fc21f7c2aa80d310de415431f83a5050e3aa4753877d082609cc92a8d9919a1034e1588143001202a479c816101a521be46488bd10de230444a8ecf1189211e45188e7124a211a248c89b11be247442343f594d606cc0028f0f1892016c6a685091d76124464e83f500260abc3d3819d034e379c52683a7074a03ec7f28cc10ad2131c2ea8429152204ec2ff84bb0eea1aac5dc8a09140e25944cb897f1d6a2522504d145120228244c089671bd6270a526cde522420d6c1b190571fea4664259844f09aa1dd43558a4d13a6116c7968f44949b329c86b910b105a2ab21facebb0a120b0c1fa87a7149a0e9c1d2918e949b14241618425080e03ec66085690baa111489390e6892306cc75d8f0f0a121b543f08b0b07960e9c1d2926f1fca17fc5cb9244858700dc019856880b706cc4298a6b1a9a00140d985090586435c248805b149a328a45ad1430b3e22d2651cb791d76234443788bd10e2225445a84051bce06ac78f4a4d8c2e184c8af83a5001122d6468886f10e2231445a8eb5117112460d98509149a2de42484a4d8a122932248c1b30922123c38b8ca3248e00da161c2c3036512460d9850909223c3a7ffc985133a0a4c4c2899d129e35ae184806c961706cc28481ad18923f9c21280fb198215a42ea803702760fd41f385ff097619d2212c07b00f205040398425048212b46684a4da2be050c1d383a516163f92248c5ff027617546608497006500161d1800505520c9c0d98ea51ad6142452a81a303fa09a413783631b320f7a002c1b3064e2c4c07c83a30bf635ac1548ea50a12293458b8b8905ee001424885d50b9604ec8d585ff096612ec14786e30efd0826078832d04123a927c4c28503da089a58cc5090daa18f438992b70f4e19dc2cd82c516312f8650a8a0d0c662f820d6c64103593ce692d836080b7192424b90550e8e016a1fac3f507e2328a5eac9fd12c21adc5ea4f2193a627544ad898d136e3b3e39b86370d6e2c8275ac2931571381e4ec894f130a28344b582c1138d37ae0da8dea9bcb276450689c7080a3ad2683c70b1301328e28491990ba92de61578f38949b0cac58b8a4d16f12f863578aa8949b0cac58b8be0906b14242b08563149a10fc41a45c98b9226dc2c2893c8b9316042c7893e8587142431e8c5f0e263fdc16185c90baa174c82a8bbc98d72d2433a4c41956a0dcc5864c1d936a276c4c382952381306e751898c906b20d424dc5d50936173a326d0550c992f8630986170aaa0bdc5f043eb88f60fac5b94bb993a6276c48089d496f3184c30b800b21d12c5e15483b51839293628485610ac60fb441a85d491b3166c3f3473d8cbe2722333c0f116f108261b982fe83671f440ec81b3200e0822261c3df07b205740c742098366277c4f58a6b25b106ce3e881d911b206cc1518de706ea08241d48d5717f20d6a104c1b306661f440ec82a306ea0b5405588d914d6435c10489d313fa47bc2b68c56841329ac96981b306661f440ec82a306ea0b5468a8de711b208244fd8a050c66199c26189ff06c21cdc9498fbd259626f2333c8d913f61f440ec84ef0366379c6838d4d074207345ce8e97137a0184790420983661f440ec88d90411130e6f28bf8841315b419982a306ea0b540558a6b21ae0e846208a0d0412271a1d0c6e11585082631986af1d9d06ce3e881d903660ea458b8d5d233a20945f486f30c0231ac7c888e1144e4b449658ca2836729ac5ef81b314d623643e881d904120e8443089d113aa256c4ed8f2d0d6230d21d0c7ed1a6235f486b84ef074225ec65589928743130c2f19103105a261c715865f13924b2c3334209836623643e881d907460c9c6b581d500fe082443089d113aa276c5ce8c34841306cc03f8a6b11b208244fd8a03149a26f2104c7d103b2) (ReplayFast.packedGroup 6 0x140c51e8417068a2e5467e8d190b9617b4815828d1f0e29246264f8781423f9c5c94d198142105c20d8ba71a323f9c7f04a3d8a0628f42f685e9068a2e5467e81510e9e3e1a7b7c9fb106228320a8ccfd174e00545ca81511ede3f9e61891d2823b0f7408e83d89ec7382c3c94a3d814228f41a2cba7002a186430d8793068a1d4470543458c3618645d380150f26208c1d88e0a82a73d8c0a9834507b93de620383dc95ab2b548458f7895ab13a42578ad50efe11e414780429fcb094c3bc4a49949220927f0d1e31a32139c5c98775051a1cca7e2c5e91f0f3f8c6264f6f8142140c93e92830bda40ac2f4828d172631327b1c13f18993b9677285d4906b02842ca88349ec3168c7c34f478e921b2c3534f4596924282795c32900823e22787cff51fc13bee36f907299e347a467889369ddb1b1431d864c9dcb13341f6849a9bbf0cec6ef4a3d8a063dbc51e4ecf83823fea765c46d1115378e3c387a913d2253c6f1899c9c9f18ec3d34e1f834e1e9a67cca1b0c6a2832666c43d07ed095636982208143028412a8b6c98c30c1c4cd4b97938e27a459c8a0c947b140c7b185ce898b277c7de89fa84ab028400a86190c36393469e8d5b014105163c38c9e8143387c28180a1028a49fc41282791479051600a87930142051400a8b952232387c281888319fa474c12a85ed205617a45cb828d070e44e45a4825b17c61ba466684c50e9e382c1d983d9060a493212ace1f0142474c00a8b91172a140c2e582550b9d2e5e050814517221ef467e8e1f23a6220c2f6902b0bd20a3489c8b49172e20c44fd8d8b12f52e5e5c887bd130a362c5064a3da33a0ecc7f244c58efa49d493e84c518c121f614581c3045109568628255225e346451e8b970a720f2c14783cf0b5e011c09142558a0602842e7801522524a545d385030b9e209c3a78153250621f429b81371e66048412a46e98d5a1acc4df4219960e018c40982590ced028670f80150c32186c5d380a10bda40ac2f484eb1a7a0a3472783b122a23fd45a4825107b21ba410c827a870b032416d40a1974e186c30c80151a7a005476586190c2a387c3a88e4f050e0ec467c838501422d24289887c870b140c374928b070a16bc19d83df07b2047c12e90870a793b2e5d3861b0c3200545418d3c9c9f1d4414392749c6f0a2c114825b0ef119b619a8f8c84ab0f6c12a83de827f04fc24d40a18cda028270fce1f1819389e3af88209c3f2e9c00a86190c363ee469e4e1d895e204a346c6190c361a3269ecd3d1c1746dc7c84c39831630e26f5ca1914161c2c50f4de58d721aec4ac4dcd83de1f0a6ddc1ef0d4d368e36887e09a9718cc9644d158c66462a551c0bd0a7528c62d28503202a032419c8aa30b4a0ce451880a10fc934163d889e08cd33d843818f610cd21c1a67cd2750a061dec05084eb0a7a12a48ed4cc19d96483264ac5030bd649dc4088ecb1dda14f23f3c5a10fcd30c630c8b30958f1b6c56348b9a31610c43cc8d7a802b2fb473f919d20f635746a6800b247630f4006800925a23d3401b9045002a034c37988b90daa21c46208633186131061d783271cdd22e656b8ac3118a3bec45c40d38d92034a618c431259223125f6c61b1fc51d5e3ab8fc497d3113458c4bc595323aa40e58061083d2c2e58583ed16312aae8538de8916b1014710413b80b62fa402d81b30d922a0c8ce80d38e9240e202dc1b30276016c32286470c86034c0a081811411034e0d986c915ae06cc364805b0c8e1e8409d8d4d15861f843ef833f116a2aac309855501a52aae3148e1f0b5607ec82148b58c76191c32287a1116a3732451ca871861016e09d860103661b24555805b0c2e2b5c3f0833f11462f145f689d8978b297c41692d713bd282603c80730562304a34cd0690fc1016e0d9813b0d92312431486990a12016a34ccbc50015016e0d986c90276312458c86290aa61fa41938acb0886016c22482eb1586310445a86991411312626984d70d41310631490b71631304e7138362973b09b413486a28d3309bc13986a28bff10144dc8c7f127915ce2b98c6e890f304c4e54425846a1c64380413b83662aac09d87a10c8e190c212814314ca1a642ea8c4900fa121c2ff469982863104532413b83661b2409d8b9d001e004c1578bc5192a01ec3a58b77155a1a6435081eb03ee065c0cf866f008e040c6f3877d079e0f2c1e387e906c236ec2d54ca78d3e1de2651c9d9140615b44f44b9d83661b245ce8c950e962c2c35085d5088e49b264ac13b03661b241d382ea8bff17fc12081651a0931069518cf8973b143c28885be85d72c641b98a910d4504ee0d986c915563f9c1758509173a2ddc86c813a85d72aac7f381b30d921094175874b155a1a8422384c700ee36d43be83d10fc12bb620289b8884b19143238da285d72aac7f381b30d9204ec1578bc5001605041ae8ad70fc20cfc1e98e3682772aac7f381b30d9204ec2df850f05d631242128b19001a10f4143874d24e916fe01a80370d490bae2e585cf02822c641f6803682773f9c2df82eb0e822f3c3468d4b0276452c5764beda1ca438a5dcc00d00160b0a5cec6450c8e0b0a549c97d05262652459c9db13922a4c4c342eb9fce16fc7f8800d001600dc17588b296c710f47564b4b9216250258cc6a515c61a82585c4d1099a1a82556c6a309aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10414784e9165211e42058034823b039c19d80410252132c6ef80bb0316188c31481e70ace047447e811d0c52039c6ef818b00820cec09480c90da6186c0f7800d16e523f63728f9f08f612c443e8062823b1b940738ddf00820cec09480bb0c52062c0f38037087a003417482832582089c16883730239159e2b3843b18c523760e18289165918a60738041067604a405d86e50676010414784e7044e2cb423e8197087200d2311c0410c461b9472e462381ce377c0c58041067604a405d855d03ce4894020833b01ce377c0c581e70aba188c31441e78372079c005462980820cec07381290176032447e8035158201bc37292c316e5188e2ae850b0ac9157631180150c51148640784bb0bf1132e19d80c5031a3692073c6e501cd0fae00a8a7e879f0b0c82a851c858713c427789dc821f06e4152838b21b5039e0738b7d06760104087807b01de03b40c592c311ba0b0c0098b8c8587043c5be833b0316369402080e701da4b040be82d107b5043e0738b7d067601040878da51ec614841618c3d087e397421c84d51d8e003c15380e9171e080411383cf104e43d2161cb7d1ec6039c19d804105062cb411381b903da3654075843b0aba157c161410f81ce2df419d8041019202ec062810f099647cc1f5847b087210ec61e8f890205132e00981b91e162dec0058ec7087e2dca1f5d1f30816422c03182891ffd039e5be833b00821b4c65c81ef01ce30f42208f6308fa11ec06480bb23e6132c20783eb166e2cbc08140e78da60cec0208cb916fa039c0be818b00e6369421e80c508fa11ec2588c31a1164a040314b7d867601045be86d3197242dc03d9087211630c485350b780820cec5be86d303de045408b8c3d088242dc84590c505b6084c35287a32349431684583e0a16f2df436980411862408a0f7c1ef0506089a853c0e700e610f42748478a10f04545be86d30676010465c811705b63f9c61e80e702fa01cc85683d7087a084c35250238882138e2718478986304545be90230da60cec0208cb9022e102c01982a7186203a416a86d306ea0a3c11381ef07860f7a839c47920d312e43bc4b7d96fa408e19d81170dca0a3c5c98b2916be0ecc1b94b7d867604542d38b7d05b6396e1c590f496fb0cec2d381150b3a396c5be90f521162e3c87582a7020605f461c821d2045396e3d1906096fb169c87a81b920d200cc2ce8115067601041c58b8f21d61e94081817d187208745be8e5aa0d304542d3833b054e41865c790f4a0ab30942ec89f6a04706e408b833b0082422c1478fff9fce089c1eb82f904013f9e03e80790506089c1b983d69ec70cec0208da508fa11ec0c684b118b3422c62c806296fb0cec0208f6301d610fc21d80ef00662df461e4f63867601041478227165a065c7b18d95198e03a40f68c3d08723b1a6cac20100fa01e46ca4f63854e0a84100807902053b1e0198103037207a41124e3d802a41826cac4551aab00440814c4588521982618c0e7031636da603c6310cb92fb67388c8310212ee61998e5895c3032c19c85a5204604b2557c799231509b656d867500fa09b4557877495b719d46e9877f155f11bc7534a4189e227e23c9c63d0e3e19ec0e481c11c861a3625680628c3718ec3638b18894b276c2528a0e8c3329044eb46158d8e3e62138c3b9104907667ff89d8802b00540ec861503663fbc3a98643104209c434646158c36076430a861916d9186e6ad81d88c2b36540ecc1d90a121854410882504f22b6c5dc83a91d8d076600a81d9036630c47dc8bed01a5076653581d91aaa310c8ce8f6283b329ac7f88793002a448c6228d5d0c32186c8e981d91c7a07843de888305362abc8348fe71062301c7b78ae120aa25aa834c1e10f7a0a6c4418e3d139e301c7b78ae112c2415618790078d6a4932557c8830f7a07847f89123200e2aba822c18b25112abe4e78a0312f60dac185924d0d6a28f4557873d12c206ac4a2828f1659186e67e86198c32186a81cc6370b9d401e7f3883109de3a5450d4ffb8d5649327f8d05b13cd3f9e4eb883113b11e4e7dc8c31181a186e3c9861b1c15355630d8d549cf315ac73c8e969fc313bc1ca4fc58da2316a7c3d1af2335126e0a0849a8e531ca43bc4ee58c761b043504e77a4e624fc2c18944914b03bc4524adb8a1205f40bc8ee515b52ee60048bb89b77067c0fd4d3d965a34660cb820095c30a3c1978ae11e160802686c98f061625da643c0bb1df131363238de897d709341204607838e0cd41694435886a181a56ac1f10f852926017802b17d6234a303c6071d3129064e2840514151fee4e78a4113f5182e31d8d0c838b29440e2806281c7182c07143958ff639da13ac6c30c762c62072c02b01c909c600a81b30c861d6c30d86190c2a09d413882eb004a1c1c3678c8684bb0f641ef9057211609740ae8394947b27f435989bc907f1ba44e086b9140d20d6538894c8b9f0a6c3e7879e868b432c94b416f88523a620a9c6d31b7505468b98ea8814327f44e7915b13790056050874302a2005441041519ab602860508503147a0d145ca8cfd02a2103420b8d192116172c2ea85ed20560a347c3815282a30d1467e8b91172a28f40508503107e487c0a888350e921d3c7e291d3243e20fc28192830b96173c888816f15a9005630d8619174e005469e4a3d8142) (q (ReplayFast.packedGroup 6 0x226631d86a4912b0ebc18046e78c0629c2069c73516410346005800d0012034400a89170dce2b0c79480d3216a3adc1f988d1176213c42ee8ebb1ffe3d32069c0d1002a245c6b28fab0016003400480d325a241ec9658f9111a23d34432c603144d034e06886e71aca3eac06986f305ee0034005800900620ff491d88b925723d32373c2f7001a002c004803107fa48ec6b28fab01a2034c37981df0f9a1aac37086d525a221c43738b3921691b9e068800d0016002436a88710dc24b4400a891715760fcc5e28bb111a2435c27885dd18e9034617b800d0016002401883fd247635947d580d11e520ccc60f86e70dc21b54968887110ca42d465d8bc5112a344c55548658de61aac0ef878d0f922ce2373c2f7001a002c004803107fa03445618f2887fb1b8c57540d18f1a2aec005800d001200dc373889900b6245c43280d1216a183c60183fd16fa226a601d2d10016003400488d109e21eec55d840518063e425d1c6c917c9034643292d100160034004878d11322344373805b24760ad40188c3d174621c41608f4d067e167c0684ba380160034004803717452196373878d1132016c48b800b001a002446892cb1f22189c7a685d918fe42d42cd8c628dcf35947d5878d001600340048865073a40a45e28e7f0dcd40a6005800d001223444328d651f5648ec1838293006e40a45be86c910e21f840da833f00da3d32814cd651f561e341ce923b060e0a4c3e490409acb30f4006800b05ee002455a8f291e3221c456b8d4d0d561b84364923b25a21bcc0da86331aca2aa44684d65987a0bdc1938301075e1e3444cc009001a002c44c8f91105a2ec25e2c5971ac92e8e36a8bc50c4e2e8a7ffc90b1f2137e630188e0957740a47a68009001600342b58abb1bf2359485a92cb1ffe4b42820ca730de540a6004800b001a15ac6fc8d651f2215e485a4df9801600340048df911a1145e28b82bc9bf32aec6fc8f910b0a0cfc7a64df98ad61f8c55d4d658a02359255dcf1b15764b442c68f9095773c6c005800d001200dc61e8f911bf2160c55d88d0a0471aac3ef4fff8aea3e427f3c82f1f213e7e29d84b71a8d346668c82289f37276c2f18a22971b0a847c64873971a2e743a68872979b17645ad4b5185420a945e6869d16a13b6e31d8edb1d0d3e067758f0301de43026d6c32b1b59353e7fa81650c9219ec25b83e91a9e018a7b4c505082a14f47fa867a86fb0cbc1be4d4b8b4a0cfc75d92cb20821fa469489eb1392285c36a896d0862352c5074f63802a26444f98ef78e862e6a48ac915002a24c2518c7ef14613b8630486031463267c00a8990924714042d28ae11462314480a84b70bf9085674384491e5e18ec3618923032e08545e24ed980ba17f2763c7c70a9938ae4ef89e90bb6277270ec321183d383631489e89bbf19141f38fb69b6f273c3fd82010a31365620290289b23277c27789ce9b0b288c86b84a51dc134f677b8015058534de2028e7c976b07ec35342c3976a0b0c4e54cb99ca62672173cb1b235a0b9a653ce2b144532464f789f70e1627ca61cc9c7080a2832067c0cf02c62052618c6351783101435e8f68976b0b0c6c84b8d973a2ed25becee50e9609d25bdc6c915852dce2928533232907b60f68ed896a305fc2b04a7f94fe3ae247ec59711ba23f45514b2f8fe61fd44f94af3a3ce018a551c5970a023e0454e48fd8b2e140447e8a7f80f605fc5a88d0091fb3ae407d8539002217cc21048dd8a0214ec066809700222a7490b85648c53037c3e7857919f5188e2d285071545186e2d287e289c74b144fc44c18392018a236c1f115810a0e39290a0843f30944fb8a030bb22762100c5c9137a16244a241ef86161ae47ed41e78f6e2f0208fc9a5131225c46d7893a823b05fc2ae410f80c62c1c6c240e780820cec0f7828f1f362cb417b818b01ce09641f040e7808200d4147833b1f362cb40f580e70316018c82283e102fa058409140e780be018427481d108322d246538478806b0cec02080e70c46043c36981ef19720474031828f1f362cb408f82f70316048c05d8035087a367a08fc4e920461d2c834411d821e1b4c46e410f8c4604742d1833b0082079c1c5820108e611b41418c5900c602ec08f81c3043e043c618920f19650a0e1c5833b05062e3c95382a700b210e42568e1c850702ec0878059023e0e2c19d828305a61e8c3d284c088731e8c3d283f6850708741f0420183ce188c08e85a30676010410082890506018c21c80bb021e0164271840b192211e41f787a705420b2c96044398716039c19d8041171e36dc95382a7031610e402c420183ce0e2c19d8041044e08048758e0d099508063118b2d0386018c0dc833b0082089c0f3838b023a02ec08f8d9f1fce080421c44e3871612cc25a88128873102c006843909c5159e4eb89e71f86315a0f3c11d0b4e039c0f3846d08d20a3c87a8b3d1a6e132a100c2130ace08020f3c11d0c52047c311861b03ce01f4372828f09962cb41688c2e8c53188c30d81e700fa039c19d8db70dca0a3c2658af305420f2416a462381ce0cec062818d1b6d186e07380410676062c09180790dca0a3c59684cb05a2159e1d68c3889970cec0208d3d044d079e19d804103ce02ec0048c5905061b941138ae309d241ca0f3c6e500820cec0f380358676010443e80630676) (ReplayFast.packedGroup 6 0x285c4cf83e1060a35cc4da829b1de22d74539896c9de3285c5078987184625b419e90f49ae71d1c3a28b0a97bf1d0c3a08715179e1c4c37787470e8a001c3f483ad224207cc0b9876707c22f7c8868d73067a43ca6b9c7350e1238ac3588d729c5720b44b04d738c66308c9154bdf8ece05cc1f08305074e0e5c5ae833310563bc44b447e98ec61cd43848ff5223a0eb472b8365072e43d47ff838922fa0f143f4901d1ae616845ef90031012176c71589fb1f7a26f280ed17d1cae087c404500393da20b44fc4fffa242395c51189f714063f9e302881c9f631e8438084d10e0912be3808707095e12627d5cebb128a35344b08853137a25ec7d582c1139d3eae75d8d4d12c225ec0da87b910a627f42cb88dd07f23c7a286c50d0a1601ca7cbc82110462a0c0c080069f0f080442990d49c0b15142a586031c093e0e1918b129eff12dc29d4863876a218a7a6c5a5067203240944f498b4a3a3a519ca3321193d1e15890309e073c0c4fc4efb9df625fa53aca751fb13ca65998f23077a0eec0034f239666209482e8f1b8c3e001a781c87f12a12bc609d801d067a0dec6cd84bb0bf2057c5784efb92e623844bb4d6b8bda06ca060c0c100e529961498d6a812f025c06644b9a03a299403943cf85863a5c05083cf23fd08b678582a1230a12e48058115012e47cc7ef822d082a19e225cc63b175619dc25c9002831f49ac0c74e77847a497a02cc3b307620162724c5070a0a01cc3d0841b1df5390632381f51c921a8a705d1d113ce25342be89c49b8f35946e3894d1c16141c282850100e63dfc0e089c50d8a3c8a705cd650ad6382a6e3cdc70d8a38426e3cd650ad6371c705c7bf1c21296633b867503921074031487d8c76393c52c887c9b8f141c282850100e647440e08f229acb39dc8e74d2f8c761b144404b5184b60732440cc49163121f65a8887c804b190c3a988810049349630289ce9a3326f430289c89a27283c4fd860513dd33fe21c82d298b30e9c1ad4b0b874e001a579caf307160cbc1478b3f16ba057c93340778d3a1aa403b837295e70e2c1978af3054e2e3c16980bf04b6018c25d8b4695e70e2c1978af3168e12ec62c815f16b92bce03a909f168d21f63d282a5230d143e288850f00e51cfe2b48563088616c203bc1811a4901d603b85bf097212ec39f832f00ea07ac0dc87578d9a0a3c110473f8186141c29e407580ea01dc2df84b9095e0cbc03986450a0a333469780c905a201143668cf28d3f433c85c407580ee0cbc16a82d3018606e434f807380e601d234fc0770a0a16fc25c832f1f6612bc3228ccd097614dc16a80c305a606e41fb869d065e307c2d745bf865e39648458af280ef0cbc3d182a5054e1b342df869f15fe01dc20a84b91f62316406482cb0ead01de36682a7054a1e8c2df87a5065e0a3c03b84af0976333429e80c905961cfa03bcaff0d9a1a7c67f828f1f620a9c15287a30b7e1e94197908b18b2018c064887d008a33346898b0a80eb01dc03a80069a270f840b9825c8d3f344c16582a50f4a032c06480c30c860cbc2df87570d3e018c1448229008a10f466686ef0d411d5e25c840d00c601145bf469f8c861d5c3d284af1c820fdc666869f008a0892689c6430d9a34643ab8f971a2534be19782d5234a3fd425c853c9a331e94283850523da06e42df4d13a34a1d047204137826e174a631c58521e92e7e82b83a707b916163a086cd0e2a4042113c6e30b4a403c0228d19044d001675d8a170a82254400289db173e3adc83d8d29164a1b5447e896d130e2374507917d07f234ba002ca050a2a161400289f909e2176443f898710a633844e48cd9141d1d363a6874b000d183e30789f68173190c3a58cc314b6133c2e39083017130f63218f82980725044ae89b913960b044f04bc58c3a187c2218153000d2ec618f8ea496fb1d247814b398022033258ac6d71a812bae0cb81fa95771ae4926488191021c1a336c33500821b7c0e3866d1e164b0c5d582a7081e16fa555c61f0c3a016248bc02b005a2b6446148c586762c52456c0b31121226631e871b10e3203433a881f896e2dc23c6c3c1000d1bce641852b20bd17de25c853687ff101449e42f786420b5201bc5370a7212e42fb400d8702204401b800d002a016e2f5805a806f0e0440788110976002c151800f006e298c0318dc701323fa201bc05d02c6008a006c381101e204425d800b05460ffc1288c8300c63e1c0b181990045002e1518381101e20445648b070e6205648d781c1103d002674483ef0d49001e456878d00160034004803700b21bcc17b8899000e48ec0688f1b15763d1c3a492d11dca1afc43887ab249922b60688fe71e35226e35d842280b3001c91d80d11e361ad455d800d0016002444d88c5115a0164794831524992316462878d01a220ac78d4899800e48ec0688f1b187a003400582f700122262468c71b0c7a3d22462c0072476034478d86b5157630f4006800b05ee002444d924d11330c141878895118900c63638898800f3e440688f1b000e20bc3c640079f22034478d800b001a002401882f7002a245c00386ab051e089c197833b1e523d3443f88d115fe382a513c4f11215001e61e82f7000e3eac44d80d11e362aec006800b001249341858f2900b2382a44dc0d11e36003400580090f521ebc45680591e51))) (q (ReplayFast.packedGroup 6 0x1df2158c8b3165e34c4704411995ae0462112c735103903ce4da8295130d00ce079803282332b0c3f087df10ea2cfc0af81590e5a320c534846f0e2a3fd42eb870902320f741cb82250b360fcc15887350e9a0e9c63b8e0d07de390c4ff8961137a27ec61889ce9c8738dc6478e431fce2732721ce4309e225e44f789431d6a257a721ce431a262072721ce431302254c61889729c87390c48589349c87242c4a58c31127938de8e089da991f1f2445943ef92de26544aa8edf15722632158d27500fa112c5bb86a70c8e07ea112c5ab044a1df42348e3f0d4e191c6274225872e1cd43a4874d1cca36041d38e0d103a31ea08cc7df0ad61f842cf8ed5023208943d187a51c6e43641588fb700e6111c93a87350e921d347328d810c42060c1cb8913165e2072112c225002619143d383ef1f6d08961128e430f42191c64780729c871e9c6698fb69c6f1e8c15982251d121a8413b85cc9c1b41f44d787fd13e5290652089da9c1308743cf4dfb9a6208748ab8f8e9bc30e748c14db99cce207243ac80d101e2a6c3f083d124dd11be36a872508de1f841e8880e903f207c406446f8e4a1b543bf87df101a203c93781652272018c237825910e9360e13b82690eed2cce7dc8b331b063c8a6cfc8251b070ecc00343f580f20fd25efc6d71f092b3e69283051b0624d472a8311054225845ef882f12da2e446ae83af159d360e6928d8312c1363614383b107bd360e418896b1a9f0e2c4078c811e9e2cfa692c30512a639a418b893512c22f7c41780f112da22545c88d5d15a1316e4b3870b12c5306e142882298230a1c7df4bdf92c220bc4b68b91075e310c5cd87490e9e047473743ff87fe24fa59ac21d0a56204a56dc33524152b362248dfa919b04bc2db45218a422042337c9771cda182400a8986879b19bc1e648bd8f0a462a3dbc0130c824aca067c2d1019d1eb60c0855c843b22f410e87b7119a435c3d68a0b1aae2b0c556c333144b0e2c407886f87162cfc396876f10de382245ec8bd14492a9e314894e945b38344a74a25843a1ecc8d087ad19c2287a45ecc81117923464068e9d101d22f610e87bb0f5a260c36a8725101a203c54d838d096e12cc43a86751f521e4e32081ca8e3718ec51245bd854a0a9c039441f818a0c7c16a400380161c6c6dc8ac9000605943c940bf817e01ca136c463218d087610e87d10b7a458c6409196843b275c10e826d16f64682136c9d7043a1b245958c1f1a9a2b0c56b88cd0c761c9433a867715b609b414683d115d6072c40a86a5002612dc232841e90d707543f447559a4a273210ec21d13ad061e189810b0212061c8ec428589ae157210ec285164a0a14435875513a63cb44c6821d12b61e243c088cd12ea1b541838e8f090d21ae59382b711990876142875512b6274c10e89d50fc61f7c35586d521ae23341f983211836276a142c285139e06cc4e688d1117a0fcc4ed86050eaa256c43589b713a61adc10e89d5186a075410e845b13b61e043c1881d072e40f478c88cc91a30a143aa895b13a621ac4db86b7043a27544c68ea313b60fcc8d08ce121ad0a160d989cd1396274c4358285136d22f68d090d70daa3892435c75513a6169c2cd86e115ae24fc45e895a8eab361c6ab88cc8dbb399440e4285a58a273a10ec21d23420a1484586dc8e47130416946dd843a435c4ec8285139e1c4c62f86dd083e3c5c51646dd843a468414290d70dba0724031863d03821c4c62f87550e462dec4e981c7081e01cc05f82d5060a0c84796885310d522f6796898d061a21ae3c48781090d1d5615182a71c860fa403947238672424238ec30d19b91b7610e90d708d718f43898e92843b0a141e688cd1ce236e4531846b050a0f344668db91ce2298c0af8163101e1c8c1998e0907c2087462d446b82c60ccc16d43cd8c7a1c6c564880d02ca018c12c8d4f1ea90a161e68285119a11ac337c721101a12ae54384b711a111ae36e8898850b0a141e6d0d70e3a18f41e684190db619d21e6d0d7079a1b546f043cda1ae46840e089b70c7a1c74435895b08d6274c3c284ab0e6a0f3437f848d00e60a9c3d3850d0146272c55a843125922632255d0d72342070423589d30c7a1c74435895b136e1adc3c2866f091a01cc15384ab0f4d19be0e089d30c7a21ac4ad86b70f0a215c68484ab8a1a28fc4e5446b8c8611ac8d090d70e3a1b0c43586750cee10642558413038201cc6c6885723d63d1c3aa80071d124094575446b88d61b0c44c446b919a0a163908ab284ab0ac40394225889a19bc59a40e983e21b346c1908d02fa2dbc86090ad0c8e1a9c07b80e904aa19bc0228e3703a2089212ac1f10d9a1a9c8218007050a3e2412a846b11921de23e9c3290fa51fa655686a51d1245cc45e47478026003c6cf86950ced1bbe3a28747000d088e3618699159505363898bcf0e2a1c2439a87470e8a1d043b187670dde1d0c00381730fd20eb48908bdf141a28545668ef1130a2854506817307c2308c4b5814d067a287a0a6c397141a28544ce8985060a308c4b5833b129e0a4c608917b05c2035c0ea86ad11de24b40a69033154e472c1fc81ab13b2088c28080450b2a3802778c633133a2d74870896a9ae70a8c1b04acd97c62b348be4bdf8e861d0438a8bcf0e261bbc3a38745000e1fa41d6912102e61d9c384839717be) (q (ReplayFast.packedGroup 6 0x1454170832715a603ec07a86e10c4216ac15884ff022a045c07690eb1822001c2a884fd0e561dbc54d83e08aa30c9c60880f50d9203ec569856b0a2a08740c38ba70dc21b8c237880b07b60f7c54d87730ede2a1c406909709b2175c6988e0d1226114400981fd123e46fc28c909b15d913fe15883270a2a2e9c07a86c90dc613fc40688d109fa12cc8958e6e89ff2b4c07a86e10a2a16ac59f818d01ea1dbc19385150dc21b8c02391cd19160f8227ec515174e203c40688d1078e350a158cad301ea1b8428a85ab174e03ec73286c91afa15ac19386e308de1cd43b1876b1b3620342eb84ff09fa1d14706891305622af473742b1822e0ac227fc27904ee304408b830089fb001c07683ad1cdd03ee07a86c90dc60fcc6ae80fb07df2e445cd8c410e9e047207dc0f50dc611bc1f7833f144a03d46ff8ba71aba13fc003874f104614541708a7d099e300c70684fd07e61b8430086c9030e11bc63b80fb00ae3bea1f7c0f51bfe2e9c6ae84ff000e1d3c411851505c229f42678c031c1a13f41f986c921a6061c37085ab164a0fba27fc3f301ea1b243718dff0a2a08740c38ba70dc211bc84983b30ec61dac3a188251d2e13f4559880d1c1a18040ba8c770bae2a4c1ef80fb0a320cfc64e8c8f07fd13f65d380f50d9211bc3188d3110ba1c543a18e9f0dfd116e43f8972885715443d3439f8a2a08742ec8c04830f2e9c57f82c31d760e7c278818701ea2e9c57f82c307e61b24371846f1bf60034604439f81ea2e9c57f846f0ae61b8c1cf8aad21910e7e57f80f50dc61b245d38657030e3cb44c686e10bfe10ac16186ab1d761c741714187974e2bfc1618ef305c603d4371842b0dc217fc01d86c90cae11bc2b983f314821e743c787870f2a1aac56983270ad643bc1fa80cf191a0b841898ae5036a1e6448689cd139e1d5427f84fd030e083426e87a305520aac54a89a3047e0e7c40e873508b61c543804187862600ec10684dd03aa48bc0c347998f3a2ae232bc9f109e2274a2ffc9bb09e226da2b9c9ef09e22742215c95f09e2256a171c93f09e2250a170c06100ba17e492c40cfa1d60a8443780cf17510ac655e83de844b278c61a89e483b71e6427b89bb12be26448c589f081c7263c27b899081c327ac27b89f880af03d436485730dc21b8c355846f00ae39348278d311cfe403407089c913d6285c7428a0481c30a4c63d839d061248c45ec405788de03d436486e1174e0a4c2b991210562038437186ab00ad038605091491cce0e7411240a18cae276a02bd1210526015c4ad8e8d13a5015e74b912105264a3c05085ff14920c1c5398bd905c20b8c44f89c1142e038c02b854503b6075c070842a87ab0f540c586ef0ef50ac65d380f50dc21b24371846f1b361c543b78d1b067e0ac22ffc95912ba327c4b2457387e62e9c57f80f50d9237fc6ae8293152611bc2b983b3000e1d3c53e84c9099e4b1c60182c321a617fa601c7151bb117fe14987b91a6230c22b9c3f315fe03d436490d30dc61ee4370846f104a208c26b855d0ec61dac0ba880d07be175c182833f18064a842ff8572952703d437086c908de25f45498995137e281c7218a0f07e62bfc4f088e113a1390e23780f50d92281c3e686e312c60c1c0ef82e1072e0e7440589aa9c6f13c4704c4050b022f725d3c0f50d922e9c0d94dfb993a264251fc98f147e262a604c9f912be250c4d38991181227c2647cdfb1d6a25ec64789729bf725846478958993b27bc4af897912863ad44e64c8f8bb231d2646c97909e225d263dc941129624f44a488758e6e28fa07ac875167e03d45d24c1d80f601e43b04a698b5611bc1f98c1c925f25c44d1887f127523a63dc81b5191a24bc426c9570d7a2682054c0a900e50fbe10e8f8e844b25c44d289ab1e6a26b207dd0d312de26543dc879e81eb21d407d876701ea0fbc41140f588de21d438a872d14d203d464180fb167e05647fa822515ae2b0c42688e8986338343cf48e99afa34c416188e913f228745a5c7f91c1123a669882c3165e3822426c29118ee0d741f7c3cb0fc1089623788750e2a1cb453480f5190603ec2eb8c1f16f639e473282c3064e0f2c19f8d81101608941f7832712de264c76f890b13190fbe63b821d14e20fba25fcf0912f90fbe49d8947072a252a112c97713962d2c4ef40f590ea03ec3b88767167e057c0ac872d190629a423787150e561c2442987e10fbe2b0c2cf83271a9a0a1c1e5880b18ee0fbc71b8c8f044a239407a913f093b1a9c35081a303f508967068c77093a08944ba449d924a34c424e84f11c1112764f989f11d46257a07ac8e9093a213400381830aae03d485686a0834b281478189da81f7353443a80fb07e6069425f8a6d800e15745ca44bf967e057c7fa83b307b908964e98fd113a106966ea8a7c8233056444e835d034a090207dc8750e2a11bc08c8ac30fc21cb46418b3f02be29a47fa872b0e122b5c112833f01f5119e4cb8a6d132503ee45983dd08ce441c3ef85ab01f6344c7d5860512f227c4611895e88cf4af493a40fb87ba0e5c92a8b9f000e375423384ed193a03ec2b484c715221df2233cb2f22420ac4549881d08ce12fc14989970cbe2632112d1210e2a11bc3ef872d19062cfc0af8a691fea175c395859b0b4e0b0c7328c7b1bf62cbc1ee9255173e0e5c00384e7044a) (ReplayFast.packedGroup 6 0x26a44d28889134126d64da8ad31311128e2be843109ee1f2c2a5860d01ba128a4dac45b12ae26ac4d6805720f626cc4d087b11cfe2c9449d8c6511723c7c4d283f911b9247e48f89b497532fc44b8491f935220b45d4445b923e015c58f85a70b36268c3708ac308b5247e0d989a7134626ac4d08bb1123e17644d4491f923e268a5d8c9a10b0226a248fc40509e2247a5d4c05713652e9e4d68e7f134606cc4d38ebb1d2226946fc89a096eb4b144d24ae195c238323cac9b30f2a00546fe4b2f8b7a0b6257dc28f075e2cf45768b5f02e242c2576c3af06460f62572ce4b0382051a570c01522ad02be14c80af05792b7e03a8f988d231a440fb8ac1828e1e9a050c0a112fd2ae63dc8d1c879f08741e7488d8a822232474c20311d12ab63048ec68acf28a42b34aa1843a36da549c7f31bc12a460098dde94e7015c92844f98b7a13e2497c01521e9142e285892e804b1d4c0124a698d6a3a8a21ac56d0869199e1558666941304f45044a638a1a477252ec50f234521de15288768327140c0c9441f8542107a0f1c7cd03c5218e15488628a0f0a845d842ad8ea631f20a5cafb0185051e282814a81870aac0a34073818601ca09cc13900e504f609e807281ef03dc03940bd817a01ca05dc0bb00e5050e0a18072814b029403940a7814e01ca04ec09d00e5052e2838072813302640394147855a01ca051c0a300e5024e0498072802300440a340ff802203fa007c00f0295156e007814681fb003c07e43c18542156c5d880f100de0f041df883715a242bc31281fd190e01ca2adc7a50ab60ebc17e455b81e2156c5c84a3593ee280c30189e8944b14943ef42018b9208044e7492f9cbe158230fcd5b12262fcc30f80d0923f087428c49139ab6208441287590766034247ec7dd01da2092468ca5d01fd22ce4b088b9128922c64ce896b114727a44a788b9138d2236869920723f2152464f80df127921de0e081a89073267460c89e890173e6c50247f19e863cec03947999e1602fc16a47958fe2385c4d942af96c2095615782548ee7020435d8ade804b190c55080248c470e2c579880e854f21dc5a3405b8f460bfc0d1900a8007000c02d4193818e17b429c410381920ce42d2804715c2335c7a681710c4632ec0818193054e10747d9925705ad188e7a683390b4a335c0b8862318a2040a3b5c0c9187d1d6e2d287e48eab13dc79a471d83be0c1c3588ce28d3b1a741c188b11906203234ec8110bea298a2fdc3a907b503ae07590ac8413004c2248eda80ef0cb407880770f4a2dd42864077865a167c7578a350896157c0c080770f4608222afc5fb0abd01de2cf8a3508963abc0c0820915220aac15680768caf0c4c106455f8d3a157c6a442eb83020baa2ffc9fd1e022812113c6e3067a34a414785a1044e01f493a45119a0a27a21a0c74d0d4d074646481d100c244e209fc9931dc2263a066c503027e17548c480cc80430d04010413f8a22004403d813e8aa32c140d9445ba3fa24ea203c07d176903d615280f487c30f841ec8173080d016e22d801522ae1fb400a805b0276330440885a520a6228c64a44ff8682368a22dc45b07fd13f64128b311c4e11be1de800687ff38b41ff8a1a88b7116c6ff8e0c88cf414464187311fe5116e5978a1d0ff227e2160c961058227ea201c28d049e3b321f9c3f3129d0ffe3fc89f687e7280c48589d8879b1d643ad800683ff07fc2258c5483bb077413fc61f0c3a357400341dd904a0ecc1d88a7d000d000e00183cc830f07ac56040f9925e269a07ac2a1054e1a747db405795fe015a050c9371ffa25da02bc3f301f2028402b8187174e03d4364846f043a27444e689d312ea18cc4d187fd052a077477989cb0f961e7a0eec05707e6268c07c846f13a203d437190c912ea1b244e9895b0dc226dc486888d043a028456986ab127e29a4189803b0c6608440ee91371dae302c13f840310710fce05080cf8746202a050c0cf0142015c07a86e10dc611bc75d8e7f13a226dc4ad898d1a2a272a067c0a100ae03d43648e7f13a5028605080f50d92033c02b906f13a50286067906f019e003402b80f50dc21b8c23789d1136e256c4c6893f13463cb431987cd061a462c58d89cb07e60282067c05701ea1b8436486e30d56033c1ff904f136e256c4e9893f12ea4324796831319b90ffe02b80f50d920ffc57f89d287ff31dc0678057030e2e9c3198aff043a27344c68d5f134503ee6b88934819f015c07a86e10d921b8c2378963137e281c4e88995128e23f445c89e080af03e407d80f50d92033c28a821d030e2e9c370845b07fe3aec19f8e651d2e13fc40685d708ce015c61343ff88de03d437186c90dc203e407d85151166033c5d38dfb07fe175c2ec885d17aa26f222dc0f9019e03ec5d3846f1a262a4a1ffc46f01ea1b840c380f901f61b8c28a88b3019e2e9c6fd8f87043a14643fd83ff0c0a2a4a07cc0f50dc611bc55640ed85fa0bec709800f03f9033e07a832709fe20345698515174e1b2437180ed1de60fd44688a870966033c737855501f2155c003840709b21dac1ef40cf88de03d4370818701da3bcc07d86e30a2a0c9c36490ef019e22cc5d384ff1b36451c40685d715a615ac10e839709fa1cd46dc8d130a321fec1ffc515080a0ffc22d89ba89ff1cac3b78a9b05632c8c1f040ed974e)))) (q (q (ReplayFast.packedGroup 6 0x30c41348054986313f42648f9684d31ffc5688deb0d9209a45618ba8984f05045234c198af64932608c6cd1fda0a3c35386451add133626984cd0b9530263e38dc485f3315407b82f90c8a1aa2353c6cd03e21a9a568c7ff124924ae3a48c028ec31ddc6e9876084d309a45688aa884d309a473f89a284d31ffc1348c91002a300a134c1050ffe3534027829504d21b844e18c5b0d920ad449581150b2e23745698aa3197203546f68a0703be1f341724ad184d21b243ff8d4d009e316c1b58295195224cc2b989a284d31ffc6a6804f18b60ad495c89a3181200541348c91146e045475b8ad098131ffc6014a118e162842568c933155128de09585db175224ac4e192cb20f6268c63f8aa8925737b428dd2c5140d09a63ff8ba90e121b2428d87490eea1ddc35086a304d2131c0ea8007125604546d78ad7197124ae5688a368a37015c027892b141a2a34608851b0b4a2caa28dc92b00ae261460486c91832146c5804c1980ae27a44a7804f194e2b5c1b38cb89823015c4c2829513b2302c036894e98170cfc60f4c09852a015c3648c051f96388a602c6c91d6d24ae62d892b1752045414a836b0d922cac75b859f155210dc4d1492b8a821c2431d86c900ae300c3a4892b212629b2601c12b105a329a5f8c90b175115ce3e887ff1bd60cfc3ff8deb0c3606cc2b98a070fc615ac2cf85a71cea045464f89c2974f0cc484580c51faa0f6a51bc3b3217922061948ba681d728dc2b2856101de03ac4404a378f4228dc2864be1896613aa5eac74d0ef12e9e0788a33211a293622480c2825704ac4fd4205a1160f1c8b5404f840a013c4d0cdeb124b3dbc418812b8e1627fa08ac9e50e162782027c925040a013c18292cb183e3aec4e1811502062aa40d98c910bba307c0d98e970586087428c84051341045675d8c1f15a63a040d9812b19a6293408a9222949b0a8402d87a682570a848ea812a924b081462d830517520c546f58c1f040a013c62d8ba9062a37ac182861b15524b2c4e18ebb209606cc64882c30bba29344f0856f124929363858405149a2792554c9d50e1627424e1c9c30e1626fa4d0ce752409249628c840513c239d464f8a06840b013c1828cf9141a25ac1028985151a0c546f592cb138e186c35e8aa913b108164b5804f060a268465c830f1bd64b2c0818c1f124a276465d90d304092e5e1d583ad000d2bae1509220934b433c28349a1934a013c18289a121e92696182804f134237ac0408015075e2cf4648850701aa27a45018f5719f5081650a89c7172e08145f049a1a596307c4e38e81142a06cc4ec8cbb13d228d447049899cea327a027c9a119722bac4d18c5b06262ea415083191bd60c143848ad715a6307c370856b174e40f458680d500a2262481d804f07ea0dd4029870b0b2e28444f289a513850146030838700a22dba027caeb18b6268c18c8deb0626268465c8ad70dc226fc1828c1f140e2ea43848ba7161a035481e8ad30ad60a844c4903b07ea0dd4029859701da013c4f04ba99a0e25f25d3c3ab075a001c60f8ad305422e9a575c9a119720c14384896b129e0c4c18c89851bd60a8460f8b2715d6433c1d68ba796de10ac61b8e0f21fe014c1e384e50a6214cc88d84bc88570a840e6903b033a2ad421580fc96df0a841c3828d031e30ba575c94f12d60c4c4c2830515d60e1c7e04aeb934232e44b5894f063237ac1898985161a035481e8e250dc2271c593856b060a307c50a82a1131240ec1fa83751fbe165c4f489a581da013e218804f1f5e13dc64849a1934225ac186894e9343316c18689a29313268462d89a3061a0c6472989891bd5268e4a5870b128d26864b5894f06320c346f58cb9131340f481d8c368a371c241d792a51972146c495c7490eea1324606451b8e121d2428d89c7141a1b34364896b1bd646cc426c30f0ee5146e36584e70ee9116e3a4892682ef1d243608ec50c16360c575409f813e05dc2ad409f813e05dc008411f96de0bea02ac84d00aa1b2408f89a308b6146c2d3859b135224ec87d8ac31255146e02a811f1342146c2cf89a51312088c4d549899352015c4d9811f1b2a268a28dc93b134215ac08f89a300aa1b2456189710166116c28d8caf07f226ac78c8bab17aa26223f8c6430fe105f619082a105f62ad40be8d0e935f05f407e49579c3601ca22dc45b1346047e02a8b7b174e2ea44268597023d21365958054823f015c4d980550d9216942d08d4d109a26bc08f8c3c909b0154426811f0fd121364ab897113561c2c31a884c975325c402b89b300aa18c431d864313562c144d7870b12ae39ec426c84d15712e9e02a8b758d922b5a4d6c5a51949047e0ea811e934f065c0e5445b8a2a015c90940f98a2a087428f405596ea26b40d989a900aa0ccc07c405588b601544d344a39876128a4d3c45b135a06cc4d389a300ae26cc2ee89a109e208744d48581174e24ec6708ba897ab06ac53249ad88b63c644d64bb581ee2a8a5bac45b174e26a24d6c98916ea255c22d89ad0daa41ec3ef8eb7134216944d288b912752dd619e8d9308b526d65c68ef91e16247e31f807288b726b422d891f136a2ed484089a1065626a400a89a70fc6165c5ba4bb5931226d448f8015134e116c73f833d12761f8c2cb89a9176318a44d249b5935a247c00a89a708b626d42b585970b42) (q (ReplayFast.packedGroup 6 0x31e2058c00520f60bdc0588987000a28144ed81b31482015c51192cb2559117612a87a685ef00147718005259602c44c38005140a254402b907b1446276c69e92aa8163001405886cf158503f61508b630b790386259847681630014058859b164902c600292cb000a25b450b89510162267c18681df0cc627ac06f8a050af2285c69e81b31f5e39942a140b193d628144a885791afa00140588b0d01aa4294002907b036502c619983ad01c2343c05840e185420ccc17f900b0cc61162058c0fd09f10016058898712da27240028ad10a3a2ebc4a88b7b142e2abc1508a050666138c5dc82dd13d610c401d857508be117426d83f900ae321c56b8a2307ea03840be8b97075a2f3c3a2820516de0bdc0318531091212f2271c4e3139114764a889c916f6285c78c8aae816327245688951140a00144f58575016208744ed8d3d0166147402b880a816325b40588a1d00ae288c3168a0f175e108a316c6d51e3225b4568895106260ad400289eb1392267c6c088b901be0a4c50b82e50c7621aa058c0b10c7a0ad44b689c915a2254401d8a05000a27ac2ba8c890e2611ac62f88f507f2117435b8a1709bf1d0438040b1939200144f5896d15a225445078baf036a39346448a230f7200ec5028575185a117c5c28711140a272426f8a23062600ec4f58575126222bc479862d100a043405680b1107a20ec14b82b8970b25b45d78a0f170a308c50b4b8592da06d456889510626272401d86c9170a30f2644c42908622e8c50b4c8796562b4c5578a16985310541574ad195a2267c6a58005140a27244f585751a7a30a41118a170366399464f4c2980ae3612568c0051d02015c78c8d8489c727ac50b81b309c512960648b10834b044c55140059d76015c61489db12a2288c252899f000a2b4409d81a4800b12944c38333183e0012252cc29190e3c642524c879852202c4ed89c912a228142c791b1130e30a440589db043a28144e489510b1e31ac520851898d72dec0d94c29999614042cb8c291912321c29d8e0111ba247c36a8c6a991330a42cb8aca990f30a420e84150b2e2c243ef4c298a02165c6438c291a0215940bf8eb91f3d15ce2cb8b2b0ae5321e61486878a02165c680856502fe1a1a614c42912da2ebc2cb8b2b185131f605e8538955f267c4f58aaf242227aa127c24f0e0513460bc855a876f1c0438284d109310ed61ad83b7076a001a63dc3f91c4131964f789470c52265262dc82105d6208a3dfc5a10f7e106c0a38197175531564ef8993219a25ea625d2390fc130de33c81971d5130d6561897c978b251c6f68936842b085435148fd8a02165c6a388fd0a75290e5e28a4295a32b4402a4a558c8a191c03940f9880a03e2414c91f0ccb199429d44b98552293c2818a551e7612e40a188630ba63e8c0038df31051082636182089863193c3e88e510d5a318c50b4ba986324932588c39103922c4429d82d5082a16f21c8c2d707220b6a2bec4310afa241217bc2a105ed0e463d18f690b7906fe6418391037d2c3e48f8ab58cf60b4440a491f8c82247a554c41d246d06fe2fa8c83160e07240df82d90f4616f4544c4150cf506fe64181c90bea2c1c29a867b037e247a047c0610e5e023a51fceeb0b3a03bc69785608d0f3ae434384210a7528de0b0835e942313dc71849c392a6256c499893483eb1fa44d1807d00f207d45f4827507ce3aa24d1ce9b0fd126864ea894b13023f244b347e78c8a03da0bec2271cfe2b5c569907b1a9a1aac36485971a620fbc68f817d12ca259c4ac895d10ea25b20bece7f044e2b5c6a68ad30b2e0fbc0be8cf487df1b2419383f507dd10ae26b811c82fb089c56b86c915a6165c355907b0fce05f4211898682fb089c56b86c91cfe41ec6a6832707ea2b4c2b585970fce285c4e489eb086234c407083ad16de10ac8c28fa703aa2ad40be80fd00e5038615089eb142e0c9c81e8b0d01da07f40cb80d51bce3ebc8e980e08fcf07cc54490670e6e3ef2113c051132a266411386c9160a39ec5618955131625bc35e8422844f265c11386af0d62262c3f38954844f265c31a89a112aa1b8c69482271d6e168439a8a3e9343265c4c9907b1316312c00a8991258a263c28d8c2312dd11be2378824894700ec251492b905a264a094c0bb243204a247ec4b7180122b618f8fb29007165c196832111b91da63ce8c9e8e17037c587461d9d023d2437181028ae72c9446e451b8b2e2c9224fc3230b3a01043338f2b191214340c58eaf1cba001a134c61d1e3501463ff8051134104562b5924c80a31c2c2b982690e121ffc095882d194e00546488d4d18b6013c28d832715ae0ebc56983f50b2e04540288a3700aa0aa447e405195a6165c6a68c41075e2b5c19380150542014481e8bb901da07f4031882700262f4c3a78769093e14c429984bc8a3704ac3ff8cb90ae620b46538d4d18b641ec4e1801519221c2c4d1826917e2045445c8a110a351c2e73f8573900609a43ff8aa90366324427888ad259615cc4e1870b080a04ac2c08cbe915b268c4568ba912561b843ff812b105a329c601cb250b562fc66ae8d611a2e0342456c92b0dc2270c55485890ffe09a40d988ad192124ae55487ff04d206cc64884f1100604ac5618bf084d31ffc49587ff04d2300a568c309126509a63ff8ad11bd61b2438487750256) (ReplayFast.packedGroup 6 0x82e48c808311f61b64418892d04160a3c392926f1536203a042c08311f6021448488470e1624340e9891d123220c4496820b051e1c949379138908f0214484808311f601a40338065009a012402586d90922074c486870b923218be4188aff1259074e3d5858703a500263d0800889bf06fc29e841d082a39c4597408592322d6448a808311f620c449681f915fe09b404288fe84db0a3c13642f58dbe071c16987a3170216f2136c33b165108e609c8062810b021447b420b90622da449641d39576246404188fb051e074c47f8317061623dc481882f12622e441d78d5d10464114134828483a7246404188fb03a607e61c58b2316b9074e418892c839f1d2c34f41cb90b606e40a3411385524132044c2a1071643f2041c113125a020c4948089060a07e418a831911fe23dc5a3838b211e203a044c113125a2bfc4868919010624a42c1821d00ca019c02580690092013404490071235044e041820a821b0a8417a40878aca044c3f14085843a3af4486408384720194033804b00d2012402680891236021408688ff0106021c48486b71ef64a3c1fc8ebb0ae623dc48680b31741021e0328067009601a4024804d0112246c37092cb10a62b5c47b91311222434c3858902810723fc0328067009601a4024804d0112246c2b58ad312060c1c3e681df01064b2c42988f7182a2442041c06500ce012c0348049009a022448d856b15a6240c0ef88ff060e021c04189090d6e083a086c7ff04060e84484804712460e84670806500ce012c0348049009a022448d84910c661ac4484924f0a362434086861f00a22f02086c931105a2462044c26d11fe04340258069009a019c024806503a6211c10180891252072c248889b125a137c0cd81ce8397022449481cb0e4a321a0e5c6c104da0224494810d0f46080c762819b0396018463c8b71125909b6136862f12520ce460f462f84da080c63c8d4f12590da6206853684db2dec494836904da082c496906f043a35949264369821a080c35586bf01fa2422136c10d03f218bc49441f9862a0c3c47f82a112050436025804d00ca019c034804904da124408689290d760da45e3892d00960134032806700d201241368491021a24a435d81f903563b9c535838b060a0c645c788f7019203142904bc780960134032806700d201241368491021a24a435d81f90356074c6388846821b012c026806500ce01a4024826d092207e40d58083010a18bc77386bd12122cac76a8e7b0ad623dc486810d01662dec47f462f860a307a136c26d011224a2136c26d12121afc0fc81ab1dce1b040fc863b062a0c3c18c88ff120623dc0e48cc722ba1d345e387270ee909b6136862f0c7638fc3a4893116b224a2317c0571d0e246461e892c84db10f436281f90c76080c317892900ae2dec48c892d1cf630f43518c37032e19cc1368fe5039530f63a4882d126118be31d862f0506321a317c43d0c7607e45ef86c5040631e449687250cea09b43178c3d00c6094c3bf4c3d80ba072c0cb8b8712622d6641789188c5f1c9477e880e83f302244948c8703f223fc044892909bf0c540258069009a019c02480651e8212440da86bb1dcd0226044823980ae24b2044c6c9010a022448c882d126224543a485db0fbe15ac3178601104107e60fc8b7b125107e664381f9015608e4041808509be0e2c1698331021a23da26fc30507160b4a11cc4df123107e663c8fd71259074e5ac81f90472074a26fc5830b1a16442bb890d1212322447b4239925a2b0c105cc791251081e6c7809e83a7074c47f806900ce0194026804900963b0c24881f9040e075461e4207836a021c041820704160c5418986bd125223dc965890883a7190c10188f50472074c12d84de8473080c47a81f9047219cc32184de98bf12b43824b5983f21a5632187410e2a1bfc3ba84a90d272a6c6ed436991fe0c541b441f998be322c5ac83050d82190c1018319061e0c5447b890311fe0e2c8758f4f05420b4c5258cc717f207e434a86931e39322e6438c5e9913179c4884c87925a31e64188918924724642c0858f0aea243447b892312212d665ac8c5f8d9224a25acc04b009a0194033806900921b0424887ab0d5649343658b5912113026206853a8d2b190c35490c305fd07e6321869503ee07e405d800709261bfa5acc58d12312a164fb8c0913d11b8e150901287fb190c542433d865e2d620e8c33d051e1b8c1fe8d570452065c0e84bb987b242cc12e4baf8c7a365a275c28f0db240446e984eb0ea23e444e7904514f12e1636c901096df133c442867a89d71b64147867d1ba61dfc20e841b09d52d8e4fa883113d92c36060853c95a33fbc48982eb98920baa332c7a10cc92ad603e80791c792abe78c899094bb1b348084a418a1a3bba50ec2a100de3eec75248af85262eca002cd4d000921ae70a807290171f4487a4805800a25b418a8a208edb1f441f547118a6a14bc58846638a1e297475f85d281c3051c2ca8c511eb214ec700804300e6018c21d80e08c5b2b9420d81bf0a7a247c0658b07156904de287816502c204dc24b80a88a8748cc90d82fc8a3b02f429d44e38026192c1db445f81861e9a058c63d0cee02c433a42f7883211fa058c8f50832103c1db4005800a02c417b876d130d0bde02b8005163e4b2c429856b0b4225444f589db1016))) (q (q (ReplayFast.packedGroup 6 0x14fc3d081471fea12b4854819710ae2f8c7b78b87209234c49268659124a3d5a1eac3d514d6202a1eac7d107aa11ac87a803508d9124642689fa88db32047a7852088d71f4472d43d586621f442d180c9042a418219bc5a305eb08546ce42e98fd628c210dc21b061e088601a8d4f0f79086e01a8ace842b16f43d280c9181101de5ca8006805316f43cc4021805223bc010807711d5061648786c1153644e440a828d190500a657f802881d7110c369832308da28cc62987e6805f1d1c352402d998e1d34851402b8c7603f45ef8f4b22b900a601488f300420bd44754029919e00844758029117603ac461830f0056236c01788d3005a238c0c288df0c762df20c2c8cf004223ac2c18029117603ac42688c281d703ac45f8029117600bc46988cf004223ac01688e3042a061446588db0b06086c3b988de8437110c31d8f2f0d8a1d7435290bf1631061601788d3005222ec07588bf042a06144674215804223ac1d78220830b008455f88ea81d700a445d802111d6020401688e3062a3f4c48b40779062236a015cabf119500a601788d3119e0084475802d11c600a40158077117e236c2c180eb11961f5c03888b723d23dd2075c0eb005e234c01688e3004223ac3a486b911be3734134882081d7087446d80eb119e0084475858300ee22fc01788d3005a238c5fb88b711023fac46140eb805a1b34471407791b600b4471802111d6188c34540718da6110c2ce80ea805f233c01088eb0102153a010c02d11c600bc46586cf11b6008400a8ac311ae22fc73d88cf10fe3b5445b40218042234c46d88f30c121f1c1ea402f8042234c015802f11b615d403888f3002a235c27b84910a8d01c601088d311b615d4015802f1559008601688e3160a00b44718ee3119601c446f8029005e22ec35e80210ad6165c78288ce804300b44718ee3119601c446f86bd004222dc59288bf06263db2010c02d11c63b8c465807111be01dc2cf8cbb118622fc01088bb060e1af47b6407180e20c9c4618071060a061445f821511e61f2448b4215830a01c401688e30d8618ec3a48eb7042906161998071805a409c471402d830a01c47698185005a1f3419388c280e3061401687cd1186237c10d88bb0d6201c418283211eda22fa038c185005a1f1447988db002a235c03888d315fa1f8c467859b0bb238dc465421b830a00b43e6900f118500b60c2807111a600b410d88df0d5e1ac446588d91175086e03888d3030a00b43558eb7119e00a40158e390fc21f7c46583050ad6167c35b88b711760cdc7ba88be805b01c44698185005a00bc91a86310c6e18cc47388df0e261a2439a86d508d61ddc3f0821b19c20ba2316c8231042449413442e99c723adc33a86771fee23d4381405399760c8457e8052830b23ac04081850f0a08743d487af0f5623bc45f88df0c5a232c3599234830b23ac040807111a60bd44798185116e15c4473863705d2183c31788bb0676230c03888d3005a00ac48b82e5117e0a6c13388c68c5f020435a92348c1f2e44621826885d301c446982e911760c3c18a88c317ce22fa174c07111a615c44738637010219fc17488c3061622fc01a811b0dd248d2174c0f105d22e420c2c8eb00e2234c17a88f30ae2239c31b860f11b6164480388bb030a230c317827f0ccd1a2e41888ee8ccf0bd44798081005a00bc41387350d1518be040802d005640022b8c7430ae1061617a88f3075e236c2c8860f005200ac191828f030a0f7a307c10506220c5c18c88c3117e2bec45d42e985d209a22b8cbf300b2208a133c375054633f4133826888330ca433342f5905e236a110c319061e15c208dc1c7065e0a3c36c8f0b045208841c49021241e0bd46598045023621521c4c32f0db2071c14782291e16422c1c4872714a219f431f8df1083202ec022458b8c7e326a2b8c8b70a0e230a2a7c5410ae101c603888d709ee1f2c015802f0a9e124630188da80e31f2c015802f002a23cc24888eb11b615dc03845718ae22922248c01511e6236c30487cb07ab00ac017854d0aea15e446592cb116d0afe3d0820b8c8218fc28e41d39bfa1ff44fb41278cde25ea041c23d046a04f409a848d00c501a638a80571566260c093808300d2203a093c7151566015c505880d1592226454d86d90955020e02b89c500ae29ac0338e4d13ae13c4202821d14023f0c667406995361c5402b84e9024e282c0348a13010625a43728fa8824f18f46b4408380ae2a6c274812701062882093c38d15360dec38a874322a22a1c84b4083836a020c02b8e4d06f626c414a8365043a074c4f382b918c22a6c274805706f626c414a83651c9a275c10e8715086e0afc4a680ab0b3a0f5409341d380ae26c43fb867f052a275c10e854124b9021637290108107015c319863514262864034c6cb0d29019e02b89f480cb183c4f4404d9d2e27a451a899d13b21f3c74c404b8da200fe32187530d4242ac62d4019809200647ae803e8093012449480831a9a23ea024c08311f601a40338065009a01240258085041612440e986ab0d5a24845ac89310e923034580828f212637541b942e18b1602cc32941d380960134032806700d201241058491010a020c47d828f16b224c400a8919106218bc496890d05c207e40e988ff12122fdc37288f7206a2cb2423c37b1bb51c2e2868443147d) (ReplayFast.packedGroup 6 0x2bec52c86c103fa07042229116891f0a8410e831b1cb22d240868ef90dc642a4261908b028e14f448784b322a207f203bc7d10eda1f643d4883d138e280c2c687ab141a44ec24785b30902087445d80770c820704152919f00be11160308dee80ef43d44e3913b043a1e1c0a3807713d228d422284c30a7a17f44878c9f1429130e261821c888b27a44ce90f5138e44ec10e878700be01748d48047024610542de919f22ba19cc4a781771f5a2852091c05d00be087429e853b02be16bc8ae8331174e16f46aa812280ef08740a3899d138e1e3402f88bf0a7a14ec443815902be01dc44584450aae154c9528b95030620da03bd1a912d608740a3899d0f121e042de80a901aa1554672855705ca2e546bf8076917f017c10e84150b7a467c335809a8f1b08743c684c3883a105484580630b7a130a3c6cb49043a051c29e85fd121e12cc50a811b22a225ac555878d111615a46729179000d1e363c2878c91771ea43b6899d0fa243d441e89c70f56283489d8481043a1e14065891f16922d9c0bb896b142a462c832862500e6222c3c6c42925910efe1df878c916f032c8cf48a5843a106c42d853b123e350242dc21d0f42051c0e08678907b20f43d487ab0eda283410e841b0fa244ec24785b310b6220429e853b1fea16542d18a350dc6378a440c21d083644ec3d0814703821b5c33c485ba276215e10e80cb169120f63d487ab0eda283410e841b0fa244ec24785b3107a215442280cb123e44540314855843a21463d0906b028d211641e821d083644ec29e853b0b2a168c87a85fd2142422c0ac87a30c7e190416a80a9063638cc7f18100907b087489d88331e4a106c030883d0f4218fc320891f01c214f429d84b30b4643d402186d708f238bc5df483da142087241dc7a3123e0b62419c1c70dbe3c523f5c63d10ae19ea3b6c76d09371c943974141843a126c10e81bf028220523eec82f130d1cbe10e880d101e17cc54d449b9ce21074397849a82832c1c10e8ae5019605023b6c21d20de469a26fca0f092f20bc4fd448f891e125c26f821d0bd6203226fc497091e1ebc3d5821d12f227bc0df8aa90937087457281bf161e14f224bc497091d05060a086730a79125e10e84971d4249dc8d34497843a1eac3d7897913de06fc3979240891f1ea43b689f686ef16f455242518c7e190405d4141a0b2032c26f408d9c92023209bc1b90679048606f8108819b04dc0098141002a0e9c613848f02422f448e185eb0bd20ddc66882510496125c0c580cd09360f62331ca1913020c2c4cc449ba1ea16843ee9138892f0e9c0a0812117a217a466884972385048624783a7184e04dc00981410a0605d424d8f370cc6122c29e85370fd6415c668805d0496329409083d6893705d41d38141205617a4668849784962e7a247c3a7026e050428184971e6e398c815823519a104de0a08137238609541d38f9c826f123c12a8503030205fc87b81371e6d123e281825500f6126c0c0814106c6387c504413782820d747ce848f04d604dc03147eb802601e4281902b04823cdc7ec848b20ad1f9e28781430ba51f5e50089e721be180c00a89f48f3339a44b48bdb13351e560e08f8a8eef16943a3c82d128902c638980b08cef19dc304473192ee13dc4bc46e98be6320c54d8731101d128e2518976848f091c34446d18c66173a333c6670b3903ee0ed843101f622e469686371295128e4b98fad126d0126715896a8043008402484a28d1700840248a5281cb012407246898042336a00bc0210092005a279c02109e5000601080008cef008441d4667804220ca304c02100922142035c049004201aa2fdc0491079167602488448b13012454a44a9809229ea23bcb4914b111b6393908a881737947598962833b06740cc840a887f31c421dca0d13b233e461c865c8817317c27142d78cb2283a140c2ff135e0bea13fc9f7141a271c4a789d909e230e42c48bdc844305ec142421b932a25545e0898a822347dc4d8400f85ae088410d803508da003c1ba811083a7074c3ca41118fa2044436585e70f422df487a411181021f4487a8521110607840ef8d5d163609a47e7407783be2852007c2d7066201dc007843b0815003e198807705b6003c14082d70b3a1594088827f081716f4169427f881611dc2548cfe80ef0a040308035066201dc0e6827b0c7e2f7a13dc5bd0bf501de16b846d0332065c03b87d121ea09ec1344077801e0b5c2ce843f0ccd003e140860908da0b5c19887d10f4a1434169827f001e062c03b90f4801f066402f880b00ee0ecc0778c59001e060a03bcd6100ed09fe13f880a85030b5c19882810f4a143416981bd22b90a0616b8667066219dc13483b10d120634031828107b11a2613483b106620f6a33bc59d087f1584452843f00ed199e236880a8c5f027c2b2460988da1f4449745e78b3a3e0422188e50aca191c93c446d94d600d416b85e708d90f560ce80bb0c7e073216bc21b006a0f5400a82d708d611b61c5846c8a8f0054198837505462bd41d485471b1e062c008855b0bf702ec16a454f939a180c4e7454786ea17ea235c21b07aa0b5c10e80350fa211ac514924d0dae00ac44186b50a430bd44b5446b843a1f445148f6f249a1dcc82382f59062258216bc03506621f442d180c91ebe085416b82f5171e06ac84584170a76)) (q (ReplayFast.packedGroup 6 0x51c0e087a500121b144e286c712d200ec31d80ab019614b442a871f0242266c34888770566042418282d305f60dd41d59076856703548684121861a0482144c077164a00245f186c5138a1b1c4b48243129a00ec6e3821d1a2221f44cd89e7061a037c693821d0a7214ec25b84150ce246e2121cb2517c6087419880a48433087420e853f09762152052c0c9094a42a40a34009814a2b0c00441bb843a149442d40f594061ed44bd400981ea45f431d80a5043a086412181bb0486029407a821922fa18ec10e87bf186e105414480090b9a0acc0fd4009843a002422f42b3944a2a02144c07d00f22fa2121c21d1d6e029210ccd4d014907ae4b587b512a506ee56387e881eb015c052c07701ea478431d913b0902087405285011c9e19cc0dd841d153620440e1c5f5160e1cba0ddc21d0cea193433c8b071906066c58640a580ee03d48f0863b2276087405281bb082a070c3e041bb80ee03d489d91e1043a18ec33a864d160e320c5d240a5a3c218ec89d821d133602940dd841b083a105429685351d12086457b80c083771f5c10e8675160e031c41e40a5933644ec8f087d7043a18ec05281470386193433c8c830376065c29f87e90b4620f20e1c21d083a14a43ec40a59336478431d913b043a1e9c0e180a50342066c58e8e888387087423382b2814b18ec3d3821d014a07ac29e841d153607ac0e18813160e06340b341eb843a18ec2f985f5160e2dc20e1c7d7107903d610e82c501ea1e8c32381b98c8a01cc0dc41a9838608740398e7103520b620e1c7a1043a17cc29e8539082e16ba0dcc1411fae2e3c19781a99fd2073207ac2c500ee08740d481eb0372090c4f380f503862fb2121c54100ee0b140d482a103d61f5c0dc85bd043a1e1c3c092411906070c07e8ead22322b120f5c5bd0f4a120410e85f3082214f429b8439199a032476041b9858a39c40f582db035201dc3c38331065e06e20f5c21d0196018c0d482c7019216f43d282c500ee12043c381b915e60a2491b82290a6a333402241b9929a0a844cd80fd01ea382c41c41a9858a08743d381b9035239c416c852b168d06a60dc884900ee08743d3850113ce051c16287890f0217cc0d481d503d607dc4b4899b048614fc0649166848708742938fd68353018410e87a7028e06e472088490a02140c2828077058a06a474490790e420b44121852711410b4610e85f30a7e0324352842900c2279c3c387810e4212d4121847f0702010c9078a011bee38120dcc849043a1e9c2808505028e0b140dc8197037a1a947448c83110e14fc06480cb05a2010c0318b35096a11fa443c429043a01dc28089e70f0e1e04443484980ee08743d385010a0a051c16281411416048c1fc8529109206ac0cb8e89082e48dc384865a909308742968fd7058b2f8c31d8077090208743c3878115be21243d285bd01ea222c20a89e7085219e416282cb1622221e2b587d70a89212610e87a7028e216c29681c1083a467a41ec9e70f0e25346fb8a708fb32a6c408476d8c52280223bc6291299072e3d281ca824711dc09146e3967e2054641828d07c111de57f821c889b41bc10e41238d56113409187b117c61ed461a4123889a1aac10e876d2282048c18e844d0eda450409186ab00ee08744b48477138a1adc5098d110013051c28081f7001119ce224888a88ef1db422691410d56087423b80cb123e2d245a244778eda087422691410d56106c42d8123054214f423b81c9205621148a08ff50dc511de10e841b10b614f478a8ff505b1048e226876d22821aac10e84770aae048c2d188a48aaf032419a81c70721048e03b876d138a11348a0821d08ee1aac4b486b71426243c31d8f4b024619d420a85bd22b9048e10e84770d5601dc3b689c512d211348a086b7142618ec7a585570382051c4878063008e19cc10e914118a203240914557843a45040648331072111de03b876d133611348a086ab043a25343ec8969107a271435b8a13121e18ec7a58063019611dc5d58415237111de8a0821d0382051c23b84150b7a393a23bc21d028e243c31d8f4b00c6032c23b853d02b216bc07a88e51f6e155c054483d80ee1aac10e8787114a16542b5883993ce1f5c53847d9889a1db48a086ab043a071c3ec841b106619e43d1891f011a3c3c7d0902b235e17f23ecc44d0eda4504355821d008a1f6441bc63b15bd1f663b6844d22821aac19792c28edb11343da86ab043a408c2b585970b4a1db23c6c82d00091db63c38ac315ae25ec4bb893712de19bc53845fb8bf626f2394c9b90d6e278a2fdc6b713f911de10e885b0a76380448f8476889b1aac03b8a1f0fbe01dc50f844d142a08742d085970b4a271c4f49193129e1adc4b5900f1aea2672226c077143e0874226917d141a408c2d089c70d7a3f144b5444d80ee287c22680771a9a287a226cb7b130a18ec355821d0f0e2b2c2b585a10b2e16943f48c37082a1134743874921ca17ec0fb88388bf73c6476d444d843a16842d2894f0b2e113403e85fb1e3207ea2fdc1d513d207dc6d7899c84a70174394825314a1155642485fa89871404064831f0b322c42260c9c7140616342d989e9146a3544685874908523b92247c6d9063b0c744da4445898243fa03bc7a90f561db450687d12276087487a807705420c6c0868e591692123c064891f07ea) (ReplayFast.packedGroup 6 0x305a140c94722fa0c840e1821d0f0e00544fd8afd0b1e262428841bb932a1ec44ce409783d6048c03b809703762672116d2c5131d06ee3da8ce112dd02861558280812f01dc80780770daa087404b91130a02093c0dc8123001206ec0508321169e070411641bb80ee1b5410e80972226140415b81bb0589025e03b8327012d028607a878701421ed44a78a15138e27a48728ffc81431e1c05042c5824603d412781b900121e1c00a82c5024615ac12780090565025e03b900f012d0b163da80a192e619bc05042b38f0e28544e389e9146a327a04bc21d00ee051c04b863f082a326c04dc6d51d51025e0dc821d001201dc127809b0186402c06a814708be025c159862b1c490ace2b5824f024600243c380f505661ed44bf866f1dd10ace127812300121e1c3c0922c812f08740a387e50566030c22f9101201620a404b86648567087431f841519362ce204dc1470b2e026c6d680f70c7e105464d88dc81ef030c07b900a849f01dc10e8ac700ee07ac091824f133a08742d08b2722f9093e10e80770b4207ac09187b1049e45f45938994849f2b1c10e4243883611ec23f84c71af23c1c6a04219896e3dcc34341eb8432048c03b8d4d03d633844b587b112c508660dc812300ee002412187b10f6a08743c3907b0432093c67081c3128e14447d689be849f1e1c251897e8433087483d8218848708743c28a1520f6271c8c589e90433146c2b98eb722fa107420a8b0880470a8c54b837f0045070e50387b1142906e603b833f043a186c03b41918b4a0ce40524149849e37620a0c9bb0c0626f2091c05700ed026e04d84151005026e280880322262ed203bc0770136478424d913a81b3051c29e40d38de6051a04dc09b089a2f8a04dc0770292266c06980091426087404d81c1028e03644e2841b1eb2090c29e40d980ee05244cd809b038e25a40048a1301a608740e0814703be03644a6830d0356048c66e40d980ee08743c39265202a27142b5859913ce1f5c64f409b843a036420e84150b7a026c064919e8137087406c8077083627140a4899b0012284c3c38781129a384404d88c113cd026e10e80d9082a16f420e919f123e026a06cc0d900ee05040a480d313ea002410e8191043214f20c8c0771402266c509821d0a02279c0c880c908ed064603b821d0a021f5c4f387870a7e15ac4408c9f13890526069807702820364004821d03221dac0a481b90a02070c29f88810b5d070e42b8854837301dc00480d901a606440a4821d037214f20a4c21d14020a844fa8a130836107420a89c5258a279c28080e10c4a440448f80f7063a14e416c82ed0152055c0a4807916e63c4a0c8c21d0382051c0c8821d0382051c06981c30a7906463358c9a81c3140464d40d3828203640c880d301c2087415091af0bfa12ec33d891f063637c2070c0d3032201dc06c89f50012284c10e81c1028e280407089c5038614ec1598599258a279a02dc63f2432016a159c1c703820a842d78c9b0c7e03dc18d900a838708740a381b9923e326a070c21d038207240e3819100ee002450984810f0e03844f387d7037203240398df719aa222a0dcc21d039201dc0e381c1032203843eb89e71402034c15085d700ee08740a3853b0ad603644fa8009142612043c387830372035469584291116233405441b980ee03644fa878119f5034e0c8814100ee03644fa8009142608744cd80d3138a06e40e181c9038203840a38a0113ce090c29d85a308ed090e03b89e7090208743c380c900e625346fb888b01be10a47d741c3843a070c10cc0cb123e2d2433d41c3890208740e1867b0cf23fd416c87a50b7a3b2c29d41c38f421e8c16c8ff5108906e610e86df1066071c33c8ff51075034e03b899b0012284c10e878701a610c445e89690aae35ec4a641a980c23b62069c077133606440a080d90012284c091821d13ce31444a681b912d20c340ef803b01a6354c31e87130cf5034e004819100ee0874628894d12d2050406c8a130246070c0d580d30f4619ec25d81a90bf9034e0d5821d0f0a46bc2fe84bb096619ec48f921501a61dea0e1c03b03be0c34091820c835308742808e010196422c03b8a1909020024509812305b246e43d1888b0cf619e421485530ec620840d441b9843a071c19783910196247c33d84bb0bf906a64808a20832301dc10e841d082a14d48dc821d0a5210542de866b0f4d036606c8077002a43cc51040d980ee087406c927723c10366750821c8013064403b80d9001247845b4913a8323002403b80d9043a44ec0e191e08243015c8be40098d92002206cc0090d9204840048481043a03642808243032216f4445843917c614bc20892408323087406c850123ca393c3d381b917c5036603b82b3129a229c090856b0cfe08744f381a9028e06442d784570fae1e1c3c085490a8a03641f241a985660484240821d035214cc52a87a70b7a33342d741a9858a0504159821905421e9c323864503520acc09080090da616ba10cc2b3024216bc03b89e705660b140908009043a11cc4788218858b0acc090800917c61b142d742b38242002410e85a5089a1b045f14289854222b2090c21d20de0482121c68f1599086603b899b13ea253403b876c82432c9403b821d17c6090c4a68dc705121e940a381c1024208648cf412180ee087428089e717c6))))) (q (q (q (ReplayFast.packedGroup 6 0x28a46fb8093029e27ec282840d0a7602ac0da831515dd00063cd8297053244dc000840881271f44514801b0a0a28bc206856b1c0206743e880d31bea076c2bb8b49179e2cfc4fd89ff11363d5a00dc19d0fa2034c6fa81db0aee37dc5178a2b145215ac0de809304163d5c10a801b16922f3c4fd889b13fd006e7c9820b09763fd438485d70f5e01740638159003633a44d4401b8406095411989fb0e6639dc00d423388361b5c29d87a10cf223d41b042158fa228a40de80930416034c6fa81db0aee37dc149925304ce264a105c5f5167d024e3e880d31bea076c2bb8a2901260a4c929899315fe1f441338df6829f106c15f90a0812706743e880d31bea076c2bb8a2f145215ac10a809313fe2bfc7ab889b13f6106c5c590a0812706f40ce87d101a637d43d781db0aee37dc5148a2f0ad6024c2f98c830bd608cc0a3851d07f2106c4fd86bb036a301c88f83b6812706f40ce87d101a637d40ed85771bee28ac5148a2f0ad63d5c1458147003627ec20d820b1629006e049810508ae06d435d83150f5e0af4522814f06e2006c42c884b108600f4131428b862a192c85089fb036a29146f68365135239dc23888a902b2171426842158fa2034c6fa819d062a076c2bb8df7145228bc05580c7017a08544fd81b515dd08ce2f98c830bd608cc27141bd8fa2034c6fa819d062a076c2bb8df7145228bc0de80ab018e02f410a89fb036a2bbc149925313262a2c133d0f5064a0ebc5c88b130856208a10ac6411e8906f63e8819d0406076c2bb8a29145e15ac29f8259083627ec0de86330c6a27f44ff86cb0e821a5487a80b9002a2e1c2578c331ab636ea0dec19d0fa2034c6fa81db0aee28a4517856b0a7e106c4fd81b50d760fe43d7865c833b076c2bb856b145e1f445148df712c2067420b81bd042909663d08538833b076c2bb856b145e1f445148961033a37dc02081bd0a7e031c03186e509d211fa10ac063018e063419d8da4837b076c2bb8961037a15ac51787d11bee099c12c8041042909663e889fd051643d419d8b2d1726096402c83d884cf1b944b041bda4b206763e88df706761f446fb8a2f008228a42b5819d037a018c20b84b319d906f63e88df7145e01042b586e5037a085613380e6837b076c2bb8a2f0fa237dc37290f913f601040de81ab04da075451480d31bea1ebc04089fd0c661ab46d089fd13f631147b041bd8dca2dfa0cec0c702be3692069c1db0aee1f446fb8a2f01a600d44b040d38fa228a46fb80c90ad628bc10a81db0aee080c2268f95115a30fc0de80a51bd20d9428189fb13da1eac42784230a7e175c7fa80d3033a30ac7ab442383b615dc3e88a29145e37dc101844d037a140c2b58f95014a27ec35d85050f42032461f8bf90356085445683f9082e39c47ab84230cb511363e88df7001e28ba211c709076e04aa133c44109ce11f2110cd3512b9076e3e89063145106f62b590151f2a029410a80c91f6630fc6f4853b02ca06f420b806280cf0ccc57a8cfd04ce0884493400383b625e418e844d1286117c4ee800313e63d8c3a190bb1045000e0ed89791a9a257c00189ef00ae27dc033842288bf2fc418e444d9d76000c4f792cb137639fc4e6840500ae087c4f6921d13b90f963648c4a83b7015c4fb831d000627bc5bd89f115861b844dd81db128639fc65d89cd13ba197c47080510c02244a0edc31d15861b844dd8b7b13e2353408283e513ba0fbc0ed8fad13210f9618e8ac30dc226ec5bd89f1000627bc02b89f70f62019c28d8571139a27cc64888b480cf1aac0338ac312f1019e0018d4d12be27bc35e89bb0d6227c4965894320f63b8c16187d100ce087c4e6890b13d90e4e8758990872306d43d88293060e0ae2103c061051a08d42719164820f0c9c58983a3040e041a13ac00504ea20b44fb437f9082182204bcff9012e351a190c709156501b62148aac80b7190431d805a80072abc190800300d90ce6361863b05d60b463618ad715862b2c31d8d871f723c8c16889a303f6173461b852515010c8600189bb063a27b46c3895f13e21f3419089130c3e18044ee8575117210c44a18e7f1d322732190c9f10f9a0b7400189bb063a361c1908e7f01f607744ee432180060c7436a87df17e21a6213ac7d100cd000e18e8d87158e3a4471c86db043a2734161894313ba2b0c56b897913220a4c1908899000627cc6348d390c0227c45988825177e0ecc13a4321939a087c63f431d8fa227d400289ed105a019c4fb406d9b0e1b0c5618ad7204e0cfc4a1899112f218ec0368eb713ba0b6e6d587e880db361c3618ac315ae409c182833f12f2264414989430c7627341118209153206ac03642d18c761b0c3f486a504d22efa163c43904a90b161518ae8856701f403c855c85570054849855d09a63484669909885072cc49548824804b330c7f783a92552133c26980248503334c70d424f895a376441141eb82c60e4c16a41858c760a0c0c241c3943e39842da41858e4a06120dcc9430c062512091ce8b0009025e53f8aa280ef280c3d889fa801308740048077024606e4127809722fa07ac28d89c7129e280c2c781c30f0e144414090e5193d0a064e3894f1406163c00a82b283d7048c04b81eb037601dc004824f03721ec44df87b1128e45f40e1821d050200144fd858f0556146c28842ab8f0e) (q (ReplayFast.packedGroup 6 0x405c74c412b822626f428a861f07ca0242089c0dd067e3b4c0894091812227f2089c11313fe27ec31a812b0a2a1fec74b89bd0f6607442a88cb512c1074628a87b3184a34da089cebb01bb03744bd83330a2a338460f81b3000630942788aa081bb14544a28113000604ec02a836b0e7a264c78c80dc82272514059851504022242085c927064e09c40898b1309ae2fd206ec045128a26f40e882c08123277c03b88e080cb25ec4b98975073e25f2029c201127a24fc4a382e31a762512026c26701ba014c5bd8985009a276410e8091141a4b2c4a78ee3016627a450190e51a9a25ac546831318d2267419382bd052a2dac4d94053809a1b840298ac31309014e06e89d90366099c10f831d09e2013496583f2809b01341048ef300a6042c06e89d9138e099c51189e900ca1f1c2b788e11d3228542148ba28413042c06e809104c5014e4e380dd13b2014c4f4856f04ce042c104405380a625ac085809101ba31cc1314053809a02445068203042a06ac546829913d2014c70e804c853303744ec826702160c74278804d138e288c2b7902d1c3a285210ac091141a271c35e8a1b01ba087421f410b81ba06cc048804d042a042c7038275865a307a10ac1b30656368a085c04d01ba38740d9404d81ba01340d98c0b05310136085829904ce167c87280dd13d2024450689c704ea25ac35e89d9009a23842148a1516f61b245468be504290a660488a0d01ba27644ce827512d6253c75a898518d6280c0488a0d138e03744ec8267063a087c71b4275812209d402281d084eb042c4e380dd13b2099c2cf89e921ca2c144708a14842b087421d410b842a042c19f8f66842b03744ec89c7042a1604501421581ba276413381b304130c742788091141a271c10f8cd8821726744a780dd13b202445068d29164a25ac75a898481bb41ec04889c7041239fc06e810b0423025c2cb857304321f7a104c0dd133a0244506810b142a18cc4f48d4d2319037650180dd0ad62b4a0eccbcf046a050c3818863092a001a06ec10b142a099c73f894f012228348078ad315ae41ec4b585970d56271c8c989e921ca00ec61684dd04ce288c455896b13d239fc4a7810b142a46440488a0d0a8a2a142a684fb01ba162410a903f01ea45ba085c091141a35344b5810b0d7a39ec4e3410b8d92042c56b899c82171b245618985012228340da87b91cfe253c3648b2b20f63adc2b589c70076253c4f480df05260ad418682dd0216084415c8bef22f502460ec80910412285436a8f191a9a26744b587e1067e228a104cf71133a1b0c1338209063a07644f480911406088c7a48aa6841309d450a863b04121b547a4894f03b227a40488f191a9a2b0c4ce82db130909d610486d51e9207640488f191a9a22c2104c1b303b2024411141d981221b546a682750c762dec14c8f19165608242cb8a990356076214cc2750b3e2caa13ac6d51f96099c36a8a03129e2b0c75b898513b206cc10f8a2704e9024671c86db15ae3a444ce89e904ce253c06f8a03163e168404842979df2402a145c0150c861d4c35186a1088210f4257826f84de36ea133c28b04ce005414b899d1c4a1f7c739859b0b42253c10f923c852f0054001828b04ce280c3ef859b0b4e28b2145c6e104cd09fe0cb81fc84cf280c4e38bf113d215d400a800309ee28d46a882671aae26145f889e916020e5c80784ff1c89099e133827f181a2c0460f92a50796375213fcbf1142a1f8456b833f1161099e50189c717e227a42ba8015000613dc51a86c91aa1098e10f827e842b25ac4c28a8d0cad06f603c83bd182506e6152901e8283055c04f40f58366140c32a40d389fa399203bc1b91a9a1ffc0dc80771cca001441680d31586442c07a8049028239ec965813b14be251402a925324c610da0a0c1b901a6050456b813e828306e403b8005105a1ffc0248e6501a62b0c88580f5060e050409d82231e1a01520a0c1b900ee00140698ac3221620b44ef881b1e92433207ac9df13fa06cc7a4907b1a9a2b5c4a289bd009222e409f40d3837201dc002882d10321b2437086d501a501de3008077181a278c02cc82510421d3c02c40778c0220940dc80150006180c3ff814100ee338407a4141837218041d7813f002a000c30181bd13fa08540a092cb20f61b842a78c2521aa2b0c53c8c56842b244c4ff812503b735344b041bd8c020ec41d98b31000d06e63ff86010fae3fc487a80010f5220c400a89ed037a06e4606860117221ef400a89ed09ee2e5400080811106076c10a830b061e25ec567846b023626f473a82338862152c16f8660842b18045ca81db2499082e1d9904483b7220c35a81db0a42016400381e5851e41120edc8830d5628f435a8b93051e14820dec4f710621ea43ff81bd0f7a0ebc67e90bd03c2220c0ed897b24a60c5c1b59007057629142908ef503560a3c19189fb177213aa0edc10515f6148435a8ba8837b041418881bd05360a4c0f0897b15ea116c1ba8d9911062d748038520837b037c18880811f6a152c1cb90bd05ca4934340888282970cc41c240d3937a13144fe4093a34e478200dc323029607c40f24001833a1f440698df503b615dc2b58a2f145237dc049814f13f606d435d801b07c61ebc44b8457145606f43cd80010cb2129c89b41bd945e076c2bb87d101a637d40ce801b0ad6) (ReplayFast.packedGroup 6 0x2a6a141c21713ee0a063748b6884eb0dd415182d91c8e0b52133c00316c6099c4fb8c8113dd099e00189f500b200045b189f707162d1c83781f9054e17e44af8163109a0e4a02cc9ed000627d4417826713f209a402c426793da000c4fa882f1aba27e211cc00315fe08e202ccc0d00b227c2132c84d13dd098e41789f88497055c2ad41bd82f606f2122c3af112a05fc098423996c627da111c14706d2088a0a0c2a9076a05041b1423784f2060426b8006810708ec11a8083000e12246918238845b0e94585418f851e0cbc1ec417186360a845cb83d7031e05c45754227943a03c44d2850704c2143471d8568842f000c5b141d98dbe071c0ec8b8d0cd9066e000924c81fb27bc00a8a0e80631b1431d8b4501fa089c6a085a108361c945d5803108d2066c3a490f48337182c109877c806303f4362841b175618ec5a28ee500621d9410b40fd8d8a18ec113819b01fa1e9a0cdc6c50c76106c5d58ea9033618ec3d382279c92106c77686c51756089c4d3863b168a1c9473d8b8721e9089e20d814703822eaa0fac32f03e9088e0a385370a72105c06080628437033411b825502860d8c7d1823b000d081614783d916ba40440b9874c84031d246de41bb8f5249320a7c0e313362bfc3de414b8c7a1c4c3a1862c81c7053c4cb814b040a267c00a89911326038c2cb85a1131e4b144c540e380ae26741748201037608144cf8015029e265c4ca863302962c94113857114b6434c0718f8e840308044cf820580ae24ac4ce42018296080483d898a8403264c00a89910296053c4cb86d51d6e08b20a7c99300ae1b244ce8023105a08044c6899f044e1d240a742018c86264c4168ad1133d053e02b899d004626344c986c91a9a2dec595863b1cf63a1c3058c37152244fc4168c0d133d052e4c6802300ae26720a4c5a3029d04c660d8b90804b080450c802514264aa43ac8069026218c43198a0b0e261bfc2678058826300544fa92a9040228645f989e709ee0ebc865875902920ea44d8811114022fec0a5821c816f39844fa89e709ee1f5c3fe8a01114e20041b7836b06da260c3148e850b6a16dc4a689c502620cdc4eb8a290ace39f405b84a10aa908060a483af255228043a78d6113ce432c102820115fe052e00a89f509ee0ea44d887fd075e04444cd92a90f3e18a45f1913b129a052c1988821038209ec26784d31115080600a89f513ce13dc1d790cb075226c43fe8200840b1bac318821a8293081431881491432086e79f863714260a0c36082ea829308141e383a9255200943ac8a130c66282c389877b0292139c66f4205a552358400a89f513ce13dc1d790cb078e0ea408889b125521d3c1028a9b0e5645aa102c9f50ffa1e7c5f1913b08da081210ac0090b6908261de83bb000e1d3c38a8a7d099e1c0c1a4880e8403087412241ff86323b220fac1c71f1a19e42de840f008a33ca0ecc2511be1041e149826481bb0cec6eb40bf8b2a3c4205dc2a9019a140c5bc86ef097238546b581d92055027e7d68a068123191c32280bb1899022e31d86c303e9012e19383a3020e0bf417d8379013e09ac43181fc807b0dfc01e402381220e84048851501ba008c15b86d50115008e06e81ff0096434c09580911aae005400180231a62014410d8201017e0152100c7ef09e21ecc51d40bf8256019c048402381ba01dc09580911aae012c00a85150ffe2db43a18823030229b426782010e322f3c38b80bf0502241c01180ab079d02fe3d1864b0c922d4405f8e0e84032db4267874310461bfc38182cd0c96092c0338dc081bb04ac30f8091025602c402a8d57009607fc00a80030fde13c43d980dd1a62014410d829b1ab2281c4b28bc113810376670809182562fc404840b195063584134846e81230374058812b002a000c04885e3040227849658e371371080605880dd03fe012c03b812b002a000c3f780910402082496285e31c6e281a104c20925962702104d2cb002a000c27889bf1e6a262a100c97f259632b206ec0b10daa4ae2058c1ff00ee02c406e80b102560054001887f0121044e63289e0816307fc02590d30256005400187ef09e21ecc49c8949126e0a4c0588ca1128d02c66c389371282012c4a481ff1272434c03b812b002a000c3f784f101221ecc79a8947022618dc4a580b117ae24f2089c015000613c449c8cab126d012e364820902262c146058515040207fc0958015000608540258c1f08b60c1402a89a113862f1427887b3126625bc4bb84bf1a65085636482011816145491342098402302c28a8ac3164a1b3c2d541138d862b0c31d86c3160a080409585151596088c3a48e3f0226182a100cb33025507fe1008275040204ac1048263042a07fc413426385e609a210ac75d0ebe15641df80071a9242fc28682f1149a15a20ffc3bf03fe112c28682f90ad108261008515064e2b4c83a85aa84030804104851515a601fc2d5420995a604ac196820906ca0ebc1ec83db051e0a1c08b8c40841304ac00a80030fde02442f187b30412202477b805084130cb476942018c1e04aa0e8c973016624f2095c78d0121044e2328c3681bb25dc634896e8163005436d80b08097012c14540918122214c28a8d9100ee277c04892cb21aa1b84965894514e22b5c4c9409181ba3aec09580050a2a044c4de8e9713be01dc04887c70d92))) (q (q (ReplayFast.packedGroup 6 0x295c2fe40bb813a14042cb8037010e0e0c11a806116f20d3c06085fc810f08d41ad835f0f4609548de8a5707da18ba01bc5010b2e02a404e86ed040e1bc48448d0908ba0d7c01b80631496021c05d853b1d763cca05dc5970a020f9c2b085c10351021e2cb85010a6e351c1f380871e6500de02e889d006d02a604e804b14c2051c05d823501521e8c12a80bd0b2e033c10380631c02103420a83e71d761a1a103c4bb0bed033e37f8a39091a380403140bd817602a41ac834d04aa0a8c3d1809d14c20534001823b046a051c02580e31c9a249c02680770c4202f42b585a10b4a234406780ab0a6632940ad8183000e124c37f82c7088e1c4c8be8d4d040e25dc11089e0819f012c05487a3013a29840a380bb046a053412a834d017a169446889270c420d6411d80cf0a7a088c37f848d0926018c95880d0844702745308147019e14f402580a90f4602ec11a814d04aa0d3415180bd0b4a23442d0856b124e1884726804d00ee0d64001823b0e121bdc25d82c700c6057c0c18007088e1c4c6a6820712ee278c80c89e0819f02745308147017608d40a680a90f4609541a680bd0b4a16842b589271c9a013403b804b000a000c11d83e71a9a07ec354820720cd02f672680cf082228e405e80630a72057c3ef876f07b9033e29b8e03097612b437f40bd882228e403185130ede1f7a054c09d14c202ec0a6823b046a051c0258e1515822d8432186fd045a0d7405e82a7015214dc29c8223180212c48f9809708a2249c11e862109b2060c06840a99c9a165c026809d14c202ec0a68ac10c86012c70a822d06ba0d940a38b6101c609640548957124e001412f82af12ee27846a680ce855f037c3bb425f8b2e097a12cc597013a298405d814d1582190c2b5822d06ba0d940a38b6101aa096205ec09d045a0d741b28a611582190c0a38b611c2a02ec0a6823502ca320c03184b7017a02a415e853b01aa097e2b58259809a01dc02590d3000602740718a471a9a09644bb87310a9109665ff89e1019f0e444ae40bd817608ec06780d1013a29840a68235045a0d740b28063096e2b0432181471c2a255c8f980bd0a62249c11e81830c4241ec46e423d87a61f8a067c09d14c202ec0a68235045a0d740b2806315821bf43218e15009601ec11e91f30a62249c06784d304bd08f60a382bf015108b605d809d14c22b0432186fd028e38540a6823b046a04e404c813d00c6001c15e823d096e12cc29d85a1045908f604e8a611582190c0a38e15013202ec11a813900c60af411d813d000e1bf40a682590a7a1684258822d88a213644118620840f13dc446414d847608d406690852056001c2678fa30fce0d6452740bb813a298405d80c10f462cec12a40c19c2a050c1b140bb813a298405d80c10203385404c83628183030405d809d14c2051c3d182a304aa1c1c1f485370b4a32947998a368183027444e81010182292c2fe40c1a0ae2d5205dc0c10176040625d84ad0e0502ee04e80c1113a02ea060c09d14c2051c29c853d0b4230a433440bb80c6109404e806314c2051c3d1863d1b9617f412c853d0b4219a204ec09d06aa02ec70a8143028e2d8409c809906ae0d2c11683470e8a41ec6a68bcf0cd2081c381868d0a7902ee04e83551c2a0d5c5bc864b0a06134402f83b7029a2de428083a90a06393472b809d047213b40978a97090239942dd409d872e012c05d8003013a2de411e8501018209947d88735225a00146c087f50db9030604e8e7706f22f3a04ec09d072e012c72683a9009a001408080c1078a186c57e882d18a904061168e150c92124c1a987450e0d030602583a9017639341d3822d028e0954157845d06c2190c11a86f50dfa1be406080a9057e018c160810120f623f2160c33f0b4a1d6c0c68e03025a11d421042bf828e0af408085a51efe0a9a15ec5971f3d030606091f300c6033c26484d3057a14c412f42bd897a14cc12fca630c41033e54e907b09ca437204ec2a31c2a0dd41a38e77013a255a05dc50316f2140c1168ae7092a17a481585d520ae08d411b83610f46097a025c2a9019e012c28182bd1c2a1fc405d42bd864e3b4c02b804d019e0b740be42a7828e169463e404b854e0c9c7698b75019e0aa416e8d4d009605f210ac7870429042e2148dc2819f042c06782bb809a0ae60118a5e854f033c02642a58a6e26b429e429980aa26c214bc00514410a0e24284830ccd099e15082ff08b2402a132c64b1775098e18f82a11ce2107c39142518b2a3d4a104c6410c76094490c831f052d039631f8a8880b31d0c1048822800703944f889ed000627d4417805913f200047e98c0d16021d244c883b30aba134c10b8ee504ca257a10bc28f0d9a3752036c0d500d9039602c800313ea27b410b89f701ca098c0f2c37b0752209441182851d9a1d9c6cd416d86f60ea467e882314ea0a12072c23901ca27bc00189f504ce25e44f689cd0b0620bc02c8d8b1dea27e44c88315062e0ebc4af894303ca04c2072c26712f2085c4fb800313ea1ebc4f6808111260a0c4e68583105e27e45b4872503ba175c40789dd05862a6c54384b709661fac4f98519121613d421a80e513760a6436b924d1f520c544af40e581021acc5db8431229a23841fd873b1b4e05b425480e48533085c4fb800313ea1aac35a895f0e4a0a3c145c80f1686) (ReplayFast.packedGroup 6 0x38a04dc5971cfe2b4c006805501c60e744fe87c50b2e494c4bd807f08ae251446e83091e7a2a8a010c003013602744e789fd13be27fc73f894501a61f2c03f8d4d00422582069c07f08ae17ec0ed409b813a000c03f89cf13fa277c7268e7f09ee01344a280771ff901fe04d807f013a26da03fc0d300fe038a069c0db01361b849248af9102e34f402f90d5004601dc06940db80ae013404d82b881a737444e540d180ae0aea04dd07b013626e42cb80d115a6038c59580371381034600289bd105a017a04dc09b20f626f204dc0571cfe35342a0804d01362b5c1f7878c813739fc83d80e31a9a1f3c4ac809b127a037c18680d1001a015400a812281a333ec00140cf806e278a066c00d00aa1f443fe87f70006005414b409b8aea026a060c051101102b674b82c3139639ac64f40a9802a000a04dc57912790246962803681170b2c435406b8f460242025c30506ce038a01bc04b006d014e2cb85010a723fe40d28096806f00dc6a6895c806f00dc101800d05ba39fc30f8941061a1d0c411839717b100de01b89df00a639fc4a24053820a165c16e82b7042100de01b804b8b2e0b7415b8052806f077c101800d00aa1f3416e89e513721ca401b897702062504186858f007613740338c3b0095019e14d80db05c9012e035885f03be3d9201bc63703be1f34006805505360c1c56c8bb32592078c0b58e7f085e01ac4a0885f00763d92006c7d10096038c01b808b001a434c6a68057009a008c03389cb13c627944ae907b03be1ca41128297124e1cd46b14067801a015c02680770046353402580e30116019c4b2895b20f639fc4ac857d1269019e04d800d00ae013403b802300ce022c02590d301c60c1c054889f13a641ec73f89c1129215d401d80df018200540028109120a3d44056842d060e0a4c56c8c6d020e075c33b40c18c52000a054c0670096038c1838057009a008c149808b001a434c01b81df0152275409289b72596121a054cd4d0096038c045800d21a600dc83d8e7f0152252c49e86370d6e03ec00a8875000902a602580e303be36bc033409b80ae01340118d4d0096038c006808b006e277c4fe89ff139e258431b907b231626f2033c00d00ae013404580370136019c56180050d561b8441689df13fa17fc64c409b80ae0134011808b00960034071910b12fe25d400a8e7f20f61cc4251406583322faa006c057009a008c006809b011601944e9895b13a21ac402b804d01620014011800d011600dc02580e301820196429809b0116012c029cebb0421003600685971a5100364308023009a2bc4006813b0006026c02580e311b231cc408836500ca000c39e80528137361c04d808b006e012c02b80b110a602a2060c9d513a63a8c4ad40a9809a00140958f20813702a4009863f082a03040c8888f013503062cb80a90a02105429d8e010c7e342465240a98a0206b428080a923e6165c29d825522023ada054c5970a02022c54e856509a62b1c227408b8116012c07180570d92013422d80050f9220b47a48b2b01823adc054894513be15ac00180c781be2ffa060c08b019a1d3428190d90d922c14025907b01821df493a84c7080d03060458c1f019a140c3648b0500960a1c14683cb07a2406c068902b099a0d0205ec9350c52257205dc0771422277a054c60101a5022e045809d8046017a045c08b1e52015c04cca5f0099022e09d804b01c60b0c4e5808b259639ac802408b96f626dc025886112b600dc4ea89750116274431a86bd1572014402fc057009900de52d800500ae01340118dbf0d3a027402f814704d6140c2388157025e08e42768037009a2f3c45480770fde12042dd405f81522de402f8099027a1bba04cc05f013a3854324835901761c141f48099113a3cc204cc05f1c2a0d6432480bb0e0a0fa42468b7901320a8c152869d0bf902ee02f8e1506b2027405d889d179d02ee70a82a300be02ec29e853702aa26b205dc4110176018c12b80c1017a14e2060ce1500be0d3c04e85a51db902ee054805f026a1bba02fc0a9013a030470a82a300be1bc41af8ff50176104466840bb8a7a14dc0b089ac80bf027405480c11c2a2de402f80c7017614ec29e869d019d02ee20880bb00c5033e2d08099006e3854054852f0bfa123416384d50e82114a063c09d0152030402f80bd9c2a0a8c73f8ca48133053452b4087905a013202fc09d015203043248b79006e012c02f8163018e056c10d88d1010d017e04e80a90182017c1f486fb113a14f202fc09d0152030470a8649006e1c141a6805f0b42026415683cd0eb2114c21c852f02ce05d44124099806e012c04e80a90182192402f85a511a22de4382814d1c2a0d348f586210132059c0c486ee813314bc0af82c703061354068405f96f2027405480c10c921c140a680370a72057c02f80878e8618840c186ee80bf00dc025886901fd00de054809d009614045bc8037010e017c09c80c080bf14042cb8e0100be1924206841507d20f9c34391eb0aca15840c9850b01de135c3134087806e14045bc80a9013a021c03182bd013202f4060c255197a117205ec501010e018c15e8e1505463aec652409981323854324848d1759021e01b850116f2165c04e8235010e14dc6a3810101771e8c12a83e92379021e04e85010b2e00dc0438383046a018405d8f9d04aa)) (q (ReplayFast.packedGroup 6 0x6f651e80bc8367343404d41b19ede01620d6c7bd015906a60f08298834b220c02f41a3a0b6026a0cfd271012106768f8809e833345b402c4193a3be02520c8d1c9053106268ba82968307394414b417d9a4a03020b0c74d02c104ce07884190a1a04ca0bdc015007d05ae2e88002826707c484683010f46030c2248133046e15a20b3c5d5000505264ba814912e5058636681f10d4e1f0c59b83f10f4603a2002c005196d0096002802482bf0014331415b800a1e62049c0050125055e00287d6822300140884155800a1cfa0a6c0051e7d052e0028c62828300146b2413d800a0d1209dc0050c3104e60028dea826b001492e412b800a4aa2092c005221d048e0029132824300145f14113800a4552083c00522a5041600290f4820700148eb4101800a456207fc005227503ee00290ca81eb001488240ef800a3c9a071c00521e1037e00290f281b7001488c40d3800a1002068c0051c21033e0028df6819b00142d440c1800a25a205ec005140102ee00288a6817300142d640b7800a2862056c0051335029e0028a1e813f00144e2409d800a16ba04dc00513cd02660028a28812f00142d84095800a275a048c005130501fe002894c80bf00145094059800a282a025c4f7012a16da00ac005009601645f180230e86005403f8a1f1736077402f80910e12249c0028a13133639844d8880906ca02da048c00500b201fc02f8a13002a000c0ee89e709ee1f5c3a18a0114b602447bb8e85009a271424084e7045e2db43818403000d024602c807f03ba1d0c026848116da0acc84b40598e86016438a885d101e0e341278a9a80ff296c03f40838002220c3de8d8b1edd01fe0f0800500be07743a18b9b00962f8c0118015000601fc0a7905b11063dbc27b86d080ff205c0ee8d3d00be1d0c5cd804b000a2f8c011905b11061ef43688f6e80bf07743a18c0d0172424c2ae405789ee30642bd823280ab00144cd883513cd014e00289e713061d54505404b8096014a01bc0371405012e02587430e26099431e86ff010600541d48b8515ea33dc2e18b6e80a72db40a5863d0e861c4c37f804b002a133c15988852539013600280150006279c27b87d70046070a025c713175d01260028a1f01020054001860104d200045ff89e8807f00fc03c807d07720aa400a8ed11f4a09cc0a0403f80923e0c15483b9060600fc3d381a303fa1a6c768403f85520ee41818015009607f40cf803f06c605ec138404b85520ee400a8d491826029c026824106b6055c025404d87723524154801500ba012e00881bd04e10126138817f04d20a14768403f86b6092c1b1402380460ffc00a87ec8047008c0e98a5b1cad00de0028a1f13d2067467d4023800a0faa010c751000d00362d18242800b008402b8d57006e00540028023001a0122011c037002a008c03f8457000a015c02680210c3a1d1a006c03f0096077c01b80150042008c006851b000a01541ce8333183e35f46bb404b807e00dc00a802300fe115c00280210666307c30e8d570a36003402a894912ca29dc4f1403f806e015c02680210666307c6ab8ce10046038c07a817c806f00841998c1f006e001402b804d03e6008c010851b006e001402b804d20ce00dc002800300422c942b58ddd00fd00de00180210666307c011807f08ae18746ab8ac319c2146c1f780e3007e13dc01b809f128d00fe011807f08ae008430e851b1586355c1f780e30666307c067403780ae0134011807f08ae008430e851b1586355c1f78333183e2c942b58077240e015c02687b1004601fc22b80210c3a146c5618d5707de038c1998c1f019a003402a86d1006d008e010833300fe115c01f8057183e013465d81b3004601dc16191fe807f027402b804d14be01fc22b8c030043008401f807f08ae307c595833f0b562fc4068803f8042003402a805f1cfe00fc00a8057000a013441686c9183e2b5c4ef804b128900fe0298121000600845828e7f00be014c006805500ae1b2460f8ad7009a0c140718097007e014404889770e6212fc69989808123038c001807f0122003402a836b01c6000c03f8457017a23a4089409780421b2456b80e300ae013473f805f00fe0014416809181762512043c3e11029017e602802080a70084361807f08ae3adc56b80531b020ce4606405380fe115c01086c31e923adc813830515ae038c0068d870c761fa40ea80550fa20bbc1738297072e0b42010c07f0042005402b81b3000a01346a68e7f00a6017c78c80e3105a27f445989de80bf00840d98d4d00ae005473f804d000a003402a910b105a01244a2917f13f5014e0d98e7f00fe115c2cb857315fa3adc56991c70432014a010c05f0042021c2b5807f08ae21a42e4405f813a021c4ba8091043a0334006805500be015c026821f06d6025c30f80c0812f0274043809880bf027401080870122274c02f897500fe003402a8a5f0c3e3aec6c389a1127e256c35b803b0626137478c80e31e5a1f340f18067041e08340d886888123274c03f84570159021e3e88087052e39fc04b80210006026c071809113c618a44a44091812e00843e88087052e39fc04d80e3000601fc22b809081372b5c80783ee810f015c0438020812f165c03f84571cfe2b4c75b88dd012e0adc10c4021813a01fc22b87d1004215044e789fd0b2e026c14b803715a6) (ReplayFast.packedGroup 6 0x7405180d91ebe024414980ad06f6089a06cc2910532044414a832501223ecc064908b2152107406c40a3803a0a4400280590e12028c11c80e51ebe02440a182930159039614c81111efa0a5404840a3803a1e74148800500b21c24051829902220a5419280911cb2029410484c30ad6168c52c809b02ae027c3608c9f00bd028e00e8f5f01220a4c05680a311aa089a051c01d1ebe024414980ad004e055c2eb879d0f2e233200ec709000a01640518111015a0a4c048801d020206fc072807f017a03dc09c40e5847208dc03181c9084e08c417680e500e504060518111015a0a4c0488709169a075c05180ad00fe02f408081dd027318a404d4101800a016405180ad02220a4c048824d0e122d3405e807f0f3a0a5c3028a7101ee026a070c6ab0d82040200ec095014602b4149809102221c2400e8b4d00fe038407bc1dd0209007605180ad05260244384801d1566029a00ec7ff0039038604d815718d1028e148800500b21c2409c822d0146007418d848f1cb2085422284b3121e214476780f719360276428848f00860c6c31f891f0c562c443ba809d08f2135422a40a38636029c1488709049a03843d080a31cb2051c836844481470b2428681570172028c7e9810481470b24286809b0e121e845b3804300be099c3b480a3013e103c36b8f0681c31c241488221049a0c6c688805f0236010c0708095059203dc137908b14cd03de688858b01ed09be04d815701721da404f86d704bf13a417b40e186360382110c31b017a176c2f180950442038672c8445083a14f429b891f2142038404e422d827208b2126c56b028203447b580ce82870e8c11c823720ae4714031835b049a08c40728142845b024414a8299044f00fc082401d803a075e05481048273001402c87091b360a6414a809106360e2c40985d7037e02540a08a66800b1c243278139000a366c14c4169845e018a08ccd731e720192080cea300bd02d61bd8a5d212a20543a58be080971b2c08c40058c9e012c09c8709000a02f414b8605035d001638480b70c9e04e4025816904be040428a8635000a02d40eb809100c209ba0ecc22d044e001a030c38b011243ac0d781d9102a058c1278061039a40ec0378cc884df0a5c04d810709de1fcc3cf41d7816a075c05e8709035e09ae27885d9032a08ae43f807e83af193c080809b020e3f820d7c80f101a08bc54d41959c12027c0bac6cb02e902d614b870f0e1a1c240918321032a0244056839d0c9e04043f986350176207439a8a5d018206d405a859d09e61e7a0cac091015a1fcc31a822b035e0e7440e81950e6a075c52e80c0800b193c09c80b70c6a012c14b816902021c2412f8113000a017c3f98ab301221e7c05d86350e1e193c08082650fe61c34384826f09e61674138826b018109c60da80b484df09bc06086b10c7109be3f9826b903a29cc117880c84cb1fcc54f425f852a2acc04841698c9e05a409c4003847646ec001404b8c9e04e4025816995fe0252025c0a90c9e040427880b70ff218d412f87490096026c30780b1024a038e088879e809702f405485d90ada02dc3fc86350a82055c05d87350ea21d243a7805f01c6001c0b482651b86012c30680c108661ac42c4868484cb193c05e80a90bb215b408080b7027209943288c6e84cb1d2402f80a9017a15b42a0815701c6370c21984f70a9218343a8874f000e1cd42ec863501760c84342809103aa12a405687d5121601fa12fc025104508f63ae8ee509a642f2035c6470c8a0a8418f9219211a01aa0cfc26f03f61c0438380130e42133c11e41758886314c520412781022ff208ec11d12de25ec07f80910152205c00a89810ff220c44c28aff03ca07744ba8d3d12e225dc00085d9024e25cc81c897f0e9230347dc82ab18ea25f2093c97b01520244418898515fe077408e81e518ee205c69e8015130203fc04081271ad218c44034127812225ec418898503ba049c0008977102e2bfc69e811d12de25f44268a7112a624dc147826d0dca2e4c1058ce715c638f20a4c97b0122067c2c1858d029104764bd80ff01220ebc418898515fe2e440ee8b01013204744bf83050646401c4a940ff81fe126c049411d85660ebc12c855d023a05d418082fd07be06841478b0103f909661d7874f1045095e04a821d013602f42ec8d6680d718ec035411f8c8e07dc08f40578102015a102c0130409076636681d884ab1b1c41b41199dde0462015c6c5005503a602e80e8841318fc10441e583ba0792128c5b30bf9093e2d985f8849716cc2ad40118b66004200ec5b30039090e2d98cd2847b16cc24c40038ba6000a11dc5cb0005050e0a18002847317a400142378bda000a11ac5f1000508ce2458002845f17bc001422d8c2e000a113c6130005089628780028447142400142218a06000a02bc6af00ad081618f822683b30cbc102416580fa21ca098c3af0261046603885e680570764015402d8d9600b2074c1650231030e06180e8838b1b640e241ff8d7e07fa10fc6e5093d086e3e68a9281cf1b4c073401f803e1a2a10cc3ab178508262de8208817f150405f401b8da6006a10ac5290e2102be3dd80ae82670ca4099421190da029a107c783042907ce280825083b30cd40ec41e18e92182a0edcc31052d061e3238186829700540a541d38c7618520e1cf57014d)))) (q (q (ReplayFast.packedGroup 6 0xa3c366824d0b0a2ccc0498091052e025405b814d015a0a4c3f9825b0326084c52e8cdf0e9a1e7c278802484b702f404a807f10fe094e0d7872d167e00bc5d2424d864604cc0228bc8848b0c8c1bd83a311aa0aa458b8b891fba36649408240847b27445fb89468473160c943419f981a3ee405487530c86424c0cf85c7000d08de1918b91166607c4122412d97e6356c1348d9e818b0cc40c680c5025908ce5cb854284630e8c7ee422f9326251429189de82fb13840be422d8a2e2b72114c0092499089e2788dce823f047c5a842258012024c926419d8ee625b2025c04b0f422df20acc40b249904665a383810546067459f91af02b2046210dc98d0b06264a10acc970e3507a64ea858313fd072e35a896083932d1c5b2802e833b0e04407418ba09249320c4c58715750606681897c82f32fdc4a8416b815647d20afc9fb0d7226f20adcbb11275048e301860513d5040635c89c8814314040a381cb03d20282073c09509e22d2a039c0ad102e048c658829880a718ec36284431f6d00e62de907100e500960c5828f0efe44e446284b3030205e40b54009804a002405481008013056c012800903660674073815b001200940e480a700d2057c10a87f901f600e404882930312017c0df849b00a506260ce80e702ae056c01281c9014e01a40af87f901f600e452e80b50e6a1d2414c8cb1031108560538069051e053431b86d9170a017c38d82131ba608948b441c9833a039c0ad8009004a00e4048829301f61ed43f7820503920622102c28f002a082c01086d9029a06fa073c1dd01cd08062ed80bc81cf067407380690209039e0ad802501ce080410280b5020908160ad8009004a080452e8215007206240ce8299073a056c0048025040202f4366815f0fe6048c073828f14ba1dfc89c88c50e6a1d3466f84b3030205e47f3816a840306241028201033a0a640ce80bd014e057c02f8189007200940d78605043508861e49107078620545f09134840b06740ad828f060a081468d80a6840b0624100c7ff01bd039e0ad80250366002203dc0e700f608820d9c2250109067601c830b033304740cbc987027f20bc4bd4025804a056c01c830b023a261c004819319dd00960ad8009004a00e40488293032e04fc04a4197804a00240cc80bd02b6064c05380a90bb6065c182828f0082027c04985811eb5066605e815b0012064c053882d0311065e012830502b600241478041027600e40488293027d064e1478204827f0a3c09f8205020904fe04980a9002a2bfc0a6802303ba04fa020c0410dca40dc12d8228801300e46788009012104fe04d80fb14dd03766748298804b00e40ad828f0e4a1c9c01280df03110096182811d0616009412e403982b602b46788039051e1b6409f899f0416008439281ac80430a3c8088dd3004100e601c80ad19e2056c182828f027e267c10580dd07b20ec4003874f035a02a49338b3f15fe1dec259824e827f02b4051c82f132500e60ad80390d9a264c4cb8197033a02b4116882f133e2bfc0ee8193036604fc4704039833208044cb8633032e067405686b919e202040ad8305051e06b41098a9b071a136c25884b31b7a40dc4c987350072163434184310366028c113422d933a20c40564201815a056c4c9828f035a20bc54d8201133d089e0c9840508c1043e1c7810e832f02b44c98197105e0622112c26d0dca0a3c13b84cb0e96039a110c6e5051e01f42738bd5099508560c5874c832f02b4678815b00820c1414786e504da082c5c9822915c636f41b981972022097439288c884270a3c7d482058e562cfc54d80dc83af0ad418a817c839320b405e400d8dbe00c4020800c82d309fc33d4135993e027a07bc29304c90026184807e800b048c0ee80fa800703dc14b8005016e000c0b480a903ba0022026cbdf1e9638d2004c095043a017c31b87f90269001600280f7052e016414081c90012077402641c981ee0a5c05b816900be18dc05487f90006077407a81bf94de026a019c7a30c7e19040ee8131188607f40194169800a016431d80f7052e1c240df86c11d8a07843a486751dca072426381688393094c3bc8213134d00ce0198302837f001402c80f7052e1c247e981d30c761b0476281e10e9219d40e08c4f03f63b9411e8b9d0ef205a62318ea6828718ec3608a910ce904e604a80bd0282160404c802b013d03de002805901ee18ec40b8709020a1b044384101835e041207bc0b7000603dc10e809500be205c08981010e1206bc06f41018c6e099207bcaff01bd03963208d4481c3048c0838325198a3ac4130855e81b318ec3638dc881471404755402f846a05a2015c63b0d8a1c2c7978443005d00761498299007e02b2001c791000a016405e8709003a028c06c829902220a54048820900062d9c0eb802b01c2026c67d80d5167a0412070c60f020900ae1928095017a160404c809f0a0e01bc36b802b1e163eea001c11105320a540488209064a025414880bd071643ac04482630c0e02ac0e0827b0826081404d809901c20894119822f000503863c485d918ad036606c80ad052602440028059003a3e2c0e4833106ea0a4416a8d8907aa1c243ca827b1dfe104c33a80c1016e151c070829681b31c246cd82268147007400280590e12028c06c8f5f01220a4c05680e51026089a072c00500b2) (q (ReplayFast.packedGroup 6 0x23541548231004e094c57f8d9910f205040be8e2907ba0a3412081a71b6a09f47e6824b01d2219c3b78b770315007e042860f002e065c042860f002e004c0eb801f140a060c11c8aff13b5007e00b801303ae02d4042860f105e27ec4b089ff13521aec0da863515fe273c6338fdb004a1c3c4de814102ea17fc4fe8add11f202bc31c801e816b211c57f80850c1e005c0098197010f075c0438a0f12da41fc3b9408783ae024c41789fb12c2494c4e781b5004a0d441fe89fd0a2e3c7a012c1d70049021600b8001002602141d7811d1602075c8249286810b00040098085141e261c402819c810b20bc4bd801303ae0004012c82f003327ec3b98960802f024c00980c100d2024402c8003029a005c14b83af1602006200bc0bd04a6009400b407190fe0252012c0690006004c060801915fe09ac04a401784a601a405b87f3017a026c012829911aa2bfc0978016804b094c03480b70fe60a540df40199846017a00bc0950bb22d5a009c019002603ec083823701e9004e00987250db23ea4147828b00e1004e0098019004a07e400b809b13d6277c4f0898f12ee02a457f89cb10fe07bc4a080b51371005e0128019001202140008087023a005c0398c0d1602085c3d64073907e2ac200bc02500e6021c08e8aff003202140008009012613dc147820308ae1b945a18b93153602d406980171f723034766800681a727ec4e8899510ca251a00bd24d1dea005c4e940b5832606ca043c019010a000401280090126004c03984f7141e281409192d5249a064c0d98100810b024c009802500e6021427b8019052e055c05b8091015a2bfc3fc8293013201540c98204810b006457f8e19002a052c38a89db130e281450b85d90246308447081b3139101ce0128013003202a40e480fd01de040c57f8009130e276c69e899f05260a5c32980b31dea06244a88a171392064c03d402580260a3c00c832300e627ac0098019051e0c8c0398297141e039450b86ad04a6040c07784f7004a34c4042838b185e2bfc0c7861113b62e5c59f80eb1ba61b944e4408581b22b8427b80f30f3d01ce5c883af1b6204c2012c28f00d22bfc70c8015010a276c4c38a0f0dde076c1d6904502f1004e009882f004a2bfc430801904a6089c043402580260064039881701a603e4049801304a6125c63b80b5004a18d427b87f50f3d021e0698993102e03e44bd829313f600240498013003200043298a79249a064c19d808702bd03e6147838b065e2d740c786111a3605cc59f8087044102d600980f90b0a02d207cc0d31c32004c00c800100123bd424b4087851e1b945a181b31536021a075c38b03cd034e072801301a602d2072c323051e1b3407240d380260064000825301d6034c4178ddd13bd03ae191828f01cb0ac454d872b24de2032042c71501b20a3c3bd808519be3f1c81787a30c96376c10c838d047d0366191837b07462e0a069c6e5105e26f205ac82f13f901ce41789de804b20bc4ff401380d2053457f801300e6017c0568019013602540ab80250e6a29740c9809798d201fa012c01902ae01a405b87f3004901ce00c8069016e1fcc39b8157004b01cc08c80248027016414782030646025c02f80d30eae188c061816100260eb480483d8812f0c8c00c809b00d202dc3f9828f0e6e3ef404f81570dca2d0c54d8abd1705009610e80ad01221fcc04d829318ba025200cc019051e00140ee81130d9a03ac1264019851e07740fc80190e4a1b6444c8fa900e2035c01280f880e31c9489c84b316d100960fc80190db21c94072850d1f520a3c6e98b85030a18ec3a680d91d4e043c05a401995fe077400c819301ae00945028297141e27244ed8351179a06ba012c13b1a7e00640c980d70276009404b813f004e2b840d7809300e104fe41f8351044904ee01280970032064c09d80d7843e06ca04bc01903ba025c09f80d7140a283c4e4839f13b5035e0128019027e025c03480d71a7d04fe0c981ae81af0d4404987f5027e009c038c82f13f600be27889fd24a6328200cc02503ba050400c8297130e283c4a880d7142d00660ee802500e2025c07c872d051e1b945a18a9b003200bc40840f9851e1b945a18a9b010a1d8440a8c1d04f23de200cc071012e115c0a080191a7e009427880f9048a20bc084c9fb12f6494c4a28a79062e194a07cc4f10126080c00482250302005c4fd887f128d005e35689fd132e005c4a44097851e1b945a1869280e300940ee809700e20a5a04bc09702820094049810901f204ec41f822904460c8c12283f503b2158c2b0887b0476059c11a8c46827f20fc112413b8126016404f813b000602dc02f86af1c4103e6084802501f234c402c809f012a000c547805e82131c540d7802500d203e669f813f09e220fc0a0823d105e26f453c80f881af0c5c77a4071930e27244a88593142d009657f86cd051e0094038818708862d0c2868a9b016a1d343be815309ce001a05acb991d9a055200cc091012a08ac05e40178166242c2f085e50a3e29940db80170032035c08440259666096c6d4825b051e1b3412680090b0a2ccc04981d10326084c05a8a5d19be1cd43a68025208a0e5c1308ae1092e20740c48d1883a30d4414786cd049a2ccc12981d104c3261c50789c903de267a0e8c497027e002405184f1052607bc0e8865284b7) (ReplayFast.packedGroup 6 0x37600a801d029a02f403980a90bb6024c00580b1802a000c03980b119d60a62005c00b037d0016002825081b300141084049800a012201bc005006d035e00284c0809f001402740d38016173a061c00504b902d6005813c8167001465140af800a06b2053c0050351028e00281a4813f00140d14093800a0482047c0052165021e00280de810b002c3cf4083800a286a03dc005133901ce00280a680e300144a74069800a2762030c0051429016e0028a0280ab00145114045800a271a020c00513d100f60028a0c804f002c404401f800a25aa00dc0051365005e02580050036069400286330d5a00ac08e801b002a007c0d480171406286c77a8211000216342c8860f138e06b40f1802712d61c74590803d115d009e01380d6802f001400d802b023a007c0d480150d5a005c090883100a227fc929836b1dea15ac000850118f605ac29d401f800a07740bd8082803700140d88005002e00ac0548749003e014c009801b148606b40d18001004600be4188077045d008e00284f714061b9c4a7401f800a00ac22d81a9023a007c418929e803f0014015896b03ba00140e1877280331d2452e40138032004a00bc005002e029c04a80bd0bc6016400f809f0b0200ac5ad80a880270c8c009401f802e025400280a7017a178c04880590242007c02f802b0152005427880030046242c03f8c230182009c0d94023800a002c00a8003014e05ec06e401f800a002c05380bd0bc60244090802b002a116c011401b8032009c03d40198646006a00bc005003200140d880050016007c0048305002e0204090804103ae016c009802b0152005401f8831005d004e00980550089016e002801706a2271c501802b179a02a202ac1f102c20eb43e9401f802e0d4404081990056007c03980538d9a1d2414792750efa13244104017800a005c00c404b800a06c200bc005002e0024182804103ae0c5c372828f009600ac054817b075e13c45768b8920122cb44a788310211012e0a0821f0131006e00d864501850106002811d0209005e002801700332c0c4ec4017800a3dbc00b801901320774002880a8033001477a81a4802f001400b81410132160c0258a031056281200bc6cb033200ac054874908b613c4020801700321dcc418896100a6251200bc005002e1dcc4b58053804e4042020c005052a06a2015c0050209007614a801c804f0a3c19d8040804b0014090924c8047000c06e401f800a04840ac401989e224cc17089aa802f0014506894f13660c5c05982950ca5004e14786cd1795002e011800580263204005800500260c6c1508027002e041c030801e8027002c01380170102004c0708025012a006402c40278016044c0ee80f48033002c0028013010202f43c78017020e06542ec8252802f002c7e9800480272bfc005808100fe094c04880710179002e57f805b00d2094c02d801700160444013802b00320e2c00987251e82205438d814303820fe45de805304ad002e015800b003100ae02d806900b6025400c8017002600ac0548ab303ba13c459f815701323d3c02a402b80b6053405b82970fe6016c04a8017043a0064129802b09e2038a02dc0190716005c009825300b6205c55981dd16822cfc0008d3d1e9e3954042808712c225743738934810f004c00b801904a600ac02d81dd07162d045598b3f1e9e39540428001043a12440ad829b01122c041cb884d229d021600089550ee6265202dc0191902005c00c805b002602144b0882f12d902160428a0f109a267a042c0a3061e1dcc26f405b8282003c1a8402b9c32046200ccaff003201a4015805b0032024400b80ad05261c941298139004d016e00c8069003200ac04a821d0122005c0568293017a1c9412985d909e20854013c027016d00ae00c8095043a02440098017015a016401580a909e2016c0cf812d02da017c04d8c0f0531016e00c80590122005c0568293016e07941ca8298805700640348019052e025410e8091002e02b405b814d01ee094a00ccaff00321c9404280170026021c0a0809906a2086c0a481e903ba00ac83f805b12c229a44fe4087843a006439280170012004c5b48b4115360e3425b8ffb0cea1e4c33e403d8e720e6c01e401995fe024c00b80090026021c000801901123ee46068b010e920ecc2ae84d31ff61272044d0490fb5006600c80170012004c044882f0033021c00080170012004c00c4087810e077400b80090026023c044c1830111023e41780868113261c11c89da810f077404980170012004c4fd8961132625ec4e78293011227fc38a8d9b010d02260da86bb0c6a08b49434017802e0a8418d806103922d1c55981eb0976093a030c38b1b3a3964371401f86360224150801300c221bc08f401795fe007c00b825301221c946cd8299052a021405b8025004f017c31b80e6803f005c01380af003e04743ee401f802e0a0400b80270e4a007c05782530026016c1d78b69168200cc54d84b7011e090c88940af80021c94009896112f60c543d79007003e27f2013c60f004e1f74013801715fe183c009802500b5009e013897a810b004c564885d09562a6a02dc1d70f5e20bc4b68a1720fe401a013c01715fe004c4b081d70f5e00944fe900702820d44192805b1ad10096392801f8d8218ec40f871a802f004c0498017010a02d400f837b0746))) (q (q (ReplayFast.packedGroup 6 0x1a40228bcd00b5012e1a8802b01520074418804b139e2d6c4de40198012006412a811a803300ac00c8007000a015c011c0771062008a02bc0090126001c01580a9006a0774057803d00c2010403d8057008902be004802b03ba00d404980070152028c41880af0096027c02b89bc800f00240158afb0056002415081ed198e0964003405d80120a84222805d22b9027600f830f00f501de03d831100e101ae00481f10d3e410c0354075803e0c64038406b801201d4035402f8f52009a012c961061e264a011c99306222512007c96106322512002c02b005e02340208005001e01142bd804500a6007c35f802503c201dc0fb8082801f00247e9807b001e01c42bf80230151020e00486c103c202c403b81770f6e07040d08b490e4e22da035c6cd051e09340414063801214f429c8671082a0dda017c009000a00bc04e86c100c61edc053406380120014017809d121e422c360806b00c6032c0dc80a7805601de05886c10c7607847e980a6808f002418d82a10162011c360863b00ee08cc5bb80cc81630024360863b03a607d40e3838915b62d22053c16503f5027604e802b005e0014029840b017d0276015802f0f52001400c840b016102262ef80a68033002403a8018810700240e78c10803b177400e406b801218ec7a5402f801201ac01580a9001e0774017406b800a019e7e9802a805b0024150806b00590126004841b0192168c7a9853f028e21447fa81b8808700241988f0b028e0a8410487a68077043459e800901922f4c8b8401b808215fc044400580120274030802b0036020402d8005008a1acc2c680430236007c02480710076020c03d81df00ce2c6c1cc84dd041a091c0ff408380b6163403086b30152183c05980410c060512024c0450b1a02a4041802111120102021c05b0b1a1acc01240058012016c03080a9009201c406c80b90236007c021802900f6020c00286290081020e10e90068053002408d860f010600a205cc0610092036477a803c8143002418d810d07ea07f413f80a1156d0126004800f167a183c5c880d505660122052c009063e0f0204ec0a5013a1ad4051409d8012027408d82f4814b02943d480c30172066a061c7a9014a034492640b98012027408d80430f5200ac054800502824932052c009066202743d4802b0172003c05f8115014902fe3d48351249902e63d480b38c1e066a04ec09d014502c692680910055029e1b7802681430024150831b075e04343b581d507ea358c39a909d0c1e03b204ec831013a1ab44fd409d805606ec048c1dd0001004e0048b3d075e0c6c1508afb16be004c2df80a1022e081a047c82f00b5020e00482a106363964222841d1692013485084e9013901de004831b1e1608240628b49088a19d4209812880531b5c02680b90086097c004804d00861b5c18d908b088a00a431f840f08fe1e2c03b8674809b002418d86d70542082402640778ee205c2010c00906621664052400d8132042a004c00d001200ac00a803f023a02a407f80b10056003400483af002a00fc08e8305062e075c1478aed011e030c0098945106201c2009c28f0c1e2e4410582cd0ab9003607f802b0152005408e800d0102000c00980fb007e0372009c0210026003401586c1010218ec01bcb7716fa02ca010c00d010203fc015811d00e60054092803f05320dac0018091015100762ed89ce800b1b5c2ca81f3083602fc0b1847f09d20012006c02b023a004c07f808d001a026c0548157003a1d2477284291b86026401880da803b02a400a80b7003a017c00bc6370015003604680370056047400a80a9002603fc000800d044e0084020806900f6020c02d82930c06005c030874902de3b92010c08d000200ac054801300421d247728429013e01dc6e14021811a003401b8021000203fc071402181fe004c01580a9002a092401080a710c217744189200801b023401580a90026003402084f701c2018401880d681c300ac08e803700f60a4c054808d008213dc00a808301fe005a006c08d000200ac00980ff001a00c4029924d1062258435f89bc801b03fc04680e1011a003401580a9011a00dc0008831013e02bc03b80c71289029e051809f014e02bc31b88ec801b004c00080ff001a038e92680df9062072c05140218db20a3c19d820b00422d240c68d8d09960d4406f40b382ca04ac13490bc811b077401540378056047400a80a901fe00fc046803700e6000c14c809506d61774013403780560ebc580802b0152023407183af002a00fc08e801301fe039403080b3200e007c147832307b20f7c01b808f02ba035474181c481cb0ebc00a803f0002038436b924d1062028c05386b5139e2584499828f128a41145c9855d1721038e307802a811b00ac00a803f023a02a407f808d016301cc00180b081230804013408d81fe00ac08e81dd01c6005401f808d00360a54054804109ee018400a809081c7004c01583af0e9218ec36081e1217a00c456a8ee5189207dc0a8408d81fe004c015811d03ba0ebc00a803f01520004070924d1062028c05386b506d62584642828f064602ac1ec83df011a023c0ae800481c3000406fd24d106206f206ec073016302f414c85db19d5024604180178c6e0212009c017012200ac06e80bd00e602a42ed8059012602c407a80fb08b6004c14c8ded0181) (ReplayFast.packedGroup 5 0x4c005c1110015006e00080ba801301cc000c0090002116c01540098012009403086b50036007a012c0090036037a010c2b31729006e00d8049000100760218085169201ba00dc009003a4122004c00100560ea4057807d005e00240108033002a077400d9293015600ec02d8d6d156a019200dc02b002a00041d480af00fa002401080119b3200bc01983dd1c520a346d980650076010c6f740098012000422d802480130024008802100e2024c0008081005e009401f83a903ba01dc05c801a804b002402a8009011d00460048015010e0152004c02b0012116c00040098126002401580010042005401f8e5501224932004c009005600040108033005e009403e9293006900260008033005e0094058809d00960174004804d00a202a403e83a9002202bc03c806480a301346988001013a06ac028809310560b5a02ec06901650146028804d80020174058809d011602ca01cc07b014a013409981f70399002601c80088117022c00440b9831e0022059c275001102c609b8008815f0b1400440ab83720022052c4c30011028e0868008813f046c004409d867a0022044c5470011021648f800881070a24004407d95ea002203dc76b001101d657d800880df2964004406986fa0022031c4f900110176921800880b72d4c00440579ebe0022029d1710011013e8458008809b01bc004404b9cb20022024cd890011011e59e8008808b0c6c004404381960022020c0c9001100f6150800880770b64004403585aa0022019c2a3001100be1ba8008804f0e1c0044025865e0022011c3310011008600480010a8e00aa00ec0010056003e004828f06ea2bd41d491fa800f17742788089004e02141b6829f053a0d0c14185b8800b002408683af054239642228b49121e1074019816880030014003800100ea20c400740018012001c01580a9000a0074000809d167a029406a802480030014003802300560074052800100420204026804717221804418809f0146273c64989bc804300243d4801d000e00ac0548005060a03240248021215200bc0c8814f061e257427b80150106259c74a8964805f00240a380210092032459e810d041201740219219083a018c25683f70d2e07f403e8452803b0024003802b0152001400e809d167a0354078802580b6049c020401d800e0014011800900562cf40788001021a009400380a9000a00545c8804f056600740fb9171015620c444889ce803b002401580a9021a0a8400e8007000a0c1413f82d306ca00ba012c0070056006400280239062009200cc03b0011001e0028019000e008a00cc009006a006401580a900a6046c1a8804b007a)) (q (ReplayFast.packedGroup 4 0xdc77280fb0136055c0064007800200240468005012a001c278821d000600ac00a845b029a02d414c400980ce000a003c0a900550016001800500621b0400e890f009e02ac053400580560014054800703ba0004056807f013603ec0ab80cf018d001e015800500061d2403a909d0c1e011c051804502fe07dc6878062800b00040498057000a00ac00a81dd029a03ec0054005800202f40118041000600f4041807b00d600b40298cc7004e40ec00c8039059e0bfc14b809b01b601b2001c0010056005405b80a9011a00840028003000e00cc044802f00fa0ea4057929300ca00ea003c001015a087404d84f700be18dc0698298800700040468005013200ac054809b09ee055c001805f005204d2002c0010056023401080f50006027c00a80b700be00140038111011201f41d48011015d001e004800102ae02a405e85db041e000400b4005808a0012001c001011a026c07a809300be00ac00a80b70c6e055c0078095000600fc04480970159000e00080090036000c05b80a9000e0a62007c001005602a40468157013613dc07a809300be005405b8637001e02b4005808900fe033c538400b8002002c054400f8002017c02c800f01821ac404680f50056005405b80190141003e000808d005602a407a809300be005405b8637001e) (ReplayFast.packedGroup 0 0x10006001c360863b000a00ac05487491fa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457822 : (runProg 6 (evenMask 217) (s2457822,get4 s2457822 0) p2457822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h96 h112 h120 h122 h123 h125 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2457822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3171 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,(R Z4144 u112 112),Z950,Z950⟩,Z1704,Z2382⟩,⟨⟨Z315,Z3904,Z315,Z315⟩,(R u96 Z1191 96),Z1852,Z2604⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R Z1373 u123 123),(R u121 Z2093 121),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4058,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2234,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4166,Z999,Z999⟩,Z1742,(R Z2429 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3928,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1246 121),(R u6 Z1912 6),(R Z2641 u123 123)⟩,⟨⟨Z569,Z4003,Z569,Z569⟩,Z1405,(R Z2143 u170 170),Z2787⟩,⟨⟨(R u65 Z832 65),Z4078,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1553,Z2263,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,(R Z1053 u69 69),Z1778,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3948,Z454,Z454⟩,(R Z1295 u154 154),(R u7 Z1971 7),(R u120 Z2674 120)⟩,⟨⟨Z622,Z4022,Z622,Z622⟩,Z1421,Z2170,(R u120 Z2833 120)⟩,⟨⟨Z880,Z4107,Z880,Z880⟩,Z1579,Z2306,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R Z1825 u164 164),(R Z2567 u178 178)⟩,⟨⟨Z490,Z3966,Z490,Z490⟩,(R Z1344 u155 155),(R Z2035 u56 56),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z676 70),(R Z4040 u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),(R Z2217 u123 123),Z2858⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,(R (R u96 Z1639 96) u128 128),Z2340,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3183 u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z973 u148 148),Z4148,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1715,Z2388⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3912,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1200 96),Z1881,(R Z2619 u179 179)⟩,⟨⟨(R Z551 u140 140),Z3991,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1378,(R u121 Z2102 121),Z2753⟩,⟨⟨(R u96 Z768 96),Z4063,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1519 96),Z2238,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,Z1746,(R Z2433 u112 112)⟩,⟨⟨Z417,Z3934,Z417,Z417⟩,(R u121 Z1255 121),(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,Z1409,Z2148,(R u120 Z2792 120)⟩,⟨⟨Z840,(R Z4082 u112 112),Z840,Z840⟩,(R u96 Z1564 96),(R Z2270 u112 112),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),Z1786,(R u121 Z2531 121)⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,Z1301,(R u71 Z1993 71),(R u120 Z2678 120)⟩,⟨⟨(R Z630 u69 69),Z4026,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1456,(R Z2193 u171 171),(R u120 Z2837 120)⟩,⟨⟨Z889,Z4112,Z889,Z889⟩,(R u96 Z1616 96),Z2317,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),Z1830,Z2573⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1349,(R u120 Z2049 120),Z2697⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1487,(R Z2222 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z926,Z4130,Z926,Z926⟩,(R u65 Z1673 65),Z2360,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u148 148),Z4153,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1724,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1216,Z1889,Z2624⟩,⟨⟨Z555,Z3995,Z555,Z555⟩,Z1385,(R u121 Z2109 121),Z2771⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1525,Z2242,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3276 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,Z1754,Z2488⟩,⟨⟨Z433,Z3938,Z433,Z433⟩,(R u121 Z1261 121),(R u70 Z1944 70),Z2651⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,(R u96 Z1413 96),Z2156,Z2797⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R u96 Z1569 96),(R Z2275 u112 112),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),Z1796,Z2553⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,Z1312,(R u71 Z2000 71),Z2682⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2200,(R u120 Z2841 120)⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,(R u96 Z1624 96),(R Z2326 u125 125),Z3052⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1837,Z2583⟩,⟨⟨Z510,Z3976,Z510,Z510⟩,Z1356,(R u57 Z2070 57),Z2730⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2226,(R u120 Z2901 120)⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,(R u65 Z1682 65),Z2365,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3219 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z4159,Z986,Z986⟩,Z1731,Z2422⟩,⟨⟨(R u65 Z399 65),(R Z3924 u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2632⟩,⟨⟨Z563,(R Z3999 u112 112),Z563,Z563⟩,Z1395,(R Z2138 u170 170),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z824 65),Z4072,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,Z2253,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,Z1043,Z1773,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3944,Z443,Z443⟩,(R Z1291 u154 154),(R u70 Z1950 70),Z2661⟩,⟨⟨Z612,Z4017,Z612,Z612⟩,Z1417,(R Z2166 u122 122),Z2818⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1573,(R Z2301 u173 173),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3417,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),Z1802,(R Z2563 u178 178)⟩,⟨⟨Z478,Z3962,Z478,Z478⟩,(R Z1320 u122 122),Z2005,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z668 70),Z4036,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2207,Z2846⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,(R (R u96 Z1635 96) u128 128),Z2330,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3898,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1848,(R Z2591 u122 122)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,Z1365,(R u57 Z2078 57),Z2739⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2230,(R u120 Z2908 120)⟩,⟨⟨Z942,Z4139,Z942,Z942⟩,Z1693,(R Z2377 u112 112),(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3172 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,(R Z4145 u112 112),Z951,Z951⟩,Z1705,Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1194 96),Z1860,(R Z2615 u179 179)⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,(R Z1374 u123 123),(R u121 Z2096 121),(R Z2750 u125 125)⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,Z1516,Z2235,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z4167,Z1000,Z1000⟩,Z1743,(R Z2430 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3929,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨Z574,Z4004,Z574,Z574⟩,(R u96 Z1406 96),Z2144,Z2788⟩,⟨⟨(R u65 Z834 65),Z4079,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1561 96),Z2264,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z188,Z3355,Z188,Z188⟩,(R Z1054 u69 69),Z1780,(R u121 Z2525 121)⟩,⟨⟨Z457,Z3949,Z457,Z457⟩,Z1296,(R u7 Z1978 7),Z2675⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,Z1434,Z2185,(R u120 Z2834 120)⟩,⟨⟨Z882,Z4108,Z882,Z882⟩,Z1586,Z2307,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3548,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),Z1826,Z2568⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R Z1345 u155 155),Z2038,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),(R Z2219 u123 123),(R u120 Z2886 120)⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,Z1640,Z2341,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z974 u148 148),Z4150,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1720,Z2389⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3916,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1202 120),Z1883,(R Z2620 u179 179)⟩,⟨⟨(R Z552 u140 140),Z3992,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1379,(R u121 Z2104 121),Z2758⟩,⟨⟨(R u96 Z771 96),Z4065,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1520 96),Z2239,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3265 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,Z1748,(R u64 Z2449 64)⟩,⟨⟨Z421,Z3935,Z421,Z421⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2647⟩,⟨⟨Z578,Z4010,Z578,Z578⟩,Z1410,Z2150,(R u120 Z2793 120)⟩,⟨⟨Z845,Z4083,Z845,Z845⟩,(R u96 Z1565 96),(R Z2271 u112 112),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z1789,(R u121 Z2532 121)⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,Z1303,(R u71 Z1994 71),(R u120 Z2679 120)⟩,⟨⟨(R Z631 u69 69),Z4027,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,(R Z2194 u171 171),(R u120 Z2838 120)⟩,⟨⟨Z892,Z4113,Z892,Z892⟩,(R u96 Z1618 96),(R Z2323 u125 125),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),Z1832,Z2577⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,Z1350,(R Z2059 u112 112),Z2700⟩,⟨⟨(R u7 Z703 7),Z4046,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2223,(R u120 Z2892 120)⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,(R u65 Z1676 65),Z2361,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3209 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z4155,Z978,Z978⟩,Z1725,Z2419⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,(R u57 Z1220 57),Z1890,Z2626⟩,⟨⟨Z556,Z3996,Z556,Z556⟩,Z1389,Z2112,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z795 1),(R Z4069 u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2243,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z437,Z3940,Z437,Z437⟩,Z1263,(R u70 Z1946 70),Z2655⟩,⟨⟨Z607,Z4014,Z607,Z607⟩,(R u96 Z1414 96),Z2158,Z2804⟩,⟨⟨Z858,Z4088,Z858,Z858⟩,(R u96 Z1570 96),Z2276,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),Z1797,Z2557⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2683⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2201,Z2843⟩,⟨⟨Z897,Z4117,Z897,Z897⟩,(R u96 Z1625 96),(R Z2327 u125 125),(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3866,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z1839,Z2586⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1359,(R u57 Z2072 57),Z2732⟩,⟨⟨(R u71 Z720 71),Z4051,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2227,(R u120 Z2904 120)⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,(R u65 Z1684 65),Z2372,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z988,Z4160,Z988,Z988⟩,Z1733,Z2424⟩,⟨⟨(R u65 Z402 65),Z3925,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R Z1901 u69 69),Z2633⟩,⟨⟨Z564,(R Z4000 u112 112),Z564,Z564⟩,(R u96 Z1402 96),(R Z2139 u170 170),Z2784⟩,⟨⟨(R u65 Z826 65),Z4074,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1546,Z2257,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,Z1045,Z1774,(R u121 Z2516 121)⟩,⟨⟨Z450,Z3945,Z450,Z450⟩,(R Z1292 u154 154),(R u70 Z1951 70),Z2662⟩,⟨⟨Z616,Z4018,Z616,Z616⟩,(R u96 Z1418 96),(R Z2167 u122 122),Z2819⟩,⟨⟨Z875,Z4104,Z875,Z875⟩,Z1575,(R Z2302 u173 173),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3427,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R Z1820 u164 164),(R Z2564 u178 178)⟩,⟨⟨Z480,(R Z3963 u112 112),Z480,Z480⟩,(R Z1321 u122 122),Z2011,Z2687⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),Z2209,Z2847⟩,⟨⟨Z903,Z4122,Z903,Z903⟩,(R (R u96 Z1636 96) u128 128),Z2332,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3900,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1849,(R Z2592 u122 122)⟩,⟨⟨Z521,Z3981,Z521,Z521⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2742⟩,⟨⟨(R u71 Z727 71),(R Z4055 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),Z2231,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z945,(R Z4140 u112 112),Z945,Z945⟩,Z1695,(R Z2378 u112 112),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3173 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,(R Z4146 u112 112),Z953,Z953⟩,Z1707,Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1196 120),Z1869,(R Z2616 u179 179)⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1375,(R u121 Z2098 121),(R Z2751 u125 125)⟩,⟨⟨Z739,Z4061,Z739,Z739⟩,Z1517,Z2236,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1744,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3930,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u6 Z1921 6),(R Z2644 u123 123)⟩,⟨⟨Z575,Z4005,Z575,Z575⟩,(R u96 Z1407 96),Z2145,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z835 65),Z4080,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1562 96),Z2265,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,(R Z1056 u69 69),Z1783,(R u121 Z2528 121)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,Z1297,(R u71 Z1988 71),Z2676⟩,⟨⟨(R Z627 u69 69),(R Z4024 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u157 157),(R Z2191 u171 171),(R u120 Z2835 120)⟩,⟨⟨Z884,Z4110,Z884,Z884⟩,(R u96 Z1614 96),Z2311,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),Z1827,Z2570⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,(R Z1346 u155 155),(R u120 Z2040 120),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R Z2220 u123 123),(R u120 Z2888 120)⟩,⟨⟨Z924,Z4127,Z924,Z924⟩,(R u1 Z1653 1),Z2342,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z975 u148 148),Z4151,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1721,Z2393⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3917,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 (R u96 Z1204 96) 120),Z1884,Z2621⟩,⟨⟨(R Z553 u140 140),Z3993,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1383,(R u121 Z2106 121),Z2759⟩,⟨⟨(R u96 Z777 96),Z4066,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1522 96),Z2240,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3267 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1751,(R u64 Z2455 64)⟩,⟨⟨Z424,Z3936,Z424,Z424⟩,(R u121 Z1258 121),(R u70 Z1940 70),Z2649⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,Z1411,Z2152,(R u120 Z2794 120)⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,(R u96 Z1566 96),(R Z2272 u112 112),(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),Z1794,Z2537⟩,⟨⟨Z468,Z3956,Z468,Z468⟩,Z1307,(R u71 Z1997 71),(R u120 Z2680 120)⟩,⟨⟨Z633,Z4029,Z633,Z633⟩,Z1459,(R Z2195 u171 171),(R u120 Z2839 120)⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,(R u96 Z1619 96),Z2324,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3749,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),Z1833,Z2579⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,Z1353,Z2064,Z2727⟩,⟨⟨(R u7 Z704 7),Z4047,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,Z2224,(R u120 Z2897 120)⟩,⟨⟨Z929,(R Z4132 u112 112),Z929,Z929⟩,(R u65 Z1679 65),Z2362,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3210 u122 122) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4156,Z979,Z979⟩,Z1727,Z2420⟩,⟨⟨(R u1 Z379 1),Z3922,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),Z1892,Z2627⟩,⟨⟨Z557,Z3997,Z557,Z557⟩,Z1390,Z2117,(R u120 Z2781 120)⟩,⟨⟨(R Z814 u145 145),Z4070,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1532,Z2251,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z440,Z3942,Z440,Z440⟩,Z1269,(R u70 Z1947 70),Z2656⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,Z1415,Z2161,Z2806⟩,⟨⟨Z860,Z4089,Z860,Z860⟩,Z1571,(R Z2297 u173 173),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),Z1798,Z2560⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R Z1318 u122 122),(R u71 Z2003 71),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z664 70),Z4033,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2203,Z2844⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,(R u96 Z1627 96),(R Z2328 u125 125),(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3868,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1841,(R Z2588 u122 122)⟩,⟨⟨Z513,Z3978,Z513,Z513⟩,Z1360,(R u57 Z2074 57),Z2733⟩,⟨⟨(R u71 Z721 71),Z4052,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1508 96),Z2228,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z937,Z4137,Z937,Z937⟩,(R u65 Z1685 65),Z2374,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3237 u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4161,Z990,Z990⟩,Z1736,Z2425⟩,⟨⟨(R u65 Z403 65),Z3926,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1234 57),(R Z1903 u69 69),Z2636⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,Z1403,(R Z2140 u170 170),Z2785⟩,⟨⟨(R u65 Z828 65),Z4075,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1547,Z2258,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3327,Z163,Z163⟩,Z1048,Z1775,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3946,Z451,Z451⟩,(R Z1293 u154 154),Z1952,Z2663⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,(R u96 Z1419 96),(R Z2168 u122 122),Z2823⟩,⟨⟨Z876,(R Z4105 u112 112),Z876,Z876⟩,Z1576,Z2303,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R Z1823 u164 164),(R Z2565 u178 178)⟩,⟨⟨Z481,(R Z3964 u112 112),Z481,Z481⟩,Z1322,Z2016,Z2688⟩,⟨⟨(R u70 Z673 70),Z4038,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2211,Z2849⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,(R (R u96 Z1637 96) u128 128),Z2335,Z3098⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3901,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1850,(R Z2593 u122 122)⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2745⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2232,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z947,(R Z4141 u112 112),Z947,Z947⟩,Z1696,(R Z2379 u112 112),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z972 u148 148),Z4147,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1710,Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3910,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 (R u96 Z1198 96) 120),Z1880,(R Z2618 u179 179)⟩,⟨⟨(R Z550 u140 140),Z3988,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1377,(R u121 Z2100 121),(R Z2752 u125 125)⟩,⟨⟨Z746,Z4062,Z746,Z746⟩,(R u96 Z1518 96),Z2237,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3262 u123 123) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1745,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3933,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨Z576,Z4006,Z576,Z576⟩,(R u96 Z1408 96),Z2147,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z837 65),Z4081,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1563 96),Z2269,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,(R u6 Z1069 6),Z1784,(R u121 Z2529 121)⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,Z1298,(R u71 Z1991 71),Z2677⟩,⟨⟨(R Z628 u69 69),Z4025,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R Z2192 u171 171),(R u120 Z2836 120)⟩,⟨⟨Z886,Z4111,Z886,Z886⟩,(R u96 Z1615 96),Z2315,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),Z1828,Z2571⟩,⟨⟨Z501,Z3969,Z501,Z501⟩,(R Z1347 u155 155),(R u120 Z2043 120),Z2693⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,Z1486,(R Z2221 u123 123),(R u120 Z2889 120)⟩,⟨⟨Z925,Z4129,Z925,Z925⟩,(R u65 Z1670 65),Z2353,(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u148 148),Z4152,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1722,Z2394⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3918,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 (R u96 Z1207 96) 120),Z1886,Z2623⟩,⟨⟨Z554,Z3994,Z554,Z554⟩,Z1384,(R u121 Z2107 121),Z2760⟩,⟨⟨(R Z787 u112 112),Z4067,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1523 96),Z2241,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3270 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,Z1752,(R Z2457 u176 176)⟩,⟨⟨Z431,Z3937,Z431,Z431⟩,(R u121 Z1260 121),(R u70 Z1941 70),Z2650⟩,⟨⟨Z580,Z4012,Z580,Z580⟩,(R u96 Z1412 96),Z2154,Z2796⟩,⟨⟨Z854,Z4085,Z854,Z854⟩,(R u96 Z1567 96),(R Z2274 u112 112),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z1795,Z2541⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,Z1309,(R u71 Z1999 71),Z2681⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,(R Z2196 u171 171),(R u120 Z2840 120)⟩,⟨⟨Z895,(R Z4115 u112 112),Z895,Z895⟩,(R u96 Z1621 96),(R Z2325 u125 125),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),Z1836,Z2580⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,Z1354,(R u57 Z2067 57),Z2729⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,Z2225,(R u120 Z2898 120)⟩,⟨⟨Z931,Z4133,Z931,Z931⟩,(R u65 Z1681 65),Z2363,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨Z980,Z4157,Z980,Z980⟩,Z1730,Z2421⟩,⟨⟨(R u65 Z396 65),(R Z3923 u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),Z1895,Z2630⟩,⟨⟨Z560,Z3998,Z560,Z560⟩,Z1391,Z2132,(R u120 Z2782 120)⟩,⟨⟨(R u65 Z821 65),Z4071,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2252,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z442,Z3943,Z442,Z442⟩,(R Z1290 u154 154),(R u70 Z1949 70),Z2657⟩,⟨⟨Z610,Z4016,Z610,Z610⟩,Z1416,(R Z2164 u122 122),Z2817⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,Z1572,(R Z2299 u173 173),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),Z1799,(R Z2562 u178 178)⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,(R Z1319 u122 122),(R u71 Z2004 71),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2205,Z2845⟩,⟨⟨Z900,Z4120,Z900,Z900⟩,(R u96 Z1634 96),Z2329,(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3897,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1847,(R Z2589 u122 122)⟩,⟨⟨Z516,Z3979,Z516,Z516⟩,Z1362,(R u57 Z2076 57),Z2736⟩,⟨⟨(R u71 Z723 71),Z4053,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),Z2229,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z939,Z4138,Z939,Z939⟩,Z1687,(R Z2376 u112 112),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3257,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4165,Z998,Z998⟩,Z1741,Z2427⟩,⟨⟨(R u65 Z405 65),Z3927,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),(R Z1904 u69 69),Z2639⟩,⟨⟨Z566,Z4002,Z566,Z566⟩,Z1404,(R Z2141 u170 170),Z2786⟩,⟨⟨(R u65 Z830 65),Z4076,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2259,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨Z164,Z3328,Z164,Z164⟩,(R Z1051 u69 69),Z1777,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,(R Z1294 u154 154),Z1958,Z2667⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,(R u96 Z1420 96),(R Z2169 u122 122),Z2824⟩,⟨⟨Z878,Z4106,Z878,Z878⟩,Z1578,Z2304,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R Z1824 u164 164),(R Z2566 u178 178)⟩,⟨⟨Z484,Z3965,Z484,Z484⟩,Z1330,Z2022,Z2689⟩,⟨⟨(R u70 Z674 70),Z4039,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2214,Z2850⟩,⟨⟨Z907,(R Z4124 u112 112),Z907,Z907⟩,(R (R u96 Z1638 96) u128 128),Z2339,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3902,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1187 u32 32) u56 56),Z1851,Z2594⟩,⟨⟨Z524,Z3983,Z524,Z524⟩,(R Z1372 u123 123),(R u57 Z2083 57),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2233,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z949,(R Z4142 u112 112),Z949,Z949⟩,Z1701,(R Z2381 u112 112),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457822 ok2457822)
