import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 138554169589866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 8121000009)) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 16040845519) (lf 1974385)) (node (node (lf 84628054252200188107194376) (lf 98967321215016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405299277976) (lf 123709622509781) (lf 141304359002337)) (node (node (lf 1318945) (lf 12885737536) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 172037) (lf 1187973) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 972891882211819656) (lf 130857655943338)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 132506252353737) (lf 2072789)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 136904298930377) (lf 141303419248833)) (node (node (lf 1335331) (lf 139651399532616) (lf 1335331) (lf 1335331)) (lf 141300197744825) (lf 122610245099727) (lf 3375425))) (node (node (node (lf 1122313) (lf 15301910628) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 5167996997) (lf 139104127639757)) (node (node (lf 117108257235091) (lf 15033171985) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 990910679573102740) (lf 1024059)) (node (node (lf 2214830101) (lf 105565330604086) (lf 2214830101) (lf 2214830101)) (lf 139100906021037) (lf 999920078253801626) (lf 3260681)) (node (node (lf 125905424130211) (lf 131955757547606) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 12986944728738332016672) (lf 3490133))) (node (node (node (lf 1417349) (lf 10201653272) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 8707854109071898132676) (lf 69826438324327)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 53332287348821) (lf 16980353213)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 121510733455565) (lf 3277077)) (node (node (lf 88859811084653856798556166) (lf 136354475212896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125908377215173) (lf 129757741613220) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 139654083887216) (lf 828759099802173576) (lf 828759099802173576)) (lf 1646665) (lf 8121098281)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 62128917192783) (lf 132507191877809)) (node (node (lf 101715631349911) (lf 109962437656616) (lf 101715631349911) (lf 101715631349911)) (lf 105016045559963) (lf 123709622509769) (lf 141304358969537)) (node (node (lf 53330676293657) (lf 138551351017536) (lf 53330676293657) (lf 53330676293657)) (lf 7084410014100092207262) (lf 69825364451415) (lf 3391797))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 10403111059) (lf 11275477032) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 8855446076609906933904) (lf 1745077)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 9150593986187843240136) (lf 3162371)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 106115557105825) (lf 140202699612319) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 15704563818) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 6241755205) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 835601) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136281) (lf 1540282755513507862) (lf 876635)) (node (node (lf 6241624093) (lf 119858981978166) (lf 6241624093) (lf 6241624093)) (lf 139101174472885) (lf 53332555817045) (lf 3260685)) (node (node (lf 125906229469349) (lf 123159932829786) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 123709890896033) (lf 3473751))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 6375989319) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 53332287348809) (lf 8523604031)) (node (node (lf 6375858207) (lf 12483084346) (lf 6375858207) (lf 6375858207)) (lf 106115691405495) (lf 139103053766813) (lf 3408153)) (node (node (lf 100617059360931) (lf 128658162139236) (lf 100617059360931) (lf 100617059360931)) (lf 8412670172896167501956) (lf 7584145509) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 119311039013063) (lf 131407546245323)) (node (node (lf 270353) (lf 1106022) (lf 270353) (lf 270353)) (lf 1482805) (lf 101553901283135817486237712) (lf 1085498367919390896)) (node (node (lf 119307817394325) (lf 123156577386536) (lf 119307817394325) (lf 119307817394325)) (lf 104466222637210) (lf 119311441666201) (lf 141304224751857)) (node (node (lf 123708011454623) (lf 119860189937736) (lf 123708011454623) (lf 123708011454623)) (lf 11806208975238779568176) (lf 123710025195735) (lf 3408183))) (node (node (node (lf 73735) (lf 12483338298) (lf 73735) (lf 73735)) (lf 7315267629) (lf 129207314784459) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 12483436602) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168998) (lf 1531274456747122708) (lf 17249018073)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 95509714830349899919622172) (lf 1794139) (lf 3326211)) (node (node (lf 29140078338083) (lf 136353669906516) (lf 29140078338083) (lf 29140078338083)) (lf 7121298999747529801888) (lf 9371954918371161129118) (lf 3260743))) (node (node (node (lf 630801) (lf 16912449541) (lf 630801) (lf 630801)) (lf 4228259887) (lf 14832738507) (lf 9298240007368016167084)) (node (node (lf 47832447000599) (lf 16107044881) (lf 47832447000599) (lf 47832447000599)) (lf 31339638497305) (lf 122610110881943) (lf 1711436585126035516)) (node (node (lf 14832345243) (lf 128655075131446) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697964) (lf 68725987057749) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 131956025983066) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 8302034753247350751392) (lf 3318163))) (node (node (node (lf 647185) (lf 12483354682) (lf 647185) (lf 647185)) (lf 1450033) (lf 14027448519) (lf 140203907735727)) (node (node (lf 7896026205551489900678) (lf 119856968712216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973658265) (lf 48934106505241) (lf 140203773386943)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 9298167940976811344028) (lf 3195163)) (node (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 8121098343) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1089543) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 972891882211819716) (lf 130857723322570)) (node (node (lf 1319057) (lf 16107233392) (lf 1319057) (lf 1319057)) (lf 1387139475112755220) (lf 132506252353743) (lf 2040037)) (node (node (lf 7969714099905612644488) (lf 131952670539816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 123709622493337) (lf 141304224555201)) (node (node (lf 7084274890716363292816) (lf 128656283091016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 123710025162959) (lf 3522871))) (node (node (node (lf 1122439) (lf 14362386518) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 83417800140907063963435012) (lf 14228267092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465886920854) (lf 14832836821) (lf 140754200232120)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 122610245001371) (lf 3514795)) (node (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933327044768) (lf 53332690051105) (lf 3342673))) (node (node (node (lf 1286289) (lf 1187847) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 15906513101) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 16912449553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524816023577) (lf 118761685827734) (lf 141304224653533)) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (lf 9298023808193998979228) (lf 123709890978005) (lf 3522835)) (node (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 117111478853827) (lf 9445746396616225063072) (lf 3440993))) (node (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 14966972619) (lf 1144046262788374702)) (node (node (lf 48930482233367) (lf 131951596797976) (lf 48930482233367) (lf 48930482233367)) (lf 136901614182553) (lf 66526426865737) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (lf 140200686117023) (lf 1826911) (lf 3457315)) (node (node (lf 101716168335525) (lf 16912449638) (lf 101716168335525) (lf 101716168335525)) (lf 98531217785703672605851654) (lf 8121016361) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 139653681234026) (lf 828759099802173604) (lf 828759099802173604)) (lf 118211393151171) (lf 8120999977)) (node (node (lf 1695879) (lf 14630469639) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 119311441764553) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 128655746220096) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 53332690001951) (lf 3178801))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 972891882211803272) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 17046683655) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1499191) (lf 8265082710607389065360) (lf 2072757)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977645) (lf 123709622395033) (lf 9482770506747171700960)) (node (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (lf 141300197744817) (lf 140202699612375) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 835589) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 5436448837) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 15033573472) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558553) (lf 1761367) (lf 1040491)) (node (node (lf 6241394717) (lf 109963377180726) (lf 6241394717) (lf 6241394717)) (lf 139100906021021) (lf 120960977551514) (lf 3178765)) (node (node (lf 99517413499043) (lf 136353804124246) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 12986944727638820388896) (lf 3359063))) (node (node (node (lf 1679493) (lf 11274616839) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 1695823) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 48934106603593) (lf 1153060608667254972)) (node (node (lf 2214846487) (lf 119859250413626) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 139103053766869) (lf 3211543)) (node (node (lf 96218610196643) (lf 138553498501216) (lf 96218610196643) (lf 96218610196643)) (lf 7822338331541218279556) (lf 7449927719) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 828759099802157192) (lf 138555109113976) (lf 828759099802157192) (lf 828759099802157192)) (lf 99135164195684672269221896) (lf 7583899689)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 53331750395977) (lf 141303419347121)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 136904298930391) (lf 141304358904033)) (node (node (lf 87045020344130017658339344) (lf 139650862661696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588483047582) (lf 69825364418639) (lf 3424565))) (node (node (node (lf 1351813) (lf 12214255621) (lf 1351813) (lf 1351813)) (lf 4094009387) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 84672462880915) (lf 12080783412) (lf 84672462880915) (lf 84672462880915)) (lf 1396146674501730326) (lf 1744981) (lf 1135043460841767092)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311901) (lf 8265118743802991411352) (lf 3195139)) (node (node (lf 11476983971) (lf 14227914836) (lf 11476983971) (lf 11476983971)) (lf 141300197728433) (lf 140202699579599) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 16107217008) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 7315497029) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 1187942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953542185) (lf 1540279456911376406) (lf 876603)) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 68725987057755) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 125358956118106) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 141302345474209) (lf 3490135))) (node (node (node (lf 918828892453732484) (lf 12214255623) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 7449731143) (lf 132507192090831)) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 66526963769431) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 139103322218653) (lf 3424537)) (node (node (lf 783718705347707014) (lf 131956697071716) (lf 783718705347707014) (lf 783718705347707014)) (lf 1630279) (lf 8121016421) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 114912455614601) (lf 131407546245291)) (node (node (lf 401425) (lf 15704342535) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 114912858317001) (lf 1153054011731607728)) (node (node (lf 119307280490633) (lf 125355600674856) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844155546) (lf 136903762043033) (lf 141304224751841)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779568160) (lf 123710025195727) (lf 3424567))) (node (node (node (lf 188423) (lf 12885991488) (lf 188423) (lf 188423)) (lf 4094009381) (lf 120410416439491) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 12886089792) (lf 29139004497941) (lf 29139004497941)) (lf 104465954168982) (lf 1531272257522401300) (lf 17249018041)) (node (node (lf 120407194820755) (lf 12080431156) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 122610379350219) (lf 3350935)) (node (node (lf 55528894275619) (lf 138552693194836) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545776) (lf 9371954918370892693662) (lf 3457353))) (node (node (node (lf 368669) (lf 16912523388) (lf 368669) (lf 368669)) (lf 7449485359) (lf 15906480331) (lf 9298240007368015970476)) (node (node (lf 47832446984211) (lf 16107315312) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 122609976533143) (lf 17249050861)) (node (node (lf 10805813397) (lf 131953610063926) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697948) (lf 53332555767837) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 136354072559706) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042086981) (lf 9445746397716005191840) (lf 3342687))) (node (node (node (lf 385055) (lf 12885426183) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 14966989007) (lf 140203773485263)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288604825) (lf 66526426882073) (lf 140754603065566)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 9298167940976811278492) (lf 3277083)) (node (node (lf 3288670247) (lf 15704342630) (lf 3288670247) (lf 3288670247)) (lf 47834057990211) (lf 7584145481) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 1106053) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 7969930299079227113608) (lf 130857723322538)) (node (node (lf 1450129) (lf 16643981319) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 123709085556937) (lf 2040021)) (node (node (lf 7969822190145161576596) (lf 136350717116456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738222026805) (lf 136903762026697) (lf 141303956250849)) (node (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421857) (lf 140202833862871) (lf 3391803))) (node (node (node (lf 1237127) (lf 14630469637) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 981897982156300482) (lf 139104127639781)) (node (node (lf 83418980732527781374738436) (lf 14362484822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515577) (lf 14832804037) (lf 1040509)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 122060556427466) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602263833815416992) (lf 53332555800609) (lf 3375445))) (node (node (node (lf 1417361) (lf 1105937) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 14832738501) (lf 69826572574823)) (node (node (lf 100615582834835) (lf 16912621692) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 999917878962077846) (lf 141304224522429)) (node (node (lf 14832345237) (lf 105565599039546) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 123709890977997) (lf 3178773)) (node (node (lf 56628540153895) (lf 15033221216) (lf 56628540153895) (lf 56628540153895)) (lf 125907571876035) (lf 1876069) (lf 3490145))) (node (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 16040714443) (lf 1080995317913600174)) (node (node (lf 48930482233365) (lf 136349643374616) (lf 48930482233365) (lf 48930482233365)) (lf 7084382990303170461848) (lf 48933972287513) (lf 140203706269886)) (node (node (lf 14966579351) (lf 119859653066816) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 53332690034775) (lf 3227941)) (node (node (lf 101716168335497) (lf 17046683750) (lf 101716168335497) (lf 101716168335497)) (lf 98531217821735768159698950) (lf 6912811049) (lf 3473785))))) (node (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 136355548954736) (lf 792726454291169416) (lf 792726454291169416)) (lf 927851487757353094) (lf 6778593321)) (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 1712209) (lf 7584194609)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 11584834534455803985946) (lf 136903762043093) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 131954281152576) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 69825498701903) (lf 3309873))) (node (node (node (lf 565253) (lf 11275378728) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 1663051) (lf 62129722712165)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 8855378520966094717072) (lf 1876181)) (node (node (lf 10404369013426501156891) (lf 105565196386356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738221977629) (lf 136904298930329) (lf 9482770506747171569856)) (node (node (lf 1306066984232058915) (lf 119860995244116) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 141300197744801) (lf 122610245099679) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 1089638) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 6241787981) (lf 139104396091621)) (node (node (lf 99516339658901) (lf 15301640209) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023607) (lf 52232641372183) (lf 1040475)) (node (node (lf 4093878293) (lf 116560447045686) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 122060489179290) (lf 3195149)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 123710025113761) (lf 3408215))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 5436465223) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719513) (lf 66526426882133) (lf 2089087)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 121510733455517) (lf 3277079)) (node (node (lf 100616656707747) (lf 139653010145376) (lf 100616656707747) (lf 100616656707747)) (lf 8412670170696942895236) (lf 61029808136231) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 119310502125765) (lf 1925227)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 62128917192781) (lf 1153054011731837136)) (node (node (lf 119307280507017) (lf 117659019165736) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 123709622509721) (lf 141304358904001)) (node (node (lf 106113677910169) (lf 116561655005256) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 69825364418591) (lf 3506485))) (node (node (node (lf 1613957) (lf 12214902838) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 1220629) (lf 12215001142) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 51133264076821) (lf 2039929)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 9150593986187843240088) (lf 3219847)) (node (node (lf 93469629776035) (lf 128657088397396) (lf 93469629776035) (lf 93469629776035)) (lf 141300197728417) (lf 140202699579551) (lf 3342661))) (node (node (node (lf 237585) (lf 16643981317) (lf 237585) (lf 237585)) (lf 3288719403) (lf 14027432139) (lf 139104396091565)) (node (node (lf 7822230220957885309060) (lf 15704342545) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953542169) (lf 12617996333166656798742) (lf 745531)) (node (node (lf 10537361557) (lf 125356540198966) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 68725718605909) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 14630568026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 123709622460577) (lf 3539287))) (node (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 16040583343) (lf 7449862223) (lf 132507192090799)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 53332287348761) (lf 141304358887615)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 9298167940976811344076) (lf 3490073)) (node (node (lf 819750800968704134) (lf 136354743648356) (lf 819750800968704134) (lf 819750800968704134)) (lf 47833655337027) (lf 6913040457) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 119310502125705) (lf 130307900137643)) (node (node (lf 663569) (lf 15704580202) (lf 663569) (lf 663569)) (lf 1387141674337476644) (lf 123709085573321) (lf 1153054011597390000)) (node (node (lf 101715631349897) (lf 11275124776) (lf 101715631349897) (lf 101715631349897)) (lf 103366643761306) (lf 123709622493385) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 125357748158536) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779502624) (lf 140202833862875) (lf 3473719))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 7315234853) (lf 129206509461699) (lf 139104396091627)) (node (node (lf 46732801155093) (lf 13422960712) (lf 46732801155093) (lf 46732801155093)) (lf 101167352037526) (lf 12544200349672429617172) (lf 16711884985)) (node (node (lf 120409073901723) (lf 128654940913716) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 122610379350171) (lf 3416479)) (node (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545760) (lf 9371950412022486253726) (lf 3195211))) (node (node (node (lf 630829) (lf 17046683653) (lf 630829) (lf 630829)) (lf 4228243495) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 16643981329) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 122060287959238) (lf 17249050845)) (node (node (lf 12684894365) (lf 136351656640566) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401632412) (lf 68725987057741) (lf 3293455)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3375457))) (node (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (lf 91882494582086001678942224) (lf 16040730831) (lf 140203773485231)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 66526963769429) (lf 140754603065534)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 9298154428528259072156) (lf 3277089)) (node (node (lf 3288670245) (lf 16107044966) (lf 3288670245) (lf 3288670245)) (lf 56630687883331) (lf 7584145449) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 1187845) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 936859236700815496) (lf 1071986469458493610)) (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 132505178579145) (lf 2039989)) (node (node (lf 7969822186296669536392) (lf 138549740404776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026797) (lf 119311307448473) (lf 141303956250817)) (node (node (lf 8265006124671624773776) (lf 136352864600136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691389105) (lf 140202833862863) (lf 3277117))) (node (node (node (lf 1368199) (lf 14630821978) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 86321931657363) (lf 14630469649) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 14832803989) (lf 1024107)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 999920078253801626) (lf 3383707)) (node (node (lf 95119098552483) (lf 14362132566) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 12986944728738600517712) (lf 3391829))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 15906480325) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 17046683665) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719541) (lf 122060220711062) (lf 16980484317)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 139103322218715) (lf 3195157)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 7315693605) (lf 3514795))) (node (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 132503030849705) (lf 14966972615) (lf 1144046262788145326)) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433594024) (lf 66526426865689) (lf 141304359002361)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 69825498701915) (lf 3211559)) (node (node (lf 101716168319113) (lf 131957099724906) (lf 101716168319113) (lf 101716168319113)) (lf 113812943986883) (lf 8121098341) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828755251310133384) (lf 138554572243056) (lf 828755251310133384) (lf 828755251310133384)) (lf 963883583311200390) (lf 8121098313)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 53331750412361) (lf 132507192107217)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (lf 105016045559979) (lf 119311441764505) (lf 141304358969569)) (node (node (lf 53330676293661) (lf 136352327729216) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 69825498701855) (lf 3375413))) (node (node (node (lf 1122437) (lf 12080021509) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 10403094675) (lf 10201735192) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 8855446076609906966672) (lf 1876149)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311925) (lf 136903761928345) (lf 9482761497348356702400)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 141300197728441) (lf 140202699612367) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 15704342533) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 7315529805) (lf 132507057823949)) (node (node (lf 117108525703317) (lf 15302008932) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136297) (lf 1540282755513507910) (lf 1040443)) (node (node (lf 6241361941) (lf 117659958689846) (lf 6241361941) (lf 6241361941)) (lf 106115557138589) (lf 1810525) (lf 3244301)) (node (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (lf 111063963566275) (lf 141302345474265) (lf 3424599))) (node (node (node (lf 1679517) (lf 12080021511) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 118208171532435) (lf 102264782405656) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184567) (lf 48934106603545) (lf 8523735103)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 139103053766861) (lf 3375385)) (node (node (lf 100617059377319) (lf 15301656676) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 1612349146650951718) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 58826892337187) (lf 139654889193596) (lf 58826892337187) (lf 58826892337187)) (lf 110514274869385) (lf 13355938164705535279146)) (node (node (lf 139273) (lf 835591) (lf 139273) (lf 139273)) (lf 8855301943827497287824) (lf 62128917192777) (lf 1153054011731837104)) (node (node (lf 119309428007063) (lf 119858042454056) (lf 119309428007063) (lf 119309428007063)) (lf 104466222637226) (lf 136903762043081) (lf 141304358772929)) (node (node (lf 123705863954585) (lf 117661166649416) (lf 123705863954585) (lf 123705863954585)) (lf 35738356260897) (lf 105785658228184424664121374) (lf 3359031))) (node (node (node (lf 1105927) (lf 12482723845) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 12482723857) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 1531274456747122756) (lf 206716306915384)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 9150593986187708924056) (lf 3227907)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 141300197695649) (lf 8265145767599913156766) (lf 3227975))) (node (node (node (lf 368657) (lf 16644087928) (lf 368657) (lf 368657)) (lf 3288719399) (lf 13758980293) (lf 9298240007368016167116)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 66524816023605) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 12684861595) (lf 12214648886) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 53332555767885) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 128657491050586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 9445746397716005191888) (lf 3342685))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 14027448523) (lf 140203907735759)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288703145) (lf 66526426882121) (lf 141304358756543)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 8265136760400524181660) (lf 3522841)) (node (node (lf 819750800901554310) (lf 138553766936676) (lf 819750800901554310) (lf 819750800901554310)) (lf 47834058006599) (lf 6913040425) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 114912455598217) (lf 131407411765419)) (node (node (lf 1187977) (lf 16107044871) (lf 1187977) (lf 1187977)) (lf 1387141674337476628) (lf 132505178595529) (lf 2072825)) (node (node (lf 6789122479188201341064) (lf 128654135607336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 136904298930389) (lf 141304224686273)) (node (node (lf 123708011454617) (lf 13422608456) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238511067168) (lf 123710025195679) (lf 3506487))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 7315365933) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 46732801187861) (lf 14227767313) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 121510599237829) (lf 141303956054201)) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 121510733373595) (lf 3449251)) (node (node (lf 55528894308389) (lf 119861129461846) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595480224) (lf 1843297) (lf 3178833))) (node (node (node (lf 9887797121271134814212) (lf 17046741118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 84022336846697872777953286) (lf 16644186232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023593) (lf 122060287959190) (lf 17249050813)) (node (node (lf 14832378013) (lf 138550679928886) (lf 14832378013) (lf 14832378013)) (lf 9298010295745849426076) (lf 105181121531399715726917660) (lf 3326223)) (node (node (lf 30239321546787) (lf 139652607492186) (lf 30239321546787) (lf 30239321546787)) (lf 112713432342723) (lf 9445746397715736690848) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 13422362631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 13893198023) (lf 1144046262788374734)) (node (node (lf 18143619768341) (lf 10201382936) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184537) (lf 53332287332377) (lf 140754602934462)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 9298167940976408625308) (lf 3391779)) (node (node (lf 97318121824421) (lf 16643981414) (lf 97318121824421) (lf 97318121824421)) (lf 56630687948871) (lf 8121016393) (lf 3424633)))) (node (node (node (node (lf 73733) (lf 1089553) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 972888033719779464) (lf 129758144315562)) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (lf 12148056213) (lf 132506252353741) (lf 2072805)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311931) (lf 136903762026649) (lf 141303956119745)) (node (node (lf 8265006124671624741008) (lf 138551887888456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691389089) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 1630343) (lf 15033475168) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 1053962173398212802) (lf 130307900350637)) (node (node (lf 99516071190675) (lf 14630920282) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 14295802005) (lf 1024091)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 122060556427418) (lf 3211529)) (node (node (lf 99517145063587) (lf 128657222615126) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 12986944728738600517664) (lf 3424597))) (node (node (node (lf 1286277) (lf 10200743943) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 15906611405) (lf 69826572574767)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974313) (lf 1777753) (lf 16980484285)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356211759) (lf 123709890977949) (lf 3227925)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 117111747322053) (lf 15369543845) (lf 3457383))) (node (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 16040714439) (lf 1144045712696787118)) (node (node (lf 84628054252200188107210760) (lf 139648178307096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405433594008) (lf 66526963769369) (lf 141304359002353)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 53332690001999) (lf 3227943)) (node (node (lf 101716705222793) (lf 136355146301546) (lf 101716705222793) (lf 101716705222793)) (lf 118210990497987) (lf 7584129097) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf042024ac5826e0c5a323c64700d52b0e2c286ea9583192c34a4ab58c962ad255fc37515312af61b482b2957709a404547378e6e1f6255cc7a30f13201c3c44ab78b22135a55ac64d00d52ace3fe876d8fba1db2558c267062d2abe33085e68f431e3c40887a0955b1cdc3fb4aab82fa0e2c132831495531fdc3fc87a4954f05f41c5477190061dc2552c2b3074e0c42551c28707710cfe19f83109543168421b8544953f0ce41884805900e201254ec025004212ca54dc36f14712a6616e82b2952f2a1c14a4a9585d60ad2549c73d0fe61aba548c4390a892a3e17a8a8d850e0822542ca850f792a2e322869495130a64543c789150b1cd43fa86ae86970d2c03547398e721f02541c2990f822a063ee878c94ff201c3de4a7d85de07241014a7b9022203a53ac5a309b929ce1ad82b88eff1fc43bf4a6f87c2108a535c7c70ff2204a3d7c7f10f5d2996535878885c30b8415a424d86420a52108c24d042128c623f8a3094c3088c3104a3184da022a511c7050de51d3e3a789dd0d7a278c36189e51462288c5394a318e9e277436489c90d86279444488c314ca0e0451186bd14de278a511c74f13ba1af44f186c313ca288c44488c30d922724532867114c1288e518874f13ba1b0c4f286c91392230c4448a2314ea11ec29d4a238e9e277436189e50d7a288c4f14a7587060e040454a2394461bda518c74f13ba1af44f186c91392159c461883f0ad201ac1a0888914ea0c3c1888213026a28c40454a758e9e277436489c911861b0c4f2888907060e040458a6514e929e63378a778dfe1bca53ac6bd13c61b0c4f28a230de619bc538c69f0d2e2852535c8070fe9292e06a80d314591f7e3f787de8e9f1d3c53889e4947f0e0c2d686fa8e9f29ac4f1874f147e0884111821b1186222441f86c51496272421c84370862006c045806b026e15a45364a7194d6278c51f874f0c2e0884461888914e20e0c045847914e7288c3794a71947e1d3c53589e30c2e29be51186f494d71d3c51f82210446086c4618889107e1aec35f89e5139210e421b84310036022c0358a6b026e0e0c0ae831094db0c440be853e94d71d3c51f82210446230c444883f0d761afc4f289c90872299400d8a69826e14fa533c36d0621298e53189de94b328bc4ed4a5581a20aa2519c1db054d289e52c87c28e9f28fc110821b1186222441f8a270e9e279435d86c513c6272409a812f0116190c03586190ace120429d474f944e28fc110821b1186222441f8a3313c61afc4e48135025e29943a7806b0a76294622f8618946728fc513830d1466294437a4a33946628fc52a861314461b8a519ca3f144e0c34461888914ce1d3c0bb8a3294cf230c41f81510c861862531c9d90bd2276a513ca5511862224513854513921b1435f89e513c60c441c1874f0de629463698618944f295451f8221043629444e486c50d7e27944f18a630c3218ec31a89d913be1a5c5134a638de20c42528c8c3111220fc2a18a6513ca1aec4f18a510ad201aa52aca3f0442230c444830b14aa279453189e30d7e27242a28a658b52169c0454a6394aa279451f830714ba29864ef869f0d2e289c4ec4a5f8e6a1e2414b4a5d8dfe296e33486f494b31cf43dd4729800e06e43944a55947e0c2c10d88c3107e1aec36289e313920d0c0358a518ace150a524c56700d528fe51f83151112230c52489e514a21d3c310861b147e20fc52789e30d7e272421b808b14a70e0418b4a519492279451f8383062d293e1a18642949328fc461883f0d76278c524831514971aec4f183431495292630f864306860c5251fc8c3111220fc51f814f149204d4526874f13ca1aec52589e30c86187a526c61b0c42091c229806a949328fc0a788c3107e272452686bf149128fe461883f147e04dc09589c9061e1afc52789e30c86186a51fc8c3111220fc51f8135025e0c3c527861b0c42190c21b89e301161aec5284a3f94a627844e486bf13c60c3c527861b0c6a18ec51f89de94a720fc44488c3061e05d4527861b0c42114c529801b14aa04bc21b806b0116091452bc269035929564e486bf0d2e278a529c8c3111210e421a89c901161b14528c38113c9293e0ba88c3111220fc136808b0ce611ec4f2861f0d761b144f189c9025e190a526c9c90d7e278c36289e50c3e230c41f8309029e0d04035842d149a05dc30d866913be276c2f889e10dfa1bda526c9c90d8a27944618889011619d430d4a4b918620fc35d86c513c627241a0843100d51d3e33a867301151d163a7872d80ae1cb43a24a498c86278a523c4390c3d2916003872980ae1ca4400874294871fcc520c8110f1d1ede3a688010f6d28fe2fe89d88c87190c320806a947b10dc51dc5a70a7528e6199831094471a5c51189e0946f0ff451ac433078d28c636186c913ca27242d38a3108f6151429d830d14671b5437b4a318de61bec36a830d0a7d28be2f589d8945b07740ef8a2b800e01dc39588030e9d28a63a78076944f17f44f04a2581c61362511c7010dfe277c2f889da94430b143574a1f926617c449b4a1d859e250250dc9ab0be226ba50cca1712820b3c4904a1785820b144924a15942a27b44fb85e91409285650a89e70be227aa50ac5eb0bfa27d2509c9bb09d62762508ca111426268c27589a6942713d427289b8942326c44e184e113c1) (q (ReplayFast.packedGroup 6 0x128434946518b0213220a7c317061e053c52646478c92191a327c64f00d219423c1c0770e9a1e0a278c0d109e2132a5b5c57f0b8211942634b6989c212ba5b3c37301be0aca5b2c45909452d8e1ae82a695cb2b944f389950bf6244a55dc03d15752d7633883810de92d6e13e86710d252cbe59788ca96af0e1c2d686f690032274045474d90021d325a7c5ed13992d1e37d86f306de1c9a59ac3eb1669035e03b80d70ea61fac3b24b35819e132a599c37f05712c8607b84b095df2bbc4654a6f919612ec02c805d0d2e1a6c34c8577118e29bc38d8b2094df1a64463809d0132175c2908b328a37146c53747bf8ff21efa599c5ed11692cbe2f688c695df17cc4694ad195a2235c34b8aee8ed71fe43b54b0187261e841544af98d3a22aa577c8db15a2235c25d8af90b6e2bbc3838b4495f32b4446b805900ba1a6c2bb4ad191762be45688b4d11bd1e663d5879895f322ec5688b5d11a61b545994ad196ba234c5a38ad116ba234c25d809d01321c2c2eb850916012b4602c805d150215da545c01701522cba540c8cb0bd617dc46388b50a062a2a454c2f307610d2625d809d0132016402e83491502231c568856f0aea175c38a88a915f12b463508ad09667027404d869500f601f431a867f16c52c3659688c695a312ec04e83490132016402e85730bae2a045868ad111ad2c364638af58e362cd2568ca8116112a2e2fb8a6f11692a0602c805d0d3e1a942ba4a6f813a025c53748a98e26175a3e3cad1095d1ea6322809d01361ea23e0c7c115020a5a3dec0d105862cec1b187bd05510d261a4805d00b21f1c46b85170d2e15d23e3c3490b8e016402e87c70aea20464658b330be2234a3fbc2a914960a9a3a8c75100ed1f1e1a487c38a2a2c0225bcaf511650d2645f805900ba15bc2b983490a3a147c58643498692235c25b86c511bd12de28d88b50dfa12dc469851b116a17cc46544b7813a026c46585ed15150d2636288df114e12dc46184df0976026c04c85470fee234c3e18b010a0622ec2bd87c7160a1fe445587d90b7e0624459870306920eec30482ef11511f0e26f87c28fef1b145a388de8f871f0c45d850316011f0e3f988110f861fdc3fc87d90af62cec2df88ad03122d3a5a3c6ff1667027404d8b468f8f027404b87c716652c3658688b4969f22cc5a5c70315b52a4e3e182c515251f6e3ee87da9687005c09b8b2e967f1c1c385880f11ad2bee30b843c901f2d74469473d8d36235a388c37f0de912ee39e88d70e2212e435284bb118e027404b8601167d1cf634d87108e6f13fc39b471180ba016457d87110b36168c2b74711969e22e42bc805d00b2237c5ab88c30ade14d45ad88d3168618d404e809b012e2d8c32c869511961b6c388871711ae22cc27a8b4b101e1cf43f986af0bd617e415d82cf118e22a445581c904152d2e37586c706b62d2a5b1c09d01361a4c36c869096872d0c584809d013601f403d86450cfe1a425adcb5b169d2d862fe88c696bf19f430c4b5d8be2232a5adc8cb0be22d0a5acc0b505311e4e3fc879296af237c57d85910d8a22fa545ca8b118d2d5627e80b515092d4e071811e96a313f416c86ae969f2bec02e80590aee16442ba4afb80fa01e457d88df0b6616d42ae8b4d8d76236a5a5c31111612bee02e805915f615dc2ca857495f71a5c34f86d50dba235c57d88c68f7b1f2c3ee87968e6b1cd43de4b4987e20f442638a27095d2d1e34a864516112bd604d809905760b2457a473785b2062435785bf0e6e1fda5a2c6bb11bd2b2e56584b08fab03440c484c90f861cf43ea85be96871a5c46b4b418d4e231a59fc42311692cf655187f2950b2a142584b3b81a213223ddc7bb01a21cf43e184c8966f2cdc14b4b398af616f259bcaa30f0d2cd659688d28307060c2e04b33898e2cc61f5841c95f32be446b4b2f887a15123d4c7110d291cee39d87a8965b17a446542dd85ba0eea595c2bb0d5d2ca6068835d05511e3e3c788110ecd2c9e003877d0e57200c39547458e8a01da592c5790b7d2c8e119822d07312c862f488d2963f06141b08396963b02d42594b1b8312170258cc31b07252c5e167831b05292c5626488ba8e871d0c02b4afb813a026c2fe8afa962715e42ea4b07960e235a588c09b01320aec16083b106d222b2587c36f076d2c3657b88d6961702d42584b09918e2c1e2f588ca960b0b543574b038a462c0657b88b495ff232c57ec3f1098d2bd657a88ac95f71a544694af98bfa234a57bc5f711952bd61ba83b895e702d414b43538786113c1f3435186a601941a8434b869a0d2a2b5c45f00d615ac32a43e388b60f8a578c45b07cd2bbe04c809d1176230c28585d695db26ec2f489bc8c17182c48c89090be62452305caed0c1617ec4fa4aed933617d44cb4aeb80b6017404e86550d292ba641a8ae78bf62112572cae3132e181448a4ae38bda17bc4844ae189ae104426e4adf82da05e41db4a498ad2292256ec47b08de1a4a56dc3750ded2b661798197023d2b5e29185d68faf0b3c35747358e6a1f5c2df4ad5837e2b4e0f182068f671fbc3d9425384a60e5a568ca7f0fe92b3e39e87c3098d288e3348a2294d729ac2634acd8ff21f1a565ca27098d2a8e40887c29513008c0108a888fa70bbc55147578fa61cce03b87330ead1a0e34185c095931ef440387d6958f) (ReplayFast.packedGroup 6 0x1b1c5de8c10982b17bc4f84bbd8d8e1a7c5de4c1386363002608c6971419303e3e084b0981713d435787f514fe302a606c69f1115231634f88c497bb2f744894c0b8e9a1d44514874317ee0f2c3978c0981622a121e5c3cb095d301e34f897e980b13d43574c0387a212d2600c0b5175e2ae414b42198432186a5ffc0b7052d2ff60b883b697f7004c007803c97f31a7c4e54bf78aa6153c3964bf58d3e27525f9c69713a52a0e05a8a8317e12f9e2a78be697e313dc58548c99192223c3a24bef8bf2279a5f6c0e309ad2fae2fc89fa97d3247450585f913f12f9e24585bc97cb06bc2f04be384e60e425f0c0e3056506d60da829497bf0b4c3574acf959e1fca3adc75b01752f762f5891497b7247c2f789fa8ebf1d7c3a348bf812a02442e047ad917e004c00780110f6100963018914800f009400387ac97b3062c5ebc7310ee92f562a783d3095d2f4e48d89ed0bde27da5e8c9050c06259a483c90705ae0b3c4804907920e0b4c4924bcf979e0b1c1698920979f24041608902979b085430e4bcb8b5616b40094bc988e611f42104bc78446053a5e2c603122213ac4864bc3891a12243a24bc18d7a1fc25dfc17702752ef64f88603123d2eee133826b03592ee61118b8b0c352ede5c58618976b022423c862110da08925c0c6c10d7a25aa5bfc03f007613625bdc47d080d18a635f86bd139d189e31389fd0c5227aa5a4c0850b652a7e041807f0b65229636086bb12e522360bd80ee910b223444248a182f603ca313c6270c5627a244ec01504c6089402d800e849b25341268920911b22344dc84f311e521d625d856110e9226607482b2912b1afc448c6c112c5223627584ff11dd222640b84eb10c1152e3d8854b102d22164f089c309da23ea440c029005a130243ec92f125613ac49c48798c3221b432b41cb8352072a126c1b7049921d6299856510da01aa438c439078d21b630c823f0c41072e11d81ca90d31e841c8486589c62d2200dc84b0035218641c886890bb20dc432485b90662182429c82d10b920f6429885a902f20fc40b4807909e201a401c85710051fc642487f08fdf20d43f747eb90521faa3f2c8230fc91f7642287dc8fa321043e847cb904a1f2a3dac8310f691ec641e87b090370da454f408b9042022a3d5c8210f551e7e40f879e8073009c01c402f903200ba3cdc01d0f35023e0158b7e8093009c024404b804e012a00fc08f003d01160478044803f00c400f404580620112045c81b0115004e009808a80230044045400f801e022a00dc899003521a6440801a90cb21f400d486190ea006a42ec86d0035216e450801a902f222400d4807913a006a401c8a500351fc644a801a8fdf21e400d47eb90d2006a3f2c86100351f76448801a8fa3223400d47cb90ca006a3dac87100351ec6442801a8f57217400d479f90b6006a040c081003501fe03f801a807f00fc00d403d807a006a01cc039003500be017801a8f37205c00d40838106006a01dc03b0035015e3cf8056800f1e7c00340778fa201da3a4c7eb0e911cc63f587308f031fac3d847418fd61d02397c7f10e5d1dee3f8877a8ebf1fc43af477990061f923bbc8030f691dbe40187808ebb200c3ae474b900e1d2a3acc8070f35028e3d580a28eab1eac3b747538fba1f2a0d2c7ef0ef206923a5c7770349028e3ac80a280ef1d5403b47498ea601da02bc74b00ad1d1e3a380568e631d2402b40078e62001a397c72f000d292e0198a4a945b00d45164aeb81362baa552c37f15492d9e17c8b8095130be45bd47d785ca2d9a1fdc2c115110fe627587d681b300cc06c4275812609d20c5c091031502ee01080ba8377008c0dd41e1806a07821eac03707f5010e01b83f8804b00941ea401f803e010a248c0950921011600f80448173008405c4b7f84762dfa5b2c09d16c92b1e01f8ac687c700b41f14af1805a2bc2254c09d0951101e01f8406880b00fc20243e5805a0f92251c09d0945129e04e84a6894b027425240cb8052032a145c09b05150a2604d8288851f026c1474199813206620cfc099033d012601c8048809700e40254211845208420cdc099033528c601f8a3081db00ec07640ef807603ba078c03b01e107b601e81ec81e700ec07940cd80520332146c09b0519074e01581d2833b02640ce41ef807a07ba0f5c03d03d50f9e01683e687d300b41f441d1805607420e6c02b0399073e01581ce839700ac0e54b7181322dc21a9c02d06a52ece0df81c5044d2ec62798b3a975f06241668392975b05742bb8bab80d20d625d4c047023d2e9e21b853a974b10dc30c4ba383260eea5d0c48108e61a4a5cfc68f08ea1a525cec04708412e6e15f8a5497332ab43574b97808e04825cac9ad0d7a26ca3fcc6150a851e2e3fc878a97271aec4d947e3900e1f8a5c8c98d0be626aa5c7c98d0bee26aa5c6c17706212e2e31b863900d52e2610d830e8e9b1d3403b4b878b361bda12cc5e5054d095e12c8257054d02ce059832f052d2e162a589a48b9b173434a44598d1e1164349472b82e20ee2128c72b000d093e128824f054d2e0e110830e9703149c35c4b7f835207425bec047022d06ae0d5830e96f7011c293811e96f30aac0d781d504052dde32c86fa8f6f1edc03b4b7587fe13625b9c5a30df52dc60b5814b03352ace55980fe96df17a44d74b6d8e42))) (q (q (ReplayFast.packedGroup 6 0x1e3605a84e70f822c2a39cc82d180620e406883a710660af4006800b00121a5c34c869b107a210441b8327016a139c6358b37052e15e43c3878d14821ce43b682a9161603f41b185470302215c38385d2980703d4006800b0012142c34d88371806151c34b883d0a9a32743d84c03874e20cc004800b001a1a5c41e8327105a0af405a82970f1a1e2c39c8809194e0034005800918061fbc681879d8f3a212a681c62b0da1300e27d8c028f77139c58585890f7533fe34d885c994f1a6442043a799fe21041d38699109d320e6538c829a031c7435c4cff874e213c42285e9109617bc41282f5194d33f630187ca99e7118c6794cfb8c02210259ec6af167a132a3cec02d004e12842848422874f1e741d386bb10ad33e613581ee99af0034005800919ad1e76006800b001220f434f8cb286630cc4398879c99ef07541034a2b89ca1aba1f6c3ed145533c6004800d001633a6350885c99cf1a5c41e4cc584023312635c00d0016002428585250a4220e43f2883507a231aa66fc69d109d33564208c818c0220d2256c4df005a00a4006800b0012151c25684c110b9312606880b518c1109e014802718910e9e67883a706de339a1d3c00900160034678883d19d215e466a882d0dea1c3c384870d107e201c00d8cf70b52168c2d388391142022c673800d001600241d38cde877f0efc21343a78052009c006800b0012154467c83ad074e0ccc08b8c810fd533e6187822110931af44244ce78012002c0068ce699ef0024005800d107a33d635f87b099e708840454cf199aa33a4381800d0016002437a836f06ee0de4418808b0b4e1b343d84cef8f5e010a674ccd519d133b657e87dc99d703542644ce98016002400686fb0de60dbc3818ce790623396360883c99bf21743528cde99c71fcc52082aa99c31a9c66fc5fd1081336e664801a99b304d466d854499ab00340058009105a335466c8807010a009c0158cc910961f740f785f9104a0a1c1024cdd826a14fa66dc617062d33661bc800d0016002438486f70af2167c2d485ad02f605c441f883919b21f9434b869d0d3620f43f588370a9631fa66cc029004e0bdc08b4c53816a314a66bc5f70fb9335666a867104c209ac006800900161f7400d8027005608142fa87ca99ab022c337847f08ea0034005800900361f74646c02d004e003400580090be63232669c5f1100d33462f48840851709841454ac385aa299232ec5470961111632e8ac28293139425841458e021bca0a1c443088a12ba0a0c1450726050c0a084b0828b05240a284b0999f144426b4ccd83be2112665c5950ded33262f88844891f123c2e14cc783ce0dc415b4cc5996e1f2a661c35d106133060ee8844997f088430d4cbd8302033c014802709be03e465dc119104532e61b182a6996732cc4204cb783b62112653c0270056329a65ac4a1084532ce2f58844996305f40bb8312995f167453c4cad8052009c0c78179022d31e663b8c79033932ae61088609953033c0c08116960300a40138121023a06040678b00994f0a1c1054ca58ce219bc0454ca380be00a40138121023a03840ce4ca180c2009c0158207041609741464c218052009c6104c999932006a64fc5ef0f9532762c8853f18a22ada64dc551107d325e64b8840993317a43ee4b3789ce02d459b8b3a992f17bc4224c95824204740b6819c99271b1c4184c9189c21cd60c487351615323e2f4801a991b10743f74c8b86de322638486f6990f17b43ee4c858c56006a641c01b0bd22112640c7e518ff138459d8a2717e131f60148027031a037c08b4ae98232045c29382f915d21f2a63dc40509b931e60b786f698ef05c40ce462f8c5e0ca43684c758c7e18f40354c7380ce019432a4c7187ea0fdc5154c6f825e150a636c6330d1931ae27380b50f8212ca634c4a10841319e1e084068bb312842ec4c658bde247a631c4e7161531861548a5f94be1e4262fc311047a0c5a62ec5e913f5316e3a786cd12c93166360874f12c9315e4618011001e205a62ac53f0a8a0574228806a8e5306cc3944c4f806e1cb46274c53864215346074c5182e603b2627c46902d228a212ac2a904aa0aaa626c3ed099502be057829698970044009803a9893065c09043ef87de131a623c69f135130d63508c3494cb13f405a8b0514ca0a5a622c4e50991310e27284c9167a1aba579c2cd15e5310617b86b895a3026404e8ad10ba912ee6208099013a12ec2ec4c41813202742eb4c3f806e00cc2654c3b80ae1ee2590cacd0f7e2c842644beb97d62832609c187028e16fa5e1c09f01b1232604a8bc29087210c4644bd7859a304a246cc3b0a75062e2df85bd02c6062c2468bd6987b0c6c5d74c3b82ee150a3bac18b0e921dd261cc5c1088a16fa61bc1e9056130d635289ee98670f1423b8404986324642f889148187030c0af4745888e1d12617c9270bee24ca18fc31f03120e4a616c8ab001e004c00887ea977b0c0c4528bbc970b1a944da41678aa22e12091c6a5139502860b380a1024530ae0b4857f145130a600887ca984f0044403482b89fe2c121fdc3fb1055309604f84c898470a1434a4487890e1702610c0e30239307e2898bec983b02c4258446b88d6131a60dc74d14521d0c1e58250977b2ef460cc6c7141d305e5fb8bf098231d3451487510e5e1d0c5fb83ca977b) (ReplayFast.packedGroup 6 0x2c00480cf197a04642898807095b1abc3f98a41194e0a9a0c7c3a70276017c0ce84c3107e02bc411882d10660af4148881f00c20034005801d001220f41ac83270d0a063c26f85130a22141c4038835106e28842a887f50fe61ffc6048a7f100a1e24520873b0da20a545ff82a9072608d40c284af01b20f3c3968762831f0e9c4198327027620fc0578823105a0af40148027001a002c0048ca30232033c0c7880705521e443c98799100a1e243d287ff052a0e4c6028a2110ba16ec36886a50bba21020c7c3a710660c9c0578823105a0af4006800b00120be43e586bd05521fc43c98a230f4a2f8c00d413b80c2017c14883a70e8a0d643ce885700120034005813b10c2166c0578823031e12b4342c3a7106620b4030800d001600241ad835d0f6a0c3c5d386fa831f14340148027031e038408c44ad80120034005813b10c21e7442b859b074e20cc3a2883d064e02bc411850d105a0af44108b010d7e1ec455b84d5019e038408482a90f221e4c3cc88050f121e943ff8297072212b436886850de628c45c34685801a002c004870b0d0a006a256c3a7106620b42a384ad0ba62884383884e8f3b0024005800d198a1d163a2885700120034005813b10c21e742c886c50f61335665383968f3b0e9c419882d0e8a215c1b18cf100120034005813b10c20af466a80cf05521e643ff87dd0d2e201c67985f10f3a1fba679c4f90d5d335e131861a99ab02bc4118009001a002c09d88610a1a135a3bfc77f03c132d61108620995b09b41c54745815e208c004800d001604ec430850d0b361c0437986f704da1a5c4038cad196a042407087450bad32d628688210052009c08c84db031e28c2656c0af10460024006800b195a3294316413b82761a5c65a4ab1874e20cc416805f001a002c004835b06ba1bdc37a87b50b3a167c2ca8ab0977f017c006800b001216742cf8595177e022c3d886c90d9a1fc43da8a538442294a65ac13b196a215c383800d0016002441e86c10d7a1afc3da87f10f62165437986f70ce619d41c1808a999b0e9c419882d00be0034005800906b60d743da86f7062216545df4cb5801a002c0048cb5198b1aec41e4cb58d2e04ee0578823001a002c00488070276148c65a4cc386be33341534361857a0d8406a82a897ff0c945ff4cb599ae20d257dc819003a0a940d18afa994f09c40ea8027005607cc102882495531abc55483928b17162c1f74c4d8302046258cc2bd06ba2c625d3c267011619cc1134b55872e075413882048e7320b426183a710660af4006800b0012033c0798173055205e41ae85cb86221ed209dc739106e00340058009100e139441684c3015e208c1d38833057a0a44030805f0052009c5aa88410d3e20f41ac832714421fcc3ff8a410e7604ec08c80cf01e605cc15481790622330a09dc0af10460e9c419882d057a018402f800d001600240c0818f07260d6c1ae83630f6a215c188830f0276165437d86f704ce172c1138ba701152d56006800b0012201c006800b001233243008a6590961fbc522c02d004e32d239cc0af10460034005800909561464678883d1102156467a454b8052009c004811d024205b407940af905a152c41f80af0012003400583a710660af439c8807148a20f40598a6510b92bee626825094cb151c016802909821a9428a8cd4948b0e9c419882d057a003400580090e72201c2a5883f148a1a8441b80b509fa2d443fe876d14ca0d6c1b1838f10ae03f438080d1170e2182532c69f108220b43508837016a0e9c41982bd001a002c0048739100e2d443fa8789053206dc41287f314820a4407a82ff004e00ac67b82a6948b0034005800914ca33a2057c009001600341d38833105a0af439c8807015e2d5441b462d8fba14062f8801a81670c9c53240af8a9620fc006800b00121ce4403882d074e20cc15e881f103200b4014801d15f61ec43508559107a130419384df0a2a14043528b05106a20e442087f50fe60344402878914822a8c368862f052a02bc05982ab189a18b40d18a4497630c9c350883c95f7003400580090d421d9e35f883c8e8b11d4045454b801a002c0048739100e20b414883a701ea0bfc41982bd004e00ac27f8189160a1fcc3ff8a410e76152c153839703aa09c4662454b8012002c006854b107a33a4006800b00121ce4403874509fe2c143fa8a7f17e11d16004800b001a152c41e882d074e20cc1ae87b506c6215c1b0835f06b61ce440382bd103e206400e80630a8e1a8441b876714ca15242a7855310c20c6419187b10e5a168c1878a290a761bec2318afa8aab15ec5d8454b801a002c0048739100e13fc41683a710662c143ff873b0ffa1f6c3fa8789100a06242db82bd0522207c40c806100be0074367832701660d6414a8baf16460d6c1ae835f06c21ed418783110e8a15542a5872d026a28a46798bc08e8b062427f881f1032007439b86d10b86119c3a24739905a0e9c41982bd001a002c0048739107e1a5c41e8cff193b0c9c05a855109ee303a243c57f090d313e1d38833105a017c006800b00120d6c1ae83630f6a215c37e86f50dee168c2d585ad15632efc558808a8ecf20b406884ed074e20cc0c482bd103e007405a80fd0ed21d9c53f878914822a8c58582970552095426484cb0a9e154c601c323189d1f0607e81810ba5)) (q (ReplayFast.packedGroup 6 0x18c40f8819003a0d6c02180d3054a028c26383eb0fba31c41fb8a290ef2049437a802d004e00ac2f885eb083a212c42086870bc1049641f800d0016002440384eb10661abc3fa8789100a29fc092883d0e4e0c9c2a886bd0d020a5436884af036606c42258630824b003400580090dfe1402051c35b09d61abc3fd87df0af213144228b770bcd010e1d38833105a0af400f8839027620fc27586af0fea1e245ff87f314820d843ff873b154629fc40f8819003a0aac26484cb0af630ac2bf87710ea204943d780a3037612bc1de8a2d008506ee40f801d0b722fdc191814796460a5205dc4eb103e007414b81bb0961028e05880a280a720b41d38833003e20e409d883f001a002c004880709d60af435787f314820d8455180af1046207c40c851d106a063c1af85cb00a6000406982ab0992132c2bf83f10efe1d42029c4eb0d5e1ffc39d87fd0fb61fcc55187f50f12207c40c805318560fbc51440538956207c40c875d0176121c3c180528177061c1c780bb052d014e3ae84ab001a002c004805301762ec414b405380a60c9414b8399028e123c13a45cb85220e9c0f882fd0012003400580630f6a063c1ad813b015e208c030805f0052009c2e580cf022e17760ce816b06221a841ac45cb80120034005882d003e20e409d883f100e13ac1d38833057a1abc3f98a41196e0aaa0c7c00d001600240c78806895b06040ce816f091705ac283434f89d60c940c38aa8831f0e9c419800d001600245d8801f107220b41d38833057a04ec41f84eb069d018e41680af10460e9c41982bd001a002c004835d0636018c42e818f09be147c403834f8d5e1fcc3ff8a410e760a9c6538390831f0024006800b00c6217400f8839027620fc34d880709d60e9c148806100be0c0c1a78833063620b41ae801f107202bc41182bd0052009c3578aa90fe6060452087390231018e00f8839074e20cc09d883f00c60fe4427800d001600240c74063801a002c0048063031f1a5c6724063874e20cc41682bd06361fd43c48295003e20e41ae87f314820a9c0d1836117fe1ffc39d8aa3027620fc270881f10320034005801d0012201c1c8822d049e302c2bf84c707ee1f7200fc0af10460e9c419882d057a003400580090916137c28988070d5e1ffc39d801f10620d7418d8b190d8206042ee883c803f20b4006800b001202bc411848b0a26201c26f83a7106604ec41f818f01c212b441b82bd0d5e1fd453f8511106a0214148806100be018c0ba817702d604d43d88549095e0f44420801f06c6215c37b86fb0b961b5c1ac45cb80c2002c18782270d3e16ee3348726803f00340058009015e208c2458513100e0e9c09d818f01c212b441b84df105a20cc15e883f18120a440148027022e0bf40f886af0fea1e245ff87ff0e761ff43ed87f314821fec3d98a7f0a2220d40b084c30552007c1534063874e20cc41682bd015e208c09d818f01c212b441b800d001600242458513100e137c41f86af0fea1e245ff87ff0e761ff43ed87f314821fec3d98a7f0a2220d40b084c3052200a4013806306b605f41c1816f05520a9c42b811705fa1b140f887b10a7e151c604801f8b760c8c00f4063831e0a441d38833105a018402f831106320d642e5836310ae16b403186f68b970e9c0578823106620b415e800d001600242458513100e137c35787ff0e761fcc5208507055206042dd4063815e208c09d818f001a002c004848b010e018c28884a30dfe006c3ee8405191915ce030805f001a002c00483170622089c1ac86690dfa006c66987dc8a0f0e9c419882d057a0034005800907262c6418c85ca89170e9c05788230276063c070805f004e00a424544ad80be00a401385070917046463b84d6831f00340058009031e215c245885d0d423312245c3a7106620b40c7885706c604ec41f805f033a02bc41182bd0052009c006800b0012122c40384f50d5e1fcc52082a9019e046428888350d7620f434f8cfa8917063c42b8251801a002c0048697198906ee1918bf6831f02bc411813b031e0024006800b0b461ec412888370376213c34b876684a3017c016802900c6141c3508573098106ee1d38833027620fc4168009001a002c0c785a30f6215e402f819d015e208c15e854909ea1abc3fe87db0b7a121412888350c0e212c0dd876688170c441eac6fd06b10f2e110831684a300b401480270a220464269841a83770e9c419813b031e16ac045805f033a1bfc6528b5d0dea20c41ad831b0bb9063e0c783a70276017c0ce874506321a140dd8697109d06ee1d38833064a0c8c3508837027620fc41682bd09ea12b435684c3027620fc0578823105a0e9c41982bd0522207c0148027003a13d435787f50ff61fcc3fe87ff14fe1e243d98a410fb61cec15482a7072e033c0c28119022e144417e883503e2007c00080b1181212cc14c854f07a21d1c3bd81ba803f207c40c801d01b21d8c3b28bf70e5a1d043c0848b17ce0f3c1e5801f04a2102c0ee846907a91d160c783a70276017c0ce800d001600242ee835b189e1bdc40386ff19b5177609d80af104620b41d38833057a00a4013800d001600242ee82a9019e046426f8513100e1abc3ff873b0b75177641f800d001600243cc87ff0d2e201c35784f519d116ee1d38833105a0af41c98391015e208c0148027001a) (ReplayFast.packedGroup 6 0x3400580f70e1602ec00d4125801a002c0048bbf1a061bec2a3854d0ce619d43d88cdd011502ee006800b001202ec664880681ef014c41683a710660d8c5588856817720b41d3883306c6215c3838ab080a7028c02940af89ce2cea051c01f10520e9c419882d058a337a029c01f1052014c3cc87ff19be018e00f8829001a002c00486a90d4e1abc41b884109ea13e42fe8a65107d014e00f8829105a003400580090552033c02987a5155a010c40386a30d521abc41e883709ea139435f883f00c62182029c0530086213a029c82d0552033c00f8829074e20cc02f8029004e003400580090d461aa4353883d106e2104029883f180a154427a87f514fe201431780a310c2135c2bc8c770e6e32ea051c01f074e20cc416881f003a0344069814116d212c41e9875f0171014e00f88290d5220dc004800b001a1a8c41e882d05520a9c1d3883319aa033c0148027001a002c0048181197a046435787e50fea034407b8a7f10c2014c031cab70f61014e2a684b08087007c34e8828803f0e9c419882d0086215c1b1805300c6007c40a873b03ad007e02980af1046009c014882d003e20e41d38833057a010c42b836300c60aa4067811903020d842a5813b107e160440f8819001a002c00e80090dd61aec12b81d7107a1e943d386a10f162b3455687db106e0fe4270884f16d616fc17c8a290f9606d45fb406380a6018c00f8839027620fc02188570b020e9c419882d06c602bc411805f0052009c006800b00121e5c3c986bb0ea61e9441e86a1106e138426480cf01460462029c01f107204ec41f804310ae16041d38833105a0d8c0578823057a207c40c8029004e007426f805301760fe4427851f0a4e20dc41a81250f221e5c3c98a7f0f121d4c3ed87a510260504264858b17ce08b437580cf01aa1cb408b8a290302094a092c82d027602bc41183a71066014c021885700c60d8c15e805f0052009c15480cf022e06040ce816b024a205439d8506824b0e9c09d805f00a600a40578823004e20b400f883910660af4021885706c60aa40678117033a05ac0c080d3054e0d8441f80bb07f2213c293883509be018c2c0881f10320034005801d00121b1c37587b504ae0c4428383190f4a1e2c56682950b16131c0d183ec8177018c1d38833105a010c42b8363027602bc41182bd00be00a401387f30ffe290439d82a9019e045c051c18109160672031c0a302de02bc4118027005205e403140a3874e04ec00f80af1046017c01480270012067407980638232045c029c06300a620d2031c4df003e20e409d883f0086215c2c083a7106620b41b180af10460af4006800b0012149c40386af0fe629ec5208aa30fba1bac15385e5098d014e1d38833105a010c42b8363003e04ec057882308122b9c41282f9031e14a2021c01f027602bc4118291074e00a4013800d0016002403187b50086014c051838301e62ba2051c3a7052204ec004800d0016018c3da804300a602bc4118029004e028c08c86b5022d028e05180850012003400580630f6a007c1d38291114205cc37b85730df5028e05187970ea60e9c148813b0012003400580630f6a010c029801f107202bc4118029004e03cc08c811709be149c35b88350dee15e467640a3874e0a4409d8009001a002c03187b50086014c01480af1046009c57480430012007c41c8291074e018402f80f3114205e439c83d50ded014e030805f033a05bc0b5840b18f1010e004800d0016018c3da882d003e20e409d883f015e208c1d38833057a0a44030805f0052009c40384eb0d5e1fcc3ff8a410e76014c0eb835b0086217405185dd0231028e0298009001a002c021885d11020e9c419813b107e201c416801f107213ac15e86af0fe62904148806100be1ce4370835880870024006800b00c60e9c419813b107e201c416801f107213ac15e86af0fe629043ff873b00a6075c0928aa30fea1e2453f881f103200745ff80a3055613242658043185602ec0dd80b1095e2bec1e78c030529028e00f88390012003400580630f6a0e9c419813b107e201c41684eb057a1abc3f98a410ffe1cec02981d706b604941b087fd0fb62a8c3fa8789015e208c40f881900be00a4013801d019e0a9408c80a3030206740b58b6b0b7e0c445148319028e2fda0ebc82d027602bc41183a710660af402f8029004e0aa406784ad0231049641680af10460e9c41982bd0052009c1af824f04aa0e5c0678c4c80a720b400f8839027620fc006800b0012201c27583a710660af435787fd0fb61fcc5518a41015e208c1488053106e04940f882fd0732075c1af81d9054d075e1d38833105a0af400f8839027620fc27586af0fea1e240da8bff0fe629041b087fd0fb629fc40f8819003a28a46058bf70e5a075c0a182a70556028c2de439989d600a4013857f16d632a462241b5864606d2092c01f027620b441c883f001a002c004880709d60e9c41982bd0d5e1fcc5208cc3074e20cc41682bd003e20e409d883f001a002c004880709d61abc3fa878900a620dc5ff87f314820d843ff873b024a0aa415380d3045a330427586af0fe62a8c40f8819003a302c2bf84c718e20fcc59381e0845b0c8c14a81b3845a0e42092c01f0276014c2948409074e20cc41682bd107220fc006800b0012201c27586af106e1fcc52083611546)))) (q (q (ReplayFast.packedGroup 6 0x2dc41da8717193100b600e837516960e640bd82b2804f002453f8029079e0074013850901de2af4649402780521c64006800900161f9435187eb079e00ac00e802705160acc06786a1106e02d432e87c0804f0074129801d005a009c00482b3056203bc26985990836022c2e2825d077104ee1e78029003a31f41cc813b06510e6600e837516961c0c15886f504d60e62194c83f0052007442b83290566033c071865110710f561358cd6879f20d40318841001a002c0048c86874f018c64b432b890a09c43484251890a10720ecc271072106ee2f5880680bf062407e40298012002c00681b5001a002c0048ce7005220fc0058009001a017c38d81ba80bf00ac419832b106e00a441f800b0012003434e87eb064e018c4208c6b0d7100a60058009001a1a743f5801d00c621041958837106600a401385b704a2215c1d3882300a6017c29381d9107220d408b83d101be1a5c41e83270aa22da43df88091a061b0442587b50e0a329438843a780160024006869d0fd60cac41b883300563274673438f911a1bda02fc05f0052009c64a432b8d360034004800b03690b4637f86f683b3007402f810b033a05bc159402b801a002c004802b03af217434d81b5836a201a0ddc1470fb9014e195801c80570aec0318841001a002c00481bb109e1a743f5802b0fca0b4416688251906216a015c1d710ae014c3e281bb109e00740ec825300550cae2898c208653215c145c01d04a70da4649402b8016002400682bb0d3a1fac00e805f0052009c41982cb104a0e3c01541d98016002400682bb003a0acc06780e31072094c3ee41d780a61f140058009001a0aec0dd884f0d3a1fac0eb883305960b34412882303b2007402f8029004e0e1c01582af022e0cac08e402b804e00ac10341d780a61f1415d81bb109e00741ba87090566033c14580e303ae20e2145c01d06ea002c004800d0d3a1fac3f282d103b22092029c00b0012003415d81bb109e1a743f5801d0652215c029885b06ea1c24159828b0fca0b4441283a702f61bda145c01d0576002c006800900a6216c63e83a700c3007463e837505661c2403086b902161bd41dc8ca505150e9e00e82bb00160034004805310b60dd4158870903ce1bdc37a83998902022a029ca7f0016002400682bb0d3a1fac031884105960b34412882300a61ae45b386970a4a20d441e883f07a21544257438f855e045c08e816f065714940ce43298376094442742a5886e19ac30c4253805a009c006800b00121944265883f07d60fc43f78521083d076615d801d0566033c0ec883903ae014e382805283b3007415d82b103ce0acc0058009001a1a743f580e301d61f9404582cd0b56322442d41d7899215e437b4147828e006a0dac063036a21020ddc063196506d62f587dc828f018c668413b8a46109a092c53b01ef120430c40bb8ce6169c37d4063801a002c0048699100e18b4016802b00c61782051c37f0df5018e004800b001a1a7c41e86331091014e3848ca080871c341ba86f4803f068c14a401d803e20a409d800d00160024021880700c620b402984df0146007c41483a71066009c01586af0fe61ffc520873b003a0e441c9827101ee1fbc0a38839036a049410581d505e202ea0dac00d001600240218cfd100d051e02983a71066003400580090a2214243f28189107d0496013802b040900761d388330012002c006801f10521a8c41e832906561aa441b882d0086201c02984df01461abc3f98a410fea29fc031881f1032007409284b1095e0aa415383cd07a6027c3a38cc10e5d0496004800b001a007c41486a3107a1aa441b8043100e154441f8c810012002c0068147109620b4021880700a6137c051802d004e142429184a110721f940688b31167903de004800b001a010c300880680c7003400580090086201c00f88290d4e210403185fd0035018e00f882900c60c64354883700120034005882d074e20cc1ae87b506c6215c1ad830f071e010c403805309be1a8c41e8a210ffa1f6c03080f7107e15442df85790df619c4334822681ef018c18c83a7106620b41b188570e163332031c00d0016002400f88290d4620f45e0812510960e9c419882d06c6215c1ad801f105219a437a86fb0e1604ec004800d0016007c41480f7107e0e9c419882d06c6215c092884b0cd2003400580090086201c02984df003e20a41ae87b50d4620f451087f5100a0d6c2a886d100c61afc31183110f6214e430c4125801a002c0048043100e0e9c419882d00a6137c00f882906ba1ed4351883d14421fd4402836310ae0d6c35486a7106e21045e081251936340a0c7c1811625051e006800b0012007c414869d19c2201a09dc6a7108103de354885c81771f9406882ac80c70c64006800b00121b4468186bd0d7e188c42587f10f6219a437d85a90b4e022c52982210a721872029c0bb107e0024006800b105a0e9c419805306c6215c1ad80a3003e20a4351869d0d521a9c41e8807106e2104031855109ea1fd43fe88050fb603dc09d86fb0cd22f0209dc00d0016002400f88290d3a201c05d883f0d5220dc351883d0aa20e9c419882d00a60d8c42b805f0052009c2bc8c770e6e208c35f81190f62168c45040f78012002c006883d107e0d6c419801b0e4e340c37b838f164902ee1d38833105a014c1b188570012) (q (ReplayFast.packedGroup 6 0x14c55d40598022106a029c07d00f201ec02988c304ea231c1978c2d00b61a7c34c86a511b6235c45c80590aa20b3c27a8623011a06bc35787f514fe025a02dc275118e062c459809b11b6016c407409b80b2188c04e809b119617c446986950e1a2d1204bc5e1079212ba02dc09d0136016c04b44b78aa22da2197c2751681062e34c88d681330af414a40978e2e1a52046c2cf064e2a5a02ec37f0561016e13a88c70c46191446d805984ea231c02988c3011a01ec03c8059103a01f402e86cf0c8622e42bb85510d321a9c46b8097185a13d435d88df01321f64404808b0d821afc36888b311621af43d68319065a0cbc1b78651180a2a144678311061e1c343f980b500b6234c55184390a7615e42d1818b1629026602988c304ea231c34c88d709ea2e6204bc2bb00fa01ec03c8c2d0c8622e402988c30aa2027404c809711ae13d416a88a7096e191c40487bf159a2bdc45a8511117612c45b480ad0792045c59a841c8c8f0b3c45980531186190c45c85510d821b4445883191621190e13a86a5118d07360d481cc8c5b038c55f45b58446186a2c7c1e50561146e00a80ca85e30bc428e80c9172d0d261b786f484eb09d446586970dd109d659688d30692237c58387050692237c2ed809d01361a4c3348aea845f08bc13a446d859a327202dc07900b2016c00a82230271016e03d805b0f5604dc1124349960e1aec34b88da80a7014c45c846d0b1e22d41a488d70e36146c32e434980a622e42c788b50a2a0d2404c809d0ba2190c03e80790c5a2a042da4643813a014c45c858f116a145404b842308da1c2c46980531172163c45a83e116c1163e02988b915ee1cf225dc327052d11b602988b90976145c3e188d68693014c45c85590691014e029846d11bd12de04c809700b2048408f80a5019505a616282ac80a72cfc02984bb0a4a2c0c46b405388da237c0b488a70c86139c029858f11ae2d4425b86ae8b1f11b446f81690976190c45384e70e26236c04e809914de14842ea88b50af21a142c787c515fd163e2738a7f16162be2029c169013a02642c785790baa29bc38988db02d211b446f858f0af2027404c85d50692191c4568643114e139c3f98aa30a6229042db88d70592014a2c7c7f3154611b446f81690c86229c273871311b62cec456858f0c8f1bdc1bf86b68b1f11b446f871311b601ec03c807d0b2a1afc3d6446d8e262d32235c2c3016a0c9c52f873e84ab11b423541698e2605a446d405390b2023402941698d762cfc46f405381a22cec12a8a5500a605a43ab858e8c8722ec32188d70c8e1a64463464795ea191a321cb09114e1c4c46d807b00f201f439486430d76237c38788b30d4e02cc61646438e26236c3218b448e53229c16a86a711551c4e39787130e52235a39fc36314a91ce621c853a8e5f1cbc40888d68e5f12ec29088b5165e22d43d48aee8e531c54407462d813a02642e885910c5a22ea118c23107211ba62f588d68dc304dc18a46d786420a5a35bc6c111611a1e61d84908d0b01ec03c807d0aa2153446185950f59197e09b85428cbb2c3446946518136026458746478a1612ea321c8bb0b362b42318c3670cbe1baa316c8cb0986027404b807d0bee22d42eec42118ce108a1eec63d07ba186423f83c68b970a1c347458f8dd2163a225c6bd100a29fc2a884af183a02dc22586d08b33088c30f458b86760cf403545738c22091452b814e8ad70cdc097815e8a5714ac024841c8a97117c0ae806a8a53128428a85ce8a3f0de437b450786ee1bd227dc8ad0022003c0098852898b1c5c256c2870d29123e4c4897116c6255a225c23500c6112c02b87e70c6111a627080b708d22b24258448b914e0044009800f0fc9121e15e82a688d3061c2a985be877b0ef4263400980123152227c0091895109e0048c74883700245fd440b80122ee21f9c009178d0206004808087df002454f43ed80122eda1eac00910e901fe004807e8077002401d40838012020a01ec00900790f3e0048b7e807f002401f43a78012191a0a7c009029d0e660048b8a871f00242b5434b80122ad2194c00906950a2e0048a4880d70024035425380122932080c0090c8501160048a4e805302d40c480290202305c39f804483af1f442f687ee8377147408c41b5889e10ea0c7c23b0449051e0ab819a8277180c3e8408b864e1b42031c3d3079a1ca2029c4cb08d21322013c4c9031e03f200ec375001b0b8c15b400b81a203f2004c06310820034005800900a6201c013808b09fa208c00e84df09ca218461082e919f9014e045802709be0074006800b0012014c41f83a7104a0bac3ee813b0fde29140a34053803a0034005800909ee1384411886105da014a09dc4df003a0034005800909f6138c655882281170034005800903ad009e013884480c31bfc37a402d82e603ba014c32303720a6a013c063108200340058009003a009c01482eb037500a60318841001a002c0048c9e804f00a4006800b00120f3c0138857005a06d4384801d06ea0acc00480610d72143c1c7402d80c6210400680090016320c014402b87aa07aa013c6bb005200340058009107a00b40138831177a018c420800d001600246414027801a002c00480290d2e201c0318841005600b442b86af0fe62a8c09d87fd0eda1fd400e8369157a206c19c8173004e) (ReplayFast.packedGroup 6 0x1f0635d893a8f571aec49e479d80a612842908d010b9e0bdc17a8049084610841e08af08e7b1af449a46ed924e17b449946b38fca24c233bc451087919462708b388c571a6434e862a8c8f1a7449b86990c571f0c498461392da259c2f48968849b093448142cb857a0b2c481440f82f20e22146c5450a76054409c41b78d361a6434b869d09aa135c1f281b70f021e5c3ce847718660f14211828d0df605e402d86470952099412f861301ba011c1e781ad03a601a4122840f0879184e02984d5078a11dc26b83e50d661a6c34c86970d3a1f040248097002a080c29f81d108a2112e0328576851b014c34b86990d36135426b83e5036e1e043cb879d1866108c02083c508ee1acc38480cf098601e434e86ed0c26021407580e102e619ec024853f0862185c2a38577062e0194146844b0d321b044b6862b12cd112e22588090d82248c045895a88971dac531844b124a24a449088e309ee062416180fe8897112c32886c112b519463c9878b064e0af45bc80988c2712a433a8267087a019c034845106b214fc187843f815204e21f2c0530dee194437941b780f2135434c86970d3a1c2421f81b70cee11fc1f2443f89ae135423b83c5087e10ec033806908a60d6420786ed0c2e0c3c44a441b924a2484471892305860d7418f440f8df6186c0bc826509510f9626b80790d32189c20d84a901c21a6c1f2862b081e26ba0dbc0790f3a135c34c8697036e193c1f2841b0c2612a439e87aa901f17b42f4899a8fcf24dc49985f3124d184e26b817902e61bec309831711291f9649b87c38bd224ca254c053001e113a20dc6750df6099431043e58d320f920dbc0790f3a1a640db83e58d7e272a0dbc3e50d3a01e4384879d0d36059c20988090d321eac20083ff094e0f9c21181b70fd5104e35f892d011625ea0dbc69d00f21c243d5878b081e2fb402387c3126626044a78915064e06dc04c440f80f21c2434e880e87cb1a6c03c879d0d2e106c26b87090d321a74033806906b20f9425483ff081e104c0bc81730fc9104e02980670d3a1a5c384806906b21a6c26b86b3033a104c3e080a90fce003a407c80f0bd224cc4ed898108da23da407c93713be261423688f88fd72dbc4d547e780f21f9c1c088948fcf01e43f2c31111291f0e2f785e91231059e0b389a70a9a27223e0c053089e0f3c3e080ec882703740658120881f103c20984608f83191c61b44a989522b1c23043e58e7a11c420183e508c11e7602984d70e121a6c34c86970d3a1e043cb85450a7605cc0548151175a04e43d9842308020ffc3ce844e8f671a643d7c7ab13ce27ac2f989948f571eac4fa85ed13351eae2f487a78bfe265a03cc6990d2e27bc4fc80790e0a1c4a3cec0390702087418747978f2e151429d815108ae15da3cbc46f089a129a3c0c3530a8a14ec0a8845b0aed1cd627b87348ebf079c158405f816a0b3402f4757833a067c0a9804702391ca60298221029d03f60ac835880f31a5c39489f90eea01e437a86f7090219a43388a010dd216a43d440798d2e278c34c89ef0d3a24ec34d89b30d5a1e7403c87570f0203f44c4836f06ee1e5a07ec78106b60e3418d897107021ba433786f30af216ac2d38479138a275407e854911fa1b244328a01133e21b45b3828917411d5e34b875714021e9c379826d0cde1ba41c1875e8f4f05f43d386e90b4e1ea636489d48f4f2d743afc6cb12e11d5e35686990d2e27bc4f1879d00f21a7449d869b1366288c0be875f0dd22d741bb875713111d7e2bc869d0d2e24ec34d89b30d3227bc3bf85a7138a27542a488650ebd1d5e4b88a2302fa15e4334838d07120224132861b0bde24745ad8b650eae27142d1878e8f3b1a5c1c3838506fe1e5e37489710cde1bcc2d3878f8d9a27523c1c3850ef11e061bc838313120c6c4b8477f8b561dee33986f28ef319d437a47758d321a5c3b3c9ef0e2627e23afc99f0eaf06a447e8b670d6d1d46136867a8e7b16ac397c40109a903f615e84e101a202d40c48a550f1e03f2394c69713f21a644f787070e521cbc379826d0e7a1ba433787128e8b148420c402781a202d427382bf14aa1e443cb8a7f0eda1d4c2588547004d1cf6383872f06b61a5c32e89c50d3a24ec34d89b30d3227bc3568379070e05bc1c1898900f225c415e831b0e7a312447e474194be295239ec5250bae1cf439fc5ed133d1cf625087128e5f1a5c2ce817d0b2a1ba44ea83810d9a25c2394c6970e0e27e434c89ef0dea1bdc2ce859f0dd219c4389c5e9140d1ba602980110026003c41e46b78bde2472342c4070cf3107c210845507cd1976383865d170d19de31186190c4d1976029850b0b36135c37984d50ca305e4518464780a60e1c1c2805b0022004c00783cf089e1ad415a4643808e082a2b8c047041115b613580588897112c26b80eb01c224844a58945128211b4472444b928e268c49589b912f20acc06f846d11dd016602980588527014c2d68bcb0022003c27d803d00760ae2031c29300c510a633b80890cf1106e2b680670ae1018e010844a8047008c03143dd806e31c2197c4e7164109d621483dc81670b6405941a9857e2cda0c7c0910ee9062e2408bb4813b0b8c663409b8352063a04bc0a918a101f60298011001e004c3ee407b80a60044007801310b500b6054802c80f3255c34b895480b7))) (q (q (ReplayFast.packedGroup 6 0x25aa0a6c9730d96280a053c0a702992c965c089710d962802591cae914152c864f889a10bda27ea58cc99909f226b258acbdb13e12c4e0de8248961b17cc4ce46278c4e2c344f74b11843a06b2587c38107060042586ca010c4a281a585c5ef12152c0e5778b02961322943638970960f09b4132861a96072bfc5074b01953e26d20a6c14d0271054e4f785fd140d047e08e811f02a6032a46fc37511bd2bfe35d86c314012bee4f786b713f12be650789c50b02278a56bcad713752bde62e89f095eb27944da84e1138d2bae57589c695df1aec35e8a0295d7279425b89b495d31af44ff4ae7938616044f04a13942627b256bc58113b12b46097815906292b2664787d0958f01ac21883ec9577186c31b83991573162c3f24ab582f205cc18b4ab184d20e2a554c173015203ca54fc4f509ca27942c889c69233004448c4a87950e0a5a540c66b0cda12a2537c3d7083a11341e34a65810a021c33d4a5f89422b5a52bc1c50541293e05a88e4949b1c3437a4a4981c6143426d8b870de60e1c45c40618ce20182522c1e70571080613d8200946310e430c4985864e0e4a4a5c7fd0fb617024a0c369062124c619486e29233003c0098802922712040be826d0021240e25482b4844b10e411248618026003c0088860868f0d1c0cd42df85be1d7a46fc7270de5236e336827d0d2106e663f80d116b206a42a885530a9e017c0dc833091af2d7437a866f09510d161a3834500d5234e29f853b025e10c403548cf87222ae414a48cb85da0bac02448c78a0a13521a0c3411711230e46188e9058a2392461c2d905922502446c6cb0d92258a10fc21f00210cde19b833500d50d0e1a1834100d508de1bf805d0df60ae4174888c846308dc11841b3846606ca45dc531112900960128bef122500962f580248a9727bc301891c80a7014c2a5400980a60022227c053089d109e02984268817014c20543f380a60fca1f6c05307d900460298010801f014c007401380a6004a1d3c053074d053e029814e8733014c1cc438f80a60e3a1a5c05306950ca602983288517014c145404980a60122025c053009522e60298a3080d7014c035425380a6094a080c053020101160298044916b22cc4f7869713d922ce34f8699141522c6029830f0622086c097806a915b0ba45a948ab80a615942b0806a914f090c0e848a18e162e1a440c0530026309a400c0530b4e16a4400487d8dea15b415c45d38be227ea252c5d30bae115c252458b80a6162a343c5bd18261a1a43ac0530202186a42dc4d509ba1444076454180a60d0c1a0830900d60a2c218854090b3014c0098c2890af1a9c50a484f88f6212e2a28a750a7621260a8843e908b137c3574841929e25542f88952907f05f45c644e989d22bf241cc5610a8520de1b186ea8f7b16043de4835906a283c35f89d6906b1aec36289d49067274c3628a0c844b187c30c8267044920c62f48966905b014c008800f00261ed2414c5f1139920961ae87f7858a1fda411c265044920864b686cd13a1206617a8d00902b006421a8226887f05cc21f481182f205d440884dc8a5705f42954811986615123f2c12f06291f0e02986dd0516086c30d47c18d3e1cf62f589308c570a1c5b6452b82ea14fa020c18b1272010449e89330bd624c434f87c08083010429585a7125a18ac378c6c9126918ae020852b08f21bc430c85a7125a062c35f893b0d3e18d450a452b80821bc40be818b127230b4132852b126a186c31589310c66287a295c04102fa30b41c086cb124501060c5893900821a7c295893081ff24cc0c585f1127101060c58939143e24ec02086690e79010649d804107061f92020c93b01fe010461640ff87021f92020c6f30e1a2494385893b06b6062c49c80890f8624841c48041185e014c23b83eb125e062c49c840107fa24cc43e892b0bd617e4510893112021fd43f986a514fe2a8c494855116d2131c1e4857b125a15140978137074e020c0e085e08083062c49c86f30e1a248450b89250e1624bc49985eb0bee17e4498892712021a9424b892909ea154460287f50fe61ff43ff8a7f14821db439d881109aa137428880cf05fe238c156818901fe07541cb804104e20822408c929125e062c4958b690792106420e80470a591f0e1bf87e48f5719bc379464786f20ddc616462b831624e4295c5eb126511f60bc80aa83171a7434b893b103224d40c5862b126e288c3d544138bba014c0ff8048865f0be45cb418b8d3a062c34b893b103224d4315832f126d0e760bd817d05650cbe33487aa83171a7434b893b0f561a7440c89350d2e24ec32387050dea05f441089271046188c31c8637102224ac0c5832f185a2d743f2432f8d3a1f0c497869712761a6c49484e10e0a20542bc80890b4e2e8420982891012202c5b387db11c60cbc2df418b80a605f438287c30d3a206449a869b0d320dbc1bb8c2d08fa11cc5d0818b073a0a1c00c86b907ce149c295482382fa1a7440c89350c32186c23c82651859208634e89330d3217b449848118d3a1a5c49d85a31021207e2878c328ddb1bb4498481d81ce04cc055481b8a16135240cc69d0d2e1af449d48158d3a1a5c49d869b125215443e1892e8ae7014c21c8431025e04dc035857301011f0e34e869712761f0c49e859510231afc49647e58d82248a3e1c69d0d2e) (ReplayFast.packedGroup 6 0x1d4437b4d2b92ca256c49f89611a56239a5a0c0871681336e23f847b078e020a5d2c70f0a3d171e2e38ab6951719cc5d2484f88fe213a054c0a915161514228853e844b112c21c873919b60892436c43710d9237e46f86fa86ab094c11e8354990b003c0088c850fa129462188a509a830ddc1bc86e89a7f26cc4e28c63127534f633883770df134ee1c18cbd00fd321e22885448a6b14d462f4a31900219c41c08a311952321a66ac4371a6a335451e4d17886e345a69cc635160d34de37f8d289a6b0e641524d33936613944e248d78d7a271243ec37f11ae21f2698c01100261f42654c535195134be4c489e312ae271469588fc9a5b0e1437a4d2b8312002a42cc1950ba90fce1c083f3010104ee007813b10b1349600780131a4934a633486f2991b10e46464d259a4a20f267dccfb133d349e2d186f2987730ec4e24d258d821ed2691c383161e004c007885c863f26e44e28961063e25e2690c0dd00751fe60588022808b04042b480450ff1347e09b80829a3b160441b47f9825e1fe43f24d1b93020b3c4994d19838a01aa68bc86d19811f3e4ed84eb1379155e44c858f165908060f1820080af015c3e785569a2b0b041544d13844606b2688c8e70d8223f2687ccad10f134362ad849b0b9d307619c836b183a0c42685c63719ed31be3c4809897fb05f45fe49318fca04bc185c2650621084e109830e827318d415289310dc6150c246830b18260d3409c49318c6a10c44984c578026315a5e6c3990cda2f322e1c33706d60eda04ac3430dc5024604a80910b8528c61f98a31100e18e41cc8439115631ba684c3371161341e041843c97970a945e58010844b00641124bcb8cda2f2a682c6c112c933fe21c886c99fb1b044b44cfb8d82257267bc4310b3133d6218815b00d5205e42e8551102d11f665e847d001d33ce21c82a51966327a678c12f0a892ae655c806a94630fcc518880699db04dc65e8aa1062e1694110800e8307015c39687b9145212440c14cc19156234a230c43919810f7e31b8431093a0f7c2b0846081270244049839698432ef44b348c1801e216245bcc21116e13d44604ce9843601aa11dc28b11a5073611d81cc99cf0ce43714ce58a4605ae0b5814b82960662294c5590a5133860748cdf87fe00fa66ec5970a7d336e2a28151084d335e06d803a99ab05442a24cd3866e250211fc335047e0c3a668c8ab0a7d333621e865e994f329c51d4ccb8b4e1eaa664c99f07e22712663c37d06f60042662c31704de04d40084cc38b32088c0d684370c3609ac33e4ca3826e328c5344cc187fe0f1a65ec13714d2317c188854511562e2c0ae84510aed32de62f8cb699770cd40d58c80996f00241884a37946e020a440c00f11012e0e5838b829717156c5c54cb3960e32ae336872898f7004c2548c7a9953317c4554ca78866020a652c4330025112e034844a99471514228858b06220c5413282269943090c1ac42178a8a04dc10b8213007e100c64fc013026a151264ec03f0076136a64dc23d0c3d326619b83129927324c5034c978b42169400944d98a0a136264ac5930b2e004a649c99f0bfe27ba180c30105652c6658c8998989b0cd41098c4c991f079c1374b1993e626fc58c8afc991b12340928c13002532263828b5c87df0f3c1f7430b8a860c2c30f4c878b5204dc5298b6c9907078c1374c81842e06b263ec98106c6253a63cc223062d07a600881e9162131de35e89f296232c440084c758cd22b1a5a4c0891691184e363861296bf304c0928b5e982f26ac60b89f898e31c1c6654c6b8b2214ea62ec05909520ada62ac97112ca15444af4ae795ce28325b0cb61141931463638c4f8d7625c2092c4370249313613b8248801b00ec01e800c81ef10dc07b4c4b927a0b3c4c547dd8fba196c00d4c49937a2cec47b44fd89fa270c4d884e711f513f627e89a309e623b261dc6c112c130be5f7806a985719a437c4c2992862bf44a74c2783d20ae2610c8bf118130761d983b705e62dc2052c0a50075305e2a889da8fd71fac4d44c138c32099c30f4c038d8e25a2564c00f00fa00445644bff801e01f400885eb0fa12c764d9893b163a23f20dec1bd03592fee360896c97df19d410a861a97cf27bc598c5eb13f1113e22781e705620ae41748b3097c725342f4895297b709ec1d94bcb843e186a099c129026601ac10c807e978f27144fc8afd133d2ee615982b1007607a4254444f801e113c02c82b88273003c09c4af18ab22bc220dc41b125d231e2c9848289b3231c5dc84d8977f086c30f4bb98b4212a25dac5a3176a22e43794bb7938a24ec4ab8b9b11f92ed62d184d497632c1c10d861b0c3e10dc33e4ba782f212a25ccc6c112dd2dbe00b843916dd2e364f289b5127a262c39a88fe9717157c0354b89931e26f42f989c096ff09b4379439f873e0e842eb44fd89fa13944774b79936627144ab893b004e23f25bbc9e309d627125b7c54502a205d409c4af795ee28225b6c00f08f2197a5b5c96f16d31b045054b61934217dc4fd4b5389ba13542898096969b27e45058b458be2281a59bc4d7166e13525a0c08907112cfe4ac82c112792ce62d08013001e0f3a59bc0e9166b100c01f4b31815203ba597c00f00352cb664c87d0943b28744aa82bd130d287650b8a1c964f27c44d085ff141105360a686c70d86)) (q (ReplayFast.packedGroup 6 0x34d409785430a8e1aec4f189f9136622d46ac85ed133e355c35b4b8d8af227ec4da89c713ca27c4507855110ca2e344d08d5718c933c635d89c496931a5c4ae81770d5a1de41978b02889f1a5c581432f886e33c469a417792ba1a5c3568779065e16cc5a4883f02ee05ec0be8bad062e317c2a1835900ce05640558d98865f1a5c4ae86ad0ef236741978d9f1b3a27ec48c89f106f632dc2278c64865f1ab43bc86971b3a25741978d9f8f1a2c0c57accb30c720e644698bad12611e3635d86e8865f1a5c4ae818b0d5a1de44da89e512322bd44c58a0f12b2154419382bd181e1e340568b15033a0cbc590419d833a05544984d9d810a04d429f854508a22eb42258577062a056c23e8d999b3210f400c82269b3310e4111807e92bb062c34b86ad0ef232243828079199636642bc85a9001e01f44af80130022218401c895d16f61f4440b88651922149c33c4d998e0a322437b8a23161e0e0c007801317811de63bc86871b3225ba6cdc20b040e09740f74d9992721a8c5b447798d0e062a323c5a70b521c2432387791859008623280209af319d4386827f0c661a3a343c83112de1b0445986869a7329045518361090e131c0ee83dc8d0f20c44b786871af21b045058a1510021b2c4ff8c519a72018260cc2f50d7120c634388310b2a30644b9869718a1306634b8c188bb314842ec4c198d0e30644184d979652365a60cc5951831365e29084a11032012602485dc8b9b0bd42e688189b2709f43474ba18e3a0bd41438ba10b6605f43954b658d262d943474d8d801e004c00886990fa1257603d8c57091611b43744831906225a4360869713f120c6343895d1b1a20c46c986971831364e2d485a71b2620b438483770dea19d434b8b249b2b1b044f14d938d8201e26c8c3770ef1363634b8d8d12e222942d385a91b0e20b26c6c6971b1a30626c7c2f70a4e34026c6c6970b4e16a46c386c10dd1362e63188fe98331b0460c4d8991fe2cec4ac4d8786ee361a4afc00f0026257a6c3c7050ce21bd26abc527008e2f242d9817b02e22a22648c00f002600443f748e5859a23924afc01110b92576343895d12be1a5c4b84c4f8c662c1a4afc68712ba257c34b8c1892bf1a1c03c895d92ba1b04418c6991061257636786c112c2257c4ad8c55189e25942bc8c9111ce1c144ae869912cd2576432895d16ce355a6c1c281038e190a5cec52309422e72343cc410d0e25ba560c49d1581335605b855309611a1e3608a0b0d0e2ce63408d7e8d0f1b045058d83140906e627081b88043008434348bf8b4a2ce2014c2cd0051060e45f818283730afc0dc4687917e1a1a60ec01317fd173639085cc88fb04dc23e4c01859a3002434c2bd10d12b2613d8c1c8f3b004c56445738c2a15ca32ec71d0f3906de32e81b6852716ac14944698aa611a2642c0131909212e2d38cd480bf13dc02f46518a9219423dec5a3109513b627687bc869f0b3c1a74bcd80ca2f3209cc7170271138e2718afc87e719d41f94ba58b3e2e926c2c38100c12db65b68a6896df2dbc39c4a498b3629223a2c4a10e8923a61c688e887cb16441f24d3d8e1a34f250ec595028920561488a1c8883022440a43bf88820efa0dac3c30369014e12380529b071b2c36389ff1a6e2832321c2f30c8536062c181850b7d35fe34f8a148ccb2d144fc436586ca19943754d7d8bd625fa6bdc9fb0bd627c26bcc6c7141935de4b4896f0bd61a7c4b34c078bd6301a6bac9f30bd61a7c4f44c47935617ac623408d80c602326b9c6c1131135c631982a49adf11b418d8ac31415310634b8c40903f135c40f84dc989331244a74ce18a1e135c67084d49abb35744f84d6d8bd223d26b4cc3d0f422e6a4bac98112ea25fa620c6991ad12c7637986f7199619c44084a5f8ada082202bcb1d0892015a3a0c0b5057e1d02197c527065d14f62928a5e829717540a5853c94bf0be435c48e991d20b0c47144238e36128452f86b888271c6c29086b90846104a1f2c50b09ae206c38383e496531c7c2928c40901f14844074af185862ca2576caed1381297e21185d70b9e055c0b6819888471c6c2508a5f0b9e0454211842107822bc2209c71b0942175c2e7815717160664043808508261a5434986390cfd173614382090416069c45381d1077609142e64d6b8d7627c2474c2bd057e23a26b4cd6b0ece33f46b58d689023143c4088c7a9ad72c245118b249ad31b0441847978a4e011c3c087970845359e39f89ee92eb17b44ba4d65941e352e4c588ff08da24f2584cb091a95356e6b2895e9ab3271457c8989192223f2610cd5b177a3562571cc2115c6356a6b2c6c11365358e4b486c113f1313e62789729ac30a1c6afcd5f1ac215da6afc45f1abd35860ae81570775357e22b86949abb2684302891e9ab72ef44b44d5992ce355e2f789049aab27642f789109aa70d6c5cd486990d2121a6a8c4a9001e047a6a7c00f0fa1353629f853b18662d4a69fcd3f11f9195e22f86568f1b26d44e3878d11fd184e3098d4b941e35263608972965f00445974d31801e34c2418c83112d9351e0d3803c98d731ac26b4b0b961626a2635c4d5186621220ebc07d0022003c00981d698c329e444045c798d6171c424c53b109215123fcc0b70ff102c606980b118c1351652888789a871b2c48b4751828a1574380853b08f6) (ReplayFast.packedGroup 6 0x34287872f1a02135c3cb8097196e0db41b5879c8fb324ec4ab88fd0d670afc5ac466399261aec593458f8f5e1c746b044d199da04dc1b6836b154231ea256c577025e151440f843900750036054836900560b9c55e80eb11320ac45f08699001a16842698c5d17720974131830f062e0cdc29c8b71078e0ee41eb871d0f5d003600680a906d21a64173802b157a03ac572850f19c21cbc61b8010801b00ac05482e7157a03ac1b4889905621344486858f00b2003421984030a8a14ec09786970aee115c22d845f090621c4214871d095902a605486971611191e13e830b83ce0822130c30b062907c621c8c970cda32d2054c0a90d2e1a6458a819d8d762bea0c1c37b1955048634a868d04c20a22054c1b90056191c34e8183136a27940ce869706ca283c0548d4b0b421694090419d830627944da802b0372191c34e86970cc635920c1c183089d0486287869d05f2011c6a8827d033a15c4544812104c6037456880ca81531a5c287869d01521cbc26a84d705f236741ff80dd09520f3c13e81e30ae1060e01581b90c8e143c34e84090d3207c434b818b06ca198c53186b30b4a2e4c35d88fd1312255c0c1836304462f2c600839906321f92359caf50e5e135c6ce84a88cc71a5c287869d05f2011c3318af50e5e36746a84663808e16842d28d51195609f402d857086cb143c17584d1117e243439780eb09510a961e780ed16e9060e34089b313f2214447e893b13de26244ab88d9113e13dc1b186b318021f64409831906460c94152857906ca1bac3318182854b135c4058c9d01ce33b415282650dc1191e323869916411cfe5a985448c8f1a5c35686470d761cfc45a48bf89a20bac54a84dd103e0acc0f2854506fa016c09b8b3489a30bac48684d1117d1ee63dc849089a30bac48684d0950307540d782048cef135426b880b080219da3dfc4d509ae30cc3df4a638d76278a4bec26304d20c3a253c421083e115425348f392ca269c4be88f3125e0c6c5794677812e17d62a286770a7d02a626b872f015217d2268c5a10b4a134402c8a94805313dc01448bf8b42169400888be921b0dec3af42bd857a0aa2405c4d509ae0f143dfc0970a891dd61bd837d0f391b466618b830486074a35bc4d5186614ea2fac4d70e5e367407644a3861e0eee123835885ef1dd434c86bb164107361218b8282ef00ec01e82b480571ab43bc8177005626f40e6870906de322437b86970ed61bd44e085a71b4219ec5c482610bea243417a8b6703370ee41d981550335073601589c70d2e33c2015c69d005502be5d981cc805705dc17b86970e3a1a0434c86ad0ef200ac1b786b71b0e332c37b8c390ed601f43748579166634c462b855110ca31fc6488d8f1a9d00ae34b8b030d3205dc17b86970d5a1de436883bb16161ab43bc817705ee1a6434b86d107763554356877902ee0bdc34c869700561b441dd8303015e35ac35d8c6487771a5c38e828705ea2e846af832f11a614fc03480650c720cd409a8cb30d2a0eec02c84a30ae2066a368c9fb0c8f1aec4fc40af927627bc4288af9015e363c39f402b82ee1ab43bc836905ce0ac41598d0900ce01a431b8cf7158e00ac5408ba119b10bde34e869902ee1ab43bc82f70c8e1c241b786f70dea169c33d824b04ce1a5c3f58a630c4e1c241b786f70af20e3464f818b00f20c3c18c855109c21b44404880b0f7e2b343ed8cd518c630fc26484c70b7e058c1fb818e993f27cc3aac6bd13f102be46c8957015e23f2323c44f05ef1a640bb86ad0ef21a5c0dc870906de1bdc32b83f31a461dac64f8d990af2191c6d2801318ae257c2548b330aa2003c4328c7f0072324424582f70a4e047a0dcc6990d2e1fe434c8766815f02bc3e287cd0f121d540dc4d0b886e150a5a4cda5169221825b6c5ef11812aee1118da7157619ac0088135062a342c2c542a5826e0e2c0078b6d0622014c1524da78cda088455d4da587e600445878c849b47294403541778d3a05da401c2630405197e32f8802991332243828ccb0ed621826d0c3f3017632144304d9f8be6263a6ccc3f30176321403e4d5999961ba2599c05909522ccc27d4d5798be089a6a7c8f919121c14665876b091534ee0978316987324dc6448705199630b43b5c5a907061bda0bbc69902ed1ade6448705199623444af85a90ded060e0c48c39030505de34b81768d671efc3b5878b005105de0bb86b70d65348e32b83f30dd2340e1c18c84993f195c529cc59190a34c41f9c3f3026e294a642c13518f22d2262cc381161e0e0c0098d4e969302142d4895d1a752a2e1c0838300f5257621c8c9e87e719d411083f30872188232bc5a7017610dc3398a3b0a8a112c32b830d0c3923461c08d228d6f05dc35686b70e2727e438988b48d6f05dc35b87f98d762bda35bc1770d6e2a2c35e89fd13e617a44f446b79aae05dc356877918b21af435b895d11a232143fc89e9169234c2642c9bf16922182468c983169201ea3fcc6b70aa20c9c23688d10ff220224aec9f3169201f2468cd030da227f45a48c848ff30c9c27085510f7e1e2c56684b7096230fc2f488f913fa1fe45a4837f05da257415947f992a623443fc80989aaf05dc3f54a8b947a2a2c5c6c44b0cad2d261c086750e51257625486b78b5236720bbc697031625745a48177171a11e435687791606))))) (q (q (q (ReplayFast.packedGroup 6 0xac2c8850b09ae1a640168423005600342858591005a1cbc26b804b0952012434c869d0d2e04545588cad04be060c33b819d05f215c20c1c39f05ee2ec443c80650776126a08ac591054a2c0a025c13502f232da024c69d0d2e33841b280eb198e07a40e5871d061d00b6015800d0b22206c28586990d3a1a5c35b8c330ab600b43df80490a7a2b92024c545026a2c0c68782a4805b00340158591103630cc2a281350a161adc2af8699183e0664016871b0bae12640c18ae4805b00340158591103630cc28586b71716085c26b8699005a1dd41578b37037a2b92016c591103630cc2a281350d322b9417581830806155a015c699001a00ac38f802d009615e42c98597022a365c024879c822b1a5c08a836b0f1a246208ac6990d3a062c389871f0fd608fc3ce8b2915da0fbc0d4831909a22b92025c02b001a1c7c34c869d0d2e012c290865d1a1a015c1b6836b04ee1e7202bc337196e32f402b830f026a04bc214864f0945015e1cf8d0880971a64572802b0d321a7434b800d0b9a198a016c00d0e3e0da41738abd056200b402585930b2e3172016c26304ba0c5c1dc81970059012e1738369001a2ca41a9402b8d321a7434b800d03721c6c01585930b2e07c4025852109421ae42ee861300ae0bec08a85d90a6a2e2a02bc6130e7e07fa025c69915ca07c4006802b0b2e164c0dc871b0d321a7434b85b70a7a012c235827d00ae084c3098ab1195a127c1028d93048a1952109c27d0d321a7434b86b1042631cc6c940578a62015c65541f1801a00ac2c981b90e3607c429084a10d72232c2ee41f1801a00ac2c9859703061a6457241838b8a0cba015c1b90d3200342098ae50056003434c81b908261a5c0c1869d0d5a14f402584610b1e0d6c0f8458f8a7a1c6c34c869d0d2e32dc09a812f02d6084c23584990b1e175c5c586b50506082c1228b9e842709f4358868f08b2084c32a4461916a267c2f689f88057003434c81b908262b94006802b03721c6c34c85c50a7a104c197849908c204dc0b5802d0baa2a542ad8b8b03ca0fa41418cdb0d25118629f854517160a0c56e4353996e00b4159432f895211820c1c1b90d321a7434b800d065e0e7c0c182f7043618e45df8a4719660d4c20387450ca614f457d86bb1ab914f638d853c8ca70cbc23585b70a6202a402bc35b00ae07c635d865283071a6400681830056004c254840707ce11843a281f08b8b0bac486449b8ae60982152c39f196e32f409788b1054a0eec6508cc316590e7e034855b11a5047e02382f9023d09de24a839f0d71012613b871f0a423064594804884ef126c2e2833704ee24c403544a3811e01ac65d8c4d165a1ca43ce41ff96ce07fc23586930d2a099c63984a28c2732b4309838a8e7f2d9c0ff846b0cda1a4a0edc32704e6076c4344653936a271c4c58959127a23fc273c3270e81015e4e289b310a2283c46c898912ae24ec47e86531736139c19283230f2229fc02b8d3e833b067457b465393120d8c3294729892a0ff465288c68e3b072c69d8ca08e272b942e6c71b0b9a14f4025458f8b1e14942e746d19ace27e2109c3bb04251ac6042808904ce15b418b830f040a04bc6504653938a26cc49d874111f9184e12f86928bf718cc659458f8baa05ac29f446b80f61ba4430895f123213ec245846b1859144e648807d0bf6230213bc2770b85134617a8bda895b086c213861e88c30bac54a805b05650fbe47b8d6d11f10bde5c588d2854b10e439c8b8b00a62efa11fcbe3129d02a60548135197a31e403f40a9810a021c4ae402b826a0df462f8b8b19b90036015800d0b46310464586970d3a02a411f8705163a2ed437b41b786de1bda054c5a30d2e06dc15286b11a4e1bdc1c0837f117202a440842a5810e28fc1c18c8514c908fe0438d9c815311ec39f400d805602a40068699047e143c152881918410a9634c86970c2508fe34c802b001a31042d285a101521ecc571871d05ea2064143851316ca012c52f421d80b2240a0cdc27f06e2066a0f8cc9111821814698400d801a113a0f6c45f0ca5074e01f803b09b9003634b800d015200ac0f6850f03a6363c10e85a10b4a07c425684d1079d087626b872f1016025c1528cb7002a0db407641d3805607b42878697043a02a411f85a10b4a12b434e86990f3a0dac11087291a1215b4034843103a6187c588845d08c20fba11fc50f09aa135c20083ff054a088c55a869d0d321e741b586d10e5208fc0e98bba854b32740528ced06d611f20f6c697043a0034054802b0d320bdc0f685a10b4a07c425682a509a300441b58caa895b16942d08ced06d6003a152c7cb0fde18143e841ed8056353422584d1054a00641118abb065e074c20281ad16a607b40048260854b00ac15284310c6e1cfc679803e854b00ac2568d4c843b1a7401580a905ea003434c858f0b42169438987af0a1e3404214879d06d609ec3cb82a5043a078c66242a5854a04dc62f831703a2200a3cbc0470c86082404781a70f2d1ebe17a87af10320a1c289804b0412082c02d805904c6078c3cbc8a7061d1c4e015869901521a5c17a86ad0f2e143c68087f90e251e5e015858f0b4a168434c80a90d2e0bd43318819050e07c4289804b0412082c02d8ced1a8d163e34c802b01521a5c17a800d0f2e163c6a647978d3200ac054869705ea) (q (ReplayFast.packedGroup 6 0x173417c800b013622ac2998bcc80170d9400583d907c21a6c2d485a717fe200204dc2f90d42026c1a8836500160f8434d85a30af217341ef8669020e1e0c08480c3018e1bd412f826500821a4c3108815090a14e40af818116d618e43578d630ffa1f6c2f585c113b1030e17c85cd0cd20d941ef869b020e04243c186a101360d4400583d907c216a40cf82ff0186020409d8b5b04fa078c20b82088277152c5e94109873201ac13c868e820f0be4350809b06a20d9400583d90b52169c2e683df0cd212fc0478107033e030c0af80810a72087c31041078d42026c34d8b6b05f217341b283df011e0194334825b0016026c1ec83e10b52169c0838bcb0d22186c04081d1082e22741028024820f0be42e6836507be023c032866904b6002c25f86ef0d42026c1a883e10d36168c09d8015025a030c05581d10a86033c083810901b618541058a1904de07541228613178a284a09dc36507b20f8417c85a90b4e19a4040821f1906009204dc36500160f842d485a70d360be42e686a114620fcc1a98a52801716a42d3869b05f2173433481f100161594455858f0d4a14cc1cc8cff179a1874400805903d2026c11c82050275002e0f886a10b52169c0eb800b05f21a840f885a30d36173432e878314b6070e1ad81cf0082205436081c312c9002e0f886a10b52169c00581d78dd203be360882c80170be41b285cd07be002c047c399185d002e2d485cd0cba067c17c866904b61bbc35081f106a2168c34d86a5018603bc10181d705fe22141a886530fea1ff43c4876d001602b40af85390c42098c047825d17d1030e09680c28cbb0be41b2851d0982031c1cc8bef18e9096e345825b0c3507c62d485a70b4615e434d836505f217343508a3107e636940f881ff1666315c03d81e9111200fc50b86af083a107c3fe84850a3a1f6c58d848a828f051c1db46559a620d4c44046538d5e346c329873c878b0f142a246538bd62c1447a464f8d7a260a323c3830df518e650985eb0f9d189e02382048a9709742a54613920e1aba101c3850405075e4f0893912de282c4e1898712aa23ec40a81d68bb30e1461341bb823606ec02382fc8b9b1a942e6430185d2011c323420389ce0c02047c203011e09ba2e6c69b0d422c8c3508c9f0bd627a435e8c348b8b09f464742458fea1fcc3c48a41055609144ab458f8b52169c008867507a907c60f88d03001d155e0438437051909c613886fa8a7b0bfc1014535902a286449c41c38386256a273c3851489002e50c800b1a561b5c69744d1801e1122251c5f100f9002e49788e3124224ac00589248937071c10143c588ee0f142fa42c385e62ea2005c1890586002a224c50100f9110e22484430b791266681888088fb17c44fc41338e7214ec29f843102520e64099446b8cd2052c66041738e7214fc202817314e9118635383e4887f187411c869085f717c417d442993e60a0e2f889fc838b0a0c0e2820a88471c3437b43e58bd60f921b2c69b06ca1a941cf44138bd634c21f4c5eb13d10e7e1cf83e887df17ac4f943e993ce0f962fb8994873f17ac300899686cb1a941b2899c872b26742f689f686cb27dc2f689ec86a717ac03e432f8bd627ba17cc6a505f10c262f889f285f717dc4cd42cb859601f217cc69b14290b2e2fb8c90854b278c4b88989187a24ea14dc8c30d5d0a3e303899484ef17fc4f642718de60ddc393425d8d822f42126c18d1151092635e8a0a848b093449f423f909210f42fa8067087d061e0c38392842f0e1437d42138b4e16a4377875f18b907fe2d385a9002507c62d386731a2d07a600780130071076e00780130035070e4b0893f11ce248c06881890385075e068818906ba070a0e7c9711312278c4ab88fd127635a44e241c385521e844c241a9826a0e0c0d441bd823e2eb466641b985162eb20d4c085032d06764c4836312ad066629c83c6832f355c18b418383862ae20b5c9b51b16271a0a5c21b0c72186a08ac137022a29a208fc067175504566438b4280af098423e4049802600440e9402d8b0229ac68e402b937627c456b84c6801b003401583e50e0e16546388c4119160e041c186970d3a1a640168ccb1a6201f4024853d16d900b601586990d3a1a5c0068595188231c41c187070de622e41bf838119160f9402b85211a1a00b424a867308f6173c2eb864f0a8a2e2c09b830d15520c240b5811f051e09240e7801907ce1062016c383070212a4007802d023e012202bc02b00f21a6434e818b0d2e00342ca87070de63104638837f06b6322c1f2811500ae19cc23d84750a4a189c327853b0a8a175c4ba85470ab62e2c09b830d0612060419383e919b6022c406873b130a0e541658271162504561c1838103ad015e1bf85950de60e0c024867308f611d4313864f029625d4368854717161bb4193808b101220343c5873b022a2e542a2835b061a0c2402b411591d2239202bc39104e209240d78099149e0a6a024c38307020d6c61688d115162ccc374886109ce122a016c38307020d6c6168b0f15162ccc009800f00fa1ba446081db003500ae00686ad031600ac4188591188100ae34c869d0d2e003401585910a16206c26b804b005a1c7c024872f0cba3434254836b00ad01262c884d700961adc619855b17160cdc10b830f06d20dac3df8c7b032e11c42eb402d801a) (ReplayFast.packedGroup 6 0x1ba440b80d7166603ba06bc07d0016257c2708011001e016406b807b0be2006c38685eb1a62042435785f905822304616828714f9042627087fd0fb616f42428bc10cd231b206bc07d09c20044007803f007228843fa87f30ffa29fc55187db096e138c2de83c904a23242063c08f0b4e16a403e88010b4e16a434f8412811f002c006808f018e19d4084804307e6168c005877903e2031c00585a3011e035c1f98779021219d402186648213031c1f985a300161de40478109137a17c44e08d790385042608480c707e6168c0058779011e035c1bb838d142219d4125857902be0914386827f1af21164347869302aa121415d813b0fe61ff455187db098e311461f85bd0aa2084a0f8c6c1033f25b42f8896882bf031c1f985a300161de404789db0be217ac4ef8d7913b1042606383f30b46002c3bc8a1b0016031c1f9808f1356168c3bc8d7902bd035e3818d90811f031c1f9810904b6168c08480c707e630ec00585a31422042406383f30ef2091412f8d63011e1abc2fb85f9059e080c2308926811f002c2bc85a30496031c1f98a110ef20424122821f0546097c6b180d70fe6023c5518c45019e17ac2fc819f0d820a8c4f781f10d4e35bc49d419f89ce244206bc96501ae17ac1fc89670d4e248a06bc96518aa1cdc457886f0fea1fcc3fe819f14fe2a8c3ed83f7096231146c080d684bf002c2bc85a3018e0fcc3bc821f070a269c4bb89ab0bee17ac2fc898d1352242c319830105be236c4768929090a2c140c4894a843f356c61d821f04b735cc4ad421f8d02092c12d8d6304ba00dc1fb83f5043e1abc2fc8a190406118210fc7f50fe61ff453f8a410fb62a7445b821e84bb067c3578b510bee17e41628cfb0d8207c212dc96510de22bc4b4897118aa24fc51087f50ffa067c53f87db07ee0fc425b8d810b7a1ccc22187b8848b358c11cc5f1046f25b43608a06843f209410cc6c112ad04260638c511afd035e61280d681cf0b1415340c78016003407385a30016031c3bc81091645031e0738377018e19c4526415587660ee419b8345048e05541ab421393f2278c4ab83f70b7a170459d80d50aa6063a107c1bb03d327f435e8a0683770c242f8875482131c0c1bb8339061e099c37a40e78016003408485a3001628440dd80e70ef207a461d800b134625844bc89bd0ce21bfc3518d2d125628644a3831b0d5e0d7456187f50fe617e447787891482350c0238b17090e09f4540420394562d4416281f10d8224144738301127d07c648e88fd0602255a0f4c1e901ce2c920f4c5a30016039c3bc8109142219c412585790dfe1a8c6238d2d14321abc3f981e91546211c466898313e625ac49a8951188a0d740698d3883d3002c2d180e70ef207460e8869f0d96029a0e8c6cb12d1039e0848d85164604246c285a301ce073e46b89be838717ac4dd40e78212361407386a7037b2f9c63b86bd07d106664d5815f8bd626a2073c00b021236142d18a110b52169c5ca80e70c2628ac15d8a19042621f2073c00b0af2042434085a3142236145ca81bb0812092c3fa87f30ffa29fc55187db098e311461f88b70e9e039c2a884b70b7a16fc22184650922058c3db40e78b4604246c2800b0af228445ca87f514fe2a743f98aa3098e30fc3fe87db116e1d3c62280cf07d629040dd824b140224ec4c489f908d20fdc1fa85eb13de057c4ab80d301aa292c073415f8b4e0e042ec815f0572020413183db03320c5a047c7f3154633ec6b184e9011d06ee0dd86a3164606ec353839e837706ec59281090ce2169c37f8b6504be01820ddc1091b0a2c8c08485a30b4e073c0af800b0212168c0dd8a110ce2070c3098a2b037a28620e1c109001636142bc85a314221fcc55181c31631073e4de85f7131d070e2d185790d7a2f1a0dec1e7046d06ee5c789b0833f1fcc55184c71875057e00b800b070204dc03081bd04c10426005800d021104ce139891c8213031c4ff86bd11662852063ca15018e27f435e869f140d039e08483dd1452083c073410987ee29fc234836101a60f74514874b0362039e5fb872d028616f2063ca150be231dc34f89f88137266c30089ea811f276c4d3899309c626e2005c36505f2002c2ca870b0a51002e17c85cd0cd204cc2b288ab0732002c38680c680171aa409988ab05f2173433485650732086467f808f00161a6c1b286a10136057c03f8b6b0212140c07384d682131bec1ad816f070e103c50c819f110a073c14d87ff02121cec688831f01a2041a0cfc51d018206ea0afc5cd06ca0be4005808f0266026c3508669115615941cc815f043234920afc497086e10fa099c5cd147a023c00582f90cd204cc35086e901de1734005809b88d60be2047c36505f217341ef809b0aca023a09dc6390d5d04263f98a410552255c083c6c1127d026e35485cd07e60d94350809b07c2041c061cd6301860cba083c5cd07e61a8434d8b6a81871b04053c5eb12cd026e2e683f3010a002c29f80a705f219a410b8d3d06ca1a8434d865d0982140c0e186fa80171a6c2e685a30b4e16a400580c3100207fc007801110c22dec444809a818f0a14347409b85f2030c334809b0d5230b204dc2f9008613ec1b2807d0e1a0b0435787f31482026c00881e906ca107c28e848b1aa61bd2061c2f90e1a3642005c6a90015026e1f084128017))) (q (q (ReplayFast.packedGroup 6 0x7ac0bf81a70252109c2f04173870e067c5b940e791fa1f6449d81af016a17841e484b48163000c0478055009203bc0848d0301ce0de405841419a06002c070810714ea05cc112840481cf03bc073808f00aa000c02481091a06002c0e8835b16de05e40ba8a7509ae14fc20286a709be151c083821305361fd43ff8a7f0f121cec68888f3054a2fc420d40e7800603bc04780550092039c1bc81408353002c2978c6a833f19a450a40e78212000c0478055009203bc6818d63014e000c0478055009203bc08481d102f2135c26f8d0316de29d420281071186002c14d81750a7e34442a284310aee056c3ff873b06b610546ca819f1ae61b045f480e7037e0a92073c7ff0e76039c0c48b54833f2dbc40e81d282131a7c04781bd01dd041e0708cce81df000c04780550092045408380ef1649026e084809a822b05e40ba83c514e901260078048820f000c02a808f022a012409a81a9003217d2077c00300aa023c017c21f16e5000e005802f00061de2049c4370ce6155c2a2812d07d9000e0478003005e024c33980bb086e021c43686211046005414640a18e1a2852049c1cf005e000c047809301420dd4058c0d30489028604780550006024c0e7802f03a20e1c0eb409380aa000c01781cf01260284058837901dd02c6001802f039e024c050808f0d82034c0cf40a1811e35040698b451ac5024e00180a10016073c0178a1100aa023c2988c3b1ab6358c0e8838902c2024c68286c106b6358c417886f115e256c49f82c514421a9c02087f50fe61ffc083832701620d3c54b8a7f15461cec0ef81dd0366076c608409393c626244b88957058a024a050c003011e02840ff8375028107fe0478055000602840e781d1070e30720e8c6fb0b761bda050c00b039e00bc02a8531014207441bc8c1c83a314c40058003005e073c050808f02832854069c70d185502865088c3b1ac628bc6be8d5b014e024c162826481271abc3fa87f30ffe29fc3ac8a4115461cec54e821903e2076c09d835d16c6024c0a082a903be077451480d30ee2028460840e78fe629040738218820f286435787f31482123c1538106805f000c02a808f001600bc04881d109310246048888107063364323402f80060154047800b039e057c0178b4903a319cc21b8a3b0a8a112c0978da282bf0a8c1bf80bb01522cca017c1cf0006023c017867310962d1a017c1d10706002c0e780550006284437484fb001e004c0088c5700fa205c01785f102bd00be1c186e9001623441b78a8b14421fd453f82c506b61ffc39d81410fe62904542800f0022004c3cf802f0f361a040468c2d04a21a9c52941e994a215da0e8c1cf011e32f400180a900aa366405d86fb002600443348500812319cc04886f2839f1a7c0478003037b34dc50a4091886e28ec11d86d904361872001c0910006074459241a18ae2190c0d381ee8007023c0e8800306de0684125842303fd031e35780c7108106861b7808f13f217c42118a068007000c048c1d11645000e0e88b2500060a8c0e88055011e028c1bf86f70e4e19bc12d8b328007074459281d1039e0744001800592ae1af44a84003801628440e8824b04be000c3278988800706f40f482c514561fd43f987fd15461f6c0f880030e9e154454280910d7a0234353893480070b1451587f3154607c45208303011e14c446c89e3140227e4133825d06b600142a38a69194e068400181df090e02e6353893a80070b1451587f3154607c446c89e3000a04ec0ed87f514fe2a743ff873b14821f8c51480030ede1ddc5fb84b3077e08c410886a70c1e24ec2f18486800b0b1451587f314822a1400181df054d000e1628a2b0fea29fc3ff873b02821fcc551813b03b62a74520878914521d743fb8a550006001405c822d18210846108822b0721099e02a808f0dd204d41c18cb684cb17ac4a6425f80162e5212ec66f0df5096e09a8cb684a3201453f8bd50c5e1cc43b082a914aa034c05c424b83a206ea11cc703036d08a6051837f043f0b4433d41d180aa023c00581d10ef22ce450282178dfe1dac630420f8d4624e2101c67b0c8e22020e8cd7503a2023c02a8b39040617ac6bf869f05a229e462c420393ea1bfc3b58a7900f9076e1fb81da83e300dc01984cb10fd076e2bf84c682bf0e0c58781da8213080c13b899c80ab002c006808f00aa0424505815f06ee1bec33a8ae882bf01540848a0b011e057c1c08b9882bf1bdc37d86710e4d030e27a8a5880ab083c0f8867500aa057c0848c3b16e6313c06142138016356a107c15f02122c92101c5fd051d031e1608a1e80ab002c261810900aa1de41f98b2280ab130c00581091422023c298815f0186356c0f886711a7a085c6b180550d8219c435e896b0c662c1c37d40558986092c46c8851113e278c4b8895713120b141ae8a2b0fea1fcc3ff8a7f0eb22904551873b15e22d8c154813b0282077406983dd04ba15fc3a6874900aa1dcc3a180a18142031a0f8c08f0212057c11c8c9f0cea09c2061c15f0212030a0afc08f0702057c0f841ff8d7a27f20f8c10907e6083a0afc6710df504ee2c18cea8213023c6bf80d78ce229da063c31d072208a418240558e921d8460287f50f1229fc02a854f150a306c05c81a3162d023e005800d0b52169c047801103fe003c62b85a310c2002c2bc8801018e) (ReplayFast.packedGroup 6 0x63435382f1015e006434240af818e0bcc049818d172e037c02380a5853e366a049c0c705e6011c05280e70d4e1a7404984a908020ff4057801501b607bc06ec0ed0411024e06380e705e6011c13d8643041206fc0f3809301ba0ffc26981d2814b031c1798047019202fc062810302120294075841f07fa0ffc25480f304f60c2a084c019037e1a9c5698011015e100433c40eb814a0f5c1a2806b050203aa082c493083903be4fc89ef0bd6282a063c6a70a4e285408582f3008e0a1c2b88643034e03ac1a281bf0392149c077803b07ae2854023849d018e1072077c1c90a4e0bcc02380db142a127406381bf0392107422e8a15050e1a4467c820881db0a1c50a40eb81d608241d882af03dd03ae044808504f6082402d83b081cf0bcc0238b970842107c0c9845501af0d1452b806a818f0bcc02380c701ba10041ff80e100762b5425440c785e6011c06382090c86069c04987d701b6079c25483fd015d024e0f78089010a024a063c69d050e215a057c03b01e606fc0f282068143116450a409788ba1a5450a4093880e005c079409188ea12042eb408f801a1a5c41a405f91762294001896280ab05940b182a8805f0b24357400b830a1a0c58f4003801600340018595001600bc02a805f0ce610dc06386f30e16035c047405f80aa017c0018595005e024400586f30dee19d433488810706023a02fc05500061c04505805f1731023e34380a080bf015401783f30931015601780030b2a023c3bd802f011e017c04980030b2a01546948bfa8127000c2ca802f011e024c02f8d29140d015604980030b2a34a402a405f805e023c02f4091800616545c38091009205e40ba80ae80bf024c04b805e815f2adc53a85450a1230ca04bc68100aa024e00185951a6e024c37b80970162000c2ca80930dee128c04bc0970005011602285410dc5023e01780030e161c0404780c7015e08da06bc0030b2a171a057c5f1015e00bc0478cfd018f10dc33980030b2a298417b854519fe347a058c013165d02be001870108f9023e00187010e1600bc02a823700061c2c380805f00ab0fcc6d28d0300261342017c02f00aa02bc5028ccb011d02be01789ff0d02092400185950ea1028642b8938811f00bc047888100aa1dac0508b24805f00bc5c080af0162023c3b580bb199610a205dc013001e00443f840b180061c2c21480af8d7a00be01780af164a023c01780af0cca1dac6ac40af8142023c00185950ea232bc34f8c1c8143000c2ca86f7012f157429540938006165450e826d0ded02465bf8b86811f023c59280030b2a035c3a8408f80aa000c2ca83810ded017e2f88d6280ab000c3808b2300061c2c0178c770d7a0a0a017c0030e021c2c33240058ce234b2001c00b001a001402f896f16d2000c047869f0379000e002805f12de002c4d889e10006023c017884f16e61bcc1ad8703130e042402a8a7501c623ec5eb820e80ab29e450289f708022c32017c005000601540478881022a00ba02fc00500aa023c02f80911416057c574409186fe1bdc0518091045211ec36a853a80bf001402a808f00be025c04981050931025e02f8005000601540058093093219cc21b8aa10176195c530812f026e0c340768806812700144ff80050492017e00289e10006015404782170d3e02444ff89ed140a18940498a7509aa017c44085ff133a1444075405f819e08e44c3800b13620e0c51f81350ed6038432c85450a7e0cfc47d84250db624e4189805f041a1da43f1860e8127281404882030bfe10044ce4041826a17d2002c005011e000c058884f008203bc46f80931649010604780b10006001442780ef001601045508a3d0aae04b40f440418142023c00180b1000a213c37981090e1a002c077804114ea135426f80af0a22025c29f8547089607b450d86a7018e1fd453f87891702039a057c08f000602c4002884f0de6042438680410f7a10cc21584d514ea02845b983a3074206a408680dd1a0e182c0e0820a80830014077808f000602c442786f302121c3420080408143023c00180b1000a213c37980a10211001600580ef0162000c0478005014619bc23d847f0a7629d426a854701c6137c50a86a7143602bc47c8937016a0b5454240af811e01540af81ba800b03bc058808f015e0014082c6731ae22d1a002c0af020a000c0588087011e03bc002836f197a216c5b9866f00830bec64f40058006023c057810509aa137c53a80cf01de02c40028b730dee19bc393400586b61a9c0208a190d5e1fcc5208d150009041607780b100060154047800b080211fc23b840308e22dcc5a3853b0a8a0dbc22583e3025e05041d385e10d22070414440af81de02c4001800b015e19cc21b8aa10176195c530812f026e0c3404180ed8732291a057c0ef0162021c001808f02e602bc1b78b73197a19bc42d809a815f000c047817309aa29d400580ef0f0202c404380550d5628d40a0801501da216c0878105015e10ac29d8457090619bc04d40af8b160a84057818282e703bc058800308020f9464f414180aa023c005808314d2112c1138ca303721b82077c69f01dd04264278b4116e503be058808f14f22852075c85b012e29a42a286d508f6349a058c00300aa023c02480ef0212340c058838701d61bdc0e88a7509ae05cc0a081a9081a0acc15c82e3075e)) (q (ReplayFast.packedGroup 6 0x48401c8813155a28842548013002201640078853056a04f44408121165500e603d84a90026004402c800f0dd60d6c1b182b910a5007609e8881022a007448c80130022003c36387b500720ce43c640398026003c008801d123200e436387b50f6200fc08580bb027a220400e891902421abc3f98a7b0fea1e240098011001e043c35d86eb107a15e411d82810d420432087c01d1232004c008800f06b61aec41e88b1086219042b3813916bd04360a0885c821700743618918809315e42c0804910c100fe00e8919007e043c05d403f803a2464009800f002200e436387b50f6219640098011001e1aec41e87dd0f8604e201cc01d0d8a246200ec10b18ae04f444081210022004c007803f007212a402c8003003a1eb427d810d01620a1c104820500fa0aec17782f3035e17dc2f58c2d09163244698815f10ba0f8420f811d0a061fcc4308aa30aa9057e2a48a82821b04f4086410b827a220416580110026003c01f803900b2042c143872109420814210841d0d2a14542ef815e821701f40098011001e006c09e810a82bf11741f3414180260044007803900b2082410282bb05de0bcc0d78c2d16b2122a09ec00f0022004c09e815f00f904f60098011001e04f40b1817e827b1a6c0a084fb10c20044009800f007e00e409e8c9102ca059c03d8c57024221740b98527091613b448c80030f5a15240c141738022004c007803f007204f40b98c9082ff04f464880110026003c01f803902fd060e2bd87d482cf059c00187ad0d2e1afc374417f8a1e05ce34c867882cf01640098011001e00e454781670d3a30b20b3c51312321a6c00687ad0022004c007885d028213ec01f803902ca363c62b85b1091615243dd88610a1e32720a0c0130022003c0a082e702ed050634d814082c714141e741418022004c007885d02c60874175803f00720504430800d02ce059428785b109a9059e4608c910c0a36320a0c0110026003c42e8163043a0bac0a0848b00f612a402c82e1185a24640088013001e217403e800d0f5a16240b380b502420044009800f007e00e456583f11922059439a8c5682cf00343d680110026003c42e803f0072152462b851302cb14846344163895201641708c2d00f6050424582cd0242004c008800f00061c1443e87ad0f6a314c03c41418026004400782ed02ed048626f80110026003c01f803900fa050444085eb0bee17c4090415f803617a46c64141827a324426f80110026003c01f80390d321a6c33c413d80fa17b46c64121816234c4648841f08420f84250885d09ea315a08ec0130022003c01c80590d5e0aec08a807b05ae0b3c03e87cb185a17ac10381c91a61045615d80130022003c01c805900fa17c42fc80b1151a1f2a088c065043621d2087c66100f9043603e810b8be22202084c1d310c104162db80e7001e0044009803f0caa13640064103800624640098011001e1aec34f883c819303244e240fd80a6057422d83c3193601aa079cc8d0cbd010e001894912f627444e78669008503b645e800311b9037635f895900062522064c8fd131203244ab40d788f200f2064c4ed141d031624f8120814b317c07e83108143262c49e84bb141d025e36186c5139d024e0b389d513c615244d9403d82f6039a015c6a3014a149c062809305e600ac05686a716fa063401e8097050e15c405080c9015603bc06b813d157a25f407540d7826e229204bc0a50a4e215a01ec2f3005602b402386a7014a149c04b81bf01ba024c179802b015a2df40c680c501ae011c01e83d701da016c1fe810481db0294293852301260bcc01580ad16fa063404b81f70142032406280d715320ecc075872304d6127434886371605032605285110a46024c55f80eb011209ac13480e70df5028601580ad012e07dc04982f316fa031406b86a7014a149c1cd83ad153203ac13580a0812f024c1798b7d05420ea4321402b814a144428e85230a4e137c049809707d610443538a15050e00ac55f870d16b603aa015c02b138602be0e189bc805700ac4d88a0b13c22b9c2a88aca8057066452c802b0f8a29fc2588c170aa20cba015c02b098e17ac2c089fa812f1a9c0528097022202fc06280f301920224291852701260bcc02380ed041203ac32181a7157e0a74057872305b9025e06280f301920224052852701260bcc02386a701ae2df4076849301d6107454c83a5012d031604982f3018a064c5be40f38d4e024c02382f3031a045c04280a50a4e03b432180eb053a0dcc12640eb85e60682064c0a50a4e0bcc02380c9017e003c35380d704f608242b68a15093a1a4422e841c8193011c17980f3014a149c42b80af85e6011c0e2806b05e6011c143849d0ae210741eb803c814b024c1798047023a2b6405782c3017e063406480eb01e6040c05285dd083e129c22a81c500d5029604982c3008e0bcc08e80bf01d60634079803f00260274052410389b60ffc64e40eb8522062c049804705e6047405f885705e6011c14384970412190c21081a707fa00f2064c0471792024c161818d008e0bcc08e80bf15b2039c0798cdf008e0bcc04982c3031a02bc07580c881e706fc10080108193011c1798093023a0324353867881d70064009809d1b3629bc68c40e78b5e000c2d940c78b561352057c2f3018a064c5cb4093818e011c049808701c2) (ReplayFast.packedGroup 6 0x26e356809a838313840ed413780062c02095c003153d012e0bd804a80ff04ac03f4131826201fa074c0e900fd02f605e807e8183030403f40bf817e01fa065c13700fd005e00b80ca821318ec34c810883671c3c3c181b2834726cc35f89a4833b367c4de418f92f611b4478413f833a283a068cc491852132457e80d111d501163c18387008904ce383812d07060e04022412d8e0e1bdc37a8675030504263198b4c815715445f84075800618ec0048b0880b704b403f400b89ca2b3c51540098d3200242bc86a7084e04bc001863f0c66002c2c88b8b0b2e164c00882210a8610e4308814f02ca2b4402d8075141228344e38b3f021201fc05580cf18862e12084cb110382182448f40758012002c2cb8593084e04bc31f8b8b0022150c21c82210c22053c02d863d04c20cdc18c8ad102ca1644353863b0c6615e435d8a071276282c4ab8989102a01d4055807f162206bc0e08133039101d64e280cf18861a944d9400b8006002c08486330006002c35d80578ba6282202acc7912262982005c6a70c7618cc00484270c7a176c50389e31416002c61a89b28017236444f8003141e24ec4288579027e13d402b81a312ae0b0435787f50fe61ff43ff878914f629043ed873b0c6201542a3854f00ea0d8c1918837088a2fdc0058a2880eb23644288303027e262403a8233066101d649d895705821f6414c80ad00e901562df85bd00aa1224464832304661acc0c741a3825e015c18c81390af2076202bc579025e015c0d1895703b3334c0ec89891542342c16789c50a8e056c62181d70c0e033c1e4899f015628da0d1c4f511b2227c0018a0f10a204fc16081a315861abc4c488fd0fea1fcc3fe878914f629043ed82970c6202b403a85470b7e16f402a8489031d07660978165002220fc1be815d062e185409041a3859e30143ff873b0fe6290453d87f50f120d8c04c8631090e11141c9822d03460614605405798f204e4111891302fa0cdc310898908f20b3c6028cc700b62c443fa8957035e31ba004c427025e18fc02b80090271015e213812f152218fc31d813d03b201fc029815b00ad076609e84370a8a054409b806b04ea01fa0ebc4e50f8e28aa0c9c36704ae1baa03ac1930ad501ce03980750ccd074e34d800c819303244f14097812e000c22741cf870600420e5c6290f52280204bc0970c5201e204bc09714061b244eb41c986c6233a0e2c285047a2ff20dfc16f094906ee2d587aa837319cc33a801080c3021c042867e800b32bc0308005007106ae055807e80c301840c182d081cb1bd40be86f28077039401d419b911a25ac36689ce82831c241a440db810a066a02ec0050365005600a890f00ba1b34482405d802a243c4838bcf06d201740a086bf1239017600a890f0356017411180da80bb2f3c00a82bb00b906ae11080db8d92245a02ec90f03d601740dc401592020b544708907179e0aec0018bbd120a0da40d5801501b62b140dd82b68357000c5e78907177a24141b482bb186206fc4a0830f025e072c0e28915004a17dc2f0890907b60ac40d5807e838b0e9c5ee41c38d220eac34641bf8006247c4838bbd120a0ce435d891c837b067c37a41bb84c607aa0dcc6c5123d06ce56d8ba50b3a00420d4c77f0f062d5c00841a182fa039a0c1c59d0305067e24080e68307167c008417f8cd619b4008401b810e006a0bbc5eb141905d64f88173941a05ae2f589fa82cf186c23d861e82cb0dec1e54163862a0c3c0ba838a82bf16b4008414186720c3a09ec73914d201fa09cc223062904a63908858801f0de41bb800e81070db4008408191fe25644e389b505920344621407f80fe020c0408010824304a42a1411d8a9a12ba08ac33706da0eda087c9c702d6289c6c4410d8d8e1b344e38003136d042e50581098d762832083c6270a790416385859b0df1040e4bf85eb130102ee0238bed01c622b40b88756816305f4083407d806600d403dc2ab10d5016627585be80932e943838d91008b00442ce877a807f17a44e64039870e004200dc0890715004603e800f801e230409e85f91101003e009800f002200e43da801b1232000c36687ac807304f4440801b1232000c3d680110026003c35f86c9107a02ec22480030dfe18d433486f50c361864183843b08a21b8a00dc78d0022003c0098039003601243f98a7b007e315c00e80450d8602ec36287b100fa196c081404580721b9433e4039821201243f98a7b007e315c00e86e50952004c0088059001e1c54085807b0cb219fc363803901621ed42bc86c50f621574022407b807e315c02487ff0e7604f4440801d00f61b0c05d86350d4630b416781050d8a1eb2084c0490fe6290453d803f18ae007403d86e505460d8c1c5807d0d8602ec3518c2d090e178c05841058e2a1574371868f06320762058c0130022003c36380390f6a15e436280b10f61040e0098011001e1b1c01c87b50af2044417b40b186820bda024c13d1102048408e403f827a2204090811d0fe6290401f86e7003a01ec09e888101620b14153800f0022004c36287b100922a8c090807d0206179408284c7021102c636180bb001e0044009803f0dce007403d80490f1a1ffc39d87fd0fb61964090885300fa196c058863502ee0aec174848b03120e5c19585c0821729cc429403f803a012409e888100f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a942f5888a82c321cc16788668267074c2f8889a826300d401b865b0bcd016e02d81aa81db017c44a878e81d7088c10d8131024e10bc035407f810a021c099816280df1c5c31a86970d4624e407680eb00de1b8c35081610c32187c0bf816d051601fc0fb81c50d0e2124570416d8c6a1a5c4fb816d1065058634b89f70c6a05b441987170c6a1a5c351893901da03ac03786e30d420a2c2b48d3503c601fc299828500222b7c0fb8ae10d0d03b636788b481d71a5c1ca407f8e2e308c145406f865218d434b849d0d3e27b44fb85ef098a246a026c04d11aa1a6c02688d5001a22f434b806e80e309ac075406f8d7e2362036c2590dd5012638581dd16ba19bc0244051850e014200ec1e7003a192c194405185e615c2027c07f00d5013607688d900e201bc0368051009a013c42185eb118903b60b086e50d7e03b20b0c6bb11b902ce0598d4882572834003c0071af502ce09580b282a303cc4f840b3811e283405980568297086c18a4143887232345df8b8a816735ec0038d710bf602cc48c843106da3422095c08f141a045603a8d7a81e7023c0b940b38b3203ca047c69b011d02c614382e3041502864e685f113a102365d2817f1b220642044c003010327ec00389f103a605da003c69900061a7c0038089011a0204581408d80061a7c584408981121a7c0018a0d000e05442a389e500ae023405088ab038e17844fd83e10bee2682050c003141e26d427a8c050fea352453f8003136a000c5078aef095e17ec6b883c9123217841be80a900960e740fc82b8811b1a7c0ff40898006247c0018bea8103157c5c584ad043614dc21b81bf062d001e00180070d3e283a003c0030402000c00386a71279001e0018699141a000c5c28003011202344f2838d12b21b3c4fd81510bb6151c42a88a30a6203b425584f50d82301460489730fea1fec3f987fd14fe07b455187db03fe02842fd8d71002205841b680a90af214cc0ed85bd0b7e020430f89c715d6050c07a820d03822bf41de800717b228b40d881a481431b3c0ce408d80062e2c2ad8721050a19243478695173e17246a481150b860042044c00305221a0436789fb02a2151c29880ed13160c9c35289b5001a2834059808d11fe27945c58649016206bc2f083c903ae271c2c8850d09aa2adc1e08d2101c20f8c5e5872f002208fc04480a08163192400186c112e62bbc54b85f7196635c40a5812b09ca26840088cd90162271a050c5f9123d023649e8a0f1316228c60287f50f12028427a808c83ff000c03a8b02833b000c58140cd819a005c66b82b282a3000c353893d033a0aec34f86a50d3228346258b3f05aa23fc3eb81ff04060a1c10282070d22115c2bb815d02ae05441d8819508de11cc2a242078d3e1a9c0018699141a312c49e8203167e0b5447f87d702fe2c0a102c28717161c8424d85cb173e15b2101c00304031a6402b41ff80061a9c49e8699141a0b5447f8c4b033a2cfc352869f0576014c22f81ff1716360c5b041ff941e1ab402b8577050e055c1d883691a9106760ce891f05a628320fbc13514cd07b653f8cd480af015c506412182ba05640908439035507ae2ac813519b9078e336861b042a2b1a0dfc16506fa00420cec9fb123e1a6460a419b84a604e20c5c61b0c3e11ec21d4133861e0df41bd8010825b1a6c34b811d804e003441a40d1817e06aa048c09104c214fc2a184790021024609a8a6c811302240f18b108093060c0e7402781a2024402480d1004e1c1c37b826d023a04b40088673012d04b604381be823b288c04b404981a20124048c1830cea025a024c0d1004e1c1c001811d04da1a6c34b8049070622e400884950122173c0ab857508b6106208ec7070ded04361368ba681a31c1c02280498006225403c40458dea1bcc1c08182804f009c02f850b021a01243838045012d012634c802700be1484292800301a226544f3894d11ea0fc427887cd03361e64578804912fd0346013805f025a0d6c28b85210a4a137c001869703d6062c53f81ed01a225144a4895707a20472068c4df0a4a1484013819d000604cc068819a83db1b344c8418b8f2217b447589431736062a0f5c05f00061b344e640d1944615e4068419d804e14840018821101e1e9a099c7cd0f32009c02f85250006066c366804911e22bc44bd4027804e1c1c096838103061bcc1c1801108ea0dfc1ad850b0a2e149434b869d16f1009e09683830702004438381830de619bc23a837f06b6148429285170a1604cc4e089af11f2254c013869d0fcd04ce290850b0a2e2e440ce813303d61af42f989f283d7148409683830702004438381830de611d41bf835b0a4a23ac4a180270d3a249a096c12d012d073e0e786f682bf16ac0af41e78e420a1c0f2c4a10d2907763858b5d0323060c379411583221c84344849f0229076e2d285a1002106863478b9f0cfd06561b88373002105b638686690dea1bcc30c8479001d053623c81a0808b011409640e5829a066a002c0050cd218d452e8b0701ca0e22094c2870e1a0dd455f81290fa605b41a3412986ea0b8c1d9401d850e128431586950c6a1914326834b071e04a40ca848117fa0edc136801c83b302b40d5405f80be07620a6c003029907664b886971aed07260e4896681770ba428880ba839317ac4b440d189860342079c00301e5) (ReplayFast.packedGroup 6 0x30142a887f50fe61ff453f878903da2a8c3ed8145106a072c35e80ab0962010c019836f01a6003c4db8579052a04ec02c832d0099051601389d3029a00fc4e48c050ffa1f6c3fa8a7f0aa213d402589d10d9e20d40e584af06de034c2bc844280671c34019815f0ce2141a019c70d0a3e00ca01fc02713a620a44e8803f028a27520a0c92d004e05044e94161934a048e013812313a50516013814513a50556674818a81d709b40be84810021013e110821b01d600442168441009d020e1b58082829b01140a6892c825b2734013812d13a505364e686cf0396009c4e982c1059e1b3c30688350be2010a0a2c9cd0bd62fe2091c9cd0bd6048a08ec11d139500e61688a79007100fe01f889482831a9c098c5eb139504b62fb8990808b011401389d3023b17ac4e6404b804e012a057c9cb000627c2006c0af001900be5058957005e23f207ac1bd15b503260ef835f054d00fe36788350c521c2c334803e818b0bcc5d140b5816a187204fc09f055101a603480c480bf1b1c02f407996ba06ec0af81ce801b1a5c34d800d00f2009c3628a0e816b10dc00840af83a61afc0134097812e13ac3568a110d4a296204bc6ad14221a9405740458d4e272a01fc0451069009e013890f0d32272c2f789cc804f1ab45f9869b004e04b40494027804e1a6c4d24027804e23c401f8b67012e264201fc03f13a21c14047403f8d3200fa013c0270d3a24b204bc699169e272a013c02709ee04b44e4402781ea12ac34b89d50192009c18c832100be047417a808f0e120dbc1da8b710621009e34b89d501920bd405a82bf12921a5c04b883501da009c3848141191606a41ce819e816b02d460740c981ea023c013818f1391021e37a814d0c3100fe01f89ca809717c44e94039870a00e2020c041003204d4042804b01920db465b8087032d032600186a100961aa40208019026a01fc0be8a91160501fe09a808518be0c440cb812106b1010635281eb026a000c02081310a7e33442b18c5f043605bc0bc837d06da01fc19d82430d3612f425c81ab09ae06b409980c90d7605d2099c11b023207ec17e4131808205f40bd8087995204a424640418d36021c020817d1952123441f86a50d52021c21e86a1023e000c226845300c2070c50a4129826a0c4462f843118f2048403541058b26146429d846f0ba1037e065854280c70c940c3404d809a2f62014c04d0051003e007804d00c5008e007804d00450376007804d1835036e026800f0e9902ee007804d0e6502c6007804d0e9101de007804d00ed01f6026874680bb0134396403782fe0fb2019c70d037600ca01ac6bb01b900ae353802b004900ce69e8010801f223c007869b001a220c34b813280631bd43798b0702bd003e44d80df016221fc01a80370262228c0b9803110be00cc02e80bb0bf2218c179828700fa1e543ef85e70cb217dc2f585cb0d26116443b888b0c8a125c007815481770b941ba8be080bb02c443f805d10c60b1c169886b0c5a219a02ec0b110fe037c02e886b058205dc433405d81c6064456d40338062217c44d8131114602c443f80df10e600cc16282d710d6218c52480ba806700c442f889b00ba221c06d803310d605b4058887f017702ec0b040338fe6290401a80330555036e2f5816311150176439803110be226c0b980b110fe04c445180df006a00cc01b859b14920124435886f06ba05a43608795113e1f7c06d4031913605cc09888a301be04a402e8873006204144434031806200cc27f818915661aba082c0b110fe226c09888a302e6228444d8131114605cc0018883016221fc1ad810510d60e1c1c2815f002229e409941059136017406f8131114605cc09480f5006a00cc15182ad0f321ffc082888709fe0a6a082c0331136037c09888a302e604a401a82ad0f2a1f7c058887f006e166c024886f0d82227c06dc14500f719642f3405d81be04c44518173025202c443f80db00ba06ec007405d816221fc06f8035006600dc08286590bce1f843cc805d00f5036e06f8131114605cc09480350066221c27f85f910c6036c4358ce30d5d036e09888a301be05cc07a80b110fe0b8c06d815f169606dc44f86c110dd04a607a82c905aa0b6416d886b10ce21cc431805d0251064604e815e82ef00ac230416382c61aba06fc0df113605dc4518003110617c444b86ff0265058e27a816282ef037c44d81318bd6222c34f813082e717c444b416d8bf2218a06fc0df11461a5c098c6bb113d037e34c888b0e0a17a444b40cd84a6088c1aa40b18162220c06f88a30262033437e8132819b02c44418033006e04c406684cf0f8a29fc06f88a3004e221c0b6888b0bda17bc43b88630d2e1a7434d8b67113e219c43d80ab10bd05b634c81318262226a0b1c6a510f504c60588883026204ce35f889e826317ac60640df81621b1444140cd8af6023c01388868163074c44d8133110e13ac00188a3006e00cc2c084cd0ea61ff42f5888b006a1f243ef8aaf112604c444b8d710bee17e443b88630d4a1a9c43386af10560fe415d82c110be21cc4358047050e01440ca80b10602069c008818d01be09345be8159019905862fb88768267074c44d80031146130c01a8033006e04cc44b85f710ee058c43d84e503e22cf42fc85eb0f92218c44587df155e224c03a81e70d4e05820b1c1d31136)) (q (ReplayFast.packedGroup 6 0x5435d80888057000c05940218006005435d801f004202cc62540218006006458483330b160cf421880cd14a2037a00ac00d0032000c5848a0b002a262401082d9059e0b1447e893b12ae00b401780d08043003400180151416006458480210676162c19e84311072033406f89b30a8e00ac2a28017150a05ec0ec40158032000c5848335066e10c453080df00560052010c01900062c240108165005a00bc0d58159014a0eec183837d016900be00680031612006401681651416335c01d80e911fa00444e28d0b09e6005a016ca6118f210dc6634021801a262449d8a0b063200640018b09027e255c010802d0b6a01d45f3402d801a00b450581ab019e0af43c887930f321e243d287ff01320e441c986af03ea060426f80fb123a23f469089c51a662ddc27786a50ab204144cf81530982319c5ce402d801a282c0018b09052e1e1c3c48a410f461fd41538d1507220e4c35781d5019e07cc0c080f909be247447e811b023207f468981aa8043056405283bb060e186a00cc00d00062c2400c8431086e185c3088317062a2c1c041810d01d60c642c58011008205bc1be85350a7e151c0ae80211942090401681ab015a022435d8a0b127626cc60784f9133e07bc0838be8805b00340018b090a36320401686bb025500b600681d50a6a282c5078989127626cc4ab8cb915861e6447e87ff108a04ca00cc545001a000c58480190902015406f8547171622ac0758317062208840ed810b012e00f40d580ad005e1aec05989b5175a262c54280bf05b223fa00cc21b062a091c30f401380062c2421c8a910a860064015801319fd00ae0068a0b171622ac4f184f51365004e240821b177e091c1898cb104da004a00dc003161204bc29b801b0196009c01583ed1a8900ae00680031612006c0658027026a282c0bf81528037003429b8003161204d4505822314c2187c0bf807502a5005e00c80031612005c065853714c1005e0068003161200642a38a0b0056019c0ae855f02b6159413088b10272278c02d80170022006c4c48aa119ae2be439b88fc8057000c584802b0446066a015c00d000600642a38a0b002a26240158437154215144e285790b26278c39b88fd005a06ac0678cd709922a4c4ab402d818200ba015c00316120044110825304c100660018b09087200ac0068037138a10e400c854700062c245078a0b002a2a444c48579007e01040be859702e205ec4d989e30e6e0c4403f88fd00a603f430c83c70cb20fac565800b005a02b415d82d712ae045c48e80590d4e011c04d403f9522000c584803f19fe0f545c5804d01cd00fe0cf8b8b192a050c10d824704da0c4a01bc4390032000c5848037002a2a442d281db04420594609862100a600fc18940378872000c584802b825e04d401380370ecd009e09a812f087200242568c1300d609d4008401580062c2400a802b004e005a015cd0b0a86020c2188d08802f00344d980cf00062c24505801700f6020c1b4836d086e2a84031895701e215144e28a070af2310c1608607127600ac4cf407b801a000c58480cf141628e418883171a1224ec18c822108a22b0c2a288fd0af2076c66b89c512ae0b04621401780062c2421c8a91009a05ec041808b002500560018b09010a009c03d800d015a151c0018b09141626cc00b84b1150a2a8453f80830fea28e400a407b80f606aa045c2211826117c64c407b80062c24042804d01062a4403d83170442076a03dc00d010a27144d980031612282c0d58439152215e40268083062228e407e807b078e1d4c1f587fd002a002a026ca910006018c2c980f700ea2e3200bc0031612056c0178a91002e28e404180eb0b2607a2017c00d1366282c4e280ad029229fc3fa8d3316122a1400a80bf11fa00bc16c898906d228e200ac00d141624ec5ef82c1002a255c0268664810b00340018b091416150c2188439035602440568319066e162c4c4893b059e2a1a03dc579098e0fac43881aa80c7283c57f88351ae227bc0068b31141501360068b09106a01640bf804d0022282c4fc8d71065d016600689f9141602141be8041026a02a44d9831118f2317c2bc859702f6076c04b812902422714246839900d6116c22b80590016131c15d87c9056e1f7c0ea807b0c31016600683eb199221c420c841d0356044c296404d84420dec2e2404b8006003a01fc1b91959009e2b088ab066e052a010c15d06b1007e0478a0c801f009c4e9811d17ea27340a0803f0d9e003c0918092801f007c007812c803f009c4e986cf106a18a433480a0801f003c4bd8327029a009c4e9803f1392012c54b86af0fea201404582350c461e2414b87ff0e761fcc5208a7f0d9e20d444a883b009a00841ad837f070626140318391175e25243d68185049e121c04f8463003e037406d875a8043003c4bd802713a600fc0a6804b0d5e1fd4402808b0c46013436788350c5200844db815f03a10086314800f12f6009c4e9803f1392053402586af0fea20140458409064e2a5c11a8789052e1ff43ed87f315461b3c41a81d10dea15e439385bd098e1a042238020809b18a465f8894809700fc4e4802713a613d40b0404588020042007c00f1399010e38b833906de0b4437a883f033d003e01389d302622fd4448816100962744013803f029a1b3c4e98045125a0e344e4883b09ea) (ReplayFast.packedGroup 6 0x1bfc03c400f907e039a000c69f00021b140a840018d3e01045388001003e003c00b805e801f000400f805f14e2010431a800f008229c431a8057004202345838aa6804318d402b83430296004a000c15114e201040008017004200a636380a6804329c402080011806005e31a8057002e003e023800e802f05941a18311062a0df410d801100d600ec02a8090802700fc02c805500d50006018800101861a8400b400182a201ec081806900621d3c0208a710c6a015c351802b0c1a1a0401e800104ca0104538863500ae1abc3ff873b0fe62a8c5208a7b0c1a1a040098a330552032406780210dd6196401a85b5035602b454285470116003c1a18aab062100862c28587016201dc3b28785014a06242dc8bc31509000635787ff0e761fcc5518a4114f61fd43c48a7f0042279c4a7893317aa004c15382a919aa08b402e87630efa1fa4301802900e21bac0c9807300020782038c5790b0e01645e18547150901b64d684f513b9004e2c0809f0dd6002c12a825700da004a000c00101b1010634f8041011100a63fe876d0fea1e2453f8601005101060208d7a80d30d8c1328c7c8083010436189e880831b0c1f7403f808e01c2010c021104d00c6018801f00be29c4018801f012a0224018c0310d3e0542018ca71015600c201ec6a1033100c634f8d7b0d3e1b14072803d14e21c5402086e3068601a424f803103ca02a4346827d007e19fa020c041007a0d2c36f804f04c2028402c40ab80be025636286350e2a00f400780948153173c2ea8ce500b1010601e8040814b0e5c117839281471194233800a814300fc008409f8b1a0354621409982020262009c0130ccd026e002800680f71b1c0e440318d86266430089e8801f00c4007805780ae01340bf4027873e002200cc57b0afa271a004c07b0011005636780150032005400e80270d3e17bc004405b8076016a02bc04f006a102c02b4035806a186204bc18d012d014e0b3821b177e020c0298c9881331864018806a80a301442e54093850e0d2c38b8092812f038428882c281270d3406240718062016a028c051050e01c2048c04f001d023e0418310811b0d0c188408b80ae0162040c0810011006600c88b48113006c00f4041809a010402c4087806e016200dc6c30035021602a804700d5020601385ef002901fe38b828715920682021c71719cd00de0218037002100662f6801880f700642f6801480eb012c364801a80cf012c07f8937000a1bc2016c0330059018e298856e801f150c007405b8a76003a02cc53f001d015e065800e80ab15a400740538a6e003a027c12f001d013609a800e808f159c00740438b4a003a020c597001d00fe2c9800e807b1574007403b886e003a01bc5a1001d00d621c800e806310c4007400d801a043a017c37501e9005e0cc8016805b0124021401d8e320072010c3fb004100ae0158003059e26041678c068057000c3e08d1a801b003427e4027801a246a010c00d1099006e00689fe803300344ce4017801a26c200ac00d13ed002600689ec800f003450a4005800618d437f80050cd229dc0188086800b000c003870b00920012003c70b0119000e001819d0395000e0068003001e20d435f8a0b000e19a43324007801a000c00786bf14162f9c00680070006003c35f8a0b01da20d430d8619044200544c480170146255c1628009147e1bec353801106b624ec23b80c709ba137c06786af14860af2004c00d0006003c35f89c5002a2624505883501da005c0518957058a001c30d80090c32013c110801906b60e0c0088435085a055435286a7034628ac3f98a4105522edc06780bd0355006600188350df6005e001883501da001c30d822102be060c30c847901ce0e0c0da800f0d7e0054004804f06220c6405c800d001e1afc505809713120b3c5f28a96802b000c07680070c36088441a801702be005200bc00d0006003c35f883501da0dbc50580d30cc900560068003001e1afc50580ed106a001c30d80090c32013c54d893b044200544ab82c1030611e404b80e7007a20fc18c8337085e1abc3fa878903b20a5a00ac36f0546028c38881b3154a0a4c06b40078006003c35f8006802702ec3f640098006003c35f80ed0b6a001e084800d0006003c35f80ee8007000c5848007026a004c0658223001218840a785b50ae610dc0418cc70715002600680031612001c09a817f00121aec02b4009800e000c5848013019604d4097801b002a002400b4015800e000c584813502fe054c00a401799ee04940358011039a2eea00ac00d0215004e0018b09000e14c4013801301e600340018b09000e009c09786bb1416006c646839902a5004e4f786bb015d001e001801500261aec00f8439000e150a00ac00d00062c2400c801504c20c4418a8139043602445c588ab005600445508a110042005a015c17d02f2151467a81aa8043000c584801501221aec0404015801a00640018b09002a1aec01580210676162c19e8431019a037c0298b8b08ae1c9434680568043000c5848019002a1aec00f8021022a16d2010c0031612006400a86bb0056047c010802d027a342c0178165002205f40bd807e805f342c09e80030d7624f44c5801f0a6200d4017806b02b206ac067817b0022088418b835b057a1e643ff86af026e05ac35280ae805f086c123861a805b))) (q (q (ReplayFast.packedGroup 4 0x4538800f00261b1c4b486c5000d003e0008a710016004c0008a710d4218d400582870e2e00540148043073e2b045cf806302ae003a00ac00700bd004e00e839e80170004538806f0035002634f800114e21c5c009809300160e7c009800114e21c5c04980090017002c028401394e200540a88a71002a004c0138017003e0d2c32680010e2e1b14042805f0002013c5648086803f0004143871715820ca42e581a10dc601841368146802f0004143871715820ca431a85cb098a05fc56f8bfd15c100560198000802729c40008011803a0e7c00a8000801f000419c8083076d002e071800b012e0274022400b8a222892003c0010672002c0038b83002200dc41f819f001e044404c401180b601640268010801f000419c8065009e0244009803b001d001e00580010da604045648007012200ec008400b80020154023810100d6086c029400780020ce41b686e30622049c08040018d3e002c0008007000a01d2005c00101360004350801f0016012c364806c80171a8c00f800100ce012c350800b002e0392005c02b00421b241f48c5b0d921524423898313d226fc3008a8503ae3024602857b016e0f4c1e680230ffa002c54b87db0646194403e80a319dd008636489ac803f000404d801e802f005c003401f8002001c02480e4802f) (ReplayFast.packedGroup 2 0x36000871700121a8435180050c6a26d449e89f113ca27ec2a48019001a219402889a0801f001c02580f3015d002e003800914e2000414382e302a2000438b803906ea1cac017400794e2001c000801d073e002a003c6c5000e1b9453880e500020ce4143871700fe0d2c36e8091009e2b7404740078016)) (q (ReplayFast.packedGroup 1 0x634f8a7100020044003800114e2002400589c7005a0014072400b94e2001c005800f001a0004009802d01c9004e0058a71000e003c00686c91405) (ReplayFast.packedGroup 0 0x1869f000a000401240058102))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h115 h122
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4160,Z998,Z998⟩,Z1777,(R u52 Z2661 52)⟩,⟨⟨(R u71 Z309 71),Z3960,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1200,(R u71 Z2004 71),Z2859⟩,⟨⟨Z553,Z4032,Z553,Z553⟩,Z1427,Z2250,Z3293⟩,⟨⟨Z739,(R Z4096 u115 115),Z739,Z739⟩,Z1575,Z2388,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R Z1850 u116 116),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3976,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1316 u89 89),Z2054,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1488,Z2266,Z3310⟩,⟨⟨Z792,Z4112,Z792,Z792⟩,Z1620,Z2419,Z3614⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2787⟩,⟨⟨Z451,Z3999,Z451,Z451⟩,Z1379,(R Z2165 u105 105),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u6 Z644 6),Z4064,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1516,(R Z2326 u125 125),Z3355⟩,⟨⟨Z875,Z4128,Z875,Z875⟩,(R u65 Z1670 65),(R Z2460 u64 64),Z3713⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3944,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z1952,Z2817⟩,⟨⟨Z507,Z4015,Z507,Z507⟩,Z1405,Z2224,(R u122 Z3203 122)⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,Z1540,Z2360,Z3417⟩,⟨⟨Z921,Z4144,Z921,Z921⟩,Z1733,(R (R Z2590 u113 113) u116 116),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1002 u116 116),Z4164,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1799,(R u52 Z2665 52)⟩,⟨⟨(R u71 Z313 71),Z3964,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,Z2019,Z2895⟩,⟨⟨Z559,Z4036,Z559,Z559⟩,Z1457,Z2254,Z3297⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,Z1581,Z2394,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),Z1879,Z2758⟩,⟨⟨(R u65 Z405 65),Z3982,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),Z2062,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z610,Z4052,Z610,Z610⟩,Z1496,Z2270,Z3317⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1627,Z2424,Z3619⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,Z1105,(R u6 Z1923 6),Z2792⟩,⟨⟨Z463,(R Z4003 u115 115),Z463,Z463⟩,Z1385,(R (R Z2193 u41 41) u59 59),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u6 Z653 6),Z4068,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1520,Z2330,Z3376⟩,⟨⟨Z886,Z4132,Z886,Z886⟩,Z1693,Z2476,Z3721⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2834⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1409,Z2228,(R u61 Z3227 61)⟩,⟨⟨(R u7 Z706 7),(R Z4084 u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1561,Z2365,Z3433⟩,⟨⟨Z935,Z4148,Z935,Z935⟩,Z1745,(R u52 Z2648 52),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),Z1830,Z2729⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3968 u115 115),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,Z2034,(R Z2908 u116 116)⟩,⟨⟨Z566,Z4040,Z566,Z566⟩,(R (R Z1477 u89 89) u125 125),Z2258,Z3301⟩,⟨⟨Z775,Z4104,Z775,Z775⟩,(R Z1609 u64 64),Z2409,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),Z1886,Z2776⟩,⟨⟨Z431,Z3988,Z431,Z431⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2140 u41 41) u58 58),(R u122 Z3090 122)⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,Z1505,Z2276,Z3327⟩,⟨⟨Z850,Z4120,Z850,Z850⟩,Z1634,Z2432,Z3647⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3935,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),(R u70 Z1940 70),Z2801⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,Z1389,Z2203,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4072,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1529,Z2341,Z3385⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1707,Z2483,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3952,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u71 Z1991 71),Z2841⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,Z1415,Z2232,Z3257⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,Z2378,Z3443⟩,⟨⟨Z951,Z4152,Z951,Z951⟩,Z1754,(R u52 Z2652 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3897,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R Z1846 u116 116),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3972,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2045,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z575,Z4044,Z575,Z575⟩,Z1481,Z2262,Z3306⟩,⟨⟨Z786,Z4108,Z786,Z786⟩,(R Z1613 u64 64),Z2413,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1895,Z2783⟩,⟨⟨Z442,Z3994,Z442,Z442⟩,(R (R Z1374 u89 89) u123 123),(R u122 Z2155 122),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4060,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,Z2317,Z3337⟩,⟨⟨Z863,Z4124,Z863,Z863⟩,Z1638,Z2439,Z3696⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3940,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2806⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,Z1394,(R (R Z2220 u105 105) u123 123),Z3198⟩,⟨⟨(R u70 Z676 70),Z4076,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1533,Z2356,Z3410⟩,⟨⟨Z903,Z4140,Z903,Z903⟩,Z1721,Z2487,Z3760⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3956,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1193,(R u71 Z1999 71),(R Z2854 u115 115)⟩,⟨⟨Z534,Z4028,Z534,Z534⟩,Z1421,Z2237,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z729 71),Z4092,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1570,Z2382,Z3483⟩,⟨⟨Z979,(R Z4156 u115 115),Z979,Z979⟩,Z1769,(R u52 Z2656 52),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u116 116),Z4161,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1783,(R u52 Z2662 52)⟩,⟨⟨(R u71 Z310 71),Z3961,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,Z2005,Z2869⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,Z1428,Z2251,Z3294⟩,⟨⟨Z746,Z4097,Z746,Z746⟩,Z1576,Z2389,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,(R Z1851 u116 116),Z2753⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3977,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1322,Z2059,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z602 u5 5),Z4049,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1492,Z2267,Z3311⟩,⟨⟨(R u1 Z795 1),Z4113,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1622,Z2420,Z3615⟩⟩,⟨⟨⟨Z162,(R Z3927 u115 115),Z162,Z162⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2788⟩,⟨⟨Z454,Z4000,Z454,Z454⟩,Z1381,Z2170,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u6 Z648 6),Z4065,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z3372⟩,⟨⟨Z876,Z4129,Z876,Z876⟩,(R u65 Z1673 65),(R Z2461 u64 64),Z3716⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3945,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),Z1958,Z2823⟩,⟨⟨Z510,Z4016,Z510,Z510⟩,Z1406,Z2225,(R Z3208 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4081,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1541,Z2361,Z3424⟩,⟨⟨Z925,Z4145,Z925,Z925⟩,Z1741,(R u52 Z2601 52),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1003 u116 116),Z4165,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1821,(R u52 Z2666 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3965,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,Z2022,Z2900⟩,⟨⟨Z560,Z4037,Z560,Z560⟩,Z1462,Z2255,Z3298⟩,⟨⟨Z760,Z4101,Z760,Z760⟩,Z1585,Z2399,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3909,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1065 6),Z1880,Z2764⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3984,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1346 u25 25) u59 59),Z2117,(R u122 Z2998 122)⟩,⟨⟨Z612,Z4053,Z612,Z612⟩,Z1497,Z2271,Z3319⟩,⟨⟨(R u65 Z830 65),(R Z4117 u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1628,Z2425,Z3620⟩⟩,⟨⟨⟨Z189,Z3932,Z189,Z189⟩,Z1110,(R u6 Z1924 6),Z2793⟩,⟨⟨Z472,(R Z4004 u115 115),Z472,Z472⟩,Z1386,(R (R Z2194 u41 41) u59 59),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z661 70),Z4069,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2332,Z3380⟩,⟨⟨Z892,Z4133,Z892,Z892⟩,Z1698,Z2477,Z3722⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3949,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2835⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,Z1410,Z2229,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1562,Z2371,Z3434⟩,⟨⟨(R Z947 u115 115),Z4149,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1746,(R u52 Z2649 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,Z1832,Z2730⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3969,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,Z2038,(R Z2910 u116 116)⟩,⟨⟨Z568,Z4041,Z568,Z568⟩,(R Z1478 u125 125),Z2259,Z3302⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,(R Z1610 u64 64),Z2410,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),Z1889,Z2780⟩,⟨⟨Z433,Z3990,Z433,Z433⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2141 u41 41) u58 58),(R u122 Z3091 122)⟩,⟨⟨Z619,(R Z4057 u115 115),Z619,Z619⟩,Z1508,Z2304,Z3328⟩,⟨⟨Z854,Z4121,Z854,Z854⟩,Z1635,Z2433,Z3656⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3936,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2803⟩,⟨⟨Z490,Z4008,Z490,Z490⟩,Z1390,Z2214,(R u122 Z3195 122)⟩,⟨⟨(R u70 Z670 70),Z4073,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1530,Z2342,Z3386⟩,⟨⟨Z897,Z4137,Z897,Z897⟩,Z1710,Z2484,Z3757⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3953,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,(R u71 Z1993 71),Z2846⟩,⟨⟨Z526,Z4024,Z526,Z526⟩,Z1418,Z2233,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,Z2379,Z3446⟩,⟨⟨(R u52 Z958 52),(R Z4153 u115 115),(R u52 Z958 52),(R u52 Z958 52)⟩,Z1757,(R u52 Z2653 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,Z1847,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3973,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),Z2048,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,Z1482,Z2263,Z3307⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,Z1616,Z2414,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2784⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,Z1375,(R u122 Z2160 122),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,(R (R Z2323 u105 105) u125 125),Z3339⟩,⟨⟨Z868,Z4125,Z868,Z868⟩,Z1639,Z2448,Z3707⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3941,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2811⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1395,(R Z2221 u123 123),Z3200⟩,⟨⟨(R u70 Z677 70),Z4077,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2357,Z3412⟩,⟨⟨Z907,(R Z4141 u115 115),Z907,Z907⟩,Z1722,Z2541,Z3762⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3957,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1194,(R u71 Z2000 71),(R Z2855 u115 115)⟩,⟨⟨Z540,Z4029,Z540,Z540⟩,Z1422,Z2238,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4093,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2383,Z3491⟩,⟨⟨Z985,(R Z4157 u115 115),Z985,Z985⟩,Z1772,(R u52 Z2657 52),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1000 u116 116),Z4162,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1795 u115 115),(R u52 Z2663 52)⟩,⟨⟨(R u71 Z311 71),Z3962,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z2011,(R u52 Z2872 52)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R Z1449 u25 25),Z2252,Z3295⟩,⟨⟨Z749,Z4098,Z749,Z749⟩,Z1578,Z2390,Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3906,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),Z1852,Z2754⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1339,Z2060,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z604 u5 5),Z4050,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1493,Z2268,Z3313⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4114,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1623,Z2421,Z3616⟩⟩,⟨⟨⟨Z164,(R Z3928 u115 115),Z164,Z164⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2790⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,Z1382,Z2188,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u6 Z650 6),Z4066,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z3373⟩,⟨⟨Z882,Z4130,Z882,Z882⟩,(R u65 Z1679 65),Z2470,Z3718⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2824⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,Z1407,Z2226,Z3211⟩,⟨⟨(R u7 Z694 7),Z4082,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1543,Z2362,Z3427⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,Z1743,Z2613,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,Z1827,Z2700⟩,⟨⟨Z315,Z3966,Z315,Z315⟩,Z1213,Z2025,(R Z2906 u116 116)⟩,⟨⟨Z562,Z4038,Z562,Z562⟩,Z1468,Z2256,Z3299⟩,⟨⟨Z771,Z4102,Z771,Z771⟩,Z1587,Z2401,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3910,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),Z1881,Z2770⟩,⟨⟨Z421,Z3986,Z421,Z421⟩,(R Z1347 u59 59),Z2130,Z3052⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,Z1499,Z2272,Z3320⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4118,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1629,Z2427,Z3641⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3933,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R u70 Z1935 70),Z2794⟩,⟨⟨Z473,Z4005,Z473,Z473⟩,Z1387,(R Z2195 u59 59),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z664 70),Z4070,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2335,Z3382⟩,⟨⟨Z894,(R Z4134 u115 115),Z894,Z894⟩,Z1701,Z2479,Z3724⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3950,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z2836⟩,⟨⟨Z521,Z4021,Z521,Z521⟩,Z1411,Z2230,Z3246⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1563,Z2376,Z3437⟩,⟨⟨(R Z949 u115 115),Z4150,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1748,(R u52 Z2650 52),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z1834,Z2736⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3970,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2042,(R Z2911 u116 116)⟩,⟨⟨Z570,(R Z4042 u115 115),Z570,Z570⟩,(R (R Z1479 u89 89) u125 125),Z2260,Z3304⟩,⟨⟨Z781,Z4106,Z781,Z781⟩,(R Z1611 u64 64),Z2411,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),Z1890,Z2781⟩,⟨⟨Z437,Z3992,Z437,Z437⟩,(R (R Z1372 u89 89) u123 123),(R Z2143 u58 58),(R u122 Z3094 122)⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,Z1509,Z2306,Z3331⟩,⟨⟨Z856,Z4122,Z856,Z856⟩,Z1636,Z2434,Z3663⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3937,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2804⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,Z1391,(R (R Z2217 u105 105) u123 123),(R u122 Z3196 122)⟩,⟨⟨(R u70 Z673 70),Z4074,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1531,Z2343,Z3388⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,Z1716,Z2485,Z3758⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3954,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1186,(R u71 Z1994 71),Z2847⟩,⟨⟨Z527,Z4025,Z527,Z527⟩,Z1419,Z2235,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1567,Z2380,Z3472⟩,⟨⟨(R u52 Z964 52),(R Z4154 u115 115),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1760,(R u52 Z2654 52),Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z1041,(R Z1848 u116 116),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3974,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,Z2049,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z577,Z4046,Z577,Z577⟩,Z1483,Z2264,Z3308⟩,⟨⟨Z789,Z4110,Z789,Z789⟩,Z1618,Z2416,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),(R Z1901 u69 69),Z2785⟩,⟨⟨Z448,Z3997,Z448,Z448⟩,Z1376,(R u122 Z2162 122),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R Z630 u69 69),Z4062,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1513,(R Z2324 u105 105),Z3341⟩,⟨⟨Z872,(R Z4126 u115 115),Z872,Z872⟩,(R u1 Z1644 1),(R Z2456 u64 64),Z3708⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2814⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,Z1402,(R (R Z2222 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2358,Z3413⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,Z1725,(R u52 Z2554 52),Z3763⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3958,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1196,(R u71 Z2002 71),(R Z2857 u115 115)⟩,⟨⟨Z550,Z4030,Z550,Z550⟩,Z1423,Z2239,Z3291⟩,⟨⟨(R u71 Z732 71),Z4094,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2385,Z3500⟩,⟨⟨Z991,Z4158,Z991,Z991⟩,Z1773,(R u52 Z2658 52),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1001 u116 116),Z4163,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1798 u115 115),(R u52 Z2664 52)⟩,⟨⟨(R u71 Z312 71),Z3963,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,Z2016,Z2888⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,Z1456,Z2253,Z3296⟩,⟨⟨Z755,Z4099,Z755,Z755⟩,Z1579,Z2392,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R Z1874 u5 5),Z2755⟩,⟨⟨(R u65 Z399 65),Z3980,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),Z2061,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1494,Z2269,Z3316⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1626,Z2422,Z3618⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2791⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,Z1384,(R (R Z2191 u41 41) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u6 Z651 6),Z4067,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1519,Z2329,Z3375⟩,⟨⟨Z884,Z4131,Z884,Z884⟩,(R (R Z1687 u105 105) u113 113),Z2473,Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3947,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2829⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,Z1408,Z2227,(R u61 Z3226 61)⟩,⟨⟨(R u7 Z697 7),Z4083,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1552,Z2363,Z3432⟩,⟨⟨Z929,(R Z4147 u115 115),Z929,Z929⟩,Z1744,(R (R Z2620 u49 49) u59 59),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1011,Z4167,Z1011,Z1011⟩,Z1829,(R Z2723 u49 49)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3967 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1214,Z2028,(R Z2907 u116 116)⟩,⟨⟨Z563,Z4039,Z563,Z563⟩,(R (R Z1476 u89 89) u125 125),Z2257,Z3300⟩,⟨⟨Z772,Z4103,Z772,Z772⟩,Z1590,Z2406,Z3572⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u6 Z1071 6),Z1884,Z2771⟩,⟨⟨Z424,Z3987,Z424,Z424⟩,Z1365,(R (R Z2138 u41 41) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z616,Z4055,Z616,Z616⟩,Z1500,Z2275,Z3321⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,Z1632,Z2430,Z3645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3934,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R u70 Z1938 70),Z2800⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,Z1388,(R (R Z2196 u41 41) u59 59),Z3158⟩,⟨⟨(R u70 Z667 70),(R Z4071 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,Z2340,Z3384⟩,⟨⟨Z895,Z4135,Z895,Z895⟩,Z1704,Z2482,Z3749⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3951,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u71 Z1988 71),Z2840⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,Z1412,Z2231,Z3247⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1564,Z2377,Z3439⟩,⟨⟨(R Z950 u115 115),Z4151,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1751,(R u52 Z2651 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,Z1838,Z2742⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3971,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2043,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,(R (R Z1480 u89 89) u125 125),Z2261,Z3305⟩,⟨⟨Z784,(R Z4107 u115 115),Z784,Z784⟩,(R Z1612 u64 64),Z2412,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1892,Z2782⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,(R Z1373 u123 123),Z2154,Z3097⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,Z1510,Z2311,Z3333⟩,⟨⟨Z860,Z4123,Z860,Z860⟩,Z1637,Z2435,Z3689⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3938,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2805⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,Z1393,(R (R Z2219 u105 105) u123 123),(R u122 Z3197 122)⟩,⟨⟨(R u70 Z674 70),Z4075,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1532,Z2353,Z3390⟩,⟨⟨Z900,Z4139,Z900,Z900⟩,Z1720,Z2486,Z3759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3955,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1191,(R u71 Z1997 71),(R Z2853 u115 115)⟩,⟨⟨Z528,(R Z4026 u115 115),Z528,Z528⟩,Z1420,Z2236,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1569,Z2381,Z3479⟩,⟨⟨Z978,(R Z4155 u115 115),Z978,Z978⟩,Z1763,(R u52 Z2655 52),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,(R Z1849 u116 116),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3975,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u122 Z1315 122),Z2051,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z578,Z4047,Z578,Z578⟩,Z1485,Z2265,Z3309⟩,⟨⟨Z790,Z4111,Z790,Z790⟩,Z1619,Z2418,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),(R Z1904 u69 69),Z2786⟩,⟨⟨Z450,Z3998,Z450,Z450⟩,Z1378,(R u122 Z2163 122),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,Z1514,(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨⟨Z873,Z4127,Z873,Z873⟩,(R u1 Z1647 1),(R Z2458 u64 64),Z3710⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3943,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2815⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1403,Z2223,(R u122 Z3202 122)⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,Z1539,Z2359,Z3415⟩,⟨⟨Z916,Z4143,Z916,Z916⟩,Z1730,(R u122 Z2587 122),Z3789⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3959,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1198,(R u71 Z2003 71),(R Z2858 u115 115)⟩,⟨⟨Z552,Z4031,Z552,Z552⟩,Z1424,Z2242,Z3292⟩,⟨⟨Z735,Z4095,Z735,Z735⟩,Z1573,Z2387,Z3501⟩,⟨⟨Z994,Z4159,Z994,Z994⟩,Z1774,(R u52 Z2659 52),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
